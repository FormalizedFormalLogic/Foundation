module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore

/-!
# Deterministic Enumeration and Atomic Elimination

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelBasicEnumerationTemplates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem map_term {X n k t i : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hi : i ∈ k) :
    IsInternalSetTerm X n (t ‘ i) :=
  mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht hi))

private theorem zero_term {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

/-- A deterministic doubleton element enumerator. The native body is
substituted twice into a fixed syntactic expression, never selected from
an existential semantic specification. -/
noncomputable def internalGodelDoubletonEnumeration (X n t p : V) : V :=
  internalSetOr (internalSetBoundedInstantiateBody X n (t ‘ (0 : V)) p)
    (internalSetBoundedInstantiateBody X n (t ‘ (1 : V)) p)

instance internalGodelDoubletonEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelDoubletonEnumeration := by
  let : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  exact Language.DefinableFunction₂.comp (F := internalSetOr)
    (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (.projection 3))
    (Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V)))
      (.projection 3))

private theorem internalGodelDoubletonEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDoubletonEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelDoubletonEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ doubleton ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
            ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelDoubletonEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
  have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
  have hq0 := internalSetBoundedInstantiateBody_bounded ht0 hp
  have hq1 := internalSetBoundedInstantiateBody_bounded ht1 hp
  refine ⟨hq0.or hq1, ?_⟩
  intro M ε v _hM hε hv
  rw [internalSetEval_or hv hq0.formula hq1.formula,
    internalSetEval_boundedInstantiateBody ht0 hp.formula hε hv,
    internalSetEval_boundedInstantiateBody ht1 hp.formula hε hv,
    internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨_, ht0.value_mem hε hv, mem_doubleton_iff.mpr (.inl rfl), h⟩
    · exact ⟨_, ht1.value_mem hε hv, mem_doubleton_iff.mpr (.inr rfl), h⟩
  · rintro ⟨a, _ha, ha, hp⟩
    rcases mem_doubleton_iff.mp ha with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp

theorem internalGodelDoubletonEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDoubletonEnumeration X n t p) :=
  (internalGodelDoubletonEnumeration_spec ht hp).1

theorem eval_internalGodelDoubletonEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDoubletonEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ doubleton ((internalSetSubstitutionValues M ε v t) ‘ (0 : V))
        ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelDoubletonEnumeration_spec ht hp).2 M ε v hM hε hv

/-- One common deterministic clipping template: true is intersection,
false is difference. The membership polarity is a fixed syntactic choice. -/
noncomputable def internalGodelSubsetEnumeration (positive : Bool) (_X _n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V)) (internalSetAnd p
    (if positive then
      internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
    else
      internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))))

instance internalGodelSubsetEnumeration.definable (positive : Bool) :
    ℒₛₑₜ-function₄[V] (internalGodelSubsetEnumeration positive) := by
  cases positive
  · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetAnd) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetNRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift)
            (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))))
  · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetAnd) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift)
            (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))))

private theorem internalGodelSubsetEnumeration_spec (positive : Bool) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSubsetEnumeration positive X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelSubsetEnumeration positive X n t p) ↔
          ∃ a ∈ M, a ∈ (if positive then ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩
            ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))
          else ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \
            ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelSubsetEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (2 : V))
  have ht1 := map_term ht (by simp : (1 : V) ∈ (2 : V))
  have hz := zero_term (X := X) ht0.1
  let test := if positive then
    internalSetRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
    else internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift (t ‘ (1 : V)))
  have hTest : IsInternalBoundedFormula X (succ n) test := by
    cases positive
    · exact .nrel (by simp) hz ht1.shift
    · exact .rel (by simp) hz ht1.shift
  refine ⟨(hp.and hTest).bex ht0, ?_⟩
  intro M ε v _hM hε hv
  have heTest (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v) test ↔
        if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
          else a ∉ internalSetTermValue ε v (t ‘ (1 : V)) := by
    cases positive
    · rw [show test = internalSetNRel (1 : V) (internalSetBvar (0 : V))
          (internalSetTermShift (t ‘ (1 : V))) from rfl,
        internalSetEval_nrel (hv.prepend ha) (by simp) hz ht1.shift,
        internalSetAtomicTruth_mem, internalSetTermValue_bvar,
        assignmentPrepend_zero hv ha, internalSetTermValue_shift ht1 hv ha]
      rfl
    · rw [show test = internalSetRel (1 : V) (internalSetBvar (0 : V))
          (internalSetTermShift (t ‘ (1 : V))) from rfl,
        internalSetEval_rel (hv.prepend ha) (by simp) hz ht1.shift,
        internalSetAtomicTruth_mem, internalSetTermValue_bvar,
        assignmentPrepend_zero hv ha, internalSetTermValue_shift ht1 hv ha]
      rfl
  rw [internalSetEval_membershipBex hv ht0 (hp.and hTest).formula,
    internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V))]
  have hAnd (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v) (internalSetAnd p test) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p ∧
          (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
            else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) :=
    (internalSetEval_and (hv.prepend ha) hp.formula hTest.formula).trans
      (and_congr Iff.rfl (heTest a ha))
  constructor
  · rintro ⟨a, ha, h0, hAndA⟩
    obtain ⟨hpa, h1⟩ := (hAnd a ha).mp hAndA
    refine ⟨a, ha, ?_, hpa⟩
    cases positive
    · exact mem_sdiff_iff.mpr ⟨h0, h1⟩
    · exact mem_inter_iff.mpr ⟨h0, h1⟩
  · rintro ⟨a, ha, hCut, hpa⟩
    have h01 : a ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
        (if positive then a ∈ internalSetTermValue ε v (t ‘ (1 : V))
          else a ∉ internalSetTermValue ε v (t ‘ (1 : V))) := by
      cases positive
      · exact mem_sdiff_iff.mp hCut
      · exact mem_inter_iff.mp hCut
    exact ⟨a, ha, h01.1, (hAnd a ha).mpr ⟨hpa, h01.2⟩⟩

theorem internalGodelSubsetEnumeration_bounded (positive : Bool) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSubsetEnumeration positive X n t p) :=
  (internalGodelSubsetEnumeration_spec positive ht hp).1

theorem eval_internalGodelSubsetEnumeration (positive : Bool) {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelSubsetEnumeration positive X n t p) ↔
      ∃ a ∈ M, a ∈ (if positive then ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩
        ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))
          else ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \
            ((internalSetSubstitutionValues M ε v t) ‘ (1 : V))) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelSubsetEnumeration_spec positive ht hp).2 M ε v hM hε hv

noncomputable def internalGodelDiffEnumeration (X n t p : V) : V :=
  internalGodelSubsetEnumeration false X n t p

instance internalGodelDiffEnumeration.definable : ℒₛₑₜ-function₄[V] internalGodelDiffEnumeration :=
  internalGodelSubsetEnumeration.definable false

theorem internalGodelDiffEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDiffEnumeration X n t p) :=
  internalGodelSubsetEnumeration_bounded false ht hp

theorem eval_internalGodelDiffEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDiffEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) \
        ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  eval_internalGodelSubsetEnumeration false hM ht hp hε hv

noncomputable def internalGodelInterEnumeration (X n t p : V) : V :=
  internalGodelSubsetEnumeration true X n t p

instance internalGodelInterEnumeration.definable : ℒₛₑₜ-function₄[V]
  internalGodelInterEnumeration :=
  internalGodelSubsetEnumeration.definable true

theorem internalGodelInterEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelInterEnumeration X n t p) :=
  internalGodelSubsetEnumeration_bounded true ht hp

theorem eval_internalGodelInterEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelInterEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∩
        ((internalSetSubstitutionValues M ε v t) ‘ (1 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  eval_internalGodelSubsetEnumeration true hM ht hp hε hv

/-- Enumerate a member of the input and then one of its elements.
The body lift is fixed, but its underlying native context is arbitrary. -/
noncomputable def internalGodelSUnionEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetBoundedBodyLift 1 X n p))

instance internalGodelSUnionEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelSUnionEnumeration := by
  let : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 1) :=
    internalSetBoundedBodyLift_function_definable 1
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (.const (internalSetBvar (0 : V)))
      (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 1)
        (.projection 0) (.projection 1) (.projection 3)))

private theorem internalGodelSUnionEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSUnionEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelSUnionEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ ⋃ˢ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelSUnionEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
  have hz := zero_term (X := X) ht0.1
  have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 1
  have hInner := hL.bex hz
  refine ⟨hInner.bex ht0, ?_⟩
  intro M ε v hM hε hv
  have heBody (u a : V) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ n) a (assignmentPrepend M n u v))
        (internalSetBoundedBodyLift 1 X n p) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p := by
    exact internalSetEval_boundedBodyLift (k := 1) (w := ![u]) hp.formula hε hv ha
      (Fin.cases hu (fun j ↦ Fin.elim0 j))
  have hExpand :
      InternalSetEval M X ε v (internalSetMembershipBex (t ‘ (0 : V))
        (internalSetMembershipBex (internalSetBvar (0 : V))
          (internalSetBoundedBodyLift 1 X n p))) ↔
        ∃ u ∈ M, u ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
          ∃ a ∈ M, a ∈ u ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p := by
    rw [internalSetEval_membershipBex hv ht0 hInner.formula]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _huT
    rw [internalSetEval_membershipBex (hv.prepend hu) hz hL.formula,
      internalSetTermValue_bvar, assignmentPrepend_zero hv hu]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    exact and_congr Iff.rfl (heBody u a hu ha)
  rw [hExpand, internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
  constructor
  · rintro ⟨u, _hu, huT, a, ha, hau, hpa⟩
    exact ⟨a, ha, mem_sUnion_iff.mpr ⟨u, huT, hau⟩, hpa⟩
  · rintro ⟨a, ha, haU, hpa⟩
    obtain ⟨u, huT, hau⟩ := mem_sUnion_iff.mp haU
    exact ⟨u, hM.transitive _ (ht0.value_mem hε hv) _ huT, huT, a, ha, hau, hpa⟩

theorem internalGodelSUnionEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelSUnionEnumeration X n t p) :=
  (internalGodelSUnionEnumeration_spec ht hp).1

theorem eval_internalGodelSUnionEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelSUnionEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ ⋃ˢ ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelSUnionEnumeration_spec ht hp).2 M ε v hM hε hv

/-- The sole fixed external predicate used by the domain template.
All arguments inserted into it are actual native terms. -/
noncomputable def internalGodelDomainEnumerationTest (X n z R : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1) ![z, R]

instance internalGodelDomainEnumerationTest.definable :
    ℒₛₑₜ-function₄[V] internalGodelDomainEnumerationTest :=
  internalSetBoundedInstantiateFormula_function_definable
    (boundedDomainMemGraph (#0 : Semiterm ℒₛₑₜ Empty 2) #1)
    (fun w : Fin 4 → V ↦ w 0) (fun w ↦ w 1)
    ![(fun w ↦ w 2), (fun w ↦ w 3)]
    (.projection 0) (.projection 1)
    (Fin.cases (.projection 2) (Fin.cases (.projection 3) (fun i ↦ Fin.elim0 i)))

theorem internalGodelDomainEnumerationTest_bounded {X n z R : V}
    (hz : IsInternalSetTerm X n z) (hR : IsInternalSetTerm X n R) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumerationTest X n z R) :=
  internalSetBoundedInstantiateFormula_bounded
    (boundedDomainMemGraph_membershipBounded _ _) hz.1
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i)))

theorem internalGodelDomainEnumerationTest_eval {M X n ε v z R : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hR : IsInternalSetTerm X n R) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDomainEnumerationTest X n z R) ↔
      internalSetTermValue ε v z ∈ domain (internalSetTermValue ε v R) := by
  rw [internalGodelDomainEnumerationTest, internalSetEval_boundedInstantiateFormula hM
    (boundedDomainMemGraph_membershipBounded _ _)
    (Fin.cases hz (Fin.cases hR (fun i ↦ Fin.elim0 i))) hε hv,
    eval_boundedDomainMemGraph_iff]
  rfl

/-- A domain value is enumerated inside an actual input row, then
checked by the fixed domain predicate. No new operation value or
semantic-correctness witness is chosen. -/
noncomputable def internalGodelDomainEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetAnd
          (internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
            (internalSetBvar (0 : V)) (internalSetNativeTermLift 3 (t ‘ (0 : V))))
          (internalSetBoundedBodyLift 2 X n p))))

instance internalGodelDomainEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelDomainEnumeration := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext 3) :=
    internalSetNativeContext_function_definable 3
  let : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 3) :=
    internalSetNativeTermLift_function_definable 3
  let : ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift 2) :=
    internalSetBoundedBodyLift_function_definable 2
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (.const (internalSetBvar (0 : V)))
      (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
        (.const (internalSetBvar (0 : V)))
        (Language.DefinableFunction₂.comp (F := internalSetAnd)
          (Language.DefinableFunction₄.comp (F := internalGodelDomainEnumerationTest)
            (.projection 0)
            (Language.DefinableFunction₁.comp (F := internalSetNativeContext 3) (.projection 1))
            (.const (internalSetBvar (0 : V)))
            (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 3)
              (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))))
          (Language.DefinableFunction₃.comp (F := internalSetBoundedBodyLift 2)
            (.projection 0) (.projection 1) (.projection 3)))))

private theorem internalGodelDomainEnumeration_spec {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumeration X n t p) ∧
      ∀ M ε v : V, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalGodelDomainEnumeration X n t p) ↔
          ∃ a ∈ M, a ∈ domain ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  unfold internalGodelDomainEnumeration
  have ht0 := map_term ht (by simp : (0 : V) ∈ (1 : V))
  have h0 := zero_term (X := X) ht0.1
  have h1 := zero_term (X := X) (ω_succ_closed ht0.1)
  have h2 := zero_term (X := X) (ω_succ_closed (ω_succ_closed ht0.1))
  let g := internalGodelDomainEnumerationTest X (internalSetNativeContext 3 n)
    (internalSetBvar (0 : V)) (internalSetNativeTermLift 3 (t ‘ (0 : V)))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 3 n) g :=
    internalGodelDomainEnumerationTest_bounded h2 (ht0.nativeLift 3)
  have hL := internalSetBoundedBodyLift_bounded ht0.1 hp 2
  have hQ2 := (hg.and hL).bex h1
  have hQ1 := hQ2.bex h0
  let q := internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetBvar (0 : V))
        (internalSetAnd g (internalSetBoundedBodyLift 2 X n p))))
  refine ⟨hQ1.bex ht0, ?_⟩
  intro M ε v hM hε hv
  have heGraph (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ (succ n)) a
          (assignmentPrepend M (succ n) u (assignmentPrepend M n r v))) g ↔
        a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) := by
    have hW : ∀ i : Fin 3, (![a, u, r] : Fin 3 → V) i ∈ M :=
      Fin.cases ha (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    dsimp only [g, internalSetNativeContext]
    rw [internalGodelDomainEnumerationTest_eval hM h2 (ht0.nativeLift 3) hε
      (((hv.prepend hr).prepend hu).prepend ha),
      internalSetTermValue_bvar, assignmentPrepend_zero ((hv.prepend hr).prepend hu) ha]
    have hLift := internalSetTermValue_nativeLift (ε := ε) ht0 hv hW
    simp only [internalAssignmentPrefix, internalSetNativeContext,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hLift
    rw [hLift]
  have heBody (r u a : V) (hr : r ∈ M) (hu : u ∈ M) (ha : a ∈ M) :
      InternalSetEval M X ε
        (assignmentPrepend M (succ (succ n)) a
          (assignmentPrepend M (succ n) u (assignmentPrepend M n r v)))
        (internalSetBoundedBodyLift 2 X n p) ↔
        InternalSetEval M X ε (assignmentPrepend M n a v) p :=
    internalSetEval_boundedBodyLift (k := 2) (w := ![u, r]) hp.formula hε hv ha
      (Fin.cases hu (Fin.cases hr (fun i ↦ Fin.elim0 i)))
  have hExpand : InternalSetEval M X ε v q ↔
      ∃ r ∈ M, r ∈ internalSetTermValue ε v (t ‘ (0 : V)) ∧
        ∃ u ∈ M, u ∈ r ∧ ∃ a ∈ M, a ∈ u ∧
          (a ∈ domain (internalSetTermValue ε v (t ‘ (0 : V))) ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
    rw [internalSetEval_membershipBex hv ht0 hQ1.formula]
    apply exists_congr
    intro r
    apply and_congr_right
    intro hr
    apply and_congr_right
    intro _hrT
    rw [internalSetEval_membershipBex (hv.prepend hr) h0 hQ2.formula,
      internalSetTermValue_bvar, assignmentPrepend_zero hv hr]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _hur
    rw [internalSetEval_membershipBex ((hv.prepend hr).prepend hu) h1 (hg.and hL).formula,
      internalSetTermValue_bvar, assignmentPrepend_zero (hv.prepend hr) hu]
    apply exists_congr
    intro a
    apply and_congr_right
    intro ha
    apply and_congr_right
    intro _hau
    rw [internalSetEval_and (((hv.prepend hr).prepend hu).prepend ha) hg.formula hL.formula,
      heGraph r u a hr hu ha, heBody r u a hr hu ha]
  rw [hExpand, internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (1 : V))]
  constructor
  · rintro ⟨_r, _hr, _hrT, _u, _hu, _hur, a, ha, _hau, hDom, hpa⟩
    exact ⟨a, ha, hDom, hpa⟩
  · rintro ⟨a, ha, hDom, hpa⟩
    obtain ⟨b, hab⟩ := mem_domain_iff.mp hDom
    have hrM := hM.transitive _ (ht0.value_mem hε hv) _ hab
    have huR : doubleton a b ∈ (⟨a, b⟩ₖ : V) := by
      simp [kpair, ← pair_eq_doubleton]
    have huM := hM.transitive _ hrM _ huR
    exact ⟨⟨a, b⟩ₖ, hrM, hab, doubleton a b, huM, huR, a, ha, by simp, hDom, hpa⟩

theorem internalGodelDomainEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalGodelDomainEnumeration X n t p) :=
  (internalGodelDomainEnumeration_spec ht hp).1

theorem eval_internalGodelDomainEnumeration {M X n t p ε v : V}
    (hM : IsTransitive M) (ht : t ∈ internalSetTerms X n ^ (1 : V))
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelDomainEnumeration X n t p) ↔
      ∃ a ∈ M, a ∈ domain ((internalSetSubstitutionValues M ε v t) ‘ (0 : V)) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p :=
  (internalGodelDomainEnumeration_spec ht hp).2 M ε v hM hε hv

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelRelationalEnumerationTemplates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetRelationalPairTest (X n z x y : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) ![z, x, y]

instance internalSetRelationalPairTest.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetRelationalPairTest : V → V → V → V → V → V) := by
  unfold internalSetRelationalPairTest
  exact internalSetBoundedInstantiateFormula_function_definable _ _ _
    ![(fun w : Fin 5 → V ↦ w 2), (fun w ↦ w 3), (fun w ↦ w 4)]
    (.projection 0) (.projection 1)
    (Fin.cases (.projection 2) (Fin.cases (.projection 3)
      (Fin.cases (.projection 4) (fun i ↦ Fin.elim0 i))))

theorem internalSetRelationalPairTest_bounded {X n z x y : V}
    (hz : IsInternalSetTerm X n z) (hx : IsInternalSetTerm X n x)
    (hy : IsInternalSetTerm X n y) :
    IsInternalBoundedFormula X n (internalSetRelationalPairTest X n z x y) :=
  internalSetBoundedInstantiateFormula_bounded (boundedKPairGraph_membershipBounded _ _ _) hz.1
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))))

theorem eval_internalSetRelationalPairTest {M X n ε v z x y : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hy : IsInternalSetTerm X n y)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetRelationalPairTest X n z x y) ↔
      internalSetTermValue ε v z = ⟨internalSetTermValue ε v x, internalSetTermValue ε v y⟩ₖ := by
  rw [internalSetRelationalPairTest, internalSetEval_boundedInstantiateFormula hM
    (boundedKPairGraph_membershipBounded _ _ _)
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))) hε hv,
    eval_boundedKPairGraph_iff]
  rfl

/-- Deterministic bounded decomposition of a Kuratowski pair. The supplied
body receives the two actual components [x, y], followed by the untouched
native tail; it is not a body for a newly constructed output value. -/
noncomputable def internalSetPairComponentsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V))
          (internalSetAnd
            (internalSetRelationalPairTest X (internalSetNativeContext 4 n)
              (internalSetNativeTermLift 4 t) (internalSetBvar (2 : V)) (internalSetBvar (0 : V)))
            (internalSetBoundedPrefixSubst X n (![2, 0] : Fin 2 → Fin 4) p)))))

instance internalSetPairComponentsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetPairComponentsEnumeration := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 2) :=
    internalSetNativeTermLift_function_definable 2
  let : ℒₛₑₜ-function₁[V] (internalSetNativeTermLift 4) :=
    internalSetNativeTermLift_function_definable 4
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext 4) :=
    internalSetNativeContext_function_definable 4
  let : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![2, 0] : Fin 2 → Fin 4) p) :=
    internalSetBoundedPrefixSubst_function_definable (![2, 0] : Fin 2 → Fin 4)
  have hPair : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetRelationalPairTest (w 0) (internalSetNativeContext 4 (w 1))
        (internalSetNativeTermLift 4 (w 2)) (internalSetBvar (2 : V)) (internalSetBvar (0 : V))) :=
    Language.DefinableFunction₅.comp (F := internalSetRelationalPairTest)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext 4) (.projection 1))
      (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 4) (.projection 2))
      (.const _) (.const _)
  have hBody : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetBoundedPrefixSubst (w 0) (w 1) (![2, 0] : Fin 2 → Fin 4) (w 3)) :=
    Language.DefinableFunction₃.comp
      (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![2, 0] : Fin 2 → Fin 4) p)
      (.projection 0) (.projection 1) (.projection 3)
  unfold internalSetPairComponentsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.projection 2)
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.const _)
      (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
        (Language.DefinableFunction₁.comp (F := internalSetNativeTermLift 2) (.projection 2))
        (Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.const _)
          (Language.DefinableFunction₂.comp (F := internalSetAnd) hPair hBody))))

private theorem pairComponentsEnumeration_spec {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairComponentsEnumeration X n t p) ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalSetPairComponentsEnumeration X n t p) ↔ ∃ x ∈ M, ∃ y ∈ M,
          internalSetTermValue ε v t = ⟨x, y⟩ₖ ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p) := by
  have hZ (k : ℕ) (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext k n)
      (internalSetBvar ((i.val : ℕ) : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 k, internalSetNativeContext_prefixIndex ht.1 i⟩
  have hz1 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa only [internalSetNativeContext, Fin.val_zero, cast_zero_def] using hZ 1 0
  have hz3 : IsInternalSetTerm X (succ (succ (succ n))) (internalSetBvar (0 : V)) := by
    simpa only [internalSetNativeContext, Fin.val_zero, cast_zero_def] using hZ 3 0
  have hz4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (0 : V)) := by
    simpa only [Fin.val_zero, cast_zero_def] using hZ 4 0
  have hx4 := hZ 4 2
  let g := internalSetRelationalPairTest X (internalSetNativeContext 4 n)
    (internalSetNativeTermLift 4 t) (internalSetBvar (((2 : Fin 4).val : ℕ) : V))
      (internalSetBvar (0 : V))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 4 n) g :=
    internalSetRelationalPairTest_bounded (ht.nativeLift 4) hx4 hz4
  let body := internalSetBoundedPrefixSubst X n (![2, 0] : Fin 2 → Fin 4) p
  have hBody : IsInternalBoundedFormula X (internalSetNativeContext 4 n) body :=
    internalSetBoundedPrefixSubst_bounded (![2, 0] : Fin 2 → Fin 4) ht.1 hp
  have hQ3 := (hg.and hBody).bex hz3
  have hQ2 := hQ3.bex (ht.nativeLift 2)
  have hQ1 := hQ2.bex hz1
  let q := internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V)) (internalSetAnd g body))))
  refine ⟨hQ1.bex ht, ?_⟩
  intro M ε v hM hε hv
  change InternalSetEval M X ε v q ↔ _
  have heGraph (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y, w, x, u] v) g ↔
        internalSetTermValue ε v t = ⟨x, y⟩ₖ := by
    have hW : ∀ i : Fin 4, (![y, w, x, u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    dsimp only [g]
    rw [eval_internalSetRelationalPairTest hM (ht.nativeLift 4) hx4 hz4 hε
      (internalAssignmentPrefix_valid hv hW),
      internalSetTermValue_nativeLift ht hv hW, internalSetTermValue_bvar,
      internalAssignmentPrefix_value hv hW (2 : Fin 4)]
    have hZero := internalAssignmentPrefix_value hv hW (0 : Fin 4)
    simp only [show (0 : Fin 4).val = 0 from rfl, cast_zero_def,
      Matrix.cons_val_zero] at hZero
    rw [internalSetTermValue_bvar, hZero]
    rfl
  have heBody (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y, w, x, u] v) body ↔
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p := by
    have hW : ∀ i : Fin 4, (![y, w, x, u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    have h := internalSetEval_boundedPrefixSubst (![2, 0] : Fin 2 → Fin 4) hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![y, w, x, u] : Fin 4 → V) ((![2, 0] : Fin 2 → Fin 4) i)) =
        (![x, y] : Fin 2 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
    rw [he] at h
    exact h
  have heLift2 (u x : V) (hu : u ∈ M) (hx : x ∈ M) :
      internalSetTermValue ε (assignmentPrepend M (succ n) x (assignmentPrepend M n u v))
        (internalSetNativeTermLift 2 t) = internalSetTermValue ε v t := by
    have h := internalSetTermValue_nativeLift (ε := ε) ht hv
      (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i)) : ∀ i : Fin 2, (![x, u] : Fin 2 → V) i ∈ M)
    simpa only [internalAssignmentPrefix, internalSetNativeContext,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using h
  have hExpand : InternalSetEval M X ε v q ↔
      ∃ u ∈ M, u ∈ internalSetTermValue ε v t ∧ ∃ x ∈ M, x ∈ u ∧
        ∃ w ∈ M, w ∈ internalSetTermValue ε v t ∧ ∃ y ∈ M, y ∈ w ∧
          (internalSetTermValue ε v t = ⟨x, y⟩ₖ ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p) := by
    rw [internalSetEval_membershipBex hv ht hQ1.formula]
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    apply and_congr_right
    intro _huT
    rw [internalSetEval_membershipBex (hv.prepend hu) hz1 hQ2.formula,
      internalSetTermValue_bvar, assignmentPrepend_zero hv hu]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro _hxu
    rw [internalSetEval_membershipBex ((hv.prepend hu).prepend hx)
      (ht.nativeLift 2) hQ3.formula, heLift2 u x hu hx]
    apply exists_congr
    intro w
    apply and_congr_right
    intro hw
    apply and_congr_right
    intro _hwT
    rw [internalSetEval_membershipBex (((hv.prepend hu).prepend hx).prepend hw)
      hz3 (hg.and hBody).formula, internalSetTermValue_bvar,
      assignmentPrepend_zero ((hv.prepend hu).prepend hx) hw]
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    apply and_congr_right
    intro _hyw
    rw [internalSetEval_and ((((hv.prepend hu).prepend hx).prepend hw).prepend hy)
      hg.formula hBody.formula]
    have hg' := heGraph u x w y hu hx hw hy
    have hb' := heBody u x w y hu hx hw hy
    simp only [internalAssignmentPrefix, internalSetNativeContext,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at hg' hb'
    exact and_congr hg' hb'
  rw [hExpand]
  constructor
  · rintro ⟨_u, _hu, _huT, x, hx, _hxu, _w, _hw, _hwT, y, hy, _hyw, hPair, hp⟩
    exact ⟨x, hx, y, hy, hPair, hp⟩
  · rintro ⟨x, hx, y, hy, hPair, hp⟩
    have hMember : doubleton x y ∈ internalSetTermValue ε v t := by
      rw [hPair]
      simp [kpair, ← pair_eq_doubleton]
    have hMemberM := hM.transitive _ (ht.value_mem hε hv) _ hMember
    exact ⟨doubleton x y, hMemberM, hMember, x, hx, by simp,
      doubleton x y, hMemberM, hMember, y, hy, by simp, hPair, hp⟩

theorem internalSetPairComponentsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairComponentsEnumeration X n t p) :=
  (pairComponentsEnumeration_spec ht hp).1

theorem eval_internalSetPairComponentsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetPairComponentsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, internalSetTermValue ε v t = ⟨x, y⟩ₖ ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p :=
  (pairComponentsEnumeration_spec ht hp).2 M ε v hM hε hv

/-- Enumerate genuine pair rows, ignoring malformed rows. The precompiled
body is supplied explicitly and receives exactly [x, y] plus the old tail. -/
noncomputable def internalSetPairRowsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex t
    (internalSetPairComponentsEnumeration X (succ n) (internalSetBvar (0 : V))
      (internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p))

instance internalSetPairRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetPairRowsEnumeration := by
  let : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p) :=
    internalSetBoundedPrefixSubst_function_definable (![0, 1] : Fin 2 → Fin 3)
  unfold internalSetPairRowsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex) (.projection 2)
    (Language.DefinableFunction₄.comp (F := internalSetPairComponentsEnumeration)
      (.projection 0) (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
      (.const _)
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p)
        (.projection 0) (.projection 1) (.projection 3)))

private theorem pairRowsEnumeration_spec {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairRowsEnumeration X n t p) ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v (internalSetPairRowsEnumeration X n t p) ↔ ∃ x ∈ M, ∃ y ∈ M,
          ⟨x, y⟩ₖ ∈ internalSetTermValue ε v t ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    have h := internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)
    simpa only [cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed ht.1, h⟩ :
        IsInternalSetTerm X (succ n) (internalSetBvar ((0 : ℕ) : V)))
  have hBody := internalSetBoundedPrefixSubst_bounded (![0, 1] : Fin 2 → Fin 3) ht.1 hp
  let q := internalSetPairComponentsEnumeration X (succ n) (internalSetBvar (0 : V))
    (internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p)
  obtain ⟨hq, hEval⟩ := pairComponentsEnumeration_spec hz hBody
  refine ⟨hq.bex ht, ?_⟩
  intro M ε v hM hε hv
  change InternalSetEval M X ε v (internalSetMembershipBex t q) ↔ _
  rw [internalSetEval_membershipBex hv ht hq.formula]
  have heBody (r x y : V) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (succ n) ![x, y] (assignmentPrepend M n r v))
        (internalSetBoundedPrefixSubst X n (![0, 1] : Fin 2 → Fin 3) p) ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p := by
    have hW : ∀ i : Fin 3, (![x, y, r] : Fin 3 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    have h := internalSetEval_boundedPrefixSubst (![0, 1] : Fin 2 → Fin 3) hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![x, y, r] : Fin 3 → V) ((![0, 1] : Fin 2 → Fin 3) i)) =
        (![x, y] : Fin 2 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
    rw [he] at h
    simpa only [internalAssignmentPrefix, internalSetNativeContext,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using h
  constructor
  · rintro ⟨r, hr, hrt, hqr⟩
    obtain ⟨x, hx, y, hy, hPair, hp'⟩ := (hEval M ε _ hM hε (hv.prepend hr)).mp hqr
    rw [internalSetTermValue_bvar, assignmentPrepend_zero hv hr] at hPair
    exact ⟨x, hx, y, hy, hPair ▸ hrt, (heBody r x y hr hx hy).mp hp'⟩
  · rintro ⟨x, hx, y, hy, hxy, hp'⟩
    have hr := hM.transitive _ (ht.value_mem hε hv) _ hxy
    refine ⟨⟨x, y⟩ₖ, hr, hxy, (hEval M ε _ hM hε (hv.prepend hr)).mpr ?_⟩
    refine ⟨x, hx, y, hy, ?_, (heBody ⟨x, y⟩ₖ x y hr hx hy).mpr hp'⟩
    rw [internalSetTermValue_bvar, assignmentPrepend_zero hv hr]
theorem internalSetPairRowsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalSetPairRowsEnumeration X n t p) :=
  (pairRowsEnumeration_spec ht hp).1

theorem eval_internalSetPairRowsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetPairRowsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, ⟨x, y⟩ₖ ∈ internalSetTermValue ε v t ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p :=
  (pairRowsEnumeration_spec ht hp).2 M ε v hM hε hv



/-- Deterministic decomposition of genuine left-nested triple rows.
The explicitly supplied body receives [x, y, z], not the intermediate pair
and not a constructed permutation output. -/
noncomputable def internalSetTripleRowsEnumeration (X n t p : V) : V :=
  internalSetPairRowsEnumeration X n t
    (internalSetPairComponentsEnumeration X (internalSetNativeContext 2 n)
      (internalSetBvar (0 : V))
      (internalSetBoundedPrefixSubst X n (![0, 1, 3] : Fin 3 → Fin 4) p))

instance internalSetTripleRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalSetTripleRowsEnumeration := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext 2) :=
    internalSetNativeContext_function_definable 2
  let : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![0, 1, 3] : Fin 3 → Fin 4) p) :=
    internalSetBoundedPrefixSubst_function_definable (![0, 1, 3] : Fin 3 → Fin 4)
  unfold internalSetTripleRowsEnumeration
  exact Language.DefinableFunction₄.comp (F := internalSetPairRowsEnumeration)
    (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₄.comp (F := internalSetPairComponentsEnumeration)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext 2) (.projection 1))
      (.const _)
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![0, 1, 3] : Fin 3 → Fin 4) p)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalSetTripleRowsEnumeration_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 3 n) p) :
    IsInternalBoundedFormula X n (internalSetTripleRowsEnumeration X n t p) := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,
        internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  have hBody := internalSetBoundedPrefixSubst_bounded (![0, 1, 3] : Fin 3 → Fin 4) ht.1 hp
  exact internalSetPairRowsEnumeration_bounded ht
    (internalSetPairComponentsEnumeration_bounded hz hBody)

private theorem relational_pair_components_mem {M x y : V}
    (hM : IsTransitive M) (hxy : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hd : doubleton x y ∈ (⟨x, y⟩ₖ : V) := by simp [kpair, ← pair_eq_doubleton]
  have hD := hM.transitive _ hxy _ hd
  exact ⟨hM.transitive _ hD _ (by simp), hM.transitive _ hD _ (by simp)⟩

theorem eval_internalSetTripleRowsEnumeration {M X n ε v t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 3 n) p)
    (hM : IsTransitive M) (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetTripleRowsEnumeration X n t p) ↔
      ∃ x ∈ M, ∃ y ∈ M, ∃ z ∈ M,
        (⟨⟨x, y⟩ₖ, z⟩ₖ : V) ∈ internalSetTermValue ε v t ∧
          InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y, z] v) p := by
  have hz : IsInternalSetTerm X (internalSetNativeContext 2 n) (internalSetBvar (0 : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 2,
        internalSetNativeContext_prefixIndex ht.1 (0 : Fin 2)⟩
  let r := internalSetBoundedPrefixSubst X n (![0, 1, 3] : Fin 3 → Fin 4) p
  have hr := internalSetBoundedPrefixSubst_bounded (![0, 1, 3] : Fin 3 → Fin 4) ht.1 hp
  have hs := internalSetPairComponentsEnumeration_bounded hz hr
  have heBody (x y u z : V) (hx : x ∈ M) (hy : y ∈ M) (hu : u ∈ M) (hzM : z ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (internalSetNativeContext 2 n) ![x, y]
          (internalAssignmentPrefix M n ![u, z] v)) r ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y, z] v) p := by
    have hW : ∀ i : Fin 4, (![x, y, u, z] : Fin 4 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))))
    have h := internalSetEval_boundedPrefixSubst (![0, 1, 3] : Fin 3 → Fin 4)
      hp.formula hε hv hW
    have he : (fun i : Fin 3 ↦ (![x, y, u, z] : Fin 4 → V) ((![0, 1, 3] : Fin 3 → Fin 4) i)) =
        (![x, y, z] : Fin 3 → V) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl
        (fun l ↦ Fin.cases rfl (fun a ↦ Fin.elim0 a) l) j) i
    rw [he] at h
    simpa only [internalAssignmentPrefix, internalSetNativeContext,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using h
  have heComponents (u z : V) (hu : u ∈ M) (hzM : z ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![u, z] v)
        (internalSetPairComponentsEnumeration X (internalSetNativeContext 2 n)
          (internalSetBvar (0 : V)) r) ↔
      ∃ x ∈ M, ∃ y ∈ M, u = ⟨x, y⟩ₖ ∧
        InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y, z] v) p := by
    have hW : ∀ i : Fin 2, (![u, z] : Fin 2 → V) i ∈ M :=
      Fin.cases hu (Fin.cases hzM (fun i ↦ Fin.elim0 i))
    rw [eval_internalSetPairComponentsEnumeration hz hr hM hε
      (internalAssignmentPrefix_valid hv hW), internalSetTermValue_bvar]
    have hZero := internalAssignmentPrefix_value hv hW (0 : Fin 2)
    change (internalAssignmentPrefix M n ![u, z] v) ‘ (0 : V) = u at hZero
    rw [hZero]
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    apply exists_congr
    intro y
    apply and_congr_right
    intro hy
    exact and_congr Iff.rfl (heBody x y u z hx hy hu hzM)
  unfold internalSetTripleRowsEnumeration
  rw [eval_internalSetPairRowsEnumeration ht hs hM hε hv]
  constructor
  · rintro ⟨u, hu, z, hzM, huz, hBody⟩
    obtain ⟨x, hx, y, hy, hU, hpa⟩ := (heComponents u z hu hzM).mp hBody
    exact ⟨x, hx, y, hy, z, hzM, hU ▸ huz, hpa⟩
  · rintro ⟨x, hx, y, hy, z, hzM, hxyz, hpa⟩
    have hu := (relational_pair_components_mem hM
      (hM.transitive _ (ht.value_mem hε hv) _ hxyz)).1
    exact ⟨⟨x, y⟩ₖ, hu, z, hzM, hxyz,
      (heComponents ⟨x, y⟩ₖ z hu hzM).mpr ⟨x, hx, y, hy, rfl, hpa⟩⟩

/-- Deterministic enumeration of two input coordinates. The binder order
is reindexed so the precompiled body uniformly sees [x, y], like pair rows.
No pair-output body is implicitly compiled or selected. -/
noncomputable def internalGodelProductRowsEnumeration (X n t p : V) : V :=
  internalSetMembershipBex (t ‘ (0 : V))
    (internalSetMembershipBex (internalSetTermShift (t ‘ (1 : V)))
      (internalSetBoundedPrefixSubst X n (![1, 0] : Fin 2 → Fin 2) p))

instance internalGodelProductRowsEnumeration.definable :
    ℒₛₑₜ-function₄[V] internalGodelProductRowsEnumeration := by
  let : ℒₛₑₜ-function₃[V]
      (fun X n p ↦ internalSetBoundedPrefixSubst X n (![1, 0] : Fin 2 → Fin 2) p) :=
    internalSetBoundedPrefixSubst_function_definable (![1, 0] : Fin 2 → Fin 2)
  unfold internalGodelProductRowsEnumeration
  exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
    (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (0 : V)))
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
      (Language.DefinableFunction₁.comp (F := internalSetTermShift)
        (Language.DefinableFunction₂.comp (F := value) (.projection 2) (.const (1 : V))))
      (Language.DefinableFunction₃.comp
        (F := fun X n p ↦ internalSetBoundedPrefixSubst X n (![1, 0] : Fin 2 → Fin 2) p)
        (.projection 0) (.projection 1) (.projection 3)))

theorem internalGodelProductRowsEnumeration_bounded {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    IsInternalBoundedFormula X n (internalGodelProductRowsEnumeration X n t p) := by
  have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hBody := internalSetBoundedPrefixSubst_bounded (![1, 0] : Fin 2 → Fin 2) ht0.1 hp
  exact (hBody.bex ht1.shift).bex ht0

theorem eval_internalGodelProductRowsEnumeration {M X n ε v t p : V}
    (ht : t ∈ internalSetTerms X n ^ (2 : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalGodelProductRowsEnumeration X n t p) ↔
      ∃ x ∈ M, x ∈ (internalSetSubstitutionValues M ε v t) ‘ (0 : V) ∧
        ∃ y ∈ M, y ∈ (internalSetSubstitutionValues M ε v t) ‘ (1 : V) ∧
          InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p := by
  have ht0 : IsInternalSetTerm X n (t ‘ (0 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (0 : V) ∈ (2 : V))))
  have ht1 : IsInternalSetTerm X n (t ‘ (1 : V)) := mem_internalSetTerms.mp
    (range_subset_of_mem_function ht _ (value_mem_range ht (by simp : (1 : V) ∈ (2 : V))))
  have hBody := internalSetBoundedPrefixSubst_bounded (![1, 0] : Fin 2 → Fin 2) ht0.1 hp
  have hInner := hBody.bex ht1.shift
  unfold internalGodelProductRowsEnumeration
  rw [internalSetSubstitutionValues_value ht hε hv (by simp : (0 : V) ∈ (2 : V)),
    internalSetSubstitutionValues_value ht hε hv (by simp : (1 : V) ∈ (2 : V)),
    internalSetEval_membershipBex hv ht0 hInner.formula]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  apply and_congr_right
  intro _hxt
  rw [internalSetEval_membershipBex (hv.prepend hx) ht1.shift hBody.formula,
    internalSetTermValue_shift ht1 hv hx]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  apply and_congr_right
  intro _hyt
  have hW : ∀ i : Fin 2, (![y, x] : Fin 2 → V) i ∈ M :=
    Fin.cases hy (Fin.cases hx (fun i ↦ Fin.elim0 i))
  have h := internalSetEval_boundedPrefixSubst (![1, 0] : Fin 2 → Fin 2) hp.formula hε hv hW
  have he : (fun i : Fin 2 ↦ (![y, x] : Fin 2 → V) ((![1, 0] : Fin 2 → Fin 2) i)) =
      (![x, y] : Fin 2 → V) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) j) i
  rw [he] at h
  simpa only [internalAssignmentPrefix, internalSetNativeContext,
    Matrix.cons_val_zero, Matrix.cons_val_succ] using h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicEnumeration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Correctness of one explicitly supplied native element-enumeration
compiler. The compiler is data, not a choice of a formula satisfying a
semantic specification. Its first-order zdef is a separate
hypothesis wherever it is needed. -/
structure IsInternalSetDeterministicEnumerator (k : V) (F : V → V)
    (E : V → V → V → V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  bounded : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    IsInternalBoundedFormula X n (E X n t p)
  eval : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∀ {M ε v : V}, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      (InternalSetEval M X ε v (E X n t p) ↔
        ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
          InternalSetEval M X ε (assignmentPrepend M n a v) p)

/-- Universal enumeration is a fixed native negation template. -/
noncomputable def internalSetEnumeratorBall (E : V → V → V → V → V)
    (X n t p : V) : V :=
  internalSetNeg (E X n t (internalSetNeg p))

/-- Membership is enumeration with the fixed equality body comparing
the shifted supplied term with the new bound variable. -/
noncomputable def internalSetEnumeratorMem (E : V → V → V → V → V)
    (X n z t : V) : V :=
  E X n t (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V)))

/-- No correctness or zdef assumption on F is hidden here. -/
instance internalSetEnumeratorBall.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetEnumeratorBall E) :=
  Language.DefinableFunction₁.comp (F := internalSetNeg)
    (Language.DefinableFunction₄.comp (F := E)
      (.projection 0) (.projection 1) (.projection 2)
      (Language.DefinableFunction₁.comp (F := internalSetNeg) (.projection 3)))

instance internalSetEnumeratorMem.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetEnumeratorMem E) :=
  Language.DefinableFunction₄.comp (F := E)
    (.projection 0) (.projection 1) (.projection 3)
    (Language.DefinableFunction₃.comp (F := internalSetRel)
      (.const (0 : V))
      (Language.DefinableFunction₁.comp (F := internalSetTermShift) (.projection 2))
      (.const (internalSetBvar (0 : V))))

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

private theorem bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

theorem ball_bounded (P : IsInternalSetDeterministicEnumerator k F E)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetEnumeratorBall E X n t p) :=
  (P.bounded ht hp.neg).neg

theorem ball_eval (P : IsInternalSetDeterministicEnumerator k F E)
    {M X n t p ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorBall E X n t p) ↔
      ∀ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) →
        InternalSetEval M X ε (assignmentPrepend M n a v) p := by
  unfold internalSetEnumeratorBall
  rw [internalSetEval_neg hv (P.bounded ht hp.neg).formula,
    P.eval ht hp.neg hM hC hε hv]
  constructor
  · intro h a ha hF
    by_contra hNot
    exact h ⟨a, ha, hF, (internalSetEval_neg (hv.prepend ha) hp.formula).mpr hNot⟩
  · rintro h ⟨a, ha, hF, hNot⟩
    exact (internalSetEval_neg (hv.prepend ha) hp.formula).mp hNot (h a ha hF)

theorem mem_bounded (P : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorMem E X n z t) :=
  P.bounded ht (.rel (by simp) hz.shift (bound_zero hz.1))

theorem mem_eval (P : IsInternalSetDeterministicEnumerator k F E)
    {M X n z t ε v : V}
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorMem E X n z t) ↔
      internalSetTermValue ε v z ∈ F (internalSetSubstitutionValues M ε v t) := by
  have h0 := bound_zero (X := X) hz.1
  have hp : IsInternalBoundedFormula X (succ n)
      (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) :=
    .rel (by simp) hz.shift h0
  unfold internalSetEnumeratorMem
  rw [P.eval ht hp hM hC hε hv]
  have hEq (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v)
        (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) ↔
        internalSetTermValue ε v z = a := by
    rw [internalSetEval_rel (hv.prepend ha) (by simp) hz.shift h0,
      internalSetAtomicTruth_eq, internalSetTermValue_shift hz hv ha,
      internalSetTermValue_bvar, assignmentPrepend_zero hv ha]
  constructor
  · rintro ⟨a, ha, hF, hpa⟩
    exact (hEq a ha).mp hpa ▸ hF
  · intro hF
    have hzM := hz.value_mem hε hv
    exact ⟨_, hzM, hF, (hEq _ hzM).mpr rfl⟩

/-- Forgetting the explicit compiler recovers the earlier semantic
presentation, without selecting or changing any syntax. -/
theorem presentation (P : IsInternalSetDeterministicEnumerator k F E) :
    InternalSetBoundedOperationPresentation k F := by
  apply InternalSetBoundedOperationPresentation.of_bex P.value_mem
  intro X n t p ht hp
  refine ⟨E X n t p, P.bounded ht hp, ?_⟩
  intro M ε v hM hC hε hv
  exact P.eval ht hp hM hC hε hv

end IsInternalSetDeterministicEnumerator

/-- The five basic deterministic templates realize their actual operations.
Only closure uses the older presentation; no syntax is extracted from it. -/
theorem internalGodelDoubletonEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ doubleton (w ‘ (0 : V)) (w ‘ (1 : V)))
      internalGodelDoubletonEnumeration := by
  refine ⟨internalGodelDoubletonPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    exact internalGodelDoubletonEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDoubletonEnumeration hM ht hp hε hv

theorem internalGodelDiffEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) \ (w ‘ (1 : V))) internalGodelDiffEnumeration := by
  refine ⟨internalGodelDiffPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    exact internalGodelDiffEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDiffEnumeration hM ht hp hε hv

theorem internalGodelInterEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (2 : V)
      (fun w ↦ (w ‘ (0 : V)) ∩ (w ‘ (1 : V))) internalGodelInterEnumeration := by
  refine ⟨internalGodelInterPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    exact internalGodelInterEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelInterEnumeration hM ht hp hε hv

theorem internalGodelSUnionEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ ⋃ˢ (w ‘ (0 : V))) internalGodelSUnionEnumeration := by
  refine ⟨internalGodelSUnionPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    exact internalGodelSUnionEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelSUnionEnumeration hM ht hp hε hv

theorem internalGodelDomainEnumeration_deterministic :
    IsInternalSetDeterministicEnumerator (1 : V)
      (fun w ↦ domain (w ‘ (0 : V))) internalGodelDomainEnumeration := by
  refine ⟨internalGodelDomainPresentation.value_mem, ?_, ?_⟩
  · intro X n t p ht hp
    exact internalGodelDomainEnumeration_bounded ht hp
  · intro X n t p ht hp M ε v hM _hC hε hv
    exact eval_internalGodelDomainEnumeration hM ht hp hε hv

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicOperationGraph -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A deterministic full equality graph built from element enumeration.
Both inclusions are tested; no semantic witness is selected as syntax. -/
noncomputable def internalSetEnumeratorGraph (E : V → V → V → V → V)
    (X n z t : V) : V :=
  internalSetAnd
    (internalSetMembershipBall z
      (internalSetEnumeratorMem E X (succ n) (internalSetBvar (0 : V))
        (internalSetShiftMap X n t)))
    (internalSetNeg
      (E X n t (internalSetNRel (1 : V) (internalSetBvar (0 : V))
        (internalSetTermShift z))))

instance internalSetEnumeratorGraph.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] : ℒₛₑₜ-function₄[V] (internalSetEnumeratorGraph E) := by
  exact Language.DefinableFunction₂.comp (F := internalSetAnd)
    (Language.DefinableFunction₂.comp (F := internalSetMembershipBall) (.projection 2)
      (Language.DefinableFunction₄.comp (F := internalSetEnumeratorMem E)
        (.projection 0)
        (Language.DefinableFunction₁.comp (F := succ) (.projection 1))
        (.const (internalSetBvar (0 : V)))
        (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
          (.projection 0) (.projection 1) (.projection 3))))
    (Language.DefinableFunction₁.comp (F := internalSetNeg)
      (Language.DefinableFunction₄.comp (F := E)
        (.projection 0) (.projection 1) (.projection 3)
        (Language.DefinableFunction₃.comp (F := internalSetNRel)
          (.const (1 : V)) (.const (internalSetBvar (0 : V)))
          (Language.DefinableFunction₁.comp (F := internalSetTermShift) (.projection 2)))))

private theorem graph_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

theorem graph_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorGraph E X n z t) := by
  have h0 := graph_bound_zero (X := X) hz.1
  have hA := hE.mem_bounded h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  exact (hA.ball hz).and (hE.bounded ht hN).neg

/-- Actual ambient-set equality, not equality of traces on the carrier.
Transitivity and value closure are used for both ambient inclusions. -/
theorem graph_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t M ε v : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetEnumeratorGraph E X n z t) ↔
      internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t) := by
  have h0 := graph_bound_zero (X := X) hz.1
  have hA := hE.mem_bounded h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  have hB := hE.bounded ht hN
  unfold internalSetEnumeratorGraph
  rw [internalSetEval_and hv (hA.ball hz).formula hB.formula.neg,
    internalSetEval_membershipBall hv hz hA.formula,
    internalSetEval_neg hv hB.formula, hE.eval ht hN hM hC hε hv]
  have hLeft (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetEnumeratorMem E X (succ n) (internalSetBvar (0 : V))
          (internalSetShiftMap X n t)) ↔
        x ∈ F (internalSetSubstitutionValues M ε v t) := by
    rw [hE.mem_eval h0 (internalSetShiftMap_mem_function ht) hM hC hε (hv.prepend hx),
      internalSetTermValue_bvar, assignmentPrepend_zero hv hx,
      internalSetSubstitutionValues_shiftMap ht hε hv hx]
  have hRight (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) ↔
        x ∉ internalSetTermValue ε v z := by
    rw [internalSetEval_nrel (hv.prepend hx) (by simp) h0 hz.shift,
      internalSetAtomicTruth_mem, internalSetTermValue_bvar,
      assignmentPrepend_zero hv hx, internalSetTermValue_shift hz hv hx]
  have hzM := hz.value_mem hε hv
  have hFM := hE.value_mem M _ hM hC (internalSetSubstitutionValues_mem_function ht hε hv)
  constructor
  · rintro ⟨hSubset, hNoCounterexample⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      have hxM := hM.transitive _ hzM _ hx
      exact (hLeft x hxM).mp (hSubset x hxM hx)
    · intro hx
      have hxM := hM.transitive _ hFM _ hx
      by_contra hn
      exact hNoCounterexample ⟨x, hxM, hx, (hRight x hxM).mpr hn⟩
  · intro he
    constructor
    · intro x hxM hx
      exact (hLeft x hxM).mpr (he ▸ hx)
    · rintro ⟨x, hxM, hx, hNot⟩
      exact (hRight x hxM).mp hNot (he.symm ▸ hx)

/-- Grammar alone yields actual HF output from pointwise HF free names.
This does not assert existence of a bounded production checker for E. -/
theorem graph_mem_cumulativeHierarchy_omega (hE : IsInternalSetDeterministicEnumerator k F E)
    {X n z t : V}
    (hz : IsInternalSetTerm X n z) (ht : t ∈ internalSetTerms X n ^ k)
    (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorGraph E X n z t ∈ cumulativeHierarchy (ω : V) :=
  (hE.graph_bounded hz ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hX

end IsInternalSetDeterministicEnumerator
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicAtomicElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
/-- A total finite syntax program for eliminating an operation-valued free
name from a positive native atom. The supplied enumerator is used literally;
no semantic witness is selected. A nonzero malformed relation tag takes the
membership branch when a hole is present; correctness is asserted only for
the two valid relation tags. -/
noncomputable def internalSetEnumeratorAtom (E : V → V → V → V → V)
    (s X n r z u t : V) : V :=
  if z = internalSetFvar s then
    if u = internalSetFvar s then
      if r = (0 : V) then internalSetVerum else internalSetFalsum
    else if r = (0 : V) then internalSetEnumeratorGraph E X n u t
    else internalSetMembershipBex u
      (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
        (internalSetShiftMap X n t))
  else if u = internalSetFvar s then
    if r = (0 : V) then internalSetEnumeratorGraph E X n z t
    else internalSetEnumeratorMem E X n z t
  else internalSetRel r z u

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem enumeratorAtom_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  classical
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

/-- Definability is obtained by explicit composition of the finite syntax
program with the supplied definable enumerator, not from its semantics. -/
instance internalSetEnumeratorAtom.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 7 → V ↦ internalSetEnumeratorAtom E
        (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) := by
  unfold internalSetEnumeratorAtom
  apply enumeratorAtom_definable_if
    (Language.DefinableRel.comp (P := Eq) (.projection 4)
      (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
  · apply enumeratorAtom_definable_if
      (Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
    · exact enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
        (.const _) (.const _)
    · apply enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
      · exact Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
          (.projection 1) (.projection 2) (.projection 5) (.projection 6)
      · exact Language.DefinableFunction₂.comp (F := internalSetMembershipBex)
          (.projection 5)
          (Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
            (.projection 1)
            (Language.DefinableFunction₁.comp (F := succ) (.projection 2))
            (.const _)
            (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
              (.projection 1) (.projection 2) (.projection 6)))
  · apply enumeratorAtom_definable_if
      (Language.DefinableRel.comp (P := Eq) (.projection 5)
        (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0)))
    · exact enumeratorAtom_definable_if
        (Language.DefinableRel.comp (P := Eq) (.projection 3) (.const 0))
        (Language.DefinableFunction₄.comp (F := internalSetEnumeratorGraph E)
          (.projection 1) (.projection 2) (.projection 4) (.projection 6))
        (Language.DefinableFunction₄.comp (F := internalSetEnumeratorMem E)
          (.projection 1) (.projection 2) (.projection 4) (.projection 6))
    · exact Language.DefinableFunction₃.comp (F := internalSetRel)
        (.projection 3) (.projection 4) (.projection 5)

private theorem enumeratorAtom_term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1, ?_⟩
  rcases hz.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem enumeratorAtom_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

/-- Native bounded syntax follows from the explicit enumerator contract. -/
theorem atom_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorAtom E s X n r z u t) := by
  by_cases hzS : z = internalSetFvar s
  · by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom, ite_eq_left hzS, ite_eq_left huS,
        ite_eq_left hr0] using
          (IsInternalBoundedFormula.verum (X := X) hz.1)
      · simpa only [internalSetEnumeratorAtom, ite_eq_left hzS, ite_eq_left huS,
        ite_eq_right hr0] using
          (IsInternalBoundedFormula.falsum (X := X) hz.1)
    · have hu' := enumeratorAtom_term_without_hole hu huS
      by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom, ite_eq_left hzS, ite_eq_right huS,
        ite_eq_left hr0] using
          hE.graph_bounded hu' ht
      · simpa only [internalSetEnumeratorAtom, ite_eq_left hzS, ite_eq_right huS,
        ite_eq_right hr0] using
          (hE.graph_bounded (enumeratorAtom_bound_zero (X := X) hz.1)
            (internalSetShiftMap_mem_function ht)).bex hu'
  · have hz' := enumeratorAtom_term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · by_cases hr0 : r = (0 : V)
      · simpa only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_eq_left huS,
        ite_eq_left hr0] using
          hE.graph_bounded hz' ht
      · simpa only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_eq_left huS,
        ite_eq_right hr0] using
          hE.mem_bounded hz' ht
    · simpa only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_eq_right huS] using
        IsInternalBoundedFormula.rel hr hz' (enumeratorAtom_term_without_hole hu huS)

/-- Exact atomic truth with the operation value at the distinguished
free name. The source assignment remains raw, as in native free-hole
elimination; only its hole value and ordinary-name agreement are used. -/
theorem atom_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t M ε η v : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetEnumeratorAtom E s X n r z u t) ↔
      InternalSetAtomicTruth η v r z u := by
  by_cases hzS : z = internalSetFvar s
  · subst z
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom, ite_true]
        rw [internalSetAtomicTruth_eq]
        exact iff_of_true (internalSetEval_verum hv) rfl
      · simp only [internalSetEnumeratorAtom, ite_true, one_ne_zero, ite_false]
        rw [internalSetAtomicTruth_mem]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl _)
    · have hu' := enumeratorAtom_term_without_hole hu huS
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom, ite_true, ite_eq_right huS]
        rw [hE.graph_eval hu' ht hM hC hε hv, internalSetAtomicTruth_eq,
          internalSetTermValue_fvar, hHole, hu'.value_eq_of_free_agree (v := v) hAgree]
        exact eq_comm
      · simp only [internalSetEnumeratorAtom, ite_true, ite_eq_right huS, one_ne_zero, ite_false]
        have h0 := enumeratorAtom_bound_zero (X := X) hu'.1
        have hGraph := hE.graph_bounded h0 (internalSetShiftMap_mem_function ht)
        rw [internalSetEval_membershipBex hv hu' hGraph.formula,
          internalSetAtomicTruth_mem, internalSetTermValue_fvar, hHole,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        have he (a : V) (ha : a ∈ M) :
            InternalSetEval M X ε (assignmentPrepend M n a v)
              (internalSetEnumeratorGraph E X (succ n) (internalSetBvar (0 : V))
                (internalSetShiftMap X n t)) ↔
              a = F (internalSetSubstitutionValues M ε v t) := by
          rw [hE.graph_eval h0 (internalSetShiftMap_mem_function ht)
              hM hC hε (hv.prepend ha), internalSetTermValue_bvar,
            assignmentPrepend_zero hv ha, internalSetSubstitutionValues_shiftMap ht hε hv ha]
        constructor
        · rintro ⟨a, ha, hau, hq⟩
          exact (he a ha).mp hq ▸ hau
        · intro hF
          have hFM := hE.value_mem M _ hM hC
            (internalSetSubstitutionValues_mem_function ht hε hv)
          exact ⟨_, hFM, hF, (he _ hFM).mpr rfl⟩
  · have hz' := enumeratorAtom_term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · simp only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_true]
        rw [hE.graph_eval hz' ht hM hC hε hv, internalSetAtomicTruth_eq,
          internalSetTermValue_fvar, hHole, hz'.value_eq_of_free_agree (v := v) hAgree]
      · simp only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_true, one_ne_zero, ite_false]
        rw [hE.mem_eval hz' ht hM hC hε hv, internalSetAtomicTruth_mem,
          internalSetTermValue_fvar, hHole, hz'.value_eq_of_free_agree (v := v) hAgree]
    · have hu' := enumeratorAtom_term_without_hole hu huS
      simp only [internalSetEnumeratorAtom, ite_eq_right hzS, ite_eq_right huS]
      rw [internalSetEval_rel hv hr hz' hu']
      unfold InternalSetAtomicTruth
      rw [hz'.value_eq_of_free_agree (v := v) hAgree,
        hu'.value_eq_of_free_agree (v := v) hAgree]

/-- Typed output syntax is HF when ordinary free-name codes are HF.
This is a code bound, not a finite production-checker certificate. -/
theorem atom_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (hE.atom_bounded hr hz hu ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

end IsInternalSetDeterministicEnumerator

/-- Negative atoms use explicit native NNF negation of the deterministic
positive program. This is not a choice of a semantically equivalent code. -/
noncomputable def internalSetEnumeratorNAtom (E : V → V → V → V → V)
    (s X n r z u t : V) : V :=
  internalSetNeg (internalSetEnumeratorAtom E s X n r z u t)

instance internalSetEnumeratorNAtom.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 7 → V ↦ internalSetEnumeratorNAtom E
        (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) :=
  Language.DefinableFunction₁.comp (F := internalSetNeg) (internalSetEnumeratorAtom.definable E)

namespace IsInternalSetDeterministicEnumerator
variable {k : V} {F : V → V} {E : V → V → V → V → V}

theorem natom_bounded (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetEnumeratorNAtom E s X n r z u t) :=
  (hE.atom_bounded hr hz hu ht).neg

theorem natom_eval (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t M ε η v : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetEnumeratorNAtom E s X n r z u t) ↔
      ¬ InternalSetAtomicTruth η v r z u := by
  rw [internalSetEnumeratorNAtom, internalSetEval_neg hv (hE.atom_bounded hr hz hu ht).formula]
  exact not_congr (hE.atom_eval hr hz hu ht hM hC hε hv hHole hAgree)

/-- The negative output has the same pointwise-free-name HF bound;
no bounded production checker is asserted here. -/
theorem natom_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetEnumeratorNAtom E s X n r z u t ∈ cumulativeHierarchy (ω : V) :=
  (hE.natom_bounded hr hz hu ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

/-- The chosen output is an actual instance of the existing native
free-hole elimination contract for a positive atom. -/
theorem atom_eliminates (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetRel r z u)
      (internalSetEnumeratorAtom E s X n r z u t) := by
  refine ⟨hE.atom_bounded hr hz hu ht, ?_⟩
  intro M ε η v hM hC hε hv hHole hAgree
  rw [internalSetEval_rel hv hr hz hu]
  exact hE.atom_eval hr hz hu ht hM hC hε hv hHole hAgree

/-- The same literal compiler bridge for a negative atom. -/
theorem natom_eliminates (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t (internalSetNRel r z u)
      (internalSetEnumeratorNAtom E s X n r z u t) := by
  refine ⟨hE.natom_bounded hr hz hu ht, ?_⟩
  intro M ε η v hM hC hε hv hHole hAgree
  rw [internalSetEval_nrel hv hr hz hu]
  exact hE.natom_eval hr hz hu ht hM hC hε hv hHole hAgree

end IsInternalSetDeterministicEnumerator
end
end FFL.FirstOrder.SetTheory
