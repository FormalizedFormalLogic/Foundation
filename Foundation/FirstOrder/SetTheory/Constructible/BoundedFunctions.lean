module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Tait

/-!
# Internal Bounded Function Certificates and Fixed Syntax Definability

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBoundedFormulaInstantiation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Instantiate a fixed bounded formula by arbitrary native terms. Only
the template is external; the target arity and all terms remain native. -/
noncomputable def internalSetBoundedInstantiateFormula {k : ℕ}
    (X n : V) (φ : Semisentence ℒₛₑₜ k) (t : Fin k → V) : V :=
  internalSetSubst X n (quoteInternalAssignment (internalSetTerms X n) t)
    (∅ : V) (SetSyntaxQuotation.quoteSetSemisentence φ)

theorem internalSetBoundedInstantiateFormula_bounded {k : ℕ}
    {X n : V} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (hn : n ∈ (ω : V)) (ht : ∀ i, IsInternalSetTerm X n (t i)) :
    IsInternalBoundedFormula X n (internalSetBoundedInstantiateFormula X n φ t) :=
  (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).subst hn
    (quoteInternalAssignment_valid t (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
    (IsInternalAssignment.empty (internalSetTerms X n)).2

theorem internalSetSubstitutionValues_quoteTerms {k : ℕ} {A X n ε v : V}
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    internalSetSubstitutionValues A ε v (quoteInternalAssignment (internalSetTerms X n) t) =
      quoteInternalAssignment A (fun i ↦ internalSetTermValue ε v (t i)) := by
  have hb := (quoteInternalAssignment_valid t
    (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
  have he : ∀ i, internalSetTermValue ε v (t i) ∈ A := fun i ↦ (ht i).value_mem hε hv
  apply (internalSetSubstitutionValues_assignment (ofNat_mem_ω k) hb hε hv).ext_fin
    (quoteInternalAssignment_valid _ he)
  intro i
  rw [internalSetSubstitutionValues_value hb hε hv
    ((mem_natCast_iff_exists_fin k _).mpr ⟨i, rfl⟩),
    quoteInternalAssignment_value_fin t (fun i ↦ mem_internalSetTerms.mpr (ht i)) i,
    quoteInternalAssignment_value_fin _ he i]

/-- Exact evaluation of a fixed template in any set carrier, including
the empty carrier when the assignment premises can be met. -/
theorem internalSetEval_boundedInstantiateFormula_set {k : ℕ}
    {A X n ε v : V} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateFormula X n φ t) ↔
      evalInSet A (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ := by
  have hb := (quoteInternalAssignment_valid t
    (fun i ↦ mem_internalSetTerms.mpr (ht i))).2
  have hf := (IsInternalAssignment.empty (internalSetTerms X n)).2
  have hp := (isInternalBoundedFormula_quoteSetSemisentence hφ (∅ : V)).formula
  rw [internalSetBoundedInstantiateFormula, internalSetEval_subst hp hv.1 hb hf hε hv,
    internalSetSubstitutionValues_empty, internalSetSubstitutionValues_quoteTerms ht hε hv]
  exact internalSetEval_quoteSetSemisentence_iff A φ _ (fun i ↦ (ht i).value_mem hε hv)

/-- A bounded fixed template instantiated at arbitrary native terms has
its ambient meaning over a transitive set. No ambient truth predicate for
arbitrary native formulas is asserted. -/
theorem internalSetEval_boundedInstantiateFormula {k : ℕ}
    {A X n ε v : V} (hA : IsTransitive A)
    {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ)
    {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X n (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateFormula X n φ t) ↔
      Semiformula.Eval (M := V) (fun i ↦ internalSetTermValue ε v (t i)) Empty.elim φ :=
  (internalSetEval_boundedInstantiateFormula_set hφ ht hε hv).trans
    (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb) _ Empty.elim
      (fun i ↦ (ht i).value_mem hε hv) (fun i ↦ Empty.elim i))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedNativeLifts -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Substitute one native term for the distinguished first bound variable,
leaving the arbitrary native tail and free context unchanged. -/
noncomputable def internalSetBoundedInstantiateBody (X n t p : V) : V :=
  internalSetSubst X n
    (internalSetTermCons X n n t (internalSetBoundIdentity n))
    (internalSetFreeIdentity X) p

theorem internalSetBoundedInstantiateBody_bounded {X n t p : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetBoundedInstantiateBody X n t p) :=
  hp.subst ht.1
    (internalSetTermCons_mem_function ht.1 (internalSetBoundIdentity_mem_function ht.1) ht)
    (internalSetFreeIdentity_mem_function ht.1)

theorem internalSetBoundedInstantiateBody_formula {X n t p : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalSetFormula X (succ n) p) :
    IsInternalSetFormula X n (internalSetBoundedInstantiateBody X n t p) :=
  hp.subst ht.1
    (internalSetTermCons_mem_function ht.1 (internalSetBoundIdentity_mem_function ht.1) ht)
    (internalSetFreeIdentity_mem_function ht.1)

theorem internalSetEval_boundedInstantiateBody {A X n t p ε v : V}
    (ht : IsInternalSetTerm X n t) (hp : IsInternalSetFormula X (succ n) p)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v) :
    InternalSetEval A X ε v (internalSetBoundedInstantiateBody X n t p) ↔
      InternalSetEval A X ε
        (assignmentPrepend A n (internalSetTermValue ε v t) v) p := by
  have hb := internalSetBoundIdentity_mem_function (X := X) ht.1
  have hc := internalSetTermCons_mem_function ht.1 hb ht
  have hf := internalSetFreeIdentity_mem_function (X := X) ht.1
  rw [internalSetBoundedInstantiateBody, internalSetEval_subst hp ht.1 hc hf hε hv,
    internalSetSubstitutionValues_freeIdentityOn hε hv,
    internalSetSubstitutionValues_termCons ht.1 hb ht hε hv,
    internalSetSubstitutionValues_boundIdentity hε hv]

/-- Enlarging the native set of free names preserves the bounded fragment.
The induction ranges over native codes and native depths. -/
theorem IsInternalBoundedFormula.mono_free {X Y n p : V}
    (hp : IsInternalBoundedFormula X n p) (hXY : X ⊆ Y) :
    IsInternalBoundedFormula Y n p := by
  refine hp.induction (fun n p ↦ IsInternalBoundedFormula Y n p) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n r t u _hn hr ht hu
    exact IsInternalBoundedFormula.rel hr (ht.mono_free hXY) (hu.mono_free hXY)
  · intro n r t u _hn hr ht hu
    exact IsInternalBoundedFormula.nrel hr (ht.mono_free hXY) (hu.mono_free hXY)
  · intro n hn
    exact IsInternalBoundedFormula.verum hn
  · intro n hn
    exact IsInternalBoundedFormula.falsum hn
  · intro n p q _hp _hq ihp ihq
    exact ihp.and ihq
  · intro n p q _hp _hq ihp ihq
    exact ihp.or ihq
  · intro n t p ht _hp ihp
    exact IsInternalBoundedFormula.ball (ht.mono_free hXY) ihp
  · intro n t p ht _hp ihp
    exact IsInternalBoundedFormula.bex (ht.mono_free hXY) ihp

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedOperationPresentation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native bounded membership and bounded element enumeration. Operation
arguments are a native finite term map, not an external list of terms.
All semantic comparisons use the same transitive, operation-closed set.
In particular neither syntax codes nor an evaluator are added to it. -/
structure InternalSetBoundedOperationPresentation (k : V) (F : V → V) : Prop where
  value_mem : ∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M
  mem : ∀ {X n z t : V}, IsInternalSetTerm X n z →
    t ∈ internalSetTerms X n ^ k →
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          internalSetTermValue ε v z ∈ F (internalSetSubstitutionValues M ε v t))
  bex : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
            InternalSetEval M X ε (assignmentPrepend M n a v) p)

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

private theorem p2_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

/-- Element enumeration already gives membership: enumerate an element
equal to the supplied term. This avoids a second primitive template. -/
theorem of_bex
    (hValue : ∀ M w : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M)
    (hBex : ∀ {X n t p : V}, t ∈ internalSetTerms X n ^ k →
      IsInternalBoundedFormula X (succ n) p →
      ∃ q, IsInternalBoundedFormula X n q ∧
        ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
          ε ∈ M ^ X → IsInternalAssignment M n v →
          (InternalSetEval M X ε v q ↔
            ∃ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) ∧
              InternalSetEval M X ε (assignmentPrepend M n a v) p)) :
    InternalSetBoundedOperationPresentation k F := by
  refine ⟨hValue, ?_, hBex⟩
  intro X n z t hz ht
  have hz0 := p2_bound_zero (X := X) hz.1
  have hBody : IsInternalBoundedFormula X (succ n)
      (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) :=
    .rel (by simp) hz.shift hz0
  obtain ⟨q, hq, hEval⟩ := hBex ht hBody
  refine ⟨q, hq, ?_⟩
  intro M ε v hM hC hε hv
  rw [hEval M ε v hM hC hε hv]
  have hEq (a : V) (ha : a ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n a v)
        (internalSetRel (0 : V) (internalSetTermShift z) (internalSetBvar (0 : V))) ↔
        internalSetTermValue ε v z = a := by
    rw [internalSetEval_rel (hv.prepend ha) (by simp) hz.shift hz0,
      internalSetAtomicTruth_eq, internalSetTermValue_shift hz hv ha,
      internalSetTermValue_bvar, assignmentPrepend_zero hv ha]
  constructor
  · rintro ⟨a, ha, hF, hpa⟩
    exact (hEq a ha).mp hpa ▸ hF
  · intro hF
    have hzM := hz.value_mem hε hv
    exact ⟨_, hzM, hF, (hEq _ hzM).mpr rfl⟩

/-- Universal element enumeration is obtained by native negation, not
by an unbounded existential graph witness. -/
theorem ball (P : InternalSetBoundedOperationPresentation k F)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          ∀ a ∈ M, a ∈ F (internalSetSubstitutionValues M ε v t) →
            InternalSetEval M X ε (assignmentPrepend M n a v) p) := by
  obtain ⟨q, hq, hEval⟩ := P.bex ht hp.neg
  refine ⟨internalSetNeg q, hq.neg, ?_⟩
  intro M ε v hM hC hε hv
  rw [internalSetEval_neg hv hq.formula, hEval M ε v hM hC hε hv]
  constructor
  · intro h a ha hF
    by_contra hNot
    exact h ⟨a, ha, hF, (internalSetEval_neg (hv.prepend ha) hp.formula).mpr hNot⟩
  · rintro h ⟨a, ha, hF, hNot⟩
    exact (internalSetEval_neg (hv.prepend ha) hp.formula).mp hNot (h a ha hF)

/-- A bounded graph is derived from bounded membership and enumeration.
Both inclusions are checked inside M; transitivity and value closure
justify their equivalence to actual equality of ambient sets. -/
theorem graph (P : InternalSetBoundedOperationPresentation k F)
    {X n z t : V} (hz : IsInternalSetTerm X n z)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M → IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          internalSetTermValue ε v z = F (internalSetSubstitutionValues M ε v t)) := by
  have h0 := p2_bound_zero (X := X) hz.1
  obtain ⟨a, ha, hEvalA⟩ := P.mem h0 (internalSetShiftMap_mem_function ht)
  have hN : IsInternalBoundedFormula X (succ n)
      (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) :=
    .nrel (by simp) h0 hz.shift
  obtain ⟨b, hb, hEvalB⟩ := P.bex ht hN
  refine ⟨internalSetAnd (internalSetMembershipBall z a) (internalSetNeg b),
    (ha.ball hz).and hb.neg, ?_⟩
  intro M ε v hM hC hε hv
  rw [internalSetEval_and hv (ha.ball hz).formula hb.formula.neg,
    internalSetEval_membershipBall hv hz ha.formula,
    internalSetEval_neg hv hb.formula, hEvalB M ε v hM hC hε hv]
  have hA (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v) a ↔
        x ∈ F (internalSetSubstitutionValues M ε v t) := by
    rw [hEvalA M ε _ hM hC hε (hv.prepend hx),
      internalSetTermValue_bvar, assignmentPrepend_zero hv hx,
      internalSetSubstitutionValues_shiftMap ht hε hv hx]
  have hB (x : V) (hx : x ∈ M) :
      InternalSetEval M X ε (assignmentPrepend M n x v)
        (internalSetNRel (1 : V) (internalSetBvar (0 : V)) (internalSetTermShift z)) ↔
        x ∉ internalSetTermValue ε v z := by
    rw [internalSetEval_nrel (hv.prepend hx) (by simp) h0 hz.shift,
      internalSetAtomicTruth_mem, internalSetTermValue_bvar,
      assignmentPrepend_zero hv hx, internalSetTermValue_shift hz hv hx]
  have hzM := hz.value_mem hε hv
  have hFM := P.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  constructor
  · rintro ⟨hLeft, hRight⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      have hxM := hM.transitive _ hzM _ hx
      exact (hA x hxM).mp (hLeft x hxM hx)
    · intro hx
      have hxM := hM.transitive _ hFM _ hx
      by_contra hn
      exact hRight ⟨x, hxM, hx, (hB x hxM).mpr hn⟩
  · intro he
    constructor
    · intro x hxM hx
      exact (hA x hxM).mpr (he ▸ hx)
    · rintro ⟨x, hxM, hx, hNot⟩
      exact (hB x hxM).mp hNot (he.symm ▸ hx)

end InternalSetBoundedOperationPresentation
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedPrefixSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Add a fixed external finite prefix to an arbitrary native context. -/
noncomputable def internalSetNativeContext : ℕ → V → V
  | 0, n => n
  | k+1, n => succ (internalSetNativeContext k n)

theorem internalSetNativeContext_mem_omega {n : V} (hn : n ∈ (ω : V)) (k : ℕ) :
    internalSetNativeContext k n ∈ (ω : V) := by
  induction k with
  | zero => exact hn
  | succ k ih => exact ω_succ_closed ih

noncomputable def internalSetNativeTermLift : ℕ → V → V
  | 0, t => t
  | k+1, t => internalSetTermShift (internalSetNativeTermLift k t)

theorem IsInternalSetTerm.nativeLift {X n t : V} (ht : IsInternalSetTerm X n t) (k : ℕ) :
    IsInternalSetTerm X (internalSetNativeContext k n) (internalSetNativeTermLift k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ih.shift

/-- An actual native assignment with a fixed finite prefix and native tail. -/
noncomputable def internalAssignmentPrefix (A n : V) : {k : ℕ} → (Fin k → V) → V → V
  | 0, _, v => v
  | k+1, w, v => assignmentPrepend A (internalSetNativeContext k n) (w 0)
      (internalAssignmentPrefix A n (fun i ↦ w i.succ) v)

theorem internalAssignmentPrefix_valid {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    IsInternalAssignment A (internalSetNativeContext k n) (internalAssignmentPrefix A n w v) := by
  induction k with
  | zero => exact hv
  | succ k ih => exact (ih (hw := fun i ↦ hw i.succ)).prepend (hw 0)

theorem internalSetTermValue_nativeLift {A X n ε v t : V}
    (ht : IsInternalSetTerm X n t) (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    internalSetTermValue ε (internalAssignmentPrefix A n w v) (internalSetNativeTermLift k t) =
      internalSetTermValue ε v t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalAssignmentPrefix, internalSetNativeTermLift,
      internalSetTermValue_shift (ht.nativeLift k)
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)]
    exact ih (hw := fun i ↦ hw i.succ)

private theorem prefix_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem prefix_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))

theorem internalSetNativeContext_prefixIndex {n : V} (hn : n ∈ (ω : V))
    {k : ℕ} (i : Fin k) : ((i.val : ℕ) : V) ∈ internalSetNativeContext k n := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => exact prefix_zero_mem_succ (internalSetNativeContext_mem_omega hn k)
    | succ i =>
      change ((i.val+1 : ℕ) : V) ∈ succ (internalSetNativeContext k n)
      rw [num_succ_def]
      exact prefix_succ_mem_succ (internalSetNativeContext_mem_omega hn k) (ih i)

theorem internalAssignmentPrefix_value {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) (i : Fin k) :
    (internalAssignmentPrefix A n w v) ‘ ((i.val : ℕ) : V) = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      exact assignmentPrepend_zero
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)
    | succ i =>
      change (assignmentPrepend A (internalSetNativeContext k n) (w 0)
        (internalAssignmentPrefix A n (fun i ↦ w i.succ) v)) ‘ ((i.val+1 : ℕ) : V) = _
      rw [num_succ_def, assignmentPrepend_succ
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)
        (internalSetNativeContext_prefixIndex hv.1 i)]
      exact ih (hw := fun i ↦ hw i.succ) i

noncomputable def internalSetNativeMapLift (X n : V) : ℕ → V → V
  | 0, b => b
  | k+1, b => internalSetShiftMap X (internalSetNativeContext k n) (internalSetNativeMapLift X n
    k b)

theorem internalSetNativeMapLift_mem_function {X n D b : V}
    (hb : b ∈ internalSetTerms X n ^ D) (k : ℕ) :
    internalSetNativeMapLift X n k b ∈ internalSetTerms X (internalSetNativeContext k n) ^ D := by
  induction k with
  | zero => exact hb
  | succ k ih => exact internalSetShiftMap_mem_function ih

theorem internalSetSubstitutionValues_nativeMapLift {A X n D ε v b : V}
    (hb : b ∈ internalSetTerms X n ^ D) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    internalSetSubstitutionValues A ε (internalAssignmentPrefix A n w v)
      (internalSetNativeMapLift X n k b) = internalSetSubstitutionValues A ε v b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalAssignmentPrefix, internalSetNativeMapLift,
      internalSetSubstitutionValues_shiftMap (internalSetNativeMapLift_mem_function hb k) hε
        (internalAssignmentPrefix_valid hv (fun i ↦ hw i.succ)) (hw 0)]
    exact ih (hw := fun i ↦ hw i.succ)

noncomputable def internalSetTermMapPrefix (X m n : V) : {k : ℕ} → (Fin k → V) → V → V
  | 0, _, b => b
  | k+1, t, b => internalSetTermCons X m (internalSetNativeContext k n) (t 0)
      (internalSetTermMapPrefix X m n (fun i ↦ t i.succ) b)

theorem internalSetTermMapPrefix_mem_function {X m n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X m (t i)) :
    internalSetTermMapPrefix X m n t b ∈ internalSetTerms X m ^ internalSetNativeContext k n := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    exact internalSetTermCons_mem_function
      (internalSetNativeContext_mem_omega hn k) (ih (ht := fun i ↦ ht i.succ)) (ht 0)

theorem internalSetSubstitutionValues_termMapPrefix {A X m n ε v b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms X m ^ n)
    {k : ℕ} {t : Fin k → V} (ht : ∀ i, IsInternalSetTerm X m (t i))
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A m v) :
    internalSetSubstitutionValues A ε v (internalSetTermMapPrefix X m n t b) =
      internalAssignmentPrefix A n (fun i ↦ internalSetTermValue ε v (t i))
        (internalSetSubstitutionValues A ε v b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [internalSetTermMapPrefix, internalAssignmentPrefix,
      internalSetSubstitutionValues_termCons (internalSetNativeContext_mem_omega hn k)
        (internalSetTermMapPrefix_mem_function hn hb (fun i ↦ ht i.succ)) (ht 0) hε hv,
      ih (ht := fun i ↦ ht i.succ)]


/-- Replace a fixed finite prefix by selected variables of another prefix;
the native tail is unchanged. This is not a restriction on native code depth. -/
noncomputable def internalSetBoundedPrefixSubst {k l : ℕ} (X n : V)
    (σ : Fin k → Fin l) (p : V) : V :=
  internalSetSubst X (internalSetNativeContext l n)
    (internalSetTermMapPrefix X (internalSetNativeContext l n) n
      (fun i ↦ internalSetBvar ((σ i).val : V))
      (internalSetNativeMapLift X n l (internalSetBoundIdentity n)))
    (internalSetFreeIdentity X) p

theorem internalSetBoundedPrefixSubst_bounded {k l : ℕ} {X n p : V}
    (σ : Fin k → Fin l) (hn : n ∈ (ω : V))
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    IsInternalBoundedFormula X (internalSetNativeContext l n)
      (internalSetBoundedPrefixSubst X n σ p) := by
  exact hp.subst (internalSetNativeContext_mem_omega hn l)
    (internalSetTermMapPrefix_mem_function hn
      (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l)
      (fun i ↦ isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn l, internalSetNativeContext_prefixIndex hn (σ i)⟩))
    (internalSetFreeIdentity_mem_function (internalSetNativeContext_mem_omega hn l))

theorem internalSetEval_boundedPrefixSubst {k l : ℕ} {A X n ε v p : V}
    (σ : Fin k → Fin l) (hp : IsInternalSetFormula X (internalSetNativeContext k n) p)
    (hε : ε ∈ A ^ X) (hv : IsInternalAssignment A n v)
    {w : Fin l → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε (internalAssignmentPrefix A n w v)
      (internalSetBoundedPrefixSubst X n σ p) ↔
    InternalSetEval A X ε (internalAssignmentPrefix A n (fun i ↦ w (σ i)) v) p := by
  have hctx := internalSetNativeContext_mem_omega hv.1 l
  have hbase := internalSetBoundIdentity_mem_function (X := X) hv.1
  have htail := internalSetNativeMapLift_mem_function hbase l
  have ht (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext l n)
      (internalSetBvar ((σ i).val : V)) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hctx, internalSetNativeContext_prefixIndex hv.1 (σ i)⟩
  have hb := internalSetTermMapPrefix_mem_function hv.1 htail ht
  have hf := internalSetFreeIdentity_mem_function (X := X) hctx
  have hv' := internalAssignmentPrefix_valid hv hw
  rw [internalSetBoundedPrefixSubst, internalSetEval_subst hp hctx hb hf hε hv',
    internalSetSubstitutionValues_freeIdentityOn hε hv',
    internalSetSubstitutionValues_termMapPrefix hv.1 htail ht hε hv',
    internalSetSubstitutionValues_nativeMapLift hbase hε hv hw,
    internalSetSubstitutionValues_boundIdentity hε hv]
  have he : (fun i : Fin k ↦ internalSetTermValue ε (internalAssignmentPrefix A n w v)
      (internalSetBvar ((σ i).val : V))) = (fun i ↦ w (σ i)) := by
    funext i
    rw [internalSetTermValue_bvar, internalAssignmentPrefix_value hv hw]
  rw [he]

/-- Insert a fixed number of new variables after the distinguished bound0. -/
noncomputable def internalSetBoundedBodyLift (k : ℕ) (X n p : V) : V :=
  internalSetBoundedPrefixSubst X n (fun _ : Fin 1 ↦ (0 : Fin (k+1))) p

theorem internalSetBoundedBodyLift_bounded {X n p : V}
    (hn : n ∈ (ω : V)) (hp : IsInternalBoundedFormula X (succ n) p) (k : ℕ) :
    IsInternalBoundedFormula X (succ (internalSetNativeContext k n))
      (internalSetBoundedBodyLift k X n p) :=
  internalSetBoundedPrefixSubst_bounded (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hn hp

theorem internalSetEval_boundedBodyLift {A X n ε v p z : V}
    (hp : IsInternalSetFormula X (succ n) p) (hε : ε ∈ A ^ X)
    (hv : IsInternalAssignment A n v) (hz : z ∈ A)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) :
    InternalSetEval A X ε
      (assignmentPrepend A (internalSetNativeContext k n) z (internalAssignmentPrefix A n w v))
      (internalSetBoundedBodyLift k X n p) ↔
    InternalSetEval A X ε (assignmentPrepend A n z v) p := by
  have hzw : ∀ i : Fin (k+1), (z :> w) i ∈ A := by
    intro i
    exact Fin.cases hz (fun j ↦ hw j) i
  exact internalSetEval_boundedPrefixSubst (fun _ : Fin 1 ↦ (0 : Fin (k+1))) hp hε hv hzw

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedFunctionCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The common carrier condition is first-order definable. Closure is
not an implicit enlargement by syntax codes or semantic data. -/
instance godelClosedCarrier_definable : ℒₛₑₜ-predicate[V]
    (fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun M : V ↦
      (∀ x ∈ M, ∀ y ∈ M, doubleton x y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ×ˢ y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, membershipRestriction x y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x \ y ∈ M) ∧
      (∀ x ∈ M, ∀ y ∈ M, x ∩ y ∈ M) ∧
      (∀ x ∈ M, ⋃ˢ x ∈ M) ∧ (∀ x ∈ M, domain x ∈ M) ∧
      (∀ x ∈ M, inverse x ∈ M) ∧ (∀ x ∈ M, tripleCycle x ∈ M) ∧
      (∀ x ∈ M, tripleSwap x ∈ M)) := by zdef
  apply hd.of_iff
  intro v
  constructor
  · intro h
    exact ⟨fun _ hx _ hy ↦ h.doubleton hx hy, fun _ hx _ hy ↦ h.prod hx hy,
      fun _ hx _ hy ↦ h.membershipRestriction hx hy, fun _ hx _ hy ↦ h.diff hx hy,
      fun _ hx _ hy ↦ h.inter hx hy, fun _ hx ↦ h.sUnion hx, fun _ hx ↦ h.domain hx,
      fun _ hx ↦ h.inverse hx, fun _ hx ↦ h.tripleCycle hx, fun _ hx ↦ h.tripleSwap hx⟩
  · rintro ⟨hd, hp, hm, hs, hi, hu, hdom, hinv, hcyc, hswap⟩
    exact ⟨fun hx hy ↦ hd _ hx _ hy, fun hx hy ↦ hp _ hx _ hy,
      fun hx hy ↦ hm _ hx _ hy, fun hx hy ↦ hs _ hx _ hy,
      fun hx hy ↦ hi _ hx _ hy, fun hx ↦ hu _ hx, fun hx ↦ hdom _ hx,
      fun hx ↦ hinv _ hx, fun hx ↦ hcyc _ hx, fun hx ↦ hswap _ hx⟩

/-- A native operation-elimination result with one distinguished free
hole. The source free assignment is raw; its hole read and agreement on
ordinary names are the exact semantic hypotheses. -/
def IsInternalSetOperationElimination (F : V → V) (s X n t p q : V) : Prop :=
  IsInternalBoundedFormula X n q ∧
    ∀ M ε η v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      η ‘ s = F (internalSetSubstitutionValues M ε v t) →
      (∀ i ∈ X, η ‘ i = ε ‘ i) →
      (InternalSetEval M X ε v q ↔ InternalSetEval M (insert s X) η v p)

instance IsInternalSetOperationElimination.definable (F : V → V)
    [ℒₛₑₜ-function₁[V] F] : Language.DefinableRel₆ ℒₛₑₜ (IsInternalSetOperationElimination F) := by
  unfold IsInternalSetOperationElimination
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (Language.DefinableFunction.projection 3)
      · apply Language.Definable.imp
        · zdef
        · apply Language.Definable.imp
          · zdef
          · apply Language.Definable.imp
            · change Language.Definable ℒₛₑₜ (fun v : Fin 10 → V ↦
                (v 1) ‘ (v 4) = F (internalSetSubstitutionValues (v 3) (v 2) (v 0) (v 7)))
              exact Language.Definable.substitution
                (f := ![(fun v : Fin 10 → V ↦ (v 1) ‘ (v 4)),
                  (fun v ↦ F (internalSetSubstitutionValues (v 3) (v 2) (v 0) (v 7)))])
                Language.Definable.eq (by
                  intro i
                  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) j) i
                  · exact Language.DefinableFunction₂.comp (F :=
                    value) (.projection 1) (.projection 4)
                  · exact Language.DefinableFunction₁.comp (F := F)
                      (Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
                        (.projection 3) (.projection 2) (.projection 0) (.projection 7)))
            · apply Language.Definable.imp
              · zdef
              · apply Language.Definable.biconditional
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction.projection 5)
                    (Language.DefinableFunction.projection 2)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 9)
                · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                    (Language.DefinableFunction.projection 3)
                    (Language.DefinableFunction₂.comp (F := insert)
                      (Language.DefinableFunction.projection 4)
                      (Language.DefinableFunction.projection 5))
                    (Language.DefinableFunction.projection 1)
                    (Language.DefinableFunction.projection 0)
                    (Language.DefinableFunction.projection 8)

private theorem term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1, ?_⟩
  rcases hz.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem p4_bound_zero {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hn, ?_⟩
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

private theorem atom (P : InternalSetBoundedOperationPresentation k F)
    {s X n r z u t : V} (hr : r ∈ (2 : V))
    (hz : IsInternalSetTerm (insert s X) n z)
    (hu : IsInternalSetTerm (insert s X) n u)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε η v : V, IsTransitive M →
        IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        η ‘ s = F (internalSetSubstitutionValues M ε v t) →
        (∀ i ∈ X, η ‘ i = ε ‘ i) →
        (InternalSetEval M X ε v q ↔ InternalSetAtomicTruth η v r z u) := by
  by_cases hzS : z = internalSetFvar s
  · subst z
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · refine ⟨internalSetVerum, .verum hz.1, ?_⟩
        intro M ε η v _hM _hC _hε hv _hHole _hAgree
        rw [internalSetAtomicTruth_eq]
        exact iff_of_true (internalSetEval_verum hv) rfl
      · refine ⟨internalSetFalsum, .falsum hz.1, ?_⟩
        intro M ε η v _hM _hC _hε _hv _hHole _hAgree
        rw [internalSetAtomicTruth_mem]
        exact iff_of_false (internalSetEval_falsum _ _ _ _) (mem_irrefl _)
    · have hu' := term_without_hole hu huS
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · obtain ⟨q, hq, hEval⟩ := P.graph hu' ht
        refine ⟨q, hq, ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv, internalSetAtomicTruth_eq,
          internalSetTermValue_fvar, hHole, hu'.value_eq_of_free_agree (v := v) hAgree]
        exact eq_comm
      · have h0 := p4_bound_zero (X := X) hu'.1
        obtain ⟨q, hq, hEval⟩ := P.graph h0 (internalSetShiftMap_mem_function ht)
        refine ⟨internalSetMembershipBex u q, hq.bex hu', ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hq.formula,
          internalSetAtomicTruth_mem, internalSetTermValue_fvar, hHole,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        have he (a : V) (ha : a ∈ M) :
            InternalSetEval M X ε (assignmentPrepend M n a v) q ↔
              a = F (internalSetSubstitutionValues M ε v t) := by
          rw [hEval M ε _ hM hC hε (hv.prepend ha), internalSetTermValue_bvar,
            assignmentPrepend_zero hv ha, internalSetSubstitutionValues_shiftMap ht hε hv ha]
        constructor
        · rintro ⟨a, ha, hau, hq⟩
          exact (he a ha).mp hq ▸ hau
        · intro hF
          have hFM := P.value_mem M _ hM hC
            (internalSetSubstitutionValues_mem_function ht hε hv)
          exact ⟨_, hFM, hF, (he _ hFM).mpr rfl⟩
  · have hz' := term_without_hole hz hzS
    by_cases huS : u = internalSetFvar s
    · subst u
      rcases (show r = (0 : V) ∨ r = (1 : V) from by
        simpa [two_def, one_def, zero_def] using hr) with rfl | rfl
      · obtain ⟨q, hq, hEval⟩ := P.graph hz' ht
        refine ⟨q, hq, ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv, internalSetAtomicTruth_eq,
          internalSetTermValue_fvar, hHole, hz'.value_eq_of_free_agree (v := v) hAgree]
      · obtain ⟨q, hq, hEval⟩ := P.mem hz' ht
        refine ⟨q, hq, ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv, internalSetAtomicTruth_mem,
          internalSetTermValue_fvar, hHole, hz'.value_eq_of_free_agree (v := v) hAgree]
    · have hu' := term_without_hole hu huS
      refine ⟨internalSetRel r z u, .rel hr hz' hu', ?_⟩
      intro M ε η v _hM _hC _hε hv _hHole hAgree
      rw [internalSetEval_rel hv hr hz' hu']
      unfold InternalSetAtomicTruth
      rw [hz'.value_eq_of_free_agree (v := v) hAgree,
        hu'.value_eq_of_free_agree (v := v) hAgree]

/-- Eliminate a distinguished native free name from every native
membership-bounded formula. This is a definable native structural
induction, not induction on quotations of external formulas. -/
theorem exists_free_elimination (P : InternalSetBoundedOperationPresentation k F)
    [ℒₛₑₜ-function₁[V] F] {s X n p : V}
    (hp : IsInternalBoundedFormula (insert s X) n p)
    {t : V} (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ q, IsInternalSetOperationElimination F s X n t p q := by
  have hAll : ∀ t ∈ internalSetTerms X n ^ k,
      ∃ q, IsInternalSetOperationElimination F s X n t p q := by
    apply hp.induction
      (fun n p ↦ ∀ t ∈ internalSetTerms X n ^ k,
        ∃ q, IsInternalSetOperationElimination F s X n t p q) (by
          apply Language.Definable.all
          apply Language.Definable.imp
          · zdef
          · apply Language.Definable.exs
            exact Language.Definable.substitution
              (f := ![(fun _ : Fin 4 → V ↦ s), (fun _ ↦ X), (fun v ↦ v 2),
                (fun v ↦ v 1), (fun v ↦ v 3), (fun v ↦ v 0)])
              (IsInternalSetOperationElimination.definable F) (by
                intro i
                refine Fin.cases (.const s) (fun i ↦ Fin.cases (.const X) (fun i ↦
                  Fin.cases (.projection 2) (fun i ↦ Fin.cases (.projection 1) (fun i ↦
                    Fin.cases (.projection 3) (fun i ↦ Fin.cases (.projection 0)
                      (fun j ↦ Fin.elim0 j) i) i) i) i) i) i))
    · intro n r z u _hn hr hz hu t ht
      obtain ⟨q, hq, hEval⟩ := P.atom hr hz hu ht
      refine ⟨q, hq, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_rel hv hr hz hu]
      exact hEval M ε η v hM hC hε hv hHole hAgree
    · intro n r z u _hn hr hz hu t ht
      obtain ⟨q, hq, hEval⟩ := P.atom hr hz hu ht
      refine ⟨internalSetNeg q, hq.neg, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_neg hv hq.formula, internalSetEval_nrel hv hr hz hu]
      exact not_congr (hEval M ε η v hM hC hε hv hHole hAgree)
    · intro n hn t _ht
      refine ⟨internalSetVerum, .verum hn, ?_⟩
      intro M ε η v _hM _hC _hε hv _hHole _hAgree
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro n hn t _ht
      refine ⟨internalSetFalsum, .falsum hn, ?_⟩
      intro M ε η v _hM _hC _hε _hv _hHole _hAgree
      exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
    · intro n p q hp hq ihp ihq t ht
      obtain ⟨a, ha⟩ := ihp t ht
      obtain ⟨b, hb⟩ := ihq t ht
      refine ⟨internalSetAnd a b, ha.1.and hb.1, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_and hv ha.1.formula hb.1.formula,
        internalSetEval_and hv hp.formula hq.formula]
      exact and_congr (ha.2 M ε η v hM hC hε hv hHole hAgree)
        (hb.2 M ε η v hM hC hε hv hHole hAgree)
    · intro n p q hp hq ihp ihq t ht
      obtain ⟨a, ha⟩ := ihp t ht
      obtain ⟨b, hb⟩ := ihq t ht
      refine ⟨internalSetOr a b, ha.1.or hb.1, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_or hv ha.1.formula hb.1.formula,
        internalSetEval_or hv hp.formula hq.formula]
      exact or_congr (ha.2 M ε η v hM hC hε hv hHole hAgree)
        (hb.2 M ε η v hM hC hε hv hHole hAgree)
    · intro n u p hu hp ih t ht
      obtain ⟨q, hq⟩ := ih (internalSetShiftMap X n t) (internalSetShiftMap_mem_function ht)
      by_cases huS : u = internalSetFvar s
      · subst u
        obtain ⟨r, hr, hEval⟩ := P.ball ht hq.1
        refine ⟨r, hr, ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,
          internalSetEval_membershipBall hv hu hp.formula,
          internalSetTermValue_fvar, hHole]
        apply forall_congr'
        intro a
        apply imp_congr_right
        intro ha
        apply imp_congr_right
        intro _hF
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
      · have hu' := term_without_hole hu huS
        refine ⟨internalSetMembershipBall u q, hq.1.ball hu', ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBall hv hu' hq.1.formula,
          internalSetEval_membershipBall hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply forall_congr'
        intro a
        apply imp_congr_right
        intro ha
        apply imp_congr_right
        intro _hU
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
    · intro n u p hu hp ih t ht
      obtain ⟨q, hq⟩ := ih (internalSetShiftMap X n t) (internalSetShiftMap_mem_function ht)
      by_cases huS : u = internalSetFvar s
      · subst u
        obtain ⟨r, hr, hEval⟩ := P.bex ht hq.1
        refine ⟨r, hr, ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hEval M ε v hM hC hε hv,
          internalSetEval_membershipBex hv hu hp.formula,
          internalSetTermValue_fvar, hHole]
        apply exists_congr
        intro a
        apply and_congr_right
        intro ha
        apply and_congr_right
        intro _hF
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
      · have hu' := term_without_hole hu huS
        refine ⟨internalSetMembershipBex u q, hq.1.bex hu', ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hq.1.formula,
          internalSetEval_membershipBex hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply exists_congr
        intro a
        apply and_congr_right
        intro ha
        apply and_congr_right
        intro _hU
        apply hq.2 M ε η _ hM hC hε (hv.prepend ha) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap ht hε hv ha]
        exact hHole
  exact hAll t ht

end InternalSetBoundedOperationPresentation
/-- The semantic contract for one actual native body transformer.
Only term values, not their syntax codes, are placed in the carrier. -/
def IsInternalSetBoundedFunctionElimination (F : V → V) (X n t p q : V) : Prop :=
  IsInternalBoundedFormula X n q ∧
    ∀ M ε v : V, IsTransitive M →
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
      ε ∈ M ^ X → IsInternalAssignment M n v →
      (InternalSetEval M X ε v q ↔
        InternalSetEval M X ε
          (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p)

/-- Full native bounded substitution for a function. Unlike a bounded
graph, this contract handles arbitrary native bodies and binder depths. -/
def IsInternalSetBoundedFunctionCertificate (k : V) (F : V → V) : Prop :=
  (∀ M w : V, IsTransitive M →
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) → w ∈ M ^ k → F w ∈ M) ∧
  ∀ X n t p : V, t ∈ internalSetTerms X n ^ k →
    IsInternalBoundedFormula X (succ n) p →
    ∃ q, IsInternalSetBoundedFunctionElimination F X n t p q

namespace InternalSetBoundedOperationPresentation
variable {k : V} {F : V → V}

/-- Bounded enumeration gives a full native substitution certificate.
The free hole is the context set X itself, fresh by Foundation. Its
temporary assignment is a graph over M, never an additional member of M. -/
theorem certificate (P : InternalSetBoundedOperationPresentation k F)
    [ℒₛₑₜ-function₁[V] F] : IsInternalSetBoundedFunctionCertificate k F := by
  classical
  refine ⟨P.value_mem, ?_⟩
  intro X n t p ht hp
  have hXY : X ⊆ insert X X := by intro i hi; simp [hi]
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
  have hHoleTerm : IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
    isInternalSetTerm_fvar_iff.mpr ⟨hn, by simp⟩
  have hp' := hp.mono_free hXY
  have hBody := internalSetBoundedInstantiateBody_bounded hHoleTerm hp'
  obtain ⟨q, hq⟩ := P.exists_free_elimination hBody ht
  refine ⟨q, hq.1, ?_⟩
  intro M ε v hM hC hε hv
  let a := F (internalSetSubstitutionValues M ε v t)
  have ha : a ∈ M := P.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  let G : V → V := fun i ↦ if i = X then a else ε ‘ i
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun z i : V ↦
        (i = X ∧ z = a) ∨ (i ≠ X ∧ z = ε ‘ i)) := by
      apply Language.Definable.or
      · apply Language.Definable.and
        · zdef
        · exact Language.Definable.substitution
            (f := ![(fun v : Fin 2 → V ↦ v 0), (fun _ ↦ a)]) Language.Definable.eq
            (by
              intro i
              exact Fin.cases (.projection 0)
                (fun j ↦ Fin.cases (.const a) (fun l ↦ Fin.elim0 l) j) i)
      · zdef
    apply hd.of_iff
    intro w
    change w 0 = G (w 1) ↔ _
    by_cases h : w 1 = X <;> simp [G, h]
  let η := classFunctionRestriction G hG (insert X X)
  have hGmem (i : V) (hi : i ∈ insert X X) : G i ∈ M := by
    rcases (show i = X ∨ i ∈ X from by simpa using hi) with rfl | hi
    · simpa only [G, ite_eq_left rfl] using ha
    · have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
      simpa only [G, ite_eq_right hne] using
        range_subset_of_mem_function hε _ (value_mem_range hε hi)
  have hη : η ∈ M ^ insert X X := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hz
      exact kpair_mem_iff.mpr ⟨hi, hGmem i hi⟩
    · intro i hi
      exact ⟨G i, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩,
        fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩
  have hηValue (i : V) (hi : i ∈ insert X X) : η ‘ i = G i :=
    value_eq_of_kpair_mem hη (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)
  have hHole : η ‘ X = a := by
    rw [hηValue X (by simp)]
    simp only [G, ite_eq_left rfl]
  have hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i := by
    intro i hi
    rw [hηValue i (hXY i hi)]
    have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
    exact show (if i = X then a else ε ‘ i) = ε ‘ i from ite_eq_right hne
  rw [hq.2 M ε η v hM hC hε hv hHole hAgree,
    internalSetEval_boundedInstantiateBody hHoleTerm hp'.formula hη hv,
    internalSetTermValue_fvar, hHole]
  exact (internalSetEval_mono_free hp.formula hXY (hv.prepend ha)
    (fun i hi ↦ (hAgree i hi).symm)).symm

end InternalSetBoundedOperationPresentation

namespace IsInternalSetBoundedFunctionCertificate
variable {k : V} {F G : V → V}

theorem value_mem (C : IsInternalSetBoundedFunctionCertificate k F)
    {M w : V} (hM : IsTransitive M)
    (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hw : w ∈ M ^ k) : F w ∈ M :=
  C.1 M w hM hC hw

theorem eliminate (C : IsInternalSetBoundedFunctionCertificate k F)
    {X n t p : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hp : IsInternalBoundedFormula X (succ n) p) :
    ∃ q, IsInternalSetBoundedFunctionElimination F X n t p q := C.2 X n t p ht hp

/-- Every native input projection has a genuine bounded substitution
certificate, at every native arity containing that input. -/
theorem projection {i : V} (hi : i ∈ k) :
    IsInternalSetBoundedFunctionCertificate k (fun w : V ↦ w ‘ i) := by
  refine ⟨?_, ?_⟩
  · intro M w _hM _hC hw
    exact range_subset_of_mem_function hw _ (value_mem_range hw hi)
  · intro X n t p ht hp
    have hti : IsInternalSetTerm X n (t ‘ i) := mem_internalSetTerms.mp
      (range_subset_of_mem_function ht _ (value_mem_range ht hi))
    refine ⟨internalSetBoundedInstantiateBody X n (t ‘ i) p,
      internalSetBoundedInstantiateBody_bounded hti hp, ?_⟩
    intro M ε v _hM _hC hε hv
    rw [internalSetEval_boundedInstantiateBody hti hp.formula hε hv]
    change InternalSetEval M X ε
        (assignmentPrepend M n (internalSetTermValue ε v (t ‘ i)) v) p ↔
      InternalSetEval M X ε
        (assignmentPrepend M n ((internalSetSubstitutionValues M ε v t) ‘ i) v) p
    rw [internalSetSubstitutionValues_value ht hε hv hi]

/-- Extensional equality of raw operations preserves the full native
certificate; no typed-environment restriction is hidden in this rule. -/
theorem congr (C : IsInternalSetBoundedFunctionCertificate k F)
    (h : ∀ w, F w = G w) : IsInternalSetBoundedFunctionCertificate k G := by
  have he : F = G := funext h
  exact he ▸ C

end IsInternalSetBoundedFunctionCertificate
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedPairEnumeration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def pair_test (X n z x y : V) : V :=
  internalSetBoundedInstantiateFormula X n
    (boundedKPairGraph (#0 : Semiterm ℒₛₑₜ Empty 3) #1 #2) ![z, x, y]

private theorem pair_test_bounded {X n z x y : V}
    (hz : IsInternalSetTerm X n z) (hx : IsInternalSetTerm X n x)
    (hy : IsInternalSetTerm X n y) :
    IsInternalBoundedFormula X n (pair_test X n z x y) :=
  internalSetBoundedInstantiateFormula_bounded (boundedKPairGraph_membershipBounded _ _ _) hz.1
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i))))

private theorem pair_test_eval {M X n ε v z x y : V}
    (hM : IsTransitive M) (hz : IsInternalSetTerm X n z)
    (hx : IsInternalSetTerm X n x) (hy : IsInternalSetTerm X n y)
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (pair_test X n z x y) ↔
      internalSetTermValue ε v z = ⟨internalSetTermValue ε v x, internalSetTermValue ε v y⟩ₖ := by
  rw [pair_test, internalSetEval_boundedInstantiateFormula hM
    (boundedKPairGraph_membershipBounded _ _ _)
    (Fin.cases hz (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))) hε hv,
    eval_boundedKPairGraph_iff]
  rfl

private def componentSelection : Fin 2 → Fin 4 := ![2, 0]

/-- Bounded decomposition of an actual Kuratowski pair. Four witnesses
are chosen inside the supplied input and its members; the fixed bounded
pair test filters every malformed input. The body remains arbitrary native
syntax and receives exactly the two components and the old native tail. -/
theorem exists_internalSetBoundedPairComponents {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔ ∃ x ∈ M, ∃ y ∈ M,
          internalSetTermValue ε v t = ⟨x, y⟩ₖ ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p) := by
  have hZ (k : ℕ) (i : Fin k) : IsInternalSetTerm X (internalSetNativeContext k n)
      (internalSetBvar ((i.val : ℕ) : V)) :=
    isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega ht.1 k, internalSetNativeContext_prefixIndex ht.1 i⟩
  have hz1 : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    simpa [internalSetNativeContext] using hZ 1 0
  have hz3 : IsInternalSetTerm X (succ (succ (succ n))) (internalSetBvar (0 : V)) := by
    simpa [internalSetNativeContext] using hZ 3 0
  have hz4 : IsInternalSetTerm X (internalSetNativeContext 4 n) (internalSetBvar (0 : V)) := by
    simpa using hZ 4 0
  have hx4 := hZ 4 2
  let g := pair_test X (internalSetNativeContext 4 n)
    (internalSetNativeTermLift 4 t) (internalSetBvar (((2 : Fin 4).val : ℕ) : V))
      (internalSetBvar (0 : V))
  have hg : IsInternalBoundedFormula X (internalSetNativeContext 4 n) g :=
    pair_test_bounded (ht.nativeLift 4) hx4 hz4
  let body := internalSetBoundedPrefixSubst X n componentSelection p
  have hBody : IsInternalBoundedFormula X (internalSetNativeContext 4 n) body :=
    internalSetBoundedPrefixSubst_bounded componentSelection ht.1 hp
  have hQ3 := (hg.and hBody).bex hz3
  have hQ2 := hQ3.bex (ht.nativeLift 2)
  have hQ1 := hQ2.bex hz1
  let q := internalSetMembershipBex t
    (internalSetMembershipBex (internalSetBvar (0 : V))
      (internalSetMembershipBex (internalSetNativeTermLift 2 t)
        (internalSetMembershipBex (internalSetBvar (0 : V)) (internalSetAnd g body))))
  refine ⟨q, hQ1.bex ht, ?_⟩
  intro M ε v hM hε hv
  have heGraph (u x w y : V) (hu : u ∈ M) (hx : x ∈ M) (hw : w ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε (internalAssignmentPrefix M n ![y, w, x, u] v) g ↔
        internalSetTermValue ε v t = ⟨x, y⟩ₖ := by
    have hW : ∀ i : Fin 4, (![y, w, x, u] : Fin 4 → V) i ∈ M :=
      Fin.cases hy (Fin.cases hw (Fin.cases hx (Fin.cases hu (fun i ↦ Fin.elim0 i))))
    dsimp only [g]
    rw [pair_test_eval hM (ht.nativeLift 4) hx4 hz4 hε (internalAssignmentPrefix_valid hv hW),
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
    have h := internalSetEval_boundedPrefixSubst componentSelection hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![y, w, x, u] : Fin 4 → V) (componentSelection i)) =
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

private def rowSelection : Fin 2 → Fin 3 := ![0, 1]

/-- Enumerate actual pair rows of an arbitrary raw relation. Malformed
rows are ignored and the output body has precisely the original native tail. -/
theorem exists_internalSetBoundedPairRows {X n t p : V}
    (ht : IsInternalSetTerm X n t)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext 2 n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v, IsTransitive M → ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔ ∃ x ∈ M, ∃ y ∈ M,
          ⟨x, y⟩ₖ ∈ internalSetTermValue ε v t ∧
            InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p) := by
  have hz : IsInternalSetTerm X (succ n) (internalSetBvar (0 : V)) := by
    have h := internalSetNativeContext_prefixIndex ht.1 (0 : Fin 1)
    simpa only [cast_zero_def] using
      (isInternalSetTerm_bvar_iff.mpr ⟨ω_succ_closed ht.1, h⟩ :
        IsInternalSetTerm X (succ n) (internalSetBvar ((0 : ℕ) : V)))
  have hBody := internalSetBoundedPrefixSubst_bounded rowSelection ht.1 hp
  obtain ⟨q, hq, hEval⟩ := exists_internalSetBoundedPairComponents hz hBody
  refine ⟨internalSetMembershipBex t q, hq.bex ht, ?_⟩
  intro M ε v hM hε hv
  rw [internalSetEval_membershipBex hv ht hq.formula]
  have heBody (r x y : V) (hr : r ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      InternalSetEval M X ε
        (internalAssignmentPrefix M (succ n) ![x, y] (assignmentPrepend M n r v))
        (internalSetBoundedPrefixSubst X n rowSelection p) ↔
      InternalSetEval M X ε (internalAssignmentPrefix M n ![x, y] v) p := by
    have hW : ∀ i : Fin 3, (![x, y, r] : Fin 3 → V) i ∈ M :=
      Fin.cases hx (Fin.cases hy (Fin.cases hr (fun i ↦ Fin.elim0 i)))
    have h := internalSetEval_boundedPrefixSubst rowSelection hp.formula hε hv hW
    have he : (fun i : Fin 2 ↦ (![x, y, r] : Fin 3 → V) (rowSelection i)) =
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

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFixedSyntaxDefinability -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed external prefix length gives a definable operation on every
native context; no conversion of native naturals to external ones occurs. -/
theorem internalSetNativeContext_function_definable (k : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetNativeContext k) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 0
  | succ k ih =>
    exact Language.DefinableFunction₁.comp (F := succ) ih

theorem internalSetNativeTermLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetNativeTermLift k) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 0
  | succ k ih =>
    exact Language.DefinableFunction₁.comp (F := internalSetTermShift) ih

theorem internalSetNativeMapLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n k b) := by
  induction k with
  | zero => exact Language.DefinableFunction.projection 2
  | succ k ih =>
    let : ℒₛₑₜ-function₁[V] (internalSetNativeContext k) :=
      internalSetNativeContext_function_definable k
    exact Language.DefinableFunction₃.comp (F := internalSetShiftMap)
      (.projection 0)
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext k) (.projection 1)) ih

/-- Definability of a fixed finite prefix with a completely native tail.
All parameter functions are supplied explicitly, including the finite
family of head terms. This is total raw syntax, not a grammar premise. -/
theorem internalSetTermMapPrefix_function_definable {k m : ℕ}
    (X a n b : (Fin m → V) → V) (t : Fin k → (Fin m → V) → V)
    (hX : Language.DefinableFunction ℒₛₑₜ X)
    (ha : Language.DefinableFunction ℒₛₑₜ a)
    (hn : Language.DefinableFunction ℒₛₑₜ n)
    (hb : Language.DefinableFunction ℒₛₑₜ b)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetTermMapPrefix (X w) (a w) (n w) (fun i ↦ t i w) (b w)) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    let : ℒₛₑₜ-function₁[V] (internalSetNativeContext k) :=
      internalSetNativeContext_function_definable k
    exact Language.DefinableFunction₅.comp (F := internalSetTermCons) hX ha
      (Language.DefinableFunction₁.comp (F := internalSetNativeContext k) hn)
      (ht 0) (ih (fun i ↦ t i.succ) (fun i ↦ ht i.succ))

/-- Fixed finite prefix reindexing is a definable raw native operation.
The reindexing map is fixed externally; the remaining arity stays native. -/
theorem internalSetBoundedPrefixSubst_function_definable {k l : ℕ} (σ : Fin k → Fin l) :
    ℒₛₑₜ-function₃[V] (fun X n p ↦ internalSetBoundedPrefixSubst X n σ p) := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext l) :=
    internalSetNativeContext_function_definable l
  let : ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n l b) :=
    internalSetNativeMapLift_function_definable l
  have hContext : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦ internalSetNativeContext l (w 1)) :=
    Language.DefinableFunction₁.comp (F := internalSetNativeContext l) (.projection 1)
  have hTail : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 3 → V ↦
        internalSetNativeMapLift (w 0) (w 1) l (internalSetBoundIdentity (w 1))) :=
    Language.DefinableFunction₃.comp (F := fun X n b ↦ internalSetNativeMapLift X n l b)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1))
  have hMap : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 3 → V ↦
      internalSetTermMapPrefix (w 0) (internalSetNativeContext l (w 1)) (w 1)
        (fun i ↦ internalSetBvar ((σ i).val : V))
        (internalSetNativeMapLift (w 0) (w 1) l (internalSetBoundIdentity (w 1)))) :=
    internalSetTermMapPrefix_function_definable _ _ _ _ _
      (.projection 0) hContext (.projection 1) hTail (fun i ↦ .const _)
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) hContext hMap
    (Language.DefinableFunction₁.comp (F := internalSetFreeIdentity) (.projection 0))
    (.projection 2)

theorem internalSetBoundedBodyLift_function_definable (k : ℕ) :
    ℒₛₑₜ-function₃[V] (internalSetBoundedBodyLift k) :=
  internalSetBoundedPrefixSubst_function_definable (fun _ : Fin 1 ↦ (0 : Fin (k + 1)))

theorem internalSetBoundedInstantiateBody_function_definable :
    ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody := by
  have hMap : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦
      internalSetTermCons (w 0) (w 1) (w 1) (w 2) (internalSetBoundIdentity (w 1))) :=
    Language.DefinableFunction₅.comp (F := internalSetTermCons)
      (.projection 0) (.projection 1) (.projection 1) (.projection 2)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1))
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (.projection 0) (.projection 1) hMap
    (Language.DefinableFunction₁.comp (F := internalSetFreeIdentity) (.projection 0))
    (.projection 3)

/-- A fixed finite tuple quotation is definable even on raw values that
do not satisfy its carrier condition. No tuple enumeration is selected. -/
theorem quoteInternalAssignment_function_definable {k m : ℕ}
    (A : (Fin m → V) → V) (t : Fin k → (Fin m → V) → V)
    (hA : Language.DefinableFunction ℒₛₑₜ A)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ quoteInternalAssignment (A w) (fun i ↦ t i w)) := by
  induction k with
  | zero => exact .const ∅
  | succ k ih =>
    exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
      hA (.const (k : V)) (ht 0) (ih (fun i ↦ t i.succ) (fun i ↦ ht i.succ))

/-- A fixed external template can be instantiated at arbitrary native
terms by a definable raw function. Grammar, semantic evaluation, and
bounded checking are separate claims, not part of this construction. -/
theorem internalSetBoundedInstantiateFormula_function_definable {k m : ℕ}
    (φ : Semisentence ℒₛₑₜ k) (X n : (Fin m → V) → V)
    (t : Fin k → (Fin m → V) → V)
    (hX : Language.DefinableFunction ℒₛₑₜ X)
    (hn : Language.DefinableFunction ℒₛₑₜ n)
    (ht : ∀ i, Language.DefinableFunction ℒₛₑₜ (t i)) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetBoundedInstantiateFormula (X w) (n w) φ (fun i ↦ t i w)) := by
  have hTerms : Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ internalSetTerms (X w) (n w)) :=
    Language.DefinableFunction₂.comp (F := internalSetTerms) hX hn
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) hX hn
    (quoteInternalAssignment_function_definable _ _ hTerms ht) (.const ∅)
    (.const (SetSyntaxQuotation.quoteSetSemisentence φ))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedFunctionComposition -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Eliminate a fixed finite family of certified function values. The
input arity, body, and remaining bound context are entirely native. -/
theorem exists_internalSetBoundedPrefixElimination {k : ℕ} {l X n t p : V}
    (G : Fin k → V → V) (hG : ∀ i, IsInternalSetBoundedFunctionCertificate l (G i))
    (_hn : n ∈ (ω : V)) (ht : t ∈ internalSetTerms X n ^ l)
    (hp : IsInternalBoundedFormula X (internalSetNativeContext k n) p) :
    ∃ q, IsInternalBoundedFormula X n q ∧
      ∀ M ε v : V, IsTransitive M →
        IsClosedUnderGodelOperations (fun x ↦ x ∈ M) →
        ε ∈ M ^ X → IsInternalAssignment M n v →
        (InternalSetEval M X ε v q ↔
          InternalSetEval M X ε
            (internalAssignmentPrefix M n
              (fun i ↦ G i (internalSetSubstitutionValues M ε v t)) v) p) := by
  induction k generalizing p with
  | zero =>
    exact ⟨p, hp, fun _ _ _ _ _ _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    have htl := internalSetNativeMapLift_mem_function ht k
    obtain ⟨a, ha⟩ := (hG 0).2 X (internalSetNativeContext k n)
      (internalSetNativeMapLift X n k t) p htl hp
    obtain ⟨q, hq, hEval⟩ := ih (p := a) (fun i ↦ G i.succ) (fun i ↦ hG i.succ) ha.1
    refine ⟨q, hq, ?_⟩
    intro M ε v hM hC hε hv
    rw [hEval M ε v hM hC hε hv]
    have hw (i : Fin k) : G i.succ (internalSetSubstitutionValues M ε v t) ∈ M :=
      (hG i.succ).1 M _ hM hC (internalSetSubstitutionValues_mem_function ht hε hv)
    rw [ha.2 M ε _ hM hC hε (internalAssignmentPrefix_valid hv hw),
      internalSetSubstitutionValues_nativeMapLift ht hε hv hw]
    rfl

namespace IsInternalSetBoundedFunctionCertificate

/-- Finite simultaneous composition of native bounded certificates.
Every intermediate is removed by a genuine body transformer, not by an
unbounded existential assertion of its graph. The inner arity is native. -/
theorem comp {k : ℕ} {l : V} {F : V → V} {G : Fin k → V → V}
    (hF : IsInternalSetBoundedFunctionCertificate (k : V) F)
    (hG : ∀ i, IsInternalSetBoundedFunctionCertificate l (G i)) :
    IsInternalSetBoundedFunctionCertificate l
      (fun w ↦ F (quoteNativeTuple (fun i ↦ G i w))) := by
  refine ⟨?_, ?_⟩
  · intro M w hM hC hw
    exact hF.1 M _ hM hC
      (quoteNativeTuple_mem_function (fun i ↦ G i w) (fun i ↦ (hG i).1 M w hM hC hw))
  · intro X n t p ht hp
    have hn : n ∈ (ω : V) :=
      IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)
    let u : V := quoteNativeTuple (fun i : Fin k ↦ internalSetBvar (i.val : V))
    have hu : u ∈ internalSetTerms X (internalSetNativeContext k n) ^ (k : V) :=
      quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr
        (isInternalSetTerm_bvar_iff.mpr
          ⟨internalSetNativeContext_mem_omega hn k, internalSetNativeContext_prefixIndex hn i⟩))
    have hBody := internalSetBoundedBodyLift_bounded hn hp k
    obtain ⟨a, ha⟩ := hF.2 X (internalSetNativeContext k n) u
      (internalSetBoundedBodyLift k X n p) hu hBody
    obtain ⟨q, hq, hEval⟩ := exists_internalSetBoundedPrefixElimination G hG hn ht ha.1
    refine ⟨q, hq, ?_⟩
    intro M ε v hM hC hε hv
    let w := internalSetSubstitutionValues M ε v t
    have hw : w ∈ M ^ l := internalSetSubstitutionValues_mem_function ht hε hv
    have hGm (i : Fin k) : G i w ∈ M := (hG i).1 M w hM hC hw
    have hvp := internalAssignmentPrefix_valid hv hGm
    rw [hEval M ε v hM hC hε hv, ha.2 M ε _ hM hC hε hvp]
    have hValues : internalSetSubstitutionValues M ε
        (internalAssignmentPrefix M n (fun i ↦ G i w) v) u =
        quoteNativeTuple (fun i ↦ G i w) := by
      apply eq_quoteNativeTuple_of_values (fun i ↦ G i w) hGm
        (internalSetSubstitutionValues_mem_function hu hε hvp)
      intro i
      rw [internalSetSubstitutionValues_value hu hε hvp
        ((mem_natCast_iff_exists_fin k _).mpr ⟨i, rfl⟩)]
      change internalSetTermValue ε (internalAssignmentPrefix M n (fun i ↦ G i w) v)
        ((quoteNativeTuple (fun i : Fin k ↦ internalSetBvar (i.val : V))) ‘ (i.val : V)) = _
      rw [quoteNativeTuple_value, internalSetTermValue_bvar, internalAssignmentPrefix_value hv hGm]
    rw [hValues]
    have hz : F (quoteNativeTuple (fun i ↦ G i w)) ∈ M :=
      hF.1 M _ hM hC (quoteNativeTuple_mem_function _ hGm)
    exact internalSetEval_boundedBodyLift hp.formula hε hv hz hGm

end IsInternalSetBoundedFunctionCertificate
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedFunctionDefinability -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Uniform zdef in an operation parameter. This is the interface
needed for native expression induction: the motive quantifies over native
formula codes, not over external certificate records. -/
theorem IsInternalSetBoundedFunctionElimination.definable_family
    (F : V → V → V) [ℒₛₑₜ-function₂[V] F] :
    Language.DefinableRel₆ ℒₛₑₜ
      (fun c X n t p q ↦ IsInternalSetBoundedFunctionElimination (F c) X n t p q) := by
  unfold IsInternalSetBoundedFunctionElimination
  apply Language.Definable.and
  · zdef
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (.projection 2)
      · apply Language.Definable.imp
        · zdef
        · apply Language.Definable.imp
          · zdef
          · apply Language.Definable.biconditional
            · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                (.projection 2) (.projection 4) (.projection 1) (.projection 0) (.projection 8)
            · exact Language.DefinableRel₅.comp (P := InternalSetEval)
                (.projection 2) (.projection 4) (.projection 1)
                (Language.DefinableFunction₄.comp (F := assignmentPrepend)
                  (.projection 2) (.projection 5)
                  (Language.DefinableFunction₂.comp (F := F) (.projection 3)
                    (Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
                      (.projection 2) (.projection 1) (.projection 0) (.projection 6)))
                  (.projection 0)) (.projection 7)

/-- Full native function certificates are a first-order property of
native input arity and an arbitrary definable operation parameter. -/
theorem IsInternalSetBoundedFunctionCertificate.definable_family
    (F : V → V → V) [ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-relation[V] (fun k c ↦ IsInternalSetBoundedFunctionCertificate k (F c)) := by
  unfold IsInternalSetBoundedFunctionCertificate
  apply Language.Definable.and
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · apply Language.Definable.imp
      · exact Language.DefinablePred.comp
          (P := fun M : V ↦ IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
          (.projection 1)
      · apply Language.Definable.imp
        · zdef
        · exact Language.DefinableRel.comp (P := (Membership.mem : V → V → Prop))
            (.projection 1)
            (Language.DefinableFunction₂.comp (F := F) (.projection 3) (.projection 0))
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · apply Language.Definable.imp
      · zdef
      · apply Language.Definable.exs
        exact Language.Definable.substitution
          (f := ![(fun v : Fin 7 → V ↦ v 6), (fun v ↦ v 4), (fun v ↦ v 3),
            (fun v ↦ v 2), (fun v ↦ v 1), (fun v ↦ v 0)])
          (IsInternalSetBoundedFunctionElimination.definable_family F) (by
            intro i
            exact Fin.cases (.projection 6) (fun i ↦ Fin.cases (.projection 4) (fun i ↦
              Fin.cases (.projection 3) (fun i ↦ Fin.cases (.projection 2) (fun i ↦
                Fin.cases (.projection 1) (fun i ↦ Fin.cases (.projection 0)
                  (fun j ↦ Fin.elim0 j) i) i) i) i) i) i)

end
end FFL.FirstOrder.SetTheory
