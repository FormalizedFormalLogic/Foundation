module

public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Regularity.Recursion
public import Mathlib.Tactic.FinCases

/-!
# Internal Gödel Expressions, Tuples, and Generation

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalGodelExpressionSyntax -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native finite expressions have a variable constructor and five binary
and five unary operation labels. Labels and variable indices are native
sets, not external natural numbers or an enumeration of quoted trees. -/
noncomputable def internalGodelVar (i : V) : V := ⟨(0 : V), i⟩ₖ
noncomputable def internalGodelBinary (o p q : V) : V := ⟨(1 : V), ⟨o, ⟨p, q⟩ₖ⟩ₖ⟩ₖ
noncomputable def internalGodelUnary (o p : V) : V := ⟨(2 : V), ⟨o, p⟩ₖ⟩ₖ

instance internalGodelVar.definable : ℒₛₑₜ-function₁[V] internalGodelVar := by
  unfold internalGodelVar; zdef
instance internalGodelBinary.definable : ℒₛₑₜ-function₃[V] internalGodelBinary := by
  unfold internalGodelBinary; zdef
instance internalGodelUnary.definable : ℒₛₑₜ-function₂[V] internalGodelUnary := by
  unfold internalGodelUnary; zdef

@[simp] theorem internalGodelVar_inj {i j : V} :
    internalGodelVar i = internalGodelVar j ↔ i = j := by
  simp only [internalGodelVar, kpair_iff, true_and]
@[simp] theorem internalGodelBinary_inj {o p q o' p' q' : V} :
    internalGodelBinary o p q = internalGodelBinary o' p' q' ↔
      o = o' ∧ p = p' ∧ q = q' := by
  simp only [internalGodelBinary, kpair_iff, true_and]
@[simp] theorem internalGodelUnary_inj {o p o' p' : V} :
    internalGodelUnary o p = internalGodelUnary o' p' ↔ o = o' ∧ p = p' := by
  simp only [internalGodelUnary, kpair_iff, true_and]

/-- The five binary labels are, in order, doubleton, product,
membership-restricted product, difference, and intersection. The explicit
empty default gives a total definable operation on arbitrary raw labels. -/
noncomputable def internalGodelBinaryValue (o x y : V) : V := by
  classical
  exact if o = 0 then doubleton x y else if o = 1 then x ×ˢ y
    else if o = 2 then membershipRestriction x y else if o = 3 then x \ y
    else if o = 4 then x ∩ y else ∅

/-- The five unary labels are union, domain, inverse, left-nested triple
cycle, and left-nested triple swap, in that order. -/
noncomputable def internalGodelUnaryValue (o x : V) : V := by
  classical
  exact if o = 0 then ⋃ˢ x else if o = 1 then domain x
    else if o = 2 then inverse x else if o = 3 then tripleCycle x
    else if o = 4 then tripleSwap x else ∅

instance internalGodelBinaryValue.definable : ℒₛₑₜ-function₃[V] internalGodelBinaryValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z o x y ↦
      (o = 0 ∧ z = doubleton x y) ∨
      (o ≠ 0 ∧ o = 1 ∧ z = x ×ˢ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o = 2 ∧ z = membershipRestriction x y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o = 3 ∧ z = x \ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o = 4 ∧ z = x ∩ y) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o ≠ 4 ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelBinaryValue (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelBinaryValue
  split_ifs <;> simp_all
instance internalGodelUnaryValue.definable : ℒₛₑₜ-function₂[V] internalGodelUnaryValue := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z o x ↦
      (o = 0 ∧ z = ⋃ˢ x) ∨
      (o ≠ 0 ∧ o = 1 ∧ z = domain x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o = 2 ∧ z = inverse x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o = 3 ∧ z = tripleCycle x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o = 4 ∧ z = tripleSwap x) ∨
      (o ≠ 0 ∧ o ≠ 1 ∧ o ≠ 2 ∧ o ≠ 3 ∧ o ≠ 4 ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelUnaryValue (v 1) (v 2) ↔ _
  unfold internalGodelUnaryValue
  split_ifs <;> simp_all

private theorem nativeTag_eq (i j : ℕ) : ((i : V) = (j : V)) ↔ i = j :=
  SetSyntaxQuotation.natCode_eq_iff i j

private theorem nativeTag_ne (i j : ℕ) (h : i ≠ j) : (i : V) ≠ (j : V) :=
  (nativeTag_eq i j).not.mpr h

@[simp] theorem internalGodelBinaryValue_zero (x y : V) :
    internalGodelBinaryValue 0 x y = doubleton x y := by simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_one (x y : V) :
    internalGodelBinaryValue 1 x y = x ×ˢ y := by simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_two (x y : V) :
    internalGodelBinaryValue 2 x y = membershipRestriction x y := by
  simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_three (x y : V) :
    internalGodelBinaryValue 3 x y = x \ y := by
  simp [internalGodelBinaryValue]
@[simp] theorem internalGodelBinaryValue_four (x y : V) :
    internalGodelBinaryValue 4 x y = x ∩ y := by
  simp [internalGodelBinaryValue]
@[simp] theorem internalGodelUnaryValue_zero (x : V) :
    internalGodelUnaryValue 0 x = ⋃ˢ x := by simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_one (x : V) :
    internalGodelUnaryValue 1 x = domain x := by simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_two (x : V) :
    internalGodelUnaryValue 2 x = inverse x := by
  simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_three (x : V) :
    internalGodelUnaryValue 3 x = tripleCycle x := by
  simp [internalGodelUnaryValue]
@[simp] theorem internalGodelUnaryValue_four (x : V) :
    internalGodelUnaryValue 4 x = tripleSwap x := by
  simp [internalGodelUnaryValue]


theorem rank_lt_internalGodelBinary_left (o p q : V) :
    rank p ∈ rank (internalGodelBinary o p q) := by
  exact (rank_isOrdinal (internalGodelBinary o p q)).transitive _ (rank_lt_kpair_right _ _) _
    ((rank_isOrdinal (⟨o, ⟨p, q⟩ₖ⟩ₖ : V)).transitive _ (rank_lt_kpair_right _ _) _
      (rank_lt_kpair_left p q))
theorem rank_lt_internalGodelBinary_right (o p q : V) :
    rank q ∈ rank (internalGodelBinary o p q) := by
  exact (rank_isOrdinal (internalGodelBinary o p q)).transitive _ (rank_lt_kpair_right _ _) _
    ((rank_isOrdinal (⟨o, ⟨p, q⟩ₖ⟩ₖ : V)).transitive _ (rank_lt_kpair_right _ _) _
      (rank_lt_kpair_right p q))
theorem rank_lt_internalGodelUnary (o p : V) :
    rank p ∈ rank (internalGodelUnary o p) := by
  exact (rank_isOrdinal (internalGodelUnary o p)).transitive _ (rank_lt_kpair_right _ _) _
    (rank_lt_kpair_right o p)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelTuples -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A genuine native omega history of repeated left projections. -/
noncomputable def internalGodelTupleTailHistory (z : V) : V :=
  omegaClassIteration kpair.π₁ (by zdef) z

instance internalGodelTupleTailHistory.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleTailHistory := by
  unfold internalGodelTupleTailHistory
  exact omegaClassIteration.definable _ _

/-- Drop a native finite number of outer tuple coordinates. -/
noncomputable def internalGodelTupleTail (i z : V) : V :=
  (internalGodelTupleTailHistory z) ‘ i

instance internalGodelTupleTail.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleTail := by
  unfold internalGodelTupleTail
  zdef

@[simp] theorem internalGodelTupleTail_zero (z : V) :
    internalGodelTupleTail (0 : V) z = z :=
  (omegaClassIteration_spec kpair.π₁ (by zdef) z).2.2.1

theorem internalGodelTupleTail_succ {i : V} (hi : i ∈ (ω : V)) (z : V) :
    internalGodelTupleTail (succ i) z = kpair.π₁ (internalGodelTupleTail i z) :=
  (omegaClassIteration_spec kpair.π₁ (by zdef) z).2.2.2 i hi

theorem internalGodelTupleTail_succ_input {i : V} (hi : i ∈ (ω : V)) (z : V) :
    internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z) := by
  have hAll : ∀ i ∈ (ω : V), ∀ z : V,
      internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z) := by
    apply naturalNumber_induction (P := fun i ↦ ∀ z : V,
      internalGodelTupleTail (succ i) z = internalGodelTupleTail i (kpair.π₁ z))
      (by zdef)
    · intro z
      rw [internalGodelTupleTail_succ zero_mem_ω, internalGodelTupleTail_zero,
        internalGodelTupleTail_zero]
    · intro i hi ih z
      rw [internalGodelTupleTail_succ (ω_succ_closed hi), ih,
        internalGodelTupleTail_succ hi]
  exact hAll i hi z

@[simp] theorem internalGodelTupleTail_succ_kpair {i : V}
    (hi : i ∈ (ω : V)) (z x : V) :
    internalGodelTupleTail (succ i) ⟨z, x⟩ₖ = internalGodelTupleTail i z := by
  rw [internalGodelTupleTail_succ_input hi, kpair.π₁_kpair]

/-- Total coordinate reading; shape checking is separate. -/
noncomputable def internalGodelTupleRead (i z : V) : V :=
  kpair.π₂ (internalGodelTupleTail i z)

instance internalGodelTupleRead.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleRead := by
  unfold internalGodelTupleRead
  zdef

@[simp] theorem internalGodelTupleRead_zero (z : V) :
    internalGodelTupleRead (0 : V) z = kpair.π₂ z := by
  rw [internalGodelTupleRead, internalGodelTupleTail_zero]

@[simp] theorem internalGodelTupleRead_succ_kpair {i : V}
    (hi : i ∈ (ω : V)) (z x : V) :
    internalGodelTupleRead (succ i) ⟨z, x⟩ₖ = internalGodelTupleRead i z := by
  rw [internalGodelTupleRead, internalGodelTupleTail_succ_kpair hi]
  rfl

/-- Decode by Replacement on the actual native domain, not an external
enumeration of its elements. Malformed rows still have total raw reads. -/
noncomputable def internalGodelTupleDecode (n z : V) : V :=
  classFunctionRestriction (fun i ↦ internalGodelTupleRead i z) (by zdef) n

instance internalGodelTupleDecode.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleDecode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n z ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i, internalGodelTupleRead i z⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalGodelTupleDecode, mem_classFunctionRestriction]
  rfl

instance internalGodelTupleDecode.isFunction (n z : V) :
    IsFunction (internalGodelTupleDecode n z) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalGodelTupleDecode_domain (n z : V) :
    domain (internalGodelTupleDecode n z) = n := domain_classFunctionRestriction _ _ _

theorem internalGodelTupleDecode_value {n z i : V} (hi : i ∈ n) :
    (internalGodelTupleDecode n z) ‘ i = internalGodelTupleRead i z :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

/-- Exact native finite tuple shape. Each row must actually be an ordered
pair and the last left tail must be empty; raw projection defaults alone
are not a certificate of tuple shape. -/
def IsInternalGodelTuple (n z : V) : Prop :=
  n ∈ (ω : V) ∧ internalGodelTupleTail n z = ∅ ∧
    ∀ i ∈ n, internalGodelTupleTail i z =
      ⟨internalGodelTupleTail (succ i) z, internalGodelTupleRead i z⟩ₖ

instance IsInternalGodelTuple.definable : ℒₛₑₜ-relation[V] IsInternalGodelTuple := by
  unfold IsInternalGodelTuple
  zdef

@[simp] theorem isInternalGodelTuple_zero (z : V) :
    IsInternalGodelTuple (0 : V) z ↔ z = ∅ := by
  simp only [IsInternalGodelTuple, zero_mem_ω, internalGodelTupleTail_zero, true_and]
  constructor
  · exact And.left
  · intro h
    exact ⟨h, fun _ hi ↦ False.elim (not_mem_empty (by simpa only [zero_def] using hi))⟩

private theorem native_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) :
    (0 : V) ∈ succ n := by
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem native_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))

theorem isInternalGodelTuple_succ_kpair {n : V} (hn : n ∈ (ω : V)) (z x : V) :
    IsInternalGodelTuple (succ n) ⟨z, x⟩ₖ ↔ IsInternalGodelTuple n z := by
  constructor
  · intro h
    refine ⟨hn, ?_, ?_⟩
    · simpa only [internalGodelTupleTail_succ_kpair hn] using h.2.1
    · intro i hi
      have hiω := IsOrdinal.ω.transitive _ hn _ hi
      have hRow := h.2.2 (succ i) (native_succ_mem_succ hn hi)
      simpa only [internalGodelTupleTail_succ_kpair hiω,
        internalGodelTupleTail_succ_kpair (ω_succ_closed hiω),
        internalGodelTupleRead_succ_kpair hiω] using hRow
  · intro h
    refine ⟨ω_succ_closed hn, ?_, ?_⟩
    · simpa only [internalGodelTupleTail_succ_kpair hn] using h.2.1
    · intro i hi
      rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
      · simp only [internalGodelTupleTail_zero, internalGodelTupleTail_succ_kpair zero_mem_ω,
          internalGodelTupleRead_zero, kpair.π₂_kpair]
      · have hjω := IsOrdinal.ω.transitive _ hn _ hj
        simpa only [internalGodelTupleTail_succ_kpair hjω,
          internalGodelTupleTail_succ_kpair (ω_succ_closed hjω),
          internalGodelTupleRead_succ_kpair hjω] using h.2.2 j hj

theorem isInternalGodelTuple_succ_iff {n z : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelTuple (succ n) z ↔
      ∃ t x : V, IsInternalGodelTuple n t ∧ z = ⟨t, x⟩ₖ := by
  constructor
  · intro h
    have hPair := h.2.2 0 (native_zero_mem_succ hn)
    simp only [internalGodelTupleTail_zero, internalGodelTupleTail_succ zero_mem_ω,
      internalGodelTupleRead_zero] at hPair
    refine ⟨kpair.π₁ z, kpair.π₂ z, ?_, hPair⟩
    exact (isInternalGodelTuple_succ_kpair hn _ _).mp (hPair ▸ h)
  · rintro ⟨t, x, ht, rfl⟩
    exact (isInternalGodelTuple_succ_kpair hn t x).mpr ht

/-- Restrict successor-index reads of an arbitrary raw graph. -/
noncomputable def internalGodelAssignmentTail (n v : V) : V :=
  classFunctionRestriction (fun i ↦ v ‘ (succ i)) (by zdef) n

instance internalGodelAssignmentTail.definable :
    ℒₛₑₜ-function₂[V] internalGodelAssignmentTail := by
  have hd : ℒₛₑₜ-relation₃[V] (fun r n v ↦ ∀ p,
      p ∈ r ↔ ∃ i ∈ n, p = ⟨i, v ‘ (succ i)⟩ₖ) := by zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff, internalGodelAssignmentTail, mem_classFunctionRestriction]
  rfl

instance internalGodelAssignmentTail.isFunction (n v : V) :
    IsFunction (internalGodelAssignmentTail n v) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalGodelAssignmentTail_domain (n v : V) :
    domain (internalGodelAssignmentTail n v) = n := domain_classFunctionRestriction _ _ _

theorem internalGodelAssignmentTail_value {n v i : V} (hi : i ∈ n) :
    (internalGodelAssignmentTail n v) ‘ i = v ‘ (succ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)

/-- Every raw graph has exactly one native tuple of the specified arity
with its reads. No assumption that the raw graph is a function is needed. -/
theorem existsUnique_internalGodelTupleCode {n : V} (hn : n ∈ (ω : V)) (v : V) :
    ∃! z : V, IsInternalGodelTuple n z ∧
      ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i := by
  have hAll : ∀ n ∈ (ω : V), ∀ v : V,
      ∃! z : V, IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i := by
    apply naturalNumber_induction (P := fun n ↦ ∀ v : V,
      ∃! z : V, IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) (by zdef)
    · intro v
      refine ⟨∅, ⟨(isInternalGodelTuple_zero _).mpr rfl, ?_⟩, ?_⟩
      · intro i hi
        exact False.elim (not_mem_empty (by simpa only [zero_def] using hi))
      · intro z hz
        exact (isInternalGodelTuple_zero _).mp hz.1
    · intro n hn ih v
      obtain ⟨t, ht, hUnique⟩ := ih (internalGodelAssignmentTail n v)
      refine ⟨⟨t, v ‘ (0 : V)⟩ₖ, ⟨(isInternalGodelTuple_succ_kpair hn _ _).mpr ht.1, ?_⟩, ?_⟩
      · intro i hi
        rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
        · simp only [internalGodelTupleRead_zero, kpair.π₂_kpair]
        · rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hj),
            ht.2 j hj, internalGodelAssignmentTail_value hj]
      · intro z hz
        obtain ⟨t', x, ht', rfl⟩ := (isInternalGodelTuple_succ_iff hn).mp hz.1
        have hTail : t' = t := hUnique t' ⟨ht', ?_⟩
        · have hHead := hz.2 0 (native_zero_mem_succ hn)
          simp only [internalGodelTupleRead_zero, kpair.π₂_kpair] at hHead
          rw [hTail, hHead]
        · intro i hi
          rw [internalGodelAssignmentTail_value hi]
          have hRead := hz.2 (succ i) (native_succ_mem_succ hn hi)
          simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hi)]
            using hRead
  exact hAll n hn v

/-- Total native encoder. Only a malformed arity has the empty default;
all raw assignment reads at valid native finite arity are preserved. -/
noncomputable def internalGodelTupleCode (n v : V) : V := by
  classical
  exact if hn : n ∈ (ω : V) then Classical.choose (existsUnique_internalGodelTupleCode hn v)
    else ∅

theorem internalGodelTupleCode_spec {n : V} (hn : n ∈ (ω : V)) (v : V) :
    IsInternalGodelTuple n (internalGodelTupleCode n v) ∧
      ∀ i ∈ n, internalGodelTupleRead i (internalGodelTupleCode n v) = v ‘ i := by
  classical
  unfold internalGodelTupleCode
  rw [dite_eq_left hn]
  exact (Classical.choose_spec (existsUnique_internalGodelTupleCode hn v)).1

instance internalGodelTupleCode.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleCode := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z n v ↦
      (n ∈ (ω : V) ∧ IsInternalGodelTuple n z ∧
        ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) ∨
      (n ∉ (ω : V) ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro e
  change e 0 = internalGodelTupleCode (e 1) (e 2) ↔ _
  constructor
  · intro h
    rw [h]
    by_cases hn : e 1 ∈ (ω : V)
    · exact Or.inl ⟨hn, internalGodelTupleCode_spec hn (e 2)⟩
    · exact Or.inr ⟨hn, by simp only [internalGodelTupleCode, dite_eq_right hn]⟩
  · rintro (⟨hn, h⟩ | ⟨hn, h⟩)
    · simpa only [internalGodelTupleCode, dite_eq_left hn] using
        (Classical.choose_spec (existsUnique_internalGodelTupleCode hn (e 2))).2 _ h
    · simpa only [internalGodelTupleCode, dite_eq_right hn] using h

@[simp] theorem internalGodelTupleCode_zero (v : V) :
    internalGodelTupleCode (0 : V) v = ∅ :=
  (isInternalGodelTuple_zero _).mp (internalGodelTupleCode_spec zero_mem_ω v).1

theorem internalGodelTupleCode_eq_of_reads {n z v : V} (hn : n ∈ (ω : V))
    (hz : IsInternalGodelTuple n z)
    (hReads : ∀ i ∈ n, internalGodelTupleRead i z = v ‘ i) :
    z = internalGodelTupleCode n v := by
  classical
  simpa only [internalGodelTupleCode, dite_eq_left hn] using
    (Classical.choose_spec (existsUnique_internalGodelTupleCode hn v)).2 z ⟨hz, hReads⟩

theorem internalGodelTupleCode_prepend {A n x v : V}
    (hv : IsInternalAssignment A n v) (hx : x ∈ A) :
    internalGodelTupleCode (succ n) (assignmentPrepend A n x v) =
      ⟨internalGodelTupleCode n v, x⟩ₖ := by
  symm
  apply internalGodelTupleCode_eq_of_reads (ω_succ_closed hv.1)
    ((isInternalGodelTuple_succ_kpair hv.1 _ _).mpr (internalGodelTupleCode_spec hv.1 v).1)
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · rw [internalGodelTupleRead_zero, kpair.π₂_kpair, assignmentPrepend_zero hv hx]
  · rw [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hv.1 _ hj),
      (internalGodelTupleCode_spec hv.1 v).2 j hj, assignmentPrepend_succ hv hx hj]

theorem internalGodelTupleDecode_mem_function_iff (n z A : V) :
    internalGodelTupleDecode n z ∈ A ^ n ↔ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
  constructor
  · intro h i hi
    rw [← internalGodelTupleDecode_value hi]
    exact range_subset_of_mem_function h _ (value_mem_range h hi)
  · intro h
    apply mem_function.intro
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hp
      exact kpair_mem_iff.mpr ⟨hi, h i hi⟩
    · intro i hi
      refine ⟨internalGodelTupleRead i z, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩, ?_⟩
      intro y hy
      exact (kpair_mem_classFunctionRestriction.mp hy).2

theorem internalGodelTupleCode_decode {n z : V} (hz : IsInternalGodelTuple n z) :
    internalGodelTupleCode n (internalGodelTupleDecode n z) = z := by
  symm
  exact internalGodelTupleCode_eq_of_reads hz.1 hz
    (fun _ hi ↦ (internalGodelTupleDecode_value hi).symm)

theorem internalGodelTupleDecode_code {A n v : V} (hv : IsInternalAssignment A n v) :
    internalGodelTupleDecode n (internalGodelTupleCode n v) = v := by
  have hDecode : internalGodelTupleDecode n (internalGodelTupleCode n v) ∈ A ^ n := by
    apply (internalGodelTupleDecode_mem_function_iff _ _ _).mpr
    intro i hi
    rw [(internalGodelTupleCode_spec hv.1 v).2 i hi]
    exact range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hi)
  apply function_ext hDecode hv.2
  intro i hi y _hy hiy
  let := IsFunction.of_mem hv.2
  apply (IsFunction.value_eq_iff_kpair_mem (show i ∈ domain v by
    rw [domain_eq_of_mem_function hv.2]
    exact hi)).mp
  have hVal := value_eq_of_kpair_mem hDecode hiy
  rw [internalGodelTupleDecode_value hi, (internalGodelTupleCode_spec hv.1 v).2 i hi] at hVal
  exact hVal

theorem internalGodelTupleCode_inj {A n v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A n w) :
    internalGodelTupleCode n v = internalGodelTupleCode n w ↔ v = w := by
  constructor
  · intro h
    have hDecode := congrArg (internalGodelTupleDecode n) h
    simpa only [internalGodelTupleDecode_code hv, internalGodelTupleDecode_code hw] using hDecode
  · rintro rfl
    rfl

/-- Native product iteration, retaining the empty tuple as its zero
coordinate product. Every internal finite arity is covered. -/
noncomputable def internalGodelTupleProductHistory (A : V) : V :=
  omegaClassIteration (fun X ↦ X ×ˢ A) (by zdef) ({∅} : V)

instance internalGodelTupleProductHistory.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleProductHistory := by
  have hd : ℒₛₑₜ-relation[V] (fun f A ↦
      IsOmegaClassIteration (fun X ↦ X ×ˢ A) ({∅} : V) f) := by
    unfold IsOmegaClassIteration
    zdef
  apply hd.of_iff
  intro e
  change e 0 = internalGodelTupleProductHistory (e 1) ↔ _
  constructor
  · intro h
    rw [h]
    exact omegaClassIteration_spec _ _ _
  · intro h
    exact h.unique (omegaClassIteration_spec _ _ _)

noncomputable def internalGodelTupleProduct (n A : V) : V :=
  (internalGodelTupleProductHistory A) ‘ n

instance internalGodelTupleProduct.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleProduct := by
  unfold internalGodelTupleProduct
  zdef

@[simp] theorem internalGodelTupleProduct_zero (A : V) :
    internalGodelTupleProduct (0 : V) A = {∅} :=
  (omegaClassIteration_spec (fun X ↦ X ×ˢ A) (by zdef) ({∅} : V)).2.2.1

theorem internalGodelTupleProduct_succ {n : V} (hn : n ∈ (ω : V)) (A : V) :
    internalGodelTupleProduct (succ n) A = internalGodelTupleProduct n A ×ˢ A :=
  (omegaClassIteration_spec (fun X ↦ X ×ˢ A) (by zdef) ({∅} : V)).2.2.2 n hn

theorem mem_internalGodelTupleProduct_iff_reads {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
  have hAll : ∀ n ∈ (ω : V), ∀ A z : V,
      z ∈ internalGodelTupleProduct n A ↔
        IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A := by
    apply naturalNumber_induction (P := fun n ↦ ∀ A z : V,
      z ∈ internalGodelTupleProduct n A ↔
        IsInternalGodelTuple n z ∧ ∀ i ∈ n, internalGodelTupleRead i z ∈ A) (by zdef)
    · intro A z
      rw [internalGodelTupleProduct_zero, mem_singleton_iff, isInternalGodelTuple_zero]
      constructor
      · intro h
        exact ⟨h, fun _ hi ↦ False.elim (not_mem_empty (by simpa only [zero_def] using hi))⟩
      · exact And.left
    · intro n hn ih A z
      rw [internalGodelTupleProduct_succ hn]
      constructor
      · intro h
        obtain ⟨t, ht, x, hx, rfl⟩ := mem_prod_iff.mp h
        have ht' := (ih A t).mp ht
        refine ⟨(isInternalGodelTuple_succ_kpair hn t x).mpr ht'.1, ?_⟩
        intro i hi
        rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
        · simpa only [internalGodelTupleRead_zero, kpair.π₂_kpair] using hx
        · simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hj)]
            using ht'.2 j hj
      · rintro ⟨hShape, hReads⟩
        obtain ⟨t, x, ht, rfl⟩ := (isInternalGodelTuple_succ_iff hn).mp hShape
        apply kpair_mem_iff.mpr
        constructor
        · apply (ih A t).mpr
          refine ⟨ht, ?_⟩
          intro i hi
          have hRead := hReads (succ i) (native_succ_mem_succ hn hi)
          simpa only [internalGodelTupleRead_succ_kpair (IsOrdinal.ω.transitive _ hn _ hi)]
            using hRead
        · have hRead := hReads 0 (native_zero_mem_succ hn)
          simpa only [internalGodelTupleRead_zero, kpair.π₂_kpair] using hRead
  exact hAll n hn A z

/-- Exact box recognition: shape and all decoded values are checked,
including zero arity and internally nonstandard finite arities. -/
theorem mem_internalGodelTupleProduct_iff {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      IsInternalGodelTuple n z ∧ internalGodelTupleDecode n z ∈ A ^ n := by
  rw [mem_internalGodelTupleProduct_iff_reads hn, internalGodelTupleDecode_mem_function_iff]

theorem internalGodelTupleCode_mem_product_iff {n : V} (hn : n ∈ (ω : V)) (A v : V) :
    internalGodelTupleCode n v ∈ internalGodelTupleProduct n A ↔ ∀ i ∈ n, v ‘ i ∈ A := by
  rw [mem_internalGodelTupleProduct_iff_reads hn]
  have hSpec := internalGodelTupleCode_spec hn v
  simp only [hSpec.1, true_and]
  constructor
  · intro h i hi
    simpa only [hSpec.2 i hi] using h i hi
  · intro h i hi
    simpa only [hSpec.2 i hi] using h i hi

/-- Encoding and decoding give the exact native box bijection. The
companion injectivity and decode-code laws cover genuine assignments. -/
theorem mem_internalGodelTupleProduct_iff_exists {n : V} (hn : n ∈ (ω : V)) (A z : V) :
    z ∈ internalGodelTupleProduct n A ↔
      ∃ v ∈ A ^ n, z = internalGodelTupleCode n v := by
  constructor
  · intro hz
    obtain ⟨hShape, hDecode⟩ := (mem_internalGodelTupleProduct_iff hn A z).mp hz
    exact ⟨internalGodelTupleDecode n z, hDecode, (internalGodelTupleCode_decode hShape).symm⟩
  · rintro ⟨v, hv, rfl⟩
    apply (internalGodelTupleCode_mem_product_iff hn A v).mpr
    intro i hi
    exact range_subset_of_mem_function hv _ (value_mem_range hv hi)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Local native expression parsing. Each test is an exact constructor
equality, so malformed pairs cannot acquire arbitrary extra branches. -/
def internalGodelVariableNode (c : V) : Prop := c = internalGodelVar (kpair.π₂ c)
def internalGodelBinaryNode (c : V) : Prop :=
  c = internalGodelBinary (kpair.π₁ (kpair.π₂ c))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ c))) (kpair.π₂ (kpair.π₂ (kpair.π₂ c)))
def internalGodelUnaryNode (c : V) : Prop :=
  c = internalGodelUnary (kpair.π₁ (kpair.π₂ c)) (kpair.π₂ (kpair.π₂ c))

instance internalGodelVariableNode.definable : ℒₛₑₜ-predicate[V] internalGodelVariableNode := by
  unfold internalGodelVariableNode; zdef
instance internalGodelBinaryNode.definable : ℒₛₑₜ-predicate[V] internalGodelBinaryNode := by
  unfold internalGodelBinaryNode; zdef
instance internalGodelUnaryNode.definable : ℒₛₑₜ-predicate[V] internalGodelUnaryNode := by
  unfold internalGodelUnaryNode; zdef

/-- One total evaluation step. The raw assignment is read only at
variable nodes. Invalid local constructor shapes have the empty default;
invalid operation labels have the explicit defaults of the dispatchers. -/
noncomputable def internalGodelEvalStep (e c h : V) : V := by
  classical
  exact if internalGodelVariableNode c then e ‘ (kpair.π₂ c)
    else if internalGodelBinaryNode c then
      internalGodelBinaryValue (kpair.π₁ (kpair.π₂ c))
        (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
        (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))
    else if internalGodelUnaryNode c then
      internalGodelUnaryValue (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))
    else ∅

instance internalGodelEvalStep.definable : ℒₛₑₜ-function₃[V] internalGodelEvalStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z e c h ↦
      (internalGodelVariableNode c ∧ z = e ‘ (kpair.π₂ c)) ∨
      (¬internalGodelVariableNode c ∧ internalGodelBinaryNode c ∧
        z = internalGodelBinaryValue (kpair.π₁ (kpair.π₂ c))
          (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧ internalGodelUnaryNode c ∧
        z = internalGodelUnaryValue (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        ¬internalGodelUnaryNode c ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelEvalStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelEvalStep
  split_ifs <;> simp_all

/-- Genuine internal rank recursion on native set trees. This is total
on all raw codes and raw assignment graphs; no external syntax decoding,
standardness assumption, or semantic-comprehension constructor occurs. -/
noncomputable def internalGodelEval (e c : V) : V :=
  rankRecursion (internalGodelEvalStep e) (by zdef) c

instance internalGodelEval.definable : ℒₛₑₜ-function₂[V] internalGodelEval :=
  rankRecursion_parameter_definable internalGodelEvalStep internalGodelEvalStep.definable

/-- The evaluator is certified by an actual internal functional history
on a lower-rank-closed set, including internally nonstandard trees. -/
theorem internalGodelEval_eq_iff (e c z : V) :
    z = internalGodelEval e c ↔ ∃ f : V,
      IsRankRecursionGraph (internalGodelEvalStep e) f ∧ ⟨c, z⟩ₖ ∈ f :=
  rankRecursion_eq_iff _ _ _ _

private theorem tag_one_ne_zero : (1 : V) ≠ 0 := one_ne_zero
private theorem p2_tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
private theorem p2_tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelEval_var (e i : V) :
    internalGodelEval e (internalGodelVar i) = e ‘ i := by
  rw [internalGodelEval, rankRecursion_eq]
  simp [internalGodelEvalStep, internalGodelVariableNode, internalGodelVar]

@[simp] theorem internalGodelEval_binary (e o p q : V) :
    internalGodelEval e (internalGodelBinary o p q) =
      internalGodelBinaryValue o (internalGodelEval e p) (internalGodelEval e q) := by
  rw [internalGodelEval, rankRecursion_eq]
  simp only [internalGodelEvalStep, internalGodelVariableNode, internalGodelBinaryNode,
    internalGodelBinary, internalGodelVar, kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff,
    tag_one_ne_zero, false_and, ite_false, ite_true]
  exact congrArg₂ (internalGodelBinaryValue o)
    (rankRecursion_history_value (internalGodelEvalStep e) (by zdef)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelEvalStep e) (by zdef)
      (rank_lt_internalGodelBinary_right o p q))

@[simp] theorem internalGodelEval_unary (e o p : V) :
    internalGodelEval e (internalGodelUnary o p) =
      internalGodelUnaryValue o (internalGodelEval e p) := by
  rw [internalGodelEval, rankRecursion_eq]
  simp only [internalGodelEvalStep, internalGodelVariableNode, internalGodelBinaryNode,
    internalGodelUnaryNode, internalGodelUnary, internalGodelBinary, internalGodelVar,
    kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff, p2_tag_two_ne_zero, p2_tag_two_ne_one,
    false_and, ite_false, true_and, ite_true]
  exact congrArg (internalGodelUnaryValue o)
    (rankRecursion_history_value (internalGodelEvalStep e) (by zdef)
      (rank_lt_internalGodelUnary o p))

theorem internalGodelEval_of_not_node {c : V}
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) (e : V) : internalGodelEval e c = ∅ := by
  rw [internalGodelEval, rankRecursion_eq]
  simp only [internalGodelEvalStep, hv, hb, hu, ite_false]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelExpressionGrammar -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Local grammar obligations reference only the actual child histories.
Five binary and five unary labels are allowed; no other operation or
comprehension clause is present. -/
def internalGodelCheckClause (n c h : V) : Prop :=
  (internalGodelVariableNode c ∧ kpair.π₂ c ∈ n) ∨
  (internalGodelBinaryNode c ∧ kpair.π₁ (kpair.π₂ c) ∈ (5 : V) ∧
    h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))) = 1 ∧
    h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))) = 1) ∨
  (internalGodelUnaryNode c ∧ kpair.π₁ (kpair.π₂ c) ∈ (5 : V) ∧
    h ‘ (kpair.π₂ (kpair.π₂ c)) = 1)

instance internalGodelCheckClause.definable : ℒₛₑₜ-relation₃[V] internalGodelCheckClause := by
  unfold internalGodelCheckClause; zdef

noncomputable def internalGodelCheckStep (n c h : V) : V := by
  classical
  exact if internalGodelCheckClause n c h then 1 else 0

instance internalGodelCheckStep.definable : ℒₛₑₜ-function₃[V] internalGodelCheckStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z n c h ↦
    (internalGodelCheckClause n c h ∧ z = 1) ∨
      (¬internalGodelCheckClause n c h ∧ z = 0)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelCheckStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelCheckStep
  split_ifs <;> simp_all

/-- Total native recognizer, defined by the same internal rank recursion
as evaluation. It includes internally nonstandard finite trees. -/
noncomputable def internalGodelCheck (n c : V) : V :=
  rankRecursion (internalGodelCheckStep n) (by zdef) c

instance internalGodelCheck.definable : ℒₛₑₜ-function₂[V] internalGodelCheck :=
  rankRecursion_parameter_definable internalGodelCheckStep internalGodelCheckStep.definable

/-- All native finite input arities and all valid native expression trees,
not merely the range of any external quotation function. -/
def IsInternalGodelExpression (n c : V) : Prop :=
  n ∈ (ω : V) ∧ internalGodelCheck n c = 1

instance IsInternalGodelExpression.definable : ℒₛₑₜ-relation[V] IsInternalGodelExpression := by
  unfold IsInternalGodelExpression; zdef

private theorem p3_tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
private theorem p3_tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

open Classical in
@[simp] theorem internalGodelCheck_var (n i : V) :
    internalGodelCheck n (internalGodelVar i) = if i ∈ n then 1 else 0 := by
  rw [internalGodelCheck, rankRecursion_eq]
  simp [internalGodelCheckStep, internalGodelCheckClause, internalGodelVariableNode,
    internalGodelBinaryNode, internalGodelUnaryNode, internalGodelVar, internalGodelBinary,
    internalGodelUnary]

open Classical in
@[simp] theorem internalGodelCheck_binary (n o p q : V) :
    internalGodelCheck n (internalGodelBinary o p q) =
      if o ∈ (5 : V) ∧ internalGodelCheck n p = 1 ∧ internalGodelCheck n q = 1 then 1 else 0 := by
  rw [internalGodelCheck, rankRecursion_eq]
  simp only [internalGodelCheckStep, internalGodelCheckClause, internalGodelVariableNode,
    internalGodelBinaryNode, internalGodelUnaryNode, internalGodelBinary, internalGodelVar,
    internalGodelUnary, kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff, one_ne_zero,
    Ne.symm (p3_tag_two_ne_one (V := V)), false_and, false_or, or_false, true_and]
  exact congrArg₂ (fun a b : V ↦ if o ∈ (5 : V) ∧ a = 1 ∧ b = 1 then (1 : V) else 0)
    (rankRecursion_history_value (internalGodelCheckStep n) (by zdef)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelCheckStep n) (by zdef)
      (rank_lt_internalGodelBinary_right o p q))

open Classical in
@[simp] theorem internalGodelCheck_unary (n o p : V) :
    internalGodelCheck n (internalGodelUnary o p) =
      if o ∈ (5 : V) ∧ internalGodelCheck n p = 1 then 1 else 0 := by
  rw [internalGodelCheck, rankRecursion_eq]
  simp only [internalGodelCheckStep, internalGodelCheckClause, internalGodelVariableNode,
    internalGodelBinaryNode, internalGodelUnaryNode, internalGodelUnary, internalGodelVar,
    internalGodelBinary, kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff,
    p3_tag_two_ne_zero (V := V), p3_tag_two_ne_one (V := V), false_and, false_or,
    true_and]
  exact congrArg (fun a : V ↦ if o ∈ (5 : V) ∧ a = 1 then (1 : V) else 0)
    (rankRecursion_history_value (internalGodelCheckStep n) (by zdef)
      (rank_lt_internalGodelUnary o p))

private theorem if_one_zero_eq_one (P : Prop) [Decidable P] :
    (if P then (1 : V) else 0) = 1 ↔ P := by
  by_cases h : P <;> simp [h]

theorem IsInternalGodelExpression.arity_mem_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : n ∈ (ω : V) := hc.1

@[simp] theorem isInternalGodelExpression_var_iff {n i : V} :
    IsInternalGodelExpression n (internalGodelVar i) ↔ n ∈ (ω : V) ∧ i ∈ n := by
  classical
  simp only [IsInternalGodelExpression, internalGodelCheck_var, if_one_zero_eq_one]

@[simp] theorem isInternalGodelExpression_binary_iff {n o p q : V} :
    IsInternalGodelExpression n (internalGodelBinary o p q) ↔
      o ∈ (5 : V) ∧ IsInternalGodelExpression n p ∧ IsInternalGodelExpression n q := by
  classical
  simp only [IsInternalGodelExpression, internalGodelCheck_binary, if_one_zero_eq_one]
  tauto

@[simp] theorem isInternalGodelExpression_unary_iff {n o p : V} :
    IsInternalGodelExpression n (internalGodelUnary o p) ↔
      o ∈ (5 : V) ∧ IsInternalGodelExpression n p := by
  classical
  simp only [IsInternalGodelExpression, internalGodelCheck_unary, if_one_zero_eq_one]
  tauto

theorem IsInternalGodelExpression.cases {n c : V} (hc : IsInternalGodelExpression n c) :
    (∃ i ∈ n, c = internalGodelVar i) ∨
      (∃ o ∈ (5 : V), ∃ p q, c = internalGodelBinary o p q ∧
        IsInternalGodelExpression n p ∧ IsInternalGodelExpression n q) ∨
      (∃ o ∈ (5 : V), ∃ p, c = internalGodelUnary o p ∧ IsInternalGodelExpression n p) := by
  classical
  have hCheck := hc.2
  rw [internalGodelCheck, rankRecursion_eq] at hCheck
  have hClause : internalGodelCheckClause n c
      (classFunctionRestriction (rankRecursion (internalGodelCheckStep n) (by zdef))
        (rankRecursion.definable _ _) (cumulativeHierarchy (rank c))) :=
    (if_one_zero_eq_one _).mp hCheck
  rcases hClause with ⟨hv, hi⟩ | ⟨hb, ho, _⟩ | ⟨hu, ho, _⟩
  · exact Or.inl ⟨_, hi, hv⟩
  · have hChildren := isInternalGodelExpression_binary_iff.mp (hb ▸ hc)
    exact Or.inr (Or.inl ⟨_, ho, _, _, hb, hChildren.2⟩)
  · have hChild := isInternalGodelExpression_unary_iff.mp (hu ▸ hc)
    exact Or.inr (Or.inr ⟨_, ho, _, hu, hChild.2⟩)

/-- Native structural induction requires a definable induction property.
It therefore uses internal Foundation, not external well-foundedness of
the model's membership relation or standardness of expression depth. -/
theorem IsInternalGodelExpression.induction (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hVar : ∀ n i, n ∈ (ω : V) → i ∈ n → P n (internalGodelVar i))
    (hBinary : ∀ n o p q, o ∈ (5 : V) → IsInternalGodelExpression n p →
      IsInternalGodelExpression n q → P n p → P n q → P n (internalGodelBinary o p q))
    (hUnary : ∀ n o p, o ∈ (5 : V) → IsInternalGodelExpression n p →
      P n p → P n (internalGodelUnary o p))
    {n c : V} (hc : IsInternalGodelExpression n c) : P n c := by
  let := hP
  have hAll : ∀ c : V, True → ∀ n, IsInternalGodelExpression n c → P n c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n, IsInternalGodelExpression n c → P n c) (by zdef)
    intro c _ ih n hc
    rcases hc.cases with ⟨i, hi, rfl⟩ | ⟨o, ho, p, q, rfl, hp, hq⟩ | ⟨o, ho, p, rfl, hp⟩
    · exact hVar n i hc.1 hi
    · exact hBinary n o p q ho hp hq
        (ih p trivial (rank_lt_internalGodelBinary_left o p q) n hp)
        (ih q trivial (rank_lt_internalGodelBinary_right o p q) n hq)
    · exact hUnary n o p ho hp (ih p trivial (rank_lt_internalGodelUnary o p) n hp)
  exact hAll c trivial n hc

/-- Enlarging a native finite input context preserves the same code. -/
theorem IsInternalGodelExpression.mono_arity {n m c : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V)) (hnm : n ⊆ m) :
    IsInternalGodelExpression m c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c →
      ∀ m, m ∈ (ω : V) → n ⊆ m → IsInternalGodelExpression m c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ m, m ∈ (ω : V) → n ⊆ m → IsInternalGodelExpression m c)
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi m hm hnm
      exact isInternalGodelExpression_var_iff.mpr ⟨hm, hnm i hi⟩
    · intro n o p q ho _hp _hq ihp ihq m hm hnm
      exact isInternalGodelExpression_binary_iff.mpr ⟨ho, ihp m hm hnm, ihq m hm hnm⟩
    · intro n o p ho _hp ihp m hm hnm
      exact isInternalGodelExpression_unary_iff.mpr ⟨ho, ihp m hm hnm⟩
  exact hAll n c hc m hm hnm

/-- Valid expressions read exactly their native input context. The raw
assignment graphs may differ everywhere else and need not be functions. -/
theorem IsInternalGodelExpression.eval_congr {n c e f : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, e ‘ i = f ‘ i) :
    internalGodelEval e c = internalGodelEval f c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ e f,
      (∀ i ∈ n, e ‘ i = f ‘ i) → internalGodelEval e c = internalGodelEval f c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ e f, (∀ i ∈ n, e ‘ i = f ‘ i) → internalGodelEval e c = internalGodelEval f c)
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi e f hValues
      simpa only [internalGodelEval_var] using hValues i hi
    · intro n o p q _ho _hp _hq ihp ihq e f hValues
      simpa only [internalGodelEval_binary] using
        congrArg₂ (internalGodelBinaryValue o) (ihp e f hValues) (ihq e f hValues)
    · intro n o p _ho _hp ihp e f hValues
      simpa only [internalGodelEval_unary] using
        congrArg (internalGodelUnaryValue o) (ihp e f hValues)
  exact hAll n c hc e f hValues

end
end FFL.FirstOrder.SetTheory

/-! ### GodelInternalTemplates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Instantiate a fixed external ten-operation template by arbitrary
native expression codes. Its arguments may have internally nonstandard
depth and arity; they are not decoded into external syntax. -/
noncomputable def GodelExpr.internalCode {ι : Type*} :
    GodelExpr ι → (ι → V) → V
  | .var i, c => c i
  | .doubleton E F, c => internalGodelBinary 0 (E.internalCode c) (F.internalCode c)
  | .prod E F, c => internalGodelBinary 1 (E.internalCode c) (F.internalCode c)
  | .membershipRestriction E F, c => internalGodelBinary 2 (E.internalCode c) (F.internalCode c)
  | .diff E F, c => internalGodelBinary 3 (E.internalCode c) (F.internalCode c)
  | .inter E F, c => internalGodelBinary 4 (E.internalCode c) (F.internalCode c)
  | .sUnion E, c => internalGodelUnary 0 (E.internalCode c)
  | .domain E, c => internalGodelUnary 1 (E.internalCode c)
  | .inverse E, c => internalGodelUnary 2 (E.internalCode c)
  | .tripleCycle E, c => internalGodelUnary 3 (E.internalCode c)
  | .tripleSwap E, c => internalGodelUnary 4 (E.internalCode c)

/-- Fixed templates preserve zdef of a family of native code
arguments. Only the finitely many arguments used by the template matter. -/
theorem GodelExpr.internalCode_function_definable {ι : Type*} {k : ℕ}
    (E : GodelExpr ι) (f : ι → (Fin k → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun x ↦ E.internalCode (fun i ↦ f i x)) := by
  induction E with
  | var i => exact hf i
  | doubleton E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 0) hE hF
  | prod E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 1) hE hF
  | membershipRestriction E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 2) hE hF
  | diff E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 3) hE hF
  | inter E F hE hF =>
    exact Language.DefinableFunction₃.comp (F := internalGodelBinary)
      (Language.DefinableFunction.const 4) hE hF
  | sUnion E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 0) hE
  | domain E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 1) hE
  | inverse E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 2) hE
  | tripleCycle E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 3) hE
  | tripleSwap E hE =>
    exact Language.DefinableFunction₂.comp (F := internalGodelUnary)
      (Language.DefinableFunction.const 4) hE


theorem GodelExpr.internalCode_definable {ι : Type*} (E : GodelExpr ι)
    (f : ι → V → V) (hf : ∀ i, ℒₛₑₜ-function₁[V] (f i)) :
    ℒₛₑₜ-function₁[V] (fun x ↦ E.internalCode (fun i ↦ f i x)) :=
  E.internalCode_function_definable (fun i e ↦ f i (e 0)) hf

/-- Every fixed operation template preserves first-order zdef
of its inputs. This is ordinary class-function zdef, distinct
from the stronger literal bounded substitution certificates. -/
theorem GodelExpr.eval_function_definable {ι : Type*} {k : ℕ}
    (E : GodelExpr ι) (f : ι → (Fin k → V) → V)
    (hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i)) :
    Language.DefinableFunction ℒₛₑₜ (fun x ↦ E.eval (fun i ↦ f i x)) := by
  induction E with
  | var i => exact hf i
  | doubleton E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.doubleton) hE hF
  | prod E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.prod) hE hF
  | membershipRestriction E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.membershipRestriction) hE hF
  | diff E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.sdiff) hE hF
  | inter E F hE hF =>
    exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.inter) hE hF
  | sUnion E hE =>
    exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.sUnion) hE
  | domain E hE =>
    exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.domain) hE
  | inverse E hE =>
    exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.inverse) hE
  | tripleCycle E hE =>
    exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.tripleCycle) hE
  | tripleSwap E hE =>
    exact Language.DefinableFunction₁.comp (L := ℒₛₑₜ) (M := V) (k := k)
      (F := FFL.FirstOrder.SetTheory.tripleSwap) hE


theorem GodelExpr.eval_definable {ι : Type*} (E : GodelExpr ι)
    (f : ι → V → V) (hf : ∀ i, ℒₛₑₜ-function₁[V] (f i)) :
    ℒₛₑₜ-function₁[V] (fun x ↦ E.eval (fun i ↦ f i x)) :=
  E.eval_function_definable (fun i e ↦ f i (e 0)) hf


private theorem opcode_mem_five (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩

theorem GodelExpr.internalCode_valid {ι : Type*} (E : GodelExpr ι)
    {n : V} (c : ι → V) (hc : ∀ i, IsInternalGodelExpression n (c i)) :
    IsInternalGodelExpression n (E.internalCode c) := by
  induction E with
  | var i => exact hc i
  | doubleton E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 0, hE, hF⟩
  | prod E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 1, hE, hF⟩
  | membershipRestriction E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 2, hE, hF⟩
  | diff E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 3, hE, hF⟩
  | inter E F hE hF =>
    exact isInternalGodelExpression_binary_iff.mpr ⟨opcode_mem_five 4, hE, hF⟩
  | sUnion E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 0, hE⟩
  | domain E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 1, hE⟩
  | inverse E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 2, hE⟩
  | tripleCycle E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 3, hE⟩
  | tripleSwap E hE =>
    exact isInternalGodelExpression_unary_iff.mpr ⟨opcode_mem_five 4, hE⟩

/-- Exact native evaluation of an instantiated template, for arbitrary
raw environments and arbitrary native argument codes. -/
theorem GodelExpr.eval_internalCode {ι : Type*} (E : GodelExpr ι)
    (c : ι → V) (e : V) :
    internalGodelEval e (E.internalCode c) =
      E.eval (fun i ↦ internalGodelEval e (c i)) := by
  induction E <;> simp_all only [internalCode, GodelExpr.eval,
    internalGodelEval_binary, internalGodelEval_unary,
    internalGodelBinaryValue_zero, internalGodelBinaryValue_one,
    internalGodelBinaryValue_two, internalGodelBinaryValue_three, internalGodelBinaryValue_four,
    internalGodelUnaryValue_zero, internalGodelUnaryValue_one,
    internalGodelUnaryValue_two, internalGodelUnaryValue_three, internalGodelUnaryValue_four]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelReindexing -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One step of native variable reindexing. Constructor shapes are rebuilt,
not evaluated. The raw graph `σ` is consulted only at variable nodes;
malformed local shapes have the empty default. -/
noncomputable def internalGodelReindexStep (σ c h : V) : V := by
  classical
  exact if internalGodelVariableNode c then internalGodelVar (σ ‘ (kpair.π₂ c))
    else if internalGodelBinaryNode c then
      internalGodelBinary (kpair.π₁ (kpair.π₂ c))
        (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
        (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))
    else if internalGodelUnaryNode c then
      internalGodelUnary (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))
    else ∅

instance internalGodelReindexStep.definable :
    ℒₛₑₜ-function₃[V] internalGodelReindexStep := by
  have hd : ℒₛₑₜ-relation₄[V] (fun z σ c h ↦
      (internalGodelVariableNode c ∧ z = internalGodelVar (σ ‘ (kpair.π₂ c))) ∨
      (¬internalGodelVariableNode c ∧ internalGodelBinaryNode c ∧
        z = internalGodelBinary (kpair.π₁ (kpair.π₂ c))
          (h ‘ (kpair.π₁ (kpair.π₂ (kpair.π₂ c))))
          (h ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ c))))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        internalGodelUnaryNode c ∧ z = internalGodelUnary
          (kpair.π₁ (kpair.π₂ c)) (h ‘ (kpair.π₂ (kpair.π₂ c)))) ∨
      (¬internalGodelVariableNode c ∧ ¬internalGodelBinaryNode c ∧
        ¬internalGodelUnaryNode c ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalGodelReindexStep (v 1) (v 2) (v 3) ↔ _
  unfold internalGodelReindexStep
  split_ifs <;> simp_all

/-- Variable renaming by genuine internal rank recursion. The native
arity and depth need not be externally standard. This is total even for
raw graphs that are not functions and raw codes outside the grammar. -/
noncomputable def internalGodelReindex (σ c : V) : V :=
  rankRecursion (internalGodelReindexStep σ) (by zdef) c

instance internalGodelReindex.definable :
    ℒₛₑₜ-function₂[V] internalGodelReindex :=
  rankRecursion_parameter_definable internalGodelReindexStep
    internalGodelReindexStep.definable

/-- A set-sized native history certifies the complete reindexing value. -/
theorem internalGodelReindex_eq_iff (σ c z : V) :
    z = internalGodelReindex σ c ↔ ∃ f : V,
      IsRankRecursionGraph (internalGodelReindexStep σ) f ∧ ⟨c, z⟩ₖ ∈ f :=
  rankRecursion_eq_iff _ _ _ _

private theorem p5_tag_two_ne_zero : (2 : V) ≠ 0 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 0).not.mpr (by decide)
private theorem p5_tag_two_ne_one : (2 : V) ≠ 1 :=
  (SetSyntaxQuotation.natCode_eq_iff 2 1).not.mpr (by decide)

@[simp] theorem internalGodelReindex_var (σ i : V) :
    internalGodelReindex σ (internalGodelVar i) = internalGodelVar (σ ‘ i) := by
  rw [internalGodelReindex, rankRecursion_eq]
  simp [internalGodelReindexStep, internalGodelVariableNode, internalGodelVar]

@[simp] theorem internalGodelReindex_binary (σ o p q : V) :
    internalGodelReindex σ (internalGodelBinary o p q) =
      internalGodelBinary o (internalGodelReindex σ p) (internalGodelReindex σ q) := by
  rw [internalGodelReindex, rankRecursion_eq]
  simp only [internalGodelReindexStep, internalGodelVariableNode, internalGodelBinaryNode,
    internalGodelBinary, internalGodelVar, kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff,
    one_ne_zero, false_and, ite_false, ite_true]
  simpa only [internalGodelReindex, internalGodelBinary, true_and] using And.intro
    (rankRecursion_history_value (internalGodelReindexStep σ) (by zdef)
      (rank_lt_internalGodelBinary_left o p q))
    (rankRecursion_history_value (internalGodelReindexStep σ) (by zdef)
      (rank_lt_internalGodelBinary_right o p q))

@[simp] theorem internalGodelReindex_unary (σ o p : V) :
    internalGodelReindex σ (internalGodelUnary o p) =
      internalGodelUnary o (internalGodelReindex σ p) := by
  rw [internalGodelReindex, rankRecursion_eq]
  simp only [internalGodelReindexStep, internalGodelVariableNode, internalGodelBinaryNode,
    internalGodelUnaryNode, internalGodelUnary, internalGodelBinary, internalGodelVar,
    kpair.π₂_kpair, kpair.π₁_kpair, kpair_iff, p5_tag_two_ne_zero, p5_tag_two_ne_one,
    false_and, ite_false, true_and, ite_true]
  exact rankRecursion_history_value (internalGodelReindexStep σ) (by zdef)
    (rank_lt_internalGodelUnary o p)

theorem internalGodelReindex_of_not_node {c : V}
    (hv : ¬internalGodelVariableNode c) (hb : ¬internalGodelBinaryNode c)
    (hu : ¬internalGodelUnaryNode c) (σ : V) : internalGodelReindex σ c = ∅ := by
  rw [internalGodelReindex, rankRecursion_eq]
  simp only [internalGodelReindexStep, hv, hb, hu, ite_false]

/-- Pointwise context preservation suffices: unused parts of the raw
reindexing graph are irrelevant, and no functional-graph hypothesis is needed. -/
theorem IsInternalGodelExpression.reindex_of_values {n m c σ : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V))
    (hValues : ∀ i ∈ n, σ ‘ i ∈ m) :
    IsInternalGodelExpression m (internalGodelReindex σ c) := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ m σ,
      m ∈ (ω : V) → (∀ i ∈ n, σ ‘ i ∈ m) →
      IsInternalGodelExpression m (internalGodelReindex σ c) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ m σ, m ∈ (ω : V) → (∀ i ∈ n, σ ‘ i ∈ m) →
        IsInternalGodelExpression m (internalGodelReindex σ c))
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi m σ hm hValues
      simpa only [internalGodelReindex_var, isInternalGodelExpression_var_iff] using
        And.intro hm (hValues i hi)
    · intro n o p q ho _hp _hq ihp ihq m σ hm hValues
      simpa only [internalGodelReindex_binary, isInternalGodelExpression_binary_iff] using
        And.intro ho (And.intro (ihp m σ hm hValues) (ihq m σ hm hValues))
    · intro n o p ho _hp ihp m σ hm hValues
      simpa only [internalGodelReindex_unary, isInternalGodelExpression_unary_iff] using
        And.intro ho (ihp m σ hm hValues)
  exact hAll n c hc m σ hm hValues

/-- The usual native function formulation of context reindexing. -/
theorem IsInternalGodelExpression.reindex {n m c σ : V}
    (hc : IsInternalGodelExpression n c) (hm : m ∈ (ω : V)) (hσ : σ ∈ m ^ n) :
    IsInternalGodelExpression m (internalGodelReindex σ c) :=
  hc.reindex_of_values hm
    (fun _i hi ↦ range_subset_of_mem_function hσ _ (value_mem_range hσ hi))

/-- Evaluation commutes with native reindexing whenever the two raw
environments agree after reindexing on the source context. -/
theorem IsInternalGodelExpression.eval_reindex {n c σ e f : V}
    (hc : IsInternalGodelExpression n c)
    (hValues : ∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) :
    internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ e f,
      (∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) →
      internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ e f, (∀ i ∈ n, e ‘ i = f ‘ (σ ‘ i)) →
        internalGodelEval f (internalGodelReindex σ c) = internalGodelEval e c)
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi σ e f hValues
      simpa only [internalGodelReindex_var, internalGodelEval_var] using (hValues i hi).symm
    · intro n o p q _ho _hp _hq ihp ihq σ e f hValues
      simpa only [internalGodelReindex_binary, internalGodelEval_binary] using
        congrArg₂ (internalGodelBinaryValue o) (ihp σ e f hValues) (ihq σ e f hValues)
    · intro n o p _ho _hp ihp σ e f hValues
      simpa only [internalGodelReindex_unary, internalGodelEval_unary] using
        congrArg (internalGodelUnaryValue o) (ihp σ e f hValues)
  exact hAll n c hc σ e f hValues

/-- Reindexing reads only variable indices in the native source context. -/
theorem IsInternalGodelExpression.reindex_congr {n c σ τ : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, σ ‘ i = τ ‘ i) :
    internalGodelReindex σ c = internalGodelReindex τ c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ τ,
      (∀ i ∈ n, σ ‘ i = τ ‘ i) → internalGodelReindex σ c = internalGodelReindex τ c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ τ, (∀ i ∈ n, σ ‘ i = τ ‘ i) →
        internalGodelReindex σ c = internalGodelReindex τ c)
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi σ τ hValues
      simpa only [internalGodelReindex_var] using congrArg internalGodelVar (hValues i hi)
    · intro n o p q _ho _hp _hq ihp ihq σ τ hValues
      simpa only [internalGodelReindex_binary] using
        congrArg₂ (internalGodelBinary o) (ihp σ τ hValues) (ihq σ τ hValues)
    · intro n o p _ho _hp ihp σ τ hValues
      simpa only [internalGodelReindex_unary] using
        congrArg (internalGodelUnary o) (ihp σ τ hValues)
  exact hAll n c hc σ τ hValues

/-- A raw graph acting identically on the context leaves the syntax unchanged. -/
theorem IsInternalGodelExpression.reindex_eq_self {n c σ : V}
    (hc : IsInternalGodelExpression n c) (hValues : ∀ i ∈ n, σ ‘ i = i) :
    internalGodelReindex σ c = c := by
  have hAll : ∀ n c : V, IsInternalGodelExpression n c → ∀ σ,
      (∀ i ∈ n, σ ‘ i = i) → internalGodelReindex σ c = c := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ σ, (∀ i ∈ n, σ ‘ i = i) → internalGodelReindex σ c = c)
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi σ hValues
      simpa only [internalGodelReindex_var] using congrArg internalGodelVar (hValues i hi)
    · intro n o p q _ho _hp _hq ihp ihq σ hValues
      simpa only [internalGodelReindex_binary] using
        congrArg₂ (internalGodelBinary o) (ihp σ hValues) (ihq σ hValues)
    · intro n o p _ho _hp ihp σ hValues
      simpa only [internalGodelReindex_unary] using
        congrArg (internalGodelUnary o) (ihp σ hValues)
  exact hAll n c hc σ hValues

end
end FFL.FirstOrder.SetTheory

/-! ### GodelNativeTemplateIteration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One two-input template step, with its second input fixed. -/
noncomputable def godelTemplateValue (E : GodelExpr (Fin 2)) (p x : V) : V :=
  E.eval ![x, p]

instance godelTemplateValue.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₂[V] (godelTemplateValue (V := V) E) := by
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 2 → V ↦ E.eval ![v 1, v 0])
  have h := E.eval_function_definable ![(fun v : Fin 2 → V ↦ v 1), (fun v : Fin 2 → V ↦ v 0)]
    (Fin.cases (Language.DefinableFunction.projection 1)
      (Fin.cases (Language.DefinableFunction.projection 0) (fun i ↦ Fin.elim0 i)))
  convert h using 1
  funext v
  apply congrArg E.eval
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i

/-- The identical step on native expression codes uses only actual
constructors from the ten-operation grammar. -/
noncomputable def internalGodelTemplateStep (E : GodelExpr (Fin 2)) (p c : V) : V :=
  E.internalCode ![c, p]

instance internalGodelTemplateStep.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₂[V] (internalGodelTemplateStep (V := V) E) := by
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 2 → V ↦ E.internalCode ![v 1, v 0])
  have h := E.internalCode_function_definable ![(fun v : Fin 2 → V ↦ v 1), (fun v : Fin 2 → V ↦
    v 0)]
    (Fin.cases (Language.DefinableFunction.projection 1)
      (Fin.cases (Language.DefinableFunction.projection 0) (fun i ↦ Fin.elim0 i)))
  convert h using 1
  funext v
  apply congrArg E.internalCode
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)) i


/-- Iteration of the actual set operation over the whole native omega. -/
noncomputable def godelTemplateIterate (E : GodelExpr (Fin 2)) (p i x : V) : V :=
  (omegaClassIteration (godelTemplateValue E p) (by zdef) x) ‘ i

instance godelTemplateIterate.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₃[V] (godelTemplateIterate (V := V) E) := by
  let H : V → V → V := fun p x ↦
    omegaClassIteration (godelTemplateValue E p) (by zdef) x
  have hHistory : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable (godelTemplateValue (V :=
      V) E) (godelTemplateValue.definable E)
  let := hHistory
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 3 → V ↦ value (H (v 0) (v 2)) (v 1))
  exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := value)
    (Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := H)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)

@[simp] theorem godelTemplateIterate_zero (E : GodelExpr (Fin 2)) (p x : V) :
    godelTemplateIterate E p (0 : V) x = x :=
  (omegaClassIteration_spec (godelTemplateValue E p) (by zdef) x).2.2.1

theorem godelTemplateIterate_succ (E : GodelExpr (Fin 2))
    (p x : V) {i : V} (hi : i ∈ (ω : V)) :
    godelTemplateIterate E p (succ i) x =
      godelTemplateValue E p (godelTemplateIterate E p i x) :=
  (omegaClassIteration_spec (godelTemplateValue E p) (by zdef) x).2.2.2 i hi

/-- An internally finite iteration of template instantiation. There is
no new iteration constructor in the expression language: this function
returns the fully expanded native code after i constructor steps. -/
noncomputable def internalGodelTemplateIterate (E : GodelExpr (Fin 2)) (p i c : V) : V :=
  (omegaClassIteration (internalGodelTemplateStep E p) (by zdef) c) ‘ i

instance internalGodelTemplateIterate.definable (E : GodelExpr (Fin 2)) :
    ℒₛₑₜ-function₃[V] (internalGodelTemplateIterate (V := V) E) := by
  let H : V → V → V := fun p x ↦
    omegaClassIteration (internalGodelTemplateStep E p) (by zdef) x
  have hHistory : ℒₛₑₜ-function₂[V] H :=
    omegaClassIteration_parameter_definable (internalGodelTemplateStep (V :=
      V) E) (internalGodelTemplateStep.definable E)
  let := hHistory
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 3 → V ↦ value (H (v 0) (v 2)) (v 1))
  exact Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := value)
    (Language.DefinableFunction₂.comp (L := ℒₛₑₜ) (M := V) (k := 3) (F := H)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.projection 1)

@[simp] theorem internalGodelTemplateIterate_zero (E : GodelExpr (Fin 2)) (p c : V) :
    internalGodelTemplateIterate E p (0 : V) c = c :=
  (omegaClassIteration_spec (internalGodelTemplateStep E p) (by zdef) c).2.2.1

theorem internalGodelTemplateIterate_succ (E : GodelExpr (Fin 2))
    (p c : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelTemplateIterate E p (succ i) c =
      E.internalCode ![internalGodelTemplateIterate E p i c, p] :=
  (omegaClassIteration_spec (internalGodelTemplateStep E p) (by zdef) c).2.2.2 i hi

/-- Genuine native typing is preserved for every internal natural
iteration index, not only casts of external naturals. -/
theorem internalGodelTemplateIterate_valid (E : GodelExpr (Fin 2))
    {n p i c : V} (hp : IsInternalGodelExpression n p)
    (hc : IsInternalGodelExpression n c) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression n (internalGodelTemplateIterate E p i c) := by
  have hAll : ∀ i ∈ (ω : V),
      IsInternalGodelExpression n (internalGodelTemplateIterate E p i c) := by
    apply naturalNumber_induction
      (P := fun i ↦ IsInternalGodelExpression n (internalGodelTemplateIterate E p i c))
      (by zdef)
    · simpa only [internalGodelTemplateIterate_zero] using hc
    · intro j hj ih
      rw [internalGodelTemplateIterate_succ E p c hj]
      exact E.internalCode_valid _ (Fin.cases ih (Fin.cases hp (fun k ↦ Fin.elim0 k)))
  exact hAll i hi

/-- Evaluation commutes with internally finite expansion of a template.
Both iteration indices and native argument codes may be nonstandard. -/
theorem eval_internalGodelTemplateIterate (E : GodelExpr (Fin 2))
    (p c e : V) {i : V} (hi : i ∈ (ω : V)) :
    internalGodelEval e (internalGodelTemplateIterate E p i c) =
      godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c) := by
  have hAll : ∀ i ∈ (ω : V),
      internalGodelEval e (internalGodelTemplateIterate E p i c) =
        godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c) := by
    apply naturalNumber_induction
      (P := fun i ↦ internalGodelEval e (internalGodelTemplateIterate E p i c) =
        godelTemplateIterate E (internalGodelEval e p) i (internalGodelEval e c))
      (by zdef)
    · simp only [internalGodelTemplateIterate_zero, godelTemplateIterate_zero]
    · intro j hj ih
      rw [internalGodelTemplateIterate_succ E p c hj, E.eval_internalCode,
        godelTemplateIterate_succ E (internalGodelEval e p) (internalGodelEval e c) hj]
      change E.eval (fun k : Fin 2 ↦ internalGodelEval e (![internalGodelTemplateIterate E p j c,
        p] k)) =
        E.eval ![godelTemplateIterate E (internalGodelEval e p) j (internalGodelEval e c),
          internalGodelEval e p]
      apply congrArg E.eval
      funext k
      exact Fin.cases ih (Fin.cases rfl (fun l ↦ Fin.elim0 l)) k
  exact hAll i hi

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelGeneration -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The first native input is the carrier itself. The other inputs are
its element-parameters. The enlarged assignment carrier is only used
to store this input tuple; it is not the structure in which Def is evaluated. -/
noncomputable def internalGodelInputAssignment (A n v : V) : V :=
  assignmentPrepend (A ∪ ({A} : V)) n A v

instance internalGodelInputAssignment.definable :
    ℒₛₑₜ-function₃[V] (internalGodelInputAssignment (V := V)) := by
  change Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 3 → V ↦ assignmentPrepend (w 0 ∪ ({w 0} : V)) (w 1) (w 0) (w 2))
  exact Language.DefinableFunction₄.comp (L := ℒₛₑₜ) (M := V) (k := 3)
    (F := assignmentPrepend) (by zdef)
    (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 2)

private theorem input_assignment_over_enlargement {A n v : V}
    (hv : IsInternalAssignment A n v) :
    IsInternalAssignment (A ∪ ({A} : V)) n v :=
  ⟨hv.1, mem_function_of_mem_function_of_subset hv.2 (subset_union_left A {A})⟩

theorem internalGodelInputAssignment_valid {A n v : V}
    (hv : IsInternalAssignment A n v) :
    IsInternalAssignment (A ∪ ({A} : V)) (succ n) (internalGodelInputAssignment A n v) :=
  (input_assignment_over_enlargement hv).prepend
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

@[simp] theorem internalGodelInputAssignment_zero {A n v : V}
    (hv : IsInternalAssignment A n v) :
    (internalGodelInputAssignment A n v) ‘ (0 : V) = A :=
  assignmentPrepend_zero (input_assignment_over_enlargement hv)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))

theorem internalGodelInputAssignment_succ {A n v i : V}
    (hv : IsInternalAssignment A n v) (hi : i ∈ n) :
    (internalGodelInputAssignment A n v) ‘ (succ i) = v ‘ i :=
  assignmentPrepend_succ (input_assignment_over_enlargement hv)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))) hi


/-- Genuine internally finite generation by the ten operations. Both
the input arity and the expression depth may be nonstandard in the
ambient model. There are no comprehension or truth-oracle constructors. -/
def IsInternalGodelGenerated (A B : V) : Prop :=
  ∃ n v c : V, IsInternalAssignment A n v ∧
    IsInternalGodelExpression (succ n) c ∧
      B = internalGodelEval (internalGodelInputAssignment A n v) c

instance IsInternalGodelGenerated.definable :
    ℒₛₑₜ-relation[V] (IsInternalGodelGenerated (V := V)) := by
  unfold IsInternalGodelGenerated
  zdef

/-- Native evaluation stays in every definable operation-closed class.
Definability is needed for internal induction on nonstandard codes;
it is not imposed in the external finite-expression closure theorem. -/
theorem IsInternalGodelExpression.eval_mem_definableClass
    {U : V → Prop} (hDef : ℒₛₑₜ-predicate[V] U)
    (hU : IsClosedUnderGodelOperations U)
    {n c : V} (hc : IsInternalGodelExpression n c)
    (e : V) (he : ∀ i ∈ n, U (e ‘ i)) :
    U (internalGodelEval e c) := by
  let := hDef
  have hAll : ∀ n c : V, IsInternalGodelExpression n c →
      ∀ e, (∀ i ∈ n, U (e ‘ i)) → U (internalGodelEval e c) := by
    intro n c hc
    apply IsInternalGodelExpression.induction
      (fun n c ↦ ∀ e, (∀ i ∈ n, U (e ‘ i)) → U (internalGodelEval e c))
      (by zdef) ?_ ?_ ?_ hc
    · intro n i _hn hi e he
      simpa only [internalGodelEval_var] using he i hi
    · intro n o p q ho _hp _hq ihp ihq e he
      have hP := ihp e he
      have hQ := ihq e he
      rw [internalGodelEval_binary]
      obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      fin_cases j
      · change U (internalGodelBinaryValue (0 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_zero]
        exact hU.doubleton hP hQ
      · change U (internalGodelBinaryValue (1 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_one]
        exact hU.prod hP hQ
      · change U (internalGodelBinaryValue (2 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_two]
        exact hU.membershipRestriction hP hQ
      · change U (internalGodelBinaryValue (3 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_three]
        exact hU.diff hP hQ
      · change U (internalGodelBinaryValue (4 : V) (internalGodelEval e p) (internalGodelEval e q))
        rw [internalGodelBinaryValue_four]
        exact hU.inter hP hQ
    · intro n o p ho _hp ihp e he
      have hP := ihp e he
      rw [internalGodelEval_unary]
      obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
      fin_cases j
      · change U (internalGodelUnaryValue (0 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_zero]
        exact hU.sUnion hP
      · change U (internalGodelUnaryValue (1 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_one]
        exact hU.domain hP
      · change U (internalGodelUnaryValue (2 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_two]
        exact hU.inverse hP
      · change U (internalGodelUnaryValue (3 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_three]
        exact hU.tripleCycle hP
      · change U (internalGodelUnaryValue (4 : V) (internalGodelEval e p))
        rw [internalGodelUnaryValue_four]
        exact hU.tripleSwap hP
  exact hAll n c hc e he

theorem IsInternalGodelGenerated.mem_definableClosedClass
    {A B : V} (h : IsInternalGodelGenerated A B)
    {U : V → Prop} (hDef : ℒₛₑₜ-predicate[V] U)
    (hU : IsClosedUnderGodelOperations U) (hA : U A)
    (hMembers : ∀ x ∈ A, U x) : U B := by
  obtain ⟨n, v, c, hv, hc, rfl⟩ := h
  apply hc.eval_mem_definableClass hDef hU
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · simpa only [internalGodelInputAssignment_zero hv] using hA
  · rw [internalGodelInputAssignment_succ hv hj]
    exact hMembers _ (range_subset_of_mem_function hv.2 _ (value_mem_range hv.2 hj))

theorem internallyGodelGenerated_self (A : V) :
    IsInternalGodelGenerated A A := by
  refine ⟨0, ∅, internalGodelVar 0, IsInternalAssignment.empty A, ?_, ?_⟩
  · apply isInternalGodelExpression_var_iff.mpr
    exact ⟨ω_succ_closed zero_mem_ω, mem_succ_self 0⟩
  · rw [internalGodelEval_var, internalGodelInputAssignment_zero (IsInternalAssignment.empty A)]

/-- The old externally finite expression construction embeds into the
native one, but native generation is not defined by external quotations. -/
theorem IsExternallyGodelGenerated.internallyGenerated {A B : V}
    (h : IsExternallyGodelGenerated A B) : IsInternalGodelGenerated A B := by
  obtain ⟨n, E, e, he, rfl⟩ := h
  let v := quoteInternalAssignment A e
  have hv : IsInternalAssignment A (n : V) v := quoteInternalAssignment_valid e he
  let c : Fin (n + 1) → V := fun i ↦ internalGodelVar ((i : ℕ) : V)
  have hc : ∀ i, IsInternalGodelExpression (succ (n : V)) (c i) := by
    intro i
    apply isInternalGodelExpression_var_iff.mpr
    refine ⟨ω_succ_closed (ofNat_mem_ω n), ?_⟩
    change ((i : ℕ) : V) ∈ ((n + 1 : ℕ) : V)
    exact (mem_natCast_iff_exists_fin (n + 1) _).mpr ⟨i, rfl⟩
  refine ⟨(n : V), v, E.internalCode c, hv, E.internalCode_valid c hc, ?_⟩
  rw [E.eval_internalCode]
  have hValues : (fun i ↦ internalGodelEval (internalGodelInputAssignment A (n : V) v) (c i)) =
      (A :> e) := by
    funext i
    change internalGodelEval (internalGodelInputAssignment A (n : V) v)
      (internalGodelVar ((i : ℕ) : V)) = (A :> e) i
    rw [internalGodelEval_var]
    cases i using Fin.cases with
    | zero => exact internalGodelInputAssignment_zero hv
    | succ i =>
      change (internalGodelInputAssignment A (n : V) v) ‘ (((i : ℕ) + 1 : ℕ) : V) = e i
      rw [num_succ_def, internalGodelInputAssignment_succ hv
        ((mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩)]
      exact quoteInternalAssignment_value e he i
  rw [hValues]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelTupleExpressions -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def godelTupleProductStep : GodelExpr (Fin 2) := .prod (.var 0) (.var 1)
def godelTupleProductSeed : GodelExpr (Fin 1) :=
  (GodelExpr.diff (.var 0) (.var 0)).singleton

private theorem inputCode_valid :
    IsInternalGodelExpression (1 : V) (internalGodelVar (0 : V)) :=
  isInternalGodelExpression_var_iff.mpr ⟨one_mem_ω, zero_mem_one⟩

/-- Fully expanded native code for the product of all tuples of the
given internal finite arity over its sole set input. Zero arity retains
the empty tuple, so no positive-arity exception is needed. -/
noncomputable def internalGodelTupleProductExpr (n : V) : V :=
  internalGodelTemplateIterate godelTupleProductStep (internalGodelVar (0 : V)) n
    (godelTupleProductSeed.internalCode ![internalGodelVar (0 : V)])

instance internalGodelTupleProductExpr.definable :
    ℒₛₑₜ-function₁[V] internalGodelTupleProductExpr := by
  unfold internalGodelTupleProductExpr
  zdef

theorem internalGodelTupleProductExpr_valid {n : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleProductExpr n) :=
  internalGodelTemplateIterate_valid godelTupleProductStep inputCode_valid
    (godelTupleProductSeed.internalCode_valid _
      (Fin.cases inputCode_valid (fun i ↦ Fin.elim0 i))) hn

private theorem productValueIteration {n : V} (hn : n ∈ (ω : V)) (A : V) :
    godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A := by
  have hAll : ∀ n ∈ (ω : V),
      godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A := by
    apply naturalNumber_induction (P := fun n ↦
      godelTemplateIterate godelTupleProductStep A n ({∅} : V) = internalGodelTupleProduct n A)
      (by zdef)
    · rw [godelTemplateIterate_zero, internalGodelTupleProduct_zero]
    · intro n hn ih
      rw [godelTemplateIterate_succ godelTupleProductStep A ({∅} : V) hn,
        internalGodelTupleProduct_succ hn]
      change (godelTemplateIterate godelTupleProductStep A n ({∅} : V)) ×ˢ A =
        internalGodelTupleProduct n A ×ˢ A
      rw [ih]
  exact hAll n hn

theorem eval_internalGodelTupleProductExpr {n : V} (hn : n ∈ (ω : V)) (env : V) :
    internalGodelEval env (internalGodelTupleProductExpr n) =
      internalGodelTupleProduct n (env ‘ (0 : V)) := by
  rw [internalGodelTupleProductExpr, eval_internalGodelTemplateIterate _ _ _ _ hn,
    GodelExpr.eval_internalCode, internalGodelEval_var]
  have hSeed : godelTupleProductSeed.eval
      (fun i : Fin 1 ↦ internalGodelEval env (![internalGodelVar (0 : V)] i)) = ({∅} : V) := by
    have hDiff : env ‘ (0 : V) \ env ‘ (0 : V) = ∅ := by ext x; simp
    ext z
    simp [godelTupleProductSeed, GodelExpr.eval, hDiff]
  rw [hSeed]
  exact productValueIteration hn _

noncomputable def godelTupleLeftStep : GodelExpr (Fin 2) :=
  (godelAdvanceExpr (V := V) false).rename (fun _ : Fin 1 ↦ (0 : Fin 2))

noncomputable def internalGodelTupleIdentityExpr (n : V) : V :=
  (godelIdentityExpr (V := V)).internalCode ![internalGodelTupleProductExpr n]

instance internalGodelTupleIdentityExpr.definable : ℒₛₑₜ-function₁[V]
  internalGodelTupleIdentityExpr := by
  unfold internalGodelTupleIdentityExpr
  simpa only [Matrix.constant_eq_singleton] using
    (godelIdentityExpr (V := V)).internalCode_definable
      (fun _ : Fin 1 ↦ internalGodelTupleProductExpr (V := V))
      (fun _ ↦ internalGodelTupleProductExpr.definable)

theorem internalGodelTupleIdentityExpr_valid {n : V} (hn : n ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleIdentityExpr n) :=
  (godelIdentityExpr (V := V)).internalCode_valid _
    (Fin.cases (internalGodelTupleProductExpr_valid hn) (fun i ↦ Fin.elim0 i))

/-- The graph of dropping a native number of coordinates, still as a
finite expression in the original ten constructors. -/
noncomputable def internalGodelTupleTailExpr (n i : V) : V :=
  internalGodelTemplateIterate (godelTupleLeftStep (V :=
    V)) (internalGodelVar (0 : V)) i (internalGodelTupleIdentityExpr n)

instance internalGodelTupleTailExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelTupleTailExpr := by
  unfold internalGodelTupleTailExpr
  zdef

theorem internalGodelTupleTailExpr_valid {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelTupleTailExpr n i) :=
  internalGodelTemplateIterate_valid (godelTupleLeftStep (V := V)) inputCode_valid
    ((godelIdentityExpr (V := V)).internalCode_valid _
      (Fin.cases (internalGodelTupleProductExpr_valid hn) (fun j ↦ Fin.elim0 j))) hi

/-- Read a native coordinate by first following the left projections,
then the right projection. Tuple shape is used only in its semantic
theorem, not assumed in the grammar recognizer. -/
noncomputable def internalGodelCoordinateExpr (n i : V) : V :=
  (godelAdvanceExpr (V := V) true).internalCode ![internalGodelTupleTailExpr n i]

instance internalGodelCoordinateExpr.definable :
    ℒₛₑₜ-function₂[V] internalGodelCoordinateExpr := by
  unfold internalGodelCoordinateExpr
  simpa only [Matrix.constant_eq_singleton] using
    (godelAdvanceExpr (V := V) true).internalCode_function_definable
      (fun _ : Fin 1 ↦ fun v : Fin 2 → V ↦ internalGodelTupleTailExpr (v 0) (v 1))
      (fun _ ↦ internalGodelTupleTailExpr.definable)

theorem internalGodelCoordinateExpr_valid {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalGodelExpression (1 : V) (internalGodelCoordinateExpr n i) :=
  (godelAdvanceExpr (V := V) true).internalCode_valid _
    (Fin.cases (internalGodelTupleTailExpr_valid hn hi) (fun j ↦ Fin.elim0 j))

theorem eval_internalGodelTupleIdentityExpr {n : V} (hn : n ∈ (ω : V)) (env : V) :
    internalGodelEval env (internalGodelTupleIdentityExpr n) =
      (godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n (env ‘ (0 : V))] := by
  rw [internalGodelTupleIdentityExpr, GodelExpr.eval_internalCode]
  apply congrArg (GodelExpr.eval (godelIdentityExpr (V := V)))
  funext i
  exact Fin.cases (eval_internalGodelTupleProductExpr hn env) (fun j ↦ Fin.elim0 j) i

private theorem leftTemplateValue (A X : V) :
    godelTemplateValue (godelTupleLeftStep (V := V)) A X =
      (godelAdvanceExpr (V := V) false).eval ![X] := by
  change ((godelAdvanceExpr (V := V) false).rename _).eval ![X, A] = _
  rw [GodelExpr.eval_rename]
  apply congrArg (GodelExpr.eval (godelAdvanceExpr (V := V) false))
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i

private theorem tailValueIteration {n i : V} (hn : n ∈ (ω : V))
    (hi : i ∈ (ω : V)) (hin : i ⊆ n) (A z : V) :
    z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t, internalGodelTupleTail i t⟩ₖ := by
  have hAll : ∀ i ∈ (ω : V), i ⊆ n → ∀ z : V,
      z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t, internalGodelTupleTail i t⟩ₖ := by
    apply naturalNumber_induction (P := fun i ↦ i ⊆ n → ∀ z : V,
      z ∈ godelTemplateIterate (godelTupleLeftStep (V := V)) A i
        ((godelIdentityExpr (V := V)).eval ![internalGodelTupleProduct n A]) ↔
      ∃ t ∈ internalGodelTupleProduct n A, z = ⟨t, internalGodelTupleTail i t⟩ₖ)
      (by zdef)
    · intro _hsub z
      rw [godelTemplateIterate_zero, mem_eval_godelIdentityExpr]
      simp only [internalGodelTupleTail_zero]
    · intro j hj ih hsub z
      have hjn : j ∈ n := hsub j (mem_succ_self j)
      have hjsub : j ⊆ n := by
        intro x hx
        exact hsub x (mem_succ_iff.mpr (Or.inr hx))
      rw [godelTemplateIterate_succ _ _ _ hj, leftTemplateValue, mem_eval_godelAdvanceExpr]
      simp only [Bool.false_eq_true, ite_false]
      constructor
      · rintro ⟨x, a, b, hRow, hz⟩
        obtain ⟨t, ht, hxt⟩ := (ih hjsub _).mp hRow
        have hShape := ((mem_internalGodelTupleProduct_iff hn A t).mp ht).1.2.2 j hjn
        have hLeft := (kpair_inj hxt).1
        have hParts := kpair_inj ((kpair_inj hxt).2.trans hShape)
        exact ⟨t, ht, hz.trans (congrArg₂ kpair hLeft hParts.1)⟩
      · rintro ⟨t, ht, hz⟩
        have hShape := ((mem_internalGodelTupleProduct_iff hn A t).mp ht).1.2.2 j hjn
        refine ⟨t, internalGodelTupleTail (succ j) t, internalGodelTupleRead j t,
          (ih hjsub _).mpr ⟨t, ht, ?_⟩, hz⟩
        exact congrArg (kpair t) hShape.symm
  exact hAll i hi hin z

/-- Exact tail-graph semantics up through the tuple arity. Native subset
comparison includes the boundary i=n, whose second value is empty. -/
theorem mem_eval_internalGodelTupleTailExpr {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) (hin : i ⊆ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelTupleTailExpr n i) ↔
      ∃ t ∈ internalGodelTupleProduct n (env ‘ (0 : V)),
        z = ⟨t, internalGodelTupleTail i t⟩ₖ := by
  rw [internalGodelTupleTailExpr, eval_internalGodelTemplateIterate _ _ _ _ hi,
    eval_internalGodelTupleIdentityExpr hn, internalGodelEval_var]
  exact tailValueIteration hn hi hin _ z

/-- The coordinate graph is exact for every internal finite index below
the arity. Both the tuple code and the index can be nonstandard, and no
malformed row is admitted by the product/shape invariant. -/
theorem mem_eval_internalGodelCoordinateExpr {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (env z : V) :
    z ∈ internalGodelEval env (internalGodelCoordinateExpr n i) ↔
      ∃ t ∈ internalGodelTupleProduct n (env ‘ (0 : V)),
        z = ⟨t, internalGodelTupleRead i t⟩ₖ := by
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ hn _ hi
  have hin : i ⊆ n := (IsOrdinal.nat hn).transitive i hi
  rw [internalGodelCoordinateExpr, GodelExpr.eval_internalCode]
  have hValues : (fun j : Fin 1 ↦
      internalGodelEval env (![internalGodelTupleTailExpr n i] j)) =
      ![internalGodelEval env (internalGodelTupleTailExpr n i)] := by
    funext j
    exact Fin.cases rfl (fun k ↦ Fin.elim0 k) j
  rw [hValues, mem_eval_godelAdvanceExpr]
  simp only [ite_true]
  constructor
  · rintro ⟨x, a, b, hRow, hz⟩
    obtain ⟨t, ht, hxt⟩ := (mem_eval_internalGodelTupleTailExpr hn hiω hin env _).mp hRow
    have hShape := ((mem_internalGodelTupleProduct_iff hn (env ‘ (0 : V)) t).mp ht).1.2.2 i hi
    have hLeft := (kpair_inj hxt).1
    have hParts := kpair_inj ((kpair_inj hxt).2.trans hShape)
    exact ⟨t, ht, hz.trans (congrArg₂ kpair hLeft hParts.2)⟩
  · rintro ⟨t, ht, hz⟩
    have hShape := ((mem_internalGodelTupleProduct_iff hn (env ‘ (0 : V)) t).mp ht).1.2.2 i hi
    refine ⟨t, internalGodelTupleTail (succ i) t, internalGodelTupleRead i t,
      (mem_eval_internalGodelTupleTailExpr hn hiω hin env _).mpr ⟨t, ht, ?_⟩, hz⟩
    exact congrArg (kpair t) hShape.symm

end
end FFL.FirstOrder.SetTheory

/-! ### GodelClosedHulls -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Choice-free closure under a set-indexed definable family of functions
on native finite assignments. The tuple lengths need not be standard. -/
theorem exists_cumulativeHierarchy_family_function_closed_limit
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (I X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (cumulativeHierarchy δ),
        F i t ∈ cumulativeHierarchy δ := by
  let := hF
  obtain ⟨δ, hδ, hβδ, hX, hClosed⟩ := exists_cumulativeHierarchy_family_witness_closed_limit
    (fun i t w ↦ w = F i t) (by zdef) I X hβ
  refine ⟨δ, hδ, hβδ, hX, ?_⟩
  intro i hi t ht
  obtain ⟨w, hw, he⟩ := hClosed i hi t ht ⟨F i t, rfl⟩
  exact he ▸ hw

theorem exists_transitive_family_function_closed_hull
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F) (I X : V) :
    ∃ M : V, X ⊆ M ∧ IsTransitive M ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments M, F i t ∈ M := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit F hF I X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩

/-- A tagged family used only to construct a closure carrier. These tags
are not new expression constructors: (0, o) selects a binary operation and
(1, o) a unary one from the existing five-plus-five operation labels. -/
noncomputable def godelIndexedOperation (i t : V) : V := by
  classical
  exact if kpair.π₁ i = (0 : V) then
    internalGodelBinaryValue (kpair.π₂ i) (t ‘ (0 : V)) (t ‘ (1 : V))
  else internalGodelUnaryValue (kpair.π₂ i) (t ‘ (0 : V))

instance godelIndexedOperation.definable : ℒₛₑₜ-function₂[V] godelIndexedOperation := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z i t ↦
      (kpair.π₁ i = (0 : V) ∧ z =
        internalGodelBinaryValue (kpair.π₂ i) (t ‘ (0 : V)) (t ‘ (1 : V))) ∨
      (kpair.π₁ i ≠ (0 : V) ∧ z =
        internalGodelUnaryValue (kpair.π₂ i) (t ‘ (0 : V)))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = godelIndexedOperation (v 1) (v 2) ↔ _
  unfold godelIndexedOperation
  split_ifs <;> simp_all

private theorem closedHull_opcode (i : Fin 5) : ((i : ℕ) : V) ∈ (5 : V) :=
  (SetSyntaxQuotation.natCode_mem_iff i 5).mpr i.isLt

private theorem godel_closed_of_indexed_function_closed {M : V}
    (hClosed : ∀ i ∈ (2 : V) ×ˢ (5 : V),
      ∀ t ∈ internalFiniteAssignments M, godelIndexedOperation i t ∈ M) :
    IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  have hBinary {o a b : V} (ho : o ∈ (5 : V)) (ha : a ∈ M) (hb : b ∈ M) :
      internalGodelBinaryValue o a b ∈ M := by
    let e : Fin 2 → V := ![a, b]
    have he : ∀ i, e i ∈ M :=
      Fin.cases ha (Fin.cases hb (fun j ↦ Fin.elim0 j))
    let t := quoteInternalAssignment M e
    have ht : t ∈ internalFiniteAssignments M :=
      (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
    have hi : (⟨(0 : V), o⟩ₖ : V) ∈ (2 : V) ×ˢ (5 : V) :=
      kpair_mem_iff.mpr ⟨(SetSyntaxQuotation.natCode_mem_iff 0 2).mpr (by decide), ho⟩
    have h := hClosed _ hi t ht
    have hZero : t ‘ (0 : V) = a := quoteInternalAssignment_value e he 0
    have hOne : t ‘ (1 : V) = b := quoteInternalAssignment_value e he 1
    simpa only [godelIndexedOperation, kpair.π₁_kpair, kpair.π₂_kpair, ite_true, hZero,
      hOne] using h
  have hUnary {o a : V} (ho : o ∈ (5 : V)) (ha : a ∈ M) :
      internalGodelUnaryValue o a ∈ M := by
    let e : Fin 1 → V := ![a]
    have he : ∀ i, e i ∈ M := Fin.cases ha (fun j ↦ Fin.elim0 j)
    let t := quoteInternalAssignment M e
    have ht : t ∈ internalFiniteAssignments M :=
      (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
    have hi : (⟨(1 : V), o⟩ₖ : V) ∈ (2 : V) ×ˢ (5 : V) :=
      kpair_mem_iff.mpr ⟨(SetSyntaxQuotation.natCode_mem_iff 1 2).mpr (by decide), ho⟩
    have h := hClosed _ hi t ht
    have hZero : t ‘ (0 : V) = a := quoteInternalAssignment_value e he 0
    simpa only [godelIndexedOperation, kpair.π₁_kpair, kpair.π₂_kpair,
      one_ne_zero, ite_false, hZero] using h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_zero] using hBinary (o :=
      (0 : V)) (closedHull_opcode 0) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_one] using hBinary (o :=
      (1 : V)) (closedHull_opcode 1) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_two] using hBinary (o :=
      (2 : V)) (closedHull_opcode 2) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_three] using hBinary (o :=
      (3 : V)) (closedHull_opcode 3) ha hb
  · intro a b ha hb
    simpa only [internalGodelBinaryValue_four] using hBinary (o :=
      (4 : V)) (closedHull_opcode 4) ha hb
  · intro a ha
    simpa only [internalGodelUnaryValue_zero] using hUnary (o := (0 : V)) (closedHull_opcode 0) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_one] using hUnary (o := (1 : V)) (closedHull_opcode 1) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_two] using hUnary (o := (2 : V)) (closedHull_opcode 2) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_three] using hUnary (o := (3 : V)) (closedHull_opcode 3) ha
  · intro a ha
    simpa only [internalGodelUnaryValue_four] using hUnary (o := (4 : V)) (closedHull_opcode 4) ha

/-- Arbitrarily late limit hierarchy stages closed under all ten Gödel
operations. This uses Collection/Replacement, not object-level Choice. -/
theorem exists_cumulativeHierarchy_godel_closed_limit (X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ cumulativeHierarchy δ) := by
  obtain ⟨δ, hδ, hβδ, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_family_function_closed_limit
      godelIndexedOperation godelIndexedOperation.definable ((2 : V) ×ˢ (5 : V)) X hβ
  exact ⟨δ, hδ, hβδ, hX, godel_closed_of_indexed_function_closed hClosed⟩

theorem exists_transitive_godel_closed_hull (X : V) :
    ∃ M : V, X ⊆ M ∧ IsTransitive M ∧
      IsClosedUnderGodelOperations (fun x ↦ x ∈ M) := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ := exists_cumulativeHierarchy_godel_closed_limit X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩

/-- Specializing native definable-class closure to an actual set removes
the need to supply a separate predicate-zdef witness. -/
theorem IsInternalGodelExpression.eval_mem_closedSet {M n c : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hc : IsInternalGodelExpression n c) (env : V)
    (hValues : ∀ i ∈ n, env ‘ i ∈ M) : internalGodelEval env c ∈ M :=
  hc.eval_mem_definableClass (by zdef) hM env hValues

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelFiniteEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One sparse computation row. Grammar and evaluation are certified
together. Only genuine variable, binary, and unary constructors are
accepted; every actual child must belong to the supplied domain. -/
def InternalGodelEvaluationRow (n e D f c y : V) : Prop :=
  (∃ i ∈ n, c = internalGodelVar i ∧ y = e ‘ i) ∨
  (∃ o ∈ (5 : V), ∃ p ∈ D, ∃ q ∈ D,
    c = internalGodelBinary o p q ∧
      y = internalGodelBinaryValue o (f ‘ p) (f ‘ q)) ∨
  (∃ o ∈ (5 : V), ∃ p ∈ D, c = internalGodelUnary o p ∧
    y = internalGodelUnaryValue o (f ‘ p))

instance InternalGodelEvaluationRow.definable :
    Language.Definable ℒₛₑₜ (fun w : Fin 6 → V ↦
      InternalGodelEvaluationRow (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold InternalGodelEvaluationRow
  zdef

/-- A rank-free native graph predicate for a sparse finite expression
computation. Finiteness is needed for local witness existence, not for
soundness; malformed constructor rows cannot satisfy this predicate. -/
def IsInternalGodelEvaluationGraph (n e f : V) : Prop :=
  n ∈ (ω : V) ∧ IsFunction f ∧
    ∀ c ∈ domain f, InternalGodelEvaluationRow n e (domain f) f c (f ‘ c)

instance IsInternalGodelEvaluationGraph.definable :
    ℒₛₑₜ-relation₃[V] IsInternalGodelEvaluationGraph := by
  unfold IsInternalGodelEvaluationGraph
  zdef

/-- Every valid native expression is hereditarily finite, including
expressions of internally nonstandard finite arity and depth. -/
theorem IsInternalGodelExpression.mem_cumulativeHierarchy_omega {n c : V}
    (hc : IsInternalGodelExpression n c) : c ∈ cumulativeHierarchy (ω : V) := by
  apply IsInternalGodelExpression.induction
    (fun _ c ↦ c ∈ cumulativeHierarchy (ω : V)) (by zdef) ?_ ?_ ?_ hc
  · intro n i hn hi
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi))
  · intro n o p q ho _hp _hq ihp ihq
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega one_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho))
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ihp ihq))
  · intro n o p ho _hp ihp
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega two_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        (mem_cumulativeHierarchy_omega_of_mem_omega
          (IsOrdinal.ω.transitive (5 : V) (ofNat_mem_ω 5) o ho)) ihp)

/-- Every row of a sparse native graph has the genuine native grammar
and evaluates to the unchanged global evaluator. Native rank induction,
not external well-foundedness or standardness, proves soundness. -/
theorem IsInternalGodelEvaluationGraph.correct {n e f c : V}
    (hf : IsInternalGodelEvaluationGraph n e f) (hc : c ∈ domain f) :
    IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c := by
  have hAll : ∀ c : V, True → ∀ n e f, IsInternalGodelEvaluationGraph n e f →
      c ∈ domain f → IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun c ↦ ∀ n e f, IsInternalGodelEvaluationGraph n e f → c ∈ domain f →
        IsInternalGodelExpression n c ∧ f ‘ c = internalGodelEval e c) (by zdef)
    intro c _ ih n e f hf hc
    rcases hf.2.2 c hc with ⟨i, hi, rfl, hy⟩ |
      ⟨o, ho, p, hp, q, hq, rfl, hy⟩ | ⟨o, ho, p, hp, rfl, hy⟩
    · exact ⟨isInternalGodelExpression_var_iff.mpr ⟨hf.1, hi⟩,
        hy.trans (internalGodelEval_var e i).symm⟩
    · obtain ⟨hpg, hpv⟩ := ih p trivial (rank_lt_internalGodelBinary_left o p q) n e f hf hp
      obtain ⟨hqg, hqv⟩ := ih q trivial (rank_lt_internalGodelBinary_right o p q) n e f hf hq
      refine ⟨isInternalGodelExpression_binary_iff.mpr ⟨ho, hpg, hqg⟩, ?_⟩
      rw [hy, hpv, hqv, internalGodelEval_binary]
    · obtain ⟨hpg, hpv⟩ := ih p trivial (rank_lt_internalGodelUnary o p) n e f hf hp
      refine ⟨isInternalGodelExpression_unary_iff.mpr ⟨ho, hpg⟩, ?_⟩
      rw [hy, hpv, internalGodelEval_unary]
  exact hAll c trivial n e f hf hc

theorem IsInternalGodelEvaluationGraph.pair_correct {n e f c y : V}
    (hf : IsInternalGodelEvaluationGraph n e f) (hcy : ⟨c, y⟩ₖ ∈ f) :
    IsInternalGodelExpression n c ∧ y = internalGodelEval e c := by
  obtain ⟨hg, hv⟩ := hf.correct (mem_domain_of_kpair_mem hcy)
  exact ⟨hg, (value_eq_of_kpair_mem hf.2.1.mem_function hcy).symm.trans hv⟩

/-- A fixed native finite support: all valid expressions in one finite
rank stage. The actual evaluator is only restricted, never redefined. -/
noncomputable def internalGodelEvaluationSupport (n c : V) : V :=
  {p ∈ cumulativeHierarchy (succ (rank c)) ; IsInternalGodelExpression n p}

instance internalGodelEvaluationSupport.definable :
    ℒₛₑₜ-function₂[V] internalGodelEvaluationSupport := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D n c ↦ ∀ p,
      p ∈ D ↔ p ∈ cumulativeHierarchy (succ (rank c)) ∧ IsInternalGodelExpression n p) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalGodelEvaluationSupport, mem_sep_iff]
  rfl

theorem mem_internalGodelEvaluationSupport {n c p : V} :
    p ∈ internalGodelEvaluationSupport n c ↔
      p ∈ cumulativeHierarchy (succ (rank c)) ∧ IsInternalGodelExpression n p :=
  mem_sep_iff

theorem internalGodelEvaluationSupport_finite {n c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) : IsFinite (internalGodelEvaluationSupport n c) :=
  IsFinite.of_subset (isFinite_of_mem_cumulativeHierarchy_omega
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hc)))) sep_subset

/-- Restricting the existing evaluator to this support supplies all
constructor dependencies. No unrelated truth-assignment sets occur. -/
theorem internalGodelEvaluationSupport_graph {n c : V}
    (hc : IsInternalGodelExpression n c) (e : V) :
    IsInternalGodelEvaluationGraph n e
      (classFunctionRestriction (internalGodelEval e) (by zdef)
        (internalGodelEvaluationSupport n c)) := by
  let D := internalGodelEvaluationSupport n c
  let f := classFunctionRestriction (internalGodelEval e) (by zdef) D
  let := rank_isOrdinal c
  have hDom : domain f = D := domain_classFunctionRestriction _ _ _
  have hValue {p : V} (hp : p ∈ D) : f ‘ p = internalGodelEval e p :=
    value_eq_of_kpair_mem (IsFunction.mem_function f)
      (kpair_mem_classFunctionRestriction.mpr ⟨hp, rfl⟩)
  have hDown {p q : V} (hp : p ∈ D) (hq : IsInternalGodelExpression n q)
      (hRank : rank q ∈ rank p) : q ∈ D := by
    apply mem_internalGodelEvaluationSupport.mpr
    exact ⟨cumulativeHierarchy_rank_closed (IsOrdinal.succ (α := rank c)) p
      (mem_internalGodelEvaluationSupport.mp hp).1 q
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr hRank), hq⟩
  refine ⟨hc.1, inferInstance, ?_⟩
  intro p hp
  have hpD : p ∈ D := hDom ▸ hp
  have hpg := (mem_internalGodelEvaluationSupport.mp hpD).2
  change InternalGodelEvaluationRow n e (domain f) f p (f ‘ p)
  rw [hDom, hValue hpD]
  rcases hpg.cases with ⟨i, hi, rfl⟩ | ⟨o, ho, a, b, rfl, ha, hb⟩ | ⟨o, ho, a, rfl, ha⟩
  · exact Or.inl ⟨i, hi, rfl, internalGodelEval_var e i⟩
  · have haD := hDown hpD ha (rank_lt_internalGodelBinary_left o a b)
    have hbD := hDown hpD hb (rank_lt_internalGodelBinary_right o a b)
    exact Or.inr (Or.inl ⟨o, ho, a, haD, b, hbD, rfl, by
      rw [hValue haD, hValue hbD, internalGodelEval_binary]⟩)
  · have haD := hDown hpD ha (rank_lt_internalGodelUnary o a)
    exact Or.inr (Or.inr ⟨o, ho, a, haD, rfl, by
      rw [hValue haD, internalGodelEval_unary]⟩)

/-- On an HF native code, the sparse evaluator graph is internally
finite even when the evaluated sets are infinite. -/
theorem internalGodelEvaluationSupport_graph_finite {n c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (e : V) :
    IsFinite (classFunctionRestriction (internalGodelEval e) (by zdef)
      (internalGodelEvaluationSupport n c)) := by
  apply IsFunction.finite_of_finite_domain
  simpa only [domain_classFunctionRestriction] using internalGodelEvaluationSupport_finite (n :=
    n) hc

/-- A genuine native finite computation graph is a member of a closed
set. Only its individual values are required to belong to that set;
the set need not satisfy ZF or contain a whole omega-stage hull. -/
theorem exists_internalGodelEvaluationGraph_mem {M n c e : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (hc : IsInternalGodelExpression n c) (hcHF : c ∈ cumulativeHierarchy (ω : V))
    (he : ∀ i ∈ n, e ‘ i ∈ M) :
    ∃ f ∈ M, IsFinite f ∧ IsInternalGodelEvaluationGraph n e f ∧
      ⟨c, internalGodelEval e c⟩ₖ ∈ f := by
  let D := internalGodelEvaluationSupport n c
  let f := classFunctionRestriction (internalGodelEval e) (by zdef) D
  have hfFin : IsFinite f := internalGodelEvaluationSupport_graph_finite hcHF e
  have hSub : f ⊆ M := by
    intro row hrow
    obtain ⟨p, hp, rfl⟩ := mem_classFunctionRestriction.mp hrow
    have hpM : p ∈ M := hM.hf_subset hEmpty p
      ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
        (cumulativeHierarchy (succ (rank c)))
        (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
          (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hcHF)))
        p (mem_internalGodelEvaluationSupport.mp hp).1)
    exact hM.kpair hpM
      ((mem_internalGodelEvaluationSupport.mp hp).2.eval_mem_definableClass
        (by zdef) hM e he)
  refine ⟨f, hM.finite_subset_mem hEmpty hfFin hSub, hfFin,
    internalGodelEvaluationSupport_graph hc e, ?_⟩
  exact kpair_mem_classFunctionRestriction.mpr
    ⟨mem_internalGodelEvaluationSupport.mpr ⟨mem_cumulativeHierarchy_succ_rank c, hc⟩, rfl⟩

theorem IsInternalGodelExpression.exists_finite_evaluationGraph_mem {M n c e : V}
    (hc : IsInternalGodelExpression n c)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (he : ∀ i ∈ n, e ‘ i ∈ M) :
    ∃ f ∈ M, IsFinite f ∧ IsInternalGodelEvaluationGraph n e f ∧
      ⟨c, internalGodelEval e c⟩ₖ ∈ f :=
  exists_internalGodelEvaluationGraph_mem hM hEmpty hc hc.mem_cumulativeHierarchy_omega he

end
end FFL.FirstOrder.SetTheory

/-! ### InternalGodelParameterAmalgamation -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Two native finite assignments have a common native finite assignment.
The reindexing maps may identify repeated parameters, which is harmless for
expression evaluation. Neither native length need be externally standard,
and no axiom of choice is needed. -/
theorem IsInternalAssignment.amalgamate {A n m v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w) :
    ∃ k u σ τ : V, IsInternalAssignment A k u ∧
      σ ∈ k ^ n ∧ τ ∈ k ^ m ∧
      (∀ i ∈ n, u ‘ (σ ‘ i) = v ‘ i) ∧
      (∀ j ∈ m, u ‘ (τ ‘ j) = w ‘ j) := by
  let S := range v ∪ range w
  have hS : IsFinite S := hv.finite_range.union hw.finite_range
  have hSA : S ⊆ A := by
    intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact range_subset_of_mem_function hv.2 x hx
    · exact range_subset_of_mem_function hw.2 x hx
  obtain ⟨k, hk, hSk⟩ := hS
  obtain ⟨q, hq⟩ := hSk.exists_bijective
  have hvS : v ∈ S ^ n := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hv.2)
    (fun x hx ↦ mem_union_iff.mpr (Or.inl hx))
  have hwS : w ∈ S ^ m := mem_function_of_mem_function_of_subset
    (mem_function_range_of_mem_function hw.2)
    (fun x hx ↦ mem_union_iff.mpr (Or.inr hx))
  refine ⟨k, inverse q, compose v q, compose w q,
    ⟨hk, mem_function_of_mem_function_of_subset hq.symm.mem_function hSA⟩,
    compose_function hvS hq.mem_function, compose_function hwS hq.mem_function, ?_, ?_⟩
  · intro i hi
    rw [value_compose_eq hvS hq.mem_function hi]
    exact hq.inverse_value_value
      (range_subset_of_mem_function hvS _ (value_mem_range hvS hi))
  · intro j hj
    rw [value_compose_eq hwS hq.mem_function hj]
    exact hq.inverse_value_value
      (range_subset_of_mem_function hwS _ (value_mem_range hwS hj))

private theorem amalgamation_zero_mem_succ {k : V} (hk : k ∈ (ω : V)) :
    (0 : V) ∈ succ k := by
  let := IsOrdinal.nat hk
  have h : (∅ : V) ∈ succ k :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩
  simpa only [zero_def] using h

private theorem amalgamation_succ_mem_succ {k i : V}
    (hk : k ∈ (ω : V)) (hi : i ∈ k) : succ i ∈ succ k := by
  let := IsOrdinal.nat hk
  let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hk _ hi)
  exact mem_succ_iff.mpr
    (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))

/-- Extend an index map by fixing coordinate zero and shifting its old
coordinates. The new graph is an internal function, including when the
native finite domains are nonstandard. -/
theorem exists_internalAssignmentIndexMap {n k σ : V}
    (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) (hσ : σ ∈ k ^ n) :
    ∃ ρ ∈ (succ k) ^ (succ n), ρ ‘ (0 : V) = 0 ∧
      ∀ i ∈ n, ρ ‘ (succ i) = succ (σ ‘ i) := by
  have hMap : ∀ i ∈ n, succ (σ ‘ i) ∈ succ k := fun i hi ↦
    amalgamation_succ_mem_succ hk
      (range_subset_of_mem_function hσ _ (value_mem_range hσ hi))
  let s := graphOfDefinable n (succ k) (fun i ↦ succ (σ ‘ i)) (by zdef)
  have hs : s ∈ (succ k) ^ n := graphOfDefinable_mem_function (by zdef) hMap
  have hAssign : IsInternalAssignment (succ k) n s := ⟨hn, hs⟩
  have hz := amalgamation_zero_mem_succ hk
  refine ⟨assignmentPrepend (succ k) n 0 s, (hAssign.prepend hz).2,
    assignmentPrepend_zero hAssign hz, ?_⟩
  intro i hi
  rw [assignmentPrepend_succ hAssign hz hi]
  exact value_graphOfDefinable (by zdef) hMap hi

/-- A parameter reindexing lifts to the actual Gödel input assignments,
without replacing or moving their shared carrier input at coordinate zero. -/
theorem exists_internalGodelInputReindex {A n k v u σ : V}
    (hv : IsInternalAssignment A n v) (hu : IsInternalAssignment A k u)
    (hσ : σ ∈ k ^ n) (hValues : ∀ i ∈ n, u ‘ (σ ‘ i) = v ‘ i) :
    ∃ ρ ∈ (succ k) ^ (succ n),
      ∀ i ∈ succ n,
        (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
          (internalGodelInputAssignment A n v) ‘ i := by
  obtain ⟨ρ, hρ, hZero, hSucc⟩ := exists_internalAssignmentIndexMap hv.1 hu.1 hσ
  refine ⟨ρ, hρ, ?_⟩
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · rw [hZero, internalGodelInputAssignment_zero hu, internalGodelInputAssignment_zero hv]
  · rw [hSucc j hj,
      internalGodelInputAssignment_succ hu
        (range_subset_of_mem_function hσ _ (value_mem_range hσ hj)),
      internalGodelInputAssignment_succ hv hj, hValues j hj]

/-- Two native finite Gödel input assignments can be evaluated in one
common native finite parameter context. Both maps preserve the carrier
input; repeated element parameters need not have distinct new indices. -/
theorem IsInternalAssignment.amalgamate_godelInputs {A n m v w : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w) :
    ∃ k u ρ χ : V, IsInternalAssignment A k u ∧
      ρ ∈ (succ k) ^ (succ n) ∧ χ ∈ (succ k) ^ (succ m) ∧
      (∀ i ∈ succ n,
        (internalGodelInputAssignment A k u) ‘ (ρ ‘ i) =
          (internalGodelInputAssignment A n v) ‘ i) ∧
      (∀ j ∈ succ m,
        (internalGodelInputAssignment A k u) ‘ (χ ‘ j) =
          (internalGodelInputAssignment A m w) ‘ j) := by
  obtain ⟨k, u, σ, τ, hu, hσ, hτ, hvValues, hwValues⟩ := hv.amalgamate hw
  obtain ⟨ρ, hρ, hρValues⟩ := exists_internalGodelInputReindex hv hu hσ hvValues
  obtain ⟨χ, hχ, hχValues⟩ := exists_internalGodelInputReindex hw hu hτ hwValues
  exact ⟨k, u, ρ, χ, hu, hρ, hχ, hρValues, hχValues⟩

end
end FFL.FirstOrder.SetTheory
