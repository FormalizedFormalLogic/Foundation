module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Mathlib.Tactic.FinCases

/-!
# Internal Term Map and Syntax Production Certificates

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBodyTermMapCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Exact body-input map checking, in argument order f,n,t,N,R,z.
The range R bounds the actual values. Neither the set of all terms nor
a syntax-evaluation relation is named in this literal bounded matrix. -/
def boundedInternalSetBodyTermMap : Semisentence ℒₛₑₜ 6 :=
  boundedNaturalGraph #1 ⋏
    (boundedInsertGraph #3 #1 #1 ⋏
      (boundedRangeGraph #4 #0 ⋏
        (boundedFunctionGraph #0 #3 #4 ⋏
          (boundedNumeralGraph 0 #5 ⋏
            (boundedPairMemGraph #0 #5 #2 ⋏
              membershipBall #1 (membershipBex #4 (membershipBex #6
                (boundedInsertGraph #1 #2 #2 ⋏
                  (boundedTaggedKPairGraph 0 #0 #2 ⋏ boundedPairMemGraph #3 #1 #0)))))))))

theorem boundedInternalSetBodyTermMap_membershipBounded :
    IsMembershipBounded boundedInternalSetBodyTermMap :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedRangeGraph_membershipBounded _ _)
        (.and (boundedFunctionGraph_membershipBounded _ _ _)
          (.and (boundedNumeralGraph_membershipBounded _ _)
            (.and (boundedPairMemGraph_membershipBounded _ _ _)
              (.ball #1 (.bex #4 (.bex #6
                (.and (boundedInsertGraph_membershipBounded _ _ _)
                  (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
                    (boundedPairMemGraph_membershipBounded _ _ _)))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetBodyTermMap_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetBodyTermMap ↔
      e 1 ∈ (ω : V) ∧ e 3 = succ (e 1) ∧ e 4 = range (e 0) ∧
        e 0 ∈ (e 4) ^ (e 3) ∧ e 5 = ∅ ∧ (⟨e 5, e 2⟩ₖ : V) ∈ e 0 ∧
          ∀ i ∈ e 1, ∃ j ∈ e 3, ∃ u ∈ e 4,
            j = succ i ∧ u = internalSetBvar i ∧ (⟨j, u⟩ₖ : V) ∈ e 0 := by
  simp [boundedInternalSetBodyTermMap, eval_boundedNaturalGraph_iff,
    eval_boundedInsertGraph_iff, eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedPairMemGraph_iff, eval_boundedTaggedKPairGraph_iff,
    SetTheory.succ, internalSetBvar, zero_def]

private theorem body_map_zero_mem_succ {n : V} (hn : n ∈ (ω : V)) :
    (0 : V) ∈ succ n := by
  let := IsOrdinal.nat hn
  have h : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  simpa only [zero_def] using h

private theorem body_map_succ_mem_succ {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    succ i ∈ succ n := by
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))

private theorem body_map_function_eq_of_values {f g D A B : V}
    (hf : f ∈ A ^ D) (hg : g ∈ B ^ D)
    (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g := by
  have hf' : f ∈ (A ∪ B) ^ D :=
    mem_function_of_mem_function_of_subset hf (fun _ hx ↦ mem_union_iff.mpr (.inl hx))
  have hg' : g ∈ (A ∪ B) ^ D :=
    mem_function_of_mem_function_of_subset hg (fun _ hx ↦ mem_union_iff.mpr (.inr hx))
  exact nativeFunction_eq_of_values hf' hg' h


/-- Under the separately supplied term grammar, an accepted map is exactly
the unchanged native body-input construction, including nonstandard n. -/
theorem boundedInternalSetBodyTermMap_sound {X f n t N R z : V}
    (h : V ⊧/![f, n, t, N, R, z] boundedInternalSetBodyTermMap)
    (ht : IsInternalSetTerm X n t) :
    f = internalSetTermCons X n n t (internalSetBoundIdentity n) := by
  have hData := (eval_boundedInternalSetBodyTermMap_iff _).mp h
  change n ∈ (ω : V) ∧ N = succ n ∧ R = range f ∧
    f ∈ R ^ N ∧ z = ∅ ∧ (⟨z, t⟩ₖ : V) ∈ f ∧
      ∀ i ∈ n, ∃ j ∈ N, ∃ u ∈ R,
        j = succ i ∧ u = internalSetBvar i ∧ (⟨j, u⟩ₖ : V) ∈ f at hData
  obtain ⟨hn, rfl, _hRange, hf, rfl, hHead, hTail⟩ := hData
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hg := internalSetTermCons_mem_function hn hb ht
  apply body_map_function_eq_of_values hf hg
  intro i hi
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · have hHead' : (⟨(0 : V), t⟩ₖ : V) ∈ f := by simpa only [zero_def] using hHead
    rw [value_eq_of_kpair_mem hf hHead', internalSetTermCons_zero hn hb ht]
  · obtain ⟨k, _hk, u, _hu, rfl, rfl, hRow⟩ := hTail j hj
    rw [value_eq_of_kpair_mem hf hRow, internalSetTermCons_succ hn hb ht hj,
      internalSetBoundIdentity_value hj]

/-- The actual body-input graph satisfies the literal checker with its
actual range. No set of all terms is added to the certificate parameters. -/
theorem boundedInternalSetBodyTermMap_complete {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t) :
    V ⊧/![internalSetTermCons X n n t (internalSetBoundIdentity n), n, t, succ n,
      range (internalSetTermCons X n n t (internalSetBoundIdentity n)), ∅]
        boundedInternalSetBodyTermMap := by
  let f := internalSetTermCons X n n t (internalSetBoundIdentity n)
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hf : f ∈ internalSetTerms X n ^ succ n := internalSetTermCons_mem_function hn hb ht
  let : IsFunction f := IsFunction.of_mem hf
  have hHead : (⟨(0 : V), t⟩ₖ : V) ∈ f :=
    (IsFunction.value_eq_iff_kpair_mem
      ((domain_eq_of_mem_function hf).symm ▸ body_map_zero_mem_succ hn)).mp
        (internalSetTermCons_zero hn hb ht)
  apply (eval_boundedInternalSetBodyTermMap_iff _).mpr
  change n ∈ (ω : V) ∧ succ n = succ n ∧ range f = range f ∧
    f ∈ range f ^ succ n ∧ (∅ : V) = ∅ ∧ (⟨(∅ : V), t⟩ₖ : V) ∈ f ∧
      ∀ i ∈ n, ∃ j ∈ succ n, ∃ u ∈ range f,
        j = succ i ∧ u = internalSetBvar i ∧ (⟨j, u⟩ₖ : V) ∈ f
  refine ⟨hn, rfl, rfl, mem_function_range_of_mem_function hf, rfl, ?_, ?_⟩
  · simpa only [zero_def] using hHead
  · intro i hi
    have hsi := body_map_succ_mem_succ hn hi
    have hValue : f ‘ (succ i) = internalSetBvar i := by
      rw [internalSetTermCons_succ hn hb ht hi, internalSetBoundIdentity_value hi]
    have hRow : (⟨succ i, internalSetBvar i⟩ₖ : V) ∈ f :=
      (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hsi)).mp hValue
    exact ⟨succ i, hsi, internalSetBvar i, mem_range_of_kpair_mem hRow, rfl, rfl, hRow⟩

private theorem body_term_map_hf_values {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    ∀ i ∈ domain (internalSetTermCons X n n t (internalSetBoundIdentity n)),
      (internalSetTermCons X n n t (internalSetBoundIdentity n)) ‘ i ∈
        cumulativeHierarchy (ω : V) := by
  have hb := internalSetBoundIdentity_mem_function (X := X) hn
  have hf := internalSetTermCons_mem_function hn hb ht
  intro i hi
  have hi' : i ∈ succ n := domain_eq_of_mem_function hf ▸ hi
  rcases internalAssignmentIndex_cases hn hi' with rfl | ⟨j, hj, rfl⟩
  · simpa only [internalSetTermCons_zero hn hb ht] using hTerm
  · rw [internalSetTermCons_succ hn hb ht hj, internalSetBoundIdentity_value hj]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive _ hn _ hj))

/-- Actual HF membership of the entire typed body-input graph. Only the
inserted term must be HF; the whole free-name set need not be HF. -/
theorem internalSetBodyTermMap_mem_cumulativeHierarchy_omega {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetTermCons X n n t (internalSetBoundIdentity n) ∈
      cumulativeHierarchy (ω : V) := by
  have hf := internalSetTermCons_mem_function hn
    (internalSetBoundIdentity_mem_function (X := X) hn) ht
  have hDomain : domain (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  exact (IsFunction.of_mem hf).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain)
    (body_term_map_hf_values hn ht hTerm)

/-- The actual value range is HF under the same pointwise syntax bound.
This is not a claim of HF membership for the whole collection of terms. -/
theorem internalSetBodyTermMap_range_mem_cumulativeHierarchy_omega {X n t : V}
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm X n t)
    (hTerm : t ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
  have hf := internalSetTermCons_mem_function hn
    (internalSetBoundIdentity_mem_function (X := X) hn) ht
  have hDomain : domain (internalSetTermCons X n n t (internalSetBoundIdentity n)) ∈
      cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hn)
  exact (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (body_term_map_hf_values hn ht hTerm)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFiniteTermMapCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

private theorem tuple_conj_bounded {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem tuple_disj_bounded {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction k with
  | zero => exact .falsum
  | succ k ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

/-- Exact finite tuple graph. Both directions of graph membership are
checked, using only intrinsic pair bounds and a fixed external finite
conjunction/disjunction. No entire carrier of native terms is named. -/
def boundedInternalSetFiniteTermMapGraph {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall b (Matrix.disj fun i ↦ boundedTaggedKPairGraph i.val #0 (Rew.bShift (t i))) ⋏
    Matrix.conj fun i ↦ membershipBex b (boundedTaggedKPairGraph i.val #0 (Rew.bShift (t i)))

theorem boundedInternalSetFiniteTermMapGraph_membershipBounded {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteTermMapGraph b t) :=
  .and (.ball b (tuple_disj_bounded _ (fun _ ↦ boundedTaggedKPairGraph_membershipBounded _ _ _)))
    (tuple_conj_bounded _ (fun _ ↦ .bex b (boundedTaggedKPairGraph_membershipBounded _ _ _)))

/-- Fixed arity k, with arguments output, k literal tuple entries, outer
support. The support slot is deliberately unused: this matrix needs no
auxiliary values and remains valid under any enlargement of that slot. -/
def boundedInternalSetFiniteTermMapWitness (k : ℕ) : Semisentence ℒₛₑₜ (k + 2) :=
  boundedInternalSetFiniteTermMapGraph #0 (fun i : Fin k ↦ #i.castSucc.succ)

theorem boundedInternalSetFiniteTermMapWitness_membershipBounded (k : ℕ) :
    IsMembershipBounded (boundedInternalSetFiniteTermMapWitness k) :=
  boundedInternalSetFiniteTermMapGraph_membershipBounded _ _

variable {V : Type*} [SetStructure V]

/-- A convenient fixed-arity environment; for arity two this is exactly
the vector ![b, t 0, t 1, C]. This is external finite syntax only. -/
def internalSetFiniteTermMapEnvironment {k : ℕ} (b : V) (t : Fin k → V) (C : V) :
    Fin (k + 2) → V := b :> Fin.lastCases C t

omit [SetStructure V] in
@[simp] theorem internalSetFiniteTermMapEnvironment_zero {k : ℕ} (b : V) (t : Fin k → V) (C : V) :
    internalSetFiniteTermMapEnvironment b t C 0 = b := rfl

omit [SetStructure V] in
@[simp] theorem internalSetFiniteTermMapEnvironment_entry {k : ℕ}
    (b : V) (t : Fin k → V) (C : V) (i : Fin k) :
    internalSetFiniteTermMapEnvironment b t C i.castSucc.succ = t i := by
  simp [internalSetFiniteTermMapEnvironment]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The unfiltered finite graph of the actual supplied tuple. Unlike
quoteInternalAssignment A, this has no carrier filter on malformed
tuple entries. The bridge to that unchanged quotation is proved below. -/
noncomputable def internalSetFiniteTupleMap {k : ℕ} (t : Fin k → V) : V :=
  quoteInternalFiniteSet (fun i : Fin k ↦ ⟨(i.val : V), t i⟩ₖ) Finset.univ

@[simp] theorem mem_internalSetFiniteTupleMap {k : ℕ} {t : Fin k → V} {z : V} :
    z ∈ internalSetFiniteTupleMap t ↔ ∃ i : Fin k, z = ⟨(i.val : V), t i⟩ₖ := by
  simp [internalSetFiniteTupleMap]

theorem eval_boundedInternalSetFiniteTermMapGraph_iff {k : ℕ}
    (b : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInternalSetFiniteTermMapGraph b t) ↔
      b.val e ε = internalSetFiniteTupleMap (fun i ↦ (t i).val e ε) := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedInternalSetFiniteTermMapGraph b t) ↔
      (∀ z ∈ b.val e ε, ∃ i : Fin k, z = ⟨(i.val : V), (t i).val e ε⟩ₖ) ∧
        ∀ i : Fin k, ⟨(i.val : V), (t i).val e ε⟩ₖ ∈ b.val e ε := by
    simp [boundedInternalSetFiniteTermMapGraph, eval_boundedTaggedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hRows, hAll⟩
    apply mem_ext_iff.mpr
    intro z
    rw [mem_internalSetFiniteTupleMap]
    exact ⟨hRows z, by rintro ⟨i, rfl⟩; exact hAll i⟩
  · intro h
    rw [h]
    exact ⟨fun z hz ↦ mem_internalSetFiniteTupleMap.mp hz,
      fun i ↦ mem_internalSetFiniteTupleMap.mpr ⟨i, rfl⟩⟩

@[simp] theorem eval_boundedInternalSetFiniteTermMapWitness_iff {k : ℕ} (e : Fin (k + 2) → V) :
    V ⊧/e (boundedInternalSetFiniteTermMapWitness k) ↔
      e 0 = internalSetFiniteTupleMap (fun i : Fin k ↦ e i.castSucc.succ) :=
  eval_boundedInternalSetFiniteTermMapGraph_iff _ _ _ _

theorem boundedInternalSetFiniteTermMapWitness_sound {k : ℕ} {e : Fin (k + 2) → V}
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness k)) :
    e 0 = internalSetFiniteTupleMap (fun i : Fin k ↦ e i.castSucc.succ) :=
  (eval_boundedInternalSetFiniteTermMapWitness_iff _).mp h

theorem boundedInternalSetFiniteTermMapWitness_complete {k : ℕ} (t : Fin k → V) (C : V) :
    V ⊧/(internalSetFiniteTermMapEnvironment (internalSetFiniteTupleMap t) t C)
      (boundedInternalSetFiniteTermMapWitness k) := by
  apply (eval_boundedInternalSetFiniteTermMapWitness_iff _).mpr
  simp

theorem boundedInternalSetFiniteTermMapWitness_mono_support {k : ℕ} {b C D : V}
    {t : Fin k → V} (_hCD : C ⊆ D)
    (h : V ⊧/(internalSetFiniteTermMapEnvironment b t C) (boundedInternalSetFiniteTermMapWitness
      k)) :
    V ⊧/(internalSetFiniteTermMapEnvironment b t D) (boundedInternalSetFiniteTermMapWitness k) := by
  simpa only [eval_boundedInternalSetFiniteTermMapWitness_iff,
    internalSetFiniteTermMapEnvironment_zero, internalSetFiniteTermMapEnvironment_entry] using h

/-- The fixed tuple graph and the old filtered quotation are literally
equal when every supplied entry belongs to the carrier. This
does not identify arbitrary native finite domains with external Fin k. -/
theorem internalSetFiniteTupleMap_eq_quoteInternalAssignment {k : ℕ}
    (A : V) (t : Fin k → V) (hA : ∀ i, t i ∈ A) :
    internalSetFiniteTupleMap t = quoteInternalAssignment A t := by
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨i, rfl⟩ := mem_internalSetFiniteTupleMap.mp hz
    exact (pair_mem_quoteInternalAssignment_iff t hA i _).mpr rfl
  · intro hz
    have hq := (quoteInternalAssignment_valid t hA).2
    obtain ⟨j, hj, y, _hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hq z hz)
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin k j).mp hj
    have hy : y = t i := (pair_mem_quoteInternalAssignment_iff t hA i _).mp hz
    exact mem_internalSetFiniteTupleMap.mpr ⟨i, by rw [hy]⟩

theorem internalSetFiniteTupleMap_mem_function_iff {k : ℕ} (A : V) (t : Fin k → V) :
    internalSetFiniteTupleMap t ∈ A ^ (k : V) ↔ ∀ i, t i ∈ A := by
  constructor
  · intro h i
    exact range_subset_of_mem_function h _ (mem_range_of_kpair_mem
      (mem_internalSetFiniteTupleMap.mpr ⟨i, rfl⟩))
  · intro hA
    rw [internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
    exact (quoteInternalAssignment_valid t hA).2

theorem boundedInternalSetFiniteTermMapWitness_eq_quoteInternalAssignment_of_mem_function
    {k : ℕ} (A : V) {e : Fin (k + 2) → V} (hb : e 0 ∈ A ^ (k : V))
    (h : V ⊧/e (boundedInternalSetFiniteTermMapWitness k)) :
    e 0 = quoteInternalAssignment A (fun i : Fin k ↦ e i.castSucc.succ) := by
  have he := boundedInternalSetFiniteTermMapWitness_sound h
  exact he.trans (internalSetFiniteTupleMap_eq_quoteInternalAssignment A _
    ((internalSetFiniteTupleMap_mem_function_iff A _).mp (he ▸ hb)))


theorem internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega {k : ℕ} {t : Fin k → V}
    (ht : ∀ i, t i ∈ cumulativeHierarchy (ω : V)) :
    internalSetFiniteTupleMap t ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite _ Finset.univ).mem_cumulativeHierarchy_omega (by
    intro z hz
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hz
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω i.val)) (ht i))

/-- The checker has no auxiliary values, so the empty HF support works
even for arbitrary raw tuple entries. OutputHF is proved separately. -/
theorem exists_hf_boundedInternalSetFiniteTermMapWitness {k : ℕ} (t : Fin k → V) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/(internalSetFiniteTermMapEnvironment (internalSetFiniteTupleMap t) t C)
        (boundedInternalSetFiniteTermMapWitness k) :=
  ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
    boundedInternalSetFiniteTermMapWitness_complete t ∅⟩

theorem quoteInternalAssignment_mem_cumulativeHierarchy_omega_of_entries {k : ℕ}
    (A : V) {t : Fin k → V} (hA : ∀ i, t i ∈ A)
    (ht : ∀ i, t i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalAssignment A t ∈ cumulativeHierarchy (ω : V) := by
  rw [← internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
  exact internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega ht

theorem exists_hf_boundedInternalSetFiniteTermMapWitness_quote {k : ℕ}
    (A : V) {t : Fin k → V} (hA : ∀ i, t i ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/(internalSetFiniteTermMapEnvironment (quoteInternalAssignment A t) t C)
        (boundedInternalSetFiniteTermMapWitness k) := by
  rw [← internalSetFiniteTupleMap_eq_quoteInternalAssignment A t hA]
  exact exists_hf_boundedInternalSetFiniteTermMapWitness t

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedConstructorCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {k n : ℕ}

/-- A monotone outer container holds the transitive support of the raw
term-shift checker. The outer container need not itself be transitive. -/
def boundedInternalSetTermShiftContainerWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (boundedInternalSetTermShiftWitness.subst ![#1, #2, #0])

theorem boundedInternalSetTermShiftContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermShiftContainerWitness :=
  .bex #2 (boundedInternalSetTermShiftWitness_membershipBounded.subst _)

/-- One fixed finite construction covers both native membership
quantifiers. Arguments are output, bounding term, body, outer support.
Its seven auxiliaries are the inner shift support, shifted term, zero,
bound variable, membership relation, guard, and binary connective. -/
def boundedInternalSetMembershipQuantifierWitness (universal : Bool) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetTermShiftWitness.subst ![#5, #8, #6] ⋏
        boundedNumeralGraph 0 #4 ⋏ boundedTaggedKPairGraph 0 #3 #4 ⋏
        boundedNumeralGraph 1 #2 ⋏
        (if universal then boundedInternalSetNRelGraph #1 #2 #3 #5
          else boundedInternalSetRelGraph #1 #2 #3 #5) ⋏
        (if universal then boundedInternalSetOrGraph #0 #1 #9
          else boundedInternalSetAndGraph #0 #1 #9) ⋏
        (if universal then boundedInternalSetAllGraph #7 #0
          else boundedInternalSetExsGraph #7 #0))))))))

theorem boundedInternalSetMembershipQuantifierWitness_membershipBounded (universal : Bool) :
    IsMembershipBounded (boundedInternalSetMembershipQuantifierWitness universal) := by
  unfold boundedInternalSetMembershipQuantifierWitness
  refine .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedInternalSetTermShiftWitness_membershipBounded.subst _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedNumeralGraph_membershipBounded _ _) (.and ?_ (.and ?_ ?_))))))))))))
  all_goals cases universal <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact boundedInternalSetRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetNRelGraph_membershipBounded _ _ _ _
  · exact boundedInternalSetAndGraph_membershipBounded _ _ _
  · exact boundedInternalSetOrGraph_membershipBounded _ _ _
  · exact boundedInternalSetExsGraph_membershipBounded _ _
  · exact boundedInternalSetAllGraph_membershipBounded _ _

def boundedInternalSetMembershipBallWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetMembershipQuantifierWitness true

def boundedInternalSetMembershipBexWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetMembershipQuantifierWitness false

theorem boundedInternalSetMembershipBallWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetMembershipBallWitness :=
  boundedInternalSetMembershipQuantifierWitness_membershipBounded true

theorem boundedInternalSetMembershipBexWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetMembershipBexWitness :=
  boundedInternalSetMembershipQuantifierWitness_membershipBounded false

variable {V : Type*} [SetStructure V]

theorem eval_boundedInternalSetTermShiftContainerWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermShiftContainerWitness ↔
      ∃ U ∈ e 2, V ⊧/![e 0, e 1, U] boundedInternalSetTermShiftWitness := by
  simp [-Defined.eval_iff, boundedInternalSetTermShiftContainerWitness]

theorem boundedInternalSetTermShiftContainerWitness_mono_support {y t C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, t, C] boundedInternalSetTermShiftContainerWitness) :
    V ⊧/![y, t, D] boundedInternalSetTermShiftContainerWitness := by
  obtain ⟨U, hU, hBody⟩ := (eval_boundedInternalSetTermShiftContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetTermShiftContainerWitness_iff _).mpr ⟨U, hCD _ hU, hBody⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem boundedInternalSetTermShiftContainerWitness_sound {y t C : V}
    (h : V ⊧/![y, t, C] boundedInternalSetTermShiftContainerWitness) :
    y = internalSetTermShift t := by
  obtain ⟨U, _hU, hBody⟩ := (eval_boundedInternalSetTermShiftContainerWitness_iff _).mp h
  exact boundedInternalSetTermShiftWitness_sound hBody

theorem eval_boundedInternalSetMembershipQuantifierWitness_iff
    (universal : Bool) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetMembershipQuantifierWitness universal) ↔
      ∃ U ∈ e 3, ∃ v ∈ e 3, ∃ z ∈ e 3, ∃ b ∈ e 3,
        ∃ r ∈ e 3, ∃ a ∈ e 3, ∃ c ∈ e 3,
          (V ⊧/![v, e 1, U] boundedInternalSetTermShiftWitness) ∧
          z = (0 : V) ∧ b = internalSetBvar z ∧ r = (1 : V) ∧
          a = (if universal then internalSetNRel r b v else internalSetRel r b v) ∧
          c = (if universal then internalSetOr a (e 2) else internalSetAnd a (e 2)) ∧
          e 0 = (if universal then internalSetAll c else internalSetExs c) := by
  cases universal <;>
    simp [-Defined.eval_iff, boundedInternalSetMembershipQuantifierWitness,
      eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff, internalSetBvar,
      eval_boundedInternalSetNRelGraph_iff, eval_boundedInternalSetRelGraph_iff,
      eval_boundedInternalSetOrGraph_iff, eval_boundedInternalSetAndGraph_iff,
      eval_boundedInternalSetAllGraph_iff, eval_boundedInternalSetExsGraph_iff]

theorem boundedInternalSetMembershipQuantifierWitness_mono_support
    (universal : Bool) {y u p C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![y, u, p, C] (boundedInternalSetMembershipQuantifierWitness universal)) :
    V ⊧/![y, u, p, D] (boundedInternalSetMembershipQuantifierWitness universal) := by
  obtain ⟨U, hU, v, hv, z, hz, b, hb, r, hr, a, ha, c, hc, hBody⟩ :=
    (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mp h
  exact (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mpr
    ⟨U, hCD _ hU, v, hCD _ hv, z, hCD _ hz, b, hCD _ hb, r, hCD _ hr,
      a, hCD _ ha, c, hCD _ hc, hBody⟩

theorem boundedInternalSetMembershipQuantifierWitness_sound
    (universal : Bool) {y u p C : V}
    (h : V ⊧/![y, u, p, C] (boundedInternalSetMembershipQuantifierWitness universal)) :
    y = (if universal then internalSetMembershipBall u p else internalSetMembershipBex u p) := by
  obtain ⟨U, _hU, v, _hv, z, _hz, b, _hb, r, _hr, a, _ha, c, _hc, hShift, rfl, rfl, rfl, rfl,
    rfl, hy⟩ :=
    (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mp h
  have hv := boundedInternalSetTermShiftWitness_sound hShift
  cases universal <;> simpa [internalSetMembershipBall, internalSetMembershipBex, hv] using hy


/-- Raw HF inputs suffice; neither a term grammar nor a formula grammar
is needed to bound the literal membership-quantifier constructor. -/
theorem internalSetMembershipBall_mem_cumulativeHierarchy_omega {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetMembershipBall u p ∈ cumulativeHierarchy (ω : V) :=
  internalSetAll_mem_cumulativeHierarchy_omega
    (internalSetOr_mem_cumulativeHierarchy_omega
      (internalSetNRel_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
        (internalSetBvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))
        (internalSetTermShift_mem_cumulativeHierarchy_omega hu)) hp)

theorem internalSetMembershipBex_mem_cumulativeHierarchy_omega {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetMembershipBex u p ∈ cumulativeHierarchy (ω : V) :=
  internalSetExs_mem_cumulativeHierarchy_omega
    (internalSetAnd_mem_cumulativeHierarchy_omega
      (internalSetRel_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1))
        (internalSetBvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)))
        (internalSetTermShift_mem_cumulativeHierarchy_omega hu)) hp)

theorem exists_hf_boundedInternalSetTermShiftContainerWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermShift t, t, C] boundedInternalSetTermShiftContainerWitness := by
  obtain ⟨U, hU, hBody⟩ := exists_hf_boundedInternalSetTermShiftWitness ht
  refine ⟨({U} : V), ?_, (eval_boundedInternalSetTermShiftContainerWitness_iff _).mpr
    ⟨U, by simp, hBody⟩⟩
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hU hU) (by intro x hx; simpa using hx)

theorem exists_hf_boundedInternalSetMembershipQuantifierWitness
    (universal : Bool) {u p : V} (hu : u ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![if universal then internalSetMembershipBall u p else internalSetMembershipBex u p, u,
        p, C]
        (boundedInternalSetMembershipQuantifierWitness universal) := by
  obtain ⟨U, hU, hShift⟩ := exists_hf_boundedInternalSetTermShiftWitness hu
  let v := internalSetTermShift u
  let b := internalSetBvar (0 : V)
  let a := if universal then internalSetNRel (1 : V) b v else internalSetRel (1 : V) b v
  let c := if universal then internalSetOr a p else internalSetAnd a p
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)
  have h1 : (1 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)
  have hv : v ∈ cumulativeHierarchy (ω : V) := internalSetTermShift_mem_cumulativeHierarchy_omega hu
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetBvar_mem_cumulativeHierarchy_omega h0
  have ha : a ∈ cumulativeHierarchy (ω : V) := by
    cases universal
    · exact internalSetRel_mem_cumulativeHierarchy_omega h1 hb hv
    · exact internalSetNRel_mem_cumulativeHierarchy_omega h1 hb hv
  have hc : c ∈ cumulativeHierarchy (ω : V) := by
    cases universal
    · exact internalSetAnd_mem_cumulativeHierarchy_omega ha hp
    · exact internalSetOr_mem_cumulativeHierarchy_omega ha hp
  let values : Fin 7 → V := ![U, v, 0, b, 1, a, c]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hU, hv, h0, hb, h1, ha, hc, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 7) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨C, hC, (eval_boundedInternalSetMembershipQuantifierWitness_iff _ _).mpr
    ⟨U, hMem 0, v, hMem 1, 0, hMem 2, b, hMem 3, 1, hMem 4, a, hMem 5, c, hMem 6,
      hShift, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  cases universal <;> rfl

theorem boundedInternalSetMembershipBallWitness_sound {y u p C : V}
    (h : V ⊧/![y, u, p, C] boundedInternalSetMembershipBallWitness) :
    y = internalSetMembershipBall u p :=
  boundedInternalSetMembershipQuantifierWitness_sound true h

theorem boundedInternalSetMembershipBexWitness_sound {y u p C : V}
    (h : V ⊧/![y, u, p, C] boundedInternalSetMembershipBexWitness) :
    y = internalSetMembershipBex u p :=
  boundedInternalSetMembershipQuantifierWitness_sound false h

theorem boundedInternalSetMembershipBallWitness_mono_support {y u p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, u, p, C] boundedInternalSetMembershipBallWitness) :
    V ⊧/![y, u, p, D] boundedInternalSetMembershipBallWitness :=
  boundedInternalSetMembershipQuantifierWitness_mono_support true hCD h

theorem boundedInternalSetMembershipBexWitness_mono_support {y u p C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, u, p, C] boundedInternalSetMembershipBexWitness) :
    V ⊧/![y, u, p, D] boundedInternalSetMembershipBexWitness :=
  boundedInternalSetMembershipQuantifierWitness_mono_support false hCD h

theorem exists_hf_boundedInternalSetMembershipBallWitness {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetMembershipBall u p, u, p, C] boundedInternalSetMembershipBallWitness :=
  exists_hf_boundedInternalSetMembershipQuantifierWitness true hu hp

theorem exists_hf_boundedInternalSetMembershipBexWitness {u p : V}
    (hu : u ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetMembershipBex u p, u, p, C] boundedInternalSetMembershipBexWitness :=
  exists_hf_boundedInternalSetMembershipQuantifierWitness false hu hp

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNativeIdentityMapCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- A literal checker for a native tagged identity map. Arguments f,D,R.
The named R is a codomain bound, not asserted to be the exact range.
Every native domain element must have its tagged row in the function. -/
def boundedInternalSetTaggedIdentityMap (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #1 (membershipBex #3
      (boundedTaggedKPairGraph tag #0 #1 ⋏ boundedPairMemGraph #2 #1 #0))

theorem boundedInternalSetTaggedIdentityMap_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetTaggedIdentityMap tag) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball #1 (.bex #3 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetTaggedIdentityMap_iff (tag : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetTaggedIdentityMap tag) ↔
      e 0 ∈ (e 2) ^ (e 1) ∧
        ∀ i ∈ e 1, ∃ t ∈ e 2, t = (⟨(tag : V), i⟩ₖ : V) ∧ ⟨i, t⟩ₖ ∈ e 0 := by
  simp [boundedInternalSetTaggedIdentityMap, eval_boundedFunctionGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedPairMemGraph_iff]

/-- Enlarging the codomain support keeps every actual production row. -/
theorem boundedInternalSetTaggedIdentityMap_mono_range (tag : ℕ) {f D R S : V}
    (hRS : R ⊆ S)
    (h : V ⊧/![f, D, R] (boundedInternalSetTaggedIdentityMap tag)) :
    V ⊧/![f, D, S] (boundedInternalSetTaggedIdentityMap tag) := by
  obtain ⟨hf, hRows⟩ := (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mp h
  apply (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hf hRS, ?_⟩
  intro i hi
  obtain ⟨t, ht, hTag, hRow⟩ := hRows i hi
  exact ⟨t, hRS t ht, hTag, hRow⟩


/-- The actual total syntax map on an arbitrary native set domain. -/
noncomputable def internalSetTaggedIdentityMap (tag : ℕ) (D : V) : V :=
  classFunctionRestriction (fun i ↦ (⟨(tag : V), i⟩ₖ : V)) (by zdef) D

instance internalSetTaggedIdentityMap.definable (tag : ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetTaggedIdentityMap tag) := by
  have hd : ℒₛₑₜ-relation[V] (fun f D ↦
      ∀ z, z ∈ f ↔ ∃ i ∈ D, z = (⟨i, ⟨(tag : V), i⟩ₖ⟩ₖ : V)) := by zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetTaggedIdentityMap, mem_classFunctionRestriction]
  rfl

@[simp] theorem kpair_mem_internalSetTaggedIdentityMap_iff {tag : ℕ} {D i t : V} :
    ⟨i, t⟩ₖ ∈ internalSetTaggedIdentityMap tag D ↔
      i ∈ D ∧ t = (⟨(tag : V), i⟩ₖ : V) :=
  kpair_mem_classFunctionRestriction

theorem internalSetTaggedIdentityMap_mem_function (tag : ℕ) (D : V) :
    internalSetTaggedIdentityMap tag D ∈ range (internalSetTaggedIdentityMap tag D) ^ D := by
  let G : V → V := fun i ↦ (⟨(tag : V), i⟩ₖ : V)
  have hG : ℒₛₑₜ-function₁[V] G :=
    Language.DefinableFunction₂.comp (F := kpair) (.const (tag : V)) (.projection 0)
  change classFunctionRestriction G hG D ∈ range (classFunctionRestriction G hG D) ^ D
  simpa only [domain_classFunctionRestriction] using
    (classFunctionRestriction.isFunction G hG D).mem_function

/-- Functionhood and the checked native rows determine the whole map.
Neither the domain nor the claimed graph needs to be HF or externally
finite; in particular no native ordinal is decoded as an external index. -/
theorem boundedInternalSetTaggedIdentityMap_sound (tag : ℕ) {f D R : V}
    (h : V ⊧/![f, D, R] (boundedInternalSetTaggedIdentityMap tag)) :
    f = internalSetTaggedIdentityMap tag D := by
  obtain ⟨hf, hRows⟩ := (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mp h
  let : IsFunction f := IsFunction.of_mem hf
  ext z
  constructor
  · intro hz
    obtain ⟨i, hi, t, _ht, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf z hz)
    obtain ⟨u, _hu, hTag, hRow⟩ := hRows i hi
    exact kpair_mem_internalSetTaggedIdentityMap_iff.mpr
      ⟨hi, (IsFunction.unique hz hRow).trans hTag⟩
  · intro hz
    obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hz
    obtain ⟨t, _ht, hTag, hRow⟩ := hRows i hi
    exact hTag ▸ hRow

theorem boundedInternalSetTaggedIdentityMap_complete (tag : ℕ) (D : V) :
    V ⊧/![internalSetTaggedIdentityMap tag D, D, range (internalSetTaggedIdentityMap tag D)]
      (boundedInternalSetTaggedIdentityMap tag) := by
  apply (eval_boundedInternalSetTaggedIdentityMap_iff tag _).mpr
  refine ⟨internalSetTaggedIdentityMap_mem_function tag D, ?_⟩
  intro i hi
  have hRow : (⟨i, ⟨(tag : V), i⟩ₖ⟩ₖ : V) ∈ internalSetTaggedIdentityMap tag D :=
    kpair_mem_internalSetTaggedIdentityMap_iff.mpr ⟨hi, rfl⟩
  exact ⟨_, mem_range_of_kpair_mem hRow, rfl, hRow⟩

theorem internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega (tag : ℕ) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetTaggedIdentityMap tag D ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _ hD
  intro i hi
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive D hD i hi)

theorem internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega (tag : ℕ) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetTaggedIdentityMap tag D) ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_range_mem_cumulativeHierarchy_omega _ _ hD
  intro i hi
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω tag))
    ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive D hD i hi)

theorem internalSetBoundIdentity_eq_taggedIdentityMap (D : V) :
    internalSetBoundIdentity D = internalSetTaggedIdentityMap 0 D := by
  ext z
  simp only [internalSetBoundIdentity, internalSetTaggedIdentityMap,
    mem_classFunctionRestriction, internalSetBvar, cast_zero_def]

theorem internalSetFreeIdentity_eq_taggedIdentityMap (D : V) :
    internalSetFreeIdentity D = internalSetTaggedIdentityMap 1 D := by
  ext z
  simp only [internalSetFreeIdentity, internalSetTaggedIdentityMap,
    mem_classFunctionRestriction, internalSetFvar, cast_one_def]

/-- The bound-index identity checker is exact on arbitrary raw domains,
not only on native natural numbers. Grammar is a separate condition. -/
theorem boundedInternalSetBoundIdentityMap_sound {f D R : V}
    (h : V ⊧/![f, D, R] (boundedInternalSetTaggedIdentityMap 0)) :
    f = internalSetBoundIdentity D :=
  (boundedInternalSetTaggedIdentityMap_sound 0 h).trans
    (internalSetBoundIdentity_eq_taggedIdentityMap D).symm

theorem boundedInternalSetFreeIdentityMap_sound {f D R : V}
    (h : V ⊧/![f, D, R] (boundedInternalSetTaggedIdentityMap 1)) :
    f = internalSetFreeIdentity D :=
  (boundedInternalSetTaggedIdentityMap_sound 1 h).trans
    (internalSetFreeIdentity_eq_taggedIdentityMap D).symm

theorem boundedInternalSetBoundIdentityMap_complete (D : V) :
    V ⊧/![internalSetBoundIdentity D, D, range (internalSetBoundIdentity D)]
      (boundedInternalSetTaggedIdentityMap 0) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact boundedInternalSetTaggedIdentityMap_complete 0 D

theorem boundedInternalSetFreeIdentityMap_complete (D : V) :
    V ⊧/![internalSetFreeIdentity D, D, range (internalSetFreeIdentity D)]
      (boundedInternalSetTaggedIdentityMap 1) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact boundedInternalSetTaggedIdentityMap_complete 1 D

theorem internalSetBoundIdentity_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundIdentity D ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega 0 hD

theorem internalSetFreeIdentity_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeIdentity D ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_mem_cumulativeHierarchy_omega 1 hD

theorem internalSetBoundIdentity_range_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetBoundIdentity D) ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetBoundIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega 0 hD

theorem internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    range (internalSetFreeIdentity D) ∈ cumulativeHierarchy (ω : V) := by
  rw [internalSetFreeIdentity_eq_taggedIdentityMap]
  exact internalSetTaggedIdentityMap_range_mem_cumulativeHierarchy_omega 1 hD

/-- Actual HF range witnesses suffice for composition with a surrounding
bounded syntax-production certificate. -/
theorem exists_hf_boundedInternalSetBoundIdentityMap {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    ∃ R ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundIdentity D, D, R] (boundedInternalSetTaggedIdentityMap 0) :=
  ⟨range (internalSetBoundIdentity D),
    internalSetBoundIdentity_range_mem_cumulativeHierarchy_omega hD,
    boundedInternalSetBoundIdentityMap_complete D⟩

theorem exists_hf_boundedInternalSetFreeIdentityMap {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V)) :
    ∃ R ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFreeIdentity D, D, R] (boundedInternalSetTaggedIdentityMap 1) :=
  ⟨range (internalSetFreeIdentity D),
    internalSetFreeIdentity_range_mem_cumulativeHierarchy_omega hD,
    boundedInternalSetFreeIdentityMap_complete D⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPrefixTermMapCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- A fixed number of successor operations on an arbitrary native input.
Every intermediate predecessor is bounded by its claimed successor. -/
def boundedInternalSetFixedContextGraph {ξ : Type*} {m : ℕ} :
    ℕ → Semiterm ℒₛₑₜ ξ m → Semiterm ℒₛₑₜ ξ m → Semiformula ℒₛₑₜ ξ m
  | 0, y, x => .rel Language.Eq.eq ![y, x]
  | k+1, y, x => membershipBex y
      (boundedInternalSetFixedContextGraph k #0 (Rew.bShift x) ⋏
        boundedInsertGraph (Rew.bShift y) #0 #0)

theorem boundedInternalSetFixedContextGraph_membershipBounded {ξ : Type*} {m : ℕ}
    (k : ℕ) (y x : Semiterm ℒₛₑₜ ξ m) :
    IsMembershipBounded (boundedInternalSetFixedContextGraph k y x) := by
  induction k generalizing m with
  | zero => exact .rel _ _
  | succ k ih => exact .bex y (.and (ih _ _) (boundedInsertGraph_membershipBounded _ _ _))

/-- One fixed head row. Arguments f,K,L,R; both numeral indices and the
actual tagged output are independently checked inside their named bounds. -/
def boundedInternalSetPrefixHeadClause (j s : ℕ) : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBex #3 (membershipBex #5
    (boundedNumeralGraph j #2 ⋏
      (boundedNumeralGraph s #1 ⋏
        (boundedTaggedKPairGraph 0 #0 #1 ⋏ boundedPairMemGraph #3 #2 #0)))))

theorem boundedInternalSetPrefixHeadClause_membershipBounded (j s : ℕ) :
    IsMembershipBounded (boundedInternalSetPrefixHeadClause j s) :=
  .bex #1 (.bex #3 (.bex #5
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Every native tail index gets its two fixed successor shifts checked.
Arguments f, n, K, L, R; no entire term carrier is a certificate parameter. -/
def boundedInternalSetPrefixTailClause (k l : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBall #1 (membershipBex #3 (membershipBex #5 (membershipBex #7
    (boundedInternalSetFixedContextGraph k #2 #3 ⋏
      (boundedInternalSetFixedContextGraph l #1 #3 ⋏
        (boundedTaggedKPairGraph 0 #0 #1 ⋏ boundedPairMemGraph #4 #2 #0))))))

theorem boundedInternalSetPrefixTailClause_membershipBounded (k l : ℕ) :
    IsMembershipBounded (boundedInternalSetPrefixTailClause k l) :=
  .ball #1 (.bex #3 (.bex #5 (.bex #7
    (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _)))))))

private theorem prefix_matrix_conj_bounded {k m : ℕ} {φ : Fin k → Semisentence ℒₛₑₜ m}
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ hφ i.succ))

/-- Exact prefix-reindexing map certificate. Arguments f,n,K,L,R.
Only the fixed finite prefix and its reindexing are external; the tail n
is native. K and L are checked source and target contexts, respectively. -/
def boundedInternalSetPrefixTermMap {k l : ℕ} (σ : Fin k → Fin l) : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #1 ⋏
    (boundedInternalSetFixedContextGraph k #2 #1 ⋏
      (boundedInternalSetFixedContextGraph l #3 #1 ⋏
        (boundedRangeGraph #4 #0 ⋏
          (boundedFunctionGraph #0 #2 #4 ⋏
            ((Matrix.conj fun i : Fin k ↦ boundedInternalSetPrefixHeadClause i.val (σ i).val).subst
              ![#0, #2, #3, #4] ⋏ boundedInternalSetPrefixTailClause k l)))))

theorem boundedInternalSetPrefixTermMap_membershipBounded {k l : ℕ} (σ : Fin k → Fin l) :
    IsMembershipBounded (boundedInternalSetPrefixTermMap σ) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetFixedContextGraph_membershipBounded _ _ _)
        (.and (boundedRangeGraph_membershipBounded _ _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (.and ((prefix_matrix_conj_bounded
              (fun _ ↦ boundedInternalSetPrefixHeadClause_membershipBounded _ _)).subst _)
              (boundedInternalSetPrefixTailClause_membershipBounded _ _))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetFixedContextGraph_iff {ξ : Type*} {m : ℕ} (k : ℕ)
    (y x : Semiterm ℒₛₑₜ ξ m) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInternalSetFixedContextGraph k y x) ↔
      y.val e ε = internalSetNativeContext k (x.val e ε) := by
  induction k generalizing m with
  | zero => simp [boundedInternalSetFixedContextGraph, internalSetNativeContext]
  | succ k ih =>
    have hRaw : Semiformula.Eval (M := V) e ε (boundedInternalSetFixedContextGraph (k+1) y x) ↔
        ∃ u ∈ y.val e ε, u = internalSetNativeContext k (x.val e ε) ∧
          y.val e ε = succ u := by
      simp [boundedInternalSetFixedContextGraph, ih, eval_boundedInsertGraph_iff, SetTheory.succ]
    rw [hRaw]
    constructor
    · rintro ⟨u, _hu, rfl, h⟩
      exact h
    · intro h
      exact ⟨_, h ▸ mem_succ_self _, rfl, h⟩

private theorem eval_prefix_head (j s : ℕ) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetPrefixHeadClause j s) ↔
      (j : V) ∈ e 1 ∧ (s : V) ∈ e 2 ∧ internalSetBvar (s : V) ∈ e 3 ∧
        (⟨(j : V), internalSetBvar (s : V)⟩ₖ : V) ∈ e 0 := by
  simp [boundedInternalSetPrefixHeadClause, eval_boundedNumeralGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedPairMemGraph_iff, internalSetBvar, cast_zero_def]

private theorem eval_prefix_tail (k l : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixTailClause k l) ↔
      ∀ i ∈ e 1, internalSetNativeContext k i ∈ e 2 ∧ internalSetNativeContext l i ∈ e 3 ∧
        internalSetBvar (internalSetNativeContext l i) ∈ e 4 ∧
          (⟨internalSetNativeContext k i, internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈
            e 0 := by
  simp [boundedInternalSetPrefixTailClause, eval_boundedInternalSetFixedContextGraph_iff,
    eval_boundedTaggedKPairGraph_iff, eval_boundedPairMemGraph_iff, internalSetBvar, cast_zero_def]

omit [Nonempty V] in
private theorem eval_prefix_matrix_conj {k m : ℕ} (φ : Fin k → Semisentence ℒₛₑₜ m)
    (e : Fin m → V) : V ⊧/e (Matrix.conj φ) ↔ ∀ i, V ⊧/e (φ i) := by
  induction k with
  | zero => simp [Matrix.conj]
  | succ k ih => simp [Matrix.conj, ih, Fin.forall_fin_succ, Matrix.vecTail]

@[simp] theorem eval_boundedInternalSetPrefixTermMap_iff {k l : ℕ}
    (σ : Fin k → Fin l) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetPrefixTermMap σ) ↔
      e 1 ∈ (ω : V) ∧ e 2 = internalSetNativeContext k (e 1) ∧
        e 3 = internalSetNativeContext l (e 1) ∧ e 4 = range (e 0) ∧ e 0 ∈ (e 4) ^ (e 2) ∧
          (∀ i : Fin k, (i.val : V) ∈ e 2 ∧ ((σ i).val : V) ∈ e 3 ∧
            internalSetBvar ((σ i).val : V) ∈ e 4 ∧
              (⟨(i.val : V), internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ e 0) ∧
          ∀ i ∈ e 1, internalSetNativeContext k i ∈ e 2 ∧ internalSetNativeContext l i ∈ e 3 ∧
            internalSetBvar (internalSetNativeContext l i) ∈ e 4 ∧
              (⟨internalSetNativeContext k i,
                internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈ e 0 := by
  have hHeads : V ⊧/e
      ((Matrix.conj fun i : Fin k ↦ boundedInternalSetPrefixHeadClause i.val (σ i).val).subst
        ![#0, #2, #3, #4]) ↔
      ∀ i : Fin k, (i.val : V) ∈ e 2 ∧ ((σ i).val : V) ∈ e 3 ∧
        internalSetBvar ((σ i).val : V) ∈ e 4 ∧
          (⟨(i.val : V), internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ e 0 := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val e Empty.elim ∘ (![#0, #2, #3, #4] : Fin 4 → Semiterm ℒₛₑₜ Empty 5) =
        ![e 0, e 2, e 3, e 4] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
    rw [eval_prefix_matrix_conj]
    exact forall_congr' (fun i ↦ eval_prefix_head i.val (σ i).val _)
  simp only [boundedInternalSetPrefixTermMap, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_boundedNaturalGraph_iff,
    eval_boundedInternalSetFixedContextGraph_iff, eval_boundedRangeGraph_iff,
    eval_boundedFunctionGraph_iff, hHeads, eval_prefix_tail, Semiterm.val_bvar]
 
private theorem prefix_context_mem {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (k : ℕ) :
    internalSetNativeContext k i ∈ internalSetNativeContext k n := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    change succ (internalSetNativeContext k i) ∈ succ (internalSetNativeContext k n)
    let := IsOrdinal.nat (internalSetNativeContext_mem_omega hn k)
    let := IsOrdinal.nat (internalSetNativeContext_mem_omega
      (IsOrdinal.ω.transitive n hn i hi) k)
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr ih))

private theorem prefix_context_index_cases {n j : V} (hn : n ∈ (ω : V)) (k : ℕ)
    (hj : j ∈ internalSetNativeContext k n) :
    (∃ i : Fin k, j = (i.val : V)) ∨ ∃ i ∈ n, j = internalSetNativeContext k i := by
  induction k generalizing j with
  | zero => exact Or.inr ⟨j, hj, rfl⟩
  | succ k ih =>
    change j ∈ succ (internalSetNativeContext k n) at hj
    rcases internalAssignmentIndex_cases (internalSetNativeContext_mem_omega hn k) hj with
      rfl | ⟨a, ha, rfl⟩
    · exact Or.inl ⟨0, by simp only [Fin.val_zero, cast_zero_def]⟩
    · rcases ih ha with ⟨i, hi⟩ | ⟨i, hi, he⟩
      · left
        refine ⟨i.succ, ?_⟩
        simpa only [Fin.val_succ, num_succ_def] using congrArg succ hi
      · exact Or.inr ⟨i, hi, congrArg succ he⟩

private theorem termMapPrefix_eq_assignmentPrefix (X m n b : V) {k : ℕ} (t : Fin k → V) :
    internalSetTermMapPrefix X m n t b =
      internalAssignmentPrefix (internalSetTerms X m) n t b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change assignmentPrepend _ _ _ (internalSetTermMapPrefix X m n (fun i ↦ t i.succ) b) = _
    rw [ih]
    rfl

private theorem assignmentPrefix_tail_value {A n v : V} (hv : IsInternalAssignment A n v)
    {k : ℕ} {w : Fin k → V} (hw : ∀ i, w i ∈ A) {i : V} (hi : i ∈ n) :
    (internalAssignmentPrefix A n w v) ‘ (internalSetNativeContext k i) = v ‘ i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (assignmentPrepend A (internalSetNativeContext k n) (w 0)
      (internalAssignmentPrefix A n (fun j ↦ w j.succ) v)) ‘
        (succ (internalSetNativeContext k i)) = _
    rw [assignmentPrepend_succ (internalAssignmentPrefix_valid hv (fun j ↦ hw j.succ))
      (hw 0) (prefix_context_mem hv.1 hi k)]
    exact ih (fun j ↦ hw j.succ)


/-- The unchanged inline bound-term map used by native prefix substitution. -/
noncomputable def internalSetPrefixTermMap {k l : ℕ} (X n : V) (σ : Fin k → Fin l) : V :=
  internalSetTermMapPrefix X (internalSetNativeContext l n) n
    (fun i ↦ internalSetBvar ((σ i).val : V))
    (internalSetNativeMapLift X n l (internalSetBoundIdentity n))

instance internalSetPrefixTermMap.definable {k l : ℕ} (σ : Fin k → Fin l) :
    ℒₛₑₜ-function₂[V] (fun X n ↦ internalSetPrefixTermMap X n σ) := by
  let : ℒₛₑₜ-function₁[V] (internalSetNativeContext l) :=
    internalSetNativeContext_function_definable l
  let : ℒₛₑₜ-function₃[V] (fun X n b ↦ internalSetNativeMapLift X n l b) :=
    internalSetNativeMapLift_function_definable l
  exact internalSetTermMapPrefix_function_definable _ _ _ _ _
    (.projection 0)
    (Language.DefinableFunction₁.comp (F := internalSetNativeContext l) (.projection 1))
    (.projection 1)
    (Language.DefinableFunction₃.comp (F := fun X n b ↦ internalSetNativeMapLift X n l b)
      (.projection 0) (.projection 1)
      (Language.DefinableFunction₁.comp (F := internalSetBoundIdentity) (.projection 1)))
    (fun _ ↦ .const _)

theorem internalSetPrefixTermMap_mem_function {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) :
    internalSetPrefixTermMap X n σ ∈
      internalSetTerms X (internalSetNativeContext l n) ^ internalSetNativeContext k n :=
  internalSetTermMapPrefix_mem_function hn
    (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l)
    (fun i ↦ isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l, internalSetNativeContext_prefixIndex hn (σ i)⟩)

theorem internalSetPrefixTermMap_head_value {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) (i : Fin k) :
    (internalSetPrefixTermMap X n σ) ‘ (i.val : V) = internalSetBvar ((σ i).val : V) := by
  unfold internalSetPrefixTermMap
  rw [termMapPrefix_eq_assignmentPrefix]
  exact internalAssignmentPrefix_value
    ⟨hn, internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l⟩
    (fun j ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨internalSetNativeContext_mem_omega hn l, internalSetNativeContext_prefixIndex hn (σ j)⟩)) i

private theorem nativeMapLift_identity_value {X n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ n) (l : ℕ) :
    (internalSetNativeMapLift X n l (internalSetBoundIdentity n)) ‘ i =
      internalSetBvar (internalSetNativeContext l i) := by
  induction l with
  | zero => exact internalSetBoundIdentity_value hi
  | succ l ih =>
    change (internalSetShiftMap X (internalSetNativeContext l n)
      (internalSetNativeMapLift X n l (internalSetBoundIdentity n))) ‘ i =
        internalSetBvar (succ (internalSetNativeContext l i))
    rw [internalSetShiftMap_value
      (internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l) hi,
      ih, internalSetTermShift_bvar]

theorem internalSetPrefixTermMap_tail_value {k l : ℕ} (σ : Fin k → Fin l)
    {X n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    (internalSetPrefixTermMap X n σ) ‘ (internalSetNativeContext k i) =
      internalSetBvar (internalSetNativeContext l i) := by
  unfold internalSetPrefixTermMap
  rw [termMapPrefix_eq_assignmentPrefix,
    assignmentPrefix_tail_value
      ⟨hn, internalSetNativeMapLift_mem_function (internalSetBoundIdentity_mem_function hn) l⟩
      (fun j ↦ mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
        ⟨internalSetNativeContext_mem_omega hn l,
          internalSetNativeContext_prefixIndex hn (σ j)⟩)) hi]
  exact nativeMapLift_identity_value hn hi l

private theorem prefix_function_eq_of_values {f g D A B : V}
    (hf : f ∈ A ^ D) (hg : g ∈ B ^ D) (h : ∀ i ∈ D, f ‘ i = g ‘ i) : f = g :=
  nativeFunction_eq_of_values
    (mem_function_of_mem_function_of_subset hf (fun _ hx ↦ mem_union_iff.mpr (.inl hx)))
    (mem_function_of_mem_function_of_subset hg (fun _ hx ↦ mem_union_iff.mpr (.inr hx))) h

theorem boundedInternalSetPrefixTermMap_sound {k l : ℕ} (σ : Fin k → Fin l)
    {X f n K L R : V} (h : V ⊧/![f, n, K, L, R] (boundedInternalSetPrefixTermMap σ)) :
    n ∈ (ω : V) ∧ K = internalSetNativeContext k n ∧ L = internalSetNativeContext l n ∧
      f = internalSetPrefixTermMap X n σ := by
  have hData := (eval_boundedInternalSetPrefixTermMap_iff σ _).mp h
  change n ∈ (ω : V) ∧ K = internalSetNativeContext k n ∧
    L = internalSetNativeContext l n ∧ R = range f ∧ f ∈ R ^ K ∧
    (∀ i : Fin k, (i.val : V) ∈ K ∧ ((σ i).val : V) ∈ L ∧
      internalSetBvar ((σ i).val : V) ∈ R ∧
        (⟨(i.val : V), internalSetBvar ((σ i).val : V)⟩ₖ : V) ∈ f) ∧
    (∀ i ∈ n, internalSetNativeContext k i ∈ K ∧ internalSetNativeContext l i ∈ L ∧
      internalSetBvar (internalSetNativeContext l i) ∈ R ∧
        (⟨internalSetNativeContext k i, internalSetBvar (internalSetNativeContext l i)⟩ₖ : V) ∈ f)
    at hData
  obtain ⟨hn, rfl, rfl, _hRange, hf, hHeads, hTail⟩ := hData
  refine ⟨hn, rfl, rfl, ?_⟩
  apply prefix_function_eq_of_values hf (internalSetPrefixTermMap_mem_function σ hn)
  intro j hj
  rcases prefix_context_index_cases hn k hj with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [value_eq_of_kpair_mem hf (hHeads i).2.2.2, internalSetPrefixTermMap_head_value σ hn]
  · rw [value_eq_of_kpair_mem hf (hTail i hi).2.2.2, internalSetPrefixTermMap_tail_value σ hn hi]

theorem boundedInternalSetPrefixTermMap_complete {k l : ℕ} (σ : Fin k → Fin l)
    {X n : V} (hn : n ∈ (ω : V)) :
    V ⊧/![internalSetPrefixTermMap X n σ, n, internalSetNativeContext k n,
      internalSetNativeContext l n, range (internalSetPrefixTermMap X n σ)]
        (boundedInternalSetPrefixTermMap σ) := by
  let f := internalSetPrefixTermMap X n σ
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  let : IsFunction f := IsFunction.of_mem hf
  have hRow {j : V} (hj : j ∈ internalSetNativeContext k n) :
      (⟨j, f ‘ j⟩ₖ : V) ∈ f :=
    (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hj)).mp rfl
  apply (eval_boundedInternalSetPrefixTermMap_iff σ _).mpr
  refine ⟨hn, rfl, rfl, rfl, mem_function_range_of_mem_function hf, ?_, ?_⟩
  · intro i
    have hs := internalSetNativeContext_prefixIndex hn i
    have ht := internalSetNativeContext_prefixIndex hn (σ i)
    have h := hRow hs
    rw [internalSetPrefixTermMap_head_value σ hn] at h
    exact ⟨hs, ht, mem_range_of_kpair_mem h, h⟩
  · intro i hi
    have hs := prefix_context_mem hn hi k
    have ht := prefix_context_mem hn hi l
    have h := hRow hs
    rw [internalSetPrefixTermMap_tail_value σ hn hi] at h
    exact ⟨hs, ht, mem_range_of_kpair_mem h, h⟩

private theorem prefix_map_hf_values {k l : ℕ} (σ : Fin k → Fin l) {X n : V}
    (hn : n ∈ (ω : V)) :
    ∀ j ∈ domain (internalSetPrefixTermMap X n σ),
      (internalSetPrefixTermMap X n σ) ‘ j ∈ cumulativeHierarchy (ω : V) := by
  intro j hj
  have hj' : j ∈ internalSetNativeContext k n :=
    domain_eq_of_mem_function (internalSetPrefixTermMap_mem_function σ hn) ▸ hj
  rcases prefix_context_index_cases hn k hj' with ⟨i, rfl⟩ | ⟨i, hi, rfl⟩
  · rw [internalSetPrefixTermMap_head_value σ hn]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (σ i).val))
  · rw [internalSetPrefixTermMap_tail_value σ hn hi]
    exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega
        (internalSetNativeContext_mem_omega (IsOrdinal.ω.transitive n hn i hi) l))

/-- The actual bound-only prefix map is HF independently of its free-name
set. Native n can be externally nonstandard. -/
theorem internalSetPrefixTermMap_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n : V} (hn : n ∈ (ω : V)) :
    internalSetPrefixTermMap X n σ ∈ cumulativeHierarchy (ω : V) := by
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  have hDomain : domain (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  exact (IsFunction.of_mem hf).mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    hDomain (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (prefix_map_hf_values σ hn)

theorem internalSetPrefixTermMap_range_mem_cumulativeHierarchy_omega {k l : ℕ}
    (σ : Fin k → Fin l) {X n : V} (hn : n ∈ (ω : V)) :
    range (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
  have hf := internalSetPrefixTermMap_mem_function (X := X) σ hn
  have hDomain : domain (internalSetPrefixTermMap X n σ) ∈ cumulativeHierarchy (ω : V) := by
    rw [domain_eq_of_mem_function hf]
    exact mem_cumulativeHierarchy_omega_of_mem_omega (internalSetNativeContext_mem_omega hn k)
  exact (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    (isFinite_of_mem_cumulativeHierarchy_omega hDomain) (prefix_map_hf_values σ hn)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSchemaFreeSupport -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Crossing any native number of binders leaves the identity free action unchanged. -/
theorem internalSetSubstFreeAt_identity {m b j : V} (hm : m ∈ (ω : V)) (hj : j ∈ (ω : V)) :
    internalSetSubstFreeAt (ω : V) m b internalSetFreeIdentityMap j =
      internalSetFreeIdentityMap := by
  apply naturalNumber_induction (P := fun k ↦
    internalSetSubstFreeAt (ω : V) m b internalSetFreeIdentityMap k = internalSetFreeIdentityMap)
    (Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
        (.const (ω : V)) (.const m) (.const b) (.const internalSetFreeIdentityMap) (.projection 0))
      (.const internalSetFreeIdentityMap)) ?_ ?_ j hj
  · exact internalSetSubstFreeAt_zero _ _ _ _
  · intro k hk ih
    rw [internalSetSubstFreeAt_succ _ _ _ _ hk, ih]
    have hc := internalSetSubstContextAt_mem_omega (Y := (ω : V)) (b := b)
      (f := internalSetFreeIdentityMap) hm hk
    have hf := internalSetFreeIdentityMap_mem_function_context hc
    apply nativeFunction_eq_of_values (internalSetShiftMap_mem_function hf)
      (internalSetFreeIdentityMap_mem_function_context (ω_succ_closed hc))
    intro i hi
    rw [internalSetShiftMap_value hf hi, internalSetFreeIdentityMap_value hi,
      internalSetTermShift_fvar]

private theorem term_reflect_support {n t b f D l : V}
    (ht : IsInternalSetTerm (ω : V) n t) (hf : f = internalSetFreeIdentityMap)
    (h : IsInternalSetTerm D l (internalSetTermSubst b f t)) : IsInternalSetTerm D n t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact isInternalSetTerm_bvar_iff.mpr ⟨ht.1, hi⟩
  · rw [internalSetTermSubst_fvar, hf, internalSetFreeIdentityMap_value hi] at h
    exact isInternalSetTerm_fvar_iff.mpr ⟨ht.1, (isInternalSetTerm_fvar_iff.mp h).2⟩

/-- A substitution that fixes free names cannot erase any of the source's
free support, regardless of what it substitutes for bound names. -/
theorem IsInternalSetFormula.reflect_freeSupport_boundSubst {n p m b D l : V}
    (hp : IsInternalSetFormula (ω : V) n p) (hm : m ∈ (ω : V))
    (h : IsInternalSetFormula D l (internalSetSubst (ω : V) m b internalSetFreeIdentityMap p)) :
    IsInternalSetFormula D n p := by
  have H := IsInternalSetFormula.induction (X := (ω : V))
    (fun n p ↦ ∀ j ∈ (ω : V), ∀ l,
      IsInternalSetFormula D l (internalSetSubstAt (ω : V) m b internalSetFreeIdentityMap j p) →
      IsInternalSetFormula D n p) (by zdef)
    (hRel := ?_) (hNRel := ?_) (hVerum := ?_) (hFalsum := ?_)
    (hAnd := ?_) (hOr := ?_) (hAll := ?_) (hExs := ?_) hp
  · exact H 0 zero_mem_ω l h
  · intro n r t u hn hr ht hu j hj l h
    rw [internalSetSubstAt_rel hj, isInternalSetFormula_rel_iff] at h
    exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr,
      term_reflect_support ht (internalSetSubstFreeAt_identity hm hj) h.2.2.1,
      term_reflect_support hu (internalSetSubstFreeAt_identity hm hj) h.2.2.2⟩
  · intro n r t u hn hr ht hu j hj l h
    rw [internalSetSubstAt_nrel hj, isInternalSetFormula_nrel_iff] at h
    exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr,
      term_reflect_support ht (internalSetSubstFreeAt_identity hm hj) h.2.2.1,
      term_reflect_support hu (internalSetSubstFreeAt_identity hm hj) h.2.2.2⟩
  · intro n hn _ _ _ _; exact isInternalSetFormula_verum_iff.mpr hn
  · intro n hn _ _ _ _; exact isInternalSetFormula_falsum_iff.mpr hn
  · intro n p q _ _ ihp ihq j hj l h
    rw [internalSetSubstAt_and hj, isInternalSetFormula_and_iff] at h
    exact isInternalSetFormula_and_iff.mpr ⟨ihp j hj l h.1, ihq j hj l h.2⟩
  · intro n p q _ _ ihp ihq j hj l h
    rw [internalSetSubstAt_or hj, isInternalSetFormula_or_iff] at h
    exact isInternalSetFormula_or_iff.mpr ⟨ihp j hj l h.1, ihq j hj l h.2⟩
  · intro n p hn _ ih j hj l h
    rw [internalSetSubstAt_all hj, isInternalSetFormula_all_iff] at h
    exact isInternalSetFormula_all_iff.mpr ⟨hn, ih (succ j) (ω_succ_closed hj) (succ l) h.2⟩
  · intro n p hn _ ih j hj l h
    rw [internalSetSubstAt_exs hj, isInternalSetFormula_exs_iff] at h
    exact isInternalSetFormula_exs_iff.mpr ⟨hn, ih (succ j) (ω_succ_closed hj) (succ l) h.2⟩

namespace InternalSetFormulaTemplate

/-- Does this pattern actually use the supplied predicate? -/
def usesParameter {n : ℕ} : {m : ℕ} → InternalSetFormulaTemplate n m → Bool
  | _, .rel .. => false
  | _, .hole .. => true
  | _, .neg a | _, .all a | _, .exs a => usesParameter a
  | _, .and a b | _, .or a b => usesParameter a || usesParameter b

/-- Any occurrence of a hole, including a negated occurrence or one under
binders, witnesses all the free support of its native parameter. -/
theorem parameter_freeSupport {n m : ℕ} (t : InternalSetFormulaTemplate n m) {p D : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) (occurs : t.usesParameter = true)
    (h : IsInternalSetFormula D (m : V) (t.nativeValue p)) : IsInternalSetFormula D (n : V) p := by
  induction t with
  | rel r i j => cases occurs
  | @hole m σ => exact hp.reflect_freeSupport_boundSubst (ofNat_mem_ω m) h
  | neg a ih =>
    have hneg := h.neg
    change IsInternalSetFormula _ _ (internalSetNeg (internalSetNeg (a.nativeValue p))) at hneg
    rw [internalSetNeg_neg (a.formula hp)] at hneg
    exact ih occurs hneg
  | and a b iha ihb =>
    obtain ha | hb := Bool.or_eq_true_iff.mp occurs
    · exact iha ha (isInternalSetFormula_and_iff.mp h).1
    · exact ihb hb (isInternalSetFormula_and_iff.mp h).2
  | or a b iha ihb =>
    obtain ha | hb := Bool.or_eq_true_iff.mp occurs
    · exact iha ha (isInternalSetFormula_or_iff.mp h).1
    · exact ihb hb (isInternalSetFormula_or_iff.mp h).2
  | all a ih =>
    exact ih occurs (by simpa only [num_succ_def] using (isInternalSetFormula_all_iff.mp h).2)
  | exs a ih =>
    exact ih occurs (by simpa only [num_succ_def] using (isInternalSetFormula_exs_iff.mp h).2)

end InternalSetFormulaTemplate

theorem IsInternalSetLeastFreeBound.separation_parameter {p k : V}
    (hk : IsInternalSetLeastFreeBound 0 (internalSetSeparationMatrix p) k)
    (hp : IsInternalSetFormula (ω : V) 1 p) : IsInternalSetFormula k 1 p :=
  separationTemplate.parameter_freeSupport hp (by decide) hk.2.1

theorem IsInternalSetLeastFreeBound.replacement_parameter {p k : V}
    (hk : IsInternalSetLeastFreeBound 0 (internalSetReplacementMatrix p) k)
    (hp : IsInternalSetFormula (ω : V) 2 p) : IsInternalSetFormula k 2 p :=
  replacementTemplate.parameter_freeSupport hp (by decide) hk.2.1

/-- The source support, not the full ambient ω, is enough for the identity
free-name action, even when the bound tuple is an arbitrary substitution. -/
theorem internalSetSubst_finiteFreeIdentity_eq {K n p m b : V}
    (hp : IsInternalSetFormula K n p) (hK : K ⊆ (ω : V))
    (hm : m ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) m ^ n) :
    internalSetSubst (ω : V) m b (internalSetFiniteFreeIdentityMap K) p =
    internalSetSubst (ω : V) m b internalSetFreeIdentityMap p := by
  apply internalSetSubst_eq_of_agree hp hm hm hb hb
    (internalSetFiniteFreeIdentityMap_mem_function hm hK)
    (internalSetFreeIdentityMap_mem_function_context hm) (subset_refl _) hK (fun _ _ ↦ rfl)
  intro i hi
  rw [internalSetFiniteFreeIdentityMap_value hi, internalSetFreeIdentityMap_value (hK _ hi)]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntaxProductionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Name a local support inside an extensible outer container.
Arguments are output, packed input, outer container. -/
def boundedSetSyntaxProductionLocal (φ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (φ.subst ![#1, #2, #0])

theorem boundedSetSyntaxProductionLocal_membershipBounded
    {φ : Semisentence ℒₛₑₜ 3} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedSetSyntaxProductionLocal φ) :=
  .bex #2 (hφ.subst _)

/-- Literal composition; the actual intermediate is in the common
container. No full depth table or semantic predicate selects syntax. -/
def boundedSetSyntaxProductionComp (φ ψ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (ψ.subst ![#0, #2, #3] ⋏ φ.subst ![#1, #0, #3])

theorem boundedSetSyntaxProductionComp_membershipBounded
    {φ ψ : Semisentence ℒₛₑₜ 3}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionComp φ ψ) :=
  .bex #2 (.and (hψ.subst _) (hφ.subst _))

/-- Pairing supports fixed finite-arity programs through packed inputs. -/
def boundedSetSyntaxProductionPair (φ ψ : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3
    (φ.subst ![#1, #3, #4] ⋏
      (ψ.subst ![#0, #3, #4] ⋏ boundedKPairGraph #2 #1 #0)))

theorem boundedSetSyntaxProductionPair_membershipBounded
    {φ ψ : Semisentence ℒₛₑₜ 3}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionPair φ ψ) :=
  .bex #2 (.bex #3 (.and (hφ.subst _)
    (.and (hψ.subst _) (boundedKPairGraph_membershipBounded _ _ _))))

/-- A fixed bounded input test selects the production branch; raw
soundness of each branch is retained without selecting semantic syntax. -/
def boundedSetSyntaxProductionIf (χ : Semisentence ℒₛₑₜ 1)
    (φ ψ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 3 :=
  (χ.subst ![#1] ⋏ φ) ⋎ (∼(χ.subst ![#1]) ⋏ ψ)

theorem boundedSetSyntaxProductionIf_membershipBounded
    {χ : Semisentence ℒₛₑₜ 1} {φ ψ : Semisentence ℒₛₑₜ 3}
    (hχ : IsMembershipBounded χ) (hφ : IsMembershipBounded φ)
    (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionIf χ φ ψ) :=
  .or (.and (hχ.subst _) hφ) (.and (hχ.subst _).neg hψ)


def boundedSetSyntaxProductionIdentity : Semisentence ℒₛₑₜ 3 :=
  Semiformula.rel Language.Set.Rel.eq ![#0, #1]

def boundedSetSyntaxProductionFst : Semisentence ℒₛₑₜ 3 :=
  boundedPi1Graph #0 #1

def boundedSetSyntaxProductionSnd : Semisentence ℒₛₑₜ 3 :=
  boundedPi2Graph #0 #1

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
@[simp] theorem eval_boundedSetSyntaxProductionLocal_iff
    (φ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionLocal φ) ↔
      ∃ U ∈ e 2, V ⊧/![e 0, e 1, U] φ := by
  simp [boundedSetSyntaxProductionLocal]

omit [Nonempty V] in
@[simp] theorem eval_boundedSetSyntaxProductionComp_iff
    (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionComp φ ψ) ↔
      ∃ z ∈ e 2, (V ⊧/![z, e 1, e 2] ψ) ∧ (V ⊧/![e 0, z, e 2] φ) := by
  simp [boundedSetSyntaxProductionComp]

@[simp] theorem eval_boundedSetSyntaxProductionPair_iff
    (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionPair φ ψ) ↔
      ∃ a ∈ e 2, ∃ b ∈ e 2,
        (V ⊧/![a, e 1, e 2] φ) ∧ (V ⊧/![b, e 1, e 2] ψ) ∧ e 0 = ⟨a, b⟩ₖ := by
  simp [boundedSetSyntaxProductionPair, eval_boundedKPairGraph_iff]

omit [Nonempty V] in
@[simp] theorem eval_boundedSetSyntaxProductionIf_iff
    (χ : Semisentence ℒₛₑₜ 1) (φ ψ : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (boundedSetSyntaxProductionIf χ φ ψ) ↔
      ((V ⊧/![e 1] χ) ∧ (V ⊧/e φ)) ∨
        (¬ (V ⊧/![e 1] χ) ∧ (V ⊧/e ψ)) := by
  simp [boundedSetSyntaxProductionIf]


/-- The matrix is explicit data. Soundness and support monotonicity
hold for all accepted raw inputs; only HF completeness has a guard.
No zdef of the guard or semantic function is assumed. -/
structure IsInternalSetSyntaxProduction (P : V → Prop) (F : V → V)
    (φ : Semisentence ℒₛₑₜ 3) : Prop where
  bounded : IsMembershipBounded φ
  sound : ∀ {y x C : V}, (V ⊧/![y, x, C] φ) → y = F x
  mono : ∀ {y x C D : V}, C ⊆ D →
    (V ⊧/![y, x, C] φ) → (V ⊧/![y, x, D] φ)
  complete : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
    F x ∈ cumulativeHierarchy (ω : V) ∧
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![F x, x, C] φ

namespace IsInternalSetSyntaxProduction
variable {P Q D : V → Prop} {F G : V → V}
variable {φ ψ : Semisentence ℒₛₑₜ 3}

theorem value_mem (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    F x ∈ cumulativeHierarchy (ω : V) := (hF.complete hP hx).1

theorem exists_hf (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![F x, x, C] φ := (hF.complete hP hx).2

theorem eq_iff_hf_certificate (hF : IsInternalSetSyntaxProduction P F φ)
    {x : V} (hP : P x) (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = F x ↔ ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, x, C] φ := by
  constructor
  · rintro rfl
    exact hF.exists_hf hP hx
  · rintro ⟨C, _hC, h⟩
    exact hF.sound h

theorem restrict (hF : IsInternalSetSyntaxProduction P F φ)
    (hDP : ∀ x, D x → P x) : IsInternalSetSyntaxProduction D F φ :=
  ⟨hF.bounded, hF.sound, hF.mono, fun hD hx ↦ hF.complete (hDP _ hD) hx⟩


/-- Local support conditions are kept on the inner witness; enlargement
applies only to the outer container, so transitivity is not presumed
upward-monotone. -/
theorem of_local (hφ : IsMembershipBounded φ)
    (hSound : ∀ {y x U : V}, (V ⊧/![y, x, U] φ) → y = F x)
    (hComplete : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
      F x ∈ cumulativeHierarchy (ω : V) ∧
        ∃ U ∈ cumulativeHierarchy (ω : V), V ⊧/![F x, x, U] φ) :
    IsInternalSetSyntaxProduction P F (boundedSetSyntaxProductionLocal φ) := by
  refine ⟨boundedSetSyntaxProductionLocal_membershipBounded hφ, ?_, ?_, ?_⟩
  · intro y x C h
    obtain ⟨U, _hU, h⟩ := (eval_boundedSetSyntaxProductionLocal_iff _ _).mp h
    exact hSound h
  · intro y x C W hCW h
    obtain ⟨U, hU, h⟩ := (eval_boundedSetSyntaxProductionLocal_iff _ _).mp h
    exact (eval_boundedSetSyntaxProductionLocal_iff _ _).mpr ⟨U, hCW _ hU, h⟩
  · intro x hP hx
    obtain ⟨hy, U, hU, h⟩ := hComplete hP hx
    exact ⟨hy, doubleton U U, isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hU hU,
      (eval_boundedSetSyntaxProductionLocal_iff _ _).mpr ⟨U, by simp, h⟩⟩

/-- Explicit composition combines two actual HF support witnesses by
finite unions. It chooses no syntax and no native witness family. -/
theorem comp (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ)
    (hDQ : ∀ x, D x → Q x) (hDP : ∀ x, D x → P (G x)) :
    IsInternalSetSyntaxProduction D (fun x ↦ F (G x))
      (boundedSetSyntaxProductionComp φ ψ) := by
  refine ⟨boundedSetSyntaxProductionComp_membershipBounded hF.bounded hG.bounded, ?_, ?_, ?_⟩
  · intro y x C h
    obtain ⟨z, _hz, hGz, hFy⟩ := (eval_boundedSetSyntaxProductionComp_iff _ _ _).mp h
    exact (hF.sound hFy).trans (congrArg F (hG.sound hGz))
  · intro y x C W hCW h
    obtain ⟨z, hz, hGz, hFy⟩ := (eval_boundedSetSyntaxProductionComp_iff _ _ _).mp h
    exact (eval_boundedSetSyntaxProductionComp_iff _ _ _).mpr
      ⟨z, hCW _ hz, hG.mono hCW hGz, hF.mono hCW hFy⟩
  · intro x hD hx
    obtain ⟨hz, CG, hCG, hGx⟩ := hG.complete (hDQ x hD) hx
    obtain ⟨hy, CF, hCF, hFx⟩ := hF.complete (hDP x hD) hz
    let C := (CG ∪ CF) ∪ doubleton (G x) (G x)
    have hGC : CG ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl ha)))
    have hFC : CF ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr ha)))
    refine ⟨hy, C, isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCG hCF)
      (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hz hz), ?_⟩
    exact (eval_boundedSetSyntaxProductionComp_iff _ _ _).mpr
      ⟨G x, mem_union_iff.mpr (.inr (by simp)), hG.mono hGC hGx, hF.mono hFC hFx⟩

theorem pair (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ)
    (hDP : ∀ x, D x → P x) (hDQ : ∀ x, D x → Q x) :
    IsInternalSetSyntaxProduction D (fun x ↦ ⟨F x, G x⟩ₖ)
      (boundedSetSyntaxProductionPair φ ψ) := by
  refine ⟨boundedSetSyntaxProductionPair_membershipBounded hF.bounded hG.bounded, ?_, ?_, ?_⟩
  · intro y x C h
    obtain ⟨a, _ha, b, _hb, hFa, hGb, hy⟩ := (eval_boundedSetSyntaxProductionPair_iff _ _ _).mp h
    exact hy.trans (congrArg₂ kpair (hF.sound hFa) (hG.sound hGb))
  · intro y x C W hCW h
    obtain ⟨a, ha, b, hb, hFa, hGb, hy⟩ := (eval_boundedSetSyntaxProductionPair_iff _ _ _).mp h
    exact (eval_boundedSetSyntaxProductionPair_iff _ _ _).mpr
      ⟨a, hCW _ ha, b, hCW _ hb, hF.mono hCW hFa, hG.mono hCW hGb, hy⟩
  · intro x hD hx
    obtain ⟨ha, CF, hCF, hFx⟩ := hF.complete (hDP x hD) hx
    obtain ⟨hb, CG, hCG, hGx⟩ := hG.complete (hDQ x hD) hx
    let C := (CF ∪ CG) ∪ doubleton (F x) (G x)
    have hFC : CF ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl ha)))
    have hGC : CG ⊆ C := fun a ha ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr ha)))
    refine ⟨isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ha hb, C,
      isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCF hCG)
        (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy ha hb), ?_⟩
    exact (eval_boundedSetSyntaxProductionPair_iff _ _ _).mpr
      ⟨F x, mem_union_iff.mpr (.inr (by simp)), G x, mem_union_iff.mpr (.inr (by simp)),
        hF.mono hFC hFx, hG.mono hGC hGx, rfl⟩

theorem of_exact (hφ : IsMembershipBounded φ)
    (hEval : ∀ e : Fin 3 → V, (V ⊧/e φ) ↔ e 0 = F (e 1))
    (hHF : ∀ {x : V}, P x → x ∈ cumulativeHierarchy (ω : V) →
      F x ∈ cumulativeHierarchy (ω : V)) :
    IsInternalSetSyntaxProduction P F φ := by
  refine ⟨hφ, ?_, ?_, ?_⟩
  · intro y x C h
    exact (hEval _).mp h
  · intro y x C W _hCW h
    exact (hEval ![y, x, W]).mpr ((hEval ![y, x, C]).mp h)
  · intro x hP hx
    exact ⟨hHF hP hx, ∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, (hEval _).mpr rfl⟩

theorem identity :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) id boundedSetSyntaxProductionIdentity :=
  of_exact (.rel _ _) (fun _ ↦ by
    simp [boundedSetSyntaxProductionIdentity, rel_eq_iff])
    (fun _ hx ↦ hx)

theorem fst :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) kpair.π₁ boundedSetSyntaxProductionFst :=
  of_exact (boundedPi1Graph_membershipBounded _ _)
    (fun _ ↦ by simp [boundedSetSyntaxProductionFst, eval_boundedPi1Graph_iff])
    (fun _ hx ↦ IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hx)

theorem snd :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) kpair.π₂ boundedSetSyntaxProductionSnd :=
  of_exact (boundedPi2Graph_membershipBounded _ _)
    (fun _ ↦ by simp [boundedSetSyntaxProductionSnd, eval_boundedPi2Graph_iff])
    (fun _ hx ↦ IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hx)


theorem numeral (k : ℕ) :
    IsInternalSetSyntaxProduction (fun _ : V ↦ True) (fun _ ↦ (k : V))
      (boundedNumeralGraph k #0) :=
  of_exact (boundedNumeralGraph_membershipBounded _ _)
    (fun e ↦ by
      simp [eval_boundedNumeralGraph_iff])
    (fun _ _ ↦ mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k))

theorem ite {R : V → Prop} {χ : Semisentence ℒₛₑₜ 1}
    (hF : IsInternalSetSyntaxProduction P F φ)
    (hG : IsInternalSetSyntaxProduction Q G ψ) (hχ : IsMembershipBounded χ)
    (hTest : ∀ x : V, (V ⊧/![x] χ) ↔ R x)
    (hDP : ∀ x, D x → R x → P x) (hDQ : ∀ x, D x → ¬ R x → Q x) :
    IsInternalSetSyntaxProduction D
      (fun x ↦ @ite V (R x) (Classical.propDecidable _) (F x) (G x))
      (boundedSetSyntaxProductionIf χ φ ψ) := by
  refine ⟨boundedSetSyntaxProductionIf_membershipBounded hχ hF.bounded hG.bounded, ?_, ?_, ?_⟩
  · intro y x C h
    rcases (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mp h with ⟨hr, h⟩ | ⟨hr, h⟩
    · have hR := (hTest x).mp hr
      simpa only [ite_eq_left hR] using hF.sound h
    · have hR : ¬ R x := fun hR ↦ hr ((hTest x).mpr hR)
      simpa only [ite_eq_right hR] using hG.sound h
  · intro y x C W hCW h
    rcases (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mp h with ⟨hr, h⟩ | ⟨hr, h⟩
    · exact (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr (.inl ⟨hr, hF.mono hCW h⟩)
    · exact (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr (.inr ⟨hr, hG.mono hCW h⟩)
  · intro x hD hx
    by_cases hR : R x
    · obtain ⟨hy, C, hC, h⟩ := hF.complete (hDP x hD hR) hx
      refine ⟨by simpa only [ite_eq_left hR] using hy, C, hC, ?_⟩
      apply (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr
      exact .inl ⟨(hTest x).mpr hR, by simpa only [ite_eq_left hR] using h⟩
    · obtain ⟨hy, C, hC, h⟩ := hG.complete (hDQ x hD hR) hx
      refine ⟨by simpa only [ite_eq_right hR] using hy, C, hC, ?_⟩
      apply (eval_boundedSetSyntaxProductionIf_iff _ _ _ _).mpr
      exact .inr ⟨fun hr ↦ hR ((hTest x).mp hr), by simpa only [ite_eq_right hR] using h⟩


end IsInternalSetSyntaxProduction
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetArgumentSelectionMaps -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

private theorem selection_conj_bounded {r : ℕ} (φ : Fin r → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.conj φ) := by
  induction r with
  | zero => exact .verum
  | succ r ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem selection_disj_bounded {r : ℕ} (φ : Fin r → Semiformula ℒₛₑₜ ξ n)
    (hφ : ∀ i, IsMembershipBounded (φ i)) : IsMembershipBounded (Matrix.disj φ) := by
  induction r with
  | zero => exact .falsum
  | succ r ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed finite argument selection from total native lookup. The input
domain stays arbitrary native data; only the supplied output indices
are external finite syntax. No carrier filter changes malformed input. -/
noncomputable def internalSetArgumentSelectionMap {r : ℕ} (σ : Fin r → ℕ) (t : V) : V :=
  internalSetFiniteTupleMap (fun i ↦ t ‘ ((σ i : ℕ) : V))

theorem internalSetArgumentSelectionMap_mem_function {r : ℕ} (σ : Fin r → ℕ)
    {A k t : V} (ht : t ∈ A ^ k) (hσ : ∀ i, ((σ i : ℕ) : V) ∈ k) :
    internalSetArgumentSelectionMap σ t ∈ A ^ (r : V) :=
  (internalSetFiniteTupleMap_mem_function_iff A _).mpr
    (fun i ↦ range_subset_of_mem_function ht _ (value_mem_range ht (hσ i)))

theorem internalSetArgumentSelectionMap_value {r : ℕ} (σ : Fin r → ℕ)
    (t : V) (i : Fin r) :
    (internalSetArgumentSelectionMap σ t) ‘ ((i.val : ℕ) : V) = t ‘ ((σ i : ℕ) : V) := by
  let values := fun j : Fin r ↦ t ‘ ((σ j : ℕ) : V)
  let A := quoteInternalFiniteSet values Finset.univ
  have hA : ∀ j, values j ∈ A :=
    fun j ↦ mem_quoteInternalFiniteSet.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [internalSetArgumentSelectionMap,
    internalSetFiniteTupleMap_eq_quoteInternalAssignment A _ hA]
  exact quoteInternalAssignment_value values hA i

theorem internalSetSubstitutionValues_argumentSelectionMap {r : ℕ} (σ : Fin r → ℕ)
    {M X n k ε v t : V} (ht : t ∈ internalSetTerms X n ^ k)
    (hσ : ∀ i, ((σ i : ℕ) : V) ∈ k) (hε : ε ∈ M ^ X)
    (hv : IsInternalAssignment M n v) :
    internalSetSubstitutionValues M ε v (internalSetArgumentSelectionMap σ t) =
      internalSetArgumentSelectionMap σ (internalSetSubstitutionValues M ε v t) := by
  have hMap := internalSetArgumentSelectionMap_mem_function σ ht hσ
  have hValues := internalSetSubstitutionValues_mem_function ht hε hv
  have hOut := internalSetArgumentSelectionMap_mem_function σ hValues hσ
  apply nativeFunction_eq_of_values (internalSetSubstitutionValues_mem_function hMap hε hv) hOut
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin r i).mp hi
  rw [internalSetSubstitutionValues_value hMap hε hv hi,
    internalSetArgumentSelectionMap_value, internalSetArgumentSelectionMap_value,
    internalSetSubstitutionValues_value ht hε hv (hσ j)]

/-- Intrinsic pair-component bounds expose the row's actual value.
Only the fixed source index j is bounded by the outer support. -/
def boundedInternalSetArgumentSelectionRow (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents row
    (boundedNumeralGraph i #0 ⋏ membershipBex (boundedLiftTerm 2 C)
      (boundedNumeralGraph j #0 ⋏ boundedValueGraph #2 (boundedLiftTerm 3 t) #0))

theorem boundedInternalSetArgumentSelectionRow_membershipBounded (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetArgumentSelectionRow i j row t C) :=
  boundedPairComponents_membershipBounded _ (.and (boundedNumeralGraph_membershipBounded _ _)
    (.bex _ (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedValueGraph_membershipBounded _ _ _))))

theorem eval_boundedInternalSetArgumentSelectionRow_iff (i j : ℕ)
    (row t C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInternalSetArgumentSelectionRow i j row t C) ↔
      row.val e ε = ⟨(i : V), (t.val e ε) ‘ (j : V)⟩ₖ ∧ (j : V) ∈ C.val e ε := by
  have hC (x y : V) : (boundedLiftTerm 2 C).val (x :> y :> e) ε = C.val e ε :=
    eval_boundedLiftTerm 2 ![x, y] e ε C
  have ht (a x y : V) : (boundedLiftTerm 3 t).val (a :> x :> y :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 3 ![a, x, y] e ε t
  simp only [boundedInternalSetArgumentSelectionRow, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedNumeralGraph_iff, eval_membershipBex, eval_boundedValueGraph_iff,
    hC, ht, Semiterm.val_bvar, Matrix.cons_val]
  constructor
  · rintro ⟨x, y, hPair, rfl, a, ha, rfl, rfl⟩
    exact ⟨hPair, ha⟩
  · rintro ⟨hPair, hj⟩
    exact ⟨(i : V), (t.val e ε) ‘ (j : V), hPair, rfl, (j : V), hj, rfl, rfl⟩

/-- Exact fixed-finite selection graph. Both directions of membership
are checked. Arguments are output, input-map, outer-support; no entire
term carrier and no selected lookup values are required in the support. -/
def boundedInternalSetArgumentSelectionMapWitness {r : ℕ} (σ : Fin r → ℕ) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (Matrix.disj fun i : Fin r ↦
    boundedInternalSetArgumentSelectionRow i.val (σ i) #0 #2 #3) ⋏
  Matrix.conj fun i : Fin r ↦ membershipBex #0
    (boundedInternalSetArgumentSelectionRow i.val (σ i) #0 #2 #3)

theorem boundedInternalSetArgumentSelectionMapWitness_membershipBounded {r : ℕ}
    (σ : Fin r → ℕ) : IsMembershipBounded (boundedInternalSetArgumentSelectionMapWitness σ) :=
  .and (.ball #0 (selection_disj_bounded _ (fun _ ↦
    boundedInternalSetArgumentSelectionRow_membershipBounded _ _ _ _ _)))
    (selection_conj_bounded _ (fun _ ↦ .bex #0
      (boundedInternalSetArgumentSelectionRow_membershipBounded _ _ _ _ _)))

theorem eval_boundedInternalSetArgumentSelectionMapWitness_iff {r : ℕ}
    (σ : Fin r → ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetArgumentSelectionMapWitness σ) ↔
      e 0 = internalSetArgumentSelectionMap σ (e 1) ∧ ∀ i, ((σ i : ℕ) : V) ∈ e 2 := by
  have hRaw : V ⊧/e (boundedInternalSetArgumentSelectionMapWitness σ) ↔
      (∀ z ∈ e 0, ∃ i : Fin r,
        z = ⟨(i.val : V), (e 1) ‘ (σ i : V)⟩ₖ ∧ (σ i : V) ∈ e 2) ∧
      ∀ i : Fin r, ∃ z ∈ e 0,
        z = ⟨(i.val : V), (e 1) ‘ (σ i : V)⟩ₖ ∧ (σ i : V) ∈ e 2 := by
    simp [boundedInternalSetArgumentSelectionMapWitness,
      eval_boundedInternalSetArgumentSelectionRow_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hRows, hAll⟩
    constructor
    · apply mem_ext_iff.mpr
      intro z
      change z ∈ e 0 ↔ z ∈ internalSetFiniteTupleMap (fun i : Fin r ↦ (e 1) ‘ (σ i : V))
      rw [mem_internalSetFiniteTupleMap]
      constructor
      · intro hz
        obtain ⟨i, hPair, _⟩ := hRows z hz
        exact ⟨i, hPair⟩
      · rintro ⟨i, rfl⟩
        obtain ⟨z, hz, hPair, _⟩ := hAll i
        exact hPair ▸ hz
    · intro i
      obtain ⟨z, _, _, hi⟩ := hAll i
      exact hi
  · rintro ⟨hEq, hBounds⟩
    rw [hEq]
    constructor
    · intro z hz
      obtain ⟨i, rfl⟩ := mem_internalSetFiniteTupleMap.mp hz
      exact ⟨i, rfl, hBounds i⟩
    · intro i
      exact ⟨_, mem_internalSetFiniteTupleMap.mpr ⟨i, rfl⟩, rfl, hBounds i⟩

theorem boundedInternalSetArgumentSelectionMapWitness_sound {r : ℕ} (σ : Fin r → ℕ)
    {b t C : V} (h : V ⊧/![b, t, C] (boundedInternalSetArgumentSelectionMapWitness σ)) :
    b = internalSetArgumentSelectionMap σ t :=
  ((eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mp h).1

theorem boundedInternalSetArgumentSelectionMapWitness_mono_support {r : ℕ} (σ : Fin r → ℕ)
    {b t C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![b, t, C] (boundedInternalSetArgumentSelectionMapWitness σ)) :
    V ⊧/![b, t, D] (boundedInternalSetArgumentSelectionMapWitness σ) := by
  obtain ⟨hEq, hBounds⟩ := (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mp h
  exact (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨hEq, fun i ↦ hCD _ (hBounds i)⟩

/-- Constant finite support suffices for every raw input. SupportHF alone
does not bound outputHF; separate selected-entry bounds or raw inputHF can supply it. -/
theorem exists_boundedInternalSetArgumentSelectionMapWitness {r : ℕ}
    (σ : Fin r → ℕ) (t : V) :
    ∃ C, V ⊧/![internalSetArgumentSelectionMap σ t, t, C]
      (boundedInternalSetArgumentSelectionMapWitness σ) := by
  let C := quoteInternalFiniteSet (fun i : Fin r ↦ (σ i : V)) Finset.univ
  exact ⟨C, (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨rfl, fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩

/-- The exact supplied matrix, existentially closed over its support,
defines the raw function without selecting any semantic syntax. -/
def internalSetArgumentSelectionMap.dfn {r : ℕ} (σ : Fin r → ℕ) :
    Semisentence ℒₛₑₜ 2 :=
  Semiformula.exs ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1, #2, #0])

theorem eval_internalSetArgumentSelectionMap_dfn_iff {r : ℕ} (σ : Fin r → ℕ)
    (e : Fin 2 → V) :
    V ⊧/e (internalSetArgumentSelectionMap.dfn σ) ↔
      e 0 = internalSetArgumentSelectionMap σ (e 1) := by
  have hEnv (C : V) :
      Semiterm.val (C :> e) Empty.elim ∘ (![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) =
        ![e 0, e 1, C] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun l ↦ Fin.cases rfl
      (fun z ↦ Fin.elim0 z) l) j) i
  have hSub (C : V) :
      V ⊧/(C :> e) ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1, #2, #0]) ↔
        V ⊧/![e 0, e 1, C] (boundedInternalSetArgumentSelectionMapWitness σ) := by
    rw [Semiformula.eval_substs, hEnv]
  change (∃ C : V,
    V ⊧/(C :> e) ((boundedInternalSetArgumentSelectionMapWitness σ).subst ![#1, #2, #0])) ↔ _
  simp only [hSub]
  constructor
  · rintro ⟨C, h⟩
    exact boundedInternalSetArgumentSelectionMapWitness_sound σ h
  · intro hEq
    obtain ⟨C, h⟩ := exists_boundedInternalSetArgumentSelectionMapWitness σ (e 1)
    exact ⟨C, by simpa only [hEq] using h⟩

instance internalSetArgumentSelectionMap.defined {r : ℕ} (σ : Fin r → ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetArgumentSelectionMap σ) via
      (internalSetArgumentSelectionMap.dfn σ) :=
  ⟨fun e ↦ eval_internalSetArgumentSelectionMap_dfn_iff σ e⟩

instance internalSetArgumentSelectionMap.definable {r : ℕ} (σ : Fin r → ℕ) :
    ℒₛₑₜ-function₁[V] (internalSetArgumentSelectionMap σ) :=
  (internalSetArgumentSelectionMap.defined σ).to_definable


theorem internalSetArgumentSelectionMap_mem_cumulativeHierarchy_omega {r : ℕ}
    (σ : Fin r → ℕ) {t : V} (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetArgumentSelectionMap σ t ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteTupleMap_mem_cumulativeHierarchy_omega
    (fun i ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy ht (σ i : V))

theorem exists_hf_boundedInternalSetArgumentSelectionMapWitness {r : ℕ}
    (σ : Fin r → ℕ) (t : V) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetArgumentSelectionMap σ t, t, C]
        (boundedInternalSetArgumentSelectionMapWitness σ) := by
  let values := fun i : Fin r ↦ (σ i : V)
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := mem_quoteInternalFiniteSet.mp hz
      exact mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (σ i)))
  exact ⟨C, hC, (eval_boundedInternalSetArgumentSelectionMapWitness_iff σ _).mpr
    ⟨rfl, fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundedCaseCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- An arbitrary-arity literal case matrix. The test and both branches use
the same environment, so tests need not pack or store their inputs in an HF
container. In particular an erased distinguished name need not be HF. -/
def boundedSetSyntaxProductionCase {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) : Semisentence ℒₛₑₜ m :=
  (χ ⋏ φ) ⋎ (∼χ ⋏ ψ)

theorem boundedSetSyntaxProductionCase_membershipBounded {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m}
    (hχ : IsMembershipBounded χ) (hφ : IsMembershipBounded φ)
    (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedSetSyntaxProductionCase χ φ ψ) :=
  .or (.and hχ hφ) (.and hχ.neg hψ)

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedSetSyntaxProductionCase_iff {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) (e : Fin m → V) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔
      ((V ⊧/e χ) ∧ (V ⊧/e φ)) ∨ (¬ (V ⊧/e χ) ∧ (V ⊧/e ψ)) := by
  simp [boundedSetSyntaxProductionCase]

/-- Truth of the literal case is truth of the corresponding proposition-level
conditional, with no extra values or local witnesses. -/
theorem eval_boundedSetSyntaxProductionCase_if {m : ℕ}
    (χ φ ψ : Semisentence ℒₛₑₜ m) (e : Fin m → V) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔
      @ite Prop (V ⊧/e χ) (Classical.propDecidable _)
        (V ⊧/e φ) (V ⊧/e ψ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  by_cases hχ : V ⊧/e χ <;> simp [hχ]

theorem eval_boundedSetSyntaxProductionCase_of_pos {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V} (hχ : V ⊧/e χ) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔ (V ⊧/e φ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  simp only [hχ, true_and, not_true_eq_false, false_and, or_false]

theorem eval_boundedSetSyntaxProductionCase_of_neg {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V} (hχ : ¬ V ⊧/e χ) :
    (V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) ↔ (V ⊧/e ψ) := by
  rw [eval_boundedSetSyntaxProductionCase_iff]
  simp only [hχ, false_and, not_false_eq_true, true_and, false_or]

/-- Raw branch soundness composes without any assumption on the test's
inputs, the output, or a support. The condition is literal matrix truth. -/
theorem boundedSetSyntaxProductionCase_sound {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e : Fin m → V}
    {R : Prop} {y a b : V}
    (hχ : (V ⊧/e χ) ↔ R)
    (hφ : (V ⊧/e φ) → y = a) (hψ : (V ⊧/e ψ) → y = b)
    (h : V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) :
    y = @ite V R (Classical.propDecidable _) a b := by
  rcases (eval_boundedSetSyntaxProductionCase_iff χ φ ψ e).mp h with
    ⟨hTest, hBranch⟩ | ⟨hTest, hBranch⟩
  · simpa only [ite_eq_left (hχ.mp hTest)] using hφ hBranch
  · have hR : ¬ R := fun hR ↦ hTest (hχ.mpr hR)
    simpa only [ite_eq_right hR] using hψ hBranch

/-- Transfer through a case requires preservation of the test, not merely
monotonicity of the branches. Thus a local transitivity condition cannot be
silently enlarged together with an outer support. -/
theorem boundedSetSyntaxProductionCase_mono {m : ℕ}
    {χ φ ψ : Semisentence ℒₛₑₜ m} {e d : Fin m → V}
    (hχ : (V ⊧/e χ) ↔ (V ⊧/d χ))
    (hφ : (V ⊧/e φ) → (V ⊧/d φ))
    (hψ : (V ⊧/e ψ) → (V ⊧/d ψ))
    (h : V ⊧/e (boundedSetSyntaxProductionCase χ φ ψ)) :
    V ⊧/d (boundedSetSyntaxProductionCase χ φ ψ) := by
  apply (eval_boundedSetSyntaxProductionCase_iff χ φ ψ d).mpr
  rcases (eval_boundedSetSyntaxProductionCase_iff χ φ ψ e).mp h with
    ⟨hTest, hBranch⟩ | ⟨hTest, hBranch⟩
  · exact .inl ⟨hχ.mp hTest, hφ hBranch⟩
  · exact .inr ⟨fun hd ↦ hTest (hχ.mpr hd), hψ hBranch⟩

end
end FFL.FirstOrder.SetTheory
