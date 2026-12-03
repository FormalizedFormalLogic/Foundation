module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax

/-!
# Bounded Substitution State Certificates

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetSubstReadBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Flat literal verifier for the actual two-level substitution reads.
Arguments: q, l, p, k, tag, payload, left, right, nextDepth. No grammar is assumed. -/
def boundedInternalSetSubstReadCore : Semisentence ℒₛₑₜ 9 :=
  boundedPi1Graph #4 #2 ⋏
    boundedPi2Graph #5 #2 ⋏
    boundedPi1Graph #6 #5 ⋏
    boundedPi2Graph #7 #5 ⋏
    boundedInsertGraph #8 #3 #3 ⋏
    (((boundedNumeralGraph 4 #4 ⋎ boundedNumeralGraph 5 #4) ⋏
        ((Semiformula.rel Language.Set.Rel.eq ![#0, #6] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, #7]) ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1, #3])) ⋎
      ((boundedNumeralGraph 6 #4 ⋎ boundedNumeralGraph 7 #4) ⋏
        (Semiformula.rel Language.Set.Rel.eq ![#0, #5] ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1, #8])))

theorem boundedInternalSetSubstReadCore_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadCore :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedInsertGraph_membershipBounded _ _ _)
            (.or (.and (.or (boundedNumeralGraph_membershipBounded _ _)
              (boundedNumeralGraph_membershipBounded _ _))
              (.and (.or (.rel _ _) (.rel _ _)) (.rel _ _)))
              (.and (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _))
                (.and (.rel _ _) (.rel _ _))))))))

/-- All five local intermediates are bounded by the supplied set U.
Arguments q, l, p, k, U. The formula/depth pair is never used as a rank. -/
def boundedInternalSetSubstReadWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8
      (boundedInternalSetSubstReadCore.subst ![#5, #6, #7, #8, #4, #3, #2, #1, #0])))))

theorem boundedInternalSetSubstReadWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (boundedInternalSetSubstReadCore_membershipBounded.subst _)))))

/-- Exact existential graph of the unchanged read relation. Only the
matrix, not this leading unrestricted existential, is declared bounded. -/
def internalSetSubstReadCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ boundedInternalSetSubstReadWitness.subst ![#1, #2, #3, #4, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetSubstReadCore_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetSubstReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = succ (e 3) ∧ internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e boundedInternalSetSubstReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧ e 8 = succ (e 3) ∧
          (((e 4 = (4 : V) ∨ e 4 = (5 : V)) ∧
            (e 0 = e 6 ∨ e 0 = e 7) ∧ e 1 = e 3) ∨
            ((e 4 = (6 : V) ∨ e 4 = (7 : V)) ∧ e 0 = e 5 ∧ e 1 = e 8)) := by
    simp [boundedInternalSetSubstReadCore, eval_boundedPi1Graph_iff,
      eval_boundedPi2Graph_iff, eval_boundedInsertGraph_iff, eval_boundedNumeralGraph_iff,
      SetTheory.succ, rel_eq_iff]
  rw [hEval]
  constructor <;> rintro ⟨ht, ha, hb, hc, hn, hRead⟩ <;>
    refine ⟨ht, ha, hb, hc, hn, ?_⟩ <;>
    simpa only [internalSetSubstRead, ht, ha, hb, hc, hn] using hRead

@[simp] theorem eval_boundedInternalSetSubstReadWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstReadWitness ↔
      kpair.π₁ (e 2) ∈ e 4 ∧ kpair.π₂ (e 2) ∈ e 4 ∧
        kpair.π₁ (kpair.π₂ (e 2)) ∈ e 4 ∧
          kpair.π₂ (kpair.π₂ (e 2)) ∈ e 4 ∧
            succ (e 3) ∈ e 4 ∧ internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetSubstReadWitness]

theorem boundedInternalSetSubstReadWitness_sound {q l p k U : V}
    (h : V ⊧/![q, l, p, k, U] boundedInternalSetSubstReadWitness) :
    internalSetSubstRead q l p k :=
  ((eval_boundedInternalSetSubstReadWitness_iff _).mp h).2.2.2.2.2

/-- Enlarging the common container never changes the actual read. -/
theorem boundedInternalSetSubstReadWitness_mono_support {q l p k U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![q, l, p, k, U] boundedInternalSetSubstReadWitness) :
    V ⊧/![q, l, p, k, W] boundedInternalSetSubstReadWitness := by
  obtain ⟨ht, ha, hb, hc, hn, hRead⟩ := (eval_boundedInternalSetSubstReadWitness_iff _).mp h
  exact (eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hUW _ ht, hUW _ ha, hUW _ hb, hUW _ hc, hUW _ hn, hRead⟩

theorem exists_boundedInternalSetSubstReadWitness {q l p k : V}
    (hRead : internalSetSubstRead q l p k) :
    ∃ U, V ⊧/![q, l, p, k, U] boundedInternalSetSubstReadWitness := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p), succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨U, (eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hRead⟩⟩

@[simp] theorem eval_internalSetSubstReadCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstReadCertificateGraph ↔
      internalSetSubstRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstReadCertificateGraph ↔
      ∃ U, V ⊧/![e 0, e 1, e 2, e 3, U] boundedInternalSetSubstReadWitness := by
    simp [internalSetSubstReadCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_, h⟩ ↦ boundedInternalSetSubstReadWitness_sound h,
    exists_boundedInternalSetSubstReadWitness⟩

instance internalSetSubstReadCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] internalSetSubstRead via internalSetSubstReadCertificateGraph :=
  ⟨eval_internalSetSubstReadCertificateGraph_iff⟩

theorem eval_internalSetSubstReadCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetSubstReadCertificateGraph ↔ V ⊧/e internalSetSubstRead.dfn := by
  simp

/-- HF intermediates need HF of only the raw formula and depth, not of
the read target or any substitution seed. No choice axiom is needed. -/
theorem exists_hf_boundedInternalSetSubstReadWitness {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetSubstRead q l p k) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, l, p, k, U] boundedInternalSetSubstReadWitness := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p), succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht, ha, hb, hc, hn, fun i ↦ Fin.elim0 i⟩
  have hU : U ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 5) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨U, hU, (eval_boundedInternalSetSubstReadWitness_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hRead⟩⟩

theorem internalSetSubstRead_iff_hf_bounded_certificate {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstRead q l p k ↔
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q, l, p, k, U] boundedInternalSetSubstReadWitness :=
  ⟨exists_hf_boundedInternalSetSubstReadWitness hp hk,
    fun ⟨_, _, h⟩ ↦ boundedInternalSetSubstReadWitness_sound h⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAllClosureBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A literal one-quantifier step. The fixed iteration parameter and the
local certificate slot are deliberately unused. No input grammar is assumed. -/
def boundedInternalSetAllClosureStep : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetAllGraph #0 #2

theorem boundedInternalSetAllClosureStep_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureStep :=
  boundedInternalSetAllGraph_membershipBounded _ _

/-- Arguments y,p,k,h,K,U,c,A,B,g. The decoder certifies the initial raw
code HF, while the finite trace checks every actual native step up to k.
Its trace domain K is exactly succ k, including internally nonstandard k. -/
def boundedInternalSetAllClosureTraceWitness : Semisentence ℒₛₑₜ 10 :=
  boundedHFDecodeWitness.subst ![#1, #6, #7, #8, #9] ⋏
    (boundedFiniteIterationWitness boundedInternalSetAllClosureStep).subst
      ![#0, #1, #1, #2, #3, #4, #5]

theorem boundedInternalSetAllClosureTraceWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureTraceWitness :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    ((boundedFiniteIterationWitness_membershipBounded
      boundedInternalSetAllClosureStep_membershipBounded).subst _)

/-- Arguments y,p,k,W. All seven trace/decoder auxiliaries are bounded
by the supplied common container. W need not be HF or transitive. -/
def boundedInternalSetAllClosureWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetAllClosureTraceWitness.subst
        ![#7, #8, #9, #6, #5, #4, #3, #2, #1, #0])))))))

theorem boundedInternalSetAllClosureWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetAllClosureWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetAllClosureTraceWitness_membershipBounded.subst _)))))))

/-- Only the common container is existentially unbounded. The graph
retains its HF input and native-natural depth guards; it says nothing
about the old recursion default at nonnatural arguments. -/
def internalSetAllClosureCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ boundedInternalSetAllClosureWitness.subst ![#1, #2, #3, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetAllClosureStep_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetAllClosureStep ↔ e 0 = internalSetAll (e 2) :=
  eval_boundedInternalSetAllGraph_iff #0 #2 e Empty.elim

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetAllClosureTraceWitness_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalSetAllClosureTraceWitness ↔
      (V ⊧/![e 1, e 6, e 7, e 8, e 9] boundedHFDecodeWitness) ∧
        V ⊧/![e 0, e 1, e 1, e 2, e 3, e 4, e 5]
          (boundedFiniteIterationWitness boundedInternalSetAllClosureStep) := by
  simp [-Defined.eval_iff, -eval_boundedHFDecodeWitness_iff,
    boundedInternalSetAllClosureTraceWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetAllClosureWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetAllClosureWitness ↔
      ∃ h ∈ e 3, ∃ K ∈ e 3, ∃ U ∈ e 3, ∃ c ∈ e 3,
        ∃ A ∈ e 3, ∃ B ∈ e 3, ∃ g ∈ e 3,
          V ⊧/![e 0, e 1, e 2, h, K, U, c, A, B, g] boundedInternalSetAllClosureTraceWitness := by
  simp [-Defined.eval_iff, boundedInternalSetAllClosureWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem boundedInternalSetAllClosureWitness_mono_support {y p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, p, k, W] boundedInternalSetAllClosureWitness) :
    V ⊧/![y, p, k, D] boundedInternalSetAllClosureWitness := by
  obtain ⟨h, hh, K, hK, U, hU, c, hc, A, hA, B, hB, g, hg, hBody⟩ :=
    (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y, p, k, W]).mp h
  exact (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y, p, k, D]).mpr
    ⟨h, hWD _ hh, K, hWD _ hK, U, hWD _ hU, c, hWD _ hc, A, hWD _ hA,
      B, hWD _ hB, g, hWD _ hg, hBody⟩

private theorem all_closure_parameter_definable (p : V) :
    ℒₛₑₜ-function₁[V] (internalSetAllClosure p : V → V) :=
  Language.DefinableFunction₂.comp (F := internalSetAllClosure)
    (Language.DefinableFunction.const p) (Language.DefinableFunction.projection 0)

/-- Native induction, rather than external iteration over a Lean natural,
gives the HF bound for every individual natural depth and every HF raw code. -/
theorem internalSetAllClosure_mem_cumulativeHierarchy_omega {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetAllClosure p k ∈ cumulativeHierarchy (ω : V) := by
  have hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  have hP : ℒₛₑₜ-predicate[V]
      (fun i ↦ internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      (all_closure_parameter_definable p)
      (Language.DefinableFunction.const (cumulativeHierarchy (ω : V)))
  apply naturalNumber_induction
    (P := fun i ↦ internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V)) hP ?_ ?_ k hk
  · simpa only [internalSetAllClosure_zero] using hp
  · intro i hi ih
    rw [internalSetAllClosure_succ p hi]
    exact internalSetAll_mem_cumulativeHierarchy_omega ih

theorem boundedInternalSetAllClosureTraceWitness_sound {y p k h K U c A B g : V}
    (hAccept : V ⊧/![y, p, k, h, K, U, c, A, B, g] boundedInternalSetAllClosureTraceWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ (ω : V) ∧ y = internalSetAllClosure p k := by
  obtain ⟨hHF, hIter⟩ :=
    (eval_boundedInternalSetAllClosureTraceWitness_iff (V := V)
      ![y, p, k, h, K, U, c, A, B, g]).mp hAccept
  have hSound := boundedFiniteIterationWitness_sound boundedInternalSetAllClosureStep
    (fun _ x : V ↦ internalSetAll x) p
    (fun y Y x c hStep ↦
      (eval_boundedInternalSetAllClosureStep_iff (V := V) ![y, Y, x, c]).mp hStep)
    (internalSetAllClosure p) (all_closure_parameter_definable p)
    (a := p) (y := y) (k := k) (h := h) (K := K) (U := U)
    (internalSetAllClosure_zero p)
    (fun i hi ↦ internalSetAllClosure_succ p hi) hIter
  exact ⟨boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hHF, hSound⟩

theorem boundedInternalSetAllClosureWitness_sound {y p k W : V}
    (hAccept : V ⊧/![y, p, k, W] boundedInternalSetAllClosureWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ (ω : V) ∧ y = internalSetAllClosure p k := by
  obtain ⟨h, _hh, K, _hK, U, _hU, c, _hc, A, _hA, B, _hB, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetAllClosureWitness_iff (V := V) ![y, p, k, W]).mp hAccept
  exact boundedInternalSetAllClosureTraceWitness_sound
    (V := V) (y := y) (p := p) (k := k) (h := h) (K := K) (U := U)
    (c := c) (A := A) (B := B) (g := g) hBody

theorem exists_hf_boundedInternalSetAllClosureTraceWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
        ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
          ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetAllClosure p k, p, k, h, K, U, c, A, B, g]
              boundedInternalSetAllClosureTraceWitness := by
  have hValues : ∀ i ∈ (ω : V),
      internalSetAllClosure p i ∈ cumulativeHierarchy (ω : V) :=
    fun _ hi ↦ internalSetAllClosure_mem_cumulativeHierarchy_omega hp hi
  have hSteps : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetAllClosure p (succ i), p, internalSetAllClosure p i, c]
        boundedInternalSetAllClosureStep := by
    intro i hi
    exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetAllClosureStep_iff (V := V)
        ![internalSetAllClosure p (succ i), p, internalSetAllClosure p i, (∅ : V)]).mpr
          (internalSetAllClosure_succ p hi)⟩
  obtain ⟨h, hh, K, hK, U, hU, hIter⟩ := exists_hf_boundedFiniteIterationWitness
    boundedInternalSetAllClosureStep p (internalSetAllClosure p)
    (all_closure_parameter_definable p) hValues hSteps hk
  obtain ⟨c, hc, A, hA, B, hB, g, hg, hDecode⟩ := exists_hf_boundedHFMembershipWitness hp
  refine ⟨h, hh, K, hK, U, hU, c, hc, A, hA, B, hB, g, hg,
    (eval_boundedInternalSetAllClosureTraceWitness_iff (V := V)
      ![internalSetAllClosure p k, p, k, h, K, U, c, A, B, g]).mpr ⟨hDecode, ?_⟩⟩
  rw [internalSetAllClosure_zero] at hIter
  exact hIter

theorem exists_hf_boundedInternalSetAllClosureWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetAllClosure p k, p, k, W] boundedInternalSetAllClosureWitness := by
  obtain ⟨h, hh, K, hK, U, hU, c, hc, A, hA, B, hB, g, hg, hAccept⟩ :=
    exists_hf_boundedInternalSetAllClosureTraceWitness hp hk
  let values : Fin 7 → V := ![h, K, U, c, A, B, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hh, hK, hU, hc, hA, hB, hg, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 7) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨W, hW, (eval_boundedInternalSetAllClosureWitness_iff (V := V)
    ![internalSetAllClosure p k, p, k, W]).mpr
      ⟨h, hMem 0, K, hMem 1, U, hMem 2, c, hMem 3, A, hMem 4, B, hMem 5, g, hMem 6, hAccept⟩⟩

theorem internalSetAllClosure_eq_iff_hf_bounded_certificate {p k y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    y = internalSetAllClosure p k ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, p, k, W] boundedInternalSetAllClosureWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetAllClosureWitness hp hk
  · rintro ⟨_W, _hW, hAccept⟩
    exact (boundedInternalSetAllClosureWitness_sound
      (V := V) (y := y) (p := p) (k := k) (W := _W) hAccept).2.2

@[simp] theorem eval_internalSetAllClosureCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetAllClosureCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ (ω : V) ∧
        e 0 = internalSetAllClosure (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetAllClosureCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, W] boundedInternalSetAllClosureWitness := by
    simp [-Defined.eval_iff, internalSetAllClosureCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨W, hAccept⟩
    exact boundedInternalSetAllClosureWitness_sound
      (V := V) (y := e 0) (p := e 1) (k := e 2) (W := W) hAccept
  · rintro ⟨hp, hk, hy⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetAllClosureWitness hp hk
    exact ⟨W, hy.symm ▸ hAccept⟩

instance internalSetAllClosureCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y p k ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ (ω : V) ∧ y = internalSetAllClosure p k) via internalSetAllClosureCertificateGraph :=
  ⟨eval_internalSetAllClosureCertificateGraph_iff⟩

theorem eval_internalSetAllClosureCertificateGraph_iff_original {y p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p, k] internalSetAllClosureCertificateGraph ↔
      V ⊧/![y, p, k] IsInternalSetAllClosure.dfn := by
  simp [hp, IsInternalSetAllClosure]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSequentBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Bounded native sequent checking, in the order Γ,K,z,C,U,c,A,B,f.
The native natural K bounds all actual free names; z is empty. C, U are
one common parsing certificate and support. The final four objects
certify Γ itself HF, and thus finite, through the unchanged decoder.
No infinite omega constant or unbounded grammar call occurs in this matrix. -/
def boundedInternalSetSequentWitness : Semisentence ℒₛₑₜ 9 :=
  boundedNaturalGraph #1 ⋏ (boundedNumeralGraph 0 #2 ⋏
    (boundedInternalSetFormulaCertificate.subst ![#1, #3, #4] ⋏
      (membershipBall #0 (boundedPairMemGraph #4 #3 #0) ⋏
        boundedHFDecodeWitness.subst ![#0, #5, #6, #7, #8])))

theorem boundedInternalSetSequentWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNumeralGraph_membershipBounded _ _)
    (.and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
      (.and (.ball #0 (boundedPairMemGraph_membershipBounded _ _ _))
        (boundedHFDecodeWitness_membershipBounded.subst _))))

/-- All eight auxiliaries are bounded by a supplied common container.
Arguments Γ, W. The matrix does not assume W HF or transitive. -/
def boundedInternalSetSequentContainerWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
      (boundedInternalSetSequentWitness.subst ![#8, #7, #6, #5, #4, #3, #2, #1, #0]))))))))

theorem boundedInternalSetSequentContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentContainerWitness :=
  .bex #1 (.bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (boundedInternalSetSequentWitness_membershipBounded.subst _))))))))

/-- Only the outer container is an unrestricted existential. -/
def internalSetSequentCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetSequentContainerWitness.subst ![#1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetSequentWitness_iff (e : Fin 9 → V) :
    V ⊧/e boundedInternalSetSequentWitness ↔
      e 1 ∈ (ω : V) ∧ e 2 = ∅ ∧
        IsSupportedInternalSetFormulaCertificate (e 1) (e 3) (e 4) ∧
          (∀ p ∈ e 0, ⟨e 2, p⟩ₖ ∈ e 3) ∧
            V ⊧/![e 0, e 5, e 6, e 7, e 8] boundedHFDecodeWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSequentWitness, eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff]
  simp only [zero_def, iff_self, implies_true]

theorem eval_boundedInternalSetSequentContainerWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetSequentContainerWitness ↔
      ∃ K ∈ e 1, ∃ z ∈ e 1, ∃ C ∈ e 1, ∃ U ∈ e 1,
        ∃ c ∈ e 1, ∃ A ∈ e 1, ∃ B ∈ e 1, ∃ f ∈ e 1,
          V ⊧/![e 0, K, z, C, U, c, A, B, f] boundedInternalSetSequentWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSequentContainerWitness]

theorem boundedInternalSetSequentContainerWitness_mono_support {Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness) :
    V ⊧/![Γ, D] boundedInternalSetSequentContainerWitness := by
  obtain ⟨K, hK, z, hz, C, hC, U, hU, c, hc, A, hA, B, hB, f, hf, hBody⟩ :=
    (eval_boundedInternalSetSequentContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentContainerWitness_iff _).mpr
    ⟨K, hWD _ hK, z, hWD _ hz, C, hWD _ hC, U, hWD _ hU,
      c, hWD _ hc, A, hWD _ hA, B, hWD _ hB, f, hWD _ hf, hBody⟩

/-- A finite native family of omega-free-name formulas admits one native
finite free bound. This induction is internal, not an external list fold. -/
theorem IsInternalSetSequent.exists_finite_free_bound {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K ∈ (ω : V), ∀ p ∈ Γ, IsInternalSetFormula K (0 : V) p := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ p ∈ F, IsInternalSetOpenFormula p) →
      ∃ K ∈ (ω : V), ∀ p ∈ F, IsInternalSetFormula K (0 : V) p)
    (by unfold IsInternalSetOpenFormula; zdef)
    (by intro _; exact ⟨0, zero_mem_ω, fun _ hp ↦ (not_mem_empty hp).elim⟩)
    (by
      intro p F ih hEach
      obtain ⟨K, hK, hF⟩ := ih (fun q hq ↦ hEach q (mem_insert.mpr (.inr hq)))
      obtain ⟨L, hL, hp⟩ := (hEach p (mem_insert.mpr (.inl rfl))).exists_finite_free_bound
      have : IsOrdinal K := IsOrdinal.nat hK
      have : IsOrdinal L := IsOrdinal.nat hL
      rcases IsOrdinal.subset_or_supset K L with hKL | hLK
      · refine ⟨L, hL, ?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hp
        · exact (hF q hq).mono_free hKL
      · refine ⟨K, hK, ?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl | hq
        · exact hp.mono_free hLK
        · exact hF q hq) hΓ.1
  exact hAll hΓ.2

/-- One common HF parsing certificate/support serves an internally finite
family of actual HF formulas. The entire free-name set need not be HF. -/
theorem exists_hf_supportedFormulaCertificate_of_finite {X n Γ : V}
    (hFinite : IsFinite Γ) (hEach : ∀ p ∈ Γ, IsInternalSetFormula X n p)
    (hHF : ∀ p ∈ Γ, p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      IsSupportedInternalSetFormulaCertificate X C U ∧ ∀ p ∈ Γ, ⟨n, p⟩ₖ ∈ C := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ (∀ p ∈ F, IsInternalSetFormula X n p) →
      (∀ p ∈ F, p ∈ cumulativeHierarchy (ω : V)) →
        ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          IsSupportedInternalSetFormulaCertificate X C U ∧ ∀ p ∈ F, ⟨n, p⟩ₖ ∈ C)
    (by zdef)
    (by
      intro _ _
      exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        ∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, .empty X ∅,
        fun _ hp ↦ (not_mem_empty hp).elim⟩)
    (by
      intro p F ih hEach hHF
      obtain ⟨C, hC, U, hU, hCert, hRows⟩ := ih
        (fun q hq ↦ hEach q (mem_insert.mpr (.inr hq)))
        (fun q hq ↦ hHF q (mem_insert.mpr (.inr hq)))
      obtain ⟨D, hD, W, hW, hAccept⟩ :=
        (hEach p (mem_insert.mpr (.inl rfl))).exists_hf_bounded_certificate
        (hHF p (mem_insert.mpr (.inl rfl)))
      obtain ⟨hNew, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hAccept
      refine ⟨C ∪ D, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hD,
        U ∪ W, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hU hW, hCert.union hNew, ?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact mem_union_iff.mpr (.inr hRoot)
      · exact mem_union_iff.mpr (.inl (hRows q hq))) hFinite
  exact hAll hEach hHF

/-- Soundness includes native finiteness; the bounded decoder rejects
infinite collections even if every individual formula parses. -/
theorem boundedInternalSetSequentWitness_sound {Γ K z C U c A B f : V}
    (h : V ⊧/![Γ, K, z, C, U, c, A, B, f] boundedInternalSetSequentWitness) :
    IsInternalSetSequent Γ := by
  obtain ⟨hK, hz, hCert, hRows, hDecode⟩ := (eval_boundedInternalSetSequentWitness_iff _).mp h
  refine ⟨isFinite_of_mem_cumulativeHierarchy_omega
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode), ?_⟩
  intro p hp
  have hForm := hCert.forget.formula (hRows p hp)
  have hFree : K ⊆ (ω : V) := IsOrdinal.ω.transitive K hK
  simpa only [IsInternalSetOpenFormula, hz, zero_def] using hForm.mono_free hFree

theorem boundedInternalSetSequentContainerWitness_sound {Γ W : V}
    (h : V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness) : IsInternalSetSequent Γ := by
  obtain ⟨_K, _hK, _z, _hz, _C, _hC, _U, _hU, _c, _hc, _A, _hA, _B, _hB, _f, _hf, hBody⟩ :=
    (eval_boundedInternalSetSequentContainerWitness_iff _).mp h
  exact boundedInternalSetSequentWitness_sound hBody

/-- All eight actual auxiliaries may be HF, even for internally
nonstandard finite sequents. No family-choice principle is used. -/
theorem exists_hf_boundedInternalSetSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K ∈ cumulativeHierarchy (ω : V), ∃ z ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
          ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
            V ⊧/![Γ, K, z, C, U, c, A, B, f] boundedInternalSetSequentWitness := by
  obtain ⟨K, hK, hEach⟩ := hΓ.exists_finite_free_bound
  obtain ⟨C, hC, U, hU, hCert, hRows⟩ := exists_hf_supportedFormulaCertificate_of_finite hΓ.1 hEach
    (fun p hp ↦ (hΓ.2 p hp).mem_cumulativeHierarchy_omega)
  obtain ⟨c, hc, A, hA, B, hB, f, hf, hDecode⟩ :=
    exists_hf_boundedHFMembershipWitness hΓ.mem_cumulativeHierarchy_omega
  have hRows' : ∀ p ∈ Γ, ⟨(∅ : V), p⟩ₖ ∈ C := by simpa only [zero_def] using hRows
  refine ⟨K, mem_cumulativeHierarchy_omega_of_mem_omega hK,
    ∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
    C, hC, U, hU, c, hc, A, hA, B, hB, f, hf, ?_⟩
  exact (eval_boundedInternalSetSequentWitness_iff _).mpr ⟨hK, rfl, hCert, hRows', hDecode⟩

theorem exists_boundedInternalSetSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ K z C U c A B f, V ⊧/![Γ, K, z, C, U, c, A, B, f] boundedInternalSetSequentWitness := by
  obtain ⟨K, _hK, z, _hz, C, _hC, U, _hU, c, _hc, A, _hA, B, _hB, f, _hf, hAccept⟩ :=
    exists_hf_boundedInternalSetSequentWitness hΓ
  exact ⟨K, z, C, U, c, A, B, f, hAccept⟩

theorem IsInternalSetSequent.exists_hf_bounded_certificate {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness := by
  obtain ⟨K, hK, z, hz, C, hC, U, hU, c, hc, A, hA, B, hB, f, hf, hAccept⟩ :=
    exists_hf_boundedInternalSetSequentWitness hΓ
  let values : Fin 8 → V := ![K, z, C, U, c, A, B, f]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hK, hz, hC, hU, hc, hA, hB, hf, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 8) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨W, hW, (eval_boundedInternalSetSequentContainerWitness_iff _).mpr
    ⟨K, hMem 0, z, hMem 1, C, hMem 2, U, hMem 3,
      c, hMem 4, A, hMem 5, B, hMem 6, f, hMem 7, hAccept⟩⟩

theorem IsInternalSetSequent.exists_bounded_certificate {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W, V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness := by
  obtain ⟨W, _hW, hAccept⟩ := hΓ.exists_hf_bounded_certificate
  exact ⟨W, hAccept⟩

theorem isInternalSetSequent_iff_bounded_certificate {Γ : V} :
    IsInternalSetSequent Γ ↔ ∃ W, V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness :=
  ⟨IsInternalSetSequent.exists_bounded_certificate,
    fun ⟨_W, hAccept⟩ ↦ boundedInternalSetSequentContainerWitness_sound hAccept⟩

theorem isInternalSetSequent_iff_hf_bounded_certificate {Γ : V} :
    IsInternalSetSequent Γ ↔
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness :=
  ⟨IsInternalSetSequent.exists_hf_bounded_certificate,
    fun ⟨_W, _hW, hAccept⟩ ↦ boundedInternalSetSequentContainerWitness_sound hAccept⟩

@[simp] theorem eval_internalSetSequentCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSequentCertificateGraph ↔ IsInternalSetSequent (e 0) := by
  have hEval : V ⊧/e internalSetSequentCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetSequentContainerWitness := by
    simp [internalSetSequentCertificateGraph]
  rw [hEval]
  exact isInternalSetSequent_iff_bounded_certificate.symm

instance internalSetSequentCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequent via internalSetSequentCertificateGraph :=
  ⟨eval_internalSetSequentCertificateGraph_iff⟩

theorem eval_internalSetSequentCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetSequentCertificateGraph ↔ V ⊧/e IsInternalSetSequent.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstReadClosureBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- The five actual projection/successor intermediates of a read, without
requiring that any particular read exists. Arguments p, k, C. -/
def boundedInternalSetSubstReadSupport : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6
      (boundedPi1Graph #4 #5 ⋏ boundedPi2Graph #3 #5 ⋏
        boundedPi1Graph #2 #3 ⋏ boundedPi2Graph #1 #3 ⋏ boundedInsertGraph #0 #6 #6)))))

theorem boundedInternalSetSubstReadSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadSupport :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6
    (.and (boundedPi1Graph_membershipBounded _ _)
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedPi1Graph_membershipBounded _ _)
          (.and (boundedPi2Graph_membershipBounded _ _)
            (boundedInsertGraph_membershipBounded _ _ _)))))))))

/-- Sparse two-level read closure, with both graph rows required to
exist. Arguments h, p, k, C. The surrounding history checker supplies outer
functionhood and its row bound; no default lookup can replace a row. -/
def boundedInternalSetSubstReadClosed : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSubstReadSupport.subst ![#1, #2, #3] ⋏
    membershipBall #3 (membershipBall #4
      (boundedInternalSetSubstReadWitness.subst ![#1, #0, #3, #4, #5] 🡒
        membershipBex #5
          (boundedPairMemGraph #3 #2 #0 ⋏ boundedDomainMemGraph #1 #0)))

theorem boundedInternalSetSubstReadClosed_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstReadClosed :=
  .and (boundedInternalSetSubstReadSupport_membershipBounded.subst _)
    (.ball #3 (.ball #4 ((boundedInternalSetSubstReadWitness_membershipBounded.subst _).imp
      (.bex #5 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedDomainMemGraph_membershipBounded _ _))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetSubstReadSupport_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSubstReadSupport ↔
      kpair.π₁ (e 0) ∈ e 2 ∧ kpair.π₂ (e 0) ∈ e 2 ∧
        kpair.π₁ (kpair.π₂ (e 0)) ∈ e 2 ∧
          kpair.π₂ (kpair.π₂ (e 0)) ∈ e 2 ∧ succ (e 1) ∈ e 2 := by
  simp [boundedInternalSetSubstReadSupport, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff, eval_boundedInsertGraph_iff, SetTheory.succ]

theorem boundedInternalSetSubstReadSupport_mono {p k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![p, k, C] boundedInternalSetSubstReadSupport) :
    V ⊧/![p, k, D] boundedInternalSetSubstReadSupport := by
  obtain ⟨ht, ha, hb, hc, hn⟩ := (eval_boundedInternalSetSubstReadSupport_iff _).mp h
  exact (eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hCD _ ht, hCD _ ha, hCD _ hb, hCD _ hc, hCD _ hn⟩

theorem boundedInternalSetSubstReadSupport_bounds {p k C q l : V}
    (h : V ⊧/![p, k, C] boundedInternalSetSubstReadSupport) (hk : k ∈ C)
    (hRead : internalSetSubstRead q l p k) : q ∈ C ∧ l ∈ C := by
  obtain ⟨_ht, ha, hb, hc, hn⟩ := (eval_boundedInternalSetSubstReadSupport_iff _).mp h
  rcases hRead with ⟨_, hq, rfl⟩ | ⟨_, rfl, rfl⟩
  · rcases hq with rfl | rfl
    · exact ⟨hb, hk⟩
    · exact ⟨hc, hk⟩
  · exact ⟨ha, hn⟩

/-- Exact bounded semantics on raw histories. This theorem does not
assume either inner or outer functionhood. -/
theorem eval_boundedInternalSetSubstReadClosed_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSubstReadClosed ↔
      (V ⊧/![e 1, e 2, e 3] boundedInternalSetSubstReadSupport) ∧
        ∀ q ∈ e 3, ∀ l ∈ e 3, internalSetSubstRead q l (e 1) (e 2) →
          ∃ r ∈ e 3, ⟨q, r⟩ₖ ∈ e 0 ∧ l ∈ domain r := by
  have hRaw : V ⊧/e boundedInternalSetSubstReadClosed ↔
      (V ⊧/![e 1, e 2, e 3] boundedInternalSetSubstReadSupport) ∧
        ∀ q ∈ e 3, ∀ l ∈ e 3,
          (V ⊧/![q, l, e 1, e 2, e 3] boundedInternalSetSubstReadWitness) →
            ∃ r ∈ e 3, ⟨q, r⟩ₖ ∈ e 0 ∧ l ∈ domain r := by
    simp [boundedInternalSetSubstReadClosed, eval_boundedDomainMemGraph_iff,
      -eval_boundedInternalSetSubstReadWitness_iff, -eval_boundedInternalSetSubstReadSupport_iff]
  rw [hRaw]
  exact and_congr_right fun hSup ↦ by
    have hSup' := (eval_boundedInternalSetSubstReadSupport_iff _).mp hSup
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hSup'
    simp [eval_boundedInternalSetSubstReadWitness_iff, hSup']

theorem boundedInternalSetSubstReadClosed_sound {h p k A C : V}
    (hh : h ∈ C ^ A) (hk : k ∈ C)
    (hClosed : V ⊧/![h, p, k, C] boundedInternalSetSubstReadClosed) :
    ∀ q l, internalSetSubstRead q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q) := by
  obtain ⟨hSupport, hRows⟩ := (eval_boundedInternalSetSubstReadClosed_iff _).mp hClosed
  intro q l hRead
  obtain ⟨hq, hl⟩ := boundedInternalSetSubstReadSupport_bounds hSupport hk hRead
  obtain ⟨r, _hr, hqr, hlr⟩ := hRows q hq l hl hRead
  have hValue : h ‘ q = r := value_eq_of_kpair_mem hh hqr
  exact ⟨mem_domain_of_kpair_mem hqr, hValue.symm ▸ hlr⟩

/-- If every actual read is present, any adequate support accepts. This
also yields enlargement without claiming that arbitrary raw histories
have monotone total lookup. -/
theorem boundedInternalSetSubstReadClosed_complete {h p k A C : V}
    (hh : h ∈ C ^ A)
    (hSupport : V ⊧/![p, k, C] boundedInternalSetSubstReadSupport)
    (hClosed : ∀ q l, internalSetSubstRead q l p k →
      q ∈ domain h ∧ l ∈ domain (h ‘ q)) :
    V ⊧/![h, p, k, C] boundedInternalSetSubstReadClosed := by
  apply (eval_boundedInternalSetSubstReadClosed_iff _).mpr
  refine ⟨hSupport, ?_⟩
  intro q _hq l _hl hRead
  obtain ⟨hq, hl⟩ := hClosed q l hRead
  have hqA : q ∈ A := domain_eq_of_mem_function hh ▸ hq
  obtain ⟨r, _hrC, hqr⟩ := exists_of_mem_function hh q hqA
  have hRow : ⟨q, h ‘ q⟩ₖ ∈ h := (value_eq_of_kpair_mem hh hqr).symm ▸ hqr
  exact ⟨h ‘ q, range_subset_of_mem_function hh _ (mem_range_of_kpair_mem hRow), hRow, hl⟩

theorem exists_boundedInternalSetSubstReadSupport (p k : V) :
    ∃ C, V ⊧/![p, k, C] boundedInternalSetSubstReadSupport := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p), succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, (eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4⟩⟩

theorem exists_hf_boundedInternalSetSubstReadSupport {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p, k, C] boundedInternalSetSubstReadSupport := by
  let a : Fin 5 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p), succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht, ha, hb, hc, hn, fun i ↦ Fin.elim0 i⟩
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 5) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, hC, (eval_boundedInternalSetSubstReadSupport_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4⟩⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetShiftMapBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A supported shifted value of a raw map. All witnesses are bounded
by U; no functionhood or grammatical-term hypothesis is imposed. -/
def boundedInternalSetShiftMapValueGraph (t s x U : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex U (boundedValueGraph #0 (Rew.bShift s) (Rew.bShift x) ⋏
    (Rew.bind ![Rew.bShift t, #0, Rew.bShift U] Empty.elim ▹ boundedInternalSetTermShiftWitness))

theorem boundedInternalSetShiftMapValueGraph_membershipBounded
    (t s x U : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetShiftMapValueGraph t s x U) :=
  .bex U (.and (boundedValueGraph_membershipBounded _ _ _)
    (boundedInternalSetTermShiftWitness_membershipBounded.apply _))

/-- A literal bounded shift-map witness, in the order w,Y,m,s,D,T,n,U.
The total-bounds clause checks every raw source value and its shift,
even when that shifted value is not in the target term set. -/
def boundedInternalSetShiftMapWitness : Semisentence ℒₛₑₜ 8 :=
  boundedDomainGraph #4 #3 ⋏
    (boundedInsertGraph #6 #2 #2 ⋏
      (boundedInternalSetTermsGraph #5 #1 #6 ⋏
        (IsTransitive.dfn.subst ![#7] ⋏
          (membershipBall #4 (membershipBex #8
            (boundedInternalSetShiftMapValueGraph #0 #5 #1 #9)) ⋏
            (membershipBall #0 (membershipBex #5
              (membershipBex #7 (boundedKPairGraph #2 #1 #0))) ⋏
              membershipBall #4 (membershipBall #6
                (boundedPairMemGraph #2 #1 #0 🡘
                  boundedInternalSetShiftMapValueGraph #0 #5 #1 #9)))))))

theorem boundedInternalSetShiftMapWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftMapWitness :=
  .and (boundedDomainGraph_membershipBounded _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedInternalSetTermsGraph_membershipBounded _ _ _)
        (.and (isTransitive_membershipBounded.subst _)
          (.and (.ball #4
              (.bex #8 (boundedInternalSetShiftMapValueGraph_membershipBounded _ _ _ _)))
            (.and (.ball #0 (.bex #5 (.bex #7 (boundedKPairGraph_membershipBounded _ _ _))))
              (.ball #4 (.ball #6
                ((boundedPairMemGraph_membershipBounded _ _ _).iff
                  (boundedInternalSetShiftMapValueGraph_membershipBounded _ _ _ _)))))))))

/-- Four unrestricted auxiliary sets precede a literal bounded matrix.
This existential graph, unlike its matrix, is not asserted bounded. -/
def internalSetShiftMapCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ ∃¹ boundedInternalSetShiftMapWitness.subst ![#4, #5, #6, #7, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetShiftMapValueGraph_iff
    (t s x U : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetShiftMapValueGraph t s x U) ↔
      IsTransitive (U.val e ε) ∧
        (s.val e ε) ‘ (x.val e ε) ∈ U.val e ε ∧
          t.val e ε ∈ U.val e ε ∧
            t.val e ε = internalSetTermShift ((s.val e ε) ‘ (x.val e ε)) := by
  simp [boundedInternalSetShiftMapValueGraph, eval_boundedValueGraph_iff,
    Semiformula.eval_rew, Function.comp_def, Empty.eq_elim]
  tauto

private theorem eval_shiftMapWitness_iff (w Y m s D T n U : V) :
    V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness ↔
      D = domain s ∧ n = succ m ∧ T = internalSetTerms Y (succ m) ∧ IsTransitive U ∧
        (∀ x ∈ D, s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U) ∧
          w = internalSetShiftMap Y m s := by
  have hRaw : V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness ↔
      D = domain s ∧ n = succ m ∧ T = internalSetTerms Y n ∧ IsTransitive U ∧
        (∀ x ∈ D, ∃ t ∈ U, IsTransitive U ∧ s ‘ x ∈ U ∧ t ∈ U ∧
          t = internalSetTermShift (s ‘ x)) ∧
        (∀ p ∈ w, ∃ x ∈ D, ∃ t ∈ T, p = ⟨x, t⟩ₖ) ∧
        (∀ x ∈ D, ∀ t ∈ T, ⟨x, t⟩ₖ ∈ w ↔
          IsTransitive U ∧ s ‘ x ∈ U ∧ t ∈ U ∧ t = internalSetTermShift (s ‘ x)) := by
    simp [boundedInternalSetShiftMapWitness, eval_boundedDomainGraph_iff,
      eval_boundedInsertGraph_iff, eval_boundedInternalSetTermsGraph_iff,
      eval_boundedInternalSetShiftMapValueGraph_iff, eval_boundedKPairGraph_iff, SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨rfl, rfl, rfl, hU, hTotal, hRows, hCover⟩
    have hBounds : ∀ x ∈ domain s, s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
      intro x hx
      obtain ⟨t, ht, _hU, hu, _ht, he⟩ := hTotal x hx
      exact ⟨hu, he ▸ ht⟩
    refine ⟨rfl, rfl, rfl, hU, hBounds, mem_ext_iff.mpr ?_⟩
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, t, ht, rfl⟩ := hRows p hp
      exact kpair_mem_internalSetShiftMap.mpr ⟨⟨hx, ht⟩, (hCover x hx t ht).mp hp |>.2.2.2⟩
    · intro hp
      have hProd : p ∈ domain s ×ˢ internalSetTerms Y (succ m) := (mem_sep_iff.mp hp).1
      obtain ⟨x, hx, t, ht, rfl⟩ := mem_prod_iff.mp hProd
      have he := (kpair_mem_internalSetShiftMap.mp hp).2
      exact (hCover x hx t ht).mpr ⟨hU, (hBounds x hx).1, he ▸ (hBounds x hx).2, he⟩
  · rintro ⟨rfl, rfl, rfl, hU, hBounds, rfl⟩
    refine ⟨rfl, rfl, rfl, hU, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨internalSetTermShift (s ‘ x), (hBounds x hx).2, hU,
        (hBounds x hx).1, (hBounds x hx).2, rfl⟩
    · intro p hp
      exact mem_prod_iff.mp (show p ∈ domain s ×ˢ internalSetTerms Y (succ m) from
        (mem_sep_iff.mp hp).1)
    · intro x hx t ht
      constructor
      · intro hp
        have he := (kpair_mem_internalSetShiftMap.mp hp).2
        exact ⟨hU, (hBounds x hx).1, he ▸ (hBounds x hx).2, he⟩
      · rintro ⟨_hU, _hu, _ht, he⟩
        exact kpair_mem_internalSetShiftMap.mpr ⟨⟨hx, ht⟩, he⟩

@[simp] theorem eval_boundedInternalSetShiftMapWitness_iff (e : Fin 8 → V) :
    V ⊧/e boundedInternalSetShiftMapWitness ↔
      e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 7) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 7 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 7) ∧
            e 0 = internalSetShiftMap (e 1) (e 2) (e 3) := by
  have he : ![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7] = e := by
    simp [funext_iff, Fin.forall_fin_succ]
  simpa only [he] using eval_shiftMapWitness_iff (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)

theorem boundedInternalSetShiftMapWitness_sound {w Y m s D T n U : V}
    (h : V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness) :
    w = internalSetShiftMap Y m s :=
  ((eval_boundedInternalSetShiftMapWitness_iff _).mp h).2.2.2.2.2

private theorem exists_shiftMap_support (s : V) :
    ∃ U : V, IsTransitive U ∧ ∀ x ∈ domain s,
      s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
  let G : V → V := fun x ↦ ⟨s ‘ x, internalSetTermShift (s ‘ x)⟩ₖ
  have hG : ℒₛₑₜ-function₁[V] G := by zdef
  let f := classFunctionRestriction G hG (domain s)
  obtain ⟨α, hα, hRange⟩ := exists_mem_cumulativeHierarchy (range f)
  have hU := cumulativeHierarchy_isTransitive hα
  refine ⟨cumulativeHierarchy α, hU, ?_⟩
  intro x hx
  have hPairRange : G x ∈ range f := mem_range_iff.mpr
    ⟨x, kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩⟩
  have hPair : ⟨s ‘ x, internalSetTermShift (s ‘ x)⟩ₖ ∈ cumulativeHierarchy α :=
    hU.transitive _ hRange _ hPairRange
  exact kpair_components_mem_of_mem_transitive (U := {z : V | z ∈ cumulativeHierarchy α})
    (fun a ha b hb ↦ hU.transitive a ha b hb) hPair

theorem exists_boundedInternalSetShiftMapWitness (Y m s : V) :
    ∃ D T n U, V ⊧/![internalSetShiftMap Y m s, Y, m, s, D, T, n, U]
      boundedInternalSetShiftMapWitness := by
  obtain ⟨U, hU, hBounds⟩ := exists_shiftMap_support s
  exact ⟨domain s, internalSetTerms Y (succ m), succ m, U,
    (eval_boundedInternalSetShiftMapWitness_iff _).mpr ⟨rfl, rfl, rfl, hU, hBounds, rfl⟩⟩

private theorem exists_hf_shiftMap_support {s : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), IsTransitive U ∧ ∀ x ∈ domain s,
      s ‘ x ∈ U ∧ internalSetTermShift (s ‘ x) ∈ U := by
  let G : V → V := fun x ↦ ⟨s ‘ x, internalSetTermShift (s ‘ x)⟩ₖ
  have hG : ℒₛₑₜ-function₁[V] G := by zdef
  have hRange : range (classFunctionRestriction G hG (domain s)) ∈
      cumulativeHierarchy (ω : V) :=
    classFunctionRestriction_range_mem_cumulativeHierarchy_omega G hG
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hs) (by
        intro x _hx
        exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (IsOrdinal.ω.value_mem_cumulativeHierarchy hs x)
          (internalSetTermShift_mem_cumulativeHierarchy_omega
            (IsOrdinal.ω.value_mem_cumulativeHierarchy hs x)))
  obtain ⟨α, hα, hRangeα, _⟩ :=
    isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hRange hRange
  have hU := cumulativeHierarchy_isTransitive (IsOrdinal.nat hα)
  refine ⟨cumulativeHierarchy α, cumulativeHierarchy_mem_of_mem IsOrdinal.ω hα, hU, ?_⟩
  intro x hx
  have hPairRange : G x ∈ range (classFunctionRestriction G hG (domain s)) :=
    mem_range_iff.mpr ⟨x, kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩⟩
  have hPair : ⟨s ‘ x, internalSetTermShift (s ‘ x)⟩ₖ ∈ cumulativeHierarchy α :=
    hU.transitive _ hRangeα _ hPairRange
  exact kpair_components_mem_of_mem_transitive (U := {z : V | z ∈ cumulativeHierarchy α})
    (fun a ha b hb ↦ hU.transitive a ha b hb) hPair

theorem exists_hf_boundedInternalSetShiftMapWitness {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetShiftMap Y m s, Y, m, s, D, T, n, U]
          boundedInternalSetShiftMapWitness := by
  obtain ⟨U, hUHF, hU, hBounds⟩ := exists_hf_shiftMap_support hs
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm
  exact ⟨domain s, IsOrdinal.ω.domain_mem_cumulativeHierarchy hs,
    internalSetTerms Y (succ m), internalSetTerms_mem_cumulativeHierarchy_omega hY hn,
    succ m, hn, U, hUHF,
    (eval_boundedInternalSetShiftMapWitness_iff _).mpr ⟨rfl, rfl, rfl, hU, hBounds, rfl⟩⟩

theorem internalSetShiftMap_eq_iff_bounded_certificate (Y m s w : V) :
    w = internalSetShiftMap Y m s ↔
      ∃ D T n U, V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetShiftMapWitness Y m s
  · rintro ⟨D, T, n, U, h⟩
    exact boundedInternalSetShiftMapWitness_sound h

theorem internalSetShiftMap_eq_iff_hf_bounded_certificate {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) (w : V) :
    w = internalSetShiftMap Y m s ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftMapWitness hY hm hs
  · rintro ⟨D, _hD, T, _hT, n, _hn, U, _hU, h⟩
    exact boundedInternalSetShiftMapWitness_sound h

theorem eval_internalSetShiftMap_dfn_iff_bounded_certificate {w Y m s : V} :
    V ⊧/![w, Y, m, s] internalSetShiftMap.dfn ↔
      ∃ D T n U, V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness := by
  simpa using internalSetShiftMap_eq_iff_bounded_certificate Y m s w

theorem eval_internalSetShiftMap_dfn_iff_hf_bounded_certificate {w Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![w, Y, m, s] internalSetShiftMap.dfn ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
          V ⊧/![w, Y, m, s, D, T, n, U] boundedInternalSetShiftMapWitness := by
  simpa using internalSetShiftMap_eq_iff_hf_bounded_certificate hY hm hs w

@[simp] theorem eval_internalSetShiftMapCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetShiftMapCertificateGraph ↔
      e 0 = internalSetShiftMap (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetShiftMapCertificateGraph ↔
      ∃ D T n U, V ⊧/![e 0, e 1, e 2, e 3, D, T, n, U] boundedInternalSetShiftMapWitness := by
    simp [internalSetShiftMapCertificateGraph]
  rw [hEval]
  exact (internalSetShiftMap_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetShiftMapCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetShiftMap via internalSetShiftMapCertificateGraph :=
  ⟨eval_internalSetShiftMapCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionSparse -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A requested pair domain consists of HF formula nodes and native
natural depths, and contains every actual child/depth read. It need not
be a product: quantifiers may increase the second coordinate. -/
def IsInternalSetSubstDependencyDomain (D : V) : Prop :=
  D ⊆ (cumulativeHierarchy (ω : V) ×ˢ (ω : V)) ∧
    ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ q l, internalSetSubstRead q l p k → ⟨q, l⟩ₖ ∈ D

instance IsInternalSetSubstDependencyDomain.definable :
    ℒₛₑₜ-predicate[V] (IsInternalSetSubstDependencyDomain : V → Prop) := by
  unfold IsInternalSetSubstDependencyDomain
  zdef

theorem IsInternalSetSubstDependencyDomain.empty :
    IsInternalSetSubstDependencyDomain (∅ : V) := by
  constructor
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro p k hpk
    exact (not_mem_empty hpk).elim

theorem IsInternalSetSubstDependencyDomain.union {D E : V}
    (hD : IsInternalSetSubstDependencyDomain D)
    (hE : IsInternalSetSubstDependencyDomain E) :
    IsInternalSetSubstDependencyDomain (D ∪ E) := by
  constructor
  · intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact hD.1 x hx
    · exact hE.1 x hx
  · intro p k hpk q l hRead
    rcases mem_union_iff.mp hpk with hpk | hpk
    · exact mem_union_iff.mpr (Or.inl (hD.2 p k hpk q l hRead))
    · exact mem_union_iff.mpr (Or.inr (hE.2 p k hpk q l hRead))

theorem IsInternalSetSubstDependencyDomain.insert {D p k : V}
    (hD : IsInternalSetSubstDependencyDomain D)
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hReads : ∀ q l, internalSetSubstRead q l p k → ⟨q, l⟩ₖ ∈ D) :
    IsInternalSetSubstDependencyDomain (insert ⟨p, k⟩ₖ D) := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact kpair_mem_iff.mpr ⟨hp, hk⟩
    · exact hD.1 x hx
  · intro q l hql u v hRead
    rcases mem_insert.mp hql with hEq | hql
    · obtain ⟨rfl, rfl⟩ := kpair_inj hEq
      exact mem_insert.mpr (Or.inr (hReads u v hRead))
    · exact mem_insert.mpr (Or.inr (hD.2 q l hql u v hRead))

/-- Every requested native finite computation has an HF dependency-closed
pair domain. Native rank induction combines only the one or two actual
child domains. No uniform depth table, external enumeration, or choice
of a family of certificates is used. -/
theorem exists_hf_internalSetSubstDependencyDomain {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetSubstDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
        IsInternalSetSubstDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D) (by zdef)
    intro p _ ih hp k hk
    have hRoot : ⟨p, k⟩ₖ ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
    have hAdjoin (D : V) (hD : D ∈ cumulativeHierarchy (ω : V))
        (hDom : IsInternalSetSubstDependencyDomain D)
        (hReads : ∀ q l, internalSetSubstRead q l p k → ⟨q, l⟩ₖ ∈ D) :
        ∃ E ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain E ∧ ⟨p, k⟩ₖ ∈ E :=
      ⟨insert ⟨p, k⟩ₖ D, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRoot hD,
        hDom.insert hp hk hReads, mem_insert.mpr (Or.inl rfl)⟩
    have hChild (q l : V) (hRead : internalSetSubstRead q l p k) :
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetSubstDependencyDomain D ∧ ⟨q, l⟩ₖ ∈ D := by
      have hRank := internalSetSubstRead_rank_lt_of_hf hp hRead
      have hq : q ∈ cumulativeHierarchy (ω : V) :=
        (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
          (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
      have hl : l ∈ (ω : V) := by
        rcases hRead with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact hk
        · exact ω_succ_closed hk
      exact ih q trivial hRank hq l hl
    classical
    by_cases hBinary : kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)
    · obtain ⟨D, hD, hDom, hLeft⟩ := hChild _ k (Or.inl ⟨hBinary, Or.inl rfl, rfl⟩)
      obtain ⟨E, hE, hEom, hRight⟩ := hChild _ k (Or.inl ⟨hBinary, Or.inr rfl, rfl⟩)
      apply hAdjoin (D ∪ E) (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hD hE)
        (hDom.union hEom)
      intro q l hRead
      rcases hRead with ⟨_, hTarget, rfl⟩ | ⟨hTag, _, _⟩
      · rcases hTarget with rfl | rfl
        · exact mem_union_iff.mpr (Or.inl hLeft)
        · exact mem_union_iff.mpr (Or.inr hRight)
      · rcases hBinary with h4 | h5 <;> rcases hTag with h6 | h7 <;>
          simp_all
    · by_cases hUnary : kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)
      · obtain ⟨D, hD, hDom, hChildMem⟩ := hChild _ (succ k) (Or.inr ⟨hUnary, rfl, rfl⟩)
        apply hAdjoin D hD hDom
        intro q l hRead
        rcases hRead with ⟨hTag, _, _⟩ | ⟨_, rfl, rfl⟩
        · exact (hBinary hTag).elim
        · exact hChildMem
      · apply hAdjoin ∅ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
          IsInternalSetSubstDependencyDomain.empty
        intro q l hRead
        rcases hRead with ⟨hTag, _, _⟩ | ⟨hTag, _, _⟩
        · exact (hBinary hTag).elim
        · exact (hUnary hTag).elim
  exact hAll p trivial hp k hk

/-- A concrete sparse substitution certificate. Stored nodes are HF and
stored depths are native-natural; the recurrence verifier itself does not
claim syntactic membership-boundedness. -/
def IsInternalSetSubstSparseGraph (s h : V) : Prop :=
  IsIndexedLocalRecursionGraph internalSetSubstRead (internalSetSubstStepAt s) h ∧
    domain h ⊆ cumulativeHierarchy (ω : V) ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V)

instance IsInternalSetSubstSparseGraph.definable (s : V) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSubstSparseGraph s) := by
  have : ℒₛₑₜ-function₃[V] (internalSetSubstStepAt s) :=
    Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.const s) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
  unfold IsInternalSetSubstSparseGraph
  zdef

private theorem packed_reference_definable (s : V) :
    ℒₛₑₜ-function₂[V] (fun p k : V ↦ internalSetSubstPackedAt s k p) :=
  Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (Language.DefinableFunction.const s) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.projection 0)

theorem IsInternalSetSubstSparseGraph.value_eq {s h p k : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ k = internalSetSubstPackedAt s k p := by
  apply hh.1.value_eq (fun p k ↦ internalSetSubstPackedAt s k p)
    (packed_reference_definable s) ?_ ?_ hp hk
  · intro p hp k _hk q l hRead
    exact internalSetSubstRead_rank_lt_of_hf (hh.2.1 p hp) hRead
  · intro p hp k hk hAgree
    exact internalSetSubstPackedAt_eq_of_read_agreement
      (hh.2.1 p hp) (hh.2.2 p hp k hk) hAgree

theorem IsInternalSetSubstSparseGraph.row_pair_eq {s h p k r y : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hpr : ⟨p, r⟩ₖ ∈ h) (hky : ⟨k, y⟩ₖ ∈ r) :
    y = internalSetSubstPackedAt s k p := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.1.mem_function hpr
  have hky' : ⟨k, y⟩ₖ ∈ h ‘ p := hr.symm ▸ hky
  exact (value_eq_of_kpair_mem (hh.1.2 p hp).1.mem_function hky').symm.trans
    (hh.value_eq hp (mem_domain_of_kpair_mem hky'))

theorem exists_hf_internalSetSubstSparseGraph {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetSubstSparseGraph s h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨k, internalSetSubstPackedAt s k p⟩ₖ ∈ r := by
  obtain ⟨D, hD, hDom, hpk⟩ := exists_hf_internalSetSubstDependencyDomain hp hk
  let G := fun p k : V ↦ internalSetSubstPackedAt s k p
  have hG := packed_reference_definable s
  let h := indexedLocalRecursionRestriction G hG D
  have hParts {q l : V} (hql : ⟨q, l⟩ₖ ∈ D) :
      q ∈ cumulativeHierarchy (ω : V) ∧ l ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hql)
  have hGraph : IsIndexedLocalRecursionGraph internalSetSubstRead (internalSetSubstStepAt s) h :=
    indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 (by
      intro q l hql h hAgree
      exact internalSetSubstPackedAt_eq_of_read_agreement (hParts hql).1 (hParts hql).2 hAgree)
  refine ⟨h, indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD
    (fun q l hql ↦ internalSetSubstPackedAt_mem_cumulativeHierarchy_omega
      hs (hParts hql).1 (hParts hql).2), ⟨hGraph, ?_, ?_⟩,
    indexedLocalRecursionRestriction_pair G hG hpk⟩
  · intro q hq
    have hqD : q ∈ domain D := by
      simpa only [h, indexedLocalRecursionRestriction_domain] using hq
    obtain ⟨l, hql⟩ := mem_domain_iff.mp hqD
    exact (hParts hql).1
  · intro q hq l hl
    have hqD : q ∈ domain D := by
      simpa only [h, indexedLocalRecursionRestriction_domain] using hq
    have hql : ⟨q, l⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
      (indexedLocalRecursionRestriction_row_domain G hG hqD ▸ hl)
    exact (hParts hql).2

/-- Exact HF certificate presentation of each requested output. This is
semantic sparse certification, not yet the full literal bounded checker. -/
theorem internalSetSubstPackedAt_eq_iff_hf_sparse_certificate {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (y : V) :
    y = internalSetSubstPackedAt s k p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetSubstSparseGraph s h ∧
        ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨k, y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetSubstSparseGraph hs hp hk
  · rintro ⟨h, _hHF, hh, r, hpr, hky⟩
    exact hh.row_pair_eq hpr hky
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- A literal bounded verifier for the unchanged native negation
computation on certified HF support. Root arguments are
y, p, U, A, B, f, c, D, E, g. No grammar or external standardness is assumed. -/
def boundedInternalSetNegWitness : Semisentence ℒₛₑₜ 10 :=
  boundedHFRecursionWitness boundedInternalSetNegStep boundedInternalSetNegSupport

theorem boundedInternalSetNegWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetNegWitness :=
  boundedHFRecursionWitness_membershipBounded boundedInternalSetNegStep_membershipBounded
    boundedInternalSetNegSupport_membershipBounded

/-- The new certificate graph deliberately has HF input domain. It does
not replace the original total negation operation on infinite raw sets.
Only its matrix, not its leading existential prefix, is bounded. -/
def internalSetNegCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfRecursionCertificateGraph boundedInternalSetNegStep boundedInternalSetNegSupport

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem boundedInternalSetNegWitness_sound {y p U A B f c D E g : V}
    (h : V ⊧/![y, p, U, A, B, f, c, D, E, g] boundedInternalSetNegWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p :=
  boundedHFRecursionWitness_sound boundedInternalSetNegStep boundedInternalSetNegSupport
    internalSetNegChild internalSetNegStep internalSetNegStep.definable
    (fun _ hp _ hChild ↦ internalSetNegChild_rank_lt_of_hf hp hChild)
    internalSetNegStep_isPredecessorLocal
    (fun U A B f p y _hUHF hU hAU hBU hSupport hf hp hy hStep ↦
      (eval_boundedInternalSetNegStep_iff U A B f p y hU hAU hBU hSupport hf hp hy).mp hStep) h

/-- Every native HF input, including malformed formulas or nonstandard
finite ranks, admits HF witnesses for the bounded negation checker. -/
theorem exists_hf_boundedInternalSetNegWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetNeg p, p, U, A, B, f, c, D, E, g] boundedInternalSetNegWitness := by
  apply exists_hf_boundedHFRecursionWitness boundedInternalSetNegStep boundedInternalSetNegSupport
    internalSetNegChild internalSetNegStep internalSetNegStep.definable
    (fun _ hx _ hChild ↦ internalSetNegChild_rank_lt_of_hf hx hChild)
    internalSetNegStep_isPredecessorLocal
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx)
    (7 : V) (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 7))
    (fun _ hn hSeed ↦ boundedInternalSetNegSupport_stage hn hSeed) ?_ hp
  intro U A B f x y _hUHF hU hAU hBU hSupport hf hLocal hx hy hxy
  apply (eval_boundedInternalSetNegStep_iff U A B f x y hU hAU hBU hSupport hf hx hy).mpr
  have hxDom : x ∈ domain f := mem_domain_of_kpair_mem hxy
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  refine ⟨(value_eq_of_kpair_mem hf hxy).symm.trans
    (value_eq_of_kpair_mem hf (hLocal.2.2 x hxDom)), ?_⟩
  intro q hChild
  exact hDomain ▸ hLocal.2.1 x hxDom q hChild

theorem internalSetNeg_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetNeg p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y, p, U, A, B, f, c, D, E, g] boundedInternalSetNegWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetNegWitness hp
  · rintro ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, h⟩
    exact (boundedInternalSetNegWitness_sound h).2

theorem eval_internalSetNeg_dfn_iff_hf_bounded_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetNeg.dfn ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y, p, U, A, B, f, c, D, E, g] boundedInternalSetNegWitness := by
  simpa using internalSetNeg_eq_iff_hf_bounded_certificate hp y

@[simp] theorem eval_internalSetNegCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetNegCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetNeg (e 1) := by
  rw [internalSetNegCertificateGraph, eval_hfRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U, A, B, f, c, D, E, g, h⟩
    exact boundedInternalSetNegWitness_sound h
  · rintro ⟨hp, hy⟩
    obtain ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, h⟩ :=
      exists_hf_boundedInternalSetNegWitness hp
    exact ⟨U, A, B, f, c, D, E, g, hy.symm ▸ h⟩

/-- This defines a relation with an explicit HF-domain conjunct, not a
new total function on all raw native sets. -/
instance internalSetNegCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p)
      via internalSetNegCertificateGraph :=
  ⟨eval_internalSetNegCertificateGraph_iff⟩

theorem eval_internalSetNegCertificateGraph_iff_original {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetNegCertificateGraph ↔ V ⊧/![y, p] internalSetNeg.dfn := by
  simp [hp]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSequentSequenceBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A native finite sequence of sequents, without checking its inference
rules. Its domain is an internal natural, not an external finite list. -/
def IsInternalSetSequentSequence {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧ ∀ Γ ∈ range d, IsInternalSetSequent Γ

/-- Arguments d,n,H,W. Both the domain n and range H are exact. All
actual labels share the existing bounded sequent certificate container W.
No axiom set or rule correctness is hidden in this skeleton. -/
def boundedInternalSetSequentSequenceWitness : Semisentence ℒₛₑₜ 4 :=
  boundedNaturalGraph #1 ⋏
    (boundedFunctionGraph #0 #1 #2 ⋏
      (boundedRangeGraph #2 #0 ⋏
        membershipBall #2 (boundedInternalSetSequentContainerWitness.subst ![#0, #4])))

theorem boundedInternalSetSequentSequenceWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentSequenceWitness :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.and (boundedRangeGraph_membershipBounded _ _)
        (.ball #2 (boundedInternalSetSequentContainerWitness_membershipBounded.subst _))))

/-- Arguments d,W. The two skeleton auxiliaries n,H and all sequent
auxiliaries are membership-bounded; W itself need not be HF or transitive. -/
def boundedInternalSetSequentSequenceContainerWitness : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2
    (boundedInternalSetSequentSequenceWitness.subst ![#2, #1, #0, #3]))

theorem boundedInternalSetSequentSequenceContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSequentSequenceContainerWitness :=
  .bex #1 (.bex #2 (boundedInternalSetSequentSequenceWitness_membershipBounded.subst _))

def internalSetSequentSequenceCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetSequentSequenceContainerWitness.subst ![#1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsInternalSetSequentSequence.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetSequentSequence := by
  unfold IsInternalSetSequentSequence
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef

theorem eval_boundedInternalSetSequentSequenceWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSequentSequenceWitness ↔
      e 1 ∈ (ω : V) ∧ e 0 ∈ e 2 ^ e 1 ∧ e 2 = range (e 0) ∧
        ∀ Γ ∈ e 2, V ⊧/![Γ, e 3] boundedInternalSetSequentContainerWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSequentSequenceWitness,
    eval_boundedNaturalGraph_iff, eval_boundedFunctionGraph_iff,
    eval_boundedRangeGraph_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetSequentSequenceContainerWitness_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetSequentSequenceContainerWitness ↔
      ∃ n ∈ e 1, ∃ H ∈ e 1,
        V ⊧/![e 0, n, H, e 1] boundedInternalSetSequentSequenceWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSequentSequenceContainerWitness]

theorem boundedInternalSetSequentSequenceWitness_mono_support {d n H W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![d, n, H, W] boundedInternalSetSequentSequenceWitness) :
    V ⊧/![d, n, H, D] boundedInternalSetSequentSequenceWitness := by
  obtain ⟨hn, hf, hH, hEach⟩ := (eval_boundedInternalSetSequentSequenceWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentSequenceWitness_iff _).mpr
    ⟨hn, hf, hH, fun Γ hΓ ↦ boundedInternalSetSequentContainerWitness_mono_support hWD (hEach Γ hΓ)⟩

theorem boundedInternalSetSequentSequenceContainerWitness_mono_support {d W D : V}
    (hWD : W ⊆ D)
    (h : V ⊧/![d, W] boundedInternalSetSequentSequenceContainerWitness) :
    V ⊧/![d, D] boundedInternalSetSequentSequenceContainerWitness := by
  obtain ⟨n, hn, H, hH, hBody⟩ :=
    (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mpr
    ⟨n, hWD _ hn, H, hWD _ hH, boundedInternalSetSequentSequenceWitness_mono_support hWD hBody⟩

theorem boundedInternalSetSequentSequenceWitness_sound {d n H W : V}
    (h : V ⊧/![d, n, H, W] boundedInternalSetSequentSequenceWitness) :
    IsInternalSetSequentSequence d := by
  obtain ⟨hn, hf, hH, hEach⟩ := (eval_boundedInternalSetSequentSequenceWitness_iff _).mp h
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf ▸ hn, ?_⟩
  intro Γ hΓ
  exact boundedInternalSetSequentContainerWitness_sound (hEach Γ (hH.symm ▸ hΓ))

theorem boundedInternalSetSequentSequenceContainerWitness_sound {d W : V}
    (h : V ⊧/![d, W] boundedInternalSetSequentSequenceContainerWitness) :
    IsInternalSetSequentSequence d := by
  obtain ⟨_n, _hn, _H, _hH, hBody⟩ :=
    (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mp h
  exact boundedInternalSetSequentSequenceWitness_sound hBody

theorem IsInternalSetSequentSequence.range_mem_cumulativeHierarchy_omega {d : V}
    (hd : IsInternalSetSequentSequence d) : range d ∈ cumulativeHierarchy (ω : V) :=
  (hd.1.range_isFinite (IsFinite.of_mem_ω hd.2.1)).mem_cumulativeHierarchy_omega
    (fun Γ hΓ ↦ (hd.2.2 Γ hΓ).mem_cumulativeHierarchy_omega)

theorem IsInternalSetSequentSequence.mem_cumulativeHierarchy_omega {d : V}
    (hd : IsInternalSetSequentSequence d) : d ∈ cumulativeHierarchy (ω : V) :=
  hd.1.mem_cumulativeHierarchy_of_domain_range isLimitOrdinal_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hd.2.1)
    hd.range_mem_cumulativeHierarchy_omega

private def sequentCertificateAccepted (Γ W : V) : Prop :=
  V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem sequentCertificateAccepted_definable :
    ℒₛₑₜ-relation[V] (sequentCertificateAccepted : V → V → Prop) :=
  (show ℒₛₑₜ-relation[V] sequentCertificateAccepted
      via boundedInternalSetSequentContainerWitness from
    ⟨fun e ↦ by
      have he : ![e 0, e 1] = e := by
        funext i
        exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i
      simp only [sequentCertificateAccepted, he]⟩).to_definable

/-- The common support is collected over the actual native finite range,
not over a meta-level list of proof lines or an external natural length. -/
theorem IsInternalSetSequentSequence.exists_hf_bounded_witness {d : V}
    (hd : IsInternalSetSequentSequence d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d, domain d, range d, W] boundedInternalSetSequentSequenceWitness := by
  obtain ⟨W, hW, hEach⟩ := exists_hf_common_support
    (sequentCertificateAccepted : V → V → Prop) sequentCertificateAccepted_definable
    (hd.1.range_isFinite (IsFinite.of_mem_ω hd.2.1))
    (by
      intro Γ _Γ C E hCE hAccept
      exact boundedInternalSetSequentContainerWitness_mono_support hCE hAccept)
    (by
      intro Γ hΓ
      exact (hd.2.2 Γ hΓ).exists_hf_bounded_certificate)
  exact ⟨W, hW, (eval_boundedInternalSetSequentSequenceWitness_iff _).mpr
    ⟨hd.2.1, hd.1.mem_function, rfl, hEach⟩⟩

theorem IsInternalSetSequentSequence.exists_hf_bounded_certificate {d : V}
    (hd : IsInternalSetSequentSequence d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d, W] boundedInternalSetSequentSequenceContainerWitness := by
  obtain ⟨C, hC, hAccept⟩ := hd.exists_hf_bounded_witness
  let W := insert (domain d) (insert (range d) C)
  have hCW : C ⊆ W := by
    intro x hx
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx)))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hd.2.1)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        hd.range_mem_cumulativeHierarchy_omega hC)
  exact ⟨W, hW, (eval_boundedInternalSetSequentSequenceContainerWitness_iff _).mpr
    ⟨domain d, mem_insert.mpr (.inl rfl),
      range d, mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))),
      boundedInternalSetSequentSequenceWitness_mono_support hCW hAccept⟩⟩

theorem isInternalSetSequentSequence_iff_hf_bounded_certificate {d : V} :
    IsInternalSetSequentSequence d ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d, W] boundedInternalSetSequentSequenceContainerWitness :=
  ⟨IsInternalSetSequentSequence.exists_hf_bounded_certificate,
    fun ⟨_W, _hW, hAccept⟩ ↦ boundedInternalSetSequentSequenceContainerWitness_sound hAccept⟩

@[simp] theorem eval_internalSetSequentSequenceCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSequentSequenceCertificateGraph ↔ IsInternalSetSequentSequence (e 0) := by
  have hEval : V ⊧/e internalSetSequentSequenceCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetSequentSequenceContainerWitness := by
    simp [internalSetSequentSequenceCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨_W, hAccept⟩
    exact boundedInternalSetSequentSequenceContainerWitness_sound hAccept
  · intro hd
    obtain ⟨W, _hW, hAccept⟩ := hd.exists_hf_bounded_certificate
    exact ⟨W, hAccept⟩

instance internalSetSequentSequenceCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequentSequence via internalSetSequentSequenceCertificateGraph :=
  ⟨eval_internalSetSequentSequenceCertificateGraph_iff⟩

theorem isInternalSetSequentSequence_empty : IsInternalSetSequentSequence (∅ : V) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_empty, zero_def] using (zero_mem_ω (V := V))
  · intro Γ hΓ
    exact (not_mem_empty (by simpa only [range_empty] using hΓ)).elim

/-- Every actual Tait derivation has this skeleton. The converse is not
claimed: this certificate intentionally does not check any inference rule. -/
theorem IsInternalSetTaitDerivation.sequentSequence {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsInternalSetSequentSequence d :=
  ⟨hd.isFunction, hd.domain_mem_omega, fun _Γ hΓ ↦ hd.sequents hΓ⟩

theorem IsInternalSetTaitDerivation.exists_hf_sequentSequence_certificate {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![d, W] boundedInternalSetSequentSequenceContainerWitness :=
  hd.sequentSequence.exists_hf_bounded_certificate
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundLiftBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- Literal bounded composition for the unchanged total bound lift.
The argument order is g, Y, m, b, D, T, n, s, z, a, N, U. All shift-map support
bounds remain explicit; no functionhood or grammar is assumed. -/
def boundedInternalSetBoundLiftWitness : Semisentence ℒₛₑₜ 12 :=
  boundedInternalSetShiftMapWitness.subst ![#7, #1, #2, #3, #4, #5, #6, #11] ⋏
    (boundedNumeralGraph 0 #8 ⋏
      (boundedKPairGraph #9 #8 #8 ⋏
        boundedAssignmentPrependWitness.subst ![#0, #5, #4, #9, #7, #10]))

theorem boundedInternalSetBoundLiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetBoundLiftWitness :=
  .and (boundedInternalSetShiftMapWitness_membershipBounded.subst _)
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedAssignmentPrependWitness_membershipBounded.subst _)))

/-- Eight unrestricted auxiliaries followed by the literal bounded
matrix. The whole existential graph is not asserted bounded. -/
def internalSetBoundLiftCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    boundedInternalSetBoundLiftWitness.subst ![#8, #9, #10, #11, #7, #6, #5, #4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exact total semantics, retaining the original intermediate values
and every supported raw lookup/shift bound. -/
@[simp] theorem eval_boundedInternalSetBoundLiftWitness_iff (e : Fin 12 → V) :
    V ⊧/e boundedInternalSetBoundLiftWitness ↔
      e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 11) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 11 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 11) ∧
            e 7 = internalSetShiftMap (e 1) (e 2) (e 3) ∧ e 8 = (0 : V) ∧
              e 9 = internalSetBvar (0 : V) ∧ e 10 = succ (e 4) ∧
                e 0 = internalSetBoundLift (e 1) (e 2) (e 3) := by
  have hRaw : V ⊧/e boundedInternalSetBoundLiftWitness ↔
      (e 4 = domain (e 3) ∧ e 6 = succ (e 2) ∧
        e 5 = internalSetTerms (e 1) (succ (e 2)) ∧ IsTransitive (e 11) ∧
          (∀ x ∈ e 4, (e 3) ‘ x ∈ e 11 ∧ internalSetTermShift ((e 3) ‘ x) ∈ e 11) ∧
            e 7 = internalSetShiftMap (e 1) (e 2) (e 3)) ∧
      e 8 = (0 : V) ∧ e 9 = ⟨e 8, e 8⟩ₖ ∧ e 10 = succ (e 4) ∧
        e 0 = assignmentPrepend (e 5) (e 4) (e 9) (e 7) := by
    simp [boundedInternalSetBoundLiftWitness, eval_boundedNumeralGraph_iff,
      eval_boundedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨⟨hD, hn, hT, hU, hBounds, hs⟩, hz, ha, hN, hg⟩
    have hA : e 9 = internalSetBvar (0 : V) := by
      simpa only [hz, internalSetBvar] using ha
    refine ⟨hD, hn, hT, hU, hBounds, hs, hz, hA, hN, ?_⟩
    simpa only [hD, hT, hA, hs, internalSetBoundLift] using hg
  · rintro ⟨hD, hn, hT, hU, hBounds, hs, hz, ha, hN, hg⟩
    refine ⟨⟨hD, hn, hT, hU, hBounds, hs⟩, hz, ?_, hN, ?_⟩
    · simpa only [hz, internalSetBvar] using ha
    · simpa only [hD, hT, ha, hs, internalSetBoundLift] using hg

theorem boundedInternalSetBoundLiftWitness_sound {g Y m b D T n s z a N U : V}
    (h : V ⊧/![g, Y, m, b, D, T, n, s, z, a, N, U] boundedInternalSetBoundLiftWitness) :
    g = internalSetBoundLift Y m b :=
  ((eval_boundedInternalSetBoundLiftWitness_iff _).mp h).2.2.2.2.2.2.2.2.2

theorem exists_boundedInternalSetBoundLiftWitness (Y m b : V) :
    ∃ D T n s z a N U,
      V ⊧/![internalSetBoundLift Y m b, Y, m, b, D, T, n, s, z, a, N, U]
        boundedInternalSetBoundLiftWitness := by
  obtain ⟨D, T, n, U, h⟩ := exists_boundedInternalSetShiftMapWitness Y m b
  obtain ⟨hD, hn, hT, hU, hBounds, _hs⟩ := (eval_boundedInternalSetShiftMapWitness_iff _).mp h
  exact ⟨D, T, n, internalSetShiftMap Y m b, (0 : V), internalSetBvar (0 : V), succ D, U,
    (eval_boundedInternalSetBoundLiftWitness_iff _).mpr
      ⟨hD, hn, hT, hU, hBounds, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem exists_hf_boundedInternalSetBoundLiftWitness {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
        ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
          ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetBoundLift Y m b, Y, m, b, D, T, n, s, z, a, N, U]
              boundedInternalSetBoundLiftWitness := by
  obtain ⟨D, hDHF, T, hTHF, n, hnHF, U, hUHF, h⟩ :=
    exists_hf_boundedInternalSetShiftMapWitness hY hm hb
  obtain ⟨hD, hn, hT, hU, hBounds, _hs⟩ := (eval_boundedInternalSetShiftMapWitness_iff _).mp h
  have hZero := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) 0)
  exact ⟨D, hDHF, T, hTHF, n, hnHF,
    internalSetShiftMap Y m b, internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm hb,
    (0 : V), hZero, internalSetBvar (0 : V), internalSetBvar_mem_cumulativeHierarchy_omega hZero,
    succ D, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hDHF hDHF, U, hUHF,
    (eval_boundedInternalSetBoundLiftWitness_iff _).mpr
      ⟨hD, hn, hT, hU, hBounds, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem internalSetBoundLift_eq_iff_bounded_certificate (Y m b g : V) :
    g = internalSetBoundLift Y m b ↔
      ∃ D T n s z a N U, V ⊧/![g, Y, m, b, D, T, n, s, z, a, N, U]
        boundedInternalSetBoundLiftWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetBoundLiftWitness Y m b
  · rintro ⟨D, T, n, s, z, a, N, U, h⟩
    exact boundedInternalSetBoundLiftWitness_sound h

theorem internalSetBoundLift_eq_iff_hf_bounded_certificate {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) (g : V) :
    g = internalSetBoundLift Y m b ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
          ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
              V ⊧/![g, Y, m, b, D, T, n, s, z, a, N, U] boundedInternalSetBoundLiftWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetBoundLiftWitness hY hm hb
  · rintro ⟨D, _hD, T, _hT, n, _hn, s, _hs, z, _hz, a, _ha, N, _hN, U, _hU, h⟩
    exact boundedInternalSetBoundLiftWitness_sound h

theorem eval_internalSetBoundLift_dfn_iff_bounded_certificate {g Y m b : V} :
    V ⊧/![g, Y, m, b] internalSetBoundLift.dfn ↔
      ∃ D T n s z a N U, V ⊧/![g, Y, m, b, D, T, n, s, z, a, N, U]
        boundedInternalSetBoundLiftWitness := by
  simpa using internalSetBoundLift_eq_iff_bounded_certificate Y m b g

theorem eval_internalSetBoundLift_dfn_iff_hf_bounded_certificate {g Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![g, Y, m, b] internalSetBoundLift.dfn ↔
      ∃ D ∈ cumulativeHierarchy (ω : V), ∃ T ∈ cumulativeHierarchy (ω : V),
        ∃ n ∈ cumulativeHierarchy (ω : V), ∃ s ∈ cumulativeHierarchy (ω : V),
          ∃ z ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ N ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
              V ⊧/![g, Y, m, b, D, T, n, s, z, a, N, U] boundedInternalSetBoundLiftWitness := by
  simpa using internalSetBoundLift_eq_iff_hf_bounded_certificate hY hm hb g

@[simp] theorem eval_internalSetBoundLiftCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetBoundLiftCertificateGraph ↔
      e 0 = internalSetBoundLift (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetBoundLiftCertificateGraph ↔
      ∃ D T n s z a N U, V ⊧/![e 0, e 1, e 2, e 3, D, T, n, s, z, a, N, U]
        boundedInternalSetBoundLiftWitness := by
    simp [internalSetBoundLiftCertificateGraph]
  rw [hEval]
  exact (internalSetBoundLift_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetBoundLiftCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetBoundLift via internalSetBoundLiftCertificateGraph :=
  ⟨eval_internalSetBoundLiftCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationContainerBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Output,input,common container. All eight auxiliaries of the unchanged
negation checker are membership-bounded by W; W need not be HF. -/
def boundedInternalSetNegContainerWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetNegWitness.subst ![#8, #9, #7, #6, #5, #4, #3, #2, #1, #0]))))))))

theorem boundedInternalSetNegContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetNegContainerWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetNegWitness_membershipBounded.subst _))))))))

/-- Only the outer support is an unrestricted existential; this defines
the old operation on HF inputs, not the total raw operation off that domain. -/
def internalSetNegContainerCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetNegContainerWitness.subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V]

theorem eval_boundedInternalSetNegContainerWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetNegContainerWitness ↔
      ∃ U ∈ e 2, ∃ A ∈ e 2, ∃ B ∈ e 2, ∃ f ∈ e 2,
        ∃ c ∈ e 2, ∃ D ∈ e 2, ∃ E ∈ e 2, ∃ g ∈ e 2,
          V ⊧/![e 0, e 1, U, A, B, f, c, D, E, g] boundedInternalSetNegWitness := by
  simp [-Defined.eval_iff, boundedInternalSetNegContainerWitness]

theorem boundedInternalSetNegContainerWitness_mono_support {y p W C : V}
    (hWC : W ⊆ C) (h : V ⊧/![y, p, W] boundedInternalSetNegContainerWitness) :
    V ⊧/![y, p, C] boundedInternalSetNegContainerWitness := by
  obtain ⟨U, hU, A, hA, B, hB, f, hf, c, hc, D, hD, E, hE, g, hg, hBody⟩ :=
    (eval_boundedInternalSetNegContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetNegContainerWitness_iff _).mpr
    ⟨U, hWC _ hU, A, hWC _ hA, B, hWC _ hB, f, hWC _ hf, c, hWC _ hc,
      D, hWC _ hD, E, hWC _ hE, g, hWC _ hg, hBody⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem boundedInternalSetNegContainerWitness_sound {y p W : V}
    (h : V ⊧/![y, p, W] boundedInternalSetNegContainerWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p := by
  obtain ⟨_U, _hU, _A, _hA, _B, _hB, _f, _hf, _c, _hc, _D, _hD, _E, _hE, _g, _hg, hBody⟩ :=
    (eval_boundedInternalSetNegContainerWitness_iff _).mp h
  exact boundedInternalSetNegWitness_sound hBody

/-- Eight actual HF auxiliaries fit in one HF support. This is independent
of any external standardness or formula-grammar assumption on the input. -/
theorem exists_hf_boundedInternalSetNegContainerWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetNeg p, p, W] boundedInternalSetNegContainerWitness := by
  obtain ⟨U, hU, A, hA, B, hB, f, hf, c, hc, D, hD, E, hE, g, hg, hAccept⟩ :=
    exists_hf_boundedInternalSetNegWitness hp
  let values : Fin 8 → V := ![U, A, B, f, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hU, hA, hB, hf, hc, hD, hE, hg, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 8) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨W, hW, (eval_boundedInternalSetNegContainerWitness_iff _).mpr
    ⟨U, hMem 0, A, hMem 1, B, hMem 2, f, hMem 3,
      c, hMem 4, D, hMem 5, E, hMem 6, g, hMem 7, hAccept⟩⟩

theorem internalSetNeg_eq_iff_hf_container_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    y = internalSetNeg p ↔ ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, p, W] boundedInternalSetNegContainerWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetNegContainerWitness hp
  · rintro ⟨_W, _hW, hAccept⟩
    exact (boundedInternalSetNegContainerWitness_sound hAccept).2

@[simp] theorem eval_internalSetNegContainerCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetNegContainerCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetNeg (e 1) := by
  have hEval : V ⊧/e internalSetNegContainerCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, W] boundedInternalSetNegContainerWitness := by
    simp [internalSetNegContainerCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨_W, hAccept⟩
    exact boundedInternalSetNegContainerWitness_sound hAccept
  · rintro ⟨hp, hy⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetNegContainerWitness hp
    exact ⟨W, hy.symm ▸ hAccept⟩

instance internalSetNegContainerCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetNeg p)
      via internalSetNegContainerCertificateGraph :=
  ⟨eval_internalSetNegContainerCertificateGraph_iff⟩

theorem eval_internalSetNegContainerCertificateGraph_iff_original {y p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetNegContainerCertificateGraph ↔ V ⊧/![y, p] internalSetNeg.dfn := by
  simp [hp]

theorem eval_internalSetNegContainerCertificateGraph_iff_eight_auxiliaries (e : Fin 2 → V) :
    V ⊧/e internalSetNegContainerCertificateGraph ↔ V ⊧/e internalSetNegCertificateGraph := by simp
end
end FFL.FirstOrder.SetTheory
