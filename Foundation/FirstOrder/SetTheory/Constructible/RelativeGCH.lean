module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.ExpandedLanguage
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.Relative
public import Foundation.FirstOrder.SetTheory.Constructible.TruthVerification

/-!
# Relative Constructibility Condensation and GCH in L[A]

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### RelativeConstructiblePi2Components -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Pure `ℒₛₑₜ` `Δ₀` Building Blocks for the `Π₂` Limit-Stage Characterization

Every formula defined in this file is strictly membership-bounded (`IsMembershipBounded`)
in the pure set language `ℒₛₑₜ`. They certify:
1. `boundedOmega`: `w = ω`;
2. `boundedFinitePowerStep` and `boundedCumulativeFiniteChain`: finite prefixes of `V_n`;
3. `boundedVOmega`: `U = V_ω`;
4. `boundedAllClosedFormulas`: `F = {⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}`;
5. `boundedFullAssignments`: `T = internalFiniteAssignments N`;
6. `boundedDefFromTruthFamily`: `D = {B ∈ definablePowerSet N | B ⊆ M}` extracted from a
   certified truth family `(F, U, T, W, H)` on `N`. -/

/-- Bounded characterization of `ω`: a nonempty limit ordinal all of whose members are
`0` or a successor. -/
def boundedOmega : Semisentence ℒₛₑₜ 1 :=
  IsOrdinal.dfn ⋏
    (membershipBex #0 ⊤ ⋏
      (membershipBall #0 (membershipBex #1 (boundedInsertGraph #0 #1 #1)) ⋏
        membershipBall #0 (boundedZeroOrSuccessorGraph #0)))

theorem boundedOmega_membershipBounded : IsMembershipBounded boundedOmega :=
  .and isOrdinal_membershipBounded
    (.and (.bex #0 .verum)
      (.and (.ball #0 (.bex #1 (boundedInsertGraph_membershipBounded _ _ _)))
        (.ball #0 (boundedZeroOrSuccessorGraph_membershipBounded #0))))

/-- Bounded characterization of `P = ℘ X` for internally finite `X`:
`∀ z ∈ P, z ⊆ X`, `∅ ∈ P`, and `∀ z ∈ P, ∀ a ∈ X, insert a z ∈ P`.
Argument order: `(P, X) = (#0, #1)`. -/
def boundedFinitePowerStep : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #3])) ⋏
    (membershipBex #0 (membershipBall #0 ⊥) ⋏
      membershipBall #0 (membershipBall #2 (membershipBex #2 (boundedInsertGraph #0 #1 #2))))

theorem boundedFinitePowerStep_membershipBounded :
    IsMembershipBounded boundedFinitePowerStep :=
  .and (.ball #0 (.ball #0 (.rel _ _)))
    (.and (.bex #0 (.ball #0 .falsum))
      (.ball #0 (.ball #2 (.bex #2 (boundedInsertGraph_membershipBounded _ _ _)))))

/-- Bounded check that `c ∈ R ^ m` with `m ∈ ω`, `0 ∈ m`, `c ‘ 0 = ∅`, and each
successor step satisfies `boundedFinitePowerStep`.
Argument order: `(m, R, c) = (#0, #1, #2)`. -/
def boundedCumulativeFiniteChain : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏
    (boundedFunctionGraph #2 #0 #1 ⋏
      (membershipBex #0 (boundedNumeralGraph 0 #0 ⋏
        membershipBex #2 (boundedNumeralGraph 0 #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
        membershipBall #0 (membershipBall #1 (membershipBall #3 (membershipBall #4
          ((boundedInsertGraph #2 #3 #3 ⋏
            (boundedPairMemGraph #6 #3 #1 ⋏ boundedPairMemGraph #6 #2 #0)) 🡒
              boundedFinitePowerStep.subst ![#0, #1]))))))

theorem boundedCumulativeFiniteChain_membershipBounded :
    IsMembershipBounded boundedCumulativeFiniteChain :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.and (.bex #0 (.and (boundedNumeralGraph_membershipBounded _ _)
          (.bex #2 (.and (boundedNumeralGraph_membershipBounded _ _)
            (boundedPairMemGraph_membershipBounded _ _ _)))))
        (.ball #0 (.ball #1 (.ball #3 (.ball #4
          ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
            (.and (boundedPairMemGraph_membershipBounded _ _ _)
              (boundedPairMemGraph_membershipBounded _ _ _))).imp
            (boundedFinitePowerStep_membershipBounded.subst _))))))))

/-- Bounded characterization of `U = V_ω` given `w = ω`.
Argument order: `(w, U) = (#0, #1)`. -/
def boundedVOmega : Semisentence ℒₛₑₜ 2 :=
  membershipBall #1
    (membershipBex #1 (membershipBex #3 (membershipBex #4 (membershipBex #2 (membershipBex #2
      (boundedCumulativeFiniteChain.subst ![#4, #3, #2] ⋏
        (boundedPairMemGraph #2 #1 #0 ⋏ .rel Language.Set.Rel.mem ![#5, #0]))))))) ⋏
  membershipBall #0
    (membershipBex #1 (membershipBex #3 (membershipBex #4 (membershipBex #1
      (boundedInsertGraph #3 #4 #4 ⋏
        (boundedCumulativeFiniteChain.subst ![#3, #2, #1] ⋏
          (boundedPairMemGraph #1 #4 #0 ⋏
            membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #7]))))))))

theorem boundedVOmega_membershipBounded : IsMembershipBounded boundedVOmega :=
  .and (.ball #1 (.bex #1 (.bex #3 (.bex #4 (.bex #2 (.bex #2
      (.and (boundedCumulativeFiniteChain_membershipBounded.subst _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _) (.rel _ _)))))))))
    (.ball #0 (.bex #1 (.bex #3 (.bex #4 (.bex #1
      (.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedCumulativeFiniteChain_membershipBounded.subst _)
          (.and (boundedPairMemGraph_membershipBounded _ _ _)
            (.ball #0 (.rel _ _))))))))))

/-- Bounded closure of `F` under atomic formulas (`polarity = 0` for `rel`, `1` for `nrel`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasAtomClosed (polarity : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #1
    ((boundedNumeralGraph 0 #0 ⋎ boundedNumeralGraph 1 #0) 🡒
      membershipBall #1 (membershipBall #2
        (membershipBex #5 (membershipBex #6 (membershipBex #7
          (boundedTaggedKPairGraph 0 #2 #4 ⋏
            (boundedTaggedKPairGraph 0 #1 #3 ⋏
              (boundedInternalSetAtomGraph polarity #0 #5 #2 #1 ⋏
                boundedPairMemGraph #9 #6 #0)))))))))

private theorem boundedAllClosedFormulasAtomClosed_bounded (polarity : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasAtomClosed polarity) :=
  .ball #0 (.ball #1
    ((IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _)).imp
      (.ball #1 (.ball #2 (.bex #5 (.bex #6 (.bex #7
        (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
          (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
            (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
              (boundedPairMemGraph_membershipBounded _ _ _)))))))))))

/-- Bounded closure of `F` under binary connectives (`tag = 4` for `and`, `5` for `or`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasBinaryClosed (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #2 (membershipBall #3
    ((boundedPairMemGraph #5 #2 #1 ⋏ boundedPairMemGraph #5 #2 #0) 🡒
      membershipBex #4
        (boundedInternalSetBinaryGraph tag #0 #2 #1 ⋏ boundedPairMemGraph #6 #3 #0))))

private theorem boundedAllClosedFormulasBinaryClosed_bounded (tag : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasBinaryClosed tag) :=
  .ball #0 (.ball #2 (.ball #3
    ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp
      (.bex #4 (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Bounded closure of `F` under quantifiers (`tag = 6` for `all`, `7` for `exs`).
Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulasUnaryClosed (tag : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0 (membershipBall #1 (membershipBall #3
    ((boundedInsertGraph #1 #2 #2 ⋏ boundedPairMemGraph #5 #1 #0) 🡒
      membershipBex #4
        (boundedTaggedKPairGraph tag #0 #1 ⋏ boundedPairMemGraph #6 #3 #0))))

private theorem boundedAllClosedFormulasUnaryClosed_bounded (tag : ℕ) :
    IsMembershipBounded (boundedAllClosedFormulasUnaryClosed tag) :=
  .ball #0 (.ball #1 (.ball #3
    ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp
      (.bex #4 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))))

/-- Bounded characterization of `F = {⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}` given
`w = ω` and `U = V_ω`. Argument order: `(w, U, F) = (#0, #1, #2)`. -/
def boundedAllClosedFormulas : Semisentence ℒₛₑₜ 3 :=
  membershipBex #1
    (boundedNumeralGraph 0 #0 ⋏ boundedInternalSetFormulaCertificate.subst ![#0, #3, #2]) ⋏
  (boundedAllClosedFormulasAtomClosed 0 ⋏
    (boundedAllClosedFormulasAtomClosed 1 ⋏
      (membershipBall #0 (membershipBex #2
        (boundedInternalSetVerumGraph #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
        (membershipBall #0 (membershipBex #2
          (boundedInternalSetFalsumGraph #0 ⋏ boundedPairMemGraph #4 #1 #0)) ⋏
          (boundedAllClosedFormulasBinaryClosed 4 ⋏
            (boundedAllClosedFormulasBinaryClosed 5 ⋏
              (boundedAllClosedFormulasUnaryClosed 6 ⋏
                boundedAllClosedFormulasUnaryClosed 7)))))))

theorem boundedAllClosedFormulas_membershipBounded :
    IsMembershipBounded boundedAllClosedFormulas :=
  .and (.bex #1 (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetFormulaCertificate_membershipBounded.subst _)))
    (.and (boundedAllClosedFormulasAtomClosed_bounded 0)
      (.and (boundedAllClosedFormulasAtomClosed_bounded 1)
        (.and (.ball #0 (.bex #2 (.and (boundedInternalSetVerumGraph_membershipBounded _)
            (boundedPairMemGraph_membershipBounded _ _ _))))
          (.and (.ball #0 (.bex #2 (.and (boundedInternalSetFalsumGraph_membershipBounded _)
              (boundedPairMemGraph_membershipBounded _ _ _))))
            (.and (boundedAllClosedFormulasBinaryClosed_bounded 4)
              (.and (boundedAllClosedFormulasBinaryClosed_bounded 5)
                (.and (boundedAllClosedFormulasUnaryClosed_bounded 6)
                  (boundedAllClosedFormulasUnaryClosed_bounded 7))))))))

/-- Bounded characterization of `T = internalFiniteAssignments N` given `w = ω`.
Argument order: `(w, N, T) = (#0, #1, #2)`. -/
def boundedFullAssignments : Semisentence ℒₛₑₜ 3 :=
  membershipBall #2 (membershipBex #1 (boundedFunctionGraph #1 #0 #3)) ⋏
    (membershipBex #2 (membershipBall #0 ⊥) ⋏
      membershipBall #0 (membershipBall #1 (membershipBall #4
        ((boundedInsertGraph #1 #2 #2 ⋏ boundedFunctionGraph #0 #2 #4) 🡒
          membershipBall #4 (membershipBex #6
            (boundedAssignmentPrependWitness.subst ![#0, #6, #4, #1, #2, #3]))))))

theorem boundedFullAssignments_membershipBounded :
    IsMembershipBounded boundedFullAssignments :=
  .and (.ball #2 (.bex #1 (boundedFunctionGraph_membershipBounded _ _ _)))
    (.and (.bex #2 (.ball #0 .falsum))
      (.ball #0 (.ball #1 (.ball #4
        ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedFunctionGraph_membershipBounded _ _ _)).imp
          (.ball #4 (.bex #6 (boundedAssignmentPrependWitness_membershipBounded.subst _))))))))

/-- Bounded check that for all `x ∈ N`, `x ∈ B ↔ ∃ w' ∈ S, w' = assignmentPrepend N n x v`.
Argument order: `(N, n, sn, v, S, B) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedSliceMatchesSet : Semisentence ℒₛₑₜ 6 :=
  membershipBall #0
    ((.rel Language.Set.Rel.mem ![#0, #6]) 🡘
      membershipBex #5 (boundedAssignmentPrependWitness.subst ![#0, #2, #3, #1, #5, #4]))

theorem boundedSliceMatchesSet_membershipBounded :
    IsMembershipBounded boundedSliceMatchesSet :=
  .ball #0 ((IsMembershipBounded.rel _ _).iff
    (.bex #5 (boundedAssignmentPrependWitness_membershipBounded.subst _)))

/-- Bounded check that every `x ∈ N` satisfying `(S, v)` belongs to `M`.
Argument order: `(N, n, sn, v, S, M) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedSliceSubsetCarrier : Semisentence ℒₛₑₜ 6 :=
  membershipBall #0
    (membershipBex #5 (boundedAssignmentPrependWitness.subst ![#0, #2, #3, #1, #5, #4]) 🡒
      .rel Language.Set.Rel.mem ![#0, #6])

theorem boundedSliceSubsetCarrier_membershipBounded :
    IsMembershipBounded boundedSliceSubsetCarrier :=
  .ball #0 ((IsMembershipBounded.bex #5
    (boundedAssignmentPrependWitness_membershipBounded.subst _)).imp (.rel _ _))

/-- Bounded extraction of `D = {B ∈ definablePowerSet N | B ⊆ M}` from a certified truth
family `(F, U, T, W, H)` on `N`.
Argument order: `(w, U, F, M, N, T, W, H, D) = (#0, #1, #2, #3, #4, #5, #6, #7, #8)`. -/
def boundedDefFromTruthFamily : Semisentence ℒₛₑₜ 9 :=
  membershipBall #8
    (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #5]) ⋏
      membershipBex #1 (membershipBex #2 (membershipBex #4 (membershipBex #10 (membershipBex #10
        (boundedInsertGraph #3 #4 #4 ⋏
          (boundedNativeAssignmentTruthLookup.subst ![#13, #8, #3, #2, #1] ⋏
            (boundedFunctionGraph #0 #4 #10 ⋏
              boundedSliceMatchesSet.subst ![#10, #4, #3, #0, #1, #5])))))))) ⋏
  membershipBall #0 (membershipBall #1 (membershipBall #3 (membershipBall #9 (membershipBall #9
    ((boundedInsertGraph #3 #4 #4 ⋏
      (boundedNativeAssignmentTruthLookup.subst ![#12, #7, #3, #2, #1] ⋏
        (boundedFunctionGraph #0 #4 #9 ⋏
          boundedSliceSubsetCarrier.subst ![#9, #4, #3, #0, #1, #8]))) 🡒
      membershipBex #13 (boundedSliceMatchesSet.subst ![#10, #5, #4, #1, #2, #0]))))))

theorem boundedDefFromTruthFamily_membershipBounded :
    IsMembershipBounded boundedDefFromTruthFamily :=
  .and (.ball #8 (.and (.ball #0 (.rel _ _))
      (.bex #1 (.bex #2 (.bex #4 (.bex #10 (.bex #10
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
            (.and (boundedFunctionGraph_membershipBounded _ _ _)
              (boundedSliceMatchesSet_membershipBounded.subst _)))))))))))
    (.ball #0 (.ball #1 (.ball #3 (.ball #9 (.ball #9
      ((IsMembershipBounded.and (boundedInsertGraph_membershipBounded _ _ _)
        (.and (boundedNativeAssignmentTruthLookup_membershipBounded.subst _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (boundedSliceSubsetCarrier_membershipBounded.subst _)))).imp
        (.bex #13 (boundedSliceMatchesSet_membershipBounded.subst _))))))))

/-! ### Soundness and Completeness of the Pure `ℒₛₑₜ` `Δ₀` Components -/

section Semantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Canonical finite cumulative chain `k ↦ V_k` on `m ∈ ω`. -/
noncomputable def cumulativeFiniteChain (m : V) : V :=
  classFunctionRestriction cumulativeHierarchy cumulativeHierarchy.definable m

/-- Canonical set of all closed internal set-language formulas
`{⟨n, p⟩ₖ | IsInternalSetFormula ∅ n p}`. -/
noncomputable def allClosedInternalFormulas (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : V :=
  sep ((ω : V) ×ˢ cumulativeHierarchy (ω : V))
    (fun z ↦ IsInternalSetFormula (∅ : V) (kpair.π₁ z) (kpair.π₂ z))
    (Language.DefinableRel₃.comp (P := IsInternalSetFormula)
      (Language.DefinableFunction.const (∅ : V))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0)))

@[simp] theorem mem_allClosedInternalFormulas {z : V} :
    z ∈ allClosedInternalFormulas V ↔
      ∃ n p : V, z = ⟨n, p⟩ₖ ∧ IsInternalSetFormula (∅ : V) n p := by
  rw [allClosedInternalFormulas, mem_sep_iff]
  constructor
  · rintro ⟨hz, hf⟩
    obtain ⟨n, _, p, _, rfl⟩ := mem_prod_iff.mp hz
    exact ⟨n, p, rfl, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hf⟩
  · rintro ⟨n, p, rfl, hf⟩
    exact ⟨kpair_mem_iff.mpr
      ⟨hf.context_mem_omega, hf.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)⟩,
      by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hf⟩

@[simp] theorem kpair_mem_allClosedInternalFormulas {n p : V} :
    (⟨n, p⟩ₖ : V) ∈ allClosedInternalFormulas V ↔ IsInternalSetFormula (∅ : V) n p := by
  rw [mem_allClosedInternalFormulas]
  constructor
  · rintro ⟨m, q, hEq, hf⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
    exact hf
  · exact fun hf ↦ ⟨n, p, rfl, hf⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem setStructure_rel_mem (a b : V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) Language.Set.Rel.mem ![a, b] ↔ a ∈ b := Iff.rfl

private theorem zero_mem_succ_of_mem_omega {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  let := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := n) with hLt | hEq | hGt
  · exact mem_succ_iff.mpr (Or.inr hLt)
  · exact hEq ▸ mem_succ_self (0 : V)
  · rw [zero_def] at hGt
    exact (not_mem_empty hGt).elim

theorem eval_boundedOmega_iff (w : V) :
    V ⊧/![w] boundedOmega ↔ w = (ω : V) := by
  have hRaw : V ⊧/![w] boundedOmega ↔
      IsOrdinal w ∧ (∃ z, z ∈ w) ∧ (∀ a ∈ w, ∃ b ∈ w, b = succ a) ∧
        (∀ a ∈ w, a = ∅ ∨ ∃ u ∈ a, a = succ u) := by
    simp [boundedOmega, eval_boundedInsertGraph_iff, eval_boundedZeroOrSuccessorGraph_iff,
      SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hOrd, ⟨z, hz⟩, hSucc, hNat⟩
    have hLimit : IsLimitOrdinal w := by
      refine ⟨hOrd, fun h0 ↦ not_mem_empty (h0 ▸ hz), ?_⟩
      intro a ha
      obtain ⟨b, hb, rfl⟩ := hSucc a ha
      exact hb
    apply subset_antisymm
    · intro a ha
      let := hOrd.of_mem ha
      rcases IsOrdinal.mem_trichotomy (α := a) (β := (ω : V)) with hLt | rfl | hGt
      · exact hLt
      · exfalso
        rcases hNat (ω : V) ha with h0 | ⟨u, hu, hEq⟩
        · exact not_mem_empty (h0 ▸ empty_mem_ω (V := V))
        · exact mem_irrefl (ω : V) (hEq ▸ ω_succ_closed hu)
      · exfalso
        have hωw : (ω : V) ∈ w := hOrd.transitive a ha (ω : V) hGt
        rcases hNat (ω : V) hωw with h0 | ⟨u, hu, hEq⟩
        · exact not_mem_empty (h0 ▸ empty_mem_ω (V := V))
        · exact mem_irrefl (ω : V) (hEq ▸ ω_succ_closed hu)
    · exact hLimit.omega_subset
  · rintro rfl
    refine ⟨IsOrdinal.ω, ⟨0, zero_mem_ω⟩, fun a ha ↦ ⟨succ a, ω_succ_closed ha, rfl⟩, ?_⟩
    intro a ha
    have hNatA := (eval_boundedNaturalGraph_iff (#0 : Semiterm ℒₛₑₜ Empty 1) ![a] Empty.elim).mpr ha
    have hZeroOrSucc : V ⊧/![a] (boundedZeroOrSuccessorGraph #0) := by
      simp only [boundedNaturalGraph, LogicalConnective.HomClass.map_and,
        LogicalConnective.Prop.and_eq] at hNatA
      exact hNatA.2.1
    exact (eval_boundedZeroOrSuccessorGraph_iff (#0 : Semiterm ℒₛₑₜ Empty 1)
      ![a] Empty.elim).mp hZeroOrSucc

theorem eval_boundedFinitePowerStep_iff (P X : V) :
    V ⊧/![P, X] boundedFinitePowerStep ↔
      (∀ z ∈ P, z ⊆ X) ∧ (∅ : V) ∈ P ∧ ∀ z ∈ P, ∀ a ∈ X, insert a z ∈ P := by
  have hRaw : V ⊧/![P, X] boundedFinitePowerStep ↔
      (∀ z ∈ P, ∀ y ∈ z, y ∈ X) ∧ (∃ e ∈ P, ∀ y ∈ e, False) ∧
        ∀ z ∈ P, ∀ a ∈ X, ∃ z' ∈ P, z' = insert a z := by
    simp [boundedFinitePowerStep, eval_boundedInsertGraph_iff, setStructure_rel_mem]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨e, heP, heEmpty⟩, hIns⟩
    have he0 : e = ∅ := isEmpty_iff_eq_empty.mp heEmpty
    exact ⟨hSub, he0 ▸ heP, fun z hz a ha ↦ by
      obtain ⟨z', hz'P, rfl⟩ := hIns z hz a ha; exact hz'P⟩
  · rintro ⟨hSub, hEmpty, hIns⟩
    exact ⟨hSub, ⟨∅, hEmpty, fun _ h ↦ not_mem_empty h⟩,
      fun z hz a ha ↦ ⟨insert a z, hIns z hz a ha, rfl⟩⟩

theorem boundedFinitePowerStep_eq_power_of_finite {P X : V} (hFin : IsFinite X)
    (h : V ⊧/![P, X] boundedFinitePowerStep) : P = ℘ X := by
  obtain ⟨hSub, hEmpty, hIns⟩ := (eval_boundedFinitePowerStep_iff P X).mp h
  apply mem_ext
  intro B
  rw [mem_power_iff]
  refine ⟨hSub B, fun hBX ↦ ?_⟩
  have hBFin : IsFinite B := IsFinite.of_subset hFin hBX
  have hAll : ∀ Z, IsFinite Z → Z ⊆ X → Z ∈ P := by
    intro Z hZ
    refine finiteSet_induction (P := fun Z ↦ Z ⊆ X → Z ∈ P) (by zdef) ?_ ?_ hZ
    · intro _; exact hEmpty
    · intro a Z ih hSubAZ
      exact hIns Z (ih (fun x hx ↦ hSubAZ x (mem_insert.mpr (Or.inr hx)))) a
        (hSubAZ a (mem_insert.mpr (Or.inl rfl)))
  exact hAll B hBFin hBX

private theorem eval_boundedCumulativeFiniteChain_iff (m R c : V) :
    V ⊧/![m, R, c] boundedCumulativeFiniteChain ↔
      m ∈ (ω : V) ∧ c ∈ R ^ m ∧
      (∃ z ∈ m, z = (0 : V) ∧ ∃ e ∈ R, e = (0 : V) ∧ ⟨z, e⟩ₖ ∈ c) ∧
      (∀ k ∈ m, ∀ sk ∈ m, ∀ X ∈ R, ∀ P ∈ R,
        (sk = succ k ∧ ⟨k, X⟩ₖ ∈ c ∧ ⟨sk, P⟩ₖ ∈ c) →
          V ⊧/![P, X] boundedFinitePowerStep) := by
  have hSub (k sk X P : V) :
      (fun i : Fin 2 ↦
        ![P, X, sk, k, m, R, c]
          (closedSetTermIndex ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 7) i))) = ![P, X] := by
    funext i; fin_cases i <;> rfl
  simp [boundedCumulativeFiniteChain, eval_boundedNaturalGraph_iff,
    eval_boundedNumeralGraph_iff, eval_boundedInsertGraph_iff, SetTheory.succ,
    Semiformula.eval_substs]

theorem boundedCumulativeFiniteChain_sound {m R c : V}
    (h : V ⊧/![m, R, c] boundedCumulativeFiniteChain) :
    m ∈ (ω : V) ∧ c ∈ R ^ m ∧ (0 : V) ∈ m ∧
      ∀ k ∈ m, value c k = cumulativeHierarchy k := by
  obtain ⟨hm, hc, ⟨_, hzM, rfl, _, _, rfl, hZeroRow⟩, hStep⟩ :=
    (eval_boundedCumulativeFiniteChain_iff m R c).mp h
  refine ⟨hm, hc, hzM, ?_⟩
  have hAll : ∀ k ∈ (ω : V), k ∈ m → value c k = cumulativeHierarchy k := by
    apply naturalNumber_induction
      (P := fun k ↦ k ∈ m → value c k = cumulativeHierarchy k) (by zdef)
    · intro _
      rw [value_eq_of_kpair_mem hc hZeroRow, cumulativeHierarchy_zero, zero_def]
    · intro k hk ih hskm
      have hkm : k ∈ m := (IsOrdinal.nat hm).transitive (succ k) hskm k (mem_succ_self k)
      have hPrev : value c k = cumulativeHierarchy k := ih hkm
      have hXkR : value c k ∈ R := range_subset_of_mem_function hc _ (value_mem_range hc hkm)
      have hPkR : value c (succ k) ∈ R :=
        range_subset_of_mem_function hc _ (value_mem_range hc hskm)
      have hRowK : ⟨k, value c k⟩ₖ ∈ c := by
        let := IsFunction.of_mem hc
        exact (IsFunction.value_eq_iff_kpair_mem
          ((domain_eq_of_mem_function hc).symm ▸ hkm)).mp rfl
      have hRowSK : ⟨succ k, value c (succ k)⟩ₖ ∈ c := by
        let := IsFunction.of_mem hc
        exact (IsFunction.value_eq_iff_kpair_mem
          ((domain_eq_of_mem_function hc).symm ▸ hskm)).mp rfl
      have hStepVal := hStep k hkm (succ k) hskm (value c k) hXkR (value c (succ k)) hPkR
        ⟨rfl, hRowK, hRowSK⟩
      rw [hPrev] at hStepVal
      rw [boundedFinitePowerStep_eq_power_of_finite (isFinite_cumulativeHierarchy_of_mem_omega hk)
        hStepVal, cumulativeHierarchy_succ (IsOrdinal.nat hk)]
  intro k hkm
  exact hAll k (IsOrdinal.ω.transitive m hm k hkm) hkm

theorem cumulativeFiniteChain_satisfies {m : V} (hm : m ∈ (ω : V)) (h0 : (0 : V) ∈ m) :
    V ⊧/![m, range (cumulativeFiniteChain m), cumulativeFiniteChain m]
      boundedCumulativeFiniteChain := by
  let c := cumulativeFiniteChain m
  let R := range c
  have hf : IsFunction c := classFunctionRestriction.isFunction _ _ _
  have hDom : domain c = m := domain_classFunctionRestriction _ _ _
  have hcMem : c ∈ R ^ m := by
    rw [← hDom]
    exact IsFunction.mem_function c
  have hZeroRow : ⟨(0 : V), (0 : V)⟩ₖ ∈ c :=
    kpair_mem_classFunctionRestriction.mpr ⟨h0, by rw [cumulativeHierarchy_zero, zero_def]⟩
  have hZeroR : (0 : V) ∈ R := mem_range_of_kpair_mem hZeroRow
  refine (eval_boundedCumulativeFiniteChain_iff m R c).mpr
    ⟨hm, hcMem, ⟨0, h0, rfl, 0, hZeroR, rfl, hZeroRow⟩, ?_⟩
  rintro k hkm sk _ X _ P _ ⟨rfl, hRowX, hRowP⟩
  have hkω : k ∈ (ω : V) := IsOrdinal.ω.transitive m hm k hkm
  have hX : X = cumulativeHierarchy k := (kpair_mem_classFunctionRestriction.mp hRowX).2
  have hP : P = cumulativeHierarchy (succ k) := (kpair_mem_classFunctionRestriction.mp hRowP).2
  rw [hX, hP, cumulativeHierarchy_succ (IsOrdinal.nat hkω)]
  apply (eval_boundedFinitePowerStep_iff _ _).mpr
  refine ⟨fun z hz ↦ mem_power_iff.mp hz, mem_power_iff.mpr (empty_subset _), ?_⟩
  intro z hz a ha
  apply mem_power_iff.mpr
  intro y hy
  rcases mem_insert.mp hy with rfl | hyz
  · exact ha
  · exact mem_power_iff.mp hz y hyz

theorem cumulativeFiniteChain_mem_vOmega {m : V} (hm : m ∈ (ω : V)) :
    cumulativeFiniteChain m ∈ cumulativeHierarchy (ω : V) ∧
      range (cumulativeFiniteChain m) ∈ cumulativeHierarchy (ω : V) := by
  have hFinM : IsFinite m := IsFinite.of_mem_ω hm
  have hSubR : range (cumulativeFiniteChain m) ⊆ cumulativeHierarchy (ω : V) := by
    intro Y hY
    obtain ⟨k, hk⟩ := mem_range_iff.mp hY
    obtain ⟨hkm, rfl⟩ := kpair_mem_classFunctionRestriction.mp hk
    have hkω := IsOrdinal.ω.transitive m hm k hkm
    apply (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
    refine ⟨succ k, ω_succ_closed hkω, ?_⟩
    rw [cumulativeHierarchy_succ (IsOrdinal.nat hkω)]
    exact mem_power_iff.mpr (subset_refl _)
  have hSubC : cumulativeFiniteChain m ⊆ cumulativeHierarchy (ω : V) := by
    intro p hp
    obtain ⟨k, hkm, rfl⟩ := mem_classFunctionRestriction.mp hp
    have hkω := IsOrdinal.ω.transitive m hm k hkm
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hkω)
      (hSubR _ (mem_range_of_kpair_mem (kpair_mem_classFunctionRestriction.mpr ⟨hkm, rfl⟩)))
  let : IsFunction (cumulativeFiniteChain m) := classFunctionRestriction.isFunction _ _ _
  have hFinC : IsFinite (cumulativeFiniteChain m) :=
    IsFunction.finite_of_finite_domain (by simpa [cumulativeFiniteChain] using hFinM)
  have hFinR : IsFinite (range (cumulativeFiniteChain m)) :=
    (classFunctionRestriction.isFunction _ _ _).range_isFinite
      (by simpa [cumulativeFiniteChain] using hFinM)
  have hClosed := constructibleHierarchy_limit_godelClosed (isLimitOrdinal_omega (V := V))
  have hEmpty : (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  rw [constructibleHierarchy_omega_eq_cumulativeHierarchy] at hClosed
  exact ⟨hClosed.finite_subset_mem hEmpty hFinC hSubC,
    hClosed.finite_subset_mem hEmpty hFinR hSubR⟩

theorem eval_boundedVOmega_iff (U : V) :
    V ⊧/![(ω : V), U] boundedVOmega ↔ U = cumulativeHierarchy (ω : V) := by
  have hRaw : V ⊧/![(ω : V), U] boundedVOmega ↔
      (∀ x ∈ U, ∃ m ∈ (ω : V), ∃ R ∈ U, ∃ c ∈ U, ∃ n ∈ m, ∃ X ∈ R,
        V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧ ⟨n, X⟩ₖ ∈ c ∧ x ∈ X) ∧
      (∀ n ∈ (ω : V), ∃ m ∈ (ω : V), ∃ R ∈ U, ∃ c ∈ U, ∃ X ∈ R,
        m = succ n ∧ V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧ ⟨n, X⟩ₖ ∈ c ∧ X ⊆ U) := by
    have hSub1 (x m R c n X : V) :
        (fun i : Fin 3 ↦
          ![X, n, c, R, m, x, (ω : V), U]
            (closedSetTermIndex ((![#4, #3, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 8) i))) = ![m, R,
              c] := by
      funext i; fin_cases i <;> rfl
    have hSub2 (n m R c X : V) :
        (fun i : Fin 3 ↦
          ![X, c, R, m, n, (ω : V), U]
            (closedSetTermIndex ((![#3, #2, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 7) i))) = ![m, R,
              c] := by
      funext i; fin_cases i <;> rfl
    simp [boundedVOmega, eval_boundedInsertGraph_iff, setStructure_rel_mem, SetTheory.succ,
      Semiformula.eval_substs, subset_def]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, hSup⟩
    apply subset_antisymm
    · intro x hx
      obtain ⟨m, hm, R, _, c, _, n, hnm, X, _, hChain, hRow, hxX⟩ := hSub x hx
      obtain ⟨_, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
      have hXEq : X = cumulativeHierarchy n :=
        (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
      exact (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
        ⟨n, IsOrdinal.ω.transitive m hm n hnm, hXEq ▸ hxX⟩
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      obtain ⟨m, _, R, _, c, _, X, _, rfl, hChain, hRow, hXU⟩ := hSup n hn
      obtain ⟨_, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
      have hXEq : X = cumulativeHierarchy n :=
        (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n (mem_succ_self n))
      exact hXU x (hXEq.symm ▸ hxn)
  · rintro rfl
    constructor
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
      let m := succ n
      have hm : m ∈ (ω : V) := ω_succ_closed hn
      have h0m : (0 : V) ∈ m := zero_mem_succ_of_mem_omega hn
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_self n, rfl⟩
      exact ⟨m, hm, range (cumulativeFiniteChain m), hRHF, cumulativeFiniteChain m, hcHF,
        n, mem_succ_self n, cumulativeHierarchy n, mem_range_of_kpair_mem hRow,
        cumulativeFiniteChain_satisfies hm h0m, hRow, hxn⟩
    · intro n hn
      let m := succ n
      have hm : m ∈ (ω : V) := ω_succ_closed hn
      have h0m : (0 : V) ∈ m := zero_mem_succ_of_mem_omega hn
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_self n, rfl⟩
      exact ⟨m, hm, range (cumulativeFiniteChain m), hRHF, cumulativeFiniteChain m, hcHF,
        cumulativeHierarchy n, mem_range_of_kpair_mem hRow, rfl,
        cumulativeFiniteChain_satisfies hm h0m, hRow,
        cumulativeHierarchy_mono (IsOrdinal.nat hn) IsOrdinal.ω (IsOrdinal.ω.transitive n hn)⟩

theorem eval_boundedAllClosedFormulas_iff (F : V) :
    V ⊧/![(ω : V), cumulativeHierarchy (ω : V), F] boundedAllClosedFormulas ↔
      F = allClosedInternalFormulas V := by
  let U := cumulativeHierarchy (ω : V)
  have hTwo (r : V) : (r = (0 : V) ∨ r = (1 : V)) ↔ r ∈ (2 : V) := by
    simp [two_def, one_def, zero_def, mem_insert, mem_singleton_iff]
  have hRaw : V ⊧/![(ω : V), U, F] boundedAllClosedFormulas ↔
      (∃ e ∈ U, e = (0 : V) ∧ IsSupportedInternalSetFormulaCertificate e F U) ∧
      (∀ n ∈ (ω : V), ∀ r ∈ (ω : V), (r = (0 : V) ∨ r = (1 : V)) → ∀ i ∈ n, ∀ j ∈ n,
        ∃ t ∈ U, ∃ u ∈ U, ∃ p ∈ U,
          t = internalSetBvar i ∧ u = internalSetBvar j ∧
          p = internalSetRel r t u ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ r ∈ (ω : V), (r = (0 : V) ∨ r = (1 : V)) → ∀ i ∈ n, ∀ j ∈ n,
        ∃ t ∈ U, ∃ u ∈ U, ∃ p ∈ U,
          t = internalSetBvar i ∧ u = internalSetBvar j ∧
          p = internalSetNRel r t u ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∃ p ∈ U, p = internalSetVerum ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∃ p ∈ U, p = internalSetFalsum ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ a ∈ U, ∀ b ∈ U, ⟨n, a⟩ₖ ∈ F → ⟨n, b⟩ₖ ∈ F →
        ∃ p ∈ U, p = internalSetAnd a b ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ a ∈ U, ∀ b ∈ U, ⟨n, a⟩ₖ ∈ F → ⟨n, b⟩ₖ ∈ F →
        ∃ p ∈ U, p = internalSetOr a b ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ a ∈ U, (sn = succ n ∧ ⟨sn, a⟩ₖ ∈ F) →
        ∃ p ∈ U, p = internalSetAll a ∧ ⟨n, p⟩ₖ ∈ F) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ a ∈ U, (sn = succ n ∧ ⟨sn, a⟩ₖ ∈ F) →
        ∃ p ∈ U, p = internalSetExs a ∧ ⟨n, p⟩ₖ ∈ F) := by
    simp [boundedAllClosedFormulas, boundedAllClosedFormulasAtomClosed,
      boundedAllClosedFormulasBinaryClosed, boundedAllClosedFormulasUnaryClosed,
      eval_boundedNumeralGraph_iff, eval_boundedTaggedKPairGraph_iff,
      eval_boundedInternalSetAtomGraph_iff, eval_boundedInternalSetBinaryGraph_iff,
      eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff,
      eval_boundedInsertGraph_iff, Semiformula.eval_substs, closedSetTermIndex,
      SetTheory.succ, internalSetBvar, internalSetRel, internalSetNRel,
      internalSetAnd, internalSetOr, internalSetAll, internalSetExs, U]
  rw [hRaw]
  constructor
  · rintro ⟨⟨e, _, rfl, hCert⟩, hRel, hNRel, hVer, hFal, hAnd, hOr, hAll, hExs⟩
    rw [zero_def] at hCert
    apply subset_antisymm
    · intro z hz
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert z hz
      exact kpair_mem_allClosedInternalFormulas.mpr (hCert.forget.formula hz)
    · intro z hz
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
      refine hp.induction (fun n p ↦ (⟨n, p⟩ₖ : V) ∈ F) (by zdef)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro n r t u hn hr ht hu
        rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨_, h, _⟩
        · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨_, h, _⟩
          · have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive 2 (ofNat_mem_ω 2) r hr
            obtain ⟨_, _, _, _, _, _, htEq, huEq, hpEq, hMem⟩ :=
              hRel n hn r hrω ((hTwo r).mpr hr) i hi j hj
            rw [htEq, huEq] at hpEq
            exact hpEq ▸ hMem
          · exact (not_mem_empty h).elim
        · exact (not_mem_empty h).elim
      · intro n r t u hn hr ht hu
        rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨_, h, _⟩
        · rcases hu.2 with ⟨j, hj, rfl⟩ | ⟨_, h, _⟩
          · have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive 2 (ofNat_mem_ω 2) r hr
            obtain ⟨_, _, _, _, _, _, htEq, huEq, hpEq, hMem⟩ :=
              hNRel n hn r hrω ((hTwo r).mpr hr) i hi j hj
            rw [htEq, huEq] at hpEq
            exact hpEq ▸ hMem
          · exact (not_mem_empty h).elim
        · exact (not_mem_empty h).elim
      · intro n hn
        obtain ⟨_, _, hpEq, hMem⟩ := hVer n hn
        exact hpEq ▸ hMem
      · intro n hn
        obtain ⟨_, _, hpEq, hMem⟩ := hFal n hn
        exact hpEq ▸ hMem
      · intro n a b ha hb iha ihb
        obtain ⟨_, _, hpEq, hMem⟩ := hAnd n ha.context_mem_omega
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
          b (hb.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) iha ihb
        exact hpEq ▸ hMem
      · intro n a b ha hb iha ihb
        obtain ⟨_, _, hpEq, hMem⟩ := hOr n ha.context_mem_omega
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
          b (hb.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) iha ihb
        exact hpEq ▸ hMem
      · intro n a hn ha iha
        obtain ⟨_, _, hpEq, hMem⟩ := hAll n hn (succ n) (ω_succ_closed hn)
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) ⟨rfl, iha⟩
        exact hpEq ▸ hMem
      · intro n a hn ha iha
        obtain ⟨_, _, hpEq, hMem⟩ := hExs n hn (succ n) (ω_succ_closed hn)
          a (ha.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)) ⟨rfl, iha⟩
        exact hpEq ▸ hMem
  · rintro rfl
    have hCert : IsSupportedInternalSetFormulaCertificate (∅ : V) (allClosedInternalFormulas V) U
      := by
      intro z hz
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
      have hnU : n ∈ U := mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega
      have hpU : p ∈ U := hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)
      refine ⟨n, hnU, p, hpU, rfl, hp.context_mem_omega, ?_⟩
      obtain ⟨C, hCHF, U', hU'HF, hWit⟩ :=
        hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
      obtain ⟨hSC, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWit
      have hU'Sub : U' ⊆ U :=
        isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive U' hU'HF
      have hCSub : C ⊆ allClosedInternalFormulas V := fun w hw ↦ by
        obtain ⟨m, _, q, _, rfl, _⟩ := hSC w hw
        exact kpair_mem_allClosedInternalFormulas.mpr (hSC.forget.formula hw)
      obtain ⟨m, _, q, _, hEq, hClause⟩ := hSC _ hRoot
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      exact (hClause.mono hCSub hU'Sub).2
    refine ⟨⟨0, by simpa [zero_def] using isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        rfl, by simpa [zero_def] using hCert⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n hn r _ hr i hi j hj
      have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
      have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hj⟩
      have hp : IsInternalSetFormula (∅ : V) n
          (internalSetRel r (internalSetBvar i) (internalSetBvar j)) :=
        isInternalSetFormula_rel_iff.mpr ⟨hn, (hTwo r).mp hr, ht, hu⟩
      exact ⟨internalSetBvar i,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi)),
        internalSetBvar j,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn j hj)),
        internalSetRel r (internalSetBvar i) (internalSetBvar j),
        hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, rfl, rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn r _ hr i hi j hj
      have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
      have hu : IsInternalSetTerm (∅ : V) n (internalSetBvar j) :=
        isInternalSetTerm_bvar_iff.mpr ⟨hn, hj⟩
      have hp : IsInternalSetFormula (∅ : V) n
          (internalSetNRel r (internalSetBvar i) (internalSetBvar j)) :=
        isInternalSetFormula_nrel_iff.mpr ⟨hn, (hTwo r).mp hr, ht, hu⟩
      exact ⟨internalSetBvar i,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn i hi)),
        internalSetBvar j,
        isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n hn j hj)),
        internalSetNRel r (internalSetBvar i) (internalSetBvar j),
        hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, rfl, rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn
      have hp : IsInternalSetFormula (∅ : V) n internalSetVerum :=
        isInternalSetFormula_verum_iff.mpr hn
      exact ⟨internalSetVerum, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n hn
      have hp : IsInternalSetFormula (∅ : V) n internalSetFalsum :=
        isInternalSetFormula_falsum_iff.mpr hn
      exact ⟨internalSetFalsum, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n _ a _ b _ ha hb
      have hp := isInternalSetFormula_and_iff.mpr
        ⟨kpair_mem_allClosedInternalFormulas.mp ha, kpair_mem_allClosedInternalFormulas.mp hb⟩
      exact ⟨internalSetAnd a b, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · intro n _ a _ b _ ha hb
      have hp := isInternalSetFormula_or_iff.mpr
        ⟨kpair_mem_allClosedInternalFormulas.mp ha, kpair_mem_allClosedInternalFormulas.mp hb⟩
      exact ⟨internalSetOr a b, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · rintro n hn sn _ a _ ⟨rfl, ha⟩
      have hp := isInternalSetFormula_all_iff.mpr ⟨hn, kpair_mem_allClosedInternalFormulas.mp ha⟩
      exact ⟨internalSetAll a, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩
    · rintro n hn sn _ a _ ⟨rfl, ha⟩
      have hp := isInternalSetFormula_exs_iff.mpr ⟨hn, kpair_mem_allClosedInternalFormulas.mp ha⟩
      exact ⟨internalSetExs a, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        rfl, kpair_mem_allClosedInternalFormulas.mpr hp⟩

theorem eval_boundedFullAssignments_iff (N T : V) :
    V ⊧/![(ω : V), N, T] boundedFullAssignments ↔ T = internalFiniteAssignments N := by
  have hRaw : V ⊧/![(ω : V), N, T] boundedFullAssignments ↔
      (∀ v ∈ T, ∃ n ∈ (ω : V), v ∈ N ^ n) ∧
      (∃ e ∈ T, ∀ y ∈ e, False) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ v ∈ T,
        (sn = succ n ∧ v ∈ N ^ n) →
          ∀ x ∈ N, ∃ w' ∈ T, sn = succ n ∧ w' = assignmentPrepend N n x v) := by
    simp [boundedFullAssignments, eval_boundedInsertGraph_iff, SetTheory.succ,
      Semiformula.eval_substs, closedSetTermIndex]
  rw [hRaw]
  constructor
  · rintro ⟨hSub, ⟨e, heT, heEmpty⟩, hStep⟩
    have hEmptyT : (∅ : V) ∈ T := isEmpty_iff_eq_empty.mp heEmpty ▸ heT
    apply subset_antisymm
    · intro v hv
      obtain ⟨n, hn, hvn⟩ := hSub v hv
      exact (mem_internalFiniteAssignments_iff_exists).mpr ⟨n, hn, hvn⟩
    · intro v hv
      obtain ⟨n, hn, hvn⟩ := mem_internalFiniteAssignments_iff_exists.mp hv
      have hAll : ∀ n ∈ (ω : V), ∀ v, v ∈ N ^ n → v ∈ T := by
        apply naturalNumber_induction (P := fun n ↦ ∀ v, v ∈ N ^ n → v ∈ T) (by zdef)
        · intro v hv0
          have hvEmpty : v = ∅ := by
            apply mem_ext; intro p
            refine ⟨fun hp ↦ ?_, fun hp ↦ (not_mem_empty hp).elim⟩
            obtain ⟨a, ha0, _, _, _⟩ := mem_prod_iff.mp ((mem_function_iff.mp hv0).1 p hp)
            rw [zero_def] at ha0
            exact (not_mem_empty ha0).elim
          exact hvEmpty ▸ hEmptyT
        · intro k hk ih w hw
          have h0k : (0 : V) ∈ succ k := zero_mem_succ_of_mem_omega hk
          have hxN : value w (0 : V) ∈ N :=
            range_subset_of_mem_function hw _ (value_mem_range hw h0k)
          have hDef : ℒₛₑₜ-function₁[V] (fun j ↦ value w (succ j)) := by zdef
          let v := graphOfDefinable k N (fun j ↦ value w (succ j)) hDef
          have hvMem : v ∈ N ^ k := graphOfDefinable_mem_function hDef (by
              intro j hj
              have hjω := IsOrdinal.ω.transitive k hk j hj
              let := IsOrdinal.nat (ω_succ_closed hjω)
              let := IsOrdinal.nat hk
              have hsj : succ j ∈ succ k := by
                rcases IsOrdinal.mem_trichotomy (α := succ j) (β := k) with hLt | hEq | hGt
                · exact mem_succ_iff.mpr (Or.inr hLt)
                · exact mem_succ_iff.mpr (Or.inl hEq)
                · exfalso
                  rcases mem_succ_iff.mp hGt with hEq | hkj
                  · exact mem_irrefl j (hEq ▸ hj)
                  · exact mem_irrefl k ((IsOrdinal.nat hk).transitive j hj k hkj)
              exact range_subset_of_mem_function hw _ (value_mem_range hw hsj))
          have hGraph (j : V) (hj : j ∈ k) (y : V) : ⟨j, y⟩ₖ ∈ v ↔ y = value w (succ j) := by
            rw [kpair_mem_graphOfDefinable_iff]
            exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hj, h ▸ range_subset_of_mem_function hw _
              (value_mem_range hw (by
                have hjω := IsOrdinal.ω.transitive k hk j hj
                let := IsOrdinal.nat (ω_succ_closed hjω)
                let := IsOrdinal.nat hk
                rcases IsOrdinal.mem_trichotomy (α := succ j) (β := k) with hLt | hEq | hGt
                · exact mem_succ_iff.mpr (Or.inr hLt)
                · exact mem_succ_iff.mpr (Or.inl hEq)
                · exfalso
                  rcases mem_succ_iff.mp hGt with hEq | hkj
                  · exact mem_irrefl j (hEq ▸ hj)
                  · exact mem_irrefl k ((IsOrdinal.nat hk).transitive j hj k hkj))), h⟩⟩
          have hvT : v ∈ T := ih v hvMem
          obtain ⟨w', hw'T, _, rfl⟩ := hStep k hk (succ k) (ω_succ_closed hk) v hvT
            ⟨rfl, hvMem⟩ (value w (0 : V)) hxN
          have hEq : w = assignmentPrepend N k (value w (0 : V)) v := by
            have hvAss : IsInternalAssignment N k v := ⟨hk, hvMem⟩
            have hP := (hvAss.prepend hxN).2
            apply function_ext hw hP
            intro i hi y _ hiy
            have hValEq : value w i = value (assignmentPrepend N k (value w (0 : V)) v) i := by
              rcases internalAssignmentIndex_cases hk hi with rfl | ⟨j, hj, rfl⟩
              · exact (assignmentPrepend_zero hvAss hxN).symm
              · rw [assignmentPrepend_succ hvAss hxN hj]
                exact (value_eq_of_kpair_mem hvMem ((hGraph j hj _).mpr rfl)).symm
            let := IsFunction.of_mem hP
            apply (IsFunction.value_eq_iff_kpair_mem
              ((domain_eq_of_mem_function hP).symm ▸ hi)).mp
            exact hValEq.symm.trans (value_eq_of_kpair_mem hw hiy)
          exact hEq ▸ hw'T
      exact hAll n hn v hvn
  · rintro rfl
    refine ⟨fun v hv ↦ mem_internalFiniteAssignments_iff_exists.mp hv,
      ⟨∅, (IsInternalAssignment.empty N).mem_internalFiniteAssignments,
        fun _ h ↦ not_mem_empty h⟩, ?_⟩
    rintro n hn sn _ v _ ⟨rfl, hvn⟩ x hx
    exact ⟨assignmentPrepend N n x v,
      (IsInternalAssignment.prepend (show IsInternalAssignment N n v from ⟨hn,
        hvn⟩) hx).mem_internalFiniteAssignments,
      rfl, rfl⟩

theorem eval_boundedDefFromTruthFamily_iff {M N W H D : V}
    (hMN : M ⊆ N)
    (hH : H = nativeAssignmentTruthFamily N (allClosedInternalFormulas V))
    (hW : W = range H) :
    V ⊧/![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        M, N, internalFiniteAssignments N, W, H, D] boundedDefFromTruthFamily ↔
      ∀ B : V, B ∈ D ↔ B ∈ definablePowerSet N ∧ B ⊆ M := by
  let U := cumulativeHierarchy (ω : V)
  let F := allClosedInternalFormulas V
  let T := internalFiniteAssignments N
  have hLookup (sn p S : V) :
      NativeAssignmentTruthLookup H F sn p S ↔
        IsInternalSetFormula (∅ : V) sn p ∧ S = nativeAssignmentTruthSlice N sn p := by
    simp only [NativeAssignmentTruthLookup, hH, kpair_mem_nativeAssignmentTruthFamily,
      kpair_mem_allClosedInternalFormulas, kpair.π₁_kpair, kpair.π₂_kpair, and_self_left, F]
  have hMatch (n p v S B : V) (hn : n ∈ (ω : V)) (hv : v ∈ N ^ n)
      (hS : S = nativeAssignmentTruthSlice N (succ n) p) :
      V ⊧/![N, n, succ n, v, S, B] boundedSliceMatchesSet ↔
        ∀ x ∈ N, x ∈ B ↔ InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p := by
    simp only [boundedSliceMatchesSet, eval_membershipBall, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.iff_eq, eval_membershipBex, Semiformula.eval_substs,
      eval_boundedAssignmentPrependWitness_iff, Semiformula.eval_rel₂, setStructure_rel_mem,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    apply forall₂_congr
    intro x hx
    change (x ∈ B ↔ ∃ w' ∈ S, (succ n = succ n ∧ w' = assignmentPrepend N n x v)) ↔ _
    rw [hS]
    constructor
    · intro h
      refine h.trans ⟨?_, ?_⟩
      · rintro ⟨_, hw'S, _, rfl⟩
        exact (mem_nativeAssignmentTruthSlice.mp hw'S).2
      · intro hEval
        exact ⟨assignmentPrepend N n x v,
          mem_nativeAssignmentTruthSlice.mpr
            ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
    · intro h
      refine h.trans ⟨?_, ?_⟩
      · intro hEval
        exact ⟨assignmentPrepend N n x v,
          mem_nativeAssignmentTruthSlice.mpr
            ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
      · rintro ⟨_, hw'S, _, rfl⟩
        exact (mem_nativeAssignmentTruthSlice.mp hw'S).2
  have hSubC (n p v S : V) (hn : n ∈ (ω : V)) (hv : v ∈ N ^ n)
      (hS : S = nativeAssignmentTruthSlice N (succ n) p) :
      V ⊧/![N, n, succ n, v, S, M] boundedSliceSubsetCarrier ↔
        ∀ x ∈ N, InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p → x ∈ M := by
    simp only [boundedSliceSubsetCarrier, eval_membershipBall, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, eval_membershipBex, Semiformula.eval_substs,
      eval_boundedAssignmentPrependWitness_iff, Semiformula.eval_rel₂, setStructure_rel_mem,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    apply forall₂_congr
    intro x hx
    change ((∃ w' ∈ S, (succ n = succ n ∧ w' = assignmentPrepend N n x v)) → x ∈ M) ↔ _
    rw [hS]
    constructor
    · intro h hEval
      exact h ⟨assignmentPrepend N n x v,
        mem_nativeAssignmentTruthSlice.mpr
          ⟨(show IsInternalAssignment N n v from ⟨hn, hv⟩).prepend hx, hEval⟩, rfl, rfl⟩
    · rintro h ⟨_, hw'S, _, rfl⟩
      exact h (mem_nativeAssignmentTruthSlice.mp hw'S).2
  have hRaw : V ⊧/![(ω : V), U, F, M, N, T, W, H, D] boundedDefFromTruthFamily ↔
      (∀ B ∈ D, B ⊆ M ∧ ∃ n ∈ (ω : V), ∃ sn ∈ (ω : V), ∃ p ∈ U, ∃ S ∈ W, ∃ v ∈ T,
        sn = succ n ∧ NativeAssignmentTruthLookup H F sn p S ∧ v ∈ N ^ n ∧
        V ⊧/![N, n, sn, v, S, B] boundedSliceMatchesSet) ∧
      (∀ n ∈ (ω : V), ∀ sn ∈ (ω : V), ∀ p ∈ U, ∀ S ∈ W, ∀ v ∈ T,
        (sn = succ n ∧ NativeAssignmentTruthLookup H F sn p S ∧ v ∈ N ^ n ∧
          V ⊧/![N, n, sn, v, S, M] boundedSliceSubsetCarrier) →
        ∃ B ∈ D, V ⊧/![N, n, sn, v, S, B] boundedSliceMatchesSet) := by
    have hSubM1 (B n sn p S v : V) :
        (fun i : Fin 6 ↦
          ![v, S, p, sn, n, B, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#10, #4, #3, #0, #1, #5] : Fin 6 →
              Semiterm ℒₛₑₜ Empty 15) i))) =
              ![N, n, sn, v, S, B] := by
      funext i; fin_cases i <;> rfl
    have hSubSC (n sn p S v : V) :
        (fun i : Fin 6 ↦
          ![v, S, p, sn, n, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#9, #4, #3, #0, #1, #8] : Fin 6 → Semiterm ℒₛₑₜ Empty 14) i))) =
              ![N, n, sn, v, S, M] := by
      funext i; fin_cases i <;> rfl
    have hSubM2 (n sn p S v B : V) :
        (fun i : Fin 6 ↦
          ![B, v, S, p, sn, n, (ω : V), U, F, M, N, T, W, H, D]
            (closedSetTermIndex ((![#10, #5, #4, #1, #2, #0] : Fin 6 →
              Semiterm ℒₛₑₜ Empty 15) i))) =
              ![N, n, sn, v, S, B] := by
      funext i; fin_cases i <;> rfl
    have hIdx : ∀ {k : ℕ} (i : Fin k), closedSetTermIndex (#i : Semiterm ℒₛₑₜ Empty k) = i :=
      fun _ ↦ rfl
    simp [boundedDefFromTruthFamily, eval_boundedInsertGraph_iff, setStructure_rel_mem,
      Semiformula.eval_substs, hIdx, SetTheory.succ, subset_def]
  rw [hRaw]
  constructor
  · rintro ⟨hFwd, hBwd⟩ B
    constructor
    · intro hBD
      obtain ⟨hBM, n, hn, _, _, p, _, S, _, v, _, rfl, hLk, hvn, hMat⟩ := hFwd B hBD
      obtain ⟨hp, hSEq⟩ := (hLookup (succ n) p S).mp hLk
      refine ⟨mem_definablePowerSet_of_native (subset_trans hBM hMN) hp ⟨hn, hvn⟩ ?_, hBM⟩
      exact (hMatch n p v S B hn hvn hSEq).mp hMat
    · rintro ⟨hBDef, hBM⟩
      obtain ⟨_, n, p, v, hp, hv, hDef⟩ := mem_definablePowerSet_iff.mp hBDef
      let S := nativeAssignmentTruthSlice N (succ n) p
      have hLk : NativeAssignmentTruthLookup H F (succ n) p S :=
        (hLookup (succ n) p S).mpr ⟨hp, rfl⟩
      have hSW : S ∈ W := hW ▸ mem_range_of_kpair_mem hLk.2
      have hSubCarry : V ⊧/![N, n, succ n, v, S, M] boundedSliceSubsetCarrier :=
        (hSubC n p v S hv.1 hv.2 rfl).mpr fun x hx hEval ↦ hBM x ((hDef x hx).mpr hEval)
      obtain ⟨B', hB'D, hB'Mat⟩ := hBwd n hv.1 (succ n) (ω_succ_closed hv.1)
        p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
        S hSW v hv.mem_internalFiniteAssignments ⟨rfl, hLk, hv.2, hSubCarry⟩
      have hB'M : B' ⊆ M := (hFwd B' hB'D).1
      have hB'Def := (hMatch n p v S B' hv.1 hv.2 rfl).mp hB'Mat
      have hEq : B' = B := by
        apply mem_ext; intro x
        constructor
        · intro hxB'
          have hxN := hMN x (hB'M x hxB')
          exact (hDef x hxN).mpr ((hB'Def x hxN).mp hxB')
        · intro hxB
          have hxN := hMN x (hBM x hxB)
          exact (hB'Def x hxN).mpr ((hDef x hxN).mp hxB)
      exact hEq ▸ hB'D
  · intro hD
    constructor
    · intro B hBD
      obtain ⟨hBDef, hBM⟩ := (hD B).mp hBD
      obtain ⟨_, n, p, v, hp, hv, hDef⟩ := mem_definablePowerSet_iff.mp hBDef
      let S := nativeAssignmentTruthSlice N (succ n) p
      have hLk : NativeAssignmentTruthLookup H F (succ n) p S :=
        (hLookup (succ n) p S).mpr ⟨hp, rfl⟩
      refine ⟨hBM, n, hv.1, succ n, ω_succ_closed hv.1,
        p, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
        S, hW ▸ mem_range_of_kpair_mem hLk.2, v, hv.mem_internalFiniteAssignments,
        rfl, hLk, hv.2, (hMatch n p v S B hv.1 hv.2 rfl).mpr hDef⟩
    · rintro n hn _ _ p _ S _ v _ ⟨rfl, hLk, hvn, hSubCarry⟩
      obtain ⟨hp, hSEq⟩ := (hLookup (succ n) p S).mp hLk
      have hSubM := (hSubC n p v S hn hvn hSEq).mp hSubCarry
      let B := sep N (fun x ↦ InternalSetEval N ∅ ∅ (assignmentPrepend N n x v) p) (by
        exact Language.DefinableRel₅.comp (P := InternalSetEval)
          (Language.DefinableFunction.const N)
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction.const (∅ : V))
          (Language.DefinableFunction₄.comp (F := assignmentPrepend)
            (Language.DefinableFunction.const N)
            (Language.DefinableFunction.const n)
            (Language.DefinableFunction.projection 0)
            (Language.DefinableFunction.const v))
          (Language.DefinableFunction.const p))
      have hBN : B ⊆ N := sep_subset
      have hBM : B ⊆ M := fun x hx ↦ hSubM x (mem_sep_iff.mp hx).1 (mem_sep_iff.mp hx).2
      have hBDef : B ∈ definablePowerSet N :=
        mem_definablePowerSet_of_native hBN hp ⟨hn, hvn⟩ (fun x hx ↦ by
          simp only [B, mem_sep_iff, hx, true_and])
      refine ⟨B, (hD B).mpr ⟨hBDef, hBM⟩, (hMatch n p v S B hn hvn hSEq).mpr fun x hx ↦ ?_⟩
      simp only [B, mem_sep_iff, hx, true_and]

end Semantics

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructiblePi2 -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Strict `Π₂` Characterization of Limit Stages `L_δ[A]` in `ℒₛₑₜP`

This file constructs a single sentence `relativeConstructibleLimitSentence : Sentence ℒₛₑₜP`
in strict `Π₂` normal form (`IsPredLevyNormal 𝚷 2`, i.e., `∀¹ ∃¹ φ` with `φ` membership-bounded
in `ℒₛₑₜP`) such that for every nonempty transitive set `M` in a model of `ZF`:
`setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔ ∃ δ, IsLimitOrdinal δ ∧ M =
  L_δ[A]`.

Both `δ = ω` (where `L_ω[A] = V_ω` and `ω ∉ M`) and limit ordinals `δ > ω` (where `ω ∈ M`) are
handled uniformly without ambient choice or external standardness of `ω`. -/

/-- Lift a pure `ℒₛₑₜ`-semisentence into `ℒₛₑₜP`. -/
def liftSetPred {k : ℕ} (φ : Semisentence ℒₛₑₜ k) : Semisentence ℒₛₑₜP k :=
  Semiformula.lMap toSetPred φ

theorem liftSetPred_bounded {k : ℕ} {φ : Semisentence ℒₛₑₜ k} (hφ : IsMembershipBounded φ) :
    IsPredMembershipBounded (liftSetPred φ) :=
  hφ.lMap_toSetPred

/-- Bounded Kuratowski pair unpacking in `ℒₛₑₜP`:
`predUnpackKPair p φ` asserts `∃ a b, p = ⟨a, b⟩ₖ ∧ φ(a, b, ...)` using only membership-bounded
quantifiers (`s₁ ∈ p`, `a ∈ s₁`, `s₂ ∈ p`, `b ∈ s₂`). Inside `φ`, `#0 = a`, `#1 = b`, and
`#(i + 2)` refers to outer variable `#i`. -/
def predUnpackKPair {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 2)) : Semiformula ℒₛₑₜP ξ n :=
  let p₁ : Semiterm ℒₛₑₜP ξ (n + 1) := Rew.bShift p
  let p₂ : Semiterm ℒₛₑₜP ξ (n + 2) := Rew.bShift p₁
  let p₃ : Semiterm ℒₛₑₜP ξ (n + 3) := Rew.bShift p₂
  let p₄ : Semiterm ℒₛₑₜP ξ (n + 4) := Rew.bShift p₃
  predMembershipBex p
    (predMembershipBex #0
      (predMembershipBex p₂
        (predMembershipBex #0
          (Semiformula.lMap toSetPred
              (boundedKPairGraph (forgetPredTerm p₄) #2 #0) ⋏
            φ.subst (Fin.cons #2 (Fin.cons #0 (fun i : Fin n ↦ #(i.succ.succ.succ.succ))))))))

theorem predUnpackKPair_bounded {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜP ξ n)
    {φ : Semiformula ℒₛₑₜP ξ (n + 2)} (hφ : IsPredMembershipBounded φ) :
    IsPredMembershipBounded (predUnpackKPair p φ) :=
  .bex _ (.bex _ (.bex _ (.bex _
    (.and (boundedKPairGraph_membershipBounded _ _ _).lMap_toSetPred (hφ.subst _)))))

/-- Bounded `ℒₛₑₜP`-check that `I = A ∩ M`. Argument order: `(I, M) = (#0, #1)`. -/
def boundedPredInterGraph : Semisentence ℒₛₑₜP 2 :=
  predMembershipBall #0
    (.rel (Sum.inl Language.Set.Rel.mem) ![#0, #2] ⋏ .rel setPredRel ![#0]) ⋏
  predMembershipBall #1
    (.rel setPredRel ![#0] 🡒 .rel (Sum.inl Language.Set.Rel.mem) ![#0, #1])

theorem boundedPredInterGraph_bounded : IsPredMembershipBounded boundedPredInterGraph :=
  .and (.ball #0 (.and (.rel _ _) (.rel _ _)))
    (.ball #1 ((IsPredMembershipBounded.rel _ _).imp (.rel _ _)))

/-- Bounded `ℒₛₑₜP`-check certifying that `D = Def_A(M)` via the unique certificate
`cert = ⟨A ∩ M, ⟨insert (A ∩ M) M, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ⟩ₖ`.
Argument order: `(w, U, F, M, D, cert) = (#0, #1, #2, #3, #4, #5)`. -/
def boundedRelDefStepCert : Semisentence ℒₛₑₜP 6 :=
  predUnpackKPair #5
    (predUnpackKPair #1
      (predUnpackKPair #1
        (predUnpackKPair #1
          (boundedPredInterGraph.subst ![#6, #11] ⋏
            (liftSetPred (boundedInsertGraph #4 #6 #11) ⋏
              ((liftSetPred boundedFullAssignments).subst ![#8, #4, #2] ⋏
                (predMembershipBex #9
                  (liftSetPred (boundedNumeralGraph 0 #0) ⋏
                    (liftSetPred boundedNativeAssignmentTruthFamilyCertificate).subst
                      ![#5, #11, #10, #3, #1, #2, #0]) ⋏
                  (liftSetPred (boundedRangeGraph #0 #1) ⋏
                    (liftSetPred boundedDefFromTruthFamily).subst
                      ![#8, #9, #10, #11, #4, #2, #0, #1, #12]))))))))

theorem boundedRelDefStepCert_bounded : IsPredMembershipBounded boundedRelDefStepCert :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (predUnpackKPair_bounded _
      (.and (boundedPredInterGraph_bounded.subst _)
        (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
          (.and ((liftSetPred_bounded boundedFullAssignments_membershipBounded).subst _)
            (.and (.bex #9 (.and (liftSetPred_bounded (boundedNumeralGraph_membershipBounded _ _))
                ((liftSetPred_bounded
                  boundedNativeAssignmentTruthFamilyCertificate_membershipBounded).subst _)))
              (.and (liftSetPred_bounded (boundedRangeGraph_membershipBounded _ _))
                ((liftSetPred_bounded boundedDefFromTruthFamily_membershipBounded).subst _)))))))))

/-- Bounded `ℒₛₑₜP`-check for a single row `(β, X, cert)` of a canonical relative
constructible history `h` on `sα`.
Argument order: `(w, U, F, sα, h, β, X, cert) = (#0, #1, #2, #3, #4, #5, #6, #7)`. -/
def boundedRelHistoryRow : Semisentence ℒₛₑₜP 8 :=
  .rel (Sum.inl Language.Set.Rel.mem) ![#5, #3] ⋏
    (((predMembershipBall #5 ⊥) 🡒
        (predMembershipBall #6 ⊥ ⋏ predMembershipBall #7 ⊥)) ⋏
      (predMembershipBall #5
        (liftSetPred (boundedInsertGraph #6 #0 #0) 🡒
          predMembershipBex #5
            (predUnpackKPair #0
              (predUnpackKPair #1
                (.rel (Sum.inl Language.Set.Rel.eq) ![#2, #5] ⋏
                  boundedRelDefStepCert.subst ![#6, #7, #8, #0, #12, #13])))) ⋏
        ((predMembershipBex #5 ⊤ ⋏
            ∼ predMembershipBex #5 (liftSetPred (boundedInsertGraph #6 #0 #0))) 🡒
          (predMembershipBall #7 ⊥ ⋏
            (predMembershipBall #6
              (predMembershipBex #5
                (predUnpackKPair #0
                  (predUnpackKPair #1
                    (.rel (Sum.inl Language.Set.Rel.mem) ![#2, #11] ⋏
                      .rel (Sum.inl Language.Set.Rel.mem) ![#5, #0])))) ⋏
              predMembershipBall #4
                (predUnpackKPair #0
                  (predUnpackKPair #1
                    (.rel (Sum.inl Language.Set.Rel.mem) ![#2, #10] 🡒
                      predMembershipBall #0
                        (.rel (Sum.inl Language.Set.Rel.mem) ![#0, #12])))))))))

theorem boundedRelHistoryRow_bounded : IsPredMembershipBounded boundedRelHistoryRow :=
  .and (.rel _ _)
    (.and ((IsPredMembershipBounded.ball #5 .falsum).imp
        (.and (.ball #6 .falsum) (.ball #7 .falsum)))
      (.and (.ball #5 ((liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _)).imp
          (.bex #5 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
            (.and (.rel _ _) (boundedRelDefStepCert_bounded.subst _)))))))
        ((IsPredMembershipBounded.and (.bex #5 .verum)
            (.neg (.bex #5 (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))))).imp
          (.and (.ball #7 .falsum)
            (.and (.ball #6 (.bex #5 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
                (.and (.rel _ _) (.rel _ _))))))
              (.ball #4 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
                ((IsPredMembershipBounded.rel _ _).imp (.ball #0 (.rel _ _)))))))))))

/-- Bounded `ℒₛₑₜP`-check certifying that `α` is an ordinal, `sα = succ α`, `Y = L_α[A]`,
and `h` is the unique certified history `canonicalRelHistory A α`.
Argument order: `(w, U, F, α, sα, Y, h) = (#0, #1, #2, #3, #4, #5, #6)`. -/
def boundedRelHistoryCert : Semisentence ℒₛₑₜP 7 :=
  liftSetPred (IsOrdinal.dfn.subst ![#3]) ⋏
    (liftSetPred (boundedInsertGraph #4 #3 #3) ⋏
      (predMembershipBall #6
        (predUnpackKPair #0
          (predUnpackKPair #1
            (boundedRelHistoryRow.subst ![#5, #6, #7, #9, #11, #2, #0, #1] ⋏
              predMembershipBall #11
                (predUnpackKPair #0
                  (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #5] 🡒
                    .rel (Sum.inl Language.Set.Rel.eq) ![#1, #6]))))) ⋏
        (predMembershipBall #4
          (predMembershipBex #7
            (predUnpackKPair #0 (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #3]))) ⋏
          predMembershipBex #6
            (predUnpackKPair #0
              (predUnpackKPair #1
                (.rel (Sum.inl Language.Set.Rel.eq) ![#2, #8] ⋏
                  .rel (Sum.inl Language.Set.Rel.eq) ![#0, #10]))))))

theorem boundedRelHistoryCert_bounded : IsPredMembershipBounded boundedRelHistoryCert :=
  .and (liftSetPred_bounded (isOrdinal_membershipBounded.subst _))
    (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
      (.and (.ball #6 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
          (.and (boundedRelHistoryRow_bounded.subst _)
            (.ball #11 (predUnpackKPair_bounded _
              ((IsPredMembershipBounded.rel _ _).imp (.rel _ _))))))))
        (.and (.ball #4 (.bex #7 (predUnpackKPair_bounded _ (.rel _ _))))
          (.bex #6 (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
            (.and (.rel _ _) (.rel _ _))))))))

/-- First `Δ₀` disjunct of the `Π₂` limit-stage characterization (handles `V_ω = L_ω[A]`).
Argument order: `(y, v) = (#0, #1)`. -/
def relativeConstructibleLimitBody1 : Semisentence ℒₛₑₜP 2 :=
  predUnpackKPair #0
    (predUnpackKPair #1
      ((liftSetPred boundedCumulativeFiniteChain).subst ![#2, #0, #1] ⋏
        predMembershipBex #2
          (predMembershipBex #3
            (liftSetPred (boundedInsertGraph #0 #1 #1) ⋏
              predMembershipBex #2
                (liftSetPred (boundedPairMemGraph #4 #2 #0) ⋏
                  .rel (Sum.inl Language.Set.Rel.mem) ![#8, #0])))))

theorem relativeConstructibleLimitBody1_bounded :
    IsPredMembershipBounded relativeConstructibleLimitBody1 :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (.and ((liftSetPred_bounded boundedCumulativeFiniteChain_membershipBounded).subst _)
      (.bex #2 (.bex #3 (.and (liftSetPred_bounded (boundedInsertGraph_membershipBounded _ _ _))
        (.bex #2 (.and (liftSetPred_bounded (boundedPairMemGraph_membershipBounded _ _ _))
          (.rel _ _))))))))

/-- Second `Δ₀` disjunct of the `Π₂` limit-stage characterization (handles all limits `δ > ω`).
Argument order: `(y, v) = (#0, #1)`. -/
def relativeConstructibleLimitBody2 : Semisentence ℒₛₑₜP 2 :=
  predUnpackKPair #0
    (predUnpackKPair #0
      (predUnpackKPair #1
        (predUnpackKPair #5
          (predUnpackKPair #0
            (predUnpackKPair #1
              (predUnpackKPair #1
                (predUnpackKPair #7
                  (predUnpackKPair #1
                    ((liftSetPred boundedOmega).subst ![#14] ⋏
                      ((liftSetPred boundedVOmega).subst ![#14, #12] ⋏
                        ((liftSetPred boundedAllClosedFormulas).subst ![#14, #12, #13] ⋏
                          (boundedRelHistoryCert.subst ![#14, #12, #13, #8, #6, #4, #5] ⋏
                            (.rel (Sum.inl Language.Set.Rel.mem) ![#19, #4] ⋏
                              (liftSetPred (IsOrdinal.dfn.subst ![#19]) 🡒
                                boundedRelHistoryCert.subst
                                  ![#14, #12, #13, #19, #2, #0, #1]))))))))))))))

theorem relativeConstructibleLimitBody2_bounded :
    IsPredMembershipBounded relativeConstructibleLimitBody2 :=
  predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
    (predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
      (predUnpackKPair_bounded _ (predUnpackKPair_bounded _ (predUnpackKPair_bounded _
        (.and ((liftSetPred_bounded boundedOmega_membershipBounded).subst _)
          (.and ((liftSetPred_bounded boundedVOmega_membershipBounded).subst _)
            (.and ((liftSetPred_bounded boundedAllClosedFormulas_membershipBounded).subst _)
              (.and (boundedRelHistoryCert_bounded.subst _)
                (.and (.rel _ _)
                  ((liftSetPred_bounded (isOrdinal_membershipBounded.subst _)).imp
                    (boundedRelHistoryCert_bounded.subst _)))))))))))))))

/-- The strict `Π₂` sentence in `ℒₛₑₜP` characterizing nonempty transitive limit stages
`L_δ[A]` (`∀ v, ∃ y, θ₁(y, v) ∨ θ₂(y, v)`). -/
def relativeConstructibleLimitSentence : Sentence ℒₛₑₜP :=
  ∀¹ ∃¹ (relativeConstructibleLimitBody1 ⋎ relativeConstructibleLimitBody2)

/-- `relativeConstructibleLimitSentence` is strictly in `Π₂` normal form (`∀¹ ∃¹ Δ₀`). -/
theorem relativeConstructibleLimitSentence_pi2 :
    IsPredLevyNormal 𝚷 2 relativeConstructibleLimitSentence :=
  .pi (.sigma (.bounded 𝚷
    (relativeConstructibleLimitBody1_bounded.or relativeConstructibleLimitBody2_bounded)))

/-! ### Semantic Evaluation, Uniqueness, and Stage Placement -/

section Semantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_liftSetPred {k : ℕ} (A : V) (e : Fin k → V)
    (φ : Semisentence ℒₛₑₜ k) :
    evalAmbientWithPred A e Empty.elim (liftSetPred φ) ↔ V ⊧/e φ :=
  evalAmbientWithPred_lMap A e Empty.elim φ

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_subst {ξ : Type*} {n m : ℕ} (A : V) (e : Fin m → V)
    (ε : ξ → V) (v : Fin n → Semiterm ℒₛₑₜP ξ m) (φ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ.subst v) ↔
      evalAmbientWithPred A (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (v i)) ε φ := by
  simp [evalAmbientWithPred, Semiformula.eval_substs]
  rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_and {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ ⋏ ψ) ↔
      evalAmbientWithPred A e ε φ ∧ evalAmbientWithPred A e ε ψ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_or {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ ⋎ ψ) ↔
      evalAmbientWithPred A e ε φ ∨ evalAmbientWithPred A e ε ψ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_neg {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (∼ φ) ↔ ¬ evalAmbientWithPred A e ε φ := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_imp {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (φ 🡒 ψ) ↔
      (evalAmbientWithPred A e ε φ → evalAmbientWithPred A e ε ψ) := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_verum {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalAmbientWithPred A e ε ⊤ ↔ True := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_falsum {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V) :
    evalAmbientWithPred A e ε ⊥ ↔ False := by
  simp [evalAmbientWithPred]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_eq {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel (Sum.inl Language.Set.Rel.eq) ![t, u]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t =
        Semiterm.val (s := setWithPredStructure A) e ε u := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_mem {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel (Sum.inl Language.Set.Rel.mem) ![t, u]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t ∈
        Semiterm.val (s := setWithPredStructure A) e ε u := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem evalAmbientWithPred_rel_pred {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V)
    (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) :
    evalAmbientWithPred A e ε (.rel setPredRel ![t]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t ∈ A := Iff.rfl

@[simp] theorem evalAmbientWithPred_predUnpackKPair {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) (p : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 2)) :
    evalAmbientWithPred A e ε (predUnpackKPair p φ) ↔
      ∃ a b : V, Semiterm.val (s := setWithPredStructure A) e ε p = ⟨a, b⟩ₖ ∧
        evalAmbientWithPred A (a :> b :> e) ε φ := by
  let pv := Semiterm.val (s := setWithPredStructure A) e ε p
  have hShift4 (s₁ a s₂ b : V) :
      Semiterm.val (b :> s₂ :> a :> s₁ :> e) ε
        (forgetPredTerm (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p))))) = pv := by
    change (forgetPredTerm (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p))))).val (b :> s₂ :>
      a :> s₁ :> e) ε = pv
    rw [← predTerm_val_eq_forget A]
    simp [pv, Semiterm.val_bShift]
  have hEnv (s₁ a s₂ b : V) :
      (fun i : Fin (n + 2) ↦
        Semiterm.val (s := setWithPredStructure A) (b :> s₂ :> a :> s₁ :> e) ε
          ((Fin.cons #2 (Fin.cons #0 (fun j : Fin n ↦ #(j.succ.succ.succ.succ))) :
            Fin (n + 2) → Semiterm ℒₛₑₜP ξ (n + 4)) i)) =
        (a :> b :> e) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
  simp only [predUnpackKPair, evalAmbientWithPred_predMembershipBex, evalAmbientWithPred_and,
    evalAmbientWithPred_lMap, eval_boundedKPairGraph_iff, evalAmbientWithPred_subst,
    Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero, hShift4, hEnv]
  constructor
  · rintro ⟨_, _, a, _, _, _, b, _, hEq, hφ⟩
    exact ⟨a, b, hEq, hφ⟩
  · rintro ⟨a, b, hEq, hφ⟩
    refine ⟨{a}, ?_, a, mem_singleton_iff.mpr rfl, {a, b}, ?_, b, ?_, hEq, hφ⟩
    · rw [hEq]
      simp [SetTheory.kpair]
    · rw [hEq]
      simp [SetTheory.kpair]
    · simp [pair_eq_doubleton]

theorem evalAmbientWithPred_boundedPredInterGraph_iff (A I M : V) :
    evalAmbientWithPred A ![I, M] Empty.elim boundedPredInterGraph ↔ I = A ∩ M := by
  simp only [boundedPredInterGraph, evalAmbientWithPred_and,
    evalAmbientWithPred_predMembershipBall, evalAmbientWithPred_imp,
    evalAmbientWithPred_rel_mem, evalAmbientWithPred_rel_pred,
    Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ x ∈ I, x ∈ M ∧ x ∈ A) ∧ (∀ x ∈ M, x ∈ A → x ∈ I) ↔ I = A ∩ M
  constructor
  · rintro ⟨h1, h2⟩
    apply mem_ext; intro x
    rw [mem_inter_iff]
    exact ⟨fun hxI ↦ ⟨(h1 x hxI).2, (h1 x hxI).1⟩, fun ⟨hxA, hxM⟩ ↦ h2 x hxM hxA⟩
  · rintro rfl
    exact ⟨fun x hx ↦ ⟨(mem_inter_iff.mp hx).2, (mem_inter_iff.mp hx).1⟩,
      fun x hxM hxA ↦ mem_inter_iff.mpr ⟨hxA, hxM⟩⟩

/-- Canonical step certificate witnessing `D = Def_A(M)`. -/
noncomputable def canonicalRelDefStepCert (A M : V) : V :=
  let I := A ∩ M
  let N := insert I M
  let T := internalFiniteAssignments N
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  let W := range H
  ⟨I, ⟨N, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ⟩ₖ

theorem allClosedInternalFormulas_isSupportedCertificate :
    IsSupportedInternalSetFormulaCertificate (∅ : V) (allClosedInternalFormulas V)
      (cumulativeHierarchy (ω : V)) := by
  have h := (eval_boundedAllClosedFormulas_iff (V := V) (allClosedInternalFormulas V)).mpr rfl
  simp only [boundedAllClosedFormulas, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq, eval_membershipBex, eval_boundedNumeralGraph_iff,
    Semiformula.eval_substs] at h
  obtain ⟨e, _, he0, hCert⟩ := h.1
  have heEq : e = (0 : V) := by simpa using he0
  subst heEq
  have hSub : Semiterm.val ![(0 : V), (ω : V), cumulativeHierarchy (ω : V),
      allClosedInternalFormulas V] Empty.elim ∘
      (![#0, #3, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) =
      ![(0 : V), allClosedInternalFormulas V, cumulativeHierarchy (ω : V)] := by
    funext i; fin_cases i <;> rfl
  rw [hSub] at hCert
  simpa [zero_def] using (eval_boundedInternalSetFormulaCertificate_iff _).mp hCert

theorem evalAmbientWithPred_boundedRelDefStepCert_iff (A M D cert : V) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, D, cert]
        Empty.elim boundedRelDefStepCert ↔
      D = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M := by
  have hSubInter (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 2 ↦ Semiterm.val (s := setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim (![#6, #11] i)) =
          ![I, M] := by
    funext i; fin_cases i <;> rfl
  have hSubAssign (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 3 ↦ Semiterm.val (s := setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim (![#8, #4, #2] i)) =
          ![(ω : V), N, T] := by
    funext i; fin_cases i <;> rfl
  have hSubCert (z W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 7 ↦ Semiterm.val (s := setWithPredStructure A)
        ![z, W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim
          (![#5, #11, #10, #3, #1, #2, #0] i)) =
          ![N, allClosedInternalFormulas V, cumulativeHierarchy (ω : V), T, W, H, z] := by
    funext i; fin_cases i <;> rfl
  have hSubDef (W H T p₃ N p₂ I p₁ : V) :
      (fun i : Fin 9 ↦ Semiterm.val (s := setWithPredStructure A)
        ![W, H, T, p₃, N, p₂, I, p₁, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, M, D, cert] Empty.elim
          (![#8, #9, #10, #11, #4, #2, #0, #1, #12] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, N, T, W, H,
            D] := by
    funext i; fin_cases i <;> rfl
  have hInsEq (I : V) : insert I M = M ∪ ({I} : V) := by
    apply mem_ext; intro x
    rw [mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, D, cert]
          Empty.elim boundedRelDefStepCert ↔
        ∃ I p₁, cert = ⟨I, p₁⟩ₖ ∧ ∃ N p₂, p₁ = ⟨N, p₂⟩ₖ ∧ ∃ T p₃, p₂ = ⟨T, p₃⟩ₖ ∧
        ∃ W H, p₃ = ⟨W, H⟩ₖ ∧ I = A ∩ M ∧ N = insert I M ∧
        T = internalFiniteAssignments N ∧
        (∃ z ∈ cumulativeHierarchy (ω : V), z = (0 : V) ∧
          IsNativeAssignmentTruthFamilyCertificate N (allClosedInternalFormulas V)
            (cumulativeHierarchy (ω : V)) T W H z) ∧
        W = range H ∧
        V ⊧/![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          M, N, T, W, H, D] boundedDefFromTruthFamily := by
    simp [boundedRelDefStepCert, hSubInter, hSubAssign, hSubCert, hSubDef,
      evalAmbientWithPred_boundedPredInterGraph_iff, eval_boundedInsertGraph_iff,
      eval_boundedFullAssignments_iff, eval_boundedNumeralGraph_iff,
      eval_boundedNativeAssignmentTruthFamilyCertificate_iff, eval_boundedRangeGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨I, p₁, hcert, N, p₂, hp₁, T, p₃, hp₂, W, H, hp₃, rfl, rfl, rfl,
      ⟨z, _, rfl, hTruthCert⟩, hWEq, hDef⟩
    have hHEq : H = nativeAssignmentTruthFamily (insert (A ∩ M) M)
        (allClosedInternalFormulas V) :=
      hTruthCert.eq_actualFamily_of_full_pool
    have hMN : M ⊆ insert (A ∩ M) M := fun x hx ↦ mem_insert.mpr (Or.inr hx)
    have hDMem := (eval_boundedDefFromTruthFamily_iff hMN hHEq hWEq).mp hDef
    have hDEq : D = relativeDefinablePowerSet A M := by
      apply mem_ext; intro B
      rw [hDMem, relativeDefinablePowerSet, mem_sep_iff, hInsEq]
    refine ⟨hDEq, ?_⟩
    subst hHEq; subst hWEq; subst hp₃; subst hp₂; subst hp₁; exact hcert
  · rintro ⟨rfl, rfl⟩
    let I := A ∩ M
    let N := insert I M
    let T := internalFiniteAssignments N
    let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
    let W := range H
    refine ⟨I, ⟨N, ⟨T, ⟨W, H⟩ₖ⟩ₖ⟩ₖ, rfl, N, ⟨T, ⟨W, H⟩ₖ⟩ₖ, rfl, T, ⟨W, H⟩ₖ, rfl, W, H, rfl,
      rfl, rfl, rfl, ?_, rfl, ?_⟩
    · refine ⟨(0 : V), by simpa [zero_def] using (isLimitOrdinal_omega (V :=
      V)).empty_mem_cumulativeHierarchy,
        rfl, ?_⟩
      simpa [zero_def] using nativeAssignmentTruthFamily_satisfies_certificate (A := N)
        (allClosedInternalFormulas_isSupportedCertificate (V := V))
    · have hMN : M ⊆ N := fun x hx ↦ mem_insert.mpr (Or.inr hx)
      apply (eval_boundedDefFromTruthFamily_iff hMN rfl rfl).mpr
      intro B
      simp only [relativeDefinablePowerSet, mem_sep_iff, N, I, hInsEq]

private theorem ordinal_succ_inj {γ δ : V} (hγ : IsOrdinal γ) (hδ : IsOrdinal δ)
    (hEq : succ γ = succ δ) : γ = δ := by
  have h1 : γ ∈ succ δ := hEq ▸ mem_succ_self γ
  have h2 : δ ∈ succ γ := hEq.symm ▸ mem_succ_self δ
  rcases mem_succ_iff.mp h1 with rfl | hγδ
  · rfl
  · rcases mem_succ_iff.mp h2 with rfl | hδγ
    · rfl
    · exact (mem_irrefl γ (hγ.transitive δ hδγ γ hγδ)).elim

/-- Row payload of the canonical relative constructible history at ordinal `β`:
`⟨L_β[A], cert⟩ₖ`, with `cert = canonicalRelDefStepCert A (L_γ[A])` at successors `β = succ γ`
and `cert = ∅` at `0` and limit ordinals. -/
noncomputable def canonicalRelHistoryValue (A β : V) : V :=
  open Classical in
  ⟨relativeConstructibleHierarchy A β,
    if h : ∃ γ : V, IsOrdinal γ ∧ β = succ γ then
      canonicalRelDefStepCert A (relativeConstructibleHierarchy A (Classical.choose h))
    else ∅⟩ₖ

theorem canonicalRelHistoryValue_zero (A : V) :
    canonicalRelHistoryValue A (0 : V) = ⟨∅, ∅⟩ₖ := by
  have hNot : ¬ ∃ γ : V, IsOrdinal γ ∧ (0 : V) = succ γ := by
    rintro ⟨γ, _, hEq⟩
    have hMem : γ ∈ (∅ : V) := by rw [← zero_def, hEq]; exact mem_succ_self γ
    exact not_mem_empty hMem
  simp [canonicalRelHistoryValue, hNot, relativeConstructibleHierarchy_zero]

theorem canonicalRelHistoryValue_succ (A : V) {γ : V} (hγ : IsOrdinal γ) :
    canonicalRelHistoryValue A (succ γ) =
      ⟨relativeConstructibleHierarchy A (succ γ),
        canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ := by
  have hEx : ∃ δ : V, IsOrdinal δ ∧ succ γ = succ δ := ⟨γ, hγ, rfl⟩
  have hChoose : Classical.choose hEx = γ :=
    ordinal_succ_inj (Classical.choose_spec hEx).1 hγ (Classical.choose_spec hEx).2.symm
  rw [canonicalRelHistoryValue, dite_eq_left hEx, hChoose]

theorem canonicalRelHistoryValue_limit (A : V) {lam : V} (hlam : IsLimitOrdinal lam) :
    canonicalRelHistoryValue A lam = ⟨relativeConstructibleHierarchy A lam, ∅⟩ₖ := by
  have hNot : ¬ ∃ γ : V, IsOrdinal γ ∧ lam = succ γ := by
    rintro ⟨γ, _, hEq⟩
    exact mem_irrefl lam (hEq ▸ hlam.2.2 γ (hEq ▸ mem_succ_self γ))
  simp [canonicalRelHistoryValue, hNot]

instance canonicalRelHistoryValue.definable (A : V) :
    ℒₛₑₜ-function₁[V] (canonicalRelHistoryValue A) := by
  have hEq : (fun y β : V ↦ y = canonicalRelHistoryValue A β) =
      (fun y β : V ↦
        (∃ γ, IsOrdinal γ ∧ β = succ γ ∧
          y = ⟨relativeConstructibleHierarchy A β,
            canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ) ∨
        ((¬ ∃ γ, IsOrdinal γ ∧ β = succ γ) ∧
          y = ⟨relativeConstructibleHierarchy A β, ∅⟩ₖ)) := by
    funext y β
    apply propext
    by_cases h : ∃ γ : V, IsOrdinal γ ∧ β = succ γ
    · obtain ⟨γ, hγ, rfl⟩ := h
      rw [canonicalRelHistoryValue_succ A hγ]
      constructor
      · intro hy; exact Or.inl ⟨γ, hγ, rfl, hy⟩
      · rintro (⟨δ, hδ, hEqS, hy⟩ | ⟨hNot, _⟩)
        · have hγδ := ordinal_succ_inj hγ hδ hEqS
          rw [← hγδ] at hy
          exact hy
        · exact (hNot ⟨γ, hγ, rfl⟩).elim
    · unfold canonicalRelHistoryValue
      rw [dite_eq_right h]
      constructor
      · intro hy; exact Or.inr ⟨h, hy⟩
      · rintro (⟨δ, hδ, hEqS, _⟩ | ⟨_, hy⟩)
        · exact (h ⟨δ, hδ, hEqS⟩).elim
        · exact hy
  have hCertDef : ℒₛₑₜ-function₁[V] (canonicalRelDefStepCert A) := by
    unfold canonicalRelDefStepCert
    zdef
  change ℒₛₑₜ-relation[V] (fun y β : V ↦ y = canonicalRelHistoryValue A β)
  rw [hEq]
  zdef

/-- Canonical certified history of `L_β[A]` for all `β ≤ α`. -/
noncomputable def canonicalRelHistory (A α : V) : V :=
  classFunctionRestriction (canonicalRelHistoryValue A)
    (canonicalRelHistoryValue.definable A) (succ α)

theorem mem_canonicalRelHistory {A α p : V} :
    p ∈ canonicalRelHistory A α ↔
      ∃ β ∈ succ α, p = ⟨β, canonicalRelHistoryValue A β⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_canonicalRelHistory {A α β v : V} :
    ⟨β, v⟩ₖ ∈ canonicalRelHistory A α ↔ β ∈ succ α ∧ v = canonicalRelHistoryValue A β :=
  kpair_mem_classFunctionRestriction

instance canonicalRelHistory.definable (A : V) :
    ℒₛₑₜ-function₁[V] (canonicalRelHistory A) := by
  have hEq : (fun h α : V ↦ h = canonicalRelHistory A α) =
      (fun h α : V ↦ ∀ p, p ∈ h ↔ ∃ β ∈ succ α, p = ⟨β, canonicalRelHistoryValue A β⟩ₖ) := by
    funext h α
    apply propext
    rw [mem_ext_iff]
    simp only [mem_canonicalRelHistory]
  change ℒₛₑₜ-relation[V] (fun h α : V ↦ h = canonicalRelHistory A α)
  rw [hEq]
  zdef

private theorem evalAmbientWithPred_boundedRelHistoryRow_iff (A sα h β X cert : V)
    (hRowsPair : ∀ q ∈ h, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          sα, h, β, X, cert]
        Empty.elim boundedRelHistoryRow ↔
      β ∈ sα ∧
      (β = ∅ → X = ∅ ∧ cert = ∅) ∧
      (∀ γ ∈ β, β = succ γ →
        ∃ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h ∧
          X = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M) ∧
      ((IsNonempty β ∧ ¬ ∃ γ ∈ β, β = succ γ) →
        cert = ∅ ∧
        (∀ x ∈ X, ∃ γ ∈ β, ∃ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h ∧ x ∈ M) ∧
        (∀ γ M c', ⟨γ, ⟨M, c'⟩ₖ⟩ₖ ∈ h → γ ∈ β → M ⊆ X)) := by
  have hSubStep (M c' γ' pair' q γ : V) :
      (fun i : Fin 6 ↦ Semiterm.val (s := setWithPredStructure A)
        ![M, c', γ', pair', q, γ, (ω : V), cumulativeHierarchy (ω : V),
          allClosedInternalFormulas V, sα, h, β, X, cert] Empty.elim
          (![#6, #7, #8, #0, #12, #13] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, M, X, cert] := by
    funext i; fin_cases i <;> rfl
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
            sα, h, β, X, cert]
          Empty.elim boundedRelHistoryRow ↔
        β ∈ sα ∧
        ((∀ z ∈ β, False) → (∀ z ∈ X, False) ∧ (∀ z ∈ cert, False)) ∧
        (∀ γ ∈ β, β = succ γ →
          ∃ q ∈ h, ∃ γ' pair', q = ⟨γ', pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            γ' = γ ∧ X = relativeDefinablePowerSet A M ∧ cert = canonicalRelDefStepCert A M) ∧
        (((∃ z ∈ β, True) ∧ ¬ ∃ γ ∈ β, β = succ γ) →
          (∀ z ∈ cert, False) ∧
          (∀ x ∈ X, ∃ q ∈ h, ∃ γ pair', q = ⟨γ, pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            γ ∈ β ∧ x ∈ M) ∧
          (∀ q ∈ h, ∃ γ pair', q = ⟨γ, pair'⟩ₖ ∧ ∃ M c', pair' = ⟨M, c'⟩ₖ ∧
            (γ ∈ β → ∀ x ∈ M, x ∈ X))) := by
    simp [boundedRelHistoryRow, eval_boundedInsertGraph_iff, hSubStep,
      evalAmbientWithPred_boundedRelDefStepCert_iff, SetTheory.succ]
  rw [hRaw]
  have hEmptyEq (s : V) : (∀ z ∈ s, False) ↔ s = ∅ := by
    constructor
    · intro h; apply mem_ext; intro z
      exact ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (not_mem_empty hz).elim⟩
    · rintro rfl z hz; exact not_mem_empty hz
  refine and_congr_right fun _ ↦ and_congr ?_ (and_congr ?_ ?_)
  · simp only [hEmptyEq]
  · refine forall₂_congr fun γ _ ↦ imp_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨q, hqh, γ', pair', rfl, M, c', rfl, rfl, hX, hC⟩
      exact ⟨M, c', hqh, hX, hC⟩
    · rintro ⟨M, c', hqh, hX, hC⟩
      exact ⟨⟨γ, ⟨M, c'⟩ₖ⟩ₖ, hqh, γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, rfl, hX, hC⟩
  · have hNe : (∃ z ∈ β, True) ↔ IsNonempty β :=
      ⟨fun ⟨z, hz, _⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hz, trivial⟩⟩
    rw [hNe]
    refine imp_congr_right fun _ ↦ and_congr (hEmptyEq cert) (and_congr ?_ ?_)
    · refine forall₂_congr fun x _ ↦ ?_
      constructor
      · rintro ⟨q, hqh, γ, pair', rfl, M, c', rfl, hγβ, hxM⟩
        exact ⟨γ, hγβ, M, c', hqh, hxM⟩
      · rintro ⟨γ, hγβ, M, c', hqh, hxM⟩
        exact ⟨⟨γ, ⟨M, c'⟩ₖ⟩ₖ, hqh, γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, hγβ, hxM⟩
    · constructor
      · intro hBack γ M c' hqh hγβ x hxM
        obtain ⟨γ', pair', hEq1, M', c'', hEq2, hImp⟩ := hBack _ hqh
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
        exact hImp hγβ x hxM
      · intro hBack q hqh
        obtain ⟨γ, M, c', rfl⟩ := hRowsPair q hqh
        exact ⟨γ, ⟨M, c'⟩ₖ, rfl, M, c', rfl, fun hγβ x hxM ↦ hBack γ M c' hqh hγβ x hxM⟩

theorem evalAmbientWithPred_boundedRelHistoryCert_iff (A α sα Y h : V) :
    evalAmbientWithPred A
        ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, α, sα, Y, h]
        Empty.elim boundedRelHistoryCert ↔
      IsOrdinal α ∧ sα = succ α ∧ Y = relativeConstructibleHierarchy A α ∧
        h = canonicalRelHistory A α := by
  have hSubRow (X cert β pair p : V) :
      (fun i : Fin 8 ↦ Semiterm.val (s := setWithPredStructure A)
        ![X, cert, β, pair, p, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
          α, sα, Y, h] Empty.elim
          (![#5, #6, #7, #9, #11, #2, #0, #1] i)) =
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
            sα, h, β, X, cert] := by
    funext i; fin_cases i <;> rfl
  have hRaw :
      evalAmbientWithPred A
          ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, α, sα, Y, h]
          Empty.elim boundedRelHistoryCert ↔
        IsOrdinal α ∧ sα = succ α ∧
        (∀ p ∈ h, ∃ β pair, p = ⟨β, pair⟩ₖ ∧ ∃ X cert, pair = ⟨X, cert⟩ₖ ∧
          evalAmbientWithPred A
            ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
              sα, h, β, X, cert] Empty.elim boundedRelHistoryRow ∧
          ∀ q ∈ h, ∃ β' pair', q = ⟨β', pair'⟩ₖ ∧ (β' = β → pair' = pair)) ∧
        (∀ β ∈ sα, ∃ p ∈ h, ∃ β' pair, p = ⟨β', pair⟩ₖ ∧ β' = β) ∧
        (∃ p ∈ h, ∃ β pair, p = ⟨β, pair⟩ₖ ∧ ∃ X cert, pair = ⟨X, cert⟩ₖ ∧ β = α ∧ X = Y) := by
    simp [boundedRelHistoryCert, eval_boundedInsertGraph_iff, Semiformula.eval_substs,
      hSubRow, SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hα, rfl, hRows, hTot, ⟨pY, hpYh, βY, pairY, rfl, XY, certY, rfl, hβYα, hXYY⟩⟩
    subst βY; subst XY
    have hRowsPair : ∀ q ∈ h, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ := by
      intro q hq
      obtain ⟨γ, pair', rfl, M, c', rfl, _, _⟩ := hRows q hq
      exact ⟨γ, M, c', rfl⟩
    have hValAgree : ∀ β : Ordinal V, β.val ∈ succ α →
        ∀ X cert, ⟨β.val, ⟨X, cert⟩ₖ⟩ₖ ∈ h →
          ⟨X, cert⟩ₖ = canonicalRelHistoryValue A β.val := by
      apply transfinite_induction
        (P := fun β ↦ β ∈ succ α → ∀ X cert, ⟨β, ⟨X, cert⟩ₖ⟩ₖ ∈ h →
          ⟨X, cert⟩ₖ = canonicalRelHistoryValue A β) (by zdef)
      intro β ih hβsα X cert hMem
      obtain ⟨β', pair', hEq1, X', cert', hEq2, hRow, _⟩ := hRows _ hMem
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
      obtain ⟨_, hZero, hSucc, hLim⟩ :=
        (evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α) h β.val X cert hRowsPair).mp hRow
      by_cases h0 : β.val = 0
      · obtain ⟨rfl, rfl⟩ := hZero (by simpa [zero_def] using h0)
        rw [h0, canonicalRelHistoryValue_zero]
      by_cases hS : ∃ γ, β.val = succ γ
      · obtain ⟨γ, hβSucc⟩ := hS
        have hγβ : γ ∈ β.val := hβSucc ▸ mem_succ_self γ
        have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
        obtain ⟨M, c', hγh, hXEq, hCEq⟩ := hSucc γ hγβ hβSucc
        have hγsα : γ ∈ succ α := hα.succ.transitive β.val hβsα γ hγβ
        have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hγh
        have hMEq : M = relativeConstructibleHierarchy A γ := by
          have := (kpair_iff.mp hPrev).1
          simpa [canonicalRelHistoryValue] using this
        rw [hβSucc, canonicalRelHistoryValue_succ A hγ, hXEq, hCEq, hMEq,
          relativeConstructibleHierarchy_succ A hγ]
      · have hLimβ : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ h0, fun x hx ↦ by
          let := (β.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hS ⟨x, h.symm⟩).elim
          · exact h⟩
        have hNotSucc : ¬ ∃ γ ∈ β.val, β.val = succ γ := by
          rintro ⟨γ, _, hEq⟩; exact hS ⟨γ, hEq⟩
        obtain ⟨rfl, hFwd, hBwd⟩ := hLim
          ⟨ne_empty_iff_isNonempty.mp (by simpa [zero_def] using h0), hNotSucc⟩
        rw [canonicalRelHistoryValue_limit A hLimβ]
        have hXEq : X = relativeConstructibleHierarchy A β.val := by
          apply mem_ext; intro x
          rw [mem_relativeConstructibleHierarchy_limit A hLimβ]
          constructor
          · intro hxX
            obtain ⟨γ, hγβ, M, c', hγh, hxM⟩ := hFwd x hxX
            have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
            have hγsα := hα.succ.transitive β.val hβsα γ hγβ
            have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hγh
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrev).1
              simpa [canonicalRelHistoryValue] using this
            exact ⟨γ, hγβ, hMEq ▸ hxM⟩
          · rintro ⟨γ, hγβ, hxγ⟩
            have hγ : IsOrdinal γ := β.ordinal.of_mem hγβ
            have hγsα := hα.succ.transitive β.val hβsα γ hγβ
            obtain ⟨q, hqh, γ', pair', hqEq, hγEq⟩ := hTot γ hγsα
            obtain ⟨γ'', M, c', hEqQ⟩ := hRowsPair _ hqh
            have hγ'' : γ'' = γ := ((kpair_iff.mp (hqEq.symm.trans hEqQ)).1).symm.trans hγEq
            have hMhq : (⟨γ, ⟨M, c'⟩ₖ⟩ₖ : V) ∈ h := by rwa [← hγ'', ← hEqQ]
            have hPrev := ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγβ) hγsα M c' hMhq
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrev).1
              simpa [canonicalRelHistoryValue] using this
            exact hBwd γ M c' hMhq hγβ x (hMEq.symm ▸ hxγ)
        rw [hXEq]
    have hEqH : h = canonicalRelHistory A α := by
      apply mem_ext; intro p
      rw [mem_canonicalRelHistory]
      constructor
      · intro hph
        obtain ⟨β, M, c', rfl⟩ := hRowsPair p hph
        obtain ⟨β', pair', hEq1, X', c'', hEq2, hRow, _⟩ := hRows _ hph
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq1
        obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq2
        have hβsα : β ∈ succ α :=
          ((evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α) h β M c' hRowsPair).mp hRow).1
        exact ⟨β, hβsα, congrArg (kpair β)
          (hValAgree ⟨β, hα.succ.of_mem hβsα⟩ hβsα M c' hph)⟩
      · rintro ⟨β, hβsα, rfl⟩
        obtain ⟨q, hqh, β', pair', hqEq, hβEq⟩ := hTot β hβsα
        obtain ⟨β'', M, c', hEqQ⟩ := hRowsPair _ hqh
        have hβ'' : β'' = β := ((kpair_iff.mp (hqEq.symm.trans hEqQ)).1).symm.trans hβEq
        have hMhq : (⟨β, ⟨M, c'⟩ₖ⟩ₖ : V) ∈ h := by rwa [← hβ'', ← hEqQ]
        have hPairEq := hValAgree ⟨β, hα.succ.of_mem hβsα⟩ hβsα M c' hMhq
        exact hPairEq ▸ hMhq
    have hYEq : Y = relativeConstructibleHierarchy A α := by
      have hVal := hValAgree ⟨α, hα⟩ (mem_succ_self α) Y certY hpYh
      have := (kpair_iff.mp hVal).1
      simpa [canonicalRelHistoryValue] using this
    exact ⟨hα, rfl, hYEq, hEqH⟩
  · rintro ⟨hα, rfl, rfl, rfl⟩
    have hRowsPair : ∀ q ∈ canonicalRelHistory A α, ∃ γ M c', q = ⟨γ, ⟨M, c'⟩ₖ⟩ₖ := by
      intro q hq
      obtain ⟨γ, _, rfl⟩ := mem_canonicalRelHistory.mp hq
      exact ⟨γ, relativeConstructibleHierarchy A γ, _, rfl⟩
    refine ⟨hα, rfl, ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨β, hβsα, rfl⟩ := mem_canonicalRelHistory.mp hp
      have hβ : IsOrdinal β := hα.succ.of_mem hβsα
      obtain ⟨_, X, cert, hEqV⟩ := hRowsPair _ hp
      obtain ⟨rfl, hValEq⟩ := kpair_iff.mp hEqV
      refine ⟨β, canonicalRelHistoryValue A β, rfl, X, cert, hValEq, ?_, ?_⟩
      · apply (evalAmbientWithPred_boundedRelHistoryRow_iff A (succ α)
          (canonicalRelHistory A α) β X cert hRowsPair).mpr
        refine ⟨hβsα, ?_, ?_, ?_⟩
        · rintro rfl
          have h0 : ⟨X, cert⟩ₖ = ⟨(∅ : V), ∅⟩ₖ := by
            rw [← hValEq]
            change canonicalRelHistoryValue A (0 : V) = ⟨∅, ∅⟩ₖ
            exact canonicalRelHistoryValue_zero A
          exact kpair_iff.mp h0
        · intro γ hγβ hβSucc
          have hγ : IsOrdinal γ := hβ.of_mem hγβ
          have hγsα : γ ∈ succ α := hα.succ.transitive β hβsα γ hγβ
          have hStepVal : ⟨X, cert⟩ₖ =
              ⟨relativeConstructibleHierarchy A (succ γ),
                canonicalRelDefStepCert A (relativeConstructibleHierarchy A γ)⟩ₖ := by
            rw [← hValEq, hβSucc, canonicalRelHistoryValue_succ A hγ]
          obtain ⟨hXEq, hCEq⟩ := kpair_iff.mp hStepVal
          obtain ⟨_, M, c', hPrevEq⟩ := hRowsPair _
            (kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩)
          obtain ⟨rfl, hPrevVal⟩ := kpair_iff.mp hPrevEq
          have hMEq : M = relativeConstructibleHierarchy A γ := by
            have := (kpair_iff.mp hPrevVal).1
            simpa [canonicalRelHistoryValue] using this.symm
          refine ⟨M, c', hPrevEq ▸ kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩, ?_, ?_⟩
          · rw [hXEq, hMEq, relativeConstructibleHierarchy_succ A hγ]
          · rw [hCEq, hMEq]
        · rintro ⟨hNe, hNotSucc⟩
          have hLimβ : IsLimitOrdinal β := by
            refine ⟨hβ, by simpa [zero_def] using ne_empty_iff_isNonempty.mpr hNe, ?_⟩
            intro γ hγ
            let := hβ
            let := hβ.of_mem hγ
            rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hγ) with hEq | hLt
            · exact (hNotSucc ⟨γ, hγ, hEq.symm⟩).elim
            · exact hLt
          have hLimVal : ⟨X, cert⟩ₖ = ⟨relativeConstructibleHierarchy A β, ∅⟩ₖ := by
            rw [← hValEq, canonicalRelHistoryValue_limit A hLimβ]
          obtain ⟨hXEq, hCEq⟩ := kpair_iff.mp hLimVal
          refine ⟨hCEq, ?_, ?_⟩
          · intro x hxX
            rw [hXEq, mem_relativeConstructibleHierarchy_limit A hLimβ] at hxX
            obtain ⟨γ, hγβ, hxγ⟩ := hxX
            have hγsα : γ ∈ succ α := hα.succ.transitive β hβsα γ hγβ
            obtain ⟨_, M, c', hPrevEq⟩ := hRowsPair _
              (kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩)
            obtain ⟨rfl, hPrevVal⟩ := kpair_iff.mp hPrevEq
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hPrevVal).1
              simpa [canonicalRelHistoryValue] using this.symm
            exact ⟨γ, hγβ, M, c', hPrevEq ▸ kpair_mem_canonicalRelHistory.mpr ⟨hγsα, rfl⟩,
              hMEq.symm ▸ hxγ⟩
          · intro γ M c' hMem hγβ x hxM
            have hValγ := (kpair_mem_canonicalRelHistory.mp hMem).2
            have hMEq : M = relativeConstructibleHierarchy A γ := by
              have := (kpair_iff.mp hValγ).1
              simpa [canonicalRelHistoryValue] using this
            rw [hXEq, mem_relativeConstructibleHierarchy_limit A hLimβ]
            exact ⟨γ, hγβ, hMEq ▸ hxM⟩
      · intro q hq
        obtain ⟨β', _, rfl⟩ := mem_canonicalRelHistory.mp hq
        exact ⟨β', canonicalRelHistoryValue A β', rfl, fun hEq ↦ hEq ▸ rfl⟩
    · intro β hβsα
      exact ⟨⟨β, canonicalRelHistoryValue A β⟩ₖ,
        kpair_mem_canonicalRelHistory.mpr ⟨hβsα, rfl⟩,
        β, canonicalRelHistoryValue A β, rfl, rfl⟩
    · have hMemA : ⟨α, canonicalRelHistoryValue A α⟩ₖ ∈ canonicalRelHistory A α :=
        kpair_mem_canonicalRelHistory.mpr ⟨mem_succ_self α, rfl⟩
      obtain ⟨_, X, cert, hEq⟩ := hRowsPair _ hMemA
      obtain ⟨_, hValEq⟩ := kpair_iff.mp hEq
      have hXEq : X = relativeConstructibleHierarchy A α := by
        have := (kpair_iff.mp hValEq).1
        simpa [canonicalRelHistoryValue] using this.symm
      exact ⟨⟨α, canonicalRelHistoryValue A α⟩ₖ, hMemA,
        α, canonicalRelHistoryValue A α, rfl, X, cert, hValEq, rfl, hXEq⟩

/-! ### Uniform Stage-Advance Bounds in `L_μ[A]` -/

theorem relativeConstructibleHierarchy_advance_mono (A : V) {α : V} (hα : IsOrdinal α)
    {k l : ℕ} (hkl : k ≤ l) :
    relativeConstructibleHierarchy A (constructibleStageAdvance α k) ⊆
      relativeConstructibleHierarchy A (constructibleStageAdvance α l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_refl _
  | succ l _ ih =>
    exact subset_trans ih
      (relativeConstructibleHierarchy_subset_succ A (constructibleStageAdvance_isOrdinal hα l))

theorem doubleton_mem_relativeConstructibleHierarchy_succ (A : V) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hy : y ∈ relativeConstructibleHierarchy A α) :
    doubleton x y ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  apply (godelDoubletonPresentation (V := V) Empty).mem_definablePowerSet_of_subset
    (relativeConstructibleHierarchy_isTransitive A hα) ![x, y]
    (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
  intro z hz
  exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)

theorem kpair_mem_relativeConstructibleHierarchy_advance_two (A : V) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hy : y ∈ relativeConstructibleHierarchy A α) :
    (⟨x, y⟩ₖ : V) ∈ relativeConstructibleHierarchy A (constructibleStageAdvance α 2) := by
  have hS := doubleton_mem_relativeConstructibleHierarchy_succ A hα hx hx
  have hSD : doubleton x x = ({x} : V) := by
    ext z; simp [mem_doubleton_iff, mem_singleton_iff]
  rw [hSD] at hS
  have hD := doubleton_mem_relativeConstructibleHierarchy_succ A hα hx hy
  simpa only [constructibleStageAdvance, SetTheory.kpair, pair_eq_doubleton] using
    doubleton_mem_relativeConstructibleHierarchy_succ A hα.succ hS hD

theorem insert_mem_relativeConstructibleHierarchy_succ (A : V) {α x s : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α)
    (hs : s ∈ relativeConstructibleHierarchy A α) :
    insert x s ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hSub : insert x s ⊆ relativeConstructibleHierarchy A α := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzs
    · exact hx
    · exact hTrans.transitive s hs z hzs
  let φ : Semisentence ℒₛₑₜ 3 :=
    .rel Language.Set.Rel.eq ![#0, #1] ⋎ .rel Language.Set.Rel.mem ![#0, #2]
  apply mem_definablePowerSet_of_evalInSet φ ![x, s]
    (Fin.cases hx (Fin.cases hs (fun i ↦ Fin.elim0 i))) hSub
  intro z _
  rw [mem_insert]
  simp only [φ, evalInSet_or_iff, evalInSet_rel_iff, Semiformula.eval_rel]
  rfl

theorem IsFinite.mem_relativeConstructibleHierarchy_succ_of_subset (A : V) {α s : V}
    (hα : IsOrdinal α) (hs : IsFinite s) (hSub : s ⊆ relativeConstructibleHierarchy A α) :
    s ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (relativeConstructibleHierarchy_isTransitive A hα)
  by_cases hα0 : α = 0
  · have hs0 : s = ∅ := by
      apply mem_ext; intro x
      refine ⟨fun hx ↦ ?_, fun hx ↦ (not_mem_empty hx).elim⟩
      have := hSub x hx
      rw [hα0, relativeConstructibleHierarchy_zero] at this
      exact this
    rw [hs0]
    exact mem_definablePowerSet_of_evalInSet ⊥ ![] (fun i ↦ Fin.elim0 i) (empty_subset _)
      (fun x hx ↦ by rw [hα0,
        relativeConstructibleHierarchy_zero] at hx; exact (not_mem_empty hx).elim)
  · have hClosed := internallyGodelGenerated_closed (relativeConstructibleHierarchy A α)
    have hDef : ℒₛₑₜ-predicate[V] (IsInternalGodelGenerated (relativeConstructibleHierarchy A α)) :=
      Language.DefinableRel.comp (P := IsInternalGodelGenerated)
        (Language.DefinableFunction.const (relativeConstructibleHierarchy A α))
        (Language.DefinableFunction.projection 0)
    have h0α : (0 : V) ∈ α := by
      let := hα
      rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with hLt | hEq | hGt
      · exact hLt
      · exact (hα0 hEq.symm).elim
      · rw [zero_def] at hGt; exact (not_mem_empty hGt).elim
    have hEmpty : IsInternalGodelGenerated (relativeConstructibleHierarchy A α) (∅ : V) :=
      internallyGodelGenerated_of_mem
        (by simpa [zero_def] using ordinal_subset_relativeConstructibleHierarchy A hα _ h0α)
    have hGen : IsInternalGodelGenerated (relativeConstructibleHierarchy A α) s :=
      hClosed.finite_set hDef hEmpty hs (fun x hx ↦ internallyGodelGenerated_of_mem (hSub x hx))
    exact hGen.mem_definablePowerSet (relativeConstructibleHierarchy_isTransitive A hα) hSub

/-- `allClosedInternalFormulas V ∈ L_{ω+1}[A]`. -/
theorem allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ (A : V) :
    allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ (ω : V)) := by
  rw [relativeConstructibleHierarchy_succ A IsOrdinal.ω,
    relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
  apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
    (isLimitOrdinal_omega (V := V)).transitive_cumulativeHierarchy
  have hSub : allClosedInternalFormulas V ⊆ cumulativeHierarchy (ω : V) := by
    intro z hz
    obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hz
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
      (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))
  let φ : Semisentence ℒₛₑₜ 1 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (boundedNumeralGraph 0 #2 ⋏
        (boundedKPairGraph #5 #4 #3 ⋏
          boundedInternalSetFormulaWitness.subst ![#2, #4, #3, #1, #0]))
  apply mem_definablePowerSet_of_evalInSet φ ![] (fun i ↦ Fin.elim0 i) hSub
  intro z hz
  have hTrans := (isLimitOrdinal_omega (V := V)).transitive_cumulativeHierarchy
  have hEval : evalInSet (cumulativeHierarchy (ω : V)) ![z] Empty.elim φ ↔
      ∃ n ∈ cumulativeHierarchy (ω : V), ∃ p ∈ cumulativeHierarchy (ω : V),
      ∃ e ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
      ∃ U' ∈ cumulativeHierarchy (ω : V),
        e = (0 : V) ∧ z = ⟨n, p⟩ₖ ∧
        V ⊧/![e, n, p, C, U'] boundedInternalSetFormulaWitness := by
    simp only [φ, evalInSet_exs_iff, evalInSet_and_iff]
    refine exists_congr fun n ↦ and_congr_right fun hn ↦
      exists_congr fun p ↦ and_congr_right fun hp ↦
      exists_congr fun e ↦ and_congr_right fun he ↦
      exists_congr fun C ↦ and_congr_right fun hC ↦
      exists_congr fun U' ↦ and_congr_right fun hU' ↦ ?_
    have hEnv : ∀ i : Fin 6, ![U', C, e, p, n, z] i ∈ cumulativeHierarchy (ω : V) :=
      Fin.cases hU' (Fin.cases hC (Fin.cases he (Fin.cases hp (Fin.cases hn
        (Fin.cases hz (fun i ↦ Fin.elim0 i))))))
    have h1 := (boundedNumeralGraph_membershipBounded 0 #2).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    have h2 := (boundedKPairGraph_membershipBounded #5 #4 #3).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    have h3 := (boundedInternalSetFormulaWitness_membershipBounded.subst
      (![#2, #4, #3, #1, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 6)).evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![U', C, e, p, n, z] Empty.elim
      hEnv (fun i ↦ Empty.elim i)
    rw [h1, h2, h3, eval_boundedNumeralGraph_iff, eval_boundedKPairGraph_iff,
      Semiformula.eval_substs]
    have hSubW : Semiterm.val ![U', C, e, p, n, z] Empty.elim ∘
        (![#2, #4, #3, #1, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 6) = ![e, n, p, C, U'] := by
      funext i; fin_cases i <;> rfl
    simp only [hSubW, Semiterm.val_bvar]
    rfl
  rw [hEval, mem_allClosedInternalFormulas]
  constructor
  · rintro ⟨n, p, rfl, hp⟩
    obtain ⟨C, hCHF, U', hU'HF, hWit⟩ :=
      hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    exact ⟨n, mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega,
      p, hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _),
      (0 : V), by simpa [zero_def] using (isLimitOrdinal_omega (V :=
        V)).empty_mem_cumulativeHierarchy,
      C, hCHF, U', hU'HF, rfl, rfl, by simpa [zero_def] using hWit⟩
  · rintro ⟨n, _, p, _, e, _, C, _, U', _, rfl, rfl, hWit⟩
    exact ⟨n, p, rfl, boundedInternalSetFormulaWitness_sound (by simpa [zero_def] using hWit)⟩

private theorem nativeAssignmentTruthFamily_allClosed_stageBounds
    (A : V) {μ N : V} (hμ : IsOrdinal μ) (hωμ : (ω : V) ⊆ μ)
    (hNSub : N ⊆ relativeConstructibleHierarchy A μ)
    (hNMem : N ∈ relativeConstructibleHierarchy A (succ μ)) :
    allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ μ) ∧
    internalFiniteAssignments N ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 4) ∧
    (∀ n p : V, IsInternalSetFormula (∅ : V) n p →
      nativeAssignmentTruthSlice N n p ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 5)) ∧
    (∀ n p v : V, IsInternalSetFormula (∅ : V) n p → v ∈ internalFiniteAssignments N →
      (evalInSet (relativeConstructibleHierarchy A (constructibleStageAdvance μ 8))
        ![N, n, p, v] Empty.elim nativeAssignmentTruthVerificationFormula ↔
        v ∈ nativeAssignmentTruthSlice N n p)) := by
  have hωSub : (ω : V) ⊆ relativeConstructibleHierarchy A μ := fun n hn ↦
    ordinal_subset_relativeConstructibleHierarchy A hμ n (hωμ n hn)
  have hVωSub : cumulativeHierarchy (ω : V) ⊆ relativeConstructibleHierarchy A μ := by
    rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
    exact relativeConstructibleHierarchy_mono A IsOrdinal.ω hμ hωμ
  have hFMem1 : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ μ) :=
    relativeConstructibleHierarchy_mono A IsOrdinal.ω.succ hμ.succ
      (fun x hx ↦ by
        rcases mem_succ_iff.mp hx with rfl | hxω
        · by_cases hEq : (ω : V) = μ
          · exact hEq ▸ mem_succ_self (ω : V)
          · have hLt : (ω : V) ∈ μ := by
              let := hμ
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := μ) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl μ (hωμ μ h3)).elim
            exact mem_succ_iff.mpr (Or.inr hLt)
        · exact mem_succ_iff.mpr (Or.inr (hωμ x hxω)))
      _ (allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A)
  have hTSub3 : internalFiniteAssignments N ⊆
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 3) := by
    intro t ht
    have hv := mem_internalFiniteAssignments_iff.mp ht
    let := IsFunction.of_mem hv.2
    have hFinT : IsFinite t :=
      IsFunction.finite_of_finite_domain (by
        rw [domain_eq_of_mem_function hv.2]; exact IsFinite.of_mem_ω hv.1)
    apply hFinT.mem_relativeConstructibleHierarchy_succ_of_subset A
      (constructibleStageAdvance_isOrdinal hμ 2)
    intro p hp
    obtain ⟨i, hi, x, hx, rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hv.2).1 p hp)
    exact kpair_mem_relativeConstructibleHierarchy_advance_two A hμ
      (hωSub i (IsOrdinal.ω.transitive _ hv.1 i hi)) (hNSub x hx)
  have hTMem4 : internalFiniteAssignments N ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 4) := by
    change internalFiniteAssignments N ∈
      relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 3))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 3)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 3))
    exact internalFiniteAssignments_mem_definablePowerSet_of_subset
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 3))
      (subset_trans hωSub (relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 3 by decide)))
      (relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 3 by decide) _ hNMem)
      hTSub3
  have hSlice5 : ∀ n p : V, IsInternalSetFormula (∅ : V) n p →
      nativeAssignmentTruthSlice N n p ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) := by
    intro n p hp
    change nativeAssignmentTruthSlice N n p ∈
      relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 4))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 4)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A)
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 4))
    exact nativeAssignmentTruthSlice_mem_definablePowerSet
      (relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 4))
      (relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 4 by decide) _ hNMem)
      hTMem4 hp
  have hFiniteFam8 : ∀ C U' : V, C ∈ cumulativeHierarchy (ω : V) →
      IsSupportedInternalSetFormulaCertificate (∅ : V) C U' →
      range (nativeAssignmentTruthFamily N C) ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance μ 6) ∧
        nativeAssignmentTruthFamily N C ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance μ 8) := by
    intro C U' hCHF hCert
    have hCFin : IsFinite C := isFinite_of_mem_cumulativeHierarchy_omega hCHF
    have hRangeFin : IsFinite (range (nativeAssignmentTruthFamily N C)) :=
      (nativeAssignmentTruthFamily.isFunction N C).range_isFinite (by simpa using hCFin)
    have hRangeSub5 : range (nativeAssignmentTruthFamily N C) ⊆
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) := by
      intro S hS
      obtain ⟨c, hc⟩ := mem_range_iff.mp hS
      obtain ⟨hcC, rfl⟩ := kpair_mem_nativeAssignmentTruthFamily.mp hc
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert c hcC
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSlice5 n p (hCert.forget.formula hcC)
    have hRange6 : range (nativeAssignmentTruthFamily N C) ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 6) :=
      hRangeFin.mem_relativeConstructibleHierarchy_succ_of_subset A
        (constructibleStageAdvance_isOrdinal hμ 5) hRangeSub5
    have hFamSub7 : nativeAssignmentTruthFamily N C ⊆
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 7) := by
      intro z hz
      obtain ⟨c, hcC, rfl⟩ := mem_classFunctionRestriction.mp hz
      have hc5 : c ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 5 by decide) c
          (hVωSub c (isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive C hCHF c hcC))
      obtain ⟨n, _, p, _, rfl, _⟩ := hCert c hcC
      have hS5 := hSlice5 n p (hCert.forget.formula hcC)
      simpa only [constructibleStageAdvance, kpair.π₁_kpair, kpair.π₂_kpair] using
        kpair_mem_relativeConstructibleHierarchy_advance_two A
          (constructibleStageAdvance_isOrdinal hμ 5) hc5 hS5
    have hFam8 : nativeAssignmentTruthFamily N C ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 8) :=
      (nativeAssignmentTruthFamily_finite hCFin).mem_relativeConstructibleHierarchy_succ_of_subset A
        (constructibleStageAdvance_isOrdinal hμ 7) hFamSub7
    exact ⟨hRange6, hFam8⟩
  let M8 := relativeConstructibleHierarchy A (constructibleStageAdvance μ 8)
  have hM8Trans : IsTransitive M8 :=
    relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 8)
  refine ⟨hFMem1, hTMem4, hSlice5, ?_⟩
  intro n p v hp hvT
  have hNM8 : N ∈ M8 :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hNMem
  have hnM8 : n ∈ M8 :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
      (hωSub n hp.context_mem_omega)
  have hpM8 : p ∈ M8 :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
      (hVωSub p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)))
  have hvM8 : v ∈ M8 :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 3 ≤ 8 by decide) _ (hTSub3 v hvT)
  constructor
  · intro hVer
    have hSound := evalInSet_nativeAssignmentTruthVerificationFormula_sound hM8Trans
      ![N, n, p, v] (Fin.cases hNM8 (Fin.cases hnM8 (Fin.cases hpM8
        (Fin.cases hvM8 (fun i ↦ Fin.elim0 i))))) hVer
    exact mem_nativeAssignmentTruthSlice.mpr hSound
  · intro hvS
    obtain ⟨C, hCHF, U', hU'HF, hWit⟩ :=
      hp.exists_hf_bounded_certificate_of_free_codes (empty_subset _)
    obtain ⟨hCert, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp hWit
    obtain ⟨hW6, hH8⟩ := hFiniteFam8 C U' hCHF hCert
    have hZM8 : (∅ : V) ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
        (hVωSub ∅ (isLimitOrdinal_omega (V := V)).empty_mem_cumulativeHierarchy)
    have hCM8 : C ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _ (hVωSub C hCHF)
    have hU'M8 : U' ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _ (hVωSub U' hU'HF)
    have hTM8 : internalFiniteAssignments N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 4 ≤ 8 by decide) _ hTMem4
    have hWM8 : range (nativeAssignmentTruthFamily N C) ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 6 ≤ 8 by decide) _ hW6
    simp only [nativeAssignmentTruthVerificationFormula, evalInSet_exs_iff]
    refine ⟨∅, hZM8, C, hCM8, U', hU'M8, internalFiniteAssignments N, hTM8,
      range (nativeAssignmentTruthFamily N C), hWM8, nativeAssignmentTruthFamily N C, hH8, ?_⟩
    have hEnv : ∀ i : Fin 10,
        (nativeAssignmentTruthFamily N C :> range (nativeAssignmentTruthFamily N C) :>
          internalFiniteAssignments N :> U' :> C :> (∅ : V) :> ![N, n, p, v]) i ∈ M8 :=
      Fin.cases hH8 (Fin.cases hWM8 (Fin.cases hTM8 (Fin.cases hU'M8 (Fin.cases hCM8
        (Fin.cases hZM8 (Fin.cases hNM8 (Fin.cases hnM8 (Fin.cases hpM8
          (Fin.cases hvM8 (fun i ↦ Fin.elim0 i))))))))))
    rw [boundedNativeAssignmentTruthRoot_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)]
    have hLk : NativeAssignmentTruthLookup (nativeAssignmentTruthFamily N C) C n p
        (nativeAssignmentTruthSlice N n p) :=
      ⟨hRoot, kpair_mem_nativeAssignmentTruthFamily.mpr
        ⟨hRoot, by simp only [kpair.π₁_kpair, kpair.π₂_kpair]⟩⟩
    exact (eval_boundedNativeAssignmentTruthRoot_iff _).mpr
      ⟨nativeAssignmentTruthFamily_satisfies_certificate hCert,
        nativeAssignmentTruthSlice N n p, mem_range_of_kpair_mem hLk.2, hLk, hvS⟩

/-- Given `ω ⊆ μ`, `N ⊆ L_μ[A]`, and `N ∈ L_{μ+1}[A]`, the full closed truth family
`nativeAssignmentTruthFamily N (allClosedInternalFormulas V)` lies in `L_{μ+9}[A]`
and its range lies in `L_{μ+10}[A]`. -/
theorem nativeAssignmentTruthFamily_allClosed_mem_relativeConstructibleHierarchy
    (A : V) {μ N : V} (hμ : IsOrdinal μ) (hωμ : (ω : V) ⊆ μ)
    (hNSub : N ⊆ relativeConstructibleHierarchy A μ)
    (hNMem : N ∈ relativeConstructibleHierarchy A (succ μ)) :
    internalFiniteAssignments N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 4) ∧
    nativeAssignmentTruthFamily N (allClosedInternalFormulas V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) ∧
    range (nativeAssignmentTruthFamily N (allClosedInternalFormulas V)) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 10) := by
  have hωSub : (ω : V) ⊆ relativeConstructibleHierarchy A μ := fun n hn ↦
    ordinal_subset_relativeConstructibleHierarchy A hμ n (hωμ n hn)
  have hVωSub : cumulativeHierarchy (ω : V) ⊆ relativeConstructibleHierarchy A μ := by
    rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
    exact relativeConstructibleHierarchy_mono A IsOrdinal.ω hμ hωμ
  obtain ⟨hFMem1, hTMem4, hSlice5, hLocalVer⟩ :=
    nativeAssignmentTruthFamily_allClosed_stageBounds A hμ hωμ hNSub hNMem
  let M8 := relativeConstructibleHierarchy A (constructibleStageAdvance μ 8)
  have hM8Trans : IsTransitive M8 :=
    relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 8)
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  have hHSub8 : H ⊆ M8 := by
    intro z hz
    obtain ⟨c, hcF, rfl⟩ := mem_classFunctionRestriction.mp hz
    obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
    have hc5 : (⟨n, p⟩ₖ : V) ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 5) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 5 by decide) _
        (hVωSub _ (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega hp.context_mem_omega)
          (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _))))
    have hPair7 : (⟨⟨n, p⟩ₖ, nativeAssignmentTruthSlice N (kpair.π₁ ⟨n, p⟩ₖ) (kpair.π₂ ⟨n,
      p⟩ₖ)⟩ₖ : V) ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 7) := by
      simpa only [constructibleStageAdvance, kpair.π₁_kpair, kpair.π₂_kpair] using
        kpair_mem_relativeConstructibleHierarchy_advance_two A
          (constructibleStageAdvance_isOrdinal hμ 5) hc5 (hSlice5 n p hp)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 7 ≤ 8 by decide) _ hPair7
  have hHMem9 : H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) := by
    change H ∈ relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 8))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 8)]
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A) hM8Trans
    -- Parameters in M8: (F, N, T) = (#1, #2, #3); target variable z = #0.
    let φH : Semisentence ℒₛₑₜ 4 :=
      ∃¹ ∃¹ ∃¹ ∃¹
        (boundedKPairGraph #1 #3 #2 ⋏
          (.rel Language.Set.Rel.mem ![#1, #5] ⋏
            (boundedKPairGraph #4 #1 #0 ⋏
              (membershipBall #0 (.rel Language.Set.Rel.mem ![#0, #8]) ⋏
                membershipBall #7
                  ((.rel Language.Set.Rel.mem ![#0, #1]) 🡘
                    nativeAssignmentTruthVerificationFormula.subst ![#7, #4, #3, #0])))))
    have hFM8 : allClosedInternalFormulas V ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hFMem1
    have hNM8 : N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 8 by decide) _ hNMem
    have hTM8 : internalFiniteAssignments N ∈ M8 :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 4 ≤ 8 by decide) _ hTMem4
    apply mem_definablePowerSet_of_evalInSet φH
      ![allClosedInternalFormulas V, N, internalFiniteAssignments N]
      (Fin.cases hFM8 (Fin.cases hNM8 (Fin.cases hTM8 (fun i ↦ Fin.elim0 i)))) hHSub8
    intro z hzM8
    have hBallEval : ∀ {k : ℕ} (e : Fin k → V) (he : ∀ i, e i ∈ M8) (t : Semiterm ℒₛₑₜ Empty k)
        (ψ : Semisentence ℒₛₑₜ (k + 1)),
        evalInSet M8 e Empty.elim (membershipBall t ψ) ↔
          ∀ v ∈ t.val e Empty.elim, evalInSet M8 (v :> e) Empty.elim ψ := by
      intro k e he t ψ
      have htM : t.val e Empty.elim ∈ M8 := by
        cases t with
        | bvar i => exact he i
        | fvar a => exact Empty.elim a
        | func f _ => exact Empty.elim f
      have hVal : ∀ v : V,
          Semiterm.val (v :> e) Empty.elim ∘
            (![#0, Rew.bShift t] : Fin 2 → Semiterm ℒₛₑₜ Empty (k + 1)) =
            ![v, t.val e Empty.elim] := by
        intro v
        funext i
        fin_cases i
        · rfl
        · cases t with
          | bvar j => rfl
          | fvar a => exact Empty.elim a
          | func f _ => exact Empty.elim f
      simp only [membershipBall, evalInSet_all_iff, evalInSet_or_iff, evalInSet_nrel_iff]
      constructor
      · intro hAll v hv
        have hDisj := hAll v (hM8Trans.transitive _ htM v hv)
        have hNotMem : ¬ Semiformula.Eval (M := V) (v :> e) Empty.elim
            (.nrel Language.Set.Rel.mem ![#0, Rew.bShift t]) := by
          rw [Semiformula.eval_nrel, hVal]
          exact not_not.mpr hv
        exact hDisj.resolve_left hNotMem
      · intro hAll v _
        by_cases hv : v ∈ t.val e Empty.elim
        · exact Or.inr (hAll v hv)
        · left; rw [Semiformula.eval_nrel, hVal]; exact hv
    have hEval : evalInSet M8 ![z, allClosedInternalFormulas V, N, internalFiniteAssignments N]
        Empty.elim φH ↔
        ∃ n ∈ M8, ∃ p ∈ M8, ∃ c ∈ M8, ∃ S ∈ M8,
          c = ⟨n, p⟩ₖ ∧ c ∈ allClosedInternalFormulas V ∧ z = ⟨c, S⟩ₖ ∧
          S ⊆ internalFiniteAssignments N ∧
          ∀ v ∈ internalFiniteAssignments N,
            v ∈ S ↔ evalInSet M8 ![N, n, p,
              v] Empty.elim nativeAssignmentTruthVerificationFormula := by
      simp only [φH, evalInSet_exs_iff, evalInSet_and_iff]
      refine exists_congr fun n ↦ and_congr_right fun hn ↦
        exists_congr fun p ↦ and_congr_right fun hp ↦
        exists_congr fun c ↦ and_congr_right fun hc ↦
        exists_congr fun S ↦ and_congr_right fun hS ↦ ?_
      have hEnv : ∀ i : Fin 8,
          ![S, c, p, n, z, allClosedInternalFormulas V, N, internalFiniteAssignments N] i ∈ M8 :=
        Fin.cases hS (Fin.cases hc (Fin.cases hp (Fin.cases hn (Fin.cases hzM8
          (Fin.cases hFM8 (Fin.cases hNM8 (Fin.cases hTM8 (fun i ↦ Fin.elim0 i))))))))
      have h1 := (boundedKPairGraph_membershipBounded #1 #3 #2).evalInSet_iff
        (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)
      have h2 := (boundedKPairGraph_membershipBounded #4 #1 #0).evalInSet_iff
        (fun a ha b hb ↦ hM8Trans.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ Empty.elim i)
      rw [h1, h2, eval_boundedKPairGraph_iff, eval_boundedKPairGraph_iff,
        evalInSet_rel_iff, hBallEval _ hEnv, hBallEval _ hEnv]
      refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_)))
      · simp only [evalInSet_rel_iff, subset_def]
        rfl
      · refine forall₂_congr fun v hvT ↦ ?_
        have hEnv9 : ∀ i : Fin 9,
            (v :> ![S, c, p, n, z, allClosedInternalFormulas V, N,
              internalFiniteAssignments N]) i ∈ M8 :=
          Fin.cases (hM8Trans.transitive _ hTM8 v hvT) hEnv
        rw [evalInSet_iff_iff _ hEnv9, evalInSet_rel_iff,
          evalInSet_closed_subst M8 nativeAssignmentTruthVerificationFormula
            (![#7, #4, #3, #0] : Fin 4 → Semiterm ℒₛₑₜ Empty 9) _ hEnv9]
        have hSubV : (fun i : Fin 4 ↦ Semiterm.val (v :> ![S, c, p, n, z,
          allClosedInternalFormulas V, N, internalFiniteAssignments N])
              Empty.elim ((![#7, #4, #3, #0] : Fin 4 → Semiterm ℒₛₑₜ Empty 9) i)) = ![N, n, p,
                v] := by
          funext i; fin_cases i <;> rfl
        rw [hSubV]
        rfl
    rw [hEval]
    constructor
    · intro hzH
      obtain ⟨c, hcF, rfl⟩ := mem_classFunctionRestriction.mp hzH
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
      have hnM8 : n ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
          (hωSub n hp.context_mem_omega)
      have hpM8 : p ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 8 by decide) _
          (hVωSub p (hp.mem_cumulativeHierarchy_omega_of_free_codes (empty_subset _)))
      have hcM8 : (⟨n, p⟩ₖ : V) ∈ M8 := hM8Trans.transitive _ hFM8 _ hcF
      have hSM8 : nativeAssignmentTruthSlice N n p ∈ M8 :=
        relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 8 by decide) _ (hSlice5 n p hp)
      refine ⟨n, hnM8, p, hpM8, ⟨n, p⟩ₖ, hcM8, nativeAssignmentTruthSlice N n p, hSM8,
        rfl, hcF, by simp only [kpair.π₁_kpair, kpair.π₂_kpair],
        nativeAssignmentTruthSlice_subset N n p, ?_⟩
      intro v hvT
      exact (hLocalVer n p v hp hvT).symm
    · rintro ⟨n, _, p, _, c, _, S, _, rfl, hcF, rfl, hST, hEquiv⟩
      have hp := kpair_mem_allClosedInternalFormulas.mp hcF
      have hSEq : S = nativeAssignmentTruthSlice N n p := by
        apply mem_ext; intro v
        constructor
        · intro hvS
          exact (hLocalVer n p v hp (hST v hvS)).mp ((hEquiv v (hST v hvS)).mp hvS)
        · intro hvSl
          have hvT := nativeAssignmentTruthSlice_subset N n p v hvSl
          exact (hEquiv v hvT).mpr ((hLocalVer n p v hp hvT).mpr hvSl)
      rw [hSEq]
      exact kpair_mem_nativeAssignmentTruthFamily.mpr
        ⟨hcF, by simp only [kpair.π₁_kpair, kpair.π₂_kpair]⟩
  have hWMem10 : range H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 10) := by
    change range H ∈ relativeConstructibleHierarchy A (succ (constructibleStageAdvance μ 9))
    rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hμ 9)]
    have hTrans9 :=
      relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hμ 9)
    apply definablePowerSet_subset_relativeDefinablePowerSet (A := A) hTrans9
    have hWSub9 : range H ⊆ relativeConstructibleHierarchy A (constructibleStageAdvance μ 9) := by
      intro S hS
      obtain ⟨c, hc⟩ := mem_range_iff.mp hS
      obtain ⟨hcF, rfl⟩ := kpair_mem_nativeAssignmentTruthFamily.mp hc
      obtain ⟨n, p, rfl, hp⟩ := mem_allClosedInternalFormulas.mp hcF
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 9 by decide) _
        (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hSlice5 n p hp)
    let φW : Semisentence ℒₛₑₜ 2 := boundedRangeMemGraph #0 #1
    apply mem_definablePowerSet_of_evalInSet φW ![H]
      (Fin.cases hHMem9 (fun i ↦ Fin.elim0 i)) hWSub9
    intro S hS9
    rw [(boundedRangeMemGraph_membershipBounded #0 #1).evalInSet_iff
      (fun a ha b hb ↦ hTrans9.transitive a ha b hb) ![S, H] Empty.elim
      (Fin.cases hS9 (Fin.cases hHMem9 (fun i ↦ Fin.elim0 i))) (fun i ↦ Empty.elim i),
      eval_boundedRangeMemGraph_iff]
    rfl
  exact ⟨hTMem4, hHMem9, hWMem10⟩

/-- Uniform stage placement for the canonical step certificate `canonicalRelDefStepCert A (L_β[A])`:
whenever `β ⊆ μ` and `ω ⊆ μ`, it lies in `L_{μ + 19}[A]`. -/
theorem canonicalRelDefStepCert_mem_relativeConstructibleHierarchy (A : V) {β μ : V}
    (hβ : IsOrdinal β) (hμ : IsOrdinal μ) (hβμ : β ⊆ μ) (hωμ : (ω : V) ⊆ μ) :
    canonicalRelDefStepCert A (relativeConstructibleHierarchy A β) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
  let M := relativeConstructibleHierarchy A β
  let I := A ∩ M
  let N := insert I M
  let H := nativeAssignmentTruthFamily N (allClosedInternalFormulas V)
  have hMSub : M ⊆ relativeConstructibleHierarchy A μ :=
    relativeConstructibleHierarchy_mono A hβ hμ hβμ
  have hIMem1 : I ∈ relativeConstructibleHierarchy A (succ μ) := by
    have hIβ : I ∈ relativeConstructibleHierarchy A (succ β) := by
      rw [relativeConstructibleHierarchy_succ A hβ]
      exact inter_mem_relativeDefinablePowerSet (A :=
        A) (relativeConstructibleHierarchy_isTransitive A hβ)
    exact relativeConstructibleHierarchy_mono A hβ.succ hμ.succ
      (fun x hx ↦ by
        rcases mem_succ_iff.mp hx with hEqx | hxβ
        · rw [hEqx]
          by_cases hEq : β = μ
          · exact hEq ▸ mem_succ_self β
          · have hLt : β ∈ μ := by
              let := hβ; let := hμ
              rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl μ (hβμ μ h3)).elim
            exact mem_succ_iff.mpr (Or.inr hLt)
        · exact mem_succ_iff.mpr (Or.inr (hβμ x hxβ)))
      _ hIβ
  have hMMem1 : M ∈ relativeConstructibleHierarchy A (succ μ) := by
    by_cases hEq : β = μ
    · subst hEq; exact relativeConstructibleHierarchy_mem_succ A hβ
    · have hLt : β ∈ μ := by
        let := hβ; let := hμ
        rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
        · exact h1
        · exact (hEq h2).elim
        · exact (mem_irrefl μ (hβμ μ h3)).elim
      exact relativeConstructibleHierarchy_subset_succ A hμ _
        (relativeConstructibleHierarchy_mem_of_mem A hμ hLt)
  have hNSub1 : N ⊆ relativeConstructibleHierarchy A (succ μ) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxM
    · exact hIMem1
    · exact relativeConstructibleHierarchy_subset_succ A hμ x (hMSub x hxM)
  have hNMem2 : N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 2) :=
    insert_mem_relativeConstructibleHierarchy_succ A hμ.succ hIMem1 hMMem1
  have hωμ1 : (ω : V) ⊆ succ μ := fun n hn ↦ mem_succ_iff.mpr (Or.inr (hωμ n hn))
  obtain ⟨hT5, hH10, hW11⟩ :=
    nativeAssignmentTruthFamily_allClosed_mem_relativeConstructibleHierarchy A hμ.succ hωμ1
      hNSub1 hNMem2
  have hWH13 : (⟨range H, H⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 13) := by
    have hH11 : H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 11) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 10 ≤ 11 by decide) _
        (by simpa [constructibleStageAdvance] using hH10)
    have hW11' : range H ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 11) := by
      simpa [constructibleStageAdvance] using hW11
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 11) hW11' hH11
  have hTWH15 : (⟨internalFiniteAssignments N, ⟨range H, H⟩ₖ⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 15) := by
    have hT13 : internalFiniteAssignments N ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance μ 13) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 5 ≤ 13 by decide) _
        (by simpa [constructibleStageAdvance] using hT5)
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 13) hT13 hWH13
  have hNTWH17 : (⟨N, ⟨internalFiniteAssignments N, ⟨range H, H⟩ₖ⟩ₖ⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 17) := by
    have hN15 : N ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 15) :=
      relativeConstructibleHierarchy_advance_mono A hμ (show 2 ≤ 15 by decide) _ hNMem2
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 15) hN15 hTWH15
  have hI17 : I ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 17) :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 17 by decide) _ hIMem1
  simpa [canonicalRelDefStepCert, M, I, N, H, constructibleStageAdvance] using
    kpair_mem_relativeConstructibleHierarchy_advance_two A
      (constructibleStageAdvance_isOrdinal hμ 17) hI17 hNTWH17

/-- Uniform row bound: for `β ⊆ μ` and `ω ⊆ μ`, the row `⟨β, canonicalRelHistoryValue A β⟩ₖ`
lies in `L_{μ + 23}[A]`. -/
theorem canonicalRelHistoryRow_mem_relativeConstructibleHierarchy (A : V) {β μ : V}
    (hβ : IsOrdinal β) (hμ : IsOrdinal μ) (hβμ : β ⊆ μ) (hωμ : (ω : V) ⊆ μ) :
    (⟨β, canonicalRelHistoryValue A β⟩ₖ : V) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 23) := by
  have hβ19 : β ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    have hβ1 : β ∈ relativeConstructibleHierarchy A (succ μ) := by
      by_cases hEq : β = μ
      · subst hEq; exact ordinal_mem_relativeConstructibleHierarchy_succ A hβ
      · have hLt : β ∈ μ := by
          let := hβ; let := hμ
          rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
          · exact h1
          · exact (hEq h2).elim
          · exact (mem_irrefl μ (hβμ μ h3)).elim
        exact relativeConstructibleHierarchy_subset_succ A hμ _
          (ordinal_subset_relativeConstructibleHierarchy A hμ β hLt)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 19 by decide) _ hβ1
  have hStage19 : relativeConstructibleHierarchy A β ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    have hStage1 : relativeConstructibleHierarchy A β ∈
        relativeConstructibleHierarchy A (succ μ) := by
      by_cases hEq : β = μ
      · subst hEq; exact relativeConstructibleHierarchy_mem_succ A hβ
      · have hLt : β ∈ μ := by
          let := hβ; let := hμ
          rcases IsOrdinal.mem_trichotomy (α := β) (β := μ) with h1 | h2 | h3
          · exact h1
          · exact (hEq h2).elim
          · exact (mem_irrefl μ (hβμ μ h3)).elim
        exact relativeConstructibleHierarchy_subset_succ A hμ _
          (relativeConstructibleHierarchy_mem_of_mem A hμ hLt)
    exact relativeConstructibleHierarchy_advance_mono A hμ (show 1 ≤ 19 by decide) _ hStage1
  have hCert19 : kpair.π₂ (canonicalRelHistoryValue A β) ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 19) := by
    by_cases h0 : β = 0
    · rw [h0, canonicalRelHistoryValue_zero, kpair.π₂_kpair]
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 19 by decide) _
        (by
          rw [← zero_def]
          exact ordinal_subset_relativeConstructibleHierarchy A hμ 0 (hωμ 0 zero_mem_ω))
    by_cases hS : ∃ γ, β = succ γ
    · obtain ⟨γ, rfl⟩ := hS
      have hγ : IsOrdinal γ := hβ.of_mem (mem_succ_self γ)
      rw [canonicalRelHistoryValue_succ A hγ, kpair.π₂_kpair]
      have hγμ : γ ⊆ μ := fun x hx ↦ hβμ x (mem_succ_iff.mpr (Or.inr hx))
      exact canonicalRelDefStepCert_mem_relativeConstructibleHierarchy A hγ hμ hγμ hωμ
    · have hLimβ : IsLimitOrdinal β :=
        ⟨hβ, zero_def (V := V) ▸ h0, fun x hx ↦ by
          let := (hβ).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hS ⟨x, h.symm⟩).elim
          · exact h⟩
      rw [canonicalRelHistoryValue_limit A hLimβ, kpair.π₂_kpair]
      exact relativeConstructibleHierarchy_advance_mono A hμ (show 0 ≤ 19 by decide) _
        (by
          rw [← zero_def]
          exact ordinal_subset_relativeConstructibleHierarchy A hμ 0 (hωμ 0 zero_mem_ω))
  have hVal21 : canonicalRelHistoryValue A β ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance μ 21) := by
    have hEq : canonicalRelHistoryValue A β =
        ⟨relativeConstructibleHierarchy A β, kpair.π₂ (canonicalRelHistoryValue A β)⟩ₖ := by
      simp [canonicalRelHistoryValue]
    rw [hEq]
    simpa [constructibleStageAdvance] using
      kpair_mem_relativeConstructibleHierarchy_advance_two A
        (constructibleStageAdvance_isOrdinal hμ 19) hStage19 hCert19
  have hβ21 : β ∈ relativeConstructibleHierarchy A (constructibleStageAdvance μ 21) :=
    relativeConstructibleHierarchy_advance_mono A hμ (show 19 ≤ 21 by decide) _ hβ19
  simpa [constructibleStageAdvance] using
    kpair_mem_relativeConstructibleHierarchy_advance_two A
      (constructibleStageAdvance_isOrdinal hμ 21) hβ21 hVal21

/-- For every `n ∈ ω`, the finite canonical history `canonicalRelHistory A n`
lies in `L_{ω+24}[A]`. -/
theorem canonicalRelHistory_mem_omega_advance_24 (A : V) {n : V} (hn : n ∈ (ω : V)) :
    canonicalRelHistory A n ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance (ω : V) 24) := by
  let : IsFunction (canonicalRelHistory A n) := classFunctionRestriction.isFunction _ _ _
  have hFin : IsFinite (canonicalRelHistory A n) :=
    IsFunction.finite_of_finite_domain (by
      rw [canonicalRelHistory, domain_classFunctionRestriction]
      exact IsFinite.of_mem_ω (ω_succ_closed hn))
  apply hFin.mem_relativeConstructibleHierarchy_succ_of_subset A
    (constructibleStageAdvance_isOrdinal IsOrdinal.ω 23)
  intro p hp
  obtain ⟨k, hksn, rfl⟩ := mem_canonicalRelHistory.mp hp
  have hkω : k ∈ (ω : V) := IsOrdinal.ω.transitive (succ n) (ω_succ_closed hn) k hksn
  exact canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A (IsOrdinal.nat hkω)
    IsOrdinal.ω (IsOrdinal.ω.transitive k hkω) (subset_refl _)

/-- Uniform stage placement for every canonical history `canonicalRelHistory A α` with `ω ⊆ α`:
`canonicalRelHistory A α ∈ L_{α + 25}[A]`. -/
theorem canonicalRelHistory_mem_advance_25 (A : V) {α : V} (hα : IsOrdinal α) (hωα : (ω : V) ⊆ α) :
    canonicalRelHistory A α ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance α 25) := by
  have hAll : ∀ α : Ordinal V, (ω : V) ⊆ α.val →
      canonicalRelHistory A α.val ∈
        relativeConstructibleHierarchy A (constructibleStageAdvance α.val 25) := by
    apply transfinite_induction
      (P := fun α ↦ (ω : V) ⊆ α →
        canonicalRelHistory A α ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance α 25)) (by zdef)
    intro αOrd ih hωα
    let α := αOrd.val
    have hα : IsOrdinal α := αOrd.ordinal
    change canonicalRelHistory A α ∈
      relativeConstructibleHierarchy A (constructibleStageAdvance α 25)
    by_cases h0 : α = 0
    · have hMem : (0 : V) ∈ α := hωα (0 : V) zero_mem_ω
      rw [h0, zero_def] at hMem
      exact (not_mem_empty hMem).elim
    by_cases hS : ∃ γ, α = succ γ
    · obtain ⟨γ, hαSucc⟩ := hS
      have hγ : IsOrdinal γ := hα.of_mem (hαSucc ▸ mem_succ_self γ)
      have hωγ : (ω : V) ⊆ γ := by
        intro n hn
        have hsn : succ n ∈ succ γ := hαSucc ▸ hωα (succ n) (ω_succ_closed hn)
        rcases mem_succ_iff.mp hsn with hEq | hLt
        · exact hEq ▸ mem_succ_self n
        · exact hγ.transitive (succ n) hLt n (mem_succ_self n)
      have hγLt : γ ∈ αOrd.val := by
        change γ ∈ α
        rw [hαSucc]
        exact mem_succ_self γ
      have hPrev : canonicalRelHistory A γ ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance γ 25) :=
        ih ⟨γ, hγ⟩ (Ordinal.lt_def.mpr hγLt) hωγ
      have hRow : (⟨succ γ, canonicalRelHistoryValue A (succ γ)⟩ₖ : V) ∈
          relativeConstructibleHierarchy A (constructibleStageAdvance γ 25) := by
        have hRow24 := canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hγ.succ hγ.succ
          (subset_refl _) (fun n hn ↦ mem_succ_iff.mpr (Or.inr (hωγ n hn)))
        exact relativeConstructibleHierarchy_advance_mono A hγ (show 24 ≤ 25 by decide) _
          (by simpa [constructibleStageAdvance] using hRow24)
      have hEqIns : canonicalRelHistory A (succ γ) =
          insert ⟨succ γ, canonicalRelHistoryValue A (succ γ)⟩ₖ
            (canonicalRelHistory A γ) := by
        apply mem_ext; intro p
        simp only [mem_canonicalRelHistory, mem_insert, mem_succ_iff]
        constructor
        · rintro ⟨β, rfl | hβ, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨β, hβ, rfl⟩
        · rintro (rfl | ⟨β, hβ, rfl⟩)
          · exact ⟨succ γ, Or.inl rfl, rfl⟩
          · exact ⟨β, Or.inr hβ, rfl⟩
      rw [hαSucc, hEqIns]
      simpa [constructibleStageAdvance] using
        insert_mem_relativeConstructibleHierarchy_succ A
          (constructibleStageAdvance_isOrdinal hγ 25) hRow hPrev
    · -- Limit ordinal `α` with `ω ⊆ α` (`α = ω` or `ω ∈ α`).
      have hLimα : IsLimitOrdinal α :=
        ⟨hα, zero_def (V := V) ▸ h0, fun x hx ↦ by
          let := (hα).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hS ⟨x, h.symm⟩).elim
          · exact h⟩
      let M24 := relativeConstructibleHierarchy A (constructibleStageAdvance α 24)
      have hM24Trans : IsTransitive M24 :=
        relativeConstructibleHierarchy_isTransitive A (constructibleStageAdvance_isOrdinal hα 24)
      have hPrevMem : ∀ β ∈ α, canonicalRelHistory A β ∈ M24 := by
        intro β hβα
        have hβ : IsOrdinal β := hα.of_mem hβα
        by_cases hβω : β ∈ (ω : V)
        · exact relativeConstructibleHierarchy_mono A
            (constructibleStageAdvance_isOrdinal IsOrdinal.ω 24)
            (constructibleStageAdvance_isOrdinal hα 24)
            (by
              have hStep : ∀ k : ℕ, constructibleStageAdvance (ω : V) k ⊆
                  constructibleStageAdvance α k := by
                intro k; induction k with
                | zero => exact hωα
                | succ k ihk =>
                  intro x hx
                  rcases mem_succ_iff.mp hx with hEqx | hLt
                  · rw [hEqx]
                    by_cases hEq : constructibleStageAdvance (ω : V) k =
                      constructibleStageAdvance α k
                    · exact hEq ▸ mem_succ_self _
                    · have hLt' : constructibleStageAdvance (ω : V) k ∈
                          constructibleStageAdvance α k := by
                        let := constructibleStageAdvance_isOrdinal (IsOrdinal.ω (V := V)) k
                        let := constructibleStageAdvance_isOrdinal hα k
                        rcases IsOrdinal.mem_trichotomy
                          (α := constructibleStageAdvance (ω : V) k)
                          (β := constructibleStageAdvance α k) with h1 | h2 | h3
                        · exact h1
                        · exact (hEq h2).elim
                        · exact (mem_irrefl _ (ihk _ h3)).elim
                      exact mem_succ_iff.mpr (Or.inr hLt')
                  · exact mem_succ_iff.mpr (Or.inr (ihk x hLt))
              exact hStep 24)
            _ (canonicalRelHistory_mem_omega_advance_24 A hβω)
        · have hωβ : (ω : V) ⊆ β := by
            let := hβ
            rcases IsOrdinal.mem_trichotomy (α := β) (β := (ω : V)) with h1 | rfl | h3
            · exact (hβω h1).elim
            · exact subset_refl _
            · exact hβ.transitive (ω : V) h3
          have hβ25 := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα) hωβ
          have hβ25α : constructibleStageAdvance β 25 ∈ α :=
            constructibleStageAdvance_mem_limit hLimα hβα 25
          exact relativeConstructibleHierarchy_advance_mono A hα (show 0 ≤ 24 by decide) _
            (relativeConstructibleHierarchy_subset_of_mem A hα hβ25α _ hβ25)
      have hSub24 : canonicalRelHistory A α ⊆ M24 := by
        intro p hp
        obtain ⟨β, hβsα, rfl⟩ := mem_canonicalRelHistory.mp hp
        have hβ : IsOrdinal β := hα.succ.of_mem hβsα
        have hβSub : β ⊆ α := by
          rcases mem_succ_iff.mp hβsα with hEq | hβα
          · rw [hEq]
          · exact hα.transitive β hβα
        exact relativeConstructibleHierarchy_advance_mono A hα (show 23 ≤ 24 by decide) _
          (canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hβ hα hβSub hωα)
      let newRow : V := ⟨α, canonicalRelHistoryValue A α⟩ₖ
      have hNewRow24 : newRow ∈ M24 :=
        relativeConstructibleHierarchy_advance_mono A hα (show 23 ≤ 24 by decide) _
          (canonicalRelHistoryRow_mem_relativeConstructibleHierarchy A hα hα (subset_refl _) hωα)
      have hωM24 : (ω : V) ∈ M24 := by
        have hω1 : (ω : V) ∈ relativeConstructibleHierarchy A (succ α) := by
          by_cases hEq : (ω : V) = α
          · rw [hEq]; exact ordinal_mem_relativeConstructibleHierarchy_succ A hα
          · have hLt : (ω : V) ∈ α := by
              let := hα
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl α (hωα α h3)).elim
            exact relativeConstructibleHierarchy_subset_succ A hα _
              (ordinal_subset_relativeConstructibleHierarchy A hα (ω : V) hLt)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hω1
      have hUM24 : cumulativeHierarchy (ω : V) ∈ M24 := by
        have hU1 : cumulativeHierarchy (ω : V) ∈ relativeConstructibleHierarchy A (succ α) := by
          rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
          by_cases hEq : (ω : V) = α
          · rw [hEq]; exact relativeConstructibleHierarchy_mem_succ A hα
          · have hLt : (ω : V) ∈ α := by
              let := hα
              rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
              · exact h1
              · exact (hEq h2).elim
              · exact (mem_irrefl α (hωα α h3)).elim
            exact relativeConstructibleHierarchy_subset_succ A hα _
              (relativeConstructibleHierarchy_mem_of_mem A hα hLt)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hU1
      have hFM24 : allClosedInternalFormulas V ∈ M24 := by
        have hF1 : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A (succ α) :=
          relativeConstructibleHierarchy_mono A IsOrdinal.ω.succ hα.succ
            (fun x hx ↦ by
              rcases mem_succ_iff.mp hx with hEqx | hxω
              · rw [hEqx]
                by_cases hEq : (ω : V) = α
                · exact hEq ▸ mem_succ_self (ω : V)
                · have hLt : (ω : V) ∈ α := by
                    let := hα
                    rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := α) with h1 | h2 | h3
                    · exact h1
                    · exact (hEq h2).elim
                    · exact (mem_irrefl α (hωα α h3)).elim
                  exact mem_succ_iff.mpr (Or.inr hLt)
              · exact mem_succ_iff.mpr (Or.inr (hωα x hxω)))
            _ (allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A)
        exact relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _ hF1
      have hαM24 : α ∈ M24 :=
        relativeConstructibleHierarchy_advance_mono A hα (show 1 ≤ 24 by decide) _
          (ordinal_mem_relativeConstructibleHierarchy_succ A hα)
      change canonicalRelHistory A α ∈
        relativeConstructibleHierarchy A (succ (constructibleStageAdvance α 24))
      rw [relativeConstructibleHierarchy_succ A (constructibleStageAdvance_isOrdinal hα 24)]
      -- Define `canonicalRelHistory A α` over `(M24, ∈, A ∩ M24)` with parameters
      -- `(newRow, α, ω, V_ω, allClosedInternalFormulas V) = (#1, #2, #3, #4, #5)` and `#0 = p`.
      let φLim : Semisentence ℒₛₑₜP 6 :=
        .rel (Sum.inl Language.Set.Rel.eq) ![#0, #1] ⋎
          predMembershipBex #2
            (∃¹ ∃¹ ∃¹
              (boundedRelHistoryCert.subst ![#7, #8, #9, #3, #2, #1, #0] ⋏
                .rel (Sum.inl Language.Set.Rel.mem) ![#4, #0]))
      apply mem_relativeDefinablePowerSet_of_evalInSetWithPred φLim
        ![newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
        (Fin.cases hNewRow24 (Fin.cases hαM24 (Fin.cases hωM24 (Fin.cases hUM24
          (Fin.cases hFM24 (fun i ↦ Fin.elim0 i)))))) hSub24
      intro p hpM24
      have hEval : evalInSetWithPred M24 A
          ![p, newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
          Empty.elim φLim ↔
          p = newRow ∨
            ∃ β ∈ α, ∃ sβ ∈ M24, ∃ Y ∈ M24, ∃ h' ∈ M24,
              IsOrdinal β ∧ sβ = succ β ∧ Y = relativeConstructibleHierarchy A β ∧
              h' = canonicalRelHistory A β ∧ p ∈ h' := by
        simp only [φLim, evalInSetWithPred_or, evalInSetWithPred_rel_eq,
          Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
        refine or_congr Iff.rfl ?_
        have hBex : ∀ ψ : Semiformula ℒₛₑₜP Empty 7,
            evalInSetWithPred M24 A
              ![p, newRow, α, (ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V]
              Empty.elim (predMembershipBex #2 ψ) ↔
              ∃ β ∈ α, evalInSetWithPred M24 A
                ![β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
                  allClosedInternalFormulas V] Empty.elim ψ := by
          intro ψ
          simp only [predMembershipBex, evalInSetWithPred_exs, evalInSetWithPred_and,
            evalInSetWithPred_rel_mem, Semiterm.val_bShift, Semiterm.val_bvar,
            Matrix.cons_val_zero]
          constructor
          · rintro ⟨β, _, hβα, hψ⟩; exact ⟨β, hβα, hψ⟩
          · rintro ⟨β, hβα, hψ⟩; exact ⟨β, hM24Trans.transitive α hαM24 β hβα, hβα, hψ⟩
        rw [hBex]
        refine exists_congr fun β ↦ and_congr_right fun hβα ↦ ?_
        simp only [evalInSetWithPred_exs, evalInSetWithPred_and, evalInSetWithPred_rel_mem]
        refine exists_congr fun sβ ↦ and_congr_right fun hsβ ↦
          exists_congr fun Y ↦ and_congr_right fun hY ↦
          exists_congr fun h' ↦ and_congr_right fun hh' ↦ ?_
        have hβM24 : β ∈ M24 := hM24Trans.transitive α hαM24 β hβα
        have hEnv : ∀ i : Fin 10,
            ![h', Y, sβ, β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
              allClosedInternalFormulas V] i ∈ M24 :=
          Fin.cases hh' (Fin.cases hY (Fin.cases hsβ (Fin.cases hβM24 (Fin.cases hpM24
            (Fin.cases hNewRow24 (Fin.cases hαM24 (Fin.cases hωM24 (Fin.cases hUM24
              (Fin.cases hFM24 (fun i ↦ Fin.elim0 i))))))))))
        rw [(boundedRelHistoryCert_bounded.subst
          (![#7, #8, #9, #3, #2, #1, #0] : Fin 7 → Semiterm ℒₛₑₜP Empty 10)).evalInSetWithPred_iff
          (A := A) hM24Trans _ Empty.elim hEnv (fun i ↦ Empty.elim i), evalAmbientWithPred_subst]
        have hSub : (fun i : Fin 7 ↦ Semiterm.val (s := setWithPredStructure A)
            ![h', Y, sβ, β, p, newRow, α, (ω : V), cumulativeHierarchy (ω : V),
              allClosedInternalFormulas V] Empty.elim (![#7, #8, #9, #3, #2, #1, #0] i)) =
            ![(ω : V), cumulativeHierarchy (ω : V), allClosedInternalFormulas V, β, sβ, Y, h'] := by
          funext i; fin_cases i <;> rfl
        rw [hSub, evalAmbientWithPred_boundedRelHistoryCert_iff]
        simp only [and_assoc]
        rfl
      rw [hEval, mem_canonicalRelHistory]
      constructor
      · rintro ⟨β, hβsα, rfl⟩
        rcases mem_succ_iff.mp hβsα with hEq | hβα
        · exact Or.inl (by simp [newRow, hEq])
        · right
          have hβ : IsOrdinal β := hα.of_mem hβα
          have hsβM24 : succ β ∈ M24 :=
            hM24Trans.transitive α hαM24 (succ β) (hLimα.succ_mem hβα)
          have hYM24 : relativeConstructibleHierarchy A β ∈ M24 :=
            relativeConstructibleHierarchy_advance_mono A hα (show 0 ≤ 24 by decide) _
              (relativeConstructibleHierarchy_mem_of_mem A hα hβα)
          exact ⟨β, hβα, succ β, hsβM24, relativeConstructibleHierarchy A β, hYM24,
            canonicalRelHistory A β, hPrevMem β hβα, hβ, rfl, rfl, rfl,
            kpair_mem_canonicalRelHistory.mpr ⟨mem_succ_self β, rfl⟩⟩
      · rintro (rfl | ⟨β, hβα, _, _, _, _, _, _, _, rfl, rfl, rfl, hpPrev⟩)
        · exact ⟨α, mem_succ_self α, rfl⟩
        · obtain ⟨γ, hγsβ, rfl⟩ := mem_canonicalRelHistory.mp hpPrev
          have hγα : γ ∈ α := hα.transitive (succ β) (hLimα.succ_mem hβα) γ hγsβ
          exact ⟨γ, mem_succ_iff.mpr (Or.inr hγα), rfl⟩
  exact hAll ⟨α, hα⟩ hωα

/-! ### Exact `Π₂` Limit-Stage Characterization Theorem -/

private theorem kpair_mem_transitive_components {M x y : V} (hM : IsTransitive M)
    (h : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hD : ({x, y} : V) ∈ M := hM.transitive _ h _ (by simp [SetTheory.kpair])
  exact ⟨hM.transitive _ hD _ (by simp [pair_eq_doubleton]),
    hM.transitive _ hD _ (by simp [pair_eq_doubleton])⟩

private theorem not_mem_cumulativeHierarchy_of_omega_subset {α n : V}
    (hωα : (ω : V) ⊆ α) (hn : n ∈ (ω : V)) : α ∉ cumulativeHierarchy n := by
  intro hMem
  have hSub : (ω : V) ⊆ cumulativeHierarchy n :=
    subset_trans hωα ((cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)).transitive α hMem)
  exact (isFinite_cumulativeHierarchy_of_mem_omega hn).not_cardLE_of_omega_subset
    (subset_refl (ω : V)) (cardLE_of_subset hSub)

/-- **Main `Π₂` Characterization Theorem for `L[A]`:**
A nonempty transitive set `M` satisfies the strict `Π₂` sentence
  `relativeConstructibleLimitSentence`
in `(M, ∈, A ∩ M)` if and only if `M = L_δ[A]` for some limit ordinal `δ`. -/
theorem setWithPredModelsSentence_relativeConstructibleLimitSentence_iff (A : V) {M : V}
    (hM : IsTransitive M) (hNe : IsNonempty M) :
    setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔
      ∃ δ : V, IsLimitOrdinal δ ∧ M = relativeConstructibleHierarchy A δ := by
  have hBody1 (y v : V) :
      evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 ↔
        ∃ m R c, y = ⟨m, ⟨R, c⟩ₖ⟩ₖ ∧
          V ⊧/![m, R, c] boundedCumulativeFiniteChain ∧
          ∃ n ∈ m, ∃ sn ∈ m, sn = succ n ∧ ∃ X ∈ R, ⟨n, X⟩ₖ ∈ c ∧ v ∈ X := by
    have hSubC (R c m rc : V) :
        (fun i : Fin 3 ↦ Semiterm.val (s := setWithPredStructure A) ![R, c, m, rc, y, v] Empty.elim
          (![#2, #0, #1] i)) = ![m, R, c] := by
      funext i; fin_cases i <;> rfl
    simp only [relativeConstructibleLimitBody1, evalAmbientWithPred_predUnpackKPair,
      evalAmbientWithPred_and, evalAmbientWithPred_subst, evalAmbientWithPred_liftSetPred,
      evalAmbientWithPred_predMembershipBex, evalAmbientWithPred_rel_mem,
      eval_boundedInsertGraph_iff, eval_boundedPairMemGraph_iff, Semiterm.val_bvar,
      Matrix.cons_val_zero, Matrix.cons_val_one, hSubC, SetTheory.succ]
    constructor
    · rintro ⟨m, rc, hy, R, c, rfl, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
      exact ⟨m, R, c, hy, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
    · rintro ⟨m, R, c, hy, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
      exact ⟨m, ⟨R, c⟩ₖ, hy, R, c, rfl, hChain, n, hnm, sn, hsnm, hsn, X, hXR, hRow, hvX⟩
  have hBody2 (y v : V) :
      evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody2 ↔
        ∃ w U F α sα Y h sv Yv hv,
          y = ⟨⟨w, ⟨U, F⟩ₖ⟩ₖ, ⟨⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          w = (ω : V) ∧ U = cumulativeHierarchy (ω : V) ∧ F = allClosedInternalFormulas V ∧
          IsOrdinal α ∧ sα = succ α ∧ Y = relativeConstructibleHierarchy A α ∧
          h = canonicalRelHistory A α ∧ v ∈ Y ∧
          (IsOrdinal v →
            sv = succ v ∧ Yv = relativeConstructibleHierarchy A v ∧ hv =
              canonicalRelHistory A v) := by
    have hSubW (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 1 ↦ Semiterm.val (s := setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14] i)) = ![w] := by
      funext i; fin_cases i; rfl
    have hSubU (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 2 ↦ Semiterm.val (s := setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12] i)) = ![w, U] := by
      funext i; fin_cases i <;> rfl
    have hSubF (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 3 ↦ Semiterm.val (s := setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13] i)) = ![w, U, F] := by
      funext i; fin_cases i <;> rfl
    have hSubH1 (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 7 ↦ Semiterm.val (s := setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13, #8, #6, #4, #5] i)) = ![w, U, F, α, sα, Y, h] := by
      funext i; fin_cases i <;> rfl
    have hSubOrdV (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        Semiterm.val
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
          Empty.elim ∘ (![#19] : Fin 1 → Semiterm ℒₛₑₜ Empty 20) = ![v] := by
      funext i; fin_cases i; rfl
    have hSubH2 (Yv hv sv p₃ Y h sα p₂ α p₁ wit self U F w uf setup data : V) :
        (fun i : Fin 7 ↦ Semiterm.val (s := setWithPredStructure A)
          ![Yv, hv, sv, p₃, Y, h, sα, p₂, α, p₁, wit, self, U, F, w, uf, setup, data, y, v]
            Empty.elim (![#14, #12, #13, #19, #2, #0, #1] i)) = ![w, U, F, v, sv, Yv, hv] := by
      funext i; fin_cases i <;> rfl
    simp only [relativeConstructibleLimitBody2, evalAmbientWithPred_predUnpackKPair,
      evalAmbientWithPred_and, evalAmbientWithPred_imp, evalAmbientWithPred_subst,
      evalAmbientWithPred_liftSetPred, evalAmbientWithPred_rel_mem, Semiformula.eval_substs,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
      hSubW, hSubU, hSubF, hSubH1, hSubOrdV, hSubH2, eval_boundedOmega_iff]
    constructor
    · rintro ⟨setup, data, hy, w, uf, rfl, U, F, rfl, wit, self, rfl, α, p₁, rfl,
        sα, p₂, rfl, Y, h, rfl, sv, p₃, rfl, Yv, hv, rfl, rfl, hU, hF, hHist1, hvY, hImp⟩
      have hUEq : U = cumulativeHierarchy (ω : V) := (eval_boundedVOmega_iff U).mp hU
      subst hUEq
      have hFEq : F = allClosedInternalFormulas V := (eval_boundedAllClosedFormulas_iff F).mp hF
      subst hFEq
      obtain ⟨hα, hsα, hY, hh⟩ :=
        (evalAmbientWithPred_boundedRelHistoryCert_iff A α sα Y h).mp hHist1
      refine ⟨ω, cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        α, sα, Y, h, sv, Yv, hv, hy, rfl, rfl, rfl, hα, hsα, hY, hh, hvY, ?_⟩
      intro hvOrd
      have hHist2 := hImp (by simpa [IsOrdinal.defined.iff] using hvOrd)
      obtain ⟨_, hsv, hYv, hhv⟩ :=
        (evalAmbientWithPred_boundedRelHistoryCert_iff A v sv Yv hv).mp hHist2
      exact ⟨hsv, hYv, hhv⟩
    · rintro ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hy, rfl, rfl, rfl, hα, hsα, hY, hh, hvY, hImp⟩
      refine ⟨⟨ω, ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ⟩ₖ,
        ⟨⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ, hy,
        ω, ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ, rfl,
        cumulativeHierarchy (ω : V), allClosedInternalFormulas V, rfl,
        ⟨α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ⟩ₖ, ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ, rfl,
        α, ⟨sα, ⟨Y, h⟩ₖ⟩ₖ, rfl, sα, ⟨Y, h⟩ₖ, rfl, Y, h, rfl,
        sv, ⟨Yv, hv⟩ₖ, rfl, Yv, hv, rfl,
        rfl, (eval_boundedVOmega_iff _).mpr rfl, (eval_boundedAllClosedFormulas_iff _).mpr rfl,
        (evalAmbientWithPred_boundedRelHistoryCert_iff A α sα Y h).mpr ⟨hα, hsα, hY, hh⟩,
        hvY, ?_⟩
      intro hvOrd
      have hvO : IsOrdinal v := by simpa [IsOrdinal.defined.iff] using hvOrd
      obtain ⟨hsv, hYv, hhv⟩ := hImp hvO
      exact (evalAmbientWithPred_boundedRelHistoryCert_iff A v sv Yv hv).mpr ⟨hvO, hsv, hYv, hhv⟩
  have hSentence :
      setWithPredModelsSentence M A relativeConstructibleLimitSentence ↔
        ∀ v ∈ M, ∃ y ∈ M,
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 ∨
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody2 := by
    simp only [setWithPredModelsSentence, relativeConstructibleLimitSentence,
      evalInSetWithPred_all, evalInSetWithPred_exs]
    refine forall₂_congr fun v hvM ↦ exists_congr fun y ↦ and_congr_right fun hyM ↦ ?_
    have hAbs := (relativeConstructibleLimitBody1_bounded.or
      relativeConstructibleLimitBody2_bounded).evalInSetWithPred_iff
      (A := A) hM ![y, v] Empty.elim (Fin.cases hyM (Fin.cases hvM (fun i ↦ Fin.elim0 i)))
      (fun i ↦ Empty.elim i)
    simpa [evalAmbientWithPred_or] using hAbs
  rw [hSentence]
  constructor
  · intro hSat
    by_cases hωM : (ω : V) ∈ M
    · -- Case `ω ∈ M`: prove `IsRelativeConstructibleStageClosed A M`.
      have hClosed : IsRelativeConstructibleStageClosed A M := by
        refine ⟨?_, ?_⟩
        · -- First deduce `V_ω ∈ M` by applying `hSat` to `ω ∈ M`.
          have hVωM : cumulativeHierarchy (ω : V) ∈ M := by
            obtain ⟨y, hyM, h1 | h2⟩ := hSat (ω : V) hωM
            · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hωX⟩ := (hBody1 y ω).mp h1
              obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
              have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
              have hXEq : X = cumulativeHierarchy n :=
                (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
              exact (not_mem_cumulativeHierarchy_of_omega_subset (subset_refl _) hnω
                (hXEq ▸ hωX)).elim
            · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, rfl, rfl, _, _, _, _, _, _, _⟩ :=
                (hBody2 y ω).mp h2
              have hSetupM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).1
              have hUFM := (kpair_mem_transitive_components hM hSetupM).2
              exact (kpair_mem_transitive_components hM hUFM).1
          intro α hαM hα
          by_cases hαω : α ∈ (ω : V)
          · rw [relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hαω]
            have hStageVω : cumulativeHierarchy α ∈ cumulativeHierarchy (ω : V) :=
              (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr
                ⟨succ α, ω_succ_closed hαω,
                  by rw [cumulativeHierarchy_succ hα]; exact mem_power_iff.mpr (subset_refl _)⟩
            exact hM.transitive _ hVωM _ hStageVω
          · have hωα : (ω : V) ⊆ α := by
              let := hα
              rcases IsOrdinal.mem_trichotomy (α := α) (β := (ω : V)) with h1 | rfl | h3
              · exact (hαω h1).elim
              · exact subset_refl _
              · exact hα.transitive (ω : V) h3
            obtain ⟨y, hyM, h1 | h2⟩ := hSat α hαM
            · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hαX⟩ := (hBody1 y α).mp h1
              obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
              have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
              have hXEq : X = cumulativeHierarchy n :=
                (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
              exact (not_mem_cumulativeHierarchy_of_omega_subset hωα hnω (hXEq ▸ hαX)).elim
            · obtain ⟨w, U, F, β, sβ, Y, h, sv, Yv, hv, hyEq, _, _, _, _, _, _, _, _, hImp⟩ :=
                (hBody2 y α).mp h2
              obtain ⟨_, hYvEq, _⟩ := hImp hα
              have hDataM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
              have hSelfM := (kpair_mem_transitive_components hM hDataM).2
              have hP3M := (kpair_mem_transitive_components hM hSelfM).2
              have hYvM := (kpair_mem_transitive_components hM hP3M).1
              exact hYvEq ▸ hYvM
        · intro x hxM
          obtain ⟨y, hyM, h1 | h2⟩ := hSat x hxM
          · obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hxX⟩ := (hBody1 y x).mp h1
            obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
            have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
            have hXEq : X = relativeConstructibleHierarchy A n := by
              rw [relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hnω]
              exact (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
            exact ⟨n, hM.transitive (ω : V) hωM n hnω, IsOrdinal.nat hnω, hXEq ▸ hxX⟩
          · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, _, _, _, hα, _, rfl, _, hxY, _⟩ :=
              (hBody2 y x).mp h2
            have hDataM : (⟨⟨α, ⟨sα, ⟨relativeConstructibleHierarchy A α, h⟩ₖ⟩ₖ⟩ₖ,
                ⟨sv, ⟨Yv, hv⟩ₖ⟩ₖ⟩ₖ : V) ∈ M :=
              (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
            have hWitM : (⟨α, ⟨sα, ⟨relativeConstructibleHierarchy A α, h⟩ₖ⟩ₖ⟩ₖ : V) ∈ M :=
              (kpair_mem_transitive_components hM hDataM).1
            have hαM : α ∈ M := (kpair_mem_transitive_components hM hWitM).1
            exact ⟨α, hαM, hα, hxY⟩
      exact hClosed.exists_limit_of_nonempty hM (ne_empty_iff_isNonempty.mpr hNe)
    · -- Case `ω ∉ M`: `θ₂` is impossible, so `M = V_ω = L_ω[A]`.
      have hOnly1 : ∀ v ∈ M, ∃ y ∈ M,
          evalAmbientWithPred A ![y, v] Empty.elim relativeConstructibleLimitBody1 := by
        intro v hvM
        obtain ⟨y, hyM, h1 | h2⟩ := hSat v hvM
        · exact ⟨y, hyM, h1⟩
        · obtain ⟨w, U, F, α, sα, Y, h, sv, Yv, hv, hyEq, rfl, _, _, _, _, _, _, _, _⟩ :=
            (hBody2 y v).mp h2
          have hSetupM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).1
          exact (hωM (kpair_mem_transitive_components hM hSetupM).1).elim
      have hEmptyM : (∅ : V) ∈ M := by
        let : IsNonempty M := hNe
        obtain ⟨e, heM, heDisj⟩ := foundation M
        have he0 : e = ∅ := by
          apply mem_ext; intro z
          refine ⟨fun hze ↦ ?_, fun h ↦ (not_mem_empty h).elim⟩
          exact (heDisj z (hM.transitive e heM z hze) hze).elim
        exact he0 ▸ heM
      have hSubVω : M ⊆ cumulativeHierarchy (ω : V) := by
        intro v hvM
        obtain ⟨y, _, h1⟩ := hOnly1 v hvM
        obtain ⟨m, R, c, _, hChain, n, hnm, _, _, _, X, _, hRow, hvX⟩ := (hBody1 y v).mp h1
        obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
        have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
        have hXEq : X = cumulativeHierarchy n :=
          (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
        exact (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mpr ⟨n, hnω, hXEq ▸ hvX⟩
      have hAllVn : ∀ k ∈ (ω : V), cumulativeHierarchy k ∈ M := by
        apply naturalNumber_induction (P := fun k ↦ cumulativeHierarchy k ∈ M) (by zdef)
        · rw [cumulativeHierarchy_zero]; exact hEmptyM
        · intro k hk ih
          obtain ⟨y, hyM, h1⟩ := hOnly1 (cumulativeHierarchy k) ih
          obtain ⟨m, R, c, hyEq, hChain, n, hnm, sn, hsnm, rfl, X, _, hRow, hkX⟩ :=
            (hBody1 y (cumulativeHierarchy k)).mp h1
          obtain ⟨hm, hc, _, hVals⟩ := boundedCumulativeFiniteChain_sound hChain
          have hnω : n ∈ (ω : V) := IsOrdinal.ω.transitive m hm n hnm
          have hXEq : X = cumulativeHierarchy n :=
            (value_eq_of_kpair_mem hc hRow).symm.trans (hVals n hnm)
          rw [hXEq] at hkX
          have hkn : k ∈ n := by
            let := IsOrdinal.nat hk
            let := IsOrdinal.nat hnω
            rcases IsOrdinal.mem_trichotomy (α := k) (β := n) with h1 | rfl | h3
            · exact h1
            · exact (mem_irrefl _ hkX).elim
            · exact (mem_irrefl _
                (cumulativeHierarchy_mono (IsOrdinal.nat hnω) (IsOrdinal.nat hk)
                  ((IsOrdinal.nat hk).transitive n h3) _ hkX)).elim
          have hsksn : succ k ∈ succ n := by
            let := IsOrdinal.nat (ω_succ_closed hk)
            let := IsOrdinal.nat hnω
            rcases IsOrdinal.mem_trichotomy (α := succ k) (β := n) with h1 | h2 | h3
            · exact mem_succ_iff.mpr (Or.inr h1)
            · exact mem_succ_iff.mpr (Or.inl h2)
            · exfalso
              rcases mem_succ_iff.mp h3 with hEq | hnk
              · exact mem_irrefl k (hEq ▸ hkn)
              · exact mem_irrefl n ((IsOrdinal.nat hnω).transitive k hkn n hnk)
          have hskm : succ k ∈ m := (IsOrdinal.nat hm).transitive (succ n) hsnm (succ k) hsksn
          have hVskR : cumulativeHierarchy (succ k) ∈ R := by
            rw [← hVals (succ k) hskm]
            exact range_subset_of_mem_function hc _ (value_mem_range hc hskm)
          have hRCM := (kpair_mem_transitive_components hM (hyEq ▸ hyM)).2
          have hRM := (kpair_mem_transitive_components hM hRCM).1
          exact hM.transitive R hRM _ hVskR
      have hSupVω : cumulativeHierarchy (ω : V) ⊆ M := by
        intro x hx
        obtain ⟨k, hk, hxk⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hx
        exact hM.transitive _ (hAllVn k hk) x hxk
      refine ⟨ω, isLimitOrdinal_omega, ?_⟩
      rw [relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
      exact subset_antisymm hSubVω hSupVω
  · rintro ⟨δ, hδ, rfl⟩
    by_cases hδω : δ = (ω : V)
    · subst hδω
      rw [relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy]
      intro v hv
      obtain ⟨n, hn, hvn⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hv
      let m := succ (succ n)
      have hm : m ∈ (ω : V) := ω_succ_closed (ω_succ_closed hn)
      have h0m : (0 : V) ∈ m := by
        let := IsOrdinal.nat hm
        rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := m) with h1 | h2 | h3
        · exact h1
        · have hMem : succ n ∈ (∅ : V) := by rw [← zero_def, h2]; exact mem_succ_self (succ n)
          exact (not_mem_empty hMem).elim
        · rw [zero_def] at h3; exact (not_mem_empty h3).elim
      obtain ⟨hcHF, hRHF⟩ := cumulativeFiniteChain_mem_vOmega hm
      have hClosed := constructibleHierarchy_limit_godelClosed (isLimitOrdinal_omega (V := V))
      rw [constructibleHierarchy_omega_eq_cumulativeHierarchy] at hClosed
      let y : V := ⟨m, ⟨range (cumulativeFiniteChain m), cumulativeFiniteChain m⟩ₖ⟩ₖ
      have hyHF : y ∈ cumulativeHierarchy (ω : V) :=
        hClosed.kpair (mem_cumulativeHierarchy_omega_of_mem_omega hm) (hClosed.kpair hRHF hcHF)
      refine ⟨y, hyHF, Or.inl ((hBody1 y v).mpr ?_)⟩
      have hnm : n ∈ m := mem_succ_iff.mpr (Or.inr (mem_succ_self n))
      have hsnm : succ n ∈ m := mem_succ_self (succ n)
      have hRow : ⟨n, cumulativeHierarchy n⟩ₖ ∈ cumulativeFiniteChain m :=
        kpair_mem_classFunctionRestriction.mpr ⟨hnm, rfl⟩
      exact ⟨m, range (cumulativeFiniteChain m), cumulativeFiniteChain m, rfl,
        cumulativeFiniteChain_satisfies hm h0m, n, hnm, succ n, hsnm, rfl,
        cumulativeHierarchy n, mem_range_of_kpair_mem hRow, hRow, hvn⟩
    · -- Limit ordinal `δ > ω`: `ω ∈ δ`, so `θ₂` is witnessed inside `L_δ[A]`.
      have hωδ : (ω : V) ∈ δ := by
        let := hδ.1
        rcases IsOrdinal.mem_trichotomy (α := (ω : V)) (β := δ) with h1 | h2 | h3
        · exact h1
        · exact (hδω h2.symm).elim
        · exact (mem_irrefl δ (hδ.omega_subset δ h3)).elim
      have hKPairLimit : ∀ {x z : V}, x ∈ relativeConstructibleHierarchy A δ →
          z ∈ relativeConstructibleHierarchy A δ →
          (⟨x, z⟩ₖ : V) ∈ relativeConstructibleHierarchy A δ := by
        intro x z hx hz
        obtain ⟨α₁, hα₁, hx₁⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hx
        obtain ⟨α₂, hα₂, hz₂⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hz
        let μ := α₁ ∪ α₂
        have hμδ : μ ∈ δ := by
          let := hδ.1.of_mem hα₁
          let := hδ.1.of_mem hα₂
          rcases IsOrdinal.mem_trichotomy (α := α₁) (β := α₂) with h1 | rfl | h3
          · have hEqU : α₁ ∪ α₂ = α₂ := by
              apply mem_ext; intro t
              simp only [mem_union_iff]
              exact ⟨fun h ↦ h.elim ((hδ.1.of_mem hα₂).transitive α₁ h1 t) id, Or.inr⟩
            change α₁ ∪ α₂ ∈ δ
            rw [hEqU]; exact hα₂
          · simpa [μ] using hα₁
          · have hEqU : α₁ ∪ α₂ = α₁ := by
              apply mem_ext; intro t
              simp only [mem_union_iff]
              exact ⟨fun h ↦ h.elim id ((hδ.1.of_mem hα₁).transitive α₂ h3 t), Or.inl⟩
            change α₁ ∪ α₂ ∈ δ
            rw [hEqU]; exact hα₁
        have hμ : IsOrdinal μ := hδ.1.of_mem hμδ
        have hxμ := relativeConstructibleHierarchy_mono A (hδ.1.of_mem hα₁) hμ
          (subset_union_left α₁ α₂) x hx₁
        have hzμ := relativeConstructibleHierarchy_mono A (hδ.1.of_mem hα₂) hμ
          (subset_union_right α₁ α₂) z hz₂
        exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
          ⟨constructibleStageAdvance μ 2, constructibleStageAdvance_mem_limit hδ hμδ 2,
            kpair_mem_relativeConstructibleHierarchy_advance_two A hμ hxμ hzμ⟩
      have hHistMem : ∀ β ∈ δ, canonicalRelHistory A β ∈ relativeConstructibleHierarchy A δ := by
        intro β hβδ
        have hβ : IsOrdinal β := hδ.1.of_mem hβδ
        by_cases hβω : β ∈ (ω : V)
        · exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
            ⟨constructibleStageAdvance (ω : V) 24, constructibleStageAdvance_mem_limit hδ hωδ 24,
              canonicalRelHistory_mem_omega_advance_24 A hβω⟩
        · have hωβ : (ω : V) ⊆ β := by
            let := hβ
            rcases IsOrdinal.mem_trichotomy (α := β) (β := (ω : V)) with h1 | rfl | h3
            · exact (hβω h1).elim
            · exact subset_refl _
            · exact hβ.transitive (ω : V) h3
          exact (mem_relativeConstructibleHierarchy_limit A hδ).mpr
            ⟨constructibleStageAdvance β 25, constructibleStageAdvance_mem_limit hδ hβδ 25,
              canonicalRelHistory_mem_advance_25 A hβ hωβ⟩
      have hωMem : (ω : V) ∈ relativeConstructibleHierarchy A δ :=
        ordinal_subset_relativeConstructibleHierarchy A hδ.1 (ω : V) hωδ
      have hUMem : cumulativeHierarchy (ω : V) ∈ relativeConstructibleHierarchy A δ := by
        rw [← relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy A]
        exact relativeConstructibleHierarchy_mem_of_mem A hδ.1 hωδ
      have hFMem : allClosedInternalFormulas V ∈ relativeConstructibleHierarchy A δ :=
        (mem_relativeConstructibleHierarchy_limit A hδ).mpr
          ⟨succ (ω : V), hδ.succ_mem hωδ,
            allClosedInternalFormulas_mem_relativeConstructibleHierarchy_omega_succ A⟩
      have hEmptyMem : (∅ : V) ∈ relativeConstructibleHierarchy A δ := by
        rw [← zero_def]
        exact ordinal_subset_relativeConstructibleHierarchy A hδ.1 0
          (hδ.omega_subset 0 zero_mem_ω)
      intro v hv
      obtain ⟨α, hαδ, hvα⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hv
      have hα : IsOrdinal α := hδ.1.of_mem hαδ
      let sv : V := by classical exact if IsOrdinal v then succ v else ∅
      let Yv : V := by classical exact if IsOrdinal v then relativeConstructibleHierarchy A v else ∅
      let hvH : V := by classical exact if IsOrdinal v then canonicalRelHistory A v else ∅
      have hSelfMem : sv ∈ relativeConstructibleHierarchy A δ ∧
          Yv ∈ relativeConstructibleHierarchy A δ ∧ hvH ∈ relativeConstructibleHierarchy A δ := by
        by_cases hvOrd : IsOrdinal v
        · have hvδ : v ∈ δ :=
            (ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hvOrd).mp hv
          refine ⟨?_, ?_, ?_⟩
          · simp only [sv, ite_eq_left hvOrd]
            exact ordinal_subset_relativeConstructibleHierarchy A hδ.1 _ (hδ.succ_mem hvδ)
          · simp only [Yv, ite_eq_left hvOrd]
            exact relativeConstructibleHierarchy_mem_of_mem A hδ.1 hvδ
          · simp only [hvH, ite_eq_left hvOrd]
            exact hHistMem v hvδ
        · simp only [sv, Yv, hvH, ite_eq_right hvOrd]
          exact ⟨hEmptyMem, hEmptyMem, hEmptyMem⟩
      let y : V :=
        ⟨⟨(ω : V), ⟨cumulativeHierarchy (ω : V), allClosedInternalFormulas V⟩ₖ⟩ₖ,
          ⟨⟨α, ⟨succ α, ⟨relativeConstructibleHierarchy A α, canonicalRelHistory A α⟩ₖ⟩ₖ⟩ₖ,
            ⟨sv, ⟨Yv, hvH⟩ₖ⟩ₖ⟩ₖ⟩ₖ
      have hyMem : y ∈ relativeConstructibleHierarchy A δ :=
        hKPairLimit (hKPairLimit hωMem (hKPairLimit hUMem hFMem))
          (hKPairLimit
            (hKPairLimit (ordinal_subset_relativeConstructibleHierarchy A hδ.1 α hαδ)
              (hKPairLimit (ordinal_subset_relativeConstructibleHierarchy A hδ.1 (succ α)
                  (hδ.succ_mem hαδ))
                (hKPairLimit (relativeConstructibleHierarchy_mem_of_mem A hδ.1 hαδ)
                  (hHistMem α hαδ))))
            (hKPairLimit hSelfMem.1 (hKPairLimit hSelfMem.2.1 hSelfMem.2.2)))
      refine ⟨y, hyMem, Or.inr ((hBody2 y v).mpr ?_)⟩
      refine ⟨ω, cumulativeHierarchy (ω : V), allClosedInternalFormulas V,
        α, succ α, relativeConstructibleHierarchy A α, canonicalRelHistory A α,
        sv, Yv, hvH, rfl, rfl, rfl, rfl, hα, rfl, rfl, rfl, hvα, ?_⟩
      intro hvOrd
      simp [sv, Yv, hvH, hvOrd]

end Semantics

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleCondensation -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Condensation Lemma for Relative Constructibility `L[A]`

Using the strict `Π₂` limit-stage characterization `relativeConstructibleLimitSentence` in
`ℒₛₑₜP` and Mostowski collapse preservation
  (`IsPredElementarySubset.collapse_setWithPredModelsSentence_iff`),
every `ℒₛₑₜP`-elementary subset `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])` of a limit stage `L_δ[A]`
collapses to `L_β[π''(A ∩ H)]` for a limit ordinal `β ⊆ δ`. Whenever `H` contains a transitive
set `T` with `A ⊆ T`, the collapse fixes `A` pointwise, yielding `L_β[A]`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- An `ℒₛₑₜP`-elementary subset of a nonempty set is nonempty. -/
theorem IsPredElementarySubset.isNonempty_of_isNonempty {H M A : V}
    (hH : IsPredElementarySubset H M A) (hNe : IsNonempty M) : IsNonempty H := by
  let σ : Sentence ℒₛₑₜP := ∃¹ (.rel (Sum.inl Language.Set.Rel.eq) ![#0, #0])
  have hSat (X : V) : setWithPredModelsSentence X A σ ↔ IsNonempty X := by
    simp only [setWithPredModelsSentence, σ, evalInSetWithPred_exs, evalInSetWithPred_rel_eq,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    exact ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx, trivial⟩⟩
  exact (hSat H).mp ((hH.setWithPredModelsSentence_iff σ).mpr ((hSat M).mpr hNe))

/-- In an `ℒₛₑₜP`-elementary collapse of a transitive set, ordinalhood is both preserved
and reflected. -/
theorem IsPredElementarySubset.collapseMap_isOrdinal_iff {H M A x : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) (hx : x ∈ H) :
    IsOrdinal (setMembershipCollapseMap H x) ↔ IsOrdinal x := by
  have hExt := hH.isExtensional hM
  have hIso := setMembershipCollapse_isClassMembershipIso H hExt
  have hp : setMembershipCollapseMap H x ∈ setMembershipCollapse H := hIso.mapsTo x hx
  have h := hH.collapse_evalInSetWithPred_iff hM (liftSetPred IsOrdinal.dfn) ![x]
    (Fin.cases hx (fun j ↦ Fin.elim0 j))
  have hVec : setMembershipCollapseMap H ∘ ![x] = ![setMembershipCollapseMap H x] := by
    funext i; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec] at h
  have hL : evalInSetWithPred M A ![x] Empty.elim (liftSetPred IsOrdinal.dfn) ↔ IsOrdinal x := by
    rw [(liftSetPred_bounded isOrdinal_membershipBounded).evalInSetWithPred_iff (A := A) hM
      ![x] Empty.elim (Fin.cases (hH.1 x hx) (fun j ↦ Fin.elim0 j)) (fun j ↦ nomatch j),
      evalAmbientWithPred_liftSetPred]
    simp [IsOrdinal.defined.iff]
  have hR : evalInSetWithPred (setMembershipCollapse H) (collapsePredImage H A)
      ![setMembershipCollapseMap H x] Empty.elim (liftSetPred IsOrdinal.dfn) ↔
      IsOrdinal (setMembershipCollapseMap H x) := by
    rw [(liftSetPred_bounded isOrdinal_membershipBounded).evalInSetWithPred_iff
      (A := collapsePredImage H A) (setMembershipCollapse_isTransitive H)
      ![setMembershipCollapseMap H x] Empty.elim (Fin.cases hp (fun j ↦ Fin.elim0 j))
      (fun j ↦ nomatch j), evalAmbientWithPred_liftSetPred]
    simp [IsOrdinal.defined.iff]
  exact (hR.symm.trans (h.symm.trans hL))

/-- The ordinal height of the collapse of an `ℒₛₑₜP`-elementary subset of a transitive set
cannot exceed any ordinal bounding all ordinals of the ambient set. -/
theorem IsPredElementarySubset.collapse_ordinalPart_subset {H M A α : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) (hα : IsOrdinal α)
    (hBound : ∀ x ∈ M, IsOrdinal x → x ∈ α) :
    ordinalPart (setMembershipCollapse H) ⊆ α := by
  intro β hβ
  obtain ⟨hβC, hβOrd⟩ := mem_ordinalPart.mp hβ
  obtain ⟨x, hxH, hEq⟩ := mem_setMembershipCollapse.mp hβC
  have hxOrd := (hH.collapseMap_isOrdinal_iff hM hxH).mp (hEq.symm ▸ hβOrd)
  have hxα := hBound x (hH.1 x hxH) hxOrd
  have hSub : β ⊆ x := hEq ▸ setMembershipCollapseMap_subset_of_isOrdinal hxH hxOrd
  let := hβOrd
  let := hxOrd
  rcases IsOrdinal.subset_iff.mp hSub with hβx | hβx
  · exact hβx ▸ hxα
  · exact hα.transitive x hxα β hβx

/-- **Condensation Lemma for `L[A]` (General Form):**
For any limit ordinal `δ` and any `ℒₛₑₜP`-elementary subset `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])`,
the Mostowski collapse of `H` equals `L_β[collapsePredImage H A]` for a limit ordinal `β ⊆ δ`. -/
theorem relativeConstructible_condensation {A δ H : V}
    (hδ : IsLimitOrdinal δ)
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse H = relativeConstructibleHierarchy (collapsePredImage H A) β := by
  have hMTrans := relativeConstructibleHierarchy_isTransitive A hδ.1
  have hMNe : IsNonempty (relativeConstructibleHierarchy A δ) :=
    ⟨(0 : V), ordinal_subset_relativeConstructibleHierarchy A hδ.1 0
      (hδ.omega_subset 0 zero_mem_ω)⟩
  have hMSat : setWithPredModelsSentence (relativeConstructibleHierarchy A δ) A
      relativeConstructibleLimitSentence :=
    (setWithPredModelsSentence_relativeConstructibleLimitSentence_iff A hMTrans hMNe).mpr
      ⟨δ, hδ, rfl⟩
  have hCSat : setWithPredModelsSentence (setMembershipCollapse H) (collapsePredImage H A)
      relativeConstructibleLimitSentence :=
    (hH.collapse_setWithPredModelsSentence_iff hMTrans relativeConstructibleLimitSentence).mp hMSat
  have hHNe : IsNonempty H := hH.isNonempty_of_isNonempty hMNe
  have hCNe : IsNonempty (setMembershipCollapse H) := by
    obtain ⟨x, hx⟩ := hHNe
    exact ⟨setMembershipCollapseMap H x, mem_setMembershipCollapse.mpr ⟨x, hx, rfl⟩⟩
  obtain ⟨β, hβLim, hCEq⟩ :=
    (setWithPredModelsSentence_relativeConstructibleLimitSentence_iff
      (collapsePredImage H A) (setMembershipCollapse_isTransitive H) hCNe).mp hCSat
  have hβSub : β ⊆ δ := by
    have hOrdPart : ordinalPart (setMembershipCollapse H) = β := by
      rw [hCEq]
      exact ordinalPart_relativeConstructibleHierarchy (collapsePredImage H A) hβLim.1
    rw [← hOrdPart]
    exact hH.collapse_ordinalPart_subset hMTrans hδ.1 fun x hxM hxOrd ↦
      (ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hxOrd).mp hxM
  exact ⟨β, hβLim, hβSub, hCEq⟩

/-- **Condensation Lemma for `L[A]` (Fixed-Predicate Form):**
Whenever `H ≺ (L_δ[A], ∈, A ∩ L_δ[A])` contains a transitive set `T` with `A ⊆ T`,
the collapse fixes `A` pointwise and collapses `H` to `L_β[A]` for a limit ordinal `β ⊆ δ`. -/
theorem relativeConstructible_condensation_of_transitive_subset {A δ H T : V}
    (hδ : IsLimitOrdinal δ)
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A)
    (hT : IsTransitive T) (hTH : T ⊆ H) (hAT : A ⊆ T) :
    ∃ β : V, IsLimitOrdinal β ∧ β ⊆ δ ∧
      setMembershipCollapse H = relativeConstructibleHierarchy A β := by
  obtain ⟨β, hβLim, hβSub, hCEq⟩ := relativeConstructible_condensation hδ hH
  rw [collapsePredImage_eq_self_of_transitive_subset hT hTH hAT] at hCEq
  exact ⟨β, hβLim, hβSub, hCEq⟩

/-- A small `ℒₛₑₜP`-elementary subset of a limit stage `L_δ[A]` containing a transitive
superset of `A` collapses to `L_β[A]` for a limit ordinal `β ∈ hartogs K`. -/
theorem IsPredElementarySubset.exists_collapse_stage_mem_hartogs {A δ H K T : V}
    (hH : IsPredElementarySubset H (relativeConstructibleHierarchy A δ) A)
    (hδ : IsLimitOrdinal δ) (hSize : H ≤# K)
    (hT : IsTransitive T) (hTH : T ⊆ H) (hAT : A ⊆ T) :
    ∃ β ∈ hartogs K, IsLimitOrdinal β ∧
      setMembershipCollapse H = relativeConstructibleHierarchy A β := by
  obtain ⟨β, hβLim, _, hCEq⟩ :=
    relativeConstructible_condensation_of_transitive_subset hδ hH hT hTH hAT
  have hCardEq := setMembershipCollapse_cardEQ
    (hH.isExtensional (relativeConstructibleHierarchy_isTransitive A hδ.1))
  rw [hCEq] at hCardEq
  have hBound : β ≤# K :=
    (cardLE_of_subset (ordinal_subset_relativeConstructibleHierarchy A hβLim.1)).trans
      (hCardEq.ge.trans hSize)
  exact ⟨β, mem_hartogs_of_isOrdinal hβLim.1 hBound, hβLim, hCEq⟩

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleGCH -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Stage Cardinalities and Eventual GCH in `L[A]`

This file proves:
1. Under Choice, `|L_α[A]| ≤ κ` whenever `|α| ≤ κ` (`κ` infinite cardinal), so `L_κ[A] ≋ κ`.
2. Under Choice, if `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then every `X ⊆ κ` belonging
   to `L[A]` already lies in `L_β[A]` for some ordinal `β ∈ hartogs κ` (so `X ∈ L_{hartogs κ}[A]`).
3. Under `V = L[A]` (where Choice is derived from `V = L[A]`, not assumed), for every infinite
   cardinal `κ` with `A ∈ L_κ[A]`: `℘ κ ⊆ L_{hartogs κ}[A]`, `℘ κ ≋ hartogs κ`,
   `(2 : V) ^ κ ≋ hartogs κ`, `card (℘ κ) = hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`.
4. Inside `RelativeConstructible V A` (in ambient pure `ZF`), there exists an infinite cardinal
   `λ₀` above which `2 ^ κ ≋ hartogs κ` (and `card (2 ^ κ) = hartogs κ`) for all cardinals
   `κ ⊇ λ₀`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Under Choice, `Def_A(M)` has cardinality at most an infinite cardinal `κ` whenever `M ≤# κ`. -/
theorem HasChoice.relativeDefinablePowerSet_cardLE_of_bound (hAC : HasChoice V)
    (A : V) {M κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hM : M ≤# κ) :
    relativeDefinablePowerSet A M ≤# κ := by
  have hUnion : M ∪ ({A ∩ M} : V) ≤# κ :=
    hAC.union_cardLE_of_bound hκ hω hM ((IsFinite.singleton (A ∩ M)).cardLE_of_omega_subset hω)
  exact (cardLE_of_subset sep_subset).trans (hAC.definablePowerSet_cardLE_of_bound hκ hω hUnion)

/-- Under Choice, an infinite cardinal bounding the cardinality of an ordinal `α` also bounds
the cardinality of the relative constructible stage `L_α[A]`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardLE_of_bound (hAC : HasChoice V)
    (A : V) {α κ : V} (hα : IsOrdinal α) (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hακ : α ≤# κ) : relativeConstructibleHierarchy A α ≤# κ := by
  have hall : ∀ β : Ordinal V, β.val ≤# κ → relativeConstructibleHierarchy A β.val ≤# κ := by
    apply transfinite_induction
      (P := fun β ↦ β ≤# κ → relativeConstructibleHierarchy A β ≤# κ) (by zdef)
    intro β ih hβ
    by_cases hz : β.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      exact cardLE_of_subset (empty_subset _)
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he, relativeConstructibleHierarchy_succ A ho]
      exact hAC.relativeDefinablePowerSet_cardLE_of_bound A hκ hω
        (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
          ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ))
    · have hl : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (β.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      have hDef : ℒₛₑₜ-function₁[V] (relativeConstructibleHierarchy A) := by zdef
      let f := graphOfDefinable β.val (℘ (relativeConstructibleHierarchy A β.val))
        (relativeConstructibleHierarchy A) hDef
      have hf : f ∈ ℘ (relativeConstructibleHierarchy A β.val) ^ β.val :=
        graphOfDefinable_mem_function hDef (fun _ hg ↦
          mem_power_iff.mpr (relativeConstructibleHierarchy_subset_of_mem A β.ordinal hg))
      have hgraph (γ : V) (hg : γ ∈ β.val) (y : V) :
          ⟨γ, y⟩ₖ ∈ f ↔ y = relativeConstructibleHierarchy A γ := by
        rw [kpair_mem_graphOfDefinable_iff]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hg, h ▸ mem_power_iff.mpr
          (relativeConstructibleHierarchy_subset_of_mem A β.ordinal hg), h⟩⟩
      have hUnion : relativeConstructibleHierarchy A β.val ⊆ ⋃ˢ range f := by
        intro x hx
        obtain ⟨γ, hg, hxγ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
        exact mem_sUnion_iff.mpr ⟨_, mem_range_iff.mpr ⟨_, (hgraph _ hg _).mpr rfl⟩, hxγ⟩
      apply (cardLE_of_subset hUnion).trans
      apply hAC.sUnion_cardLE_of_bound hκ hω ((hAC.range_cardLE hf).trans hβ)
      intro Y hY
      obtain ⟨γ, hγY⟩ := mem_range_iff.mp hY
      have hg := (mem_of_mem_functions hf hγY).1
      rw [(hgraph _ hg _).mp hγY]
      exact ih ⟨γ, β.ordinal.of_mem hg⟩ (Ordinal.lt_def.mpr hg)
        ((cardLE_of_subset (β.ordinal.transitive γ hg)).trans hβ)
  exact hall ⟨α, hα⟩ hακ

/-- Under Choice, every infinite ordinal `α` is equinumerous with `L_α[A]`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardEQ_of_isOrdinal (hAC : HasChoice V)
    (A : V) {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) :
    relativeConstructibleHierarchy A α ≋ α := by
  have he := card_cardEQ_of_isOrdinal hα
  exact ⟨(hAC.relativeConstructibleHierarchy_cardLE_of_bound A hα
    (card_isCardinal_of_isOrdinal hα)
    (isCardinal_ω.subset_of_cardLE_of_isCardinal (card_isCardinal_of_isOrdinal hα)
      ((cardLE_of_subset hω).trans he.ge)) he.ge).trans he.le,
    cardLE_of_subset (ordinal_subset_relativeConstructibleHierarchy A hα)⟩

/-- Under Choice, `L_κ[A] ≋ κ` for every infinite cardinal `κ`. -/
theorem HasChoice.relativeConstructibleHierarchy_cardEQ (hAC : HasChoice V)
    (A : V) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    relativeConstructibleHierarchy A κ ≋ κ :=
  hAC.relativeConstructibleHierarchy_cardEQ_of_isOrdinal A hκ.1 hω

/-- **Condensation Capture Theorem for `L[A]`:**
Under Choice, if `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then every subset `X ⊆ κ`
in `L[A]` already belongs to `L_β[A]` for some limit ordinal `β ∈ hartogs κ`. -/
theorem HasChoice.relativeConstructibleSubset_mem_stage_below_hartogs (hAC : HasChoice V)
    {A κ X : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ)
    (hXκ : X ⊆ κ) (hX : IsRelativeConstructible A X) :
    ∃ β ∈ hartogs κ, IsLimitOrdinal β ∧ X ∈ relativeConstructibleHierarchy A β := by
  have hκLim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  obtain ⟨γ, hγκ, hAγ⟩ := (mem_relativeConstructibleHierarchy_limit A hκLim).mp hAκ
  have hγ : IsOrdinal γ := hκ.1.of_mem hγκ
  let T := relativeConstructibleHierarchy A γ
  have hTTrans : IsTransitive T := relativeConstructibleHierarchy_isTransitive A hγ
  have hAT : A ⊆ T := hTTrans.transitive A hAγ
  have hTκ : T ≤# κ :=
    hAC.relativeConstructibleHierarchy_cardLE_of_bound A hγ hκ hω
      (cardLE_of_subset (hκ.1.transitive γ hγκ))
  obtain ⟨α, hα, hXα⟩ := hX
  let δ := hartogs (κ ∪ α)
  have hδCard : IsCardinal δ := hartogs_isCardinal (κ ∪ α)
  have hκδ : κ ∈ δ := mem_hartogs_of_isOrdinal hκ.1 (cardLE_of_subset (subset_union_left κ α))
  have hαδ : α ∈ δ := mem_hartogs_of_isOrdinal hα (cardLE_of_subset (subset_union_right κ α))
  have hωδ : (ω : V) ⊆ δ := subset_trans hω (hδCard.1.transitive κ hκδ)
  have hδLim : IsLimitOrdinal δ := isLimitOrdinal_of_isCardinal_of_ω_subset hδCard hωδ
  have hγδ : γ ∈ δ := hδCard.1.transitive κ hκδ γ hγκ
  let S := (κ ∪ T) ∪ ({X} : V)
  have hSδ : S ⊆ relativeConstructibleHierarchy A δ := by
    intro z hz
    rcases mem_union_iff.mp hz with hzKT | hzX
    · rcases mem_union_iff.mp hzKT with hzκ | hzT
      · exact ordinal_subset_relativeConstructibleHierarchy A hδCard.1 z
          (hδCard.1.transitive κ hκδ z hzκ)
      · exact relativeConstructibleHierarchy_subset_of_mem A hδCard.1 hγδ z hzT
    · rw [mem_singleton_iff.mp hzX]
      exact relativeConstructibleHierarchy_subset_of_mem A hδCard.1 hαδ X hXα
  have hSκ : S ≤# κ :=
    hAC.union_cardLE_of_bound hκ hω
      (hAC.union_cardLE_of_bound hκ hω (CardLE.refl κ) hTκ)
      ((IsFinite.singleton X).cardLE_of_omega_subset hω)
  obtain ⟨H, hSH, hHκ, hHElem⟩ := exists_small_predElementary_subset hAC hSδ hκ hω hSκ
  have hκH : κ ⊆ H := fun z hz ↦
    hSH z (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inl hz))))
  have hTH : T ⊆ H := fun z hz ↦
    hSH z (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inr hz))))
  have hXH : X ∈ H := hSH X (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
  obtain ⟨β, hβH, hβLim, hCollapseEq⟩ :=
    hHElem.exists_collapse_stage_mem_hartogs hδLim hHκ hTTrans hTH hAT
  refine ⟨β, hβH, hβLim, ?_⟩
  rw [← hCollapseEq]
  exact mem_setMembershipCollapse.mpr ⟨X, hXH,
    setMembershipCollapseMap_eq_self_of_subset_transitive hκ.1.toIsTransitive hκH hXH hXκ⟩

/-- Under `V = L[A]`, at every infinite cardinal `κ` with `A ∈ L_κ[A]`, every subset of `κ`
belongs to `L_β[A]` for some `β ∈ hartogs κ`, and hence `℘ κ ⊆ L_{hartogs κ}[A]`. -/
theorem power_subset_relativeConstructibleHierarchy_hartogs {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ) :
    ℘ κ ⊆ relativeConstructibleHierarchy A (hartogs κ) := by
  intro X hX
  obtain ⟨β, hβH, _, hXβ⟩ :=
    (hasChoice_of_relativeConstructible hVLA).relativeConstructibleSubset_mem_stage_below_hartogs
      hκ hω hAκ (mem_power_iff.mp hX) (hVLA X)
  exact relativeConstructibleHierarchy_subset_of_mem A (hartogs_isOrdinal κ) hβH X hXβ

/-- **Eventual GCH at `κ` under `V = L[A]`:**
If `V = L[A]` and `κ` is an infinite cardinal with `A ∈ L_κ[A]`, then `℘ κ ≋ hartogs κ`,
`(2 : V) ^ κ ≋ hartogs κ`, `card (℘ κ) = hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`. -/
theorem eventual_gch_at_cardinal_of_relativeConstructible {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hAκ : A ∈ relativeConstructibleHierarchy A κ) :
    ℘ κ ≋ hartogs κ ∧ (2 : V) ^ κ ≋ hartogs κ ∧
      card (℘ κ) = hartogs κ ∧ card ((2 : V) ^ κ) = hartogs κ := by
  let hAC := hasChoice_of_relativeConstructible hVLA
  have hHCard : IsCardinal (hartogs κ) := hartogs_isCardinal κ
  have hωH := subset_trans hω (hHCard.1.transitive _ (self_mem_hartogs_of_isOrdinal hκ.1))
  have hStage := hAC.relativeConstructibleHierarchy_cardEQ A hHCard hωH
  have hPower := hAC.card_spec (℘ κ)
  have hPowEq : ℘ κ ≋ hartogs κ :=
    ⟨(cardLE_of_subset
        (power_subset_relativeConstructibleHierarchy_hartogs hVLA hκ hω hAκ)).trans hStage.le,
      (cardLE_of_subset (hartogs_least κ (card (℘ κ)) hPower.1.1 (fun h ↦
        (cardLT_power κ).2 (hPower.2.ge.trans h)))).trans hPower.2.le⟩
  have hTwoEq : (2 : V) ^ κ ≋ hartogs κ := (two_pow_cardEQ_power κ).trans hPowEq
  exact ⟨hPowEq, hTwoEq,
    card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) hPowEq,
    card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) hTwoEq⟩

/-- **Eventual GCH Threshold Theorem under `V = L[A]`:**
Under `V = L[A]`, there exists an infinite cardinal `κ₀` such that for every cardinal `κ ⊇ κ₀`,
`℘ κ ≋ hartogs κ`, `(2 : V) ^ κ ≋ hartogs κ`, and `card ((2 : V) ^ κ) = hartogs κ`. -/
theorem eventual_gch_of_relativeConstructible {A : V}
    (hVLA : ∀ x : V, IsRelativeConstructible A x) :
    ∃ κ₀ : V, IsCardinal κ₀ ∧ (ω : V) ⊆ κ₀ ∧
      ∀ κ : V, IsCardinal κ → κ₀ ⊆ κ →
        ℘ κ ≋ hartogs κ ∧ (2 : V) ^ κ ≋ hartogs κ ∧ card ((2 : V) ^ κ) = hartogs κ := by
  obtain ⟨α, hα, hAα⟩ := hVLA A
  let κ₀ := hartogs (α ∪ (ω : V))
  have hκ₀Card : IsCardinal κ₀ := hartogs_isCardinal (α ∪ (ω : V))
  have hωκ₀Mem : (ω : V) ∈ κ₀ :=
    mem_hartogs_of_isOrdinal IsOrdinal.ω (cardLE_of_subset (subset_union_right α (ω : V)))
  have hωκ₀ : (ω : V) ⊆ κ₀ := hκ₀Card.1.transitive (ω : V) hωκ₀Mem
  have hακ₀ : α ∈ κ₀ :=
    mem_hartogs_of_isOrdinal hα (cardLE_of_subset (subset_union_left α (ω : V)))
  refine ⟨κ₀, hκ₀Card, hωκ₀, fun κ hκ hκ₀κ ↦ ?_⟩
  have hAκ : A ∈ relativeConstructibleHierarchy A κ :=
    relativeConstructibleHierarchy_subset_of_mem A hκ.1 (hκ₀κ α hακ₀) A hAα
  obtain ⟨h1, h2, _, h4⟩ :=
    eventual_gch_at_cardinal_of_relativeConstructible hVLA hκ (subset_trans hωκ₀ hκ₀κ) hAκ
  exact ⟨h1, h2, h4⟩

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF

/-- **Eventual GCH inside `L[A]`:**
In ambient pure `ZF` (without assuming AC), the relative constructible universe `L[A]`
satisfies that there exists an infinite cardinal `κ₀` above which `2 ^ κ = κ⁺`
(both as equinumerosity `℘ κ ≋ hartogs κ`, `2 ^ κ ≋ hartogs κ`, and as `card (2 ^ κ) =
  hartogs κ`). -/
theorem relativeConstructible_hasEventualGCH (A : V) :
    ∃ κ₀ : RelativeConstructible V A,
      IsCardinal κ₀ ∧ (ω : RelativeConstructible V A) ⊆ κ₀ ∧
      ∀ κ : RelativeConstructible V A, IsCardinal κ → κ₀ ⊆ κ →
        ℘ κ ≋ hartogs κ ∧ (2 : RelativeConstructible V A) ^ κ ≋ hartogs κ ∧
          card ((2 : RelativeConstructible V A) ^ κ) = hartogs κ :=
  eventual_gch_of_relativeConstructible (relativeConstructible_isInternallyRelativeConstructible A)

end RelativeConstructibleModel

end
end FFL.FirstOrder.SetTheory
