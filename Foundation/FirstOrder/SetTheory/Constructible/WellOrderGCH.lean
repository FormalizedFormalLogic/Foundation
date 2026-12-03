module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.BoundedDerivations
public import Foundation.FirstOrder.SetTheory.Provability.Incompleteness
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski

/-!
# Constructible Well-Order, GCH, and Relative Consistency

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleOrderingLocalClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One simultaneous operation-image set costs only six successor stages.
The uniform fifth stage contains all output elements, and bounded Def
admission collects exactly those elements at the sixth stage. -/
theorem godelClosureStep_mem_constructibleHierarchy_advance_six {α S : V}
    (hα : IsOrdinal α) (hS : S ∈ constructibleHierarchy α) :
    godelClosureStep S ∈ constructibleHierarchy (constructibleStageAdvance α 6) := by
  let γ := constructibleStageAdvance α 5
  have hγ : IsOrdinal γ := constructibleStageAdvance_isOrdinal hα 5
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp : constructibleHierarchy α ⊆ constructibleHierarchy γ :=
    constructibleHierarchy_advance_mono hα (show 0 ≤ 5 by decide)
  have hSub : godelClosureStep S ⊆ constructibleHierarchy γ := by
    intro z hz
    rcases mem_godelClosureStep.mp hz with hz | ⟨a, ha, b, hb, i, rfl⟩ | ⟨a, ha, i, rfl⟩
    · exact hUp z (hTrans.transitive S hS z hz)
    · exact godelBinaryOperation_mem_constructibleHierarchy_advance i hα
        (hTrans.transitive S hS a ha) (hTrans.transitive S hS b hb)
    · exact godelUnaryOperation_mem_constructibleHierarchy_advance i hα
        (hTrans.transitive S hS a ha)
  have hDef : godelClosureStep S ∈ definablePowerSet (constructibleHierarchy γ) := by
    let φ : Semisentence ℒₛₑₜ 2 := boundedGodelClosureMember #1 #0
    have hφ : IsMembershipBounded φ := boundedGodelClosureMember_membershipBounded _ _
    apply mem_definablePowerSet_of_evalInSet φ ![S]
      (by intro i; fin_cases i; exact hUp S hS) hSub
    intro z hz
    rw [hφ.evalInSet_iff
      (fun a ha b hb ↦ (constructibleHierarchy_isTransitive hγ).transitive a ha b hb)
      (z :> ![S]) Empty.elim (Fin.cases hz
        (Fin.cases (hUp S hS) (fun i ↦ Fin.elim0 i))) (fun i ↦ Empty.elim i)]
    exact mem_godelClosureStep.trans
      (eval_boundedGodelClosureMember #1 #0 (z :> ![S]) Empty.elim).symm
  change godelClosureStep S ∈ constructibleHierarchy (succ γ)
  rw [constructibleHierarchy_succ hγ]
  exact hDef

/-- Every nonzero limit L stage contains the actual simultaneous
operation-image set of each of its members. No local ZF is assumed. -/
theorem godelClosureStep_mem_constructibleHierarchy_limit {δ S : V}
    (hδ : IsLimitOrdinal δ) (hS : S ∈ constructibleHierarchy δ) :
    godelClosureStep S ∈ constructibleHierarchy δ := by
  obtain ⟨α, hαδ, hS⟩ := (mem_constructibleHierarchy_limit hδ).mp hS
  exact (mem_constructibleHierarchy_limit hδ).mpr
    ⟨constructibleStageAdvance α 6, constructibleStageAdvance_mem_limit hδ hαδ 6,
      godelClosureStep_mem_constructibleHierarchy_advance_six (hδ.1.of_mem hαδ) hS⟩

private theorem limit_ordering_empty {δ : V} (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ constructibleHierarchy δ :=
  mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- All sixteen concrete witnesses are available at every limit L
stage; this is actual witness membership, not only bounded absoluteness. -/
theorem godelOrderingStepWitnesses_mem_constructibleHierarchy_limit {δ R S : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) :
    ∀ i : Fin 16, godelOrderingStepWitnesses R S i ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStepWitnesses
    (limit_ordering_empty hδ) hR hS (godelClosureStep_mem_constructibleHierarchy_limit hδ hS)

theorem godelOrderingStep_mem_constructibleHierarchy_limit {δ R S : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) :
    godelOrderingStep R S ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStep
    (limit_ordering_empty hδ) hR hS (godelClosureStep_mem_constructibleHierarchy_limit hδ hS)

/-- This includes malformed raw inputs: both projections and the total
state step are actual members of the same limit stage. -/
theorem godelOrderingStateStep_mem_constructibleHierarchy_limit {δ p : V}
    (hδ : IsLimitOrdinal δ) (hp : p ∈ constructibleHierarchy δ) :
    godelOrderingStateStep p ∈ constructibleHierarchy δ :=
  (constructibleHierarchy_limit_godelClosed hδ).localOrderingStateStep
    (limit_ordering_empty hδ) (fun _ hS ↦
      godelClosureStep_mem_constructibleHierarchy_limit hδ hS) hp

/-- The fixed primitive-step formula is locally exact at arbitrary
limit L stages, including ones that are not models of ZF. -/
theorem evalInSet_godelOrderingStepFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 3 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) :=
  evalInSet_godelOrderingStepFormula_of_closure (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (limit_ordering_empty hδ) e he
    (godelClosureStep_mem_constructibleHierarchy_limit hδ (he 2))

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleWellOrder -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Successor state: the native definable power set and its canonical
least-depth Gödel order. The raw definition has no well-order guard. -/
noncomputable def constructibleOrderingSuccessor (p : V) : V :=
  ⟨transitiveDefinablePowerSet (kpair.π₁ p),
    godelDefinablePowerSetOrder (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance constructibleOrderingSuccessor.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingSuccessor := by
  unfold constructibleOrderingSuccessor
  zdef

/-- At limits, take the componentwise unions of the preceding states. -/
noncomputable def constructibleOrderingLimit (F : V) : V :=
  ⟨wellOrderFamilyCarrier F, wellOrderFamilyRelation F⟩ₖ

instance constructibleOrderingLimit.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingLimit := by
  unfold constructibleOrderingLimit
  zdef

noncomputable def constructibleOrderingStep (r : V) : V :=
  generalSuccLimitStep ⟨∅, ∅⟩ₖ constructibleOrderingSuccessor constructibleOrderingLimit r

instance constructibleOrderingStep.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingStep :=
  generalSuccLimitStep.definable _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable

/-- Native ordinal recursion simultaneously constructs the carrier and
its order. Off-ordinal default values have no intended interpretation. -/
noncomputable def constructibleOrderingState (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn constructibleOrderingStep α

instance constructibleOrderingState.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingState :=
  IsOrdinal.transfiniteRecursionValueFn_definable _ constructibleOrderingStep.definable

noncomputable def constructibleWellOrder (α : V) : V :=
  kpair.π₂ (constructibleOrderingState α)

instance constructibleWellOrder.definable :
    ℒₛₑₜ-function₁[V] constructibleWellOrder := by
  unfold constructibleWellOrder
  zdef

noncomputable def constructibleOrderingHistory (α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph
    constructibleOrderingStep constructibleOrderingStep.definable α

instance constructibleOrderingHistory.definable :
    ℒₛₑₜ-function₁[V] constructibleOrderingHistory := by
  unfold constructibleOrderingHistory
  exact IsOrdinal.transfiniteRecursionValueFnReplacementGraph_definable _ _

@[simp] theorem constructibleOrderingState_zero :
    constructibleOrderingState (0 : V) = ⟨∅, ∅⟩ₖ :=
  generalSuccLimitValue_zero _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable

theorem constructibleOrderingState_succ {α : V} (hα : IsOrdinal α) :
    constructibleOrderingState (succ α) =
      constructibleOrderingSuccessor (constructibleOrderingState α) :=
  generalSuccLimitValue_succ _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable hα

theorem constructibleOrderingState_limit {α : V} (hα : IsLimitOrdinal α) :
    constructibleOrderingState α =
      constructibleOrderingLimit (range (constructibleOrderingHistory α)) :=
  generalSuccLimitValue_limit _ _ _ constructibleOrderingSuccessor.definable
    constructibleOrderingLimit.definable hα

theorem mem_range_constructibleOrderingHistory {α p : V} :
    p ∈ range (constructibleOrderingHistory α) ↔
      ∃ β ∈ α, p = constructibleOrderingState β := by
  unfold constructibleOrderingHistory constructibleOrderingState
  exact mem_range_transfiniteRecursionValueFnReplacementGraph
    (constructibleOrderingStep : V → V) constructibleOrderingStep.definable α p

/-- The first coordinate is the existing native L hierarchy; no second
hierarchy of externally standard formula codes is introduced. -/
theorem constructibleOrderingState_eq_pair {α : V} (hα : IsOrdinal α) :
    constructibleOrderingState α = ⟨constructibleHierarchy α, constructibleWellOrder α⟩ₖ := by
  have hAll : ∀ α : Ordinal V, constructibleOrderingState α.val =
      ⟨constructibleHierarchy α.val, constructibleWellOrder α.val⟩ₖ := by
    apply transfinite_induction (P := fun α ↦ constructibleOrderingState α =
      ⟨constructibleHierarchy α, constructibleWellOrder α⟩ₖ) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · simp [hz, constructibleWellOrder]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hp := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      have hv : constructibleOrderingState (succ β) =
          ⟨constructibleHierarchy (succ β),
            godelDefinablePowerSetOrder (constructibleWellOrder β) (constructibleHierarchy β)⟩ₖ
              := by
        rw [constructibleOrderingState_succ ho, hp]
        simp only [constructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair,
          constructibleHierarchy_succ ho,
          transitiveDefinablePowerSet_of_transitive (constructibleHierarchy_isTransitive ho)]
      rw [he, hv]
      simp only [constructibleWellOrder, hv, kpair.π₂_kpair]
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      have hc : wellOrderFamilyCarrier (range (constructibleOrderingHistory α.val)) =
          constructibleHierarchy α.val := by
        apply mem_ext
        intro x
        rw [mem_wellOrderFamilyCarrier, mem_constructibleHierarchy_limit hl]
        constructor
        · rintro ⟨X, R, hXR, hx⟩
          obtain ⟨β, hb, he⟩ := mem_range_constructibleOrderingHistory.mp hXR
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          have heX := (kpair_inj (he.trans hp)).1
          exact ⟨β, hb, heX ▸ hx⟩
        · rintro ⟨β, hb, hx⟩
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          exact ⟨_, _, mem_range_constructibleOrderingHistory.mpr ⟨β, hb, hp.symm⟩, hx⟩
      rw [constructibleOrderingState_limit hl]
      simp only [constructibleOrderingLimit, constructibleWellOrder,
        constructibleOrderingState_limit hl, kpair.π₂_kpair, hc]
  exact hAll ⟨α, hα⟩

theorem constructibleWellOrder_zero : constructibleWellOrder (0 : V) = ∅ := by
  simp [constructibleWellOrder]

theorem constructibleWellOrder_succ {α : V} (hα : IsOrdinal α) :
    constructibleWellOrder (succ α) =
      godelDefinablePowerSetOrder (constructibleWellOrder α) (constructibleHierarchy α) := by
  unfold constructibleWellOrder
  rw [constructibleOrderingState_succ hα, constructibleOrderingState_eq_pair hα]
  simp only [constructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair]

theorem constructibleWellOrder_limit {α : V} (hα : IsLimitOrdinal α) :
    constructibleWellOrder α =
      wellOrderFamilyRelation (range (constructibleOrderingHistory α)) := by
  unfold constructibleWellOrder
  rw [constructibleOrderingState_limit hα]
  simp only [constructibleOrderingLimit, kpair.π₂_kpair]

theorem kpair_mem_range_constructibleOrderingHistory {α X R : V} (hα : IsOrdinal α) :
    ⟨X, R⟩ₖ ∈ range (constructibleOrderingHistory α) ↔
      ∃ β ∈ α, X = constructibleHierarchy β ∧ R = constructibleWellOrder β := by
  rw [mem_range_constructibleOrderingHistory]
  constructor
  · rintro ⟨β, hb, he⟩
    exact ⟨β, hb, kpair_inj (he.trans (constructibleOrderingState_eq_pair (hα.of_mem hb)))⟩
  · rintro ⟨β, hb, rfl, rfl⟩
    exact ⟨β, hb, (constructibleOrderingState_eq_pair (hα.of_mem hb)).symm⟩

theorem constructibleOrderingHistory_limit_carrier {α : V} (hα : IsLimitOrdinal α) :
    wellOrderFamilyCarrier (range (constructibleOrderingHistory α)) =
      constructibleHierarchy α := by
  have hp := constructibleOrderingState_eq_pair hα.1
  rw [constructibleOrderingState_limit hα] at hp
  exact (kpair_inj hp).1

/-- Simultaneous induction proves well-ordering and coherence. At a
limit, the preceding orders form a directed family of initial segments. -/
theorem constructibleWellOrder_spec {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) ∧
      ∀ β ∈ α, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
        (constructibleWellOrder α) (constructibleHierarchy α) := by
  have hAll : ∀ α : Ordinal V,
      IsWellOrderOn (constructibleWellOrder α.val) (constructibleHierarchy α.val) ∧
        ∀ β ∈ α.val, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
          (constructibleWellOrder α.val) (constructibleHierarchy α.val) := by
    apply transfinite_induction (P := fun α ↦
      IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) ∧
        ∀ β ∈ α, IsOrderEndExtension (constructibleWellOrder β) (constructibleHierarchy β)
          (constructibleWellOrder α) (constructibleHierarchy α)) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleWellOrder_zero, constructibleHierarchy_zero]
      exact ⟨empty_isWellOrderOn, fun _ h ↦ (not_mem_empty h).elim⟩
    by_cases hs : ∃ γ, α.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hg
      have hPrev := ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
      have ht := constructibleHierarchy_isTransitive ho
      have hWO := godelDefinablePowerSetOrder_isWellOrderOn ht hPrev.1
      have hEnd := godelDefinablePowerSetOrder_endExtension ht hPrev.1
      rw [transitiveDefinablePowerSet_of_transitive ht, ← constructibleWellOrder_succ ho,
        ← constructibleHierarchy_succ ho] at hWO hEnd
      rw [he]
      refine ⟨hWO, ?_⟩
      intro β hb
      rcases mem_succ_iff.mp hb with rfl | hb
      · exact hEnd
      · exact (hPrev.2 β hb).trans hEnd
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      let F := range (constructibleOrderingHistory α.val)
      have hWO : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → IsWellOrderOn R X := by
        intro X R h
        obtain ⟨β, hb, rfl, rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp h
        exact (ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).1
      have hDir : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → ∀ Y S : V, ⟨Y, S⟩ₖ ∈ F →
          ∃ Z T : V, ⟨Z, T⟩ₖ ∈ F ∧ IsOrderEndExtension R X T Z ∧
            IsOrderEndExtension S Y T Z := by
        intro X R h Y S k
        obtain ⟨β, hb, rfl, rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp h
        obtain ⟨γ, hg, rfl, rfl⟩ := (kpair_mem_range_constructibleOrderingHistory α.ordinal).mp k
        let := α.ordinal.of_mem hb
        let := α.ordinal.of_mem hg
        rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hbg | rfl | hgb
        · exact ⟨_, _, k, (ih ⟨γ, inferInstance⟩ (Ordinal.lt_def.mpr hg)).2 β hbg,
            IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _, IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _,
            (ih ⟨β, inferInstance⟩ (Ordinal.lt_def.mpr hb)).2 γ hgb⟩
      have hC : wellOrderFamilyCarrier F = constructibleHierarchy α.val :=
        constructibleOrderingHistory_limit_carrier hl
      have hR : wellOrderFamilyRelation F = constructibleWellOrder α.val :=
        (constructibleWellOrder_limit hl).symm
      refine ⟨?_, ?_⟩
      · simpa only [hC, hR] using wellOrderFamily_isWellOrderOn hWO hDir
      · intro β hb
        have hm : ⟨constructibleHierarchy β, constructibleWellOrder β⟩ₖ ∈ F :=
          (kpair_mem_range_constructibleOrderingHistory α.ordinal).mpr ⟨β, hb, rfl, rfl⟩
        simpa only [hC, hR] using wellOrderFamily_endExtension hWO hDir hm
  exact hAll ⟨α, hα⟩

theorem constructibleWellOrder_isWellOrderOn {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (constructibleWellOrder α) (constructibleHierarchy α) :=
  (constructibleWellOrder_spec hα).1

theorem constructibleWellOrder_endExtension {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    IsOrderEndExtension (constructibleWellOrder α) (constructibleHierarchy α)
      (constructibleWellOrder β) (constructibleHierarchy β) :=
  (constructibleWellOrder_spec hβ).2 α hαβ

theorem constructibleHierarchy_isWellOrderable {α : V} (hα : IsOrdinal α) :
    IsWellOrderable (constructibleHierarchy α) :=
  ⟨constructibleWellOrder α, constructibleWellOrder_isWellOrderOn hα⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingFiniteCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Twenty named one-step values: the sixteen old order witnesses,
old carrier/order projections, and the next carrier/order. -/
def godelOrderingFiniteStepMatrix : Semisentence ℒₛₑₜ 24 :=
  boundedPi1Graph #16 #22 ⋏ (boundedPi2Graph #17 #22 ⋏
    (boundedGodelClosureStepGraph #18 #16 ⋏
      (godelOrderingStepMatrix.subst
        ![#0, #1, #2, #3, #4, #5, #6, #7, #8, #9, #10, #11, #12, #13, #14, #15, #19, #17, #16] ⋏
        boundedKPairGraph #20 #18 #19)))

theorem godelOrderingFiniteStepMatrix_membershipBounded :
    IsMembershipBounded godelOrderingFiniteStepMatrix :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedGodelClosureStepGraph_membershipBounded _ _)
        (.and (godelOrderingStepMatrix_membershipBounded.subst _)
          (boundedKPairGraph_membershipBounded _ _ _))))

/-- The parameter slot is deliberately unused. Every intermediate value
is bounded by one finite certificate, not an omega hull or history. -/
def boundedGodelOrderingFiniteStep : Semisentence ℒₛₑₜ 4 :=
  boundedWitnessBlock 20 #3 godelOrderingFiniteStepMatrix

theorem boundedGodelOrderingFiniteStep_membershipBounded :
    IsMembershipBounded boundedGodelOrderingFiniteStep :=
  boundedWitnessBlock_membershipBounded _ godelOrderingFiniteStepMatrix_membershipBounded

/-- The existing native finite-iteration checker, now with the literal
bounded ordering-step matrix. Arguments: output, unused, seed, natural. -/
def godelOrderingFiniteStateFormula : Semisentence ℒₛₑₜ 4 :=
  finiteIterationCertificateGraph boundedGodelOrderingFiniteStep

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_godelOrderingFiniteStepMatrix (e : Fin 24 → V) :
    V ⊧/e godelOrderingFiniteStepMatrix ↔
      e 16 = kpair.π₁ (e 22) ∧ e 17 = kpair.π₂ (e 22) ∧
        e 18 = godelClosureStep (e 16) ∧
          (V ⊧/![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11,
            e 12, e 13, e 14, e 15, e 19, e 17, e 16] godelOrderingStepMatrix) ∧
          e 20 = ⟨e 18, e 19⟩ₖ := by
  have hValues : Semiterm.val e Empty.elim ∘
      (![#0, #1, #2, #3, #4, #5, #6, #7, #8, #9, #10, #11, #12, #13, #14, #15, #19, #17, #16] :
        Fin 19 → Semiterm ℒₛₑₜ Empty 24) =
        ![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11, e 12, e 13,
          e 14, e 15, e 19, e 17, e 16] := by
    funext i
    fin_cases i <;> rfl
  have hOld : V ⊧/e (godelOrderingStepMatrix.subst
      ![#0, #1, #2, #3, #4, #5, #6, #7, #8, #9, #10, #11, #12, #13, #14, #15, #19, #17, #16]) ↔
      V ⊧/![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11,
        e 12, e 13, e 14, e 15, e 19, e 17, e 16] godelOrderingStepMatrix := by
    rw [Semiformula.eval_substs, hValues]
  simp only [godelOrderingFiniteStepMatrix, LogicalConnective.HomClass.map_and,
    eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_boundedGodelClosureStepGraph, eval_boundedKPairGraph_iff,
    hOld, Semiterm.val_bvar, LogicalConnective.Prop.and_eq]

theorem boundedGodelOrderingFiniteStep_sound (e : Fin 4 → V)
    (h : V ⊧/e boundedGodelOrderingFiniteStep) :
    e 0 = godelOrderingStateStep (e 2) := by
  obtain ⟨w, _hw, hMatrix⟩ := (eval_boundedWitnessBlock (n := 4) (m := 20) #3
    godelOrderingFiniteStepMatrix e Empty.elim).mp h
  obtain ⟨hS, hR, hT, hStep, hPair⟩ := (eval_godelOrderingFiniteStepMatrix _).mp hMatrix
  have hOrder := godelOrderingStepMatrix_sound _ Empty.elim hStep
  change w 19 = godelOrderingStep (w 17) (w 16) at hOrder
  change w 16 = kpair.π₁ (e 2) at hS
  change w 17 = kpair.π₂ (e 2) at hR
  change w 18 = godelClosureStep (w 16) at hT
  change e 0 = ⟨w 18, w 19⟩ₖ at hPair
  simpa only [godelOrderingStateStep, hT, hOrder, hS, hR] using hPair

noncomputable def godelOrderingFiniteStepWitnesses (p : V) : Fin 20 → V :=
  Matrix.appendr (godelOrderingStepWitnesses (kpair.π₂ p) (kpair.π₁ p))
    ![kpair.π₁ p, kpair.π₂ p, godelClosureStep (kpair.π₁ p),
      godelOrderingStep (kpair.π₂ p) (kpair.π₁ p)]

/-- Every raw state has a concrete certificate in the ambient model.
Its finite entries, rather than an opaque global step graph, are displayed. -/
theorem godelOrderingFiniteStepWitnesses_accept (p Y : V) :
    V ⊧/![godelOrderingStateStep p, Y, p,
      finiteVectorSet (godelOrderingFiniteStepWitnesses p)] boundedGodelOrderingFiniteStep := by
  apply (eval_boundedWitnessBlock (n := 4) (m := 20) #3
    godelOrderingFiniteStepMatrix _ Empty.elim).mpr
  refine ⟨godelOrderingFiniteStepWitnesses p,
    self_mem_finiteVectorSet (godelOrderingFiniteStepWitnesses p), ?_⟩
  let e : Fin 24 → V := Matrix.appendr (godelOrderingFiniteStepWitnesses p)
    ![godelOrderingStateStep p, Y, p, finiteVectorSet (godelOrderingFiniteStepWitnesses p)]
  change V ⊧/e godelOrderingFiniteStepMatrix
  have hOldEnv : ![e 0, e 1, e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10, e 11,
      e 12, e 13, e 14, e 15, e 19, e 17, e 16] =
      Matrix.appendr (godelOrderingStepWitnesses (kpair.π₂ p) (kpair.π₁ p))
        ![godelOrderingStep (kpair.π₂ p) (kpair.π₁ p), kpair.π₂ p, kpair.π₁ p] := by
    funext i
    fin_cases i <;> rfl
  apply (eval_godelOrderingFiniteStepMatrix e).mpr
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  exact Eq.mpr (congrArg (fun a : Fin 19 → V ↦ V ⊧/a godelOrderingStepMatrix) hOldEnv)
    (godelOrderingStepWitnesses_matrix
      ![godelOrderingStep (kpair.π₂ p) (kpair.π₁ p), kpair.π₂ p, kpair.π₁ p] Empty.elim rfl)

private theorem finiteOrdering_appendr_mem {W : Type*} {P : W → Prop} {n m : ℕ}
    (w : Fin m → W) (e : Fin n → W) (hw : ∀ i, P (w i)) (he : ∀ i, P (e i)) :
    ∀ i, P (Matrix.appendr w e i) := by
  induction m with
  | zero => intro i; simpa [Matrix.empty_eq] using he i
  | succ m ih =>
    have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [← hSplit, Matrix.appendr_cons]
    exact Fin.cases (hw 0) (ih _ (fun i ↦ hw i.succ))

theorem IsClosedUnderGodelOperations.localOrderingFiniteStepWitnesses {M p : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hp : p ∈ M)
    (hNext : godelClosureStep (kpair.π₁ p) ∈ M) :
    ∀ i, godelOrderingFiniteStepWitnesses p i ∈ M := by
  have hS := hM.localPi1 hp
  have hR := hM.localPi2 hp
  exact finiteOrdering_appendr_mem _ _
    (hM.localOrderingStepWitnesses hEmpty hR hS hNext)
    (Fin.cases hS (Fin.cases hR (Fin.cases hNext
      (Fin.cases (hM.localOrderingStep hEmpty hR hS hNext) (fun i ↦ Fin.elim0 i)))))

/-- The actual bounded local certificate belongs to the carrier under
the setwise closure premise. No transitivity is needed for this existence. -/
theorem exists_localOrderingFiniteStepCertificate {M p : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hp : p ∈ M)
    (hNext : godelClosureStep (kpair.π₁ p) ∈ M) (Y : V) :
    ∃ c ∈ M, V ⊧/![godelOrderingStateStep p, Y, p, c] boundedGodelOrderingFiniteStep :=
  ⟨finiteVectorSet (godelOrderingFiniteStepWitnesses p),
    hM.finiteVectorSet_mem hEmpty _ (hM.localOrderingFiniteStepWitnesses hEmpty hp hNext),
    godelOrderingFiniteStepWitnesses_accept p Y⟩

/-- Individual ordered rounds are present at every native finite index;
the set of all such rounds is not asserted to be in the carrier. -/
theorem godelOrderingState_mem_of_stepClosed {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M) :
    ∀ n ∈ (ω : V), godelOrderingState R S n ∈ M := by
  apply finiteIteration_values_mem_of_stepClosed
    (godelOrderingState R S) (by zdef) godelOrderingStateStep
    (godelOrderingState_zero R S) (fun i hi ↦ godelOrderingState_succ R S hi)
    (hM.kpair hS hR)
  intro p hp
  exact hM.localOrderingStateStep hEmpty hNext hp

/-- A fixed literal finite-iteration formula computes the original
native ordered state locally. It requires neither omega as a member,
nor local ZF, nor the whole ordered hull/history as a member. -/
theorem evalInSet_godelOrderingFiniteStateFormula {M R S y n : V}
    (hTrans : IsTransitive M)
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hy : y ∈ M) (hn : n ∈ M)
    (hNext : ∀ X ∈ M, godelClosureStep X ∈ M) :
    evalInSet M ![y, 0, ⟨S, R⟩ₖ, n] Empty.elim godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n := by
  apply evalInSet_finiteIterationCertificateGraph_of_stepClosed hTrans hM hEmpty
    boundedGodelOrderingFiniteStep_membershipBounded
    (fun _ p ↦ godelOrderingStateStep p) (0 : V)
    (fun _ _ _ _ h ↦ boundedGodelOrderingFiniteStep_sound _ h)
    (godelOrderingState R S) (by zdef)
    (godelOrderingState_zero R S) (fun i hi ↦ godelOrderingState_succ R S hi)
    (Fin.cases hy (Fin.cases (by simpa [zero_def] using hEmpty)
      (Fin.cases (hM.kpair hS hR) (Fin.cases hn (fun i ↦ Fin.elim0 i)))))
    (fun p hp ↦ hM.localOrderingStateStep hEmpty hNext hp)
  intro p hp
  exact exists_localOrderingFiniteStepCertificate hM hEmpty hp
    (hNext _ (hM.localPi1 hp)) 0

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleClassWellOrder -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The coherent union of the canonical native stage orders. This is a
definable class relation, not a set containing all constructible pairs. -/
def constructibleLess (x y : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ ⟨x, y⟩ₖ ∈ constructibleWellOrder α

instance constructibleLess.definable : ℒₛₑₜ-relation[V] constructibleLess := by
  unfold constructibleLess
  zdef

theorem constructibleLess_support {x y : V} (h : constructibleLess x y) :
    IsConstructible x ∧ IsConstructible y := by
  obtain ⟨α, hα, hxy⟩ := h
  have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hxy)
  exact ⟨⟨α, hα, hp.1⟩, ⟨α, hα, hp.2⟩⟩

/-- Every predecessor of a point in Lα already lies in Lα, with precisely
the native stage comparison. End-extension, not merely agreement on old
pairs, is essential for the larger witnessing-stage case. -/
theorem constructibleLess_predecessor_iff {α x y : V} (hα : IsOrdinal α)
    (hx : x ∈ constructibleHierarchy α) :
    constructibleLess y x ↔ y ∈ constructibleHierarchy α ∧
      ⟨y, x⟩ₖ ∈ constructibleWellOrder α := by
  constructor
  · rintro ⟨β, hβ, hyx⟩
    have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hβ).1.subset_prod _ hyx)
    let := hα
    let := hβ
    rcases IsOrdinal.mem_trichotomy (α := β) (β := α) with hβα | rfl | hαβ
    · have hEnd := constructibleWellOrder_endExtension hα hβα
      exact ⟨hEnd.1 _ hp.1, hEnd.2.1 _ hyx⟩
    · exact ⟨hp.1, hyx⟩
    · have hEnd := constructibleWellOrder_endExtension hβ hαβ
      have hy := hEnd.2.2.2 x hx y hp.1 hyx
      exact ⟨hy, (hEnd.2.2.1 y hy x hx).mp hyx⟩
  · rintro ⟨_hy, hyx⟩
    exact ⟨α, hα, hyx⟩

theorem constructibleLess_iff_of_mem {α x y : V} (hα : IsOrdinal α)
    (hx : x ∈ constructibleHierarchy α) (hy : y ∈ constructibleHierarchy α) :
    constructibleLess x y ↔ ⟨x, y⟩ₖ ∈ constructibleWellOrder α := by
  rw [constructibleLess_predecessor_iff hα hy]
  exact and_iff_right hx

theorem constructibleLess_irrefl (x : V) : ¬ constructibleLess x x := by
  rintro ⟨α, hα, hxx⟩
  have hx := (kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hxx)).1
  exact (constructibleWellOrder_isWellOrderOn hα).1.irrefl hx hxx

theorem constructibleLess_trans {x y z : V}
    (hxy : constructibleLess x y) (hyz : constructibleLess y z) : constructibleLess x z := by
  obtain ⟨α, hα, hyz⟩ := hyz
  have hp := kpair_mem_iff.mp ((constructibleWellOrder_isWellOrderOn hα).1.subset_prod _ hyz)
  obtain ⟨hx, hxy⟩ := (constructibleLess_predecessor_iff hα hp.1).mp hxy
  exact ⟨α, hα, (constructibleWellOrder_isWellOrderOn hα).1.trans hx hp.1 hp.2 hxy hyz⟩

theorem constructibleLess_asymm {x y : V} (hxy : constructibleLess x y) :
    ¬ constructibleLess y x :=
  fun hyx ↦ constructibleLess_irrefl x (constructibleLess_trans hxy hyx)

theorem constructibleLess_trichotomy {x y : V} (hx : IsConstructible x)
    (hy : IsConstructible y) : constructibleLess x y ∨ x = y ∨ constructibleLess y x := by
  obtain ⟨α, hα, h⟩ := exists_constructibleHierarchy_stage_of_finite ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  rcases (constructibleWellOrder_isWellOrderOn hα).1.trichotomy (h 0) (h 1) with hp | he | hp
  · exact Or.inl ⟨α, hα, hp⟩
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨α, hα, hp⟩)

/-- Each initial segment of the global class order is an actual set,
obtained by Separation inside any native stage containing the point. -/
theorem constructibleLess_isSetLikeClassRelation :
    IsSetLikeClassRelation (IsConstructible (V := V)) constructibleLess := by
  intro x hx
  obtain ⟨α, hα, hx⟩ := hx
  let E : V := {y ∈ constructibleHierarchy α ; ⟨y, x⟩ₖ ∈ constructibleWellOrder α}
  refine ⟨E, fun y ↦ ?_⟩
  change y ∈ {y ∈ constructibleHierarchy α ; ⟨y, x⟩ₖ ∈ constructibleWellOrder α} ↔ _
  rw [mem_sep_iff]
  change (y ∈ constructibleHierarchy α ∧ ⟨y, x⟩ₖ ∈ constructibleWellOrder α) ↔
    IsConstructible y ∧ constructibleLess y x
  constructor
  · intro h
    exact ⟨⟨α, hα, h.1⟩, (constructibleLess_predecessor_iff hα hx).mpr h⟩
  · intro h
    exact (constructibleLess_predecessor_iff hα hx).mp h.2

/-- Internal class well-foundedness, meaning minimality for every
nonempty native set and set-sized predecessor classes. No external
well-foundedness of the ambient ZF model is asserted. -/
theorem constructibleLess_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsConstructible (V := V)) constructibleLess := by
  refine ⟨constructibleLess_isSetLikeClassRelation, ?_⟩
  intro A hA hn
  obtain ⟨α, hα, hSub⟩ := exists_constructibleHierarchy_stage_of_subset hA
  obtain ⟨m, hm, hLeast⟩ := (constructibleWellOrder_isWellOrderOn hα).2 A hSub ⟨hn⟩
  refine ⟨m, hm, fun y hy hyLess ↦ ?_⟩
  have hyPair := ((constructibleLess_predecessor_iff hα (hSub _ hm)).mp hyLess).2
  rcases hLeast y hy with he | hmPair
  · subst y
    exact (constructibleWellOrder_isWellOrderOn hα).1.irrefl (hSub _ hm) hyPair
  · exact (constructibleWellOrder_isWellOrderOn hα).1.asymm (hSub _ hm) (hSub _ hy) hmPair hyPair

theorem exists_constructibleLess_minimal_definable_subclass
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → IsConstructible x) (hn : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → ¬ constructibleLess y x :=
  constructibleLess_isWellFoundedClassRelation.exists_minimal_subclass
    IsConstructible.definable constructibleLess.definable P hP hSub hn

/-- A nonempty definable constructible subclass has a least point of
the coherent strict class order, not just a minimal point in one bound. -/
theorem exists_constructibleLess_least_definable_subclass
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → IsConstructible x) (hn : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → y = x ∨ constructibleLess x y := by
  obtain ⟨x, hx, hMin⟩ := exists_constructibleLess_minimal_definable_subclass P hP hSub hn
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  rcases constructibleLess_trichotomy (hSub x hx) (hSub y hy) with h | he | h
  · exact Or.inr h
  · exact Or.inl he.symm
  · exact (hMin y hy h).elim

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOrderRestrictions -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- End extension determines the old relation by restriction. Only
support of the old relation is needed, not a well-ordering assumption. -/
theorem IsOrderEndExtension.restriction_eq {R X S Y : V}
    (h : IsOrderEndExtension R X S Y) (hR : R ⊆ X ×ˢ X) :
    S ∩ (X ×ˢ X) = R := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hS, hXX⟩ := mem_inter_iff.mp hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hXX
    exact (h.2.2.1 x hx y hy).mp hS
  · intro p hp
    exact mem_inter_iff.mpr ⟨h.2.1 p hp, hR p hp⟩


/-- Every earlier canonical relation is obtained from any later one
by an individual rudimentary restriction, without collecting a history. -/
theorem constructibleWellOrder_restriction {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleWellOrder β ∩
      (constructibleHierarchy α ×ˢ constructibleHierarchy α) =
        constructibleWellOrder α := by
  let := hα
  let := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with rfl | h
  · apply subset_antisymm
    · intro p hp
      exact (mem_inter_iff.mp hp).1
    · intro p hp
      exact mem_inter_iff.mpr
        ⟨hp, (constructibleWellOrder_isWellOrderOn hβ).1.subset_prod p hp⟩
  · exact (constructibleWellOrder_endExtension hβ h).restriction_eq
      (constructibleWellOrder_isWellOrderOn hα).1.subset_prod

/-- Two points in a limit carrier already occur in one earlier carrier.
This is a finite comparison of their two ordinal witnesses, not choice. -/
theorem exists_common_constructibleStage_below_limit {α x y : V}
    (hα : IsLimitOrdinal α)
    (hx : x ∈ constructibleHierarchy α) (hy : y ∈ constructibleHierarchy α) :
    ∃ β ∈ α, x ∈ constructibleHierarchy β ∧ y ∈ constructibleHierarchy β := by
  obtain ⟨β, hβα, hx⟩ := (mem_constructibleHierarchy_limit hα).mp hx
  obtain ⟨γ, hγα, hy⟩ := (mem_constructibleHierarchy_limit hα).mp hy
  let := hα.1.of_mem hβα
  let := hα.1.of_mem hγα
  rcases IsOrdinal.subset_or_supset (α := β) (β := γ) with h | h
  · exact ⟨γ, hγα, constructibleHierarchy_mono inferInstance inferInstance h _ hx, hy⟩
  · exact ⟨β, hβα, hx, constructibleHierarchy_mono inferInstance inferInstance h _ hy⟩

/-- At a limit, membership of a pair is witnessed at an earlier stage.
The statement does not ask for a set of the earlier order values. -/
theorem mem_constructibleWellOrder_limit_iff {α p : V} (hα : IsLimitOrdinal α) :
    p ∈ constructibleWellOrder α ↔ ∃ β ∈ α, p ∈ constructibleWellOrder β := by
  rw [constructibleWellOrder_limit hα, mem_wellOrderFamilyRelation]
  constructor
  · rintro ⟨X, R, hXR, hp⟩
    obtain ⟨β, hβ, rfl, rfl⟩ :=
      (kpair_mem_range_constructibleOrderingHistory hα.1).mp hXR
    exact ⟨β, hβ, hp⟩
  · rintro ⟨β, hβ, hp⟩
    exact ⟨constructibleHierarchy β, constructibleWellOrder β,
      (kpair_mem_range_constructibleOrderingHistory hα.1).mpr ⟨β, hβ, rfl, rfl⟩, hp⟩

/-- Sparse successor equations for restrictions of one named candidate.
No whole sequence of order relations, well-order guard, or extra limit
equation is part of this predicate. -/
def HasConstructibleOrderSuccessorRestrictions (R α : V) : Prop :=
  ∀ β ∈ α,
    R ∩ (constructibleHierarchy (succ β) ×ˢ constructibleHierarchy (succ β)) =
      godelDefinablePowerSetOrder
        (R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β))
        (constructibleHierarchy β)

instance HasConstructibleOrderSuccessorRestrictions.definable :
    ℒₛₑₜ-relation[V] (HasConstructibleOrderSuccessorRestrictions : V → V → Prop) := by
  unfold HasConstructibleOrderSuccessorRestrictions
  zdef

theorem constructibleWellOrder_successorRestrictions {α : V} (hα : IsOrdinal α) :
    HasConstructibleOrderSuccessorRestrictions (constructibleWellOrder α) α := by
  intro β hβ
  have hβOrd := hα.of_mem hβ
  let := hα
  let := hβOrd
  rw [constructibleWellOrder_restriction hβOrd.succ hα
      (Ordinal.subset_succ_iff.mpr hβ),
    constructibleWellOrder_restriction hβOrd hα (IsOrdinal.ssubset_iff.mpr hβ).1,
    constructibleWellOrder_succ hβOrd]

/-- The restrictions' limit equations are automatic from continuity of
the carriers. Native ordinal induction therefore recovers every earlier
order from just the candidate's successor equations. -/
theorem HasConstructibleOrderSuccessorRestrictions.restriction_eq
    {R α : V} (h : HasConstructibleOrderSuccessorRestrictions R α)
    {β : V} (hβ : IsOrdinal β) (hβα : β ⊆ α) :
    R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) =
      constructibleWellOrder β := by
  have hAll : ∀ β : Ordinal V, β.val ⊆ α →
      R ∩ (constructibleHierarchy β.val ×ˢ constructibleHierarchy β.val) =
        constructibleWellOrder β.val := by
    apply transfinite_induction (P := fun β ↦ β ⊆ α →
      R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) =
        constructibleWellOrder β) (by zdef)
    intro β ih hSub
    by_cases hz : β.val = 0
    · apply mem_ext
      intro p
      simp [hz, constructibleWellOrder_zero]
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, hEq⟩ := hs
      have hγβ : γ ∈ β.val := hEq.symm ▸ mem_succ_self γ
      have hγOrd := β.ordinal.of_mem hγβ
      have hγSub : γ ⊆ α := by
        intro ξ hξ
        exact hSub ξ (β.ordinal.transitive γ hγβ ξ hξ)
      have hEarlier := ih ⟨γ, hγOrd⟩ (Ordinal.lt_def.mpr hγβ) hγSub
      rw [hEq, h γ (hSub γ hγβ), hEarlier, constructibleWellOrder_succ hγOrd]
    · have hLimit : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (β.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      apply subset_antisymm
      · intro p hp
        obtain ⟨hR, hPair⟩ := mem_inter_iff.mp hp
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hPair
        obtain ⟨γ, hγ, hxγ, hyγ⟩ := exists_common_constructibleStage_below_limit hLimit hx hy
        have hγOrd := β.ordinal.of_mem hγ
        have hγSub : γ ⊆ α := by
          intro ξ hξ
          exact hSub ξ (β.ordinal.transitive γ hγ ξ hξ)
        have hEarlier := ih ⟨γ, hγOrd⟩ (Ordinal.lt_def.mpr hγ) hγSub
        have hIn : ⟨x, y⟩ₖ ∈ constructibleWellOrder γ := by
          rw [← hEarlier]
          exact mem_inter_iff.mpr ⟨hR, kpair_mem_iff.mpr ⟨hxγ, hyγ⟩⟩
        exact (constructibleWellOrder_endExtension β.ordinal hγ).2.1 _ hIn
      · intro p hp
        obtain ⟨γ, hγ, hpγ⟩ := (mem_constructibleWellOrder_limit_iff hLimit).mp hp
        have hγOrd := β.ordinal.of_mem hγ
        have hγSub : γ ⊆ α := by
          intro ξ hξ
          exact hSub ξ (β.ordinal.transitive γ hγ ξ hξ)
        have hEarlier := ih ⟨γ, hγOrd⟩ (Ordinal.lt_def.mpr hγ) hγSub
        have hR : p ∈ R := by
          rw [← hEarlier] at hpγ
          exact (mem_inter_iff.mp hpγ).1
        exact mem_inter_iff.mpr
          ⟨hR, (constructibleWellOrder_isWellOrderOn β.ordinal).1.subset_prod p hp⟩
  exact hAll ⟨β, hβ⟩ hβα

/-- Support and sparse successor restrictions characterize the actual
canonical order. There is no well-foundedness or whole-history premise. -/
theorem eq_constructibleWellOrder_iff_successorRestrictions {R α : V}
    (hα : IsOrdinal α) :
    R = constructibleWellOrder α ↔
      R ⊆ constructibleHierarchy α ×ˢ constructibleHierarchy α ∧
        HasConstructibleOrderSuccessorRestrictions R α := by
  constructor
  · rintro rfl
    exact ⟨(constructibleWellOrder_isWellOrderOn hα).1.subset_prod,
      constructibleWellOrder_successorRestrictions hα⟩
  · rintro ⟨hSupport, hSteps⟩
    have hRestrict := hSteps.restriction_eq hα (subset_refl α)
    have hSelf : R ∩ (constructibleHierarchy α ×ˢ constructibleHierarchy α) = R := by
      apply subset_antisymm
      · intro p hp
        exact (mem_inter_iff.mp hp).1
      · intro p hp
        exact mem_inter_iff.mpr ⟨hp, hSupport p hp⟩
    exact hSelf.symm.trans hRestrict

/-- A named final order gives every earlier restriction as an actual
member of any primitively closed carrier containing the stage carrier. -/
theorem IsClosedUnderGodelOperations.constructibleOrderRestriction_mem {M R β : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hR : R ∈ M) (hβ : constructibleHierarchy β ∈ M) :
    R ∩ (constructibleHierarchy β ×ˢ constructibleHierarchy β) ∈ M :=
  hM.inter hR (hM.prod hβ hβ)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleWellOrderChoice -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The uniform canonical stage construction proves V=L implies the
well-ordering principle. No constructibility-of-orders premise is added. -/
theorem hasWellOrdering_of_constructibility (hVL : ∀ X : V, IsConstructible X) :
    HasWellOrdering V :=
  hasWellOrdering_of_constructibleStages hVL (fun _ hα ↦ constructibleHierarchy_isWellOrderable hα)

theorem hasChoice_of_constructibility (hVL : ∀ X : V, IsConstructible X) : HasChoice V :=
  (hasWellOrdering_of_constructibility hVL).hasChoice

/-- Semantic implication between the actual fixed V=L and choice
sentences, valid in every native ZF model. -/
theorem models_choice_of_axiomOfConstructibility (hVL : V↓[ℒₛₑₜ] ⊧ axiomOfConstructibility) :
    V↓[ℒₛₑₜ] ⊧ Axiom.choice :=
  models_choice_iff.mpr (hasChoice_of_constructibility (eval_axiomOfConstructibility.mp hVL))

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Apply the same ZF theorem inside L, which already satisfies V=L.
This avoids assuming ambient AC or upward absoluteness of well-orders. -/
theorem constructible_hasWellOrdering : HasWellOrdering (Constructible V) :=
  hasWellOrdering_of_constructibility constructible_isInternallyConstructible

theorem constructible_hasChoice : HasChoice (Constructible V) :=
  constructible_hasWellOrdering.hasChoice

theorem constructible_modelsAC : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 :=
  models_AC_iff.mpr constructible_hasChoice

/-- The global constructible class is a ZFC model over ambient ZF alone.
The full external ZF schemas were established before constructing choice. -/
theorem constructible_modelsZFC : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  Semantics.ModelsSet.union_iff.mpr ⟨constructible_modelsZF, constructible_modelsAC⟩

theorem constructible_evalInClass_choice :
    evalInClass (IsConstructible (V := V)) ![] Axiom.choice :=
  (constructible_modelsSentence_iff Axiom.choice).mp (models_choice_iff.mpr constructible_hasChoice)

end
end FFL.FirstOrder.SetTheory

/-! ### LevyGodelWellOrderOperations -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- Exact raw paired-state step. Total projections are used even on
non-pair inputs; no well-order or state-validity guard is inserted. -/
def godelOrderingStateStepFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (boundedPi1Graph #3 #5 ⋏
    (boundedPi2Graph #2 #5 ⋏ (boundedGodelClosureStepGraph #1 #3 ⋏
      (godelOrderingStepFormula.subst ![#0, #2, #3] ⋏ boundedKPairGraph #4 #1 #0)))))))

theorem godelOrderingStateStepFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingStateStepFormula := by
  have h₁ : IsLevyFormula.{0, v} 𝚺 1
      (boundedPi1Graph #3 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi1Graph_membershipBounded _ _)).of_zero
  have h₂ : IsLevyFormula.{0, v} 𝚺 1
      (boundedPi2Graph #2 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  have h₃ : IsLevyFormula.{0, v} 𝚺 1
      (boundedGodelClosureStepGraph #1 #3 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedGodelClosureStepGraph_membershipBounded _ _)).of_zero
  have h₄ : IsLevyFormula.{0, v} 𝚺 1
      (boundedKPairGraph #4 #1 #0 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (h₁.and (h₂.and (h₃.and
    ((godelOrderingStepFormula_sigmaOne.rew (Rew.subst ![#0, #2, #3])).and h₄)))).exs.exs.exs.exs

/-- The distinguished carrier is appended before primitive closure. The
extra witnesses name zero, the singleton, and the sum carrier. -/
def godelOrderingSeedOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃¹ (∃¹ (∃¹ (boundedNumeralGraph 0 #2 ⋏
    (boundedSingletonGraph #1 #5 ⋏ boundedOrderedUnionGraph #3 #4 #5 #2 #1 #0))))

theorem godelOrderingSeedOrderFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingSeedOrderFormula :=
  ((IsLevyFormula.of_bounded 𝚺
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedSingletonGraph_membershipBounded _ _)
        (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _)))).of_zero).exs.exs.exs

/-- Componentwise limit unions, with raw domain and range witnesses. -/
def wellOrderFamilyCarrierFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedDomainGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)

def wellOrderFamilyRelationFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)

theorem wellOrderFamilyCarrierFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 wellOrderFamilyCarrierFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedDomainGraph_membershipBounded _ _)
    (boundedSUnionGraph_membershipBounded _ _))).of_zero).exs

theorem wellOrderFamilyRelationFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 wellOrderFamilyRelationFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedRangeGraph_membershipBounded _ _)
    (boundedSUnionGraph_membershipBounded _ _))).of_zero).exs

def constructibleOrderingLimitFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (wellOrderFamilyCarrierFormula.subst ![#1, #3] ⋏
    (wellOrderFamilyRelationFormula.subst ![#0, #3] ⋏ boundedKPairGraph #2 #1 #0)))

theorem constructibleOrderingLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingLimitFormula := by
  have hPair : IsLevyFormula.{0, v} 𝚺 1
      (boundedKPairGraph #2 #1 #0 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact ((wellOrderFamilyCarrierFormula_sigmaOne.rew (Rew.subst ![#1, #3])).and
    ((wellOrderFamilyRelationFormula_sigmaOne.rew (Rew.subst ![#0, #3])).and hPair)).exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_godelOrderingStateStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelOrderingStateStepFormula ↔
      e 0 = godelOrderingStateStep (e 1) := by
  simp only [godelOrderingStateStepFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_boundedGodelClosureStepGraph, Semiformula.eval_substs,
    eval_godelOrderingStepFormula, eval_boundedKPairGraph_iff, Semiterm.val_bvar]
  simp [godelOrderingStateStep]

theorem eval_godelOrderingSeedOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelOrderingSeedOrderFormula ↔
      e 0 = godelOrderingSeedOrder (e 1) (e 2) := by
  simp only [godelOrderingSeedOrderFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff,
    eval_boundedSingletonGraph_iff, eval_boundedOrderedUnionGraph, Semiterm.val_bvar]
  simp [godelOrderingSeedOrder, zero_def]

theorem eval_wellOrderFamilyCarrierFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε wellOrderFamilyCarrierFormula ↔
      e 0 = wellOrderFamilyCarrier (e 1) := by
  simp only [wellOrderFamilyCarrierFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedDomainGraph_iff,
    eval_boundedSUnionGraph_iff, Semiterm.val_bvar]
  simp [wellOrderFamilyCarrier]

theorem eval_wellOrderFamilyRelationFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε wellOrderFamilyRelationFormula ↔
      e 0 = wellOrderFamilyRelation (e 1) := by
  simp only [wellOrderFamilyRelationFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedRangeGraph_iff,
    eval_boundedSUnionGraph_iff, Semiterm.val_bvar]
  simp [wellOrderFamilyRelation]

theorem eval_constructibleOrderingLimitFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleOrderingLimitFormula ↔
      e 0 = constructibleOrderingLimit (e 1) := by
  simp only [constructibleOrderingLimitFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
    eval_wellOrderFamilyCarrierFormula, eval_wellOrderFamilyRelationFormula,
    eval_boundedKPairGraph_iff, Semiterm.val_bvar]
  simp [constructibleOrderingLimit]

theorem godelOrderingStateStepFormula_singleValued :
    ZFFormulaSingleValued.{0, v} godelOrderingStateStepFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_godelOrderingStateStepFormula (y :> e) ε).mp hy).trans
    ((eval_godelOrderingStateStepFormula (z :> e) ε).mp hz).symm

theorem godelOrderingStateStepFormula_total : ZFFormulaTotal.{0,
  v} godelOrderingStateStepFormula := by
  intro V _ _ _ e ε
  exact ⟨godelOrderingStateStep (e 0), (eval_godelOrderingStateStepFormula _ ε).mpr rfl⟩

theorem godelOrderingStateStepFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingStateStepFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 godelOrderingStateStepFormula :=
  godelOrderingStateStepFormula_sigmaOne.graph_isDelta
    godelOrderingStateStepFormula_singleValued godelOrderingStateStepFormula_total

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingLocalComparison -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- Five named finite comparison witnesses followed by the four original
arguments; the finite-state certificate supplies its own intrinsic index guard. -/
def localGodelOrderingHullComparisonBodyFormula : Semisentence ℒₛₑₜ 9 :=
  boundedKPairGraph #4 #8 #7 ⋏ (boundedNumeralGraph 0 #0 ⋏
    (godelOrderingFiniteStateFormula.subst ![#2, #0, #4, #3] ⋏
      (boundedPi2Graph #1 #2 ⋏ boundedPairMemGraph #1 #5 #6)))

/-- Pair comparison has a native finite-round certificate. Arguments are
(x, y, old-order, old-carrier); the named seed is carrier-first. Neither the
whole omega history nor its union relation is a witness. -/
def localGodelOrderingHullComparisonFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (∃¹ localGodelOrderingHullComparisonBodyFormula))))

theorem godelOrderingFiniteStateFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingFiniteStateFormula := by
  have hBound : IsMembershipBounded
      ((boundedFiniteIterationWitness boundedGodelOrderingFiniteStep).subst
        (![#3, #4, #5, #6, #2, #1, #0] : Fin 7 → Semiterm ℒₛₑₜ Empty 7)) :=
    (boundedFiniteIterationWitness_membershipBounded
      boundedGodelOrderingFiniteStep_membershipBounded).subst _
  exact (IsLevyFormula.of_bounded 𝚷 hBound).sigma.exs.exs

theorem localGodelOrderingHullComparisonFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 localGodelOrderingHullComparisonFormula := by
  have hBound {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (h : IsMembershipBounded φ) :
      IsLevyFormula.{0, v} 𝚺 1 φ := (IsLevyFormula.of_bounded 𝚺 h).of_zero
  exact ((hBound (boundedKPairGraph_membershipBounded _ _ _)).and
    ((hBound (boundedNumeralGraph_membershipBounded 0 _)).and
      ((godelOrderingFiniteStateFormula_sigmaOne.rew (Rew.subst ![#2, #0, #4, #3])).and
        ((hBound (boundedPi2Graph_membershipBounded _ _)).and
          (hBound (boundedPairMemGraph_membershipBounded _ _ _)))))).exs.exs.exs.exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exact ambient finite-state semantics, with an arbitrary deliberately
unused parameter. Every natural index is native, not externally decoded. -/
theorem eval_godelOrderingFiniteStateFormula (R S y n Y : V) :
    V ⊧/![y, Y, ⟨S, R⟩ₖ, n] godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n := by
  rw [godelOrderingFiniteStateFormula, eval_finiteIterationCertificateGraph_iff]
  constructor
  · rintro ⟨h, K, U, hAccept⟩
    exact boundedFiniteIterationWitness_sound boundedGodelOrderingFiniteStep
      (fun _ p ↦ godelOrderingStateStep p) Y
      (fun _ _ _ _ h ↦ boundedGodelOrderingFiniteStep_sound _ h)
      (godelOrderingState R S) (by zdef) (godelOrderingState_zero R S)
      (fun i hi ↦ godelOrderingState_succ R S hi) hAccept
  · rintro ⟨hn, rfl⟩
    obtain ⟨h, K, U, hAccept⟩ := exists_boundedFiniteIterationWitness boundedGodelOrderingFiniteStep
      Y (godelOrderingState R S) (by zdef) (fun i _hi ↦
        ⟨finiteVectorSet (godelOrderingFiniteStepWitnesses (godelOrderingState R S i)),
          by simpa only [godelOrderingState_succ R S _hi] using
            godelOrderingFiniteStepWitnesses_accept (godelOrderingState R S i) Y⟩) hn
    exact ⟨h, K, U, by simpa [godelOrderingState_zero] using hAccept⟩

/-- The actual raw hull relation is the union of its native finite-round
relations. A well-order hypothesis is not needed for this equality. -/
theorem kpair_mem_godelOrderingHullOrder_iff {R S x y : V} :
    ⟨x, y⟩ₖ ∈ godelOrderingHullOrder R S ↔
      ∃ n ∈ (ω : V), ⟨x, y⟩ₖ ∈ kpair.π₂ (godelOrderingState R S n) := by
  rw [godelOrderingHullOrder, mem_wellOrderFamilyRelation]
  constructor
  · rintro ⟨X, T, hXT, hPair⟩
    obtain ⟨n, hn, _hX, rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
    exact ⟨n, hn, hPair⟩
  · rintro ⟨n, hn, hPair⟩
    exact ⟨_, _, kpair_mem_godelOrderingHullFamily.mpr ⟨n, hn, rfl, rfl⟩, hPair⟩

private theorem comparisonBody_eval (e : Fin 9 → V) :
    V ⊧/e localGodelOrderingHullComparisonBodyFormula ↔
      e 4 = ⟨e 8, e 7⟩ₖ ∧ e 0 = (0 : V) ∧
        (V ⊧/![e 2, e 0, e 4, e 3] godelOrderingFiniteStateFormula) ∧
          e 1 = kpair.π₂ (e 2) ∧ ⟨e 5, e 6⟩ₖ ∈ e 1 := by
  have hFinite : V ⊧/e (godelOrderingFiniteStateFormula.subst ![#2, #0, #4, #3]) ↔
      V ⊧/![e 2, e 0, e 4, e 3] godelOrderingFiniteStateFormula := by
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ V ⊧/w godelOrderingFiniteStateFormula)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
  simp only [localGodelOrderingHullComparisonBodyFormula, LogicalConnective.HomClass.map_and,
    eval_boundedKPairGraph_iff, eval_boundedNumeralGraph_iff, hFinite,
    eval_boundedPi2Graph_iff, eval_boundedPairMemGraph_iff, Semiterm.val_bvar]
  simp only [LogicalConnective.Prop.and_eq, cast_zero_def, zero_def]

/-- The fixed finite-round formula defines the existing whole-hull pair
relation, without collecting that whole relation as a local witness. -/
theorem eval_localGodelOrderingHullComparisonFormula (e : Fin 4 → V) :
    V ⊧/e localGodelOrderingHullComparisonFormula ↔
      ⟨e 0, e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  simp only [localGodelOrderingHullComparisonFormula, Semiformula.eval_ex, comparisonBody_eval]
  change (∃ seed n p q z : V, seed = ⟨e 3, e 2⟩ₖ ∧ z = 0 ∧
    (V ⊧/![p, z, seed, n] godelOrderingFiniteStateFormula) ∧ q = kpair.π₂ p ∧
      ⟨e 0, e 1⟩ₖ ∈ q) ↔ _
  rw [kpair_mem_godelOrderingHullOrder_iff]
  constructor
  · rintro ⟨seed, n, p, q, z, rfl, rfl, hFinite, rfl, hPair⟩
    obtain ⟨hn, rfl⟩ := (eval_godelOrderingFiniteStateFormula (e 2) (e 3) p n 0).mp hFinite
    exact ⟨n, hn, hPair⟩
  · rintro ⟨n, hn, hPair⟩
    exact ⟨⟨e 3, e 2⟩ₖ, n, godelOrderingState (e 2) (e 3) n,
      kpair.π₂ (godelOrderingState (e 2) (e 3) n), 0, rfl, rfl,
      (eval_godelOrderingFiniteStateFormula _ _ _ _ _).mpr ⟨hn, rfl⟩, rfl, hPair⟩

private theorem comparisonBody_local {M : V} (hTrans : IsTransitive M)
    (e : Fin 9 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localGodelOrderingHullComparisonBodyFormula ↔
      e 4 = ⟨e 8, e 7⟩ₖ ∧ e 0 = (0 : V) ∧
        evalInSet M ![e 2, e 0, e 4, e 3] Empty.elim godelOrderingFiniteStateFormula ∧
          e 1 = kpair.π₂ (e 2) ∧ ⟨e 5, e 6⟩ₖ ∈ e 1 := by
  have hb {φ : Semisentence ℒₛₑₜ 9} (hφ : IsMembershipBounded φ) :
      evalInSet M e Empty.elim φ ↔ V ⊧/e φ :=
    hφ.evalInSet_iff (fun A hA b hb ↦ hTrans.transitive A hA b hb)
      e Empty.elim he (fun i ↦ nomatch i)
  have hPair := hb (boundedKPairGraph_membershipBounded (#4 : Semiterm ℒₛₑₜ Empty 9) #8 #7)
  have hZero := hb (boundedNumeralGraph_membershipBounded 0 (#0 : Semiterm ℒₛₑₜ Empty 9))
  have hPi := hb (boundedPi2Graph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 9) #2)
  have hMem := hb (boundedPairMemGraph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 9) #5 #6)
  have hFinite : evalInSet M e Empty.elim
      (godelOrderingFiniteStateFormula.subst ![#2, #0, #4, #3]) ↔
      evalInSet M ![e 2, e 0, e 4, e 3] Empty.elim godelOrderingFiniteStateFormula := by
    rw [evalInSet_closed_subst M _ _ e he]
    apply iff_of_eq
    apply congrArg (fun w ↦ evalInSet M w Empty.elim godelOrderingFiniteStateFormula)
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j)))) i
  simp only [localGodelOrderingHullComparisonBodyFormula, evalInSet_and_iff, hPair, hZero,
    hFinite, hPi, hMem,
    eval_boundedKPairGraph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedPi2Graph_iff, eval_boundedPairMemGraph_iff, Semiterm.val_bvar]
  simp only [cast_zero_def, zero_def]

/-- Local soundness uses transitivity and named inputs only. No closure,
omega-set witness, local ZF instance or whole-hull witness is required. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula_sound {M : V}
    (hTrans : IsTransitive M) (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim localGodelOrderingHullComparisonFormula) :
    ⟨e 0, e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  simp only [localGodelOrderingHullComparisonFormula, evalInSet_exs_iff] at h
  obtain ⟨seed, hSeed, n, hn, p, hp, q, hq, z, hz, hBody⟩ := h
  have hEnv : ∀ i, (z :> q :> p :> n :> seed :> e) i ∈ M :=
    Fin.cases hz (Fin.cases hq (Fin.cases hp (Fin.cases hn (Fin.cases hSeed he))))
  obtain ⟨hSeedEq, hZero, hFinite, hPi, hPair⟩ := (comparisonBody_local hTrans _ hEnv).mp hBody
  change seed = ⟨e 3, e 2⟩ₖ at hSeedEq
  change z = 0 at hZero
  change q = kpair.π₂ p at hPi
  change ⟨e 0, e 1⟩ₖ ∈ q at hPair
  have hFiniteGlobal := evalInSet_finiteIterationCertificateGraph_upward
    (fun A hA b hb ↦ hTrans.transitive A hA b hb)
    boundedGodelOrderingFiniteStep_membershipBounded ![p, z, seed, n]
    (Fin.cases hp (Fin.cases hz (Fin.cases hSeed (Fin.cases hn (fun i ↦ Fin.elim0 i))))) hFinite
  change V ⊧/![p, z, seed, n] godelOrderingFiniteStateFormula at hFiniteGlobal
  rw [hSeedEq, hZero] at hFiniteGlobal
  obtain ⟨hnω, hpEq⟩ := (eval_godelOrderingFiniteStateFormula (e 2) (e 3) p n 0).mp hFiniteGlobal
  apply kpair_mem_godelOrderingHullOrder_iff.mpr
  exact ⟨n, hnω, by simpa only [hPi, hpEq] using hPair⟩

/-- Every locally needed finite trace and primitive witness is available
under the displayed setwise closure premise. The whole union order need
not itself be a member of M. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hNext : ∀ X ∈ M, godelClosureStep X ∈ M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim localGodelOrderingHullComparisonFormula ↔
      ⟨e 0, e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) := by
  constructor
  · exact evalInSet_localGodelOrderingHullComparisonFormula_sound hTrans e he
  · intro hPair
    obtain ⟨n, hn, hPair⟩ := kpair_mem_godelOrderingHullOrder_iff.mp hPair
    have hSeed := hM.kpair (he 3) (he 2)
    have hnM := hM.naturals_subset hEmpty n hn
    have hp := godelOrderingState_mem_of_stepClosed hM hEmpty (he 2) (he 3) hNext n hn
    have hq := hM.localPi2 hp
    have hz : (0 : V) ∈ M := by simpa only [zero_def] using hEmpty
    have hFinite := (evalInSet_godelOrderingFiniteStateFormula hTrans hM hEmpty
      (he 2) (he 3) hp hnM hNext).mpr ⟨hn, rfl⟩
    simp only [localGodelOrderingHullComparisonFormula, evalInSet_exs_iff]
    refine ⟨⟨e 3, e 2⟩ₖ, hSeed, n, hnM, godelOrderingState (e 2) (e 3) n, hp,
      kpair.π₂ (godelOrderingState (e 2) (e 3) n), hq, 0, hz, ?_⟩
    have hEnv : ∀ i, (0 :> kpair.π₂ (godelOrderingState (e 2) (e 3) n) :>
        godelOrderingState (e 2) (e 3) n :> n :> ⟨e 3, e 2⟩ₖ :> e) i ∈ M :=
      Fin.cases hz (Fin.cases hq (Fin.cases hp (Fin.cases hnM (Fin.cases hSeed he))))
    exact (comparisonBody_local hTrans _ hEnv).mpr ⟨rfl, rfl, hFinite, rfl, hPair⟩

private theorem comparison_limit_empty {δ : V} (hδ : IsLimitOrdinal δ) :
    (∅ : V) ∈ constructibleHierarchy δ :=
  mem_constructibleHierarchy_limit_of_hf hδ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

theorem godelOrderingState_mem_constructibleHierarchy_limit {δ R S n : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) (hn : n ∈ (ω : V)) :
    godelOrderingState R S n ∈ constructibleHierarchy δ :=
  godelOrderingState_mem_of_stepClosed (constructibleHierarchy_limit_godelClosed hδ)
    (comparison_limit_empty hδ) hR hS
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) n hn

theorem evalInSet_godelOrderingFiniteStateFormula_constructibleHierarchy_limit {δ R S y n : V}
    (hδ : IsLimitOrdinal δ) (hR : R ∈ constructibleHierarchy δ)
    (hS : S ∈ constructibleHierarchy δ) (hy : y ∈ constructibleHierarchy δ)
    (hn : n ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) ![y, 0, ⟨S, R⟩ₖ,
      n] Empty.elim godelOrderingFiniteStateFormula ↔
      n ∈ (ω : V) ∧ y = godelOrderingState R S n :=
  evalInSet_godelOrderingFiniteStateFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (comparison_limit_empty hδ) hR hS hy hn
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX)

/-- Pairwise local correctness holds in every native nonzero limit L
stage, including L_omega, without assuming that stage models ZF. -/
theorem evalInSet_localGodelOrderingHullComparisonFormula_constructibleHierarchy_limit {δ : V}
    (hδ : IsLimitOrdinal δ) (e : Fin 4 → V)
    (he : ∀ i, e i ∈ constructibleHierarchy δ) :
    evalInSet (constructibleHierarchy δ) e Empty.elim localGodelOrderingHullComparisonFormula ↔
      ⟨e 0, e 1⟩ₖ ∈ godelOrderingHullOrder (e 2) (e 3) :=
  evalInSet_localGodelOrderingHullComparisonFormula (constructibleHierarchy_isTransitive hδ.1)
    (constructibleHierarchy_limit_godelClosed hδ) (comparison_limit_empty hδ)
    (fun _ hX ↦ godelClosureStep_mem_constructibleHierarchy_limit hδ hX) e he

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleFiniteFragmentConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- A single sentence for a specified finite external list of sentences.
Every native subtheory of the listed codes must be natively consistent. -/
def setFiniteFragmentConsistency (S : List (Sentence ℒₛₑₜ)) : Sentence ℒₛₑₜ := f“∀ T,
  (∀ p ∈ T, !(IsInternalSetSentenceCodeFromList.dfn S) p) → !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_setFiniteFragmentConsistency_iff (S : List (Sentence ℒₛₑₜ)) :
    V↓[ℒₛₑₜ] ⊧ setFiniteFragmentConsistency S ↔
      ∀ T : V, (∀ p ∈ T, IsInternalSetSentenceCodeFromList S p) → InternalSetTaitConsistent T := by
  simp [setFiniteFragmentConsistency, models_iff]

/-- One nonempty constructible stage simultaneously models a given finite
list of ZFC theorems. No choice axiom is needed in the ambient model. -/
theorem exists_constructibleHierarchy_models_finite_zfc_theorems
    (S : List (Sentence ℒₛₑₜ)) (hS : ∀ σ ∈ S, 𝗭𝗙𝗖 ⊢ σ) :
    ∃ δ : V, IsLimitOrdinal δ ∧ IsNonempty (constructibleHierarchy δ) ∧
      ∀ σ ∈ S, internalSetSatisfies (constructibleHierarchy δ)
        (SetSyntaxQuotation.quoteSetSentence σ) := by
  let req : Sentence ℒₛₑₜ → FormulaReflectionRequest := fun σ ↦ ⟨0, σ⟩
  obtain ⟨δ, hδ, h0, _, hR⟩ :=
    exists_constructibleHierarchy_reflecting_formula_family_limit (S.map req) (∅ : V)
      IsOrdinal.zero (fun _ hx ↦ (not_mem_empty hx).elim)
  refine ⟨δ, hδ, ⟨0, ordinal_subset_constructibleHierarchy hδ.1 _ h0⟩, ?_⟩
  intro σ hσ
  apply (internalSetSatisfies_quoteSetSentence_iff _ _).mpr
  apply (hR (req σ) (List.mem_map.mpr ⟨σ, hσ, rfl⟩) ![] (fun i ↦ Fin.elim0 i)).mpr
  exact (constructible_modelsSentence_iff σ).mp (models_of_provable constructible_modelsZFC (hS σ
    hσ))

/-- Each externally given finite list has its own ZF proof of native
consistency. Soundness excludes arbitrary internally finite Tait refutations;
this theorem does not quantify internally over lists of ZFC theorems. -/
theorem zf_proves_finiteFragmentConsistency_of_zfc_theorems
    (S : List (Sentence ℒₛₑₜ)) (hS : ∀ σ ∈ S, 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ setFiniteFragmentConsistency S := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  apply (models_setFiniteFragmentConsistency_iff S).mpr
  obtain ⟨δ, _, hne, hModel⟩ := exists_constructibleHierarchy_models_finite_zfc_theorems (V :=
    M) S hS
  intro T hT
  apply internalSetTaitConsistent_of_sentence_model hne
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := hT p hp
  exact hModel σ hσ

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleStageCardinalityZF -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Being a bijection is absolute for a specified graph in a transitive
submodel: no closure under the ambient power set is needed. -/
theorem bijective_subtype_iff {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    Bijective f X Y ↔ Bijective f.val X.val Y.val := by
  unfold Bijective
  rw [mem_function_subtype_iff hU, injective_subtype_iff hU]
  have hr : range f = Y ↔ range f.val = Y.val := by
    rw [← range_subtype_val hU f]
    exact ⟨congrArg Subtype.val, Subtype.ext⟩
  rw [hr]

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- In ambient ZF the equipollence of an infinite ordinal with its
constructible stage is witnessed by a *constructible* bijection. AC is
used only inside L; neither ambient AC nor correctness about which
ordinals are cardinals is required. -/
theorem exists_constructible_bijection_constructibleHierarchy_of_isOrdinal
    {α : V} (hα : IsOrdinal α) (hω : (ω : V) ⊆ α) :
    ∃ f : V, IsConstructible f ∧ Bijective f (constructibleHierarchy α) α := by
  let αL : Constructible V := ⟨α, isConstructible_of_isOrdinal hα⟩
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  have hTrans : ∀ a ∈ constructibleClass (V := V), ∀ b ∈ a, b ∈ constructibleClass (V := V) :=
    fun a ha b hb ↦ constructibleClass_isTransitive a ha b hb
  have ho := (isOrdinal_subtype_iff (U := constructibleClass (V := V)) hTrans αL).mpr hα
  have hw : (ω : Constructible V) ⊆ αL := by
    apply (subset_subtype_iff (U := constructibleClass (V := V)) hTrans
      (ω : Constructible V) αL).mpr
    have hEq : (ω : Constructible V).val = (ω : V) :=
      transitiveSubtype_omega_val (U := constructibleClass (V := V)) hTrans isConstructible_omega
    exact hEq.symm ▸ hω
  obtain ⟨f, hf⟩ :=
    (constructible_hasChoice.constructibleHierarchy_cardEQ_of_isOrdinal ho hw).exists_bijective
  have hv := (bijective_subtype_iff (U := constructibleClass (V := V))
    constructibleClass_isTransitive f (constructibleHierarchy αL) αL).mp hf
  change Bijective f.val (constructibleHierarchy αL).val α at hv
  rw [constructibleHierarchy_in_constructible αL hα] at hv
  exact ⟨f.val, f.property, hv⟩

theorem constructibleHierarchy_cardEQ_of_isOrdinal {α : V} (hα : IsOrdinal α)
    (hω : (ω : V) ⊆ α) : constructibleHierarchy α ≋ α := by
  obtain ⟨_, _, hf⟩ := exists_constructible_bijection_constructibleHierarchy_of_isOrdinal hα hω
  exact CardEQ.of_bijective hf

theorem constructibleHierarchy_cardEQ_of_isCardinal {κ : V} (hκ : IsCardinal κ)
    (hω : (ω : V) ⊆ κ) : constructibleHierarchy κ ≋ κ :=
  constructibleHierarchy_cardEQ_of_isOrdinal hκ.1 hω

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleWellOrderConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- Every native ZF model gives an induced constructible ZFC model,
hence external consistency of ZFC. No ambient object-level AC is assumed. -/
theorem consistent_zfc_of_zf_model (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Entailment.Consistent 𝗭𝗙𝗖 :=
  consistent_zfc_of_constructible_modelsZFC V constructible_modelsZFC

/-- External relative consistency of ZFC with ZF, by completeness,
equality normalization, and the canonical constructible class model.
This is not an assertion about an internal arithmetized Con sentence. -/
theorem consistent_zfc_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent 𝗭𝗙𝗖 := by
  apply consistent_zfc_of_consistent_zf_of_constructibleModelsZFC hZF
  intro V _ _ _
  exact constructible_modelsZFC

/-- External equiconsistency; the reverse implication is simply passage
to the ZF subtheory. No stronger internal formalizability is claimed. -/
theorem consistent_zf_iff_zfc :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗖 :=
  ⟨consistent_zfc_of_consistent_zf, fun h ↦ h.of_le inferInstance⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyGodelWellOrderClosure -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- The paired seed and the full native-omega ordered closure history. -/
def godelOrderingStatesFormula : Semisentence ℒₛₑₜ 3 :=
  ∃¹ (boundedKPairGraph #0 #3 #2 ⋏
    (levyOmegaIterationFormula godelOrderingStateStepFormula).subst ![#1, #0])

theorem godelOrderingStatesFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingStatesFormula := by
  have hPair : IsLevyFormula.{0, v} 𝚺 1
      (boundedKPairGraph #0 #3 #2 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (hPair.and
    (godelOrderingStateStepFormula_sigmaOne.omegaIteration.rew (Rew.subst ![#1, #0]))).exs

/-- Extract the coherent union relation from the native history. -/
def godelOrderingHullOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃¹ (∃¹ (godelOrderingStatesFormula.subst ![#1, #3, #4] ⋏
    (boundedRangeGraph #0 #1 ⋏ wellOrderFamilyRelationFormula.subst ![#2, #0])))

theorem godelOrderingHullOrderFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingHullOrderFormula := by
  have hRange : IsLevyFormula.{0, v} 𝚺 1
      (boundedRangeGraph #0 #1 : Semisentence ℒₛₑₜ 5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  exact ((godelOrderingStatesFormula_sigmaOne.rew (Rew.subst ![#1, #3, #4])).and
    (hRange.and (wellOrderFamilyRelationFormula_sigmaOne.rew (Rew.subst ![#2, #0])))).exs.exs

/-- The typed Def order, including its existing empty default off
transitive carriers. No validity test on the old order is introduced. -/
def godelDefinablePowerSetOrderFormula : Semisentence ℒₛₑₜ 3 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (boundedDefSeedGraph #3 #6 ⋏
    (godelOrderingSeedOrderFormula.subst ![#2, #5, #6] ⋏
      (godelOrderingHullOrderFormula.subst ![#1, #2, #3] ⋏
        (totalDefinablePowerSetFormula #0 #6 ⋏ boundedRelationRestrictionGraph #4 #1 #0)))))))

theorem godelDefinablePowerSetOrderFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelDefinablePowerSetOrderFormula := by
  have hSeed : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefSeedGraph #3 #6 : Semisentence ℒₛₑₜ 7) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSeedGraph_membershipBounded _ _)).of_zero
  have hRestrict : IsLevyFormula.{0, v} 𝚺 1
      (boundedRelationRestrictionGraph #4 #1 #0 : Semisentence ℒₛₑₜ 7) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRelationRestrictionGraph_membershipBounded _ _ _)).of_zero
  exact (hSeed.and
    ((godelOrderingSeedOrderFormula_sigmaOne.rew (Rew.subst ![#2, #5, #6])).and
      ((godelOrderingHullOrderFormula_sigmaOne.rew (Rew.subst ![#1, #2, #3])).and
        ((totalDefinablePowerSetFormula_sigmaOne #0 #6).and hRestrict)))).exs.exs.exs.exs

/-- Fixed graph of the actual paired successor state of the L ordering. -/
def constructibleOrderingSuccessorFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (∃¹ (∃¹ (boundedPi1Graph #3 #5 ⋏
    (boundedPi2Graph #2 #5 ⋏ (totalDefinablePowerSetFormula #1 #3 ⋏
      (godelDefinablePowerSetOrderFormula.subst ![#0, #2, #3] ⋏ boundedKPairGraph #4 #1 #0)))))))

theorem constructibleOrderingSuccessorFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingSuccessorFormula := by
  have h₁ : IsLevyFormula.{0, v} 𝚺 1
      (boundedPi1Graph #3 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi1Graph_membershipBounded _ _)).of_zero
  have h₂ : IsLevyFormula.{0, v} 𝚺 1
      (boundedPi2Graph #2 #5 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  have hPair : IsLevyFormula.{0, v} 𝚺 1
      (boundedKPairGraph #4 #1 #0 : Semisentence ℒₛₑₜ 6) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact (h₁.and (h₂.and ((totalDefinablePowerSetFormula_sigmaOne #1 #3).and
    ((godelDefinablePowerSetOrderFormula_sigmaOne.rew (Rew.subst ![#0, #2,
      #3])).and hPair)))).exs.exs.exs.exs

variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_godelOrderingStatesFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelOrderingStatesFormula ↔
      e 0 = godelOrderingStates (e 1) (e 2) := by
  have hIter := eval_levyOmegaIterationFormula_eq godelOrderingStateStepFormula
    (godelOrderingStateStep : V → V) godelOrderingStateStep.definable ε
    (fun e ↦ eval_godelOrderingStateStepFormula e ε)
  simp only [godelOrderingStatesFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedKPairGraph_iff,
    Semiformula.eval_substs, hIter, Semiterm.val_bvar]
  simp [godelOrderingStates]

theorem eval_godelOrderingHullOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelOrderingHullOrderFormula ↔
      e 0 = godelOrderingHullOrder (e 1) (e 2) := by
  simp only [godelOrderingHullOrderFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
    eval_godelOrderingStatesFormula, eval_boundedRangeGraph_iff,
    eval_wellOrderFamilyRelationFormula, Semiterm.val_bvar]
  simp [godelOrderingHullOrder, godelOrderingHullFamily]

theorem eval_godelDefinablePowerSetOrderFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelDefinablePowerSetOrderFormula ↔
      e 0 = godelDefinablePowerSetOrder (e 1) (e 2) := by
  simp only [godelDefinablePowerSetOrderFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
    eval_boundedDefSeedGraph, eval_godelOrderingSeedOrderFormula,
    eval_godelOrderingHullOrderFormula, eval_totalDefinablePowerSetFormula,
    eval_boundedRelationRestrictionGraph, Semiterm.val_bvar]
  simp [godelDefinablePowerSetOrder]

theorem eval_constructibleOrderingSuccessorFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleOrderingSuccessorFormula ↔
      e 0 = constructibleOrderingSuccessor (e 1) := by
  simp only [constructibleOrderingSuccessorFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_totalDefinablePowerSetFormula, Semiformula.eval_substs,
    eval_godelDefinablePowerSetOrderFormula, eval_boundedKPairGraph_iff, Semiterm.val_bvar]
  simp [constructibleOrderingSuccessor]

theorem godelOrderingStatesFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingStatesFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 godelOrderingStatesFormula := by
  apply godelOrderingStatesFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε y z hy hz
    exact ((eval_godelOrderingStatesFormula (y :> e) ε).mp hy).trans
      ((eval_godelOrderingStatesFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ e ε
    exact ⟨godelOrderingStates (e 0) (e 1), (eval_godelOrderingStatesFormula _ ε).mpr rfl⟩

theorem godelOrderingHullOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingHullOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 godelOrderingHullOrderFormula := by
  apply godelOrderingHullOrderFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε y z hy hz
    exact ((eval_godelOrderingHullOrderFormula (y :> e) ε).mp hy).trans
      ((eval_godelOrderingHullOrderFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ e ε
    exact ⟨godelOrderingHullOrder (e 0) (e 1), (eval_godelOrderingHullOrderFormula _ ε).mpr rfl⟩

theorem godelDefinablePowerSetOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelDefinablePowerSetOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 godelDefinablePowerSetOrderFormula := by
  apply godelDefinablePowerSetOrderFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε y z hy hz
    exact ((eval_godelDefinablePowerSetOrderFormula (y :> e) ε).mp hy).trans
      ((eval_godelDefinablePowerSetOrderFormula (z :> e) ε).mp hz).symm
  · intro V _ _ _ e ε
    exact ⟨godelDefinablePowerSetOrder (e 0) (e 1),
      (eval_godelDefinablePowerSetOrderFormula _ ε).mpr rfl⟩

theorem constructibleOrderingSuccessorFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleOrderingSuccessorFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_constructibleOrderingSuccessorFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleOrderingSuccessorFormula (z :> e) ε).mp hz).symm

theorem constructibleOrderingSuccessorFormula_total :
    ZFFormulaTotal.{0, v} constructibleOrderingSuccessorFormula := by
  intro V _ _ _ e ε
  exact ⟨constructibleOrderingSuccessor (e 0),
    (eval_constructibleOrderingSuccessorFormula _ ε).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleFormulaInterpretation -/

namespace FFL.FirstOrder.SetTheory
section

/-- Restrict quantifiers to a unary formula. The new bound variable goes
in the guard's only slot; outer parameters stay in the translated body. -/
def relativizeToPredicate (g : Semisentence ℒₛₑₜ 1) :
    {n : ℕ} → Semisentence ℒₛₑₜ n → Semisentence ℒₛₑₜ n
  | _, ⊤ => ⊤
  | _, ⊥ => ⊥
  | _, .rel r v => .rel r v
  | _, .nrel r v => .nrel r v
  | _, φ ⋏ ψ => relativizeToPredicate g φ ⋏ relativizeToPredicate g ψ
  | _, φ ⋎ ψ => relativizeToPredicate g φ ⋎ relativizeToPredicate g ψ
  | _, ∀¹ φ => ∀¹[g.subst ![#0]] (relativizeToPredicate g φ)
  | _, ∃¹ φ => ∃¹[g.subst ![#0]] (relativizeToPredicate g φ)

variable {V : Type*} [SetStructure V]

private theorem eval_predicate_guard (g : Semisentence ℒₛₑₜ 1) {n : ℕ}
    (e : Fin n → V) (x : V) :
    V ⊧/(x :> e) (g.subst ![#0]) ↔ V ⊧/![x] g := by
  rw [Semiformula.eval_substs]
  have he : (fun i : Fin 1 ↦ Semiterm.val (x :> e) Empty.elim
      ((![(#0 : Semiterm ℒₛₑₜ Empty (n+1))]) i)) = ![x] := by
    funext i
    exact Fin.cases rfl (fun j ↦ j.elim0) i
  change (V ⊧/(fun i ↦ Semiterm.val (x :> e) Empty.elim
    ((![(#0 : Semiterm ℒₛₑₜ Empty (n+1))]) i)) g) ↔ _
  rw [he]

theorem eval_relativizeToPredicate (g : Semisentence ℒₛₑₜ 1) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    V ⊧/e (relativizeToPredicate g φ) ↔ evalInClass (fun x : V ↦ V ⊧/![x] g) e φ := by
  induction φ with
  | verum | falsum | rel | nrel => rfl
  | and φ ψ hφ hψ => exact and_congr (hφ e) (hψ e)
  | or φ ψ hφ hψ => exact or_congr (hφ e) (hψ e)
  | all φ ih =>
    simp only [relativizeToPredicate, Semiformula.eval_ball, evalInClass, eval_predicate_guard, ih]
  | exs φ ih =>
    simp only [relativizeToPredicate, Semiformula.eval_bexs, evalInClass, eval_predicate_guard, ih,
      LogicalConnective.Prop.and_eq]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem models_constructibleRelativization_iff (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ relativizeToPredicate isConstructibleFormula σ ↔ (Constructible V)↓[ℒₛₑₜ] ⊧ σ := by
  rw [constructible_modelsSentence_iff]
  have hg : (fun x : V ↦ V ⊧/![x] isConstructibleFormula) = IsConstructible := by
    funext x
    exact propext (eval_isConstructibleFormula ![x] Empty.elim)
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim, hg] using
    eval_relativizeToPredicate (V := V) isConstructibleFormula σ ![]

/-- Every external ZFC proof has an actual ZF proof of its translation
to L, including the choice axiom. This statement ranges over Lean syntax. -/
theorem zf_proves_constructibleRelativization {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (models_constructibleRelativization_iff σ).mpr (models_of_provable
    constructible_modelsZFC h)

theorem nativeZFProvable_constructibleRelativization {σ : Sentence ℒₛₑₜ} (h : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V)
      (relativizeToPredicate isConstructibleFormula σ)) :=
  internalSetZFProvable_of_provable (zf_proves_constructibleRelativization h)

end
end FFL.FirstOrder.SetTheory

/-! ### LevyConstructibleWellOrder -/

namespace FFL.FirstOrder.SetTheory
section
universe v

/-- The actual initial paired state is named intrinsically by a bounded
pair check, not by an extra parameter or a model-dependent constant. -/
def constructibleOrderingInitialFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (boundedNumeralGraph 0 #0 ⋏ boundedNumeralGraph 0 #1)

theorem constructibleOrderingInitialFormula_membershipBounded :
    IsMembershipBounded constructibleOrderingInitialFormula :=
  boundedPairComponents_membershipBounded _
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _))

/-- The same raw three-branch history operation as constructibleOrderingStep.
The negative successor test is set-bounded by the history domain. -/
def constructibleOrderingStepFormula : Semisentence ℒₛₑₜ 2 :=
  levyGeneralSuccLimitStepFormula constructibleOrderingInitialFormula
    constructibleOrderingSuccessorFormula constructibleOrderingLimitFormula

theorem constructibleOrderingStepFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingStepFormula :=
  ((IsLevyFormula.of_bounded 𝚺
    constructibleOrderingInitialFormula_membershipBounded).of_zero).generalSuccLimitStep
    constructibleOrderingSuccessorFormula_sigmaOne
      constructibleOrderingLimitFormula_sigmaOne

/-- Fixed graph of the existing native paired ordinal recursion.
The explicit ordinal guard excludes uninterpreted off-ordinal defaults. -/
def constructibleOrderingStateFormula : Semisentence ℒₛₑₜ 2 :=
  levyOrdinalRecursionFormula constructibleOrderingStepFormula

theorem constructibleOrderingStateFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingStateFormula :=
  constructibleOrderingStepFormula_sigmaOne.ordinalRecursionGraph

/-- Fixed output-first graph (order,ordinal) of the canonical stage order. -/
def constructibleWellOrderFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (constructibleOrderingStateFormula.subst ![#0, #2] ⋏ boundedPi2Graph #1 #0)

theorem constructibleWellOrderFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleWellOrderFormula := by
  have hPi : IsLevyFormula.{0, v} 𝚺 1
      (boundedPi2Graph #1 #0 : Semisentence ℒₛₑₜ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPi2Graph_membershipBounded _ _)).of_zero
  exact ((constructibleOrderingStateFormula_sigmaOne.rew (Rew.subst ![#0, #2])).and hPi).exs

/-- The coherent class comparison is Sigma-one. No Delta-one claim is
made for unbounded constructibility or this unbounded class relation. -/
def constructibleLessFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (constructibleWellOrderFormula.subst ![#0, #1] ⋏ boundedPairMemGraph #0 #2 #3))

theorem constructibleLessFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleLessFormula := by
  have hPair : IsLevyFormula.{0, v} 𝚺 1
      (boundedPairMemGraph #0 #2 #3 : Semisentence ℒₛₑₜ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedPairMemGraph_membershipBounded _ _ _)).of_zero
  exact ((constructibleWellOrderFormula_sigmaOne.rew (Rew.subst ![#0, #1])).and hPair).exs.exs

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_constructibleOrderingInitialFormula (e : Fin 1 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleOrderingInitialFormula ↔ e 0 = ⟨∅, ∅⟩ₖ := by
  simp only [constructibleOrderingInitialFormula, eval_boundedPairComponents,
    LogicalConnective.HomClass.map_and, eval_boundedNumeralGraph_iff, Semiterm.val_bvar]
  simp [zero_def]

theorem eval_constructibleOrderingStepFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleOrderingStepFormula ↔
      e 0 = constructibleOrderingStep (e 1) :=
  eval_levyGeneralSuccLimitStepFormula _ _ _ ⟨∅, ∅⟩ₖ
    constructibleOrderingSuccessor constructibleOrderingLimit ε
    (fun w ↦ eval_constructibleOrderingInitialFormula w ε)
    (fun w ↦ eval_constructibleOrderingSuccessorFormula w ε)
    (fun w ↦ eval_constructibleOrderingLimitFormula w ε) e

theorem eval_constructibleOrderingStateFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleOrderingStateFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleOrderingState (e 1) := by
  rw [constructibleOrderingStateFormula,
    eval_levyOrdinalRecursionFormula constructibleOrderingStepFormula
      constructibleOrderingStep ε (fun w ↦ eval_constructibleOrderingStepFormula w ε) e]
  rfl

theorem eval_constructibleWellOrderFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleWellOrderFormula ↔
      IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1) := by
  simp only [constructibleWellOrderFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
    eval_constructibleOrderingStateFormula, eval_boundedPi2Graph_iff, Semiterm.val_bvar]
  change (∃ p, (IsOrdinal (e 1) ∧ p = constructibleOrderingState (e 1)) ∧
    e 0 = kpair.π₂ p) ↔ _
  constructor
  · rintro ⟨p, ⟨hα, rfl⟩, hR⟩
    exact ⟨hα, hR⟩
  · rintro ⟨hα, hR⟩
    exact ⟨constructibleOrderingState (e 1), ⟨hα, rfl⟩, hR⟩

theorem eval_constructibleLessFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleLessFormula ↔ constructibleLess (e 0) (e 1) := by
  simp only [constructibleLessFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
    eval_constructibleWellOrderFormula, eval_boundedPairMemGraph_iff, Semiterm.val_bvar]
  change (∃ α R, (IsOrdinal α ∧ R = constructibleWellOrder α) ∧
    ⟨e 0, e 1⟩ₖ ∈ R) ↔ _
  constructor
  · rintro ⟨α, R, ⟨hα, rfl⟩, hPair⟩
    exact ⟨α, hα, hPair⟩
  · rintro ⟨α, hα, hPair⟩
    exact ⟨α, constructibleWellOrder α, ⟨hα, rfl⟩, hPair⟩

end Semantics

theorem constructibleOrderingStepFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleOrderingStepFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_constructibleOrderingStepFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleOrderingStepFormula (z :> e) ε).mp hz).symm

theorem constructibleOrderingStepFormula_total :
    ZFFormulaTotal.{0, v} constructibleOrderingStepFormula := by
  intro V _ _ _ e ε
  exact ⟨constructibleOrderingStep (e 0),
    (eval_constructibleOrderingStepFormula _ ε).mpr rfl⟩

theorem constructibleOrderingStepFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingStepFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleOrderingStepFormula :=
  constructibleOrderingStepFormula_sigmaOne.graph_isDelta
    constructibleOrderingStepFormula_singleValued constructibleOrderingStepFormula_total

theorem constructibleOrderingStateFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleOrderingStateFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleOrderingStateFormula :=
  constructibleOrderingStepFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleOrderingStepFormula_singleValued constructibleOrderingStepFormula_total

theorem constructibleWellOrderFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleWellOrderFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_constructibleWellOrderFormula (y :> e) ε).mp hy).2.trans
    ((eval_constructibleWellOrderFormula (z :> e) ε).mp hz).2.symm

/-- Its bounded ordinal domain, not a totalized off-ordinal choice, is
what allows the canonical stage-order graph to be uniformly Delta-one. -/
theorem constructibleWellOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleWellOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleWellOrderFormula := by
  have hOrd : IsLevyFormula.{0, v} 𝚷 1 IsOrdinal.dfn :=
    (IsLevyFormula.of_bounded 𝚷 isOrdinal_membershipBounded).of_zero
  have hDomain : IsLevyFormula.{0, v} 𝚷 1 (∃¹ constructibleWellOrderFormula) := by
    apply hOrd.of_equivalent
    intro V _ _ _ e ε
    have hε : ε = Empty.elim := by funext i; exact Empty.elim i
    rw [hε]
    have hOrdinal := Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) e
    rw [hOrdinal, Semiformula.eval_ex]
    simp only [eval_constructibleWellOrderFormula, Matrix.cons_val_zero]
    exact ⟨fun hα ↦ ⟨constructibleWellOrder (e 0), hα, rfl⟩,
      fun ⟨_, hα, _⟩ ↦ hα⟩
  exact constructibleWellOrderFormula_sigmaOne.partialGraph_isDelta_of_domain
    hDomain constructibleWellOrderFormula_singleValued

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGCH -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Under V=L, the successor stage contains every subset of an infinite cardinal.
Here the stage is indexed by the *successor cardinal*, not the successor ordinal. -/
theorem power_subset_constructibleHierarchy_hartogs_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ℘ κ ⊆ constructibleHierarchy (hartogs κ) :=
  fun x hx ↦ (hasChoice_of_constructibility hVL).constructibleSubset_mem_hartogsStage
    hκ hω (mem_power_iff.mp hx) (hVL x)

/-- Gödel's GCH theorem. Choice is obtained from V=L, not assumed. -/
theorem hasGCH_of_constructibility (hVL : ∀ x : V, IsConstructible x) : HasGCH V := by
  let hAC := hasChoice_of_constructibility hVL
  intro κ hκ hω
  have hHCard : IsCardinal (hartogs κ) := hartogs_isCardinal κ
  have hκH : κ ∈ hartogs κ := self_mem_hartogs_of_isOrdinal hκ.1
  have hωH := subset_trans hω (hHCard.1.transitive _ hκH)
  have hStage := hAC.constructibleHierarchy_cardEQ hHCard hωH
  have hPower := hAC.card_spec (℘ κ)
  refine ⟨(cardLE_of_subset
    (power_subset_constructibleHierarchy_hartogs_of_constructibility hVL hκ hω)).trans hStage.le,
    (cardLE_of_subset (hartogs_least κ (card (℘ κ)) hPower.1.1 ?_)).trans hPower.2.le⟩
  exact fun h ↦ (cardLT_power κ).2 (hPower.2.ge.trans h)

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Both the power set and Hartogs are computed in L. No ambient choice or
agreement between the cardinals of L and the ambient universe is needed. -/
theorem constructible_hasGCH : HasGCH (Constructible V) :=
  hasGCH_of_constructibility constructible_isInternallyConstructible

/-- In cardinal notation internal to L, |𝒫(κ)| = κ⁺. -/
theorem constructible_card_power_eq_hartogs {κ : Constructible V}
    (hκ : IsCardinal κ) (hω : (ω : Constructible V) ⊆ κ) : card (℘ κ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ) (constructible_hasGCH κ hκ hω)

theorem constructible_modelsZFCGCH : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  models_zfcgch_iff.mpr ⟨constructible_modelsZFC, constructible_hasGCH⟩

end ConstructibleModel

/-- The unrelativized first-order implication over ZF. -/
theorem zf_proves_constructibility_implies_gch :
    𝗭𝗙 ⊢ axiomOfConstructibility 🡒 Axiom.generalizedContinuumHypothesis := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.Imp.models_imply ..).mpr fun hVL ↦
    models_generalizedContinuumHypothesis_iff.mpr
      (hasGCH_of_constructibility (eval_axiomOfConstructibility.mp hVL))

/-- The first-order assertion of GCH with all its quantifiers relativized to L. -/
theorem zf_proves_constructible_gch :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula Axiom.generalizedContinuumHypothesis := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  let : (Constructible M)↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (Constructible M)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact (models_constructibleRelativization_iff _).mpr
    (models_generalizedContinuumHypothesis_iff.mpr constructible_hasGCH)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeConsistency -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem boundedTriple_absolute {U : Set V} (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {φ : Semisentence ℒₛₑₜ 3} (hφ : IsMembershipBounded φ) (a b c : U) :
    (U ⊧/![a, b, c] φ) ↔ V ⊧/![a.val, b.val, c.val] φ := by
  have he : (fun i ↦ (![a, b, c] i).val) = ![a.val, b.val, c.val] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun i ↦ i.elim0) k) j) i
  have hε : (fun i : Empty ↦ (Empty.elim i : U).val) = Empty.elim := funext (fun x ↦ x.elim)
  simpa only [he, hε] using hφ.eval_subtype_iff hU ![a, b, c] Empty.elim

/-- The proof predicate of a concrete native theory is absolute for transitive
ZF submodels containing ambient HF. The witnesses need not be externally finite. -/
theorem InternalSetConcreteTheory.provable_transitiveSubtype_iff
    (s : InternalSetConcreteTheory) {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hHF : ∀ x ∈ cumulativeHierarchy (ω : V), x ∈ U)
    (Γ : U) :
    InternalSetTaitProvable (s.axioms : U) Γ ↔ InternalSetTaitProvable (s.axioms : V) Γ.val := by
  have habs (d W : U) :
      (U ⊧/![Γ, d, W] s.provabilityWitness) ↔
        V ⊧/![Γ.val, d.val, W.val] s.provabilityWitness := by
    exact boundedTriple_absolute hU s.provabilityWitness_membershipBounded Γ d W
  constructor
  · intro h
    obtain ⟨d, _, W, _, hw⟩ := s.exists_hf_provabilityWitness h
    exact s.provabilityWitness_sound ((habs d W).mp hw)
  · intro h
    obtain ⟨d, hd, W, hW, hw⟩ := s.exists_hf_provabilityWitness h
    exact s.provabilityWitness_sound ((habs ⟨d, hHF d hd⟩ ⟨W, hHF W hW⟩).mpr hw)

theorem InternalSetConcreteTheory.consistent_transitiveSubtype_iff
    (s : InternalSetConcreteTheory) {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hHF : ∀ x ∈ cumulativeHierarchy (ω : V), x ∈ U) :
    InternalSetTaitConsistent (s.axioms : U) ↔ InternalSetTaitConsistent (s.axioms : V) := by
  unfold InternalSetTaitConsistent
  simpa only [transitiveSubtype_empty_val hU] using
    not_congr (s.provable_transitiveSubtype_iff hU hHF (∅ : U))

attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Passing to L preserves the truth of native consistency, not just the
external fact that the induced structure models the axioms. -/
theorem InternalSetConcreteTheory.consistent_constructible_iff (s : InternalSetConcreteTheory) :
    InternalSetTaitConsistent (s.axioms : Constructible V) ↔
      InternalSetTaitConsistent (s.axioms : V) := by
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact s.consistent_transitiveSubtype_iff (U := constructibleClass) constructibleClass_isTransitive
    (fun _ hx ↦ ⟨ω, IsOrdinal.ω, mem_constructibleHierarchy_limit_of_hf isLimitOrdinal_omega hx⟩)

theorem constructible_models_setZFConsistency_iff :
    (Constructible V)↓[ℒₛₑₜ] ⊧ setZFConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFConsistency := by
  rw [models_setZFConsistency_iff, models_setZFConsistency_iff]
  exact InternalSetConcreteTheory.zf.consistent_constructible_iff

theorem constructible_models_setZFCConsistency_iff :
    (Constructible V)↓[ℒₛₑₜ] ⊧ setZFCConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFCConsistency := by
  rw [models_setZFCConsistency_iff, models_setZFCConsistency_iff]
  exact InternalSetConcreteTheory.zfc.consistent_constructible_iff

/-- ZF proves that the literal consistency sentence is absolute to L.
This is not an assertion that either consistency sentence is true. -/
theorem zf_proves_constructibleRelativization_setZFConsistency :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula setZFConsistency 🡘 setZFConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.models_iff ..).mpr
    ((models_constructibleRelativization_iff _).trans constructible_models_setZFConsistency_iff)

theorem zf_proves_constructibleRelativization_setZFCConsistency :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula setZFCConsistency 🡘 setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.models_iff ..).mpr
    ((models_constructibleRelativization_iff _).trans constructible_models_setZFCConsistency_iff)

/-- It suffices to prove the internal relative consistency implication in
ZFC: the two native consistency sentences already have unchanged truth in L. -/
theorem zf_proves_choiceConsistencyImplication_of_zfc
    (h : 𝗭𝗙𝗖 ⊢ setZFConsistency 🡒 setZFCConsistency) :
    𝗭𝗙 ⊢ setZFConsistency 🡒 setZFCConsistency := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hL := models_of_provable (constructible_modelsZFC (V := M)) h
  simp only [Semantics.Imp.models_imply] at hL ⊢
  exact fun hc ↦ constructible_models_setZFCConsistency_iff.mp
    (hL (constructible_models_setZFConsistency_iff.mpr hc))

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleWellOrderAbsoluteness -/

namespace FFL.FirstOrder.SetTheory
section
universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual fixed canonical-order graph is absolute between transitive
ZF models. The smaller-model ZF hypothesis is essential to this use of
uniform ZF-equivalent Delta-one normal forms. -/
theorem constructibleWellOrder_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    (IsOrdinal (e 1) ∧ e 0 = constructibleWellOrder (e 1)) ↔
      (IsOrdinal (e 1).val ∧ (e 0).val = constructibleWellOrder (e 1).val) := by
  have hAbs := constructibleWellOrderFormula_deltaOne.1.delta_one_absolute hU
    constructibleWellOrderFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_constructibleWellOrderFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_constructibleWellOrderFormula _ _))

theorem constructibleWellOrder_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) (hα : IsOrdinal α.val) :
    (constructibleWellOrder α).val = constructibleWellOrder α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((constructibleWellOrder_graph_absolute hU ![constructibleWellOrder α, α]).mp
    ⟨hαSmall, rfl⟩).2

/-- Internal constructibility of the target supplies a common internal
stage, so its full predecessor relation is absolute. Ambient
constructibility alone is not used to manufacture an internal witness. -/
theorem constructibleLess_absolute_of_internal_constructible
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U)
    (hy : IsConstructible y) :
    constructibleLess x y ↔ constructibleLess x.val y.val := by
  obtain ⟨α, hα, hyα⟩ := hy
  have hαVal : IsOrdinal α.val := (isOrdinal_subtype_iff hU α).mp hα
  have hStage := constructibleHierarchy_values_agree hU α hαVal
  have hyVal : y.val ∈ constructibleHierarchy α.val := by
    rw [← hStage]
    exact hyα
  rw [constructibleLess_predecessor_iff hα hyα,
    constructibleLess_predecessor_iff hαVal hyVal]
  change (x.val ∈ (constructibleHierarchy α).val ∧
    (⟨x, y⟩ₖ : U).val ∈ (constructibleWellOrder α).val) ↔ _
  rw [hStage, transitiveSubtype_kpair_val hU,
    constructibleWellOrder_values_agree hU α hαVal]

/-- Upward comparison needs no separate internal-constructibility
premise: an internal comparison already supplies it for both endpoints. -/
theorem constructibleLess_upward
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U)
    (hxy : constructibleLess x y) : constructibleLess x.val y.val :=
  (constructibleLess_absolute_of_internal_constructible hU x y
    (constructibleLess_support hxy).2).mp hxy

end TransitiveZFModels

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Global L computes the same canonical order at all its ordinals.
This is a ZF-model absoluteness theorem, not a local limit-stage claim. -/
theorem constructibleWellOrder_in_constructible (α : Constructible V)
    (hα : IsOrdinal α.val) :
    (constructibleWellOrder α).val = constructibleWellOrder α.val := by
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact constructibleWellOrder_values_agree (U := constructibleClass (V := V))
    constructibleClass_isTransitive α hα

/-- The actual ambient canonical stage-order relation belongs to L,
by computing the same uniform construction within the ZF class model L. -/
theorem isConstructible_constructibleWellOrder {α : V} (hα : IsOrdinal α) :
    IsConstructible (constructibleWellOrder α) := by
  let αL : Constructible V := ⟨α, isConstructible_of_isOrdinal hα⟩
  have h := constructibleWellOrder_in_constructible αL hα
  rw [← h]
  exact (constructibleWellOrder αL).property

theorem hasConstructibleStageWellOrders : HasConstructibleStageWellOrders V := by
  intro α hα
  exact ⟨constructibleWellOrder α, isConstructible_constructibleWellOrder hα,
    constructibleWellOrder_isWellOrderOn hα⟩

/-- Actual comparisons in global L agree with ambient comparisons.
Its prior V=L theorem supplies internal, not merely ambient, endpoint
constructibility. No analogous claim is made for arbitrary transitive sets. -/
theorem constructibleLess_in_constructible (x y : Constructible V) :
    constructibleLess x y ↔ constructibleLess x.val y.val := by
  let : Nonempty (constructibleClass (V := V)) := constructibleNonempty
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (constructibleClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact constructibleLess_absolute_of_internal_constructible
    (U := constructibleClass (V := V)) constructibleClass_isTransitive x y
    (constructible_isInternallyConstructible y)

end ConstructibleModel
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleGCHConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- External relative consistency: from a model obtained by completeness for
ZF, its constructible class supplies a model of ZFC and GCH simultaneously. -/
theorem consistent_zfcgch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ hV
  let : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖𝗚𝗖𝗛 := constructible_modelsZFCGCH
  exact consistent_of_model 𝗭𝗙𝗖𝗚𝗖𝗛 (Constructible V)

theorem consistent_zf_iff_zfcgch :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  ⟨consistent_zfcgch_of_consistent_zf, fun h ↦
    (h.of_le (inferInstance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛)).of_le inferInstance⟩

theorem zfgch_subset_zfcgch : 𝗭𝗙𝗚𝗖𝗛 ⊆ 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  Set.union_subset_union_left _ Set.subset_union_left

/-- GCH can be adjoined to ZF without adjoining Choice as an axiom. -/
theorem consistent_zf_iff_zfgch :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent 𝗭𝗙𝗚𝗖𝗛 :=
  ⟨fun h ↦ (consistent_zfcgch_of_consistent_zf h).of_le
    (Entailment.WeakerThan.ofSubset zfgch_subset_zfcgch), fun h ↦ h.of_le inferInstance⟩

/-- Relative consistency in the usual ZFC formulation. -/
theorem consistent_zfc_iff_zfcgch :
    Entailment.Consistent 𝗭𝗙𝗖 ↔ Entailment.Consistent 𝗭𝗙𝗖𝗚𝗖𝗛 :=
  consistent_zf_iff_zfc.symm.trans consistent_zf_iff_zfcgch

end
end FFL.FirstOrder.SetTheory
