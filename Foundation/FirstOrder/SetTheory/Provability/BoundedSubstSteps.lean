module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubst
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps

/-!
# Bounded Substitution Step Proofs

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetSubstStateStepBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Flat composition in the order y,Y,s,m,tail,b,f,n,g,v,maps,
Db, Tb, hb, zb, ab, Nb, Ub, Df, Tf, Uf. Every call is a literal bounded matrix. -/
def boundedInternalSetSubstStateStepCore : Semisentence ℒₛₑₜ 21 :=
  boundedPi1Graph #3 #2 ⋏
    boundedPi2Graph #4 #2 ⋏
    boundedPi1Graph #5 #4 ⋏
    boundedPi2Graph #6 #4 ⋏
    boundedInsertGraph #7 #3 #3 ⋏
    boundedInternalSetBoundLiftWitness.subst ![#8, #1, #3, #5, #11, #12, #7, #13, #14, #15, #16,
      #17] ⋏
    boundedInternalSetShiftMapWitness.subst ![#9, #1, #3, #6, #18, #19, #7, #20] ⋏
    boundedKPairGraph #10 #8 #9 ⋏
    boundedKPairGraph #0 #7 #10

theorem boundedInternalSetSubstStateStepCore_membershipBounded :
  IsMembershipBounded boundedInternalSetSubstStateStepCore :=
  (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
    (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedInsertGraph_membershipBounded _ _ _) (.and
        (boundedInternalSetBoundLiftWitness_membershipBounded.subst _) (.and
          (boundedInternalSetShiftMapWitness_membershipBounded.subst _) (.and
            (boundedKPairGraph_membershipBounded _ _ _)
              (boundedKPairGraph_membershipBounded _ _ _)))))))))

/-- A bounded composition certificate for the unchanged total state step.
Arguments are y, Y, s, C. The common container C bounds all eighteen local
auxiliaries; C is not required to be HF, transitive, or a tuple. -/
def boundedInternalSetSubstStateStepWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16
        (membershipBex #17 (membershipBex #18 (membershipBex #19 (membershipBex #20
          (boundedInternalSetSubstStateStepCore.subst ![#18, #19, #20, #17, #16, #15, #14, #13,
            #12, #11, #10, #9, #8, #7, #6, #5, #4, #3, #2, #1, #0]))))))))))))))))))

theorem boundedInternalSetSubstStateStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateStepWitness :=
  (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12
    (.bex #13 (.bex #14 (.bex #15 (.bex #16 (.bex #17 (.bex #18 (.bex #19 (.bex #20
      (boundedInternalSetSubstStateStepCore_membershipBounded.subst _)))))))))))))))))))

/-- Only the matrix is membership-bounded, not the leading existential. -/
def internalSetSubstStateStepCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ boundedInternalSetSubstStateStepWitness.subst ![#1, #2, #3, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_core (e : Fin 21 → V) :
    V ⊧/e boundedInternalSetSubstStateStepCore ↔
      e 3 = kpair.π₁ (e 2) ∧ e 4 = kpair.π₂ (e 2) ∧
        e 5 = kpair.π₁ (e 4) ∧ e 6 = kpair.π₂ (e 4) ∧ e 7 = succ (e 3) ∧
          (V ⊧/![e 8, e 1, e 3, e 5, e 11, e 12, e 7, e 13, e 14, e 15, e 16, e 17]
            boundedInternalSetBoundLiftWitness) ∧
          (V ⊧/![e 9, e 1, e 3, e 6, e 18, e 19, e 7, e 20]
            boundedInternalSetShiftMapWitness) ∧
          e 10 = ⟨e 8, e 9⟩ₖ ∧ e 0 = ⟨e 7, e 10⟩ₖ := by
  simp [boundedInternalSetSubstStateStepCore, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_boundedInsertGraph_iff, eval_boundedKPairGraph_iff, SetTheory.succ]

private theorem eval_core_values (y Y s m tail b f n g v maps Db Tb hb zb ab Nb Ub Df Tf Uf : V) :
    V ⊧/![y, Y, s, m, tail, b, f, n, g, v, maps, Db, Tb, hb, zb, ab, Nb, Ub, Df, Tf,
      Uf] boundedInternalSetSubstStateStepCore ↔
      m = kpair.π₁ s ∧ tail = kpair.π₂ s ∧ b = kpair.π₁ tail ∧ f = kpair.π₂ tail ∧
        n = succ m ∧
        (V ⊧/![g, Y, m, b, Db, Tb, n, hb, zb, ab, Nb, Ub] boundedInternalSetBoundLiftWitness) ∧
        (V ⊧/![v, Y, m, f, Df, Tf, n, Uf] boundedInternalSetShiftMapWitness) ∧
        maps = ⟨g, v⟩ₖ ∧ y = ⟨n, maps⟩ₖ := by
  simpa using eval_core ![y, Y, s, m, tail, b, f, n, g, v, maps, Db, Tb, hb, zb, ab, Nb, Ub, Df,
    Tf, Uf]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_witness (y Y s C : V) :
    V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness ↔
      ∃ m ∈ C, ∃ tail ∈ C, ∃ b ∈ C, ∃ f ∈ C, ∃ n ∈ C, ∃ g ∈ C, ∃ v ∈ C, ∃ maps ∈ C, ∃ Db ∈ C,
        ∃ Tb ∈ C, ∃ hb ∈ C, ∃ zb ∈ C, ∃ ab ∈ C, ∃ Nb ∈ C, ∃ Ub ∈ C, ∃ Df ∈ C, ∃ Tf ∈ C, ∃ Uf ∈ C,
        V ⊧/![y, Y, s, m, tail, b, f, n, g, v, maps, Db, Tb, hb, zb, ab, Nb, Ub, Df, Tf,
          Uf] boundedInternalSetSubstStateStepCore := by
  simp [boundedInternalSetSubstStateStepWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem witness_of_core {y Y s C : V} (a : Fin 18 → V)
    (hC : ∀ i, a i ∈ C)
    (hCore : V ⊧/![y, Y, s, a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12,
      a 13, a 14, a 15, a 16, a 17] boundedInternalSetSubstStateStepCore) :
    V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness :=
  (eval_witness y Y s C).mpr
    ⟨a 0, hC 0, a 1, hC 1, a 2, hC 2, a 3, hC 3, a 4, hC 4, a 5, hC 5, a 6, hC 6, a 7, hC 7, a 8,
      hC 8, a 9, hC 9, a 10, hC 10, a 11, hC 11, a 12, hC 12, a 13, hC 13, a 14, hC 14, a 15,
        hC 15, a 16, hC 16, a 17, hC 17, hCore⟩

theorem boundedInternalSetSubstStateStepWitness_sound {y Y s C : V}
    (h : V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness) :
    y = internalSetSubstStateStep Y s := by
  obtain ⟨m, _hm, tail, _htail, b, _hb, f, _hf, n, _hn, g, _hg, v, _hv, maps, _hmaps, Db, _hDb,
    Tb, _hTb, hb, _hhb, zb, _hzb, ab, _hab, Nb, _hNb, Ub, _hUb, Df, _hDf, Tf, _hTf, Uf, _hUf,
      hCore⟩ := (eval_witness y Y s C).mp h
  obtain ⟨hm, ht, hb, hf, hn, hBL, hSM, hmaps, hy⟩ :=
    (eval_core_values y Y s m tail b f n g v maps Db Tb hb zb ab Nb Ub Df Tf Uf).mp hCore
  have hg := boundedInternalSetBoundLiftWitness_sound hBL
  have hv := boundedInternalSetShiftMapWitness_sound hSM
  simpa only [hm, ht, hb, hf, hn, hg, hv, hmaps, internalSetSubstStateStep] using hy

private theorem exists_container_of_core {y Y s : V} (a : Fin 18 → V)
    (hCore : V ⊧/![y, Y, s, a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12,
      a 13, a 14, a 15, a 16, a 17] boundedInternalSetSubstStateStepCore) :
    ∃ C, V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  let C := quoteInternalFiniteSet a Finset.univ
  exact ⟨C, witness_of_core a
    (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩) hCore⟩

private theorem exists_hf_container_of_core {y Y s : V} (a : Fin 18 → V)
    (hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V))
    (hCore : V ⊧/![y, Y, s, a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7, a 8, a 9, a 10, a 11, a 12,
      a 13, a 14, a 15, a 16, a 17] boundedInternalSetSubstStateStepCore) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  let C := quoteInternalFiniteSet a Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  exact ⟨C, hC, witness_of_core a
    (fun i ↦ mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩) hCore⟩

theorem exists_boundedInternalSetSubstStateStepWitness (Y s : V) :
    ∃ C, V ⊧/![internalSetSubstStateStep Y s, Y, s, C]
      boundedInternalSetSubstStateStepWitness := by
  let m := kpair.π₁ s
  let tail := kpair.π₂ s
  let b := kpair.π₁ tail
  let f := kpair.π₂ tail
  let g := internalSetBoundLift Y m b
  let v := internalSetShiftMap Y m f
  obtain ⟨Db, Tb, nb, hb, zb, ab, Nb, Ub, hBL⟩ := exists_boundedInternalSetBoundLiftWitness Y m b
  obtain ⟨Df, Tf, nf, Uf, hSM⟩ := exists_boundedInternalSetShiftMapWitness Y m f
  have hnB : nb = succ m := by
    simpa using ((eval_boundedInternalSetBoundLiftWitness_iff _).mp hBL).2.1
  have hnF : nf = succ m := by
    simpa using ((eval_boundedInternalSetShiftMapWitness_iff _).mp hSM).2.1
  subst nb nf
  let a : Fin 18 → V := ![m, tail, b, f, succ m, g, v, ⟨g, v⟩ₖ, Db, Tb, hb, zb, ab, Nb, Ub, Df,
    Tf, Uf]
  apply exists_container_of_core a
  apply (eval_core_values (internalSetSubstStateStep Y s) Y s m tail b f (succ m) g v
    ⟨g, v⟩ₖ Db Tb hb zb ab Nb Ub Df Tf Uf).mpr
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
  · exact hBL
  · exact hSM

theorem exists_hf_boundedInternalSetSubstStateStepWitness {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStateStep Y s, Y, s, C]
        boundedInternalSetSubstStateStepWitness := by
  let m := kpair.π₁ s
  let tail := kpair.π₂ s
  let b := kpair.π₁ tail
  let f := kpair.π₂ tail
  let g := internalSetBoundLift Y m b
  let v := internalSetShiftMap Y m f
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht
  have hf := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  obtain ⟨Db, hDb, Tb, hTb, nb, _hnb, hb', hhb, zb, hzb, ab, hab, Nb, hNb, Ub, hUb, hBL⟩ :=
    exists_hf_boundedInternalSetBoundLiftWitness hY hm hb
  obtain ⟨Df, hDf, Tf, hTf, nf, _hnf, Uf, hUf, hSM⟩ :=
    exists_hf_boundedInternalSetShiftMapWitness hY hm hf
  have hnB : nb = succ m := by
    simpa using ((eval_boundedInternalSetBoundLiftWitness_iff _).mp hBL).2.1
  have hnF : nf = succ m := by
    simpa using ((eval_boundedInternalSetShiftMapWitness_iff _).mp hSM).2.1
  subst nb nf
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm
  have hg := internalSetBoundLift_mem_cumulativeHierarchy_omega hY hm hb
  have hv := internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm hf
  have hp := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hg hv
  let a : Fin 18 → V := ![m, tail, b, f, succ m, g, v, ⟨g, v⟩ₖ, Db, Tb, hb', zb, ab, Nb, Ub, Df,
    Tf, Uf]
  apply exists_hf_container_of_core a
  · simpa [a, Fin.forall_fin_succ] using
      (show a 0 ∈ cumulativeHierarchy (ω : V) ∧ a 1 ∈ cumulativeHierarchy (ω : V) ∧ a 2
        ∈ cumulativeHierarchy (ω : V) ∧ a 3 ∈ cumulativeHierarchy (ω : V) ∧ a 4
          ∈ cumulativeHierarchy (ω : V) ∧ a 5 ∈ cumulativeHierarchy (ω : V) ∧ a 6
            ∈ cumulativeHierarchy (ω : V) ∧ a 7 ∈ cumulativeHierarchy (ω : V) ∧ a 8
              ∈ cumulativeHierarchy (ω : V) ∧ a 9 ∈ cumulativeHierarchy (ω : V) ∧ a 10
                ∈ cumulativeHierarchy (ω : V) ∧ a 11 ∈ cumulativeHierarchy (ω : V) ∧ a 12
                  ∈ cumulativeHierarchy (ω : V) ∧ a 13 ∈ cumulativeHierarchy (ω : V) ∧ a 14
                    ∈ cumulativeHierarchy (ω : V) ∧ a 15 ∈ cumulativeHierarchy (ω : V) ∧ a 16
                      ∈ cumulativeHierarchy (ω : V) ∧ a 17 ∈ cumulativeHierarchy (ω : V) ∧ True from
        ⟨hm, ht, hb, hf, hn, hg, hv, hp, hDb, hTb, hhb, hzb, hab, hNb, hUb, hDf, hTf, hUf,
          True.intro⟩)
  · apply (eval_core_values (internalSetSubstStateStep Y s) Y s m tail b f (succ m) g v
      ⟨g, v⟩ₖ Db Tb hb' zb ab Nb Ub Df Tf Uf).mpr
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · exact hBL
    · exact hSM

theorem internalSetSubstStateStep_eq_iff_bounded_certificate (Y s y : V) :
    y = internalSetSubstStateStep Y s ↔
      ∃ C, V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetSubstStateStepWitness Y s
  · rintro ⟨C, h⟩
    exact boundedInternalSetSubstStateStepWitness_sound h

theorem internalSetSubstStateStep_eq_iff_hf_bounded_certificate {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetSubstStateStep Y s ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetSubstStateStepWitness hY hs
  · rintro ⟨C, _hC, h⟩
    exact boundedInternalSetSubstStateStepWitness_sound h

theorem eval_internalSetSubstStateStep_dfn_iff_bounded_certificate {y Y s : V} :
    V ⊧/![y, Y, s] internalSetSubstStateStep.dfn ↔
      ∃ C, V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  simpa using internalSetSubstStateStep_eq_iff_bounded_certificate Y s y

theorem eval_internalSetSubstStateStep_dfn_iff_hf_bounded_certificate {y Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, Y, s] internalSetSubstStateStep.dfn ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, Y, s, C] boundedInternalSetSubstStateStepWitness := by
  simpa using internalSetSubstStateStep_eq_iff_hf_bounded_certificate hY hs y

@[simp] theorem eval_internalSetSubstStateStepCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSubstStateStepCertificateGraph ↔
      e 0 = internalSetSubstStateStep (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetSubstStateStepCertificateGraph ↔
      ∃ C, V ⊧/![e 0, e 1, e 2, C] boundedInternalSetSubstStateStepWitness := by
    simp [internalSetSubstStateStepCertificateGraph]
  rw [hEval]
  exact (internalSetSubstStateStep_eq_iff_bounded_certificate _ _ _).symm

instance internalSetSubstStateStepCertificateGraph.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstStateStep via internalSetSubstStateStepCertificateGraph :=
  ⟨eval_internalSetSubstStateStepCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstStateBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Packed finite-state certificate, in the order
y, s, k, Y, m, b, f, t, u, r, a, h, K, U. Raw projections of the packed seed are
repacked exactly as in the existing guarded state relation. -/
def boundedInternalSetSubstStateWitness : Semisentence ℒₛₑₜ 14 :=
  boundedPi1Graph #3 #1 ⋏
    (boundedPi2Graph #7 #1 ⋏
      (boundedPi1Graph #4 #7 ⋏
        (boundedPi2Graph #8 #7 ⋏
          (boundedPi1Graph #5 #8 ⋏
            (boundedPi2Graph #6 #8 ⋏
              (boundedKPairGraph #9 #5 #6 ⋏
                (boundedKPairGraph #10 #4 #9 ⋏
                  (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness).subst
                    ![#0, #3, #10, #2, #11, #12, #13])))))))

theorem boundedInternalSetSubstStateWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateWitness :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedPi1Graph_membershipBounded _ _)
            (.and (boundedPi2Graph_membershipBounded _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  ((boundedFiniteIterationWitness_membershipBounded
                    boundedInternalSetSubstStateStepWitness_membershipBounded).subst _))))))))

/-- Eleven unrestricted auxiliary sets followed by a literal bounded
matrix. The represented state relation retains its native-natural guard. -/
def internalSetSubstStateCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    boundedInternalSetSubstStateWitness.subst
      ![#11, #12, #13, #10, #9, #8, #7, #6, #5, #4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetSubstStateWitness_iff (e : Fin 14 → V) :
    V ⊧/e boundedInternalSetSubstStateWitness ↔
      e 3 = kpair.π₁ (e 1) ∧ e 7 = kpair.π₂ (e 1) ∧
        e 4 = kpair.π₁ (e 7) ∧ e 8 = kpair.π₂ (e 7) ∧
          e 5 = kpair.π₁ (e 8) ∧ e 6 = kpair.π₂ (e 8) ∧
            e 9 = ⟨e 5, e 6⟩ₖ ∧ e 10 = ⟨e 4, e 9⟩ₖ ∧
              V ⊧/![e 0, e 3, e 10, e 2, e 11, e 12, e 13]
                (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  simp [boundedInternalSetSubstStateWitness, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff, eval_boundedKPairGraph_iff]

private theorem state_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstState Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstState)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

theorem boundedInternalSetSubstStateWitness_sound {y s k Y m b f t u r a h K U : V}
    (hAccept : V ⊧/![y, s, k, Y, m, b, f, t, u, r, a, h, K,
      U] boundedInternalSetSubstStateWitness) :
    IsInternalSetSubstStateValue y s k := by
  have hSem : Y = kpair.π₁ s ∧ t = kpair.π₂ s ∧
      m = kpair.π₁ t ∧ u = kpair.π₂ t ∧ b = kpair.π₁ u ∧ f = kpair.π₂ u ∧
        r = ⟨b, f⟩ₖ ∧ a = ⟨m, r⟩ₖ ∧
          V ⊧/![y, Y, a, k, h, K, U]
            (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) :=
    (eval_boundedInternalSetSubstStateWitness_iff _).mp hAccept
  obtain ⟨hY, ht, hm, hu, hb, hf, hr, ha, hIter⟩ := hSem
  have hSound := boundedFiniteIterationWitness_sound boundedInternalSetSubstStateStepWitness
    internalSetSubstStateStep Y
    (fun _ _ _ _ hStep ↦ boundedInternalSetSubstStateStepWitness_sound hStep)
    (internalSetSubstState Y m b f) (state_definable Y m b f)
    (by simpa only [internalSetSubstState_zero, hr] using ha.symm)
    (fun i hi ↦ internalSetSubstState_succ Y m b f hi) hIter
  simpa only [IsInternalSetSubstStateValue, hY, ht, hm, hu, hb, hf] using hSound

private theorem exists_state_trace (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ h K U, V ⊧/![internalSetSubstState Y m b f k, Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ, k, h, K, U]
      (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  have hSteps : ∀ i ∈ (ω : V), ∃ c,
      V ⊧/![internalSetSubstState Y m b f (succ i), Y, internalSetSubstState Y m b f i, c]
        boundedInternalSetSubstStateStepWitness := by
    intro i hi
    simpa only [internalSetSubstState_succ Y m b f hi] using
      exists_boundedInternalSetSubstStateStepWitness Y (internalSetSubstState Y m b f i)
  simpa only [internalSetSubstState_zero] using
    exists_boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness Y
      (internalSetSubstState Y m b f) (state_definable Y m b f) hSteps hk

theorem exists_boundedInternalSetSubstStateWitness {s k : V} (hk : k ∈ (ω : V)) :
    ∃ Y m b f t u r a h K U,
      V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
        (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k,
        s, k, Y, m, b, f, t, u, r, a, h, K, U] boundedInternalSetSubstStateWitness := by
  let Y := kpair.π₁ s
  let t := kpair.π₂ s
  let m := kpair.π₁ t
  let u := kpair.π₂ t
  let b := kpair.π₁ u
  let f := kpair.π₂ u
  obtain ⟨h, K, U, hIter⟩ := exists_state_trace Y m b f hk
  exact ⟨Y, m, b, f, t, u, ⟨b, f⟩ₖ, ⟨m, ⟨b, f⟩ₖ⟩ₖ, h, K, U,
    (eval_boundedInternalSetSubstStateWitness_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hIter⟩⟩

private theorem exists_hf_state_trace {Y m b f : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) {k : V} (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetSubstState Y m b f k, Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ, k, h, K, U]
          (boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness) := by
  have hValues : ∀ i ∈ (ω : V), internalSetSubstState Y m b f i ∈ cumulativeHierarchy (ω : V) :=
    fun _ hi ↦ internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hi
  have hSteps : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstState Y m b f (succ i), Y, internalSetSubstState Y m b f i, c]
        boundedInternalSetSubstStateStepWitness := by
    intro i hi
    simpa only [internalSetSubstState_succ Y m b f hi] using
      exists_hf_boundedInternalSetSubstStateStepWitness hY (hValues i hi)
  simpa only [internalSetSubstState_zero] using
    exists_hf_boundedFiniteIterationWitness boundedInternalSetSubstStateStepWitness Y
      (internalSetSubstState Y m b f) (state_definable Y m b f) hValues hSteps hk

theorem exists_hf_boundedInternalSetSubstStateWitness {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ Y ∈ cumulativeHierarchy (ω : V), ∃ m ∈ cumulativeHierarchy (ω : V),
      ∃ b ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ t ∈ cumulativeHierarchy (ω : V), ∃ u ∈ cumulativeHierarchy (ω : V),
          ∃ r ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
            ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
              ∃ U ∈ cumulativeHierarchy (ω : V),
                V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
                  (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k,
                  s, k, Y, m, b, f, t, u, r, a, h, K, U] boundedInternalSetSubstStateWitness := by
  have hY := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht
  have hu := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hu
  have hf := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hu
  have hr := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have ha := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm hr
  obtain ⟨h, hh, K, hK, U, hU, hIter⟩ := exists_hf_state_trace hY hm hb hf hk
  exact ⟨_, hY, _, hm, _, hb, _, hf, _, ht, _, hu, _, hr, _, ha, h, hh, K, hK, U, hU,
    (eval_boundedInternalSetSubstStateWitness_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hIter⟩⟩

theorem isInternalSetSubstStateValue_iff_bounded_certificate (y s k : V) :
    IsInternalSetSubstStateValue y s k ↔
      ∃ Y m b f t u r a h K U, V ⊧/![y, s, k, Y, m, b, f, t, u, r, a, h, K, U]
        boundedInternalSetSubstStateWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_boundedInternalSetSubstStateWitness hk
  · rintro ⟨Y, m, b, f, t, u, r, a, h, K, U, hAccept⟩
    exact boundedInternalSetSubstStateWitness_sound hAccept

theorem isInternalSetSubstStateValue_iff_hf_bounded_certificate {s : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (y k : V) :
    IsInternalSetSubstStateValue y s k ↔
      ∃ Y ∈ cumulativeHierarchy (ω : V), ∃ m ∈ cumulativeHierarchy (ω : V),
        ∃ b ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ t ∈ cumulativeHierarchy (ω : V), ∃ u ∈ cumulativeHierarchy (ω : V),
            ∃ r ∈ cumulativeHierarchy (ω : V), ∃ a ∈ cumulativeHierarchy (ω : V),
              ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
                ∃ U ∈ cumulativeHierarchy (ω : V),
                  V ⊧/![y, s, k, Y, m, b, f, t, u, r, a, h, K,
                    U] boundedInternalSetSubstStateWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_hf_boundedInternalSetSubstStateWitness hs hk
  · rintro ⟨Y, _hY, m, _hm, b, _hb, f, _hf, t, _ht, u, _hu, r, _hr, a, _ha, h, _hh, K, _hK, U,
      _hU, hAccept⟩
    exact boundedInternalSetSubstStateWitness_sound hAccept

theorem eval_isInternalSetSubstStateValue_dfn_iff_bounded_certificate {y s k : V} :
    V ⊧/![y, s, k] IsInternalSetSubstStateValue.dfn ↔
      ∃ Y m b f t u r a h K U, V ⊧/![y, s, k, Y, m, b, f, t, u, r, a, h, K, U]
        boundedInternalSetSubstStateWitness := by
  simpa using isInternalSetSubstStateValue_iff_bounded_certificate y s k

@[simp] theorem eval_internalSetSubstStateCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSubstStateCertificateGraph ↔
      IsInternalSetSubstStateValue (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetSubstStateCertificateGraph ↔
      ∃ Y m b f t u r a h K U, V ⊧/![e 0, e 1, e 2, Y, m, b, f, t, u, r, a, h, K, U]
        boundedInternalSetSubstStateWitness := by
    simp [internalSetSubstStateCertificateGraph]
  rw [hEval]
  exact (isInternalSetSubstStateValue_iff_bounded_certificate _ _ _).symm

instance internalSetSubstStateCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstStateValue via internalSetSubstStateCertificateGraph :=
  ⟨eval_internalSetSubstStateCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstTermPackedBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Simultaneous guarded bound/free-map selector. Arguments are b,f,s,k,C.
The common container bounds the state, its tail, and all eleven state
auxiliaries. No transitivity, grammar or HF property of C is assumed. -/
def boundedInternalSetSubstMapsWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    (membershipBex #9 (membershipBex #10 (membershipBex #11 (membershipBex #12
      (membershipBex #13 (membershipBex #14 (membershipBex #15 (membershipBex #16
        (boundedInternalSetSubstStateWitness.subst ![#12, #15, #16, #10, #9, #8, #7, #6, #5, #4,
          #3, #2, #1, #0] ⋏
      (boundedPi2Graph #11 #12 ⋏ (boundedPi1Graph #13 #11 ⋏ boundedPi2Graph #14 #11)))))))))))))))

theorem boundedInternalSetSubstMapsWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstMapsWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13
    (.bex #14 (.bex #15 (.bex #16 (.and
      (boundedInternalSetSubstStateWitness_membershipBounded.subst _) (.and
        (boundedPi2Graph_membershipBounded _ _) (.and (boundedPi1Graph_membershipBounded _ _)
          (boundedPi2Graph_membershipBounded _ _))))))))))))))))

/-- Guarded simultaneous selector graph. Only its matrix is bounded. -/
def internalSetSubstMapsCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ boundedInternalSetSubstMapsWitness.subst ![#1, #2, #3, #4, #0]

/-- A common-container bounded certificate for the unchanged packed term
substitution, in the order y, s, k, t, C. The raw term need not be valid. -/
def boundedInternalSetSubstTermPackedWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetSubstMapsWitness.subst ![#3, #2, #5, #6, #8] ⋏
      boundedInternalSetTermSubstWitness.subst ![#4, #3, #2, #7, #1, #0]))))

theorem boundedInternalSetSubstTermPackedWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstTermPackedWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetSubstMapsWitness_membershipBounded.subst _)
      (boundedInternalSetTermSubstWitness_membershipBounded.subst _)))))

/-- One unrestricted container followed by a literal bounded matrix.
This graph retains the native-natural guard of the old relation. -/
def internalSetSubstTermPackedCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ boundedInternalSetSubstTermPackedWitness.subst ![#1, #2, #3, #4, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_mapsWitness (B F s k C : V) :
    V ⊧/![B, F, s, k, C] boundedInternalSetSubstMapsWitness ↔
      ∃ v ∈ C, ∃ q ∈ C, ∃ Y ∈ C, ∃ m ∈ C, ∃ b ∈ C, ∃ f ∈ C,
        ∃ t ∈ C, ∃ u ∈ C, ∃ r ∈ C, ∃ a ∈ C, ∃ h ∈ C, ∃ K ∈ C, ∃ U ∈ C,
          (V ⊧/![v, s, k, Y, m, b, f, t, u, r, a, h, K, U] boundedInternalSetSubstStateWitness) ∧
            q = kpair.π₂ v ∧ B = kpair.π₁ q ∧ F = kpair.π₂ q := by
  simp [boundedInternalSetSubstMapsWitness, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff]

theorem boundedInternalSetSubstMapsWitness_mono {B F s k C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![B, F, s, k, C] boundedInternalSetSubstMapsWitness) :
    V ⊧/![B, F, s, k, D] boundedInternalSetSubstMapsWitness := by
  obtain ⟨v, hv, q, hq, Y, hY, m, hm, b, hb, f, hf, t, ht, u, hu, r, hr, a, ha, h, hh, K, hK, U,
    hU, hBody⟩ :=
    (eval_mapsWitness B F s k C).mp hAccept
  exact (eval_mapsWitness B F s k D).mpr
    ⟨v, hCD _ hv, q, hCD _ hq, Y, hCD _ hY, m, hCD _ hm, b, hCD _ hb, f, hCD _ hf,
      t, hCD _ ht, u, hCD _ hu, r, hCD _ hr, a, hCD _ ha, h, hCD _ hh, K, hCD _ hK, U, hCD _ hU,
        hBody⟩

theorem eval_boundedInternalSetSubstTermPackedWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstTermPackedWitness ↔
      ∃ B ∈ e 4, ∃ F ∈ e 4, ∃ a ∈ e 4, ∃ c ∈ e 4,
        (V ⊧/![B, F, e 1, e 2, e 4] boundedInternalSetSubstMapsWitness) ∧
          V ⊧/![e 0, B, F, e 3, a, c] boundedInternalSetTermSubstWitness := by
  simp [boundedInternalSetSubstTermPackedWitness]

theorem boundedInternalSetSubstTermPackedWitness_mono {y s k t C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![y, s, k, t, C] boundedInternalSetSubstTermPackedWitness) :
    V ⊧/![y, s, k, t, D] boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨B, hB, F, hF, a, ha, c, hc, hMaps, hTerm⟩ :=
    (eval_boundedInternalSetSubstTermPackedWitness_iff _).mp hAccept
  exact (eval_boundedInternalSetSubstTermPackedWitness_iff _).mpr
    ⟨B, hCD _ hB, F, hCD _ hF, a, hCD _ ha, c, hCD _ hc,
      boundedInternalSetSubstMapsWitness_mono hCD hMaps, hTerm⟩

theorem boundedInternalSetSubstMapsWitness_sound {B F s k C : V}
    (hAccept : V ⊧/![B, F, s, k, C] boundedInternalSetSubstMapsWitness) :
    k ∈ (ω : V) ∧ B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k := by
  obtain ⟨v, _hv, q, _hq, Y, _hY, m, _hm, b, _hb, f, _hf, t, _ht, u, _hu, r, _hr, a, _ha, h, _hh,
    K, _hK, U, _hU,
    hState, hq, hB, hF⟩ := (eval_mapsWitness B F s k C).mp hAccept
  have hValue := boundedInternalSetSubstStateWitness_sound hState
  refine ⟨hValue.1, ?_, ?_⟩
  · simpa only [hq, hValue.2, internalSetSubstBoundPackedAt, internalSetSubstBoundAt] using hB
  · simpa only [hq, hValue.2, internalSetSubstFreePackedAt, internalSetSubstFreeAt] using hF

private theorem mapsWitness_of_state {B F s k v q Y m b f t u r a h K U C : V}
    (values : Fin 13 → V)
    (hValues : values = ![v, q, Y, m, b, f, t, u, r, a, h, K, U])
    (hMem : ∀ i, values i ∈ C)
    (hState : V ⊧/![v, s, k, Y, m, b, f, t, u, r, a, h, K, U] boundedInternalSetSubstStateWitness)
    (hq : q = kpair.π₂ v) (hB : B = kpair.π₁ q) (hF : F = kpair.π₂ q) :
    V ⊧/![B, F, s, k, C] boundedInternalSetSubstMapsWitness := by
  subst values
  exact (eval_mapsWitness B F s k C).mpr
    ⟨v, hMem 0, q, hMem 1, Y, hMem 2, m, hMem 3, b, hMem 4, f, hMem 5, t, hMem 6, u, hMem 7,
      r, hMem 8, a, hMem 9, h, hMem 10, K, hMem 11, U, hMem 12, hState, hq, hB, hF⟩

theorem exists_boundedInternalSetSubstMapsWitness {s k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstBoundPackedAt s k, internalSetSubstFreePackedAt s k, s, k, C]
      boundedInternalSetSubstMapsWitness := by
  obtain ⟨Y, m, b, f, t, u, r, a, h, K, U, hState⟩ :=
    exists_boundedInternalSetSubstStateWitness (s := s) hk
  let v := internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k
  let values : Fin 13 → V := ![v, kpair.π₂ v, Y, m, b, f, t, u, r, a, h, K, U]
  let C := quoteInternalFiniteSet values Finset.univ
  refine ⟨C, mapsWitness_of_state values rfl ?_ hState rfl rfl rfl⟩
  intro i
  exact mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem exists_hf_boundedInternalSetSubstMapsWitness {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstBoundPackedAt s k, internalSetSubstFreePackedAt s k, s, k, C]
        boundedInternalSetSubstMapsWitness := by
  obtain ⟨Y, hY, m, hm, b, hb, f, hf, t, ht, u, hu, r, hr, a, ha, h, hh, K, hK, U, hU, hState⟩ :=
    exists_hf_boundedInternalSetSubstStateWitness hs hk
  let v := internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k
  have htSeed := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have huSeed := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy htSeed
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    internalSetSubstState_mem_cumulativeHierarchy_omega
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs)
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy htSeed)
      (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy huSeed)
      (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy huSeed) hk
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  let values : Fin 13 → V := ![v, kpair.π₂ v, Y, m, b, f, t, u, r, a, h, K, U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [values, Fin.forall_fin_succ]
    exact ⟨hv, hq, hY, hm, hb, hf, ht, hu, hr, ha, hh, hK, hU, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  refine ⟨C, hC, mapsWitness_of_state values rfl ?_ hState rfl rfl rfl⟩
  intro i
  exact mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem internalSetSubstMaps_eq_iff_bounded_certificate (B F s k : V) :
    (k ∈ (ω : V) ∧ B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k) ↔
      ∃ C, V ⊧/![B, F, s, k, C] boundedInternalSetSubstMapsWitness := by
  constructor
  · rintro ⟨hk, rfl, rfl⟩
    exact exists_boundedInternalSetSubstMapsWitness hk
  · rintro ⟨C, hAccept⟩
    exact boundedInternalSetSubstMapsWitness_sound hAccept

@[simp] theorem eval_internalSetSubstMapsCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstMapsCertificateGraph ↔
      e 3 ∈ (ω : V) ∧ e 0 = internalSetSubstBoundPackedAt (e 2) (e 3) ∧
        e 1 = internalSetSubstFreePackedAt (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstMapsCertificateGraph ↔
      ∃ C, V ⊧/![e 0, e 1, e 2, e 3, C] boundedInternalSetSubstMapsWitness := by
    simp [internalSetSubstMapsCertificateGraph]
  rw [hEval]
  exact (internalSetSubstMaps_eq_iff_bounded_certificate _ _ _ _).symm

instance internalSetSubstMapsCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] (fun B F s k ↦ k ∈ (ω : V) ∧
      B = internalSetSubstBoundPackedAt s k ∧ F = internalSetSubstFreePackedAt s k)
      via internalSetSubstMapsCertificateGraph :=
  ⟨eval_internalSetSubstMapsCertificateGraph_iff⟩

theorem boundedInternalSetSubstTermPackedWitness_sound {y s k t C : V}
    (hAccept : V ⊧/![y, s, k, t, C] boundedInternalSetSubstTermPackedWitness) :
    IsInternalSetSubstTermPackedAtValue y s k t := by
  obtain ⟨B, _hB, F, _hF, a, _ha, c, _hc, hMaps, hTerm⟩ :=
    (eval_boundedInternalSetSubstTermPackedWitness_iff _).mp hAccept
  obtain ⟨hk, hB, hF⟩ := boundedInternalSetSubstMapsWitness_sound hMaps
  have hTermValue : a = kpair.π₁ t ∧ c = kpair.π₂ t ∧ y = internalSetTermSubst B F t :=
    (eval_boundedInternalSetTermSubstWitness_iff _).mp hTerm
  refine ⟨hk, ?_⟩
  rw [hTermValue.2.2, hB, hF]
  rfl

private theorem termWitness_of_maps {s k t C : V}
    (hMaps : V ⊧/![internalSetSubstBoundPackedAt s k, internalSetSubstFreePackedAt s k, s, k, C]
      boundedInternalSetSubstMapsWitness) :
    let D := insert (internalSetSubstBoundPackedAt s k)
      (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
    V ⊧/![internalSetSubstTermPackedAt s k t, s, k, t,
      D] boundedInternalSetSubstTermPackedWitness := by
  let D := insert (internalSetSubstBoundPackedAt s k)
    (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
  have hCD : C ⊆ D := fun x hx ↦ by simp [D, hx]
  apply (eval_boundedInternalSetSubstTermPackedWitness_iff _).mpr
  refine ⟨internalSetSubstBoundPackedAt s k, by simp,
    internalSetSubstFreePackedAt s k, by simp, kpair.π₁ t, by simp, kpair.π₂ t, by simp,
    boundedInternalSetSubstMapsWitness_mono hCD hMaps, ?_⟩
  exact (eval_boundedInternalSetTermSubstWitness_iff _).mpr ⟨rfl, rfl, rfl⟩

theorem exists_boundedInternalSetSubstTermPackedWitness (s t : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstTermPackedAt s k t, s, k, t, C]
      boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨C, hMaps⟩ := exists_boundedInternalSetSubstMapsWitness (s := s) hk
  exact ⟨_, termWitness_of_maps (t := t) hMaps⟩

theorem exists_hf_boundedInternalSetSubstTermPackedWitness {s t k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstTermPackedAt s k t, s, k, t,
        C] boundedInternalSetSubstTermPackedWitness := by
  obtain ⟨C, hC, hMaps⟩ := exists_hf_boundedInternalSetSubstMapsWitness hs hk
  have hD : insert (internalSetSubstBoundPackedAt s k)
      (insert (internalSetSubstFreePackedAt s k) (insert (kpair.π₁ t) (insert (kpair.π₂ t) C)))
      ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega hs hk)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega hs hk)
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht)
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
            (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht) hC)))
  exact ⟨_, hD, termWitness_of_maps hMaps⟩

theorem isInternalSetSubstTermPackedAtValue_iff_bounded_certificate (y s k t : V) :
    IsInternalSetSubstTermPackedAtValue y s k t ↔
      ∃ C, V ⊧/![y, s, k, t, C] boundedInternalSetSubstTermPackedWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_boundedInternalSetSubstTermPackedWitness s t hk
  · rintro ⟨C, hAccept⟩
    exact boundedInternalSetSubstTermPackedWitness_sound hAccept

theorem isInternalSetSubstTermPackedAtValue_iff_hf_bounded_certificate {s t : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (ht : t ∈ cumulativeHierarchy (ω : V)) (y k : V) :
    IsInternalSetSubstTermPackedAtValue y s k t ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y, s, k, t, C] boundedInternalSetSubstTermPackedWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_hf_boundedInternalSetSubstTermPackedWitness hs ht hk
  · rintro ⟨C, _hC, hAccept⟩
    exact boundedInternalSetSubstTermPackedWitness_sound hAccept

theorem eval_isInternalSetSubstTermPackedAtValue_dfn_iff_bounded_certificate {y s k t : V} :
    V ⊧/![y, s, k, t] IsInternalSetSubstTermPackedAtValue.dfn ↔
      ∃ C, V ⊧/![y, s, k, t, C] boundedInternalSetSubstTermPackedWitness := by
  simpa using isInternalSetSubstTermPackedAtValue_iff_bounded_certificate y s k t

@[simp] theorem eval_internalSetSubstTermPackedCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstTermPackedCertificateGraph ↔
      IsInternalSetSubstTermPackedAtValue (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetSubstTermPackedCertificateGraph ↔
      ∃ C, V ⊧/![e 0, e 1, e 2, e 3, C] boundedInternalSetSubstTermPackedWitness := by
    simp [internalSetSubstTermPackedCertificateGraph]
  rw [hEval]
  exact (isInternalSetSubstTermPackedAtValue_iff_bounded_certificate _ _ _ _).symm

instance internalSetSubstTermPackedCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetSubstTermPackedAtValue via
      internalSetSubstTermPackedCertificateGraph :=
  ⟨eval_internalSetSubstTermPackedCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstStepBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Membership in a two-level total lookup. Genuine pair rows themselves
bound both intermediate tables; no intermediate table is a free witness. -/
def boundedNestedValueMem : Semisentence ℒₛₑₜ 4 :=
  membershipBex #1 (membershipBex #0 (membershipBex #0
    (membershipBex #0 (membershipBex #0 (membershipBex #0
      (boundedKPairGraph #5 #8 #3 ⋏ (boundedKPairGraph #2 #9 #0 ⋏
        Semiformula.rel Language.Set.Rel.mem ![#6, #0])))))))

theorem boundedNestedValueMem_membershipBounded : IsMembershipBounded boundedNestedValueMem :=
  .bex #1 (.bex #0 (.bex #0 (.bex #0 (.bex #0 (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _) (.rel _ _))))))))

/-- Exact raw nested-value graph, in the order output,history,node,depth.
It does not require functionhood or finite intermediate history rows. -/
def boundedNestedValue : Semisentence ℒₛₑₜ 4 :=
  membershipBall #0 (boundedNestedValueMem.subst ![#0, #2, #3, #4]) ⋏
    membershipBall #1 (membershipBall #0 (membershipBall #0
      (membershipBall #0 (membershipBall #0 (membershipBall #0
        ((boundedKPairGraph #5 #8 #3 ⋏ boundedKPairGraph #2 #9 #0) 🡒
          membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #7])))))))

theorem boundedNestedValue_membershipBounded : IsMembershipBounded boundedNestedValue :=
  .and (.ball #0 (boundedNestedValueMem_membershipBounded.subst _))
    (.ball #1 (.ball #0 (.ball #0 (.ball #0 (.ball #0 (.ball #0
      (.imp (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedKPairGraph_membershipBounded _ _ _)) (.ball #0 (.rel _ _)))))))))

/-- Raw atom payload extraction and the two unchanged packed term
substitutions. Arguments: output, seed, payload, depth, common container. -/
def boundedInternalSetSubstAtomStep (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      (boundedPi2Graph #7 #10 ⋏ (boundedPi1Graph #6 #7 ⋏
        (boundedPi2Graph #5 #7 ⋏ (boundedPi1Graph #4 #5 ⋏
          (boundedPi2Graph #3 #5 ⋏ (boundedPi1Graph #2 #3 ⋏
            (boundedInternalSetSubstTermPackedWitness.subst ![#1, #9, #11, #4, #12] ⋏
              (boundedInternalSetSubstTermPackedWitness.subst ![#0, #9, #11, #2, #12] ⋏
                boundedInternalSetAtomGraph polarity #8 #6 #1 #0)))))))))))))))

theorem boundedInternalSetSubstAtomStep_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstAtomStep polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedPi1Graph_membershipBounded _ _)
        (.and (boundedPi2Graph_membershipBounded _ _)
          (.and (boundedPi1Graph_membershipBounded _ _)
            (.and (boundedPi2Graph_membershipBounded _ _)
              (.and (boundedPi1Graph_membershipBounded _ _)
                (.and (boundedInternalSetSubstTermPackedWitness_membershipBounded.subst _)
                  (.and (boundedInternalSetSubstTermPackedWitness_membershipBounded.subst _)
                    (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _))))))))))))))))

/-- Binary reads bind only the actual child nodes and final lookup
values, never the potentially infinite omega-indexed row tables. -/
def boundedInternalSetSubstBinaryStep (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedPi1Graph #3 #5 ⋏ (boundedPi2Graph #2 #5 ⋏
      (boundedNestedValue.subst ![#1, #6, #3, #7] ⋏
        (boundedNestedValue.subst ![#0, #6, #2, #7] ⋏
          boundedInternalSetBinaryGraph tag #4 #1 #0)))))))

theorem boundedInternalSetSubstBinaryStep_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstBinaryStep tag) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedPi1Graph_membershipBounded _ _)
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedNestedValue_membershipBounded.subst _)
          (.and (boundedNestedValue_membershipBounded.subst _)
            (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _))))))))

def boundedInternalSetSubstUnaryStep (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedInsertGraph #1 #5 #5 ⋏ (boundedNestedValue.subst ![#0, #4, #3, #1] ⋏
      boundedTaggedKPairGraph tag #2 #0)))

theorem boundedInternalSetSubstUnaryStep_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetSubstUnaryStep tag) :=
  .bex #4 (.bex #5 (.and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedNestedValue_membershipBounded.subst _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))))

def boundedInternalSetSubstNoTagGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  ∼(boundedNumeralGraph 0 t ⋎ boundedNumeralGraph 1 t ⋎ boundedNumeralGraph 2 t ⋎
    boundedNumeralGraph 3 t ⋎ boundedNumeralGraph 4 t ⋎ boundedNumeralGraph 5 t ⋎
    boundedNumeralGraph 6 t ⋎ boundedNumeralGraph 7 t)

theorem boundedInternalSetSubstNoTagGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetSubstNoTagGraph t) :=
  (IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _)
      (.or (boundedNumeralGraph_membershipBounded _ _)
        (.or (boundedNumeralGraph_membershipBounded _ _)
          (.or (boundedNumeralGraph_membershipBounded _ _)
            (.or (boundedNumeralGraph_membershipBounded _ _)
              (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _)))))))).neg

/-- Literal bounded verifier for the unchanged raw formula-substitution
step. Arguments: output, seed, formula, history, depth, common container.
Only the native-natural depth is guarded; no syntax or HF guard is added. -/
def boundedInternalSetSubstStepWitness : Semisentence ℒₛₑₜ 6 :=
  boundedNaturalGraph #4 ⋏ membershipBex #5 (membershipBex #6
    (boundedPi1Graph #1 #4 ⋏ (boundedPi2Graph #0 #4 ⋏
      ((boundedNumeralGraph 0 #1 ⋏ (boundedInternalSetSubstAtomStep 0).subst ![#2, #3, #0, #6,
        #7]) ⋎
       (boundedNumeralGraph 1 #1 ⋏ (boundedInternalSetSubstAtomStep 1).subst ![#2, #3, #0, #6,
         #7]) ⋎
       (boundedNumeralGraph 2 #1 ⋏ boundedInternalSetVerumGraph #2) ⋎
       (boundedNumeralGraph 3 #1 ⋏ boundedInternalSetFalsumGraph #2) ⋎
       (boundedNumeralGraph 4 #1 ⋏ (boundedInternalSetSubstBinaryStep 4).subst ![#2, #0, #5, #6,
         #7]) ⋎
       (boundedNumeralGraph 5 #1 ⋏ (boundedInternalSetSubstBinaryStep 5).subst ![#2, #0, #5, #6,
         #7]) ⋎
       (boundedNumeralGraph 6 #1 ⋏ (boundedInternalSetSubstUnaryStep 6).subst ![#2, #0, #5, #6,
         #7]) ⋎
       (boundedNumeralGraph 7 #1 ⋏ (boundedInternalSetSubstUnaryStep 7).subst ![#2, #0, #5, #6,
         #7]) ⋎
       (boundedInternalSetSubstNoTagGraph #1 ⋏ boundedNumeralGraph 0 #2)))))

theorem boundedInternalSetSubstStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStepWitness :=
  .and (boundedNaturalGraph_membershipBounded _) (.bex #5 (.bex #6
    (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          ((boundedInternalSetSubstAtomStep_membershipBounded 0).subst _))
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
            ((boundedInternalSetSubstAtomStep_membershipBounded 1).subst _))
          (.or (.and (boundedNumeralGraph_membershipBounded _ _)
            (boundedInternalSetVerumGraph_membershipBounded _))
            (.or (.and (boundedNumeralGraph_membershipBounded _ _)
              (boundedInternalSetFalsumGraph_membershipBounded _))
              (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                  ((boundedInternalSetSubstBinaryStep_membershipBounded 4).subst _))
                (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                    ((boundedInternalSetSubstBinaryStep_membershipBounded 5).subst _))
                  (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                      ((boundedInternalSetSubstUnaryStep_membershipBounded 6).subst _))
                    (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                        ((boundedInternalSetSubstUnaryStep_membershipBounded 7).subst _))
                      (.and (boundedInternalSetSubstNoTagGraph_membershipBounded _)
                        (boundedNumeralGraph_membershipBounded _ _))))))))))))))

/-- One unrestricted container and the bounded local matrix. This graph
retains the native-natural guard, unlike the total old step operation. -/
def internalSetSubstStepCertificateGraph : Semisentence ℒₛₑₜ 5 :=
  ∃¹ boundedInternalSetSubstStepWitness.subst ![#1, #2, #3, #4, #5, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem mem_value_row {w f x : V} :
    w ∈ f ‘ x ↔ ∃ y, ⟨x, y⟩ₖ ∈ f ∧ w ∈ y := by
  change w ∈ {z ∈ ⋃ˢ range f ; ∃ y, z ∈ y ∧ ⟨x, y⟩ₖ ∈ f} ↔ _
  rw [mem_sep_iff]
  exact ⟨fun ⟨_, y, hy, hxy⟩ ↦ ⟨y, hxy, hy⟩,
    fun ⟨y, hxy, hy⟩ ↦ ⟨mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem hxy, hy⟩, y, hy, hxy⟩⟩

@[simp] theorem eval_boundedNestedValueMem_iff (e : Fin 4 → V) :
    V ⊧/e boundedNestedValueMem ↔ e 0 ∈ ((e 1) ‘ (e 2)) ‘ (e 3) := by
  have hEval : V ⊧/e boundedNestedValueMem ↔
      ∃ o ∈ e 1, ∃ a ∈ o, ∃ t ∈ a, ∃ i ∈ t, ∃ b ∈ i, ∃ v ∈ b,
        o = ⟨e 2, t⟩ₖ ∧ i = ⟨e 3, v⟩ₖ ∧ e 0 ∈ v := by
    simp [-Defined.eval_iff, boundedNestedValueMem, eval_boundedKPairGraph_iff]
    rfl
  rw [hEval, mem_value_row]
  constructor
  · rintro ⟨o, ho, a, _ha, t, _ht, i, hi, b, _hb, v, _hv, rfl, rfl, hw⟩
    exact ⟨v, mem_value_row.mpr ⟨t, ho, hi⟩, hw⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨t, ht, hi⟩ := mem_value_row.mp hv
    refine ⟨⟨e 2, t⟩ₖ, ht, doubleton (e 2) t, ?_, t, by simp,
      ⟨e 3, v⟩ₖ, hi, doubleton (e 3) v, ?_, v, by simp, rfl, rfl, hw⟩ <;>
      simp [kpair, ← pair_eq_doubleton]

@[simp] theorem eval_boundedNestedValue_iff (e : Fin 4 → V) :
    V ⊧/e boundedNestedValue ↔ e 0 = ((e 1) ‘ (e 2)) ‘ (e 3) := by
  have hEval : V ⊧/e boundedNestedValue ↔
      (∀ w ∈ e 0, w ∈ ((e 1) ‘ (e 2)) ‘ (e 3)) ∧
        ∀ o ∈ e 1, ∀ a ∈ o, ∀ t ∈ a, ∀ i ∈ t, ∀ b ∈ i, ∀ v ∈ b,
          (o = ⟨e 2, t⟩ₖ ∧ i = ⟨e 3, v⟩ₖ) → ∀ w ∈ v, w ∈ e 0 := by
    simp [-Defined.eval_iff, boundedNestedValue, eval_boundedKPairGraph_iff, rel_mem_iff]
  rw [hEval]
  constructor
  · rintro ⟨hForward, hReverse⟩
    apply mem_ext_iff.mpr
    intro w
    refine ⟨hForward w, ?_⟩
    intro hw
    obtain ⟨v, hv, hw⟩ := mem_value_row.mp hw
    obtain ⟨t, ht, hi⟩ := mem_value_row.mp hv
    exact hReverse ⟨e 2, t⟩ₖ ht (doubleton (e 2) t)
      (by simp [kpair, ← pair_eq_doubleton]) t (by simp) ⟨e 3, v⟩ₖ hi
      (doubleton (e 3) v) (by simp [kpair, ← pair_eq_doubleton]) v (by simp) ⟨rfl, rfl⟩ w hw
  · intro h
    refine ⟨by intro w hw; simpa only [h] using hw, ?_⟩
    intro o ho a _ha t _ht i hi b _hb v _hv hPair w hw
    rw [h]
    exact mem_value_row.mpr ⟨v, mem_value_row.mpr ⟨t, hPair.1 ▸ ho, hPair.2 ▸ hi⟩, hw⟩

private theorem eval_atomStep (polarity : ℕ) (y s a k C : V) :
    V ⊧/![y, s, a, k, C] (boundedInternalSetSubstAtomStep polarity) ↔
      ∃ q ∈ C, ∃ r ∈ C, ∃ b ∈ C, ∃ t ∈ C, ∃ c ∈ C, ∃ u ∈ C, ∃ v ∈ C, ∃ w ∈ C,
        q = kpair.π₂ a ∧ r = kpair.π₁ q ∧ b = kpair.π₂ q ∧ t = kpair.π₁ b ∧
          c = kpair.π₂ b ∧ u = kpair.π₁ c ∧
          (V ⊧/![v, s, k, t, C] boundedInternalSetSubstTermPackedWitness) ∧
          (V ⊧/![w, s, k, u, C] boundedInternalSetSubstTermPackedWitness) ∧
          y = ⟨(polarity : V), ⟨(2 : V), ⟨r, ⟨v, ⟨w, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  simp [boundedInternalSetSubstAtomStep, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_boundedInternalSetAtomGraph_iff]

@[simp] theorem eval_boundedInternalSetSubstBinaryStep_iff (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetSubstBinaryStep tag) ↔
      kpair.π₁ (e 1) ∈ e 4 ∧ kpair.π₂ (e 1) ∈ e 4 ∧
        ((e 2) ‘ (kpair.π₁ (e 1))) ‘ (e 3) ∈ e 4 ∧
        ((e 2) ‘ (kpair.π₂ (e 1))) ‘ (e 3) ∈ e 4 ∧
        e 0 = ⟨(tag : V), ⟨((e 2) ‘ (kpair.π₁ (e 1))) ‘ (e 3),
          ((e 2) ‘ (kpair.π₂ (e 1))) ‘ (e 3)⟩ₖ⟩ₖ := by
  simp [-Defined.eval_iff, boundedInternalSetSubstBinaryStep, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff,
    eval_boundedInternalSetBinaryGraph_iff]

@[simp] theorem eval_boundedInternalSetSubstUnaryStep_iff (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetSubstUnaryStep tag) ↔
      succ (e 3) ∈ e 4 ∧ ((e 2) ‘ (e 1)) ‘ (succ (e 3)) ∈ e 4 ∧
        e 0 = ⟨(tag : V), ((e 2) ‘ (e 1)) ‘ (succ (e 3))⟩ₖ := by
  simp [-Defined.eval_iff, boundedInternalSetSubstUnaryStep, eval_boundedInsertGraph_iff,
    eval_boundedTaggedKPairGraph_iff, SetTheory.succ]

private theorem eval_stepWitness (y s p h k C : V) :
    V ⊧/![y, s, p, h, k, C] boundedInternalSetSubstStepWitness ↔
      k ∈ (ω : V) ∧ kpair.π₁ p ∈ C ∧ kpair.π₂ p ∈ C ∧
        ((kpair.π₁ p = (0 : V) ∧ V ⊧/![y, s, kpair.π₂ p, k,
          C] (boundedInternalSetSubstAtomStep 0)) ∨
         (kpair.π₁ p = (1 : V) ∧ V ⊧/![y, s, kpair.π₂ p, k,
           C] (boundedInternalSetSubstAtomStep 1)) ∨
         (kpair.π₁ p = (2 : V) ∧ y = internalSetVerum) ∨
         (kpair.π₁ p = (3 : V) ∧ y = internalSetFalsum) ∨
         (kpair.π₁ p = (4 : V) ∧ V ⊧/![y, kpair.π₂ p, h, k,
           C] (boundedInternalSetSubstBinaryStep 4)) ∨
         (kpair.π₁ p = (5 : V) ∧ V ⊧/![y, kpair.π₂ p, h, k,
           C] (boundedInternalSetSubstBinaryStep 5)) ∨
         (kpair.π₁ p = (6 : V) ∧ V ⊧/![y, kpair.π₂ p, h, k,
           C] (boundedInternalSetSubstUnaryStep 6)) ∨
         (kpair.π₁ p = (7 : V) ∧ V ⊧/![y, kpair.π₂ p, h, k,
           C] (boundedInternalSetSubstUnaryStep 7)) ∨
         ((kpair.π₁ p ≠ (0 : V) ∧ kpair.π₁ p ≠ (1 : V) ∧ kpair.π₁ p ≠ (2 : V) ∧
           kpair.π₁ p ≠ (3 : V) ∧ kpair.π₁ p ≠ (4 : V) ∧ kpair.π₁ p ≠ (5 : V) ∧
           kpair.π₁ p ≠ (6 : V) ∧ kpair.π₁ p ≠ (7 : V)) ∧ y = ∅)) := by
  simp [-Defined.eval_iff, boundedInternalSetSubstStepWitness, eval_boundedNaturalGraph_iff,
    eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff,
    boundedInternalSetSubstNoTagGraph, -eval_boundedInternalSetSubstBinaryStep_iff,
    -eval_boundedInternalSetSubstUnaryStep_iff, cast_zero_def, zero_def, Semiformula.Evalb]

private theorem atomStep_sound {polarity : ℕ} {y s a k C : V}
    (h : V ⊧/![y, s, a, k, C] (boundedInternalSetSubstAtomStep polarity)) :
    y = ⟨(polarity : V), ⟨(2 : V), ⟨kpair.π₁ (kpair.π₂ a),
      ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ a))),
        ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a)))),
          (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  obtain ⟨q, _hq, r, _hr, b, _hb, t, _ht, c, _hc, u, _hu, v, _hv, w, _hw,
    hq, hr, hb, ht, hc, hu, hv, hw, hy⟩ := (eval_atomStep polarity y s a k C).mp h
  have hV := (boundedInternalSetSubstTermPackedWitness_sound hv).2
  have hW := (boundedInternalSetSubstTermPackedWitness_sound hw).2
  simpa only [hq, hr, hb, ht, hc, hu, hV, hW] using hy

private theorem atomStep_mono {polarity : ℕ} {y s a k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, s, a, k, C] (boundedInternalSetSubstAtomStep polarity)) :
    V ⊧/![y, s, a, k, D] (boundedInternalSetSubstAtomStep polarity) := by
  obtain ⟨q, hq, r, hr, b, hb, t, ht, c, hc, u, hu, v, hv, w, hw, hBody⟩ :=
    (eval_atomStep polarity y s a k C).mp h
  obtain ⟨hQ, hR, hB, hT, hC, hU, hV, hW, hY⟩ := hBody
  exact (eval_atomStep polarity y s a k D).mpr
    ⟨q, hCD _ hq, r, hCD _ hr, b, hCD _ hb, t, hCD _ ht, c, hCD _ hc, u, hCD _ hu,
      v, hCD _ hv, w, hCD _ hw, hQ, hR, hB, hT, hC, hU,
      boundedInternalSetSubstTermPackedWitness_mono hCD hV,
      boundedInternalSetSubstTermPackedWitness_mono hCD hW, hY⟩

/-- Soundness holds for arbitrary raw seed, formula and history. -/
theorem boundedInternalSetSubstStepWitness_sound {y s p h k C : V}
    (hAccept : V ⊧/![y, s, p, h, k, C] boundedInternalSetSubstStepWitness) :
    k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k := by
  obtain ⟨hk, _ht, _ha, hBranch⟩ := (eval_stepWitness y s p h k C).mp hAccept
  refine ⟨hk, ?_⟩
  rcases hBranch with ⟨h0, hA⟩ | ⟨h1, hA⟩ | ⟨h2, hY⟩ | ⟨h3, hY⟩ |
    ⟨h4, hB⟩ | ⟨h5, hB⟩ | ⟨h6, hU⟩ | ⟨h7, hU⟩ | ⟨hNone, hY⟩
  · simpa only [internalSetSubstStepAt, h0, ite_true, internalSetRel, cast_zero_def] using
      atomStep_sound hA
  · simpa [internalSetSubstStepAt, h1, internalSetNRel] using atomStep_sound hA
  · simpa [internalSetSubstStepAt, h2] using hY
  · simpa [internalSetSubstStepAt, h3] using hY
  · have hY := ((eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hB).2.2.2.2
    simpa [internalSetSubstStepAt, h4, internalSetAnd] using hY
  · have hY := ((eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hB).2.2.2.2
    simpa [internalSetSubstStepAt, h5, internalSetOr] using hY
  · have hY := ((eval_boundedInternalSetSubstUnaryStep_iff 6 _).mp hU).2.2
    simpa [internalSetSubstStepAt, h6, internalSetAll] using hY
  · have hY := ((eval_boundedInternalSetSubstUnaryStep_iff 7 _).mp hU).2.2
    simpa [internalSetSubstStepAt, h7, internalSetExs] using hY
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := hNone
    simpa only [internalSetSubstStepAt, h0, h1, h2, h3, h4, h5, h6, h7, ite_false] using hY

/-- All auxiliaries remain valid when the common container is enlarged. -/
theorem boundedInternalSetSubstStepWitness_mono_support {y s p h k C D : V}
    (hCD : C ⊆ D) (hAccept : V ⊧/![y, s, p, h, k, C] boundedInternalSetSubstStepWitness) :
    V ⊧/![y, s, p, h, k, D] boundedInternalSetSubstStepWitness := by
  obtain ⟨hk, ht, ha, hBranch⟩ := (eval_stepWitness y s p h k C).mp hAccept
  apply (eval_stepWitness y s p h k D).mpr
  refine ⟨hk, hCD _ ht, hCD _ ha, ?_⟩
  rcases hBranch with hA | hA | hA | hA | hB | hB | hU | hU | hNone
  · exact .inl ⟨hA.1, atomStep_mono hCD hA.2⟩
  · exact .inr (.inl ⟨hA.1, atomStep_mono hCD hA.2⟩)
  · exact .inr (.inr (.inl hA))
  · exact .inr (.inr (.inr (.inl hA)))
  · obtain ⟨hl, hr, hv, hw, hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mp hB.2
    exact .inr (.inr (.inr (.inr (.inl ⟨hB.1,
      (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
        ⟨hCD _ hl, hCD _ hr, hCD _ hv, hCD _ hw, hy⟩⟩))))
  · obtain ⟨hl, hr, hv, hw, hy⟩ := (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mp hB.2
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hB.1,
      (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
        ⟨hCD _ hl, hCD _ hr, hCD _ hv, hCD _ hw, hy⟩⟩)))))
  · obtain ⟨hn, hv, hy⟩ := (eval_boundedInternalSetSubstUnaryStep_iff 6 _).mp hU.2
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hU.1,
      (eval_boundedInternalSetSubstUnaryStep_iff 6 _).mpr ⟨hCD _ hn, hCD _ hv, hy⟩⟩))))))
  · obtain ⟨hn, hv, hy⟩ := (eval_boundedInternalSetSubstUnaryStep_iff 7 _).mp hU.2
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨hU.1,
      (eval_boundedInternalSetSubstUnaryStep_iff 7 _).mpr ⟨hCD _ hn, hCD _ hv, hy⟩⟩)))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hNone)))))))

private noncomputable def stepValues (s p h k : V) : Fin 15 → V := by
  classical
  let a := kpair.π₂ p
  let q := kpair.π₂ a
  let b := kpair.π₂ q
  let c := kpair.π₂ b
  exact ![kpair.π₁ p, a, q, kpair.π₁ q, b, kpair.π₁ b, c, kpair.π₁ c,
    internalSetSubstTermPackedAt s k (kpair.π₁ b),
    internalSetSubstTermPackedAt s k (kpair.π₁ c), succ k, kpair.π₁ a,
    if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then (h ‘ (kpair.π₁ a)) ‘ k else ∅,
    if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then (h ‘ q) ‘ k else ∅,
    if kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V) then (h ‘ a) ‘ (succ k) else ∅]

private noncomputable def stepContainer (CT CU s p h k : V) : V :=
  (CT ∪ CU) ∪ quoteInternalFiniteSet (stepValues s p h k) Finset.univ

private theorem stepWitness_of_term_certificates {s p h k CT CU : V}
    (hk : k ∈ (ω : V))
    (hT : V ⊧/![internalSetSubstTermPackedAt s k
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))), s, k,
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))), CT] boundedInternalSetSubstTermPackedWitness)
    (hU : V ⊧/![internalSetSubstTermPackedAt s k
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))), s, k,
      kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))),
        CU] boundedInternalSetSubstTermPackedWitness) :
    V ⊧/![internalSetSubstStepAt s p h k, s, p, h, k, stepContainer CT CU s p h k]
      boundedInternalSetSubstStepWitness := by
  classical
  let C := stepContainer CT CU s p h k
  have hMem (i : Fin 15) : stepValues s p h k i ∈ C := by
    apply mem_union_iff.mpr
    exact .inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have hTC : CT ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inl hx)))
  have hUC : CU ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl (mem_union_iff.mpr (.inr hx)))
  have hAtom (polarity : ℕ) :
      V ⊧/![⟨(polarity : V), ⟨(2 : V), ⟨kpair.π₁ (kpair.π₂ (kpair.π₂ p)),
        ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))),
          ⟨internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂
            (kpair.π₂ p))))),
            (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ, s, kpair.π₂ p, k, C] (boundedInternalSetSubstAtomStep polarity) := by
    exact (eval_atomStep polarity _ s (kpair.π₂ p) k C).mpr
      ⟨_, hMem 2, _, hMem 3, _, hMem 4, _, hMem 5, _, hMem 6, _, hMem 7, _, hMem 8, _, hMem 9,
        rfl, rfl, rfl, rfl, rfl, rfl, boundedInternalSetSubstTermPackedWitness_mono hTC hT,
        boundedInternalSetSubstTermPackedWitness_mono hUC hU, rfl⟩
  apply (eval_stepWitness _ s p h k C).mpr
  refine ⟨hk, hMem 0, hMem 1, ?_⟩
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · exact .inl ⟨h0, hAtom 0⟩
  · exact .inr (.inl ⟨h1, hAtom 1⟩)
  · exact .inr (.inr (.inl ⟨h2, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨h3, rfl⟩)))
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h4, (eval_boundedInternalSetSubstBinaryStep_iff 4 _).mpr
      ⟨hMem 11, hMem 2, ?_, ?_, rfl⟩⟩
    · have hm := hMem 12; dsimp [stepValues] at hm
      simp only [h4, true_or, ite_true] at hm; exact hm
    · have hm := hMem 13; dsimp [stepValues] at hm
      simp only [h4, true_or, ite_true] at hm; exact hm
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h5, (eval_boundedInternalSetSubstBinaryStep_iff 5 _).mpr
      ⟨hMem 11, hMem 2, ?_, ?_, rfl⟩⟩
    · have hm := hMem 12; dsimp [stepValues] at hm
      simp only [h5, or_true, ite_true] at hm; exact hm
    · have hm := hMem 13; dsimp [stepValues] at hm
      simp only [h5, or_true, ite_true] at hm; exact hm
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inl
    refine ⟨h6, (eval_boundedInternalSetSubstUnaryStep_iff 6 _).mpr ⟨hMem 10, ?_, rfl⟩⟩
    have hm := hMem 14; dsimp [stepValues] at hm
    simp only [h6, true_or, ite_true] at hm; exact hm
  · apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr
    apply Or.inl
    refine ⟨h7, (eval_boundedInternalSetSubstUnaryStep_iff 7 _).mpr ⟨hMem 10, ?_, rfl⟩⟩
    have hm := hMem 14; dsimp [stepValues] at hm
    simp only [h7, or_true, ite_true] at hm; exact hm
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩,
      rfl⟩)))))))

/-- Every native depth has a certificate, even for infinite malformed
formula, seed and history inputs. The container need not be HF. -/
theorem exists_boundedInternalSetSubstStepWitness (s p h : V) {k : V} (hk : k ∈ (ω : V)) :
    ∃ C, V ⊧/![internalSetSubstStepAt s p h k, s, p, h, k,
      C] boundedInternalSetSubstStepWitness := by
  obtain ⟨CT, hT⟩ := exists_boundedInternalSetSubstTermPackedWitness s
    (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) hk
  obtain ⟨CU, hU⟩ := exists_boundedInternalSetSubstTermPackedWitness s
    (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))) hk
  exact ⟨_, stepWitness_of_term_certificates hk hT hU⟩

/-- HF completeness requires only the actual read values to be HF.
The history and all its complete depth tables may remain infinite. -/
theorem exists_hf_boundedInternalSetSubstStepWitness_of_reads {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ (ω : V))
    (hRead : ∀ q l, internalSetSubstRead q l p k → (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStepAt s p h k, s, p, h, k, C] boundedInternalSetSubstStepWitness := by
  classical
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hq := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hb := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hq
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hb
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hb
  have hu := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hc
  obtain ⟨CT, hCT, hT⟩ := exists_hf_boundedInternalSetSubstTermPackedWitness hs ht hk
  obtain ⟨CU, hCU, hU⟩ := exists_hf_boundedInternalSetSubstTermPackedWitness hs hu hk
  have hLeft : (if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then
      (h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inl ⟨hTag, .inl rfl, rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hRight : (if kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V) then
      (h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inl ⟨hTag, .inr rfl, rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hUnary : (if kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V) then
      (h ‘ (kpair.π₂ p)) ‘ (succ k) else ∅) ∈ cumulativeHierarchy (ω : V) := by
    split_ifs with hTag
    · exact hRead _ _ (.inr ⟨hTag, rfl, rfl⟩)
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hValues : ∀ i, stepValues s p h k i ∈ cumulativeHierarchy (ω : V) := by
    simp only [stepValues, Fin.forall_fin_succ]
    exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp, ha, hq,
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hq, hb, ht, hc, hu,
      internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk _,
      internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk _,
      ordinal_subset_cumulativeHierarchy IsOrdinal.ω _ (isLimitOrdinal_omega.succ_mem hk),
      IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha, hLeft, hRight, hUnary, fun i ↦ Fin.elim0 i⟩
  have hFinite :=
    (quoteInternalFiniteSet_isFinite
      (stepValues s p h k) Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hC : stepContainer CT CU s p h k ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCT hCU) hFinite
  exact ⟨_, hC, stepWitness_of_term_certificates hk hT hU⟩

theorem exists_hf_boundedInternalSetSubstStepWitness {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V))
    (hh : h ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstStepAt s p h k, s, p, h, k, C] boundedInternalSetSubstStepWitness :=
  exists_hf_boundedInternalSetSubstStepWitness_of_reads hs hp hk
    (fun q l _ ↦
      IsOrdinal.ω.value_mem_cumulativeHierarchy (IsOrdinal.ω.value_mem_cumulativeHierarchy hh q) l)

theorem internalSetSubstStep_eq_iff_bounded_certificate (y s p h k : V) :
    (k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k) ↔
      ∃ C, V ⊧/![y, s, p, h, k, C] boundedInternalSetSubstStepWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_boundedInternalSetSubstStepWitness s p h hk
  · rintro ⟨C, hAccept⟩
    exact boundedInternalSetSubstStepWitness_sound hAccept

theorem internalSetSubstStep_eq_iff_hf_bounded_certificate_of_reads {s p h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hp : p ∈ cumulativeHierarchy (ω : V)) (y k : V)
    (hRead : ∀ q l, internalSetSubstRead q l p k → (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    (k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k) ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, s, p, h, k,
        C] boundedInternalSetSubstStepWitness := by
  constructor
  · rintro ⟨hk, rfl⟩
    exact exists_hf_boundedInternalSetSubstStepWitness_of_reads hs hp hk hRead
  · rintro ⟨C, _hC, hAccept⟩
    exact boundedInternalSetSubstStepWitness_sound hAccept

@[simp] theorem eval_internalSetSubstStepCertificateGraph_iff (e : Fin 5 → V) :
    V ⊧/e internalSetSubstStepCertificateGraph ↔
      e 4 ∈ (ω : V) ∧ e 0 = internalSetSubstStepAt (e 1) (e 2) (e 3) (e 4) := by
  have hEval : V ⊧/e internalSetSubstStepCertificateGraph ↔
      ∃ C, V ⊧/![e 0, e 1, e 2, e 3, e 4, C] boundedInternalSetSubstStepWitness := by
    simp [internalSetSubstStepCertificateGraph]
  rw [hEval]
  exact (internalSetSubstStep_eq_iff_bounded_certificate _ _ _ _ _).symm

instance internalSetSubstStepCertificateGraph.defined :
    Defined (fun e : Fin 5 → V ↦ e 4 ∈ (ω : V) ∧
      e 0 = internalSetSubstStepAt (e 1) (e 2) (e 3) (e 4)) internalSetSubstStepCertificateGraph :=
  ⟨eval_internalSetSubstStepCertificateGraph_iff⟩

theorem eval_internalSetSubstStepCertificateGraph_iff_original (e : Fin 5 → V) :
    V ⊧/e internalSetSubstStepCertificateGraph ↔ V ⊧/e IsInternalSetSubstStepAtValue.dfn := by
  simp [IsInternalSetSubstStepAtValue]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstHistoryBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Literal bounded verification of all rows of a sparse history.
Arguments h, s, A, B, C. C bounds actual row sets and inner domains, while B
bounds results. Its HF certification is supplied separately. -/
def boundedInternalSetSubstHistory : Semisentence ℒₛₑₜ 5 :=
  IsTransitive.dfn.subst ![#4] ⋏
    isSubsetOf.subst ![#2, #4] ⋏ isSubsetOf.subst ![#3, #4] ⋏
    Semiformula.rel Language.Set.Rel.mem ![#1, #4] ⋏
    boundedIndexedFunctionGraph #0 #2 #3 #4 ⋏
    membershipBall #2 (membershipBall #5 (membershipBall #6
      ((boundedPairMemGraph #3 #2 #1 ⋏ boundedDomainGraph #0 #1) 🡒
        membershipBall #0
          (boundedNaturalGraph #0 ⋏
            boundedInternalSetSubstReadClosed.subst ![#4, #3, #0, #8] ⋏
            membershipBall #7
              (boundedPairMemGraph #3 #1 #0 🡒
                boundedInternalSetSubstStepWitness.subst ![#0, #6, #4, #5, #1, #9])))))

theorem boundedInternalSetSubstHistory_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstHistory :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (isSubsetOf_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (.rel _ _)
          (.and (boundedIndexedFunctionGraph_membershipBounded _ _ _ _)
            (.ball #2 (.ball #5 (.ball #6
              ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
                (boundedDomainGraph_membershipBounded _ _)).imp
                (.ball #0 (.and (boundedNaturalGraph_membershipBounded _)
                  (.and (boundedInternalSetSubstReadClosed_membershipBounded.subst _)
                    (.ball #7 ((boundedPairMemGraph_membershipBounded _ _ _).imp
                      (boundedInternalSetSubstStepWitness_membershipBounded.subst _))))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetSubstHistory_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstHistory ↔
      IsTransitive (e 4) ∧ e 2 ⊆ e 4 ∧ e 3 ⊆ e 4 ∧ e 1 ∈ e 4 ∧
        (V ⊧/![e 0, e 2, e 3, e 4] boundedIndexedFunction) ∧
        ∀ p ∈ e 2, ∀ r ∈ e 4, ∀ D ∈ e 4, ⟨p, r⟩ₖ ∈ e 0 → D = domain r →
          ∀ k ∈ D, k ∈ (ω : V) ∧
            (V ⊧/![e 0, p, k, e 4] boundedInternalSetSubstReadClosed) ∧
            ∀ y ∈ e 3, ⟨k, y⟩ₖ ∈ r →
              V ⊧/![y, e 1, p, e 0, k, e 4] boundedInternalSetSubstStepWitness := by
  have hTrans : V ⊧/![e 4] IsTransitive.dfn ↔ IsTransitive (e 4) := by simp
  have hA : V ⊧/![e 2, e 4] isSubsetOf ↔ e 2 ⊆ e 4 := by simp
  have hB : V ⊧/![e 3, e 4] isSubsetOf ↔ e 3 ⊆ e 4 := by simp
  simp [boundedInternalSetSubstHistory, eval_boundedIndexedFunctionGraph_iff,
    eval_boundedIndexedFunction_iff, eval_boundedNaturalGraph_iff,
    eval_boundedDomainGraph_iff, hTrans, hA, hB, subset_def, -Defined.eval_iff, rel_mem_iff]

/-- The literal history matrix has the exact sparse semantics on certified
HF support. Neither the seed nor the complete history is assumed HF here;
the matrix's seed membership itself supplies its HF bound. -/
theorem boundedInternalSetSubstHistory_sound {h s A B C : V}
    (hC : C ∈ cumulativeHierarchy (ω : V))
    (hAccept : V ⊧/![h, s, A, B, C] boundedInternalSetSubstHistory) :
    IsInternalSetSubstSparseGraph s h := by
  obtain ⟨hTrans, hAC, _hBC, _hsC, hIndexed, hRows⟩ :=
    (eval_boundedInternalSetSubstHistory_iff _).mp hAccept
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  have hNodeHF : ∀ p ∈ A, p ∈ cumulativeHierarchy (ω : V) :=
    fun p hp ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hC p (hAC p hp)
  have hAt (p : V) (hp : p ∈ A) (k : V) (hk : k ∈ domain (h ‘ p)) :
      k ∈ (ω : V) ∧
        (∀ q l, internalSetSubstRead q l p k →
          q ∈ domain h ∧ l ∈ domain (h ‘ q)) ∧
        ⟨k, internalSetSubstStepAt s p h k⟩ₖ ∈ h ‘ p := by
    obtain ⟨r, hr, D, hD, y, hy, hpr, hDom, hky, hValue⟩ :=
      boundedIndexedFunction_pair hIndexed hp hk
    have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
    have hkD : k ∈ D := by simpa only [hDom, ← hrEq] using hk
    obtain ⟨hkNat, hRead, hSteps⟩ := hRows p hp r hr D hD hpr hDom k hkD
    have hkC : k ∈ C := hTrans.transitive D hD k hkD
    have hStep := (boundedInternalSetSubstStepWitness_sound (hSteps y hy hky)).2
    exact ⟨hkNat, boundedInternalSetSubstReadClosed_sound hOuter hkC hRead,
      hrEq.symm ▸ (hStep ▸ hky)⟩
  refine ⟨⟨IsFunction.of_mem hOuter, ?_⟩, ?_, ?_⟩
  · intro p hp
    have hpA : p ∈ A := hDomain ▸ hp
    refine ⟨IsFunction.of_mem (boundedIndexedFunction_row hIndexed hpA).2.2, ?_⟩
    intro k hk
    exact (hAt p hpA k hk).2
  · intro p hp
    exact hNodeHF p (hDomain ▸ hp)
  · intro p hp k hk
    exact (hAt p (hDomain ▸ hp) k hk).1

/-- Semantic sparse certificates are accepted when the actual local
step and read supports fit into the common container. No external
standardness, graph totality beyond the rows, or family choice is used. -/
theorem boundedInternalSetSubstHistory_complete {h s A B C : V}
    (hh : IsInternalSetSubstSparseGraph s h)
    (hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction)
    (hTrans : IsTransitive C) (hAC : A ⊆ C) (hBC : B ⊆ C) (hsC : s ∈ C)
    (hLocal : ∀ p ∈ A, ∀ k ∈ domain (h ‘ p),
      (V ⊧/![p, k, C] boundedInternalSetSubstReadSupport) ∧
        V ⊧/![(h ‘ p) ‘ k, s, p, h, k, C] boundedInternalSetSubstStepWitness) :
    V ⊧/![h, s, A, B, C] boundedInternalSetSubstHistory := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hIndexed).1
  have hDomain : domain h = A := domain_eq_of_mem_function hOuter
  apply (eval_boundedInternalSetSubstHistory_iff _).mpr
  refine ⟨hTrans, hAC, hBC, hsC, hIndexed, ?_⟩
  intro p hp r _hr D _hD hpr hD k hk
  have hrEq : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  have hkRow : k ∈ domain (h ‘ p) := by simpa only [hrEq, ← hD] using hk
  have hpDom : p ∈ domain h := hDomain.symm ▸ hp
  have hRow := (hh.1.2 p hpDom).2 k hkRow
  obtain ⟨hSupport, hStep⟩ := hLocal p hp k hkRow
  refine ⟨hh.2.2 p hpDom k hkRow,
    boundedInternalSetSubstReadClosed_complete hOuter hSupport hRow.1, ?_⟩
  intro y _hy hky
  have hRowFun := (boundedIndexedFunction_row hIndexed hp).2.2
  have hValue : (h ‘ p) ‘ k = y :=
    value_eq_of_kpair_mem hRowFun (hrEq.symm ▸ hky)
  exact hValue ▸ hStep
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstHistoryBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A set-sized bound for every actual inner index of a nested history.
The union of rows need not itself be functional. -/
noncomputable def internalSetSubstHistoryIndexBound (h : V) : V := domain (⋃ˢ range h)

instance internalSetSubstHistoryIndexBound.definable :
    ℒₛₑₜ-function₁[V] (internalSetSubstHistoryIndexBound : V → V) := by
  unfold internalSetSubstHistoryIndexBound
  zdef

theorem mem_internalSetSubstHistoryIndexBound {h p k : V} (hh : IsFunction h)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    k ∈ internalSetSubstHistoryIndexBound h := by
  obtain ⟨y, hky⟩ := mem_domain_iff.mp hk
  exact mem_domain_iff.mpr
    ⟨y, mem_sUnion_iff.mpr ⟨h ‘ p, value_mem_range hh.mem_function hp, hky⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem fixed_eval_comp_definable {n l : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (a : (Fin l → V) → Fin n → V)
    (ha : ∀ i, Language.DefinableFunction ℒₛₑₜ (fun v ↦ a v i)) :
    Language.Definable ℒₛₑₜ (fun v : Fin l → V ↦ V ⊧/(a v) φ) := by
  have hφ : Defined (fun e : Fin n → V ↦ V ⊧/e φ) φ := ⟨fun _ ↦ Iff.rfl⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- This fixed-formula family is vacuous at unused pairs of the finite
indexing product; it does not ask for local certificates at absent rows. -/
private def HistoryLocalAccepted (h s A i C : V) : Prop :=
  (kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))) →
    (V ⊧/![kpair.π₁ i, kpair.π₂ i, C] boundedInternalSetSubstReadSupport) ∧
      V ⊧/![(h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i), s, kpair.π₁ i, h, kpair.π₂ i, C]
        boundedInternalSetSubstStepWitness

private theorem historyLocalAccepted_definable (h s A : V) :
    ℒₛₑₜ-relation[V] (HistoryLocalAccepted h s A) := by
  have hRead : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1] boundedInternalSetSubstReadSupport) :=
    fixed_eval_comp_definable boundedInternalSetSubstReadSupport
      (fun v ↦ ![kpair.π₁ (v 0), kpair.π₂ (v 0), v 1]) (by
        simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
        exact ⟨by zdef, by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  have hStep : Language.Definable ℒₛₑₜ (fun v : Fin 2 → V ↦
      V ⊧/![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)), s, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]
        boundedInternalSetSubstStepWitness) :=
    fixed_eval_comp_definable boundedInternalSetSubstStepWitness
      (fun v ↦ ![(h ‘ (kpair.π₁ (v 0))) ‘ (kpair.π₂ (v 0)),
        s, kpair.π₁ (v 0), h, kpair.π₂ (v 0), v 1]) (by
          simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
          exact ⟨by zdef, by zdef, by zdef, by zdef,
            by zdef, by zdef, fun i ↦ Fin.elim0 i⟩)
  exact Language.Definable.imp (by zdef) (Language.Definable.and hRead hStep)

private theorem historyLocalAccepted_mono {h s A i C E : V} (hCE : C ⊆ E)
    (hAccept : HistoryLocalAccepted h s A i C) : HistoryLocalAccepted h s A i E := by
  intro hActual
  obtain ⟨hRead, hStep⟩ := hAccept hActual
  exact ⟨boundedInternalSetSubstReadSupport_mono hCE hRead,
    boundedInternalSetSubstStepWitness_mono_support hCE hStep⟩

theorem internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstHistoryIndexBound h ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.domain_mem_cumulativeHierarchy
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.range_mem_cumulativeHierarchy hh))

/-- All actual rows of an HF sparse history have one common HF bound for
their local read and step certificates. Native finite choice is applied
to a definable family indexed by a finite product, not by external lists
or by a complete omega depth table. -/
theorem exists_hf_internalSetSubstHistoryLocalSupport {s h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hh : IsInternalSetSubstSparseGraph s h)
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
        (V ⊧/![p, k, C] boundedInternalSetSubstReadSupport) ∧
          V ⊧/![(h ‘ p) ‘ k, s, p, h, k, C] boundedInternalSetSubstStepWitness := by
  let A := domain h
  let D := A ×ˢ internalSetSubstHistoryIndexBound h
  have hD : D ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF)
      (internalSetSubstHistoryIndexBound_mem_cumulativeHierarchy_omega hHF)
  have hTotal : ∀ i ∈ D, ∃ C ∈ cumulativeHierarchy (ω : V),
      HistoryLocalAccepted h s A i C := by
    intro i _hi
    classical
    by_cases hActual : kpair.π₁ i ∈ A ∧ kpair.π₂ i ∈ domain (h ‘ (kpair.π₁ i))
    · have hp : kpair.π₁ i ∈ cumulativeHierarchy (ω : V) := hh.2.1 _ hActual.1
      have hk : kpair.π₂ i ∈ (ω : V) := hh.2.2 _ hActual.1 _ hActual.2
      obtain ⟨C, hC, hRead⟩ := exists_hf_boundedInternalSetSubstReadSupport hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
      obtain ⟨E, hE, hStep⟩ := exists_hf_boundedInternalSetSubstStepWitness hs hp hHF hk
      have hValue : (h ‘ (kpair.π₁ i)) ‘ (kpair.π₂ i) =
          internalSetSubstStepAt s (kpair.π₁ i) h (kpair.π₂ i) :=
        value_eq_of_kpair_mem (hh.1.2 _ hActual.1).1.mem_function
          ((hh.1.2 _ hActual.1).2 _ hActual.2).2
      refine ⟨C ∪ E, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hC hE, ?_⟩
      intro _hActual
      refine ⟨boundedInternalSetSubstReadSupport_mono (fun x hx ↦
        mem_union_iff.mpr (.inl hx)) hRead, ?_⟩
      rw [hValue]
      exact boundedInternalSetSubstStepWitness_mono_support
        (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hStep
    · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, fun hi ↦ (hActual hi).elim⟩
  obtain ⟨C, hC, hAll⟩ := exists_hf_common_support (HistoryLocalAccepted h s A)
    (historyLocalAccepted_definable h s A) (isFinite_of_mem_cumulativeHierarchy_omega hD)
    (fun _ _ _ _ hCE hAccept ↦ historyLocalAccepted_mono hCE hAccept) hTotal
  refine ⟨C, hC, ?_⟩
  intro p hp k hk
  have hPair : ⟨p, k⟩ₖ ∈ D :=
    kpair_mem_iff.mpr ⟨hp, mem_internalSetSubstHistoryIndexBound hh.1.1 hp hk⟩
  have hAccepted := hAll ⟨p, k⟩ₖ hPair
  have hGuard : kpair.π₁ ⟨p, k⟩ₖ ∈ A ∧
      kpair.π₂ ⟨p, k⟩ₖ ∈ domain (h ‘ (kpair.π₁ ⟨p, k⟩ₖ)) := by
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hp hk
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hAccepted hGuard

/-- An already supplied HF sparse semantic history has a literal bounded
history verifier with HF common supports. This is set existence and
semantic acceptance only, not a native proof-production theorem. -/
theorem exists_hf_boundedInternalSetSubstHistory {s h : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hh : IsInternalSetSubstSparseGraph s h)
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V),
        V ⊧/![h, s, A, B, C] boundedInternalSetSubstHistory := by
  obtain ⟨L, hL, hLocal⟩ := exists_hf_internalSetSubstHistoryLocalSupport hs hh hHF
  let A := domain h
  let B := indexedFunctionValuesBound h
  let C₀ := indexedFunctionRowsBound h
  have hA : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF
  have hB : B ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF
  have hC₀ : C₀ ∈ cumulativeHierarchy (ω : V) :=
    indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF
  let S := (A ∪ B) ∪ C₀ ∪ insert s L
  have hS : S ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hC₀)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hs hL)
  obtain ⟨C, hC, hTrans, hSC⟩ := exists_hf_transitive_support hS
  have hSC' : S ⊆ C := hTrans.transitive S hSC
  have hAC : A ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hBC : B ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hC₀C : C₀ ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hLC : L ⊆ C := subset_trans (by intro x hx; simp [S, hx]) hSC'
  have hsC : s ∈ C := hSC' s (by simp [S])
  have hIndexed₀ : V ⊧/![h, A, B, C₀] boundedIndexedFunction :=
    boundedIndexedFunction_canonical hh.1.1 (fun p hp ↦ (hh.1.2 p hp).1)
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    boundedIndexedFunction_mono_support (subset_refl B) hC₀C hIndexed₀
  refine ⟨A, hA, B, hB, C, hC, ?_⟩
  apply boundedInternalSetSubstHistory_complete hh hIndexed hTrans hAC hBC hsC
  intro p hp k hk
  obtain ⟨hRead, hStep⟩ := hLocal p hp k hk
  exact ⟨boundedInternalSetSubstReadSupport_mono hLC hRead,
    boundedInternalSetSubstStepWitness_mono_support hLC hStep⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Fully bounded sparse substitution verification, including an actual
decoder certificate that the transitive support is HF. Root arguments:
y, s, p, k, h, A, B, C, c, D, E, g. Only requested formula/depth rows are stored. -/
def boundedInternalSetSubstWitness : Semisentence ℒₛₑₜ 12 :=
  boundedHFDecodeWitness.subst ![#7, #8, #9, #10, #11] ⋏
    boundedInternalSetSubstHistory.subst ![#4, #1, #5, #6, #7] ⋏
    membershipBex #7 (boundedPairMemGraph #5 #3 #0 ⋏ boundedPairMemGraph #0 #4 #1)

theorem boundedInternalSetSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstWitness :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (boundedInternalSetSubstHistory_membershipBounded.subst _)
      (.bex #7 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))))

/-- The graph has certified HF seed/formula domain and native-natural
depth. It does not redefine the old total substitution off that domain.
Its eight leading unrestricted existentials are not membership bounds. -/
def internalSetSubstCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    boundedInternalSetSubstWitness.subst ![#8, #9, #10, #11, #7, #6, #5, #4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetSubstWitness_iff (e : Fin 12 → V) :
    V ⊧/e boundedInternalSetSubstWitness ↔
      (V ⊧/![e 7, e 8, e 9, e 10, e 11] boundedHFDecodeWitness) ∧
        (V ⊧/![e 4, e 1, e 5, e 6, e 7] boundedInternalSetSubstHistory) ∧
          ∃ r ∈ e 7, ⟨e 2, r⟩ₖ ∈ e 4 ∧ ⟨e 3, e 0⟩ₖ ∈ r := by
  simp [boundedInternalSetSubstWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_internalSetSubstCertificateGraph_iff_witness (e : Fin 4 → V) :
    V ⊧/e internalSetSubstCertificateGraph ↔
      ∃ h A B C c D E g, V ⊧/![e 0, e 1, e 2, e 3, h, A, B, C, c, D, E, g]
        boundedInternalSetSubstWitness := by
  simp [internalSetSubstCertificateGraph]

/-- Soundness uses only the finite support certificate actually present
in the bounded matrix. Inputs and auxiliary graphs may otherwise be raw. -/
theorem boundedInternalSetSubstWitness_sound {y s p k h A B C c D E g : V}
    (hAccept : V ⊧/![y, s, p, k, h, A, B, C, c, D, E, g] boundedInternalSetSubstWitness) :
    s ∈ cumulativeHierarchy (ω : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ (ω : V) ∧ y = internalSetSubstPackedAt s k p := by
  obtain ⟨hDecode, hHistory, r, _hr, hpr, hky⟩ :=
    (eval_boundedInternalSetSubstWitness_iff _).mp hAccept
  have hCHF := boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hDecode
  have hGraph := boundedInternalSetSubstHistory_sound hCHF hHistory
  have hsC : s ∈ C := ((eval_boundedInternalSetSubstHistory_iff _).mp hHistory).2.2.2.1
  have hp : p ∈ domain h := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hGraph.1.1.mem_function hpr
  have hk : k ∈ domain (h ‘ p) := mem_domain_of_kpair_mem (hr.symm ▸ hky)
  exact ⟨(cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive C hCHF s hsC,
    hGraph.2.1 p hp, hGraph.2.2 p hp k hk, hGraph.row_pair_eq hpr hky⟩

/-- Every HF seed/formula and native finite depth has HF witnesses for
all eight auxiliaries of the literal bounded substitution checker.
The proof never constructs an entire omega-indexed substitution table. -/
theorem exists_hf_boundedInternalSetSubstWitness {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![internalSetSubstPackedAt s k p, s, p, k, h, A, B, C, c, D, E, g]
              boundedInternalSetSubstWitness := by
  obtain ⟨h, hhHF, hh, r, hpr, hky⟩ := exists_hf_internalSetSubstSparseGraph hs hp hk
  obtain ⟨A, hA, B, hB, C, hC, hHistory⟩ := exists_hf_boundedInternalSetSubstHistory hs hh hhHF
  obtain ⟨c, hc, D, hD, E, hE, g, hg, hDecode⟩ := exists_hf_boundedHFMembershipWitness hC
  have hIndexed : V ⊧/![h, A, B, C] boundedIndexedFunction :=
    ((eval_boundedInternalSetSubstHistory_iff _).mp hHistory).2.2.2.2.1
  have hrC : r ∈ C := (boundedIndexedFunction_actual_row hIndexed hpr).2.1
  refine ⟨h, hhHF, A, hA, B, hB, C, hC, c, hc, D, hD, E, hE, g, hg, ?_⟩
  exact (eval_boundedInternalSetSubstWitness_iff _).mpr
    ⟨hDecode, hHistory, r, hrC, hpr, hky⟩

theorem internalSetSubstPackedAt_eq_iff_hf_bounded_certificate {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (y : V) :
    y = internalSetSubstPackedAt s k p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ C ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              V ⊧/![y, s, p, k, h, A, B, C, c, D, E, g] boundedInternalSetSubstWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetSubstWitness hs hp hk
  · rintro ⟨h, _hh, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, E, _hE, g, _hg, hAccept⟩
    exact (boundedInternalSetSubstWitness_sound hAccept).2.2.2

@[simp] theorem eval_internalSetSubstCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetSubstCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 3 ∈ (ω : V) ∧ e 0 = internalSetSubstPackedAt (e 1) (e 3) (e 2) := by
  rw [eval_internalSetSubstCertificateGraph_iff_witness]
  constructor
  · rintro ⟨h, A, B, C, c, D, E, g, hAccept⟩
    exact boundedInternalSetSubstWitness_sound hAccept
  · rintro ⟨hs, hp, hk, hy⟩
    obtain ⟨h, _hh, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, E, _hE, g, _hg, hAccept⟩ :=
      exists_hf_boundedInternalSetSubstWitness hs hp hk
    exact ⟨h, A, B, C, c, D, E, g, hy.symm ▸ hAccept⟩

/-- A guarded relation, not a total replacement for the old fixed graph. -/
instance internalSetSubstCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] (fun y s p k ↦
      s ∈ cumulativeHierarchy (ω : V) ∧ p ∈ cumulativeHierarchy (ω : V) ∧
        k ∈ (ω : V) ∧ y = internalSetSubstPackedAt s k p) via internalSetSubstCertificateGraph :=
  ⟨eval_internalSetSubstCertificateGraph_iff⟩

theorem eval_internalSetSubstCertificateGraph_iff_original {y s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    V ⊧/![y, s, p, k] internalSetSubstCertificateGraph ↔
      V ⊧/![y, s, k, p] internalSetSubstPackedAt.dfn := by
  simp [hs, hp, hk]
end
end FFL.FirstOrder.SetTheory
