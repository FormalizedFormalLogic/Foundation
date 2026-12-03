module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.HFDiagrams
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.NameProofs
public import Foundation.FirstOrder.SetTheory.Provability.NamedApplication
public import Foundation.FirstOrder.SetTheory.Provability.NamedInsert
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality

/-!
# Hereditarily Finite Bounded Formula Provability

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetHFMemberConsequences -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

/-- A signed consequence of the membership name, with a separate,
unchanged family of old parameters. All arities, assignments, terms,
contexts, presentations and proof lengths in this relation are native. -/
def InternalSetHFMemberConsequences (T n c p q : V) : Prop :=
  ∀ w b Γ, IsInternalSetTerm (ω : V) (0 : V) w →
    b ∈ internalSetTerms (ω : V) (0 : V) ^ n →
    IsInternalSetSequent Γ →
    (∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ) →
      InternalSetTaitProvable T
        (insert (internalSetNeg (internalSetSyntacticSubst w (internalSetHFMembersName q)))
          (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
            internalSetFreeIdentityMap p) Γ))

instance InternalSetHFMemberConsequences.definable :
    ℒₛₑₜ-relation₅[V] InternalSetHFMemberConsequences := by
  unfold InternalSetHFMemberConsequences
  zdef

theorem InternalSetHFMemberConsequences.mono {T U n c p q : V}
    (h : InternalSetHFMemberConsequences T n c p q) (hTU : T ⊆ U) :
    InternalSetHFMemberConsequences U n c p q := by
  intro w b Γ hw hb hΓ hNames
  exact (h w b Γ hw hb hΓ hNames).mono hTU

private theorem head_consequence {T n c p x w b Γ : V}
    (hn : n ∈ (ω : V))
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hHead : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n x c)) p)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst w (internalSetHFName x)))
        (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
          internalSetFreeIdentityMap p) Γ)) := by
  let P : V := internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
    internalSetFreeIdentityMap p
  let A : V := internalSetSyntacticSubst w (internalSetHFName x)
  let Θ : V := insert (internalSetNeg A) (insert P Γ)
  have hCons := internalSetBoundCons_mem_function hn hb hw
  have hP : IsInternalSetOpenFormula P :=
    (hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω hCons
      internalSetFreeIdentityMap_mem_function
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula x).mono_free (empty_subset (ω : V))).syntacticSubst hw
  have hΘ : IsInternalSetSequent Θ := (hΓ.insert hP).insert hA.neg
  have hNewNames : ∀ i ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst ((internalSetBoundCons n w b) ‘ i)
        ((internalSetHFNameAssignment (succ n)
          (internalSetRawAssignmentPrepend n x c)) ‘ i)) ∈ Θ := by
    intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · rw [internalSetBoundCons_zero hn hb hw,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Θ, A]
    · rw [internalSetBoundCons_succ hn hb hw hj,
        internalSetHFNameAssignment_rawPrepend_succ hn hj]
      have hOld := hNames j hj
      rw [internalSetHFNameAssignment_value hj] at hOld
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hOld)))
  have hProof := hHead (internalSetBoundCons n w b) Θ hCons hΘ hNewNames
  exact hProof.weaken hΘ (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp
    · exact hz)

/-- Native membership-name exhaustion lifts any supplied body compiler
on decoded members. Rank induction traverses only the bounding
presentation's tail; the old parameter graph, body, term assignment and
side context are never reassigned. The motive uses only native definable
proof relations, not an external evaluation or semantic reflection rule. -/
theorem internalSetHFMemberConsequences_of_body {T n c p q : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : ∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
      InternalSetNamedConsequences T (succ n)
        (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) :
    InternalSetHFMemberConsequences T n c p q := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hAll : ∀ q : V, True →
      (∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
        InternalSetNamedConsequences T (succ n)
          (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) →
      InternalSetHFMemberConsequences T n c p q := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun q ↦ (∀ d, internalSetHFDecode d ∈ internalSetHFDecode q →
        InternalSetNamedConsequences T (succ n)
          (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) →
        InternalSetHFMemberConsequences T n c p q) (by zdef)
    intro q _ ih hEach
    by_cases hq : IsKPair q
    · obtain ⟨x, y, rfl⟩ := hq
      have hHead := hEach x (by
        rw [internalSetHFDecode_kpair]
        exact mem_insert.mpr (.inl rfl))
      have hTail : InternalSetHFMemberConsequences T n c p y :=
        ih y trivial (rank_lt_kpair_right x y) (fun d hd ↦ hEach d (by
          rw [internalSetHFDecode_kpair]
          exact mem_insert.mpr (.inr hd)))
      intro w b Γ hw hb hΓ hNames
      have hHeadProof := head_consequence hn hp hHead hw hb hΓ hNames
      have hTailProof := hTail w b Γ hw hb hΓ hNames
      have hBoth := hHeadProof.and_intro_context hTailProof
      simpa only [internalSetHFMembersName_kpair, internalSetSyntacticSubst, internalSetSubst,
        internalSetSubstAt_or zero_mem_ω, internalSetNeg_or] using hBoth
    · intro w b Γ hw hb hΓ _hNames
      have hP : IsInternalSetOpenFormula
          (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
            internalSetFreeIdentityMap p) :=
        (hp.mono_free (empty_subset (ω : V))).subst zero_mem_ω
          (internalSetBoundCons_mem_function hn hb hw) internalSetFreeIdentityMap_mem_function
      rw [internalSetHFMembersName_of_not_pair hq, internalSetSyntacticSubst, internalSetSubst,
        internalSetSubstAt_falsum zero_mem_ω, internalSetNeg_falsum]
      exact internalSetTaitProvable_verum
        ((hΓ.insert hP).insert (isInternalSetFormula_verum_iff.mpr zero_mem_ω)) (by simp)
  exact hAll q trivial hBody

/-- An actual membership-name instance discharges the signed guard by a
native cut. No name existence, unique witness, or external enumeration
of the bounded members is assumed. -/
theorem InternalSetHFMemberConsequences.of_instance {T n c p q w b Γ : V}
    (h : InternalSetHFMemberConsequences T n c p q)
    (hw : IsInternalSetTerm (ω : V) (0 : V) w)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i ∈ n, internalSetNeg (internalSetSyntacticSubst (b ‘ i)
      ((internalSetHFNameAssignment n c) ‘ i)) ∈ Γ)
    (hMember : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst w (internalSetHFMembersName q)) Γ)) :
    InternalSetTaitProvable T
      (insert (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b)
        internalSetFreeIdentityMap p) Γ) := by
  have hSigned := h w b Γ hw hb hΓ hNames
  have hP := hSigned.sequent.2
    (internalSetSubst (ω : V) 0 (internalSetBoundCons n w b) internalSetFreeIdentityMap p) (by simp)
  have hM := hMember.sequent.2
    (internalSetSyntacticSubst w (internalSetHFMembersName q)) (by simp)
  have hMember' := hMember.weaken ((hΓ.insert hP).insert hM) (by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hz))))
  exact hMember'.cut hSigned (hΓ.insert hP) hM
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFBoundedConsequences -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem fresh_term :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
  isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

private theorem term_at {n b i : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    IsInternalSetTerm (ω : V) (0 : V) (b ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))

/-- Membership-name processing and actual membership coverage supply
bounded universal proof compilation. Only the separate bounding
presentation is traversed; all original named parameters remain fixed. -/
theorem InternalSetNamedConsequences.membershipBall_hf {T n c p i : V}
    (hi : i ∈ n) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hMembers : InternalSetHFMemberConsequences T n c p (c ‘ i))
    (hCoverage : InternalSetNameMembershipCoverage T
      (internalSetHFName (c ‘ i)) (internalSetHFMembersName (c ‘ i))) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c)
      (internalSetMembershipBall (internalSetBvar i) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
  intro b Γ hb hΓ hNames
  rw [internalSetSubst_membershipBall ht hb p, internalSetTermSubst_bvar]
  apply InternalSetTaitProvable.membershipBall_intro_context (term_at hb hi)
    (internalSetSubstBody_formula hp hb) hΓ
  let b' : V := internalSetFreeShiftTuple b
  let M : V := internalSetRel (1 : V) (internalSetFvar (0 : V)) (b' ‘ i)
  let Δ : V := insert (internalSetNeg M) (internalSetShiftSequent Γ)
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hM : IsInternalSetOpenFormula M :=
    isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, by simp, fresh_term, term_at hb' hi⟩
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hM.neg
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hΔNames : ∀ j ∈ n, internalSetNeg
      (internalSetSyntacticSubst (b' ‘ j) ((internalSetHFNameAssignment n c) ‘ j)) ∈ Δ := by
    intro j hj
    exact mem_insert.mpr (.inr (hShiftNames j hj))
  have hNameF : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst (term_at hb' hi)
  have hGuard := hΔNames i hi
  rw [internalSetHFNameAssignment_value hi] at hGuard
  have hName : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i)))
      (hΔ.insert hNameF) (by simp) (by simp [hGuard])
  have hMem : InternalSetTaitProvable T (insert M Δ) :=
    internalSetTaitProvable_closed (p := M) (hΔ.insert hM) (by simp) (by simp [Δ])
  have hMember := hCoverage.of_instances fresh_term (term_at hb' hi) hName hMem
  have hBody := hMembers.of_instance fresh_term hb' hΔ hΔNames hMember
  let P : V := internalSetSubst (ω : V) 0
    (internalSetBoundCons n (internalSetFvar (0 : V)) b') internalSetFreeIdentityMap p
  have hSwap : insert P Δ =
      insert (internalSetNeg M) (insert P (internalSetShiftSequent Γ)) := by
    ext q
    simp [Δ, or_left_comm]
  have hSigned : InternalSetTaitProvable T
      (insert (internalSetNeg M) (insert P (internalSetShiftSequent Γ))) := hSwap ▸ hBody
  have hOut := hSigned.imp_intro_context hM
  rw [internalSetSyntacticFree_substBody_of_closed hp hb]
  change InternalSetTaitProvable T
    (insert (internalSetOr
      (internalSetNRel (1 : V) (internalSetFvar (0 : V))
        (internalSetTermFreeShift (b ‘ i))) P) (internalSetShiftSequent Γ))
  rw [← internalSetFreeShiftTuple_value hb hi]
  simpa only [internalSetImp, internalSetNeg_rel, M] using hOut

/-- An actual name witness, the compiled body at its presentation, and
an actual signed membership diagram introduce the bounded existential.
No semantic witness is substituted for a native term. -/
theorem InternalSetNamedConsequences.membershipBex_hf {T n c p i d : V}
    (hi : i ∈ n) (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p)
    (hMember : InternalSetNameRel T (1 : V)
      (internalSetHFName d) (internalSetHFName (c ‘ i)))
    (hExists : InternalSetTaitProvable T ({internalSetExs (internalSetHFName d)} : V)) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c)
      (internalSetMembershipBex (internalSetBvar i) p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have ht : IsInternalSetTerm (∅ : V) n (internalSetBvar i) :=
    isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩
  have hSource := internalSetMembershipBex_source_formula ht hp
  intro b Γ hb hΓ hNames
  let R : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
    (internalSetMembershipBex (internalSetBvar i) p)
  let Θ : V := insert R Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg A) (internalSetShiftSequent Θ)
  let b' : V := internalSetFreeShiftTuple b
  have hR : IsInternalSetOpenFormula R :=
    (hSource.mono_free (empty_subset _)).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hA.neg
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hCons := internalSetBoundCons_mem_function hn hb' fresh_term
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    intro q hq
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hOldNames : ∀ j ∈ n, internalSetNeg
      (internalSetSyntacticSubst (b' ‘ j) ((internalSetHFNameAssignment n c) ‘ j)) ∈ Δ := by
    intro j hj
    exact hOldIncl _ (hShiftNames j hj)
  have hNewNames : ∀ j ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst
        ((internalSetBoundCons n (internalSetFvar (0 : V)) b') ‘ j)
        ((internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ j))
          ∈ Δ := by
    intro j hj
    rcases internalAssignmentIndex_cases hn hj with rfl | ⟨k, hk, rfl⟩
    · rw [internalSetBoundCons_zero hn hb' fresh_term,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Δ, A]
    · rw [internalSetBoundCons_succ hn hb' fresh_term hk,
        internalSetHFNameAssignment_rawPrepend_succ hn hk]
      have hOld := hOldNames k hk
      rw [internalSetHFNameAssignment_value hk] at hOld
      exact hOld
  have hPred := hBody (internalSetBoundCons n (internalSetFvar (0 : V)) b') Δ hCons hΔ hNewNames
  have hNameD : InternalSetTaitProvable T (insert A Δ) :=
    internalSetTaitProvable_closed (p := A) (hΔ.insert hA) (by simp) (by simp [Δ])
  have hNameCF : IsInternalSetOpenFormula
      (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst (term_at hb' hi)
  have hGuard := hOldNames i hi
  rw [internalSetHFNameAssignment_value hi] at hGuard
  have hNameC : InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i))) Δ) :=
    internalSetTaitProvable_closed
      (p := internalSetSyntacticSubst (b' ‘ i) (internalSetHFName (c ‘ i)))
      (hΔ.insert hNameCF) (by simp) (by simp [hGuard])
  have hMem := hMember.of_instances fresh_term (term_at hb' hi) hNameD hNameC
  have hPredInst : InternalSetTaitProvable T (insert
      (internalSetSyntacticSubst (internalSetFvar (0 : V))
        (internalSetSubstAt (ω : V) 0 b' internalSetFreeIdentityMap (1 : V) p)) Δ) := by
    rw [internalSetSyntacticSubst_substBody (hp.mono_free (empty_subset _)) hb' fresh_term]
    exact hPred
  have hBex := InternalSetTaitProvable.membershipBex_intro_context (term_at hb' hi)
    (internalSetSubstBody_formula hp hb') fresh_term hMem hPredInst
  have hShiftR : InternalSetTaitProvable T
      (insert (internalSetSyntacticShift R) Δ) := by
    change InternalSetTaitProvable T (insert (internalSetSyntacticShift
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap
        (internalSetMembershipBex (internalSetBvar i) p))) Δ)
    rw [internalSetSyntacticShift_subst_closed hSource hb,
      internalSetSubst_membershipBex ht hb' p, internalSetTermSubst_bvar]
    exact hBex
  have hPresent : internalSetSyntacticShift R ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩
    simp [Δ, hh]
  have hCase : InternalSetTaitProvable T Δ := hShiftR.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)
  have hExistsΘ := hExists.weaken
    (hΘ.insert (isInternalSetSequent_singleton_iff.mp hExists.sequent)) (by simp)
  apply hExistsΘ.exs_elim ((internalSetHFName_formula d).mono_free (empty_subset _)) hΘ
  rw [internalSetSyntacticFree_eq_subst_of_closed (internalSetHFName_formula d)]
  exact hCase
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFBoundedProofs -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem native_index_mem {n : ℕ} (i : Fin n) : ((i : ℕ) : V) ∈ (n : V) :=
  (mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩

private theorem setTerm_exists_bvar {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    ∃ i : Fin n, t = Semiterm.bvar i := by
  cases t with
  | bvar i => exact ⟨i, rfl⟩
  | fvar x => exact x.elim
  | func f _ => exact f.elim

private theorem raw_prepend_values {n : ℕ} (c d : V) :
    (fun i : Fin (n + 1) ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ ((i : ℕ) : V))) =
      (internalSetHFDecode d :> fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.val_zero, cast_zero_def, Matrix.cons_val_zero] using
      congrArg internalSetHFDecode (internalSetRawAssignmentPrepend_zero
        (d := d) (c := c) (ofNat_mem_ω n))
  · change internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ (succ ((j : ℕ) : V))) = _
    rw [internalSetRawAssignmentPrepend_succ (ofNat_mem_ω n) (native_index_mem j)]
    rfl

private theorem compile_bounded_aux {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ) :
    ∀ (ε : ξ → Empty) (c : V),
      V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V)))
        (Rew.rewriteMap ε ▹ φ) →
      InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
        (internalSetHFNameAssignment (n : V) c)
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) := by
  induction hφ with
  | verum => intro ε c _; exact .verum _ _ _
  | falsum => intro ε c hEval; exact False.elim hEval
  | rel r v =>
    intro ε c hEval
    exact internalSetZFNamedConsequences_hf_quantifierFree
      (.rel r (Rew.rewriteMap ε ∘ v)) c hEval
  | nrel r v =>
    intro ε c hEval
    exact internalSetZFNamedConsequences_hf_quantifierFree
      (.nrel r (Rew.rewriteMap ε ∘ v)) c hEval
  | and _ _ ihφ ihψ =>
    intro ε c hEval
    exact (ihφ ε c hEval.1).and (ihψ ε c hEval.2)
  | or _ _ ihφ ihψ =>
    intro ε c hEval
    rcases hEval with hEval | hEval
    · exact (ihφ ε c hEval).or_left (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
    · exact (ihψ ε c hEval).or_right (isInternalSetFormula_quoteSetSemisentence (∅ : V) _)
  | @ball n t φ _ ih =>
    intro ε c hEval
    rw [rew_membershipBall, Rew.q_rewriteMap] at hEval ⊢
    obtain ⟨i, hi⟩ := setTerm_exists_bvar (Rew.rewriteMap ε t)
    rw [hi] at hEval ⊢
    rw [eval_membershipBall] at hEval
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) :=
      isInternalSetFormula_quoteSetSemisentence (∅ : V) _
    rw [quoteSetSemisentence_membershipBall]
    apply InternalSetNamedConsequences.membershipBall_hf (native_index_mem i) hp
    · apply internalSetHFMemberConsequences_of_body hp
      intro d hd
      apply ih ε (internalSetRawAssignmentPrepend (n : V) d c)
      rw [raw_prepend_values]
      exact hEval (internalSetHFDecode d) hd
    · exact internalSetZF_hfMembersCoverage (c ‘ ((i : ℕ) : V))
  | @bex n t φ _ ih =>
    intro ε c hEval
    rw [rew_membershipBex, Rew.q_rewriteMap] at hEval ⊢
    obtain ⟨i, hi⟩ := setTerm_exists_bvar (Rew.rewriteMap ε t)
    rw [hi] at hEval ⊢
    rw [eval_membershipBex] at hEval
    obtain ⟨x, hx, hBody⟩ := hEval
    have hxHF : x ∈ cumulativeHierarchy (ω : V) :=
      (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _
        (internalSetHFDecode_mem_cumulativeHierarchy_omega _) x hx
    obtain ⟨d, _hd, hDecode⟩ :=
      exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hxHF
    have hMem : internalSetHFDecode d ∈ internalSetHFDecode (c ‘ ((i : ℕ) : V)) := by
      rw [hDecode]
      exact hx
    have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
        (SetSyntaxQuotation.quoteSetSemisentence (Rew.rewriteMap ε ▹ φ)) :=
      isInternalSetFormula_quoteSetSemisentence (∅ : V) _
    rw [quoteSetSemisentence_membershipBex]
    apply InternalSetNamedConsequences.membershipBex_hf (native_index_mem i) hp
    · apply ih ε (internalSetRawAssignmentPrepend (n : V) d c)
      rw [raw_prepend_values, hDecode]
      exact hBody
    · exact internalSetZFNameRel_hfName_mem hMem
    · exact internalSetZFProvable_hfName_exists d

/-- Truth of one fixed external membership-bounded formula compiles to
an actual signed native consequence at arbitrary raw HF presentations.
External induction is used only on the given external formula; native
rank induction handles the possibly nonstandard bounding presentations. -/
theorem internalSetZFNamedConsequences_hf_membershipBounded {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
  simpa only [Rew.rewriteMap_id, ReflectiveRewriting.id_app] using
    compile_bounded_aux hφ id c (by
      simpa only [Rew.rewriteMap_id, ReflectiveRewriting.id_app] using hEval)

/-- Falsehood of the fixed bounded formula gives its literal native
negative consequence, by external bounded negation and exact quotation. -/
theorem internalSetZFNamedConsequences_hf_membershipBounded_neg {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : ¬ V ⊧/(fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ)) := by
  change InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
    (internalSetHFNameAssignment (n : V) c)
    (internalSetNeg (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode Empty.elim φ))
  rw [internalSetNeg_quoteFormula]
  apply internalSetZFNamedConsequences_hf_membershipBounded hφ.neg c
  simpa using hEval

private theorem unary_instances {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    ∀ t, IsInternalSetTerm (ω : V) (0 : V) t →
      InternalSetTaitProvable (internalSetZFAxioms : V)
        (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
          ({internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)} : V)) := by
  let C : V := quoteInternalAssignment ({c} : V) ![c]
  have hC : C ‘ (0 : V) = c := by
    simpa only [C, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![c] (by simp : ∀ i : Fin 1, (![c] i) ∈ ({c} : V)) (0 : Fin 1)
  have he : (fun i : Fin 1 ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) =
      ![internalSetHFDecode c] := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [Fin.val_zero, cast_zero_def, hC, Matrix.cons_val_zero]
  have hNamed := internalSetZFNamedConsequences_hf_membershipBounded hφ C
    (by simpa only [he] using hEval)
  intro t ht
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t]
  let A : V := internalSetSyntacticSubst t (internalSetHFName c)
  let P : V := internalSetSyntacticSubst t (SetSyntaxQuotation.quoteSetSemisentence φ)
  let Γ : V := {internalSetNeg A}
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst ht
  have hP : IsInternalSetOpenFormula P :=
    ((isInternalSetFormula_quoteSetSemisentence (∅ :
      V) φ).mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hA.neg
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms, ht])).2
  have hB : b ‘ (0 : V) = t := by
    simpa only [b, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![t] (by simp [mem_internalSetTerms, ht]) (0 : Fin 1)
  have hNames : ∀ i ∈ (1 : V), internalSetNeg
      (internalSetSyntacticSubst (b ‘ i) ((internalSetHFNameAssignment (1 : V) C) ‘ i)) ∈ Γ := by
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    rw [hB, internalSetHFNameAssignment_value hi, hC]
    simp [Γ, A]
  have hProof := hNamed b Γ hb hΓ hNames
  rw [← internalSetSyntacticSubst_eq_quoteAssignment ht] at hProof
  exact hProof.weaken ((isInternalSetSequent_singleton_iff.mpr hP).insert hA.neg)
    (by intro q hq; simpa only [Γ, P, mem_insert, mem_singleton_iff, or_comm] using hq)

/-- A true fixed external bounded unary predicate at any decoded raw
presentation has an actual native proof of its named application. -/
theorem internalSetZFProvable_hfNamedApply_membershipBounded
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetHFNamedApply φ c) := by
  exact internalSetTaitProvable_apply_of_exists_instances
    (internalSetZFProvable_hfName_exists c) (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    (unary_instances hφ c hEval)
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Falsehood gives an actual native refutation of named application.
There is no unrestricted truth reflection, assumed proof conclusion,
or external standardness requirement on presentations or derivations. -/
theorem internalSetZFProvable_hfNamedApply_membershipBounded_neg
    {φ : Semisentence ℒₛₑₜ 1} (hφ : IsMembershipBounded φ) (c : V)
    (hEval : ¬ V ⊧/![internalSetHFDecode c] φ) :
    InternalSetZFProvable (internalSetNeg (internalSetHFNamedApply φ c)) := by
  apply internalSetTaitProvable_not_apply_of_instances (internalSetHFName_formula c)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
  · intro t ht
    have hNeg := unary_instances hφ.neg c (by simpa using hEval) t ht
    change InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
        (Singleton.singleton (internalSetSyntacticSubst t
          (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
            SetSyntaxQuotation.setRelCode Empty.elim (∼φ))))) at hNeg
    rw [← internalSetNeg_quoteFormula] at hNeg
    change InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst t (internalSetHFName c)))
        (Singleton.singleton (internalSetSyntacticSubst t
          (internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence φ))))) at hNeg
    rw [internalSetSyntacticSubst_neg t
      (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)] at hNeg
    exact hNeg
  · exact quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFBoundedInstances -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Apply the fixed external bounded compiler to actual positive HF-name
instances. Only the fixed external parameter vector is quoted; its raw
presentations, native term labels, side context and proof graphs may be
internally nonstandard. The native finite guard family is discharged by
cuts, without choosing a family of proof witnesses. -/
theorem internalSetZFProvable_hf_membershipBounded_instances {n : ℕ}
    {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (c b : Fin n → V)
    (hEval : V ⊧/(fun i ↦ internalSetHFDecode (c i)) φ)
    (hB : ∀ i, IsInternalSetTerm (ω : V) (0 : V) (b i))
    {Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b i) (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) b)
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence φ)) Γ) := by
  let C : V := quoteInternalAssignment (quoteInternalFiniteSet c Finset.univ) c
  have hc : ∀ i, c i ∈ quoteInternalFiniteSet c Finset.univ := by
    intro i
    exact mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hReads (i : Fin n) : C ‘ ((i : ℕ) : V) = c i :=
    quoteInternalAssignment_value c hc i
  have he : (fun i : Fin n ↦ internalSetHFDecode (C ‘ ((i : ℕ) : V))) =
      (fun i ↦ internalSetHFDecode (c i)) := by
    funext i
    rw [hReads]
  have hNC := internalSetZFNamedConsequences_hf_membershipBounded hφ C
    (by simpa only [he] using hEval)
  have hb : ∀ i, b i ∈ internalSetTerms (ω : V) (0 : V) := by
    intro i
    exact mem_internalSetTerms.mpr (hB i)
  apply hNC.of_instances (ofNat_mem_ω n)
    (fun _ hi ↦ internalSetHFNameAssignment_formula hi)
    (quoteInternalAssignment_valid b hb).2 hΓ
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  rw [internalSetHFNameAssignment_value hi,
    quoteInternalAssignment_value_fin b hb j, hReads]
  exact hNames j
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFExistentialWitnesses -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The external fixed-arity environment corresponding to native raw
prepend. Repeated or malformed presentations are not identified or
discarded; only their existing total decoded reads are used. -/
theorem internalSetHFDecode_rawPrepend_values {n : ℕ} (c d : V) :
    (fun i : Fin (n + 1) ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ ((i : ℕ) : V))) =
      (internalSetHFDecode d :> fun i : Fin n ↦ internalSetHFDecode (c ‘ ((i : ℕ) : V))) := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.val_zero, cast_zero_def, Matrix.cons_val_zero] using
      congrArg internalSetHFDecode (internalSetRawAssignmentPrepend_zero
        (d := d) (c := c) (ofNat_mem_ω n))
  · change internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ (succ ((j : ℕ) : V))) = _
    rw [internalSetRawAssignmentPrepend_succ (ofNat_mem_ω n)
      ((mem_natCast_iff_exists_fin n _).mpr ⟨j, rfl⟩)]
    rfl

/-- A real HF-name witness introduces an unrestricted existential.
The premise is an actual consequence proof, not a semantic assertion
about an arbitrary native body. Opening the witness shifts the entire
old context and every old term; the raw parameter reads are preserved
by the existing raw prepend rather than a typed-code filter. -/
theorem InternalSetNamedConsequences.exs_hf {T n c p d : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences T (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p)
    (hExists : InternalSetTaitProvable T ({internalSetExs (internalSetHFName d)} : V)) :
    InternalSetNamedConsequences T n (internalSetHFNameAssignment n c) (internalSetExs p) := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hSource : IsInternalSetFormula (∅ : V) n (internalSetExs p) :=
    isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩
  intro b Γ hb hΓ hNames
  let R : V := internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p)
  let Θ : V := insert R Γ
  let A : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg A) (internalSetShiftSequent Θ)
  let b' : V := internalSetFreeShiftTuple b
  have hR : IsInternalSetOpenFormula R :=
    (hSource.mono_free (empty_subset _)).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context hExists (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable T Δ
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hA.neg
  have hb' : b' ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
    internalSetFreeShiftTuple_mem_function hb
  have hCons := internalSetBoundCons_mem_function hn hb' fresh_term
  have hOldIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hShiftNames := internalSetShiftSequent_name_guards hb
    (fun j hj ↦ internalSetHFNameAssignment_formula (c := c) hj) hNames
  have hNewNames : ∀ j ∈ succ n, internalSetNeg
      (internalSetSyntacticSubst
        ((internalSetBoundCons n (internalSetFvar (0 : V)) b') ‘ j)
        ((internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) ‘ j))
          ∈ Δ := by
    intro j hj
    rcases internalAssignmentIndex_cases hn hj with rfl | ⟨k, hk, rfl⟩
    · rw [internalSetBoundCons_zero hn hb' fresh_term,
        internalSetHFNameAssignment_rawPrepend_zero hn]
      simp [Δ, A]
    · rw [internalSetBoundCons_succ hn hb' fresh_term hk,
        internalSetHFNameAssignment_rawPrepend_succ hn hk]
      have hOld := hShiftNames k hk
      rw [internalSetHFNameAssignment_value hk] at hOld
      exact hOldIncl _ hOld
  have hPred := hBody (internalSetBoundCons n (internalSetFvar (0 : V)) b') Δ hCons hΔ hNewNames
  have hIntro := InternalSetTaitProvable.exs_intro_subst (hp.mono_free (empty_subset _))
    hb' fresh_term hΔ hPred
  have hShiftR : InternalSetTaitProvable T (insert (internalSetSyntacticShift R) Δ) := by
    change InternalSetTaitProvable T (insert (internalSetSyntacticShift
      (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (internalSetExs p))) Δ)
    rw [internalSetSyntacticShift_subst_closed hSource hb]
    exact hIntro
  have hPresent : internalSetSyntacticShift R ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩
    exact mem_insert.mpr (.inr hh)
  exact hShiftR.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Concrete ZF supplies the actual name-existence premise. This may
be applied repeatedly, including when the body already has unrestricted
existential prefixes and is no longer membership-bounded. -/
theorem internalSetZFNamedConsequences_exs_hf {n c p d : V}
    (hp : IsInternalSetFormula (∅ : V) (succ n) p)
    (hBody : InternalSetNamedConsequences (internalSetZFAxioms : V) (succ n)
      (internalSetHFNameAssignment (succ n) (internalSetRawAssignmentPrepend n d c)) p) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) n
      (internalSetHFNameAssignment n c) (internalSetExs p) :=
  hBody.exs_hf hp (internalSetZFProvable_hfName_exists d)

/-- Turn arbitrary actual unary HF-named consequences into an actual
application. No boundedness, external decoding, uniqueness, or semantic
truth is assumed for the native predicate. -/
theorem InternalSetNamedConsequences.hf_apply {T c p : V}
    (h : InternalSetNamedConsequences T (1 : V) (internalSetHFNameAssignment (1 : V) c) p)
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (hExists : InternalSetTaitProvable T
      ({internalSetExs (internalSetHFName (c ‘ (0 : V)))} : V))
    (hRefl : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.refl ℒₛₑₜ) ∈ T)
    (hSymm : SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.symm ℒₛₑₜ) ∈ T)
    (hRel : ∀ r : Language.Set.Rel 2,
      SetSyntaxQuotation.quoteSetSentence (V := V) (Theory.Eq.relExt r) ∈ T) :
    InternalSetTaitProvable T
      ({internalSetApply (internalSetHFName (c ‘ (0 : V))) p} : V) := by
  apply internalSetTaitProvable_apply_of_exists_instances hExists (internalSetHFName_formula _) hp
    ?_ hRefl hSymm hRel
  intro t ht
  let b : V := quoteInternalAssignment (internalSetTerms (ω : V) (0 : V)) ![t]
  let A : V := internalSetSyntacticSubst t (internalSetHFName (c ‘ (0 : V)))
  let P : V := internalSetSyntacticSubst t p
  let Γ : V := {internalSetNeg A}
  have hA : IsInternalSetOpenFormula A :=
    ((internalSetHFName_formula _).mono_free (empty_subset _)).syntacticSubst ht
  have hP : IsInternalSetOpenFormula P :=
    (hp.mono_free (empty_subset _)).syntacticSubst ht
  have hΓ : IsInternalSetSequent Γ := isInternalSetSequent_singleton_iff.mpr hA.neg
  have hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
    (quoteInternalAssignment_valid ![t] (by simp [mem_internalSetTerms, ht])).2
  have hB : b ‘ (0 : V) = t := by
    simpa only [b, Fin.val_zero, SetSyntaxQuotation.natCode, cast_zero_def,
      Matrix.cons_val_zero] using
      quoteInternalAssignment_value ![t] (by simp [mem_internalSetTerms, ht]) (0 : Fin 1)
  have hNames : ∀ i ∈ (1 : V), internalSetNeg
      (internalSetSyntacticSubst (b ‘ i) ((internalSetHFNameAssignment (1 : V) c) ‘ i)) ∈ Γ := by
    intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    rw [hB, internalSetHFNameAssignment_value hi]
    simp [Γ, A]
  have hProof := h b Γ hb hΓ hNames
  rw [← internalSetSyntacticSubst_eq_quoteAssignment ht] at hProof
  exact hProof.weaken ((isInternalSetSequent_singleton_iff.mpr hP).insert hA.neg)
    (by intro q hq; simpa only [Γ, P, mem_insert, mem_singleton_iff, or_comm] using hq)

/-- Concrete ZF supplies the actual HF-name witness and equality
axioms for the terminal application rule, even for a nonquoted native
predicate containing arbitrary unrestricted existential prefixes. -/
theorem internalSetZFProvable_hfApply_of_namedConsequences {c p : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p)
    (h : InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) c) p) :
    InternalSetZFProvable (internalSetApply (internalSetHFName (c ‘ (0 : V))) p) :=
  h.hf_apply hp (internalSetZFProvable_hfName_exists _)
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))

/-- Fixed external syntax notation for the terminal rule. Its premise
is actual named consequence derivability, so bounded matrices may first
be extended by any separately introduced existential prefixes. -/
theorem internalSetZFProvable_hfNamedApply_of_namedConsequences
    {φ : Semisentence ℒₛₑₜ 1} {c : V}
    (h : InternalSetNamedConsequences (internalSetZFAxioms : V) (1 : V)
      (internalSetHFNameAssignment (1 : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence φ)) :
    InternalSetZFProvable (internalSetHFNamedApply φ (c ‘ (0 : V))) :=
  internalSetZFProvable_hfApply_of_namedConsequences
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) h

/-- A fixed external bounded matrix can be compiled at a chosen raw HF
witness and immediately generalized by one unrestricted existential.
Only this fixed matrix uses semantic evaluation; the preceding closure
and terminal rules manipulate actual native proofs. -/
theorem internalSetZFNamedConsequences_exs_hf_of_membershipBounded {n : ℕ}
    {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) (c d : V)
    (hEval : V ⊧/(fun i ↦ internalSetHFDecode
      ((internalSetRawAssignmentPrepend (n : V) d c) ‘ ((i.val : ℕ) : V))) φ) :
    InternalSetNamedConsequences (internalSetZFAxioms : V) (n : V)
      (internalSetHFNameAssignment (n : V) c)
      (SetSyntaxQuotation.quoteSetSemisentence (Semiformula.exs φ)) := by
  have hBody := internalSetZFNamedConsequences_hf_membershipBounded hφ
    (internalSetRawAssignmentPrepend (n : V) d c) hEval
  have hp : IsInternalSetFormula (∅ : V) (succ (n : V))
      (SetSyntaxQuotation.quoteSetSemisentence φ) := by
    simpa only [num_succ_def] using
      isInternalSetFormula_quoteSetSemisentence (∅ : V) φ
  apply internalSetZFNamedConsequences_exs_hf hp
  simpa only [num_succ_def] using hBody
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameConstructorRefinement -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem shift_name_instance {T a t Γ Δ : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ))
    (hΔ : IsInternalSetSequent Δ) (hIncl : internalSetShiftSequent Γ ⊆ Δ) :
    InternalSetTaitProvable T
      (insert (internalSetSyntacticSubst (internalSetTermFreeShift t) a) Δ) := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_subst_of_closed ha ht] at hs
  have hA := (ha.mono_free (empty_subset (ω : V))).syntacticSubst ht.termFreeShift
  exact hs.weaken (hΔ.insert hA) (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · simp
    · exact mem_insert.mpr (.inr (hIncl q hq)))

private theorem name_identity {T a t Γ : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hNeg : internalSetNeg (internalSetSyntacticSubst t a) ∈ Γ) :
    InternalSetTaitProvable T (insert (internalSetSyntacticSubst t a) Γ) :=
  internalSetTaitProvable_closed (p := internalSetSyntacticSubst t a)
    (hΓ.insert ((ha.mono_free (empty_subset _)).syntacticSubst ht))
    (by simp) (mem_insert.mpr (.inr hNeg))

/-- A decoded empty presentation refines the literal empty name by an
actual equality diagram and actual target-name witness. -/
theorem internalSetZFNameImp_hfName_empty {c : V}
    (hc : internalSetHFDecode c = ∅) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetEmptyName : V) := by
  have hEq := internalSetZFNameRel_hfName_eq
    (c := c) (d := (∅ : V)) (by simpa only [internalSetHFDecode_empty] using hc)
  have h := InternalSetNameImp.of_eq hEq (internalSetHFName_formula c)
    (internalSetHFName_formula (∅ : V)) (internalSetZFProvable_hfName_exists (∅ : V))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [internalSetHFName_empty] using h

/-- Positive successor-name refinement. A real HF child witness is
opened, the genuinely bounded successor graph is compiled at the two
actual HF-name instances, and the literal successor constructor is
introduced. The semantic equality is never used as a native term. -/
theorem internalSetZFNameImp_hfName_succName {c d a : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hDecode : internalSetHFDecode c = succ (internalSetHFDecode d))
    (hChild : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName d) a) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetSuccName a) := by
  apply InternalSetNameImp.of_context_rule (internalSetHFName_formula c) ha.succName
  intro t Γ ht hSource
  let R : V := internalSetSyntacticSubst t (internalSetSuccName a)
  let Θ : V := insert R Γ
  let D : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ : V := insert (internalSetNeg D) (internalSetShiftSequent Θ)
  have hΓ : IsInternalSetSequent Γ := hSource.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R :=
    (ha.succName.mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists d) (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ
  have hDf : IsInternalSetOpenFormula D :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ : IsInternalSetSequent Δ := hΘ.shift.insert hDf.neg
  have hDpos : InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Δ) :=
    name_identity (internalSetHFName_formula d) fresh_term hΔ (by simp [Δ, D])
  have hIncl : internalSetShiftSequent Γ ⊆ Δ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hCpos := shift_name_instance (internalSetHFName_formula c) ht hSource hΔ hIncl
  have hBounded : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetBoundedSuccGraph (internalSetTermFreeShift t)
        (internalSetFvar (0 : V))) Δ) := by
    apply internalSetZFProvable_hf_membershipBounded_instances
      boundedSuccessor_membershipBounded ![c, d]
      ![internalSetTermFreeShift t, internalSetFvar (0 : V)]
    · simp only [boundedSuccessor, eval_boundedInsertGraph_iff]
      change internalSetHFDecode c = insert (internalSetHFDecode d) (internalSetHFDecode d)
      exact hDecode
    · intro j
      exact Fin.cases ht.termFreeShift (fun k ↦
        Fin.cases fresh_term (fun l ↦ Fin.elim0 l) k) j
    · exact hΔ
    · intro j
      exact Fin.cases hCpos (fun k ↦
        Fin.cases hDpos (fun l ↦ Fin.elim0 l) k) j
  have hGraph := internalSetZFTaitProvable_succGraph_of_bounded ht.termFreeShift fresh_term hBounded
  have hOut := internalSetZFTaitProvable_succName_intro ha fresh_term ht.termFreeShift
    (hChild.of_instance fresh_term hDpos) hGraph
  have hPresent : internalSetSyntacticSubst (internalSetTermFreeShift t)
      (internalSetSuccName a) ∈ Δ := by
    have hh : internalSetSyntacticShift R ∈ internalSetShiftSequent Θ :=
      mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩
    rw [internalSetSyntacticShift_subst_of_closed ha.succName ht] at hh
    exact mem_insert.mpr (.inr hh)
  exact hOut.weaken hΔ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)

/-- Positive pair-name refinement opens two real HF witnesses and
uses the bounded ordered-pair graph only through its actual literal
compatibility proof. Both old source and target contexts are shifted
twice; the two child presentations need not be different. -/
theorem internalSetZFNameImp_hfName_pairName {c d e a b : V}
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a)
    (hb : IsInternalSetFormula (∅ : V) (1 : V) b)
    (hDecode : internalSetHFDecode c = ⟨internalSetHFDecode d, internalSetHFDecode e⟩ₖ)
    (hD : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName d) a)
    (hE : InternalSetNameImp (internalSetZFAxioms : V) (internalSetHFName e) b) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetPairName a b) := by
  apply InternalSetNameImp.of_context_rule (internalSetHFName_formula c) (ha.pairName hb)
  intro t Γ ht hSource
  let R : V := internalSetSyntacticSubst t (internalSetPairName a b)
  let Θ : V := insert R Γ
  let D : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName d)
  let Δ₁ : V := insert (internalSetNeg D) (internalSetShiftSequent Θ)
  let E : V := internalSetSyntacticSubst (internalSetFvar (0 : V)) (internalSetHFName e)
  let Δ₂ : V := insert (internalSetNeg E) (internalSetShiftSequent Δ₁)
  have hΓ : IsInternalSetSequent Γ := hSource.sequent.subset (by intro q hq; simp [hq])
  have hR : IsInternalSetOpenFormula R :=
    ((ha.pairName hb).mono_free (empty_subset (ω : V))).syntacticSubst ht
  have hΘ : IsInternalSetSequent Θ := hΓ.insert hR
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists d) (internalSetHFName_formula d) hΘ
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ₁
  have hDf : IsInternalSetOpenFormula D :=
    ((internalSetHFName_formula d).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ₁ : IsInternalSetSequent Δ₁ := hΘ.shift.insert hDf.neg
  have hDpos₁ : InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Δ₁) :=
    name_identity (internalSetHFName_formula d) fresh_term hΔ₁ (by simp [Δ₁, D])
  have hIncl₁ : internalSetShiftSequent Γ ⊆ Δ₁ := by
    have hΓΘ : Γ ⊆ Θ := by intro q hq; simp [Θ, hq]
    intro q hq
    exact mem_insert.mpr (.inr (internalSetShiftSequent_mono hΓΘ q hq))
  have hCpos₁ := shift_name_instance (internalSetHFName_formula c) ht hSource hΔ₁ hIncl₁
  apply InternalSetTaitProvable.exists_name_elim_context
    (internalSetZFProvable_hfName_exists e) (internalSetHFName_formula e) hΔ₁
  change InternalSetTaitProvable (internalSetZFAxioms : V) Δ₂
  have hEf : IsInternalSetOpenFormula E :=
    ((internalSetHFName_formula e).mono_free (empty_subset _)).syntacticSubst fresh_term
  have hΔ₂ : IsInternalSetSequent Δ₂ := hΔ₁.shift.insert hEf.neg
  have hIncl₂ : internalSetShiftSequent Δ₁ ⊆ Δ₂ := by
    intro q hq
    exact mem_insert.mpr (.inr hq)
  have hEpos : InternalSetTaitProvable (internalSetZFAxioms : V) (insert E Δ₂) :=
    name_identity (internalSetHFName_formula e) fresh_term hΔ₂ (by simp [Δ₂, E])
  have hDpos := shift_name_instance (internalSetHFName_formula d) fresh_term hDpos₁ hΔ₂ hIncl₂
  have hCpos := shift_name_instance (internalSetHFName_formula c) ht.termFreeShift hCpos₁ hΔ₂ hIncl₂
  have hBounded : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSubst (ω : V) 0
        (quoteInternalAssignment (internalSetTerms (ω : V) 0)
          ![internalSetTermFreeShift (internalSetTermFreeShift t),
            internalSetTermFreeShift (internalSetFvar (0 : V)), internalSetFvar (0 : V)])
        internalSetFreeIdentityMap (SetSyntaxQuotation.quoteSetSemisentence boundedKPair)) Δ₂) := by
    apply internalSetZFProvable_hf_membershipBounded_instances boundedKPair_membershipBounded
      ![c, d, e] ![internalSetTermFreeShift (internalSetTermFreeShift t),
        internalSetTermFreeShift (internalSetFvar (0 : V)), internalSetFvar (0 : V)]
    · rw [boundedKPair, eval_boundedKPairGraph_iff]
      exact hDecode
    · intro j
      exact Fin.cases ht.termFreeShift.termFreeShift (fun k ↦
        Fin.cases fresh_term.termFreeShift (fun l ↦
          Fin.cases fresh_term (fun m ↦ Fin.elim0 m) l) k) j
    · exact hΔ₂
    · intro j
      exact Fin.cases hCpos (fun k ↦
        Fin.cases hDpos (fun l ↦
          Fin.cases hEpos (fun m ↦ Fin.elim0 m) l) k) j
  have hGraph := InternalSetTaitProvable.pairGraph_of_bounded
    internalSetZFProvable_boundedPairCompatibility ht.termFreeShift.termFreeShift
    fresh_term.termFreeShift fresh_term hBounded
  have hOut := InternalSetTaitProvable.pairName_intro ha hb ht.termFreeShift.termFreeShift
    fresh_term.termFreeShift fresh_term (hD.of_instance fresh_term.termFreeShift hDpos)
    (hE.of_instance fresh_term hEpos) hGraph
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  have hPresent : internalSetSyntacticSubst
      (internalSetTermFreeShift (internalSetTermFreeShift t)) (internalSetPairName a b) ∈ Δ₂ := by
    have hr₁ : internalSetSyntacticShift R ∈ Δ₁ :=
      mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr ⟨R, by simp [Θ], rfl⟩))
    have hr₂ : internalSetSyntacticShift (internalSetSyntacticShift R) ∈ Δ₂ :=
      mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr ⟨_, hr₁, rfl⟩))
    change internalSetSyntacticShift (internalSetSyntacticShift
      (internalSetSyntacticSubst t (internalSetPairName a b))) ∈ Δ₂ at hr₂
    rw [internalSetSyntacticShift_subst_of_closed (ha.pairName hb) ht,
      internalSetSyntacticShift_subst_of_closed (ha.pairName hb) ht.termFreeShift] at hr₂
    exact hr₂
  exact hOut.weaken hΔ₂ (by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hPresent
    · exact hq)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFCodeNameRefinement -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Definable native omega induction, not an external enumeration of
natural-number leaves, supplies the positive HF-to-code-name bridge. -/
theorem internalSetZFNameImp_hfName_codeName_of_nat {n c : V}
    (hn : n ∈ (ω : V)) (hc : internalSetHFDecode c = n) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetCodeName n) := by
  have hAll : ∀ n ∈ (ω : V), ∀ c, internalSetHFDecode c = n →
      InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName n) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ c, internalSetHFDecode c = n →
        InternalSetNameImp (internalSetZFAxioms : V)
          (internalSetHFName c) (internalSetCodeName n)) (by zdef)
    · intro c hc
      change internalSetHFDecode c = ∅ at hc
      change InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName (∅ : V))
      rw [internalSetCodeName_empty]
      exact internalSetZFNameImp_hfName_empty hc
    · intro i hi ih c hc
      obtain ⟨d, _hd, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        (mem_cumulativeHierarchy_omega_of_mem_omega hi)
      rw [internalSetCodeName_succ hi]
      exact internalSetZFNameImp_hfName_succName (internalSetCodeName_formula i)
        (by rw [hDecode]; exact hc) (ih d hDecode)
  exact hAll n hn c hc

/-- A guarded, actual native proof refinement for every certified native
code tree and every raw HF presentation of that tree. Only the native
definable proof relation is used in rank induction. Neither tree nor
presentation is decoded as an external finite syntax expression. -/
theorem internalSetZFNameImp_hfName_codeName {p c : V}
    (hp : IsInternalSetCodeTree p) (hc : internalSetHFDecode c = p) :
    InternalSetNameImp (internalSetZFAxioms : V)
      (internalSetHFName c) (internalSetCodeName p) := by
  have hAll : ∀ c, internalSetHFDecode c = p →
      InternalSetNameImp (internalSetZFAxioms : V)
        (internalSetHFName c) (internalSetCodeName p) := by
    apply hp.induction
      (fun p ↦ ∀ c, internalSetHFDecode c = p →
        InternalSetNameImp (internalSetZFAxioms : V)
          (internalSetHFName c) (internalSetCodeName p)) (by zdef)
    · intro n hn c hc
      exact internalSetZFNameImp_hfName_codeName_of_nat hn hc
    · intro x y hx hy ihx ihy c hc
      obtain ⟨d, _hd, hD⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        hx.mem_cumulativeHierarchy_omega
      obtain ⟨e, _he, hE⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
        hy.mem_cumulativeHierarchy_omega
      rw [internalSetCodeName_kpair]
      exact internalSetZFNameImp_hfName_pairName (internalSetCodeName_formula x)
        (internalSetCodeName_formula y) (by rw [hD, hE]; exact hc)
        (ihx d hD) (ihy e hE)
  exact hAll c hc

theorem internalSetTaitNameImp_hfName_codeName {T p c : V}
    (hT : (internalSetZFAxioms : V) ⊆ T)
    (hp : IsInternalSetCodeTree p) (hc : internalSetHFDecode c = p) :
    InternalSetNameImp T (internalSetHFName c) (internalSetCodeName p) :=
  (internalSetZFNameImp_hfName_codeName hp hc).mono hT

/-- Truth of a fixed external membership-bounded unary predicate at a
certified native code tree yields an actual NamedApply proof using the
original CodeName, not an HF-name replacement or semantic surrogate. -/
theorem internalSetZFProvable_namedApply_membershipBounded {p : V}
    (hp : IsInternalSetCodeTree p) {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hEval : V ⊧/![p] φ) :
    InternalSetZFProvable (internalSetNamedApply φ p) := by
  obtain ⟨c, _hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    hp.mem_cumulativeHierarchy_omega
  have hHF := internalSetZFProvable_hfNamedApply_membershipBounded hφ c
    (by simpa only [hDecode] using hEval)
  have hInput : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetHFNamedApply φ c) ∅) := by
    simpa only [InternalSetZFProvable, insert_empty_eq] using hHF
  have hOut := internalSetTaitProvable_namedApply_of_hfNamedApply φ
    (internalSetZFNameImp_hfName_codeName hp hDecode) hInput
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.refl))
    (quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ Theory.IsEqAxiom.symm))
    (fun r ↦ quoteSetSentence_mem_internalSetZFAxioms
      (zf_mem_of_eq _ (Theory.IsEqAxiom.relExt (L := ℒₛₑₜ) r)))
  simpa only [InternalSetZFProvable, insert_empty_eq] using hOut

/-- In particular, the input may be arbitrary native formula syntax,
including internally nonstandard syntax; only its existing grammar
certificate is used to obtain the CodeTree guard. -/
theorem IsInternalSetFormula.namedApply_of_membershipBounded {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) {φ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hEval : V ⊧/![p] φ) :
    InternalSetZFProvable (internalSetNamedApply φ p) :=
  internalSetZFProvable_namedApply_membershipBounded hp.codeTree hφ hEval
end
end FFL.FirstOrder.SetTheory
