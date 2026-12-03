module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality
public import Mathlib.Tactic.FinCases

/-!
# Internal Formula Relativization and Guarded Tait Proofs

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetBoundedRankLabel -/

namespace FFL.FirstOrder.SetTheory
section

/-- A witness that rank(x)<a. Rows (y,b) label members of U by ordinals
below a. Every member of a labelled set has a strictly smaller label.
No powerset correctness or uniqueness of labels is part of the bounded test. -/
def boundedRankLabelWitness : Semisentence ℒₛₑₜ 4 :=
  IsOrdinal.dfn.subst ![#1] ⋏ (“x a U F. x ∈ U” ⋏
    (membershipBex #1 (boundedPairMemGraph #4 #1 #0) ⋏
    membershipBall #2 (membershipBall #2
      (boundedPairMemGraph #5 #1 #0 🡒 membershipBall #1
        (Semiformula.rel Language.Set.Rel.mem ![#0, #5] ⋏
          membershipBex #1 (boundedPairMemGraph #7 #1 #0))))))

theorem boundedRankLabelWitness_bounded : IsMembershipBounded boundedRankLabelWitness :=
  .and (isOrdinal_membershipBounded.subst _) (.and (.rel _ _)
    (.and (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)) (.ball _ (.ball _
      ((boundedPairMemGraph_membershipBounded _ _ _).imp (.ball _ (.and (.rel _ _)
        (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedRankLabelWitness (x a U F : V) :
    (V ⊧/![x, a, U, F] boundedRankLabelWitness) ↔
      IsOrdinal a ∧ x ∈ U ∧ (∃ b ∈ a, ⟨x, b⟩ₖ ∈ F) ∧
      ∀ y ∈ U, ∀ b ∈ a, ⟨y, b⟩ₖ ∈ F → ∀ w ∈ y, w ∈ U ∧ ∃ c ∈ b, ⟨w, c⟩ₖ ∈ F := by
  simp [boundedRankLabelWitness, Semiformula.eval_substs, rel_mem_iff]

theorem boundedRankLabelWitness_sound {x a U F : V} (h : V ⊧/![x, a, U,
  F] boundedRankLabelWitness) :
    rank x ∈ a := by
  obtain ⟨ha, hx, ⟨b, hb, hr⟩, hstep⟩ := (eval_boundedRankLabelWitness ..).mp h
  have hall : ∀ i : Ordinal V, i.val ∈ a → ∀ y ∈ U, ⟨y, i.val⟩ₖ ∈ F → y ⊆
    cumulativeHierarchy i.val := by
    apply transfinite_induction (P := fun i ↦ i ∈ a → ∀ y ∈ U, ⟨y, i⟩ₖ ∈ F → y ⊆
      cumulativeHierarchy i) (by zdef)
    intro i ih hi y hy hyi w hw
    obtain ⟨hwU, c, hc, hwc⟩ := hstep y hy i.val hi hyi w hw
    have co := i.ordinal.of_mem hc
    have hs := ih ⟨c, co⟩ (Ordinal.lt_def.mpr hc) (ha.transitive _ hi _ hc) w hwU hwc
    have hl := rank_le_of_subset_cumulativeHierarchy co hs
    let := rank_isOrdinal w
    let := co
    apply (mem_cumulativeHierarchy_iff_rank_lt i.ordinal).mpr
    rcases IsOrdinal.subset_iff.mp hl with he|hm
    · rwa [he]
    · exact i.ordinal.transitive _ hc _ hm
  let := ha.of_mem hb
  let := rank_isOrdinal x
  have hs := rank_le_of_subset_cumulativeHierarchy (ha.of_mem hb) (hall ⟨b,
    ha.of_mem hb⟩ hb x hx hr)
  rcases IsOrdinal.subset_iff.mp hs with he|hm
  · rwa [he]
  · exact ha.transitive _ hb _ hm

/-- For an internal finite ordinal bound even the witnesses are HF; a
bounded-proof compiler may therefore name them inside an actual proof. -/
theorem exists_hf_boundedRankLabelWitness {x a : V} (ha : a ∈ (ω : V)) (hx : rank x ∈ a) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ F ∈ cumulativeHierarchy (ω : V),
      V ⊧/![x, a, U, F] boundedRankLabelWitness := by
  let U := cumulativeHierarchy a
  let F : V := {z ∈ U ×ˢ a ; kpair.π₂ z = rank (kpair.π₁ z)}
  have ho := IsOrdinal.nat ha
  have hU := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega ha
  have hrow (y b : V) : ⟨y, b⟩ₖ ∈ F ↔ (y ∈ U ∧ b ∈ a) ∧ b = rank y := by simp [F]
  refine ⟨U, hU, F, isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hU
      (mem_cumulativeHierarchy_omega_of_mem_omega ha)) sep_subset, ?_⟩
  have hxU : x ∈ U := (mem_cumulativeHierarchy_iff_rank_lt ho).mpr hx
  refine (eval_boundedRankLabelWitness ..).mpr ⟨ho, hxU, ⟨_, hx, (hrow ..).mpr ⟨⟨hxU, hx⟩, rfl⟩⟩,
    ?_⟩
  intro y hy b hb h w hw
  have hwU := (cumulativeHierarchy_isTransitive ho).transitive y hy w hw
  obtain ⟨_, rfl⟩ := (hrow ..).mp h
  exact ⟨hwU, rank w, rank_lt_of_mem hw, (hrow ..).mpr ⟨⟨hwU,
    rank_mem_of_mem_cumulativeHierarchy ho hwU⟩, rfl⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaRelativization -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
open Classical in
private theorem relativize_if {k : ℕ} {P : (Fin k → V) → Prop}
    {f g : (Fin k → V) → V} (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f) (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ (fun w ↦ if P w then f w else g w) := by
  have h := ((Language.Definable.retraction hP Fin.succ).and hf).or
    ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply h.of_iff
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases hp : P (w ·.succ) <;> simp [hp]

open Classical in
/-- The parameter is the code of the guard on bound variable zero. Under a
new binder this is always the newest variable, independently of nesting depth. -/
noncomputable def internalSetRelativizeStep (G p h : V) : V :=
  if kpair.π₁ p = (4 : V) then
    internalSetAnd (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr (h ‘ (kpair.π₁ (kpair.π₂ p))) (h ‘ (kpair.π₂ (kpair.π₂ p))) else
  if kpair.π₁ p = (6 : V) then
    internalSetAll (internalSetOr (internalSetNeg G) (h ‘ (kpair.π₂ p))) else
  if kpair.π₁ p = (7 : V) then
    internalSetExs (internalSetAnd G (h ‘ (kpair.π₂ p))) else p

instance internalSetRelativizeStep.definable : ℒₛₑₜ-function₃[V] internalSetRelativizeStep := by
  unfold internalSetRelativizeStep
  apply relativize_if (by zdef) (by zdef)
  apply relativize_if (by zdef) (by zdef)
  apply relativize_if (by zdef) (by zdef)
  apply relativize_if (by zdef) (by zdef) (by zdef)

/-- Relativization of arbitrary native NNF formula codes to a unary predicate.
The recursion is internal to ZF, including for nonstandard formula depths. -/
noncomputable def internalSetRelativize (G p : V) : V :=
  rankRecursion (internalSetRelativizeStep G) (by zdef) p

instance internalSetRelativize.definable : ℒₛₑₜ-function₂[V] internalSetRelativize :=
  rankRecursion_parameter_definable internalSetRelativizeStep internalSetRelativizeStep.definable

private noncomputable def relativizeHistory (G p : V) : V :=
  classFunctionRestriction (internalSetRelativize G) (by zdef) (cumulativeHierarchy (rank p))

private theorem relativize_eq (G p : V) :
    internalSetRelativize G p = internalSetRelativizeStep G p (relativizeHistory G p) :=
  rankRecursion_eq (internalSetRelativizeStep G) (by zdef) p

private theorem relativizeHistory_value {G p c : V} (hc : rank c ∈ rank p) :
    (relativizeHistory G p) ‘ c = internalSetRelativize G c :=
  rankRecursion_history_value (internalSetRelativizeStep G) (by zdef) hc

@[simp] theorem internalSetRelativize_rel (G r t u : V) :
    internalSetRelativize G (internalSetRel r t u) = internalSetRel r t u := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetRel]

@[simp] theorem internalSetRelativize_nrel (G r t u : V) :
    internalSetRelativize G (internalSetNRel r t u) = internalSetNRel r t u := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetNRel]

@[simp] theorem internalSetRelativize_verum (G : V) :
    internalSetRelativize G internalSetVerum = internalSetVerum := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetVerum]

@[simp] theorem internalSetRelativize_falsum (G : V) :
    internalSetRelativize G internalSetFalsum = internalSetFalsum := by
  rw [relativize_eq]; simp [internalSetRelativizeStep, internalSetFalsum]

@[simp] theorem internalSetRelativize_and (G p q : V) :
    internalSetRelativize G (internalSetAnd p q) =
      internalSetAnd (internalSetRelativize G p) (internalSetRelativize G q) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetAnd p q) h =
    internalSetAnd (h ‘ p) (h ‘ q) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetAnd]
  rw [h, relativizeHistory_value (rank_lt_internalSetAnd_left p q),
    relativizeHistory_value (rank_lt_internalSetAnd_right p q)]

@[simp] theorem internalSetRelativize_or (G p q : V) :
    internalSetRelativize G (internalSetOr p q) =
      internalSetOr (internalSetRelativize G p) (internalSetRelativize G q) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetOr p q) h =
    internalSetOr (h ‘ p) (h ‘ q) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetOr]
  rw [h, relativizeHistory_value (rank_lt_internalSetOr_left p q),
    relativizeHistory_value (rank_lt_internalSetOr_right p q)]

@[simp] theorem internalSetRelativize_all (G p : V) :
    internalSetRelativize G (internalSetAll p) =
      internalSetAll (internalSetOr (internalSetNeg G) (internalSetRelativize G p)) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetAll p) h =
    internalSetAll (internalSetOr (internalSetNeg G) (h ‘ p)) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetAll]
  rw [h, relativizeHistory_value (rank_lt_internalSetAll p)]

@[simp] theorem internalSetRelativize_exs (G p : V) :
    internalSetRelativize G (internalSetExs p) =
      internalSetExs (internalSetAnd G (internalSetRelativize G p)) := by
  rw [relativize_eq]
  have h : ∀ h : V, internalSetRelativizeStep G (internalSetExs p) h =
    internalSetExs (internalSetAnd G (h ‘ p)) :=
    fun _ ↦ by simp [internalSetRelativizeStep, internalSetExs]
  rw [h, relativizeHistory_value (rank_lt_internalSetExs p)]

private theorem term_context_weaken {X n m t : V} (ht : IsInternalSetTerm X n t)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) : IsInternalSetTerm X m t := by
  refine ⟨hm, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hle _ hi, rfl⟩
  · exact Or.inr ⟨i, hi, rfl⟩

/-- Adding unused slots after the bound variables does not change the raw
code. In particular a unary guard on variable zero can be reused under
arbitrarily many enclosing quantifiers without shifting that variable. -/
theorem IsInternalSetFormula.mono_bound {X n m p : V} (hp : IsInternalSetFormula X n p)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) : IsInternalSetFormula X m p := by
  have hLift {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hab : a ⊆ b) :
      succ a ⊆ succ b := by
    let := IsOrdinal.nat ha
    let := IsOrdinal.nat hb
    rcases IsOrdinal.subset_iff.mp hab with rfl | h
    · exact subset_refl _
    · exact subset_trans (Ordinal.subset_succ_iff.mpr h) (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))
  suffices ∀ m ∈ (ω : V), n ⊆ m → IsInternalSetFormula X m p from this m hm hle
  refine IsInternalSetFormula.induction
    (fun n p ↦ ∀ m ∈ (ω : V), n ⊆ m → IsInternalSetFormula X m p) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ _ _ _ hr ht hu _ hm h
    exact isInternalSetFormula_rel_iff.mpr ⟨hm, hr, term_context_weaken ht hm h,
      term_context_weaken hu hm h⟩
  · intro _ _ _ _ _ hr ht hu _ hm h
    exact isInternalSetFormula_nrel_iff.mpr ⟨hm, hr, term_context_weaken ht hm h,
      term_context_weaken hu hm h⟩
  · intro _ _ _ hm _
    exact isInternalSetFormula_verum_iff.mpr hm
  · intro _ _ _ hm _
    exact isInternalSetFormula_falsum_iff.mpr hm
  · intro _ _ _ _ _ ha hb m hm h
    exact isInternalSetFormula_and_iff.mpr ⟨ha m hm h, hb m hm h⟩
  · intro _ _ _ _ _ ha hb m hm h
    exact isInternalSetFormula_or_iff.mpr ⟨ha m hm h, hb m hm h⟩
  · intro _ _ hn _ ih m hm h
    exact isInternalSetFormula_all_iff.mpr ⟨hm, ih (succ m) (ω_succ_closed hm) (hLift hn hm h)⟩
  · intro _ _ hn _ ih m hm h
    exact isInternalSetFormula_exs_iff.mpr ⟨hm, ih (succ m) (ω_succ_closed hm) (hLift hn hm h)⟩

/-- The relativizer preserves the native grammar in every context. -/
theorem IsInternalSetFormula.relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula X (1 : V) G) : IsInternalSetFormula X n (internalSetRelativize G
      p) := by
  have hG' {k : V} (hk : k ∈ (ω : V)) : IsInternalSetFormula X (succ k) G := by
    let := IsOrdinal.nat hk
    apply hG.mono_bound (ω_succ_closed hk)
    intro a ha
    have ha0 : a = (∅ : V) := by simpa only [one_def, zero_def, mem_singleton_iff] using ha
    exact ha0 ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩
  refine IsInternalSetFormula.induction
    (fun n p ↦ IsInternalSetFormula X n (internalSetRelativize G p)) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro _ _ _ _ hn hr ht hu
    rw [internalSetRelativize_rel, isInternalSetFormula_rel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro _ _ _ _ hn hr ht hu
    rw [internalSetRelativize_nrel, isInternalSetFormula_nrel_iff]
    exact ⟨hn, hr, ht, hu⟩
  · intro _ hn
    simpa only [internalSetRelativize_verum, isInternalSetFormula_verum_iff] using hn
  · intro _ hn
    simpa only [internalSetRelativize_falsum, isInternalSetFormula_falsum_iff] using hn
  · intro _ _ _ _ _ ih jh
    simpa only [internalSetRelativize_and, isInternalSetFormula_and_iff] using And.intro ih jh
  · intro _ _ _ _ _ ih jh
    simpa only [internalSetRelativize_or, isInternalSetFormula_or_iff] using And.intro ih jh
  · intro _ _ hn _ ih
    rw [internalSetRelativize_all, isInternalSetFormula_all_iff, isInternalSetFormula_or_iff]
    exact ⟨hn, (hG' hn).neg, ih⟩
  · intro _ _ hn _ ih
    rw [internalSetRelativize_exs, isInternalSetFormula_exs_iff, isInternalSetFormula_and_iff]
    exact ⟨hn, hG' hn, ih⟩

/-- Relativization respects the syntactic dual used in the Tait rules. -/
theorem internalSetRelativize_neg {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula X (1 : V) G) :
    internalSetRelativize G (internalSetNeg p) = internalSetNeg (internalSetRelativize G p) := by
  refine IsInternalSetFormula.induction
    (fun _ p ↦ internalSetRelativize G (internalSetNeg p) =
      internalSetNeg (internalSetRelativize G p))
    (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intros; simp
  · intros; simp
  · intros; simp
  · intros; simp
  · intro _ _ _ _ _ ih jh; simp only [internalSetNeg_and, internalSetRelativize_or,
    internalSetRelativize_and, ih, jh]
  · intro _ _ _ _ _ ih jh; simp only [internalSetNeg_or, internalSetRelativize_and,
    internalSetRelativize_or, ih, jh]
  · intro _ _ _ _ ih; simp only [internalSetNeg_all, internalSetRelativize_all,
    internalSetRelativize_exs,
      internalSetNeg_or, internalSetNeg_neg hG, ih]
  · intro _ _ _ _ ih; simp only [internalSetNeg_exs, internalSetRelativize_exs,
    internalSetRelativize_all,
      internalSetNeg_and, ih]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace SetSyntaxQuotation
variable {L : Language} {ξ : Type*}

/-- Quotation records the variable index, not the size of its ambient context. -/
theorem quoteTerm_castLE (F : ∀ k, L.Func k → V) (C : ξ → V) {n m : ℕ}
    (t : Semiterm L ξ n) (h : n ≤ m) :
    quoteTerm F C (Rew.castLE h t) = quoteTerm F C t := by
  induction t with
  | bvar i => rfl
  | fvar x => rfl
  | func f v ih => simp only [Rew.func, quoteTerm_func, Function.comp_apply, ih]

/-- Context widening is also invisible in formula codes, including below binders. -/
theorem quoteFormula_castLE (F : ∀ k, L.Func k → V) (R : ∀ k, L.Rel k → V)
    (C : ξ → V) {n m : ℕ} (p : Semiformula L ξ n) (h : n ≤ m) :
    quoteFormula F R C (Rew.castLE h ▹ p) = quoteFormula F R C p := by
  induction p generalizing m with
  | rel r v => simp only [Semiformula.rew_rel, quoteFormula_rel, quoteTerm_castLE]
  | nrel r v => simp only [Semiformula.rew_nrel, quoteFormula_nrel, quoteTerm_castLE]
  | verum => rfl
  | falsum => rfl
  | and p q ih jh =>
    change ⟨_, ⟨quoteFormula F R C (Rew.castLE h ▹ p), quoteFormula F R C (Rew.castLE h ▹ q)⟩ₖ⟩ₖ = _
    rw [ih, jh]; rfl
  | or p q ih jh =>
    change ⟨_, ⟨quoteFormula F R C (Rew.castLE h ▹ p), quoteFormula F R C (Rew.castLE h ▹ q)⟩ₖ⟩ₖ = _
    rw [ih, jh]; rfl
  | all p ih =>
    change ⟨_, quoteFormula F R C ((Rew.castLE h).q ▹ p)⟩ₖ = _
    rw [Rew.q_castLE, ih]; rfl
  | exs p ih =>
    change ⟨_, quoteFormula F R C ((Rew.castLE h).q ▹ p)⟩ₖ = _
    rw [Rew.q_castLE, ih]; rfl

end SetSyntaxQuotation

/-- Inserting a unary guard at any fresh quantifier preserves its raw code:
the sole external argument remains the newest bound variable (index zero). -/
theorem quoteSetSemisentence_unaryGuard (g : Semisentence ℒₛₑₜ 1) (n : ℕ) :
    SetSyntaxQuotation.quoteSetSemisentence (V := V)
      (g.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (n + 1))]) =
      SetSyntaxQuotation.quoteSetSemisentence g := by
  have h : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have e : Rew.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (n + 1))] = Rew.castLE h := by
    ext i
    · exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    · cases i
  change SetSyntaxQuotation.quoteSetSemisentence (Rew.subst _ ▹ g) = _
  rw [e]
  exact SetSyntaxQuotation.quoteFormula_castLE _ _ _ g h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLogicalDepthSkeleton -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
open SetSyntaxQuotation

def InternalSetLogicalLeaf (p : V) : Prop :=
  p = internalSetVerum ∨ p = internalSetFalsum ∨
    ∃ r t u, p = internalSetRel r t u ∨ p = internalSetNRel r t u

/-- Bound on logical depth only. Neither a term payload nor a free-name
index is charged a level. This shape predicate is used alongside grammar,
not as a substitute for validating native variables and relation tags. -/
def InternalSetLogicalDepthLE : ℕ → V → Prop
  | 0, p => InternalSetLogicalLeaf p
  | d+1, p => InternalSetLogicalLeaf p ∨
      (∃ a b, (p = internalSetAnd a b ∨ p = internalSetOr a b) ∧
        InternalSetLogicalDepthLE d a ∧ InternalSetLogicalDepthLE d b) ∨
      (∃ a, (p = internalSetAll a ∨ p = internalSetExs a) ∧ InternalSetLogicalDepthLE d a)

def InternalSetLogicalLeaf.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  !internalSetVerum.dfn p ∨ !internalSetFalsum.dfn p ∨
    ∃ r t u, !internalSetRel.dfn p r t u ∨ !internalSetNRel.dfn p r t u”

/-- Each standard depth gives a fixed unary formula of set theory. -/
def InternalSetLogicalDepthLE.dfn : ℕ → Semisentence ℒₛₑₜ 1
  | 0 => InternalSetLogicalLeaf.dfn
  | d+1 => f“p. !InternalSetLogicalLeaf.dfn p ∨
      (∃ a b, (!internalSetAnd.dfn p a b ∨ !internalSetOr.dfn p a b) ∧
        !(InternalSetLogicalDepthLE.dfn d) a ∧ !(InternalSetLogicalDepthLE.dfn d) b) ∨
      (∃ a, (!internalSetAll.dfn p a ∨ !internalSetExs.dfn p a) ∧
        !(InternalSetLogicalDepthLE.dfn d) a)”

instance InternalSetLogicalLeaf.defined : ℒₛₑₜ-predicate[V] InternalSetLogicalLeaf via
  InternalSetLogicalLeaf.dfn :=
  ⟨fun v ↦ by simp [InternalSetLogicalLeaf.dfn, InternalSetLogicalLeaf]⟩

instance InternalSetLogicalDepthLE.defined (d : ℕ) :
    ℒₛₑₜ-predicate[V] (InternalSetLogicalDepthLE d) via (InternalSetLogicalDepthLE.dfn d) := by
  induction d with
  | zero => exact InternalSetLogicalLeaf.defined (V := V)
  | succ d ih =>
    let := ih
    exact ⟨fun v ↦ by simp [InternalSetLogicalDepthLE.dfn, InternalSetLogicalDepthLE]⟩

private abbrev NameList (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :=
  List {x : V // x ∈ (ω : V)}

private def CoversNames (c : ℕ → V) (s : NameList V) : Prop :=
  ∀ x ∈ s, ∃ i, c i = x.val

private theorem CoversNames.parts {c : ℕ → V} {s t : NameList V} (h : CoversNames c (s ++ t)) :
    CoversNames c s ∧ CoversNames c t :=
  ⟨fun x hx ↦ h x (List.mem_append_left _ hx), fun x hx ↦ h x (List.mem_append_right _ hx)⟩

private theorem term_skeleton {n : ℕ} {t : V} (ht : IsInternalSetTerm (ω : V) (n : V) t) :
    ∃ s : NameList V, ∀ c : ℕ → V, CoversNames c s →
      ∃ u : SyntacticSemiterm ℒₛₑₜ n, t = quoteTerm setFuncCode c u := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n _).mp hi
    exact ⟨[], fun _ _ ↦ ⟨.bvar j, rfl⟩⟩
  · refine ⟨[⟨i, hi⟩], ?_⟩
    intro c hc
    obtain ⟨j, hj⟩ := hc ⟨i, hi⟩ (List.mem_singleton_self _)
    exact ⟨.fvar j, congrArg internalSetFvar hj.symm⟩

private def HasSkeleton (n : ℕ) (p : V) : Prop :=
  ∃ s : NameList V, ∀ c : ℕ → V, CoversNames c s →
    ∃ φ : Semiproposition ℒₛₑₜ n, p = quoteFormula setFuncCode setRelCode c φ

private theorem rel_skeleton {r : V} (hr : r ∈ (2 : V)) :
    ∃ R : (ℒₛₑₜ).Rel 2, r = setRelCode 2 R := by
  obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 2 _).mp hr
  fin_cases i
  · exact ⟨.eq, rfl⟩
  · exact ⟨.mem, rfl⟩

private theorem leaf_skeleton {n : ℕ} {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hl : InternalSetLogicalLeaf p) : HasSkeleton n p := by
  rcases hl with rfl | rfl | ⟨r, t, u, rfl | rfl⟩
  · exact ⟨[], fun _ _ ↦ ⟨⊤, rfl⟩⟩
  · exact ⟨[], fun _ _ ↦ ⟨⊥, rfl⟩⟩
  · obtain ⟨_, hr, ht, hu⟩ := isInternalSetFormula_rel_iff.mp hp
    obtain ⟨R, rfl⟩ := rel_skeleton hr
    obtain ⟨s, hs⟩ := term_skeleton ht
    obtain ⟨t', ht'⟩ := term_skeleton hu
    refine ⟨s ++ t', ?_⟩
    intro c hc
    obtain ⟨x, rfl⟩ := hs c hc.parts.1
    obtain ⟨y, rfl⟩ := ht' c hc.parts.2
    exact ⟨.rel R ![x, y], rfl⟩
  · obtain ⟨_, hr, ht, hu⟩ := isInternalSetFormula_nrel_iff.mp hp
    obtain ⟨R, rfl⟩ := rel_skeleton hr
    obtain ⟨s, hs⟩ := term_skeleton ht
    obtain ⟨t', ht'⟩ := term_skeleton hu
    refine ⟨s ++ t', ?_⟩
    intro c hc
    obtain ⟨x, rfl⟩ := hs c hc.parts.1
    obtain ⟨y, rfl⟩ := ht' c hc.parts.2
    exact ⟨.nrel R ![x, y], rfl⟩

private theorem depth_skeleton (d n : ℕ) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hd : InternalSetLogicalDepthLE d p) : HasSkeleton n p := by
  induction d generalizing n p with
  | zero => exact leaf_skeleton hp hd
  | succ d ih =>
    rcases hd with hl | ⟨a, b, hab, ha, hb⟩ | ⟨a, ha', ha⟩
    · exact leaf_skeleton hp hl
    · rcases hab with rfl | rfl
      · obtain ⟨s, hs⟩ := ih n (isInternalSetFormula_and_iff.mp hp).1 ha
        obtain ⟨t, ht⟩ := ih n (isInternalSetFormula_and_iff.mp hp).2 hb
        refine ⟨s ++ t, ?_⟩
        intro c hc
        obtain ⟨φ, rfl⟩ := hs c hc.parts.1
        obtain ⟨ψ, rfl⟩ := ht c hc.parts.2
        exact ⟨φ ⋏ ψ, rfl⟩
      · obtain ⟨s, hs⟩ := ih n (isInternalSetFormula_or_iff.mp hp).1 ha
        obtain ⟨t, ht⟩ := ih n (isInternalSetFormula_or_iff.mp hp).2 hb
        refine ⟨s ++ t, ?_⟩
        intro c hc
        obtain ⟨φ, rfl⟩ := hs c hc.parts.1
        obtain ⟨ψ, rfl⟩ := ht c hc.parts.2
        exact ⟨φ ⋎ ψ, rfl⟩
    · rcases ha' with rfl | rfl
      · obtain ⟨s, hs⟩ :=
        ih (n+1) (by simpa only [num_succ_def] using (isInternalSetFormula_all_iff.mp hp).2) ha
        refine ⟨s, fun c hc ↦ ?_⟩
        obtain ⟨φ, rfl⟩ := hs c hc
        exact ⟨∀¹ φ, rfl⟩
      · obtain ⟨s, hs⟩ :=
        ih (n+1) (by simpa only [num_succ_def] using (isInternalSetFormula_exs_iff.mp hp).2) ha
        refine ⟨s, fun c hc ↦ ?_⟩
        obtain ⟨φ, rfl⟩ := hs c hc
        exact ⟨∃¹ φ, rfl⟩

/-- A fixed standard depth of connectives suffices; none of the free names
has to be standard. A single map of names works for the entire formula,
including both children of every binary connective. -/
theorem InternalSetLogicalDepthLE.exists_quoteFormulaWithNames {d n : ℕ} {p : V}
    (hd : InternalSetLogicalDepthLE d p) (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ c : ℕ → V, (∀ i, c i ∈ (ω : V)) ∧ ∃ φ : Semiproposition ℒₛₑₜ n,
      p = quoteFormula setFuncCode setRelCode c φ := by
  obtain ⟨s, hs⟩ := depth_skeleton d n hp hd
  let name (i : ℕ) : {x : V // x ∈ (ω : V)} := s[i]?.getD ⟨0, zero_mem_ω⟩
  refine ⟨fun i ↦ (name i).val, fun i ↦ (name i).property, hs _ ?_⟩
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  exact ⟨i, by simp [name, hi]⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetParameterReindexing -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed formula shape with arbitrary native parameter indices is a literal
substitution instance of the standard quotation. Every entry of the instantiating
tuple names a parameter in j. Gaps below fvSup are filled by an occurring name;
in the parameter-free case there are no slots to fill. -/
theorem exists_internalSetTerms_reindex (φ : Proposition ℒₛₑₜ) (c : ℕ → V) {j : V}
    (hj : j ∈ (ω : V))
    (hc : IsInternalSetFormula j (0 : V) (quoteFormula setFuncCode setRelCode c φ)) :
    ∃ b ∈ internalSetTerms (ω : V) (0 : V) ^ (φ.fvSup : V),
      (∀ i ∈ (φ.fvSup : V), ∃ o ∈ j, b ‘ i = internalSetFvar o) ∧
      internalSetSubst (ω : V) 0 ∅ b (quoteFormula setFuncCode setRelCode natCode φ) =
        quoteFormula setFuncCode setRelCode c φ := by
  classical
  have hOcc := (isInternalSetFormula_quoteFormula_iff c j φ).mp hc
  have pick (i : Fin φ.fvSup) : ∃ t ∈ φ.freeVariables, (i.val ∈ φ.freeVariables → t = i.val) := by
    by_cases hi : i.val ∈ φ.freeVariables
    · exact ⟨i.val, hi, fun _ ↦ rfl⟩
    · have hn : φ.freeVariables.Nonempty := by
        by_contra h
        have he := Finset.not_nonempty_iff_eq_empty.mp h
        have hz : φ.fvSup = 0 := by simp [Semiformula.fvSup, he]
        exact (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)) hz
      obtain ⟨t, ht⟩ := hn
      exact ⟨t, ht, fun h ↦ (hi h).elim⟩
  let d (i : Fin φ.fvSup) : V := c (pick i).choose
  have hd (i : Fin φ.fvSup) : d i ∈ j := hOcc _ (pick i).choose_spec.1
  let t (i : Fin φ.fvSup) := internalSetFvar (d i)
  let B := internalSetTerms (ω : V) (0 : V)
  have ht (i : Fin φ.fvSup) : t i ∈ B := mem_internalSetTerms.mpr
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, IsOrdinal.ω.transitive j hj _ (hd i)⟩)
  let b := quoteInternalAssignment B t
  have hb := (quoteInternalAssignment_valid t ht).2
  refine ⟨b, hb, ?_, ?_⟩
  · intro i hi
    obtain ⟨l, rfl⟩ := (mem_natCast_iff_exists_fin φ.fvSup i).mp hi
    exact ⟨d l, hd l, quoteInternalAssignment_value t ht l⟩
  · have hR : IsInternalSetRewQuotationOn φ.freeVariables (φ.fvSup : V) (ω : V) 0
        natCode c (Rew.id : SyntacticRew ℒₛₑₜ 0 0) ∅ b := by
      refine ⟨fun x hx ↦ (natCode_mem_iff x φ.fvSup).mpr (Semiformula.lt_fvSup_of_fvar? hx),
        (IsInternalAssignment.empty B).2, hb, fun i ↦ i.elim0, ?_⟩
      intro x hx
      let i : Fin φ.fvSup := ⟨x, Semiformula.lt_fvSup_of_fvar? hx⟩
      have hi : (pick i).choose = x := (pick i).choose_spec.2 hx
      exact (quoteInternalAssignment_value t ht i).trans
        (show internalSetFvar (c (pick i).choose) =
          internalSetFvar (c x) from congrArg _ (congrArg c hi))
    simpa only [ReflectiveRewriting.id_app] using
      internalSetSubst_quoteFormula_on natCode c Rew.id zero_mem_ω hR φ (fun _ h ↦ h)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitFiniteSupport -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A rule reads its theory only at formulas occurring in its conclusion. -/
theorem IsInternalSetTaitRule.of_axioms_on_sequent {T U H Γ : V}
    (h : IsInternalSetTaitRule T H Γ) (hU : ∀ p ∈ Γ, p ∈ T → p ∈ U) :
    IsInternalSetTaitRule U H Γ := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with hId | hAx | hOther
  · exact Or.inl hId
  · obtain ⟨p, hp, hpT⟩ := hAx
    exact Or.inr (Or.inl ⟨p, hp, hU p hp hpT⟩)
  · exact Or.inr (Or.inr hOther)

/-- The same derivation is valid after discarding all axioms that never
occur in its sequents. Its length need only be internally finite. -/
theorem IsInternalSetTaitDerivation.restrict_axioms {T d : V}
    (hd : IsInternalSetTaitDerivation T d) :
    IsInternalSetTaitDerivation (T ∩ ⋃ˢ range d) d := by
  let := hd.isFunction
  refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
  apply (hd.step hi).of_axioms_on_sequent
  intro p hp hpT
  exact mem_inter_iff.mpr ⟨hpT, mem_sUnion_iff.mpr
    ⟨d ‘ i, value_mem_range (IsFunction.mem_function d) hi, hp⟩⟩

theorem IsInternalSetTaitDerivation.finite_axiom_support {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : IsFinite (T ∩ ⋃ˢ range d) := by
  refine IsFinite.of_subset ?_ (fun _ hp ↦ (mem_inter_iff.mp hp).2)
  apply (hd.isFunction.range_isFinite (IsFinite.of_mem_ω hd.domain_mem_omega)).sUnion
  exact fun Γ hΓ ↦ (hd.sequents hΓ).1

/-- Finitary character of the native proof calculus, including in
ω-nonstandard models. No enumeration or choice of axiom witnesses is needed. -/
theorem internalSetTaitProvable_iff_exists_finite_subtheory {T Γ : V} :
    InternalSetTaitProvable T Γ ↔
      ∃ F : V, F ⊆ T ∧ IsFinite F ∧ InternalSetTaitProvable F Γ := by
  constructor
  · rintro ⟨d, hd, hΓ⟩
    exact ⟨T ∩ ⋃ˢ range d, fun _ hp ↦ (mem_inter_iff.mp hp).1,
      hd.finite_axiom_support, d, hd.restrict_axioms, hΓ⟩
  · rintro ⟨F, hFT, _, hF⟩
    exact hF.mono hFT

theorem internalSetTaitConsistent_iff_finite_subtheories {T : V} :
    InternalSetTaitConsistent T ↔
      ∀ F : V, F ⊆ T → IsFinite F → InternalSetTaitConsistent F := by
  refine ⟨fun h _ hFT _ ↦ h.anti hFT, ?_⟩
  intro h hp
  obtain ⟨F, hFT, hfin, hpF⟩ := internalSetTaitProvable_iff_exists_finite_subtheory.mp hp
  exact h F hFT hfin hpF

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitGuardedQuantifiers -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Package two entries of a one-sided sequent into one disjunction. -/
theorem InternalSetTaitProvable.or_pack_context {T Γ p q : V}
    (h : InternalSetTaitProvable T (insert p (insert q Γ))) :
    InternalSetTaitProvable T (insert (internalSetOr p q) Γ) := by
  have hΓ := h.sequent.subset (Δ := Γ) (by intro x hx; simp [hx])
  have hp := h.sequent.2 p (by simp)
  have hq := h.sequent.2 q (by simp)
  have hΔ := hΓ.insert (isInternalSetFormula_or_iff.mpr ⟨hp, hq⟩)
  apply InternalSetTaitProvable.or_rule (p := p) (q := q) (hΓ := hΔ) (hpq := by simp)
  apply h.weaken ((hΔ.insert hq).insert hp)
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · simp
  · rcases mem_insert.mp hx with rfl | hx
    · simp
    · simp [hx]

/-- Introduce a relativized universal quantifier. The eigenvariable zero
is guarded separately, while the whole old context shifts, including its
old free-variable guards. No closedness assumption on that context is needed. -/
theorem InternalSetTaitProvable.guarded_all_intro_context {T Γ G p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
        (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))) :
    InternalSetTaitProvable T (insert (internalSetAll (internalSetOr (internalSetNeg G) p)) Γ) := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  apply InternalSetTaitProvable.all_intro_context
    (isInternalSetFormula_or_iff.mpr ⟨hG'.neg, hp⟩) hΓ
  have heq : internalSetSyntacticFree (internalSetOr (internalSetNeg G) p) =
      internalSetOr (internalSetSyntacticFree (internalSetNeg G)) (internalSetSyntacticFree p) :=
    internalSetSubstAt_or zero_mem_ω
  rw [heq, internalSetSyntacticFree_neg hG', internalSetSyntacticFree_eq_subst_of_closed hG]
  exact h.or_pack_context

/-- Introduce a relativized existential when the witness belongs to the
relativizing predicate under the current side assumptions. -/
theorem InternalSetTaitProvable.guarded_exs_intro_context {T Γ G p t : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hg : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t G) Γ))
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs (internalSetAnd G p)) Γ) := by
  apply InternalSetTaitProvable.exs_intro_context (isInternalSetFormula_and_iff.mpr ⟨hG, hp⟩) ht hΓ
  have heq : internalSetSyntacticSubst t (internalSetAnd G p) =
      internalSetAnd (internalSetSyntacticSubst t G) (internalSetSyntacticSubst t p) :=
    internalSetSubstAt_and zero_mem_ω
  rw [heq]
  exact hg.and_intro_context h

/-- In particular, a negative side guard for the witness term supplies
the extra premise by the identity rule, not by assuming the guard is a theorem. -/
theorem InternalSetTaitProvable.guarded_exs_intro_of_guard_mem {T Γ G p t : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) (hΓ : IsInternalSetSequent Γ)
    (hg : internalSetNeg (internalSetSyntacticSubst t G) ∈ Γ)
    (h : InternalSetTaitProvable T (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetTaitProvable T (insert (internalSetExs (internalSetAnd G p)) Γ) := by
  apply guarded_exs_intro_context hG hp ht hΓ ?_ h
  exact internalSetTaitProvable_closed (p := internalSetSyntacticSubst t G)
    (hΓ.insert (hG.syntacticSubst ht)) (by simp) (mem_insert.mpr (Or.inr hg))

/-- Discharge an unused fresh variable's domain assumption as soon as the
interpreted domain is provably nonempty. Iteration can clear a finite
initial segment of auxiliary guards from a translated refutation. -/
theorem InternalSetTaitProvable.discharge_fresh_guard {T Γ G : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hne : InternalSetTaitProvable T ({internalSetExs G} : V))
    (h : InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
        (internalSetShiftSequent Γ))) :
    InternalSetTaitProvable T Γ := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hNeg : InternalSetTaitProvable T (insert (internalSetNeg (internalSetExs G)) Γ) := by
    rw [internalSetNeg_exs]
    apply InternalSetTaitProvable.all_intro_context hG'.neg hΓ
    rw [internalSetSyntacticFree_neg hG', internalSetSyntacticFree_eq_subst_of_closed hG]
    exact h
  have hExs := isInternalSetSequent_singleton_iff.mp hne.sequent
  exact (hne.weaken (hΓ.insert hExs) (by simp)).cut hNeg hΓ hExs

/-- A fresh domain assumption at zero, with all previous free names shifted. -/
noncomputable def internalSetFreshGuard (G Γ : V) : V :=
  insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar (0 : V)) G))
    (internalSetShiftSequent Γ)

instance internalSetFreshGuard.definable : ℒₛₑₜ-function₂[V] internalSetFreshGuard := by
  unfold internalSetFreshGuard
  zdef

/-- The graph of contexts with successively more domain assumptions. Its
domain is the native ω, not the metatheory's natural numbers. -/
noncomputable def internalSetGuardContexts (G Γ : V) : V :=
  omegaClassIteration (internalSetFreshGuard G) (by zdef) Γ

theorem internalSetGuardContexts_spec (G Γ : V) :
    IsOmegaClassIteration (internalSetFreshGuard G) Γ (internalSetGuardContexts G Γ) :=
  omegaClassIteration_spec _ _ _

/-- Discharge every auxiliary guard in a native finite context, even if
its length is nonstandard. In particular this works with Γ the empty sequent. -/
theorem InternalSetTaitProvable.discharge_guard_contexts {T Γ G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hne : InternalSetTaitProvable T ({internalSetExs G} : V))
    (hn : n ∈ (ω : V)) (h : InternalSetTaitProvable T ((internalSetGuardContexts G Γ) ‘ n)) :
    InternalSetTaitProvable T Γ := by
  let D := internalSetGuardContexts G Γ
  have hD := internalSetGuardContexts_spec G Γ
  have h0 : D ‘ (0 : V) = Γ := hD.2.2.1
  have hs (k : V) (hk : k ∈ (ω : V)) : D ‘ (succ k) = internalSetFreshGuard G (D ‘ k) :=
    hD.2.2.2 k hk
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hall : ∀ k ∈ (ω : V), IsInternalSetSequent (D ‘ k) ∧
      (InternalSetTaitProvable T (D ‘ k) → InternalSetTaitProvable T Γ) := by
    apply naturalNumber_induction (P := fun k ↦ IsInternalSetSequent (D ‘ k) ∧
      (InternalSetTaitProvable T (D ‘ k) → InternalSetTaitProvable T Γ)) (by zdef)
    · rw [h0]
      exact ⟨hΓ, id⟩
    · intro k hk ih
      rw [hs k hk]
      refine ⟨ih.1.shift.insert ((hG.mono_free (empty_subset _)).syntacticSubst ht).neg, ?_⟩
      exact fun h' ↦ ih.2 (discharge_fresh_guard hG ih.1 hne h')
  exact (hall n hn).2 h

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitProofInterpretation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A definable property preserved by the native rules holds at every line of a
native proof.  The induction is over the model's own natural numbers. -/
theorem IsInternalSetTaitDerivation.induction_at {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hRule : ∀ {H Γ : V}, IsInternalSetTaitRule T H Γ → (∀ Δ ∈ H, P Δ) → P Γ) :
    ∀ i ∈ domain d, P (d ‘ i) := by
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n → P (d ‘ i) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → P (d ‘ i))
      (by zdef)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _ ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · apply hRule (hd.step hi)
        intro Δ hΔ
        obtain ⟨j, hj⟩ := mem_range_iff.mp hΔ
        obtain ⟨hjD, hjN⟩ := kpair_mem_restrict_iff.mp hj
        exact (value_eq_of_kpair_mem hd.isFunction.mem_function hjD) ▸
          ih j (mem_domain_of_kpair_mem hjD) hjN
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

/-- To transfer a native proof it suffices to simulate each rule, allowing a
proof (not necessarily a single rule) in the target for its translated conclusion. -/
theorem InternalSetTaitProvable.translate {T U Γ : V} (h : InternalSetTaitProvable T Γ)
    (τ : V → V) (hτ : ℒₛₑₜ-function₁[V] τ)
    (hRule : ∀ {H Δ : V}, IsInternalSetTaitRule T H Δ →
      (∀ Ψ ∈ H, InternalSetTaitProvable U (τ Ψ)) → InternalSetTaitProvable U (τ Δ)) :
    InternalSetTaitProvable U (τ Γ) := by
  obtain ⟨d, hd, hΓ⟩ := h
  obtain ⟨i, hiΓ⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.isFunction.mem_function hiΓ) ▸
    hd.induction_at (fun Δ ↦ InternalSetTaitProvable U (τ Δ)) (by zdef)
      hRule i (mem_domain_of_kpair_mem hiΓ)

/-- An interpretation that sends the empty sequent to the empty sequent
transfers consistency in the reverse direction. -/
theorem InternalSetTaitConsistent.of_translation {T U : V} (h : InternalSetTaitConsistent U)
    (τ : V → V) (hτ : ℒₛₑₜ-function₁[V] τ) (hEmpty : τ ∅ = ∅)
    (hRule : ∀ {H Δ : V}, IsInternalSetTaitRule T H Δ →
      (∀ Ψ ∈ H, InternalSetTaitProvable U (τ Ψ)) → InternalSetTaitProvable U (τ Δ)) :
    InternalSetTaitConsistent T := by
  intro hp
  exact h (hEmpty ▸ hp.translate τ hτ hRule)

/-- A proof of each usable source axiom suffices to replay a source rule in the
target theory. Malformed codes in a theory cannot occur in an axiom leaf. -/
theorem IsInternalSetTaitRule.provable_of_axioms_provable {T U H Γ : V}
    (h : IsInternalSetTaitRule T H Γ)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V))
    (ih : ∀ Δ ∈ H, InternalSetTaitProvable U Δ) : InternalSetTaitProvable U Γ := by
  obtain ⟨hΓ, h⟩ := h
  rcases h with ⟨p, hp, hn⟩ | ⟨p, hp, hpT⟩ | hTop | ⟨p, q, hpq, hp, hq⟩ |
    ⟨p, q, hpq, h⟩ | ⟨p, hp, h⟩ | ⟨p, t, hp, ht, h⟩ | ⟨Δ, hΔ, hSub⟩ |
    ⟨Δ, hΔ, _, rfl⟩ | ⟨p, hp, h, hn⟩
  · exact internalSetTaitProvable_closed hΓ hp hn
  · exact (hAx p hpT (hΓ.2 p hp)).weaken hΓ (fun _ hy ↦ (mem_singleton_iff.mp hy) ▸ hp)
  · exact internalSetTaitProvable_verum hΓ hTop
  · exact (ih _ hp).and_rule (ih _ hq) hΓ hpq
  · exact (ih _ h).or_rule hΓ hpq
  · exact (ih _ h).all_rule hΓ hp
  · exact (ih _ h).exs_rule hΓ hp ht
  · exact (ih _ hΔ).weaken hΓ hSub
  · exact (ih _ hΔ).shift
  · exact (ih _ h).cut (ih _ hn) hΓ hp

/-- Native substitution of proofs for axioms, including nonstandard proof
lengths and nonstandard instances of any axiom schemas in the source. -/
theorem InternalSetTaitProvable.of_axioms_provable {T U Γ : V} (h : InternalSetTaitProvable T Γ)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V)) :
    InternalSetTaitProvable U Γ :=
  h.translate (fun Δ ↦ Δ) (by zdef) (fun hr ih ↦ hr.provable_of_axioms_provable hAx ih)

theorem InternalSetTaitConsistent.of_axioms_provable {T U : V} (h : InternalSetTaitConsistent U)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p → InternalSetTaitProvable U ({p} : V)) :
    InternalSetTaitConsistent T :=
  fun hp ↦ h (hp.of_axioms_provable hAx)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizationDefinitions -/

namespace FFL.FirstOrder.SetTheory
section

/-- The graph of the single relativization step. The fallback returns the
input (also on malformed codes), exactly as the total native operation does. -/
def internalSetRelativizeStep.dfn : Semisentence ℒₛₑₜ 4 := f“y G p h.
  ∃ t a z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z4 ∧ !internalSetAnd.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z5 ∧ !internalSetOr.dfn y
        (!value.dfn h (!kpair.π₁.dfn a)) (!value.dfn h (!kpair.π₂.dfn a))) ∨
      (t = z6 ∧ !internalSetAll.dfn y (!internalSetOr.dfn (!internalSetNeg.dfn G) (!value.dfn h
        a))) ∨
      (t = z7 ∧ !internalSetExs.dfn y (!internalSetAnd.dfn G (!value.dfn h a))) ∨
      (t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ y = p))”

/-- One parameter-free set-language formula defines the translation in
every ZF model. The guard and the formula being translated are inputs. -/
def internalSetRelativize.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalSetRelativizeStep.dfn

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetRelativizeStep.defined :
    ℒₛₑₜ-function₃[V] internalSetRelativizeStep via internalSetRelativizeStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  unfold internalSetRelativizeStep
  dsimp only
  split_ifs <;> simp_all [internalSetRelativizeStep.dfn]

instance internalSetRelativize.defined :
    ℒₛₑₜ-function₂[V] internalSetRelativize via internalSetRelativize.dfn := by
  unfold internalSetRelativize internalSetRelativize.dfn
  infer_instance

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizationEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem term_bound_prefix {X n m t ε v w : V} (ht : IsInternalSetTerm X n t)
    (hm : m ∈ (ω : V)) (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) :
    IsInternalSetTerm X m t ∧ internalSetTermValue ε v t = internalSetTermValue ε w t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨⟨hm, Or.inl ⟨i, hle i hi, rfl⟩⟩, by simp only [internalSetTermValue_bvar, hAgree i hi]⟩
  · exact ⟨⟨hm, Or.inr ⟨i, hi, rfl⟩⟩, by simp only [internalSetTermValue_fvar]⟩

private theorem assignment_lift_inclusion {n m : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hle : n ⊆ m) :
    succ n ⊆ succ m := by
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat hm
  rcases IsOrdinal.subset_iff.mp hle with rfl | h
  · exact subset_refl _
  · exact subset_trans (Ordinal.subset_succ_iff.mpr h) (fun _ hi ↦ mem_succ_iff.mpr (.inr hi))

private theorem assignment_prepend_agree {A n m v w a : V}
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w)
    (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) (ha : a ∈ A) :
    ∀ i ∈ succ n, (assignmentPrepend A n a v) ‘ i = (assignmentPrepend A m a w) ‘ i := by
  intro i hi
  rcases internalAssignmentIndex_cases hv.1 hi with rfl | ⟨j, hj, rfl⟩
  · rw [assignmentPrepend_zero hv ha, assignmentPrepend_zero hw ha]
  · rw [assignmentPrepend_succ hv ha hj, assignmentPrepend_succ hw ha (hle _ hj), hAgree j hj]

/-- Adding unused slots to a native bound assignment preserves evaluation,
even if the original context and formula have nonstandard internal length. -/
theorem internalSetEval_of_bound_prefix {A X ε n m p v w : V} (hp : IsInternalSetFormula X n p)
    (hv : IsInternalAssignment A n v) (hw : IsInternalAssignment A m w)
    (hle : n ⊆ m) (hAgree : ∀ i ∈ n, v ‘ i = w ‘ i) :
    InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p := by
  suffices ∀ m v w : V, IsInternalAssignment A n v → IsInternalAssignment A m w →
      n ⊆ m → (∀ i ∈ n, v ‘ i = w ‘ i) →
        (InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p) from
    this m v w hv hw hle hAgree
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ m v w : V,
    IsInternalAssignment A n v → IsInternalAssignment A m w → n ⊆ m →
      (∀ i ∈ n, v ‘ i = w ‘ i) → (InternalSetEval A X ε v p ↔ InternalSetEval A X ε w p))
    (by
      iterate 3 apply Language.Definable.all
      iterate 4 (apply Language.Definable.imp; · zdef)
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 1) (.projection 4)
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (.projection 4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu m v w hv hw hle h
    obtain ⟨ht', het⟩ := term_bound_prefix (ε := ε) ht hw.1 hle h
    obtain ⟨hu', heu⟩ := term_bound_prefix (ε := ε) hu hw.1 hle h
    rw [internalSetEval_rel hv hr ht hu, internalSetEval_rel hw hr ht' hu']
    unfold InternalSetAtomicTruth
    rw [het, heu]
  · intro n r t u _ hr ht hu m v w hv hw hle h
    obtain ⟨ht', het⟩ := term_bound_prefix (ε := ε) ht hw.1 hle h
    obtain ⟨hu', heu⟩ := term_bound_prefix (ε := ε) hu hw.1 hle h
    rw [internalSetEval_nrel hv hr ht hu, internalSetEval_nrel hw hr ht' hu']
    unfold InternalSetAtomicTruth
    rw [het, heu]
  · intro n _ m v w hv hw _ _
    exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hw)
  · intro n _ m v w _ _ _ _
    simp only [internalSetEval_falsum]
  · intro n p q hp hq ih jh m v w hv hw hle h
    rw [internalSetEval_and hv hp hq,
      internalSetEval_and hw (hp.mono_bound hw.1 hle) (hq.mono_bound hw.1 hle),
      ih _ _ _ hv hw hle h, jh _ _ _ hv hw hle h]
  · intro n p q hp hq ih jh m v w hv hw hle h
    rw [internalSetEval_or hv hp hq,
      internalSetEval_or hw (hp.mono_bound hw.1 hle) (hq.mono_bound hw.1 hle),
      ih _ _ _ hv hw hle h, jh _ _ _ hv hw hle h]
  · intro n p hn hp ih m v w hv hw hle h
    have hle' := assignment_lift_inclusion hn hw.1 hle
    rw [internalSetEval_all hv hp, internalSetEval_all hw (hp.mono_bound (ω_succ_closed hw.1) hle')]
    exact forall_congr' (fun a ↦ forall_congr' (fun ha ↦ ih _ _ _ (hv.prepend ha)
      (hw.prepend ha) hle' (assignment_prepend_agree hv hw hle h ha)))
  · intro n p hn hp ih m v w hv hw hle h
    have hle' := assignment_lift_inclusion hn hw.1 hle
    rw [internalSetEval_exs hv hp, internalSetEval_exs hw (hp.mono_bound (ω_succ_closed hw.1) hle')]
    exact exists_congr (fun a ↦ and_congr_right (fun ha ↦ ih _ _ _ (hv.prepend ha)
      (hw.prepend ha) hle' (assignment_prepend_agree hv hw hle h ha)))

private theorem unary_bound_inclusion {n : V} (hn : n ∈ (ω : V)) : (1 : V) ⊆ succ n := by
  let := IsOrdinal.nat hn
  intro a ha
  have h0 : a = (∅ : V) := by simpa only [one_def, zero_def, mem_singleton_iff] using ha
  exact h0 ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩

/-- A unary guard at an arbitrary binder depends on the new value, not on
the other slots of the current assignment. -/
theorem internalSetEval_unaryGuard_iff {A X ε n G v a : V}
    (hG : IsInternalSetFormula X (1 : V) G) (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    InternalSetEval A X ε (assignmentPrepend A n a v) G ↔ InternalSetUnaryTruth A X ε G a := by
  let v0 := IsInternalAssignment.empty A
  symm
  apply internalSetEval_of_bound_prefix hG (v0.prepend ha) (hv.prepend ha) (unary_bound_inclusion
    hv.1)
  intro i hi
  have h0 : i = (0 : V) := by simpa only [zero_def, one_def, mem_singleton_iff] using hi
  rw [h0, assignmentPrepend_zero v0 ha, assignmentPrepend_zero hv ha]

/-- Native semantic correctness of the guarded translation. The carrier
on the right is the actual set cut out by the guard in A. Both the
formula and the guard may be nonstandard; no uniform predicate for
truth in a proper class is used. -/
theorem internalSetEval_relativize_iff {A X ε n p G v : V}
    (hp : IsInternalSetFormula X n p) (hG : IsInternalSetFormula X (1 : V) G)
    (hv : IsInternalAssignment (internalSetDefinedSubset A X ε G) n v) :
    InternalSetEval A X ε v (internalSetRelativize G p) ↔
      InternalSetEval (internalSetDefinedSubset A X ε G) X ε v p := by
  classical
  let B := internalSetDefinedSubset A X ε G
  have hBA : B ⊆ A := internalSetDefinedSubset_subset _ _ _ _
  have up {n v : V} (h : IsInternalAssignment B n v) : IsInternalAssignment A n v :=
    ⟨h.1, mem_function_of_mem_function_of_subset h.2 hBA⟩
  have guard {n v a : V} (h : IsInternalAssignment A n v) (ha : a ∈ A) :
      InternalSetEval A X ε (assignmentPrepend A n a v) G ↔ a ∈ B := by
    rw [internalSetEval_unaryGuard_iff hG h ha]
    exact ⟨fun h ↦ mem_internalSetDefinedSubset.mpr ⟨ha, h⟩, fun h ↦
      (mem_internalSetDefinedSubset.mp h).2⟩
  have gh {n : V} (hn : n ∈ (ω : V)) : IsInternalSetFormula X (succ n) G :=
    hG.mono_bound (ω_succ_closed hn) (unary_bound_inclusion hn)
  suffices ∀ v : V, IsInternalAssignment B n v →
    (InternalSetEval A X ε v (internalSetRelativize G p) ↔
      InternalSetEval B X ε v p) from this v hv
  refine IsInternalSetFormula.induction (fun n p ↦ ∀ v : V, IsInternalAssignment B n v →
    (InternalSetEval A X ε v (internalSetRelativize G p) ↔ InternalSetEval B X ε v p))
    (by
      apply Language.Definable.all
      apply Language.Definable.imp
      · zdef
      apply Language.Definable.biconditional
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const A) (.const X) (.const ε)
          (.projection 0) (Language.DefinableFunction₂.comp (F :=
            internalSetRelativize) (.const G) (.projection 2))
      · exact Language.DefinableRel₅.comp (P := InternalSetEval) (.const B) (.const X) (.const ε)
          (.projection 0) (.projection 2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _ hr ht hu v hv
    rw [internalSetRelativize_rel, internalSetEval_rel (up hv) hr ht hu,
      internalSetEval_rel hv hr ht hu]
  · intro n r t u _ hr ht hu v hv
    rw [internalSetRelativize_nrel, internalSetEval_nrel (up hv) hr ht hu,
      internalSetEval_nrel hv hr ht hu]
  · intro _ _ v hv
    rw [internalSetRelativize_verum]
    exact iff_of_true (internalSetEval_verum (up hv)) (internalSetEval_verum hv)
  · intro _ _ _ _
    simp only [internalSetRelativize_falsum, internalSetEval_falsum]
  · intro n p q hp hq ih jh v hv
    rw [internalSetRelativize_and,
      internalSetEval_and (up hv) (hp.relativize hG) (hq.relativize hG),
      internalSetEval_and hv hp hq, ih v hv, jh v hv]
  · intro n p q hp hq ih jh v hv
    rw [internalSetRelativize_or, internalSetEval_or (up hv) (hp.relativize hG) (hq.relativize hG),
      internalSetEval_or hv hp hq, ih v hv, jh v hv]
  · intro n p hn hp ih v hv
    have hR := hp.relativize hG
    have hGU := gh hn
    rw [internalSetRelativize_all,
      internalSetEval_all (up hv) (isInternalSetFormula_or_iff.mpr ⟨hGU.neg, hR⟩),
      internalSetEval_all hv hp]
    constructor
    · intro h a ha
      have haA := hBA a ha
      have hres := h a haA
      rw [internalSetEval_or ((up hv).prepend haA) hGU.neg hR,
        internalSetEval_neg ((up hv).prepend haA) hGU, guard (up hv) haA] at hres
      apply (ih _ (hv.prepend ha)).mp
      rw [assignmentPrepend_eq_of_carrier_subset hBA hv ha]
      exact hres.resolve_left (not_not_intro ha)
    · intro h a ha
      rw [internalSetEval_or ((up hv).prepend ha) hGU.neg hR,
        internalSetEval_neg ((up hv).prepend ha) hGU, guard (up hv) ha]
      by_cases hB : a ∈ B
      · right
        rw [← assignmentPrepend_eq_of_carrier_subset hBA hv hB]
        exact (ih _ (hv.prepend hB)).mpr (h a hB)
      · exact Or.inl hB
  · intro n p hn hp ih v hv
    have hR := hp.relativize hG
    have hGU := gh hn
    rw [internalSetRelativize_exs,
      internalSetEval_exs (up hv) (isInternalSetFormula_and_iff.mpr ⟨hGU, hR⟩),
      internalSetEval_exs hv hp]
    constructor
    · rintro ⟨a, ha, h⟩
      rw [internalSetEval_and ((up hv).prepend ha) hGU hR, guard (up hv) ha] at h
      obtain ⟨hB, hbody⟩ := h
      refine ⟨a, hB, (ih _ (hv.prepend hB)).mp ?_⟩
      rwa [assignmentPrepend_eq_of_carrier_subset hBA hv hB]
    · rintro ⟨a, hB, hbody⟩
      have ha := hBA a hB
      refine ⟨a, ha, ?_⟩
      rw [internalSetEval_and ((up hv).prepend ha) hGU hR, guard (up hv) ha,
        ← assignmentPrepend_eq_of_carrier_subset hBA hv hB]
      exact ⟨hB, (ih _ (hv.prepend hB)).mpr hbody⟩

/-- Sentence-level form, including when the interpreted domain is empty. -/
theorem internalSetSatisfies_relativize_iff {A p G : V} (hp : IsInternalSetSentence p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSatisfies A (internalSetRelativize G p) ↔
      internalSetSatisfies (internalSetDefinedSubset A ∅ ∅ G) p :=
  internalSetEval_relativize_iff hp hG (IsInternalAssignment.empty _)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizationSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A well-typed bound-variable map can have a domain larger than the
context read by a closed formula. Only the indicated initial segment of its
domain is required to act as the identity. -/
private def fixesPrefix (Y M B n : V) : Prop :=
  M ∈ (ω : V) ∧ ∃ d ∈ (ω : V), B ∈ internalSetTerms Y M ^ d ∧
    n ⊆ d ∧ ∀ i ∈ n, B ‘ i = internalSetBvar i

private instance fixesPrefix.definable : ℒₛₑₜ-relation₄[V] fixesPrefix := by
  unfold fixesPrefix
  zdef

private theorem fixesPrefix.empty {Y M B n : V} (h : fixesPrefix Y M B n) :
    fixesPrefix Y M B (0 : V) := by
  obtain ⟨hm, d, hd, hb, _, _⟩ := h
  exact ⟨hm, d, hd, hb, empty_subset _, fun _ hi ↦ (not_mem_empty hi).elim⟩

private theorem fixesPrefix.q {Y M B n : V} (h : fixesPrefix Y M B n)
    (hn : n ∈ (ω : V)) : fixesPrefix Y (succ M) (internalSetBoundLift Y M B) (succ n) := by
  obtain ⟨hm, d, hd, hb, hle, hval⟩ := h
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat hd
  refine ⟨ω_succ_closed hm, succ d, ω_succ_closed hd, internalSetBoundLift_mem_function hd hm hb,
    ?_, ?_⟩
  · rcases IsOrdinal.subset_iff.mp hle with rfl | hlt
    · exact subset_refl _
    · exact subset_trans (Ordinal.subset_succ_iff.mpr hlt) (fun _ hi ↦ mem_succ_iff.mpr (Or.inr hi))
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · exact internalSetBoundLift_zero hd hm hb
    · rw [internalSetBoundLift_succ hd hm hb (hle _ hj), hval j hj, internalSetTermShift_bvar]

private def fixesAt (Y m b f k n : V) : Prop :=
  fixesPrefix Y (internalSetSubstContextAt Y m b f k) (internalSetSubstBoundAt Y m b f k) n

private instance fixesAt.definable (Y m b f : V) : ℒₛₑₜ-relation[V] (fixesAt Y m b f) := by
  unfold fixesAt
  apply Language.DefinableRel₄.comp (P := fixesPrefix) (.const Y) _ _ (.projection 1)
  · exact Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
      (.const Y) (.const m) (.const b) (.const f) (.projection 0)
  · exact Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
      (.const Y) (.const m) (.const b) (.const f) (.projection 0)

private theorem fixesAt.q {Y m b f k n : V} (h : fixesAt Y m b f k n)
    (hk : k ∈ (ω : V)) (hn : n ∈ (ω : V)) : fixesAt Y m b f (succ k) (succ n) := by
  unfold fixesAt
  rw [internalSetSubstContextAt_succ Y m b f hk, internalSetSubstBoundAt_succ Y m b f hk]
  exact fixesPrefix.q h hn

private theorem fixesAt.term {Y m b f k n t : V} (h : fixesAt Y m b f k n)
    (ht : IsInternalSetTerm (∅ : V) n t) :
    internalSetTermSubst (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) t
      = t := by
  obtain ⟨_, _, _, _, _, hval⟩ := h
  exact internalSetTermSubst_eq_self ht hval (fun _ hi ↦ (not_mem_empty hi).elim)

private theorem substAt_eq_of_fixesPrefix {Y m b f k n p : V}
    (hp : IsInternalSetFormula (∅ : V) n p) (hk : k ∈ (ω : V)) (h : fixesAt Y m b f k n) :
    internalSetSubstAt Y m b f k p = p := by
  suffices ∀ k ∈ (ω : V), fixesAt Y m b f k n → internalSetSubstAt Y m b f k p = p from this k hk h
  refine hp.induction (fun n p ↦ ∀ k ∈ (ω : V), fixesAt Y m b f k n →
    internalSetSubstAt Y m b f k p = p)
    (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ ht hu k hk h
    rw [internalSetSubstAt_rel hk, h.term ht, h.term hu]
  · intro _ _ _ _ _ _ ht hu k hk h
    rw [internalSetSubstAt_nrel hk, h.term ht, h.term hu]
  · intro _ _ _ hk _; exact internalSetSubstAt_verum hk
  · intro _ _ _ hk _; exact internalSetSubstAt_falsum hk
  · intro _ _ _ _ _ ih jh k hk h; rw [internalSetSubstAt_and hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ _ ih jh k hk h; rw [internalSetSubstAt_or hk, ih k hk h, jh k hk h]
  · intro _ _ hn _ ih k hk h; rw [internalSetSubstAt_all hk, ih _ (ω_succ_closed hk) (h.q hk hn)]
  · intro _ _ hn _ ih k hk h; rw [internalSetSubstAt_exs hk, ih _ (ω_succ_closed hk) (h.q hk hn)]

private theorem substAt_relativize {X Y m b f k n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hk : k ∈ (ω : V)) (h : fixesAt Y m b f k 0) :
    internalSetSubstAt Y m b f k (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSubstAt Y m b f k p) := by
  suffices ∀ k ∈ (ω : V), fixesAt Y m b f k 0 →
      internalSetSubstAt Y m b f k (internalSetRelativize G p) =
        internalSetRelativize G (internalSetSubstAt Y m b f k p) from this k hk h
  refine hp.induction (fun _ p ↦ ∀ k ∈ (ω : V), fixesAt Y m b f k 0 →
      internalSetSubstAt Y m b f k (internalSetRelativize G p) =
        internalSetRelativize G (internalSetSubstAt Y m b f k p))
    (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ _ _ _ hk _; simp only [internalSetSubstAt_rel hk, internalSetRelativize_rel]
  · intro _ _ _ _ _ _ _ _ _ hk _; simp only [internalSetSubstAt_nrel hk, internalSetRelativize_nrel]
  · intro _ _ _ hk _; simp only [internalSetRelativize_verum, internalSetSubstAt_verum hk]
  · intro _ _ _ hk _; simp only [internalSetRelativize_falsum, internalSetSubstAt_falsum hk]
  · intro _ _ _ _ _ ih jh k hk h
    simp only [internalSetRelativize_and, internalSetSubstAt_and hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ _ ih jh k hk h
    simp only [internalSetRelativize_or, internalSetSubstAt_or hk, ih k hk h, jh k hk h]
  · intro _ _ _ _ ih k hk h
    have h' : fixesAt Y m b f (succ k) (1 : V) := h.q hk zero_mem_ω
    simp only [internalSetRelativize_all, internalSetSubstAt_all hk,
      internalSetSubstAt_or (ω_succ_closed hk),
      substAt_eq_of_fixesPrefix hG.neg (ω_succ_closed hk) h',
        ih _ (ω_succ_closed hk) (fixesPrefix.empty h')]
  · intro _ _ _ _ ih k hk h
    have h' : fixesAt Y m b f (succ k) (1 : V) := h.q hk zero_mem_ω
    simp only [internalSetRelativize_exs, internalSetSubstAt_exs hk,
      internalSetSubstAt_and (ω_succ_closed hk),
      substAt_eq_of_fixesPrefix hG (ω_succ_closed hk) h',
        ih _ (ω_succ_closed hk) (fixesPrefix.empty h')]

/-- Capture-avoiding substitution commutes with quantifier relativization.
The guard must have no free names; that condition is not imposed on the input
formula. The values of the free substitution map are entirely unrestricted. -/
theorem internalSetSubst_relativize {X n G p Y m b f d : V}
    (hp : IsInternalSetFormula X n p) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hm : m ∈ (ω : V)) (hd : d ∈ (ω : V)) (hb : b ∈ internalSetTerms Y m ^ d) :
    internalSetSubst Y m b f (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSubst Y m b f p) := by
  apply substAt_relativize hp hG zero_mem_ω
  unfold fixesAt
  rw [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero]
  exact ⟨hm, d, hd, hb, empty_subset _, fun _ hi ↦ (not_mem_empty hi).elim⟩

theorem internalSetSyntacticShift_relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSyntacticShift (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticShift p) :=
  internalSetSubst_relativize hp hG zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2

theorem internalSetSyntacticFree_relativize {X n G p : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetSyntacticFree (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticFree p) :=
  internalSetSubst_relativize hp hG zero_mem_ω (ofNat_mem_ω 1)
    (internalSetBoundSingletonMap_mem_function (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,
      zero_mem_ω⟩))

theorem internalSetSyntacticSubst_relativize {X n G p t : V} (hp : IsInternalSetFormula X n p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSyntacticSubst t (internalSetRelativize G p) =
      internalSetRelativize G (internalSetSyntacticSubst t p) :=
  internalSetSubst_relativize hp hG zero_mem_ω (ofNat_mem_ω 1)
    (internalSetBoundSingletonMap_mem_function ht)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedSequents -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Relativize each formula of a native sequent. Replacement acts on the
actual set of formulas, not a list of quotations. -/
noncomputable def internalSetRelativizeSequent (G Γ : V) : V :=
  image (classFunctionRestriction (internalSetRelativize G) (by zdef) Γ) Γ

@[simp] theorem mem_internalSetRelativizeSequent {G Γ q : V} :
    q ∈ internalSetRelativizeSequent G Γ ↔ ∃ p ∈ Γ, q = internalSetRelativize G p := by
  simp [internalSetRelativizeSequent, mem_image_iff]

instance internalSetRelativizeSequent.definable :
    ℒₛₑₜ-function₂[V] internalSetRelativizeSequent := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Δ G Γ ↦ ∀ q,
      q ∈ Δ ↔ ∃ p ∈ Γ, q = internalSetRelativize G p) := by zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, mem_internalSetRelativizeSequent]
  rfl

theorem IsInternalSetSequent.relativize {G Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hG : IsInternalSetFormula (ω : V) (1 : V) G) :
    IsInternalSetSequent (internalSetRelativizeSequent G Γ) := by
  let f := classFunctionRestriction (internalSetRelativize G) (by zdef) Γ
  have hDom : domain f = Γ := domain_classFunctionRestriction _ _ _
  refine ⟨hΓ.1.image_of_mem_function (IsFunction.mem_function f) (by rw [hDom]), ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetRelativizeSequent.mp hq
  exact (hΓ.2 p hp).relativize hG

@[simp] theorem internalSetRelativizeSequent_empty (G : V) :
    internalSetRelativizeSequent G ∅ = ∅ := by ext; simp

@[simp] theorem internalSetRelativizeSequent_insert (G p Γ : V) :
    internalSetRelativizeSequent G (insert p Γ) =
      insert (internalSetRelativize G p) (internalSetRelativizeSequent G Γ) := by
  ext q
  simp only [mem_internalSetRelativizeSequent, mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases hr with rfl | hr
    · exact Or.inl rfl
    · exact Or.inr ⟨r, hr, rfl⟩
  · rintro (rfl | ⟨r, hr, rfl⟩)
    · exact ⟨p, Or.inl rfl, rfl⟩
    · exact ⟨r, Or.inr hr, rfl⟩

theorem internalSetRelativizeSequent_mono (G : V) {Γ Δ : V} (h : Γ ⊆ Δ) :
    internalSetRelativizeSequent G Γ ⊆ internalSetRelativizeSequent G Δ := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetRelativizeSequent.mp hq
  exact mem_internalSetRelativizeSequent.mpr ⟨p, h p hp, rfl⟩

/-- Extra side formulas (in particular, free-variable guards) survive
the translated cut. No bound on the external size of the sequent is used. -/
theorem InternalSetTaitProvable.relativized_cut {T G Γ Δ p : V}
    (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hΓ : IsInternalSetSequent Γ) (hΔ : IsInternalSetSequent Δ)
    (hp : IsInternalSetOpenFormula p)
    (hpos : InternalSetTaitProvable T (insert (internalSetRelativize G p)
      (internalSetRelativizeSequent G Γ ∪ Δ)))
    (hneg : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetNeg p))
      (internalSetRelativizeSequent G Γ ∪ Δ))) :
    InternalSetTaitProvable T (internalSetRelativizeSequent G Γ ∪ Δ) := by
  rw [internalSetRelativize_neg hp hG] at hneg
  exact hpos.cut hneg ((hΓ.relativize hG).union hΔ) (hp.relativize hG)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLogicalDepthRank -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A standard bound on the set-theoretic rank bounds the logical depth.
The rank counts the encoding of names as well; it need not be the least
logical-depth bound. This works for arbitrary free-name sets and contexts. -/
theorem IsInternalSetFormula.logicalDepthLE_of_rank_lt {X n p : V}
    (hp : IsInternalSetFormula X n p) {d : ℕ} (hd : rank p ∈ (d : V)) :
    InternalSetLogicalDepthLE d p := by
  induction d generalizing n p with
  | zero => exact (not_mem_empty hd).elim
  | succ d ih =>
    have hChild {a : V} (ha : rank a ∈ rank p) : rank a ∈ (d : V) := by
      rw [num_succ_def] at hd
      rcases mem_succ_iff.mp hd with he | hl
      · exact he ▸ ha
      · exact (IsOrdinal.nat (ofNat_mem_ω d)).transitive _ hl _ ha
    rcases hp.cases with ⟨r, t, u, rfl, _⟩ | ⟨r, t, u, rfl, _⟩ | rfl | rfl |
      ⟨a, b, rfl, ha, hb⟩ | ⟨a, b, rfl, ha, hb⟩ | ⟨a, rfl, ha⟩ | ⟨a, rfl, ha⟩
    · exact .inl (.inr (.inr ⟨r, t, u, .inl rfl⟩))
    · exact .inl (.inr (.inr ⟨r, t, u, .inr rfl⟩))
    · exact .inl (.inl rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inr (.inl ⟨a, b, .inl rfl, ih ha (hChild (rank_lt_internalSetAnd_left a b)),
        ih hb (hChild (rank_lt_internalSetAnd_right a b))⟩)
    · exact .inr (.inl ⟨a, b, .inr rfl, ih ha (hChild (rank_lt_internalSetOr_left a b)),
        ih hb (hChild (rank_lt_internalSetOr_right a b))⟩)
    · exact .inr (.inr ⟨a, .inl rfl, ih ha (hChild (rank_lt_internalSetAll a))⟩)
    · exact .inr (.inr ⟨a, .inr rfl, ih ha (hChild (rank_lt_internalSetExs a))⟩)

/-- In an ω-standard ambient model, all native formulas with hereditarily
finite names have standard logical depth. The hypothesis on ω is external. -/
theorem IsInternalSetFormula.exists_standardLogicalDepth_of_omegaStandard {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V))
    (hStd : ∀ k ∈ (ω : V), ∃ d : ℕ, k = (d : V)) :
    ∃ d : ℕ, InternalSetLogicalDepthLE d p := by
  obtain ⟨d, hd⟩ := hStd (rank p)
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mp
      (hp.mem_cumulativeHierarchy_omega_of_free_codes hX))
  exact ⟨d+1, hp.logicalDepthLE_of_rank_lt (by rw [num_succ_def, hd]; exact mem_succ_self _)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitGuardPrefix -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The negative domain assumption for free variable i in a one-sided sequent. -/
noncomputable def internalSetGuardAt (G i : V) : V :=
  internalSetNeg (internalSetSyntacticSubst (internalSetFvar i) G)

instance internalSetGuardAt.definable : ℒₛₑₜ-function₂[V] internalSetGuardAt := by
  unfold internalSetGuardAt
  zdef

noncomputable def internalSetGuardPrefix (G n : V) : V :=
  range (classFunctionRestriction (internalSetGuardAt G) (by zdef) n)

@[simp] theorem mem_internalSetGuardPrefix {p G n : V} :
    p ∈ internalSetGuardPrefix G n ↔ ∃ i ∈ n, p = internalSetGuardAt G i := by
  simp only [internalSetGuardPrefix, mem_range_iff, kpair_mem_classFunctionRestriction]

instance internalSetGuardPrefix.definable : ℒₛₑₜ-function₂[V] internalSetGuardPrefix := by
  have hd : ℒₛₑₜ-relation₃[V] (fun z G n ↦ ∀ p, p ∈ z ↔ ∃ i ∈ n, p = internalSetGuardAt G i) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, mem_internalSetGuardPrefix]
  rfl

theorem internalSetGuardAt_mem_guardPrefix (G : V) {i n : V} (hi : i ∈ n) :
    internalSetGuardAt G i ∈ internalSetGuardPrefix G n :=
  mem_internalSetGuardPrefix.mpr ⟨i, hi, rfl⟩

theorem internalSetGuardPrefix_mono (G : V) {n m : V} (h : n ⊆ m) :
    internalSetGuardPrefix G n ⊆ internalSetGuardPrefix G m := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_internalSetGuardPrefix.mp hp
  exact internalSetGuardAt_mem_guardPrefix G (h i hi)

@[simp] theorem internalSetGuardPrefix_zero (G : V) : internalSetGuardPrefix G 0 = ∅ := by
  ext x
  simp [zero_def]

theorem internalSetGuardPrefix_snoc (G n : V) :
    internalSetGuardPrefix G (succ n) =
      insert (internalSetGuardAt G n) (internalSetGuardPrefix G n) := by
  ext x
  simp only [mem_internalSetGuardPrefix, mem_succ_iff, mem_insert]
  constructor
  · rintro ⟨i, rfl | hi, he⟩
    · exact Or.inl he
    · exact Or.inr ⟨i, hi, he⟩
  · rintro (he | ⟨i, hi, he⟩)
    · exact ⟨n, Or.inl rfl, he⟩
    · exact ⟨i, Or.inr hi, he⟩

theorem internalSetGuardAt_open {G i : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hi : i ∈ (ω : V)) : IsInternalSetOpenFormula (internalSetGuardAt G i) :=
  ((hG.mono_free (empty_subset _)).syntacticSubst
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)).neg

theorem internalSetGuardPrefix_sequent {G n : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hn : n ∈ (ω : V)) : IsInternalSetSequent (internalSetGuardPrefix G n) := by
  apply naturalNumber_induction (P := fun k ↦ IsInternalSetSequent (internalSetGuardPrefix G k))
    (by zdef) ?_ ?_ n hn
  · simpa only [internalSetGuardPrefix_zero] using (isInternalSetSequent_empty (V := V))
  · intro k hk ih
    rw [internalSetGuardPrefix_snoc]
    exact ih.insert (internalSetGuardAt_open hG hk)

theorem internalSetSyntacticShift_guardAt {G i : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hi : i ∈ (ω : V)) :
    internalSetSyntacticShift (internalSetGuardAt G i) = internalSetGuardAt G (succ i) := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar i) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩
  simp only [internalSetGuardAt,
    internalSetSyntacticShift_neg ((hG.mono_free (empty_subset _)).syntacticSubst ht),
    internalSetSyntacticShift_subst_of_closed hG ht, internalSetTermFreeShift_fvar hi]

/-- Opening a binder creates exactly the guard at zero and shifts all old guards. -/
theorem internalSetGuardPrefix_succ {G n : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hn : n ∈ (ω : V)) : internalSetGuardPrefix G (succ n) =
      insert (internalSetGuardAt G 0) (internalSetShiftSequent (internalSetGuardPrefix G n)) := by
  let := IsOrdinal.nat hn
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetGuardPrefix.mp hp
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · simp
    · exact mem_insert.mpr (.inr (mem_internalSetShiftSequent.mpr
        ⟨_, internalSetGuardAt_mem_guardPrefix G hj,
        (internalSetSyntacticShift_guardAt hG (IsOrdinal.ω.transitive _ hn _ hj)).symm⟩))
  · intro hp
    rcases mem_insert.mp hp with rfl | hp
    · exact internalSetGuardAt_mem_guardPrefix G
        (IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩)
    · obtain ⟨q, hq, rfl⟩ := mem_internalSetShiftSequent.mp hp
      obtain ⟨j, hj, rfl⟩ := mem_internalSetGuardPrefix.mp hq
      have hjω := IsOrdinal.ω.transitive _ hn _ hj
      let := IsOrdinal.nat hjω
      rw [internalSetSyntacticShift_guardAt hG hjω]
      exact internalSetGuardAt_mem_guardPrefix G
        (mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hj)))

theorem internalSetShiftSequent_union (Γ Δ : V) : internalSetShiftSequent (Γ ∪ Δ) =
    internalSetShiftSequent Γ ∪ internalSetShiftSequent Δ := by
  ext x
  simp only [mem_internalSetShiftSequent, mem_union_iff, or_and_right, exists_or]

/-- The explicit set of guards coincides with the recursive eigenvariable contexts. -/
theorem internalSetGuardPrefix_eq_guardContexts {G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hn : n ∈ (ω : V)) :
    internalSetGuardPrefix G n = (internalSetGuardContexts G ∅) ‘ n := by
  let D := internalSetGuardContexts G ∅
  have hD := internalSetGuardContexts_spec G ∅
  apply naturalNumber_induction (P := fun k ↦ internalSetGuardPrefix G k = D ‘ k)
    (by zdef) ?_ ?_ n hn
  · exact (internalSetGuardPrefix_zero G).trans hD.2.2.1.symm
  · intro k hk ih
    rw [internalSetGuardPrefix_succ hG hk, ih]
    exact (hD.2.2.2 k hk).symm

theorem InternalSetTaitProvable.discharge_guardPrefix {T G n : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hne : InternalSetTaitProvable T ({internalSetExs G} : V)) (hn : n ∈ (ω : V))
    (h : InternalSetTaitProvable T (internalSetGuardPrefix G n)) : InternalSetTaitProvable T ∅ :=
  discharge_guard_contexts hG isInternalSetSequent_empty hne hn
    (internalSetGuardPrefix_eq_guardContexts hG hn ▸ h)

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedSchemaTemplates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Relativization commutes with the capture-avoiding tuple at a template
hole. The tuple is external; its operand may be an arbitrary native code. -/
theorem internalSetBoundRename_relativize {n m : ℕ} (σ : Fin n → Fin m) {G p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetBoundRename σ (internalSetRelativize G p) =
      internalSetRelativize G (internalSetBoundRename σ p) :=
  internalSetSubst_relativize hp hG (ofNat_mem_ω m) (ofNat_mem_ω n)
    (internalSetBoundRenamingMap_mem_function σ)

namespace InternalSetFormulaTemplate

/-- Interpret the fixed outer pattern with its binders restricted to G.
The already translated hole is passed separately: G is never recursively
applied inside it by this operation. -/
noncomputable def guardedValue {n : ℕ} (G : V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V → V
  | _, .rel r i j, _ => internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
      (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V))
  | _, .hole σ, p => internalSetBoundRename σ p
  | _, .neg a, p => internalSetNeg (guardedValue G a p)
  | _, .and a b, p => internalSetAnd (guardedValue G a p) (guardedValue G b p)
  | _, .or a b, p => internalSetOr (guardedValue G a p) (guardedValue G b p)
  | _, .all a, p => internalSetAll (internalSetOr (internalSetNeg G) (guardedValue G a p))
  | _, .exs a, p => internalSetExs (internalSetAnd G (guardedValue G a p))

/-- Literal code equality, not merely agreement under set-model evaluation.
In particular, negative occurrences of the hole use native negation. -/
theorem relativize_nativeValue {n m : ℕ} (a : InternalSetFormulaTemplate n m) {G p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (a.nativeValue p) = guardedValue G a (internalSetRelativize G p) := by
  induction a with
  | rel r i j => exact internalSetRelativize_rel _ _ _ _
  | hole σ => exact (internalSetBoundRename_relativize σ hp hG).symm
  | neg a ih =>
    exact (internalSetRelativize_neg (a.formula hp) (hG.mono_free (empty_subset _))).trans
      (congrArg internalSetNeg ih)
  | and a b ha hb =>
    exact (internalSetRelativize_and _ _ _).trans (congrArg₂ internalSetAnd ha hb)
  | or a b ha hb =>
    exact (internalSetRelativize_or _ _ _).trans (congrArg₂ internalSetOr ha hb)
  | all a ih =>
    exact (internalSetRelativize_all _ _).trans (congrArg (fun t ↦
      internalSetAll (internalSetOr (internalSetNeg G) t)) ih)
  | exs a ih =>
    exact (internalSetRelativize_exs _ _).trans (congrArg (fun t ↦
      internalSetExs (internalSetAnd G t)) ih)

end InternalSetFormulaTemplate

theorem internalSetRelativize_separationMatrix {G p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (internalSetSeparationMatrix p) =
      separationTemplate.guardedValue G (internalSetRelativize G p) :=
  separationTemplate.relativize_nativeValue hp hG

theorem internalSetRelativize_replacementMatrix {G p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetRelativize G (internalSetReplacementMatrix p) =
      replacementTemplate.guardedValue G (internalSetRelativize G p) :=
  replacementTemplate.relativize_nativeValue hp hG

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRelativeContext -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A translated open sequent may use a native finite prefix of assumptions
that its free variables belong to the interpreted domain. -/
def InternalSetRelativelyProvable (U G Γ : V) : Prop :=
  ∃ n ∈ (ω : V),
    InternalSetTaitProvable U (internalSetRelativizeSequent G Γ ∪ internalSetGuardPrefix G n)

instance InternalSetRelativelyProvable.definable : ℒₛₑₜ-relation₃[V]
  InternalSetRelativelyProvable := by
  unfold InternalSetRelativelyProvable
  apply Language.Definable.exs
  apply Language.Definable.and
  · zdef
  · apply Language.DefinableRel.comp (P := InternalSetTaitProvable)
    · exact .projection 1
    · exact Language.DefinableFunction₂.comp (F := union)
        (Language.DefinableFunction₂.comp (F :=
          internalSetRelativizeSequent) (.projection 2) (.projection 3))
        (Language.DefinableFunction₂.comp (F :=
          internalSetGuardPrefix) (.projection 2) (.projection 0))

theorem internalSetRelativizeSequent_insert_union (G p Γ Δ : V) :
    internalSetRelativizeSequent G (insert p Γ) ∪ Δ =
      insert (internalSetRelativize G p) (internalSetRelativizeSequent G Γ ∪ Δ) := by
  ext q
  simp only [internalSetRelativizeSequent_insert, mem_union_iff, mem_insert, or_assoc]

theorem InternalSetRelativelyProvable.of_provable {U G Γ : V}
    (h : InternalSetTaitProvable U (internalSetRelativizeSequent G Γ)) :
    InternalSetRelativelyProvable U G Γ :=
  ⟨0, zero_mem_ω, by simpa [internalSetGuardPrefix_zero] using h⟩

theorem InternalSetRelativelyProvable.weaken {U G Γ Δ : V} (h : InternalSetRelativelyProvable U G Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΔ : IsInternalSetSequent Δ) (hSub : Γ ⊆ Δ) :
    InternalSetRelativelyProvable U G Δ := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n, hn, h.weaken ((hΔ.relativize (hG.mono_free (empty_subset _))).union
    (internalSetGuardPrefix_sequent hG hn)) (fun p hp ↦ mem_union_iff.mpr ?_)⟩
  exact (mem_union_iff.mp hp).imp (internalSetRelativizeSequent_mono G hSub p) id

/-- Enlarge the auxiliary prefix without changing the sequent being interpreted. -/
theorem InternalSetTaitProvable.enlarge_guardPrefix {U G Γ n m : V}
    (h : InternalSetTaitProvable U (Γ ∪ internalSetGuardPrefix G n))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hm : m ∈ (ω : V)) (hnm : n ⊆ m) :
    InternalSetTaitProvable U (Γ ∪ internalSetGuardPrefix G m) := by
  apply h.weaken ((h.sequent.subset (subset_union_left _ _)).union
    (internalSetGuardPrefix_sequent hG hm))
  intro p hp
  exact mem_union_iff.mpr ((mem_union_iff.mp hp).imp id (internalSetGuardPrefix_mono G hnm p))

/-- Both premises of a binary inference can use the same finite prefix. -/
theorem InternalSetRelativelyProvable.common_prefix {U G Γ Δ : V}
    (h : InternalSetRelativelyProvable U G Γ) (k : InternalSetRelativelyProvable U G Δ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    ∃ m ∈ (ω : V),
      InternalSetTaitProvable U (internalSetRelativizeSequent G Γ ∪ internalSetGuardPrefix G m) ∧
      InternalSetTaitProvable U (internalSetRelativizeSequent G Δ ∪ internalSetGuardPrefix G m)
        := by
  obtain ⟨m, hm, h⟩ := h
  obtain ⟨n, hn, k⟩ := k
  let := IsOrdinal.nat hm
  let := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨n, hn, h.enlarge_guardPrefix hG hn (IsOrdinal.subset_iff.mpr (Or.inr hmn)), k⟩
  · exact ⟨_, hm, h, k⟩
  · exact ⟨m, hm, h, k.enlarge_guardPrefix hG hm (IsOrdinal.subset_iff.mpr (Or.inr hnm))⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitUniversalOpening -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Invert universal introduction in its actual eigenvariable context.
The old parameters and all side formulas are shifted before instantiation. -/
theorem InternalSetTaitProvable.all_open_context {T Γ p : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll p) Γ))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetTaitProvable T (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ))
      := by
  have hs := h.shift
  rw [internalSetShiftSequent_insert, internalSetSyntacticShift_all] at hs
  have hb := (isInternalSetFormula_all_iff.mp (hs.sequent.2 _ (mem_insert.mpr (.inl rfl)))).2
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  rw [← internalSetSyntacticSubst_shiftBody_eq_free hp]
  exact hs.all_elim_context hb ht

/-- Opening a relativized universal creates the matching negative guard
for the fresh name. It does not require a proof that every name is in the domain. -/
theorem InternalSetTaitProvable.guarded_all_open_context {T Γ G p : V}
    (h : InternalSetTaitProvable T (insert (internalSetAll (internalSetOr (internalSetNeg G) p)) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetTaitProvable T (insert (internalSetSyntacticFree p)
      (insert (internalSetGuardAt G 0) (internalSetShiftSequent Γ))) := by
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hh := h.all_open_context (isInternalSetFormula_or_iff.mpr ⟨hG'.neg, hp⟩)
  have heq : internalSetSyntacticFree (internalSetOr (internalSetNeg G) p) =
      internalSetOr (internalSetSyntacticFree (internalSetNeg G)) (internalSetSyntacticFree p) :=
    internalSetSubstAt_or zero_mem_ω
  rw [heq, internalSetSyntacticFree_neg hG'] at hh
  have hx := hh.imp_expand_context hG'.syntacticFree
  rw [internalSetSyntacticFree_eq_subst_of_closed hG] at hx
  have hSwap (a b D : V) : insert a (insert b D) = insert b (insert a D) :=
    by ext; simp [or_left_comm]
  rw [hSwap]
  exact hx

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRelativizedQuantifiers -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalSetShiftSequent_relativize {G Γ : V} (hΓ : IsInternalSetSequent Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    internalSetShiftSequent (internalSetRelativizeSequent G Γ) =
      internalSetRelativizeSequent G (internalSetShiftSequent Γ) := by
  ext q
  constructor
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_internalSetShiftSequent.mp h
    obtain ⟨p, hp, rfl⟩ := mem_internalSetRelativizeSequent.mp hs
    exact mem_internalSetRelativizeSequent.mpr ⟨_, mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩,
      internalSetSyntacticShift_relativize (hΓ.2 p hp) hG⟩
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_internalSetRelativizeSequent.mp h
    obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hs
    exact mem_internalSetShiftSequent.mpr ⟨_, mem_internalSetRelativizeSequent.mpr ⟨p, hp, rfl⟩,
      (internalSetSyntacticShift_relativize (hΓ.2 p hp) hG).symm⟩

private theorem absorb_member {U Δ p : V} (h : InternalSetTaitProvable U (insert p Δ))
    (hΔ : IsInternalSetSequent Δ) (hp : p ∈ Δ) : InternalSetTaitProvable U Δ := by
  exact h.weaken hΔ (fun _ hx ↦ (mem_insert.mp hx).elim (fun he ↦ he ▸ hp) id)

/-- The eigenvariable is new, so a single extra initial-segment guard suffices
for the shifted premise even if its previous guard length was nonstandard. -/
theorem InternalSetRelativelyProvable.all_rule {U G Γ p : V}
    (h : InternalSetRelativelyProvable U G
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ)))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ)
    (hp : internalSetAll p ∈ Γ) : InternalSetRelativelyProvable U G Γ := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨n, hn, ?_⟩
  have hp' := (isInternalSetFormula_all_iff.mp (hΓ.2 _ hp)).2
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hΔ := (hΓ.relativize hG').union (internalSetGuardPrefix_sequent hG hn)
  have hR := hp'.relativize hG'
  have hguard : IsInternalSetOpenFormula (internalSetGuardAt G 0) :=
    (hG'.syntacticSubst (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩)).neg
  have hStep := internalSetGuardPrefix_succ hG hn
  have hInc : internalSetGuardPrefix G n ⊆ internalSetGuardPrefix G (succ n) :=
    internalSetGuardPrefix_mono G (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx))
  apply absorb_member (hΔ := hΔ) (hp := mem_union_iff.mpr (Or.inl
    (mem_internalSetRelativizeSequent.mpr ⟨_, hp, internalSetRelativize_all G p |>.symm⟩)))
  apply InternalSetTaitProvable.guarded_all_intro_context hG hR hΔ
  apply h.weaken ((hΔ.shift.insert hR.syntacticFree).insert hguard)
  intro q hq
  rw [internalSetRelativizeSequent_insert, ← internalSetSyntacticFree_relativize hp' hG] at hq
  rw [internalSetShiftSequent_union, internalSetShiftSequent_relativize hΓ hG]
  rcases mem_union_iff.mp hq with hq | hq
  · rcases mem_insert.mp hq with rfl | hq
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl)))
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inl hq)))))
  · have hz := hInc _ hq
    rw [hStep] at hz
    rcases mem_insert.mp hz with h0 | hz
    · exact mem_insert.mpr (Or.inl h0)
    · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inr hz)))))

/-- At zero bound arity every witness term is a free variable. Enlarge the
old guard segment to contain its index; the identity sequent supplies its guard. -/
theorem InternalSetRelativelyProvable.exs_rule {U G Γ p t : V}
    (h : InternalSetRelativelyProvable U G (insert (internalSetSyntacticSubst t p) Γ))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ)
    (hp : internalSetExs p ∈ Γ) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    InternalSetRelativelyProvable U G Γ := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ (ω : V), t = internalSetFvar i := by
    rcases ht.2 with ⟨j, hj, _⟩ | x
    · exact (not_mem_empty hj).elim
    · exact x
  let := IsOrdinal.nat hn
  let := IsOrdinal.nat hi
  obtain ⟨k, hk, hnk, hik⟩ : ∃ k ∈ (ω : V), n ⊆ k ∧ i ∈ k := by
    rcases IsOrdinal.subset_or_supset n (succ i) with a | a
    · exact ⟨succ i, ω_succ_closed hi, a, mem_succ_self i⟩
    · exact ⟨n, hn, subset_refl _, a _ (mem_succ_self i)⟩
  refine ⟨k, hk, ?_⟩
  have hp' := (isInternalSetFormula_exs_iff.mp (hΓ.2 _ hp)).2
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hR := hp'.relativize hG'
  have hΔ := (hΓ.relativize hG').union (internalSetGuardPrefix_sequent hG hk)
  apply absorb_member (hΔ := hΔ) (hp := mem_union_iff.mpr (Or.inl
    (mem_internalSetRelativizeSequent.mpr ⟨_, hp, internalSetRelativize_exs G p |>.symm⟩)))
  apply InternalSetTaitProvable.guarded_exs_intro_of_guard_mem hG' hR ht hΔ
  · exact mem_union_iff.mpr (Or.inr (internalSetGuardAt_mem_guardPrefix G hik))
  · apply h.weaken (hΔ.insert (hR.syntacticSubst ht))
    rw [internalSetRelativizeSequent_insert, ← internalSetSyntacticSubst_relativize hp' hG ht]
    intro q hq
    rcases mem_union_iff.mp hq with hq | hq
    · rcases mem_insert.mp hq with rfl | hq
      · exact mem_insert.mpr (Or.inl rfl)
      · exact mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inl hq)))
    · exact mem_insert.mpr (Or.inr (mem_union_iff.mpr (Or.inr (internalSetGuardPrefix_mono G hnk
      _ hq))))

theorem InternalSetRelativelyProvable.shift {U G Γ : V} (h : InternalSetRelativelyProvable U G Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hΓ : IsInternalSetSequent Γ) :
    InternalSetRelativelyProvable U G (internalSetShiftSequent Γ) := by
  obtain ⟨n, hn, h⟩ := h
  refine ⟨succ n, ω_succ_closed hn, ?_⟩
  have h' := h.shift
  rw [internalSetShiftSequent_union, internalSetShiftSequent_relativize hΓ hG] at h'
  apply h'.weaken ((hΓ.shift.relativize (hG.mono_free (empty_subset _))).union
    (internalSetGuardPrefix_sequent hG (ω_succ_closed hn)))
  rw [internalSetGuardPrefix_succ hG hn]
  intro q hq
  rcases mem_union_iff.mp hq with hq | hq
  · exact mem_union_iff.mpr (Or.inl hq)
  · exact mem_union_iff.mpr (Or.inr (mem_insert.mpr (Or.inr hq)))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedUniversalClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Expose the k bound variables as the first k free variables in the same
order. We use this only on bodies with no existing free variables. -/
noncomputable def internalSetOpenBinders (k p : V) : V :=
  internalSetSubst ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap p

instance internalSetOpenBinders.definable : ℒₛₑₜ-function₂[V] internalSetOpenBinders := by
  unfold internalSetOpenBinders internalSetFiniteFreeIdentityMap
  zdef

private theorem openMapTyped {k : V} (hk : k ∈ (ω : V)) :
    internalSetFiniteFreeIdentityMap k ∈ internalSetTerms (ω : V) 0 ^ k :=
  internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (fun i hi ↦
    IsOrdinal.ω.transitive k hk i hi)

private theorem emptyMapTyped (X n : V) : (∅ : V) ∈ internalSetTerms X n ^ (0 : V) :=
  (IsInternalAssignment.empty _).2

theorem internalSetOpenBinders_zero {p : V} (hp : IsInternalSetSentence p) :
    internalSetOpenBinders 0 p = p := by
  apply internalSetSubst_eq_self hp
  exact ⟨zero_mem_ω, openMapTyped zero_mem_ω, internalSetFreeIdentityMap_mem_function,
    empty_subset _, fun _ hi ↦ (not_mem_empty hi).elim, fun _ hi ↦ (not_mem_empty hi).elim⟩

/-- Simultaneously exposing all the binders of the native closure body
recovers the actual open matrix, even at a nonstandard finite arity. -/
theorem internalSetOpenBinders_freeClosureBody {k p : V}
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula k (0 : V) p) :
    internalSetOpenBinders k (internalSetFreeClosureBody p k) = p := by
  have hkw : k ⊆ (ω : V) := fun x hx ↦ IsOrdinal.ω.transitive k hk x hx
  have hComp : InternalSetSubstMapsComposeOn k 0 ∅ k ∅ (internalSetFreeClosureMap k) k
      ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap ω
      0 ∅ internalSetFreeIdentityMap ω := by
    refine ⟨hk, zero_mem_ω, zero_mem_ω, emptyMapTyped _ _,
      internalSetFreeClosureMap_mem_function hk,
      openMapTyped hk, internalSetFreeIdentityMap_mem_function, emptyMapTyped _ _,
      internalSetFreeIdentityMap_mem_function, subset_refl _, empty_subset _, hkw,
      fun _ hi ↦ (not_mem_empty hi).elim, ?_⟩
    intro x hx
    rw [internalSetFreeClosureMap_value hx, internalSetTermSubst_bvar,
      internalSetFiniteFreeIdentityMap_value hx, internalSetFreeIdentityMap_value (hkw x hx)]
  exact (internalSetSubst_comp hp hComp).trans (internalSetSubst_eq_self hp
    ⟨zero_mem_ω, emptyMapTyped _ _, internalSetFreeIdentityMap_mem_function, hkw,
      fun _ hi ↦ (not_mem_empty hi).elim, fun x hx ↦ internalSetFreeIdentityMap_value (hkw x hx)⟩)

/-- The binder nested under the existing opening is exposed as fresh name
zero; every previously exposed binder gets its successor as a free name. -/
theorem internalSetSyntacticFree_openBindersBody {k p : V} (hk : k ∈
  (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p) :
    internalSetSyntacticFree (internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k)
      internalSetFreeIdentityMap (1 : V) p) = internalSetOpenBinders (succ k) p := by
  rw [internalSetSyntacticFree_substBody (hp.mono_free (empty_subset _)) (openMapTyped hk)
    internalSetFreeIdentityMap_mem_function]
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetOpenedBoundMap_mem_function hk (openMapTyped hk)) (openMapTyped (ω_succ_closed hk))
    (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _) _ (fun _ hi ↦
      (not_mem_empty hi).elim)
  intro i hi
  rw [internalSetFiniteFreeIdentityMap_value hi]
  rcases internalAssignmentIndex_cases hk hi with rfl | ⟨j, hj, rfl⟩
  · exact internalSetOpenedBoundMap_zero hk (openMapTyped hk)
  · rw [internalSetOpenedBoundMap_succ hk (openMapTyped hk) hj,
    internalSetFiniteFreeIdentityMap_value hj,
      internalSetTermFreeShift_fvar (IsOrdinal.ω.transitive k hk j hj)]

theorem internalSetOpenBinders_all (k p : V) :
    internalSetOpenBinders k (internalSetAll p) =
      internalSetAll (internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k)
        internalSetFreeIdentityMap (1 : V) p) :=
  internalSetSubstAt_all zero_mem_ω

theorem IsInternalSetFormula.openBindersBody {k p : V} (hp : IsInternalSetFormula ∅ (succ k) p)
    (hk : k ∈ (ω : V)) : IsInternalSetFormula (ω : V) 1 (internalSetSubstAt ω 0
      (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap (1 : V) p) := by
  have hOld := isInternalSetFormula_all_iff.mpr ⟨hk, hp.mono_free (empty_subset (ω : V))⟩
  have hNew := hOld.subst zero_mem_ω (openMapTyped hk) internalSetFreeIdentityMap_mem_function
  change IsInternalSetFormula (ω : V) 0 (internalSetOpenBinders k (internalSetAll p)) at hNew
  rw [internalSetOpenBinders_all] at hNew
  exact (isInternalSetFormula_all_iff.mp hNew).2

private theorem openAll_intro {T G k p : V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders (succ
      k) p))
      (internalSetGuardPrefix G (succ k)))) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k
      (internalSetAll p)))
      (internalSetGuardPrefix G k)) := by
  let b := internalSetFiniteFreeIdentityMap k
  let f := (internalSetFreeIdentityMap : V)
  let q := internalSetSubstAt (ω : V) 0 b f (1 : V) p
  have hq : IsInternalSetFormula (ω : V) 1 q := hp.openBindersBody hk
  rw [internalSetOpenBinders_all, internalSetRelativize_all]
  apply InternalSetTaitProvable.guarded_all_intro_context hG (hq.relativize (hG.mono_free
    (empty_subset _)))
    (internalSetGuardPrefix_sequent hG hk)
  rw [internalSetSyntacticFree_relativize hq hG, show internalSetSyntacticFree q = _ from
    internalSetSyntacticFree_openBindersBody hk hp]
  rw [internalSetGuardPrefix_succ hG hk] at h
  have heq (a b D : V) : insert a (insert b D) = insert b (insert a D) :=
    by ext; simp [or_left_comm]
  rwa [heq] at h

/-- Close all k guarded free variables of an exposed body. The induction
takes place in the model's own ω, rather than over externally given codes. -/
theorem internalSetTaitProvable_relativize_allClosure {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula ∅ k p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
      (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V) := by
  let P := fun k : V ↦ ∀ p : V, IsInternalSetFormula (∅ : V) k p →
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
      (internalSetGuardPrefix G k)) →
      InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V)
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  have hh : ∀ k ∈ (ω : V), P k := by
    apply naturalNumber_induction (P := P) hP
    · intro s hs h0
      simpa only [internalSetOpenBinders_zero hs, internalSetGuardPrefix_zero,
        internalSetAllClosure_zero, insert_empty_eq] using h0
    · intro i hi ih s hs h1
      rw [internalSetAllClosure_succ_commute s hi]
      exact ih _ (isInternalSetFormula_all_iff.mpr ⟨hi, hs⟩) (openAll_intro hG hi hs h1)
  exact hh k hp.context_mem_omega p hp h

/-- To prove the relativization of any recognized native universal closure,
it is enough to prove its open matrix under guards for the parameters in
its actual free-name bound. No standardness hypothesis on that bound. -/
theorem IsInternalSetUnivClosure.provable_relativize_of_matrix {T G q p : V}
    (hq : IsInternalSetUnivClosure q p) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (h : ∀ k : V, IsInternalSetLeastFreeBound (0 : V) p k →
      InternalSetTaitProvable T (insert (internalSetRelativize G p) (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T ({internalSetRelativize G q} : V) := by
  obtain ⟨k, hk, rfl⟩ := hq
  apply internalSetTaitProvable_relativize_allClosure hG (hk.2.1.freeClosureBody hk.1)
  rw [internalSetOpenBinders_freeClosureBody hk.1 hk.2.1]
  exact h k hk

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTaitRelativeInterpretation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Uniform simulation of each native rule, interpreting free variables as
ranging over the guard. Only axiom leaves require a theory-specific argument. -/
theorem IsInternalSetTaitRule.relativelyProvable {T U G H Γ : V} (h : IsInternalSetTaitRule T H Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p →
      InternalSetTaitProvable U ({internalSetRelativize G p} : V))
    (ih : ∀ Δ ∈ H, InternalSetRelativelyProvable U G Δ) : InternalSetRelativelyProvable U G Γ := by
  obtain ⟨hΓ, h⟩ := h
  have hG' := hG.mono_free (empty_subset (ω : V))
  have hRΓ := hΓ.relativize hG'
  have hMem {p : V} (hp : p ∈ Γ) : internalSetRelativize G p ∈ internalSetRelativizeSequent G Γ :=
    mem_internalSetRelativizeSequent.mpr ⟨p, hp, rfl⟩
  rcases h with ⟨p, hp, hn⟩ | ⟨p, hp, hpT⟩ | hTop | ⟨p, q, hpq, hp, hq⟩ |
    ⟨p, q, hpq, h⟩ | ⟨p, hp, h⟩ | ⟨p, t, hp, ht, h⟩ | ⟨Δ, hΔ, hSub⟩ |
    ⟨Δ, hΔ, hS, rfl⟩ | ⟨p, hp, h, hn⟩
  · apply InternalSetRelativelyProvable.of_provable
    apply internalSetTaitProvable_closed hRΓ (hMem hp)
    simpa only [internalSetRelativize_neg (hΓ.2 p hp) hG'] using hMem hn
  · exact .of_provable ((hAx p hpT (hΓ.2 p hp)).weaken hRΓ
      (fun _ hq ↦ (mem_singleton_iff.mp hq) ▸ hMem hp))
  · exact .of_provable (internalSetTaitProvable_verum hRΓ
      (by simpa only [internalSetRelativize_verum] using hMem hTop))
  · obtain ⟨n, hn, hp', hq'⟩ := (ih _ hp).common_prefix (ih _ hq) hG
    rw [internalSetRelativizeSequent_insert_union] at hp' hq'
    refine ⟨n, hn, hp'.and_rule hq' (hRΓ.union (internalSetGuardPrefix_sequent hG hn))
      (mem_union_iff.mpr (Or.inl ?_))⟩
    simpa only [internalSetRelativize_and] using hMem hpq
  · obtain ⟨n, hn, h'⟩ := ih _ h
    rw [internalSetRelativizeSequent_insert_union, internalSetRelativizeSequent_insert_union] at h'
    refine ⟨n, hn, h'.or_rule (hRΓ.union (internalSetGuardPrefix_sequent hG hn))
      (mem_union_iff.mpr (Or.inl ?_))⟩
    simpa only [internalSetRelativize_or] using hMem hpq
  · exact (ih _ h).all_rule hG hΓ hp
  · exact (ih _ h).exs_rule hG hΓ hp ht
  · exact (ih _ hΔ).weaken hG hΓ hSub
  · exact (ih _ hΔ).shift hG hS
  · obtain ⟨n, hn, hp', hn'⟩ := (ih _ h).common_prefix (ih _ hn) hG
    rw [internalSetRelativizeSequent_insert_union] at hp' hn'
    exact ⟨n, hn, InternalSetTaitProvable.relativized_cut hG' hΓ
      (internalSetGuardPrefix_sequent hG hn) hp hp' hn'⟩

/-- Translation of every native derivation, without assuming its length or
the formula codes appearing in it are externally standard. -/
theorem InternalSetTaitProvable.relativelyProvable {T U G Γ : V} (h : InternalSetTaitProvable T Γ)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p →
      InternalSetTaitProvable U ({internalSetRelativize G p} : V)) :
    InternalSetRelativelyProvable U G Γ := by
  obtain ⟨d, hd, hΓ⟩ := h
  obtain ⟨i, hi⟩ := mem_range_iff.mp hΓ
  exact (value_eq_of_kpair_mem hd.isFunction.mem_function hi) ▸
    hd.induction_at (InternalSetRelativelyProvable U G) (by zdef)
      (fun hr ih ↦ hr.relativelyProvable hG hAx ih) i (mem_domain_of_kpair_mem hi)

/-- Relative consistency for a definable one-domain interpretation of native
set syntax: prove that the interpreted domain is nonempty and that each
native axiom has a provable translation. -/
theorem InternalSetTaitConsistent.of_relativization {T U G : V} (h : InternalSetTaitConsistent U)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hne : InternalSetTaitProvable U ({internalSetExs G} : V))
    (hAx : ∀ p ∈ T, IsInternalSetOpenFormula p →
      InternalSetTaitProvable U ({internalSetRelativize G p} : V)) :
    InternalSetTaitConsistent T := by
  intro hp
  obtain ⟨n, hn, hp⟩ := hp.relativelyProvable hG hAx
  exact h (InternalSetTaitProvable.discharge_guardPrefix hG hne hn (by simpa using hp))

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetParameterAbstraction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Two definable syntactic actions which commute with exposing one
universal binder are equal in *all native arities* if equal at arity zero.
This is induction in the model, not induction over external formula shapes. -/
theorem eq_underBinders_of_eq_open (X : V) (F H : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F) (hH : ℒₛₑₜ-function₂[V] H)
    (h0 : ∀ p, IsInternalSetFormula X 0 p → F 0 p = H 0 p)
    (hFA : ∀ i ∈ (ω : V), ∀ p, F i (internalSetAll p) = internalSetAll (F (succ i) p))
    (hHA : ∀ i ∈ (ω : V), ∀ p, H i (internalSetAll p) = internalSetAll (H (succ i) p))
    {n p : V} (hp : IsInternalSetFormula X n p) : F n p = H n p := by
  let := hF
  let := hH
  have h : ∀ i ∈ (ω : V), ∀ p, IsInternalSetFormula X i p → F i p = H i p := by
    apply naturalNumber_induction (P := fun i ↦ ∀ p, IsInternalSetFormula X i p → F i p = H i p)
      (by zdef) h0
    intro i hi ih q hq
    have he := ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hi, hq⟩)
    rw [hFA _ hi, hHA _ hi] at he
    simpa only [internalSetAll, kpair.π₂_kpair] using congrArg kpair.π₂ he
  exact h n hp.context_mem_omega p hp

/-- Leave the n existing bound arguments in place and put every free name
below k into an additional bound argument. Both n and k are native. -/
noncomputable def internalSetAbstractParameters (k n p : V) : V :=
  internalSetSubstAt ∅ k ∅ (internalSetFreeClosureMap k) n p

/-- Reopen the additional arguments at the *same* binder depth. -/
noncomputable def internalSetRestoreParameters (k n p : V) : V :=
  internalSetSubstAt ω 0 (internalSetFiniteFreeIdentityMap k) internalSetFreeIdentityMap n p

instance internalSetAbstractParameters.parameter_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetAbstractParameters k) :=
  internalSetSubstAt_parameter_definable _ _ _ _

instance internalSetRestoreParameters.parameter_definable (k : V) :
    ℒₛₑₜ-function₂[V] (internalSetRestoreParameters k) :=
  internalSetSubstAt_parameter_definable _ _ _ _

theorem IsInternalSetFormula.abstractParameters {k n p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k n p) :
    IsInternalSetFormula (∅ : V) (internalSetSubstContextAt ∅ k ∅ (internalSetFreeClosureMap k) n)
      (internalSetAbstractParameters k n p) := by
  let C := internalSetSubstContextAt (∅ : V) k ∅ (internalSetFreeClosureMap k)
  let : ℒₛₑₜ-function₁[V] C := Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const (∅ : V)) (Language.DefinableFunction.const k)
    (Language.DefinableFunction.const (∅ : V)) (Language.DefinableFunction.const
      (internalSetFreeClosureMap k))
    (Language.DefinableFunction.projection 0)
  have h : ∀ i ∈ (ω : V), ∀ q : V, IsInternalSetFormula k i q →
      IsInternalSetFormula (∅ : V) (C i) (internalSetAbstractParameters k i q) := by
    apply naturalNumber_induction (P := fun i ↦ ∀ q : V, IsInternalSetFormula k i q →
      IsInternalSetFormula (∅ : V) (C i) (internalSetAbstractParameters k i q)) (by zdef)
    · intro q hq
      simpa only [C, internalSetAbstractParameters, internalSetFreeClosureBody, internalSetSubst,
        internalSetSubstContextAt_zero] using hq.freeClosureBody hk
    · intro i hi ih q hq
      have he := ih (internalSetAll q) (isInternalSetFormula_all_iff.mpr ⟨hi, hq⟩)
      change IsInternalSetFormula ∅ (C i) (internalSetSubstAt ∅ k ∅ (internalSetFreeClosureMap k)
        i (internalSetAll q)) at he
      rw [internalSetSubstAt_all hi] at he
      simpa only [C, internalSetAbstractParameters,
        internalSetSubstContextAt_succ _ _ _ _ hi] using (isInternalSetFormula_all_iff.mp he).2
  exact h n hp.context_mem_omega p hp

/-- Syntactic cancellation, not just agreement of truth values:
replacing the explicit parameters by the original free names reproduces
the original formula code, independently of any standard depth bound. -/
theorem internalSetRestore_abstractParameters {k n p : V} (hk : k ∈ (ω : V))
    (hp : IsInternalSetFormula k n p) :
    internalSetRestoreParameters k n (internalSetAbstractParameters k n p) = p := by
  apply eq_underBinders_of_eq_open k
    (fun i q ↦ internalSetRestoreParameters k i (internalSetAbstractParameters k i q))
    (fun _ q ↦ q) (by zdef) (by zdef) _ _ _ hp
  · intro q hq
    exact internalSetOpenBinders_freeClosureBody hk hq
  · intro i hi q
    simp only [internalSetRestoreParameters, internalSetAbstractParameters,
      internalSetSubstAt_all hi]
  · exact fun _ _ _ ↦ rfl

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedUniversalElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem openBinder_step {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hk : k ∈ (ω : V)) (hp : IsInternalSetFormula ∅ (succ k) p)
    (h : InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k
      (internalSetAll p))) (internalSetGuardPrefix G k))) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders (succ k) p))
      (internalSetGuardPrefix G (succ k))) := by
  rw [internalSetOpenBinders_all, internalSetRelativize_all] at h
  have hq := hp.openBindersBody hk
  have hh := h.guarded_all_open_context hG (hq.relativize (hG.mono_free (empty_subset _)))
  rwa [internalSetSyntacticFree_relativize hq hG, internalSetSyntacticFree_openBindersBody hk hp,
    ← internalSetGuardPrefix_succ hG hk] at hh

/-- Eliminate an internally finite block of restricted universal quantifiers.
Every exposed parameter receives its own guard, in de Bruijn order. -/
theorem internalSetTaitProvable_open_relativized_allClosure {T G k p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula ∅ k p)
    (h : InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V)) :
    InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
      (internalSetGuardPrefix G k)) := by
  let P := fun k : V ↦ ∀ p : V, IsInternalSetFormula (∅ : V) k p →
    InternalSetTaitProvable T ({internalSetRelativize G (internalSetAllClosure p k)} : V) →
      InternalSetTaitProvable T (insert (internalSetRelativize G (internalSetOpenBinders k p))
        (internalSetGuardPrefix G k))
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  have hh : ∀ i ∈ (ω : V), P i := by
    apply naturalNumber_induction (P := P) hP
    · intro s hs h0
      simpa only [internalSetOpenBinders_zero hs, internalSetGuardPrefix_zero,
        internalSetAllClosure_zero, insert_empty_eq] using h0
    · intro i hi ih s hs h1
      rw [internalSetAllClosure_succ_commute s hi] at h1
      exact openBinder_step hG hi hs (ih _ (isInternalSetFormula_all_iff.mpr ⟨hi, hs⟩) h1)
  exact hh k hp.context_mem_omega p hp h

/-- An exact proof-theoretic equivalence at the native least free-name bound.
Neither the number of parameters nor the matrix is assumed standard. -/
theorem IsInternalSetUnivClosure.provable_relativize_iff_matrix {T G q p k : V}
    (hq : IsInternalSetUnivClosure q p) (hk : IsInternalSetLeastFreeBound (0 : V) p k)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) :
    InternalSetTaitProvable T ({internalSetRelativize G q} : V) ↔
      InternalSetTaitProvable T (insert (internalSetRelativize G p) (internalSetGuardPrefix G k))
        := by
  obtain ⟨j, hj, rfl⟩ := hq
  obtain rfl := hj.unique hk
  have hb := hk.2.1.freeClosureBody hk.1
  simpa only [internalSetOpenBinders_freeClosureBody hk.1 hk.2.1] using
    (show InternalSetTaitProvable T (Singleton.singleton (internalSetRelativize G
        (internalSetAllClosure (internalSetFreeClosureBody p j) j))) ↔ _ from
      ⟨internalSetTaitProvable_open_relativized_allClosure hG hb,
        internalSetTaitProvable_relativize_allClosure hG hb⟩)

end
end FFL.FirstOrder.SetTheory
