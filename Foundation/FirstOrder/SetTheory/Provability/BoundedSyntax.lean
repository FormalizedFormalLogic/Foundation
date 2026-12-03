module

public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait

/-!
# Bounded Syntactic Predicates

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetFiniteWitnessBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem rel_mem_iff (a b : V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem ![a, b] ↔ a ∈ b := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem rel_eq_iff (a b : V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.eq ![a, b] ↔ a = b := Iff.rfl

/-- Binary union stays inside every nonzero limit stage. -/
theorem IsLimitOrdinal.union_mem_cumulativeHierarchy {κ X Y : V}
    (hκ : IsLimitOrdinal κ) (hX : X ∈ cumulativeHierarchy κ)
    (hY : Y ∈ cumulativeHierarchy κ) : X ∪ Y ∈ cumulativeHierarchy κ := by
  have hUnion : ⋃ˢ doubleton X Y = X ∪ Y := by
    ext z
    simp only [mem_sUnion_iff, mem_doubleton_iff, mem_union_iff]
    constructor
    · rintro ⟨a, rfl | rfl, ha⟩
      · exact Or.inl ha
      · exact Or.inr ha
    · rintro (hz | hz)
      · exact ⟨X, Or.inl rfl, hz⟩
      · exact ⟨Y, Or.inr rfl, hz⟩
  rw [← hUnion]
  exact hκ.sUnion_mem_cumulativeHierarchy (hκ.doubleton_mem_cumulativeHierarchy hX hY)

/-- This closure concerns native insertion, not a meta-level finite list. -/
theorem IsLimitOrdinal.insert_mem_cumulativeHierarchy {κ x X : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ)
    (hX : X ∈ cumulativeHierarchy κ) : insert x X ∈ cumulativeHierarchy κ := by
  rw [insert_def]
  apply hκ.union_mem_cumulativeHierarchy ?_ hX
  have hEq : doubleton x x = ({x} : V) := by ext z; simp
  exact hEq ▸ hκ.doubleton_mem_cumulativeHierarchy hx hx

/-- Every internally finite subset of a limit stage is itself a member.
Only definable native finite-set induction is used; no family of ranks,
enumerations or injections is chosen. -/
theorem IsLimitOrdinal.mem_cumulativeHierarchy_of_finite_subset {κ F : V}
    (hκ : IsLimitOrdinal κ) (hF : IsFinite F) (hSub : F ⊆ cumulativeHierarchy κ) :
    F ∈ cumulativeHierarchy κ := by
  have hAll := finiteSet_induction
    (P := fun F : V ↦ F ⊆ cumulativeHierarchy κ → F ∈ cumulativeHierarchy κ)
    (by zdef) ?_ ?_ hF
  · exact hAll hSub
  · intro _h
    exact hκ.empty_mem_cumulativeHierarchy
  · intro x S ih hSubset
    exact hκ.insert_mem_cumulativeHierarchy (hSubset x (mem_insert.mpr (Or.inl rfl)))
      (ih (fun y hy ↦ hSubset y (mem_insert.mpr (Or.inr hy))))

/-- A useful specialization of finite-subset closure to hereditary
finiteness. The native finite set may have nonstandard internal size. -/
theorem IsFinite.mem_cumulativeHierarchy_omega {F : V}
    (hF : IsFinite F) (hSub : F ⊆ cumulativeHierarchy (ω : V)) :
    F ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_finite_subset hF hSub

/-- Product closure is obtained from a single power-set bound, not by
choosing ranks for its individual elements. -/
theorem IsLimitOrdinal.prod_mem_cumulativeHierarchy {κ X Y : V}
    (hκ : IsLimitOrdinal κ) (hX : X ∈ cumulativeHierarchy κ)
    (hY : Y ∈ cumulativeHierarchy κ) : X ×ˢ Y ∈ cumulativeHierarchy κ := by
  apply hκ.mem_cumulativeHierarchy_of_subset
    (hκ.power_mem_cumulativeHierarchy
      (hκ.power_mem_cumulativeHierarchy (hκ.union_mem_cumulativeHierarchy hX hY)))
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
  apply mem_power_iff.mpr
  intro a ha
  have ha' : a = {x} ∨ a = doubleton x y := by
    simpa only [kpair, pair_eq_doubleton, mem_doubleton_iff] using ha
  apply mem_power_iff.mpr
  intro z hz
  rcases ha' with rfl | rfl
  · exact mem_union_iff.mpr (Or.inl ((mem_singleton_iff.mp hz) ▸ hx))
  · rcases mem_doubleton_iff.mp hz with rfl | rfl
    · exact mem_union_iff.mpr (Or.inl hx)
    · exact mem_union_iff.mpr (Or.inr hy)

/-- A function on an internally finite domain has internally finite range.
This does not assume that the ambient carrier is externally well-founded. -/
theorem IsFunction.range_isFinite {f : V} (hf : IsFunction f)
    (hDom : IsFinite (domain f)) : IsFinite (range f) := by
  have := hf
  have hImage := hDom.image_of_mem_function (IsFunction.mem_function f) (subset_refl _)
  simpa only [image, IsFunction.restrict_eq_self f (domain f) (subset_refl _)] using hImage

/-- Any native function whose domain and range lie in a limit stage has
its entire graph in that stage. No external sequence representation is used. -/
theorem IsFunction.mem_cumulativeHierarchy_of_domain_range {κ f : V}
    (hf : IsFunction f) (hκ : IsLimitOrdinal κ)
    (hDom : domain f ∈ cumulativeHierarchy κ)
    (hRange : range f ∈ cumulativeHierarchy κ) : f ∈ cumulativeHierarchy κ :=
  hκ.mem_cumulativeHierarchy_of_subset (hκ.prod_mem_cumulativeHierarchy hDom hRange)
    (subset_prod_of_mem_function (isFunction_iff.mp hf))

/-- Every native sequent is hereditarily finite, even when its finite
cardinality or its formula trees are internally nonstandard. -/
theorem IsInternalSetSequent.mem_cumulativeHierarchy_omega {Γ : V}
    (hΓ : IsInternalSetSequent Γ) : Γ ∈ cumulativeHierarchy (ω : V) :=
  hΓ.1.mem_cumulativeHierarchy_omega
    (fun p hp ↦ (hΓ.2 p hp).mem_cumulativeHierarchy_omega)

/-- The set of all lines in a native proof is hereditarily finite. -/
theorem IsInternalSetTaitDerivation.range_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : range d ∈ cumulativeHierarchy (ω : V) :=
  (hd.isFunction.range_isFinite
    (IsFinite.of_mem_ω hd.domain_mem_omega)).mem_cumulativeHierarchy_omega
    (fun _Γ hΓ ↦ (hd.sequents hΓ).mem_cumulativeHierarchy_omega)

/-- The actual finite native proof graph, not merely an externally
quoted trace, belongs to Vω. No restrictions are imposed on the theory T. -/
theorem IsInternalSetTaitDerivation.mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) : d ∈ cumulativeHierarchy (ω : V) :=
  hd.isFunction.mem_cumulativeHierarchy_of_domain_range isLimitOrdinal_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hd.domain_mem_omega)
    hd.range_mem_cumulativeHierarchy_omega

/-- Arbitrary native restrictions inherit the same bound; the index set
need not be an ordinal or belong to the proof's domain. -/
theorem IsInternalSetTaitDerivation.restrict_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (I : V) :
    d ↾ I ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    hd.mem_cumulativeHierarchy_omega (restrict_subset d I)

/-- Every native proof-prefix premise set is hereditarily finite,
including prefixes taken at arbitrary, possibly malformed, indices. -/
theorem IsInternalSetTaitDerivation.prefix_mem_cumulativeHierarchy_omega {T d : V}
    (hd : IsInternalSetTaitDerivation T d) (i : V) :
    internalSetProofPrefix d i ∈ cumulativeHierarchy (ω : V) := by
  apply isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    hd.range_mem_cumulativeHierarchy_omega
  intro Γ hΓ
  obtain ⟨j, hj⟩ := mem_range_iff.mp hΓ
  exact mem_range_iff.mpr ⟨j, (kpair_mem_restrict_iff.mp hj).1⟩
end
end FFL.FirstOrder.SetTheory

/-! ### AssignmentPrependBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- Literal bounded checking matrix for the unchanged raw prepend.
Arguments are g, A, n, a, v, N. N is the supplied successor of n; output
rows are restricted to N×A even when n or v is malformed. -/
def boundedAssignmentPrependWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInsertGraph #5 #2 #2 ⋏
    (membershipBall #0
      (membershipBex #6 (membershipBex #3 (boundedKPairGraph #2 #1 #0))) ⋏
      membershipBall #5 (membershipBall #2
        (boundedPairMemGraph #2 #1 #0 🡘
          ((boundedNumeralGraph 0 #1 ⋏
              Semiformula.rel Language.Set.Rel.eq ![#0, #5]) ⋎
            membershipBex #4
              (boundedInsertGraph #2 #0 #0 ⋏ boundedValueGraph #1 #7 #0)))))

theorem boundedAssignmentPrependWitness_membershipBounded :
    IsMembershipBounded boundedAssignmentPrependWitness :=
  .and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (.ball #0 (.bex #6 (.bex #3 (boundedKPairGraph_membershipBounded _ _ _))))
      (.ball #5 (.ball #2
        ((boundedPairMemGraph_membershipBounded _ _ _).iff
          (.or (.and (boundedNumeralGraph_membershipBounded _ _) (.rel _ _))
            (.bex #4 (.and (boundedInsertGraph_membershipBounded _ _ _)
              (boundedValueGraph_membershipBounded _ _ _))))))))

/-- The successor bound is existentially supplied. Only the checking
matrix, not this leading existential quantifier, is membership-bounded. -/
def assignmentPrependCertificateGraph : Semisentence ℒₛₑₜ 5 :=
  ∃¹ boundedAssignmentPrependWitness.subst ![#1, #2, #3, #4, #5, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedAssignmentPrependWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedAssignmentPrependWitness ↔
      e 5 = succ (e 2) ∧ e 0 = assignmentPrepend (e 1) (e 2) (e 3) (e 4) := by
  have hEval : V ⊧/e boundedAssignmentPrependWitness ↔
      e 5 = succ (e 2) ∧
        (∀ p ∈ e 0, ∃ i ∈ e 5, ∃ y ∈ e 1, p = ⟨i, y⟩ₖ) ∧
        (∀ i ∈ e 5, ∀ y ∈ e 1,
          ⟨i, y⟩ₖ ∈ e 0 ↔
            ((i = (0 : V) ∧ y = e 3) ∨ ∃ j ∈ e 2, i = succ j ∧ y = (e 4) ‘ j)) := by
    simp [boundedAssignmentPrependWitness, eval_boundedInsertGraph_iff,
      eval_boundedKPairGraph_iff, eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff,
      SetTheory.succ, cast_zero_def, rel_eq_iff]
  rw [hEval]
  constructor
  · rintro ⟨hN, hRows, hPairs⟩
    refine ⟨hN, mem_ext_iff.mpr ?_⟩
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, y, hy, rfl⟩ := hRows p hp
      exact pair_mem_assignmentPrepend.mpr ⟨⟨hN ▸ hi, hy⟩, (hPairs i hi y hy).mp hp⟩
    · intro hp
      obtain ⟨i, hi, y, hy, rfl⟩ := mem_prod_iff.mp ((mem_sep_iff.mp hp).1)
      apply (hPairs i (hN.symm ▸ hi) y hy).mpr
      exact (pair_mem_assignmentPrepend.mp hp).2
  · rintro ⟨hN, hg⟩
    refine ⟨hN, ?_, ?_⟩
    · intro p hp
      rw [hg] at hp
      obtain ⟨i, hi, y, hy, he⟩ := mem_prod_iff.mp ((mem_sep_iff.mp hp).1)
      exact ⟨i, hN.symm ▸ hi, y, hy, he⟩
    · intro i hi y hy
      rw [hg, pair_mem_assignmentPrepend]
      have hiN : i ∈ succ (e 2) := hN ▸ hi
      simp only [hiN, hy, true_and]

@[simp] theorem eval_assignmentPrependCertificateGraph_iff (e : Fin 5 → V) :
    V ⊧/e assignmentPrependCertificateGraph ↔
      e 0 = assignmentPrepend (e 1) (e 2) (e 3) (e 4) := by
  simp [assignmentPrependCertificateGraph]

instance assignmentPrependCertificateGraph.defined :
    ℒₛₑₜ-function₄[V] assignmentPrepend via assignmentPrependCertificateGraph :=
  ⟨eval_assignmentPrependCertificateGraph_iff⟩

theorem eval_assignmentPrependCertificateGraph_iff_original (e : Fin 5 → V) :
    V ⊧/e assignmentPrependCertificateGraph ↔ V ⊧/e assignmentPrepend.dfn := by
  simp


/-- Only n must be HF for the sole auxiliary witness N to be HF.
The carrier, inserted value, old graph and output remain arbitrary. -/
theorem exists_hf_boundedAssignmentPrependWitness {n : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) (A a v : V) :
    ∃ N ∈ cumulativeHierarchy (ω : V),
      V ⊧/![assignmentPrepend A n a v, A, n, a, v, N] boundedAssignmentPrependWitness :=
  ⟨succ n, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hn hn,
    (eval_boundedAssignmentPrependWitness_iff _).mpr ⟨rfl, rfl⟩⟩

theorem assignmentPrepend_eq_iff_hf_bounded_certificate {n : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) (g A a v : V) :
    g = assignmentPrepend A n a v ↔
      ∃ N ∈ cumulativeHierarchy (ω : V),
        V ⊧/![g, A, n, a, v, N] boundedAssignmentPrependWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedAssignmentPrependWitness hn A a v
  · rintro ⟨N, _hN, h⟩
    exact ((eval_boundedAssignmentPrependWitness_iff _).mp h).2

theorem eval_assignmentPrepend_dfn_iff_hf_bounded_certificate {g A n a v : V}
    (hn : n ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![g, A, n, a, v] assignmentPrepend.dfn ↔
      ∃ N ∈ cumulativeHierarchy (ω : V),
        V ⊧/![g, A, n, a, v, N] boundedAssignmentPrependWitness := by
  simpa using assignmentPrepend_eq_iff_hf_bounded_certificate hn g A a v
end
end FFL.FirstOrder.SetTheory

/-! ### BoundedSetCodeExpr -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A literal, intrinsically membership-bounded checker for a fixed finite
set construction. Only the external expression is unfolded: the tested
native set is arbitrary, including in nonstandard models. -/
def boundedSetCodeExprGraph {ξ : Type*} {n : ℕ} :
    SetCodeExpr → Semiterm ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ ξ n
  | .empty, t => boundedNumeralGraph 0 t
  | .succ a, t =>
    membershipBex t
      (boundedSetCodeExprGraph a #0 ⋏ boundedInsertGraph (Rew.bShift t) #0 #0)
  | .pair a b, t =>
    membershipBex t (membershipBex #0
      (boundedSetCodeExprGraph a #0 ⋏
        boundedKPairPayloadGraph (Rew.bShift (Rew.bShift t)) #0
          (boundedSetCodeExprGraph b #0)))

theorem boundedSetCodeExprGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (a : SetCodeExpr) (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSetCodeExprGraph a t) := by
  induction a generalizing n with
  | empty => exact boundedNumeralGraph_membershipBounded _ _
  | succ a ih =>
    exact .bex t (.and (ih _) (boundedInsertGraph_membershipBounded _ _ _))
  | pair a b ihA ihB =>
    exact .bex t (.bex #0 (.and (ihA _)
      (boundedKPairPayloadGraph_membershipBounded _ _ (ihB _))))

def boundedSetCodeExpr (a : SetCodeExpr) : Semisentence ℒₛₑₜ 1 :=
  boundedSetCodeExprGraph a #0

theorem boundedSetCodeExpr_membershipBounded (a : SetCodeExpr) :
    IsMembershipBounded (boundedSetCodeExpr a) :=
  boundedSetCodeExprGraph_membershipBounded a #0

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedSetCodeExprGraph_iff {ξ : Type*} {n : ℕ}
    (a : SetCodeExpr) (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSetCodeExprGraph a t) ↔
      t.val e ε = a.value := by
  induction a generalizing n with
  | empty =>
    simpa only [boundedSetCodeExprGraph, SetCodeExpr.value, cast_zero_def, zero_def] using
      eval_boundedNumeralGraph_iff 0 t e ε
  | succ a ih =>
    have hRaw : Semiformula.Eval e ε (boundedSetCodeExprGraph (.succ a) t) ↔
        ∃ x ∈ t.val e ε, x = a.value ∧ t.val e ε = insert x x := by
      simp [boundedSetCodeExprGraph, ih, eval_boundedInsertGraph_iff]
    rw [hRaw]
    constructor
    · rintro ⟨x, _hx, rfl, h⟩
      exact h
    · intro h
      exact ⟨a.value, h ▸ mem_succ_self a.value, rfl, h⟩
  | pair a b ihA ihB =>
    have hRaw : Semiformula.Eval e ε (boundedSetCodeExprGraph (.pair a b) t) ↔
        ∃ v ∈ t.val e ε, ∃ x ∈ v, x = a.value ∧
          ∃ y, t.val e ε = ⟨x, y⟩ₖ ∧ y = b.value := by
      simp [boundedSetCodeExprGraph, ihA, ihB, eval_boundedKPairPayloadGraph_iff]
    rw [hRaw]
    constructor
    · rintro ⟨v, _hv, x, _hx, rfl, y, h, rfl⟩
      exact h
    · intro h
      exact ⟨doubleton a.value b.value,
        by simp [h, SetCodeExpr.value, kpair, ← pair_eq_doubleton],
        a.value, by simp, rfl, b.value, h, rfl⟩

@[simp] theorem eval_boundedSetCodeExpr_iff (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e (boundedSetCodeExpr a) ↔ e 0 = a.value :=
  eval_boundedSetCodeExprGraph_iff a #0 e Empty.elim

instance boundedSetCodeExpr.defined (a : SetCodeExpr) :
    ℒₛₑₜ-function₀[V] (a.value : V) via boundedSetCodeExpr a :=
  ⟨eval_boundedSetCodeExpr_iff a⟩

theorem eval_boundedSetCodeExpr_iff_original (a : SetCodeExpr) (e : Fin 1 → V) :
    V ⊧/e (boundedSetCodeExpr a) ↔ V ⊧/e a.name := by
  rw [eval_boundedSetCodeExpr_iff, SetCodeExpr.eval_name]


theorem SetCodeExpr.value_mem_cumulativeHierarchy_omega (a : SetCodeExpr) :
    (a.value : V) ∈ cumulativeHierarchy (ω : V) := by
  induction a with
  | empty => exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  | succ a ih => exact isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ih ih
  | pair a b ihA ihB =>
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ihA ihB
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Bounded atomic parsing, in the order free names,certificate,context,
formula, support. The support bounds only the actual relation and terms. -/
def boundedInternalSetFormulaAtomClause (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph 2 #0 ⋏ (Semiformula.rel Language.Set.Rel.mem ![#3, #0] ⋏
      (boundedInternalSetAtomGraph polarity #7 #3 #2 #1 ⋏
        (boundedInternalSetTermGraph #4 #6 #2 ⋏ boundedInternalSetTermGraph #4 #6 #1)))))))

theorem boundedInternalSetFormulaAtomClause_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaAtomClause polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _) (.and (.rel _ _)
      (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
        (.and (boundedInternalSetTermGraph_membershipBounded _ _ _)
          (boundedInternalSetTermGraph_membershipBounded _ _ _))))))))

def boundedInternalSetFormulaBinaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedInternalSetBinaryGraph tag #5 #1 #0 ⋏
      (boundedPairMemGraph #3 #4 #1 ⋏ boundedPairMemGraph #3 #4 #0)))

theorem boundedInternalSetFormulaBinaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaBinaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

def boundedInternalSetFormulaUnaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedTaggedKPairGraph tag #5 #1 ⋏
      (boundedInsertGraph #0 #4 #4 ⋏ boundedPairMemGraph #3 #0 #1)))

theorem boundedInternalSetFormulaUnaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetFormulaUnaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Literal local parsing clause. Arguments X,C,n,p,U. Child obligations
are genuine context/code pairs in C; no rank or hierarchy occurs here. -/
def boundedInternalSetFormulaClause : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #2 ⋏
    (boundedInternalSetFormulaAtomClause 0 ⋎ boundedInternalSetFormulaAtomClause 1 ⋎
      boundedInternalSetVerumGraph #3 ⋎ boundedInternalSetFalsumGraph #3 ⋎
      boundedInternalSetFormulaBinaryClause 4 ⋎ boundedInternalSetFormulaBinaryClause 5 ⋎
      boundedInternalSetFormulaUnaryClause 6 ⋎ boundedInternalSetFormulaUnaryClause 7)

theorem boundedInternalSetFormulaClause_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaClause :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.or (boundedInternalSetFormulaAtomClause_membershipBounded 0)
      (.or (boundedInternalSetFormulaAtomClause_membershipBounded 1)
        (.or (boundedInternalSetVerumGraph_membershipBounded _)
          (.or (boundedInternalSetFalsumGraph_membershipBounded _)
            (.or (boundedInternalSetFormulaBinaryClause_membershipBounded 4)
              (.or (boundedInternalSetFormulaBinaryClause_membershipBounded 5)
                (.or (boundedInternalSetFormulaUnaryClause_membershipBounded 6)
                  (boundedInternalSetFormulaUnaryClause_membershipBounded 7))))))))

/-- Every certificate row must be a genuine context/code pair, whose
components and local parsing witnesses are bounded by U. Arguments X, C, U.
Neither U nor X is required HF by this checking matrix. -/
def boundedInternalSetFormulaCertificate : Semisentence ℒₛₑₜ 3 :=
  membershipBall #1 (membershipBex #3 (membershipBex #4
    (boundedKPairGraph #2 #1 #0 ⋏
      boundedInternalSetFormulaClause.subst ![#3, #4, #1, #0, #5])))

theorem boundedInternalSetFormulaCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaCertificate :=
  .ball #1 (.bex #3 (.bex #4 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedInternalSetFormulaClause_membershipBounded.subst _))))

/-- Root application. Arguments free names,context,formula,certificate,support. -/
def boundedInternalSetFormulaWitness : Semisentence ℒₛₑₜ 5 :=
  boundedInternalSetFormulaCertificate.subst ![#0, #3, #4] ⋏ boundedPairMemGraph #3 #1 #2

theorem boundedInternalSetFormulaWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetFormulaWitness :=
  .and (boundedInternalSetFormulaCertificate_membershipBounded.subst _)
    (boundedPairMemGraph_membershipBounded _ _ _)

/-- The two leading existential quantifiers are not membership bounds;
the remaining checking matrix is genuinely membership-bounded. -/
def internalSetFormulaCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ ∃¹ boundedInternalSetFormulaWitness.subst ![#2, #3, #4, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native supported parsing obligations, used only to expose the exact
semantics and prove closure of the literal bounded certificates. -/
def internalSetFormulaClauseWithSupport (X C n p U : V) : Prop :=
  n ∈ (ω : V) ∧ (
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, (2 : V) ∈ U ∧ r ∈ (2 : V) ∧
      p = internalSetRel r t u ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, (2 : V) ∈ U ∧ r ∈ (2 : V) ∧
      p = internalSetNRel r t u ∧ IsInternalSetTerm X n t ∧ IsInternalSetTerm X n u) ∨
    p = internalSetVerum ∨ p = internalSetFalsum ∨
    (∃ a ∈ U, ∃ b ∈ U, p = internalSetAnd a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a ∈ U, ∃ b ∈ U, p = internalSetOr a b ∧ ⟨n, a⟩ₖ ∈ C ∧ ⟨n, b⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetAll a ∧ ⟨succ n, a⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetExs a ∧ ⟨succ n, a⟩ₖ ∈ C))

def IsSupportedInternalSetFormulaCertificate (X C U : V) : Prop :=
  ∀ z ∈ C, ∃ n ∈ U, ∃ p ∈ U, z = ⟨n, p⟩ₖ ∧ internalSetFormulaClauseWithSupport X C n p U

private theorem eval_atomClause (polarity : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaAtomClause polarity) ↔
      ∃ r ∈ e 4, ∃ t ∈ e 4, ∃ u ∈ e 4, (2 : V) ∈ e 4 ∧ r ∈ (2 : V) ∧
        e 3 = ⟨(polarity : V), ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          IsInternalSetTerm (e 0) (e 2) t ∧ IsInternalSetTerm (e 0) (e 2) u := by
  simp [boundedInternalSetFormulaAtomClause, eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetAtomGraph_iff, eval_boundedInternalSetTermGraph_iff, rel_mem_iff]

private theorem eval_binaryClause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaBinaryClause tag) ↔
      ∃ a ∈ e 4, ∃ b ∈ e 4, e 3 = ⟨(tag : V), ⟨a, b⟩ₖ⟩ₖ ∧
        ⟨e 2, a⟩ₖ ∈ e 1 ∧ ⟨e 2, b⟩ₖ ∈ e 1 := by
  simp [boundedInternalSetFormulaBinaryClause, eval_boundedInternalSetBinaryGraph_iff]

private theorem eval_unaryClause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetFormulaUnaryClause tag) ↔
      ∃ a ∈ e 4, succ (e 2) ∈ e 4 ∧ e 3 = ⟨(tag : V), a⟩ₖ ∧ ⟨succ (e 2), a⟩ₖ ∈ e 1 := by
  simp [boundedInternalSetFormulaUnaryClause, eval_boundedTaggedKPairGraph_iff,
    eval_boundedInsertGraph_iff, SetTheory.succ]

@[simp] theorem eval_boundedInternalSetFormulaClause_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetFormulaClause ↔
      internalSetFormulaClauseWithSupport (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [boundedInternalSetFormulaClause, internalSetFormulaClauseWithSupport,
    eval_boundedNaturalGraph_iff, eval_atomClause, eval_binaryClause, eval_unaryClause,
    eval_boundedInternalSetVerumGraph_iff, eval_boundedInternalSetFalsumGraph_iff,
    internalSetRel, internalSetNRel, internalSetAnd, internalSetOr, internalSetAll, internalSetExs]

@[simp] theorem eval_boundedInternalSetFormulaCertificate_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetFormulaCertificate ↔
      IsSupportedInternalSetFormulaCertificate (e 0) (e 1) (e 2) := by
  simp [boundedInternalSetFormulaCertificate, IsSupportedInternalSetFormulaCertificate,
    eval_boundedKPairGraph_iff]

instance IsSupportedInternalSetFormulaCertificate.defined :
    ℒₛₑₜ-relation₃[V] IsSupportedInternalSetFormulaCertificate
      via boundedInternalSetFormulaCertificate :=
  ⟨eval_boundedInternalSetFormulaCertificate_iff⟩

instance IsSupportedInternalSetFormulaCertificate.definable :
    ℒₛₑₜ-relation₃[V] IsSupportedInternalSetFormulaCertificate :=
  IsSupportedInternalSetFormulaCertificate.defined.to_definable

@[simp] theorem eval_boundedInternalSetFormulaWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetFormulaWitness ↔
      IsSupportedInternalSetFormulaCertificate (e 0) (e 3) (e 4) ∧ ⟨e 1, e 2⟩ₖ ∈ e 3 := by
  simp [boundedInternalSetFormulaWitness]

theorem internalSetFormulaClauseWithSupport.mono {X C n p U D W : V}
    (hCD : C ⊆ D) (hUW : U ⊆ W) (h : internalSetFormulaClauseWithSupport X C n p U) :
    internalSetFormulaClauseWithSupport X D n p W := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r, hr, t, ht, u, hu, hTwo, hBody⟩ := h
    exact .inl ⟨r, hUW _ hr, t, hUW _ ht, u, hUW _ hu, hUW _ hTwo, hBody⟩
  · obtain ⟨r, hr, t, ht, u, hu, hTwo, hBody⟩ := h
    exact .inr (.inl ⟨r, hUW _ hr, t, hUW _ ht, u, hUW _ hu, hUW _ hTwo, hBody⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a, ha, b, hb, heq, hA, hB⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a, hUW _ ha, b, hUW _ hb, heq, hCD _ hA, hCD _ hB⟩))))
  · obtain ⟨a, ha, b, hb, heq, hA, hB⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl
      ⟨a, hUW _ ha, b, hUW _ hb, heq, hCD _ hA, hCD _ hB⟩)))))
  · obtain ⟨a, ha, hn, heq, hA⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, hUW _ ha, hUW _ hn, heq, hCD _ hA⟩))))))
  · obtain ⟨a, ha, hn, heq, hA⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, hUW _ ha, hUW _ hn, heq, hCD _ hA⟩))))))

theorem internalSetFormulaClauseWithSupport.forget {X C n p U : V}
    (h : internalSetFormulaClauseWithSupport X C n p U) :
    internalSetFormulaCertificateClause X C n p := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r, _hr, t, _ht, u, _hu, _hTwo, hr, heq, ht, hu⟩ := h
    exact .inl ⟨r, t, u, heq, hr, ht, hu⟩
  · obtain ⟨r, _hr, t, _ht, u, _hu, _hTwo, hr, heq, ht, hu⟩ := h
    exact .inr (.inl ⟨r, t, u, heq, hr, ht, hu⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a, _ha, b, _hb, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a, b, hBody⟩))))
  · obtain ⟨a, _ha, b, _hb, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, b, hBody⟩)))))
  · obtain ⟨a, _ha, _hn, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, hBody⟩))))))
  · obtain ⟨a, _ha, _hn, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, hBody⟩))))))

theorem IsSupportedInternalSetFormulaCertificate.root_bounds {X C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hp : ⟨n, p⟩ₖ ∈ C) : n ∈ U ∧ p ∈ U := by
  obtain ⟨j, hj, q, hq, heq, _hClause⟩ := hC _ hp
  obtain ⟨rfl, rfl⟩ := kpair_inj heq
  exact ⟨hj, hq⟩

theorem IsSupportedInternalSetFormulaCertificate.forget {X C U : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) :
    IsInternalSetFormulaCertificate X C := by
  intro n p hp
  obtain ⟨j, _hj, q, _hq, heq, hClause⟩ := hC _ hp
  obtain ⟨rfl, rfl⟩ := kpair_inj heq
  exact hClause.forget

theorem IsSupportedInternalSetFormulaCertificate.mono_support {X C U W : V}
    (hUW : U ⊆ W) (hC : IsSupportedInternalSetFormulaCertificate X C U) :
    IsSupportedInternalSetFormulaCertificate X C W := by
  intro z hz
  obtain ⟨n, hn, p, hp, heq, hClause⟩ := hC z hz
  exact ⟨n, hUW _ hn, p, hUW _ hp, heq, hClause.mono (subset_refl C) hUW⟩

theorem boundedInternalSetFormulaWitness_mono_support {X n p C U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness) :
    V ⊧/![X, n, p, C, W] boundedInternalSetFormulaWitness := by
  obtain ⟨hC, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp h
  exact (eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hC.mono_support hUW, hRoot⟩

theorem IsSupportedInternalSetFormulaCertificate.empty (X U : V) :
    IsSupportedInternalSetFormulaCertificate X ∅ U :=
  fun _ hz ↦ (not_mem_empty hz).elim

theorem IsSupportedInternalSetFormulaCertificate.union {X A B U W : V}
    (hA : IsSupportedInternalSetFormulaCertificate X A U)
    (hB : IsSupportedInternalSetFormulaCertificate X B W) :
    IsSupportedInternalSetFormulaCertificate X (A ∪ B) (U ∪ W) := by
  intro z hz
  rcases mem_union_iff.mp hz with hz | hz
  · obtain ⟨n, hn, p, hp, heq, hClause⟩ := hA z hz
    exact ⟨n, mem_union_iff.mpr (.inl hn), p, mem_union_iff.mpr (.inl hp), heq,
      hClause.mono (fun _ h ↦ mem_union_iff.mpr (.inl h)) (fun _ h ↦ mem_union_iff.mpr (.inl h))⟩
  · obtain ⟨n, hn, p, hp, heq, hClause⟩ := hB z hz
    exact ⟨n, mem_union_iff.mpr (.inr hn), p, mem_union_iff.mpr (.inr hp), heq,
      hClause.mono (fun _ h ↦ mem_union_iff.mpr (.inr h)) (fun _ h ↦ mem_union_iff.mpr (.inr h))⟩

theorem IsSupportedInternalSetFormulaCertificate.insert {X C U W n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hUW : U ⊆ W)
    (hn : n ∈ W) (hp : p ∈ W)
    (hClause : internalSetFormulaClauseWithSupport X (insert ⟨n, p⟩ₖ C) n p W) :
    IsSupportedInternalSetFormulaCertificate X (insert ⟨n, p⟩ₖ C) W := by
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨n, hn, p, hp, rfl, hClause⟩
  · obtain ⟨j, hj, q, hq, heq, hBody⟩ := hC z hz
    exact ⟨j, hUW _ hj, q, hUW _ hq, heq, hBody.mono (fun _ h ↦ mem_insert.mpr (.inr h)) hUW⟩


/-- Soundness uses native Foundation through the existing local parsing
certificate theorem, not an external traversal of the purported syntax. -/
theorem boundedInternalSetFormulaWitness_sound {X n p C U : V}
    (h : V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness) : IsInternalSetFormula X n p := by
  obtain ⟨hC, hRoot⟩ := (eval_boundedInternalSetFormulaWitness_iff _).mp h
  exact hC.forget.formula hRoot

private def HasSupportedFormulaCertificate (X n p : V) : Prop :=
  ∃ C U, IsSupportedInternalSetFormulaCertificate X C U ∧ ⟨n, p⟩ₖ ∈ C ∧
    (p ∈ cumulativeHierarchy (ω : V) →
      C ∈ cumulativeHierarchy (ω : V) ∧ U ∈ cumulativeHierarchy (ω : V))

private theorem pair_parts_hf {a b : V} (h : ⟨a, b⟩ₖ ∈ cumulativeHierarchy (ω : V)) :
    a ∈ cumulativeHierarchy (ω : V) ∧ b ∈ cumulativeHierarchy (ω : V) :=
  ⟨by simpa using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy h,
    by simpa using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy h⟩

/-- One root is inserted into an already supported certificate. Its two
new support entries are the context and code; all child data stay supplied. -/
private theorem add_root_certificate {X C U n p : V}
    (hC : IsSupportedInternalSetFormulaCertificate X C U) (hn : n ∈ (ω : V))
    (hClause : internalSetFormulaClauseWithSupport X (insert ⟨n, p⟩ₖ C) n p (insert n (insert p U)))
    (hHF : p ∈ cumulativeHierarchy (ω : V) →
      C ∈ cumulativeHierarchy (ω : V) ∧ U ∈ cumulativeHierarchy (ω : V)) :
    HasSupportedFormulaCertificate X n p := by
  refine ⟨insert ⟨n, p⟩ₖ C, insert n (insert p U),
    hC.insert (fun _ h ↦ by simp [h]) (by simp) (by simp) hClause, by simp, ?_⟩
  intro hp
  obtain ⟨hC, hU⟩ := hHF hp
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hn
  exact ⟨isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hp) hC,
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hnHF
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hp hU)⟩

/-- One native structural induction supplies both all-raw completeness
and HF certificates when the actual formula code is HF. -/
private theorem exists_supported_certificate {X n p : V} (hp : IsInternalSetFormula X n p) :
    HasSupportedFormulaCertificate X n p := by
  have hP : ℒₛₑₜ-relation[V] (HasSupportedFormulaCertificate (V := V) X) := by
    unfold HasSupportedFormulaCertificate
    zdef
  refine hp.induction (HasSupportedFormulaCertificate X) hP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n r t u hn hr ht hu
    let U : V := insert (2 : V) (insert r (insert t (insert u ∅)))
    apply add_root_certificate (.empty X U) hn
    · exact ⟨hn, .inl
        ⟨r, by simp [U], t, by simp [U], u, by simp [U], by simp [U], hr, rfl, ht, hu⟩⟩
    · intro hFormula
      have hTerms := (pair_parts_hf ((pair_parts_hf ((pair_parts_hf hFormula).2)).2)).2
      have htHF := (pair_parts_hf hTerms).1
      have huHF := (pair_parts_hf ((pair_parts_hf hTerms).2)).1
      have hrHF := mem_cumulativeHierarchy_omega_of_mem_omega
        (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)
      exact ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy huHF
                isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)))⟩
  · intro n r t u hn hr ht hu
    let U : V := insert (2 : V) (insert r (insert t (insert u ∅)))
    apply add_root_certificate (.empty X U) hn
    · exact ⟨hn, .inr (.inl
        ⟨r, by simp [U], t, by simp [U], u, by simp [U], by simp [U], hr, rfl, ht, hu⟩)⟩
    · intro hFormula
      have hTerms := (pair_parts_hf ((pair_parts_hf ((pair_parts_hf hFormula).2)).2)).2
      have htHF := (pair_parts_hf hTerms).1
      have huHF := (pair_parts_hf ((pair_parts_hf hTerms).2)).1
      have hrHF := mem_cumulativeHierarchy_omega_of_mem_omega
        (IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr)
      exact ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy huHF
                isLimitOrdinal_omega.empty_mem_cumulativeHierarchy)))⟩
  · intro n hn
    apply add_root_certificate (.empty X ∅) hn
    · exact ⟨hn, .inr (.inr (.inl rfl))⟩
    · exact fun _ ↦ ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy⟩
  · intro n hn
    apply add_root_certificate (.empty X ∅) hn
    · exact ⟨hn, .inr (.inr (.inr (.inl rfl)))⟩
    · exact fun _ ↦ ⟨isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy⟩
  · intro n a b hA _hB ihA ihB
    obtain ⟨CA, UA, hCA, hRootA, hHFA⟩ := ihA
    obtain ⟨CB, UB, hCB, hRootB, hHFB⟩ := ihB
    have hBoundsA := hCA.root_bounds hRootA
    have hBoundsB := hCB.root_bounds hRootB
    apply add_root_certificate (hCA.union hCB) hA.context_mem_omega
    · refine ⟨hA.context_mem_omega, ?_⟩
      right; right; right; right; left
      exact ⟨a, by simp [hBoundsA.2], b, by simp [hBoundsB.2], rfl,
        by simp [hRootA], by simp [hRootB]⟩
    · intro hFormula
      obtain ⟨ha, hb⟩ := pair_parts_hf (pair_parts_hf hFormula).2
      obtain ⟨hCA, hUA⟩ := hHFA ha
      obtain ⟨hCB, hUB⟩ := hHFB hb
      exact ⟨isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCA hCB,
        isLimitOrdinal_omega.union_mem_cumulativeHierarchy hUA hUB⟩
  · intro n a b hA _hB ihA ihB
    obtain ⟨CA, UA, hCA, hRootA, hHFA⟩ := ihA
    obtain ⟨CB, UB, hCB, hRootB, hHFB⟩ := ihB
    have hBoundsA := hCA.root_bounds hRootA
    have hBoundsB := hCB.root_bounds hRootB
    apply add_root_certificate (hCA.union hCB) hA.context_mem_omega
    · refine ⟨hA.context_mem_omega, ?_⟩
      right; right; right; right; right; left
      exact ⟨a, by simp [hBoundsA.2], b, by simp [hBoundsB.2], rfl,
        by simp [hRootA], by simp [hRootB]⟩
    · intro hFormula
      obtain ⟨ha, hb⟩ := pair_parts_hf (pair_parts_hf hFormula).2
      obtain ⟨hCA, hUA⟩ := hHFA ha
      obtain ⟨hCB, hUB⟩ := hHFB hb
      exact ⟨isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCA hCB,
        isLimitOrdinal_omega.union_mem_cumulativeHierarchy hUA hUB⟩
  · intro n a hn _hA ihA
    obtain ⟨CA, UA, hCA, hRootA, hHFA⟩ := ihA
    have hBounds := hCA.root_bounds hRootA
    apply add_root_certificate hCA hn
    · refine ⟨hn, ?_⟩
      right; right; right; right; right; right; left
      exact ⟨a, by simp [hBounds.2], by simp [hBounds.1], rfl, by simp [hRootA]⟩
    · exact fun hFormula ↦ hHFA (pair_parts_hf hFormula).2
  · intro n a hn _hA ihA
    obtain ⟨CA, UA, hCA, hRootA, hHFA⟩ := ihA
    have hBounds := hCA.root_bounds hRootA
    apply add_root_certificate hCA hn
    · refine ⟨hn, ?_⟩
      right; right; right; right; right; right; right
      exact ⟨a, by simp [hBounds.2], by simp [hBounds.1], rfl, by simp [hRootA]⟩
    · exact fun hFormula ↦ hHFA (pair_parts_hf hFormula).2

/-- Completeness includes all native formulas and all native contexts.
The free-name set may be infinite and its members need not be HF. -/
theorem IsInternalSetFormula.exists_bounded_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    ∃ C U, V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness := by
  obtain ⟨C, U, hC, hRoot, _hHF⟩ := exists_supported_certificate hp
  exact ⟨C, U, (eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hC, hRoot⟩⟩

/-- Actual HF formula codes have HF parsing certificates and supports;
there is no requirement that the entire free-name set be HF. -/
theorem IsInternalSetFormula.exists_hf_bounded_certificate {X n p : V}
    (hp : IsInternalSetFormula X n p) (hpHF : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness := by
  obtain ⟨C, U, hCert, hRoot, hHF⟩ := exists_supported_certificate hp
  obtain ⟨hC, hU⟩ := hHF hpHF
  exact ⟨C, hC, U, hU, (eval_boundedInternalSetFormulaWitness_iff _).mpr ⟨hCert, hRoot⟩⟩

theorem IsInternalSetFormula.exists_hf_bounded_certificate_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness :=
  hp.exists_hf_bounded_certificate (hp.mem_cumulativeHierarchy_omega_of_free_codes hX)

/-- In particular, the infinite open free-name set omega is permitted. -/
theorem IsInternalSetFormula.exists_hf_bounded_certificate_omega {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![(ω : V), n, p, C, U] boundedInternalSetFormulaWitness :=
  hp.exists_hf_bounded_certificate_of_free_codes omega_subset_cumulativeHierarchy_omega

theorem isInternalSetFormula_iff_bounded_certificate {X n p : V} :
    IsInternalSetFormula X n p ↔ ∃ C U, V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness :=
  ⟨IsInternalSetFormula.exists_bounded_certificate,
    fun ⟨_C, _U, h⟩ ↦ boundedInternalSetFormulaWitness_sound h⟩

theorem isInternalSetFormula_iff_hf_bounded_certificate {X n p : V}
    (hpHF : p ∈ cumulativeHierarchy (ω : V)) :
    IsInternalSetFormula X n p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![X, n, p, C, U] boundedInternalSetFormulaWitness :=
  ⟨fun hp ↦ hp.exists_hf_bounded_certificate hpHF,
    fun ⟨_C, _hC, _U, _hU, h⟩ ↦ boundedInternalSetFormulaWitness_sound h⟩

@[simp] theorem eval_internalSetFormulaCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetFormulaCertificateGraph ↔ IsInternalSetFormula (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetFormulaCertificateGraph ↔
      ∃ C U, V ⊧/![e 0, e 1, e 2, C, U] boundedInternalSetFormulaWitness := by
    simp [internalSetFormulaCertificateGraph]
  rw [hEval]
  exact isInternalSetFormula_iff_bounded_certificate.symm

instance internalSetFormulaCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetFormula via internalSetFormulaCertificateGraph :=
  ⟨eval_internalSetFormulaCertificateGraph_iff⟩

theorem eval_internalSetFormulaCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetFormulaCertificateGraph ↔ V ⊧/e IsInternalSetFormula.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeClosureMapBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- The payload is bounded intrinsically by the actual row. This checks
row=〈i, Bvar i〉 even when i is not an ordinal or a natural number. -/
def boundedInternalSetFreeClosureRowGraph (row i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedKPairPayloadGraph row i (boundedTaggedKPairGraph 0 #0 (Rew.bShift i))

theorem boundedInternalSetFreeClosureRowGraph_membershipBounded
    (row i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFreeClosureRowGraph row i) :=
  boundedKPairPayloadGraph_membershipBounded _ _ (boundedTaggedKPairGraph_membershipBounded _ _ _)

/-- Exact raw map checking: every row has the prescribed payload and
every member of k has a row. No auxiliary range or support is required. -/
def boundedInternalSetFreeClosureMapGraph (f k : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall f (membershipBex (Rew.bShift k) (boundedInternalSetFreeClosureRowGraph #1 #0)) ⋏
    membershipBall k (membershipBex (Rew.bShift f) (boundedInternalSetFreeClosureRowGraph #0 #1))

theorem boundedInternalSetFreeClosureMapGraph_membershipBounded (f k : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFreeClosureMapGraph f k) :=
  .and (.ball f (.bex _ (boundedInternalSetFreeClosureRowGraph_membershipBounded _ _)))
    (.ball k (.bex _ (boundedInternalSetFreeClosureRowGraph_membershipBounded _ _)))

def boundedInternalSetFreeClosureMap : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFreeClosureMapGraph #0 #1

theorem boundedInternalSetFreeClosureMap_membershipBounded :
    IsMembershipBounded boundedInternalSetFreeClosureMap :=
  boundedInternalSetFreeClosureMapGraph_membershipBounded _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetFreeClosureRowGraph_iff
    (row i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetFreeClosureRowGraph row i) ↔
      row.val e ε = ⟨i.val e ε, internalSetBvar (i.val e ε)⟩ₖ := by
  simp [boundedInternalSetFreeClosureRowGraph, eval_boundedKPairPayloadGraph_iff,
    eval_boundedTaggedKPairGraph_iff, internalSetBvar]

theorem eval_boundedInternalSetFreeClosureMapGraph_iff
    (f k : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetFreeClosureMapGraph f k) ↔
      f.val e ε = internalSetFreeClosureMap (k.val e ε) := by
  have hRows : Semiformula.Eval e ε (boundedInternalSetFreeClosureMapGraph f k) ↔
      (∀ p ∈ f.val e ε, ∃ i ∈ k.val e ε, p = ⟨i, internalSetBvar i⟩ₖ) ∧
        ∀ i ∈ k.val e ε, ∃ p ∈ f.val e ε, p = ⟨i, internalSetBvar i⟩ₖ := by
    simp [boundedInternalSetFreeClosureMapGraph, eval_boundedInternalSetFreeClosureRowGraph_iff]
  rw [hRows]
  constructor
  · rintro ⟨hLeft, hTotal⟩
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      exact mem_internalSetFreeClosureMap.mpr (hLeft p hp)
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_internalSetFreeClosureMap.mp hp
      obtain ⟨q, hq, hEq⟩ := hTotal i hi
      exact hEq ▸ hq
  · intro hEq
    rw [hEq]
    refine ⟨fun p hp ↦ mem_internalSetFreeClosureMap.mp hp, ?_⟩
    intro i hi
    exact ⟨⟨i, internalSetBvar i⟩ₖ, mem_internalSetFreeClosureMap.mpr ⟨i, hi, rfl⟩, rfl⟩

@[simp] theorem eval_boundedInternalSetFreeClosureMap_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetFreeClosureMap ↔ e 0 = internalSetFreeClosureMap (e 1) :=
  eval_boundedInternalSetFreeClosureMapGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetFreeClosureMap.defined :
    ℒₛₑₜ-function₁[V] internalSetFreeClosureMap via boundedInternalSetFreeClosureMap :=
  ⟨eval_boundedInternalSetFreeClosureMap_iff⟩

theorem eval_boundedInternalSetFreeClosureMap_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetFreeClosureMap ↔ V ⊧/e internalSetFreeClosureMap.dfn := by simp


/-- The finite free-closure graph is HF for every HF k, not merely for
natural k. Its Z construction already has one explicit product bound. -/
theorem internalSetFreeClosureMap_mem_cumulativeHierarchy_omega {k : V}
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeClosureMap k ∈ cumulativeHierarchy (ω : V) := by
  have hZero : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hSingleton : ({(0 : V)} : V) ∈ cumulativeHierarchy (ω : V) := by
    have hEq : doubleton (0 : V) 0 = ({0} : V) := by ext z; simp
    exact hEq ▸ isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hZero hZero
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hk
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hSingleton hk))
    sep_subset
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLeastFreeBoundCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A row labels a native context/formula pair by its exact least free
bound. Child obligations use the very same certificate set. -/
def internalSetLeastFreeBoundCertificateClause (C n p k : V) : Prop :=
  n ∈ (ω : V) ∧ k ∈ (ω : V) ∧ (
    (∃ r t u a b, p = internalSetRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTermLeastFreeBound n t a ∧
      IsInternalSetTermLeastFreeBound n u b ∧ k = a ∪ b) ∨
    (∃ r t u a b, p = internalSetNRel r t u ∧ r ∈ (2 : V) ∧
      IsInternalSetTermLeastFreeBound n t a ∧
      IsInternalSetTermLeastFreeBound n u b ∧ k = a ∪ b) ∨
    (p = internalSetVerum ∧ k = 0) ∨ (p = internalSetFalsum ∧ k = 0) ∨
    (∃ a b l m, p = internalSetAnd a b ∧
      ⟨⟨n, a⟩ₖ, l⟩ₖ ∈ C ∧ ⟨⟨n, b⟩ₖ, m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a b l m, p = internalSetOr a b ∧
      ⟨⟨n, a⟩ₖ, l⟩ₖ ∈ C ∧ ⟨⟨n, b⟩ₖ, m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a, p = internalSetAll a ∧ ⟨⟨succ n, a⟩ₖ, k⟩ₖ ∈ C) ∨
    (∃ a, p = internalSetExs a ∧ ⟨⟨succ n, a⟩ₖ, k⟩ₖ ∈ C))

instance internalSetLeastFreeBoundCertificateClause.definable :
    ℒₛₑₜ-relation₄[V] internalSetLeastFreeBoundCertificateClause := by
  unfold internalSetLeastFreeBoundCertificateClause
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  apply Language.Definable.or
  · zdef
  · zdef

/-- Every actual member is a genuine labeled row satisfying its local
clause. Malformed members are forbidden, not silently ignored. -/
def IsInternalSetLeastFreeBoundCertificate (C : V) : Prop :=
  ∀ z ∈ C, ∃ n p k, z = ⟨⟨n, p⟩ₖ, k⟩ₖ ∧
    internalSetLeastFreeBoundCertificateClause C n p k

instance IsInternalSetLeastFreeBoundCertificate.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetLeastFreeBoundCertificate := by
  unfold IsInternalSetLeastFreeBoundCertificate
  zdef

/-- Enlarging the set of child obligations preserves each local clause. -/
theorem internalSetLeastFreeBoundCertificateClause_mono {C D n p k : V}
    (hCD : C ⊆ D) (h : internalSetLeastFreeBoundCertificateClause C n p k) :
    internalSetLeastFreeBoundCertificateClause D n p k := by
  obtain ⟨hn, hk, h⟩ := h
  refine ⟨hn, hk, ?_⟩
  rcases h with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, l, m, he, ha, hb, hk⟩ := h
    right; right; right; right; left
    exact ⟨a, b, l, m, he, hCD _ ha, hCD _ hb, hk⟩
  · obtain ⟨a, b, l, m, he, ha, hb, hk⟩ := h
    right; right; right; right; right; left
    exact ⟨a, b, l, m, he, hCD _ ha, hCD _ hb, hk⟩
  · obtain ⟨a, he, ha⟩ := h
    right; right; right; right; right; right; left
    exact ⟨a, he, hCD _ ha⟩
  · obtain ⟨a, he, ha⟩ := h
    right; right; right; right; right; right; right
    exact ⟨a, he, hCD _ ha⟩

/-- Lookup recovers the clause for the actual labels in a requested row. -/
theorem IsInternalSetLeastFreeBoundCertificate.clause {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C) (h : ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C) :
    internalSetLeastFreeBoundCertificateClause C n p k := by
  obtain ⟨n', p', k', he, hClause⟩ := hC _ h
  obtain ⟨hPair, hLabel⟩ := kpair_inj he
  obtain ⟨hContext, hCode⟩ := kpair_inj hPair
  subst n'; subst p'; subst k'
  exact hClause

theorem IsInternalSetLeastFreeBoundCertificate.empty :
    IsInternalSetLeastFreeBoundCertificate (∅ : V) := by
  intro z hz
  exact (not_mem_empty hz).elim

theorem IsInternalSetLeastFreeBoundCertificate.union {C D : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hD : IsInternalSetLeastFreeBoundCertificate D) :
    IsInternalSetLeastFreeBoundCertificate (C ∪ D) := by
  intro z hz
  rcases mem_union_iff.mp hz with hz | hz
  · obtain ⟨n, p, k, he, hClause⟩ := hC z hz
    exact ⟨n, p, k, he, internalSetLeastFreeBoundCertificateClause_mono
      (subset_union_left C D) hClause⟩
  · obtain ⟨n, p, k, he, hClause⟩ := hD z hz
    exact ⟨n, p, k, he, internalSetLeastFreeBoundCertificateClause_mono
      (subset_union_right C D) hClause⟩

theorem IsInternalSetLeastFreeBoundCertificate.insert {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hClause : internalSetLeastFreeBoundCertificateClause C n p k) :
    IsInternalSetLeastFreeBoundCertificate (insert ⟨⟨n, p⟩ₖ, k⟩ₖ C) := by
  have hSub : C ⊆ SetTheory.insert ⟨⟨n, p⟩ₖ, k⟩ₖ C :=
    fun z hz ↦ mem_insert.mpr (Or.inr hz)
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact ⟨n, p, k, rfl, internalSetLeastFreeBoundCertificateClause_mono hSub hClause⟩
  · obtain ⟨n', p', k', he, hClause⟩ := hC z hz
    exact ⟨n', p', k', he, internalSetLeastFreeBoundCertificateClause_mono hSub hClause⟩


/-- Definable native rank induction establishes exact minimality, even
for an externally ill-founded model and an arbitrary certificate set. -/
theorem IsInternalSetLeastFreeBoundCertificate.sound {C n p k : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C) (hp : ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C) :
    IsInternalSetLeastFreeBound n p k := by
  have hAll : ∀ p : V, True → ∀ n k, ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C →
      IsInternalSetLeastFreeBound n p k := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable
      rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ n k, ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C → IsInternalSetLeastFreeBound n p k)
      (by zdef)
    intro p _ ih n k hp
    obtain ⟨hn, _hk, h⟩ := hC.clause hp
    rcases h with h | h | h | h | h | h | h | h
    · obtain ⟨r, t, u, a, b, rfl, hr, ht, hu, rfl⟩ := h
      exact IsInternalSetLeastFreeBound.rel hr ht hu
    · obtain ⟨r, t, u, a, b, rfl, hr, ht, hu, rfl⟩ := h
      exact IsInternalSetLeastFreeBound.nrel hr ht hu
    · obtain ⟨rfl, rfl⟩ := h
      exact IsInternalSetLeastFreeBound.verum hn
    · obtain ⟨rfl, rfl⟩ := h
      exact IsInternalSetLeastFreeBound.falsum hn
    · obtain ⟨a, b, l, m, rfl, ha, hb, rfl⟩ := h
      exact (ih a trivial (rank_lt_internalSetAnd_left a b) n l ha).and
        (ih b trivial (rank_lt_internalSetAnd_right a b) n m hb)
    · obtain ⟨a, b, l, m, rfl, ha, hb, rfl⟩ := h
      exact (ih a trivial (rank_lt_internalSetOr_left a b) n l ha).or
        (ih b trivial (rank_lt_internalSetOr_right a b) n m hb)
    · obtain ⟨a, rfl, ha⟩ := h
      exact (ih a trivial (rank_lt_internalSetAll a) (succ n) k ha).all hn
    · obtain ⟨a, rfl, ha⟩ := h
      exact (ih a trivial (rank_lt_internalSetExs a) (succ n) k ha).exs hn
  exact hAll p trivial n k hp

private def HasHFInternalSetLeastFreeBoundCertificate (n p : V) : Prop :=
  ∃ k, IsInternalSetLeastFreeBound n p k ∧
    ∃ C ∈ cumulativeHierarchy (ω : V),
      IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C

private instance HasHFInternalSetLeastFreeBoundCertificate.definable :
    ℒₛₑₜ-relation[V] (HasHFInternalSetLeastFreeBoundCertificate (V := V)) := by
  unfold HasHFInternalSetLeastFreeBoundCertificate
  zdef

private theorem hasHFLeastCertificate_insert {C n p k : V}
    (hCHF : C ∈ cumulativeHierarchy (ω : V))
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hLeast : IsInternalSetLeastFreeBound n p k)
    (hClause : internalSetLeastFreeBoundCertificateClause C n p k) :
    HasHFInternalSetLeastFreeBoundCertificate n p := by
  have hnHF := mem_cumulativeHierarchy_omega_of_mem_omega hClause.1
  have hkHF := mem_cumulativeHierarchy_omega_of_mem_omega hLeast.1
  have hpω := hLeast.2.1.mono_free (IsOrdinal.ω.transitive k hLeast.1)
  have hpHF := hpω.mem_cumulativeHierarchy_omega
  have hRowHF := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hnHF hpHF) hkHF
  exact ⟨k, hLeast, SetTheory.insert ⟨⟨n, p⟩ₖ, k⟩ₖ C,
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRowHF hCHF,
    hC.insert hClause, mem_insert.mpr (Or.inl rfl)⟩

/-- Native formula induction constructs one genuinely labeled HF
certificate. Combining two child certificates uses native union; no
enumeration of a possibly nonstandard formula or choice is involved. -/
theorem IsInternalSetFormula.exists_hf_leastFreeBound_certificate {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ k, IsInternalSetLeastFreeBound n p k ∧
      ∃ C ∈ cumulativeHierarchy (ω : V),
        IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C := by
  change HasHFInternalSetLeastFreeBoundCertificate n p
  refine IsInternalSetFormula.induction
    (HasHFInternalSetLeastFreeBoundCertificate (V := V))
    HasHFInternalSetLeastFreeBoundCertificate.definable
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨a, ha, _⟩ := ht.existsUnique_leastFreeBound
    obtain ⟨b, hb, _⟩ := hu.existsUnique_leastFreeBound
    have hLeast := IsInternalSetLeastFreeBound.rel hr ha hb
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn, hLeast.1, Or.inl ⟨r, t, u, a, b, rfl, hr, ha, hb, rfl⟩⟩
  · intro n r t u hn hr ht hu
    obtain ⟨a, ha, _⟩ := ht.existsUnique_leastFreeBound
    obtain ⟨b, hb, _⟩ := hu.existsUnique_leastFreeBound
    have hLeast := IsInternalSetLeastFreeBound.nrel hr ha hb
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn, hLeast.1, Or.inr (Or.inl ⟨r, t, u, a, b, rfl, hr, ha, hb, rfl⟩)⟩
  · intro n hn
    have hLeast := IsInternalSetLeastFreeBound.verum hn
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn, zero_mem_ω, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · intro n hn
    have hLeast := IsInternalSetLeastFreeBound.falsum hn
    apply hasHFLeastCertificate_insert isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
      IsInternalSetLeastFreeBoundCertificate.empty hLeast
    exact ⟨hn, zero_mem_ω, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  · intro n p q hp _hq ihp ihq
    obtain ⟨a, ha, C, hCHF, hC, hpa⟩ := ihp
    obtain ⟨b, hb, D, hDHF, hD, hqb⟩ := ihq
    have hLeast := ha.and hb
    apply hasHFLeastCertificate_insert
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCHF hDHF) (hC.union hD) hLeast
    refine ⟨hp.context_mem_omega, hLeast.1, ?_⟩
    right; right; right; right; left
    exact ⟨p, q, a, b, rfl, mem_union_iff.mpr (Or.inl hpa),
      mem_union_iff.mpr (Or.inr hqb), rfl⟩
  · intro n p q hp _hq ihp ihq
    obtain ⟨a, ha, C, hCHF, hC, hpa⟩ := ihp
    obtain ⟨b, hb, D, hDHF, hD, hqb⟩ := ihq
    have hLeast := ha.or hb
    apply hasHFLeastCertificate_insert
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCHF hDHF) (hC.union hD) hLeast
    refine ⟨hp.context_mem_omega, hLeast.1, ?_⟩
    right; right; right; right; right; left
    exact ⟨p, q, a, b, rfl, mem_union_iff.mpr (Or.inl hpa),
      mem_union_iff.mpr (Or.inr hqb), rfl⟩
  · intro n p hn _hp ih
    obtain ⟨k, hLeast, C, hCHF, hC, hRow⟩ := ih
    apply hasHFLeastCertificate_insert hCHF hC (hLeast.all hn)
    refine ⟨hn, hLeast.1, ?_⟩
    right; right; right; right; right; right; left
    exact ⟨p, rfl, hRow⟩
  · intro n p hn _hp ih
    obtain ⟨k, hLeast, C, hCHF, hC, hRow⟩ := ih
    apply hasHFLeastCertificate_insert hCHF hC (hLeast.exs hn)
    refine ⟨hn, hLeast.1, ?_⟩
    right; right; right; right; right; right; right
    exact ⟨p, rfl, hRow⟩

/-- Completeness for the requested exact native label follows from
uniqueness of least free bounds, not a separately chosen traversal. -/
theorem IsInternalSetLeastFreeBound.exists_hf_certificate {n p k : V}
    (hp : IsInternalSetLeastFreeBound n p k) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C := by
  have hpω := hp.2.1.mono_free (IsOrdinal.ω.transitive k hp.1)
  obtain ⟨l, hl, C, hCHF, hC, hRow⟩ := hpω.exists_hf_leastFreeBound_certificate
  have hkl : k = l := hp.unique hl
  exact ⟨C, hCHF, hC, hkl ▸ hRow⟩

/-- Exact least bounds are equivalent to native HF certificate existence. -/
theorem isInternalSetLeastFreeBound_iff_hf_certificate {n p k : V} :
    IsInternalSetLeastFreeBound n p k ↔
      ∃ C ∈ cumulativeHierarchy (ω : V),
        IsInternalSetLeastFreeBoundCertificate C ∧ ⟨⟨n, p⟩ₖ, k⟩ₖ ∈ C :=
  ⟨IsInternalSetLeastFreeBound.exists_hf_certificate,
    fun ⟨_C, _hCHF, hC, hRow⟩ ↦ hC.sound hRow⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTermShiftBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- A literal bounded graph for the actual total term shift, with a
supplied transitive support containing input and output. The first
projection is tested directly against zero, not assumed to be in U. -/
def boundedInternalSetTermShiftWitness : Semisentence ℒₛₑₜ 3 :=
  IsTransitive.dfn.subst ![#2] ⋏
    (Semiformula.rel Language.Set.Rel.mem ![#1, #2] ⋏
      (Semiformula.rel Language.Set.Rel.mem ![#0, #2] ⋏
        membershipBex #2 (boundedNumeralGraph 0 #0 ⋏
          membershipBex #3 (boundedPi2Graph #0 #3 ⋏ (
            (boundedPi1Graph #1 #3 ⋏
              membershipBex #4 (boundedInsertGraph #0 #1 #1 ⋏ boundedKPairGraph #3 #2 #0)) ⋎
            (∼boundedPi1Graph #1 #3 ⋏
              membershipBex #4 (boundedNumeralGraph 1 #0 ⋏ boundedKPairGraph #3 #0 #1)))))))

theorem boundedInternalSetTermShiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermShiftWitness :=
  .and (isTransitive_membershipBounded.subst _)
    (.and (.rel _ _) (.and (.rel _ _)
      (.bex #2 (.and (boundedNumeralGraph_membershipBounded _ _)
        (.bex #3 (.and (boundedPi2Graph_membershipBounded _ _)
          (.or (.and (boundedPi1Graph_membershipBounded _ _)
              (.bex #4 (.and (boundedInsertGraph_membershipBounded _ _ _)
                (boundedKPairGraph_membershipBounded _ _ _))))
            (.and (boundedPi1Graph_membershipBounded _ _).neg
              (.bex #4 (.and (boundedNumeralGraph_membershipBounded _ _)
                (boundedKPairGraph_membershipBounded _ _ _)))))))))))

/-- An existential bounded-matrix graph for the unchanged native shift.
The leading support existential is not a membership-bounded quantifier. -/
def internalSetTermShiftCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetTermShiftWitness.subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Direct support semantics, with no term grammar, pair shape, or
external standardness restriction on the raw input. -/
@[simp] theorem eval_boundedInternalSetTermShiftWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermShiftWitness ↔
      IsTransitive (e 2) ∧ e 1 ∈ e 2 ∧ e 0 ∈ e 2 ∧ e 0 = internalSetTermShift (e 1) := by
  classical
  have hRaw : V ⊧/e boundedInternalSetTermShiftWitness ↔
      IsTransitive (e 2) ∧ e 1 ∈ e 2 ∧ e 0 ∈ e 2 ∧ (0 : V) ∈ e 2 ∧
        kpair.π₂ (e 1) ∈ e 2 ∧
        (((0 : V) = kpair.π₁ (e 1) ∧ succ (kpair.π₂ (e 1)) ∈ e 2 ∧
          e 0 = ⟨(0 : V), succ (kpair.π₂ (e 1))⟩ₖ) ∨
        ((0 : V) ≠ kpair.π₁ (e 1) ∧ (1 : V) ∈ e 2 ∧
          e 0 = ⟨(1 : V), kpair.π₂ (e 1)⟩ₖ)) := by
    simp [boundedInternalSetTermShiftWitness, eval_boundedNumeralGraph_iff,
      eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
      eval_boundedInsertGraph_iff, eval_boundedKPairGraph_iff, SetTheory.succ, rel_mem_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hU, ht, hy, _h0, _hb, hCase⟩
    refine ⟨hU, ht, hy, ?_⟩
    rcases hCase with ⟨hTag, _hs, heq⟩ | ⟨hTag, _h1, heq⟩
    · simpa only [internalSetTermShift, hTag.symm, ite_true, internalSetBvar] using heq
    · simpa only [internalSetTermShift, Ne.symm hTag, ite_false, internalSetFvar] using heq
  · rintro ⟨hU, ht, hy, heq⟩
    have hParts {a b : V} (hab : ⟨a, b⟩ₖ ∈ e 2) : a ∈ e 2 ∧ b ∈ e 2 := by
      have hPair : doubleton a b ∈ e 2 :=
        hU.transitive _ hab _ (by simp [kpair, pair_eq_doubleton])
      exact ⟨hU.transitive _ hPair _ (by simp), hU.transitive _ hPair _ (by simp)⟩
    by_cases hTag : kpair.π₁ (e 1) = (0 : V)
    · have hyPair : e 0 = ⟨(0 : V), succ (kpair.π₂ (e 1))⟩ₖ := by
        simpa only [internalSetTermShift, hTag, ite_true, internalSetBvar] using heq
      have hMem := hParts (hyPair ▸ hy)
      exact ⟨hU, ht, hy, hMem.1, hU.transitive _ hMem.2 _ (mem_succ_self _),
        Or.inl ⟨hTag.symm, hMem.2, hyPair⟩⟩
    · have hyPair : e 0 = ⟨(1 : V), kpair.π₂ (e 1)⟩ₖ := by
        simpa only [internalSetTermShift, hTag, ite_false, internalSetFvar] using heq
      have hMem := hParts (hyPair ▸ hy)
      exact ⟨hU, ht, hy, hU.transitive _ hMem.1 _ zero_mem_one, hMem.2,
        Or.inr ⟨Ne.symm hTag, hMem.1, hyPair⟩⟩

theorem boundedInternalSetTermShiftWitness_sound {y t U : V}
    (h : V ⊧/![y, t, U] boundedInternalSetTermShiftWitness) : y = internalSetTermShift t :=
  ((eval_boundedInternalSetTermShiftWitness_iff _).mp h).2.2.2


theorem internalSetTermShift_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetTermShift t ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hPayload := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  unfold internalSetTermShift
  split_ifs
  · exact internalSetBvar_mem_cumulativeHierarchy_omega
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hPayload hPayload)
  · exact internalSetFvar_mem_cumulativeHierarchy_omega hPayload

/-- Every raw native input has a transitive support. No finite or HF
claim is made about this support without the separate HF-input premise. -/
theorem exists_boundedInternalSetTermShiftWitness (t : V) :
    ∃ U, V ⊧/![internalSetTermShift t, t, U] boundedInternalSetTermShiftWitness := by
  obtain ⟨α, hα, hPair⟩ := exists_mem_cumulativeHierarchy ({t, internalSetTermShift t} : V)
  have hU := cumulativeHierarchy_isTransitive hα
  refine ⟨cumulativeHierarchy α, (eval_boundedInternalSetTermShiftWitness_iff _).mpr ?_⟩
  exact ⟨hU, hU.transitive _ hPair t (by simp),
    hU.transitive _ hPair _ (by simp), rfl⟩

theorem exists_hf_boundedInternalSetTermShiftWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermShift t, t, U] boundedInternalSetTermShiftWitness := by
  obtain ⟨α, hα, htα, hyα⟩ := isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage
    ht (internalSetTermShift_mem_cumulativeHierarchy_omega ht)
  refine ⟨cumulativeHierarchy α, cumulativeHierarchy_mem_of_mem IsOrdinal.ω hα,
    (eval_boundedInternalSetTermShiftWitness_iff _).mpr ?_⟩
  exact ⟨cumulativeHierarchy_isTransitive (IsOrdinal.nat hα), htα, hyα, rfl⟩

theorem internalSetTermShift_eq_iff_bounded_certificate (t y : V) :
    y = internalSetTermShift t ↔ ∃ U, V ⊧/![y, t, U] boundedInternalSetTermShiftWitness := by
  constructor
  · rintro rfl
    exact exists_boundedInternalSetTermShiftWitness t
  · rintro ⟨U, h⟩
    exact boundedInternalSetTermShiftWitness_sound h

theorem internalSetTermShift_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetTermShift t ↔ ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, t, U] boundedInternalSetTermShiftWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermShiftWitness ht
  · rintro ⟨U, _hU, h⟩
    exact boundedInternalSetTermShiftWitness_sound h

theorem eval_internalSetTermShift_dfn_iff_bounded_certificate {t y : V} :
    V ⊧/![y, t] internalSetTermShift.dfn ↔
      ∃ U, V ⊧/![y, t, U] boundedInternalSetTermShiftWitness := by
  simpa using internalSetTermShift_eq_iff_bounded_certificate t y

theorem eval_internalSetTermShift_dfn_iff_hf_bounded_certificate {t y : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, t] internalSetTermShift.dfn ↔ ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, t, U] boundedInternalSetTermShiftWitness := by
  simpa using internalSetTermShift_eq_iff_hf_bounded_certificate ht y

@[simp] theorem eval_internalSetTermShiftCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetTermShiftCertificateGraph ↔ e 0 = internalSetTermShift (e 1) := by
  have hEval : V ⊧/e internalSetTermShiftCertificateGraph ↔
      ∃ U, V ⊧/![e 0, e 1, U] boundedInternalSetTermShiftWitness := by
    simp [internalSetTermShiftCertificateGraph]
  rw [hEval]
  exact (internalSetTermShift_eq_iff_bounded_certificate _ _).symm

instance internalSetTermShiftCertificateGraph.defined :
    ℒₛₑₜ-function₁[V] internalSetTermShift via internalSetTermShiftCertificateGraph :=
  ⟨eval_internalSetTermShiftCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFixedAxiomsBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- Intrinsically bounded recognition of a fixed finite external family.
Only the fixed family is traversed; the tested native code is arbitrary. -/
def boundedInternalSetSentenceCodeFromList : List (Sentence ℒₛₑₜ) → Semisentence ℒₛₑₜ 1
  | [] => ⊥
  | σ :: S => boundedSetCodeExpr (setFormulaCodeExpr σ) ⋎ boundedInternalSetSentenceCodeFromList S

theorem boundedInternalSetSentenceCodeFromList_membershipBounded (S : List (Sentence ℒₛₑₜ)) :
    IsMembershipBounded (boundedInternalSetSentenceCodeFromList S) := by
  induction S with
  | nil => exact .falsum
  | cons σ S ih => exact .or (boundedSetCodeExpr_membershipBounded _) ih

def boundedInternalSetFixedZFAxiom : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetSentenceCodeFromList setFixedZFAxioms

def boundedInternalSetFixedZFCAxiom : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetSentenceCodeFromList setFixedZFCAxioms

theorem boundedInternalSetFixedZFAxiom_membershipBounded :
    IsMembershipBounded boundedInternalSetFixedZFAxiom :=
  boundedInternalSetSentenceCodeFromList_membershipBounded _

theorem boundedInternalSetFixedZFCAxiom_membershipBounded :
    IsMembershipBounded boundedInternalSetFixedZFCAxiom :=
  boundedInternalSetSentenceCodeFromList_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetSentenceCodeFromList_iff
    (S : List (Sentence ℒₛₑₜ)) (e : Fin 1 → V) :
    V ⊧/e (boundedInternalSetSentenceCodeFromList S) ↔
      IsInternalSetSentenceCodeFromList S (e 0) := by
  induction S with
  | nil => simp [boundedInternalSetSentenceCodeFromList, IsInternalSetSentenceCodeFromList]
  | cons σ S ih =>
      simp [-Defined.eval_iff, boundedInternalSetSentenceCodeFromList,
        eval_boundedSetCodeExpr_iff, SetSyntaxQuotation.quoteSetSentence,
        IsInternalSetSentenceCodeFromList, or_and_right, exists_or, ih]

@[simp] theorem eval_boundedInternalSetFixedZFAxiom_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFAxiom ↔ IsInternalSetFixedZFAxiom (e 0) :=
  eval_boundedInternalSetSentenceCodeFromList_iff _ e

@[simp] theorem eval_boundedInternalSetFixedZFCAxiom_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFCAxiom ↔ IsInternalSetFixedZFCAxiom (e 0) :=
  eval_boundedInternalSetSentenceCodeFromList_iff _ e

instance boundedInternalSetFixedZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom via boundedInternalSetFixedZFAxiom :=
  ⟨eval_boundedInternalSetFixedZFAxiom_iff⟩

instance boundedInternalSetFixedZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom via boundedInternalSetFixedZFCAxiom :=
  ⟨eval_boundedInternalSetFixedZFCAxiom_iff⟩

theorem eval_boundedInternalSetFixedZFAxiom_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFAxiom ↔ V ⊧/e IsInternalSetFixedZFAxiom.dfn := by simp

theorem eval_boundedInternalSetFixedZFCAxiom_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFixedZFCAxiom ↔ V ⊧/e IsInternalSetFixedZFCAxiom.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNaturalFreeFormulaBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A fixed native bound-context with an explicit native finite free
bound. Arguments K, p, W. Only the three actual parsing auxiliaries are
bounded in W; K itself remains an explicit input. -/
def boundedInternalSetNaturalFreeFormulaWithBoundWitness (n : ℕ) :
    Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏ membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph n #2 ⋏ boundedInternalSetFormulaWitness.subst ![#3, #2, #4, #1, #0])))

theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded (n : ℕ) :
    IsMembershipBounded (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.bex #2 (.bex #3 (.bex #4 (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetFormulaWitness_membershipBounded.subst _)))))

/-- A supplied support contains one finite native free bound as well as
the parser witnesses. Arguments p, W; the free-name set omega is never a
literal input or a supposed HF certificate. -/
def boundedInternalSetNaturalFreeFormulaWitness (n : ℕ) : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 ((boundedInternalSetNaturalFreeFormulaWithBoundWitness n).subst ![#0, #1, #2])

theorem boundedInternalSetNaturalFreeFormulaWitness_membershipBounded (n : ℕ) :
    IsMembershipBounded (boundedInternalSetNaturalFreeFormulaWitness n) :=
  .bex #1 ((boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded n).subst _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff (n : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) ↔
      e 0 ∈ (ω : V) ∧ ∃ N ∈ e 2, ∃ P ∈ e 2, ∃ U ∈ e 2,
        N = (n : V) ∧ V ⊧/![e 0, N, e 1, P, U] boundedInternalSetFormulaWitness := by
  have hVec (U P : V) :
      Semiterm.val (U :> P :> (n : V) :> e) Empty.elim ∘
        (![#3, #2, #4, #1, #0] : Fin 5 → Semiterm ℒₛₑₜ Empty 6) =
        ![e 0, (n : V), e 1, P, U] := by
    funext i; fin_cases i <;> rfl
  simp [-Defined.eval_iff, boundedInternalSetNaturalFreeFormulaWithBoundWitness,
    eval_boundedNaturalGraph_iff, eval_boundedNumeralGraph_iff,
    -eval_boundedInternalSetFormulaWitness_iff, hVec]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetNaturalFreeFormulaWitness_iff (n : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetNaturalFreeFormulaWitness n) ↔
      ∃ K ∈ e 1, V ⊧/![K, e 0, e 1] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  simp [-Defined.eval_iff, boundedInternalSetNaturalFreeFormulaWitness]

theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support (n : ℕ)
    {K p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![K, p, W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) :
    V ⊧/![K, p, D] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  obtain ⟨hK, N, hN, P, hP, U, hU, hEq, hParse⟩ :=
    (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K, p, W]).mp h
  exact (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K, p, D]).mpr
    ⟨hK, N, hWD _ hN, P, hWD _ hP, U, hWD _ hU, hEq, hParse⟩

theorem boundedInternalSetNaturalFreeFormulaWitness_mono_support (n : ℕ)
    {p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![p, W] (boundedInternalSetNaturalFreeFormulaWitness n)) :
    V ⊧/![p, D] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  obtain ⟨K, hK, hParse⟩ := (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p, W]).mp h
  exact (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p, D]).mpr
    ⟨K, hWD _ hK, boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hWD hParse⟩


theorem boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound (n : ℕ) {K p W : V}
    (h : V ⊧/![K, p, W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) :
    K ∈ (ω : V) ∧ IsInternalSetFormula K (n : V) p := by
  obtain ⟨hK, N, _hN, P, _hP, U, _hU, hEq, hParse⟩ :=
    (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K, p, W]).mp h
  exact ⟨hK, hEq ▸ boundedInternalSetFormulaWitness_sound hParse⟩

theorem boundedInternalSetNaturalFreeFormulaWitness_sound (n : ℕ) {p W : V}
    (h : V ⊧/![p, W] (boundedInternalSetNaturalFreeFormulaWitness n)) :
    IsInternalSetFormula (ω : V) (n : V) p := by
  obtain ⟨K, _hK, hParse⟩ := (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p, W]).mp h
  obtain ⟨hK, hp⟩ := boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound n hParse
  exact hp.mono_free (IsOrdinal.ω.transitive K hK)

theorem exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness (n : ℕ) {K p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![K, p, W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n) := by
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨P, hP, U, hU, hParse⟩ := hp.exists_hf_bounded_certificate hpHF
  let values : Fin 3 → V := ![(n : V), P, U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω n), hP, hU, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 3) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨W, hW, (eval_boundedInternalSetNaturalFreeFormulaWithBoundWitness_iff n ![K, p, W]).mpr
    ⟨hK, (n : V), hMem 0, P, hMem 1, U, hMem 2, rfl, hParse⟩⟩

theorem exists_hf_boundedInternalSetNaturalFreeFormulaWitness (n : ℕ) {p : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p, W] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  obtain ⟨K, hK, hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨C, hC, hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness n hK hpK
  let W : V := insert K C
  have hW : W ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
    (mem_cumulativeHierarchy_omega_of_mem_omega hK) hC
  refine ⟨W, hW, (eval_boundedInternalSetNaturalFreeFormulaWitness_iff n ![p, W]).mpr
    ⟨K, mem_insert.mpr (.inl rfl), ?_⟩⟩
  exact boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n
    (fun x hx ↦ mem_insert.mpr (.inr hx)) hParse
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLeastFreeBoundSupport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The positive bounded term test recognizes the exact least native
free bound, including internally nonstandard contexts and indices. -/
theorem eval_boundedInternalSetTermLeastFreeBound_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermLeastFreeBound ↔
      IsInternalSetTermLeastFreeBound (e 0) (e 1) (e 2) := by
  rw [eval_boundedInternalSetTermLeastFreeBound_iff_raw]
  constructor
  · rintro ⟨hn, hk, h⟩
    rcases h with ⟨i, hi, ht, hLabel⟩ | ⟨i, hi, ht, hLabel⟩
    · rw [ht, hLabel]
      exact isInternalSetTermLeastFreeBound_bvar_iff.mpr ⟨hn, hi, rfl⟩
    · have hiω := IsOrdinal.ω.transitive (e 2) hk i hi
      rw [ht, hLabel]
      exact isInternalSetTermLeastFreeBound_fvar_iff.mpr ⟨hn, hiω, rfl⟩
  · intro hLeast
    obtain ⟨hn, h⟩ := isInternalSetTermLeastFreeBound_iff.mp hLeast
    refine ⟨hn, hLeast.1, ?_⟩
    rcases h with ⟨i, hi, ht, hLabel⟩ | ⟨i, _hi, ht, hLabel⟩
    · exact Or.inl ⟨i, hi, ht, hLabel⟩
    · exact Or.inr ⟨i, hLabel.symm ▸ mem_succ_self i, ht, hLabel⟩


private theorem stage_pair_parts {N a b : V} (hN : IsOrdinal N)
    (h : ⟨a, b⟩ₖ ∈ cumulativeHierarchy N) :
    a ∈ cumulativeHierarchy N ∧ b ∈ cumulativeHierarchy N :=
  ⟨by simpa only [kpair.π₁_kpair] using hN.kpair_fst_mem_cumulativeHierarchy h,
    by simpa only [kpair.π₂_kpair] using hN.kpair_snd_mem_cumulativeHierarchy h⟩

private theorem stage_atom_parts {N tag r t u : V} (hN : IsOrdinal N)
    (h : ⟨tag, ⟨(2 : V), ⟨r, ⟨t, ⟨u, (∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∈ cumulativeHierarchy N) :
    r ∈ cumulativeHierarchy N ∧ t ∈ cumulativeHierarchy N ∧ u ∈ cumulativeHierarchy N := by
  have hArgs := (stage_pair_parts hN (stage_pair_parts hN h).2).2
  have hR := stage_pair_parts hN hArgs
  have hT := stage_pair_parts hN hR.2
  exact ⟨hR.1, hT.1, (stage_pair_parts hN hT.2).1⟩

private theorem stage_union_parts {N k a b : V} (hN : IsOrdinal N)
    (hk : k ∈ cumulativeHierarchy N) (hEq : k = a ∪ b) :
    a ∈ cumulativeHierarchy N ∧ b ∈ cumulativeHierarchy N := by
  rw [hEq] at hk
  exact ⟨hN.mem_cumulativeHierarchy_of_subset hk (subset_union_left a b),
    hN.mem_cumulativeHierarchy_of_subset hk (subset_union_right a b)⟩

private theorem clause_with_stage_support {N C n p k : V} (hN : IsOrdinal N)
    (hC : C ∈ cumulativeHierarchy N) (hp : p ∈ cumulativeHierarchy N)
    (hk : k ∈ cumulativeHierarchy N)
    (h : internalSetLeastFreeBoundCertificateClause C n p k) :
    internalSetLeastFreeBoundClauseWithSupport C n p k (cumulativeHierarchy N) := by
  obtain ⟨hn, hkω, h⟩ := h
  refine ⟨hn, hkω, ?_⟩
  have hTrans := cumulativeHierarchy_isTransitive hN
  rcases h with h | h | h | h | h | h | h | h
  · obtain ⟨r, t, u, a, b, rfl, hr, ht, hu, hEq⟩ := h
    obtain ⟨hrU, htU, huU⟩ := stage_atom_parts hN hp
    obtain ⟨haU, hbU⟩ := stage_union_parts hN hk hEq
    left
    exact ⟨r, hrU, t, htU, u, huU, a, haU, b, hbU, hr, rfl,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, t, a]).mpr ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, u, b]).mpr hu, hEq⟩
  · obtain ⟨r, t, u, a, b, rfl, hr, ht, hu, hEq⟩ := h
    obtain ⟨hrU, htU, huU⟩ := stage_atom_parts hN hp
    obtain ⟨haU, hbU⟩ := stage_union_parts hN hk hEq
    right; left
    exact ⟨r, hrU, t, htU, u, huU, a, haU, b, hbU, hr, rfl,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, t, a]).mpr ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, u, b]).mpr hu, hEq⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · obtain ⟨a, b, l, m, rfl, ha, hb, hEq⟩ := h
    have hArgs := (stage_pair_parts hN hp).2
    obtain ⟨haU, hbU⟩ := stage_pair_parts hN hArgs
    obtain ⟨hlU, hmU⟩ := stage_union_parts hN hk hEq
    right; right; right; right; left
    exact ⟨a, haU, b, hbU, l, hlU, m, hmU, rfl, ha, hb, hEq⟩
  · obtain ⟨a, b, l, m, rfl, ha, hb, hEq⟩ := h
    have hArgs := (stage_pair_parts hN hp).2
    obtain ⟨haU, hbU⟩ := stage_pair_parts hN hArgs
    obtain ⟨hlU, hmU⟩ := stage_union_parts hN hk hEq
    right; right; right; right; right; left
    exact ⟨a, haU, b, hbU, l, hlU, m, hmU, rfl, ha, hb, hEq⟩
  · obtain ⟨a, rfl, hRow⟩ := h
    have haU := (stage_pair_parts hN hp).2
    have hRowU := hTrans.transitive C hC _ hRow
    have hSuccU := (stage_pair_parts hN (stage_pair_parts hN hRowU).1).1
    right; right; right; right; right; right; left
    exact ⟨a, haU, hSuccU, rfl, hRow⟩
  · obtain ⟨a, rfl, hRow⟩ := h
    have haU := (stage_pair_parts hN hp).2
    have hRowU := hTrans.transitive C hC _ hRow
    have hSuccU := (stage_pair_parts hN (stage_pair_parts hN hRowU).1).1
    right; right; right; right; right; right; right
    exact ⟨a, haU, hSuccU, rfl, hRow⟩

/-- One earlier hierarchy stage supports every actual row and local
witness at once. Raw constructor arguments are pair components; union
labels are subsets of the root label; successor contexts occur in actual
child rows. No family of witness choices or external enumeration is used. -/
theorem IsInternalSetLeastFreeBoundCertificate.exists_hf_supported_certificate {C : V}
    (hC : IsInternalSetLeastFreeBoundCertificate C)
    (hCHF : C ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      IsSupportedInternalSetLeastFreeBoundCertificate C U := by
  obtain ⟨N, hN, hCN⟩ := (mem_cumulativeHierarchy_limit isLimitOrdinal_omega).mp hCHF
  have hNOrd := IsOrdinal.nat hN
  have hTrans := cumulativeHierarchy_isTransitive hNOrd
  refine ⟨cumulativeHierarchy N, cumulativeHierarchy_mem_of_mem IsOrdinal.ω hN, ?_⟩
  intro z hz
  obtain ⟨n, p, k, rfl, hClause⟩ := hC z hz
  have hRowU := hTrans.transitive C hCN _ hz
  obtain ⟨hKeyU, hkU⟩ := stage_pair_parts hNOrd hRowU
  obtain ⟨hnU, hpU⟩ := stage_pair_parts hNOrd hKeyU
  exact ⟨n, hnU, p, hpU, k, hkU, ⟨n, p⟩ₖ, hKeyU, rfl, rfl,
    clause_with_stage_support hNOrd hCN hpU hkU hClause⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLeastFreeBoundBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Forgetting finite support bounds retains the exact native grammar and
least-label equations. Positive term checking, rather than a negated
formula parser, accounts for every atomic free-name occurrence. -/
theorem internalSetLeastFreeBoundClauseWithSupport.forget {C n p k U : V}
    (h : internalSetLeastFreeBoundClauseWithSupport C n p k U) :
    internalSetLeastFreeBoundCertificateClause C n p k := by
  refine ⟨h.1, h.2.1, ?_⟩
  rcases h.2.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r, _hr, t, _ht, u, _hu, a, _ha, b, _hb, hr, hp, ht, hu, hk⟩ := h
    exact .inl ⟨r, t, u, a, b, hp, hr,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, t, a]).mp ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, u, b]).mp hu, hk⟩
  · obtain ⟨r, _hr, t, _ht, u, _hu, a, _ha, b, _hb, hr, hp, ht, hu, hk⟩ := h
    exact .inr (.inl ⟨r, t, u, a, b, hp, hr,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, t, a]).mp ht,
      (eval_boundedInternalSetTermLeastFreeBound_iff ![n, u, b]).mp hu, hk⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a, _ha, b, _hb, l, _hl, m, _hm, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a, b, l, m, hBody⟩))))
  · obtain ⟨a, _ha, b, _hb, l, _hl, m, _hm, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨a, b, l, m, hBody⟩)))))
  · obtain ⟨a, _ha, _hn, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a, hBody⟩))))))
  · obtain ⟨a, _ha, _hn, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, hBody⟩))))))

theorem IsSupportedInternalSetLeastFreeBoundCertificate.forget {C U : V}
    (h : IsSupportedInternalSetLeastFreeBoundCertificate C U) :
    IsInternalSetLeastFreeBoundCertificate C := by
  intro z hz
  obtain ⟨n, _hn, p, _hp, k, _hk, x, _hx, hRow, hKey, hLocal⟩ := h z hz
  exact ⟨n, p, k, by simpa only [hKey] using hRow, hLocal.forget⟩


/-- Soundness uses the actual root row and native rank induction behind
the semantic certificate. Neither selected support is assumed HF. -/
theorem boundedInternalSetLeastFreeBoundWitness_sound {n p k W : V}
    (h : V ⊧/![n, p, k, W] boundedInternalSetLeastFreeBoundWitness) :
    IsInternalSetLeastFreeBound n p k := by
  obtain ⟨C, _hC, U, _hU, hCert, hRoot⟩ :=
    (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n, p, k, W]).mp h
  exact hCert.forget.sound hRoot

/-- Every actual least bound, including native nonstandard contexts and
codes, has a common HF container for the literal bounded certificate.
No external enumeration of syntax or object-level choice is used. -/
theorem exists_hf_boundedInternalSetLeastFreeBoundWitness {n p k : V}
    (hk : IsInternalSetLeastFreeBound n p k) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![n, p, k, W] boundedInternalSetLeastFreeBoundWitness := by
  obtain ⟨C, hCHF, hC, hRoot⟩ := hk.exists_hf_certificate
  obtain ⟨U, hU, hSupported⟩ := hC.exists_hf_supported_certificate hCHF
  let W : V := doubleton C U
  refine ⟨W, isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hCHF hU, ?_⟩
  exact (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n, p, k, W]).mpr
    ⟨C, by simp [W], U, by simp [W], hSupported, hRoot⟩

theorem isInternalSetLeastFreeBound_iff_hf_bounded_certificate {n p k : V} :
    IsInternalSetLeastFreeBound n p k ↔
      ∃ W ∈ cumulativeHierarchy (ω : V),
        V ⊧/![n, p, k, W] boundedInternalSetLeastFreeBoundWitness :=
  ⟨exists_hf_boundedInternalSetLeastFreeBoundWitness,
    fun ⟨_W, _hW, hAccept⟩ ↦ boundedInternalSetLeastFreeBoundWitness_sound hAccept⟩

@[simp] theorem eval_internalSetLeastFreeBoundCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔
      IsInternalSetLeastFreeBound (e 0) (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, W] boundedInternalSetLeastFreeBoundWitness := by
    simp [-Defined.eval_iff, internalSetLeastFreeBoundCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨W, hAccept⟩
    exact boundedInternalSetLeastFreeBoundWitness_sound hAccept
  · intro hk
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetLeastFreeBoundWitness hk
    exact ⟨W, hAccept⟩

instance internalSetLeastFreeBoundCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound via internalSetLeastFreeBoundCertificateGraph :=
  ⟨eval_internalSetLeastFreeBoundCertificateGraph_iff⟩

theorem eval_internalSetLeastFreeBoundCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetLeastFreeBoundCertificateGraph ↔
      V ⊧/e IsInternalSetLeastFreeBound.dfn := by simp

theorem boundedInternalSetLeastFreeBoundWitness_input_hf {n p k W : V}
    (h : V ⊧/![n, p, k, W] boundedInternalSetLeastFreeBoundWitness) :
    p ∈ cumulativeHierarchy (ω : V) := by
  have hk := boundedInternalSetLeastFreeBoundWitness_sound h
  exact hk.2.1.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive k hk.1)
end
end FFL.FirstOrder.SetTheory
