module

public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Model.Basic

/-!
# Membership-Bounded (`Δ₀`) Set Predicates and Operations

Constructs explicitly membership-bounded (`IsMembershipBounded`) graph formulas for fundamental
set-theoretic predicates and operations—subset, emptiness, transitivity, ordinals, doubletons,
singletons, insertion, Kuratowski ordered pairs, function-space membership, natural numbers and
standard numerals, union, intersection, projections, lookup, domain, range, and Cartesian
product—and proves their absoluteness for transitive sets and classes.

## References

- [Jec03, Chapter 12]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Bounded predicates and transitive-class absoluteness -/

section BoundedSetPredicates

/-- The standard subset formula is membership-bounded. -/
theorem isSubsetOf_membershipBounded : IsMembershipBounded isSubsetOf :=
  .ball #0 (.rel Language.Set.Rel.mem ![#0, #2])

/-- Transitivity is expressed by two nested membership-bounded quantifiers. -/
theorem isTransitive_membershipBounded : IsMembershipBounded IsTransitive.dfn :=
  .ball #0 (isSubsetOf_membershipBounded.subst ![#0, #1])

/-- The ordinal predicate is membership-bounded. -/
theorem isOrdinal_membershipBounded : IsMembershipBounded IsOrdinal.dfn := by
  apply IsMembershipBounded.and
  · exact isTransitive_membershipBounded.subst ![#0]
  · exact .ball #0 (.ball #1 (.or (.rel Language.Set.Rel.mem ![#1, #0])
      (.or (.rel Language.Eq.eq ![#1, #0]) (.rel Language.Set.Rel.mem ![#0, #1]))))

/-- Bounded empty-set predicate `∀ y ∈ x, ⊥`. -/
def boundedIsEmpty : Semisentence ℒₛₑₜ 1 := membershipBall #0 ⊥

theorem boundedIsEmpty_membershipBounded : IsMembershipBounded boundedIsEmpty := .ball #0 .falsum

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_boundedIsEmpty_iff (e : Fin 1 → V) :
    V ⊧/e boundedIsEmpty ↔ IsEmpty (e 0) := by
  simp [boundedIsEmpty, eval_membershipBall, IsEmpty]

theorem eval_boundedIsEmpty_iff_isEmpty (e : Fin 1 → V) :
    V ⊧/e boundedIsEmpty ↔ V ⊧/e isEmpty := by
  simp [eval_boundedIsEmpty_iff, isEmpty, IsEmpty]

theorem eval_isSubsetOf_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 2 → U) :
    U ⊧/e isSubsetOf ↔ V ⊧/(fun i ↦ (e i).val) isSubsetOf :=
  isSubsetOf_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_boundedIsEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e boundedIsEmpty ↔ V ⊧/(fun i ↦ (e i).val) boundedIsEmpty :=
  boundedIsEmpty_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_isTransitive_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e IsTransitive.dfn ↔ V ⊧/(fun i ↦ (e i).val) IsTransitive.dfn :=
  isTransitive_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem eval_isOrdinal_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e IsOrdinal.dfn ↔ V ⊧/(fun i ↦ (e i).val) IsOrdinal.dfn :=
  isOrdinal_membershipBounded.eval_subtype_iff hU e Empty.elim

theorem subset_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    a ⊆ b ↔ a.val ⊆ b.val := by
  simpa [isSubsetOf, subset_def] using eval_isSubsetOf_subtype_iff hU ![a, b]

theorem isEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsEmpty a ↔ IsEmpty a.val := by
  simpa only [eval_boundedIsEmpty_iff, Matrix.cons_val_zero] using
    eval_boundedIsEmpty_subtype_iff hU ![a]

theorem isTransitive_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsTransitive a ↔ IsTransitive a.val := by
  simpa [IsTransitive.dfn, isTransitive_def, isSubsetOf, subset_def] using
    eval_isTransitive_subtype_iff hU ![a]

theorem isOrdinal_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) : IsOrdinal a ↔ IsOrdinal a.val := by
  simpa [IsOrdinal.dfn, IsTransitive.dfn, isOrdinal_iff, isTransitive_def,
    isSubsetOf, subset_def] using eval_isOrdinal_subtype_iff hU ![a]

theorem eval_isEmpty_subtype_iff {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 1 → U) :
    U ⊧/e isEmpty ↔ V ⊧/(fun i ↦ (e i).val) isEmpty := by
  simpa [isEmpty, IsEmpty] using isEmpty_subtype_iff hU (e 0)

end BoundedSetPredicates

/-! ### Relativized evaluation of bounded formulas -/

section BoundedSetEvaluation

variable {V : Type*} [SetStructure V]

local instance boundedSetElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- Relativizing a membership-bounded formula to a transitive set preserves truth on members. -/
theorem IsMembershipBounded.evalInSet_iff {ξ : Type*} {n : ℕ}
    {A : V} (hA : ∀ a ∈ A, ∀ b ∈ a, b ∈ A)
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) :
    evalInSet A e ε φ ↔ Semiformula.Eval e ε φ := by
  let eA : Fin n → {x : V // x ∈ A} := fun i ↦ ⟨e i, he i⟩
  let εA : ξ → {x : V // x ∈ A} := fun i ↦ ⟨ε i, hε i⟩
  have hInside := evalInSet_iff_subtype A φ eA εA
  have hAbsolute := hφ.eval_subtype_iff (U := {x : V | x ∈ A}) hA eA εA
  exact hInside.symm.trans hAbsolute

/-- Sentence form of bounded absoluteness. -/
theorem IsMembershipBounded.setModelsSentence_iff {A : V}
    (hA : ∀ a ∈ A, ∀ b ∈ a, b ∈ A)
    {σ : Sentence ℒₛₑₜ} (hσ : IsMembershipBounded σ) :
    setModelsSentence A σ ↔ V ⊧/![] σ :=
  hσ.evalInSet_iff hA ![] Empty.elim (fun i ↦ Fin.elim0 i) (fun i ↦ nomatch i)

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsMembershipBounded.mem_truthSet_iff {ξ : Type*} {A X z : V}
    (hA : IsTransitive A) (hXA : X ⊆ A) (ε : ξ → V)
    (hε : ∀ i, ε i ∈ A) {φ : Semiformula ℒₛₑₜ ξ 1}
    (hφ : IsMembershipBounded φ) :
    z ∈ setFormulaTruthSet A X ε φ ↔ z ∈ X ∧ Semiformula.Eval ![z] ε φ := by
  rw [mem_setFormulaTruthSet]
  constructor
  · rintro ⟨hz, hEval⟩
    exact ⟨hz, (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
      ![z] ε (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hXA z hz) hε).mp hEval⟩
  · rintro ⟨hz, hEval⟩
    exact ⟨hz, (hφ.evalInSet_iff (fun a ha b hb ↦ hA.transitive a ha b hb)
      ![z] ε (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hXA z hz) hε).mpr hEval⟩

end BoundedSetEvaluation

/-! ### Bounded doubleton, singleton, insert, and Kuratowski pair graphs -/

section BoundedSetConstructions

variable {ξ : Type*} {n : ℕ}

def boundedDoubletonGraph (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![x, z] ⋏
    (Semiformula.rel Language.Set.Rel.mem ![y, z] ⋏
      membershipBall z
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift x] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift y]))

def boundedSingletonGraph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedDoubletonGraph z x x

def boundedInsertGraph (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![x, z] ⋏
    (membershipBall y (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift z]) ⋏
      membershipBall z
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift x] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift y]))

def boundedKPairGraph (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex z (membershipBex (Rew.bShift z)
    (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift x)) ⋏
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift x)) (Rew.bShift (Rew.bShift y)) ⋏
        boundedDoubletonGraph (Rew.bShift (Rew.bShift z)) #1 #0)))

theorem boundedDoubletonGraph_membershipBounded (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDoubletonGraph z x y) :=
  .and (.rel _ _) (.and (.rel _ _) (.ball z (.or (.rel _ _) (.rel _ _))))

theorem boundedSingletonGraph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSingletonGraph z x) :=
  boundedDoubletonGraph_membershipBounded z x x

theorem boundedInsertGraph_membershipBounded (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInsertGraph z x y) :=
  .and (.rel _ _) (.and (.ball y (.rel _ _)) (.ball z (.or (.rel _ _) (.rel _ _))))

theorem boundedKPairGraph_membershipBounded (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedKPairGraph z x y) :=
  .bex z (.bex (Rew.bShift z)
    (.and (boundedSingletonGraph_membershipBounded _ _)
      (.and (boundedDoubletonGraph_membershipBounded _ _ _)
        (boundedDoubletonGraph_membershipBounded _ _ _))))

def boundedDoubleton : Semisentence ℒₛₑₜ 3 := boundedDoubletonGraph #0 #1 #2

def boundedSingleton : Semisentence ℒₛₑₜ 2 := boundedSingletonGraph #0 #1

def boundedInsert : Semisentence ℒₛₑₜ 3 := boundedInsertGraph #0 #1 #2

def boundedKPair : Semisentence ℒₛₑₜ 3 := boundedKPairGraph #0 #1 #2

theorem boundedDoubleton_membershipBounded : IsMembershipBounded boundedDoubleton :=
  boundedDoubletonGraph_membershipBounded _ _ _

theorem boundedSingleton_membershipBounded : IsMembershipBounded boundedSingleton :=
  boundedSingletonGraph_membershipBounded _ _

theorem boundedInsert_membershipBounded : IsMembershipBounded boundedInsert :=
  boundedInsertGraph_membershipBounded _ _ _

theorem boundedKPair_membershipBounded : IsMembershipBounded boundedKPair :=
  boundedKPairGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedDoubletonGraph_iff
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedDoubletonGraph z x y) ↔
      z.val e ε = doubleton (x.val e ε) (y.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedDoubletonGraph z x y) ↔
      x.val e ε ∈ z.val e ε ∧ y.val e ε ∈ z.val e ε ∧
        ∀ w ∈ z.val e ε, w = x.val e ε ∨ w = y.val e ε := by
    simp [boundedDoubletonGraph, eval_membershipBall]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hx, hy, hBound⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_doubleton_iff]
    constructor
    · exact hBound w
    · rintro (rfl | rfl)
      · exact hx
      · exact hy
  · intro h
    rw [h]
    simp

theorem eval_boundedSingletonGraph_iff
    (z x : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSingletonGraph z x) ↔
      z.val e ε = ({x.val e ε} : V) := by
  simpa only [boundedSingletonGraph, singleton_def] using
    eval_boundedDoubletonGraph_iff z x x e ε

theorem eval_boundedInsertGraph_iff
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInsertGraph z x y) ↔
      z.val e ε = insert (x.val e ε) (y.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedInsertGraph z x y) ↔
      x.val e ε ∈ z.val e ε ∧
        (∀ w ∈ y.val e ε, w ∈ z.val e ε) ∧
        ∀ w ∈ z.val e ε, w = x.val e ε ∨ w ∈ y.val e ε := by
    simp [boundedInsertGraph, eval_membershipBall]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hx, hSub, hBound⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_insert]
    constructor
    · exact hBound w
    · rintro (rfl | hw)
      · exact hx
      · exact hSub w hw
  · intro h
    rw [h]
    refine ⟨mem_insert.mpr (Or.inl rfl), ?_, ?_⟩
    · intro w hw
      exact mem_insert.mpr (Or.inr hw)
    · intro w hw
      exact mem_insert.mp hw

theorem eval_boundedKPairGraph_iff
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedKPairGraph z x y) ↔
      z.val e ε = ⟨x.val e ε, y.val e ε⟩ₖ := by
  have hEval : Semiformula.Eval e ε (boundedKPairGraph z x y) ↔
      ∃ s ∈ z.val e ε, ∃ t ∈ z.val e ε,
        s = ({x.val e ε} : V) ∧
        t = doubleton (x.val e ε) (y.val e ε) ∧
        z.val e ε = doubleton s t := by
    simp [boundedKPairGraph, eval_membershipBex, eval_boundedSingletonGraph_iff,
      eval_boundedDoubletonGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨s, _hs, t, _ht, hs, ht, hEq⟩
    rw [hs, ht] at hEq
    simpa [kpair, ← pair_eq_doubleton] using hEq
  · intro h
    refine ⟨{x.val e ε}, ?_, doubleton (x.val e ε) (y.val e ε), ?_,
      rfl, rfl, ?_⟩
    · simp [h, kpair]
    · simp [h, kpair, ← pair_eq_doubleton]
    · simpa [kpair, ← pair_eq_doubleton] using h

theorem eval_boundedDoubleton_iff (e : Fin 3 → V) :
    V ⊧/e boundedDoubleton ↔ e 0 = doubleton (e 1) (e 2) :=
  eval_boundedDoubletonGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedSingleton_iff (e : Fin 2 → V) :
    V ⊧/e boundedSingleton ↔ e 0 = ({e 1} : V) :=
  eval_boundedSingletonGraph_iff #0 #1 e Empty.elim

theorem eval_boundedInsert_iff (e : Fin 3 → V) :
    V ⊧/e boundedInsert ↔ e 0 = insert (e 1) (e 2) :=
  eval_boundedInsertGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedKPair_iff (e : Fin 3 → V) :
    V ⊧/e boundedKPair ↔ e 0 = ⟨e 1, e 2⟩ₖ :=
  eval_boundedKPairGraph_iff #0 #1 #2 e Empty.elim

instance boundedDoubleton.defined :
    ℒₛₑₜ-function₂[V] doubleton via boundedDoubleton :=
  ⟨eval_boundedDoubleton_iff⟩

instance boundedSingleton.defined :
    ℒₛₑₜ-function₁[V] singleton via boundedSingleton :=
  ⟨eval_boundedSingleton_iff⟩

instance boundedInsert.defined :
    ℒₛₑₜ-function₂[V] insert via boundedInsert :=
  ⟨eval_boundedInsert_iff⟩

instance boundedKPair.defined :
    ℒₛₑₜ-function₂[V] kpair via boundedKPair :=
  ⟨eval_boundedKPair_iff⟩

end BoundedSetConstructions

/-! ### Bounded function-space membership -/

section BoundedSetFunctions

variable {ξ : Type*} {n : ℕ}

/-- Membership of an ordered pair `⟨x, y⟩ₖ` in a raw relation `R`, bounded by `R`. -/
def boundedPairMemGraph (R x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (boundedKPairGraph #0 (Rew.bShift x) (Rew.bShift y))

theorem boundedPairMemGraph_membershipBounded (R x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPairMemGraph R x y) :=
  .bex R (boundedKPairGraph_membershipBounded _ _ _)

/-- Bounded graph check for `f ∈ B ^ A`. -/
def boundedFunctionGraph (f A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall f
    (membershipBex (Rew.bShift A)
      (membershipBex (Rew.bShift (Rew.bShift B)) (boundedKPairGraph #2 #1 #0))) ⋏
  (membershipBall A
    (membershipBex (Rew.bShift B)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift f)) #1 #0)) ⋏
  membershipBall A
    (membershipBall (Rew.bShift B)
      (membershipBall (Rew.bShift (Rew.bShift B))
        ((boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #1 ⋏
          boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #0) 🡒
          Semiformula.rel Language.Eq.eq ![#1, #0]))))

theorem boundedFunctionGraph_membershipBounded (f A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedFunctionGraph f A B) :=
  .and (.ball f (.bex _ (.bex _ (boundedKPairGraph_membershipBounded _ _ _))))
    (.and (.ball A (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))
      (.ball A (.ball _ (.ball _
        ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _)).imp
          (.rel Language.Eq.eq ![#1, #0]))))))

def boundedFunction : Semisentence ℒₛₑₜ 3 := boundedFunctionGraph #0 #1 #2

theorem boundedFunction_membershipBounded : IsMembershipBounded boundedFunction :=
  boundedFunctionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedPairMemGraph_iff (e : Fin n → V) (ε : ξ → V)
    (R x y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Eval e ε (boundedPairMemGraph R x y) ↔
      ⟨x.val e ε, y.val e ε⟩ₖ ∈ R.val e ε := by
  simp [boundedPairMemGraph, eval_boundedKPairGraph_iff]

theorem eval_boundedFunctionGraph_iff_rows (e : Fin n → V) (ε : ξ → V)
    (f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Eval e ε (boundedFunctionGraph f A B) ↔
      (∀ p ∈ f.val e ε, ∃ x ∈ A.val e ε, ∃ y ∈ B.val e ε, p = ⟨x, y⟩ₖ) ∧
      (∀ x ∈ A.val e ε, ∃ y ∈ B.val e ε, ⟨x, y⟩ₖ ∈ f.val e ε) ∧
      (∀ x ∈ A.val e ε, ∀ y ∈ B.val e ε, ∀ z ∈ B.val e ε,
        ⟨x, y⟩ₖ ∈ f.val e ε → ⟨x, z⟩ₖ ∈ f.val e ε → y = z) := by
  simp [boundedFunctionGraph, eval_boundedKPairGraph_iff]

@[simp] theorem eval_boundedFunctionGraph_iff (e : Fin n → V) (ε : ξ → V)
    (f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Eval e ε (boundedFunctionGraph f A B) ↔
      f.val e ε ∈ B.val e ε ^ A.val e ε := by
  rw [eval_boundedFunctionGraph_iff_rows]
  constructor
  · rintro ⟨hRows, hTotal, hUnique⟩
    have hProd : f.val e ε ⊆ A.val e ε ×ˢ B.val e ε := by
      intro p hp
      simpa only [mem_prod_iff] using hRows p hp
    apply mem_function.intro hProd
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hTotal x hx
    refine ⟨y, hxy, ?_⟩
    intro z hxz
    have hz : z ∈ B.val e ε := by
      have hzProd := hProd _ hxz
      have hBoth : x ∈ A.val e ε ∧ z ∈ B.val e ε := by simpa using hzProd
      exact hBoth.2
    exact hUnique x hx z hz y hy hxz hxy
  · intro hf
    refine ⟨?_, exists_of_mem_function hf, ?_⟩
    · intro p hp
      simpa only [mem_prod_iff] using subset_prod_of_mem_function hf p hp
    · intro x hx y _hy z _hz hxy hxz
      exact (exists_unique_of_mem_function hf x hx).unique hxy hxz

@[simp] theorem eval_boundedFunction_iff (e : Fin 3 → V) :
    V ⊧/e boundedFunction ↔ e 0 ∈ e 2 ^ e 1 := by
  simp [boundedFunction]

instance boundedFunction.defined :
    ℒₛₑₜ-relation₃[V] (fun f A B ↦ f ∈ B ^ A) via boundedFunction :=
  ⟨eval_boundedFunction_iff⟩

end BoundedSetFunctions

/-! ### Bounded natural numbers and numerals -/

section BoundedSetNaturals

variable {ξ : Type*} {n : ℕ}

def boundedZeroOrSuccessorGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall t ⊥ ⋎ membershipBex t (boundedInsertGraph (Rew.bShift t) #0 #0)

theorem boundedZeroOrSuccessorGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedZeroOrSuccessorGraph t) :=
  .or (.ball t .falsum) (.bex t (boundedInsertGraph_membershipBounded _ _ _))

def boundedNaturalGraph (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![t] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (boundedZeroOrSuccessorGraph t ⋏ membershipBall t (boundedZeroOrSuccessorGraph #0))

theorem boundedNaturalGraph_membershipBounded (t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedNaturalGraph t) :=
  .and (isOrdinal_membershipBounded.apply ![t])
    (.and (boundedZeroOrSuccessorGraph_membershipBounded t)
      (.ball t (boundedZeroOrSuccessorGraph_membershipBounded #0)))

def boundedNatural : Semisentence ℒₛₑₜ 1 := boundedNaturalGraph #0

theorem boundedNatural_membershipBounded : IsMembershipBounded boundedNatural :=
  boundedNaturalGraph_membershipBounded #0

def boundedNumeralGraph {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  match k with
  | 0 => membershipBall t ⊥
  | k + 1 => membershipBex t
      (boundedNumeralGraph k #0 ⋏ boundedInsertGraph (Rew.bShift t) #0 #0)

theorem boundedNumeralGraph_membershipBounded {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedNumeralGraph k t) := by
  induction k generalizing n with
  | zero => exact .ball t .falsum
  | succ k ih => exact .bex t (.and (ih #0) (boundedInsertGraph_membershipBounded _ _ _))

def boundedNumeral (k : ℕ) : Semisentence ℒₛₑₜ 1 := boundedNumeralGraph k #0

theorem boundedNumeral_membershipBounded (k : ℕ) : IsMembershipBounded (boundedNumeral k) :=
  boundedNumeralGraph_membershipBounded k #0

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedZeroOrSuccessorGraph_iff (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedZeroOrSuccessorGraph t) ↔
      t.val e ε = ∅ ∨ ∃ u ∈ t.val e ε, t.val e ε = succ u := by
  have hEval : Semiformula.Eval e ε (boundedZeroOrSuccessorGraph t) ↔
      IsEmpty (t.val e ε) ∨ ∃ u ∈ t.val e ε, t.val e ε = insert u u := by
    simp [boundedZeroOrSuccessorGraph, eval_boundedInsertGraph_iff, IsEmpty]
  simpa only [isEmpty_iff_eq_empty, SetTheory.succ] using hEval

private theorem native_natural_zero_or_successor {a : V} (ha : a ∈ (ω : V)) :
    a = ∅ ∨ ∃ u ∈ a, a = succ u := by
  apply naturalNumber_induction
    (P := fun a : V ↦ a = ∅ ∨ ∃ u ∈ a, a = succ u) (by zdef) ?_ ?_ a ha
  · exact Or.inl rfl
  · intro u _hu _ih
    exact Or.inr ⟨u, mem_succ_self u, rfl⟩

private theorem omega_not_zero_or_successor :
    ¬ ((ω : V) = ∅ ∨ ∃ u ∈ (ω : V), (ω : V) = succ u) := by
  rintro (hZero | ⟨u, hu, hSucc⟩)
  · exact not_mem_empty (hZero ▸ empty_mem_ω (V := V))
  · have hNext := ω_succ_closed hu
    rw [← hSucc] at hNext
    exact mem_irrefl (ω : V) hNext

theorem eval_boundedNaturalGraph_iff (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedNaturalGraph t) ↔ t.val e ε ∈ (ω : V) := by
  have hEval : Semiformula.Eval e ε (boundedNaturalGraph t) ↔
      IsOrdinal (t.val e ε) ∧
        (t.val e ε = ∅ ∨ ∃ u ∈ t.val e ε, t.val e ε = succ u) ∧
        ∀ a ∈ t.val e ε, a = ∅ ∨ ∃ u ∈ a, a = succ u := by
    simp [boundedNaturalGraph, eval_boundedZeroOrSuccessorGraph_iff,
      Semiformula.eval_rew, Function.comp_def, Empty.eq_elim, Matrix.constant_eq_singleton]
  rw [hEval]
  constructor
  · rintro ⟨hOrd, hOuter, hEach⟩
    have := hOrd
    rcases IsOrdinal.mem_trichotomy (α := t.val e ε) (β := (ω : V)) with
      hNat | hEq | hOmega
    · exact hNat
    · exact (omega_not_zero_or_successor (hEq ▸ hOuter)).elim
    · exact (omega_not_zero_or_successor (hEach _ hOmega)).elim
  · intro hNat
    refine ⟨IsOrdinal.nat hNat, native_natural_zero_or_successor hNat, ?_⟩
    intro a ha
    exact native_natural_zero_or_successor (IsOrdinal.ω.transitive _ hNat a ha)

@[simp] theorem eval_boundedNatural_iff (e : Fin 1 → V) :
    V ⊧/e boundedNatural ↔ e 0 ∈ (ω : V) :=
  eval_boundedNaturalGraph_iff #0 e Empty.elim

instance boundedNatural.defined :
    ℒₛₑₜ-predicate[V] (fun a : V ↦ a ∈ (ω : V)) via boundedNatural :=
  ⟨eval_boundedNatural_iff⟩

theorem eval_boundedNumeralGraph_iff {ξ : Type*} {n : ℕ} (k : ℕ)
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedNumeralGraph k t) ↔ t.val e ε = (k : V) := by
  induction k generalizing n with
  | zero =>
    rw [boundedNumeralGraph, eval_membershipBall]
    change (∀ x ∈ t.val e ε, False) ↔ t.val e ε = (0 : V)
    rw [zero_def, ← isEmpty_iff_eq_empty]
    rfl
  | succ k ih =>
    have hEval : Semiformula.Eval e ε (boundedNumeralGraph (k + 1) t) ↔
        ∃ u ∈ t.val e ε, u = (k : V) ∧ t.val e ε = insert u u := by
      simp [boundedNumeralGraph, ih, eval_boundedInsertGraph_iff]
    rw [hEval, num_succ_def]
    constructor
    · rintro ⟨u, _hu, rfl, heq⟩
      exact heq
    · intro heq
      exact ⟨(k : V), heq ▸ mem_succ_self (k : V), rfl, heq⟩

@[simp] theorem eval_boundedNumeral_iff (k : ℕ) (e : Fin 1 → V) :
    V ⊧/e (boundedNumeral k) ↔ e 0 = (k : V) :=
  eval_boundedNumeralGraph_iff k #0 e Empty.elim

instance boundedNumeral.defined (k : ℕ) :
    ℒₛₑₜ-function₀[V] (k : V) via boundedNumeral k :=
  ⟨eval_boundedNumeral_iff k⟩

end BoundedSetNaturals

/-! ### Bounded union, intersection, projections, and function lookup -/

section BoundedSetOperations

variable {ξ : Type*} {n : ℕ}

def boundedSUnionMem (w x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex x (Semiformula.rel Language.Set.Rel.mem ![Rew.bShift w, #0])

def boundedSInterMem (w x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex x ⊤ ⋏
    membershipBall x (Semiformula.rel Language.Set.Rel.mem ![Rew.bShift w, #0])

def boundedSUnionSInterEq (x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall x (membershipBall #0
    (boundedSInterMem #0 (Rew.bShift (Rew.bShift x))))

theorem boundedSUnionMem_membershipBounded (w x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionMem w x) :=
  .bex x (.rel _ _)

theorem boundedSInterMem_membershipBounded (w x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSInterMem w x) :=
  .and (.bex x .verum) (.ball x (.rel _ _))

theorem boundedSUnionSInterEq_membershipBounded (x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionSInterEq x) :=
  .ball x (.ball #0 (boundedSInterMem_membershipBounded _ _))

def boundedSUnionGraph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedSUnionMem #0 (Rew.bShift x)) ⋏
    membershipBall x (membershipBall #0
      (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift z)]))

def boundedSInterGraph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedSInterMem #0 (Rew.bShift x)) ⋏
    membershipBall x (membershipBall #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) 🡒
        Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift z)]))

def boundedPi1Graph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift x) (membershipBex #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift (Rew.bShift x))) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2, #0]))) ⋏
    membershipBall x (membershipBall #0
      (boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) 🡒
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift (Rew.bShift z))])))

def boundedPi2Graph (z x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift x) (membershipBex #0
      ((boundedSInterMem #0 (Rew.bShift (Rew.bShift (Rew.bShift x))) 🡒
          boundedSUnionSInterEq (Rew.bShift (Rew.bShift (Rew.bShift x)))) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2, #0]))) ⋏
    membershipBall x (membershipBall #0
      ((boundedSInterMem #0 (Rew.bShift (Rew.bShift x)) 🡒
          boundedSUnionSInterEq (Rew.bShift (Rew.bShift x))) 🡒
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift (Rew.bShift z))])))

def boundedValueGraph (z f x : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (membershipBex (Rew.bShift f) (membershipBex #0 (membershipBex #0
      (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift x)))) #0 ⋏
        Semiformula.rel Language.Set.Rel.mem ![#3, #0])))) ⋏
    membershipBall f (membershipBall #0 (membershipBall #0
      (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift x))) #0 🡒
        membershipBall #0
          (Semiformula.rel Language.Set.Rel.mem ![#0,
            Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift z)))]))))

theorem boundedSUnionGraph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSUnionGraph z x) :=
  .and (.ball z (boundedSUnionMem_membershipBounded _ _))
    (.ball x (.ball #0 (.rel _ _)))

theorem boundedSInterGraph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSInterGraph z x) :=
  .and (.ball z (boundedSInterMem_membershipBounded _ _))
    (.ball x (.ball #0 ((boundedSInterMem_membershipBounded _ _).imp (.rel _ _))))

theorem boundedPi1Graph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPi1Graph z x) :=
  .and (.ball z (.bex _ (.bex #0
      (.and (boundedSInterMem_membershipBounded _ _) (.rel _ _)))))
    (.ball x (.ball #0
      ((boundedSInterMem_membershipBounded _ _).imp (.ball #0 (.rel _ _)))))

theorem boundedPi2Graph_membershipBounded (z x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPi2Graph z x) :=
  .and (.ball z (.bex _ (.bex #0
      (.and ((boundedSInterMem_membershipBounded _ _).imp
        (boundedSUnionSInterEq_membershipBounded _)) (.rel _ _)))))
    (.ball x (.ball #0
      (((boundedSInterMem_membershipBounded _ _).imp
        (boundedSUnionSInterEq_membershipBounded _)).imp (.ball #0 (.rel _ _)))))

theorem boundedValueGraph_membershipBounded (z f x : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedValueGraph z f x) :=
  .and (.ball z (.bex _ (.bex #0 (.bex #0
      (.and (boundedKPairGraph_membershipBounded _ _ _) (.rel _ _))))))
    (.ball f (.ball #0 (.ball #0
      ((boundedKPairGraph_membershipBounded _ _ _).imp (.ball #0 (.rel _ _))))))

def boundedSUnion : Semisentence ℒₛₑₜ 2 := boundedSUnionGraph #0 #1
def boundedSInter : Semisentence ℒₛₑₜ 2 := boundedSInterGraph #0 #1
def boundedPi1 : Semisentence ℒₛₑₜ 2 := boundedPi1Graph #0 #1
def boundedPi2 : Semisentence ℒₛₑₜ 2 := boundedPi2Graph #0 #1
def boundedValue : Semisentence ℒₛₑₜ 3 := boundedValueGraph #0 #1 #2

theorem boundedSUnion_membershipBounded : IsMembershipBounded boundedSUnion :=
  boundedSUnionGraph_membershipBounded _ _
theorem boundedSInter_membershipBounded : IsMembershipBounded boundedSInter :=
  boundedSInterGraph_membershipBounded _ _
theorem boundedPi1_membershipBounded : IsMembershipBounded boundedPi1 :=
  boundedPi1Graph_membershipBounded _ _
theorem boundedPi2_membershipBounded : IsMembershipBounded boundedPi2 :=
  boundedPi2Graph_membershipBounded _ _
theorem boundedValue_membershipBounded : IsMembershipBounded boundedValue :=
  boundedValueGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem inter_subset_union (x : V) : ⋂ˢ x ⊆ ⋃ˢ x := by
  intro w hw
  obtain ⟨⟨y, hy⟩, hAll⟩ := mem_sInter_iff.mp hw
  exact mem_sUnion_iff.mpr ⟨y, hy, hAll y hy⟩

theorem eval_boundedSUnionMem_iff (w x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSUnionMem w x) ↔
      w.val e ε ∈ ⋃ˢ (x.val e ε) := by
  simp [boundedSUnionMem, mem_sUnion_iff]
  rfl

theorem eval_boundedSInterMem_iff (w x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSInterMem w x) ↔
      w.val e ε ∈ ⋂ˢ (x.val e ε) := by
  simp only [boundedSInterMem, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_membershipBex, eval_membershipBall, LogicalConnective.HomClass.map_top,
    LogicalConnective.Prop.top_eq, and_true, Semiformula.eval_rel, mem_sInter_iff, isNonempty_def]
  change (∃ y, y ∈ x.val e ε) ∧ (∀ y ∈ x.val e ε, (Rew.bShift w).val (y :> e) ε ∈ y) ↔ _
  simp only [Semiterm.val_bShift]

theorem eval_boundedSUnionSInterEq_iff (x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSUnionSInterEq x) ↔
      ⋃ˢ (x.val e ε) = ⋂ˢ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedSUnionSInterEq x) ↔
      ∀ v ∈ x.val e ε, ∀ w ∈ v, w ∈ ⋂ˢ (x.val e ε) := by
    simp [boundedSUnionSInterEq, eval_boundedSInterMem_iff]
  rw [hEval]
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro w
    constructor
    · intro hw
      obtain ⟨v, hv, hw⟩ := mem_sUnion_iff.mp hw
      exact h v hv w hw
    · exact inter_subset_union (x.val e ε) w
  · intro h v hv w hw
    rw [← h]
    exact mem_sUnion_iff.mpr ⟨v, hv, hw⟩

theorem eval_boundedSUnionGraph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSUnionGraph z x) ↔
      z.val e ε = ⋃ˢ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedSUnionGraph z x) ↔
      (∀ w ∈ z.val e ε, w ∈ ⋃ˢ (x.val e ε)) ∧
      (∀ v ∈ x.val e ε, ∀ w ∈ v, w ∈ z.val e ε) := by
    simp only [boundedSUnionGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_membershipBall, eval_boundedSUnionMem_iff,
      Semiformula.eval_rel, Semiterm.val_bvar, Matrix.cons_val_zero, Semiterm.val_bShift]
    change ((∀ w ∈ z.val e ε, w ∈ ⋃ˢ (x.val e ε)) ∧
      ∀ v ∈ x.val e ε, ∀ w ∈ v, w ∈ (Rew.bShift (Rew.bShift z)).val (w :> v :> e) ε) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro w
    constructor
    · exact h₁ w
    · intro hw
      obtain ⟨v, hv, hw⟩ := mem_sUnion_iff.mp hw
      exact h₂ v hv w hw
  · intro h
    rw [h]
    exact ⟨fun _ hw ↦ hw, fun v hv w hw ↦ mem_sUnion_iff.mpr ⟨v, hv, hw⟩⟩

theorem eval_boundedSInterGraph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSInterGraph z x) ↔
      z.val e ε = ⋂ˢ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedSInterGraph z x) ↔
      (∀ w ∈ z.val e ε, w ∈ ⋂ˢ (x.val e ε)) ∧
      (∀ v ∈ x.val e ε, ∀ w ∈ v, w ∈ ⋂ˢ (x.val e ε) → w ∈ z.val e ε) := by
    simp only [boundedSInterGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_membershipBall, eval_boundedSInterMem_iff,
      LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
      Semiformula.eval_rel, Semiterm.val_bvar, Matrix.cons_val_zero, Semiterm.val_bShift]
    change ((∀ w ∈ z.val e ε, w ∈ ⋂ˢ (x.val e ε)) ∧
      ∀ v ∈ x.val e ε, ∀ w ∈ v, w ∈ ⋂ˢ (x.val e ε) →
        w ∈ (Rew.bShift (Rew.bShift z)).val (w :> v :> e) ε) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro w
    constructor
    · exact h₁ w
    · intro hw
      obtain ⟨v, hv, hwv⟩ := mem_sUnion_iff.mp (inter_subset_union _ w hw)
      exact h₂ v hv w hwv hw
  · intro h
    rw [h]
    exact ⟨fun _ hw ↦ hw, fun _ _ _ _ hw ↦ hw⟩

theorem eval_boundedPi1Graph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedPi1Graph z x) ↔
      z.val e ε = kpair.π₁ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedPi1Graph z x) ↔
      (∀ w ∈ z.val e ε, ∃ v ∈ x.val e ε, ∃ t ∈ v,
        t ∈ ⋂ˢ (x.val e ε) ∧ w ∈ t) ∧
      (∀ v ∈ x.val e ε, ∀ t ∈ v,
        t ∈ ⋂ˢ (x.val e ε) → ∀ w ∈ t, w ∈ z.val e ε) := by
    simp [boundedPi1Graph, eval_boundedSInterMem_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro w
    change w ∈ z.val e ε ↔ w ∈ ⋃ˢ ⋂ˢ (x.val e ε)
    rw [mem_sUnion_iff]
    constructor
    · intro hw
      obtain ⟨_, _, t, _, ht, hwt⟩ := h₁ w hw
      exact ⟨t, ht, hwt⟩
    · rintro ⟨t, ht, hwt⟩
      obtain ⟨v, hv, htv⟩ := mem_sUnion_iff.mp (inter_subset_union _ t ht)
      exact h₂ v hv t htv ht w hwt
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨t, ht, hwt⟩ := mem_sUnion_iff.mp hw
      obtain ⟨v, hv, htv⟩ := mem_sUnion_iff.mp (inter_subset_union _ t ht)
      exact ⟨v, hv, t, htv, ht, hwt⟩
    · intro _ _ t _ ht w hwt
      exact mem_sUnion_iff.mpr ⟨t, ht, hwt⟩

theorem eval_boundedPi2Graph_iff (z x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedPi2Graph z x) ↔
      z.val e ε = kpair.π₂ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedPi2Graph z x) ↔
      (∀ w ∈ z.val e ε, ∃ v ∈ x.val e ε, ∃ t ∈ v,
        (t ∈ ⋂ˢ (x.val e ε) → ⋃ˢ (x.val e ε) = ⋂ˢ (x.val e ε)) ∧ w ∈ t) ∧
      (∀ v ∈ x.val e ε, ∀ t ∈ v,
        (t ∈ ⋂ˢ (x.val e ε) → ⋃ˢ (x.val e ε) = ⋂ˢ (x.val e ε)) →
          ∀ w ∈ t, w ∈ z.val e ε) := by
    simp [boundedPi2Graph, eval_boundedSInterMem_iff, eval_boundedSUnionSInterEq_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro w
    change w ∈ z.val e ε ↔
      w ∈ ⋃ˢ {t ∈ ⋃ˢ (x.val e ε) ;
        t ∈ ⋂ˢ (x.val e ε) → ⋃ˢ (x.val e ε) = ⋂ˢ (x.val e ε)}
    rw [mem_sUnion_iff]
    simp only [mem_sep_iff]
    constructor
    · intro hw
      obtain ⟨v, hv, t, ht, hSel, hwt⟩ := h₁ w hw
      exact ⟨t, ⟨mem_sUnion_iff.mpr ⟨v, hv, ht⟩, hSel⟩, hwt⟩
    · rintro ⟨t, ⟨ht, hSel⟩, hwt⟩
      obtain ⟨v, hv, htv⟩ := mem_sUnion_iff.mp ht
      exact h₂ v hv t htv hSel w hwt
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨t, ht, hwt⟩ := mem_sUnion_iff.mp hw
      obtain ⟨ht, hSel⟩ := mem_sep_iff.mp ht
      obtain ⟨v, hv, htv⟩ := mem_sUnion_iff.mp ht
      exact ⟨v, hv, t, htv, hSel, hwt⟩
    · intro v hv t htv hSel w hwt
      exact mem_sUnion_iff.mpr
        ⟨t, mem_sep_iff.mpr ⟨mem_sUnion_iff.mpr ⟨v, hv, htv⟩, hSel⟩, hwt⟩

private theorem mem_value_iff_row {w f x : V} :
    w ∈ f ‘ x ↔ ∃ y, ⟨x, y⟩ₖ ∈ f ∧ w ∈ y := by
  change w ∈ {z ∈ ⋃ˢ range f ; ∃ y, z ∈ y ∧ ⟨x, y⟩ₖ ∈ f} ↔ _
  rw [mem_sep_iff]
  constructor
  · rintro ⟨_, y, hwy, hxy⟩
    exact ⟨y, hxy, hwy⟩
  · rintro ⟨y, hxy, hwy⟩
    exact ⟨mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem hxy, hwy⟩, y, hwy, hxy⟩

theorem eval_boundedValueGraph_iff (z f x : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedValueGraph z f x) ↔
      z.val e ε = (f.val e ε) ‘ (x.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedValueGraph z f x) ↔
      (∀ w ∈ z.val e ε, ∃ p ∈ f.val e ε, ∃ v ∈ p, ∃ y ∈ v,
        p = ⟨x.val e ε, y⟩ₖ ∧ w ∈ y) ∧
      (∀ p ∈ f.val e ε, ∀ v ∈ p, ∀ y ∈ v,
        p = ⟨x.val e ε, y⟩ₖ → ∀ w ∈ y, w ∈ z.val e ε) := by
    simp [boundedValueGraph, eval_boundedKPairGraph_iff]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_value_iff_row]
    constructor
    · intro hw
      obtain ⟨p, hp, _, _, y, _, rfl, hwy⟩ := h₁ w hw
      exact ⟨y, hp, hwy⟩
    · rintro ⟨y, hxy, hwy⟩
      apply h₂ ⟨x.val e ε, y⟩ₖ hxy (doubleton (x.val e ε) y)
        (by simp [kpair, ← pair_eq_doubleton]) y (by simp) rfl w hwy
  · intro h
    rw [h]
    constructor
    · intro w hw
      obtain ⟨y, hxy, hwy⟩ := mem_value_iff_row.mp hw
      refine ⟨⟨x.val e ε, y⟩ₖ, hxy, doubleton (x.val e ε) y, ?_, y, ?_, rfl, hwy⟩
      · simp [kpair, ← pair_eq_doubleton]
      · simp
    · intro p hp _ _ y _ hpEq w hwy
      apply mem_value_iff_row.mpr
      exact ⟨y, hpEq ▸ hp, hwy⟩

theorem eval_boundedSUnion_iff (e : Fin 2 → V) :
    V ⊧/e boundedSUnion ↔ e 0 = ⋃ˢ (e 1) :=
  eval_boundedSUnionGraph_iff #0 #1 e Empty.elim

theorem eval_boundedSInter_iff (e : Fin 2 → V) :
    V ⊧/e boundedSInter ↔ e 0 = ⋂ˢ (e 1) :=
  eval_boundedSInterGraph_iff #0 #1 e Empty.elim

theorem eval_boundedPi1_iff (e : Fin 2 → V) :
    V ⊧/e boundedPi1 ↔ e 0 = kpair.π₁ (e 1) :=
  eval_boundedPi1Graph_iff #0 #1 e Empty.elim

theorem eval_boundedPi2_iff (e : Fin 2 → V) :
    V ⊧/e boundedPi2 ↔ e 0 = kpair.π₂ (e 1) :=
  eval_boundedPi2Graph_iff #0 #1 e Empty.elim

theorem eval_boundedValue_iff (e : Fin 3 → V) :
    V ⊧/e boundedValue ↔ e 0 = (e 1) ‘ (e 2) :=
  eval_boundedValueGraph_iff #0 #1 #2 e Empty.elim

instance boundedSUnion.defined : ℒₛₑₜ-function₁[V] sUnion via boundedSUnion :=
  ⟨eval_boundedSUnion_iff⟩
instance boundedSInter.defined : ℒₛₑₜ-function₁[V] sInter via boundedSInter :=
  ⟨eval_boundedSInter_iff⟩
instance boundedPi1.defined : ℒₛₑₜ-function₁[V] kpair.π₁ via boundedPi1 :=
  ⟨eval_boundedPi1_iff⟩
instance boundedPi2.defined : ℒₛₑₜ-function₁[V] kpair.π₂ via boundedPi2 :=
  ⟨eval_boundedPi2_iff⟩
instance boundedValue.defined : ℒₛₑₜ-function₂[V] value via boundedValue :=
  ⟨eval_boundedValue_iff⟩

end BoundedSetOperations

/-! ### Bounded domain, range, and Cartesian product -/

section BoundedSetRelations

variable {ξ : Type*} {n : ℕ}

def boundedDomainMemGraph (x R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 (Rew.bShift (Rew.bShift (Rew.bShift x))) #0)))

def boundedRangeMemGraph (y R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 #0 (Rew.bShift (Rew.bShift (Rew.bShift y))))))

theorem boundedDomainMemGraph_membershipBounded (x R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDomainMemGraph x R) :=
  .bex R (.bex #0 (.bex #0 (boundedKPairGraph_membershipBounded _ _ _)))

theorem boundedRangeMemGraph_membershipBounded (y R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRangeMemGraph y R) :=
  .bex R (.bex #0 (.bex #0 (boundedKPairGraph_membershipBounded _ _ _)))

def boundedDomainGraph (D R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall D (boundedDomainMemGraph #0 (Rew.bShift R)) ⋏
    membershipBall R (membershipBall #0 (membershipBall #0
      (boundedDomainMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift R))) 🡒
        Semiformula.rel Language.Set.Rel.mem
          ![#0, Rew.bShift (Rew.bShift (Rew.bShift D))])))

def boundedRangeGraph (D R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall D (boundedRangeMemGraph #0 (Rew.bShift R)) ⋏
    membershipBall R (membershipBall #0 (membershipBall #0
      (boundedRangeMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift R))) 🡒
        Semiformula.rel Language.Set.Rel.mem
          ![#0, Rew.bShift (Rew.bShift (Rew.bShift D))])))

def boundedProdGraph (P A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall P
    (membershipBex (Rew.bShift A)
      (membershipBex (Rew.bShift (Rew.bShift B)) (boundedKPairGraph #2 #1 #0))) ⋏
    membershipBall A (membershipBall (Rew.bShift B)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift P)) #1 #0))

theorem boundedDomainGraph_membershipBounded (D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDomainGraph D R) :=
  .and (.ball D (boundedDomainMemGraph_membershipBounded _ _))
    (.ball R (.ball #0 (.ball #0
      ((boundedDomainMemGraph_membershipBounded _ _).imp (.rel _ _)))))

theorem boundedRangeGraph_membershipBounded (D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRangeGraph D R) :=
  .and (.ball D (boundedRangeMemGraph_membershipBounded _ _))
    (.ball R (.ball #0 (.ball #0
      ((boundedRangeMemGraph_membershipBounded _ _).imp (.rel _ _)))))

theorem boundedProdGraph_membershipBounded (P A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedProdGraph P A B) :=
  .and (.ball P (.bex _ (.bex _ (boundedKPairGraph_membershipBounded _ _ _))))
    (.ball A (.ball _ (boundedPairMemGraph_membershipBounded _ _ _)))

def boundedDomain : Semisentence ℒₛₑₜ 2 := boundedDomainGraph #0 #1
def boundedRange : Semisentence ℒₛₑₜ 2 := boundedRangeGraph #0 #1
def boundedProd : Semisentence ℒₛₑₜ 3 := boundedProdGraph #0 #1 #2

theorem boundedDomain_membershipBounded : IsMembershipBounded boundedDomain :=
  boundedDomainGraph_membershipBounded _ _
theorem boundedRange_membershipBounded : IsMembershipBounded boundedRange :=
  boundedRangeGraph_membershipBounded _ _
theorem boundedProd_membershipBounded : IsMembershipBounded boundedProd :=
  boundedProdGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedDomainMemGraph_iff (x R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedDomainMemGraph x R) ↔
      x.val e ε ∈ domain (R.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedDomainMemGraph x R) ↔
      ∃ p ∈ R.val e ε, ∃ v ∈ p, ∃ y ∈ v,
        p = ⟨x.val e ε, y⟩ₖ := by
    simp [boundedDomainMemGraph, eval_boundedKPairGraph_iff]
  rw [hEval, mem_domain_iff]
  constructor
  · rintro ⟨p, hp, _v, _hv, y, _hy, he⟩
    exact ⟨y, he ▸ hp⟩
  · rintro ⟨y, hxy⟩
    refine ⟨⟨x.val e ε, y⟩ₖ, hxy, doubleton (x.val e ε) y, ?_, y, by simp, rfl⟩
    simp [kpair, ← pair_eq_doubleton]

theorem eval_boundedRangeMemGraph_iff (y R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedRangeMemGraph y R) ↔
      y.val e ε ∈ range (R.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedRangeMemGraph y R) ↔
      ∃ p ∈ R.val e ε, ∃ v ∈ p, ∃ x ∈ v,
        p = ⟨x, y.val e ε⟩ₖ := by
    simp [boundedRangeMemGraph, eval_boundedKPairGraph_iff]
  rw [hEval, mem_range_iff]
  constructor
  · rintro ⟨p, hp, _v, _hv, x, _hx, he⟩
    exact ⟨x, he ▸ hp⟩
  · rintro ⟨x, hxy⟩
    refine ⟨⟨x, y.val e ε⟩ₖ, hxy, doubleton x (y.val e ε), ?_, x, by simp, rfl⟩
    simp [kpair, ← pair_eq_doubleton]

theorem eval_boundedDomainGraph_iff (D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedDomainGraph D R) ↔
      D.val e ε = domain (R.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedDomainGraph D R) ↔
      (∀ x ∈ D.val e ε, x ∈ domain (R.val e ε)) ∧
      (∀ p ∈ R.val e ε, ∀ v ∈ p, ∀ x ∈ v,
        x ∈ domain (R.val e ε) → x ∈ D.val e ε) := by
    simp only [boundedDomainGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq, eval_membershipBall, eval_boundedDomainMemGraph_iff,
      LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
      Semiformula.eval_rel, Semiterm.val_bvar, Matrix.cons_val_zero, Semiterm.val_bShift]
    change ((∀ x ∈ D.val e ε, x ∈ domain (R.val e ε)) ∧
      ∀ p ∈ R.val e ε, ∀ v ∈ p, ∀ x ∈ v, x ∈ domain (R.val e ε) →
        x ∈ (Rew.bShift (Rew.bShift (Rew.bShift D))).val (x :> v :> p :> e) ε) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · exact h₁ x
    · intro hx
      obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
      obtain ⟨v, hv, hxv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_left hxy)
      obtain ⟨p, hp, hvp⟩ := mem_sUnion_iff.mp hv
      exact h₂ p hp v hvp x hxv hx
  · intro he
    rw [he]
    exact ⟨fun _ hx ↦ hx, fun _ _ _ _ _ _ hx ↦ hx⟩

theorem eval_boundedRangeGraph_iff (D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedRangeGraph D R) ↔
      D.val e ε = range (R.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedRangeGraph D R) ↔
      (∀ y ∈ D.val e ε, y ∈ range (R.val e ε)) ∧
      (∀ p ∈ R.val e ε, ∀ v ∈ p, ∀ y ∈ v,
        y ∈ range (R.val e ε) → y ∈ D.val e ε) := by
    simp only [boundedRangeGraph, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
      eval_membershipBall, eval_boundedRangeMemGraph_iff, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.arrow_eq, Semiformula.eval_rel,
      Semiterm.val_bvar, Matrix.cons_val_zero, Semiterm.val_bShift]
    change ((∀ y ∈ D.val e ε, y ∈ range (R.val e ε)) ∧
      ∀ p ∈ R.val e ε, ∀ v ∈ p, ∀ y ∈ v, y ∈ range (R.val e ε) →
        y ∈ (Rew.bShift (Rew.bShift (Rew.bShift D))).val (y :> v :> p :> e) ε) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro y
    constructor
    · exact h₁ y
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      obtain ⟨v, hv, hyv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_right hxy)
      obtain ⟨p, hp, hvp⟩ := mem_sUnion_iff.mp hv
      exact h₂ p hp v hvp y hyv hy
  · intro he
    rw [he]
    exact ⟨fun _ hy ↦ hy, fun _ _ _ _ _ _ hy ↦ hy⟩

theorem eval_boundedProdGraph_iff (P A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedProdGraph P A B) ↔
      P.val e ε = A.val e ε ×ˢ B.val e ε := by
  have hEval : Semiformula.Eval e ε (boundedProdGraph P A B) ↔
      (∀ p ∈ P.val e ε, ∃ x ∈ A.val e ε, ∃ y ∈ B.val e ε, p = ⟨x, y⟩ₖ) ∧
      (∀ x ∈ A.val e ε, ∀ y ∈ B.val e ε, ⟨x, y⟩ₖ ∈ P.val e ε) := by
    simp [boundedProdGraph, eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext_iff.mpr
    intro p
    rw [mem_prod_iff]
    constructor
    · exact h₁ p
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact h₂ x hx y hy
  · intro he
    rw [he]
    exact ⟨fun p hp ↦ mem_prod_iff.mp hp, fun _ hx _ hy ↦ kpair_mem_iff.mpr ⟨hx, hy⟩⟩

theorem eval_boundedDomain_iff (e : Fin 2 → V) :
    V ⊧/e boundedDomain ↔ e 0 = domain (e 1) :=
  eval_boundedDomainGraph_iff #0 #1 e Empty.elim

theorem eval_boundedRange_iff (e : Fin 2 → V) :
    V ⊧/e boundedRange ↔ e 0 = range (e 1) :=
  eval_boundedRangeGraph_iff #0 #1 e Empty.elim

theorem eval_boundedProd_iff (e : Fin 3 → V) :
    V ⊧/e boundedProd ↔ e 0 = e 1 ×ˢ e 2 :=
  eval_boundedProdGraph_iff #0 #1 #2 e Empty.elim

instance boundedDomain.defined : ℒₛₑₜ-function₁[V] domain via boundedDomain :=
  ⟨eval_boundedDomain_iff⟩
instance boundedRange.defined : ℒₛₑₜ-function₁[V] range via boundedRange :=
  ⟨eval_boundedRange_iff⟩
instance boundedProd.defined : ℒₛₑₜ-function₂[V] prod via boundedProd :=
  ⟨eval_boundedProd_iff⟩

end BoundedSetRelations

end FFL.FirstOrder.SetTheory
