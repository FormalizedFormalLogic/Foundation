module

public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelEval
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Mathlib.Tactic.FinCases

/-!
# Gödel Well-Order Steps and Local Formula Evaluation

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### BoundedOrderedImage -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {n : ℕ}

/-- A least element of a definable fiber, with its comparison restricted
to a supplied set. The predicate has one leading variable and the order
predicate has two, in candidate-first order. -/
def levyMinimumFormula (D : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (ρ : Semiformula ℒₛₑₜ ξ (n + 2)) :
    Semiformula ℒₛₑₜ ξ (n + 1) :=
  .rel Language.Set.Rel.mem ![#0, Rew.bShift D] ⋏ φ ⋏
    membershipBall (Rew.bShift D)
      ((φ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) 🡒
        (.rel Language.Set.Rel.eq ![#0, #1] ⋎
          ρ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))))

theorem levyMinimumFormula_membershipBounded (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} {ρ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hφ : IsMembershipBounded φ) (hρ : IsMembershipBounded ρ) :
    IsMembershipBounded (levyMinimumFormula D φ ρ) :=
  .and (.rel _ _) (.and hφ (.ball _ ((hφ.rew _).imp (.or (.rel _ _) (hρ.rew _)))))

/-- Delta predicates admit minimum comparisons at the same Levy level.
The bounded universal condition uses the opposite classification of the
fiber predicate; it is not silently treated as a positive occurrence. -/
theorem IsLevyFormula.minimum {Γ : Polarity} {s : ℕ}
    (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} {ρ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (hφDual : IsLevyFormula.{u, v} Γ.alt s φ)
    (hρ : IsLevyFormula.{u, v} Γ s ρ) :
    IsLevyFormula.{u, v} Γ s (levyMinimumFormula D φ ρ) :=
  (IsLevyFormula.mem Γ s #0 (Rew.bShift D)).and
    (hφ.and ((IsLevyFormula.imp (hφDual.rew (Rew.subst _))
      ((IsLevyFormula.equal Γ s #0 #1).or (hρ.rew (Rew.subst _)))).ball _))

theorem IsLevyFormula.existsMinimum {s : ℕ} (D : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} {ρ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ) (hφDual : IsLevyFormula.{u, v} 𝚷 (s + 1) φ)
    (hρ : IsLevyFormula.{u, v} 𝚺 (s + 1) ρ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (∃¹ levyMinimumFormula D φ ρ) :=
  (hφ.minimum D hφDual hρ).exs

/-- Literal bounded least-fiber code. The graph and relation may be raw:
functionhood or well-foundedness is needed for existence, not checking. -/
def boundedLeastFiberGraph (c y f D R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![c, D] ⋏ boundedPairMemGraph f c y ⋏
    membershipBall D
      (boundedPairMemGraph (Rew.bShift f) #0 (Rew.bShift y) 🡒
        (.rel Language.Set.Rel.eq ![#0, Rew.bShift c] ⋎
          boundedPairMemGraph (Rew.bShift R) (Rew.bShift c) #0))

theorem boundedLeastFiberGraph_membershipBounded (c y f D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedLeastFiberGraph c y f D R) :=
  .and (.rel _ _) (.and (boundedPairMemGraph_membershipBounded _ _ _)
    (.ball D ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (.or (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _)))))

/-- Compare images by their least codes, with both code witnesses bounded
by the supplied domain. -/
def boundedLeastFiberLtGraph (x y f D R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex D (membershipBex (Rew.bShift D)
    (boundedLeastFiberGraph #1 (Rew.bShift (Rew.bShift x))
        (Rew.bShift (Rew.bShift f)) (Rew.bShift (Rew.bShift D))
        (Rew.bShift (Rew.bShift R)) ⋏
      boundedLeastFiberGraph #0 (Rew.bShift (Rew.bShift y))
        (Rew.bShift (Rew.bShift f)) (Rew.bShift (Rew.bShift D))
        (Rew.bShift (Rew.bShift R)) ⋏
      boundedPairMemGraph (Rew.bShift (Rew.bShift R)) #1 #0))

theorem boundedLeastFiberLtGraph_membershipBounded (x y f D R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedLeastFiberLtGraph x y f D R) :=
  .bex D (.bex _ (.and (boundedLeastFiberGraph_membershipBounded _ _ _ _ _)
    (.and (boundedLeastFiberGraph_membershipBounded _ _ _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Every row of the output relation is genuine and has bounded image
coordinates; conversely every comparison among these coordinates occurs. -/
def boundedOrderedImageGraph (P R D f B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall P (membershipBex (Rew.bShift B)
    (membershipBex (Rew.bShift (Rew.bShift B))
      (boundedKPairGraph #2 #1 #0 ⋏
        boundedLeastFiberLtGraph #1 #0 (Rew.bShift (Rew.bShift (Rew.bShift f)))
          (Rew.bShift (Rew.bShift (Rew.bShift D)))
          (Rew.bShift (Rew.bShift (Rew.bShift R)))))) ⋏
    membershipBall B (membershipBall (Rew.bShift B)
      (boundedLeastFiberLtGraph #1 #0 (Rew.bShift (Rew.bShift f))
        (Rew.bShift (Rew.bShift D)) (Rew.bShift (Rew.bShift R)) 🡒
          boundedPairMemGraph (Rew.bShift (Rew.bShift P)) #1 #0))

theorem boundedOrderedImageGraph_membershipBounded (P R D f B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedImageGraph P R D f B) :=
  .and (.ball P (.bex _ (.bex _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _)))))
    (.ball B (.ball _ ((boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _).imp
      (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Fixed graph of ordered-image construction, in output-first order
(P, R, D, f). Only the actual range is an unbounded set witness. -/
def orderedImageOrderFormula : Semisentence ℒₛₑₜ 4 :=
  ∃¹ (boundedRangeGraph #0 #4 ⋏ boundedOrderedImageGraph #1 #2 #3 #4 #0)

theorem orderedImageOrderFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 orderedImageOrderFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.and (boundedRangeGraph_membershipBounded _ _)
    (boundedOrderedImageGraph_membershipBounded _ _ _ _ _))).of_zero).exs

variable {V : Type*} [SetStructure V]

theorem eval_levyMinimumFormula (D : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (ρ : Semiformula ℒₛₑₜ ξ (n + 2))
    (e : Fin n → V) (ε : ξ → V) (c : V) :
    Semiformula.Eval (M := V) (c :> e) ε (levyMinimumFormula D φ ρ) ↔
      c ∈ D.val e ε ∧ Semiformula.Eval (M := V) (c :> e) ε φ ∧
        ∀ z ∈ D.val e ε, Semiformula.Eval (M := V) (z :> e) ε φ →
          z = c ∨ Semiformula.Eval (M := V) (c :> z :> e) ε ρ := by
  have hFiber (z : V) : Semiformula.Eval (M := V) (z :> c :> e) ε
      (φ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) ↔
        Semiformula.Eval (M := V) (z :> e) ε φ := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (z :> c :> e) ε ∘
        (Fin.cases #0 (fun i ↦ #(i.succ.succ)) : Fin (n + 1) → Semiterm ℒₛₑₜ ξ (n + 2)) =
        (z :> e) := by funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [he]
  have hOrder (z : V) : Semiformula.Eval (M := V) (z :> c :> e) ε
      (ρ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
        Semiformula.Eval (M := V) (c :> z :> e) ε ρ := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (z :> c :> e) ε ∘
        (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))) :
          Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 2)) = (c :> z :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  simp only [levyMinimumFormula, LogicalConnective.HomClass.map_and,
    eval_membershipBall, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_or, hFiber, hOrder, Semiformula.eval_rel₂,
    Semiterm.val_bShift, Semiterm.val_bvar]
  rfl

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedLeastFiberGraph (c y f D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedLeastFiberGraph c y f D R) ↔
      IsLeastFiberCode (R.val e ε) (D.val e ε) (f.val e ε)
        (c.val e ε) (y.val e ε) := by
  simp only [boundedLeastFiberGraph, IsLeastFiberCode, LogicalConnective.HomClass.map_and,
    eval_boundedPairMemGraph_iff, eval_membershipBall, LogicalConnective.HomClass.map_imply,
    LogicalConnective.HomClass.map_or, Semiformula.eval_rel₂, Semiterm.val_bShift,
    Semiterm.val_bvar]
  rfl

theorem eval_boundedLeastFiberLtGraph (x y f D R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedLeastFiberLtGraph x y f D R) ↔
      orderedImageLt (R.val e ε) (D.val e ε) (f.val e ε)
        (x.val e ε) (y.val e ε) := by
  simp [boundedLeastFiberLtGraph, eval_boundedLeastFiberGraph, orderedImageLt]

theorem eval_boundedOrderedImageGraph_rows (P R D f B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOrderedImageGraph P R D f B) ↔
      (∀ p ∈ P.val e ε, ∃ x ∈ B.val e ε, ∃ y ∈ B.val e ε,
        p = ⟨x, y⟩ₖ ∧ orderedImageLt (R.val e ε) (D.val e ε) (f.val e ε) x y) ∧
      ∀ x ∈ B.val e ε, ∀ y ∈ B.val e ε,
        orderedImageLt (R.val e ε) (D.val e ε) (f.val e ε) x y →
          ⟨x, y⟩ₖ ∈ P.val e ε := by
  simp [boundedOrderedImageGraph, eval_boundedLeastFiberLtGraph, eval_boundedKPairGraph_iff]

/-- Supplied range bounds yield the exact native order, on all raw inputs.
In particular malformed rows in an alleged output are not ignored. -/
theorem eval_boundedOrderedImageGraph (P R D f B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (hB : B.val e ε = range (f.val e ε)) :
    Semiformula.Eval (M := V) e ε (boundedOrderedImageGraph P R D f B) ↔
      P.val e ε = orderedImageOrder (R.val e ε) (D.val e ε) (f.val e ε) := by
  rw [eval_boundedOrderedImageGraph_rows]
  constructor
  · rintro ⟨hRows, hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl, hlt⟩ := hRows p hp
      exact kpair_mem_orderedImageOrder.mpr ⟨hB ▸ hx, hB ▸ hy, hlt⟩
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
        (orderedImageOrder_subset_prod _ _ _ p hp)
      exact hTotal x (hB.symm ▸ hx) y (hB.symm ▸ hy)
        (kpair_mem_orderedImageOrder.mp hp).2.2
  · intro hP
    rw [hP]
    constructor
    · intro p hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp
        (orderedImageOrder_subset_prod _ _ _ p hp)
      exact ⟨x, hB.symm ▸ hx, y, hB.symm ▸ hy, rfl,
        (kpair_mem_orderedImageOrder.mp hp).2.2⟩
    · intro x hx y hy hlt
      exact kpair_mem_orderedImageOrder.mpr ⟨hB ▸ hx, hB ▸ hy, hlt⟩

theorem eval_orderedImageOrderFormula (e : Fin 4 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε orderedImageOrderFormula ↔
      e 0 = orderedImageOrder (e 1) (e 2) (e 3) := by
  rw [orderedImageOrderFormula, Semiformula.eval_ex]
  constructor
  · rintro ⟨B, h⟩
    obtain ⟨hRange, hOrder⟩ := (LogicalConnective.HomClass.map_and _ _ _).mp h
    have hRange := (eval_boundedRangeGraph_iff #0 #4 (B :> e) ε).mp hRange
    exact (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0 (B :> e) ε hRange).mp hOrder
  · intro h
    refine ⟨range (e 3), ?_⟩
    exact ⟨(eval_boundedRangeGraph_iff #0 #4 (range (e 3) :> e) ε).mpr rfl,
      (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0 (range (e 3) :> e) ε rfl).mpr h⟩

/-- Local correctness only needs the specific range witness to exist in
the carrier. The carrier need not satisfy any axioms of set theory. -/
theorem evalInSet_orderedImageOrderFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) (hRange : range (e 3) ∈ M) :
    evalInSet M e Empty.elim orderedImageOrderFormula ↔
      e 0 = orderedImageOrder (e 1) (e 2) (e 3) := by
  have hMatrix : IsMembershipBounded
      (boundedRangeGraph (#0 : Semiterm ℒₛₑₜ Empty 5) #4 ⋏
        boundedOrderedImageGraph #1 #2 #3 #4 #0) :=
    .and (boundedRangeGraph_membershipBounded _ _)
      (boundedOrderedImageGraph_membershipBounded _ _ _ _ _)
  have hAbs (B : V) (hB : B ∈ M) := hMatrix.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hB he) (fun i ↦ nomatch i)
  rw [orderedImageOrderFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨B, hB, h⟩
    apply (eval_orderedImageOrderFormula e Empty.elim).mp
    exact ⟨B, (hAbs B hB).mp h⟩
  · intro h
    refine ⟨range (e 3), hRange, (hAbs _ hRange).mpr ?_⟩
    exact ⟨(eval_boundedRangeGraph_iff #0 #4 (range (e 3) :> e) Empty.elim).mpr rfl,
      (eval_boundedOrderedImageGraph #1 #2 #3 #4 #0
        (range (e 3) :> e) Empty.elim rfl).mpr h⟩

theorem orderedImageOrderFormula_singleValued :
    ZFFormulaSingleValued.{0, v} orderedImageOrderFormula := by
  intro V _ _ _ e ε P Q hP hQ
  exact ((eval_orderedImageOrderFormula (P :> e) ε).mp hP).trans
    ((eval_orderedImageOrderFormula (Q :> e) ε).mp hQ).symm

theorem orderedImageOrderFormula_total : ZFFormulaTotal.{0, v} orderedImageOrderFormula := by
  intro V _ _ _ e ε
  refine ⟨orderedImageOrder (e 0) (e 1) (e 2), ?_⟩
  exact (eval_orderedImageOrderFormula _ ε).mpr rfl

theorem orderedImageOrderFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 orderedImageOrderFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 orderedImageOrderFormula :=
  orderedImageOrderFormula_sigmaOne.graph_isDelta
    orderedImageOrderFormula_singleValued orderedImageOrderFormula_total

end
end FFL.FirstOrder.SetTheory

/-! ### GodelWellOrderStep -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Operation labels are (index,arity tag): the five binary operations
precede the five unary operations. -/
noncomputable def godelOrderingLabelDomain : V := (5 : V) ×ˢ (2 : V)

noncomputable def godelOrderingLabelOrder : V :=
  orderProdRel (memRelOn (5 : V)) 5 (memRelOn (2 : V)) 2

/-- Codes are ((label,second argument),first argument), so the existing
second-coordinate-priority product order gives first-argument priority. -/
noncomputable def godelOrderingCodeDomain (S : V) : V :=
  (godelOrderingLabelDomain ×ˢ S) ×ˢ S

noncomputable def godelOrderingCodeOrder (R S : V) : V :=
  orderProdRel (orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S)
    (godelOrderingLabelDomain ×ˢ S) R S

noncomputable def godelOrderingLabelValue (l a b : V) : V :=
  by
    classical
    exact if kpair.π₂ l = (0 : V) then internalGodelBinaryValue (kpair.π₁ l) a b
      else internalGodelUnaryValue (kpair.π₁ l) a

instance godelOrderingLabelValue.definable :
    ℒₛₑₜ-function₃[V] godelOrderingLabelValue := by
  have h : ℒₛₑₜ-relation₄[V] (fun z l a b : V ↦
      (kpair.π₂ l = (0 : V) ∧ z = internalGodelBinaryValue (kpair.π₁ l) a b) ∨
      (kpair.π₂ l ≠ (0 : V) ∧ z = internalGodelUnaryValue (kpair.π₁ l) a)) := by
    zdef
  apply h.of_iff
  intro w
  change (w 0 = godelOrderingLabelValue (w 1) (w 2) (w 3)) ↔ _
  unfold godelOrderingLabelValue
  split_ifs <;> simp_all

noncomputable def godelOrderingCodeValue (c : V) : V :=
  godelOrderingLabelValue (kpair.π₁ (kpair.π₁ c)) (kpair.π₂ c)
    (kpair.π₂ (kpair.π₁ c))

instance godelOrderingCodeValue.definable :
    ℒₛₑₜ-function₁[V] godelOrderingCodeValue := by
  unfold godelOrderingCodeValue
  zdef

noncomputable def godelOrderingEvaluation (S : V) : V :=
  classFunctionRestriction godelOrderingCodeValue godelOrderingCodeValue.definable
    (godelOrderingCodeDomain S)

instance godelOrderingCodeDomain.definable :
    ℒₛₑₜ-function₁[V] godelOrderingCodeDomain := by
  unfold godelOrderingCodeDomain
  zdef

instance godelOrderingCodeOrder.definable :
    ℒₛₑₜ-function₂[V] godelOrderingCodeOrder := by
  unfold godelOrderingCodeOrder
  apply Language.DefinableFunction₄.comp
  · exact Language.DefinableFunction₄.comp
      (Language.DefinableFunction.const godelOrderingLabelOrder)
      (Language.DefinableFunction.const godelOrderingLabelDomain)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
  · exact Language.DefinableFunction₂.comp
      (Language.DefinableFunction.const godelOrderingLabelDomain)
      (Language.DefinableFunction.projection 1)
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.projection 1

instance godelOrderingEvaluation.definable :
    ℒₛₑₜ-function₁[V] godelOrderingEvaluation := by
  let : ℒₛₑₜ-function₁[V] (fun X : V ↦ classFunctionRestriction
      godelOrderingCodeValue godelOrderingCodeValue.definable X) :=
    classFunctionRestriction.definable (godelOrderingCodeValue : V → V)
      godelOrderingCodeValue.definable
  exact Language.DefinableFunction₁.comp (F := classFunctionRestriction
    godelOrderingCodeValue godelOrderingCodeValue.definable)
    godelOrderingCodeDomain.definable

@[simp] theorem domain_godelOrderingEvaluation (S : V) :
    domain (godelOrderingEvaluation S) = godelOrderingCodeDomain S :=
  domain_classFunctionRestriction _ _ _

theorem mem_godelOrderingEvaluation {S p : V} :
    p ∈ godelOrderingEvaluation S ↔
      ∃ c ∈ godelOrderingCodeDomain S, p = ⟨c, godelOrderingCodeValue c⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_godelOrderingEvaluation {S c y : V} :
    ⟨c, y⟩ₖ ∈ godelOrderingEvaluation S ↔
      c ∈ godelOrderingCodeDomain S ∧ y = godelOrderingCodeValue c :=
  kpair_mem_classFunctionRestriction

instance godelOrderingEvaluation.isFunction (S : V) : IsFunction (godelOrderingEvaluation S) :=
  classFunctionRestriction.isFunction _ _ _

/-- Previously unseen primitive outputs, not all outputs. -/
noncomputable def godelOrderingNew (S : V) : V := range (godelOrderingEvaluation S) \ S

instance godelOrderingNew.definable : ℒₛₑₜ-function₁[V] godelOrderingNew := by
  unfold godelOrderingNew
  zdef

/-- Old points remain an initial segment; new points are compared by
their lexicographically least operation codes. The definition is total
on raw R, S, without a well-order validity test. -/
noncomputable def godelOrderingStep (R S : V) : V :=
  orderedUnionRel R S
    (orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S) ∩ (godelOrderingNew S ×ˢ godelOrderingNew S))
    (godelOrderingNew S)

/-- The carrier itself is appended after its already ordered elements,
before any primitive closure rounds are performed. -/
noncomputable def godelOrderingSeedOrder (R A : V) : V :=
  orderedUnionRel R A ∅ {A}

instance godelOrderingStep.definable : ℒₛₑₜ-function₂[V] godelOrderingStep := by
  have hNew : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 2 → V ↦ godelOrderingNew (w 1)) :=
    Language.DefinableFunction₁.comp (F := godelOrderingNew)
      (Language.DefinableFunction.projection 1)
  unfold godelOrderingStep
  apply Language.DefinableFunction₄.comp
  · exact Language.DefinableFunction.projection 0
  · exact Language.DefinableFunction.projection 1
  · apply Language.DefinableFunction₂.comp (F := Inter.inter)
    · exact Language.DefinableFunction₃.comp (F := orderedImageOrder)
        (Language.DefinableFunction₂.comp (F := godelOrderingCodeOrder)
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction₁.comp (F := godelOrderingCodeDomain)
          (Language.DefinableFunction.projection 1))
        (Language.DefinableFunction₁.comp (F := godelOrderingEvaluation)
          (Language.DefinableFunction.projection 1))
    · exact Language.DefinableFunction₂.comp (F := prod) hNew hNew
  · exact hNew

instance godelOrderingSeedOrder.definable : ℒₛₑₜ-function₂[V] godelOrderingSeedOrder := by
  unfold godelOrderingSeedOrder
  exact Language.DefinableFunction₄.comp
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
    (Language.DefinableFunction.const ∅)
    (Language.DefinableFunction₁.comp (F := Singleton.singleton)
      (Language.DefinableFunction.projection 1))

end
end FFL.FirstOrder.SetTheory

/-! ### BoundedWellOrderOperations -/

namespace FFL.FirstOrder.SetTheory
section
universe u v
variable {ξ : Type u} {n : ℕ}

/-- Bounded comprehension of a binary relation on a supplied carrier.
The body receives (left, right, old); all output rows must be genuine pairs. -/
def boundedBinaryRelationGraph (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (membershipBex (Rew.bShift B)
    (membershipBex (Rew.bShift (Rew.bShift B))
      (boundedKPairGraph #2 #1 #0 ⋏
        ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))))) ⋏
    membershipBall B (membershipBall (Rew.bShift B)
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ)))) 🡒
        boundedPairMemGraph (Rew.bShift (Rew.bShift T)) #1 #0))

theorem boundedBinaryRelationGraph_membershipBounded (T B : Semiterm ℒₛₑₜ ξ n)
    {ψ : Semiformula ℒₛₑₜ ξ (n + 2)} (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedBinaryRelationGraph T B ψ) :=
  .and (.ball T (.bex _ (.bex _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (hψ.rew _)))))
    (.ball B (.ball _ ((hψ.rew _).imp (boundedPairMemGraph_membershipBounded _ _ _))))

/-- Literal union graph, without a power-set or collection witness. -/
def boundedOrderCarrierUnionGraph (B X Y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall B (.rel Language.Set.Rel.mem ![#0, Rew.bShift X] ⋎
    .rel Language.Set.Rel.mem ![#0, Rew.bShift Y]) ⋏
    membershipBall X (.rel Language.Set.Rel.mem ![#0, Rew.bShift B]) ⋏
    membershipBall Y (.rel Language.Set.Rel.mem ![#0, Rew.bShift B])

theorem boundedOrderCarrierUnionGraph_membershipBounded (B X Y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderCarrierUnionGraph B X Y) :=
  .and (.ball B (.or (.rel _ _) (.rel _ _)))
    (.and (.ball X (.rel _ _)) (.ball Y (.rel _ _)))

/-- Existing lexicographic product gives priority to the second
coordinate. Pair decoding is bounded intrinsically by its arguments. -/
def boundedOrderProdComparison (R S : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ (n + 2) :=
  boundedPairComponents #0 (boundedPairComponents #3
    (boundedPairMemGraph (boundedLiftTerm 6 S) #3 #1 ⋎
      (.rel Language.Set.Rel.eq ![#3, #1] ⋏
        boundedPairMemGraph (boundedLiftTerm 6 R) #2 #0)))

theorem boundedOrderProdComparison_membershipBounded (R S : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderProdComparison R S) :=
  boundedPairComponents_membershipBounded #0
    (boundedPairComponents_membershipBounded #3
      (.or (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

/-- The existing raw three-case ordered union, without a disjointness or
well-order validity guard. -/
def boundedOrderedUnionComparison (R X S Y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 X] ⋏
    .rel Language.Set.Rel.mem ![#1, boundedLiftTerm 2 X] ⋏
    boundedPairMemGraph (boundedLiftTerm 2 R) #0 #1) ⋎
  (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 X] ⋏
    .rel Language.Set.Rel.mem ![#1, boundedLiftTerm 2 Y]) ⋎
  (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 Y] ⋏
    .rel Language.Set.Rel.mem ![#1, boundedLiftTerm 2 Y] ⋏
    boundedPairMemGraph (boundedLiftTerm 2 S) #0 #1)

theorem boundedOrderedUnionComparison_membershipBounded (R X S Y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedUnionComparison R X S Y) :=
  .or (.and (.rel _ _) (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _)))
    (.or (.and (.rel _ _) (.rel _ _))
      (.and (.rel _ _) (.and (.rel _ _) (boundedPairMemGraph_membershipBounded _ _ _))))

def boundedOrderProdGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedProdGraph B X Y ⋏ boundedBinaryRelationGraph T B (boundedOrderProdComparison R S)

def boundedOrderedUnionGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedOrderCarrierUnionGraph B X Y ⋏
    boundedBinaryRelationGraph T B (boundedOrderedUnionComparison R X S Y)

def boundedRelationRestrictionGraph (T R X : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedBinaryRelationGraph T X (boundedPairMemGraph (boundedLiftTerm 2 R) #0 #1)

theorem boundedOrderProdGraph_membershipBounded (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderProdGraph T R X S Y B) :=
  .and (boundedProdGraph_membershipBounded _ _ _)
    (boundedBinaryRelationGraph_membershipBounded _ _
      (boundedOrderProdComparison_membershipBounded _ _))

theorem boundedOrderedUnionGraph_membershipBounded (T R X S Y B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedOrderedUnionGraph T R X S Y B) :=
  .and (boundedOrderCarrierUnionGraph_membershipBounded _ _ _)
    (boundedBinaryRelationGraph_membershipBounded _ _
      (boundedOrderedUnionComparison_membershipBounded _ _ _ _))

theorem boundedRelationRestrictionGraph_membershipBounded (T R X : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRelationRestrictionGraph T R X) :=
  boundedBinaryRelationGraph_membershipBounded _ _ (boundedPairMemGraph_membershipBounded _ _ _)

def orderProdRelFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ boundedOrderProdGraph #1 #2 #3 #4 #5 #0

def orderedUnionRelFormula : Semisentence ℒₛₑₜ 5 :=
  ∃¹ boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0

def relationRestrictionFormula : Semisentence ℒₛₑₜ 3 :=
  boundedRelationRestrictionGraph #0 #1 #2

theorem orderProdRelFormula_sigmaOne : IsLevyFormula.{0, v} 𝚺 1 orderProdRelFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedOrderProdGraph_membershipBounded _ _ _ _ _ _)).of_zero).exs

theorem orderedUnionRelFormula_sigmaOne : IsLevyFormula.{0, v} 𝚺 1 orderedUnionRelFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (boundedOrderedUnionGraph_membershipBounded _ _ _ _ _
    _)).of_zero).exs

theorem relationRestrictionFormula_membershipBounded : IsMembershipBounded
  relationRestrictionFormula :=
  boundedRelationRestrictionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedBinaryRelationGraph (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedBinaryRelationGraph T B ψ) ↔
      (∀ p ∈ T.val e ε, ∃ x ∈ B.val e ε, ∃ y ∈ B.val e ε,
        p = ⟨x, y⟩ₖ ∧ Semiformula.Eval (M := V) (x :> y :> e) ε ψ) ∧
      ∀ x ∈ B.val e ε, ∀ y ∈ B.val e ε,
        Semiformula.Eval (M := V) (x :> y :> e) ε ψ → ⟨x, y⟩ₖ ∈ T.val e ε := by
  have hRow (p x y : V) : Semiformula.Eval (M := V) (y :> x :> p :> e) ε
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))) ↔
        Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (y :> x :> p :> e) ε ∘
        (Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ))) :
          Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 3)) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  have hReverse (x y : V) : Semiformula.Eval (M := V) (y :> x :> e) ε
      (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
        Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (y :> x :> e) ε ∘
        (Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ))) :
          Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 2)) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [he]
  simp only [boundedBinaryRelationGraph, LogicalConnective.HomClass.map_and,
    eval_membershipBall, eval_membershipBex, eval_boundedKPairGraph_iff,
    LogicalConnective.HomClass.map_imply, eval_boundedPairMemGraph_iff,
    Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero, hRow, hReverse]
  rfl

private theorem binaryRelationGraph_eq (T B : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V) (Q : V)
    (hSub : Q ⊆ B.val e ε ×ˢ B.val e ε)
    (hPair : ∀ x y : V, ⟨x, y⟩ₖ ∈ Q ↔
      x ∈ B.val e ε ∧ y ∈ B.val e ε ∧ Semiformula.Eval (M := V) (x :> y :> e) ε ψ) :
    Semiformula.Eval (M := V) e ε (boundedBinaryRelationGraph T B ψ) ↔ T.val e ε = Q := by
  rw [eval_boundedBinaryRelationGraph]
  constructor
  · rintro ⟨hRows, hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl, hψ⟩ := hRows p hp
      exact (hPair x y).mpr ⟨hx, hy, hψ⟩
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x y).mp hp).2.2
  · intro hT
    rw [hT]
    refine ⟨?_, fun x hx y hy hψ ↦ (hPair x y).mpr ⟨hx, hy, hψ⟩⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x, hx, y, hy, rfl, ((hPair x y).mp hp).2.2⟩

theorem eval_boundedOrderCarrierUnionGraph (B X Y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOrderCarrierUnionGraph B X Y) ↔
      B.val e ε = X.val e ε ∪ Y.val e ε := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedOrderCarrierUnionGraph B X Y) ↔
      (∀ z ∈ B.val e ε, z ∈ X.val e ε ∨ z ∈ Y.val e ε) ∧
      (∀ z ∈ X.val e ε, z ∈ B.val e ε) ∧
      ∀ z ∈ Y.val e ε, z ∈ B.val e ε := by
    simp only [boundedOrderCarrierUnionGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, eval_membershipBall, Semiformula.eval_rel₂,
      Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hSub, hX, hY⟩
    apply mem_ext
    intro z
    exact ⟨fun hz ↦ mem_union_iff.mpr (hSub z hz), fun hz ↦
      (mem_union_iff.mp hz).elim (hX z) (hY z)⟩
  · intro hB
    rw [hB]
    exact ⟨fun _ hz ↦ mem_union_iff.mp hz, fun _ hz ↦ mem_union_iff.mpr (Or.inl hz),
      fun _ hz ↦ mem_union_iff.mpr (Or.inr hz)⟩

theorem eval_boundedOrderProdComparison (R S : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (a b : V) :
    Semiformula.Eval (M := V) (a :> b :> e) ε (boundedOrderProdComparison R S) ↔
      ∃ x₁ y₁ : V, a = ⟨x₁, y₁⟩ₖ ∧ ∃ x₂ y₂ : V, b = ⟨x₂, y₂⟩ₖ ∧
        (⟨y₁, y₂⟩ₖ ∈ S.val e ε ∨ (y₁ = y₂ ∧ ⟨x₁, x₂⟩ₖ ∈ R.val e ε)) := by
  have hInner (x₁ y₁ x₂ y₂ : V) :
      Semiformula.Eval (M := V) (x₂ :> y₂ :> x₁ :> y₁ :> a :> b :> e) ε
        (boundedPairMemGraph (boundedLiftTerm 6 S) #3 #1 ⋎
          (.rel Language.Set.Rel.eq ![#3, #1] ⋏
            boundedPairMemGraph (boundedLiftTerm 6 R) #2 #0)) ↔
      (⟨y₁, y₂⟩ₖ ∈ S.val e ε ∨ (y₁ = y₂ ∧ ⟨x₁, x₂⟩ₖ ∈ R.val e ε)) := by
    have hLift (t : Semiterm ℒₛₑₜ ξ n) :
        (boundedLiftTerm 6 t).val (x₂ :> y₂ :> x₁ :> y₁ :> a :> b :> e) ε =
          t.val e ε := eval_boundedLiftTerm 6 ![x₂, y₂, x₁, y₁, a, b] e ε t
    simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_and,
      eval_boundedPairMemGraph_iff, Semiformula.eval_rel₂, hLift, Semiterm.val_bvar]
    rfl
  simp only [boundedOrderProdComparison, eval_boundedPairComponents, Semiterm.val_bvar,
    Matrix.cons_val_zero, hInner]
  rfl

theorem eval_boundedOrderedUnionComparison (R X S Y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (a b : V) :
    Semiformula.Eval (M := V) (a :> b :> e) ε (boundedOrderedUnionComparison R X S Y) ↔
      (a ∈ X.val e ε ∧ b ∈ X.val e ε ∧ ⟨a, b⟩ₖ ∈ R.val e ε) ∨
      (a ∈ X.val e ε ∧ b ∈ Y.val e ε) ∨
      (a ∈ Y.val e ε ∧ b ∈ Y.val e ε ∧ ⟨a, b⟩ₖ ∈ S.val e ε) := by
  have hLift (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).val (a :> b :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 2 ![a, b] e ε t
  simp only [boundedOrderedUnionComparison, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, eval_boundedPairMemGraph_iff,
    Semiformula.eval_rel₂, Semiterm.val_bvar, hLift]
  rfl

theorem eval_boundedOrderProdGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOrderProdGraph T R X S Y B) ↔
      B.val e ε = X.val e ε ×ˢ Y.val e ε ∧
      T.val e ε = orderProdRel (R.val e ε) (X.val e ε)
        (S.val e ε) (Y.val e ε) := by
  rw [boundedOrderProdGraph, LogicalConnective.HomClass.map_and, eval_boundedProdGraph_iff]
  apply and_congr_right
  intro hB
  apply binaryRelationGraph_eq
  · rw [hB]
    exact orderProdRel_subset_prod _ _ _ _
  · intro a b
    rw [eval_boundedOrderProdComparison]
    constructor
    · intro hp
      have hBoth := kpair_mem_iff.mp (orderProdRel_subset_prod _ _ _ _ _ hp)
      obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp hBoth.1
      obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hBoth.2
      exact ⟨hB.symm ▸ kpair_mem_iff.mpr ⟨hx₁, hy₁⟩,
        hB.symm ▸ kpair_mem_iff.mpr ⟨hx₂, hy₂⟩,
        x₁, y₁, rfl, x₂, y₂, rfl, (kpair_mem_orderProdRel_iff.mp hp).2.2.2.2⟩
    · rintro ⟨ha, hb, x₁, y₁, rfl, x₂, y₂, rfl, hlt⟩
      have ha := kpair_mem_iff.mp (hB ▸ ha)
      have hb := kpair_mem_iff.mp (hB ▸ hb)
      exact kpair_mem_orderProdRel_iff.mpr ⟨ha.1, ha.2, hb.1, hb.2, hlt⟩

theorem eval_boundedOrderedUnionGraph (T R X S Y B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOrderedUnionGraph T R X S Y B) ↔
      B.val e ε = X.val e ε ∪ Y.val e ε ∧
      T.val e ε = orderedUnionRel (R.val e ε) (X.val e ε)
        (S.val e ε) (Y.val e ε) := by
  rw [boundedOrderedUnionGraph, LogicalConnective.HomClass.map_and,
    eval_boundedOrderCarrierUnionGraph]
  apply and_congr_right
  intro hB
  apply binaryRelationGraph_eq
  · rw [hB]
    exact orderedUnionRel_subset_prod _ _ _ _
  · intro a b
    rw [eval_boundedOrderedUnionComparison, hB, kpair_mem_orderedUnionRel_iff]
    constructor
    · rintro (⟨ha, hb, h⟩ | ⟨ha, hb⟩ | ⟨ha, hb, h⟩)
      · exact ⟨mem_union_iff.mpr (.inl ha), mem_union_iff.mpr (.inl hb), .inl ⟨ha, hb, h⟩⟩
      · exact ⟨mem_union_iff.mpr (.inl ha), mem_union_iff.mpr (.inr hb), .inr (.inl ⟨ha, hb⟩)⟩
      · exact ⟨mem_union_iff.mpr (.inr ha), mem_union_iff.mpr (.inr hb), .inr (.inr ⟨ha, hb, h⟩)⟩
    · exact fun h ↦ h.2.2

theorem eval_boundedRelationRestrictionGraph (T R X : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedRelationRestrictionGraph T R X) ↔
      T.val e ε = R.val e ε ∩ (X.val e ε ×ˢ X.val e ε) := by
  apply binaryRelationGraph_eq
  · exact fun p hp ↦ (mem_inter_iff.mp hp).2
  · intro a b
    have hLift : (boundedLiftTerm 2 R).val (a :> b :> e) ε = R.val e ε :=
      eval_boundedLiftTerm 2 ![a, b] e ε R
    rw [eval_boundedPairMemGraph_iff, hLift, mem_inter_iff, kpair_mem_iff]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2, h.1⟩, fun h ↦ ⟨h.2.2, h.1, h.2.1⟩⟩

theorem eval_orderProdRelFormula (e : Fin 5 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε orderProdRelFormula ↔
      e 0 = orderProdRel (e 1) (e 2) (e 3) (e 4) := by
  simp only [orderProdRelFormula, Semiformula.eval_ex, eval_boundedOrderProdGraph,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  exact ⟨fun ⟨_B, _hB, hT⟩ ↦ hT, fun hT ↦ ⟨e 2 ×ˢ e 4, rfl, hT⟩⟩

theorem eval_orderedUnionRelFormula (e : Fin 5 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε orderedUnionRelFormula ↔
      e 0 = orderedUnionRel (e 1) (e 2) (e 3) (e 4) := by
  simp only [orderedUnionRelFormula, Semiformula.eval_ex, eval_boundedOrderedUnionGraph,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  exact ⟨fun ⟨_B, _hB, hT⟩ ↦ hT, fun hT ↦ ⟨e 2 ∪ e 4, rfl, hT⟩⟩

theorem eval_relationRestrictionFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε relationRestrictionFormula ↔
      e 0 = e 1 ∩ (e 2 ×ˢ e 2) :=
  eval_boundedRelationRestrictionGraph #0 #1 #2 e ε

/-- Local correctness uses only the particular carrier product witness.
It does not require the local structure to satisfy any set-theory axioms. -/
theorem evalInSet_orderProdRelFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (hB : e 2 ×ˢ e 4 ∈ M) :
    evalInSet M e Empty.elim orderProdRelFormula ↔
      e 0 = orderProdRel (e 1) (e 2) (e 3) (e 4) := by
  have hBound : IsMembershipBounded
      (boundedOrderProdGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #3 #4 #5 #0) :=
    boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
  have hAbs (B : V) (hBM : B ∈ M) := hBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hBM he) (fun j ↦ nomatch j)
  rw [orderProdRelFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨B, hBM, h⟩
    exact ((eval_boundedOrderProdGraph #1 #2 #3 #4 #5 #0 (B :> e) Empty.elim).mp
      ((hAbs B hBM).mp h)).2
  · intro h
    exact ⟨e 2 ×ˢ e 4, hB, (hAbs _ hB).mpr
      ((eval_boundedOrderProdGraph #1 #2 #3 #4 #5 #0 _ Empty.elim).mpr ⟨rfl, h⟩)⟩

theorem evalInSet_orderedUnionRelFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 5 → V) (he : ∀ i, e i ∈ M) (hB : e 2 ∪ e 4 ∈ M) :
    evalInSet M e Empty.elim orderedUnionRelFormula ↔
      e 0 = orderedUnionRel (e 1) (e 2) (e 3) (e 4) := by
  have hBound : IsMembershipBounded
      (boundedOrderedUnionGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #3 #4 #5 #0) :=
    boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _
  have hAbs (B : V) (hBM : B ∈ M) := hBound.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (B :> e) Empty.elim
    (Fin.cases hBM he) (fun j ↦ nomatch j)
  rw [orderedUnionRelFormula, evalInSet_exs_iff]
  constructor
  · rintro ⟨B, hBM, h⟩
    exact ((eval_boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0 (B :> e) Empty.elim).mp
      ((hAbs B hBM).mp h)).2
  · intro h
    exact ⟨e 2 ∪ e 4, hB, (hAbs _ hB).mpr
      ((eval_boundedOrderedUnionGraph #1 #2 #3 #4 #5 #0 _ Empty.elim).mpr ⟨rfl, h⟩)⟩

theorem evalInSet_relationRestrictionFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim relationRestrictionFormula ↔
      e 0 = e 1 ∩ (e 2 ×ˢ e 2) :=
  (relationRestrictionFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) e Empty.elim he
    (fun j ↦ nomatch j)).trans (eval_relationRestrictionFormula e Empty.elim)

theorem orderProdRelFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 orderProdRelFormula ∧ IsLevyFormula.{0,
      v} 𝚷 1 orderProdRelFormula := by
  apply orderProdRelFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε P Q hP hQ
    exact ((eval_orderProdRelFormula (P :> e) ε).mp hP).trans
      ((eval_orderProdRelFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ e ε
    exact ⟨orderProdRel (e 0) (e 1) (e 2) (e 3),
      (eval_orderProdRelFormula _ ε).mpr rfl⟩

theorem orderedUnionRelFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 orderedUnionRelFormula ∧ IsLevyFormula.{0,
      v} 𝚷 1 orderedUnionRelFormula := by
  apply orderedUnionRelFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε P Q hP hQ
    exact ((eval_orderedUnionRelFormula (P :> e) ε).mp hP).trans
      ((eval_orderedUnionRelFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ e ε
    exact ⟨orderedUnionRel (e 0) (e 1) (e 2) (e 3),
      (eval_orderedUnionRelFormula _ ε).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelWellOrderStepSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem godelOrderingLabelOrder_isWellOrderOn :
    IsWellOrderOn (godelOrderingLabelOrder : V) godelOrderingLabelDomain := by
  let : IsOrdinal (5 : V) := IsOrdinal.nat (ofNat_mem_ω 5)
  let : IsOrdinal (2 : V) := IsOrdinal.nat (ofNat_mem_ω 2)
  exact orderProd_isWellOrderOn wellOrderOn_memRelOn wellOrderOn_memRelOn

/-- Nested product coding gives the argument-first, operation-label-last
well-order, entirely inside the native set-theoretic carriers. -/
theorem godelOrderingCodeOrder_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S) :=
  orderProd_isWellOrderOn
    (orderProd_isWellOrderOn godelOrderingLabelOrder_isWellOrderOn hR) hR

theorem godelOrderingEvaluation_mem_function (S : V) :
    godelOrderingEvaluation S ∈ range (godelOrderingEvaluation S) ^ godelOrderingCodeDomain S := by
  simpa only [domain_godelOrderingEvaluation] using IsFunction.mem_function
    (godelOrderingEvaluation S)

/-- Operation-code outputs are exactly the five binary and five unary
primitive outputs. Unary codes use their first argument as the harmless
second argument, so this statement also covers the empty carrier. -/
theorem mem_range_godelOrderingEvaluation {S z : V} :
    z ∈ range (godelOrderingEvaluation S) ↔
      (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
        ∃ a ∈ S, IsGodelUnaryOutput z a := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := mem_range_iff.mp h
    obtain ⟨hD, hz⟩ := kpair_mem_godelOrderingEvaluation.mp hc
    obtain ⟨p, hp, a, ha, rfl⟩ := mem_prod_iff.mp hD
    obtain ⟨l, hl, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨o, ho, t, ht, rfl⟩ := mem_prod_iff.mp hl
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin 2 t).mp ht
    fin_cases j
    · exact Or.inl ⟨a, ha, b, hb, i, by
        simpa [godelOrderingCodeValue, godelOrderingLabelValue,
          internalGodelBinaryValue_fin] using hz⟩
    · exact Or.inr ⟨a, ha, i, by
        simpa [godelOrderingCodeValue, godelOrderingLabelValue,
          internalGodelUnaryValue_fin] using hz⟩
  · rintro (⟨a, ha, b, hb, i, rfl⟩ | ⟨a, ha, i, rfl⟩)
    · let c : V := ⟨⟨⟨(i.val : V), (0 : V)⟩ₖ, b⟩ₖ, a⟩ₖ
      have hc : c ∈ godelOrderingCodeDomain S := by
        refine kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨?_, hb⟩, ha⟩
        exact kpair_mem_iff.mpr
          ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, by simp⟩
      apply mem_range_iff.mpr
      refine ⟨c, kpair_mem_godelOrderingEvaluation.mpr ⟨hc, ?_⟩⟩
      simp only [c, godelOrderingCodeValue, godelOrderingLabelValue,
        kpair.π₁_kpair, kpair.π₂_kpair, ite_true, internalGodelBinaryValue_fin]
    · let c : V := ⟨⟨⟨(i.val : V), (1 : V)⟩ₖ, a⟩ₖ, a⟩ₖ
      have hc : c ∈ godelOrderingCodeDomain S := by
        refine kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨?_, ha⟩, ha⟩
        exact kpair_mem_iff.mpr
          ⟨(mem_natCast_iff_exists_fin 5 _).mpr ⟨i, rfl⟩, by simp⟩
      apply mem_range_iff.mpr
      refine ⟨c, kpair_mem_godelOrderingEvaluation.mpr ⟨hc, ?_⟩⟩
      simp only [c, godelOrderingCodeValue, godelOrderingLabelValue,
        kpair.π₁_kpair, kpair.π₂_kpair, one_ne_zero, ite_false, internalGodelUnaryValue_fin]

theorem godelOrderingNew_subset_range (S : V) :
    godelOrderingNew S ⊆ range (godelOrderingEvaluation S) :=
  fun _ h ↦ (mem_sdiff_iff.mp h).1

theorem godelOrderingNew_disjoint (S : V) : S ∩ godelOrderingNew S = ∅ := by
  apply mem_ext
  intro z
  constructor
  · intro h
    obtain ⟨hz, hnew⟩ := mem_inter_iff.mp h
    exact ((mem_sdiff_iff.mp hnew).2 hz).elim
  · intro h
    exact (not_mem_empty h).elim

/-- Forgetting the order gives exactly the already defined simultaneous
primitive-closure step. No nonempty-carrier exception is needed. -/
theorem godelOrderingStep_carrier (S : V) :
    S ∪ godelOrderingNew S = godelClosureStep S := by
  apply mem_ext
  intro z
  rw [mem_union_iff, mem_godelClosureStep]
  change (z ∈ S ∨ z ∈ range (godelOrderingEvaluation S) \ S) ↔ _
  rw [mem_sdiff_iff, mem_range_godelOrderingEvaluation]
  change (z ∈ S ∨
    (((∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
      ∃ a ∈ S, IsGodelUnaryOutput z a) ∧ z ∉ S)) ↔
    z ∈ S ∨ (∃ a ∈ S, ∃ b ∈ S, IsGodelBinaryOutput z a b) ∨
      ∃ a ∈ S, IsGodelUnaryOutput z a
  by_cases hz : z ∈ S <;> simp [hz]

/-- Every ordered closure round well-orders the correct next carrier,
with genuine many-to-one operation codes compared by their least code. -/
theorem godelOrderingStep_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingStep R S) (godelClosureStep S) := by
  have hCode := godelOrderingCodeOrder_isWellOrderOn hR
  have hImage := hCode.orderedImageOrder (godelOrderingEvaluation_mem_function S)
  have hNew := hImage.restrictTo (godelOrderingNew_subset_range S)
  rw [← godelOrderingStep_carrier S]
  exact orderedUnion_isWellOrderOn (godelOrderingNew_disjoint S) hR hNew

/-- The entire old carrier is an initial segment of its next round.
Only relation support, not a raw-input well-order guard, is used here. -/
theorem godelOrderingStep_endExtension {R S : V} (hR : R ⊆ S ×ˢ S) :
    IsOrderEndExtension R S (godelOrderingStep R S) (godelClosureStep S) := by
  refine ⟨subset_godelClosureStep S, orderedUnionRel_left_subset hR, ?_, ?_⟩
  · intro x hx y hy
    exact orderedUnionRel_left_iff (godelOrderingNew_disjoint S) hx hy
  · intro x hx y _hy hyx
    exact ((orderedUnionRel_left_predecessor_iff (godelOrderingNew_disjoint S) hx).mp hyx).1

theorem godelOrderingSeed_disjoint (A : V) : A ∩ ({A} : V) = ∅ := by
  apply mem_ext
  intro z
  constructor
  · intro h
    obtain ⟨hz, hzA⟩ := mem_inter_iff.mp h
    have he := mem_singleton_iff.mp hzA
    exact (mem_irrefl A (he ▸ hz)).elim
  · intro h
    exact (not_mem_empty h).elim

/-- The carrier itself is the last point of the initial seed, after its
previously ordered elements and before any new operation outputs. -/
theorem godelOrderingSeedOrder_isWellOrderOn {R A : V} (hR : IsWellOrderOn R A) :
    IsWellOrderOn (godelOrderingSeedOrder R A) (A ∪ {A}) :=
  orderedUnion_isWellOrderOn (godelOrderingSeed_disjoint A) hR (singleton_isWellOrderOn A)

theorem godelOrderingSeedOrder_endExtension {R A : V} (hR : R ⊆ A ×ˢ A) :
    IsOrderEndExtension R A (godelOrderingSeedOrder R A) (A ∪ {A}) := by
  refine ⟨fun x hx ↦ mem_union_iff.mpr (Or.inl hx), orderedUnionRel_left_subset hR, ?_, ?_⟩
  · intro x hx y hy
    exact orderedUnionRel_left_iff (godelOrderingSeed_disjoint A) hx hy
  · intro x hx y _hy hyx
    exact ((orderedUnionRel_left_predecessor_iff (godelOrderingSeed_disjoint A) hx).mp hyx).1

end
end FFL.FirstOrder.SetTheory

/-! ### LocalSetFormulaEvaluation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V]

/-- Set-language terms without free names are assigned members whenever
their bound-variable assignment consists of members. No set axioms enter. -/
theorem closedSetTerm_mem_of_assignment {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (t : Semiterm ℒₛₑₜ Empty n) :
    t.val e Empty.elim ∈ M := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Membership bounds range over all their actual elements in a
transitive carrier, even when the body is not membership bounded. -/
theorem evalInSet_membershipBall_of_bound_mem {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (ht : t.val e Empty.elim ∈ M) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have hRaw : evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ M, x ∈ t.val e Empty.elim → evalInSet M (x :> e) Empty.elim φ := by
    cases t with
    | bvar i =>
      simp only [membershipBall, evalInSet_all_iff, evalInSet_or_iff, evalInSet_nrel_iff]
      simp [Semiformula.eval_nrel, rel_mem_iff, ← imp_iff_not_or]
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  rw [hRaw]
  exact ⟨fun h x hx ↦ h x (hM.transitive _ ht x hx) hx, fun h x _ hx ↦ h x hx⟩

theorem evalInSet_membershipBex_of_bound_mem {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (t : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (ht : t.val e Empty.elim ∈ M) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ := by
  have hRaw : evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ M, x ∈ t.val e Empty.elim ∧ evalInSet M (x :> e) Empty.elim φ := by
    cases t with
    | bvar i =>
      simp only [membershipBex, evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      simp [Semiformula.eval_rel, rel_mem_iff]
    | fvar i => exact Empty.elim i
    | func f _ => exact Empty.elim f
  rw [hRaw]
  exact ⟨fun ⟨x, _hx, hxt, hφ⟩ ↦ ⟨x, hxt, hφ⟩,
    fun ⟨x, hxt, hφ⟩ ↦ ⟨x, hM.transitive _ ht x hxt, hxt, hφ⟩⟩

theorem evalInSet_membershipBall {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    evalInSet M e Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ :=
  evalInSet_membershipBall_of_bound_mem hM e t φ (closedSetTerm_mem_of_assignment e he t)

theorem evalInSet_membershipBex {M : V} {n : ℕ}
    (hM : IsTransitive M) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (t : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + 1)) :
    evalInSet M e Empty.elim (membershipBex t φ) ↔
      ∃ x ∈ t.val e Empty.elim, evalInSet M (x :> e) Empty.elim φ :=
  evalInSet_membershipBex_of_bound_mem hM e t φ (closedSetTerm_mem_of_assignment e he t)

/-- Propositional combinations retain their usual local semantics for
arbitrary formulas; the induced carrier need not satisfy any theory. -/
theorem evalInSet_neg_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (∼ φ) ↔ ¬ evalInSet M e Empty.elim φ := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Eval (M := {x : V // x ∈ M}) eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ, ← hBridge (∼ φ)]
  simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq]

theorem evalInSet_imply_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ ψ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (φ 🡒 ψ) ↔
      (evalInSet M e Empty.elim φ → evalInSet M e Empty.elim ψ) := by
  change evalInSet M e Empty.elim ((∼ φ) ⋎ ψ) ↔ _
  rw [evalInSet_or_iff, evalInSet_neg_iff e he φ]
  exact imp_iff_not_or.symm

theorem evalInSet_iff_iff {M : V} {n : ℕ}
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (φ ψ : Semisentence ℒₛₑₜ n) :
    evalInSet M e Empty.elim (φ 🡘 ψ) ↔
      (evalInSet M e Empty.elim φ ↔ evalInSet M e Empty.elim ψ) := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin n → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hBridge (θ : Semisentence ℒₛₑₜ n) :
      Semiformula.Eval (M := {x : V // x ∈ M}) eM Empty.elim θ ↔
        evalInSet M e Empty.elim θ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M θ eM Empty.elim
  rw [← hBridge φ, ← hBridge ψ, ← hBridge (φ 🡘 ψ)]
  simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Structural local semantics for relation comprehension with an
arbitrary body. Bounded absoluteness is used only for the literal pair
checks, never for the possibly unbounded supplied predicate. -/
theorem evalInSet_boundedBinaryRelationGraph {M : V} {n : ℕ}
    (hM : IsTransitive M) (T B : Semiterm ℒₛₑₜ Empty n)
    (ψ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedBinaryRelationGraph T B ψ) ↔
      (∀ p ∈ T.val e Empty.elim, ∃ x ∈ B.val e Empty.elim,
        ∃ y ∈ B.val e Empty.elim, p = ⟨x, y⟩ₖ ∧
          evalInSet M (x :> y :> e) Empty.elim ψ) ∧
      ∀ x ∈ B.val e Empty.elim, ∀ y ∈ B.val e Empty.elim,
        evalInSet M (x :> y :> e) Empty.elim ψ → ⟨x, y⟩ₖ ∈ T.val e Empty.elim := by
  have hT := closedSetTerm_mem_of_assignment e he T
  have hB := closedSetTerm_mem_of_assignment e he B
  have hRow (p x y : V) (hp : p ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
      evalInSet M (y :> x :> p :> e) Empty.elim
        (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))) ↔
      evalInSet M (x :> y :> e) Empty.elim ψ := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hy (Fin.cases hx (Fin.cases hp he)))]
    have hValues : (fun i : Fin (n + 2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3)) i).val (y :> x :> p :> e) Empty.elim) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hValues]
  have hReverse (x y : V) (hx : x ∈ M) (hy : y ∈ M) :
      evalInSet M (y :> x :> e) Empty.elim
        (ψ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ))))) ↔
      evalInSet M (x :> y :> e) Empty.elim ψ := by
    rw [evalInSet_closed_subst M _ _ _ (Fin.cases hy (Fin.cases hx he))]
    have hValues : (fun i : Fin (n + 2) ↦
      ((Fin.cases #1 (Fin.cases #0 (fun j ↦ #(j.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 2)) i).val (y :> x :> e) Empty.elim) =
        (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hValues]
  rw [boundedBinaryRelationGraph, evalInSet_and_iff]
  apply and_congr
  · rw [evalInSet_membershipBall_of_bound_mem hM e T _ hT]
    apply forall_congr' (fun p ↦ imp_congr_right (fun hp ↦ ?_))
    have hpM := hM.transitive _ hT p hp
    rw [evalInSet_membershipBex_of_bound_mem hM (p :> e) (Rew.bShift B) _
      (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
    have hxM := hM.transitive _ hB x hx
    rw [evalInSet_membershipBex_of_bound_mem hM (x :> p :> e)
      (Rew.bShift (Rew.bShift B)) _ (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
    have hyM := hM.transitive _ hB y hy
    have hEnv : ∀ i, (y :> x :> p :> e) i ∈ M :=
      Fin.cases hyM (Fin.cases hxM (Fin.cases hpM he))
    have hPair := (boundedKPairGraph_membershipBounded
      (#2 : Semiterm ℒₛₑₜ Empty (n + 3)) #1 #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    rw [evalInSet_and_iff, hPair, hRow p x y hpM hxM hyM,
      eval_boundedKPairGraph_iff]
    rfl
  · rw [evalInSet_membershipBall_of_bound_mem hM e B _ hB]
    apply forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
    have hxM := hM.transitive _ hB x hx
    rw [evalInSet_membershipBall_of_bound_mem hM (x :> e) (Rew.bShift B) _
      (by simpa only [Semiterm.val_bShift] using hB)]
    simp only [Semiterm.val_bShift]
    apply forall_congr' (fun y ↦ imp_congr_right (fun hy ↦ ?_))
    have hyM := hM.transitive _ hB y hy
    have hEnv : ∀ i, (y :> x :> e) i ∈ M := Fin.cases hyM (Fin.cases hxM he)
    have hPair := (boundedPairMemGraph_membershipBounded
      (Rew.bShift (Rew.bShift T)) (#1 : Semiterm ℒₛₑₜ Empty (n + 2)) #0).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) _ Empty.elim hEnv (fun i ↦ nomatch i)
    rw [evalInSet_imply_iff _ hEnv, hReverse x y hxM hyM, hPair, eval_boundedPairMemGraph_iff]
    simp only [Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Relation comprehension identifies a named ambient relation from
pairwise local-body correctness. The relation need not itself be an
element of the local carrier for this semantic comparison. -/
theorem evalInSet_boundedBinaryRelationGraph_eq {M : V} {n : ℕ}
    (hM : IsTransitive M) (T B : Semiterm ℒₛₑₜ Empty n)
    (ψ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (Q : V) (hSub : Q ⊆ B.val e Empty.elim ×ˢ B.val e Empty.elim)
    (hPair : ∀ x ∈ B.val e Empty.elim, ∀ y ∈ B.val e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim ψ ↔ ⟨x, y⟩ₖ ∈ Q) :
    evalInSet M e Empty.elim (boundedBinaryRelationGraph T B ψ) ↔
      T.val e Empty.elim = Q := by
  rw [evalInSet_boundedBinaryRelationGraph hM T B ψ e he]
  constructor
  · rintro ⟨hRows, hTotal⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl, hψ⟩ := hRows p hp
      exact (hPair x hx y hy).mp hψ
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
      exact hTotal x hx y hy ((hPair x hx y hy).mpr hp)
  · intro hT
    rw [hT]
    refine ⟨?_, fun x hx y hy hψ ↦ (hPair x hx y hy).mp hψ⟩
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨x, hx, y, hy, rfl, (hPair x hx y hy).mpr hp⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingLeastCode -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The raw code retains both arguments, even when its label is unary. -/
theorem godelOrderingCodeDomain_code_iff {S l a b : V} :
    (⟨⟨l, b⟩ₖ, a⟩ₖ : V) ∈ godelOrderingCodeDomain S ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ b ∈ S ∧ a ∈ S := by
  simp only [godelOrderingCodeDomain, kpair_mem_iff, and_assoc]

/-- The unchanged nested product order compares first arguments, then
second arguments, and only then operation labels. -/
theorem godelOrderingCodeOrder_code_iff {R S l l' a a' b b' : V}
    (hl : l ∈ (godelOrderingLabelDomain : V)) (hl' : l' ∈ (godelOrderingLabelDomain : V))
    (ha : a ∈ S) (ha' : a' ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) :
    (⟨⟨⟨l, b⟩ₖ, a⟩ₖ, ⟨⟨l', b'⟩ₖ, a'⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S ↔
      ⟨a, a'⟩ₖ ∈ R ∨
        (a = a' ∧ (⟨b, b'⟩ₖ ∈ R ∨ (b = b' ∧ ⟨l, l'⟩ₖ ∈ (godelOrderingLabelOrder : V)))) := by
  simp only [godelOrderingCodeOrder, kpair_mem_orderProdRel_iff,
    kpair_mem_iff, hl, hl', ha, ha', hb, hb', true_and]

/-- With the label and first argument fixed, the real code order is
exactly the second-argument order; it does not discard that coordinate. -/
theorem godelOrderingCodeOrder_same_label_first_iff {R S l a b b' : V}
    (hR : IsStrictLinearOrderOn R S) (hl : l ∈ (godelOrderingLabelDomain : V))
    (ha : a ∈ S) (hb : b ∈ S) (hb' : b' ∈ S) :
    (⟨⟨⟨l, b⟩ₖ, a⟩ₖ, ⟨⟨l, b'⟩ₖ, a⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S ↔
      ⟨b, b'⟩ₖ ∈ R := by
  rw [godelOrderingCodeOrder_code_iff hl hl ha ha hb hb']
  simp only [hR.irrefl ha,
    godelOrderingLabelOrder_isWellOrderOn.1.irrefl hl, false_or, true_and,
    and_false, or_false]

/-- Unary evaluation ignores the second argument, although the original
code domain and code order still retain it. -/
theorem godelOrderingCodeValue_unary {l : V}
    (hUnary : kpair.π₂ l ≠ (0 : V)) (a b : V) :
    godelOrderingCodeValue (⟨⟨l, b⟩ₖ, a⟩ₖ : V) =
      internalGodelUnaryValue (kpair.π₁ l) a := by
  simp only [godelOrderingCodeValue, kpair.π₁_kpair, kpair.π₂_kpair]
  simp only [godelOrderingLabelValue, ite_eq_right hUnary]

/-- Any least code whose output is independent of its second argument
must use the least possible second argument. This is a fiber statement,
not merely a surjectivity witness. -/
theorem IsLeastFiberCode.godelOrdering_secondArgument_isLeast
    {R S l a b y : V} (hR : IsStrictLinearOrderOn R S)
    (hc : IsLeastFiberCode (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ⟨⟨l, b⟩ₖ, a⟩ₖ y)
    (hIndependent : ∀ d ∈ S,
      godelOrderingCodeValue (⟨⟨l, d⟩ₖ, a⟩ₖ : V) =
        godelOrderingCodeValue (⟨⟨l, b⟩ₖ, a⟩ₖ : V)) :
    IsLeastOf R S b := by
  obtain ⟨hl, hb, ha⟩ := godelOrderingCodeDomain_code_iff.mp hc.1
  have hy := (kpair_mem_godelOrderingEvaluation.mp hc.2.1).2
  refine ⟨hb, ?_⟩
  intro d hd
  have hD : (⟨⟨l, d⟩ₖ, a⟩ₖ : V) ∈ godelOrderingCodeDomain S :=
    godelOrderingCodeDomain_code_iff.mpr ⟨hl, hd, ha⟩
  have hRow : (⟨⟨⟨l, d⟩ₖ, a⟩ₖ, y⟩ₖ : V) ∈ godelOrderingEvaluation S :=
    kpair_mem_godelOrderingEvaluation.mpr ⟨hD, hy.trans (hIndependent d hd).symm⟩
  rcases hc.2.2 _ hD hRow with he | hlt
  · exact Or.inl (kpair_iff.mp (kpair_iff.mp he).1).2
  · exact Or.inr
      ((godelOrderingCodeOrder_same_label_first_iff hR hl ha hb hd).mp hlt)

/-- In particular, the dummy argument of an original least unary code
is the least carrier element, not necessarily its first argument. -/
theorem IsLeastFiberCode.godelOrdering_unary_secondArgument_isLeast
    {R S l a b y : V} (hR : IsStrictLinearOrderOn R S)
    (hc : IsLeastFiberCode (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ⟨⟨l, b⟩ₖ, a⟩ₖ y)
    (hUnary : kpair.π₂ l ≠ (0 : V)) : IsLeastOf R S b := by
  apply hc.godelOrdering_secondArgument_isLeast hR
  intro d _hd
  rw [godelOrderingCodeValue_unary hUnary, godelOrderingCodeValue_unary hUnary]

/-- Replacing a unary dummy argument by the least carrier element keeps
the exact output and never increases the unchanged original code order. -/
theorem godelOrderingUnaryCode_normalization {R S l a b m : V}
    (hl : l ∈ (godelOrderingLabelDomain : V)) (ha : a ∈ S) (hb : b ∈ S)
    (hUnary : kpair.π₂ l ≠ (0 : V)) (hm : IsLeastOf R S m) :
    (⟨⟨⟨l, m⟩ₖ, a⟩ₖ, godelOrderingCodeValue (⟨⟨l, b⟩ₖ, a⟩ₖ : V)⟩ₖ : V) ∈
      godelOrderingEvaluation S ∧
    ((⟨⟨l, m⟩ₖ, a⟩ₖ : V) = ⟨⟨l, b⟩ₖ, a⟩ₖ ∨
      (⟨⟨⟨l, m⟩ₖ, a⟩ₖ, ⟨⟨l, b⟩ₖ, a⟩ₖ⟩ₖ : V) ∈ godelOrderingCodeOrder R S) := by
  constructor
  · apply kpair_mem_godelOrderingEvaluation.mpr
    refine ⟨godelOrderingCodeDomain_code_iff.mpr ⟨hl, hm.1, ha⟩, ?_⟩
    rw [godelOrderingCodeValue_unary hUnary, godelOrderingCodeValue_unary hUnary]
  · rcases hm.2 b hb with he | hlt
    · exact Or.inl (he ▸ rfl)
    · exact Or.inr ((godelOrderingCodeOrder_code_iff hl hl ha ha hm.1 hb).mpr
        (Or.inr ⟨rfl, Or.inl hlt⟩))

/-- Retain every binary code and only unary codes using the least
carrier point as their dummy second argument. The ambient raw definitions
are not modified. -/
noncomputable def godelOrderingNormalizedCodeDomain (S m : V) : V :=
  {c ∈ godelOrderingCodeDomain S ;
    kpair.π₂ (kpair.π₁ (kpair.π₁ c)) = (0 : V) ∨ kpair.π₂ (kpair.π₁ c) = m}

instance godelOrderingNormalizedCodeDomain.definable :
    ℒₛₑₜ-function₂[V] godelOrderingNormalizedCodeDomain := by
  have hd : ℒₛₑₜ-relation₃[V] (fun E S m : V ↦ ∀ c,
      c ∈ E ↔ c ∈ godelOrderingCodeDomain S ∧
        (kpair.π₂ (kpair.π₁ (kpair.π₁ c)) = (0 : V) ∨ kpair.π₂ (kpair.π₁ c) = m)) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, godelOrderingNormalizedCodeDomain, mem_sep_iff]
  rfl

theorem godelOrderingNormalizedCodeDomain_code_iff {S m l a b : V} :
    (⟨⟨l, b⟩ₖ, a⟩ₖ : V) ∈ godelOrderingNormalizedCodeDomain S m ↔
      l ∈ (godelOrderingLabelDomain : V) ∧ b ∈ S ∧ a ∈ S ∧
        (kpair.π₂ l = (0 : V) ∨ b = m) := by
  simp only [godelOrderingNormalizedCodeDomain, mem_sep_iff,
    godelOrderingCodeDomain_code_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]

/-- Normalization is no-later in every original evaluation fiber,
including fibers shared by binary and unary operation codes. -/
theorem godelOrderingNormalizedCodeDomain_fiberDominating {R S m : V}
    (hm : IsLeastOf R S m) :
    IsFiberDominatingSubset (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m) := by
  refine ⟨sep_subset, ?_⟩
  intro c hc y hcy
  obtain ⟨p, hp, a, ha, rfl⟩ := mem_prod_iff.mp hc
  obtain ⟨l, hl, b, hb, rfl⟩ := mem_prod_iff.mp hp
  by_cases hBinary : kpair.π₂ l = (0 : V)
  · refine ⟨⟨⟨l, b⟩ₖ, a⟩ₖ, ?_, hcy, Or.inl rfl⟩
    exact godelOrderingNormalizedCodeDomain_code_iff.mpr ⟨hl, hb, ha, Or.inl hBinary⟩
  · have hNorm := godelOrderingUnaryCode_normalization hl ha hb hBinary hm
    have hy := (kpair_mem_godelOrderingEvaluation.mp hcy).2
    refine ⟨⟨⟨l, m⟩ₖ, a⟩ₖ, ?_, ?_, hNorm.2⟩
    · exact godelOrderingNormalizedCodeDomain_code_iff.mpr ⟨hl, hm.1, ha, Or.inr rfl⟩
    · exact hy.symm ▸ hNorm.1

/-- The normalized domain has exactly the original least representatives,
not merely enough representatives to give an isomorphic output order. -/
theorem isLeastFiberCode_godelOrderingNormalized_iff {R S m c y : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    IsLeastFiberCode
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) c y ↔
      IsLeastFiberCode (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) c y :=
  isLeastFiberCode_restrict_iff_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)

theorem range_godelOrderingEvaluation_normalized {R S m : V} (hm : IsLeastOf R S m) :
    range (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      range (godelOrderingEvaluation S) :=
  (godelOrderingNormalizedCodeDomain_fiberDominating hm).range_restrict
    (by rw [domain_godelOrderingEvaluation])

/-- The full least-code selector graph is unchanged by normalization. -/
theorem leastFiberCodeGraph_godelOrderingNormalized {R S m : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    leastFiberCodeGraph
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      leastFiberCodeGraph (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) :=
  leastFiberCodeGraph_restrict_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)
    (by rw [domain_godelOrderingEvaluation])

/-- In particular, the original primitive-round output order is literally
unchanged, with all binary/unary ties still resolved by the original codes. -/
theorem orderedImageOrder_godelOrderingNormalized {R S m : V}
    (hR : IsWellOrderOn R S) (hm : IsLeastOf R S m) :
    orderedImageOrder
        (godelOrderingCodeOrder R S ∩
          (godelOrderingNormalizedCodeDomain S m ×ˢ godelOrderingNormalizedCodeDomain S m))
        (godelOrderingNormalizedCodeDomain S m)
        (restrict (godelOrderingEvaluation S) (godelOrderingNormalizedCodeDomain S m)) =
      orderedImageOrder (godelOrderingCodeOrder R S)
        (godelOrderingCodeDomain S) (godelOrderingEvaluation S) :=
  orderedImageOrder_restrict_of_fiberDominatingSubset
    (godelOrderingCodeOrder_isWellOrderOn hR).1
    (godelOrderingNormalizedCodeDomain_fiberDominating hm)
    (by rw [domain_godelOrderingEvaluation])


end
end FFL.FirstOrder.SetTheory

/-! ### GodelWellOrderClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneously enlarge the carrier and append the newly generated
points in their least-code order. No well-order guard enters this raw map. -/
noncomputable def godelOrderingStateStep (p : V) : V :=
  ⟨godelClosureStep (kpair.π₁ p), godelOrderingStep (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance godelOrderingStateStep.definable : ℒₛₑₜ-function₁[V] godelOrderingStateStep := by
  unfold godelOrderingStateStep
  zdef

/-- The entire native-omega history of ordered closure rounds. -/
noncomputable def godelOrderingStates (R S : V) : V :=
  omegaClassIteration godelOrderingStateStep godelOrderingStateStep.definable ⟨S, R⟩ₖ

instance godelOrderingStates.definable : ℒₛₑₜ-function₂[V] godelOrderingStates := by
  let := omegaClassIteration.definable (godelOrderingStateStep : V → V)
    godelOrderingStateStep.definable
  unfold godelOrderingStates
  zdef

theorem godelOrderingStates_spec (R S : V) :
    IsOmegaClassIteration godelOrderingStateStep ⟨S, R⟩ₖ (godelOrderingStates R S) :=
  omegaClassIteration_spec _ _ _

noncomputable def godelOrderingState (R S n : V) : V := (godelOrderingStates R S) ‘ n

instance godelOrderingState.definable : ℒₛₑₜ-function₃[V] godelOrderingState := by
  unfold godelOrderingState
  zdef

@[simp] theorem godelOrderingState_zero (R S : V) : godelOrderingState R S 0 = ⟨S, R⟩ₖ :=
  (godelOrderingStates_spec R S).2.2.1

theorem godelOrderingState_succ (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    godelOrderingState R S (succ n) =
      godelOrderingStateStep (godelOrderingState R S n) :=
  (godelOrderingStates_spec R S).2.2.2 n hn

/-- Native induction identifies every carrier, including internal finite
indices not represented by an external Lean natural number. -/
theorem godelOrderingState_carrier (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    kpair.π₁ (godelOrderingState R S n) = godelClosureStage S n := by
  apply naturalNumber_induction (P := fun n ↦
    kpair.π₁ (godelOrderingState R S n) = godelClosureStage S n) (by zdef)
    (by simp) ?_ n hn
  intro m hm ih
  simp only [godelOrderingState_succ R S hm, godelOrderingStateStep, kpair.π₁_kpair,
    godelClosureStage_succ S hm, ih]

theorem godelOrderingState_eq_pair (R S : V) {n : V} (hn : n ∈ (ω : V)) :
    godelOrderingState R S n =
      ⟨godelClosureStage S n, kpair.π₂ (godelOrderingState R S n)⟩ₖ := by
  apply naturalNumber_induction (P := fun n ↦ godelOrderingState R S n =
    ⟨godelClosureStage S n, kpair.π₂ (godelOrderingState R S n)⟩ₖ) (by zdef)
    (by simp) ?_ n hn
  intro m hm _ih
  simp only [godelOrderingState_succ R S hm, godelOrderingStateStep, kpair.π₂_kpair,
    godelClosureStage_succ S hm, godelOrderingState_carrier R S hm]

theorem godelOrderingState_isWellOrderOn {R S n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) :
    IsWellOrderOn (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  apply naturalNumber_induction (P := fun n ↦
    IsWellOrderOn (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
    (by zdef) (by simpa using hR) ?_ n hn
  intro m hm ih
  simpa only [godelOrderingState_succ R S hm, godelOrderingStateStep, kpair.π₂_kpair,
    godelClosureStage_succ S hm, godelOrderingState_carrier R S hm] using
    godelOrderingStep_isWellOrderOn ih

theorem godelOrderingState_endExtension_succ {R S n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)
      (kpair.π₂ (godelOrderingState R S (succ n))) (godelClosureStage S (succ n)) := by
  simpa only [godelOrderingState_succ R S hn, godelOrderingStateStep, kpair.π₂_kpair,
    godelClosureStage_succ S hn, godelOrderingState_carrier R S hn] using
    godelOrderingStep_endExtension (godelOrderingState_isWellOrderOn hR hn).1.subset_prod

theorem godelOrderingState_endExtension {R S m n : V} (hR : IsWellOrderOn R S)
    (hn : n ∈ (ω : V)) (hmn : m ∈ n) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
      (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  have hAll : ∀ n ∈ (ω : V), ∀ m ∈ n,
      IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
        (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
    apply naturalNumber_induction (P := fun n ↦ ∀ m ∈ n,
      IsOrderEndExtension (kpair.π₂ (godelOrderingState R S m)) (godelClosureStage S m)
        (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)) (by zdef)
    · intro m hm
      exact (not_mem_empty hm).elim
    · intro n hn ih m hm
      rcases mem_succ_iff.mp hm with rfl | hm
      · exact godelOrderingState_endExtension_succ hR hn
      · exact (ih m hm).trans (godelOrderingState_endExtension_succ hR hn)
  exact hAll n hn m hmn

noncomputable def godelOrderingHullFamily (R S : V) : V := range (godelOrderingStates R S)

instance godelOrderingHullFamily.definable : ℒₛₑₜ-function₂[V] godelOrderingHullFamily := by
  unfold godelOrderingHullFamily
  zdef

theorem mem_godelOrderingHullFamily {R S p : V} :
    p ∈ godelOrderingHullFamily R S ↔
      ∃ n ∈ (ω : V), p = godelOrderingState R S n := by
  have hSpec := godelOrderingStates_spec R S
  let := hSpec.1
  have hf : godelOrderingStates R S ∈ range (godelOrderingStates R S) ^ (ω : V) := by
    rw [← hSpec.2.1]
    exact IsFunction.mem_function _
  constructor
  · intro hp
    obtain ⟨n, hnp⟩ := mem_range_iff.mp hp
    exact ⟨n, hSpec.2.1 ▸ mem_domain_of_kpair_mem hnp, (value_eq_of_kpair_mem hf hnp).symm⟩
  · rintro ⟨n, hn, rfl⟩
    exact value_mem_range hf hn

theorem kpair_mem_godelOrderingHullFamily {R S X T : V} :
    ⟨X, T⟩ₖ ∈ godelOrderingHullFamily R S ↔
      ∃ n ∈ (ω : V), X = godelClosureStage S n ∧
        T = kpair.π₂ (godelOrderingState R S n) := by
  rw [mem_godelOrderingHullFamily]
  constructor
  · rintro ⟨n, hn, h⟩
    have he := kpair_inj (h.trans (godelOrderingState_eq_pair R S hn))
    exact ⟨n, hn, he⟩
  · rintro ⟨n, hn, rfl, rfl⟩
    exact ⟨n, hn, (godelOrderingState_eq_pair R S hn).symm⟩

theorem godelOrderingHullFamily_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S)
    {X T : V} (hXT : ⟨X, T⟩ₖ ∈ godelOrderingHullFamily R S) : IsWellOrderOn T X := by
  obtain ⟨n, hn, rfl, rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
  exact godelOrderingState_isWellOrderOn hR hn

theorem godelOrderingHullFamily_directed {R S : V} (hR : IsWellOrderOn R S)
    {X T : V} (hXT : ⟨X, T⟩ₖ ∈ godelOrderingHullFamily R S)
    {Y U : V} (hYU : ⟨Y, U⟩ₖ ∈ godelOrderingHullFamily R S) :
    ∃ Z W : V, ⟨Z, W⟩ₖ ∈ godelOrderingHullFamily R S ∧
      IsOrderEndExtension T X W Z ∧ IsOrderEndExtension U Y W Z := by
  obtain ⟨m, hm, rfl, rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
  obtain ⟨n, hn, rfl, rfl⟩ := kpair_mem_godelOrderingHullFamily.mp hYU
  let := IsOrdinal.nat hm
  let := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (α := m) (β := n) with hmn | rfl | hnm
  · exact ⟨_, _, kpair_mem_godelOrderingHullFamily.mpr ⟨n, hn, rfl, rfl⟩,
      godelOrderingState_endExtension hR hn hmn, IsOrderEndExtension.refl _ _⟩
  · exact ⟨_, _, kpair_mem_godelOrderingHullFamily.mpr ⟨m, hm, rfl, rfl⟩,
      IsOrderEndExtension.refl _ _, IsOrderEndExtension.refl _ _⟩
  · exact ⟨_, _, kpair_mem_godelOrderingHullFamily.mpr ⟨m, hm, rfl, rfl⟩,
      IsOrderEndExtension.refl _ _, godelOrderingState_endExtension hR hm hnm⟩

theorem godelOrderingHullFamily_carrier (R S : V) :
    wellOrderFamilyCarrier (godelOrderingHullFamily R S) = godelClosure S := by
  apply mem_ext
  intro z
  rw [mem_wellOrderFamilyCarrier, mem_godelClosure]
  constructor
  · rintro ⟨X, T, hXT, hz⟩
    obtain ⟨n, hn, rfl, _hT⟩ := kpair_mem_godelOrderingHullFamily.mp hXT
    exact ⟨n, hn, hz⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨_, _, kpair_mem_godelOrderingHullFamily.mpr ⟨n, hn, rfl, rfl⟩, hz⟩

/-- The canonical ordered whole-omega hull, defined on all raw seeds. -/
noncomputable def godelOrderingHullOrder (R S : V) : V :=
  wellOrderFamilyRelation (godelOrderingHullFamily R S)

instance godelOrderingHullOrder.definable : ℒₛₑₜ-function₂[V] godelOrderingHullOrder := by
  unfold godelOrderingHullOrder
  zdef

theorem godelOrderingHullOrder_isWellOrderOn {R S : V} (hR : IsWellOrderOn R S) :
    IsWellOrderOn (godelOrderingHullOrder R S) (godelClosure S) := by
  rw [← godelOrderingHullFamily_carrier R S]
  exact wellOrderFamily_isWellOrderOn
    (fun _ _ h ↦ godelOrderingHullFamily_isWellOrderOn hR h)
    (fun _ _ h _ _ k ↦ godelOrderingHullFamily_directed hR h k)

theorem godelOrderingHullOrder_endExtension {R S : V} (hR : IsWellOrderOn R S) :
    IsOrderEndExtension R S (godelOrderingHullOrder R S) (godelClosure S) := by
  have hSeed : ⟨S, R⟩ₖ ∈ godelOrderingHullFamily R S := by
    apply mem_godelOrderingHullFamily.mpr
    exact ⟨0, zero_mem_ω, (godelOrderingState_zero R S).symm⟩
  have h := wellOrderFamily_endExtension
    (fun _ _ h ↦ godelOrderingHullFamily_isWellOrderOn hR h)
    (fun _ _ h _ _ k ↦ godelOrderingHullFamily_directed hR h k) hSeed
  rwa [godelOrderingHullFamily_carrier R S] at h

/-- Restrict the ordered primitive hull to the typed definable power
set. The definition has no well-order validity test on the old relation. -/
noncomputable def godelDefinablePowerSetOrder (R A : V) : V :=
  godelOrderingHullOrder (godelOrderingSeedOrder R A) (A ∪ {A}) ∩
    (transitiveDefinablePowerSet A ×ˢ transitiveDefinablePowerSet A)

instance godelDefinablePowerSetOrder.definable :
    ℒₛₑₜ-function₂[V] godelDefinablePowerSetOrder := by
  unfold godelDefinablePowerSetOrder
  zdef

theorem godelDefinablePowerSetOrder_isWellOrderOn {R A : V}
    (hA : IsTransitive A) (hR : IsWellOrderOn R A) :
    IsWellOrderOn (godelDefinablePowerSetOrder R A) (transitiveDefinablePowerSet A) := by
  unfold godelDefinablePowerSetOrder
  rw [transitiveDefinablePowerSet_of_transitive hA]
  exact (godelOrderingHullOrder_isWellOrderOn
    (godelOrderingSeedOrder_isWellOrderOn hR)).restrictTo (definablePowerSet_subset_godelClosure A)

/-- The old order is still an initial segment after restricting the
ordered primitive hull to Def(A). Transitivity supplies A ⊆ Def(A). -/
theorem godelDefinablePowerSetOrder_endExtension {R A : V}
    (hA : IsTransitive A) (hR : IsWellOrderOn R A) :
    IsOrderEndExtension R A (godelDefinablePowerSetOrder R A)
      (transitiveDefinablePowerSet A) := by
  have hSeed := godelOrderingSeedOrder_isWellOrderOn hR
  have hEnd := (godelOrderingSeedOrder_endExtension hR.1.subset_prod).trans
    (godelOrderingHullOrder_endExtension hSeed)
  unfold godelDefinablePowerSetOrder
  rw [transitiveDefinablePowerSet_of_transitive hA]
  exact hEnd.restrict_target hR.1.subset_prod hA.subset_definablePowerSet
    (definablePowerSet_subset_godelClosure A)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelWellOrderStepComplexity -/

namespace FFL.FirstOrder.SetTheory
section
universe v

private theorem orderingConj_bounded {ξ : Type*} {n m : ℕ}
    (p : Fin m → Semiformula ℒₛₑₜ ξ n) (hp : ∀ i, IsMembershipBounded (p i)) :
    IsMembershipBounded (Matrix.conj p) := by
  induction m with
  | zero => exact .verum
  | succ m ih => exact .and (hp 0) (ih _ (fun i ↦ hp i.succ))

private theorem orderingDisj_bounded {ξ : Type*} {n m : ℕ}
    (p : Fin m → Semiformula ℒₛₑₜ ξ n) (hp : ∀ i, IsMembershipBounded (p i)) :
    IsMembershipBounded (Matrix.disj p) := by
  induction m with
  | zero => exact .falsum
  | succ m ih => exact .or (hp 0) (ih _ (fun i ↦ hp i.succ))

/-- An operation-code output is checked by intrinsic bounded decoding.
The finite labels are native sets; no arbitrary code is decoded externally. -/
def boundedGodelOrderingOutput {ξ : Type*} {n : ℕ} (z c : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedPairComponents c (boundedPairComponents #0 (boundedPairComponents #0
    (Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #0 ⋏
      ((boundedNumeralGraph 0 #1 ⋏ boundedGodelBinaryGraph i (boundedLiftTerm 6 z) #5 #3) ⋎
        (boundedNumeralGraph 1 #1 ⋏ boundedGodelUnaryGraph i (boundedLiftTerm 6 z) #5)))))

theorem boundedGodelOrderingOutput_membershipBounded {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelOrderingOutput z c) :=
  boundedPairComponents_membershipBounded _ (boundedPairComponents_membershipBounded _
    (boundedPairComponents_membershipBounded _ (orderingDisj_bounded _ (fun _i ↦
      .and (boundedNumeralGraph_membershipBounded _ _)
        (.or (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedGodelBinaryGraph_membershipBounded _ _ _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (boundedGodelUnaryGraph_membershipBounded _ _ _)))))))

/-- A bounded whole evaluation graph on a supplied domain and range bound.
Its intended domain consists of the actual well-formed operation codes. -/
def boundedGodelOrderingEvaluationGraph {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph E D B ⋏ membershipBall D (membershipBex (Rew.bShift B)
    (boundedPairMemGraph (boundedLiftTerm 2 E) #1 #0 ⋏ boundedGodelOrderingOutput #0 #1))

theorem boundedGodelOrderingEvaluationGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelOrderingEvaluationGraph E D B) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball D (.bex _ (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedGodelOrderingOutput_membershipBounded _ _))))

/-- Sixteen concrete witnesses precede (output,old order,old carrier).
Every check is literal membership bounded, including whole evaluation. -/
def godelOrderingStepChecks : Fin 15 → Semisentence ℒₛₑₜ 19 :=
  ![boundedNumeralGraph 5 #0,
    boundedNumeralGraph 2 #1,
    boundedGodelMembershipRestrictionGraph #3 #0 #0,
    boundedGodelMembershipRestrictionGraph #4 #1 #1,
    boundedOrderProdGraph #5 #3 #0 #4 #1 #2,
    boundedProdGraph #6 #2 #18,
    boundedProdGraph #7 #6 #18,
    boundedOrderProdGraph #8 #5 #2 #17 #18 #6,
    boundedOrderProdGraph #9 #8 #6 #17 #18 #7,
    boundedGodelOrderingEvaluationGraph #10 #7 #11,
    boundedRangeGraph #11 #10,
    boundedGodelDiffGraph #12 #11 #18,
    boundedOrderedImageGraph #13 #9 #7 #10 #11,
    boundedRelationRestrictionGraph #14 #13 #12,
    boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15]

def godelOrderingStepMatrix : Semisentence ℒₛₑₜ 19 := Matrix.conj godelOrderingStepChecks

private theorem orderingCheck0_bounded : IsMembershipBounded (godelOrderingStepChecks 0) :=
  boundedNumeralGraph_membershipBounded _ _
private theorem orderingCheck1_bounded : IsMembershipBounded (godelOrderingStepChecks 1) :=
  boundedNumeralGraph_membershipBounded _ _
private theorem orderingCheck2_bounded : IsMembershipBounded (godelOrderingStepChecks 2) :=
  boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck3_bounded : IsMembershipBounded (godelOrderingStepChecks 3) :=
  boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck4_bounded : IsMembershipBounded (godelOrderingStepChecks 4) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck5_bounded : IsMembershipBounded (godelOrderingStepChecks 5) :=
  boundedProdGraph_membershipBounded _ _ _
private theorem orderingCheck6_bounded : IsMembershipBounded (godelOrderingStepChecks 6) :=
  boundedProdGraph_membershipBounded _ _ _
private theorem orderingCheck7_bounded : IsMembershipBounded (godelOrderingStepChecks 7) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck8_bounded : IsMembershipBounded (godelOrderingStepChecks 8) :=
  boundedOrderProdGraph_membershipBounded _ _ _ _ _ _
private theorem orderingCheck9_bounded : IsMembershipBounded (godelOrderingStepChecks 9) :=
  boundedGodelOrderingEvaluationGraph_membershipBounded _ _ _
private theorem orderingCheck10_bounded : IsMembershipBounded (godelOrderingStepChecks 10) :=
  boundedRangeGraph_membershipBounded _ _
private theorem orderingCheck11_bounded : IsMembershipBounded (godelOrderingStepChecks 11) :=
  boundedGodelDiffGraph_membershipBounded _ _ _
private theorem orderingCheck12_bounded : IsMembershipBounded (godelOrderingStepChecks 12) :=
  boundedOrderedImageGraph_membershipBounded _ _ _ _ _
private theorem orderingCheck13_bounded : IsMembershipBounded (godelOrderingStepChecks 13) :=
  boundedRelationRestrictionGraph_membershipBounded _ _ _
private theorem orderingCheck14_bounded : IsMembershipBounded (godelOrderingStepChecks 14) :=
  boundedOrderedUnionGraph_membershipBounded _ _ _ _ _ _

theorem godelOrderingStepMatrix_membershipBounded : IsMembershipBounded godelOrderingStepMatrix
  := by
  apply orderingConj_bounded
  exact Fin.cases orderingCheck0_bounded (Fin.cases orderingCheck1_bounded
    (Fin.cases orderingCheck2_bounded (Fin.cases orderingCheck3_bounded
    (Fin.cases orderingCheck4_bounded (Fin.cases orderingCheck5_bounded
    (Fin.cases orderingCheck6_bounded (Fin.cases orderingCheck7_bounded
    (Fin.cases orderingCheck8_bounded (Fin.cases orderingCheck9_bounded
    (Fin.cases orderingCheck10_bounded (Fin.cases orderingCheck11_bounded
    (Fin.cases orderingCheck12_bounded (Fin.cases orderingCheck13_bounded
    (Fin.cases orderingCheck14_bounded (fun i ↦ Fin.elim0 i)))))))))))))))

def godelOrderingStepFormula : Semisentence ℒₛₑₜ 3 := ∃¹^[16] godelOrderingStepMatrix

private theorem orderingExsItr_sigma {n m : ℕ} {φ : Semisentence ℒₛₑₜ (n + m)}
    (hφ : IsLevyFormula.{0, v} 𝚺 1 φ) : IsLevyFormula.{0, v} 𝚺 1 (∃¹^[m] φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact ih hφ.exs

theorem godelOrderingStepFormula_sigmaOne : IsLevyFormula.{0, v} 𝚺 1 godelOrderingStepFormula :=
  orderingExsItr_sigma ((IsLevyFormula.of_bounded 𝚺
    godelOrderingStepMatrix_membershipBounded).of_zero)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelOrderingOutput_raw {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelOrderingOutput z c) ↔
      ∃ p a : V, c.val e ε = ⟨p, a⟩ₖ ∧ ∃ l b : V, p = ⟨l, b⟩ₖ ∧
        ∃ o t : V, l = ⟨o, t⟩ₖ ∧ ∃ i : Fin 5, o = (i.val : V) ∧
          ((t = 0 ∧ z.val e ε = godelBinaryOperation i a b) ∨
            (t = 1 ∧ z.val e ε = godelUnaryOperation i a)) := by
  have hInner (p a l b o t : V) :
      Semiformula.Eval (M := V) (o :> t :> l :> b :> p :> a :> e) ε
        (Matrix.disj fun i : Fin 5 ↦ boundedNumeralGraph i.val #0 ⋏
          ((boundedNumeralGraph 0 #1 ⋏ boundedGodelBinaryGraph i (boundedLiftTerm 6 z) #5 #3) ⋎
            (boundedNumeralGraph 1 #1 ⋏ boundedGodelUnaryGraph i (boundedLiftTerm 6 z) #5))) ↔
      ∃ i : Fin 5, o = (i.val : V) ∧
        ((t = 0 ∧ z.val e ε = godelBinaryOperation i a b) ∨
          (t = 1 ∧ z.val e ε = godelUnaryOperation i a)) := by
    have hLift : (boundedLiftTerm 6 z).val (o :> t :> l :> b :> p :> a :> e) ε =
        z.val e ε := eval_boundedLiftTerm 6 ![o, t, l, b, p, a] e ε z
    simp only [Matrix.disj_hom_prop, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, eval_boundedNumeralGraph_iff,
      eval_boundedGodelBinaryGraph, eval_boundedGodelUnaryGraph, hLift, Semiterm.val_bvar]
    rfl
  simp only [boundedGodelOrderingOutput, eval_boundedPairComponents,
    Semiterm.val_bvar, Matrix.cons_val_zero, hInner]

theorem eval_boundedGodelOrderingOutput {ξ : Type*} {n : ℕ}
    (z c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) (S : V)
    (hc : c.val e ε ∈ godelOrderingCodeDomain S) :
    Semiformula.Eval (M := V) e ε (boundedGodelOrderingOutput z c) ↔
      z.val e ε = godelOrderingCodeValue (c.val e ε) := by
  obtain ⟨p, hp, a, ha, hcEq⟩ := mem_prod_iff.mp hc
  obtain ⟨l, hl, b, hb, hpEq⟩ := mem_prod_iff.mp hp
  obtain ⟨o, ho, t, ht, hlEq⟩ := mem_prod_iff.mp hl
  obtain ⟨i, hi⟩ := (mem_natCast_iff_exists_fin 5 o).mp ho
  obtain ⟨j, hj⟩ := (mem_natCast_iff_exists_fin 2 t).mp ht
  have hRaw := eval_boundedGodelOrderingOutput_raw z c e ε
  rw [hcEq, hpEq, hlEq, hi, hj] at hRaw ⊢
  rw [hRaw]
  have hTags (a b : Fin 5) : ((a.val : V) = (b.val : V)) ↔ a = b := by
    change SetSyntaxQuotation.natCode a.val = SetSyntaxQuotation.natCode b.val ↔ a = b
    rw [SetSyntaxQuotation.natCode_eq_iff]
    exact Fin.ext_iff.symm
  simp only [kpair_iff]
  fin_cases j <;> simp [and_assoc, hTags, godelOrderingCodeValue, godelOrderingLabelValue,
    internalGodelBinaryValue_fin, internalGodelUnaryValue_fin]

theorem eval_boundedGodelOrderingEvaluationGraph {ξ : Type*} {n : ℕ}
    (E D B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) (S : V)
    (hD : D.val e ε = godelOrderingCodeDomain S) :
    Semiformula.Eval (M := V) e ε (boundedGodelOrderingEvaluationGraph E D B) ↔
      E.val e ε = godelOrderingEvaluation S ∧
        E.val e ε ∈ B.val e ε ^ D.val e ε := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelOrderingEvaluationGraph E D B) ↔
      E.val e ε ∈ B.val e ε ^ D.val e ε ∧
      ∀ c ∈ D.val e ε, ∃ z ∈ B.val e ε,
        ⟨c, z⟩ₖ ∈ E.val e ε ∧ z = godelOrderingCodeValue c := by
    rw [boundedGodelOrderingEvaluationGraph, LogicalConnective.HomClass.map_and,
      eval_boundedFunctionGraph_iff, eval_membershipBall]
    apply and_congr_right
    intro _hf
    apply forall_congr' (fun c ↦ imp_congr_right (fun hc ↦ ?_))
    rw [eval_membershipBex]
    have hShift : (Rew.bShift B).val (c :> e) ε = B.val e ε :=
      Semiterm.val_bShift c B
    rw [hShift]
    apply exists_congr (fun z ↦ and_congr_right (fun _hz ↦ ?_))
    rw [LogicalConnective.HomClass.map_and, eval_boundedPairMemGraph_iff,
      eval_boundedGodelOrderingOutput #0 #1 (z :> c :> e) ε S (hD ▸ hc)]
    have hLift : (boundedLiftTerm 2 E).val (z :> c :> e) ε = E.val e ε :=
      eval_boundedLiftTerm 2 ![z, c] e ε E
    rw [hLift]
    rfl
  rw [hRaw]
  constructor
  · rintro ⟨hf, hRows⟩
    let := IsFunction.of_mem hf
    refine ⟨?_, hf⟩
    have hGraph : E.val e ε = classFunctionRestriction godelOrderingCodeValue
        godelOrderingCodeValue.definable (D.val e ε) := by
      apply classFunctionRestriction_eq_of_graph godelOrderingCodeValue.definable
        (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
      intro c hc z
      obtain ⟨y, _hy, hcy, hy⟩ := hRows c hc
      constructor
      · intro hcz
        exact (IsFunction.unique (f := E.val e ε) hcz hcy).trans hy
      · intro hz
        exact hz.symm ▸ hy ▸ hcy
    rw [hGraph, hD]
    rfl
  · rintro ⟨hE, hf⟩
    refine ⟨hf, ?_⟩
    intro c hc
    obtain ⟨z, hz, hcz⟩ := exists_of_mem_function hf c hc
    refine ⟨z, hz, hcz, ?_⟩
    rw [hE] at hcz
    exact (kpair_mem_godelOrderingEvaluation.mp hcz).2

private theorem ordering_memRelOn_eq (X : V) :
    memRelOn X = membershipRestriction X X := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
    exact kpair_mem_membershipRestriction_iff.mpr (kpair_mem_memRelOn_iff.mp hp)
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (membershipRestriction_subset_prod X X p hp)
    exact kpair_mem_memRelOn_iff.mpr (kpair_mem_membershipRestriction_iff.mp hp)

/-- The concrete finite witness list used for local completeness. This
does not include an omega operation hull or any transfinite history. -/
noncomputable def godelOrderingStepWitnesses (R S : V) : Fin 16 → V :=
  ![5, 2, godelOrderingLabelDomain, memRelOn 5, memRelOn 2,
    godelOrderingLabelOrder, godelOrderingLabelDomain ×ˢ S, godelOrderingCodeDomain S,
    orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S,
    godelOrderingCodeOrder R S, godelOrderingEvaluation S, range (godelOrderingEvaluation S),
    godelOrderingNew S,
    orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S),
    orderedImageOrder (godelOrderingCodeOrder R S) (godelOrderingCodeDomain S)
      (godelOrderingEvaluation S) ∩
      (godelOrderingNew S ×ˢ godelOrderingNew S), S ∪ godelOrderingNew S]

theorem godelOrderingStepMatrix_sound (e : Fin 19 → V) (ε : Empty → V)
    (h : Semiformula.Eval (M := V) e ε godelOrderingStepMatrix) :
    e 16 = godelOrderingStep (e 17) (e 18) := by
  have hChecks : ∀ i : Fin 15, Semiformula.Eval (M := V) e ε (godelOrderingStepChecks i) := by
    simpa only [godelOrderingStepMatrix, Matrix.conj_hom_prop] using h
  have h0 : e 0 = (5 : V) := (eval_boundedNumeralGraph_iff 5 #0 e ε).mp (hChecks 0)
  have h1 : e 1 = (2 : V) := (eval_boundedNumeralGraph_iff 2 #1 e ε).mp (hChecks 1)
  have h3raw := (eval_boundedGodelMembershipRestrictionGraph #3 #0 #0 e ε).mp (hChecks 2)
  have h4raw := (eval_boundedGodelMembershipRestrictionGraph #4 #1 #1 e ε).mp (hChecks 3)
  have h3 : e 3 = memRelOn 5 := by
    simpa only [Semiterm.val_bvar, h0, ordering_memRelOn_eq] using h3raw
  have h4 : e 4 = memRelOn 2 := by
    simpa only [Semiterm.val_bvar, h1, ordering_memRelOn_eq] using h4raw
  have hLabel := (eval_boundedOrderProdGraph #5 #3 #0 #4 #1 #2 e ε).mp (hChecks 4)
  have h2 : e 2 = godelOrderingLabelDomain := by
    simpa only [Semiterm.val_bvar, h0, h1, godelOrderingLabelDomain] using hLabel.1
  have h5 : e 5 = godelOrderingLabelOrder := by
    simpa only [Semiterm.val_bvar, h3, h0, h4, h1, godelOrderingLabelOrder] using hLabel.2
  have h6 : e 6 = godelOrderingLabelDomain ×ˢ e 18 := by
    simpa only [Semiterm.val_bvar,
      h2] using (eval_boundedProdGraph_iff #6 #2 #18 e ε).mp (hChecks 5)
  have h7 : e 7 = godelOrderingCodeDomain (e 18) := by
    simpa only [Semiterm.val_bvar, h6, godelOrderingCodeDomain] using
      (eval_boundedProdGraph_iff #7 #6 #18 e ε).mp (hChecks 6)
  have h8 : e 8 = orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain (e 17) (e 18) := by
    simpa only [Semiterm.val_bvar, h5, h2] using
      ((eval_boundedOrderProdGraph #8 #5 #2 #17 #18 #6 e ε).mp (hChecks 7)).2
  have h9 : e 9 = godelOrderingCodeOrder (e 17) (e 18) := by
    simpa only [Semiterm.val_bvar, h8, h6, godelOrderingCodeOrder] using
      ((eval_boundedOrderProdGraph #9 #8 #6 #17 #18 #7 e ε).mp (hChecks 8)).2
  have h10 : e 10 = godelOrderingEvaluation (e 18) :=
    ((eval_boundedGodelOrderingEvaluationGraph #10 #7 #11 e ε (e 18) h7).mp
    (hChecks 9)).1
  have hRange : e 11 = range (e 10) := (eval_boundedRangeGraph_iff #11 #10 e ε).mp (hChecks 10)
  have h11 : e 11 = range (godelOrderingEvaluation (e 18)) := by
    simpa only [h10] using hRange
  have h12 : e 12 = godelOrderingNew (e 18) := by
    simpa only [Semiterm.val_bvar, h11, godelOrderingNew] using
      (eval_boundedGodelDiffGraph #12 #11 #18 e ε).mp (hChecks 11)
  have h13 : e 13 = orderedImageOrder (godelOrderingCodeOrder (e 17) (e 18))
      (godelOrderingCodeDomain (e 18)) (godelOrderingEvaluation (e 18)) := by
    simpa only [Semiterm.val_bvar, h9, h7, h10] using
      (eval_boundedOrderedImageGraph #13 #9 #7 #10 #11 e ε hRange).mp (hChecks 12)
  have h14 : e 14 = e 13 ∩ (e 12 ×ˢ e 12) :=
    (eval_boundedRelationRestrictionGraph #14 #13 #12 e ε).mp (hChecks 13)
  have hFinal : e 16 = orderedUnionRel (e 17) (e 18) (e 14) (e 12) :=
    ((eval_boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15 e ε).mp (hChecks 14)).2
  simpa only [h14, h13, h12, godelOrderingStep] using hFinal

theorem godelOrderingStepWitnesses_matrix (e : Fin 3 → V) (ε : Empty → V)
    (hT : e 0 = godelOrderingStep (e 1) (e 2)) :
    Semiformula.Eval (M := V) (Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e) ε
      godelOrderingStepMatrix := by
  let a := Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e
  change Semiformula.Eval (M := V) a ε (Matrix.conj godelOrderingStepChecks)
  simp only [Matrix.conj_hom_prop]
  intro i
  fin_cases i
  · exact (eval_boundedNumeralGraph_iff 5 #0 a ε).mpr rfl
  · exact (eval_boundedNumeralGraph_iff 2 #1 a ε).mpr rfl
  · exact (eval_boundedGodelMembershipRestrictionGraph #3 #0 #0 a ε).mpr (ordering_memRelOn_eq 5)
  · exact (eval_boundedGodelMembershipRestrictionGraph #4 #1 #1 a ε).mpr (ordering_memRelOn_eq 2)
  · exact (eval_boundedOrderProdGraph #5 #3 #0 #4 #1 #2 a ε).mpr ⟨rfl, rfl⟩
  · exact (eval_boundedProdGraph_iff #6 #2 #18 a ε).mpr rfl
  · exact (eval_boundedProdGraph_iff #7 #6 #18 a ε).mpr rfl
  · exact (eval_boundedOrderProdGraph #8 #5 #2 #17 #18 #6 a ε).mpr ⟨rfl, rfl⟩
  · exact (eval_boundedOrderProdGraph #9 #8 #6 #17 #18 #7 a ε).mpr ⟨rfl, rfl⟩
  · exact (eval_boundedGodelOrderingEvaluationGraph #10 #7 #11 a ε (e 2) rfl).mpr
      ⟨rfl, godelOrderingEvaluation_mem_function (e 2)⟩
  · exact (eval_boundedRangeGraph_iff #11 #10 a ε).mpr rfl
  · exact (eval_boundedGodelDiffGraph #12 #11 #18 a ε).mpr rfl
  · exact (eval_boundedOrderedImageGraph #13 #9 #7 #10 #11 a ε rfl).mpr rfl
  · exact (eval_boundedRelationRestrictionGraph #14 #13 #12 a ε).mpr rfl
  · exact (eval_boundedOrderedUnionGraph #16 #17 #18 #14 #12 #15 a ε).mpr ⟨rfl, hT⟩

theorem eval_godelOrderingStepFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) := by
  rw [godelOrderingStepFormula, Semiformula.eval_exsItr]
  constructor
  · rintro ⟨w, hw⟩
    exact godelOrderingStepMatrix_sound (Matrix.appendr w e) ε hw
  · intro h
    exact ⟨godelOrderingStepWitnesses (e 1) (e 2), godelOrderingStepWitnesses_matrix e ε h⟩

private theorem ordering_appendr_mem {W : Type*} {P : W → Prop} {n m : ℕ}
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

private theorem ordering_evalInSet_exsItr {W : Type*} [SetStructure W]
    {n m : ℕ} (M : W) (e : Fin n → W) (φ : Semisentence ℒₛₑₜ (n + m)) :
    evalInSet M e Empty.elim (∃¹^[m] φ) ↔
      ∃ w : Fin m → W, (∀ i, w i ∈ M) ∧
        evalInSet M (Matrix.appendr w e) Empty.elim φ := by
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![], fun i ↦ Fin.elim0 i, by simpa using h⟩
    · rintro ⟨w, _hw, h⟩
      simpa [Matrix.empty_eq] using h
  | succ m ih =>
    rw [exsItr_succ, ih]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨x, hx, hφ⟩ := (evalInSet_exs_iff _ _ _ _).mp h
      exact ⟨x :> w, Fin.cases hx hw, by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w, hw, hφ⟩
      refine ⟨(fun i ↦ w i.succ), (fun i ↦ hw i.succ), ?_⟩
      apply (evalInSet_exs_iff _ _ _ _).mpr
      refine ⟨w 0, hw 0, ?_⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons, hSplit]
      exact hφ

/-- Literal bounded certificates are locally sound without any local
axioms or assumption that the concrete certificate exists in the carrier. -/
theorem evalInSet_godelOrderingStepFormula_sound {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim godelOrderingStepFormula) :
    e 0 = godelOrderingStep (e 1) (e 2) := by
  obtain ⟨w, hw, hMatrix⟩ := (ordering_evalInSet_exsItr (m := 16) M e godelOrderingStepMatrix).mp h
  have hAbs := godelOrderingStepMatrix_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb) (Matrix.appendr w e) Empty.elim
    (ordering_appendr_mem w e hw he) (fun i ↦ nomatch i)
  exact godelOrderingStepMatrix_sound _ Empty.elim (hAbs.mp hMatrix)

/-- Exact local graph semantics needs only the displayed finite family
of actual witnesses. It does not follow merely from global Delta-one
classification, and no whole omega closure or local ZF model is assumed. -/
theorem evalInSet_godelOrderingStepFormula {M : V} (hTrans : IsTransitive M)
    (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hWitnesses : ∀ i, godelOrderingStepWitnesses (e 1) (e 2) i ∈ M) :
    evalInSet M e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) := by
  refine ⟨evalInSet_godelOrderingStepFormula_sound hTrans e he, ?_⟩
  intro h
  apply (ordering_evalInSet_exsItr (m := 16) M e godelOrderingStepMatrix).mpr
  refine ⟨godelOrderingStepWitnesses (e 1) (e 2), hWitnesses, ?_⟩
  have hAbs := godelOrderingStepMatrix_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hTrans.transitive a ha b hb)
    (Matrix.appendr (godelOrderingStepWitnesses (e 1) (e 2)) e) Empty.elim
    (ordering_appendr_mem _ e hWitnesses he) (fun i ↦ nomatch i)
  exact hAbs.mpr (godelOrderingStepWitnesses_matrix e Empty.elim h)

theorem godelOrderingStepFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 godelOrderingStepFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 godelOrderingStepFormula := by
  apply godelOrderingStepFormula_sigmaOne.graph_isDelta
  · intro V _ _ _ e ε P Q hP hQ
    exact ((eval_godelOrderingStepFormula (P :> e) ε).mp hP).trans
      ((eval_godelOrderingStepFormula (Q :> e) ε).mp hQ).symm
  · intro V _ _ _ e ε
    exact ⟨godelOrderingStep (e 0) (e 1), (eval_godelOrderingStepFormula _ ε).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LocalBoundedWitnessBlock -/

namespace FFL.FirstOrder.SetTheory
section

/-- Membership of a displayed prefix and the remaining assignment
implies membership of the whole concatenated assignment. -/
theorem appendr_preserves_predicate {W : Type*} {P : W → Prop} {n m : ℕ}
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

variable {V : Type*} [SetStructure V]

/-- A finite block of bounded witnesses has its literal semantics in a
transitive carrier for an arbitrary body, not only a bounded one. -/
theorem evalInSet_boundedWitnessBlock {M : V} {n m : ℕ}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ (n + m))
    (e : Fin n → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedWitnessBlock m B φ) ↔
      ∃ w : Fin m → V, (∀ i, w i ∈ B.val e Empty.elim) ∧
        evalInSet M (Matrix.appendr w e) Empty.elim φ := by
  have hB := closedSetTerm_mem_of_assignment e he B
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![], fun i ↦ Fin.elim0 i, by simpa [boundedWitnessBlock] using h⟩
    · rintro ⟨w, _hw, h⟩
      simpa [boundedWitnessBlock, Matrix.empty_eq] using h
  | succ m ih =>
    rw [boundedWitnessBlock]
    refine (ih (membershipBex (boundedLiftTerm m B) φ)).trans ?_
    have hLift (w : Fin m → V) :
        (boundedLiftTerm m B).val (Matrix.appendr w e) Empty.elim = B.val e Empty.elim := by
      simpa only [boundedPrefixEnvironment_eq_appendr] using eval_boundedLiftTerm m w e Empty.elim B
    have hAt (w : Fin m → V) :
        evalInSet M (Matrix.appendr w e) Empty.elim (membershipBex (boundedLiftTerm m B) φ) ↔
          ∃ x ∈ B.val e Empty.elim, evalInSet M (x :> Matrix.appendr w e) Empty.elim φ := by
      have hBound : (boundedLiftTerm m B).val (Matrix.appendr w e) Empty.elim ∈ M := by
        rw [hLift]
        exact hB
      rw [evalInSet_membershipBex_of_bound_mem hM _ _ _ hBound, hLift]
    constructor
    · rintro ⟨w, hw, h⟩
      obtain ⟨x, hx, hφ⟩ := (hAt w).mp h
      exact ⟨x :> w, Fin.cases hx hw, by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w, hw, hφ⟩
      refine ⟨(fun i ↦ w i.succ), (fun i ↦ hw i.succ), (hAt _).mpr ⟨w 0, hw 0, ?_⟩⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons, hSplit]
      exact hφ

end
end FFL.FirstOrder.SetTheory

/-! ### LocalFiniteEndpointLookup -/

namespace FFL.FirstOrder.SetTheory
section

/-- Generic endpoint lookup for histories whose value at the last index
is a relation. Matrix slots F, k, K, T, p, q, U, Z, followed by the parameters. -/
def localEndpointGuard (n : ℕ) : Semisentence ℒₛₑₜ (n+8) :=
  boundedNaturalGraph #1 ⋏ (boundedInsertGraph #2 #1 #1 ⋏
    (boundedPairMemGraph #0 #1 #3 ⋏ boundedPairMemGraph #3 #4 #5))

theorem localEndpointGuard_membershipBounded (n : ℕ) : IsMembershipBounded (localEndpointGuard n) :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedInsertGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _) (boundedPairMemGraph_membershipBounded _
      _ _)))

def localEndpointHistoryArgs (n : ℕ) : Fin (n + 5) → Semiterm ℒₛₑₜ Empty (n+8) :=
  Fin.cases #0 (Fin.cases #1 (Fin.cases #2 (Fin.cases #6 (Fin.cases #7
    (fun i ↦ #(i.succ.succ.succ.succ.succ.succ.succ.succ))))))

/-- The input slots are p,q,U,Z and the fixed parameters. Only an index,
its successor, the finite history and its final relation are quantified. -/
def localEndpointLookup {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 5)) : Semisentence ℒₛₑₜ (n + 4) :=
  ∃¹ ∃¹ ∃¹ ∃¹ (localEndpointGuard n ⋏ φ.subst (localEndpointHistoryArgs n))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem evalInSet_localEndpointLookup_iff {n : ℕ} {M p q U Z : V}
    (hM : IsTransitive M) (hNat : (ω : V) ⊆ M) (φ : Semisentence ℒₛₑₜ (n + 5))
    (e : Fin n → V) (he : ∀ i, (p :> q :> U :> Z :> e) i ∈ M) :
    evalInSet M (p :> q :> U :> Z :> e) Empty.elim (localEndpointLookup φ) ↔
      ∃ k ∈ (ω : V), ∃ F ∈ M, ∃ T ∈ M, (⟨k, T⟩ₖ : V) ∈ F ∧ (⟨p, q⟩ₖ : V) ∈ T ∧
        evalInSet M (F :> k :> succ k :> U :> Z :> e) Empty.elim φ := by
  let args := p :> q :> U :> Z :> e
  have hMatrix (T K k F : V) (hT : T ∈ M) (hK : K ∈ M) (hk : k ∈ M) (hF : F ∈ M) :
      evalInSet M (F :> k :> K :> T :> args) Empty.elim
        (localEndpointGuard n ⋏ φ.subst (localEndpointHistoryArgs n)) ↔
        (k ∈ (ω : V) ∧ K = succ k ∧ (⟨k, T⟩ₖ : V) ∈ F ∧ (⟨p, q⟩ₖ : V) ∈ T) ∧
        evalInSet M (F :> k :> K :> U :> Z :> e) Empty.elim φ := by
    let w := F :> k :> K :> T :> args
    have hw : ∀ i, w i ∈ M := Fin.cases hF (Fin.cases hk (Fin.cases hK (Fin.cases hT he)))
    have hGuard := (localEndpointGuard_membershipBounded n).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun i ↦ nomatch i)
    have hSub := evalInSet_closed_subst M φ (localEndpointHistoryArgs n) w hw
    have hEnv : (fun i ↦ (localEndpointHistoryArgs n i).val w Empty.elim) =
        F :> k :> K :> U :> Z :> e := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (fun _ ↦ rfl))))) i
    rw [hEnv] at hSub
    change evalInSet M w Empty.elim _ ↔ _
    rw [evalInSet_and_iff, hGuard, hSub]
    simp only [localEndpointGuard, LogicalConnective.HomClass.map_and,
      LogicalConnective.Prop.and_eq,
      eval_boundedNaturalGraph_iff, eval_boundedInsertGraph_iff, eval_boundedPairMemGraph_iff,
        Semiterm.val_bvar]
    rfl
  simp only [localEndpointLookup, evalInSet_exs_iff]
  constructor
  · rintro ⟨T, hT, K, hK, k, hk, F, hF, h⟩
    obtain ⟨⟨hkω, rfl, hRow, hPair⟩, hCheck⟩ := (hMatrix T K k F hT hK hk hF).mp h
    exact ⟨k, hkω, F, hF, T, hT, hRow, hPair, hCheck⟩
  · rintro ⟨k, hk, F, hF, T, hT, hRow, hPair, hCheck⟩
    exact ⟨T, hT, succ k, hNat _ (ω_succ_closed hk), k, hNat _ hk, F, hF,
      (hMatrix T (succ k) k F hT (hNat _ (ω_succ_closed hk)) (hNat _ hk) hF).mpr
        ⟨⟨hk, rfl, hRow, hPair⟩, hCheck⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LocalFiniteHistoryRows -/

namespace FFL.FirstOrder.SetTheory
section

def finiteHistoryInitSub {n : ℕ} : Fin (n + 1) → Semiterm ℒₛₑₜ Empty (n+6) :=
  Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ.succ.succ))

def finiteHistoryStepSub {n : ℕ} : Fin (n + 4) → Semiterm ℒₛₑₜ Empty (n+9) :=
  Fin.cases #0 (Fin.cases #3 (Fin.cases #2 (Fin.cases #1
    (fun i ↦ #(i.succ.succ.succ.succ.succ.succ.succ.succ.succ)))))

/-- A finite computation checked entirely in the given structure.
Header: candidate graph F, endpoint k, domain succ k, value bound U, zero.
The initial test sees (value, params), the transition sees (next, i, succ i, old, params). -/
def localFiniteHistoryCheck {n : ℕ}
    (init : Semisentence ℒₛₑₜ (n + 1)) (step : Semisentence ℒₛₑₜ (n + 4)) :
    Semisentence ℒₛₑₜ (n + 5) :=
  boundedFunctionGraph #0 #2 #3 ⋏
    ((∃¹ (boundedPairMemGraph #1 #5 #0 ⋏ init.subst finiteHistoryInitSub)) ⋏
      membershipBall #1 (∃¹ ∃¹ ∃¹ (boundedInsertGraph #2 #3 #3 ⋏
        (boundedPairMemGraph #4 #3 #1 ⋏ (boundedPairMemGraph #4 #2 #0 ⋏ step.subst
          finiteHistoryStepSub)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem finiteHistoryPair_local {m : ℕ} {M : V} (hM : IsTransitive M)
    (v : Fin m → V) (hv : ∀ i, v i ∈ M) (r a b : Fin m) :
    evalInSet M v Empty.elim (boundedPairMemGraph (.bvar r) (.bvar a) (.bvar b)) ↔
      (⟨v a, v b⟩ₖ : V) ∈ v r :=
  ((boundedPairMemGraph_membershipBounded (.bvar r : Semiterm ℒₛₑₜ Empty m) (.bvar a) (.bvar
    b)).evalInSet_iff
    (fun c hc d hd ↦ hM.transitive c hc d hd) v Empty.elim hv (fun i ↦ nomatch i)).trans
    (eval_boundedPairMemGraph_iff v Empty.elim _ _ _)

/-- Structural local semantics, with no closure or theory required of M.
A successor witness is the actual successor of its index, not just a later row. -/
theorem evalInSet_localFiniteHistoryCheck_rows {n : ℕ} {M F k K U z : V}
    (hM : IsTransitive M) (init : Semisentence ℒₛₑₜ (n + 1)) (step : Semisentence ℒₛₑₜ (n + 4))
    (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hF : F ∈ M) (hk : k ∈ M) (hK : K ∈ M) (hU : U ∈ M) (hz : z ∈ M) :
    evalInSet M (F :> k :> K :> U :> z :> e) Empty.elim (localFiniteHistoryCheck init step) ↔
      F ∈ U ^ K ∧
      (∃ t ∈ M, (⟨z, t⟩ₖ : V) ∈ F ∧ evalInSet M (t :> e) Empty.elim init) ∧
      ∀ i ∈ k, ∃ j ∈ M, ∃ x ∈ M, ∃ y ∈ M, j = succ i ∧ (⟨i, x⟩ₖ : V) ∈ F ∧
        (⟨j, y⟩ₖ : V) ∈ F ∧ evalInSet M (y :> i :> j :> x :> e) Empty.elim step := by
  let v := F :> k :> K :> U :> z :> e
  have hv : ∀ a, v a ∈ M :=
    Fin.cases hF (Fin.cases hk (Fin.cases hK (Fin.cases hU (Fin.cases hz he))))
  have hfCheck : evalInSet M v Empty.elim (boundedFunctionGraph #0 #2 #3) ↔ F ∈ U ^ K :=
    ((boundedFunctionGraph_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty (n + 5)) #2 #3).evalInSet_iff
      (fun a ha b hb ↦ hM.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)).trans
      (eval_boundedFunctionGraph_iff v Empty.elim _ _ _)
  change evalInSet M v Empty.elim (localFiniteHistoryCheck init step) ↔ _
  simp only [localFiniteHistoryCheck, evalInSet_and_iff, hfCheck, evalInSet_exs_iff,
    evalInSet_membershipBall hM v hv]
  apply and_congr_right
  intro _
  apply and_congr
  · apply exists_congr (fun t ↦ and_congr_right (fun ht ↦ ?_))
    have hv' : ∀ a, (t :> v) a ∈ M := Fin.cases ht hv
    have hρ : (fun i ↦ (finiteHistoryInitSub (n := n) i).val (t :> v) Empty.elim) = t :> e := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [finiteHistoryPair_local hM _ hv' 1 5 0, evalInSet_closed_subst M _ _ _ hv', hρ]
    rfl
  · apply forall_congr' (fun i ↦ imp_congr_right (fun hi ↦ ?_))
    apply exists_congr (fun j ↦ and_congr_right (fun hj ↦ ?_))
    apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
    apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
    let w := y :> x :> j :> i :> v
    have hw : ∀ a, w a ∈ M :=
      Fin.cases hy (Fin.cases hx (Fin.cases hj (Fin.cases (hM.transitive _ hk _ hi) hv)))
    have hρ : (fun a ↦ (finiteHistoryStepSub (n := n) a).val w Empty.elim) =
      y :> i :> j :> x :> e := by
      funext a; exact Fin.cases rfl (fun b ↦ Fin.cases rfl (fun c ↦ Fin.cases rfl
        (fun d ↦ Fin.cases rfl (fun _ ↦ rfl) d) c) b) a
    have hs : evalInSet M w Empty.elim (boundedInsertGraph #2 #3 #3) ↔ j = succ i :=
      ((boundedInsertGraph_membershipBounded (#2 : Semiterm ℒₛₑₜ Empty (n+9)) #3 #3).evalInSet_iff
        (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun a ↦ nomatch a)).trans
        (eval_boundedInsertGraph_iff _ _ _ w Empty.elim)
    change (evalInSet M w Empty.elim _ ∧ evalInSet M w Empty.elim _ ∧ evalInSet M w Empty.elim _ ∧
      evalInSet M w Empty.elim (step.subst finiteHistoryStepSub)) ↔ _
    rw [hs, finiteHistoryPair_local hM w hw 4 3 1, finiteHistoryPair_local hM w hw 4 2 0,
      evalInSet_closed_subst M _ _ _ hw, hρ]
    rfl

end
end FFL.FirstOrder.SetTheory

/-! ### LocalRelationAdmission -/

namespace FFL.FirstOrder.SetTheory
section

/-- Define an actual set of pair rows over a named carrier. The binary
test receives exactly the original parameters, not the candidate row. -/
def localRelationRow {n : ℕ} (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 2)) : Semisentence ℒₛₑₜ (n + 1) :=
  membershipBex (Rew.bShift B) (membershipBex (Rew.bShift (Rew.bShift B))
    (boundedKPairGraph #2 #1 #0 ⋏
      φ.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem evalInSet_localRelationRow_iff {n : ℕ} {M z : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) (hz : z ∈ M) :
    evalInSet M (z :> e) Empty.elim (localRelationRow B φ) ↔
      ∃ x ∈ B.val e Empty.elim, ∃ y ∈ B.val e Empty.elim,
        z = ⟨x, y⟩ₖ ∧ evalInSet M (x :> y :> e) Empty.elim φ := by
  have hB := closedSetTerm_mem_of_assignment e he B
  rw [localRelationRow, evalInSet_membershipBex hM _ (Fin.cases hz he)]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun x ↦ and_congr_right (fun hx ↦ ?_))
  have hxM := hM.transitive _ hB x hx
  rw [evalInSet_membershipBex hM _ (Fin.cases hxM (Fin.cases hz he))]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun y ↦ and_congr_right (fun hy ↦ ?_))
  have hyM := hM.transitive _ hB y hy
  let w := y :> x :> z :> e
  have hw : ∀ i, w i ∈ M := Fin.cases hyM (Fin.cases hxM (Fin.cases hz he))
  have hPair := (boundedKPairGraph_membershipBounded
    (#2 : Semiterm ℒₛₑₜ Empty (n + 3)) #1 #0).evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) w Empty.elim hw (fun i ↦ nomatch i)
  let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3) :=
    Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ)))
  have hEnv : (fun i ↦ (σ i).val w Empty.elim) = x :> y :> e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  change evalInSet M w Empty.elim (boundedKPairGraph #2 #1 #0 ⋏ φ.subst σ) ↔ _
  rw [evalInSet_and_iff, hPair, eval_boundedKPairGraph_iff, evalInSet_closed_subst M φ σ w hw, hEnv]
  rfl


/-- Separation over M admits the whole ambient relation in Def(M).
It is enough that the rows (not the relation itself) already belong to M. -/
theorem mem_definablePowerSet_of_localRelation {n : ℕ} {M T : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hSub : T ⊆ B.val e Empty.elim ×ˢ B.val e Empty.elim) (hRows : T ⊆ M)
    (hExact : ∀ x ∈ B.val e Empty.elim, ∀ y ∈ B.val e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim φ ↔ ⟨x, y⟩ₖ ∈ T) : T ∈ definablePowerSet M := by
  apply mem_definablePowerSet_of_evalInSet (localRelationRow B φ) e he hRows
  intro z hz
  rw [evalInSet_localRelationRow_iff hM B φ e he hz]
  constructor
  · intro h
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub z h)
    exact ⟨x, hx, y, hy, rfl, (hExact x hx y hy).mpr h⟩
  · rintro ⟨x, hx, y, hy, rfl, h⟩
    exact (hExact x hx y hy).mp h

end
end FFL.FirstOrder.SetTheory

/-! ### LocalSetCollection -/

namespace FFL.FirstOrder.SetTheory
section

/-- Turn a local membership test on [x,A] into a graph on [D,A].
The universal quantifier checks every member of the ambient carrier;
correctness additionally requires that the intended set lie inside it. -/
def localSetCollectionFormula (φ : Semisentence ℒₛₑₜ 2) : Semisentence ℒₛₑₜ 2 :=
  ∀¹ (.rel Language.Set.Rel.mem ![#0, #1] 🡘 φ.subst ![#0, #2])

variable {V : Type*} [SetStructure V]

theorem evalInSet_localSetCollectionFormula_iff {M D A : V}
    (φ : Semisentence ℒₛₑₜ 2) (hD : D ∈ M) (hA : A ∈ M) :
    evalInSet M ![D, A] Empty.elim (localSetCollectionFormula φ) ↔
      ∀ x ∈ M, x ∈ D ↔ evalInSet M ![x, A] Empty.elim φ := by
  rw [localSetCollectionFormula, evalInSet_all_iff]
  refine forall_congr' (fun x ↦ imp_congr_right (fun hx ↦ ?_))
  have hEnv : ∀ i, (x :> ![D, A]) i ∈ M :=
    Fin.cases hx (Fin.cases hD (Fin.cases hA (fun i ↦ Fin.elim0 i)))
  let σ : Fin 2 → Semiterm ℒₛₑₜ Empty 3 := ![#0, #2]
  have hEq : (fun i ↦ (σ i).val (x :> ![D, A]) Empty.elim) = ![x, A] := by
    funext i
    fin_cases i <;> rfl
  rw [evalInSet_iff_iff _ hEnv, evalInSet_rel_iff]
  change (x ∈ D ↔ evalInSet M (x :> ![D, A]) Empty.elim (φ.subst σ)) ↔ _
  rw [evalInSet_closed_subst M φ σ _ hEnv, hEq]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exact set equality, not just agreement on sampled candidates. The
transitivity assumption places all members of the proposed output in
the carrier, and the explicit support bound does so for the true output. -/
theorem evalInSet_localSetCollectionFormula_eq {M D A E : V}
    (φ : Semisentence ℒₛₑₜ 2) (hM : IsTransitive M)
    (hD : D ∈ M) (hA : A ∈ M) (hE : E ⊆ M)
    (hφ : ∀ x ∈ M, evalInSet M ![x, A] Empty.elim φ ↔ x ∈ E) :
    evalInSet M ![D, A] Empty.elim (localSetCollectionFormula φ) ↔ D = E := by
  rw [evalInSet_localSetCollectionFormula_iff φ hD hA]
  constructor
  · intro h
    apply mem_ext
    intro x
    exact ⟨fun hx ↦ (hφ x (hM.transitive D hD x hx)).mp
      ((h x (hM.transitive D hD x hx)).mp hx),
      fun hx ↦ (h x (hE x hx)).mpr ((hφ x (hE x hx)).mpr hx)⟩
  · rintro rfl x hx
    exact (hφ x hx).symm

/-- Once the intended set is a member of the carrier, exact local
recognition gives a unique output without any axioms on the carrier. -/
theorem existsUnique_evalInSet_localSetCollectionFormula {M A E : V}
    (φ : Semisentence ℒₛₑₜ 2) (hM : IsTransitive M)
    (hA : A ∈ M) (hE : E ∈ M)
    (hφ : ∀ x ∈ M, evalInSet M ![x, A] Empty.elim φ ↔ x ∈ E) :
    ∃! D : V, D ∈ M ∧ evalInSet M ![D, A] Empty.elim (localSetCollectionFormula φ) := by
  have hSub := hM.transitive E hE
  refine ⟨E, ⟨hE, (evalInSet_localSetCollectionFormula_eq φ hM hE hA hSub hφ).mpr rfl⟩, ?_⟩
  rintro D ⟨hD, hCheck⟩
  exact (evalInSet_localSetCollectionFormula_eq φ hM hD hA hSub hφ).mp hCheck

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingRoundComparison -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every actual native round remains an initial segment of the unchanged
whole hull order, not merely an order-compatible subset. -/
theorem godelOrderingState_endExtension_hull {R S n : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V)) :
    IsOrderEndExtension (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n)
      (godelOrderingHullOrder R S) (godelClosure S) := by
  have hRound : (⟨godelClosureStage S n, kpair.π₂ (godelOrderingState R S n)⟩ₖ : V) ∈
      godelOrderingHullFamily R S :=
    kpair_mem_godelOrderingHullFamily.mpr ⟨n, hn, rfl, rfl⟩
  have h := wellOrderFamily_endExtension
    (fun _ _ hXT ↦ godelOrderingHullFamily_isWellOrderOn hR hXT)
    (fun _ _ hXT _ _ hYU ↦ godelOrderingHullFamily_directed hR hXT hYU) hRound
  simpa only [godelOrderingHullOrder, godelOrderingHullFamily_carrier] using h

/-- The new points are exactly the successive carrier difference. This
uses the original simultaneous closure rounds, not expression length. -/
theorem godelOrderingNew_eq_successive_carrier_difference {S n : V}
    (hn : n ∈ (ω : V)) :
    godelOrderingNew (godelClosureStage S n) =
      godelClosureStage S (succ n) \ godelClosureStage S n := by
  apply mem_ext
  intro x
  rw [godelClosureStage_succ S hn, ← godelOrderingStep_carrier, mem_sdiff_iff, mem_union_iff]
  constructor
  · intro hx
    exact ⟨Or.inr hx, (mem_sdiff_iff.mp hx).2⟩
  · rintro ⟨hx, hNot⟩
    exact hx.resolve_left hNot

theorem kpair_mem_godelOrderingHullOrder_iff_of_mem_round {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelClosureStage S n) (hy : y ∈ godelClosureStage S n) :
    (⟨x, y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      (⟨x, y⟩ₖ : V) ∈ kpair.π₂ (godelOrderingState R S n) :=
  (godelOrderingState_endExtension_hull hR hn).2.2.1 x hx y hy

/-- Same-new-round comparison is exactly the original least output-fiber
comparison. Neither a range-only surrogate nor an isomorphic replacement
order is used. Argument order and unary dummy codes remain unchanged. -/
theorem kpair_mem_godelOrderingHullOrder_new_round_iff {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelOrderingNew (godelClosureStage S n))
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x, y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      orderedImageLt
        (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
        (godelOrderingCodeDomain (godelClosureStage S n))
        (godelOrderingEvaluation (godelClosureStage S n)) x y := by
  let X := godelClosureStage S n
  let T := kpair.π₂ (godelOrderingState R S n)
  have hxNext : x ∈ godelClosureStage S (succ n) := by
    rw [godelClosureStage_succ S hn, ← godelOrderingStep_carrier]
    exact mem_union_iff.mpr (Or.inr hx)
  have hyNext : y ∈ godelClosureStage S (succ n) := by
    rw [godelClosureStage_succ S hn, ← godelOrderingStep_carrier]
    exact mem_union_iff.mpr (Or.inr hy)
  have hStep : kpair.π₂ (godelOrderingState R S (succ n)) = godelOrderingStep T X := by
    simp only [godelOrderingState_succ R S hn, godelOrderingStateStep, kpair.π₂_kpair,
      godelOrderingState_carrier R S hn, T, X]
  have hHull := kpair_mem_godelOrderingHullOrder_iff_of_mem_round hR
    (ω_succ_closed hn) hxNext hyNext
  rw [hStep] at hHull
  change (⟨x, y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
    orderedImageLt (godelOrderingCodeOrder T X) (godelOrderingCodeDomain X)
      (godelOrderingEvaluation X) x y
  refine hHull.trans ?_
  rw [godelOrderingStep, orderedUnionRel_right_iff (godelOrderingNew_disjoint X) hx hy]
  have hxRange := godelOrderingNew_subset_range X x hx
  have hyRange := godelOrderingNew_subset_range X y hy
  simp only [mem_inter_iff, kpair_mem_iff, kpair_mem_orderedImageOrder]
  exact ⟨fun h ↦ h.1.2.2, fun h ↦ ⟨⟨hxRange, hyRange, h⟩, hx, hy⟩⟩

/-- The preceding comparison can be read literally as two least original
operation codes, including ties between binary and unary output fibers. -/
theorem kpair_mem_godelOrderingHullOrder_new_round_iff_least_codes {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelOrderingNew (godelClosureStage S n))
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x, y⟩ₖ : V) ∈ godelOrderingHullOrder R S ↔
      ∃ c ∈ godelOrderingCodeDomain (godelClosureStage S n),
      ∃ d ∈ godelOrderingCodeDomain (godelClosureStage S n),
        IsLeastFiberCode
          (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
          (godelOrderingCodeDomain (godelClosureStage S n))
          (godelOrderingEvaluation (godelClosureStage S n)) c x ∧
        IsLeastFiberCode
          (godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n))
          (godelOrderingCodeDomain (godelClosureStage S n))
          (godelOrderingEvaluation (godelClosureStage S n)) d y ∧
        (⟨c, d⟩ₖ : V) ∈
          godelOrderingCodeOrder (kpair.π₂ (godelOrderingState R S n)) (godelClosureStage S n) := by
  rw [kpair_mem_godelOrderingHullOrder_new_round_iff hR hn hx hy]
  rfl

/-- All older points precede every point first admitted by the next
round. This is a comparison in the original hull order itself. -/
theorem godelOrderingHullOrder_old_before_new_round {R S n x y : V}
    (hR : IsWellOrderOn R S) (hn : n ∈ (ω : V))
    (hx : x ∈ godelClosureStage S n)
    (hy : y ∈ godelOrderingNew (godelClosureStage S n)) :
    (⟨x, y⟩ₖ : V) ∈ godelOrderingHullOrder R S := by
  let X := godelClosureStage S n
  let T := kpair.π₂ (godelOrderingState R S n)
  have hPair : (⟨x, y⟩ₖ : V) ∈ godelOrderingStep T X :=
    orderedUnionRel_left_before_right hx hy
  have hStep : kpair.π₂ (godelOrderingState R S (succ n)) = godelOrderingStep T X := by
    simp only [godelOrderingState_succ R S hn, godelOrderingStateStep, kpair.π₂_kpair,
      godelOrderingState_carrier R S hn, T, X]
  apply (godelOrderingState_endExtension_hull hR (ω_succ_closed hn)).2.1
  rw [hStep]
  exact hPair

/-- Restricting the unchanged seeded hull to actual typed Def members
preserves the same-round least-code characterization verbatim. This does
not assert compressed-expression/depth agreement or a local stage bound. -/
theorem kpair_mem_godelDefinablePowerSetOrder_new_round_iff {R A n x y : V}
    (hR : IsWellOrderOn R A) (hn : n ∈ (ω : V))
    (hxD : x ∈ transitiveDefinablePowerSet A) (hyD : y ∈ transitiveDefinablePowerSet A)
    (hx : x ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) n))
    (hy : y ∈ godelOrderingNew (godelClosureStage (A ∪ {A}) n)) :
    (⟨x, y⟩ₖ : V) ∈ godelDefinablePowerSetOrder R A ↔
      orderedImageLt
        (godelOrderingCodeOrder
          (kpair.π₂ (godelOrderingState (godelOrderingSeedOrder R A) (A ∪ {A}) n))
          (godelClosureStage (A ∪ {A}) n))
        (godelOrderingCodeDomain (godelClosureStage (A ∪ {A}) n))
        (godelOrderingEvaluation (godelClosureStage (A ∪ {A}) n)) x y := by
  simp only [godelDefinablePowerSetOrder, mem_inter_iff, kpair_mem_iff, hxD, hyD, and_self,
    and_true]
  exact kpair_mem_godelOrderingHullOrder_new_round_iff
    (godelOrderingSeedOrder_isWellOrderOn hR) hn hx hy

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingLocalClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace IsClosedUnderGodelOperations

/-- A bounded subset is available only after its actual containing set
and all parameters have been supplied in the operation-closed class. -/
theorem boundedSubset {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ)
    {X Y : V} (hX : U X) (e : Fin n → V) (he : ∀ i, U (e i))
    (hY : ∀ z, z ∈ Y ↔ z ∈ X ∧ V ⊧/(z :> e) φ) : U Y := by
  obtain ⟨Z, hZ, hMem⟩ := hU.exists_bounded_separation φ hφ hX e he
  have hEq : Z = Y := mem_ext (fun z ↦ (hMem z).trans (hY z).symm)
  exact hEq ▸ hZ

/-- Binary bounded comprehension, with an explicit rectangular support.
This does not infer set membership from zdef of the graph. -/
theorem boundedPairSubset {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {n : ℕ} (ψ : Semisentence ℒₛₑₜ (n + 2)) (hψ : IsMembershipBounded ψ)
    {A B Q : V} (hA : U A) (hB : U B) (e : Fin n → V) (he : ∀ i, U (e i))
    (hSub : Q ⊆ A ×ˢ B)
    (hPair : ∀ x ∈ A, ∀ y ∈ B,
      ⟨x, y⟩ₖ ∈ Q ↔ V ⊧/(x :> y :> e) ψ) : U Q := by
  let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  let φ : Semisentence ℒₛₑₜ (n + 1) := boundedPairComponents #0 (ψ.subst σ)
  have hφ : IsMembershipBounded φ :=
    boundedPairComponents_membershipBounded #0 (hψ.subst σ)
  have hEval (p : V) : V ⊧/(p :> e) φ ↔
      ∃ x y : V, p = ⟨x, y⟩ₖ ∧ V ⊧/(x :> y :> e) ψ := by
    rw [show φ = boundedPairComponents #0 (ψ.subst σ) from rfl,
      eval_boundedPairComponents]
    apply exists_congr
    intro x
    apply exists_congr
    intro y
    apply and_congr Iff.rfl
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val (x :> y :> p :> e) Empty.elim ∘ σ = (x :> y :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rw [hEnv]
  apply hU.boundedSubset φ hφ (hU.prod hA hB) e he
  intro p
  rw [hEval]
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (hSub p hp)
    exact ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, x, y, rfl, (hPair x hx y hy).mp hp⟩
  · rintro ⟨hp, x, y, rfl, hψ⟩
    have hxy := kpair_mem_iff.mp hp
    exact (hPair x hxy.1 y hxy.2).mpr hψ

/-- Arbitrary intersections are taken inside the union of the input;
the empty intersection is the repository's empty-set convention. -/
theorem localSInter {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (⋂ˢ p) := by
  apply hU.boundedSubset (boundedSInterMem #0 #1)
    (boundedSInterMem_membershipBounded _ _) (hU.sUnion hp) ![p]
    (by intro i; fin_cases i; exact hp)
  intro z
  rw [eval_boundedSInterMem_iff]
  constructor
  · intro hz
    obtain ⟨⟨y, hy⟩, hAll⟩ := mem_sInter_iff.mp hz
    exact ⟨mem_sUnion_iff.mpr ⟨y, hy, hAll y hy⟩, hz⟩
  · exact And.right

/-- The total raw first projection is available even on non-pairs. -/
theorem localPi1 {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (kpair.π₁ p) :=
  hU.sUnion (hU.localSInter hp)

/-- The total raw second projection is available even on non-pairs. -/
theorem localPi2 {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {p : V} (hp : U p) : U (kpair.π₂ p) := by
  have hSel : U {x ∈ ⋃ˢ p ; x ∈ ⋂ˢ p → ⋃ˢ p = ⋂ˢ p} := by
    apply hU.boundedSubset
      (.rel Language.Set.Rel.mem ![#0, #1] 🡒 .rel Language.Set.Rel.eq ![#2, #1])
      (.imp (.rel _ _) (.rel _ _)) (hU.sUnion hp) ![⋂ˢ p, ⋃ˢ p]
      (Fin.cases (hU.localSInter hp) (Fin.cases (hU.sUnion hp) (fun i ↦ Fin.elim0 i)))
    intro z
    simp only [mem_sep_iff, Semiformula.eval_rel₂, LogicalConnective.HomClass.map_imply,
      Semiterm.val_bvar]
    rfl
  exact hU.sUnion hSel

theorem localOrderProd {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R X S Y : V} (hR : U R) (hX : U X) (hS : U S) (hY : U Y) :
    U (orderProdRel R X S Y) := by
  apply hU.boundedPairSubset (boundedOrderProdComparison #0 #1)
    (boundedOrderProdComparison_membershipBounded _ _) (hU.prod hX hY) (hU.prod hX hY)
    ![R, S] (Fin.cases hR (Fin.cases hS (fun i ↦ Fin.elim0 i)))
    (orderProdRel_subset_prod _ _ _ _)
  intro a ha b hb
  rw [eval_boundedOrderProdComparison]
  obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp ha
  obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hb
  constructor
  · intro h
    exact ⟨x₁, y₁, rfl, x₂, y₂, rfl, (kpair_mem_orderProdRel_iff.mp h).2.2.2.2⟩
  · rintro ⟨u₁, v₁, h₁, u₂, v₂, h₂, hlt⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp h₁
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp h₂
    exact kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, hlt⟩

theorem localOrderedUnion {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R X S Y : V} (hR : U R) (hX : U X) (hS : U S) (hY : U Y) :
    U (orderedUnionRel R X S Y) := by
  apply hU.boundedPairSubset (boundedOrderedUnionComparison #0 #1 #2 #3)
    (boundedOrderedUnionComparison_membershipBounded _ _ _ _)
    (hU.binaryUnion hX hY) (hU.binaryUnion hX hY)
    ![R, X, S, Y]
    (Fin.cases hR (Fin.cases hX (Fin.cases hS (Fin.cases hY (fun i ↦ Fin.elim0 i)))))
    (orderedUnionRel_subset_prod _ _ _ _)
  intro a ha b hb
  simp [eval_boundedOrderedUnionComparison, kpair_mem_orderedUnionRel_iff]

theorem localOrderedImage {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {R D f : V} (hR : U R) (hD : U D) (hf : U f) :
    U (orderedImageOrder R D f) := by
  have hRange : U (range f) := by simpa only [domain_inverse] using hU.domain (hU.inverse hf)
  apply hU.boundedPairSubset (boundedLeastFiberLtGraph #0 #1 #4 #3 #2)
    (boundedLeastFiberLtGraph_membershipBounded _ _ _ _ _) hRange hRange
    ![R, D, f] (Fin.cases hR (Fin.cases hD (Fin.cases hf (fun i ↦ Fin.elim0 i))))
    (orderedImageOrder_subset_prod _ _ _)
  intro x hx y hy
  rw [eval_boundedLeastFiberLtGraph, kpair_mem_orderedImageOrder]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, hy, h⟩⟩

private theorem local_memRelOn_eq (X : V) :
    memRelOn X = FFL.FirstOrder.SetTheory.membershipRestriction X X := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
    exact kpair_mem_membershipRestriction_iff.mpr (kpair_mem_memRelOn_iff.mp hp)
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (membershipRestriction_subset_prod X X p hp)
    exact kpair_mem_memRelOn_iff.mpr (kpair_mem_membershipRestriction_iff.mp hp)


/-- The evaluation graph has an actual rectangular bound, provided by
the one simultaneous operation-image step rather than a truth definition. -/
theorem localOrderingEvaluation {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {S : V} (hD : U (godelOrderingCodeDomain S)) (hNext : U (godelClosureStep S)) :
    U (godelOrderingEvaluation S) := by
  apply hU.boundedPairSubset (boundedGodelOrderingOutput #1 #0)
    (boundedGodelOrderingOutput_membershipBounded _ _) hD hNext ![] (fun i ↦ Fin.elim0 i)
  · intro p hp
    obtain ⟨c, hc, rfl⟩ := mem_godelOrderingEvaluation.mp hp
    apply kpair_mem_iff.mpr
    refine ⟨hc, ?_⟩
    have hr : godelOrderingCodeValue c ∈ range (godelOrderingEvaluation S) :=
      mem_range_iff.mpr ⟨c, kpair_mem_godelOrderingEvaluation.mpr ⟨hc, rfl⟩⟩
    rw [mem_range_godelOrderingEvaluation] at hr
    exact mem_godelClosureStep.mpr (Or.inr hr)
  · intro c hc y _
    rw [eval_boundedGodelOrderingOutput #1 #0 (c :> y :> ![]) Empty.elim S hc,
      kpair_mem_godelOrderingEvaluation]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hc, h⟩⟩

/-- All sixteen concrete primitive-step witnesses belong to the carrier.
The additional hypothesis is the actual setwise operation-image bound;
it is not inferred from primitive pointwise closure or from Δ0 graphs. -/
theorem localOrderingStepWitnesses {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : godelClosureStep S ∈ M) :
    ∀ i : Fin 16, godelOrderingStepWitnesses R S i ∈ M := by
  have h5 : (5 : V) ∈ M := hM.naturals_subset hEmpty _ (ofNat_mem_ω 5)
  have h2 : (2 : V) ∈ M := hM.naturals_subset hEmpty _ (ofNat_mem_ω 2)
  have hL : godelOrderingLabelDomain (V := V) ∈ M := hM.prod h5 h2
  have hR5 : memRelOn (5 : V) ∈ M := by
    rw [local_memRelOn_eq (5 : V)]
    exact hM.membershipRestriction h5 h5
  have hR2 : memRelOn (2 : V) ∈ M := by
    rw [local_memRelOn_eq (2 : V)]
    exact hM.membershipRestriction h2 h2
  have hLR : godelOrderingLabelOrder (V := V) ∈ M := hM.localOrderProd hR5 h5 hR2 h2
  have hLS : godelOrderingLabelDomain ×ˢ S ∈ M := hM.prod hL hS
  have hD : godelOrderingCodeDomain S ∈ M := hM.prod hLS hS
  have hInner : orderProdRel godelOrderingLabelOrder godelOrderingLabelDomain R S ∈ M :=
    hM.localOrderProd hLR hL hR hS
  have hC : godelOrderingCodeOrder R S ∈ M := hM.localOrderProd hInner hLS hR hS
  have hE : godelOrderingEvaluation S ∈ M := hM.localOrderingEvaluation hD hNext
  have hRange : range (godelOrderingEvaluation S) ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hE)
  have hNew : godelOrderingNew S ∈ M := hM.diff hRange hS
  have hImage : orderedImageOrder (godelOrderingCodeOrder R S)
      (godelOrderingCodeDomain S) (godelOrderingEvaluation S) ∈ M :=
    hM.localOrderedImage hC hD hE
  have hRestrict := hM.inter hImage (hM.prod hNew hNew)
  have hUnion := hM.binaryUnion hS hNew
  intro i
  fin_cases i
  · exact h5
  · exact h2
  · exact hL
  · exact hR5
  · exact hR2
  · exact hLR
  · exact hLS
  · exact hD
  · exact hInner
  · exact hC
  · exact hE
  · exact hRange
  · exact hNew
  · exact hImage
  · exact hRestrict
  · exact hUnion

theorem localOrderingStep {M R S : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hR : R ∈ M) (hS : S ∈ M)
    (hNext : godelClosureStep S ∈ M) : godelOrderingStep R S ∈ M := by
  have hw := hM.localOrderingStepWitnesses hEmpty hR hS hNext
  exact hM.localOrderedUnion hR hS (hw 14) (hw 12)

/-- Closure of the actual total raw state step. Neither the input being
a genuine ordered state nor a local ZF assumption is required. -/
theorem localOrderingStateStep {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M)
    (hNext : ∀ S ∈ M, godelClosureStep S ∈ M)
    {p : V} (hp : p ∈ M) : godelOrderingStateStep p ∈ M := by
  have hS := hM.localPi1 hp
  have hR := hM.localPi2 hp
  exact hM.kpair (hNext _ hS) (hM.localOrderingStep hEmpty hR hS (hNext _ hS))

end IsClosedUnderGodelOperations

/-- Local truth of the fixed Σ1 primitive-step formula, with its concrete
sixteen witnesses obtained from actual closure assumptions. -/
theorem evalInSet_godelOrderingStepFormula_of_closure {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (e : Fin 3 → V) (he : ∀ i, e i ∈ M)
    (hNext : godelClosureStep (e 2) ∈ M) :
    evalInSet M e Empty.elim godelOrderingStepFormula ↔
      e 0 = godelOrderingStep (e 1) (e 2) :=
  evalInSet_godelOrderingStepFormula hTrans e he
    (hM.localOrderingStepWitnesses hEmpty (he 1) (he 2) hNext)

end
end FFL.FirstOrder.SetTheory

/-! ### LocalFiniteHistoryCheck -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exactness of a local finite certificate needs the transition law only
on correct previous values. No correctness hypothesis on spurious tables
or local instance of Replacement is required. -/
theorem evalInSet_localFiniteHistoryCheck_eq {n : ℕ} {M F k U : V}
    (hM : IsTransitive M) (init : Semisentence ℒₛₑₜ (n + 1)) (step : Semisentence ℒₛₑₜ (n + 4))
    (e : Fin n → V) (he : ∀ i, e i ∈ M) (hk : k ∈ (ω : V)) (hF : F ∈ M)
    (hkM : k ∈ M) (hK : succ k ∈ M) (hU : U ∈ M) (hZ : (0 : V) ∈ M)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hInit : ∀ t ∈ M, evalInSet M (t :> e) Empty.elim init ↔ t = G 0)
    (hStep : ∀ i ∈ k, G i ∈ M → ∀ y ∈ M,
      evalInSet M (y :> i :> succ i :> G i :> e) Empty.elim step ↔ y = G (succ i)) :
    evalInSet M (F :> k :> succ k :> U :> (0 : V) :> e) Empty.elim (localFiniteHistoryCheck init
      step) ↔
      F ∈ U ^ succ k ∧ F = classFunctionRestriction G hG (succ k) := by
  rw [evalInSet_localFiniteHistoryCheck_rows hM init step e he hF hkM hK hU hZ]
  apply and_congr_right
  intro hf
  have hFun := IsFunction.of_mem hf
  have hd := domain_eq_of_mem_function hf
  let := IsOrdinal.nat hk
  have h0 : (0 : V) ∈ succ k := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩
  have hSucc {i : V} (hi : i ∈ k) : succ i ∈ succ k := by
    let := IsOrdinal.of_mem hi
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi))
  have hValueM {i : V} (hi : i ∈ succ k) : F ‘ i ∈ M :=
    hM.transitive _ hU _ (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  constructor
  · rintro ⟨⟨t, ht, hzt, hInitT⟩, hRows⟩
    apply classFunctionRestriction_eq_of_finite_recursion G hG hk hFun hd
      ((value_eq_of_kpair_mem hf hzt).trans ((hInit t ht).mp hInitT))
    intro i hi hOld
    obtain ⟨j, _, x, hx, y, hy, rfl, hxRow, hyRow, hAccept⟩ := hRows i hi
    have hxG := (value_eq_of_kpair_mem hf hxRow).symm.trans hOld
    rw [hxG] at hAccept hx
    exact (value_eq_of_kpair_mem hf hyRow).trans ((hStep i hi hx y hy).mp hAccept)
  · intro hGraph
    have hRow {i : V} (hi : i ∈ succ k) : (⟨i, G i⟩ₖ : V) ∈ F := by
      rw [hGraph]
      exact kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩
    have hGM {i : V} (hi : i ∈ succ k) : G i ∈ M :=
      (value_eq_of_kpair_mem hf (hRow hi)) ▸ hValueM hi
    refine ⟨⟨G 0, hGM h0, hRow h0, (hInit _ (hGM h0)).mpr rfl⟩, ?_⟩
    intro i hi
    have hiK := mem_succ_iff.mpr (Or.inr hi)
    have hsK := hSucc hi
    exact ⟨succ i, hM.transitive _ hK _ hsK, G i, hGM hiK, G (succ i), hGM hsK, rfl, hRow hiK,
      hRow hsK,
      (hStep i hi (hGM hiK) _ (hGM hsK)).mpr rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LocalRelationTableGraph -/

namespace FFL.FirstOrder.SetTheory
section

/-- Name the table defined by a binary local formula. The new first
parameter is the candidate table; it is not visible to the binary test. -/
def localRelationTableGraph {n : ℕ} (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 2)) : Semisentence ℒₛₑₜ (n + 1) :=
  boundedBinaryRelationGraph #0 (Rew.bShift B)
    (φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem evalInSet_localRelationTableGraph_eq {n : ℕ} {M D Q : V}
    (hM : IsTransitive M) (B : Semiterm ℒₛₑₜ Empty n)
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M) (hD : D ∈ M)
    (hSub : Q ⊆ B.val e Empty.elim ×ˢ B.val e Empty.elim)
    (hPair : ∀ x ∈ B.val e Empty.elim, ∀ y ∈ B.val e Empty.elim,
      evalInSet M (x :> y :> e) Empty.elim φ ↔ ⟨x, y⟩ₖ ∈ Q) :
    evalInSet M (D :> e) Empty.elim (localRelationTableGraph B φ) ↔ D = Q := by
  let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 3) :=
    Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ)))
  apply evalInSet_boundedBinaryRelationGraph_eq hM #0 (Rew.bShift B) (φ.subst σ) (D :> e)
    (Fin.cases hD he) Q (by simpa only [Semiterm.val_bShift] using hSub)
  simp only [Semiterm.val_bShift]
  intro x hx y hy
  have hB := closedSetTerm_mem_of_assignment e he B
  let w := x :> y :> D :> e
  have hw : ∀ i, w i ∈ M := Fin.cases (hM.transitive _ hB _ hx)
    (Fin.cases (hM.transitive _ hB _ hy) (Fin.cases hD he))
  have hEnv : (fun i ↦ (σ i).val w Empty.elim) = x :> y :> e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  exact (evalInSet_closed_subst M φ σ w hw).trans (hEnv ▸ hPair x hx y hy)

end
end FFL.FirstOrder.SetTheory

/-! ### LocalRepresentedRelation -/

namespace FFL.FirstOrder.SetTheory
section

/-- Transport a binary test on presentations to the represented values.
A presentation only has to exist; no single-valued inverse, enumeration
or choice of representatives is used. Both subtests share their parameters. -/
def localRepresentedRelation {n : ℕ} (P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n + 2)) : Semisentence ℒₛₑₜ (n + 2) :=
  membershipBex (Rew.bShift (Rew.bShift P))
    (membershipBex (Rew.bShift (Rew.bShift (Rew.bShift P)))
      (matchVal.subst (Fin.cases #1 (Fin.cases #2 (fun i ↦ #(i.succ.succ.succ.succ)))) ⋏
        (matchVal.subst (Fin.cases #0 (Fin.cases #3 (fun i ↦ #(i.succ.succ.succ.succ)))) ⋏
          compare.subst (Fin.cases #1 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ)))))))

variable {V : Type*} [SetStructure V]

theorem evalInSet_localRepresentedRelation_iff {n : ℕ} {M x y : V}
    (hM : IsTransitive M) (P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, e i ∈ M) (hx : x ∈ M) (hy : y ∈ M) :
    evalInSet M (x :> y :> e) Empty.elim (localRepresentedRelation P matchVal compare) ↔
      ∃ p ∈ P.val e Empty.elim, ∃ q ∈ P.val e Empty.elim,
        evalInSet M (p :> x :> e) Empty.elim matchVal ∧
        evalInSet M (q :> y :> e) Empty.elim matchVal ∧
        evalInSet M (p :> q :> e) Empty.elim compare := by
  have hs : ∀ i, (x :> y :> e) i ∈ M := Fin.cases hx (Fin.cases hy he)
  have hP := closedSetTerm_mem_of_assignment e he P
  rw [localRepresentedRelation, evalInSet_membershipBex hM _ hs]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun p ↦ and_congr_right (fun hp ↦ ?_))
  have hpM := hM.transitive _ hP _ hp
  rw [evalInSet_membershipBex hM _ (Fin.cases hpM hs)]
  simp only [Semiterm.val_bShift]
  apply exists_congr (fun q ↦ and_congr_right (fun hq ↦ ?_))
  let w := q :> p :> x :> y :> e
  have hw : ∀ i, w i ∈ M := Fin.cases (hM.transitive _ hP _ hq) (Fin.cases hpM hs)
  have hSub (f : Semisentence ℒₛₑₜ (n + 2)) (a b : Fin (n + 4)) :
      evalInSet M w Empty.elim (f.subst (Fin.cases (.bvar a) (Fin.cases (.bvar b)
        (fun i ↦ #(i.succ.succ.succ.succ))))) ↔
      evalInSet M (w a :> w b :> e) Empty.elim f := by
    let σ : Fin (n + 2) → Semiterm ℒₛₑₜ Empty (n + 4) :=
      Fin.cases (.bvar a) (Fin.cases (.bvar b) (fun i ↦ #(i.succ.succ.succ.succ)))
    have h := evalInSet_closed_subst M f σ w hw
    have hEnv : (fun i ↦ (σ i).val w Empty.elim) = w a :> w b :> e := by
      funext i; exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
    rwa [hEnv] at h
  exact (evalInSet_and_iff _ _ _ _ _).trans (and_congr (hSub matchVal 1 2)
    ((evalInSet_and_iff _ _ _ _ _).trans (and_congr (hSub matchVal 0 3) (hSub compare 1 0))))

end
end FFL.FirstOrder.SetTheory

/-! ### GodelOrderingDepthComparison -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- First admission at the successor of round n means that a presentation
of depth at most succ n exists, but none of depth at most n exists. -/
theorem mem_godelOrderingNew_iff_depthPresentation {A n x : V} (hn : n ∈ (ω : V)) :
    x ∈ godelOrderingNew (godelClosureStage (A ∪ ({A} : V)) n) ↔
      IsInternalGodelDepthPresentation A (succ n) x ∧
        ¬ IsInternalGodelDepthPresentation A n x := by
  rw [godelOrderingNew_eq_successive_carrier_difference hn, mem_sdiff_iff,
    mem_godelClosureStage_iff_internalGodelDepthPresentation (ω_succ_closed hn),
    mem_godelClosureStage_iff_internalGodelDepthPresentation hn]

/-- For points of Def(A), the depth comparison agrees with the original
order whenever one is available by round n and the other is first
available in the next round. This is the different-depth branch, not a
replacement of the original same-depth least-code comparison. -/
theorem godelDefinablePowerSetOrder_depth_before_new {R A n x y : V}
    (hR : IsWellOrderOn R A) (hn : n ∈ (ω : V))
    (hxD : x ∈ transitiveDefinablePowerSet A) (hyD : y ∈ transitiveDefinablePowerSet A)
    (hx : IsInternalGodelDepthPresentation A n x)
    (hy : IsInternalGodelDepthPresentation A (succ n) y)
    (hyNot : ¬ IsInternalGodelDepthPresentation A n y) :
    (⟨x, y⟩ₖ : V) ∈ godelDefinablePowerSetOrder R A := by
  apply mem_inter_iff.mpr
  exact ⟨godelOrderingHullOrder_old_before_new_round
    (godelOrderingSeedOrder_isWellOrderOn hR) hn
    ((mem_godelClosureStage_iff_internalGodelDepthPresentation hn).mpr hx)
    ((mem_godelOrderingNew_iff_depthPresentation hn).mpr ⟨hy, hyNot⟩),
    kpair_mem_iff.mpr ⟨hxD, hyD⟩⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LocalRepresentedOrderAdmission -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If a presentation pool covers D, local equality-to-a-named-value and
comparison tests put the actual restriction of R in Def(M). Neither the
denotation function nor R is a parameter of the formula. -/
theorem mem_definablePowerSet_of_presentedRelation {n : ℕ} {M R : V}
    (hM : IsTransitive M) (D P : Semiterm ℒₛₑₜ Empty n)
    (matchVal compare : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (v : V → V)
    (hRows : D.val e Empty.elim ×ˢ D.val e Empty.elim ⊆ M)
    (hOnto : ∀ x ∈ D.val e Empty.elim, ∃ p ∈ P.val e Empty.elim, v p = x)
    (hMatch : ∀ p ∈ P.val e Empty.elim, ∀ x ∈ D.val e Empty.elim,
      evalInSet M (p :> x :> e) Empty.elim matchVal ↔ v p = x)
    (hCompare : ∀ p ∈ P.val e Empty.elim, ∀ q ∈ P.val e Empty.elim,
      evalInSet M (p :> q :> e) Empty.elim compare ↔ (⟨v p, v q⟩ₖ : V) ∈ R) :
    R ∩ (D.val e Empty.elim ×ˢ D.val e Empty.elim) ∈ definablePowerSet M := by
  have hSub : R ∩ (D.val e Empty.elim ×ˢ D.val e Empty.elim) ⊆
      D.val e Empty.elim ×ˢ D.val e Empty.elim := fun _ hz ↦ (mem_inter_iff.mp hz).2
  apply mem_definablePowerSet_of_localRelation hM D (localRepresentedRelation P matchVal compare)
    e he hSub (subset_trans hSub hRows)
  intro x hx y hy
  have hD := closedSetTerm_mem_of_assignment e he D
  rw [evalInSet_localRepresentedRelation_iff hM P matchVal compare e he
    (hM.transitive _ hD x hx) (hM.transitive _ hD y hy), mem_inter_iff, kpair_mem_iff]
  constructor
  · rintro ⟨p, hp, q, hq, hpx, hqy, hpq⟩
    have h := (hCompare p hp q hq).mp hpq
    rw [(hMatch p hp x hx).mp hpx, (hMatch q hq y hy).mp hqy] at h
    exact ⟨h, hx, hy⟩
  · rintro ⟨hxy, _, _⟩
    obtain ⟨p, hp, hpx⟩ := hOnto x hx
    obtain ⟨q, hq, hqy⟩ := hOnto y hy
    exact ⟨p, hp, q, hq, (hMatch p hp x hx).mpr hpx, (hMatch q hq y hy).mpr hqy,
      (hCompare p hp q hq).mpr (by simpa only [hpx, hqy] using hxy)⟩

end
end FFL.FirstOrder.SetTheory
