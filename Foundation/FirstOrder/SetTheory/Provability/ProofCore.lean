module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.Syntax

/-!
# Internal Proof Core and Bounded Syntax Graphs

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetTermsBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A fixed finite tag can be witnessed inside a member of the encoded
pair itself. This direct bounded graph needs no auxiliary carrier,
transitivity, hereditary finiteness, or well-formedness hypothesis. -/
def boundedTaggedKPairGraph (k : ℕ) (t i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex t (membershipBex #0
    (boundedNumeralGraph k #0 ⋏
      boundedKPairGraph (Rew.bShift (Rew.bShift t)) #0 (Rew.bShift (Rew.bShift i))))

theorem boundedTaggedKPairGraph_membershipBounded (k : ℕ)
    (t i : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedTaggedKPairGraph k t i) :=
  .bex t (.bex #0
    (.and (boundedNumeralGraph_membershipBounded _ _) (boundedKPairGraph_membershipBounded _ _ _)))

/-- The exact native term grammar. Context finiteness is checked by the
bounded natural predicate; variable payloads are bounded by n or X.
The name set X can be infinite, and native n need not be externally standard. -/
def boundedInternalSetTermGraph (X m t : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedNaturalGraph m ⋏
    (membershipBex m (boundedTaggedKPairGraph 0 (Rew.bShift t) #0) ⋎
      membershipBex X (boundedTaggedKPairGraph 1 (Rew.bShift t) #0))

theorem boundedInternalSetTermGraph_membershipBounded (X m t : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetTermGraph X m t) :=
  .and (boundedNaturalGraph_membershipBounded m)
    (.or (.bex m (boundedTaggedKPairGraph_membershipBounded _ _ _))
      (.bex X (boundedTaggedKPairGraph_membershipBounded _ _ _)))

/-- The fixed parameter-free predicate has argument order X,n,t, matching
the old grammar formula. It is a new literal bounded formula, not a
boundedness declaration for the old formula-as-function definition. -/
def boundedInternalSetTerm : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTermGraph #0 #1 #2

theorem boundedInternalSetTerm_membershipBounded : IsMembershipBounded boundedInternalSetTerm :=
  boundedInternalSetTermGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedTaggedKPairGraph_iff (k : ℕ) (t i : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedTaggedKPairGraph k t i) ↔
      t.val e ε = ⟨(k : V),i.val e ε⟩ₖ := by
  have hEval : Semiformula.Eval e ε (boundedTaggedKPairGraph k t i) ↔
      ∃ v ∈ t.val e ε, ∃ z ∈ v,
        z = (k : V) ∧ t.val e ε = ⟨z,i.val e ε⟩ₖ := by
    simp [boundedTaggedKPairGraph,eval_boundedNumeralGraph_iff,eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨v,_hv,z,_hz,rfl,ht⟩
    exact ht
  · intro ht
    refine ⟨{(k : V)},?_,(k : V),by simp,rfl,ht⟩
    simp [ht,kpair]

theorem eval_boundedInternalSetTermGraph_iff (X m t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetTermGraph X m t) ↔
      IsInternalSetTerm (X.val e ε) (m.val e ε) (t.val e ε) := by
  simp [boundedInternalSetTermGraph,eval_boundedNaturalGraph_iff,
    eval_boundedTaggedKPairGraph_iff,IsInternalSetTerm,internalSetBvar,internalSetFvar]

@[simp] theorem eval_boundedInternalSetTerm_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerm ↔ IsInternalSetTerm (e 0) (e 1) (e 2) :=
  eval_boundedInternalSetTermGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetTerm.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTerm via boundedInternalSetTerm :=
  ⟨eval_boundedInternalSetTerm_iff⟩

theorem eval_boundedInternalSetTerm_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerm ↔ V ⊧/e IsInternalSetTerm.dfn := by
  simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaConstructorsBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Check a right-payload predicate while reconstructing a pair. The
payload is witnessed inside a member of the output itself, so every
existential is intrinsically bounded even on arbitrary raw inputs. -/
def boundedKPairPayloadGraph (y a : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex y (membershipBex #0
    (boundedKPairGraph (Rew.bShift (Rew.bShift y)) (Rew.bShift (Rew.bShift a)) #0 ⋏
      φ.subst (#0 :> fun i ↦ #i.succ.succ)))

theorem boundedKPairPayloadGraph_membershipBounded
    (y a : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedKPairPayloadGraph y a φ) :=
  .bex y (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _) (hφ.subst _)))

/-- The same intrinsic payload bound for a fixed finite constructor tag.
The existing support-free tagged-pair checker supplies the tag witness. -/
def boundedTaggedPayloadGraph (k : ℕ) (y : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex y (membershipBex #0
    (boundedTaggedKPairGraph k (Rew.bShift (Rew.bShift y)) #0 ⋏
      φ.subst (#0 :> fun i ↦ #i.succ.succ)))

theorem boundedTaggedPayloadGraph_membershipBounded (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedTaggedPayloadGraph k y φ) :=
  .bex y (.bex #0 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _) (hφ.subst _)))

/-- Exact raw atom layout: polarity, arity two, relation, and the
two-term list terminated by the native empty set. -/
def boundedInternalSetAtomGraph (k : ℕ) (y r t u : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y
    (boundedTaggedPayloadGraph 2 #0
      (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift r))
        (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift t)))
          (boundedKPairPayloadGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift u))))
            (boundedNumeralGraph 0 #0)))))

theorem boundedInternalSetAtomGraph_membershipBounded (k : ℕ)
    (y r t u : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetAtomGraph k y r t u) :=
  boundedTaggedPayloadGraph_membershipBounded _ _
    (boundedTaggedPayloadGraph_membershipBounded _ _
      (boundedKPairPayloadGraph_membershipBounded _ _
        (boundedKPairPayloadGraph_membershipBounded _ _
          (boundedKPairPayloadGraph_membershipBounded _ _
            (boundedNumeralGraph_membershipBounded _ _)))))

def boundedInternalSetBinaryGraph (k : ℕ) (y a b : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y (boundedKPairGraph #0 (Rew.bShift a) (Rew.bShift b))

theorem boundedInternalSetBinaryGraph_membershipBounded (k : ℕ)
    (y a b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetBinaryGraph k y a b) :=
  boundedTaggedPayloadGraph_membershipBounded _ _ (boundedKPairGraph_membershipBounded _ _ _)

def boundedInternalSetConstantGraph (k : ℕ) (y : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedPayloadGraph k y (boundedNumeralGraph 0 #0)

theorem boundedInternalSetConstantGraph_membershipBounded (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetConstantGraph k y) :=
  boundedTaggedPayloadGraph_membershipBounded _ _ (boundedNumeralGraph_membershipBounded _ _)

def boundedInternalSetRelGraph (y r t u : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetAtomGraph 0 y r t u

theorem boundedInternalSetRelGraph_membershipBounded
    (y r t u : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetRelGraph y r t u) :=
  boundedInternalSetAtomGraph_membershipBounded 0 y r t u

def boundedInternalSetNRelGraph (y r t u : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetAtomGraph 1 y r t u

theorem boundedInternalSetNRelGraph_membershipBounded
    (y r t u : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetNRelGraph y r t u) :=
  boundedInternalSetAtomGraph_membershipBounded 1 y r t u

def boundedInternalSetAndGraph (y a b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetBinaryGraph 4 y a b

theorem boundedInternalSetAndGraph_membershipBounded
    (y a b : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAndGraph y a b) :=
  boundedInternalSetBinaryGraph_membershipBounded 4 y a b

def boundedInternalSetOrGraph (y a b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetBinaryGraph 5 y a b

theorem boundedInternalSetOrGraph_membershipBounded
    (y a b : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetOrGraph y a b) :=
  boundedInternalSetBinaryGraph_membershipBounded 5 y a b

def boundedInternalSetAllGraph (y p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedKPairGraph 6 y p

theorem boundedInternalSetAllGraph_membershipBounded
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAllGraph y p) :=
  boundedTaggedKPairGraph_membershipBounded 6 y p

def boundedInternalSetExsGraph (y p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedTaggedKPairGraph 7 y p

theorem boundedInternalSetExsGraph_membershipBounded
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetExsGraph y p) :=
  boundedTaggedKPairGraph_membershipBounded 7 y p

def boundedInternalSetVerumGraph (y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetConstantGraph 2 y

theorem boundedInternalSetVerumGraph_membershipBounded
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetVerumGraph y) :=
  boundedInternalSetConstantGraph_membershipBounded 2 y

def boundedInternalSetFalsumGraph (y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetConstantGraph 3 y

theorem boundedInternalSetFalsumGraph_membershipBounded
    (y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetFalsumGraph y) :=
  boundedInternalSetConstantGraph_membershipBounded 3 y

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetRel : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetRelGraph #0 #1 #2 #3

theorem boundedInternalSetRel_membershipBounded : IsMembershipBounded boundedInternalSetRel :=
  boundedInternalSetRelGraph_membershipBounded _ _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetNRel : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetNRelGraph #0 #1 #2 #3

theorem boundedInternalSetNRel_membershipBounded : IsMembershipBounded boundedInternalSetNRel :=
  boundedInternalSetNRelGraph_membershipBounded _ _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetAnd : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetAndGraph #0 #1 #2

theorem boundedInternalSetAnd_membershipBounded : IsMembershipBounded boundedInternalSetAnd :=
  boundedInternalSetAndGraph_membershipBounded _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetOr : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetOrGraph #0 #1 #2

theorem boundedInternalSetOr_membershipBounded : IsMembershipBounded boundedInternalSetOr :=
  boundedInternalSetOrGraph_membershipBounded _ _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetAll : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetAllGraph #0 #1

theorem boundedInternalSetAll_membershipBounded : IsMembershipBounded boundedInternalSetAll :=
  boundedInternalSetAllGraph_membershipBounded _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetExs : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetExsGraph #0 #1

theorem boundedInternalSetExs_membershipBounded : IsMembershipBounded boundedInternalSetExs :=
  boundedInternalSetExsGraph_membershipBounded _ _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetVerum : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetVerumGraph #0

theorem boundedInternalSetVerum_membershipBounded : IsMembershipBounded boundedInternalSetVerum :=
  boundedInternalSetVerumGraph_membershipBounded _

/-- Fixed output-first literal bounded constructor graph. -/
def boundedInternalSetFalsum : Semisentence ℒₛₑₜ 1 :=
  boundedInternalSetFalsumGraph #0

theorem boundedInternalSetFalsum_membershipBounded : IsMembershipBounded boundedInternalSetFalsum :=
  boundedInternalSetFalsumGraph_membershipBounded _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem val_payload_reindex (b v : V) (e : Fin n → V) (ε : ξ → V) :
    (Semiterm.val (b :> v :> e) ε ∘
      ((#0 :> fun j : Fin n ↦ #j.succ.succ) : Fin (n + 1) → Semiterm ℒₛₑₜ ξ (n + 2))) =
      (b :> e) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem eval_boundedKPairPayloadGraph_iff
    (y a : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedKPairPayloadGraph y a φ) ↔
      ∃ b, y.val e ε = ⟨a.val e ε,b⟩ₖ ∧
        Semiformula.Eval (b :> e) ε φ := by
  have hRaw : Semiformula.Eval e ε (boundedKPairPayloadGraph y a φ) ↔
      ∃ v ∈ y.val e ε, ∃ b ∈ v,
        y.val e ε = ⟨a.val e ε,b⟩ₖ ∧
          Semiformula.Eval (b :> e) ε φ := by
    simp [boundedKPairPayloadGraph, eval_boundedKPairGraph_iff, val_payload_reindex]
  rw [hRaw]
  constructor
  · rintro ⟨v,_hv,b,_hb,hy,hφ⟩
    exact ⟨b,hy,hφ⟩
  · rintro ⟨b,hy,hφ⟩
    exact ⟨doubleton (a.val e ε) b,by simp [hy,kpair,← pair_eq_doubleton],b,by simp,hy,hφ⟩

theorem eval_boundedTaggedPayloadGraph_iff (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedTaggedPayloadGraph k y φ) ↔
      ∃ b, y.val e ε = ⟨(k : V),b⟩ₖ ∧
        Semiformula.Eval (b :> e) ε φ := by
  have hRaw : Semiformula.Eval e ε (boundedTaggedPayloadGraph k y φ) ↔
      ∃ v ∈ y.val e ε, ∃ b ∈ v,
        y.val e ε = ⟨(k : V),b⟩ₖ ∧
          Semiformula.Eval (b :> e) ε φ := by
    simp [boundedTaggedPayloadGraph, eval_boundedTaggedKPairGraph_iff, val_payload_reindex]
  rw [hRaw]
  constructor
  · rintro ⟨v,_hv,b,_hb,hy,hφ⟩
    exact ⟨b,hy,hφ⟩
  · rintro ⟨b,hy,hφ⟩
    exact ⟨doubleton (k : V) b,by simp [hy,kpair,← pair_eq_doubleton],b,by simp,hy,hφ⟩

theorem eval_boundedInternalSetAtomGraph_iff (k : ℕ)
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetAtomGraph k y r t u) ↔
      y.val e ε = ⟨(k : V),⟨(2 : V),⟨r.val e ε,
        ⟨t.val e ε,⟨u.val e ε,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ := by
  simp [boundedInternalSetAtomGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedKPairPayloadGraph_iff,eval_boundedNumeralGraph_iff,zero_def]

theorem eval_boundedInternalSetBinaryGraph_iff (k : ℕ)
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetBinaryGraph k y a b) ↔
      y.val e ε = ⟨(k : V),⟨a.val e ε,b.val e ε⟩ₖ⟩ₖ := by
  simp [boundedInternalSetBinaryGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedKPairGraph_iff]

theorem eval_boundedInternalSetConstantGraph_iff (k : ℕ)
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetConstantGraph k y) ↔
      y.val e ε = ⟨(k : V),(∅ : V)⟩ₖ := by
  simp [boundedInternalSetConstantGraph,eval_boundedTaggedPayloadGraph_iff,
    eval_boundedNumeralGraph_iff,zero_def]

theorem eval_boundedInternalSetRelGraph_iff
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetRelGraph y r t u) ↔
      y.val e ε = internalSetRel (r.val e ε) (t.val e ε) (u.val e ε) :=
  eval_boundedInternalSetAtomGraph_iff 0 y r t u e ε

theorem eval_boundedInternalSetNRelGraph_iff
    (y r t u : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetNRelGraph y r t u) ↔
      y.val e ε = internalSetNRel (r.val e ε) (t.val e ε) (u.val e ε) :=
  eval_boundedInternalSetAtomGraph_iff 1 y r t u e ε

theorem eval_boundedInternalSetAndGraph_iff
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetAndGraph y a b) ↔
      y.val e ε = internalSetAnd (a.val e ε) (b.val e ε) :=
  eval_boundedInternalSetBinaryGraph_iff 4 y a b e ε

theorem eval_boundedInternalSetOrGraph_iff
    (y a b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetOrGraph y a b) ↔
      y.val e ε = internalSetOr (a.val e ε) (b.val e ε) :=
  eval_boundedInternalSetBinaryGraph_iff 5 y a b e ε

theorem eval_boundedInternalSetAllGraph_iff
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetAllGraph y p) ↔
      y.val e ε = internalSetAll (p.val e ε) :=
  eval_boundedTaggedKPairGraph_iff 6 y p e ε

theorem eval_boundedInternalSetExsGraph_iff
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetExsGraph y p) ↔
      y.val e ε = internalSetExs (p.val e ε) :=
  eval_boundedTaggedKPairGraph_iff 7 y p e ε

theorem eval_boundedInternalSetVerumGraph_iff
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetVerumGraph y) ↔
      y.val e ε = internalSetVerum :=
  eval_boundedInternalSetConstantGraph_iff 2 y e ε

theorem eval_boundedInternalSetFalsumGraph_iff
    (y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetFalsumGraph y) ↔
      y.val e ε = internalSetFalsum :=
  eval_boundedInternalSetConstantGraph_iff 3 y e ε

@[simp] theorem eval_boundedInternalSetRel_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetRel ↔ e 0 = internalSetRel (e 1) (e 2) (e 3) :=
  eval_boundedInternalSetRelGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedInternalSetRel.defined :
    ℒₛₑₜ-function₃[V] internalSetRel via boundedInternalSetRel :=
  ⟨eval_boundedInternalSetRel_iff⟩

theorem eval_boundedInternalSetRel_iff_original (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetRel ↔ V ⊧/e internalSetRel.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetNRel_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetNRel ↔ e 0 = internalSetNRel (e 1) (e 2) (e 3) :=
  eval_boundedInternalSetNRelGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedInternalSetNRel.defined :
    ℒₛₑₜ-function₃[V] internalSetNRel via boundedInternalSetNRel :=
  ⟨eval_boundedInternalSetNRel_iff⟩

theorem eval_boundedInternalSetNRel_iff_original (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetNRel ↔ V ⊧/e internalSetNRel.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetAnd_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetAnd ↔ e 0 = internalSetAnd (e 1) (e 2) :=
  eval_boundedInternalSetAndGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetAnd.defined :
    ℒₛₑₜ-function₂[V] internalSetAnd via boundedInternalSetAnd :=
  ⟨eval_boundedInternalSetAnd_iff⟩

theorem eval_boundedInternalSetAnd_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetAnd ↔ V ⊧/e internalSetAnd.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetOr_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetOr ↔ e 0 = internalSetOr (e 1) (e 2) :=
  eval_boundedInternalSetOrGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetOr.defined :
    ℒₛₑₜ-function₂[V] internalSetOr via boundedInternalSetOr :=
  ⟨eval_boundedInternalSetOr_iff⟩

theorem eval_boundedInternalSetOr_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetOr ↔ V ⊧/e internalSetOr.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetAll_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetAll ↔ e 0 = internalSetAll (e 1) :=
  eval_boundedInternalSetAllGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetAll.defined :
    ℒₛₑₜ-function₁[V] internalSetAll via boundedInternalSetAll :=
  ⟨eval_boundedInternalSetAll_iff⟩

theorem eval_boundedInternalSetAll_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetAll ↔ V ⊧/e internalSetAll.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetExs_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetExs ↔ e 0 = internalSetExs (e 1) :=
  eval_boundedInternalSetExsGraph_iff #0 #1 e Empty.elim

instance boundedInternalSetExs.defined :
    ℒₛₑₜ-function₁[V] internalSetExs via boundedInternalSetExs :=
  ⟨eval_boundedInternalSetExs_iff⟩

theorem eval_boundedInternalSetExs_iff_original (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetExs ↔ V ⊧/e internalSetExs.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetVerum_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetVerum ↔ e 0 = internalSetVerum :=
  eval_boundedInternalSetVerumGraph_iff #0 e Empty.elim

instance boundedInternalSetVerum.defined :
    ℒₛₑₜ-function₀[V] (internalSetVerum : V) via boundedInternalSetVerum :=
  ⟨eval_boundedInternalSetVerum_iff⟩

theorem eval_boundedInternalSetVerum_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetVerum ↔ V ⊧/e internalSetVerum.dfn := by
  simp

@[simp] theorem eval_boundedInternalSetFalsum_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFalsum ↔ e 0 = internalSetFalsum :=
  eval_boundedInternalSetFalsumGraph_iff #0 e Empty.elim

instance boundedInternalSetFalsum.defined :
    ℒₛₑₜ-function₀[V] (internalSetFalsum : V) via boundedInternalSetFalsum :=
  ⟨eval_boundedInternalSetFalsum_iff⟩

theorem eval_boundedInternalSetFalsum_iff_original (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetFalsum ↔ V ⊧/e internalSetFalsum.dfn := by
  simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetProofSequences -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set of labels occurring strictly before an internal proof index. -/
noncomputable def internalSetProofPrefix (d i : V) : V := range (d ↾ i)

instance internalSetProofPrefix.definable :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix := by
  unfold internalSetProofPrefix
  zdef

/-- A rule is a native pair of a premise set and a conclusion. At a proof
step its premise set is the range of the earlier proof prefix. This is a
generic coded-rule format, not a particular logical or ZF axiom checker. -/
def IsInternalSetRuleStep (T R d i : V) : Prop :=
  IsInternalSetSentence (d ‘ i) ∧
    (d ‘ i ∈ T ∨ ⟨internalSetProofPrefix d i, d ‘ i⟩ₖ ∈ R)

instance IsInternalSetRuleStep.definable :
    ℒₛₑₜ-relation₄[V] IsInternalSetRuleStep := by
  unfold IsInternalSetRuleStep
  zdef

/-- A genuinely native internally finite proof sequence. The finite
length is its native domain, not an external Lean natural number.
The empty proof is allowed and proves no conclusion. -/
def IsInternalSetRuleDerivation (T R d : V) : Prop :=
  IsFunction d ∧ domain d ∈ (ω : V) ∧
    ∀ i ∈ domain d, IsInternalSetRuleStep T R d i

instance IsInternalSetRuleDerivation.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetRuleDerivation := by
  unfold IsInternalSetRuleDerivation
  zdef

/-- A sentence occurs in a native finite derivation. -/
def InternalSetRuleProvable (T R p : V) : Prop :=
  ∃ d, IsInternalSetRuleDerivation T R d ∧ p ∈ range d

instance InternalSetRuleProvable.definable :
    ℒₛₑₜ-relation₃[V] InternalSetRuleProvable := by
  unfold InternalSetRuleProvable
  zdef

/-- Consistency for the specified native axiom and rule sets. This is not
claimed to be the consistency sentence for the external theory ZF. -/
def InternalSetRuleConsistent (T R : V) : Prop :=
  ¬ InternalSetRuleProvable T R internalSetFalsum

instance InternalSetRuleConsistent.definable :
    ℒₛₑₜ-relation[V] InternalSetRuleConsistent := by
  unfold InternalSetRuleConsistent
  zdef

/-- Explicit semantic preservation of all instances in a native rule set.
No logical soundness of an unspecified rule system is assumed implicitly. -/
def IsInternalSetRuleSoundOn (A R : V) : Prop :=
  ∀ H p, ⟨H, p⟩ₖ ∈ R →
    internalSetModelsTheory A H → internalSetSatisfies A p

instance IsInternalSetRuleSoundOn.definable :
    ℒₛₑₜ-relation[V] IsInternalSetRuleSoundOn := by
  unfold IsInternalSetRuleSoundOn
  zdef

theorem IsInternalSetRuleDerivation.isFunction {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) : IsFunction d := hd.1

theorem IsInternalSetRuleDerivation.domain_mem_omega {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) : domain d ∈ (ω : V) := hd.2.1

theorem IsInternalSetRuleDerivation.step {T R d i : V}
    (hd : IsInternalSetRuleDerivation T R d) (hi : i ∈ domain d) :
    IsInternalSetRuleStep T R d i := hd.2.2 i hi

theorem IsInternalSetRuleDerivation.sentences {T R d : V}
    (hd : IsInternalSetRuleDerivation T R d) :
    ∀ p ∈ range d, IsInternalSetSentence p := by
  have := hd.isFunction
  intro p hp
  obtain ⟨i, hip⟩ := mem_range_iff.mp hp
  have hi := mem_domain_of_kpair_mem hip
  have hv := value_eq_of_kpair_mem (IsFunction.mem_function d) hip
  exact hv ▸ (hd.step hi).1

theorem isInternalSetRuleDerivation_empty (T R : V) :
    IsInternalSetRuleDerivation T R (∅ : V) := by
  refine ⟨inferInstance, ?_, ?_⟩
  · simpa only [domain_empty, zero_def] using (zero_mem_ω (V := V))
  · intro i hi
    exact (not_mem_empty (by simpa only [domain_empty] using hi)).elim

/-- Enlarging the specified axiom or rule set preserves a coded proof. -/
theorem IsInternalSetRuleDerivation.mono {T R T' R' d : V}
    (hd : IsInternalSetRuleDerivation T R d) (hT : T ⊆ T') (hR : R ⊆ R') :
    IsInternalSetRuleDerivation T' R' d := by
  refine ⟨hd.1, hd.2.1, ?_⟩
  intro i hi
  obtain ⟨hs, h⟩ := hd.step hi
  exact ⟨hs, h.elim (fun ha ↦ Or.inl (hT _ ha)) (fun hr ↦ Or.inr (hR _ hr))⟩

/-- A concrete one-line native proof of any sentence axiom. -/
theorem internalSetRuleProvable_of_mem {T R p : V}
    (hp : p ∈ T) (hs : IsInternalSetSentence p) : InternalSetRuleProvable T R p := by
  let d : V := {⟨(0 : V), p⟩ₖ}
  have hdDom : domain d = (1 : V) := by
    ext i
    simp [d, mem_domain_iff, kpair_iff, one_def]
  have hdValue : d ‘ (0 : V) = p :=
    value_eq_of_kpair_mem (IsFunction.mem_function d) (by simp [d])
  refine ⟨d, ⟨inferInstance, ?_, ?_⟩, ?_⟩
  · simpa only [hdDom] using (one_mem_ω (V := V))
  · intro i hi
    have hiZero : i = (0 : V) := by simpa only [hdDom, one_def, mem_singleton_iff] using hi
    subst i
    unfold IsInternalSetRuleStep
    rw [hdValue]
    exact ⟨hs, Or.inl hp⟩
  · exact mem_range_iff.mpr ⟨0, by simp [d]⟩

theorem InternalSetRuleProvable.sentence {T R p : V}
    (h : InternalSetRuleProvable T R p) : IsInternalSetSentence p := by
  obtain ⟨d, hd, hp⟩ := h
  exact hd.sentences p hp

theorem InternalSetRuleProvable.mono {T R T' R' p : V}
    (h : InternalSetRuleProvable T R p) (hT : T ⊆ T') (hR : R ⊆ R') :
    InternalSetRuleProvable T' R' p := by
  obtain ⟨d, hd, hp⟩ := h
  exact ⟨d, hd.mono hT hR, hp⟩

/-- Uniform soundness at every proof index, including internally finite
nonstandard lengths. The induction predicate is first-order definable,
so this is native omega induction rather than external finite induction. -/
theorem IsInternalSetRuleDerivation.sound_at {A T R d : V}
    (hd : IsInternalSetRuleDerivation T R d)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    ∀ i ∈ domain d, internalSetSatisfies A (d ‘ i) := by
  have := hd.isFunction
  have hAll : ∀ n ∈ (ω : V), ∀ i ∈ domain d, i ∈ n →
      internalSetSatisfies A (d ‘ i) := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ i ∈ domain d, i ∈ n → internalSetSatisfies A (d ‘ i))
      (by zdef)
    · intro i _ hi
      exact (not_mem_empty (by simpa only [zero_def] using hi)).elim
    · intro n _ ih i hi hiSucc
      rcases mem_succ_iff.mp hiSucc with rfl | hiN
      · rcases (hd.step hi).2 with hAx | hRule
        · exact hT _ hAx
        · apply hR _ _ hRule
          intro p hp
          obtain ⟨j, hjp⟩ := mem_range_iff.mp hp
          obtain ⟨hjpD, hjN⟩ := kpair_mem_restrict_iff.mp hjp
          have hjD := mem_domain_of_kpair_mem hjpD
          have hSat := ih j hjD hjN
          have hValue := value_eq_of_kpair_mem (IsFunction.mem_function d) hjpD
          exact hValue ▸ hSat
      · exact ih i hi hiN
  intro i hi
  exact hAll (domain d) hd.domain_mem_omega i hi hi

theorem IsInternalSetRuleDerivation.sound {A T R d : V}
    (hd : IsInternalSetRuleDerivation T R d)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    internalSetModelsTheory A (range d) := by
  have := hd.isFunction
  intro p hp
  obtain ⟨i, hip⟩ := mem_range_iff.mp hp
  have hSat := hd.sound_at hT hR i (mem_domain_of_kpair_mem hip)
  exact (value_eq_of_kpair_mem (IsFunction.mem_function d) hip) ▸ hSat

theorem InternalSetRuleProvable.sound {A T R p : V}
    (h : InternalSetRuleProvable T R p)
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    internalSetSatisfies A p := by
  obtain ⟨d, hd, hp⟩ := h
  exact hd.sound hT hR p hp

theorem not_internalSetSatisfies_falsum (A : V) :
    ¬ internalSetSatisfies A internalSetFalsum :=
  internalSetEval_falsum A ∅ ∅ ∅

/-- A native model of the given axioms and explicit soundness of the
given rules rule out any internally finite proof of falsum. -/
theorem internalSetRuleConsistent_of_model {A T R : V}
    (hT : internalSetModelsTheory A T) (hR : IsInternalSetRuleSoundOn A R) :
    InternalSetRuleConsistent T R := by
  intro h
  exact not_internalSetSatisfies_falsum A (h.sound hT hR)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntaxRankBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native omega is a nonzero limit ordinal. No external standardness of
its elements is used. -/
theorem isLimitOrdinal_omega : IsLimitOrdinal (ω : V) := by
  refine ⟨IsOrdinal.ω, ?_, ?_⟩
  · intro h
    have he := empty_mem_ω (V := V)
    rw [h] at he
    exact not_mem_empty (by simpa only [zero_def] using he)
  · intro β hβ
    exact ω_succ_closed hβ


/-- Kuratowski pairing stays in every nonzero limit hierarchy stage. -/
theorem IsLimitOrdinal.kpair_mem_cumulativeHierarchy {κ x y : V}
    (hκ : IsLimitOrdinal κ) (hx : x ∈ cumulativeHierarchy κ)
    (hy : y ∈ cumulativeHierarchy κ) : ⟨x,y⟩ₖ ∈ cumulativeHierarchy κ := by
  have hSingleton : ({x} : V) ∈ cumulativeHierarchy κ :=
    hκ.doubleton_mem_cumulativeHierarchy hx hx
  simpa only [kpair, pair_eq_doubleton] using
    hκ.doubleton_mem_cumulativeHierarchy hSingleton
      (hκ.doubleton_mem_cumulativeHierarchy hx hy)

theorem omega_subset_cumulativeHierarchy_omega :
    (ω : V) ⊆ cumulativeHierarchy (ω : V) :=
  ordinal_subset_cumulativeHierarchy IsOrdinal.ω

theorem mem_cumulativeHierarchy_omega_of_mem_omega {i : V} (hi : i ∈ (ω : V)) :
    i ∈ cumulativeHierarchy (ω : V) := omega_subset_cumulativeHierarchy_omega i hi

private theorem syntaxTag_mem_cumulativeHierarchy_omega (k : ℕ) :
    (k : V) ∈ cumulativeHierarchy (ω : V) :=
  mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω k)

private theorem syntaxEmpty_mem_cumulativeHierarchy_omega :
    (∅ : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- The following constructor bounds require only hereditarily finite
payloads, not native grammar or externally standard variable indices. -/
theorem internalSetBvar_mem_cumulativeHierarchy_omega {i : V}
    (hi : i ∈ cumulativeHierarchy (ω : V)) :
    internalSetBvar i ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 0) hi

theorem internalSetFvar_mem_cumulativeHierarchy_omega {i : V}
    (hi : i ∈ cumulativeHierarchy (ω : V)) :
    internalSetFvar i ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 1) hi

theorem internalSetRel_mem_cumulativeHierarchy_omega {r t u : V}
    (hr : r ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) :
    internalSetRel r t u ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 0)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (syntaxTag_mem_cumulativeHierarchy_omega 2)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hr
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hu
            syntaxEmpty_mem_cumulativeHierarchy_omega))))

theorem internalSetNRel_mem_cumulativeHierarchy_omega {r t u : V}
    (hr : r ∈ cumulativeHierarchy (ω : V))
    (ht : t ∈ cumulativeHierarchy (ω : V))
    (hu : u ∈ cumulativeHierarchy (ω : V)) :
    internalSetNRel r t u ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 1)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (syntaxTag_mem_cumulativeHierarchy_omega 2)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hr
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy ht
          (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hu
            syntaxEmpty_mem_cumulativeHierarchy_omega))))

theorem internalSetVerum_mem_cumulativeHierarchy_omega :
    (internalSetVerum : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 2) syntaxEmpty_mem_cumulativeHierarchy_omega

theorem internalSetFalsum_mem_cumulativeHierarchy_omega :
    (internalSetFalsum : V) ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 3) syntaxEmpty_mem_cumulativeHierarchy_omega

theorem internalSetAnd_mem_cumulativeHierarchy_omega {p q : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hq : q ∈ cumulativeHierarchy (ω : V)) :
    internalSetAnd p q ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 4)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp hq)

theorem internalSetOr_mem_cumulativeHierarchy_omega {p q : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hq : q ∈ cumulativeHierarchy (ω : V)) :
    internalSetOr p q ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 5)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp hq)

theorem internalSetAll_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetAll p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 6) hp

theorem internalSetExs_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetExs p ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (syntaxTag_mem_cumulativeHierarchy_omega 7) hp

/-- Every native term with hereditarily finite free names has finite
native rank. Its bound context and indices may be internally nonstandard. -/
theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega_of_free_codes {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    t ∈ cumulativeHierarchy (ω : V) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact internalSetBvar_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega (IsOrdinal.ω.transitive n ht.1 i hi))
  · exact internalSetFvar_mem_cumulativeHierarchy_omega (hX x hx)

theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega_of_free_subset {X n t : V}
    (ht : IsInternalSetTerm X n t) (hX : X ⊆ (ω : V)) :
    t ∈ cumulativeHierarchy (ω : V) :=
  ht.mem_cumulativeHierarchy_omega_of_free_codes
    (subset_trans hX omega_subset_cumulativeHierarchy_omega)

theorem IsInternalSetTerm.mem_cumulativeHierarchy_omega {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) : t ∈ cumulativeHierarchy (ω : V) :=
  ht.mem_cumulativeHierarchy_omega_of_free_codes omega_subset_cumulativeHierarchy_omega

/-- Genuine native grammar induction puts every formula with
hereditarily finite free-name codes in Vω. No external syntax decoding or
external well-foundedness of the model is assumed. -/
theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_codes {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ cumulativeHierarchy (ω : V)) :
    p ∈ cumulativeHierarchy (ω : V) := by
  refine IsInternalSetFormula.induction
    (fun _ p ↦ p ∈ cumulativeHierarchy (ω : V)) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u _hn hr ht hu
    have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr
    exact internalSetRel_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega hrω)
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hX)
      (hu.mem_cumulativeHierarchy_omega_of_free_codes hX)
  · intro n r t u _hn hr ht hu
    have hrω : r ∈ (ω : V) := IsOrdinal.ω.transitive (2 : V) (ofNat_mem_ω 2) r hr
    exact internalSetNRel_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega hrω)
      (ht.mem_cumulativeHierarchy_omega_of_free_codes hX)
      (hu.mem_cumulativeHierarchy_omega_of_free_codes hX)
  · intro _n _hn
    exact internalSetVerum_mem_cumulativeHierarchy_omega
  · intro _n _hn
    exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · intro _n _p _q _hp _hq ihp ihq
    exact internalSetAnd_mem_cumulativeHierarchy_omega ihp ihq
  · intro _n _p _q _hp _hq ihp ihq
    exact internalSetOr_mem_cumulativeHierarchy_omega ihp ihq
  · intro _n _p _hn _hp ih
    exact internalSetAll_mem_cumulativeHierarchy_omega ih
  · intro _n _p _hn _hp ih
    exact internalSetExs_mem_cumulativeHierarchy_omega ih

theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_subset {X n p : V}
    (hp : IsInternalSetFormula X n p) (hX : X ⊆ (ω : V)) :
    p ∈ cumulativeHierarchy (ω : V) :=
  hp.mem_cumulativeHierarchy_omega_of_free_codes
    (subset_trans hX omega_subset_cumulativeHierarchy_omega)

theorem IsInternalSetFormula.mem_cumulativeHierarchy_omega {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) : p ∈ cumulativeHierarchy (ω : V) :=
  hp.mem_cumulativeHierarchy_omega_of_free_codes omega_subset_cumulativeHierarchy_omega

theorem IsInternalSetSentence.mem_cumulativeHierarchy_omega {p : V}
    (hp : IsInternalSetSentence p) : p ∈ cumulativeHierarchy (ω : V) :=
  IsInternalSetFormula.mem_cumulativeHierarchy_omega_of_free_codes hp (empty_subset _)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTheoryExtensions -/

namespace FFL.FirstOrder.SetTheory
section
/-- Exact graph for adjoining one formula-named sentence to a native set.
The original native theory is an explicit input, including malformed sets. -/
def internalSetTheoryExtension.dfn (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 2 := f“U T.
  ∃ s, !(setSentenceCodeName σ) s ∧ U = !insert.dfn s T”

/-- A fixed name for the extension of a theory already named by θ. -/
def internalSetTheoryExtension.namedDfn (θ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) : Semisentence ℒₛₑₜ 1 := f“U.
  ∃ T, !θ T ∧ !(internalSetTheoryExtension.dfn σ) U T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) : V :=
  insert (SetSyntaxQuotation.quoteSetSentence σ) T

instance internalSetTheoryExtension.defined (σ : Sentence ℒₛₑₜ) :
    ℒₛₑₜ-function₁[V] (internalSetTheoryExtension σ) via internalSetTheoryExtension.dfn σ :=
  ⟨fun v ↦ by simp [internalSetTheoryExtension.dfn, internalSetTheoryExtension]⟩

instance internalSetTheoryExtension.definable (σ : Sentence ℒₛₑₜ) :
    ℒₛₑₜ-function₁[V] (internalSetTheoryExtension σ) :=
  (internalSetTheoryExtension.defined σ).to_definable

instance internalSetTheoryExtension.named_defined (θ : Semisentence ℒₛₑₜ 1)
    (σ : Sentence ℒₛₑₜ) (T : V) [hT : ℒₛₑₜ-function₀[V] T via θ] :
    ℒₛₑₜ-function₀[V] (internalSetTheoryExtension σ T)
      via internalSetTheoryExtension.namedDfn θ σ := by
  refine ⟨fun v ↦ ?_⟩
  have hName (s : V) : V ⊧/![s] θ ↔ s = T := hT.iff ![s]
  simp [internalSetTheoryExtension.namedDfn, hName]

@[simp] theorem mem_internalSetTheoryExtension {σ : Sentence ℒₛₑₜ} {T p : V} :
    p ∈ internalSetTheoryExtension σ T ↔ p = SetSyntaxQuotation.quoteSetSentence σ ∨ p ∈ T := by
  simp [internalSetTheoryExtension]

theorem subset_internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) :
    T ⊆ internalSetTheoryExtension σ T :=
  fun _ hp ↦ mem_internalSetTheoryExtension.mpr (Or.inr hp)

theorem quote_mem_internalSetTheoryExtension (σ : Sentence ℒₛₑₜ) (T : V) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ internalSetTheoryExtension σ T :=
  mem_internalSetTheoryExtension.mpr (Or.inl rfl)

theorem internalSetTheoryExtension_mono (σ : Sentence ℒₛₑₜ) {T U : V} (hTU : T ⊆ U) :
    internalSetTheoryExtension σ T ⊆ internalSetTheoryExtension σ U := by
  intro p hp
  rcases mem_internalSetTheoryExtension.mp hp with h | h
  · exact mem_internalSetTheoryExtension.mpr (Or.inl h)
  · exact mem_internalSetTheoryExtension.mpr (Or.inr (hTU p h))


theorem internalSetTheoryExtension_sentences (σ : Sentence ℒₛₑₜ) {T : V}
    (hT : ∀ p ∈ T, IsInternalSetSentence p) :
    ∀ p ∈ internalSetTheoryExtension σ T, IsInternalSetSentence p := by
  intro p hp
  rcases mem_internalSetTheoryExtension.mp hp with rfl | hp
  · exact isInternalSetFormula_quoteSetSemisentence ∅ σ
  · exact hT p hp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLeastFreeBoundSyntax -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Binary union by two bounded inclusions, without auxiliary supports. -/
def boundedBinaryUnionGraph (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift x] ⋎
    Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift y]) ⋏
    (membershipBall x (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift z]) ⋏
      membershipBall y (Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift z]))

theorem boundedBinaryUnionGraph_membershipBounded (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedBinaryUnionGraph z x y) :=
  .and (.ball z (.or (.rel _ _) (.rel _ _))) (.and (.ball x (.rel _ _)) (.ball y (.rel _ _)))

/-- Intrinsic recognition of an actual labeled row ⟨⟨n,p⟩,k⟩ in C.
The intermediate left component is bounded by the row itself, so this
test does not require its own auxiliary support. -/
def boundedInternalSetLeastFreeBoundRowGraph {l : ℕ} (C n p k : Semiterm ℒₛₑₜ ξ l) :
    Semiformula ℒₛₑₜ ξ l :=
  membershipBex C (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #2 #0 (Rew.bShift (Rew.bShift (Rew.bShift k))) ⋏
      boundedKPairGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift n)))
        (Rew.bShift (Rew.bShift (Rew.bShift p))))))

theorem boundedInternalSetLeastFreeBoundRowGraph_membershipBounded {l : ℕ}
    (C n p k : Semiterm ℒₛₑₜ ξ l) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundRowGraph C n p k) :=
  .bex C (.bex #0 (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedKPairGraph_membershipBounded _ _ _))))

/-- Direct least-free-bound term checking, in the order context,term,
least bound. The free-variable index is bounded by its alleged successor,
not by an infinite free-name context or a negated parser. -/
def boundedInternalSetTermLeastFreeBound : Semisentence ℒₛₑₜ 3 :=
  boundedNaturalGraph #0 ⋏ (boundedNaturalGraph #2 ⋏
    (membershipBex #0 (boundedTaggedKPairGraph 0 #2 #0 ⋏ boundedNumeralGraph 0 #3) ⋎
      membershipBex #2 (boundedTaggedKPairGraph 1 #2 #0 ⋏ boundedInsertGraph #3 #0 #0)))

theorem boundedInternalSetTermLeastFreeBound_membershipBounded :
    IsMembershipBounded boundedInternalSetTermLeastFreeBound :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.or (.bex #0 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
      (boundedNumeralGraph_membershipBounded _ _)))
      (.bex #2 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
        (boundedInsertGraph_membershipBounded _ _ _)))))

/-- Local atomic rows C,n,p,k,U. Actual relation, terms and term labels
are all bounded in U. Only the two fixed set-language relation codes are
accepted; term labels are checked positively by their constructors. -/
def boundedInternalSetLeastFreeBoundAtomClause (polarity : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7 (membershipBex #8
    ((boundedNumeralGraph 0 #4 ⋎ boundedNumeralGraph 1 #4) ⋏
      (boundedInternalSetAtomGraph polarity #7 #4 #3 #2 ⋏
        (boundedInternalSetTermLeastFreeBound.subst ![#6, #3, #1] ⋏
          (boundedInternalSetTermLeastFreeBound.subst ![#6, #2, #0] ⋏
            boundedBinaryUnionGraph #8 #1 #0))))))))

theorem boundedInternalSetLeastFreeBoundAtomClause_membershipBounded (polarity : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundAtomClause polarity) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.and (.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _))
      (.and (boundedInternalSetAtomGraph_membershipBounded _ _ _ _ _)
        (.and (boundedInternalSetTermLeastFreeBound_membershipBounded.subst _)
          (.and (boundedInternalSetTermLeastFreeBound_membershipBounded.subst _)
            (boundedBinaryUnionGraph_membershipBounded _ _ _)))))))))

def boundedInternalSetLeastFreeBoundBinaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedInternalSetBinaryGraph tag #6 #3 #2 ⋏
      (boundedInternalSetLeastFreeBoundRowGraph #4 #5 #3 #1 ⋏
        (boundedInternalSetLeastFreeBoundRowGraph #4 #5 #2 #0 ⋏
          boundedBinaryUnionGraph #7 #1 #0))))))

theorem boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundBinaryClause tag) :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedInternalSetBinaryGraph_membershipBounded _ _ _ _)
      (.and (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)
          (boundedBinaryUnionGraph_membershipBounded _ _ _)))))))

def boundedInternalSetLeastFreeBoundUnaryClause (tag : ℕ) : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5
    (boundedTaggedKPairGraph tag #4 #1 ⋏
      (boundedInsertGraph #0 #3 #3 ⋏ boundedInternalSetLeastFreeBoundRowGraph #2 #0 #1 #5)))

theorem boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded (tag : ℕ) :
    IsMembershipBounded (boundedInternalSetLeastFreeBoundUnaryClause tag) :=
  .bex #4 (.bex #5 (.and (boundedTaggedKPairGraph_membershipBounded _ _ _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _))))

/-- Exact local grammar and least-label equations. Arguments C,n,p,k,U. -/
def boundedInternalSetLeastFreeBoundClause : Semisentence ℒₛₑₜ 5 :=
  boundedNaturalGraph #1 ⋏ (boundedNaturalGraph #3 ⋏
    (boundedInternalSetLeastFreeBoundAtomClause 0 ⋎ boundedInternalSetLeastFreeBoundAtomClause 1 ⋎
      (boundedInternalSetVerumGraph #2 ⋏ boundedNumeralGraph 0 #3) ⋎
      (boundedInternalSetFalsumGraph #2 ⋏ boundedNumeralGraph 0 #3) ⋎
      boundedInternalSetLeastFreeBoundBinaryClause 4 ⋎
      boundedInternalSetLeastFreeBoundBinaryClause 5 ⋎
      boundedInternalSetLeastFreeBoundUnaryClause 6 ⋎
      boundedInternalSetLeastFreeBoundUnaryClause 7))

theorem boundedInternalSetLeastFreeBoundClause_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundClause :=
  .and (boundedNaturalGraph_membershipBounded _) (.and (boundedNaturalGraph_membershipBounded _)
    (.or (boundedInternalSetLeastFreeBoundAtomClause_membershipBounded 0)
      (.or (boundedInternalSetLeastFreeBoundAtomClause_membershipBounded 1)
        (.or (.and (boundedInternalSetVerumGraph_membershipBounded _)
          (boundedNumeralGraph_membershipBounded _ _))
          (.or (.and (boundedInternalSetFalsumGraph_membershipBounded _)
            (boundedNumeralGraph_membershipBounded _ _))
            (.or (boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded 4)
              (.or (boundedInternalSetLeastFreeBoundBinaryClause_membershipBounded 5)
                (.or (boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded 6)
                  (boundedInternalSetLeastFreeBoundUnaryClause_membershipBounded 7)))))))))

/-- Every actual certificate member must be a genuine labeled row.
Arguments C,z,U. The key and all three labels are actual bounded objects. -/
def boundedInternalSetLeastFreeBoundRowClause : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedKPairGraph #5 #0 #1 ⋏ (boundedKPairGraph #0 #3 #2 ⋏
      boundedInternalSetLeastFreeBoundClause.subst ![#4, #3, #2, #1, #6])))))

theorem boundedInternalSetLeastFreeBoundRowClause_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundRowClause :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedInternalSetLeastFreeBoundClause_membershipBounded.subst _))))))

def boundedInternalSetLeastFreeBoundCertificate : Semisentence ℒₛₑₜ 2 :=
  membershipBall #0 (boundedInternalSetLeastFreeBoundRowClause.subst ![#1, #0, #2])

theorem boundedInternalSetLeastFreeBoundCertificate_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundCertificate :=
  .ball #0 (boundedInternalSetLeastFreeBoundRowClause_membershipBounded.subst _)

/-- Native input context,formula,least bound,common container. Only C,U
are selected from W; the root is an actual member of the labeled graph. -/
def boundedInternalSetLeastFreeBoundWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4
    (boundedInternalSetLeastFreeBoundCertificate.subst ![#1, #0] ⋏
      boundedInternalSetLeastFreeBoundRowGraph #1 #2 #3 #4))

theorem boundedInternalSetLeastFreeBoundWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetLeastFreeBoundWitness :=
  .bex #3 (.bex #4 (.and (boundedInternalSetLeastFreeBoundCertificate_membershipBounded.subst _)
    (boundedInternalSetLeastFreeBoundRowGraph_membershipBounded _ _ _ _)))

/-- The outer support existential is unrestricted, while the complete
checking matrix above is membership-bounded. -/
def internalSetLeastFreeBoundCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ boundedInternalSetLeastFreeBoundWitness.subst ![#1, #2, #3, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedBinaryUnionGraph_iff (z x y : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedBinaryUnionGraph z x y) ↔
      z.val e ε = x.val e ε ∪ y.val e ε := by
  have hEval : Semiformula.Eval e ε (boundedBinaryUnionGraph z x y) ↔
      (∀ w ∈ z.val e ε, w ∈ x.val e ε ∨ w ∈ y.val e ε) ∧
        (∀ w ∈ x.val e ε, w ∈ z.val e ε) ∧ ∀ w ∈ y.val e ε, w ∈ z.val e ε := by
    simp only [boundedBinaryUnionGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, eval_membershipBall,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq]
    change ((∀ w ∈ z.val e ε, w ∈ (Rew.bShift x).val (w :> e) ε ∨
        w ∈ (Rew.bShift y).val (w :> e) ε) ∧
      (∀ w ∈ x.val e ε, w ∈ (Rew.bShift z).val (w :> e) ε) ∧
      (∀ w ∈ y.val e ε, w ∈ (Rew.bShift z).val (w :> e) ε)) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hEval]
  constructor
  · rintro ⟨hUpper,hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro w
    rw [mem_union_iff]
    exact ⟨hUpper w,fun h ↦ h.elim (hLeft w) (hRight w)⟩
  · intro hEq
    rw [hEq]
    exact ⟨fun w hw ↦ mem_union_iff.mp hw,
      fun w hw ↦ mem_union_iff.mpr (.inl hw),fun w hw ↦ mem_union_iff.mpr (.inr hw)⟩

theorem eval_boundedInternalSetLeastFreeBoundRowGraph_iff {l : ℕ}
    (C n p k : Semiterm ℒₛₑₜ ξ l) (e : Fin l → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetLeastFreeBoundRowGraph C n p k) ↔
      ⟨⟨n.val e ε,p.val e ε⟩ₖ,k.val e ε⟩ₖ ∈ C.val e ε := by
  have hEval : Semiformula.Eval e ε (boundedInternalSetLeastFreeBoundRowGraph C n p k) ↔
      ∃ z ∈ C.val e ε, ∃ v ∈ z, ∃ a ∈ v,
        z = ⟨a,k.val e ε⟩ₖ ∧ a = ⟨n.val e ε,p.val e ε⟩ₖ := by
    simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundRowGraph,eval_boundedKPairGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨z,hz,v,_hv,a,_ha,hzEq,haEq⟩
    simpa only [hzEq,haEq] using hz
  · intro hRow
    let a : V := ⟨n.val e ε,p.val e ε⟩ₖ
    refine ⟨⟨a,k.val e ε⟩ₖ,hRow,({a} : V),?_,a,by simp,rfl,rfl⟩
    simp [kpair]

theorem eval_boundedInternalSetTermLeastFreeBound_iff_raw (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTermLeastFreeBound ↔ e 0 ∈ (ω : V) ∧ e 2 ∈ (ω : V) ∧
      ((∃ i ∈ e 0, e 1 = internalSetBvar i ∧ e 2 = (0 : V)) ∨
        ∃ i ∈ e 2, e 1 = internalSetFvar i ∧ e 2 = succ i) := by
  simp [-Defined.eval_iff,boundedInternalSetTermLeastFreeBound,eval_boundedNaturalGraph_iff,
    eval_boundedTaggedKPairGraph_iff,eval_boundedNumeralGraph_iff,
    eval_boundedInsertGraph_iff,internalSetBvar,internalSetFvar,succ,zero_def]

/-- Supported native local equations, retaining the actual positive
term-checker matrices. This predicate introduces no syntax decoding. -/
def internalSetLeastFreeBoundClauseWithSupport (C n p k U : V) : Prop :=
  n ∈ (ω : V) ∧ k ∈ (ω : V) ∧ (
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, r ∈ (2 : V) ∧
      p = internalSetRel r t u ∧ (V ⊧/![n, t, a] boundedInternalSetTermLeastFreeBound) ∧
        (V ⊧/![n, u, b] boundedInternalSetTermLeastFreeBound) ∧ k = a ∪ b) ∨
    (∃ r ∈ U, ∃ t ∈ U, ∃ u ∈ U, ∃ a ∈ U, ∃ b ∈ U, r ∈ (2 : V) ∧
      p = internalSetNRel r t u ∧ (V ⊧/![n, t, a] boundedInternalSetTermLeastFreeBound) ∧
        (V ⊧/![n, u, b] boundedInternalSetTermLeastFreeBound) ∧ k = a ∪ b) ∨
    (p = internalSetVerum ∧ k = (0 : V)) ∨ (p = internalSetFalsum ∧ k = (0 : V)) ∨
    (∃ a ∈ U, ∃ b ∈ U, ∃ l ∈ U, ∃ m ∈ U, p = internalSetAnd a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a ∈ U, ∃ b ∈ U, ∃ l ∈ U, ∃ m ∈ U, p = internalSetOr a b ∧
      ⟨⟨n,a⟩ₖ,l⟩ₖ ∈ C ∧ ⟨⟨n,b⟩ₖ,m⟩ₖ ∈ C ∧ k = l ∪ m) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetAll a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C) ∨
    (∃ a ∈ U, succ n ∈ U ∧ p = internalSetExs a ∧ ⟨⟨succ n,a⟩ₖ,k⟩ₖ ∈ C))

def IsSupportedInternalSetLeastFreeBoundCertificate (C U : V) : Prop :=
  ∀ z ∈ C, ∃ n ∈ U, ∃ p ∈ U, ∃ k ∈ U, ∃ x ∈ U,
    z = ⟨x,k⟩ₖ ∧ x = ⟨n,p⟩ₖ ∧ internalSetLeastFreeBoundClauseWithSupport C n p k U

private theorem eval_atom_clause (polarity : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundAtomClause polarity) ↔
      ∃ r ∈ e 4, ∃ t ∈ e 4, ∃ u ∈ e 4, ∃ a ∈ e 4, ∃ b ∈ e 4, r ∈ (2 : V) ∧
        e 2 = ⟨(polarity : V),⟨(2 : V),⟨r,⟨t,⟨u,(∅ : V)⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ ∧
          (V ⊧/![e 1, t, a] boundedInternalSetTermLeastFreeBound) ∧
          (V ⊧/![e 1, u, b] boundedInternalSetTermLeastFreeBound) ∧ e 3 = a ∪ b := by
  simp [-Defined.eval_iff, boundedInternalSetLeastFreeBoundAtomClause, eval_boundedNumeralGraph_iff,
    eval_boundedInternalSetAtomGraph_iff, eval_boundedBinaryUnionGraph_iff]

private theorem eval_binary_clause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundBinaryClause tag) ↔
      ∃ a ∈ e 4, ∃ b ∈ e 4, ∃ l ∈ e 4, ∃ m ∈ e 4,
        e 2 = ⟨(tag : V),⟨a,b⟩ₖ⟩ₖ ∧ ⟨⟨e 1,a⟩ₖ,l⟩ₖ ∈ e 0 ∧
          ⟨⟨e 1,b⟩ₖ,m⟩ₖ ∈ e 0 ∧ e 3 = l ∪ m := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundBinaryClause,
    eval_boundedInternalSetBinaryGraph_iff,eval_boundedInternalSetLeastFreeBoundRowGraph_iff,
    eval_boundedBinaryUnionGraph_iff]

private theorem eval_unary_clause (tag : ℕ) (e : Fin 5 → V) :
    V ⊧/e (boundedInternalSetLeastFreeBoundUnaryClause tag) ↔
      ∃ a ∈ e 4, succ (e 1) ∈ e 4 ∧ e 2 = ⟨(tag : V),a⟩ₖ ∧
        ⟨⟨succ (e 1),a⟩ₖ,e 3⟩ₖ ∈ e 0 := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundUnaryClause,
    eval_boundedTaggedKPairGraph_iff,eval_boundedInsertGraph_iff,
    eval_boundedInternalSetLeastFreeBoundRowGraph_iff,succ]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundClause_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundClause ↔
      internalSetLeastFreeBoundClauseWithSupport (e 0) (e 1) (e 2) (e 3) (e 4) := by
  simp [-Defined.eval_iff,boundedInternalSetLeastFreeBoundClause,
    internalSetLeastFreeBoundClauseWithSupport,eval_boundedNaturalGraph_iff,
    eval_atom_clause,eval_binary_clause,eval_unary_clause,
    eval_boundedInternalSetVerumGraph_iff,eval_boundedInternalSetFalsumGraph_iff,
    eval_boundedNumeralGraph_iff,internalSetRel,internalSetNRel,internalSetAnd,internalSetOr,
    internalSetAll,internalSetExs,zero_def]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundRowClause_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundRowClause ↔
      ∃ n ∈ e 2, ∃ p ∈ e 2, ∃ k ∈ e 2, ∃ x ∈ e 2,
        e 1 = ⟨x,k⟩ₖ ∧ x = ⟨n,p⟩ₖ ∧
          internalSetLeastFreeBoundClauseWithSupport (e 0) n p k (e 2) := by
  simp [-Defined.eval_iff, boundedInternalSetLeastFreeBoundRowClause,
    eval_boundedKPairGraph_iff]

@[simp] theorem eval_boundedInternalSetLeastFreeBoundCertificate_iff (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundCertificate ↔
      IsSupportedInternalSetLeastFreeBoundCertificate (e 0) (e 1) := by
  simp [-Defined.eval_iff, boundedInternalSetLeastFreeBoundCertificate,
    IsSupportedInternalSetLeastFreeBoundCertificate]

theorem eval_boundedInternalSetLeastFreeBoundWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetLeastFreeBoundWitness ↔
      ∃ C ∈ e 3, ∃ U ∈ e 3, IsSupportedInternalSetLeastFreeBoundCertificate C U ∧
        ⟨⟨e 0,e 1⟩ₖ,e 2⟩ₖ ∈ C := by
  simp [-Defined.eval_iff, boundedInternalSetLeastFreeBoundWitness,
    eval_boundedInternalSetLeastFreeBoundRowGraph_iff]

theorem internalSetLeastFreeBoundClauseWithSupport_mono {C n p k U D : V}
    (hUD : U ⊆ D) (h : internalSetLeastFreeBoundClauseWithSupport C n p k U) :
    internalSetLeastFreeBoundClauseWithSupport C n p k D := by
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with h | h | h | h | h | h | h | h
  · obtain ⟨r,hr,t,ht,u,hu,a,ha,b,hb,hBody⟩ := h
    exact .inl ⟨r,hUD _ hr,t,hUD _ ht,u,hUD _ hu,a,hUD _ ha,b,hUD _ hb,hBody⟩
  · obtain ⟨r,hr,t,ht,u,hu,a,ha,b,hb,hBody⟩ := h
    exact .inr (.inl ⟨r,hUD _ hr,t,hUD _ ht,u,hUD _ hu,a,hUD _ ha,b,hUD _ hb,hBody⟩)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · obtain ⟨a,ha,b,hb,l,hl,m,hm,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inl ⟨a,hUD _ ha,b,hUD _ hb,l,hUD _ hl,m,hUD _ hm,hBody⟩))))
  · obtain ⟨a, ha, b, hb, l, hl, m, hm, hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inl
      ⟨a, hUD _ ha, b, hUD _ hb, l, hUD _ hl, m, hUD _ hm, hBody⟩)))))
  · obtain ⟨a,ha,hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,hUD _ ha,hUD _ hn,hBody⟩))))))
  · obtain ⟨a,ha,hn,hBody⟩ := h
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨a,hUD _ ha,hUD _ hn,hBody⟩))))))

theorem IsSupportedInternalSetLeastFreeBoundCertificate.mono_support {C U D : V}
    (hUD : U ⊆ D) (h : IsSupportedInternalSetLeastFreeBoundCertificate C U) :
    IsSupportedInternalSetLeastFreeBoundCertificate C D := by
  intro z hz
  obtain ⟨n,hn,p,hp,k,hk,x,hx,hRow,hKey,hLocal⟩ := h z hz
  exact ⟨n,hUD _ hn,p,hUD _ hp,k,hUD _ hk,x,hUD _ hx,hRow,hKey,
    internalSetLeastFreeBoundClauseWithSupport_mono hUD hLocal⟩

theorem boundedInternalSetLeastFreeBoundWitness_mono_support {n p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![n, p, k, W] boundedInternalSetLeastFreeBoundWitness) :
    V ⊧/![n, p, k, D] boundedInternalSetLeastFreeBoundWitness := by
  obtain ⟨C,hC,U,hU,hCert,hRoot⟩ :=
    (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n, p, k, W]).mp h
  exact (eval_boundedInternalSetLeastFreeBoundWitness_iff ![n, p, k, D]).mpr
    ⟨C,hWD _ hC,U,hWD _ hU,hCert,hRoot⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPropositionalRules -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native implication uses the existing negation-normal-form constructors.
Its negation suboperation is uniform internal rank recursion. -/
noncomputable def internalSetImp (p q : V) : V :=
  internalSetOr (internalSetNeg p) q

instance internalSetImp.definable : ℒₛₑₜ-function₂[V] internalSetImp := by
  unfold internalSetImp
  zdef

/-- Grammar preservation is asserted on valid inputs. No assertion is
made that totalized operations reflect validity at malformed objects. -/
theorem IsInternalSetFormula.imp {X n p q : V}
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    IsInternalSetFormula X n (internalSetImp p q) :=
  isInternalSetFormula_or_iff.mpr ⟨hp.neg, hq⟩

theorem internalSetEval_imp {A X ε n v p q : V}
    (hv : IsInternalAssignment A n v)
    (hp : IsInternalSetFormula X n p) (hq : IsInternalSetFormula X n q) :
    InternalSetEval A X ε v (internalSetImp p q) ↔
      (InternalSetEval A X ε v p → InternalSetEval A X ε v q) := by
  classical
  unfold internalSetImp
  rw [internalSetEval_or hv hp.neg hq, internalSetEval_neg hv hp]
  tauto

theorem IsInternalSetSentence.imp {p q : V}
    (hp : IsInternalSetSentence p) (hq : IsInternalSetSentence q) :
    IsInternalSetSentence (internalSetImp p q) :=
  (show IsInternalSetFormula (∅ : V) (0 : V) p from hp).imp hq

/-- The implication law also holds for an empty internal carrier. -/
theorem internalSetSatisfies_imp {A p q : V}
    (hp : IsInternalSetSentence p) (hq : IsInternalSetSentence q) :
    internalSetSatisfies A (internalSetImp p q) ↔
      (internalSetSatisfies A p → internalSetSatisfies A q) :=
  internalSetEval_imp (IsInternalAssignment.empty A) hp hq

theorem internalSetImp_quoteFormula {ξ : Type*} (freeCode : ξ → V) {n : ℕ}
    (p q : Semiformula ℒₛₑₜ ξ n) :
    internalSetImp
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode p)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode freeCode q) =
    SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode freeCode (p 🡒 q) := by
  simp only [internalSetImp, internalSetNeg_quoteFormula,
    Semiformula.imp_eq, quoteSetFormula_or]

@[simp] theorem internalSetImp_quoteSetSentence (p q : Sentence ℒₛₑₜ) :
    internalSetImp (SetSyntaxQuotation.quoteSetSentence (V := V) p)
      (SetSyntaxQuotation.quoteSetSentence q) =
      SetSyntaxQuotation.quoteSetSentence (p 🡒 q) :=
  internalSetImp_quoteFormula Empty.elim p q

/-- A concrete logical rule in the premise-set/conclusion format: both a
sentence and its implication to the sentence conclusion occur among the
premises. The premise set may have other, unused elements. -/
def IsInternalSetModusPonensRule (H q : V) : Prop :=
  ∃ p, IsInternalSetSentence p ∧ IsInternalSetSentence q ∧
    p ∈ H ∧ internalSetImp p q ∈ H

instance IsInternalSetModusPonensRule.definable :
    ℒₛₑₜ-relation[V] IsInternalSetModusPonensRule := by
  unfold IsInternalSetModusPonensRule
  zdef

theorem IsInternalSetModusPonensRule.sound {A H q : V}
    (h : IsInternalSetModusPonensRule H q)
    (hH : internalSetModelsTheory A H) : internalSetSatisfies A q := by
  obtain ⟨p, hp, hq, hpH, hpqH⟩ := h
  exact (internalSetSatisfies_imp hp hq).mp (hH _ hpqH) (hH _ hpH)

/-- All modus-ponens instances whose premise set and conclusion are bounded
by the specified native code set. Separation, not a proper class of rules,
produces the rule set used by native derivations. -/
noncomputable def internalSetModusPonensRules (C : V) : V :=
  {r ∈ (℘ C) ×ˢ C ; IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r)}

instance internalSetModusPonensRules.definable :
    ℒₛₑₜ-function₁[V] internalSetModusPonensRules := by
  have hd : ℒₛₑₜ-relation[V] (fun R C ↦ ∀ r,
      r ∈ R ↔ r ∈ (℘ C) ×ˢ C ∧
        IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r)) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetModusPonensRules, mem_sep_iff]
  rfl

@[simp] theorem mem_internalSetModusPonensRules {C r : V} :
    r ∈ internalSetModusPonensRules C ↔
      r ∈ (℘ C) ×ˢ C ∧
        IsInternalSetModusPonensRule (kpair.π₁ r) (kpair.π₂ r) := mem_sep_iff

@[simp] theorem kpair_mem_internalSetModusPonensRules {C H q : V} :
    ⟨H, q⟩ₖ ∈ internalSetModusPonensRules C ↔
      (H ⊆ C ∧ q ∈ C) ∧ IsInternalSetModusPonensRule H q := by
  simp only [mem_internalSetModusPonensRules, kpair_mem_iff, mem_power_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetModusPonensRules_mono {C D : V} (hCD : C ⊆ D) :
    internalSetModusPonensRules C ⊆ internalSetModusPonensRules D := by
  intro r hr
  obtain ⟨hrBound, hrRule⟩ := mem_internalSetModusPonensRules.mp hr
  obtain ⟨H, hH, q, hq, rfl⟩ := mem_prod_iff.mp hrBound
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hrRule
  apply kpair_mem_internalSetModusPonensRules.mpr
  exact ⟨⟨subset_trans (mem_power_iff.mp hH) hCD, hCD _ hq⟩, hrRule⟩

/-- Uniform soundness of this concrete rule set, including nonstandard
native sentence codes. No choice or external well-foundedness is used. -/
theorem internalSetModusPonensRules_sound (A C : V) :
    IsInternalSetRuleSoundOn A (internalSetModusPonensRules C) := by
  intro H q hRule hH
  exact (kpair_mem_internalSetModusPonensRules.mp hRule).2.sound hH

/-- A model of the specified native axioms rules out a native finite proof
of falsum using this rule set. This is not a claim about a full ZF calculus. -/
theorem internalSetRuleConsistent_modusPonens_of_model {A T C : V}
    (hT : internalSetModelsTheory A T) :
    InternalSetRuleConsistent T (internalSetModusPonensRules C) :=
  internalSetRuleConsistent_of_model hT (internalSetModusPonensRules_sound A C)
end
end FFL.FirstOrder.SetTheory

/-! ### IndexedFunctionGraphBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A nested function history with exact outer domain A, inner values in
B, and actual row sets and their exact domains in C. Inner domains may
vary from row to row. All quantifiers are literally membership-bounded. -/
def boundedIndexedFunctionGraph (h A B C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph h A C ⋏
    membershipBall A (membershipBex (Rew.bShift C)
      (boundedValueGraph #0 (Rew.bShift (Rew.bShift h)) #1 ⋏
        membershipBex (Rew.bShift (Rew.bShift C))
          (boundedFunctionGraph #1 #0 (Rew.bShift (Rew.bShift (Rew.bShift B))))))

theorem boundedIndexedFunctionGraph_membershipBounded (h A B C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedIndexedFunctionGraph h A B C) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball A (.bex _ (.and (boundedValueGraph_membershipBounded _ _ _)
      (.bex _ (boundedFunctionGraph_membershipBounded _ _ _)))))

/-- The fixed native matrix has argument order h,A,B,C. It imposes no HF,
transitivity, natural-index, recurrence, or read-closure condition. -/
def boundedIndexedFunction : Semisentence ℒₛₑₜ 4 := boundedIndexedFunctionGraph #0 #1 #2 #3

theorem boundedIndexedFunction_membershipBounded : IsMembershipBounded boundedIndexedFunction :=
  boundedIndexedFunctionGraph_membershipBounded _ _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedIndexedFunctionGraph_iff (h A B C : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedIndexedFunctionGraph h A B C) ↔
      h.val e ε ∈ C.val e ε ^ A.val e ε ∧
        ∀ p ∈ A.val e ε,
          domain ((h.val e ε) ‘ p) ∈ C.val e ε ∧
            ((h.val e ε) ‘ p) ∈ B.val e ε ^ domain ((h.val e ε) ‘ p) := by
  have hEval : Semiformula.Eval e ε (boundedIndexedFunctionGraph h A B C) ↔
      h.val e ε ∈ C.val e ε ^ A.val e ε ∧
        ∀ p ∈ A.val e ε, ∃ r ∈ C.val e ε,
          r = (h.val e ε) ‘ p ∧ ∃ D ∈ C.val e ε, r ∈ B.val e ε ^ D := by
    simp [boundedIndexedFunctionGraph,eval_boundedValueGraph_iff]
  rw [hEval]
  constructor
  · rintro ⟨hOuter,hRows⟩
    refine ⟨hOuter,?_⟩
    intro p hp
    obtain ⟨r,_hr,rfl,D,hD,hRow⟩ := hRows p hp
    have hDomain := domain_eq_of_mem_function hRow
    refine ⟨hDomain.symm ▸ hD,?_⟩
    simpa only [hDomain] using hRow
  · rintro ⟨hOuter,hRows⟩
    refine ⟨hOuter,?_⟩
    intro p hp
    exact ⟨(h.val e ε) ‘ p,
      range_subset_of_mem_function hOuter _ (value_mem_range hOuter hp),
      rfl,domain ((h.val e ε) ‘ p),(hRows p hp).1,(hRows p hp).2⟩

theorem eval_boundedIndexedFunction_iff (e : Fin 4 → V) :
    V ⊧/e boundedIndexedFunction ↔
      e 0 ∈ e 3 ^ e 1 ∧ ∀ p ∈ e 1,
        domain ((e 0) ‘ p) ∈ e 3 ∧ ((e 0) ‘ p) ∈ e 2 ^ domain ((e 0) ‘ p) :=
  eval_boundedIndexedFunctionGraph_iff #0 #1 #2 #3 e Empty.elim

instance boundedIndexedFunction.defined :
    ℒₛₑₜ-relation₄[V] (fun h A B C ↦ h ∈ C ^ A ∧ ∀ p ∈ A,
      domain (h ‘ p) ∈ C ∧ (h ‘ p) ∈ B ^ domain (h ‘ p)) via boundedIndexedFunction :=
  ⟨eval_boundedIndexedFunction_iff⟩

theorem boundedIndexedFunction_outer {h A B C : V}
    (hAccept : V ⊧/![h, A, B, C] boundedIndexedFunction) :
    IsFunction h ∧ domain h = A ∧ range h ⊆ C := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  exact ⟨IsFunction.of_mem hOuter, domain_eq_of_mem_function hOuter,
    range_subset_of_mem_function hOuter⟩

theorem boundedIndexedFunction_row {h A B C p : V}
    (hAccept : V ⊧/![h, A, B, C] boundedIndexedFunction) (hp : p ∈ A) :
    (h ‘ p) ∈ C ∧ domain (h ‘ p) ∈ C ∧ (h ‘ p) ∈ B ^ domain (h ‘ p) := by
  obtain ⟨hOuter, hRows⟩ := (eval_boundedIndexedFunction_iff _).mp hAccept
  exact ⟨range_subset_of_mem_function hOuter _ (value_mem_range hOuter hp), hRows p hp⟩

/-- Extraction from an actual outer graph row does not assume an index
was previously certified to lie in A. Genuine row membership supplies it. -/
theorem boundedIndexedFunction_actual_row {h A B C p r : V}
    (hAccept : V ⊧/![h, A, B, C] boundedIndexedFunction) (hpr : ⟨p, r⟩ₖ ∈ h) :
    p ∈ A ∧ r ∈ C ∧ domain r ∈ C ∧ r ∈ B ^ domain r := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  have hp := (mem_of_mem_functions hOuter hpr).1
  have hr : h ‘ p = r := value_eq_of_kpair_mem hOuter hpr
  exact ⟨hp, hr ▸ boundedIndexedFunction_row hAccept hp⟩

/-- Actual outer and inner rows witness each lookup. No conclusion is
drawn from totalized lookup at an absent inner argument. -/
theorem boundedIndexedFunction_pair {h A B C p k : V}
    (hAccept : V ⊧/![h, A, B, C] boundedIndexedFunction) (hp : p ∈ A)
    (hk : k ∈ domain (h ‘ p)) :
    ∃ r ∈ C, ∃ D ∈ C, ∃ y ∈ B,
      ⟨p, r⟩ₖ ∈ h ∧ D = domain r ∧ ⟨k, y⟩ₖ ∈ r ∧ y = (h ‘ p) ‘ k := by
  have hOuter : h ∈ C ^ A := ((eval_boundedIndexedFunction_iff _).mp hAccept).1
  obtain ⟨hr, hD, hRow⟩ := boundedIndexedFunction_row hAccept hp
  obtain ⟨y, hy, hky⟩ := exists_of_mem_function hRow k hk
  have hpr : ⟨p, h ‘ p⟩ₖ ∈ h := by
    obtain ⟨r, _hr, hpr⟩ := exists_of_mem_function hOuter p hp
    exact (value_eq_of_kpair_mem hOuter hpr).symm ▸ hpr
  exact ⟨h ‘ p, hr, domain (h ‘ p), hD, y, hy, hpr, rfl, hky,
    (value_eq_of_kpair_mem hRow hky).symm⟩

theorem boundedIndexedFunction_mono_support {h A B C B' C' : V}
    (hBB' : B ⊆ B') (hCC' : C ⊆ C')
    (hAccept : V ⊧/![h, A, B, C] boundedIndexedFunction) :
    V ⊧/![h, A, B', C'] boundedIndexedFunction := by
  obtain ⟨hOuter,hRows⟩ := (eval_boundedIndexedFunction_iff _).mp hAccept
  apply (eval_boundedIndexedFunction_iff _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hOuter hCC',?_⟩
  intro p hp
  exact ⟨hCC' _ (hRows p hp).1,
    mem_function_of_mem_function_of_subset (hRows p hp).2 hBB'⟩

/-- An intrinsic common bound for both coordinates of every pair in
every actual row of a history, including arbitrary raw histories. -/
noncomputable def indexedFunctionValuesBound (h : V) : V := ⋃ˢ ⋃ˢ ⋃ˢ (range h)

/-- Actual row sets and their exact domains share one set-sized bound.
Power is used only to construct this convenient support, not in the
bounded checker syntax. -/
noncomputable def indexedFunctionRowsBound (h : V) : V :=
  range h ∪ ℘ (indexedFunctionValuesBound h)

instance indexedFunctionValuesBound.definable :
    ℒₛₑₜ-function₁[V] (indexedFunctionValuesBound : V → V) := by
  unfold indexedFunctionValuesBound
  zdef

instance indexedFunctionRowsBound.definable :
    ℒₛₑₜ-function₁[V] (indexedFunctionRowsBound : V → V) := by
  unfold indexedFunctionRowsBound
  zdef

theorem indexedFunctionValuesBound_contains {h r : V} (hr : r ∈ range h) :
    ⋃ˢ ⋃ˢ r ⊆ indexedFunctionValuesBound h := by
  intro x hx
  obtain ⟨v,hv,hx⟩ := mem_sUnion_iff.mp hx
  obtain ⟨w,hw,hv⟩ := mem_sUnion_iff.mp hv
  exact mem_sUnion_iff.mpr ⟨v,mem_sUnion_iff.mpr
    ⟨w,mem_sUnion_iff.mpr ⟨r,hr,hw⟩,hv⟩,hx⟩

/-- Every nested functional history has an accepted common support.
The statement has no HF, definability, transitivity or finite-index
assumptions on the history or its rows. -/
theorem boundedIndexedFunction_canonical {h : V} (hh : IsFunction h)
    (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p)) :
    V ⊧/![h,domain h,indexedFunctionValuesBound h,indexedFunctionRowsBound h]
      boundedIndexedFunction := by
  apply (eval_boundedIndexedFunction_iff _).mpr
  refine ⟨mem_function_of_mem_function_of_subset hh.mem_function (by
    intro r hr
    exact mem_union_iff.mpr (Or.inl hr)),?_⟩
  intro p hp
  have hr : h ‘ p ∈ range h := value_mem_range hh.mem_function hp
  have hBound := indexedFunctionValuesBound_contains hr
  have hDomain : domain (h ‘ p) ⊆ indexedFunctionValuesBound h :=
    subset_trans (show domain (h ‘ p) ⊆ ⋃ˢ ⋃ˢ (h ‘ p) from sep_subset) hBound
  have hRange : range (h ‘ p) ⊆ indexedFunctionValuesBound h :=
    subset_trans (show range (h ‘ p) ⊆ ⋃ˢ ⋃ˢ (h ‘ p) from sep_subset) hBound
  exact ⟨mem_union_iff.mpr (Or.inr (mem_power_iff.mpr hDomain)),
    mem_function_of_mem_function_of_subset (hRows p hp).mem_function hRange⟩

theorem exists_boundedIndexedFunction {h : V} (hh : IsFunction h)
    (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p)) :
    ∃ A B C, V ⊧/![h,A,B,C] boundedIndexedFunction :=
  ⟨_,_,_,boundedIndexedFunction_canonical hh hRows⟩


theorem indexedFunctionValuesBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    indexedFunctionValuesBound h ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy
    (IsOrdinal.ω.sUnion_mem_cumulativeHierarchy (IsOrdinal.ω.range_mem_cumulativeHierarchy hh)))

theorem indexedFunctionRowsBound_mem_cumulativeHierarchy_omega {h : V}
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    indexedFunctionRowsBound h ∈ cumulativeHierarchy (ω : V) := by
  change ⋃ˢ doubleton (range h) (℘ (indexedFunctionValuesBound h)) ∈ cumulativeHierarchy (ω : V)
  exact IsOrdinal.ω.sUnion_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy
      (IsOrdinal.ω.range_mem_cumulativeHierarchy hh)
      (isLimitOrdinal_omega.power_mem_cumulativeHierarchy
        (indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hh)))

/-- HF histories have HF common supports. Only the already supplied
finite history is bounded; no whole omega table is asserted HF. -/
theorem exists_hf_boundedIndexedFunction {h : V}
    (hh : IsFunction h) (hRows : ∀ p ∈ domain h, IsFunction (h ‘ p))
    (hHF : h ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![h,A,B,C] boundedIndexedFunction :=
  ⟨domain h,IsOrdinal.ω.domain_mem_cumulativeHierarchy hHF,
    indexedFunctionValuesBound h,indexedFunctionValuesBound_mem_cumulativeHierarchy_omega hHF,
    indexedFunctionRowsBound h,indexedFunctionRowsBound_mem_cumulativeHierarchy_omega hHF,
    boundedIndexedFunction_canonical hh hRows⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFixedAxioms -/

namespace FFL.FirstOrder.SetTheory
section
/-- The five equality axioms of the pure set language. There are no
function symbols, and the only relation symbols are equality and membership. -/
def setEqualityAxioms : List (Sentence ℒₛₑₜ) :=
  [Theory.Eq.refl ℒₛₑₜ, Theory.Eq.symm ℒₛₑₜ, Theory.Eq.trans ℒₛₑₜ,
    Theory.Eq.relExt Language.Set.Rel.eq, Theory.Eq.relExt Language.Set.Rel.mem]

/-- The seven non-schema set-theoretic axioms shared by Z and ZF. -/
def setCoreAxioms : List (Sentence ℒₛₑₜ) :=
  [“∃ e, !isEmpty e”,
   “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”,
   “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y”,
   “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w”,
   “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x”,
   “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”,
   “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”]

/-- The finite core only: separation and replacement schemas are not
included in this twelve-entry family. -/
def setFixedZFAxioms : List (Sentence ℒₛₑₜ) := setEqualityAxioms ++ setCoreAxioms

/-- Adding the single choice axiom gives the thirteen-entry ZFC core.
Recognizing its syntax does not assume the object-level axiom of choice. -/
def setFixedZFCAxioms : List (Sentence ℒₛₑₜ) := setFixedZFAxioms ++ [Axiom.choice]

theorem mem_setEqualityAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setEqualityAxioms ↔ σ ∈ (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := by
  constructor
  · intro h
    simp only [setEqualityAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Theory.IsEqAxiom.refl
    · exact Theory.IsEqAxiom.symm
    · exact Theory.IsEqAxiom.trans
    · exact Theory.IsEqAxiom.relExt _
    · exact Theory.IsEqAxiom.relExt _
  · intro h
    cases h with
    | refl => simp [setEqualityAxioms]
    | symm => simp [setEqualityAxioms]
    | trans => simp [setEqualityAxioms]
    | funcExt f => exact Empty.elim f
    | relExt r => cases r <;> simp [setEqualityAxioms]

theorem mem_setFixedZFAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setFixedZFAxioms ↔
      σ ∈ (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) ∨ σ ∈ setCoreAxioms := by
  simp only [setFixedZFAxioms, List.mem_append, mem_setEqualityAxioms_iff]

theorem mem_setFixedZFCAxioms_iff (σ : Sentence ℒₛₑₜ) :
    σ ∈ setFixedZFCAxioms ↔ σ ∈ setFixedZFAxioms ∨ σ = Axiom.choice := by
  simp [setFixedZFCAxioms]

theorem setCoreAxioms_subset_zf : ∀ σ ∈ setCoreAxioms, σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ) := by
  intro σ h
  simp only [setCoreAxioms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.empty_set)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.extensionality)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.pairing)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.union)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.power_set)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.infinity)
  · exact Or.inl (Or.inl IsBasicSetTheoryAxiom.foundation)

theorem zf_mem_of_eq (σ : Sentence ℒₛₑₜ) (h : σ ∈ (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ)) :
    σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ) :=
  Or.inl (Or.inl (IsBasicSetTheoryAxiom.equality σ h))

theorem setFixedZFAxioms_subset_zf : ∀ σ ∈ setFixedZFAxioms,
    σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ) := by
  intro σ h
  rcases (mem_setFixedZFAxioms_iff σ).mp h with hEq | hCore
  · exact zf_mem_of_eq σ hEq
  · exact setCoreAxioms_subset_zf σ hCore

theorem setFixedZFCAxioms_subset_zfc : ∀ σ ∈ setFixedZFCAxioms,
    σ ∈ (𝗭𝗙𝗖 : Theory ℒₛₑₜ) := by
  intro σ h
  rcases (mem_setFixedZFCAxioms_iff σ).mp h with hZF | rfl
  · exact Or.inl (setFixedZFAxioms_subset_zf σ hZF)
  · exact Or.inr (by simp [AxiomOfChoice])

/-- A generic fixed formula for a finite external sentence family. Each
entry is formula-named; no native graph of an external map is postulated. -/
def IsInternalSetSentenceCodeFromList.dfn : List (Sentence ℒₛₑₜ) → Semisentence ℒₛₑₜ 1
  | [] => ⊥
  | σ :: S => setSentenceCodeName σ ⋎ IsInternalSetSentenceCodeFromList.dfn S

def IsInternalSetFixedZFAxiom.dfn : Semisentence ℒₛₑₜ 1 :=
  IsInternalSetSentenceCodeFromList.dfn setFixedZFAxioms

def IsInternalSetFixedZFCAxiom.dfn : Semisentence ℒₛₑₜ 1 :=
  IsInternalSetSentenceCodeFromList.dfn setFixedZFCAxioms

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Recognition of exactly the supplied finite family of quoted sentences.
This is not a recognizer for arbitrary native schema instances. -/
def IsInternalSetSentenceCodeFromList (S : List (Sentence ℒₛₑₜ)) (p : V) : Prop :=
  ∃ σ ∈ S, p = SetSyntaxQuotation.quoteSetSentence σ

instance IsInternalSetSentenceCodeFromList.defined (S : List (Sentence ℒₛₑₜ)) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSentenceCodeFromList S)
      via IsInternalSetSentenceCodeFromList.dfn S := by
  refine ⟨fun v ↦ ?_⟩
  induction S with
  | nil => simp [IsInternalSetSentenceCodeFromList.dfn, IsInternalSetSentenceCodeFromList]
  | cons σ S ih =>
    change (V ⊧/v (setSentenceCodeName σ) ∨
        V ⊧/v (IsInternalSetSentenceCodeFromList.dfn S)) ↔ _
    rw [eval_setSentenceCodeName, ih]
    simp [IsInternalSetSentenceCodeFromList, or_and_right, exists_or]

instance IsInternalSetSentenceCodeFromList.definable (S : List (Sentence ℒₛₑₜ)) :
    ℒₛₑₜ-predicate[V] (IsInternalSetSentenceCodeFromList S) :=
  (IsInternalSetSentenceCodeFromList.defined S).to_definable

theorem isInternalSetSentenceCodeFromList_quote_iff
    (S : List (Sentence ℒₛₑₜ)) (σ : Sentence ℒₛₑₜ) :
    IsInternalSetSentenceCodeFromList S (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ S := by
  simp [IsInternalSetSentenceCodeFromList, SetSyntaxQuotation.quoteSetSentence_injective.eq_iff]

def IsInternalSetFixedZFAxiom (p : V) : Prop :=
  IsInternalSetSentenceCodeFromList setFixedZFAxioms p

def IsInternalSetFixedZFCAxiom (p : V) : Prop :=
  IsInternalSetSentenceCodeFromList setFixedZFCAxioms p

instance IsInternalSetFixedZFAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom via IsInternalSetFixedZFAxiom.dfn :=
  IsInternalSetSentenceCodeFromList.defined setFixedZFAxioms

instance IsInternalSetFixedZFCAxiom.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom via IsInternalSetFixedZFCAxiom.dfn :=
  IsInternalSetSentenceCodeFromList.defined setFixedZFCAxioms

instance IsInternalSetFixedZFAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetFixedZFAxiom :=
  IsInternalSetFixedZFAxiom.defined.to_definable

instance IsInternalSetFixedZFCAxiom.definable : ℒₛₑₜ-predicate[V] IsInternalSetFixedZFCAxiom :=
  IsInternalSetFixedZFCAxiom.defined.to_definable

theorem isInternalSetFixedZFAxiom_quote_iff (σ : Sentence ℒₛₑₜ) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ setFixedZFAxioms :=
  isInternalSetSentenceCodeFromList_quote_iff _ σ

theorem isInternalSetFixedZFCAxiom_quote_iff (σ : Sentence ℒₛₑₜ) :
    IsInternalSetFixedZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) ↔
      σ ∈ setFixedZFCAxioms :=
  isInternalSetSentenceCodeFromList_quote_iff _ σ

theorem IsInternalSetFixedZFAxiom.of_equality {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ)) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (isInternalSetFixedZFAxiom_quote_iff σ).mpr ((mem_setFixedZFAxioms_iff σ).mpr (Or.inl hσ))

theorem IsInternalSetFixedZFAxiom.of_core {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ setCoreAxioms) :
    IsInternalSetFixedZFAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  (isInternalSetFixedZFAxiom_quote_iff σ).mpr ((mem_setFixedZFAxioms_iff σ).mpr (Or.inr hσ))

theorem IsInternalSetFixedZFAxiom.to_zfc {p : V} (h : IsInternalSetFixedZFAxiom p) :
    IsInternalSetFixedZFCAxiom p := by
  obtain ⟨σ, hσ, rfl⟩ := h
  exact (isInternalSetFixedZFCAxiom_quote_iff σ).mpr ((mem_setFixedZFCAxioms_iff σ).mpr (Or.inl hσ))

theorem IsInternalSetFixedZFCAxiom.choice :
    IsInternalSetFixedZFCAxiom (SetSyntaxQuotation.quoteSetSentence (V := V) Axiom.choice) :=
  (isInternalSetFixedZFCAxiom_quote_iff _).mpr
    ((mem_setFixedZFCAxioms_iff _).mpr (Or.inr rfl))


theorem IsInternalSetSentenceCodeFromList.sentence {S : List (Sentence ℒₛₑₜ)} {p : V}
    (h : IsInternalSetSentenceCodeFromList S p) : IsInternalSetSentence p := by
  obtain ⟨σ, _hσ, rfl⟩ := h
  exact isInternalSetFormula_quoteSetSemisentence ∅ σ

theorem IsInternalSetFixedZFAxiom.sentence {p : V}
    (h : IsInternalSetFixedZFAxiom p) : IsInternalSetSentence p :=
  IsInternalSetSentenceCodeFromList.sentence h

theorem IsInternalSetFixedZFCAxiom.sentence {p : V}
    (h : IsInternalSetFixedZFCAxiom p) : IsInternalSetSentence p :=
  IsInternalSetSentenceCodeFromList.sentence h
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Enlarging the native free-name context preserves term validity. -/
theorem IsInternalSetTerm.mono_free {X Y n t : V}
    (ht : IsInternalSetTerm X n t) (hXY : X ⊆ Y) : IsInternalSetTerm Y n t := by
  refine ⟨ht.1, ?_⟩
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · exact Or.inr ⟨x, hXY x hx, rfl⟩

/-- A native variable with natural-number free names has a finite free
context, including internally nonstandard indices and bound contexts. -/
theorem IsInternalSetTerm.exists_finite_free_bound {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) :
    ∃ k ∈ (ω : V), IsInternalSetTerm k n t := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · exact ⟨0, zero_mem_ω, isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩⟩
  · exact ⟨succ x, ω_succ_closed hx,
      isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_succ_self x⟩⟩

private theorem exists_common_free_bound {k l : V}
    (hk : k ∈ (ω : V)) (hl : l ∈ (ω : V)) :
    ∃ m ∈ (ω : V), k ⊆ m ∧ l ⊆ m := by
  have : IsOrdinal k := IsOrdinal.nat hk
  have : IsOrdinal l := IsOrdinal.nat hl
  rcases IsOrdinal.subset_or_supset k l with hkl | hlk
  · exact ⟨l, hl, hkl, subset_refl l⟩
  · exact ⟨k, hk, subset_refl k, hlk⟩


/-- Free-context monotonicity for every native formula code. The
induction property is definable; no external well-foundedness is assumed. -/
theorem IsInternalSetFormula.mono_free {X Y n p : V}
    (hp : IsInternalSetFormula X n p) (hXY : X ⊆ Y) : IsInternalSetFormula Y n p := by
  have hAll : ∀ Y, X ⊆ Y → IsInternalSetFormula Y n p := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ Y, X ⊆ Y → IsInternalSetFormula Y n p) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u hn hr ht hu Y hXY
      exact isInternalSetFormula_rel_iff.mpr ⟨hn, hr, ht.mono_free hXY, hu.mono_free hXY⟩
    · intro n r t u hn hr ht hu Y hXY
      exact isInternalSetFormula_nrel_iff.mpr ⟨hn, hr, ht.mono_free hXY, hu.mono_free hXY⟩
    · intro n hn Y _hXY
      exact isInternalSetFormula_verum_iff.mpr hn
    · intro n hn Y _hXY
      exact isInternalSetFormula_falsum_iff.mpr hn
    · intro n p q _hp _hq ihp ihq Y hXY
      exact isInternalSetFormula_and_iff.mpr ⟨ihp Y hXY, ihq Y hXY⟩
    · intro n p q _hp _hq ihp ihq Y hXY
      exact isInternalSetFormula_or_iff.mpr ⟨ihp Y hXY, ihq Y hXY⟩
    · intro n p hn _hp ih Y hXY
      exact isInternalSetFormula_all_iff.mpr ⟨hn, ih Y hXY⟩
    · intro n p hn _hp ih Y hXY
      exact isInternalSetFormula_exs_iff.mpr ⟨hn, ih Y hXY⟩
  exact hAll Y hXY

/-- Every native formula whose free names are internal naturals fits in
one finite native free context. Bounds are combined by ordinal comparison,
not by choosing bounds for an external family of formulas. -/
theorem IsInternalSetFormula.exists_finite_free_bound {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃ k ∈ (ω : V), IsInternalSetFormula k n p := by
  refine IsInternalSetFormula.induction
    (fun n p ↦ ∃ k ∈ (ω : V), IsInternalSetFormula k n p) (by zdef)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro n r t u hn hr ht hu
    obtain ⟨k, hk, ht⟩ := ht.exists_finite_free_bound
    obtain ⟨l, hl, hu⟩ := hu.exists_finite_free_bound
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_rel_iff.mpr
      ⟨hn, hr, ht.mono_free hkm, hu.mono_free hlm⟩⟩
  · intro n r t u hn hr ht hu
    obtain ⟨k, hk, ht⟩ := ht.exists_finite_free_bound
    obtain ⟨l, hl, hu⟩ := hu.exists_finite_free_bound
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_nrel_iff.mpr
      ⟨hn, hr, ht.mono_free hkm, hu.mono_free hlm⟩⟩
  · intro n hn
    exact ⟨0, zero_mem_ω, isInternalSetFormula_verum_iff.mpr hn⟩
  · intro n hn
    exact ⟨0, zero_mem_ω, isInternalSetFormula_falsum_iff.mpr hn⟩
  · intro n p q _hp _hq ihp ihq
    obtain ⟨k, hk, hp⟩ := ihp
    obtain ⟨l, hl, hq⟩ := ihq
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_and_iff.mpr
      ⟨hp.mono_free hkm, hq.mono_free hlm⟩⟩
  · intro n p q _hp _hq ihp ihq
    obtain ⟨k, hk, hp⟩ := ihp
    obtain ⟨l, hl, hq⟩ := ihq
    obtain ⟨m, hm, hkm, hlm⟩ := exists_common_free_bound hk hl
    exact ⟨m, hm, isInternalSetFormula_or_iff.mpr
      ⟨hp.mono_free hkm, hq.mono_free hlm⟩⟩
  · intro n p hn _hp ih
    obtain ⟨k, hk, hp⟩ := ih
    exact ⟨k, hk, isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩⟩
  · intro n p hn _hp ih
    obtain ⟨k, hk, hp⟩ := ih
    exact ⟨k, hk, isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩⟩

/-- The least finite free-name context in which a native formula is valid.
Bound context n and candidate free bound k are arbitrary native naturals. -/
def IsInternalSetLeastFreeBound (n p k : V) : Prop :=
  k ∈ (ω : V) ∧ IsInternalSetFormula k n p ∧
    ∀ j ∈ k, ¬ IsInternalSetFormula j n p

/-- One fixed parameter-free formula, not a model-specific witness to
parameter-bearing definability. Argument order is n, p, k. -/
def IsInternalSetLeastFreeBound.dfn : Semisentence ℒₛₑₜ 3 := f“n p k.
  k ∈ !isω ∧ !IsInternalSetFormula.dfn k n p ∧
    ∀ j ∈ k, ¬ !IsInternalSetFormula.dfn j n p”

instance IsInternalSetLeastFreeBound.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound via IsInternalSetLeastFreeBound.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetLeastFreeBound.dfn, IsInternalSetLeastFreeBound]⟩

instance IsInternalSetLeastFreeBound.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetLeastFreeBound :=
  IsInternalSetLeastFreeBound.defined.to_definable

theorem IsInternalSetLeastFreeBound.unique {n p k l : V}
    (hk : IsInternalSetLeastFreeBound n p k) (hl : IsInternalSetLeastFreeBound n p l) : k = l := by
  have : IsOrdinal k := IsOrdinal.nat hk.1
  have : IsOrdinal l := IsOrdinal.nat hl.1
  rcases IsOrdinal.mem_trichotomy k l with hkl | hEq | hlk
  · exact (hl.2.2 k hkl hk.2.1).elim
  · exact hEq
  · exact (hk.2.2 l hlk hl.2.1).elim

/-- Internal ordinal minimization supplies a unique least free bound for
every valid omega-free-name formula, including native nonstandard codes. -/
theorem IsInternalSetFormula.existsUnique_leastFreeBound {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    ∃! k, IsInternalSetLeastFreeBound n p k := by
  obtain ⟨k, hk, hForm⟩ := hp.exists_finite_free_bound
  obtain ⟨a, ⟨haω, haForm⟩, hMin⟩ := exists_minimal
    (fun a ↦ a ∈ (ω : V) ∧ IsInternalSetFormula a n p) (by zdef)
    ⟨⟨k, IsOrdinal.nat hk⟩, hk, hForm⟩
  have ha : IsInternalSetLeastFreeBound n p a.val := by
    refine ⟨haω, haForm, ?_⟩
    intro j hj hjForm
    have hjω := IsOrdinal.ω.transitive a.val haω j hj
    have haj := hMin ⟨j, IsOrdinal.nat hjω⟩ ⟨hjω, hjForm⟩
    exact mem_irrefl j (haj j hj)
  exact ⟨a.val, ha, fun b hb ↦ hb.unique ha⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetProofDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-! Fixed parameter-free formulas for the existing generic native proof
format. The axiom set T and rule set R are explicit formula arguments.
These formulas do not identify either set with ZF axioms or a complete
logical calculus, and are not presented as an arithmetized Con(ZF). -/

/-- Output-first graph of the set of labels strictly before index i. -/
def internalSetProofPrefix.dfn : Semisentence ℒₛₑₜ 3 := f“p d i.
  p = !range.dfn (!restrict.dfn d i)”

def IsInternalSetRuleStep.dfn : Semisentence ℒₛₑₜ 4 := f“T R d i.
  !IsInternalSetSentence.dfn (!value.dfn d i) ∧
    ((!value.dfn d i) ∈ T ∨
      !kpair.dfn (!internalSetProofPrefix.dfn d i) (!value.dfn d i) ∈ R)”

def IsInternalSetRuleDerivation.dfn : Semisentence ℒₛₑₜ 3 := f“T R d.
  !IsFunction.dfn d ∧ (!domain.dfn d) ∈ !isω ∧
    ∀ i ∈ !domain.dfn d, !IsInternalSetRuleStep.dfn T R d i”

def InternalSetRuleProvable.dfn : Semisentence ℒₛₑₜ 3 := f“T R p.
  ∃ d, !IsInternalSetRuleDerivation.dfn T R d ∧ p ∈ !range.dfn d”

/-- Consistency for precisely the supplied axiom and rule sets. -/
def InternalSetRuleConsistent.dfn : Semisentence ℒₛₑₜ 2 := f“T R.
  ¬ !InternalSetRuleProvable.dfn T R (!internalSetFalsum.dfn)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetProofPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix via internalSetProofPrefix.dfn :=
  ⟨fun v ↦ by simp [internalSetProofPrefix.dfn, internalSetProofPrefix]⟩


instance IsInternalSetRuleStep.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetRuleStep via IsInternalSetRuleStep.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetRuleStep.dfn, IsInternalSetRuleStep]⟩

instance IsInternalSetRuleDerivation.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetRuleDerivation via IsInternalSetRuleDerivation.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetRuleDerivation.dfn, IsInternalSetRuleDerivation]⟩

instance InternalSetRuleProvable.defined :
    ℒₛₑₜ-relation₃[V] InternalSetRuleProvable via InternalSetRuleProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetRuleProvable.dfn, InternalSetRuleProvable]⟩

instance InternalSetRuleConsistent.defined :
    ℒₛₑₜ-relation[V] InternalSetRuleConsistent via InternalSetRuleConsistent.dfn :=
  ⟨fun v ↦ by simp [InternalSetRuleConsistent.dfn, InternalSetRuleConsistent]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSequents -/

namespace FFL.FirstOrder.SetTheory
section
/-- Native formulas with no bound variables and internally natural free
names. Open here means that free names are permitted, not quantifier-free. -/
def IsInternalSetOpenFormula {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (p : V) : Prop :=
  IsInternalSetFormula (ω : V) (0 : V) p

def IsInternalSetOpenFormula.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ e, !isEmpty e ∧ !IsInternalSetFormula.dfn (!isω) e p”

/-- A native sequent is an internally finite set of open formula codes.
The finite-set representation makes contraction implicit. -/
def IsInternalSetSequent {V : Type*} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (Γ : V) : Prop :=
  IsFinite Γ ∧ ∀ p ∈ Γ, IsInternalSetOpenFormula p

def IsInternalSetSequent.dfn : Semisentence ℒₛₑₜ 1 := f“Γ.
  !IsFinite.dfn Γ ∧ ∀ p ∈ Γ, !IsInternalSetOpenFormula.dfn p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsInternalSetOpenFormula.definable :
    ℒₛₑₜ-predicate[V] IsInternalSetOpenFormula := by
  unfold IsInternalSetOpenFormula
  zdef

instance IsInternalSetOpenFormula.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetOpenFormula via IsInternalSetOpenFormula.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetOpenFormula.dfn, IsInternalSetOpenFormula, zero_def]⟩

instance IsInternalSetSequent.definable : ℒₛₑₜ-predicate[V] IsInternalSetSequent := by
  unfold IsInternalSetSequent
  zdef

instance IsInternalSetSequent.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSequent via IsInternalSetSequent.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetSequent.dfn, IsInternalSetSequent]⟩

@[simp] theorem isInternalSetSequent_empty : IsInternalSetSequent (∅ : V) :=
  ⟨IsFinite.of_mem_ω zero_mem_ω, fun _ hp ↦ (not_mem_empty hp).elim⟩

theorem IsInternalSetSequent.insert {Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) : IsInternalSetSequent (insert p Γ) := by
  refine ⟨?_, ?_⟩
  · simpa only [insert_def] using (IsFinite.singleton p).union hΓ.1
  · intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact hΓ.2 q hq

theorem IsInternalSetSequent.subset {Γ Δ : V} (hΓ : IsInternalSetSequent Γ)
    (hΔΓ : Δ ⊆ Γ) : IsInternalSetSequent Δ :=
  ⟨IsFinite.of_subset hΓ.1 hΔΓ, fun p hp ↦ hΓ.2 p (hΔΓ p hp)⟩

theorem IsInternalSetSequent.union {Γ Δ : V} (hΓ : IsInternalSetSequent Γ)
    (hΔ : IsInternalSetSequent Δ) : IsInternalSetSequent (Γ ∪ Δ) := by
  refine ⟨hΓ.1.union hΔ.1, ?_⟩
  intro p hp
  exact (mem_union_iff.mp hp).elim (hΓ.2 p) (hΔ.2 p)

/-- Native quotation of an external finite sequent. Only this bridge uses
external finite syntax; the native sequent predicate allows all internally
finite sequents in nonstandard models as well. -/
noncomputable def quoteInternalSetSequent (Γ : Finset (Proposition ℒₛₑₜ)) : V :=
  quoteInternalFiniteSet
    (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
      SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode) Γ

@[simp] theorem mem_quoteInternalSetSequent {Γ : Finset (Proposition ℒₛₑₜ)} {p : V} :
    p ∈ quoteInternalSetSequent (V := V) Γ ↔ ∃ φ ∈ Γ,
      p = SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ :=
  mem_quoteInternalFiniteSet

@[simp] theorem quoteInternalSetSequent_empty :
    quoteInternalSetSequent (∅ : Finset (Proposition ℒₛₑₜ)) = (∅ : V) :=
  quoteInternalFiniteSet_empty _

@[simp] theorem quoteInternalSetSequent_insert (φ : Proposition ℒₛₑₜ)
    (Γ : Finset (Proposition ℒₛₑₜ)) :
    quoteInternalSetSequent (V := V) (insert φ Γ) =
      insert (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode SetSyntaxQuotation.natCode φ) (quoteInternalSetSequent Γ) :=
  quoteInternalFiniteSet_insert _ _ _

theorem quoteInternalSetSequent_union (Γ Δ : Finset (Proposition ℒₛₑₜ)) :
    quoteInternalSetSequent (V := V) (Γ ∪ Δ) =
      quoteInternalSetSequent Γ ∪ quoteInternalSetSequent Δ :=
  quoteInternalFiniteSet_union _ _ _

theorem quoteInternalSetSequent_isSequent (Γ : Finset (Proposition ℒₛₑₜ)) :
    IsInternalSetSequent (quoteInternalSetSequent (V := V) Γ) := by
  refine ⟨quoteInternalFiniteSet_isFinite _ _, ?_⟩
  intro p hp
  obtain ⟨φ, _hφ, rfl⟩ := mem_quoteInternalSetSequent.mp hp
  exact IsInternalSetFormula.quoteFormula SetSyntaxQuotation.natCode
    (fun i ↦ ofNat_mem_ω i) φ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetEvaluationContext -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Term values depend only on the free names permitted by their grammar.
The raw free graphs need not themselves be assignments. -/
theorem IsInternalSetTerm.value_eq_of_free_agree {X n t ε ζ v : V}
    (ht : IsInternalSetTerm X n t)
    (hAgree : ∀ i ∈ X, ε ‘ i = ζ ‘ i) :
    internalSetTermValue ε v t = internalSetTermValue ζ v t := by
  rcases ht.2 with ⟨i,_hi,rfl⟩ | ⟨i,hi,rfl⟩
  · simp only [internalSetTermValue_bvar]
  · simp only [internalSetTermValue_fvar,hAgree i hi]


/-- Enlarging the grammar's free-name context does not change truth when
the raw free graphs agree on the old context. Native definable formula
induction covers arbitrary internal codes and binder depths. -/
theorem internalSetEval_mono_free {A X Y ε ζ n v p : V}
    (hp : IsInternalSetFormula X n p) (hXY : X ⊆ Y)
    (hv : IsInternalAssignment A n v)
    (hAgree : ∀ i ∈ X, ε ‘ i = ζ ‘ i) :
    InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p := by
  have hAll : ∀ v, IsInternalAssignment A n v →
      (InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ v, IsInternalAssignment A n v →
        (InternalSetEval A X ε v p ↔ InternalSetEval A Y ζ v p))
      (by
        apply Language.Definable.all
        apply Language.Definable.imp
        · zdef
        · apply Language.Definable.biconditional
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A) (Language.DefinableFunction.const X)
              (Language.DefinableFunction.const ε) (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2)
          · exact Language.DefinableRel₅.comp (P := InternalSetEval)
              (Language.DefinableFunction.const A) (Language.DefinableFunction.const Y)
              (Language.DefinableFunction.const ζ) (Language.DefinableFunction.projection 0)
              (Language.DefinableFunction.projection 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetEval_rel hv hr ht hu,
        internalSetEval_rel hv hr (ht.mono_free hXY) (hu.mono_free hXY)]
      unfold InternalSetAtomicTruth
      rw [ht.value_eq_of_free_agree hAgree,hu.value_eq_of_free_agree hAgree]
    · intro n r t u _hn hr ht hu v hv
      rw [internalSetEval_nrel hv hr ht hu,
        internalSetEval_nrel hv hr (ht.mono_free hXY) (hu.mono_free hXY)]
      unfold InternalSetAtomicTruth
      rw [ht.value_eq_of_free_agree hAgree,hu.value_eq_of_free_agree hAgree]
    · intro n _hn v hv
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro n _hn v _hv
      simp only [internalSetEval_falsum]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetEval_and hv hp hq,
        internalSetEval_and hv (hp.mono_free hXY) (hq.mono_free hXY),
        ihp v hv,ihq v hv]
    · intro n p q hp hq ihp ihq v hv
      rw [internalSetEval_or hv hp hq,
        internalSetEval_or hv (hp.mono_free hXY) (hq.mono_free hXY),
        ihp v hv,ihq v hv]
    · intro n p _hn hp ih v hv
      rw [internalSetEval_all hv hp,internalSetEval_all hv (hp.mono_free hXY)]
      exact forall_congr' (fun a ↦ forall_congr' (fun ha ↦ ih _ (hv.prepend ha)))
    · intro n p _hn hp ih v hv
      rw [internalSetEval_exs hv hp,internalSetEval_exs hv (hp.mono_free hXY)]
      exact exists_congr (fun a ↦ and_congr_right (fun ha ↦ ih _ (hv.prepend ha)))
  exact hAll v hv
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetLeastFreeBoundConstructors -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The exact least native natural free-name bound of a term. -/
def IsInternalSetTermLeastFreeBound (n t k : V) : Prop :=
  k ∈ (ω : V) ∧ IsInternalSetTerm k n t ∧
    ∀ j ∈ k, ¬ IsInternalSetTerm j n t

/-- One fixed parameter-free definition, with argument order n, t, k. -/
def IsInternalSetTermLeastFreeBound.dfn : Semisentence ℒₛₑₜ 3 := f“n t k.
  k ∈ !isω ∧ !IsInternalSetTerm.dfn k n t ∧
    ∀ j ∈ k, ¬ !IsInternalSetTerm.dfn j n t”

instance IsInternalSetTermLeastFreeBound.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetTermLeastFreeBound via
      IsInternalSetTermLeastFreeBound.dfn :=
  ⟨fun v ↦ by simp [IsInternalSetTermLeastFreeBound.dfn,
    IsInternalSetTermLeastFreeBound]⟩

instance IsInternalSetTermLeastFreeBound.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetTermLeastFreeBound :=
  IsInternalSetTermLeastFreeBound.defined.to_definable

theorem IsInternalSetTermLeastFreeBound.unique {n t k l : V}
    (hk : IsInternalSetTermLeastFreeBound n t k)
    (hl : IsInternalSetTermLeastFreeBound n t l) : k = l := by
  have : IsOrdinal k := IsOrdinal.nat hk.1
  have : IsOrdinal l := IsOrdinal.nat hl.1
  rcases IsOrdinal.mem_trichotomy k l with hkl | hEq | hlk
  · exact (hl.2.2 k hkl hk.2.1).elim
  · exact hEq
  · exact (hk.2.2 l hlk hl.2.1).elim

/-- An exact term bound is below every adequate native natural bound. -/
theorem IsInternalSetTermLeastFreeBound.subset_of_term {n t k j : V}
    (hk : IsInternalSetTermLeastFreeBound n t k)
    (hj : j ∈ (ω : V)) (ht : IsInternalSetTerm j n t) : k ⊆ j := by
  have : IsOrdinal k := IsOrdinal.nat hk.1
  have : IsOrdinal j := IsOrdinal.nat hj
  rcases IsOrdinal.mem_trichotomy k j with hkj | hEq | hjk
  · exact IsOrdinal.subset_iff.mpr (Or.inr hkj)
  · exact hEq ▸ subset_refl k
  · exact (hk.2.2 j hjk ht).elim

private theorem termLeast_bvar {n i : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) :
    IsInternalSetTermLeastFreeBound n (internalSetBvar i) 0 := by
  refine ⟨zero_mem_ω, isInternalSetTerm_bvar_iff.mpr ⟨hn, hi⟩, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

private theorem termLeast_fvar {n i : V}
    (hn : n ∈ (ω : V)) (hi : i ∈ (ω : V)) :
    IsInternalSetTermLeastFreeBound n (internalSetFvar i) (succ i) := by
  refine ⟨ω_succ_closed hi,
    isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_succ_self i⟩, ?_⟩
  intro j hj ht
  have hij := (isInternalSetTerm_fvar_iff.mp ht).2
  rcases mem_succ_iff.mp hj with rfl | hji
  · exact mem_irrefl j hij
  · exact mem_asymm hij hji

@[simp] theorem isInternalSetTermLeastFreeBound_bvar_iff {n i k : V} :
    IsInternalSetTermLeastFreeBound n (internalSetBvar i) k ↔
      n ∈ (ω : V) ∧ i ∈ n ∧ k = 0 := by
  constructor
  · intro hk
    obtain ⟨hn, hi⟩ := isInternalSetTerm_bvar_iff.mp hk.2.1
    exact ⟨hn, hi, hk.unique (termLeast_bvar hn hi)⟩
  · rintro ⟨hn, hi, rfl⟩
    exact termLeast_bvar hn hi

@[simp] theorem isInternalSetTermLeastFreeBound_fvar_iff {n i k : V} :
    IsInternalSetTermLeastFreeBound n (internalSetFvar i) k ↔
      n ∈ (ω : V) ∧ i ∈ (ω : V) ∧ k = succ i := by
  constructor
  · intro hk
    obtain ⟨hn, hi⟩ := isInternalSetTerm_fvar_iff.mp hk.2.1
    have hiω := IsOrdinal.ω.transitive k hk.1 i hi
    exact ⟨hn, hiω, hk.unique (termLeast_fvar hn hiω)⟩
  · rintro ⟨hn, hi, rfl⟩
    exact termLeast_fvar hn hi

/-- Intrinsic constructor characterization; no external standardness is used. -/
theorem isInternalSetTermLeastFreeBound_iff {n t k : V} :
    IsInternalSetTermLeastFreeBound n t k ↔
      n ∈ (ω : V) ∧
        ((∃ i ∈ n, t = internalSetBvar i ∧ k = 0) ∨
          ∃ i ∈ (ω : V), t = internalSetFvar i ∧ k = succ i) := by
  constructor
  · intro hk
    refine ⟨hk.2.1.1, ?_⟩
    rcases hk.2.1.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, rfl,
        (isInternalSetTermLeastFreeBound_bvar_iff.mp hk).2.2⟩
    · obtain ⟨_, hiω, hEq⟩ := isInternalSetTermLeastFreeBound_fvar_iff.mp hk
      exact Or.inr ⟨i, hiω, rfl, hEq⟩
  · rintro ⟨hn, h⟩
    rcases h with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · exact termLeast_bvar hn hi
    · exact termLeast_fvar hn hi

/-- Every native omega-free-name term has exactly one least free bound. -/
theorem IsInternalSetTerm.existsUnique_leastFreeBound {n t : V}
    (ht : IsInternalSetTerm (ω : V) n t) :
    ∃! k, IsInternalSetTermLeastFreeBound n t k := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · have h := termLeast_bvar hn hi
    exact ⟨0, h, fun k hk ↦ hk.unique h⟩
  · have h := termLeast_fvar hn hi
    exact ⟨succ i, h, fun k hk ↦ hk.unique h⟩

/-- Binary union computes the maximum of two native natural bounds. -/
theorem internalSetNatural_union_mem_omega {a b : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) : a ∪ b ∈ (ω : V) := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  rcases IsOrdinal.subset_or_supset a b with hab | hba
  · simpa only [union_eq_iff_left.mpr hab] using hb
  · simpa only [union_eq_iff_right.mpr hba] using ha

private theorem union_bound_minimal {a b j : V}
    (hj : j ∈ a ∪ b) (ha : a ⊆ j) (hb : b ⊆ j) : False := by
  have hUnion : a ∪ b ⊆ j := fun x hx ↦ (mem_union_iff.mp hx).elim (ha x) (hb x)
  exact mem_irrefl j (hUnion j hj)


/-- An exact formula bound is below every adequate native natural bound. -/
theorem IsInternalSetLeastFreeBound.subset_of_formula {n p k j : V}
    (hk : IsInternalSetLeastFreeBound n p k)
    (hj : j ∈ (ω : V)) (hp : IsInternalSetFormula j n p) : k ⊆ j := by
  have : IsOrdinal k := IsOrdinal.nat hk.1
  have : IsOrdinal j := IsOrdinal.nat hj
  rcases IsOrdinal.mem_trichotomy k j with hkj | hEq | hjk
  · exact IsOrdinal.subset_iff.mpr (Or.inr hkj)
  · exact hEq ▸ subset_refl k
  · exact (hk.2.2 j hjk hp).elim

theorem IsInternalSetLeastFreeBound.rel {n r t u a b : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTermLeastFreeBound n t a)
    (hu : IsInternalSetTermLeastFreeBound n u b) :
    IsInternalSetLeastFreeBound n (internalSetRel r t u) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega ht.1 hu.1
  refine ⟨hab, isInternalSetFormula_rel_iff.mpr
    ⟨ht.2.1.1, hr, ht.2.1.mono_free (subset_union_left a b),
      hu.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨_, _, hjt, hju⟩ := isInternalSetFormula_rel_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (ht.subset_of_term hjω hjt) (hu.subset_of_term hjω hju)

theorem IsInternalSetLeastFreeBound.nrel {n r t u a b : V}
    (hr : r ∈ (2 : V)) (ht : IsInternalSetTermLeastFreeBound n t a)
    (hu : IsInternalSetTermLeastFreeBound n u b) :
    IsInternalSetLeastFreeBound n (internalSetNRel r t u) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega ht.1 hu.1
  refine ⟨hab, isInternalSetFormula_nrel_iff.mpr
    ⟨ht.2.1.1, hr, ht.2.1.mono_free (subset_union_left a b),
      hu.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨_, _, hjt, hju⟩ := isInternalSetFormula_nrel_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (ht.subset_of_term hjω hjt) (hu.subset_of_term hjω hju)

theorem IsInternalSetLeastFreeBound.verum {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetLeastFreeBound n internalSetVerum 0 := by
  refine ⟨zero_mem_ω, isInternalSetFormula_verum_iff.mpr hn, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

theorem IsInternalSetLeastFreeBound.falsum {n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetLeastFreeBound n internalSetFalsum 0 := by
  refine ⟨zero_mem_ω, isInternalSetFormula_falsum_iff.mpr hn, ?_⟩
  intro j hj
  simp only [zero_def, not_mem_empty] at hj

theorem IsInternalSetLeastFreeBound.and {n p q a b : V}
    (hp : IsInternalSetLeastFreeBound n p a)
    (hq : IsInternalSetLeastFreeBound n q b) :
    IsInternalSetLeastFreeBound n (internalSetAnd p q) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega hp.1 hq.1
  refine ⟨hab, isInternalSetFormula_and_iff.mpr
    ⟨hp.2.1.mono_free (subset_union_left a b),
      hq.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨hjp, hjq⟩ := isInternalSetFormula_and_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (hp.subset_of_formula hjω hjp) (hq.subset_of_formula hjω hjq)

theorem IsInternalSetLeastFreeBound.or {n p q a b : V}
    (hp : IsInternalSetLeastFreeBound n p a)
    (hq : IsInternalSetLeastFreeBound n q b) :
    IsInternalSetLeastFreeBound n (internalSetOr p q) (a ∪ b) := by
  have hab := internalSetNatural_union_mem_omega hp.1 hq.1
  refine ⟨hab, isInternalSetFormula_or_iff.mpr
    ⟨hp.2.1.mono_free (subset_union_left a b),
      hq.2.1.mono_free (subset_union_right a b)⟩, ?_⟩
  intro j hj hjForm
  obtain ⟨hjp, hjq⟩ := isInternalSetFormula_or_iff.mp hjForm
  have hjω := IsOrdinal.ω.transitive (a ∪ b) hab j hj
  exact union_bound_minimal hj (hp.subset_of_formula hjω hjp) (hq.subset_of_formula hjω hjq)

theorem IsInternalSetLeastFreeBound.all {n p k : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetLeastFreeBound (succ n) p k) :
    IsInternalSetLeastFreeBound n (internalSetAll p) k := by
  refine ⟨hp.1, isInternalSetFormula_all_iff.mpr ⟨hn, hp.2.1⟩, ?_⟩
  intro j hj hjForm
  exact hp.2.2 j hj (isInternalSetFormula_all_iff.mp hjForm).2

theorem IsInternalSetLeastFreeBound.exs {n p k : V} (hn : n ∈ (ω : V))
    (hp : IsInternalSetLeastFreeBound (succ n) p k) :
    IsInternalSetLeastFreeBound n (internalSetExs p) k := by
  refine ⟨hp.1, isInternalSetFormula_exs_iff.mpr ⟨hn, hp.2.1⟩, ?_⟩
  intro j hj hjForm
  exact hp.2.2 j hj (isInternalSetFormula_exs_iff.mp hjForm).2

@[simp] theorem isInternalSetLeastFreeBound_verum_iff {n k : V} :
    IsInternalSetLeastFreeBound n internalSetVerum k ↔ n ∈ (ω : V) ∧ k = 0 := by
  constructor
  · intro hk
    have hn := isInternalSetFormula_verum_iff.mp hk.2.1
    exact ⟨hn, hk.unique (IsInternalSetLeastFreeBound.verum hn)⟩
  · rintro ⟨hn, rfl⟩
    exact IsInternalSetLeastFreeBound.verum hn

@[simp] theorem isInternalSetLeastFreeBound_falsum_iff {n k : V} :
    IsInternalSetLeastFreeBound n internalSetFalsum k ↔ n ∈ (ω : V) ∧ k = 0 := by
  constructor
  · intro hk
    have hn := isInternalSetFormula_falsum_iff.mp hk.2.1
    exact ⟨hn, hk.unique (IsInternalSetLeastFreeBound.falsum hn)⟩
  · rintro ⟨hn, rfl⟩
    exact IsInternalSetLeastFreeBound.falsum hn

@[simp] theorem isInternalSetLeastFreeBound_all_iff {n p k : V} :
    IsInternalSetLeastFreeBound n (internalSetAll p) k ↔
      n ∈ (ω : V) ∧ IsInternalSetLeastFreeBound (succ n) p k := by
  constructor
  · intro hk
    obtain ⟨hn, hp⟩ := isInternalSetFormula_all_iff.mp hk.2.1
    refine ⟨hn, hk.1, hp, ?_⟩
    intro j hj hjp
    exact hk.2.2 j hj (isInternalSetFormula_all_iff.mpr ⟨hn, hjp⟩)
  · rintro ⟨hn, hp⟩
    exact IsInternalSetLeastFreeBound.all hn hp

@[simp] theorem isInternalSetLeastFreeBound_exs_iff {n p k : V} :
    IsInternalSetLeastFreeBound n (internalSetExs p) k ↔
      n ∈ (ω : V) ∧ IsInternalSetLeastFreeBound (succ n) p k := by
  constructor
  · intro hk
    obtain ⟨hn, hp⟩ := isInternalSetFormula_exs_iff.mp hk.2.1
    refine ⟨hn, hk.1, hp, ?_⟩
    intro j hj hjp
    exact hk.2.2 j hj (isInternalSetFormula_exs_iff.mpr ⟨hn, hjp⟩)
  · rintro ⟨hn, hp⟩
    exact IsInternalSetLeastFreeBound.exs hn hp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetProofPrefixBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A label occurs strictly before i exactly when some actual row with
first component in i has that label. No functionhood is assumed. -/
def boundedInternalSetProofPrefixMemGraph (y d i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex i (boundedPairMemGraph (Rew.bShift d) #0 (Rew.bShift y))

theorem boundedInternalSetProofPrefixMemGraph_membershipBounded
    (y d i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixMemGraph y d i) :=
  .bex i (boundedPairMemGraph_membershipBounded _ _ _)

/-- Intrinsic pair bounds check both inclusions of the whole strict
prefix range. Junk rows are ignored, as in the original restriction. -/
def boundedInternalSetProofPrefixGraph (H d i : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall H (boundedInternalSetProofPrefixMemGraph #0 (Rew.bShift d) (Rew.bShift i)) ⋏
    membershipBall d (membershipBall #0 (membershipBall #0
      (boundedInternalSetProofPrefixMemGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift d)))
          (Rew.bShift (Rew.bShift (Rew.bShift i))) 🡒
        Semiformula.rel Language.Set.Rel.mem ![#0,Rew.bShift (Rew.bShift (Rew.bShift H))])))

theorem boundedInternalSetProofPrefixGraph_membershipBounded
    (H d i : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixGraph H d i) :=
  .and (.ball H (boundedInternalSetProofPrefixMemGraph_membershipBounded _ _ _))
    (.ball d (.ball #0 (.ball #0
      ((boundedInternalSetProofPrefixMemGraph_membershipBounded _ _ _).imp (.rel _ _)))))

/-- Fixed output-first graph H,d,i. Unlike a successor-prefix checker,
the row at i itself is not included unless its label occurred earlier. -/
def boundedInternalSetProofPrefix : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetProofPrefixGraph #0 #1 #2

theorem boundedInternalSetProofPrefix_membershipBounded :
    IsMembershipBounded boundedInternalSetProofPrefix :=
  boundedInternalSetProofPrefixGraph_membershipBounded _ _ _

/-- Optional shared-container form, useful when checking many steps in
one finite proof. The exact graph itself needs no auxiliary witnesses. -/
def boundedInternalSetProofPrefixSupportGraph (H d i C : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  Semiformula.rel Language.Set.Rel.mem ![H,C] ⋏ boundedInternalSetProofPrefixGraph H d i

theorem boundedInternalSetProofPrefixSupportGraph_membershipBounded
    (H d i C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetProofPrefixSupportGraph H d i C) :=
  .and (.rel _ _) (boundedInternalSetProofPrefixGraph_membershipBounded _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetProofPrefixMemGraph_iff
    (y d i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetProofPrefixMemGraph y d i) ↔
      y.val e ε ∈ range ((d.val e ε) ↾ (i.val e ε)) := by
  have hRaw : Semiformula.Eval e ε (boundedInternalSetProofPrefixMemGraph y d i) ↔
      ∃ j ∈ i.val e ε, ⟨j,y.val e ε⟩ₖ ∈ d.val e ε := by
    simp [boundedInternalSetProofPrefixMemGraph]
  rw [hRaw,mem_range_iff]
  simp only [kpair_mem_restrict_iff]
  exact ⟨fun ⟨j,hj,hjy⟩ ↦ ⟨j,hjy,hj⟩,fun ⟨j,hjy,hj⟩ ↦ ⟨j,hj,hjy⟩⟩

theorem eval_boundedInternalSetProofPrefixGraph_iff
    (H d i : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetProofPrefixGraph H d i) ↔
      H.val e ε = range ((d.val e ε) ↾ (i.val e ε)) := by
  have hRaw : Semiformula.Eval e ε (boundedInternalSetProofPrefixGraph H d i) ↔
      (∀ y ∈ H.val e ε, y ∈ range ((d.val e ε) ↾ (i.val e ε))) ∧
        (∀ p ∈ d.val e ε, ∀ v ∈ p, ∀ y ∈ v,
          y ∈ range ((d.val e ε) ↾ (i.val e ε)) → y ∈ H.val e ε) := by
    simp only [boundedInternalSetProofPrefixGraph, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_imply, eval_membershipBall,
      eval_boundedInternalSetProofPrefixMemGraph_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.arrow_eq]
    change ((∀ y ∈ H.val e ε, y ∈ range (((Rew.bShift d).val (y :> e) ε) ↾
          ((Rew.bShift i).val (y :> e) ε))) ∧
      (∀ p ∈ d.val e ε, ∀ v ∈ p, ∀ y ∈ v,
        y ∈ range (((Rew.bShift (Rew.bShift (Rew.bShift d))).val (y :> v :> p :> e) ε) ↾
          ((Rew.bShift (Rew.bShift (Rew.bShift i))).val (y :> v :> p :> e) ε)) →
        y ∈ (Rew.bShift (Rew.bShift (Rew.bShift H))).val (y :> v :> p :> e) ε)) ↔ _
    simp only [Semiterm.val_bShift]
  rw [hRaw]
  constructor
  · rintro ⟨hLeft,hRight⟩
    apply mem_ext_iff.mpr
    intro y
    constructor
    · exact hLeft y
    · intro hy
      obtain ⟨j,hjy⟩ := mem_range_iff.mp hy
      have hjd := (kpair_mem_restrict_iff.mp hjy).1
      obtain ⟨v,hv,hyv⟩ := mem_sUnion_iff.mp (mem_sUnion_sUnion_of_kpair_mem_right hjd)
      obtain ⟨p,hp,hvp⟩ := mem_sUnion_iff.mp hv
      exact hRight p hp v hvp y hyv hy
  · intro hEq
    rw [hEq]
    exact ⟨fun _ hy ↦ hy,fun _ _ _ _ _ _ hy ↦ hy⟩

@[simp] theorem eval_boundedInternalSetProofPrefix_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetProofPrefix ↔ e 0 = range ((e 1) ↾ (e 2)) :=
  eval_boundedInternalSetProofPrefixGraph_iff #0 #1 #2 e Empty.elim

theorem eval_boundedInternalSetProofPrefixSupportGraph_iff
    (H d i C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetProofPrefixSupportGraph H d i C) ↔
      H.val e ε ∈ C.val e ε ∧
        H.val e ε = range ((d.val e ε) ↾ (i.val e ε)) := by
  simp only [boundedInternalSetProofPrefixSupportGraph, LogicalConnective.HomClass.map_and,
    eval_boundedInternalSetProofPrefixGraph_iff, LogicalConnective.Prop.and_eq]
  rfl

theorem boundedInternalSetProofPrefixSupportGraph_mono_support {H d i C E : V}
    (hCE : C ⊆ E)
    (h : V ⊧/![H, d, i, C] (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3)) :
    V ⊧/![H, d, i, E] (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3) := by
  have hSem := (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mp h
  apply (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mpr
  exact ⟨hCE _ hSem.1,hSem.2⟩

theorem eval_boundedInternalSetProofPrefix_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetProofPrefix ↔ V ⊧/e internalSetProofPrefix.dfn := by
  simp [internalSetProofPrefix.dfn]

instance boundedInternalSetProofPrefix.defined :
    ℒₛₑₜ-function₂[V] internalSetProofPrefix via boundedInternalSetProofPrefix :=
  ⟨eval_boundedInternalSetProofPrefix_iff⟩

theorem internalSetProofPrefix_subset_range (d i : V) : internalSetProofPrefix d i ⊆ range d := by
  intro y hy
  obtain ⟨j,hjy⟩ := mem_range_iff.mp hy
  exact mem_range_iff.mpr ⟨j,(kpair_mem_restrict_iff.mp hjy).1⟩


/-- An HF raw relation has HF strict prefix ranges at every raw index.
No natural-index, functionhood, sequent or proof-validity premise occurs. -/
theorem internalSetProofPrefix_mem_cumulativeHierarchy_omega {d : V}
    (hd : d ∈ cumulativeHierarchy (ω : V)) (i : V) :
    internalSetProofPrefix d i ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.mem_cumulativeHierarchy_of_subset
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hd) (internalSetProofPrefix_subset_range d i)

/-- One explicit HF container works for all raw prefix indices at once. -/
theorem exists_hf_boundedInternalSetProofPrefixSupportGraph {d : V}
    (hd : d ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∀ i : V,
      V ⊧/![internalSetProofPrefix d i,d,i,C]
        (boundedInternalSetProofPrefixSupportGraph #0 #1 #2 #3) := by
  refine ⟨℘ (range d),isLimitOrdinal_omega.power_mem_cumulativeHierarchy
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hd),?_⟩
  intro i
  apply (eval_boundedInternalSetProofPrefixSupportGraph_iff #0 #1 #2 #3 _ Empty.elim).mpr
  exact ⟨mem_power_iff.mpr (internalSetProofPrefix_subset_range d i),rfl⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSequentSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evaluation of a syntactic formula under a native omega assignment.
The finite bound context is empty, but free names range over omega. -/
def InternalSetOpenEval (A ε p : V) : Prop :=
  InternalSetEval A (ω : V) ε (∅ : V) p

instance InternalSetOpenEval.definable : ℒₛₑₜ-relation₃[V] InternalSetOpenEval := by
  unfold InternalSetOpenEval InternalSetEval
  exact Language.DefinableRel.comp (P := Membership.mem)
    (Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const ω)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const ∅)

/-- A sequent is interpreted disjunctively. -/
def InternalSetSequentEval (A ε Γ : V) : Prop :=
  ∃ p ∈ Γ, InternalSetOpenEval A ε p

instance InternalSetSequentEval.definable : ℒₛₑₜ-relation₃[V] InternalSetSequentEval := by
  unfold InternalSetSequentEval
  apply Language.Definable.exs
  apply Language.Definable.and
  · zdef
  · exact Language.DefinableRel₃.comp (P := InternalSetOpenEval)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction.projection 0)

/-- Validity quantifies over native assignments, including nonstandard
indices. No external function space is substituted for the native one. -/
def InternalSetSequentValid (A Γ : V) : Prop :=
  ∀ ε ∈ A ^ (ω : V), InternalSetSequentEval A ε Γ

instance InternalSetSequentValid.definable : ℒₛₑₜ-relation[V] InternalSetSequentValid := by
  unfold InternalSetSequentValid
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · exact Language.DefinableRel₃.comp (P := InternalSetSequentEval)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 2)

def InternalSetOpenModelsTheory (A T : V) : Prop :=
  ∀ p ∈ T, ∀ ε ∈ A ^ (ω : V), InternalSetOpenEval A ε p

instance InternalSetOpenModelsTheory.definable :
    ℒₛₑₜ-relation[V] InternalSetOpenModelsTheory := by
  unfold InternalSetOpenModelsTheory
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  · apply Language.Definable.all
    apply Language.Definable.imp
    · zdef
    · exact Language.DefinableRel₃.comp (P := InternalSetOpenEval)
        (Language.DefinableFunction.projection 2) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.projection 1)

@[simp] theorem internalSetOpenEval_neg {A ε p : V}
    (hp : IsInternalSetOpenFormula p) :
    InternalSetOpenEval A ε (internalSetNeg p) ↔ ¬ InternalSetOpenEval A ε p :=
  internalSetEval_neg (IsInternalAssignment.empty A) hp

@[simp] theorem internalSetSequentEval_insert {A ε p Γ : V} :
    InternalSetSequentEval A ε (insert p Γ) ↔
      InternalSetOpenEval A ε p ∨ InternalSetSequentEval A ε Γ := by
  simp [InternalSetSequentEval]

@[simp] theorem internalSetSequentEval_empty (A ε : V) :
    ¬ InternalSetSequentEval A ε (∅ : V) := by
  simp [InternalSetSequentEval]

theorem InternalSetSequentEval.mono {A ε Γ Δ : V}
    (h : InternalSetSequentEval A ε Γ) (hΓΔ : Γ ⊆ Δ) :
    InternalSetSequentEval A ε Δ := by
  obtain ⟨p, hp, ht⟩ := h
  exact ⟨p, hΓΔ _ hp, ht⟩

theorem InternalSetSequentValid.mono {A Γ Δ : V}
    (h : InternalSetSequentValid A Γ) (hΓΔ : Γ ⊆ Δ) :
    InternalSetSequentValid A Δ :=
  fun ε hε ↦ (h ε hε).mono hΓΔ

theorem InternalSetSequentValid.axiom {A T Γ p : V}
    (hT : InternalSetOpenModelsTheory A T) (hpT : p ∈ T) (hpΓ : p ∈ Γ) :
    InternalSetSequentValid A Γ :=
  fun ε hε ↦ ⟨p, hpΓ, hT p hpT ε hε⟩

theorem InternalSetSequentValid.closed {A Γ p : V}
    (hp : IsInternalSetOpenFormula p) (hpΓ : p ∈ Γ)
    (hnΓ : internalSetNeg p ∈ Γ) : InternalSetSequentValid A Γ := by
  classical
  intro ε _hε
  by_cases ht : InternalSetOpenEval A ε p
  · exact ⟨p, hpΓ, ht⟩
  · exact ⟨internalSetNeg p, hnΓ, (internalSetOpenEval_neg hp).mpr ht⟩

theorem InternalSetSequentValid.verum {A Γ : V}
    (hΓ : (internalSetVerum : V) ∈ Γ) : InternalSetSequentValid A Γ :=
  fun _ε _hε ↦ ⟨internalSetVerum, hΓ,
    internalSetEval_verum (IsInternalAssignment.empty A)⟩

theorem InternalSetSequentValid.and_rule {A Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hpqΓ : internalSetAnd p q ∈ Γ)
    (hP : InternalSetSequentValid A (insert p Γ))
    (hQ : InternalSetSequentValid A (insert q Γ)) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases hΓ : InternalSetSequentEval A ε Γ
  · exact hΓ
  · have htP := (internalSetSequentEval_insert.mp (hP ε hε)).resolve_right hΓ
    have htQ := (internalSetSequentEval_insert.mp (hQ ε hε)).resolve_right hΓ
    exact ⟨internalSetAnd p q, hpqΓ,
      (internalSetEval_and (IsInternalAssignment.empty A) hp hq).mpr ⟨htP, htQ⟩⟩

theorem InternalSetSequentValid.or_rule {A Γ p q : V}
    (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hpqΓ : internalSetOr p q ∈ Γ)
    (hPQ : InternalSetSequentValid A (insert p (insert q Γ))) :
    InternalSetSequentValid A Γ := by
  intro ε hε
  have ht := internalSetSequentEval_insert.mp (hPQ ε hε)
  rcases ht with htP | ht
  · exact ⟨internalSetOr p q, hpqΓ,
      (internalSetEval_or (IsInternalAssignment.empty A) hp hq).mpr (Or.inl htP)⟩
  · rcases internalSetSequentEval_insert.mp ht with htQ | hΓ
    · exact ⟨internalSetOr p q, hpqΓ,
        (internalSetEval_or (IsInternalAssignment.empty A) hp hq).mpr (Or.inr htQ)⟩
    · exact hΓ

theorem InternalSetSequentValid.cut {A Γ p : V}
    (hp : IsInternalSetOpenFormula p)
    (hP : InternalSetSequentValid A (insert p Γ))
    (hN : InternalSetSequentValid A (insert (internalSetNeg p) Γ)) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases hΓ : InternalSetSequentEval A ε Γ
  · exact hΓ
  · have ht := (internalSetSequentEval_insert.mp (hP ε hε)).resolve_right hΓ
    have hn := (internalSetSequentEval_insert.mp (hN ε hε)).resolve_right hΓ
    exact ((internalSetOpenEval_neg hp).mp hn ht).elim

/-- A nonempty carrier supplies a constant native omega assignment, so
the empty sequent is not valid. This uses no choice principle. -/
theorem not_internalSetSequentValid_empty {A : V} (hA : IsNonempty A) :
    ¬ InternalSetSequentValid A (∅ : V) := by
  obtain ⟨a, ha⟩ := hA
  have hε := graphOfDefinable_mem_function (X := (ω : V)) (Y := A)
    (F := fun _ ↦ a) (by zdef) (fun _ _ ↦ ha)
  intro h
  exact internalSetSequentEval_empty A _ (h _ hε)
end
end FFL.FirstOrder.SetTheory
