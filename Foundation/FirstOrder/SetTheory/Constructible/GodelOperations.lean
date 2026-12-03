module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.FunctionSet
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Mathlib.Tactic.FinCases

/-!
# Gödel Operations and Bounded Comprehension

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### GodelOperations -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The membership relation restricted to the supplied two carriers. -/
noncomputable def membershipRestriction (A B : V) : V :=
  {p ∈ A ×ˢ B ; ∃ x y, p = ⟨x, y⟩ₖ ∧ x ∈ y}

theorem mem_membershipRestriction_iff {A B p : V} :
    p ∈ membershipRestriction A B ↔
      ∃ x ∈ A, ∃ y ∈ B, x ∈ y ∧ p = ⟨x, y⟩ₖ := by
  constructor
  · intro hp
    obtain ⟨hp, h⟩ := mem_sep_iff.mp hp
    obtain ⟨x, y, rfl, hxy⟩ := h
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp hp
    exact ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, x, y, rfl, hxy⟩

@[simp] theorem kpair_mem_membershipRestriction_iff {A B x y : V} :
    ⟨x, y⟩ₖ ∈ membershipRestriction A B ↔ x ∈ A ∧ y ∈ B ∧ x ∈ y := by
  simp only [mem_membershipRestriction_iff, kpair_iff]
  constructor
  · rintro ⟨u, hu, v, hv, huv, hx, hy⟩
    subst u; subst v
    exact ⟨hu, hv, huv⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨x, hx, y, hy, hxy, rfl, rfl⟩

def membershipRestriction.dfn : Semisentence ℒₛₑₜ 3 :=
  f“R A B. ∀ p, p ∈ R ↔ ∃ x ∈ A, ∃ y ∈ B, x ∈ y ∧ p = !kpair.dfn x y”

instance membershipRestriction.defined :
    ℒₛₑₜ-function₂[V] membershipRestriction via membershipRestriction.dfn :=
  ⟨fun v ↦ by
    simp [membershipRestriction.dfn]
    simp [mem_ext_iff, mem_membershipRestriction_iff]⟩

instance membershipRestriction.definable : ℒₛₑₜ-function₂[V] membershipRestriction :=
  membershipRestriction.defined.to_definable

theorem membershipRestriction_subset_prod (A B : V) :
    membershipRestriction A B ⊆ A ×ˢ B := sep_subset

@[simp] theorem membershipRestriction_empty_left (B : V) :
    membershipRestriction (∅ : V) B = ∅ := by
  ext p; simp [mem_membershipRestriction_iff]

@[simp] theorem membershipRestriction_empty_right (A : V) :
    membershipRestriction A (∅ : V) = ∅ := by
  ext p; simp [mem_membershipRestriction_iff]

/-- A cycle of the coordinates of *left-nested* triples:
`((x, y), z) ↦ ((z, x), y)`. Nontriple rows are discarded. -/
noncomputable def tripleCycle (R : V) : V :=
  {p ∈ (range R ×ˢ domain (domain R)) ×ˢ range (domain R) ;
    ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R ∧ p = ⟨⟨z, x⟩ₖ, y⟩ₖ}

/-- An adjacent transposition of left-nested triples:
`((x, y), z) ↦ ((x, z), y)`. Together with `tripleCycle` this
generates all coordinate permutations; two cycles alone would not. -/
noncomputable def tripleSwap (R : V) : V :=
  {p ∈ (domain (domain R) ×ˢ range R) ×ˢ range (domain R) ;
    ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R ∧ p = ⟨⟨x, z⟩ₖ, y⟩ₖ}

theorem mem_tripleCycle_iff {R p : V} :
    p ∈ tripleCycle R ↔
      ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R ∧ p = ⟨⟨z, x⟩ₖ, y⟩ₖ := by
  constructor
  · intro hp
    exact (mem_sep_iff.mp hp).2
  · rintro ⟨x, y, z, h, rfl⟩
    have hxy := mem_domain_of_kpair_mem h
    have hx := mem_domain_of_kpair_mem hxy
    have hy := mem_range_of_kpair_mem hxy
    have hz := mem_range_of_kpair_mem h
    exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hz, hx⟩, hy⟩, x, y, z, h, rfl⟩

theorem mem_tripleSwap_iff {R p : V} :
    p ∈ tripleSwap R ↔
      ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R ∧ p = ⟨⟨x, z⟩ₖ, y⟩ₖ := by
  constructor
  · intro hp
    exact (mem_sep_iff.mp hp).2
  · rintro ⟨x, y, z, h, rfl⟩
    have hxy := mem_domain_of_kpair_mem h
    have hx := mem_domain_of_kpair_mem hxy
    have hy := mem_range_of_kpair_mem hxy
    have hz := mem_range_of_kpair_mem h
    exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hz⟩, hy⟩, x, y, z, h, rfl⟩

@[simp] theorem ktriple_mem_tripleCycle_iff {R x y z : V} :
    ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ tripleCycle R ↔ ⟨⟨y, z⟩ₖ, x⟩ₖ ∈ R := by
  simp only [mem_tripleCycle_iff, kpair_iff]
  constructor
  · rintro ⟨u, v, w, h, ⟨hx, hy⟩, hz⟩
    subst u; subst v; subst w
    exact h
  · intro h
    exact ⟨y, z, x, h, ⟨rfl, rfl⟩, rfl⟩

@[simp] theorem ktriple_mem_tripleSwap_iff {R x y z : V} :
    ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ tripleSwap R ↔ ⟨⟨x, z⟩ₖ, y⟩ₖ ∈ R := by
  simp only [mem_tripleSwap_iff, kpair_iff]
  constructor
  · rintro ⟨u, v, w, h, ⟨hx, hy⟩, hz⟩
    subst u; subst v; subst w
    exact h
  · intro h
    exact ⟨x, z, y, h, ⟨rfl, rfl⟩, rfl⟩

def tripleCycle.dfn : Semisentence ℒₛₑₜ 2 :=
  f“S R. ∀ p, p ∈ S ↔ ∃ x y z,
    !kpair.dfn (!kpair.dfn x y) z ∈ R ∧ p = !kpair.dfn (!kpair.dfn z x) y”

def tripleSwap.dfn : Semisentence ℒₛₑₜ 2 :=
  f“S R. ∀ p, p ∈ S ↔ ∃ x y z,
    !kpair.dfn (!kpair.dfn x y) z ∈ R ∧ p = !kpair.dfn (!kpair.dfn x z) y”

instance tripleCycle.defined : ℒₛₑₜ-function₁[V] tripleCycle via tripleCycle.dfn :=
  ⟨fun v ↦ by
    simp [tripleCycle.dfn]
    simp [mem_ext_iff, mem_tripleCycle_iff]⟩

instance tripleSwap.defined : ℒₛₑₜ-function₁[V] tripleSwap via tripleSwap.dfn :=
  ⟨fun v ↦ by
    simp [tripleSwap.dfn]
    simp [mem_ext_iff, mem_tripleSwap_iff]⟩

instance tripleCycle.definable : ℒₛₑₜ-function₁[V] tripleCycle :=
  tripleCycle.defined.to_definable

instance tripleSwap.definable : ℒₛₑₜ-function₁[V] tripleSwap :=
  tripleSwap.defined.to_definable

@[simp] theorem tripleCycle_empty : tripleCycle (∅ : V) = ∅ := by
  ext p; simp [mem_tripleCycle_iff]

@[simp] theorem tripleSwap_empty : tripleSwap (∅ : V) = ∅ := by
  ext p; simp [mem_tripleSwap_iff]

theorem tripleCycle_mono {R S : V} (hRS : R ⊆ S) :
    tripleCycle R ⊆ tripleCycle S := by
  intro p hp
  obtain ⟨x, y, z, h, rfl⟩ := mem_tripleCycle_iff.mp hp
  exact mem_tripleCycle_iff.mpr ⟨x, y, z, hRS _ h, rfl⟩

theorem tripleSwap_mono {R S : V} (hRS : R ⊆ S) :
    tripleSwap R ⊆ tripleSwap S := by
  intro p hp
  obtain ⟨x, y, z, h, rfl⟩ := mem_tripleSwap_iff.mp hp
  exact mem_tripleSwap_iff.mpr ⟨x, y, z, hRS _ h, rfl⟩

theorem inverse_mono {R S : V} (hRS : R ⊆ S) :
    inverse R ⊆ inverse S := by
  intro p hp
  obtain ⟨x, y, h, rfl⟩ := mem_inverse_iff.mp hp
  exact mem_inverse_iff.mpr ⟨x, y, hRS _ h, rfl⟩

theorem tripleCycle_prod (A B C : V) :
    tripleCycle ((A ×ˢ B) ×ˢ C) = (C ×ˢ A) ×ˢ B := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, y, z, h, rfl⟩ := mem_tripleCycle_iff.mp hp
    obtain ⟨hxy, hz⟩ := kpair_mem_iff.mp h
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp hxy
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hz, hx⟩, hy⟩
  · intro hp
    obtain ⟨q, hq, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z, hz, x, hx, rfl⟩ := mem_prod_iff.mp hq
    exact mem_tripleCycle_iff.mpr
      ⟨x, y, z, kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, hz⟩, rfl⟩

theorem tripleSwap_prod (A B C : V) :
    tripleSwap ((A ×ˢ B) ×ˢ C) = (A ×ˢ C) ×ˢ B := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, y, z, h, rfl⟩ := mem_tripleSwap_iff.mp hp
    obtain ⟨hxy, hz⟩ := kpair_mem_iff.mp h
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp hxy
    exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hz⟩, hy⟩
  · intro hp
    obtain ⟨q, hq, y, hy, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨x, hx, z, hz, rfl⟩ := mem_prod_iff.mp hq
    exact mem_tripleSwap_iff.mpr
      ⟨x, y, z, kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, hz⟩, rfl⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPairFunctionCertificate -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def godelDoubletonFunctionCertificate (ξ : Type*) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 1)) :=
  (godelDoubletonPresentation ξ).certificate

/-- Kuratowski pairing is composed from genuine doubleton eliminators,
not from existentially quantified intermediate graph witnesses. -/
noncomputable def godelKPairFunctionCertificate (ξ : Type*) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 2 → V ↦ ⟨v 0, v 1⟩ₖ) := by
  let C := godelDoubletonFunctionCertificate (V := V) ξ
  let S : MembershipBoundedFunctionCertificate ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 0)) :=
    C.comp (G := fun _ (v : Fin 2 → V) ↦ v 0)
      (fun _ ↦ MembershipBoundedFunctionCertificate.projection ξ 0)
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![(fun v ↦ doubleton (v 0) (v 0)), (fun v ↦ doubleton (v 0) (v 1))]
  let D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i) :=
    Fin.cases S (fun j ↦ Fin.cases C (fun k ↦ Fin.elim0 k) j)
  apply (C.comp D).congr
  intro v
  change doubleton (doubleton (v 0) (v 0)) (doubleton (v 0) (v 1)) = ⟨v 0, v 1⟩ₖ
  unfold kpair
  rw [pair_eq_doubleton, pair_eq_doubleton]
  rfl

end
end FFL.FirstOrder.SetTheory

/-! ### GodelExpression -/

namespace FFL.FirstOrder.SetTheory
section

/-- Finite expressions in exactly the ten Gödel operations, with any
external type of input labels. There are no implicit set constants. -/
inductive GodelExpr (ι : Type*) : Type _
  | var : ι → GodelExpr ι
  | doubleton : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | prod : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | membershipRestriction : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | diff : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | inter : GodelExpr ι → GodelExpr ι → GodelExpr ι
  | sUnion : GodelExpr ι → GodelExpr ι
  | domain : GodelExpr ι → GodelExpr ι
  | inverse : GodelExpr ι → GodelExpr ι
  | tripleCycle : GodelExpr ι → GodelExpr ι
  | tripleSwap : GodelExpr ι → GodelExpr ι

namespace GodelExpr

variable {ι κ η : Type*}

/-- Simultaneous replacement of input variables by finite expressions. -/
def subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) : GodelExpr κ :=
  match E with
  | .var i => σ i
  | .doubleton E F => .doubleton (E.subst σ) (F.subst σ)
  | .prod E F => .prod (E.subst σ) (F.subst σ)
  | .membershipRestriction E F => .membershipRestriction (E.subst σ) (F.subst σ)
  | .diff E F => .diff (E.subst σ) (F.subst σ)
  | .inter E F => .inter (E.subst σ) (F.subst σ)
  | .sUnion E => .sUnion (E.subst σ)
  | .domain E => .domain (E.subst σ)
  | .inverse E => .inverse (E.subst σ)
  | .tripleCycle E => .tripleCycle (E.subst σ)
  | .tripleSwap E => .tripleSwap (E.subst σ)

/-- Relabeling inputs is the variable-only case of substitution. -/
def rename (E : GodelExpr ι) (f : ι → κ) : GodelExpr κ :=
  E.subst (fun i ↦ .var (f i))

@[simp] theorem subst_var (E : GodelExpr ι) : E.subst .var = E := by
  induction E <;> simp_all [subst]

theorem subst_subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) (τ : κ → GodelExpr η) :
    (E.subst σ).subst τ = E.subst (fun i ↦ (σ i).subst τ) := by
  induction E <;> simp_all [subst]

@[simp] theorem rename_id (E : GodelExpr ι) : E.rename id = E := subst_var E

theorem rename_rename (E : GodelExpr ι) (f : ι → κ) (g : κ → η) :
    (E.rename f).rename g = E.rename (g ∘ f) := by
  simp only [rename, subst_subst, subst, Function.comp_apply]

def singleton (E : GodelExpr ι) : GodelExpr ι := .doubleton E E
def binaryUnion (E F : GodelExpr ι) : GodelExpr ι := .sUnion (.doubleton E F)
def kpair (E F : GodelExpr ι) : GodelExpr ι := .doubleton E.singleton (.doubleton E F)
def range (E : GodelExpr ι) : GodelExpr ι := .domain (.inverse E)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evaluation uses the existing set operations unchanged. -/
noncomputable def eval (E : GodelExpr ι) (v : ι → V) : V :=
  match E with
  | .var i => v i
  | .doubleton E F => SetTheory.doubleton (E.eval v) (F.eval v)
  | .prod E F => E.eval v ×ˢ F.eval v
  | .membershipRestriction E F => SetTheory.membershipRestriction (E.eval v) (F.eval v)
  | .diff E F => E.eval v \ F.eval v
  | .inter E F => E.eval v ∩ F.eval v
  | .sUnion E => ⋃ˢ E.eval v
  | .domain E => SetTheory.domain (E.eval v)
  | .inverse E => SetTheory.inverse (E.eval v)
  | .tripleCycle E => SetTheory.tripleCycle (E.eval v)
  | .tripleSwap E => SetTheory.tripleSwap (E.eval v)

@[simp] theorem eval_subst (E : GodelExpr ι) (σ : ι → GodelExpr κ) (v : κ → V) :
    (E.subst σ).eval v = E.eval (fun i ↦ (σ i).eval v) := by
  induction E <;> simp_all [subst, eval]

@[simp] theorem eval_rename (E : GodelExpr ι) (f : ι → κ) (v : κ → V) :
    (E.rename f).eval v = E.eval (v ∘ f) := by
  simp only [rename, eval_subst, eval, Function.comp_def]

@[simp] theorem eval_singleton (E : GodelExpr ι) (v : ι → V) :
    E.singleton.eval v = {E.eval v} := rfl

@[simp] theorem eval_binaryUnion (E F : GodelExpr ι) (v : ι → V) :
    (E.binaryUnion F).eval v = E.eval v ∪ F.eval v := rfl

@[simp] theorem eval_kpair (E F : GodelExpr ι) (v : ι → V) :
    (E.kpair F).eval v = ⟨E.eval v, F.eval v⟩ₖ := by
  change SetTheory.doubleton ({E.eval v} : V)
    (SetTheory.doubleton (E.eval v) (F.eval v)) = ⟨E.eval v, F.eval v⟩ₖ
  unfold SetTheory.kpair
  rw [pair_eq_doubleton, pair_eq_doubleton]

@[simp] theorem eval_range (E : GodelExpr ι) (v : ι → V) :
    E.range.eval v = SetTheory.range (E.eval v) := by
  simp only [range, eval, domain_inverse]

end GodelExpr

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Closure under the ten operations is a purely closure-theoretic
condition: the class need not be transitive or definable. -/
structure IsClosedUnderGodelOperations (U : V → Prop) : Prop where
  doubleton : ∀ {x y}, U x → U y → U (SetTheory.doubleton x y)
  prod : ∀ {x y}, U x → U y → U (x ×ˢ y)
  membershipRestriction : ∀ {x y}, U x → U y → U (SetTheory.membershipRestriction x y)
  diff : ∀ {x y}, U x → U y → U (x \ y)
  inter : ∀ {x y}, U x → U y → U (x ∩ y)
  sUnion : ∀ {x}, U x → U (⋃ˢ x)
  domain : ∀ {x}, U x → U (SetTheory.domain x)
  inverse : ∀ {x}, U x → U (SetTheory.inverse x)
  tripleCycle : ∀ {x}, U x → U (SetTheory.tripleCycle x)
  tripleSwap : ∀ {x}, U x → U (SetTheory.tripleSwap x)

theorem IsClosedUnderGodelOperations.expression_mem {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {ι : Type*}
    (E : GodelExpr ι) (v : ι → V) (hv : ∀ i, U (v i)) : U (E.eval v) := by
  induction E with
  | var i => exact hv i
  | doubleton E F hE hF => exact hU.doubleton hE hF
  | prod E F hE hF => exact hU.prod hE hF
  | membershipRestriction E F hE hF => exact hU.membershipRestriction hE hF
  | diff E F hE hF => exact hU.diff hE hF
  | inter E F hE hF => exact hU.inter hE hF
  | sUnion E hE => exact hU.sUnion hE
  | domain E hE => exact hU.domain hE
  | inverse E hE => exact hU.inverse hE
  | tripleCycle E hE => exact hU.tripleCycle hE
  | tripleSwap E hE => exact hU.tripleSwap hE

end
end FFL.FirstOrder.SetTheory

/-! ### LevyGodelPrimitiveGraphs -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

/-- A bounded graph of relative complementation, with both inclusions
checked using only members of the output and the first input. -/
def boundedGodelDiffGraph (T A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T
    (.rel Language.Set.Rel.mem ![#0, Rew.bShift A] ⋏
      .nrel Language.Set.Rel.mem ![#0, Rew.bShift B]) ⋏
  membershipBall A
    (.nrel Language.Set.Rel.mem ![#0, Rew.bShift B] 🡒
      .rel Language.Set.Rel.mem ![#0, Rew.bShift T])

def boundedGodelInterGraph (T A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T
    (.rel Language.Set.Rel.mem ![#0, Rew.bShift A] ⋏
      .rel Language.Set.Rel.mem ![#0, Rew.bShift B]) ⋏
  membershipBall A
    (.rel Language.Set.Rel.mem ![#0, Rew.bShift B] 🡒
      .rel Language.Set.Rel.mem ![#0, Rew.bShift T])

def boundedGodelMembershipRestrictionGraph (T A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedPairComponents #0
    (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 3 A] ⋏
      (.rel Language.Set.Rel.mem ![#1, boundedLiftTerm 3 B] ⋏
        .rel Language.Set.Rel.mem ![#0, #1]))) ⋏
  membershipBall A (membershipBall (Rew.bShift B)
    (.rel Language.Set.Rel.mem ![#1, #0] 🡒
      membershipBex (boundedLiftTerm 2 T) (boundedKPairGraph #0 #2 #1)))

/-- The first component of an output Kuratowski pair is bounded by a
member of that pair. Thus even nested-pair formation needs no free
existential intermediate value. -/
def boundedGodelNestedPairGraph (T x y z : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex T (membershipBex #0
    (boundedKPairGraph #0 (boundedLiftTerm 2 x) (boundedLiftTerm 2 y) ⋏
      boundedKPairGraph (boundedLiftTerm 2 T) #0 (boundedLiftTerm 2 z)))

theorem boundedGodelDiffGraph_membershipBounded (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelDiffGraph T A B) :=
  .and (.ball T (.and (.rel _ _) (.nrel _ _)))
    (.ball A ((IsMembershipBounded.nrel _ _).imp (.rel _ _)))

theorem boundedGodelInterGraph_membershipBounded (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelInterGraph T A B) :=
  .and (.ball T (.and (.rel _ _) (.rel _ _)))
    (.ball A ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

theorem boundedGodelMembershipRestrictionGraph_membershipBounded
    (T A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelMembershipRestrictionGraph T A B) :=
  .and (.ball T (boundedPairComponents_membershipBounded #0
    (.and (.rel _ _) (.and (.rel _ _) (.rel _ _)))))
    (.ball A (.ball _ ((IsMembershipBounded.rel _ _).imp
      (.bex _ (boundedKPairGraph_membershipBounded _ _ _)))))

theorem boundedGodelNestedPairGraph_membershipBounded (T x y z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelNestedPairGraph T x y z) :=
  .bex T (.bex #0 (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedKPairGraph_membershipBounded _ _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedGodelDiffGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelDiffGraph T A B) ↔
      T.val e ε = A.val e ε \ B.val e ε := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelDiffGraph T A B) ↔
      (∀ x ∈ T.val e ε, x ∈ A.val e ε ∧ x ∉ B.val e ε) ∧
        ∀ x ∈ A.val e ε, x ∉ B.val e ε → x ∈ T.val e ε := by
    rw [boundedGodelDiffGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂, Semiformula.eval_nrel₂, Semiterm.val_bShift,
      Semiterm.val_bvar]
    rfl
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ x
    rw [mem_sdiff_iff]
    exact ⟨h₁ x, fun h ↦ h₂ x h.1 h.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      exact mem_sdiff_iff.mp ((h x).mp hx)
    · intro x hx hn
      exact (h x).mpr (mem_sdiff_iff.mpr ⟨hx, hn⟩)

theorem eval_boundedGodelInterGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelInterGraph T A B) ↔
      T.val e ε = A.val e ε ∩ B.val e ε := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelInterGraph T A B) ↔
      (∀ x ∈ T.val e ε, x ∈ A.val e ε ∧ x ∈ B.val e ε) ∧
        ∀ x ∈ A.val e ε, x ∈ B.val e ε → x ∈ T.val e ε := by
    rw [boundedGodelInterGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ x
    rw [mem_inter_iff]
    exact ⟨h₁ x, fun h ↦ h₂ x h.1 h.2⟩
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hx
      exact mem_inter_iff.mp ((h x).mp hx)
    · intro x hx hn
      exact (h x).mpr (mem_inter_iff.mpr ⟨hx, hn⟩)

theorem eval_boundedGodelNestedPairGraph (T x y z : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelNestedPairGraph T x y z) ↔
      T.val e ε = ⟨⟨x.val e ε, y.val e ε⟩ₖ, z.val e ε⟩ₖ := by
  have hLift (u q : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 2 t).val (q :> u :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 2 ![q, u] e ε t
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelNestedPairGraph T x y z) ↔
      ∃ u ∈ T.val e ε, ∃ q ∈ u,
        q = ⟨x.val e ε, y.val e ε⟩ₖ ∧
          T.val e ε = ⟨q, z.val e ε⟩ₖ := by
    simp [boundedGodelNestedPairGraph, eval_boundedKPairGraph_iff, hLift]
  rw [hRaw]
  constructor
  · rintro ⟨u, _hu, q, _hq, rfl, h⟩
    exact h
  · intro h
    refine ⟨{⟨x.val e ε, y.val e ε⟩ₖ}, ?_, _, by simp, rfl, h⟩
    rw [h]
    simp [kpair]

theorem eval_boundedGodelMembershipRestrictionGraph (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelMembershipRestrictionGraph T A B) ↔
      T.val e ε = membershipRestriction (A.val e ε) (B.val e ε) := by
  have hLift3 (p x y : V) (t : Semiterm ℒₛₑₜ ξ n) :
      (boundedLiftTerm 3 t).val (x :> y :> p :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 3 ![x, y, p] e ε t
  have hLift2 (x y : V) :
      (boundedLiftTerm 2 T).val (y :> x :> e) ε = T.val e ε :=
    eval_boundedLiftTerm 2 ![y, x] e ε T
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelMembershipRestrictionGraph T A B) ↔
      (∀ p ∈ T.val e ε, ∃ x y, p = ⟨x, y⟩ₖ ∧
        x ∈ A.val e ε ∧ y ∈ B.val e ε ∧ x ∈ y) ∧
      ∀ x ∈ A.val e ε, ∀ y ∈ B.val e ε, x ∈ y →
        ∃ p ∈ T.val e ε, p = ⟨x, y⟩ₖ := by
    rw [boundedGodelMembershipRestrictionGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [eval_membershipBall, eval_membershipBex, eval_boundedPairComponents,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      eval_boundedKPairGraph_iff, Semiformula.eval_rel₂, hLift2, hLift3,
      Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero]
    rfl
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    constructor
    · intro hp
      obtain ⟨x, y, rfl, hx, hy, hxy⟩ := h₁ p hp
      exact mem_membershipRestriction_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩
    · intro hp
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_membershipRestriction_iff.mp hp
      obtain ⟨p, hp, rfl⟩ := h₂ x hx y hy hxy
      exact hp
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨x, hx, y, hy, hxy, hp⟩ := mem_membershipRestriction_iff.mp ((h p).mp hp)
      exact ⟨x, y, hp, hx, hy, hxy⟩
    · intro x hx y hy hxy
      exact ⟨⟨x, y⟩ₖ, (h _).mpr (mem_membershipRestriction_iff.mpr ⟨x, hx, y, hy, hxy, rfl⟩), rfl⟩

/-- Existential enumeration of genuine left-nested triple rows. The
opaque body sees the three components, not an intermediate pair code. -/
def boundedGodelTripleRows (R : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 3)) : Semiformula ℒₛₑₜ ξ n :=
  boundedPairRows R (boundedPairComponents #0
    (φ.subst (Fin.cases #0 (Fin.cases #1 (Fin.cases #3
      (fun i ↦ #(i.succ.succ.succ.succ)))))))

theorem boundedGodelTripleRows_membershipBounded (R : Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 3)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedGodelTripleRows R φ) :=
  boundedPairRows_membershipBounded R
    (boundedPairComponents_membershipBounded #0 (hφ.subst _))

def boundedGodelInverseGraph (T R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedPairComponents #0
    (boundedPairMemGraph (boundedLiftTerm 3 R) #1 #0)) ⋏
  ∼ boundedPairRows R (∼ membershipBex (boundedLiftTerm 2 T)
    (boundedKPairGraph #0 #2 #1))

theorem boundedGodelInverseGraph_membershipBounded (T R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelInverseGraph T R) :=
  .and (.ball T (boundedPairComponents_membershipBounded #0
    (boundedPairMemGraph_membershipBounded _ _ _)))
    (boundedPairRows_membershipBounded R
      (.neg (.bex _ (boundedKPairGraph_membershipBounded _ _ _)))).neg

def boundedGodelPermutationRow (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  if cycle then boundedGodelNestedPairGraph T z x y
  else boundedGodelNestedPairGraph T x z y

theorem boundedGodelPermutationRow_membershipBounded (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelPermutationRow cycle T x y z) := by
  cases cycle <;> exact boundedGodelNestedPairGraph_membershipBounded _ _ _ _

def boundedGodelTriplePermutationGraph (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedGodelTripleRows (Rew.bShift R)
    (boundedGodelPermutationRow cycle #3 #0 #1 #2)) ⋏
  ∼ boundedGodelTripleRows R
    (∼ membershipBex (boundedLiftTerm 3 T)
      (boundedGodelPermutationRow cycle #0 #1 #2 #3))

theorem boundedGodelTriplePermutationGraph_membershipBounded (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedGodelTriplePermutationGraph cycle T R) :=
  .and (.ball T (boundedGodelTripleRows_membershipBounded _
    (boundedGodelPermutationRow_membershipBounded _ _ _ _ _)))
    (boundedGodelTripleRows_membershipBounded R
      (.neg (.bex _ (boundedGodelPermutationRow_membershipBounded _ _ _ _ _)))).neg

theorem eval_boundedGodelTripleRows (R : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 3)) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelTripleRows R φ) ↔
      ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R.val e ε ∧
        Semiformula.Eval (M := V) (x :> y :> z :> e) ε φ := by
  have hBody (x y q z : V) :
      Semiformula.Eval (M := V) (x :> y :> q :> z :> e) ε
        (φ.subst (Fin.cases #0 (Fin.cases #1 (Fin.cases #3
          (fun i ↦ #(i.succ.succ.succ.succ)))))) ↔
        Semiformula.Eval (M := V) (x :> y :> z :> e) ε φ := by
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε φ)
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl
      (fun l ↦ Fin.cases rfl (fun _ ↦ rfl) l) j) i
  simp only [boundedGodelTripleRows, eval_boundedPairRows, eval_boundedPairComponents,
    Semiterm.val_bvar, Matrix.cons_val_zero, hBody]
  constructor
  · rintro ⟨q, z, hq, x, y, rfl, hφ⟩
    exact ⟨x, y, z, hq, hφ⟩
  · rintro ⟨x, y, z, hRow, hφ⟩
    exact ⟨⟨x, y⟩ₖ, z, hRow, x, y, rfl, hφ⟩

theorem eval_boundedGodelPermutationRow (cycle : Bool)
    (T x y z : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelPermutationRow cycle T x y z) ↔
      T.val e ε =
        if cycle then ⟨⟨z.val e ε, x.val e ε⟩ₖ, y.val e ε⟩ₖ
        else ⟨⟨x.val e ε, z.val e ε⟩ₖ, y.val e ε⟩ₖ := by
  cases cycle <;> exact eval_boundedGodelNestedPairGraph _ _ _ _ e ε

theorem eval_boundedGodelInverseGraph (T R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelInverseGraph T R) ↔
      T.val e ε = inverse (R.val e ε) := by
  classical
  have hLift3 (p x y : V) :
      (boundedLiftTerm 3 R).val (x :> y :> p :> e) ε = R.val e ε :=
    eval_boundedLiftTerm 3 ![x, y, p] e ε R
  have hLift2 (x y : V) :
      (boundedLiftTerm 2 T).val (x :> y :> e) ε = T.val e ε :=
    eval_boundedLiftTerm 2 ![x, y] e ε T
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelInverseGraph T R) ↔
      (∀ p ∈ T.val e ε, ∃ x y, p = ⟨x, y⟩ₖ ∧ ⟨y, x⟩ₖ ∈ R.val e ε) ∧
        ∀ x y, ⟨x, y⟩ₖ ∈ R.val e ε → ⟨y, x⟩ₖ ∈ T.val e ε := by
    rw [boundedGodelInverseGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, LogicalConnective.HomClass.map_neg, eval_boundedPairRows]
    simp only [eval_boundedPairComponents, eval_boundedPairMemGraph_iff,
      LogicalConnective.HomClass.map_neg, eval_membershipBex, eval_boundedKPairGraph_iff,
      hLift3, hLift2, Semiterm.val_bvar, Matrix.cons_val_zero]
    simp [LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq,
      Matrix.cons_val_one]
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    constructor
    · intro hp
      obtain ⟨x, y, rfl, h⟩ := h₁ p hp
      exact mem_inverse_iff.mpr ⟨y, x, h, rfl⟩
    · intro hp
      obtain ⟨x, y, h, rfl⟩ := mem_inverse_iff.mp hp
      exact h₂ x y h
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨x, y, hxy, hp⟩ := mem_inverse_iff.mp ((h p).mp hp)
      exact ⟨y, x, hp, hxy⟩
    · intro x y hxy
      exact (h _).mpr (mem_inverse_iff.mpr ⟨x, y, hxy, rfl⟩)

theorem eval_boundedGodelTriplePermutationGraph (cycle : Bool)
    (T R : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelTriplePermutationGraph cycle T R) ↔
      T.val e ε =
        if cycle then tripleCycle (R.val e ε) else tripleSwap (R.val e ε) := by
  classical
  let F : V → V → V → V := fun x y z ↦
    if cycle then ⟨⟨z, x⟩ₖ, y⟩ₖ else ⟨⟨x, z⟩ₖ, y⟩ₖ
  let Q : V := if cycle then tripleCycle (R.val e ε) else tripleSwap (R.val e ε)
  have hImage (p : V) : p ∈ Q ↔
      ∃ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R.val e ε ∧ p = F x y z := by
    cases cycle <;> simp only [Q, F, Bool.false_eq_true, ite_false, ite_true,
      mem_tripleCycle_iff, mem_tripleSwap_iff]
  have hLift3 (x y z : V) :
      (boundedLiftTerm 3 T).val (x :> y :> z :> e) ε = T.val e ε :=
    eval_boundedLiftTerm 3 ![x, y, z] e ε T
  have hRaw : Semiformula.Eval (M := V) e ε (boundedGodelTriplePermutationGraph cycle T R) ↔
      (∀ p ∈ T.val e ε, ∃ x y z,
        ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R.val e ε ∧ p = F x y z) ∧
      ∀ x y z, ⟨⟨x, y⟩ₖ, z⟩ₖ ∈ R.val e ε → F x y z ∈ T.val e ε := by
    rw [boundedGodelTriplePermutationGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, LogicalConnective.HomClass.map_neg, eval_boundedGodelTripleRows]
    simp only [eval_boundedGodelTripleRows, eval_boundedGodelPermutationRow,
      LogicalConnective.HomClass.map_neg, eval_membershipBex,
      hLift3, Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero]
    simp [F, LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.and_eq,
      Matrix.cons_val_one]
  change Semiformula.Eval (M := V) e ε
    (boundedGodelTriplePermutationGraph cycle T R) ↔ T.val e ε = Q
  rw [hRaw, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ p
    constructor
    · intro hp
      exact (hImage p).mpr (h₁ p hp)
    · intro hp
      obtain ⟨x, y, z, hRow, rfl⟩ := (hImage p).mp hp
      exact h₂ x y z hRow
  · intro h
    refine ⟨?_, ?_⟩
    · intro p hp
      exact (hImage p).mp ((h p).mp hp)
    · intro x y z hRow
      exact (h _).mpr ((hImage _).mpr ⟨x, y, z, hRow, rfl⟩)

/-- The fixed five binary primitive operations. The label is an
external finite selector, not a restriction on native expression depth. -/
noncomputable def godelBinaryOperation (i : Fin 5) (a b : V) : V :=
  ![doubleton a b, a ×ˢ b, membershipRestriction a b, a \ b, a ∩ b] i

noncomputable def godelUnaryOperation (i : Fin 5) (a : V) : V :=
  ![⋃ˢ a, domain a, inverse a, tripleCycle a, tripleSwap a] i

instance godelBinaryOperation.definable (i : Fin 5) :
    ℒₛₑₜ-function₂[V] (godelBinaryOperation i) := by
  fin_cases i
  · change ℒₛₑₜ-function₂[V] doubleton; infer_instance
  · change ℒₛₑₜ-function₂[V] prod; infer_instance
  · change ℒₛₑₜ-function₂[V] membershipRestriction; infer_instance
  · change ℒₛₑₜ-function₂[V] sdiff; infer_instance
  · change ℒₛₑₜ-function₂[V] inter; infer_instance

instance godelUnaryOperation.definable (i : Fin 5) :
    ℒₛₑₜ-function₁[V] (godelUnaryOperation i) := by
  fin_cases i
  · change ℒₛₑₜ-function₁[V] sUnion; infer_instance
  · change ℒₛₑₜ-function₁[V] domain; infer_instance
  · change ℒₛₑₜ-function₁[V] inverse; infer_instance
  · change ℒₛₑₜ-function₁[V] tripleCycle; infer_instance
  · change ℒₛₑₜ-function₁[V] tripleSwap; infer_instance

/-- Literal syntax for the five binary primitive graphs. No formula is
chosen separately in each model. -/
def boundedGodelBinaryGraph (i : Fin 5) (T A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  ![boundedDoubletonGraph T A B, boundedProdGraph T A B,
    boundedGodelMembershipRestrictionGraph T A B,
    boundedGodelDiffGraph T A B, boundedGodelInterGraph T A B] i

def boundedGodelUnaryGraph (i : Fin 5) (T R : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  ![boundedSUnionGraph T R, boundedDomainGraph T R, boundedGodelInverseGraph T R,
    boundedGodelTriplePermutationGraph true T R,
    boundedGodelTriplePermutationGraph false T R] i

theorem boundedGodelBinaryGraph_membershipBounded (i : Fin 5)
    (T A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelBinaryGraph i T A B) := by
  fin_cases i
  · exact boundedDoubletonGraph_membershipBounded _ _ _
  · exact boundedProdGraph_membershipBounded _ _ _
  · exact boundedGodelMembershipRestrictionGraph_membershipBounded _ _ _
  · exact boundedGodelDiffGraph_membershipBounded _ _ _
  · exact boundedGodelInterGraph_membershipBounded _ _ _

theorem boundedGodelUnaryGraph_membershipBounded (i : Fin 5)
    (T R : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedGodelUnaryGraph i T R) := by
  fin_cases i
  · exact boundedSUnionGraph_membershipBounded _ _
  · exact boundedDomainGraph_membershipBounded _ _
  · exact boundedGodelInverseGraph_membershipBounded _ _
  · exact boundedGodelTriplePermutationGraph_membershipBounded _ _ _
  · exact boundedGodelTriplePermutationGraph_membershipBounded _ _ _

theorem eval_boundedGodelBinaryGraph (i : Fin 5) (T A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelBinaryGraph i T A B) ↔
      T.val e ε = godelBinaryOperation i (A.val e ε) (B.val e ε) := by
  fin_cases i
  · exact eval_boundedDoubletonGraph_iff _ _ _ e ε
  · exact eval_boundedProdGraph_iff _ _ _ e ε
  · exact eval_boundedGodelMembershipRestrictionGraph _ _ _ e ε
  · exact eval_boundedGodelDiffGraph _ _ _ e ε
  · exact eval_boundedGodelInterGraph _ _ _ e ε

theorem eval_boundedGodelUnaryGraph (i : Fin 5) (T R : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedGodelUnaryGraph i T R) ↔
      T.val e ε = godelUnaryOperation i (R.val e ε) := by
  fin_cases i
  · exact eval_boundedSUnionGraph_iff _ _ e ε
  · exact eval_boundedDomainGraph_iff _ _ e ε
  · exact eval_boundedGodelInverseGraph _ _ e ε
  · exact eval_boundedGodelTriplePermutationGraph true _ _ e ε
  · exact eval_boundedGodelTriplePermutationGraph false _ _ e ε

end
end FFL.FirstOrder.SetTheory

/-! ### GodelPermutationOperationPresentations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V]

/-- A bounded element enumerator also supplies bounded membership by
using equality as its body. Every primitive below constructs this data
explicitly rather than assuming a comprehension or graph generator. -/
def MembershipBoundedOperationPresentation.of_bex {ξ : Type*} {k : ℕ}
    {F : (Fin k → V) → V}
    (B : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n)
    (hB : ∀ {n} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ → IsMembershipBounded (B t φ))
    (hEval : ∀ {n} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Eval (M := V) e ε (B t φ) ↔
        ∃ z ∈ F (fun i ↦ (t i).val e ε), Semiformula.Eval (M := V) (z :> e) ε φ) :
    MembershipBoundedOperationPresentation ξ F where
  mem z t := B t (.rel Language.Eq.eq ![Rew.bShift z, #0])
  mem_bounded z t := hB t _ (.rel _ _)
  eval_mem z t e ε := by
    rw [hEval t _ (.rel _ _)]
    change (∃ w ∈ F (fun i ↦ (t i).val e ε),
      (Rew.bShift z).val (w :> e) ε = w) ↔ _
    simp only [Semiterm.val_bShift]
    constructor
    · rintro ⟨w, hw, h⟩
      change z.val e ε = w at h
      rw [h]
      exact hw
    · intro h
      exact ⟨_, h, rfl⟩
  bex := B
  bex_bounded := hB
  eval_bex := hEval

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Converse enumerates actual source rows, then substitutes their
reversed Kuratowski pair into the original bounded body. -/
noncomputable def godelInversePresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ inverse (v 0)) := by
  let C := godelKPairFunctionCertificate (V := V) ξ
  let B : {n : ℕ} → (Fin 1 → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n :=
    fun {n} t φ ↦ boundedPairRows (t 0) (C.transform ![#1, #0] (boundedLiftBody 2 φ))
  have hB {n : ℕ} (t : Fin 1 → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) : IsMembershipBounded (B t φ) :=
    boundedPairRows_membershipBounded _ (C.bounded _ _ (boundedLiftBody_membershipBounded 2 hφ))
  apply MembershipBoundedOperationPresentation.of_bex B hB
  intro n t φ hφ e ε
  have hBody (x y : V) : Semiformula.Eval (M := V) (x :> y :> e) ε
      (C.transform ![#1, #0] (boundedLiftBody 2 φ)) ↔
        Semiformula.Eval (M := V) (⟨y, x⟩ₖ :> e) ε φ := by
    rw [C.eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
    exact eval_boundedLiftBody 2 φ ⟨y, x⟩ₖ ![x, y] e ε
  change Semiformula.Eval (M := V) e ε (boundedPairRows (t 0) _) ↔ _
  rw [eval_boundedPairRows]
  simp only [hBody]
  constructor
  · rintro ⟨x, y, hxy, hφ⟩
    exact ⟨⟨y, x⟩ₖ, mem_inverse_iff.mpr ⟨x, y, hxy, rfl⟩, hφ⟩
  · rintro ⟨w, hw, hφ⟩
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hw
    exact ⟨x, y, hxy, hφ⟩

/-- Nested pairing is finite certificate composition, allowing repeated
or unused input coordinates without any intermediate graph quantifier. -/
noncomputable def godelNestedKPairFunctionCertificate (ξ : Type*) {k : ℕ} (a b c : Fin k) :
    MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin k → V ↦ ⟨⟨v a, v b⟩ₖ, v c⟩ₖ) := by
  let C := godelKPairFunctionCertificate (V := V) ξ
  let G : Fin 2 → (Fin k → V) → V := ![(fun v ↦ v a), (fun v ↦ v b)]
  let D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i) :=
    Fin.cases (.projection ξ a)
      (fun j ↦ Fin.cases (.projection ξ b) (fun l ↦ Fin.elim0 l) j)
  let H : Fin 2 → (Fin k → V) → V := ![(fun v ↦ ⟨v a, v b⟩ₖ), (fun v ↦ v c)]
  let E : ∀ i, MembershipBoundedFunctionCertificate ξ (H i) :=
    Fin.cases (C.comp D)
      (fun j ↦ Fin.cases (.projection ξ c) (fun l ↦ Fin.elim0 l) j)
  exact C.comp E

/-- Both triple permutations use the same bounded decomposition of an
actual left-nested triple. Only the finite output pair expression varies. -/
noncomputable def godelTriplePermutationPresentation (ξ : Type*) (cycle : Bool) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ if cycle then tripleCycle (v 0) else tripleSwap (v 0)) := by
  let D : MembershipBoundedFunctionCertificate (V := V) ξ
      (fun v : Fin 4 → V ↦ if cycle then ⟨⟨v 3, v 0⟩ₖ, v 1⟩ₖ else ⟨⟨v 0, v 3⟩ₖ, v 1⟩ₖ) := by
    cases cycle
    · exact godelNestedKPairFunctionCertificate ξ 0 3 1
    · exact godelNestedKPairFunctionCertificate ξ 3 0 1
  let B : {n : ℕ} → (Fin 1 → Semiterm ℒₛₑₜ ξ n) →
      Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n :=
    fun {n} t φ ↦ boundedPairRows (t 0) (boundedPairComponents #0
      (D.transform ![#0, #1, #2, #3] (boundedLiftBody 4 φ)))
  have hB {n : ℕ} (t : Fin 1 → Semiterm ℒₛₑₜ ξ n)
      (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) : IsMembershipBounded (B t φ) :=
    boundedPairRows_membershipBounded _ (boundedPairComponents_membershipBounded _
      (D.bounded _ _ (boundedLiftBody_membershipBounded 4 hφ)))
  apply MembershipBoundedOperationPresentation.of_bex B hB
  intro n t φ hφ e ε
  let out (x y z : V) := if cycle then ⟨⟨z, x⟩ₖ, y⟩ₖ else ⟨⟨x, z⟩ₖ, y⟩ₖ
  have hBody (x y u z : V) : Semiformula.Eval (M := V) (x :> y :> u :> z :> e) ε
      (D.transform ![#0, #1, #2, #3] (boundedLiftBody 4 φ)) ↔
        Semiformula.Eval (M := V) (out x y z :> e) ε φ := by
    rw [D.eval _ _ (boundedLiftBody_membershipBounded 4 hφ)]
    exact eval_boundedLiftBody 4 φ (out x y z) ![x, y, u, z] e ε
  have hComponents (u z : V) : Semiformula.Eval (M := V) (u :> z :> e) ε
      (boundedPairComponents #0 (D.transform ![#0, #1, #2, #3] (boundedLiftBody 4 φ))) ↔
        ∃ x y : V, u = ⟨x, y⟩ₖ ∧ Semiformula.Eval (M := V) (out x y z :> e) ε φ := by
    rw [eval_boundedPairComponents]
    simp only [hBody, Semiterm.val_bvar, Matrix.cons_val_zero]
  change Semiformula.Eval (M := V) e ε (boundedPairRows (t 0) _) ↔ _
  rw [eval_boundedPairRows]
  simp only [hComponents]
  cases cycle
  · change (∃ u z, ⟨u, z⟩ₖ ∈ (t 0).val e ε ∧
      ∃ x y, u = ⟨x, y⟩ₖ ∧ Semiformula.Eval (M := V) (⟨⟨x, z⟩ₖ, y⟩ₖ :> e) ε φ) ↔
        ∃ w ∈ tripleSwap ((t 0).val e ε), Semiformula.Eval (M := V) (w :> e) ε φ
    constructor
    · rintro ⟨u, z, huz, x, y, rfl, hφ⟩
      exact ⟨⟨⟨x, z⟩ₖ, y⟩ₖ, mem_tripleSwap_iff.mpr ⟨x, y, z, huz, rfl⟩, hφ⟩
    · rintro ⟨w, hw, hφ⟩
      obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hw
      exact ⟨⟨x, y⟩ₖ, z, hxyz, x, y, rfl, hφ⟩
  · change (∃ u z, ⟨u, z⟩ₖ ∈ (t 0).val e ε ∧
      ∃ x y, u = ⟨x, y⟩ₖ ∧ Semiformula.Eval (M := V) (⟨⟨z, x⟩ₖ, y⟩ₖ :> e) ε φ) ↔
        ∃ w ∈ tripleCycle ((t 0).val e ε), Semiformula.Eval (M := V) (w :> e) ε φ
    constructor
    · rintro ⟨u, z, huz, x, y, rfl, hφ⟩
      exact ⟨⟨⟨z, x⟩ₖ, y⟩ₖ, mem_tripleCycle_iff.mpr ⟨x, y, z, huz, rfl⟩, hφ⟩
    · rintro ⟨w, hw, hφ⟩
      obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hw
      exact ⟨⟨x, y⟩ₖ, z, hxyz, x, y, rfl, hφ⟩

noncomputable def godelTripleCyclePresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ tripleCycle (v 0)) :=
  godelTriplePermutationPresentation ξ true

noncomputable def godelTripleSwapPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ (fun v : Fin 1 → V ↦ tripleSwap (v 0)) :=
  godelTriplePermutationPresentation ξ false

end
end FFL.FirstOrder.SetTheory

/-! ### GodelProductOperationPresentations -/

namespace FFL.FirstOrder.SetTheory
section

def boundedProductMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift B)
    (boundedKPairGraph (boundedLiftTerm 2 z) #1 #0))

theorem boundedProductMember_membershipBounded {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedProductMember z A B) :=
  .bex A (.bex _ (boundedKPairGraph_membershipBounded _ _ _))

def boundedMembershipRestrictionMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift B)
    ((.rel Language.Set.Rel.mem ![#1, #0]) ⋏
      boundedKPairGraph (boundedLiftTerm 2 z) #1 #0))

theorem boundedMembershipRestrictionMember_membershipBounded {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedMembershipRestrictionMember z A B) :=
  .bex A (.bex _ (.and (.rel _ _) (boundedKPairGraph_membershipBounded _ _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedProductMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedProductMember z A B) ↔
      z.val e ε ∈ A.val e ε ×ˢ B.val e ε := by
  have hLift (x y : V) : (boundedLiftTerm 2 z).val (y :> x :> e) ε = z.val e ε :=
    eval_boundedLiftTerm 2 ![y, x] e ε z
  have hRaw : Semiformula.Eval (M := V) e ε (boundedProductMember z A B) ↔
      ∃ x ∈ A.val e ε, ∃ y ∈ B.val e ε, z.val e ε = ⟨x, y⟩ₖ := by
    simp [boundedProductMember, eval_boundedKPairGraph_iff, hLift]
  exact hRaw.trans mem_prod_iff.symm

theorem eval_boundedMembershipRestrictionMember {ξ : Type*} {n : ℕ}
    (z A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedMembershipRestrictionMember z A B) ↔
      z.val e ε ∈ membershipRestriction (A.val e ε) (B.val e ε) := by
  have hLift (x y : V) : (boundedLiftTerm 2 z).val (y :> x :> e) ε = z.val e ε :=
    eval_boundedLiftTerm 2 ![y, x] e ε z
  have hAtom (x y : V) : Semiformula.Eval (M := V) (y :> x :> e) ε
      (.rel Language.Set.Rel.mem ![#1, #0] : Semiformula ℒₛₑₜ ξ _) ↔ x ∈ y := Iff.rfl
  have hRaw : Semiformula.Eval (M := V) e ε (boundedMembershipRestrictionMember z A B) ↔
      ∃ x ∈ A.val e ε, ∃ y ∈ B.val e ε, x ∈ y ∧ z.val e ε = ⟨x, y⟩ₖ := by
    simp [boundedMembershipRestrictionMember, eval_boundedKPairGraph_iff, hLift, hAtom]
  exact hRaw.trans mem_membershipRestriction_iff.symm

/-- Enumerate pairs from the two input carriers and substitute the formed
pair into the body through the genuine pair function certificate. -/
noncomputable def godelProdPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 ×ˢ v 1) where
  mem z t := boundedProductMember z (t 0) (t 1)
  mem_bounded z t := boundedProductMember_membershipBounded z (t 0) (t 1)
  eval_mem z t e ε := eval_boundedProductMember z (t 0) (t 1) e ε
  bex t φ := membershipBex (t 0) (membershipBex (Rew.bShift (t 1))
    ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1, #0] (boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex _
    ((godelKPairFunctionCertificate (V :=
      V) ξ).bounded _ _ (boundedLiftBody_membershipBounded 2 hφ)))
  eval_bex t φ hφ e ε := by
    have hBody (x y : V) : Semiformula.Eval (M := V) (y :> x :> e) ε
        ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1, #0] (boundedLiftBody 2 φ)) ↔
          Semiformula.Eval (M := V) (⟨x, y⟩ₖ :> e) ε φ := by
      rw [(godelKPairFunctionCertificate (V :=
        V) ξ).eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
      exact eval_boundedLiftBody 2 φ ⟨x, y⟩ₖ ![y, x] e ε
    simp only [eval_membershipBex, Semiterm.val_bShift, hBody]
    constructor
    · rintro ⟨x, hx, y, hy, h⟩
      exact ⟨⟨x, y⟩ₖ, kpair_mem_iff.mpr ⟨hx, hy⟩, h⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
      exact ⟨x, hx, y, hy, h⟩

noncomputable def godelMembershipRestrictionPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ membershipRestriction (v 0) (v 1)) where
  mem z t := boundedMembershipRestrictionMember z (t 0) (t 1)
  mem_bounded z t := boundedMembershipRestrictionMember_membershipBounded z (t 0) (t 1)
  eval_mem z t e ε := eval_boundedMembershipRestrictionMember z (t 0) (t 1) e ε
  bex t φ := membershipBex (t 0) (membershipBex (Rew.bShift (t 1))
    ((.rel Language.Set.Rel.mem ![#1, #0]) ⋏
      (godelKPairFunctionCertificate (V := V) ξ).transform ![#1, #0] (boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex _ (.and (.rel _ _)
    ((godelKPairFunctionCertificate (V :=
      V) ξ).bounded _ _ (boundedLiftBody_membershipBounded 2 hφ))))
  eval_bex t φ hφ e ε := by
    have hBody (x y : V) : Semiformula.Eval (M := V) (y :> x :> e) ε
        ((godelKPairFunctionCertificate (V := V) ξ).transform ![#1, #0] (boundedLiftBody 2 φ)) ↔
          Semiformula.Eval (M := V) (⟨x, y⟩ₖ :> e) ε φ := by
      rw [(godelKPairFunctionCertificate (V :=
        V) ξ).eval _ _ (boundedLiftBody_membershipBounded 2 hφ)]
      exact eval_boundedLiftBody 2 φ ⟨x, y⟩ₖ ![y, x] e ε
    have hMem (x y : V) : Semiformula.Eval (M := V) (y :> x :> e) ε
        (.rel Language.Set.Rel.mem ![#1, #0] : Semiformula ℒₛₑₜ ξ _) ↔ x ∈ y := Iff.rfl
    simp only [eval_membershipBex, Semiterm.val_bShift, LogicalConnective.HomClass.map_and, hMem,
      hBody]
    constructor
    · rintro ⟨x, hx, y, hy, hxy, h⟩
      exact ⟨⟨x, y⟩ₖ, kpair_mem_membershipRestriction_iff.mpr ⟨hx, hy, hxy⟩, h⟩
    · rintro ⟨p, hp, h⟩
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_membershipRestriction_iff.mp hp
      exact ⟨x, hx, y, hy, hxy, h⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelFiniteSupport -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace IsClosedUnderGodelOperations

theorem singleton {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x : V} (hx : U x) : U ({x} : V) :=
  hU.doubleton hx hx

theorem binaryUnion {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x y : V} (hx : U x) (hy : U y) : U (x ∪ y) :=
  hU.sUnion (hU.doubleton hx hy)

theorem insert {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x s : V} (hx : U x) (hs : U s) : U (SetTheory.insert x s) :=
  hU.binaryUnion (hU.singleton hx) hs

theorem kpair {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    {x y : V} (hx : U x) (hy : U y) : U (⟨x, y⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using
    hU.doubleton (hU.singleton hx) (hU.doubleton hx hy)

theorem empty_of_nonempty {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hne : ∃ x, U x) : U (∅ : V) := by
  obtain ⟨x, hx⟩ := hne
  have hDiff : x \ x = (∅ : V) := by ext z; simp
  exact hDiff ▸ hU.diff hx hx

/-- Definable operation-closed classes contain each internally finite
set of their members. The finiteness and induction are native to the
ambient ZF model, not external finite enumeration or object-level choice. -/
theorem finite_set {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hDef : ℒₛₑₜ-predicate[V] U) (hEmpty : U (∅ : V))
    {s : V} (hs : IsFinite s) (hMembers : ∀ x ∈ s, U x) : U s := by
  let := hDef
  have h := finiteSet_induction
    (P := fun s : V ↦ (∀ x ∈ s, U x) → U s) (by zdef)
    (fun _ ↦ hEmpty) (by
      intro x s ih hEach
      exact hU.insert (hEach x (mem_insert.mpr (Or.inl rfl)))
        (ih (fun y hy ↦ hEach y (mem_insert.mpr (Or.inr hy))))) hs
  exact h hMembers

/-- Every internally finite subset of a set closed under the operations
is an actual member of that set, not merely a member of a further hull. -/
theorem finite_subset_mem {M s : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hs : IsFinite s) (hSub : s ⊆ M) : s ∈ M :=
  hM.finite_set (by zdef) hEmpty hs hSub

/-- Native induction puts every internal natural number in a definable
closed class containing the empty set. -/
theorem naturals {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (hDef : ℒₛₑₜ-predicate[V] U) (hEmpty : U (∅ : V)) :
    ∀ n ∈ (ω : V), U n := by
  apply naturalNumber_induction (P := U) hDef
  · simpa only [zero_def] using hEmpty
  · intro n _hn ih
    exact hU.insert ih ih

theorem naturals_subset {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) : (ω : V) ⊆ M :=
  hM.naturals (by zdef) hEmpty

/-- Each native hereditarily finite set belongs to the closed class.
The whole collection V_omega need not itself belong to the class. -/
theorem hereditarilyFinite {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hDef : ℒₛₑₜ-predicate[V] U)
    (hEmpty : U (∅ : V)) : ∀ p ∈ cumulativeHierarchy (ω : V), U p := by
  let := hDef
  apply membership_induction_on_class
    (fun p ↦ p ∈ cumulativeHierarchy (ω : V)) U
    (by zdef) hDef
    (fun p hp q hq ↦
      isLimitOrdinal_omega.transitive_cumulativeHierarchy.transitive p hp q hq)
  intro p hp ih
  exact hU.finite_set hDef hEmpty (isFinite_of_mem_cumulativeHierarchy_omega hp) ih

theorem hf_subset {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) : cumulativeHierarchy (ω : V) ⊆ M :=
  hM.hereditarilyFinite (by zdef) hEmpty

end IsClosedUnderGodelOperations

/-- A function graph is finite whenever its domain is finite. Its values
need not be finite, and no choice of enumerations of those values is used. -/
theorem IsFunction.finite_of_finite_domain {f : V} [IsFunction f]
    (hFin : IsFinite (domain f)) : IsFinite f := by
  obtain ⟨n, hn, he⟩ := hFin
  exact ⟨n, hn, (graph_cardEQ_domain_of_mem_function (IsFunction.mem_function f)).trans he⟩

/-- An assignment graph with internally finite domain is internally finite,
even when its values are infinite sets. -/
theorem IsInternalAssignment.finite_graph {A n v : V}
    (hv : IsInternalAssignment A n v) : IsFinite v :=
  IsFinite.of_subset
    ((IsFinite.of_mem_ω hv.1).prod hv.finite_range)
    (subset_prod_of_mem_function (mem_function_range_of_mem_function hv.2))

/-- Native finite assignment graphs of values in an operation-closed set
are members of it. This does not require M to satisfy ZF, nor even that M
be transitive. The premise concerns only the ambient ZF model. -/
theorem IsClosedUnderGodelOperations.assignment_mem {M A n v : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) (hv : IsInternalAssignment A n v)
    (hA : A ⊆ M) : v ∈ M := by
  apply hM.finite_subset_mem hEmpty hv.finite_graph
  intro p hp
  obtain ⟨i, hi, a, ha, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hv.2 p hp)
  exact hM.kpair
    (hM.naturals_subset hEmpty i (IsOrdinal.ω.transitive _ hv.1 _ hi)) (hA a ha)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelTupleAlgebra -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Reverse left-nested tuple coding. The first assignment coordinate is
the outer right component, so adjoining a new bound variable makes domain
the corresponding existential projection. A one-coordinate tuple is the
coordinate itself; no zero-argument constant is needed. -/
noncomputable def godelTupleCode : {n : ℕ} → (Fin (n + 1) → V) → V
  | 0, e => e 0
  | n + 1, e => ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ), e 0⟩ₖ

@[simp] theorem godelTupleCode_one (e : Fin 1 → V) : godelTupleCode e = e 0 := rfl

@[simp] theorem godelTupleCode_cons {n : ℕ} (x : V) (e : Fin (n + 1) → V) :
    godelTupleCode (x :> e) = ⟨godelTupleCode e, x⟩ₖ := rfl

theorem godelTupleCode_injective {n : ℕ} :
    Function.Injective (godelTupleCode (V := V) (n := n)) := by
  induction n with
  | zero =>
    intro e f h
    funext i
    have hi : i = 0 := Fin.cases rfl (fun j ↦ Fin.elim0 j) i
    simpa only [hi, godelTupleCode] using h
  | succ n ih =>
    intro e f h
    have hp := kpair_inj h
    have ht := ih hp.1
    funext i
    exact Fin.cases hp.2 (fun j ↦ congrFun ht j) i

/-- The box of reverse tuple codes, formed using products alone. -/
noncomputable def godelTupleProduct : {n : ℕ} → (Fin (n + 1) → V) → V
  | 0, A => A 0
  | n + 1, A => godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ) ×ˢ A 0

@[simp] theorem godelTupleProduct_one (A : Fin 1 → V) :
    godelTupleProduct A = A 0 := rfl

@[simp] theorem godelTupleProduct_cons {n : ℕ} (X : V) (A : Fin (n + 1) → V) :
    godelTupleProduct (X :> A) = godelTupleProduct A ×ˢ X := rfl

theorem mem_godelTupleProduct_iff {n : ℕ} {A : Fin (n + 1) → V} {z : V} :
    z ∈ godelTupleProduct A ↔
      ∃ e : Fin (n + 1) → V, (∀ i, e i ∈ A i) ∧ z = godelTupleCode e := by
  induction n generalizing z with
  | zero =>
    constructor
    · intro hz
      exact ⟨![z], Fin.cases hz (fun j ↦ Fin.elim0 j), rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact he 0
  | succ n ih =>
    change z ∈ godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ) ×ˢ A 0 ↔ _
    rw [mem_prod_iff]
    constructor
    · rintro ⟨p, hp, x, hx, rfl⟩
      obtain ⟨e, he, rfl⟩ := ih.mp hp
      exact ⟨x :> e, Fin.cases hx he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ),
        ih.mpr ⟨_, fun i ↦ he i.succ, rfl⟩, e 0, he 0, rfl⟩

@[simp] theorem godelTupleCode_mem_godelTupleProduct_iff {n : ℕ}
    (A e : Fin (n + 1) → V) :
    godelTupleCode e ∈ godelTupleProduct A ↔ ∀ i, e i ∈ A i := by
  rw [mem_godelTupleProduct_iff]
  constructor
  · rintro ⟨f, hf, hEq⟩
    have h := godelTupleCode_injective hEq
    subst f
    exact hf
  · intro he
    exact ⟨e, he, rfl⟩

namespace GodelExpr

/-- A genuine finite expression for the tuple box, with arbitrary
expressions as its carriers. -/
def tupleProduct {ι : Type*} : {n : ℕ} → (Fin (n + 1) → GodelExpr ι) → GodelExpr ι
  | 0, A => A 0
  | n + 1, A => .prod (tupleProduct (fun i : Fin (n + 1) ↦ A i.succ)) (A 0)

@[simp] theorem eval_tupleProduct {ι : Type*} {n : ℕ}
    (A : Fin (n + 1) → GodelExpr ι) (v : ι → V) :
    (tupleProduct A).eval v = godelTupleProduct (fun i ↦ (A i).eval v) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun x ↦ x ×ˢ (A 0).eval v) (ih _)

end GodelExpr

private theorem tupleReassociate_subset {P Q A B : V} (hQ : Q ⊆ A ×ˢ B) :
    tripleCycle (inverse (P ×ˢ Q)) ⊆ (P ×ˢ A) ×ˢ B := by
  intro p hp
  obtain ⟨x, y, z, h, rfl⟩ := mem_tripleCycle_iff.mp hp
  have hProd := kpair_mem_iff.mp (kpair_mem_inverse_iff.mp h)
  have hxy := kpair_mem_iff.mp (hQ _ hProd.2)
  exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hProd.1, hxy.1⟩, hxy.2⟩

/-- The membership test on the two outermost coordinates, in either
orientation, with all remaining coordinates retained. -/
def adjacentMembershipTupleExpr : (n : ℕ) → Bool → GodelExpr (Fin (n + 2))
  | 0, forward => if forward then
      .inverse (.membershipRestriction (.var 0) (.var 1))
      else .membershipRestriction (.var 1) (.var 0)
  | n + 1, forward => .tripleCycle (.inverse (.prod
      (.tupleProduct (fun i : Fin (n + 1) ↦ .var i.succ.succ))
      (if forward then .inverse (.membershipRestriction (.var 0) (.var 1))
        else .membershipRestriction (.var 1) (.var 0))))

theorem adjacentMembershipTupleExpr_spec (n : ℕ) (forward : Bool)
    (A : Fin (n + 2) → V) :
    (adjacentMembershipTupleExpr n forward).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 2) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈ (adjacentMembershipTupleExpr n forward).eval A ↔
          if forward then e 0 ∈ e 1 else e 1 ∈ e 0) := by
  have hQ : ∀ {X Y : V}, inverse (membershipRestriction X Y) ⊆ Y ×ˢ X := by
    intro X Y p hp
    obtain ⟨x, y, h, rfl⟩ := mem_inverse_iff.mp hp
    have hxy := kpair_mem_iff.mp (membershipRestriction_subset_prod X Y _ h)
    exact kpair_mem_iff.mpr ⟨hxy.2, hxy.1⟩
  cases n with
  | zero =>
    cases forward <;>
      simp only [adjacentMembershipTupleExpr, GodelExpr.eval, godelTupleProduct,
        Bool.false_eq_true, ite_false, ite_true] <;> constructor
    · exact membershipRestriction_subset_prod _ _
    · intro e he
      change ⟨e 1, e 0⟩ₖ ∈ membershipRestriction (A 1) (A 0) ↔ e 1 ∈ e 0
      simp only [kpair_mem_membershipRestriction_iff, he 1, he 0, true_and]
    · exact hQ
    · intro e he
      change ⟨e 1, e 0⟩ₖ ∈ inverse (membershipRestriction (A 0) (A 1)) ↔ e 0 ∈ e 1
      simp only [kpair_mem_inverse_iff, kpair_mem_membershipRestriction_iff, he 0, he 1, true_and]
  | succ n =>
    cases forward <;>
      simp only [adjacentMembershipTupleExpr, GodelExpr.eval, GodelExpr.eval_tupleProduct,
        godelTupleProduct, Bool.false_eq_true, ite_false, ite_true] <;> constructor
    · exact tupleReassociate_subset (membershipRestriction_subset_prod _ _)
    · intro e he
      change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ), e 1⟩ₖ, e 0⟩ₖ ∈
        tripleCycle (inverse (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ
          membershipRestriction (A 1) (A 0))) ↔ e 1 ∈ e 0
      simp only [ktriple_mem_tripleCycle_iff, kpair_mem_inverse_iff, kpair_mem_iff,
        godelTupleCode_mem_godelTupleProduct_iff, kpair_mem_membershipRestriction_iff,
        he 0, he 1, true_and]
      exact and_iff_right (fun i ↦ he i.succ.succ)
    · exact tupleReassociate_subset hQ
    · intro e he
      change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ), e 1⟩ₖ, e 0⟩ₖ ∈
        tripleCycle (inverse (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ
          inverse (membershipRestriction (A 0) (A 1)))) ↔ e 0 ∈ e 1
      simp only [ktriple_mem_tripleCycle_iff, kpair_mem_inverse_iff, kpair_mem_iff,
        godelTupleCode_mem_godelTupleProduct_iff, kpair_mem_membershipRestriction_iff,
        he 0, he 1, true_and]
      exact and_iff_right (fun i ↦ he i.succ.succ)

end
end FFL.FirstOrder.SetTheory

/-! ### GodelExpressionBoundedness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V]

/-- Unary application is a finite-family composition, not an existential
graph call. The input arity and free parameter type are arbitrary. -/
noncomputable def MembershipBoundedFunctionCertificate.compUnary {ξ : Type*} {k : ℕ}
    {F : V → V} {G : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ (fun v : Fin 1 → V ↦ F (v 0)))
    (D : MembershipBoundedFunctionCertificate ξ G) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (G v)) :=
  (C.comp (G := fun _ : Fin 1 ↦ G) (fun _ ↦ D)).congr (fun _ ↦ rfl)

noncomputable def MembershipBoundedFunctionCertificate.compBinary {ξ : Type*} {k : ℕ}
    {F : V → V → V} {G H : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ (fun v : Fin 2 → V ↦ F (v 0) (v 1)))
    (D : MembershipBoundedFunctionCertificate ξ G)
    (E : MembershipBoundedFunctionCertificate ξ H) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (G v) (H v)) :=
  (C.comp (G := Fin.cases G (fun _ : Fin 1 ↦ H))
    (Fin.cases D (fun _ ↦ E))).congr (fun _ ↦ rfl)

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every genuine finite composition of the ten operations can be
substituted into arbitrary membership-bounded formulas without leaving
the fragment. All primitive certificates are supplied by their actual
bounded membership and element-enumeration formulas. No intermediate
set value is quantified unboundedly. -/
noncomputable def GodelExpr.certificate {k : ℕ} (ξ : Type*)
    (E : GodelExpr (Fin k)) :
    MembershipBoundedFunctionCertificate (V := V) ξ (fun v ↦ E.eval v) := by
  induction E with
  | var i => exact MembershipBoundedFunctionCertificate.projection ξ i
  | doubleton E F hE hF =>
    exact (godelDoubletonPresentation (V := V) ξ).certificate.compBinary hE hF
  | prod E F hE hF =>
    exact (godelProdPresentation (V := V) ξ).certificate.compBinary hE hF
  | membershipRestriction E F hE hF =>
    exact (godelMembershipRestrictionPresentation (V := V) ξ).certificate.compBinary hE hF
  | diff E F hE hF =>
    exact (godelDiffPresentation (V := V) ξ).certificate.compBinary hE hF
  | inter E F hE hF =>
    exact (godelInterPresentation (V := V) ξ).certificate.compBinary hE hF
  | sUnion E hE =>
    exact (godelSUnionPresentation (V := V) ξ).certificate.compUnary hE
  | domain E hE =>
    exact (godelDomainPresentation (V := V) ξ).certificate.compUnary hE
  | inverse E hE =>
    exact (godelInversePresentation (V := V) ξ).certificate.compUnary hE
  | tripleCycle E hE =>
    exact (godelTripleCyclePresentation (V := V) ξ).certificate.compUnary hE
  | tripleSwap E hE =>
    exact (godelTripleSwapPresentation (V := V) ξ).certificate.compUnary hE

theorem GodelExpr.exists_membershipBounded_substitution {ξ : Type*} {k n : ℕ}
    (E : GodelExpr (Fin k)) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, IsMembershipBounded ψ ∧
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Eval (M := V) e ε ψ ↔
        Semiformula.Eval (M := V) (E.eval (fun i ↦ (t i).val e ε) :> e) ε φ :=
  ⟨(E.certificate ξ).transform t φ, (E.certificate ξ).bounded t φ hφ,
    (E.certificate ξ).eval t φ hφ⟩

theorem GodelExpr.exists_membershipBounded_graph {ξ : Type*} {k n : ℕ}
    (E : GodelExpr (Fin k)) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, IsMembershipBounded ψ ∧
      ∀ (e : Fin n → V) (ε : ξ → V), Semiformula.Eval (M := V) e ε ψ ↔
        z.val e ε = E.eval (fun i ↦ (t i).val e ε) :=
  ⟨(E.certificate ξ).graph z t, (E.certificate ξ).graph_membershipBounded z t,
    (E.certificate ξ).eval_graph z t⟩

end
end FFL.FirstOrder.SetTheory

/-! ### BoundedWitnessContainers -/

namespace FFL.FirstOrder.SetTheory
section

/-- Replace a fixed existential block by witnesses in one named set.
The newly bound coordinates are in the same order as Matrix.appendr. -/
def boundedWitnessBlock {ξ : Type*} {n : ℕ} :
    (m : ℕ) → Semiterm ℒₛₑₜ ξ n →
      Semiformula ℒₛₑₜ ξ (n+m) → Semiformula ℒₛₑₜ ξ n
  | 0, _, φ => φ
  | m+1, B, φ => boundedWitnessBlock m B (membershipBex (boundedLiftTerm m B) φ)

theorem boundedWitnessBlock_membershipBounded {ξ : Type*} {n m : ℕ}
    (B : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + m)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedWitnessBlock m B φ) := by
  induction m with
  | zero => exact hφ
  | succ m ih => exact ih (.bex _ hφ)

section Evaluation
variable {V : Type*} [SetStructure V]

omit [SetStructure V] in
theorem boundedPrefixEnvironment_eq_appendr {m n : ℕ}
    (w : Fin m → V) (e : Fin n → V) :
    boundedPrefixEnvironment m w e = Matrix.appendr w e := by
  induction m with
  | zero => simp only [boundedPrefixEnvironment, Matrix.empty_eq, Matrix.appendr_nil]
  | succ m ih =>
    have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    calc
      boundedPrefixEnvironment (m+1) w e =
          w 0 :> Matrix.appendr (fun i : Fin m ↦ w i.succ) e := by
            rw [boundedPrefixEnvironment, ih]
      _ = Matrix.appendr (w 0 :> (fun i : Fin m ↦ w i.succ)) e := by
            rw [Matrix.appendr_cons]
      _ = Matrix.appendr w e := by rw [hSplit]

theorem eval_boundedWitnessBlock {ξ : Type*} {n m : ℕ}
    (B : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + m))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedWitnessBlock m B φ) ↔
      ∃ w : Fin m → V, (∀ i, w i ∈ B.val e ε) ∧
        Semiformula.Eval (M := V) (Matrix.appendr w e) ε φ := by
  induction m with
  | zero =>
    constructor
    · intro h
      exact ⟨![], fun i ↦ Fin.elim0 i,
        by simpa only [boundedWitnessBlock, Matrix.appendr_nil] using h⟩
    · rintro ⟨w, _hw, h⟩
      simpa only [boundedWitnessBlock, Matrix.empty_eq, Matrix.appendr_nil] using h
  | succ m ih =>
    rw [boundedWitnessBlock, ih]
    have hLift (w : Fin m → V) :
        (boundedLiftTerm m B).val (Matrix.appendr w e) ε = B.val e ε := by
      simpa only [boundedPrefixEnvironment_eq_appendr] using eval_boundedLiftTerm m w e ε B
    constructor
    · rintro ⟨w, hw, h⟩
      rw [eval_membershipBex, hLift] at h
      obtain ⟨x, hx, hφ⟩ := h
      exact ⟨x :> w, Fin.cases hx hw, by simpa only [Matrix.appendr_cons] using hφ⟩
    · rintro ⟨w, hw, hφ⟩
      refine ⟨(fun i ↦ w i.succ), (fun i ↦ hw i.succ), ?_⟩
      rw [eval_membershipBex, hLift]
      refine ⟨w 0, hw 0, ?_⟩
      have hSplit : (w 0 :> (fun i : Fin m ↦ w i.succ)) = w := by
        funext i
        exact Fin.cases rfl (fun _ ↦ rfl) i
      rw [← Matrix.appendr_cons, hSplit]
      exact hφ
end Evaluation

section Containers
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual finite set of a fixed finite vector's values. Its entries
may be infinite sets; only the number of displayed witnesses is fixed. -/
noncomputable def finiteVectorSet : {m : ℕ} → (Fin m → V) → V
  | 0, _ => ∅
  | _+1, w => insert (w 0) (finiteVectorSet (fun i ↦ w i.succ))

theorem mem_finiteVectorSet {m : ℕ} (w : Fin m → V) (x : V) :
    x ∈ finiteVectorSet w ↔ ∃ i, x = w i := by
  induction m with
  | zero => simp [finiteVectorSet]
  | succ m ih =>
    rw [finiteVectorSet, mem_insert, ih]
    constructor
    · rintro (h | ⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩
    · rintro ⟨i, h⟩
      exact Fin.cases (fun h ↦ Or.inl h)
        (fun j h ↦ Or.inr ⟨j, h⟩) i h

theorem self_mem_finiteVectorSet {m : ℕ} (w : Fin m → V) (i : Fin m) :
    w i ∈ finiteVectorSet w :=
  (mem_finiteVectorSet w (w i)).mpr ⟨i, rfl⟩

/-- A fixed finite family is an actual member of a primitively closed
carrier, without requiring any collection of all finite families. -/
theorem IsClosedUnderGodelOperations.finiteVectorSet_mem {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hEmpty : U (∅ : V))
    {m : ℕ} (w : Fin m → V) (hw : ∀ i, U (w i)) : U (finiteVectorSet w) := by
  induction m with
  | zero => exact hEmpty
  | succ m ih => exact hU.insert (hw 0) (ih _ (fun i ↦ hw i.succ))

end Containers
end
end FFL.FirstOrder.SetTheory

/-! ### LocalFiniteIteration -/

namespace FFL.FirstOrder.SetTheory
section

section LocalSemantics
variable {V : Type*} [SetStructure V]

/-- The existing finite checker is locally absolute once its seven
displayed parameters are named. The induced carrier need not satisfy ZF. -/
theorem evalInSet_boundedFiniteIterationWitness {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 7 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (boundedFiniteIterationWitness φ) ↔
      Semiformula.Eval (M := V) e Empty.elim (boundedFiniteIterationWitness φ) :=
  (boundedFiniteIterationWitness_membershipBounded hφ).evalInSet_iff hM
    e Empty.elim he (fun i ↦ nomatch i)

/-- Local acceptance means that the finite trace, its successor domain
and its finite support can actually be chosen inside the carrier. No
omega set or collection of all finite traces is a witness. -/
theorem evalInSet_finiteIterationCertificateGraph_iff {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim (finiteIterationCertificateGraph φ) ↔
      ∃ h ∈ M, ∃ K ∈ M, ∃ U ∈ M,
        Semiformula.Eval (M := V) ![e 0, e 1, e 2, e 3, h, K, U] Empty.elim
          (boundedFiniteIterationWitness φ) := by
  simp only [finiteIterationCertificateGraph, evalInSet_exs_iff]
  apply exists_congr
  intro h
  apply and_congr_right
  intro hh
  apply exists_congr
  intro K
  apply and_congr_right
  intro hK
  apply exists_congr
  intro U
  apply and_congr_right
  intro hU
  have hEnv : ∀ i, (U :> K :> h :> e) i ∈ M :=
    Fin.cases hU (Fin.cases hK (Fin.cases hh he))
  rw [((boundedFiniteIterationWitness_membershipBounded hφ).rew
    (Rew.subst ![#3, #4, #5, #6, #2, #1, #0])).evalInSet_iff hM
      (U :> K :> h :> e) Empty.elim hEnv (fun i ↦ nomatch i)]
  rw [Semiformula.eval_substs]
  apply iff_of_eq
  apply congrArg (fun w ↦ Semiformula.Eval (M := V) w Empty.elim (boundedFiniteIterationWitness φ))
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j ↦ Fin.elim0 j))))))) i

/-- Literal bounded certificate syntax is upward sound without any
closure or witness-existence premise on the local carrier. -/
theorem evalInSet_finiteIterationCertificateGraph_upward {M : V}
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (e : Fin 4 → V) (he : ∀ i, e i ∈ M)
    (h : evalInSet M e Empty.elim (finiteIterationCertificateGraph φ)) :
    Semiformula.Eval (M := V) e Empty.elim (finiteIterationCertificateGraph φ) := by
  obtain ⟨f, _hf, K, _hK, U, _hU, hAccept⟩ :=
    (evalInSet_finiteIterationCertificateGraph_iff hM hφ e he).mp h
  exact (eval_finiteIterationCertificateGraph_iff φ e).mpr ⟨f, K, U, hAccept⟩

end LocalSemantics

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native induction identifies a locally accepted finite trace with any
actual definable reference sequence having the specified equations.
Only the soundness direction of the step certificates is used. -/
theorem evalInSet_finiteIterationCertificateGraph_sound {M : V}
    (hM : IsTransitive M) {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, Semiformula.Eval (M := V) ![y, Y, x, c] Empty.elim φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {a y k : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (he : ∀ i, (![y, Y, a, k] : Fin 4 → V) i ∈ M)
    (h : evalInSet M ![y, Y, a, k] Empty.elim (finiteIterationCertificateGraph φ)) :
    k ∈ (ω : V) ∧ y = G k := by
  have hGlobal := evalInSet_finiteIterationCertificateGraph_upward
    (fun A hA b hb ↦ hM.transitive A hA b hb) hφ ![y, Y, a, k] he h
  obtain ⟨f, K, U, hAccept⟩ := (eval_finiteIterationCertificateGraph_iff φ _).mp hGlobal
  exact boundedFiniteIterationWitness_sound φ F Y hStep G hG hZero hSucc hAccept

/-- A step-closed carrier contains every individually indexed native
finite iterate. This does not collect the entire omega history. -/
theorem finiteIteration_values_mem_of_stepClosed {M : V}
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (F : V → V) {a : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F (G i))
    (ha : a ∈ M) (hClosed : ∀ x ∈ M, F x ∈ M) :
    ∀ i ∈ (ω : V), G i ∈ M := by
  let := hG
  apply naturalNumber_induction (P := fun i ↦ G i ∈ M) (by zdef)
  · exact hZero.symm ▸ ha
  · intro i hi ih
    rw [hSucc i hi]
    exact hClosed (G i) ih

private theorem localFiniteReference_relation_definable
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-relation[V] (fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c) := by
  let := hG
  exact Language.DefinableRel₄.comp (P := FiniteIterationStepAccepted φ)
    (Language.DefinableFunction₁.comp (F := G)
      (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 0)))
    (Language.DefinableFunction.const Y)
    (Language.DefinableFunction₁.comp (F := G) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1)


/-- Native finite choice and finite-subset closure put all three finite
certificate witnesses in M. Values and row certificates may be infinite;
only their indexing domains are internally finite. No local ZF or AC is
assumed, and even transitivity of M is unnecessary for this construction. -/
theorem exists_finiteIterationWitness_in_closedSet {M : V}
    (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M)) (hEmpty : (∅ : V) ∈ M)
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    {k : V} (hk : k ∈ (ω : V))
    (hValues : ∀ i ∈ succ k, G i ∈ M)
    (hCert : ∀ i ∈ k, ∃ c ∈ M, Semiformula.Eval (M := V) ![G (succ i), Y, G i, c] Empty.elim φ) :
    ∃ h ∈ M, ∃ K ∈ M, ∃ U ∈ M,
      Semiformula.Eval (M := V) ![G k, Y, G (0 : V), k, h, K, U] Empty.elim
        (boundedFiniteIterationWitness φ) := by
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := localFiniteReference_relation_definable φ Y G hG
  obtain ⟨f, hf, hfP⟩ := exists_function_on_finite_of_definableRelation
    (IsFinite.of_mem_ω hk) hP hCert
  have hfM : f ∈ M := hM.assignment_mem hEmpty ⟨hk, hf⟩ (subset_refl M)
  have hRangeF : range f ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hfM)
  let h := classFunctionRestriction G hG (succ k)
  have hh : h ∈ range h ^ succ k := by
    simpa only [h, domain_classFunctionRestriction] using
      (classFunctionRestriction.isFunction G hG (succ k)).mem_function
  have hRangeSub : range h ⊆ M := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_range_iff.mp hz
    have hp : i ∈ succ k ∧ z = G i := by
      change ⟨i, z⟩ₖ ∈ classFunctionRestriction G hG (succ k) at hi
      exact kpair_mem_classFunctionRestriction.mp hi
    exact hp.2.symm ▸ hValues i hp.1
  have hhM : h ∈ M := hM.assignment_mem hEmpty
    ⟨ω_succ_closed hk, mem_function_of_mem_function_of_subset hh hRangeSub⟩ (subset_refl M)
  have hRangeH : range h ∈ M := by
    simpa only [domain_inverse] using hM.domain (hM.inverse hhM)
  refine ⟨h, hhM, succ k, hM.naturals_subset hEmpty _ (ω_succ_closed hk),
    range h ∪ range f, hM.binaryUnion hRangeH hRangeF, ?_⟩
  apply boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk
  intro i hi
  exact ⟨f ‘ i, value_mem_range hf hi, hfP i hi⟩

/-- Actual local correctness for the fixed existing finite-iteration
formula. Step-value closure and per-step certificate closure are explicit
and separate. They must be proved for a concrete operation; membership
boundedness of its graph alone supplies neither premise. -/
theorem evalInSet_finiteIterationCertificateGraph_of_stepClosed {M : V}
    (hTrans : IsTransitive M) (hM : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hEmpty : (∅ : V) ∈ M) {φ : Semisentence ℒₛₑₜ 4} (hφ : IsMembershipBounded φ)
    (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, Semiformula.Eval (M := V) ![y, Y, x, c] Empty.elim φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) {a y k : V}
    (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (he : ∀ i, (![y, Y, a, k] : Fin 4 → V) i ∈ M)
    (hStepClosed : ∀ x ∈ M, F Y x ∈ M)
    (hCertificates : ∀ x ∈ M, ∃ c ∈ M,
      Semiformula.Eval (M := V) ![F Y x, Y, x, c] Empty.elim φ) :
    evalInSet M ![y, Y, a, k] Empty.elim (finiteIterationCertificateGraph φ) ↔
      k ∈ (ω : V) ∧ y = G k := by
  constructor
  · exact evalInSet_finiteIterationCertificateGraph_sound hTrans hφ F Y hStep G hG
      hZero hSucc he
  · rintro ⟨hk, rfl⟩
    have hValues := finiteIteration_values_mem_of_stepClosed G hG (F Y) hZero hSucc
      (he 2) hStepClosed
    have hCert (i : V) (hi : i ∈ k) :
        ∃ c ∈ M, Semiformula.Eval (M := V) ![G (succ i), Y, G i, c] Empty.elim φ := by
      have hiω := IsOrdinal.ω.transitive _ hk i hi
      rw [hSucc i hiω]
      exact hCertificates (G i) (hValues i hiω)
    obtain ⟨h, hh, K, hK, U, hU, hAccept⟩ := exists_finiteIterationWitness_in_closedSet
      hM hEmpty φ Y G hG hk
      (fun i hi ↦ hValues i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi)) hCert
    apply (evalInSet_finiteIterationCertificateGraph_iff
      (fun A hA b hb ↦ hTrans.transitive A hA b hb) hφ _ he).mpr
    exact ⟨h, hh, K, hK, U, hU, by simpa [hZero] using hAccept⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelMembershipTupleExpressions -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def dropSecond (n : ℕ) : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private theorem prod_extend_spec {n : ℕ} (E : GodelExpr (Fin (n + 1)))
    (hE : ∀ A : Fin (n + 1) → V, E.eval A ⊆ godelTupleProduct A)
    (A : Fin (n + 2) → V) :
    (.prod (E.rename Fin.succ) (.var 0) : GodelExpr (Fin (n + 2))).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 2) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈ (GodelExpr.prod (E.rename Fin.succ) (.var 0)).eval A ↔
          godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ) ∈
            E.eval (fun i : Fin (n + 1) ↦ A i.succ)) := by
  constructor
  · intro p hp
    change p ∈ (E.rename Fin.succ).eval A ×ˢ A 0 at hp
    rw [GodelExpr.eval_rename] at hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hE _ _ hx, hy⟩
  · intro e he
    change ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ), e 0⟩ₖ ∈
      (E.rename Fin.succ).eval A ×ˢ A 0 ↔ _
    rw [GodelExpr.eval_rename, kpair_mem_iff]
    exact and_iff_left (he 0)

private theorem insertSecond_spec {n : ℕ} (E : GodelExpr (Fin (n + 2)))
    (hE : ∀ A : Fin (n + 2) → V, E.eval A ⊆ godelTupleProduct A)
    (A : Fin (n + 3) → V) :
    (.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)) :
      GodelExpr (Fin (n + 3))).eval A ⊆ godelTupleProduct A ∧
      ∀ e : Fin (n + 3) → V, (∀ i, e i ∈ A i) →
        (godelTupleCode e ∈
          (GodelExpr.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1))).eval A ↔
          godelTupleCode (e ∘ dropSecond n) ∈ E.eval (A ∘ dropSecond n)) := by
  let B : Fin (n + 2) → V := A 0 :> (fun i : Fin (n + 1) ↦ A i.succ.succ)
  have hA : A ∘ dropSecond n = B := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hRename : (E.rename (dropSecond n)).eval A = E.eval B := by
    rw [GodelExpr.eval_rename, hA]
  have hSmall : E.eval B ⊆ godelTupleProduct
      (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ A 0 := by
    have h := hE B
    rw [show B = A 0 :> (fun i : Fin (n + 1) ↦ A i.succ.succ) from rfl,
      godelTupleProduct_cons] at h
    exact h
  have hBound : (E.rename (dropSecond n)).eval A ×ˢ A 1 ⊆
      (godelTupleProduct (fun i : Fin (n + 1) ↦ A i.succ.succ) ×ˢ A 0) ×ˢ A 1 := by
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    rw [hRename] at hx
    exact kpair_mem_iff.mpr ⟨hSmall _ hx, hy⟩
  constructor
  · change tripleSwap ((E.rename (dropSecond n)).eval A ×ˢ A 1) ⊆ _
    have h := tripleSwap_mono hBound
    rw [tripleSwap_prod] at h
    exact h
  · intro e he
    change ⟨⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ), e 1⟩ₖ, e 0⟩ₖ ∈
      tripleSwap ((E.rename (dropSecond n)).eval A ×ˢ A 1) ↔ _
    rw [ktriple_mem_tripleSwap_iff, kpair_mem_iff, GodelExpr.eval_rename]
    have hCode : godelTupleCode (e ∘ dropSecond n) =
        ⟨godelTupleCode (fun i : Fin (n + 1) ↦ e i.succ.succ), e 0⟩ₖ := rfl
    rw [hCode]
    exact and_iff_left (he 1)

/-- Every distinct-coordinate membership test has a genuine finite
expression in the ten operations. The expression is uniform in all
carriers. Its value contains only well-formed tuples from their box. -/
theorem exists_godelMembershipTupleExpr {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V,
      E.eval A ⊆ godelTupleProduct A ∧
        ∀ e : Fin (n + 1) → V, (∀ k, e k ∈ A k) →
          (godelTupleCode e ∈ E.eval A ↔ e i ∈ e j) := by
  induction n with
  | zero =>
    have hi : i = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) i
    have hj : j = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) j
    exact (hij (hi.trans hj.symm)).elim
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j =>
        cases n with
        | zero =>
          have hj : j = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) j
          subst j
          exact ⟨adjacentMembershipTupleExpr 0 true, fun A ↦
            adjacentMembershipTupleExpr_spec 0 true A⟩
        | succ n =>
          cases j using Fin.cases with
          | zero =>
            exact ⟨adjacentMembershipTupleExpr (n + 1) true,
              fun A ↦ adjacentMembershipTupleExpr_spec (n + 1) true A⟩
          | succ j =>
            obtain ⟨E, hE⟩ := ih 0 j.succ (by intro h; have hv := congrArg Fin.val h; simp at hv)
            refine ⟨.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)), ?_⟩
            intro A
            obtain ⟨hSub, hMem⟩ := insertSecond_spec E (fun B ↦ (hE B).1) A
            refine ⟨hSub, fun e he ↦ (hMem e he).trans ?_⟩
            exact (hE (A ∘ dropSecond n)).2 (e ∘ dropSecond n) (fun k ↦ he _)
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        cases n with
        | zero =>
          have hi : i = 0 := Fin.cases rfl (fun k ↦ Fin.elim0 k) i
          subst i
          exact ⟨adjacentMembershipTupleExpr 0 false, fun A ↦
            adjacentMembershipTupleExpr_spec 0 false A⟩
        | succ n =>
          cases i using Fin.cases with
          | zero =>
            exact ⟨adjacentMembershipTupleExpr (n + 1) false,
              fun A ↦ adjacentMembershipTupleExpr_spec (n + 1) false A⟩
          | succ i =>
            obtain ⟨E, hE⟩ := ih i.succ 0 (by intro h; have hv := congrArg Fin.val h; simp at hv)
            refine ⟨.tripleSwap (.prod (E.rename (dropSecond n)) (.var 1)), ?_⟩
            intro A
            obtain ⟨hSub, hMem⟩ := insertSecond_spec E (fun B ↦ (hE B).1) A
            refine ⟨hSub, fun e he ↦ (hMem e he).trans ?_⟩
            exact (hE (A ∘ dropSecond n)).2 (e ∘ dropSecond n) (fun k ↦ he _)
      | succ j =>
        obtain ⟨E, hE⟩ := ih i j (fun h ↦ hij (congrArg Fin.succ h))
        refine ⟨.prod (E.rename Fin.succ) (.var 0), ?_⟩
        intro A
        obtain ⟨hSub, hMem⟩ := prod_extend_spec E (fun B ↦ (hE B).1) A
        refine ⟨hSub, fun e he ↦ (hMem e he).trans ?_⟩
        exact (hE (fun k ↦ A k.succ)).2 (fun k ↦ e k.succ) (fun k ↦ he k.succ)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleLimitOperations -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed externally finite number of successor stages. This notation
does not assert an externally finite bound on native expression depths. -/
noncomputable def constructibleStageAdvance (α : V) : ℕ → V
  | 0 => α
  | k + 1 => succ (constructibleStageAdvance α k)

@[simp] theorem constructibleStageAdvance_zero (α : V) :
    constructibleStageAdvance α 0 = α := rfl

@[simp] theorem constructibleStageAdvance_succ (α : V) (k : ℕ) :
    constructibleStageAdvance α (k + 1) = succ (constructibleStageAdvance α k) := rfl

theorem constructibleStageAdvance_isOrdinal {α : V} (hα : IsOrdinal α) (k : ℕ) :
    IsOrdinal (constructibleStageAdvance α k) := by
  induction k with
  | zero => exact hα
  | succ k ih => exact ih.succ

theorem constructibleHierarchy_advance_mono {α : V} (hα : IsOrdinal α)
    {k l : ℕ} (hkl : k ≤ l) :
    constructibleHierarchy (constructibleStageAdvance α k) ⊆
      constructibleHierarchy (constructibleStageAdvance α l) := by
  induction l, hkl using Nat.le_induction with
  | base => exact subset_refl _
  | succ l _hl ih =>
      exact subset_trans ih
        (constructibleHierarchy_subset_succ (constructibleStageAdvance_isOrdinal hα l))

theorem constructibleStageAdvance_mem_limit {α δ : V}
    (hδ : IsLimitOrdinal δ) (hαδ : α ∈ δ) (k : ℕ) :
    constructibleStageAdvance α k ∈ δ := by
  induction k with
  | zero => exact hαδ
  | succ k ih => exact hδ.succ_mem ih

/-- A bounded operation presentation defines its output over any
transitive carrier containing the parameters and every output element.
This uses only fixed-formula bounded absoluteness and native Def admission. -/
theorem MembershipBoundedOperationPresentation.mem_definablePowerSet_of_subset
    {k : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedOperationPresentation Empty F) {M : V}
    (hM : IsTransitive M) (e : Fin k → V) (he : ∀ i, e i ∈ M)
    (hSub : F e ⊆ M) : F e ∈ definablePowerSet M := by
  let t : Fin k → Semiterm ℒₛₑₜ Empty (k + 1) := fun i ↦ .bvar i.succ
  let φ := C.mem (#0 : Semiterm ℒₛₑₜ Empty (k + 1)) t
  have hφ : IsMembershipBounded φ := C.mem_bounded #0 t
  apply mem_definablePowerSet_of_evalInSet φ e he hSub
  intro x hx
  rw [hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    (x :> e) Empty.elim
    (Fin.cases hx (fun i ↦ he i)) (fun i ↦ Empty.elim i)]
  exact (C.eval_mem #0 t (x :> e) Empty.elim).symm

theorem MembershipBoundedOperationPresentation.mem_constructibleHierarchy_succ
    {k : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedOperationPresentation Empty F) {α : V}
    (hα : IsOrdinal α) (e : Fin k → V)
    (he : ∀ i, e i ∈ constructibleHierarchy α)
    (hSub : F e ⊆ constructibleHierarchy α) :
    F e ∈ constructibleHierarchy (succ α) := by
  rw [constructibleHierarchy_succ hα]
  exact C.mem_definablePowerSet_of_subset (constructibleHierarchy_isTransitive hα) e he hSub

theorem doubleton_mem_constructibleHierarchy_succ {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    doubleton x y ∈ constructibleHierarchy (succ α) := by
  apply (godelDoubletonPresentation (V := V) Empty).mem_constructibleHierarchy_succ
    hα ![x, y] (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
  intro z hz
  exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hx) (fun h ↦ h ▸ hy)

/-- Kuratowski pairing costs two successor stages, uniformly in its inputs. -/
theorem kpair_mem_constructibleHierarchy_advance_two {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    (⟨x, y⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 2) := by
  have hSingleton : ({x} : V) ∈ constructibleHierarchy (succ α) :=
    doubleton_mem_constructibleHierarchy_succ hα hx hx
  have hDoubleton := doubleton_mem_constructibleHierarchy_succ hα hx hy
  simpa only [constructibleStageAdvance, SetTheory.kpair, pair_eq_doubleton] using
    doubleton_mem_constructibleHierarchy_succ hα.succ hSingleton hDoubleton

/-- A left-nested triple costs four successor stages. -/
theorem ktriple_mem_constructibleHierarchy_advance_four {α x y z : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) (hz : z ∈ constructibleHierarchy α) :
    (⟨⟨x, y⟩ₖ, z⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hPair := kpair_mem_constructibleHierarchy_advance_two hα hx hy
  have hz' := constructibleHierarchy_advance_mono hα (show 0 ≤ 2 by decide) z hz
  simpa only [constructibleStageAdvance] using
    kpair_mem_constructibleHierarchy_advance_two
      (constructibleStageAdvance_isOrdinal hα 2) hPair hz'

private theorem coordinates_mem_transitive {M x y : V} (hM : IsTransitive M)
    (hPair : (⟨x, y⟩ₖ : V) ∈ M) : x ∈ M ∧ y ∈ M := by
  have hDoubleton : doubleton x y ∈ M :=
    hM.transitive _ hPair _ (by simp [SetTheory.kpair, ← pair_eq_doubleton])
  exact ⟨hM.transitive _ hDoubleton _ (by simp),
    hM.transitive _ hDoubleton _ (by simp)⟩

private noncomputable def binaryPresentation (i : Fin 5) :
    MembershipBoundedOperationPresentation (V := V) Empty
      (fun e : Fin 2 → V ↦ godelBinaryOperation i (e 0) (e 1)) := by
  exact Fin.cases (godelDoubletonPresentation Empty)
    (Fin.cases (godelProdPresentation Empty)
      (Fin.cases (godelMembershipRestrictionPresentation Empty)
        (Fin.cases (godelDiffPresentation Empty)
          (Fin.cases (godelInterPresentation Empty) (fun j ↦ Fin.elim0 j))))) i

private noncomputable def unaryPresentation (i : Fin 5) :
    MembershipBoundedOperationPresentation (V := V) Empty
      (fun e : Fin 1 → V ↦ godelUnaryOperation i (e 0)) := by
  exact Fin.cases (godelSUnionPresentation Empty)
    (Fin.cases (godelDomainPresentation Empty)
      (Fin.cases (godelInversePresentation Empty)
        (Fin.cases (godelTripleCyclePresentation Empty)
          (Fin.cases (godelTripleSwapPresentation Empty) (fun j ↦ Fin.elim0 j))))) i

private theorem binary_subset_four (i : Fin 5) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    godelBinaryOperation i x y ⊆ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp := constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide)
  have hPair {a b : V} (ha : a ∈ x) (hb : b ∈ y) :
      (⟨a, b⟩ₖ : V) ∈ constructibleHierarchy (constructibleStageAdvance α 4) :=
    constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _
      (kpair_mem_constructibleHierarchy_advance_two hα
        (hTrans.transitive _ hx _ ha) (hTrans.transitive _ hy _ hb))
  fin_cases i
  · intro z hz
    exact (mem_doubleton_iff.mp hz).elim (fun h ↦ h ▸ hUp _ hx) (fun h ↦ h ▸ hUp _ hy)
  · intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hz
    exact hPair ha hb
  · intro z hz
    obtain ⟨a, ha, b, hb, _hab, rfl⟩ := mem_membershipRestriction_iff.mp hz
    exact hPair ha hb
  · intro z hz
    exact hUp z (hTrans.transitive _ hx z (mem_sdiff_iff.mp hz).1)
  · intro z hz
    exact hUp z (hTrans.transitive _ hx z (mem_inter_iff.mp hz).1)

private theorem unary_subset_four (i : Fin 5) {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) :
    godelUnaryOperation i x ⊆ constructibleHierarchy (constructibleStageAdvance α 4) := by
  have hTrans := constructibleHierarchy_isTransitive hα
  have hUp := constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide)
  have hRow {a b : V} (h : (⟨a, b⟩ₖ : V) ∈ x) :
      a ∈ constructibleHierarchy α ∧ b ∈ constructibleHierarchy α :=
    coordinates_mem_transitive hTrans (hTrans.transitive _ hx _ h)
  have hTriple {a b c : V} (h : (⟨⟨a, b⟩ₖ, c⟩ₖ : V) ∈ x) :
      a ∈ constructibleHierarchy α ∧ b ∈ constructibleHierarchy α ∧
        c ∈ constructibleHierarchy α := by
    have hOuter := hRow h
    have hInner := coordinates_mem_transitive hTrans hOuter.1
    exact ⟨hInner.1, hInner.2, hOuter.2⟩
  fin_cases i
  · intro z hz
    obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
    exact hUp z (hTrans.transitive _ (hTrans.transitive _ hx _ hw) _ hz)
  · intro z hz
    obtain ⟨b, h⟩ := mem_domain_iff.mp hz
    exact hUp z (hRow h).1
  · intro z hz
    obtain ⟨a, b, h, rfl⟩ := mem_inverse_iff.mp hz
    exact constructibleHierarchy_advance_mono hα (show 2 ≤ 4 by decide) _
      (kpair_mem_constructibleHierarchy_advance_two hα (hRow h).2 (hRow h).1)
  · intro z hz
    obtain ⟨a, b, c, h, rfl⟩ := mem_tripleCycle_iff.mp hz
    exact ktriple_mem_constructibleHierarchy_advance_four hα
      (hTriple h).2.2 (hTriple h).1 (hTriple h).2.1
  · intro z hz
    obtain ⟨a, b, c, h, rfl⟩ := mem_tripleSwap_iff.mp hz
    exact ktriple_mem_constructibleHierarchy_advance_four hα
      (hTriple h).1 (hTriple h).2.2 (hTriple h).2.1

/-- Every binary primitive has a fixed five-successor bound on L stages. -/
theorem godelBinaryOperation_mem_constructibleHierarchy_advance (i : Fin 5) {α x y : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α)
    (hy : y ∈ constructibleHierarchy α) :
    godelBinaryOperation i x y ∈
      constructibleHierarchy (constructibleStageAdvance α 5) := by
  apply (binaryPresentation i).mem_constructibleHierarchy_succ
    (constructibleStageAdvance_isOrdinal hα 4) ![x, y]
  · exact Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hx)
      (Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hy)
        (fun j ↦ Fin.elim0 j))
  · exact binary_subset_four i hα hx hy

/-- Every unary primitive has the same fixed five-successor bound. -/
theorem godelUnaryOperation_mem_constructibleHierarchy_advance (i : Fin 5) {α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleHierarchy α) :
    godelUnaryOperation i x ∈ constructibleHierarchy (constructibleStageAdvance α 5) := by
  apply (unaryPresentation i).mem_constructibleHierarchy_succ
    (constructibleStageAdvance_isOrdinal hα 4) ![x]
  · exact Fin.cases (constructibleHierarchy_advance_mono hα (show 0 ≤ 4 by decide) _ hx)
      (fun j ↦ Fin.elim0 j)
  · exact unary_subset_four i hα hx

private theorem common_limit_stage {δ x y : V} (hδ : IsLimitOrdinal δ)
    (hx : x ∈ constructibleHierarchy δ) (hy : y ∈ constructibleHierarchy δ) :
    ∃ α ∈ δ, x ∈ constructibleHierarchy α ∧ y ∈ constructibleHierarchy α := by
  obtain ⟨α, hαδ, hx⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
  obtain ⟨β, hβδ, hy⟩ := (mem_constructibleHierarchy_limit hδ).mp hy
  let := hδ.1.of_mem hαδ
  let := hδ.1.of_mem hβδ
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · exact ⟨β, hβδ, constructibleHierarchy_mono inferInstance inferInstance h _ hx, hy⟩
  · exact ⟨α, hαδ, hx, constructibleHierarchy_mono inferInstance inferInstance h _ hy⟩

/-- Every limit L stage is closed under the ten primitives, choice-free.
No local ZF model assumption or collection of an entire omega-hull is used. -/
theorem constructibleHierarchy_limit_godelClosed {δ : V} (hδ : IsLimitOrdinal δ) :
    IsClosedUnderGodelOperations (fun x ↦ x ∈ constructibleHierarchy δ) := by
  have hBinary (i : Fin 5) {x y : V} (hx : x ∈ constructibleHierarchy δ)
      (hy : y ∈ constructibleHierarchy δ) :
      godelBinaryOperation i x y ∈ constructibleHierarchy δ := by
    obtain ⟨α, hαδ, hx, hy⟩ := common_limit_stage hδ hx hy
    exact (mem_constructibleHierarchy_limit hδ).mpr
      ⟨constructibleStageAdvance α 5, constructibleStageAdvance_mem_limit hδ hαδ 5,
        godelBinaryOperation_mem_constructibleHierarchy_advance i (hδ.1.of_mem hαδ) hx hy⟩
  have hUnary (i : Fin 5) {x : V} (hx : x ∈ constructibleHierarchy δ) :
      godelUnaryOperation i x ∈ constructibleHierarchy δ := by
    obtain ⟨α, hαδ, hx⟩ := (mem_constructibleHierarchy_limit hδ).mp hx
    exact (mem_constructibleHierarchy_limit hδ).mpr
      ⟨constructibleStageAdvance α 5, constructibleStageAdvance_mem_limit hδ hαδ 5,
        godelUnaryOperation_mem_constructibleHierarchy_advance i (hδ.1.of_mem hαδ) hx⟩
  exact ⟨hBinary 0, hBinary 1, hBinary 2, hBinary 3, hBinary 4,
    hUnary 0, hUnary 1, hUnary 2, hUnary 3, hUnary 4⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelBoundedComprehension -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A single finite expression works for every tuple box. Its output has
no junk tuples, and membership on tuples is exactly the given predicate.
Unused coordinates and empty carriers are permitted. -/
def IsGodelTupleRepresentable {n : ℕ} (P : (Fin (n + 1) → V) → Prop) : Prop :=
  ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V,
    E.eval A ⊆ godelTupleProduct A ∧
      ∀ e, (∀ i, e i ∈ A i) → (godelTupleCode e ∈ E.eval A ↔ P e)

namespace IsGodelTupleRepresentable
variable {n : ℕ} {P Q : (Fin (n + 1) → V) → Prop}

theorem congr (hP : IsGodelTupleRepresentable P) (h : ∀ e, P e ↔ Q e) :
    IsGodelTupleRepresentable Q := by
  obtain ⟨E, hE⟩ := hP
  exact ⟨E, fun A ↦ ⟨(hE A).1, fun e he ↦ ((hE A).2 e he).trans (h e)⟩⟩

theorem truth : IsGodelTupleRepresentable (fun _ : Fin (n + 1) → V ↦ True) := by
  refine ⟨GodelExpr.tupleProduct GodelExpr.var, ?_⟩
  intro A
  simp only [GodelExpr.eval_tupleProduct, GodelExpr.eval]
  exact ⟨subset_refl _, fun e he ↦ iff_of_true
    ((godelTupleCode_mem_godelTupleProduct_iff A e).mpr he) trivial⟩

theorem neg (hP : IsGodelTupleRepresentable P) :
    IsGodelTupleRepresentable (fun e ↦ ¬P e) := by
  obtain ⟨E, hE⟩ := hP
  refine ⟨.diff (GodelExpr.tupleProduct GodelExpr.var) E, ?_⟩
  intro A
  simp only [GodelExpr.eval, GodelExpr.eval_tupleProduct]
  refine ⟨fun z hz ↦ (mem_sdiff_iff.mp hz).1, ?_⟩
  intro e he
  rw [mem_sdiff_iff, (hE A).2 e he]
  exact and_iff_right ((godelTupleCode_mem_godelTupleProduct_iff A e).mpr he)

theorem falsity : IsGodelTupleRepresentable (fun _ : Fin (n + 1) → V ↦ False) :=
  (truth (V := V) (n := n)).neg.congr (fun _ ↦ not_true)

theorem and (hP : IsGodelTupleRepresentable P) (hQ : IsGodelTupleRepresentable Q) :
    IsGodelTupleRepresentable (fun e ↦ P e ∧ Q e) := by
  obtain ⟨E, hE⟩ := hP
  obtain ⟨F, hF⟩ := hQ
  refine ⟨.inter E F, ?_⟩
  intro A
  change E.eval A ∩ F.eval A ⊆ _ ∧ _
  refine ⟨fun z hz ↦ (hE A).1 z (mem_inter_iff.mp hz).1, ?_⟩
  intro e he
  change godelTupleCode e ∈ E.eval A ∩ F.eval A ↔ _
  rw [mem_inter_iff, (hE A).2 e he, (hF A).2 e he]

theorem or (hP : IsGodelTupleRepresentable P) (hQ : IsGodelTupleRepresentable Q) :
    IsGodelTupleRepresentable (fun e ↦ P e ∨ Q e) := by
  obtain ⟨E, hE⟩ := hP
  obtain ⟨F, hF⟩ := hQ
  refine ⟨E.binaryUnion F, ?_⟩
  intro A
  rw [GodelExpr.eval_binaryUnion]
  refine ⟨?_, ?_⟩
  · intro z hz
    exact (mem_union_iff.mp hz).elim ((hE A).1 z) ((hF A).1 z)
  · intro e he
    rw [mem_union_iff, (hE A).2 e he, (hF A).2 e he]

theorem membership (i j : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ e i ∈ e j) := by
  by_cases hij : i = j
  · subst j
    exact (falsity (V := V) (n := n)).congr (fun e ↦
      iff_of_false id (mem_irrefl (e i)))
  · exact exists_godelMembershipTupleExpr i j hij

/-- A new witness ranges over the union of its bounding coordinate's
carrier. Intersecting with the membership relation enforces its actual
bound, and domain removes precisely this last tuple coordinate. -/
theorem boundedExists {P : (Fin (n + 2) → V) → Prop}
    (hP : IsGodelTupleRepresentable P) (i : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e ↦ ∃ x ∈ e i, P (x :> e)) := by
  obtain ⟨E, hE⟩ := hP
  obtain ⟨M, hM⟩ := membership (V := V) (n := n + 1) 0 i.succ
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.sUnion (.var i)) GodelExpr.var
  let R : GodelExpr (Fin (n + 1)) := .inter (E.subst σ) (M.subst σ)
  have hEval (A : Fin (n + 1) → V) :
      R.eval A = E.eval ((⋃ˢ (A i)) :> A) ∩ M.eval ((⋃ˢ (A i)) :> A) := by
    have hσ : (fun j ↦ (σ j).eval A) = ((⋃ˢ (A i)) :> A) := by
      funext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    simp only [R, GodelExpr.eval, GodelExpr.eval_subst, hσ]
  refine ⟨.domain R, ?_⟩
  intro A
  change domain (R.eval A) ⊆ _ ∧ _
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨w, hw⟩ := mem_domain_iff.mp hz
    rw [hEval] at hw
    have hBox := (hE ((⋃ˢ (A i)) :> A)).1 _ (mem_inter_iff.mp hw).1
    change ⟨z, w⟩ₖ ∈ godelTupleProduct A ×ˢ (⋃ˢ (A i)) at hBox
    exact (kpair_mem_iff.mp hBox).1
  · intro e he
    change godelTupleCode e ∈ domain (R.eval A) ↔ _
    rw [mem_domain_iff]
    constructor
    · rintro ⟨w, hw⟩
      rw [hEval] at hw
      obtain ⟨hwE, hwM⟩ := mem_inter_iff.mp hw
      have hBox := (hE ((⋃ˢ (A i)) :> A)).1 _ hwE
      change ⟨godelTupleCode e, w⟩ₖ ∈ godelTupleProduct A ×ˢ (⋃ˢ (A i)) at hBox
      have hwC := (kpair_mem_iff.mp hBox).2
      have he' : ∀ j, (w :> e) j ∈ ((⋃ˢ (A i)) :> A) j := Fin.cases hwC he
      exact ⟨w, ((hM _).2 (w :> e) he').mp hwM,
        ((hE _).2 (w :> e) he').mp hwE⟩
    · rintro ⟨w, hwi, hwP⟩
      have hwC : w ∈ ⋃ˢ (A i) := mem_sUnion_iff.mpr ⟨e i, he i, hwi⟩
      have he' : ∀ j, (w :> e) j ∈ ((⋃ˢ (A i)) :> A) j := Fin.cases hwC he
      refine ⟨w, ?_⟩
      rw [hEval]
      exact mem_inter_iff.mpr ⟨((hE _).2 (w :> e) he').mpr hwP,
        ((hM _).2 (w :> e) he').mpr hwi⟩

theorem boundedForall {P : (Fin (n + 2) → V) → Prop}
    (hP : IsGodelTupleRepresentable P) (i : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e ↦ ∀ x ∈ e i, P (x :> e)) :=
  (hP.neg.boundedExists i).neg.congr (fun _ ↦ by simp)

/-- Extensional equality is obtained from two bounded counterexample
relations. This also covers repeated coordinates uniformly. -/
theorem equality (i j : Fin (n + 1)) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ e i = e j) := by
  have h₁ := (membership (V := V) (n := n + 1) 0 j.succ).neg.boundedExists i
  have h₂ := (membership (V := V) (n := n + 1) 0 i.succ).neg.boundedExists j
  apply (h₁.neg.and h₂.neg).congr
  intro e
  change ((¬∃ z ∈ e i, z ∉ e j) ∧ (¬∃ z ∈ e j, z ∉ e i)) ↔ e i = e j
  constructor
  · rintro ⟨h₁, h₂⟩
    apply subset_antisymm
    · intro z hz
      by_contra h
      exact h₁ ⟨z, hz, h⟩
    · intro z hz
      by_contra h
      exact h₂ ⟨z, hz, h⟩
  · intro h
    rw [h]
    exact ⟨fun ⟨z, hz, hnz⟩ ↦ hnz hz, fun ⟨z, hz, hnz⟩ ↦ hnz hz⟩

end IsGodelTupleRepresentable

end
end FFL.FirstOrder.SetTheory

/-! ### GodelBoundedFormulaCompilation -/

namespace FFL.FirstOrder.SetTheory
section

/-- In the pure membership language with no free names, a term is
exactly one of the existing bound variables. -/
def closedSetTermIndex {ξ : Type*} [_root_.IsEmpty ξ] {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) : Fin n :=
  match t with
  | .bvar i => i
  | .fvar i => _root_.IsEmpty.elim inferInstance i
  | .func f _ => Empty.elim f

@[simp] theorem closedSetTermIndex_bvar {ξ : Type*} [_root_.IsEmpty ξ] {n : ℕ} (i : Fin n) :
    closedSetTermIndex (#i : Semiterm ℒₛₑₜ ξ n) = i := rfl

variable {V : Type*} [SetStructure V]

@[simp] theorem eval_closedSetTermIndex {ξ : Type*} [_root_.IsEmpty ξ] {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    t.val e ε = e (closedSetTermIndex t) := by
  cases t with
  | bvar i => rfl
  | fvar i => exact _root_.IsEmpty.elim inferInstance i
  | func f _ => exact Empty.elim f

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem godelAtomicTupleRepresentable {ξ : Type*} [_root_.IsEmpty ξ] {n k : ℕ}
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → Semiterm ℒₛₑₜ ξ (n + 1)) (ε : ξ → V) :
    IsGodelTupleRepresentable
      (fun e : Fin (n + 1) → V ↦ Semiformula.Eval (M := V) e ε (.rel r v)) := by
  cases r with
  | eq =>
    apply (IsGodelTupleRepresentable.equality (closedSetTermIndex (v 0))
      (closedSetTermIndex (v 1))).congr
    intro e
    change _ ↔ (v 0).val e ε = (v 1).val e ε
    simp only [eval_closedSetTermIndex]
  | mem =>
    apply (IsGodelTupleRepresentable.membership (closedSetTermIndex (v 0))
      (closedSetTermIndex (v 1))).congr
    intro e
    change _ ↔ (v 0).val e ε ∈ (v 1).val e ε
    simp only [eval_closedSetTermIndex]

/-- The positive-arity comprehension property. At arity zero there is
no input from which the ten positive-arity operations could construct a
constant, so no assertion is made. This arity-uniform form permits a
direct induction on the existing bounded syntax, without normalization. -/
def GodelFormulaRepresentable {ξ : Type*} :
    {n : ℕ} → Semiformula ℒₛₑₜ ξ n → (ξ → V) → Prop
  | 0, _, _ => True
  | n + 1, φ, ε => IsGodelTupleRepresentable
      (fun e : Fin (n + 1) → V ↦ Semiformula.Eval (M := V) e ε φ)

theorem IsMembershipBounded.godelFormulaRepresentable {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ) :
    ∀ (_ : _root_.IsEmpty ξ) (ε : ξ → V), GodelFormulaRepresentable φ ε := by
  induction hφ with
  | @verum n =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact IsGodelTupleRepresentable.truth
  | @falsum n =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact IsGodelTupleRepresentable.falsity
  | @rel n k r v =>
    intro hξ ε
    let := hξ
    cases n with
    | zero => trivial
    | succ n => exact godelAtomicTupleRepresentable r v ε
  | @nrel n k r v =>
    intro hξ ε
    let := hξ
    cases n with
    | zero => trivial
    | succ n => exact (godelAtomicTupleRepresentable r v ε).neg
  | @and n φ ψ _ _ ihφ ihψ =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact (ihφ hξ ε).and (ihψ hξ ε)
  | @or n φ ψ _ _ ihφ ihψ =>
    intro hξ ε
    cases n with
    | zero => trivial
    | succ n => exact (ihφ hξ ε).or (ihψ hξ ε)
  | @ball n t φ _ ih =>
    intro hξ ε
    let := hξ
    cases n with
    | zero => trivial
    | succ n =>
      exact ((ih hξ ε).boundedForall (closedSetTermIndex t)).congr
        (fun e ↦ by simp only [eval_membershipBall, eval_closedSetTermIndex])
  | @bex n t φ _ ih =>
    intro hξ ε
    let := hξ
    cases n with
    | zero => trivial
    | succ n =>
      exact ((ih hξ ε).boundedExists (closedSetTermIndex t)).congr
        (fun e ↦ by simp only [eval_membershipBex, eval_closedSetTermIndex])

/-- Every fixed membership-bounded predicate on a positive finite tuple
is represented, on all carrier boxes at once, by a finite expression in
the ten operations. Repeated or unused variables need no extra premise. -/
theorem IsMembershipBounded.godelTupleRepresentable {n : ℕ}
    {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsGodelTupleRepresentable (fun e : Fin (n + 1) → V ↦ V ⊧/e φ) :=
  hφ.godelFormulaRepresentable inferInstance Empty.elim

/-- Exact comprehension, including absence of malformed output rows.
The expression is independent of the supplied sets. -/
theorem exists_godelBoundedTupleExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ A : Fin (n + 1) → V, ∀ z : V,
      z ∈ E.eval A ↔ ∃ e : Fin (n + 1) → V,
        (∀ i, e i ∈ A i) ∧ z = godelTupleCode e ∧ V ⊧/e φ := by
  obtain ⟨E, hE⟩ := hφ.godelTupleRepresentable (V := V)
  refine ⟨E, ?_⟩
  intro A z
  constructor
  · intro hz
    obtain ⟨e, he, rfl⟩ := mem_godelTupleProduct_iff.mp ((hE A).1 z hz)
    exact ⟨e, he, rfl, ((hE A).2 e he).mp hz⟩
  · rintro ⟨e, he, rfl, hφ⟩
    exact ((hE A).2 e he).mpr hφ

end
end FFL.FirstOrder.SetTheory

/-! ### GodelBoundedSeparation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Closure under the ten operations implies ambient bounded Separation.
The class need not be transitive or even definable. A redundant singleton
coordinate makes range uniformly extract the distinguished variable,
including when there are no other parameters. -/
theorem IsClosedUnderGodelOperations.exists_bounded_separation {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ)
    {X : V} (hX : U X) (e : Fin n → V) (he : ∀ i, U (e i)) :
    ∃ Y : V, U Y ∧ ∀ z : V, z ∈ Y ↔ z ∈ X ∧ V ⊧/(z :> e) φ := by
  let σ : Fin (n + 1) → Semiterm ℒₛₑₜ Empty (n + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  let ψ := φ.subst σ
  have hψ : IsMembershipBounded ψ := hφ.subst σ
  obtain ⟨E, hE⟩ := exists_godelBoundedTupleExpr (V := V) ψ hψ
  let A : Fin (n + 2) → V := X :> ({X} : V) :> (fun i ↦ {e i})
  have hAU : ∀ i, U (A i) := by
    intro i
    exact Fin.cases hX (Fin.cases (hU.doubleton hX hX)
      (fun j ↦ hU.doubleton (he j) (he j))) i
  have hR : U (E.eval A) := hU.expression_mem E A hAU
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ A i) :
      V ⊧/v ψ ↔ V ⊧/(v 0 :> e) φ := by
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hValues : Semiterm.val v Empty.elim ∘ σ = (v 0 :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ hParams j) i
    change Semiformula.Evalb (M := V) v (φ.subst σ) ↔ _
    rw [Semiformula.eval_substs, hValues]
  refine ⟨range (E.eval A), by simpa only [domain_inverse] using hU.domain (hU.inverse hR), ?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨p, hp⟩ := mem_range_iff.mp hz
    obtain ⟨v, hv, hCode, hφv⟩ := (hE A ⟨p, z⟩ₖ).mp hp
    have hzv : z = v 0 := by
      change ⟨p, z⟩ₖ = ⟨godelTupleCode (fun i : Fin (n + 1) ↦ v i.succ), v 0⟩ₖ at hCode
      exact (kpair_iff.mp hCode).2
    rw [hzv]
    exact ⟨hv 0, (hInterpret v hv).mp hφv⟩
  · rintro ⟨hz, hφz⟩
    let v : Fin (n + 2) → V := z :> X :> e
    have hv : ∀ i, v i ∈ A i := by
      intro i
      exact Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun j ↦ mem_singleton_iff.mpr rfl)) i
    apply mem_range_iff.mpr
    refine ⟨godelTupleCode (X :> e), ?_⟩
    apply (hE A ⟨godelTupleCode (X :> e), z⟩ₖ).mpr
    exact ⟨v, hv, rfl, (hInterpret v hv).mpr hφz⟩

/-- Full free-name version: arbitrary assignments are allowed, while
only the finitely many names occurring in the formula are used by the
finite-operation construction. This is a schema, not uniform native
truth for internally coded formulas. -/
theorem IsClosedUnderGodelOperations.exists_syntactic_bounded_separation
    {U : V → Prop} (hU : IsClosedUnderGodelOperations U)
    (φ : Semiproposition ℒₛₑₜ 1) (hφ : IsMembershipBounded φ)
    {X : V} (hX : U X) (ε : ℕ → V) (hε : ∀ i, U (ε i)) :
    ∃ Y : V, U Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ Semiformula.Eval (M := V) ![z] ε φ := by
  let p : Fin φ.fvSup → V := fun i ↦ ε i.val
  obtain ⟨Y, hY, hMem⟩ := hU.exists_bounded_separation
    (Semiformula.captureParameters φ) hφ.captureParameters hX p (fun i ↦ hε i.val)
  refine ⟨Y, hY, ?_⟩
  intro z
  apply (hMem z).trans
  apply and_congr Iff.rfl
  simpa only [Matrix.appendr_cons, Matrix.appendr_nil, p] using
    Semiformula.eval_captureParameters (M := V) φ ![z] ε

end
end FFL.FirstOrder.SetTheory

/-! ### GodelBoundedSubsetComprehension -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A fixed bounded formula has one finite expression for its subset
comprehension, uniformly in the carrier and every displayed parameter.
An unused carrier coordinate makes range extraction work also at n=0. -/
theorem exists_godelBoundedSubsetExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (hφ : IsMembershipBounded φ) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ (X : V) (e : Fin n → V) (z : V),
      z ∈ E.eval (X :> e) ↔ z ∈ X ∧ V ⊧/(z :> e) φ := by
  let τ : Fin (n + 1) → Semiterm ℒₛₑₜ Empty (n + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  obtain ⟨E, hE⟩ := exists_godelBoundedTupleExpr (V := V) (φ.subst τ) (hφ.subst τ)
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.var 0) (Fin.cases (GodelExpr.singleton (.var 0))
      (fun i ↦ GodelExpr.singleton (.var i.succ)))
  let F : GodelExpr (Fin (n + 1)) := (E.subst σ).range
  refine ⟨F, ?_⟩
  intro X e z
  let box : Fin (n + 2) → V := X :> ({X} : V) :> (fun i ↦ {e i})
  have hValues : (fun i ↦ (σ i).eval (X :> e)) = box := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hValue : F.eval (X :> e) = range (E.eval box) := by
    change (E.subst σ).range.eval (X :> e) = _
    rw [GodelExpr.eval_range, GodelExpr.eval_subst, hValues]
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ box i) :
      V ⊧/v (φ.subst τ) ↔ V ⊧/(v 0 :> e) φ := by
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hTerms : Semiterm.val v Empty.elim ∘ τ = (v 0 :> e) := by
      funext i
      exact Fin.cases rfl (fun j ↦ hParams j) i
    change Semiformula.Evalb (M := V) v (φ.subst τ) ↔ _
    rw [Semiformula.eval_substs, hTerms]
  rw [hValue, mem_range_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨v, hv, hCode, hφ⟩ := (hE box ⟨p, z⟩ₖ).mp hp
    have hzv : z = v 0 := by
      change ⟨p, z⟩ₖ = ⟨godelTupleCode (fun i : Fin (n + 1) ↦ v i.succ), v 0⟩ₖ at hCode
      exact (kpair_inj hCode).2
    rw [hzv]
    exact ⟨hv 0, (hInterpret v hv).mp hφ⟩
  · rintro ⟨hz, hφ⟩
    let v : Fin (n + 2) → V := z :> X :> e
    have hv : ∀ i, v i ∈ box i :=
      Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun _ ↦ mem_singleton_iff.mpr rfl))
    refine ⟨godelTupleCode (X :> e), ?_⟩
    apply (hE box ⟨godelTupleCode (X :> e), z⟩ₖ).mpr
    exact ⟨v, hv, rfl, (hInterpret v hv).mpr hφ⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelRelativizedComprehension -/

namespace FFL.FirstOrder.SetTheory
section

private def carrierFormulaRew (n : ℕ) :
    Rew ℒₛₑₜ (Option Empty) (n + 1) Empty (n + 2) :=
  Rew.bind (Fin.cases #0 (fun i ↦ #(i.succ.succ))) (fun _ ↦ #1)

private def carrierFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) := carrierFormulaRew n ▹ φ.relativizeToSet

private theorem carrierFormula_bounded {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) : IsMembershipBounded (carrierFormula φ) :=
  φ.relativizeToSet_membershipBounded.rew (carrierFormulaRew n)

variable {V : Type*} [SetStructure V]

private theorem eval_carrierFormula {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (A : V) (e : Fin n → V) (z : V) :
    V ⊧/(z :> A :> e) (carrierFormula φ) ↔
      evalInSet A (z :> e) Empty.elim φ := by
  rw [carrierFormula, Semiformula.eval_rew]
  have hb : (Semiterm.val (z :> A :> e) Empty.elim ∘
      carrierFormulaRew n ∘ Semiterm.bvar) = z :> e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hf : (Semiterm.val (z :> A :> e) Empty.elim ∘
      carrierFormulaRew n ∘ Semiterm.fvar) = setRelativizedAssignment A Empty.elim := by
    funext i
    cases i with
    | none => rfl
    | some i => exact Empty.elim i
  rw [hb, hf]
  rfl

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every fixed formula over the membership structure on A has a
uniform finite Gödel-expression comprehension. The expression takes
only A and the displayed finite tuple as inputs. Carrier and parameters
need not be transitive or belong to A for this semantic identity. -/
theorem exists_godelRelativizedSubsetExpr {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) :
    ∃ E : GodelExpr (Fin (n + 1)), ∀ (A : V) (e : Fin n → V) (z : V),
      z ∈ E.eval (A :> e) ↔ z ∈ A ∧ evalInSet A (z :> e) Empty.elim φ := by
  obtain ⟨E, hE⟩ := exists_godelBoundedTupleExpr (V := V)
    (carrierFormula φ) (carrierFormula_bounded φ)
  let σ : Fin (n + 2) → GodelExpr (Fin (n + 1)) :=
    Fin.cases (.var 0) (Fin.cases (GodelExpr.singleton (.var 0))
      (fun i ↦ GodelExpr.singleton (.var i.succ)))
  let F : GodelExpr (Fin (n + 1)) := (E.subst σ).range
  refine ⟨F, ?_⟩
  intro A e z
  let box : Fin (n + 2) → V := A :> ({A} : V) :> (fun i ↦ {e i})
  have hValues : (fun i ↦ (σ i).eval (A :> e)) = box := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hValue : F.eval (A :> e) = range (E.eval box) := by
    change (E.subst σ).range.eval (A :> e) = _
    rw [GodelExpr.eval_range, GodelExpr.eval_subst, hValues]
  have hInterpret (v : Fin (n + 2) → V) (hv : ∀ i, v i ∈ box i) :
      V ⊧/v (carrierFormula φ) ↔ evalInSet A (v 0 :> e) Empty.elim φ := by
    have hCarrier : v 1 = A := mem_singleton_iff.mp (hv 1)
    have hParams (i : Fin n) : v i.succ.succ = e i := mem_singleton_iff.mp (hv i.succ.succ)
    have hvEq : v = v 0 :> A :> e := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases hCarrier hParams j) i
    rw [hvEq]
    exact eval_carrierFormula φ A e (v 0)
  rw [hValue, mem_range_iff]
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨v, hv, hCode, hφ⟩ := (hE box ⟨p, z⟩ₖ).mp hp
    have hzv : z = v 0 := by
      change ⟨p, z⟩ₖ = ⟨godelTupleCode (fun i : Fin (n + 1) ↦ v i.succ), v 0⟩ₖ at hCode
      exact (kpair_inj hCode).2
    rw [hzv]
    exact ⟨hv 0, (hInterpret v hv).mp hφ⟩
  · rintro ⟨hz, hφ⟩
    let v : Fin (n + 2) → V := z :> A :> e
    have hv : ∀ i, v i ∈ box i :=
      Fin.cases hz (Fin.cases (mem_singleton_iff.mpr rfl)
        (fun _ ↦ mem_singleton_iff.mpr rfl))
    refine ⟨godelTupleCode (A :> e), ?_⟩
    apply (hE box ⟨godelTupleCode (A :> e), z⟩ₖ).mpr
    exact ⟨v, hv, rfl, (hInterpret v hv).mpr hφ⟩

/-- A class closed under the ten operations admits Separation for
every fixed formula relativized to any one of its carrier sets. The
class itself need not be transitive or definable. -/
theorem IsClosedUnderGodelOperations.exists_setFormula_separation
    {U : V → Prop} (hU : IsClosedUnderGodelOperations U) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) {A : V} (hA : U A)
    (e : Fin n → V) (he : ∀ i, U (e i)) :
    ∃ B : V, U B ∧ ∀ z : V,
      z ∈ B ↔ z ∈ A ∧ evalInSet A (z :> e) Empty.elim φ := by
  obtain ⟨E, hE⟩ := exists_godelRelativizedSubsetExpr (V := V) φ
  refine ⟨E.eval (A :> e), hU.expression_mem E (A :> e) (Fin.cases hA he), hE A e⟩

end
end FFL.FirstOrder.SetTheory

/-! ### GodelRelationalTemplates -/

namespace FFL.FirstOrder.SetTheory
section

private def identityRowFormula : Semisentence ℒₛₑₜ 1 :=
  boundedPairComponents #0 (.rel .eq ![#0, #1])

private theorem identityRowFormula_bounded : IsMembershipBounded identityRowFormula :=
  boundedPairComponents_membershipBounded _ (.rel _ _)

private def advanceRowFormula (right : Bool) : Semisentence ℒₛₑₜ 2 :=
  boundedPairRows #1 (boundedPairComponents #1
    (boundedKPairGraph #4 #2 (if right then #1 else #0)))

private theorem advanceRowFormula_bounded (right : Bool) :
    IsMembershipBounded (advanceRowFormula right) :=
  boundedPairRows_membershipBounded _
    (boundedPairComponents_membershipBounded _ (boundedKPairGraph_membershipBounded _ _ _))

private def atomicSieveFormula (r : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 3 :=
  boundedPairRows #1 (.rel .eq ![#0, #2] ⋏
    boundedPairRows #4 (.rel .eq ![#0, #4] ⋏ .rel r ![#3, #1]))

private theorem atomicSieveFormula_bounded (r : Language.Set.Rel 2) :
    IsMembershipBounded (atomicSieveFormula r) :=
  boundedPairRows_membershipBounded _ (.and (.rel _ _)
    (boundedPairRows_membershipBounded _ (.and (.rel _ _) (.rel _ _))))

private def sliceRowFormula : Semisentence ℒₛₑₜ 3 :=
  boundedPairRows #1 (.rel .eq ![#0, #4] ⋏ .rel .eq ![#1, #2])

private theorem sliceRowFormula_bounded : IsMembershipBounded sliceRowFormula :=
  boundedPairRows_membershipBounded _ (.and (.rel _ _) (.rel _ _))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_identityRowFormula (z : V) :
    V ⊧/![z] identityRowFormula ↔ ∃ x : V, z = ⟨x, x⟩ₖ := by
  rw [identityRowFormula, eval_boundedPairComponents]
  change (∃ x y : V, z = ⟨x, y⟩ₖ ∧ x = y) ↔ _
  constructor
  · rintro ⟨x, y, h, rfl⟩
    exact ⟨x, h⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, x, rfl, rfl⟩

private theorem eval_advanceRowFormula (right : Bool) (R z : V) :
    V ⊧/![z, R] (advanceRowFormula right) ↔
      ∃ x a b : V, ⟨x, ⟨a, b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x, if right then b else a⟩ₖ := by
  rw [advanceRowFormula, eval_boundedPairRows]
  have hBody (x y : V) :
      V ⊧/(x :> y :> ![z, R])
        (boundedPairComponents #1 (boundedKPairGraph #4 #2 (if right then #1 else #0))) ↔
        ∃ a b : V, y = ⟨a, b⟩ₖ ∧ z = ⟨x, if right then b else a⟩ₖ := by
    rw [eval_boundedPairComponents]
    simp only [eval_boundedKPairGraph_iff, Semiterm.val_bvar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    cases right <;> rfl
  simp only [hBody, Semiterm.val_bvar, Matrix.cons_val_one]
  constructor
  · rintro ⟨x, y, hxy, a, b, rfl, hz⟩
    exact ⟨x, a, b, hxy, hz⟩
  · rintro ⟨x, a, b, hxy, hz⟩
    exact ⟨x, ⟨a, b⟩ₖ, hxy, a, b, rfl, hz⟩

private theorem eval_atomicSieveFormula (r : Language.Set.Rel 2) (T R S : V) :
    V ⊧/![T, R, S] (atomicSieveFormula r) ↔
      ∃ x y : V, ⟨T, x⟩ₖ ∈ R ∧ ⟨T, y⟩ₖ ∈ S ∧
        Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r ![x, y] := by
  rw [atomicSieveFormula, eval_boundedPairRows]
  have hInner (u x : V) :
      V ⊧/(u :> x :> ![T, R, S])
        (boundedPairRows #4 (.rel .eq ![#0, #4] ⋏ .rel r ![#3, #1])) ↔
        ∃ v y : V, ⟨v, y⟩ₖ ∈ S ∧ v = T ∧
          Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r ![x, y] := by
    rw [eval_boundedPairRows]
    cases r <;> rfl
  simp only [LogicalConnective.HomClass.map_and, hInner]
  change (∃ u x : V, ⟨u, x⟩ₖ ∈ R ∧ u = T ∧
    ∃ v y : V, ⟨v, y⟩ₖ ∈ S ∧ v = T ∧ Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r ![x, y]) ↔ _
  constructor
  · rintro ⟨u, x, hux, rfl, v, y, hvy, rfl, hxy⟩
    exact ⟨x, y, hux, hvy, hxy⟩
  · rintro ⟨x, y, htx, hty, hxy⟩
    exact ⟨T, x, htx, rfl, T, y, hty, rfl, hxy⟩

private theorem eval_sliceRowFormula (x R t : V) :
    V ⊧/![x, R, t] sliceRowFormula ↔ ⟨t, x⟩ₖ ∈ R := by
  rw [sliceRowFormula, eval_boundedPairRows]
  change (∃ u v : V, ⟨u, v⟩ₖ ∈ R ∧ u = t ∧ v = x) ↔ _
  constructor
  · rintro ⟨u, v, huv, rfl, rfl⟩
    exact huv
  · intro h
    exact ⟨t, x, h, rfl, rfl⟩

private theorem pair_components_mem_doubleUnion {R x a b : V}
    (h : ⟨x, ⟨a, b⟩ₖ⟩ₖ ∈ R) :
    a ∈ ⋃ˢ ⋃ˢ range R ∧ b ∈ ⋃ˢ ⋃ˢ range R := by
  have hPair := mem_range_of_kpair_mem h
  have hDoubleton : doubleton a b ∈ ⋃ˢ range R :=
    mem_sUnion_iff.mpr ⟨⟨a, b⟩ₖ, hPair, by simp [kpair, ←pair_eq_doubleton]⟩
  exact ⟨mem_sUnion_iff.mpr ⟨doubleton a b, hDoubleton, by simp⟩,
    mem_sUnion_iff.mpr ⟨doubleton a b, hDoubleton, by simp⟩⟩

/-- A fixed finite ten-operation template for the identity relation
on an arbitrary set, with no malformed output rows. -/
theorem exists_godelIdentityExpr :
    ∃ E : GodelExpr (Fin 1), ∀ T z : V,
      z ∈ E.eval ![T] ↔ ∃ x ∈ T, z = ⟨x, x⟩ₖ := by
  obtain ⟨F, hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    identityRowFormula identityRowFormula_bounded
  let σ : Fin 1 → GodelExpr (Fin 1) := ![.prod (.var 0) (.var 0)]
  refine ⟨F.subst σ, ?_⟩
  intro T z
  have hValues : (fun i ↦ (σ i).eval ![T]) = ![T ×ˢ T] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [GodelExpr.eval_subst, hValues, hF (T ×ˢ T) ![] z, eval_identityRowFormula]
  constructor
  · rintro ⟨hz, x, rfl⟩
    exact ⟨x, (kpair_mem_iff.mp hz).1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨kpair_mem_iff.mpr ⟨hx, hx⟩, x, rfl⟩

/-- Advance either projection of a pair-valued relation. False selects
the left coordinate and true the right coordinate. Arbitrary raw input
rows are filtered by genuine bounded Kuratowski-pair tests. -/
theorem exists_godelAdvanceExpr (right : Bool) :
    ∃ E : GodelExpr (Fin 1), ∀ R z : V,
      z ∈ E.eval ![R] ↔
        ∃ x a b : V, ⟨x, ⟨a, b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x, if right then b else a⟩ₖ := by
  obtain ⟨F, hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    (advanceRowFormula right) (advanceRowFormula_bounded right)
  let B : GodelExpr (Fin 1) :=
    .prod (.domain (.var 0)) (.sUnion (.sUnion (GodelExpr.range (.var 0))))
  let σ : Fin 2 → GodelExpr (Fin 1) := ![B, .var 0]
  refine ⟨F.subst σ, ?_⟩
  intro R z
  have hValues : (fun i ↦ (σ i).eval ![R]) = (domain R ×ˢ ⋃ˢ ⋃ˢ range R) :> ![R] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
    simp [σ, B, GodelExpr.eval, GodelExpr.range]
  rw [GodelExpr.eval_subst, hValues, hF _ ![R] z, eval_advanceRowFormula]
  constructor
  · exact And.right
  · rintro ⟨x, a, b, hRow, rfl⟩
    refine ⟨kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hRow, ?_⟩, x, a, b, hRow, rfl⟩
    have hParts := pair_components_mem_doubleUnion hRow
    cases right
    · exact hParts.1
    · exact hParts.2

/-- Atomic equality or membership of two relation values, restricted to
the supplied input carrier. No functionality assumption is imposed on
either relation; the existential-value reading is exact. -/
theorem exists_godelAtomicSieveExpr (r : Language.Set.Rel 2) :
    ∃ E : GodelExpr (Fin 3), ∀ T R S t : V,
      t ∈ E.eval ![T, R, S] ↔ t ∈ T ∧
        ∃ x y : V, ⟨t, x⟩ₖ ∈ R ∧ ⟨t, y⟩ₖ ∈ S ∧
          Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r ![x, y] := by
  obtain ⟨E, hE⟩ := exists_godelBoundedSubsetExpr (V := V)
    (atomicSieveFormula r) (atomicSieveFormula_bounded r)
  refine ⟨E, ?_⟩
  intro T R S t
  exact (hE T ![R, S] t).trans (and_congr Iff.rfl (eval_atomicSieveFormula r t R S))

/-- A fixed slice template. Its only inputs are the raw relation and the
slice parameter, and every output is an actual second coordinate. -/
theorem exists_godelSliceExpr :
    ∃ E : GodelExpr (Fin 2), ∀ R t x : V,
      x ∈ E.eval ![R, t] ↔ ⟨t, x⟩ₖ ∈ R := by
  obtain ⟨F, hF⟩ := exists_godelBoundedSubsetExpr (V := V)
    sliceRowFormula sliceRowFormula_bounded
  let σ : Fin 3 → GodelExpr (Fin 2) := ![GodelExpr.range (.var 0), .var 0, .var 1]
  refine ⟨F.subst σ, ?_⟩
  intro R t x
  have hValues : (fun i ↦ (σ i).eval ![R, t]) = range R :> ![R, t] := by
    funext i
    refine Fin.cases ?_ (fun j ↦ Fin.cases rfl
      (fun k ↦ Fin.cases rfl (fun l ↦ Fin.elim0 l) k) j) i
    simp [σ, GodelExpr.eval, GodelExpr.range]
  rw [GodelExpr.eval_subst, hValues, hF (range R) ![R, t] x, eval_sliceRowFormula]
  exact ⟨And.right, fun h ↦ ⟨mem_range_of_kpair_mem h, h⟩⟩

noncomputable def godelIdentityExpr : GodelExpr (Fin 1) :=
  Classical.choose (exists_godelIdentityExpr (V := V))

theorem mem_eval_godelIdentityExpr (T z : V) :
    z ∈ (godelIdentityExpr (V := V)).eval ![T] ↔ ∃ x ∈ T, z = ⟨x, x⟩ₖ :=
  Classical.choose_spec (exists_godelIdentityExpr (V := V)) T z

noncomputable def godelAdvanceExpr (right : Bool) : GodelExpr (Fin 1) :=
  Classical.choose (exists_godelAdvanceExpr (V := V) right)

theorem mem_eval_godelAdvanceExpr (right : Bool) (R z : V) :
    z ∈ (godelAdvanceExpr (V := V) right).eval ![R] ↔
      ∃ x a b : V, ⟨x, ⟨a, b⟩ₖ⟩ₖ ∈ R ∧ z = ⟨x, if right then b else a⟩ₖ :=
  Classical.choose_spec (exists_godelAdvanceExpr (V := V) right) R z

noncomputable def godelAtomicSieveExpr (r : Language.Set.Rel 2) : GodelExpr (Fin 3) :=
  Classical.choose (exists_godelAtomicSieveExpr (V := V) r)

theorem mem_eval_godelAtomicSieveExpr (r : Language.Set.Rel 2) (T R S t : V) :
    t ∈ (godelAtomicSieveExpr (V := V) r).eval ![T, R, S] ↔ t ∈ T ∧
      ∃ x y : V, ⟨t, x⟩ₖ ∈ R ∧ ⟨t, y⟩ₖ ∈ S ∧ Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r ![x, y] :=
  Classical.choose_spec (exists_godelAtomicSieveExpr (V := V) r) T R S t

noncomputable def godelSliceExpr : GodelExpr (Fin 2) :=
  Classical.choose (exists_godelSliceExpr (V := V))

theorem mem_eval_godelSliceExpr (R t x : V) :
    x ∈ (godelSliceExpr (V := V)).eval ![R, t] ↔ ⟨t, x⟩ₖ ∈ R :=
  Classical.choose_spec (exists_godelSliceExpr (V := V)) R t x

end
end FFL.FirstOrder.SetTheory

/-! ### GodelExternalDefinability -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Definability by a fixed external formula and an external finite
parameter tuple. This predicate deliberately does not replace the native
IsSetDefinableSubset: the latter also admits internally nonstandard codes
and arities. -/
def IsExternallySetDefinableSubset (A B : V) : Prop :=
  B ⊆ A ∧ ∃ (n : ℕ) (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V),
    (∀ i, e i ∈ A) ∧ ∀ x ∈ A,
      x ∈ B ↔ evalInSet A (x :> e) Empty.elim φ

/-- A genuinely externally finite expression, with the carrier as its
first input and all other inputs members of the carrier. No assumption
that the output is a subset of the carrier is built into this predicate. -/
def IsExternallyGodelGenerated (A B : V) : Prop :=
  ∃ (n : ℕ) (E : GodelExpr (Fin (n + 1))) (e : Fin n → V),
    (∀ i, e i ∈ A) ∧ B = E.eval (A :> e)

/-- Relativizing the defining formula produces the required expression.
The carrier need not be transitive, even when it is empty. -/
theorem IsExternallySetDefinableSubset.godelGenerated {A B : V}
    (h : IsExternallySetDefinableSubset A B) :
    IsExternallyGodelGenerated A B := by
  obtain ⟨hBA, n, φ, e, he, hDef⟩ := h
  obtain ⟨E, hE⟩ := exists_godelRelativizedSubsetExpr (V := V) φ
  refine ⟨n, E, e, he, ?_⟩
  apply mem_ext
  intro z
  rw [hE A e z]
  constructor
  · intro hz
    exact ⟨hBA z hz, (hDef z (hBA z hz)).mp hz⟩
  · rintro ⟨hz, hφ⟩
    exact (hDef z hz).mpr hφ

/-- Every generated value belongs to any operation-closed class which
contains the carrier and its members. The class need not be definable
or transitive. -/
theorem IsExternallyGodelGenerated.mem_closedClass {A B : V}
    (h : IsExternallyGodelGenerated A B) {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) (hA : U A)
    (hMembers : ∀ x ∈ A, U x) : U B := by
  obtain ⟨n, E, e, he, rfl⟩ := h
  exact hU.expression_mem E (A :> e) (Fin.cases hA (fun i ↦ hMembers (e i) (he i)))

/-- The carrier itself is an allowed seed, rather than a forbidden
parameter of its own membership structure. -/
theorem externallyGodelGenerated_self (A : V) :
    IsExternallyGodelGenerated A A :=
  ⟨0, .var 0, Fin.elim0, (fun i ↦ Fin.elim0 i), rfl⟩

theorem externallyGodelGenerated_of_mem {A a : V} (ha : a ∈ A) :
    IsExternallyGodelGenerated A a :=
  ⟨1, .var 1, ![a], (fun i ↦ Fin.cases ha (fun j ↦ Fin.elim0 j) i), rfl⟩


/-- External zdef admits a native quotation witness. The reverse
inclusion is not silently assumed for nonstandard native syntax. -/
theorem IsExternallySetDefinableSubset.mem_definablePowerSet {A B : V}
    (h : IsExternallySetDefinableSubset A B) :
    B ∈ definablePowerSet A := by
  obtain ⟨hBA, n, φ, e, he, hDef⟩ := h
  exact mem_definablePowerSet_of_evalInSet φ e he hBA hDef

end
end FFL.FirstOrder.SetTheory

/-! ### GodelDefinability -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An expression's trace on a transitive carrier has a defining formula
over that carrier. Every occurrence of the carrier input is eliminated:
the resulting syntax is a semisentence with only the ordinary tuple.
The carrier is not incorrectly used as an element-parameter of itself. -/
theorem GodelExpr.exists_setMembershipFormula {n : ℕ}
    (E : GodelExpr (Fin (n + 1))) :
    ∃ φ : Semisentence ℒₛₑₜ (n + 1),
      ∀ (A : V), IsTransitive A → ∀ (e : Fin n → V),
        (∀ i, e i ∈ A) → ∀ x ∈ A,
          (evalInSet A (x :> e) Empty.elim φ ↔ x ∈ E.eval (A :> e)) := by
  let C := E.certificate (V := V) (Option Empty)
  let t : Fin (n + 1) → Semiterm ℒₛₑₜ (Option Empty) (n + 1) :=
    Fin.cases (&none) (fun i ↦ #(i.succ))
  obtain ⟨φ, hφ⟩ := (C.memRight_membershipBounded #0 t).exists_carrierElimination (V := V)
  refine ⟨φ, ?_⟩
  intro A hA e he x hx
  have hOrdinary : ∀ i, (x :> e) i ∈ A := Fin.cases hx he
  have hFree : ∀ i : Empty, Empty.elim i ∈ A := fun i ↦ Empty.elim i
  have hCarrier := hφ A hA (x :> e) Empty.elim hOrdinary hFree
  have hMember := C.eval_memRight #0 t (x :> e) (setRelativizedAssignment A Empty.elim)
  have hValues : (fun i ↦ (t i).val (x :> e)
      (setRelativizedAssignment A Empty.elim)) = (A :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [hValues] at hMember
  exact hCarrier.symm.trans hMember

/-- The converse for externally finite expressions. Transitivity is
essential: without it, operations can inspect members outside the carrier. -/
theorem IsExternallyGodelGenerated.externallyDefinable {A B : V}
    (h : IsExternallyGodelGenerated A B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    IsExternallySetDefinableSubset A B := by
  obtain ⟨n, E, e, he, rfl⟩ := h
  obtain ⟨φ, hφ⟩ := E.exists_setMembershipFormula (V := V)
  exact ⟨hBA, n, φ, e, he, fun x hx ↦ (hφ A hA e he x hx).symm⟩

/-- Exact external finite-formula characterization. This is kept distinct
from the fully native Def predicate, which quantifies over internal codes. -/
theorem externallySetDefinableSubset_iff_godelGenerated {A B : V}
    (hA : IsTransitive A) :
    IsExternallySetDefinableSubset A B ↔ B ⊆ A ∧ IsExternallyGodelGenerated A B :=
  ⟨fun h ↦ ⟨h.1, h.godelGenerated⟩, fun h ↦ h.2.externallyDefinable hA h.1⟩


/-- A genuine expression whose output is a subset of the transitive
carrier gives a native Def witness by quoting its carrier-free formula. -/
theorem IsExternallyGodelGenerated.mem_definablePowerSet {A B : V}
    (h : IsExternallyGodelGenerated A B) (hA : IsTransitive A) (hBA : B ⊆ A) :
    B ∈ definablePowerSet A :=
  (h.externallyDefinable hA hBA).mem_definablePowerSet

theorem GodelExpr.eval_mem_definablePowerSet {n : ℕ}
    (E : GodelExpr (Fin (n + 1))) {A : V} (hA : IsTransitive A)
    (e : Fin n → V) (he : ∀ i, e i ∈ A) (hSub : E.eval (A :> e) ⊆ A) :
    E.eval (A :> e) ∈ definablePowerSet A :=
  (show IsExternallyGodelGenerated A (E.eval (A :> e)) from ⟨n, E, e, he,
    rfl⟩).mem_definablePowerSet hA hSub

end
end FFL.FirstOrder.SetTheory
