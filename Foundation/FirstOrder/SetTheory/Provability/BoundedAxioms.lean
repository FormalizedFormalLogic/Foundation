module

public import Foundation.FirstOrder.SetTheory.Provability.BoundedOps
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms

/-!
# Bounded ZF Axiom Certificates

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetAxiomMatrixBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- Exact separation matrix checking, before universal closure of its
free names. Arguments y, p, W; p has one bound input variable. -/
def boundedInternalSetSeparationMatrixWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetFormulaTemplateWitness separationTemplate

/-- Exact replacement matrix checking, including the original global
functionality premise. Arguments y, p, W; p has two bound input variables. -/
def boundedInternalSetReplacementMatrixWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetFormulaTemplateWitness replacementTemplate

theorem boundedInternalSetSeparationMatrixWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSeparationMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_membershipBounded separationTemplate

theorem boundedInternalSetReplacementMatrixWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetReplacementMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_membershipBounded replacementTemplate

def internalSetSeparationMatrixCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  internalSetFormulaTemplateCertificateGraph separationTemplate

def internalSetReplacementMatrixCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  internalSetFormulaTemplateCertificateGraph replacementTemplate

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem boundedInternalSetSeparationMatrixWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, p, W] boundedInternalSetSeparationMatrixWitness) :
    V ⊧/![y, p, D] boundedInternalSetSeparationMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_mono_support separationTemplate hWD h

theorem boundedInternalSetReplacementMatrixWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, p, W] boundedInternalSetReplacementMatrixWitness) :
    V ⊧/![y, p, D] boundedInternalSetReplacementMatrixWitness :=
  boundedInternalSetFormulaTemplateWitness_mono_support replacementTemplate hWD h

theorem boundedInternalSetSeparationMatrixWitness_sound {y p W : V}
    (h : V ⊧/![y, p, W] boundedInternalSetSeparationMatrixWitness) :
    IsInternalSetFormula (ω : V) (1 : V) p ∧ y = internalSetSeparationMatrix p :=
  boundedInternalSetFormulaTemplateWitness_sound separationTemplate h

theorem boundedInternalSetReplacementMatrixWitness_sound {y p W : V}
    (h : V ⊧/![y, p, W] boundedInternalSetReplacementMatrixWitness) :
    IsInternalSetFormula (ω : V) (2 : V) p ∧ y = internalSetReplacementMatrix p :=
  boundedInternalSetFormulaTemplateWitness_sound replacementTemplate h

theorem exists_hf_boundedInternalSetSeparationMatrixWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSeparationMatrix p, p, W] boundedInternalSetSeparationMatrixWitness :=
  exists_hf_boundedInternalSetFormulaTemplateWitness separationTemplate hp

theorem exists_hf_boundedInternalSetReplacementMatrixWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetReplacementMatrix p, p, W] boundedInternalSetReplacementMatrixWitness :=
  exists_hf_boundedInternalSetFormulaTemplateWitness replacementTemplate hp

@[simp] theorem eval_internalSetSeparationMatrixCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSeparationMatrixCertificateGraph ↔
      IsInternalSetFormula (ω : V) (1 : V) (e 1) ∧ e 0 = internalSetSeparationMatrix (e 1) :=
  eval_internalSetFormulaTemplateCertificateGraph_iff separationTemplate e

@[simp] theorem eval_internalSetReplacementMatrixCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetReplacementMatrixCertificateGraph ↔
      IsInternalSetFormula (ω : V) (2 : V) (e 1) ∧ e 0 = internalSetReplacementMatrix (e 1) :=
  eval_internalSetFormulaTemplateCertificateGraph_iff replacementTemplate e

instance internalSetSeparationMatrixCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (1 : V) p ∧ y =
      internalSetSeparationMatrix p)
      via internalSetSeparationMatrixCertificateGraph :=
  ⟨eval_internalSetSeparationMatrixCertificateGraph_iff⟩

instance internalSetReplacementMatrixCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (2 : V) p ∧ y =
      internalSetReplacementMatrix p)
      via internalSetReplacementMatrixCertificateGraph :=
  ⟨eval_internalSetReplacementMatrixCertificateGraph_iff⟩

theorem eval_internalSetSeparationMatrixCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    V ⊧/![y, p] internalSetSeparationMatrixCertificateGraph ↔
      V ⊧/![y, p] internalSetSeparationMatrix.dfn := by simp [hp]

theorem eval_internalSetReplacementMatrixCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) :
    V ⊧/![y, p] internalSetReplacementMatrixCertificateGraph ↔
      V ⊧/![y, p] internalSetReplacementMatrix.dfn := by simp [hp]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameSupportBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Intrinsic pair recognition: both components of a Kuratowski pair occur
in one of its members. No externally supplied support is used. -/
def boundedIsKPairGraph {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0
    (membershipBex (Rew.bShift (Rew.bShift p)) (membershipBex #0
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p)))) #2 #0))))

theorem boundedIsKPairGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedIsKPairGraph p) :=
  .bex p (.bex #0 (.bex (Rew.bShift (Rew.bShift p)) (.bex #0
    (boundedKPairGraph_membershipBounded _ _ _))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedIsKPairGraph_iff {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedIsKPairGraph p) ↔ IsKPair (p.val e ε) := by
  have hRaw : Semiformula.Eval e ε (boundedIsKPairGraph p) ↔
      ∃ v ∈ p.val e ε, ∃ q ∈ v, ∃ w ∈ p.val e ε, ∃ r ∈ w,
        p.val e ε = ⟨q, r⟩ₖ := by
    simp [boundedIsKPairGraph, eval_membershipBex, eval_boundedKPairGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨v, _hv, q, _hq, w, _hw, r, _hr, h⟩
    exact ⟨q, r, h⟩
  · rintro ⟨q, r, h⟩
    refine ⟨doubleton q r, ?_, q, by simp, doubleton q r, ?_, r, by simp, h⟩
    all_goals simp [h, kpair, ← pair_eq_doubleton]

/-- Enlarging common support does not alter a certified successor-name
computation. No HF or formula-validity assumption is needed. -/
theorem boundedInternalSetSuccNameWitness_mono_support {y a C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, a, C] boundedInternalSetSuccNameWitness) :
    V ⊧/![y, a, D] boundedInternalSetSuccNameWitness := by
  obtain ⟨q, hq, c, hc, r, hr, b, hb, hqEq, hcEval, hrEval, hbEq, hyEq⟩ :=
    (eval_boundedInternalSetSuccNameWitness_iff _).mp h
  exact (eval_boundedInternalSetSuccNameWitness_iff _).mpr
    ⟨q, hCD _ hq, c, hCD _ hc, r, hCD _ hr, b, hCD _ hb, hqEq,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcEval,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hrEval, hbEq, hyEq⟩

/-- The binary constructor scheme is monotone in its common support,
uniformly in the fixed relation being named. -/
theorem boundedInternalSetBinaryNameWitness_mono_support
    {r : Semisentence ℒₛₑₜ 3} {y a b C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, a, b, C] (boundedInternalSetBinaryNameWitness r)) :
    V ⊧/![y, a, b, D] (boundedInternalSetBinaryNameWitness r) := by
  obtain ⟨q, hq, ca, ha, cb, hb, cq, hc, i, hi, o, ho, x, hx,
    hqEq, hca, hcb, hcq, hiEq, hoEq, hxEq, hyEq⟩ :=
    (eval_boundedInternalSetBinaryNameWitness_iff _ _).mp h
  exact (eval_boundedInternalSetBinaryNameWitness_iff _ _).mpr
    ⟨q, hCD _ hq, ca, hCD _ ha, cb, hCD _ hb, cq, hCD _ hc, i, hCD _ hi, o, hCD _ ho, x, hCD _ hx,
      hqEq, boundedInternalSetClosedGraphCallWitness_mono_support hCD hca,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcb,
      boundedInternalSetClosedGraphCallWitness_mono_support hCD hcq,
      hiEq, hoEq, hxEq, hyEq⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetAxiomSchemasBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Compile a fixed schema template and close exactly its free names.
Arguments q, W. The native source and matrix are both bounded in W. -/
def boundedInternalSetSchemaAxiomWitness {n : ℕ} (a : InternalSetFormulaTemplate n 0) :
    Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (membershipBex #2
    ((boundedInternalSetFormulaTemplateWitness a).subst ![#0, #1, #3] ⋏
      boundedInternalSetUnivClosureWitness.subst ![#2, #0, #3]))

theorem boundedInternalSetSchemaAxiomWitness_membershipBounded {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) :
    IsMembershipBounded (boundedInternalSetSchemaAxiomWitness a) :=
  .bex #1 (.bex #2
    (.and ((boundedInternalSetFormulaTemplateWitness_membershipBounded a).subst _)
      (boundedInternalSetUnivClosureWitness_membershipBounded.subst _)))

def boundedInternalSetSeparationAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetSchemaAxiomWitness separationTemplate

def boundedInternalSetReplacementAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetSchemaAxiomWitness replacementTemplate

theorem boundedInternalSetSeparationAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSeparationAxiomWitness :=
  boundedInternalSetSchemaAxiomWitness_membershipBounded _

theorem boundedInternalSetReplacementAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetReplacementAxiomWitness :=
  boundedInternalSetSchemaAxiomWitness_membershipBounded _

/-- Concrete axiom recognition has no infinite native theory parameter.
Only the tested code and a finite-certificate support are inputs. -/
def boundedInternalSetZFAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFixedZFAxiom.subst ![#0] ⋎
    boundedInternalSetSeparationAxiomWitness ⋎ boundedInternalSetReplacementAxiomWitness

def boundedInternalSetZFCAxiomWitness : Semisentence ℒₛₑₜ 2 :=
  boundedInternalSetFixedZFCAxiom.subst ![#0] ⋎
    boundedInternalSetSeparationAxiomWitness ⋎ boundedInternalSetReplacementAxiomWitness

theorem boundedInternalSetZFAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetZFAxiomWitness :=
  .or (boundedInternalSetFixedZFAxiom_membershipBounded.subst _)
    (.or boundedInternalSetSeparationAxiomWitness_membershipBounded
      boundedInternalSetReplacementAxiomWitness_membershipBounded)

theorem boundedInternalSetZFCAxiomWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetZFCAxiomWitness :=
  .or (boundedInternalSetFixedZFCAxiom_membershipBounded.subst _)
    (.or boundedInternalSetSeparationAxiomWitness_membershipBounded
      boundedInternalSetReplacementAxiomWitness_membershipBounded)

def internalSetSeparationAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetSeparationAxiomWitness.subst ![#1, #0]

def internalSetReplacementAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetReplacementAxiomWitness.subst ![#1, #0]

def internalSetZFAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetZFAxiomWitness.subst ![#1, #0]

def internalSetZFCAxiomCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ boundedInternalSetZFCAxiomWitness.subst ![#1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetSchemaAxiomWitness_iff {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) (e : Fin 2 → V) :
    V ⊧/e (boundedInternalSetSchemaAxiomWitness a) ↔
      ∃ p ∈ e 1, ∃ m ∈ e 1,
        (V ⊧/![m, p, e 1] (boundedInternalSetFormulaTemplateWitness a)) ∧
          V ⊧/![e 0, m, e 1] boundedInternalSetUnivClosureWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSchemaAxiomWitness]

theorem boundedInternalSetSchemaAxiomWitness_mono_support {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {q W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![q, W] (boundedInternalSetSchemaAxiomWitness a)) :
    V ⊧/![q, D] (boundedInternalSetSchemaAxiomWitness a) := by
  obtain ⟨p, hp, m, hm, hMatrix, hClosure⟩ :=
    (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q, W]).mp h
  exact (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q, D]).mpr
    ⟨p, hWD _ hp, m, hWD _ hm,
      boundedInternalSetFormulaTemplateWitness_mono_support a hWD hMatrix,
      boundedInternalSetUnivClosureWitness_mono_support hWD hClosure⟩

theorem boundedInternalSetSchemaAxiomWitness_sound {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {q W : V}
    (h : V ⊧/![q, W] (boundedInternalSetSchemaAxiomWitness a)) :
    ∃ p, IsInternalSetFormula (ω : V) (n : V) p ∧
      IsInternalSetUnivClosure q (a.nativeValue p) := by
  obtain ⟨p, _hp, m, _hm, hMatrix, hClosure⟩ :=
    (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q, W]).mp h
  obtain ⟨hp, hEq⟩ := boundedInternalSetFormulaTemplateWitness_sound a hMatrix
  exact ⟨p, hp, hEq ▸ boundedInternalSetUnivClosureWitness_sound hClosure⟩

theorem exists_hf_boundedInternalSetSchemaAxiomWitness {n : ℕ}
    (a : InternalSetFormulaTemplate n 0) {p q : V}
    (hp : IsInternalSetFormula (ω : V) (n : V) p)
    (hq : IsInternalSetUnivClosure q (a.nativeValue p)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, W] (boundedInternalSetSchemaAxiomWitness a) := by
  obtain ⟨A, hA, hMatrix⟩ := exists_hf_boundedInternalSetFormulaTemplateWitness a hp
  obtain ⟨B, hB, hClosure⟩ := exists_hf_boundedInternalSetUnivClosureWitness hq
  let W : V := insert p (insert (a.nativeValue p) (A ∪ B))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hp.mem_cumulativeHierarchy_omega
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
        (a.formula hp).mem_cumulativeHierarchy_omega
        (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))
  have hAW : A ⊆ W := fun x hx ↦ by simp [W, hx]
  have hBW : B ⊆ W := fun x hx ↦ by simp [W, hx]
  exact ⟨W, hW, (eval_boundedInternalSetSchemaAxiomWitness_iff a ![q, W]).mpr
    ⟨p, by simp [W], a.nativeValue p, by simp [W],
      boundedInternalSetFormulaTemplateWitness_mono_support a hAW hMatrix,
      boundedInternalSetUnivClosureWitness_mono_support hBW hClosure⟩⟩

theorem boundedInternalSetSeparationAxiomWitness_sound {q W : V}
    (h : V ⊧/![q, W] boundedInternalSetSeparationAxiomWitness) :
    IsInternalSetSeparationAxiom q :=
  boundedInternalSetSchemaAxiomWitness_sound separationTemplate h

theorem boundedInternalSetReplacementAxiomWitness_sound {q W : V}
    (h : V ⊧/![q, W] boundedInternalSetReplacementAxiomWitness) :
    IsInternalSetReplacementAxiom q :=
  boundedInternalSetSchemaAxiomWitness_sound replacementTemplate h

theorem exists_hf_boundedInternalSetSeparationAxiomWitness {q : V}
    (h : IsInternalSetSeparationAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, W] boundedInternalSetSeparationAxiomWitness := by
  obtain ⟨p, hp, hq⟩ := h
  exact exists_hf_boundedInternalSetSchemaAxiomWitness separationTemplate hp hq

theorem exists_hf_boundedInternalSetReplacementAxiomWitness {q : V}
    (h : IsInternalSetReplacementAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, W] boundedInternalSetReplacementAxiomWitness := by
  obtain ⟨p, hp, hq⟩ := h
  exact exists_hf_boundedInternalSetSchemaAxiomWitness replacementTemplate hp hq

private theorem eval_zf (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetZFAxiomWitness ↔
      IsInternalSetFixedZFAxiom (e 0) ∨
        (V ⊧/e boundedInternalSetSeparationAxiomWitness) ∨
          V ⊧/e boundedInternalSetReplacementAxiomWitness := by
  simp [-Defined.eval_iff, boundedInternalSetZFAxiomWitness]

private theorem eval_zfc (e : Fin 2 → V) :
    V ⊧/e boundedInternalSetZFCAxiomWitness ↔
      IsInternalSetFixedZFCAxiom (e 0) ∨
        (V ⊧/e boundedInternalSetSeparationAxiomWitness) ∨
          V ⊧/e boundedInternalSetReplacementAxiomWitness := by
  simp [-Defined.eval_iff, boundedInternalSetZFCAxiomWitness]

theorem boundedInternalSetZFAxiomWitness_mono_support {q W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q, W] boundedInternalSetZFAxiomWitness) :
    V ⊧/![q, D] boundedInternalSetZFAxiomWitness := by
  rcases (eval_zf ![q, W]).mp h with h | h | h
  · exact (eval_zf ![q, D]).mpr (.inl h)
  · exact (eval_zf ![q, D]).mpr (.inr (.inl
      (boundedInternalSetSchemaAxiomWitness_mono_support separationTemplate hWD h)))
  · exact (eval_zf ![q, D]).mpr (.inr (.inr
      (boundedInternalSetSchemaAxiomWitness_mono_support replacementTemplate hWD h)))

theorem boundedInternalSetZFCAxiomWitness_mono_support {q W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q, W] boundedInternalSetZFCAxiomWitness) :
    V ⊧/![q, D] boundedInternalSetZFCAxiomWitness := by
  rcases (eval_zfc ![q, W]).mp h with h | h | h
  · exact (eval_zfc ![q, D]).mpr (.inl h)
  · exact (eval_zfc ![q, D]).mpr (.inr (.inl
      (boundedInternalSetSchemaAxiomWitness_mono_support separationTemplate hWD h)))
  · exact (eval_zfc ![q, D]).mpr (.inr (.inr
      (boundedInternalSetSchemaAxiomWitness_mono_support replacementTemplate hWD h)))

theorem boundedInternalSetZFAxiomWitness_sound {q W : V}
    (h : V ⊧/![q, W] boundedInternalSetZFAxiomWitness) : IsInternalSetZFAxiom q := by
  rcases (eval_zf ![q, W]).mp h with h | h | h
  · exact .inl h
  · exact .inr (.inl (boundedInternalSetSeparationAxiomWitness_sound h))
  · exact .inr (.inr (boundedInternalSetReplacementAxiomWitness_sound h))

theorem boundedInternalSetZFCAxiomWitness_sound {q W : V}
    (h : V ⊧/![q, W] boundedInternalSetZFCAxiomWitness) : IsInternalSetZFCAxiom q := by
  rcases (eval_zfc ![q, W]).mp h with h | h | h
  · exact .inl h
  · exact .inr (.inl (boundedInternalSetSeparationAxiomWitness_sound h))
  · exact .inr (.inr (boundedInternalSetReplacementAxiomWitness_sound h))

theorem exists_hf_boundedInternalSetZFAxiomWitness {q : V} (h : IsInternalSetZFAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![q, W] boundedInternalSetZFAxiomWitness := by
  rcases h with h | h | h
  · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, (eval_zf ![q, (∅ :
      V)]).mpr (.inl h)⟩
  · obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
    exact ⟨W, hW, (eval_zf ![q, W]).mpr (.inr (.inl hAccept))⟩
  · obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
    exact ⟨W, hW, (eval_zf ![q, W]).mpr (.inr (.inr hAccept))⟩

theorem exists_hf_boundedInternalSetZFCAxiomWitness {q : V} (h : IsInternalSetZFCAxiom q) :
    ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![q, W] boundedInternalSetZFCAxiomWitness := by
  rcases h with h | h | h
  · exact ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, (eval_zfc ![q, (∅ :
      V)]).mpr (.inl h)⟩
  · obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
    exact ⟨W, hW, (eval_zfc ![q, W]).mpr (.inr (.inl hAccept))⟩
  · obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
    exact ⟨W, hW, (eval_zfc ![q, W]).mpr (.inr (.inr hAccept))⟩

@[simp] theorem eval_internalSetSeparationAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetSeparationAxiomCertificateGraph ↔ IsInternalSetSeparationAxiom (e 0) := by
  have hEval : V ⊧/e internalSetSeparationAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetSeparationAxiomWitness := by
    simp [-Defined.eval_iff, internalSetSeparationAxiomCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetSeparationAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetSeparationAxiomWitness h
               exact ⟨W, hAccept⟩⟩

@[simp] theorem eval_internalSetReplacementAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetReplacementAxiomCertificateGraph ↔ IsInternalSetReplacementAxiom (e 0) := by
  have hEval : V ⊧/e internalSetReplacementAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetReplacementAxiomWitness := by
    simp [-Defined.eval_iff, internalSetReplacementAxiomCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetReplacementAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetReplacementAxiomWitness h
               exact ⟨W, hAccept⟩⟩

@[simp] theorem eval_internalSetZFAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFAxiomCertificateGraph ↔ IsInternalSetZFAxiom (e 0) := by
  have hEval : V ⊧/e internalSetZFAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetZFAxiomWitness := by
    simp [-Defined.eval_iff, internalSetZFAxiomCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetZFAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetZFAxiomWitness h
               exact ⟨W, hAccept⟩⟩

@[simp] theorem eval_internalSetZFCAxiomCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetZFCAxiomCertificateGraph ↔ IsInternalSetZFCAxiom (e 0) := by
  have hEval : V ⊧/e internalSetZFCAxiomCertificateGraph ↔
      ∃ W, V ⊧/![e 0, W] boundedInternalSetZFCAxiomWitness := by
    simp [-Defined.eval_iff, internalSetZFCAxiomCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetZFCAxiomWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetZFCAxiomWitness h
               exact ⟨W, hAccept⟩⟩

instance internalSetSeparationAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetSeparationAxiom via internalSetSeparationAxiomCertificateGraph :=
  ⟨eval_internalSetSeparationAxiomCertificateGraph_iff⟩

instance internalSetReplacementAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetReplacementAxiom via
      internalSetReplacementAxiomCertificateGraph :=
  ⟨eval_internalSetReplacementAxiomCertificateGraph_iff⟩

instance internalSetZFAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFAxiom via internalSetZFAxiomCertificateGraph :=
  ⟨eval_internalSetZFAxiomCertificateGraph_iff⟩

instance internalSetZFCAxiomCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] IsInternalSetZFCAxiom via internalSetZFCAxiomCertificateGraph :=
  ⟨eval_internalSetZFCAxiomCertificateGraph_iff⟩

theorem eval_internalSetSeparationAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetSeparationAxiomCertificateGraph ↔ V ⊧/e IsInternalSetSeparationAxiom.dfn :=
      by simp

theorem eval_internalSetReplacementAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetReplacementAxiomCertificateGraph ↔
      V ⊧/e IsInternalSetReplacementAxiom.dfn := by simp

theorem eval_internalSetZFAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFAxiomCertificateGraph ↔ V ⊧/e IsInternalSetZFAxiom.dfn := by simp

theorem eval_internalSetZFCAxiomCertificateGraph_iff_original (e : Fin 1 → V) :
    V ⊧/e internalSetZFCAxiomCertificateGraph ↔ V ⊧/e IsInternalSetZFCAxiom.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetCodeNameBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
def boundedInternalSetCodeNameNaturalStep : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (membershipBex #5
    (boundedSUnionGraph #1 #3 ⋏ boundedValueGraph #0 #4 #1 ⋏
      boundedInternalSetSuccNameWitness.subst ![#2, #0, #6]))

theorem boundedInternalSetCodeNameNaturalStep_membershipBounded :
  IsMembershipBounded boundedInternalSetCodeNameNaturalStep :=
  .bex #3 (.bex #5 (.and (boundedSUnionGraph_membershipBounded _ _)
    (.and (boundedValueGraph_membershipBounded _ _ _)
      (boundedInternalSetSuccNameWitness_membershipBounded.subst _))))

def boundedInternalSetCodeNamePairStep : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3 (membershipBex #4 (membershipBex #6 (membershipBex #7
    (boundedPi1Graph #3 #5 ⋏ boundedPi2Graph #2 #5 ⋏
      boundedValueGraph #1 #6 #3 ⋏ boundedValueGraph #0 #6 #2 ⋏
        (boundedInternalSetBinaryNameWitness kpair.dfn).subst ![#4, #1, #0, #8]))))

theorem boundedInternalSetCodeNamePairStep_membershipBounded :
  IsMembershipBounded boundedInternalSetCodeNamePairStep :=
  .bex #3 (.bex #4 (.bex #6 (.bex #7
    (.and (boundedPi1Graph_membershipBounded _ _) (.and (boundedPi2Graph_membershipBounded _ _)
      (.and (boundedValueGraph_membershipBounded _ _ _) (.and
        (boundedValueGraph_membershipBounded _ _ _)
        ((boundedInternalSetBinaryNameWitness_membershipBounded _).subst _))))))))

/-- Literal bounded verification of the unchanged raw compiler step.
Arguments y, p, f, A, C. Actual recursive children must lie in A. The common
container C bounds only the active read values and finite name auxiliaries,
not entire rank histories or their tables. -/
def boundedInternalSetCodeNameStepWitness : Semisentence ℒₛₑₜ 5 :=
  (boundedNumeralGraph 0 #1 ⋏ boundedInternalSetEmptyName.subst ![#0]) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ boundedNaturalGraph #1 ⋏ boundedInternalSetCodeNameNaturalStep) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ ∼boundedNaturalGraph #1 ⋏ boundedIsKPairGraph #1 ⋏
      boundedInternalSetCodeNamePairStep) ⋎
    (∼boundedNumeralGraph 0 #1 ⋏ ∼boundedNaturalGraph #1 ⋏ ∼boundedIsKPairGraph #1 ⋏
      boundedInternalSetEmptyName.subst ![#0])

theorem boundedInternalSetCodeNameStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetCodeNameStepWitness :=
  .or (.and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetEmptyName_membershipBounded.subst _))
    (.or (.and (boundedNumeralGraph_membershipBounded _ _).neg
        (.and (boundedNaturalGraph_membershipBounded _)
          boundedInternalSetCodeNameNaturalStep_membershipBounded))
      (.or (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (.and (boundedNaturalGraph_membershipBounded _).neg
            (.and (boundedIsKPairGraph_membershipBounded _)
              boundedInternalSetCodeNamePairStep_membershipBounded)))
        (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (.and (boundedNaturalGraph_membershipBounded _).neg
            (.and (boundedIsKPairGraph_membershipBounded _).neg
              (boundedInternalSetEmptyName_membershipBounded.subst _))))))

/-- The code-name compiler's literal bounded certificate, with arguments
y, p, U, A, B, f, c, D, E, g, C. U is decoder-certified HF; C holds finite local name
auxiliaries independently of the recursion's graph-value bound B. -/
def boundedInternalSetCodeNameWitness : Semisentence ℒₛₑₜ 11 :=
  boundedHFAuxRecursionWitness boundedInternalSetCodeNameStepWitness

theorem boundedInternalSetCodeNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetCodeNameWitness :=
  boundedHFAuxRecursionWitness_membershipBounded
    boundedInternalSetCodeNameStepWitness_membershipBounded

/-- A guarded existential graph for the unchanged native compiler.
Only its checking matrix, not the nine leading existential quantifiers,
is declared membership-bounded. -/
def internalSetCodeNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfAuxRecursionCertificateGraph boundedInternalSetCodeNameStepWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exactly the history reads of the total code-name step. The pair
clause is intrinsically disjoint from the natural-number clause. -/
def internalSetCodeNameChild (q p : V) : Prop :=
  (p ≠ ∅ ∧ p ∈ (ω : V) ∧ q = ⋃ˢ p) ∨
    (IsKPair p ∧ (q = kpair.π₁ p ∨ q = kpair.π₂ p))

instance internalSetCodeNameChild.definable : ℒₛₑₜ-relation[V] (internalSetCodeNameChild : V →
  V → Prop) := by
  unfold internalSetCodeNameChild
  zdef

private theorem pair_not_natural {p : V} (hp : IsKPair p) : p ∉ (ω : V) :=
  fun hn ↦ hp.not_isOrdinal (IsOrdinal.nat hn)

theorem internalSetCodeNameChild_natural_iff {q p : V} (h0 : p ≠ ∅) (hn : p ∈ (ω : V)) :
    internalSetCodeNameChild q p ↔ q = ⋃ˢ p := by
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hp, _⟩)
    · exact h
    · exact (pair_not_natural hp hn).elim
  · exact fun h ↦ .inl ⟨h0, hn, h⟩

@[simp] theorem internalSetCodeNameChild_kpair_iff {q a b : V} :
    internalSetCodeNameChild q ⟨a, b⟩ₖ ↔ q = a ∨ q = b := by
  simp only [internalSetCodeNameChild, isKPair_kpair, kpair.π₁_kpair, kpair.π₂_kpair,
    pair_not_natural (isKPair_kpair a b), and_false, false_and, false_or, true_and]

theorem internalSetCodeNameChild_empty (q : V) : ¬ internalSetCodeNameChild q (∅ : V) := by
  rintro (⟨h0, _⟩ | ⟨hp, _⟩)
  · exact h0 rfl
  · exact hp.ne_empty rfl

private theorem natural_predecessor_mem {p : V} (hn : p ∈ (ω : V)) (h0 : p ≠ ∅) : ⋃ˢ p ∈ p := by
  have hAll : ∀ p ∈ (ω : V), p ≠ ∅ → ⋃ˢ p ∈ p := by
    apply naturalNumber_induction (P := fun p ↦ p ≠ ∅ → ⋃ˢ p ∈ p) (by zdef)
    · intro hp
      exact (hp rfl).elim
    · intro i hi _ih _h0
      simpa only [(IsOrdinal.nat hi).toIsTransitive.sUnion_succ] using mem_succ_self i
  exact hAll p hn h0

theorem internalSetCodeNameChild_rank_lt {q p : V} (h : internalSetCodeNameChild q p) :
    rank q ∈ rank p := by
  rcases h with ⟨h0, hn, rfl⟩ | ⟨hp, hq⟩
  · exact rank_lt_of_mem (natural_predecessor_mem hn h0)
  · obtain ⟨a, b, rfl⟩ := hp
    rcases hq with hq | hq
    · simp only [kpair.π₁_kpair] at hq
      rw [hq]
      exact rank_lt_kpair_left a b
    · simp only [kpair.π₂_kpair] at hq
      rw [hq]
      exact rank_lt_kpair_right a b

/-- Locality holds for arbitrary raw histories. Functionhood is supplied
only when a separate graph certificate needs it. -/
theorem internalSetCodeNameStep_local {p f g : V}
    (hAgree : ∀ q, internalSetCodeNameChild q p → f ‘ q = g ‘ q) :
    internalSetCodeNameStep p f = internalSetCodeNameStep p g := by
  classical
  unfold internalSetCodeNameStep
  split_ifs with h0 hn hp
  · rfl
  · rw [hAgree _ (.inl ⟨h0, hn, rfl⟩)]
  · rw [hAgree _ (.inr ⟨hp, .inl rfl⟩), hAgree _ (.inr ⟨hp, .inr rfl⟩)]
  · rfl

theorem internalSetCodeNameStep_isPredecessorLocal :
    IsPredecessorLocal internalSetCodeNameChild (internalSetCodeNameStep : V → V → V) := by
  intro p f g _hf _hg hAgree
  exact internalSetCodeNameStep_local hAgree

private theorem eval_natural_step (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNameNaturalStep ↔
      ∃ q ∈ e 3, ∃ u ∈ e 4, q = ⋃ˢ (e 1) ∧ u = (e 2) ‘ q ∧
        V ⊧/![e 0, u, e 4] boundedInternalSetSuccNameWitness := by
  simp [-Defined.eval_iff, boundedInternalSetCodeNameNaturalStep, eval_boundedSUnionGraph_iff,
    eval_boundedValueGraph_iff]

private theorem eval_pair_step (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNamePairStep ↔
      ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ u ∈ e 4, ∃ v ∈ e 4,
        a = kpair.π₁ (e 1) ∧ b = kpair.π₂ (e 1) ∧
          u = (e 2) ‘ a ∧ v = (e 2) ‘ b ∧
            V ⊧/![e 0, u, v, e 4] (boundedInternalSetBinaryNameWitness kpair.dfn) := by
  simp [-Defined.eval_iff, boundedInternalSetCodeNamePairStep, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff, eval_boundedValueGraph_iff]

theorem eval_boundedInternalSetCodeNameStepWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetCodeNameStepWitness ↔
      (e 1 = ∅ ∧ e 0 = internalSetEmptyName) ∨
      (e 1 ≠ ∅ ∧ e 1 ∈ (ω : V) ∧ ∃ q ∈ e 3, ∃ u ∈ e 4,
        q = ⋃ˢ (e 1) ∧ u = (e 2) ‘ q ∧
          V ⊧/![e 0, u, e 4] boundedInternalSetSuccNameWitness) ∨
      (e 1 ≠ ∅ ∧ e 1 ∉ (ω : V) ∧ IsKPair (e 1) ∧
        ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ u ∈ e 4, ∃ v ∈ e 4,
          a = kpair.π₁ (e 1) ∧ b = kpair.π₂ (e 1) ∧ u = (e 2) ‘ a ∧ v = (e 2) ‘ b ∧
            V ⊧/![e 0, u, v, e 4] (boundedInternalSetBinaryNameWitness kpair.dfn)) ∨
      (e 1 ≠ ∅ ∧ e 1 ∉ (ω : V) ∧ ¬ IsKPair (e 1) ∧ e 0 = internalSetEmptyName) := by
  simp [-Defined.eval_iff, boundedInternalSetCodeNameStepWitness, eval_boundedNumeralGraph_iff,
    eval_boundedNaturalGraph_iff, eval_boundedIsKPairGraph_iff,
      eval_boundedInternalSetEmptyName_iff,
    eval_natural_step, eval_pair_step, zero_def]

theorem boundedInternalSetCodeNameStepWitness_mono_support {y p f A C W : V}
    (hCW : C ⊆ W) (hAccept : V ⊧/![y, p, f, A, C] boundedInternalSetCodeNameStepWitness) :
    V ⊧/![y, p, f, A, W] boundedInternalSetCodeNameStepWitness := by
  have hBranches := (eval_boundedInternalSetCodeNameStepWitness_iff _).mp hAccept
  dsimp only [Matrix.cons_val] at hBranches
  apply (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr
  dsimp only [Matrix.cons_val]
  rcases hBranches with h0 | hn | hp | hInvalid
  · exact .inl h0
  · obtain ⟨h0, hn, q, hq, u, hu, hqEq, huEq, hName⟩ := hn
    exact .inr (.inl ⟨h0, hn, q, hq, u, hCW _ hu, hqEq, huEq,
      boundedInternalSetSuccNameWitness_mono_support hCW hName⟩)
  · obtain ⟨h0, hn, hp, a, ha, b, hb, u, hu, v, hv, haEq, hbEq, huEq, hvEq, hName⟩ := hp
    exact .inr (.inr (.inl ⟨h0, hn, hp, a, ha, b, hb, u, hCW _ hu, v, hCW _ hv,
      haEq, hbEq, huEq, hvEq, boundedInternalSetBinaryNameWitness_mono_support hCW hName⟩))
  · exact .inr (.inr (.inr hInvalid))

/-- Acceptance verifies the unchanged total step and every actual child
obligation, even when the supplied history is malformed or infinite. -/
theorem boundedInternalSetCodeNameStepWitness_sound {y p f A C : V}
    (hAccept : V ⊧/![y, p, f, A, C] boundedInternalSetCodeNameStepWitness) :
    y = internalSetCodeNameStep p f ∧ ∀ q, internalSetCodeNameChild q p → q ∈ A := by
  have hBranches := (eval_boundedInternalSetCodeNameStepWitness_iff _).mp hAccept
  dsimp only [Matrix.cons_val] at hBranches
  rcases hBranches with h0 | hn | hp | hInvalid
  · obtain ⟨rfl, hy⟩ := h0
    exact ⟨by simpa only [internalSetCodeNameStep, ite_true] using hy,
      fun q hq ↦ (internalSetCodeNameChild_empty q hq).elim⟩
  · obtain ⟨h0, hn, q, hq, u, _hu, hqEq, huEq, hName⟩ := hn
    have hy := (boundedInternalSetSuccNameWitness_sound hName).2
    refine ⟨?_, ?_⟩
    · simpa only [internalSetCodeNameStep, h0, ite_false, hn, ite_true, huEq, hqEq] using hy
    · intro r hRead
      have hr := (internalSetCodeNameChild_natural_iff h0 hn).mp hRead
      simpa only [hr, hqEq] using hq
  · obtain ⟨h0, hn, hp, a, ha, b, hb, u, _hu, v, _hv, haEq, hbEq, huEq, hvEq, hName⟩ := hp
    have hy := (boundedInternalSetBinaryNameWitness_sound hName).2.2
    change y = internalSetPairName u v at hy
    refine ⟨?_, ?_⟩
    · simpa only [internalSetCodeNameStep, h0, hn, hp, ite_false, ite_true, huEq, hvEq, haEq,
        hbEq] using hy
    · intro q hRead
      rcases hRead with ⟨_, hNat, _⟩ | ⟨_hp, hq⟩
      · exact (hn hNat).elim
      · rcases hq with hq | hq
        · simpa only [hq, haEq] using ha
        · simpa only [hq, hbEq] using hb
  · obtain ⟨h0, hn, hp, hy⟩ := hInvalid
    refine ⟨by simpa only [internalSetCodeNameStep, h0, hn, hp, ite_false] using hy, ?_⟩
    intro q hRead
    rcases hRead with ⟨_, hNat, _⟩ | ⟨hPair, _⟩
    · exact (hn hNat).elim
    · exact (hp hPair).elim

/-- Finite local auxiliaries need only HF active read values; the history
may itself be infinite. Recursive child-domain closure is explicit. -/
theorem exists_hf_boundedInternalSetCodeNameStepWitness_of_reads {p f A : V}
    (hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A)
    (hValues : ∀ q, internalSetCodeNameChild q p → f ‘ q ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetCodeNameStep p f, p, f, A, C] boundedInternalSetCodeNameStepWitness := by
  classical
  by_cases h0 : p = ∅
  · refine ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inl ⟨h0, ?_⟩)⟩
    simp only [internalSetCodeNameStep, h0, ite_true, Matrix.cons_val_zero]
  by_cases hn : p ∈ (ω : V)
  · have hRead : internalSetCodeNameChild (⋃ˢ p) p := .inl ⟨h0, hn, rfl⟩
    have hu := hValues _ hRead
    obtain ⟨E, hE, hName⟩ := exists_hf_boundedInternalSetSuccNameWitness hu
    let C := insert (f ‘ (⋃ˢ p)) E
    have hEC : E ⊆ C := by intro x hx; simp [C, hx]
    refine ⟨C, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hu hE,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inl ?_))⟩
    refine ⟨h0, hn, ⋃ˢ p, hClosed _ hRead, f ‘ (⋃ˢ p), by simp [C], rfl, rfl, ?_⟩
    have hName' := boundedInternalSetSuccNameWitness_mono_support hEC hName
    simp only [internalSetCodeNameStep, h0, hn, ite_false, ite_true]
    exact hName'
  by_cases hp : IsKPair p
  · have hReadA : internalSetCodeNameChild (kpair.π₁ p) p := .inr ⟨hp, .inl rfl⟩
    have hReadB : internalSetCodeNameChild (kpair.π₂ p) p := .inr ⟨hp, .inr rfl⟩
    have hu := hValues _ hReadA
    have hv := hValues _ hReadB
    obtain ⟨E, hE, hName⟩ := exists_hf_boundedInternalSetBinaryNameWitness kpair.dfn hu hv
    let C := insert (f ‘ (kpair.π₁ p)) (insert (f ‘ (kpair.π₂ p)) E)
    have hEC : E ⊆ C := by intro x hx; simp [C, hx]
    refine ⟨C, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hu
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hv hE),
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inr (.inl ?_)))⟩
    refine ⟨h0, hn, hp, kpair.π₁ p, hClosed _ hReadA, kpair.π₂ p, hClosed _ hReadB,
      f ‘ (kpair.π₁ p), by simp [C], f ‘ (kpair.π₂ p), by simp [C], rfl, rfl, rfl, rfl, ?_⟩
    have hName' := boundedInternalSetBinaryNameWitness_mono_support hEC hName
    change V ⊧/![internalSetPairName (f ‘ (kpair.π₁ p)) (f ‘ (kpair.π₂ p)),
      f ‘ (kpair.π₁ p), f ‘ (kpair.π₂ p),
        C] (boundedInternalSetBinaryNameWitness kpair.dfn) at hName'
    simp only [internalSetCodeNameStep, h0, hn, hp, ite_false, ite_true]
    exact hName'
  · refine ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy,
      (eval_boundedInternalSetCodeNameStepWitness_iff _).mpr (.inr (.inr (.inr ⟨h0, hn, hp, ?_⟩)))⟩
    simp only [internalSetCodeNameStep, h0, hn, hp, ite_false, Matrix.cons_val_zero]

theorem exists_hf_boundedInternalSetCodeNameStepWitness {p f A : V}
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetCodeNameStep p f, p, f, A, C] boundedInternalSetCodeNameStepWitness :=
  exists_hf_boundedInternalSetCodeNameStepWitness_of_reads hClosed
    (fun q _ ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy hf q)

/-- No precondition on the purported witnesses is needed: accepted
literal certificates supply their own finite-support justification. -/
theorem boundedInternalSetCodeNameWitness_sound {y p U A B f c D E g C : V}
    (hAccept : V ⊧/![y, p, U, A, B, f, c, D, E, g, C] boundedInternalSetCodeNameWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetCodeName p :=
  boundedHFAuxRecursionWitness_sound boundedInternalSetCodeNameStepWitness
    internalSetCodeNameChild internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun _ _ _ hRead ↦ internalSetCodeNameChild_rank_lt hRead)
    internalSetCodeNameStep_isPredecessorLocal
    (fun _ _ _ _ _ hStep ↦ boundedInternalSetCodeNameStepWitness_sound hStep) hAccept

private theorem step_complete_on_local_graph (A B f p y : V)
    (hfHF : f ∈ cumulativeHierarchy (ω : V)) (hf : f ∈ B ^ A)
    (hGraph : IsLocalRecursionGraph internalSetCodeNameChild internalSetCodeNameStep f)
    (hp : p ∈ A) (_hy : y ∈ B) (hpy : ⟨p, y⟩ₖ ∈ f) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![y, p, f, A, C] boundedInternalSetCodeNameStepWitness := by
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hpDomain : p ∈ domain f := hDomain.symm ▸ hp
  have hClosed : ∀ q, internalSetCodeNameChild q p → q ∈ A :=
    fun q hRead ↦ hDomain ▸ hGraph.2.1 p hpDomain q hRead
  obtain ⟨C, hC, hAccept⟩ := exists_hf_boundedInternalSetCodeNameStepWitness hfHF hClosed
  have hy : y = internalSetCodeNameStep p f :=
    (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hGraph.2.2 p hpDomain))
  exact ⟨C, hC, hy.symm ▸ hAccept⟩

/-- Every raw HF input has nine actual HF certificate sets for its native
computation. Selection of local supports uses native finite definable
choice, not an externally enumerated trace or object-level choice. -/
theorem exists_hf_boundedInternalSetCodeNameWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![internalSetCodeName p, p, U, A, B, f, c, D, E, g,
                C] boundedInternalSetCodeNameWitness :=
  exists_hf_boundedHFAuxRecursionWitness boundedInternalSetCodeNameStepWitness
    internalSetCodeNameChild internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun _ _ _ hRead ↦ internalSetCodeNameChild_rank_lt hRead)
    internalSetCodeNameStep_isPredecessorLocal
    (fun p _ ↦ internalSetCodeName_mem_cumulativeHierarchy_omega p)
    (fun _ _ _ _ _ _ hCW hStep ↦ boundedInternalSetCodeNameStepWitness_mono_support hCW hStep)
    step_complete_on_local_graph hp

theorem internalSetCodeName_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetCodeName p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y, p, U, A, B, f, c, D, E, g, C] boundedInternalSetCodeNameWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetCodeNameWitness hp
  · rintro ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, C, _hC, hAccept⟩
    exact (boundedInternalSetCodeNameWitness_sound hAccept).2

@[simp] theorem eval_internalSetCodeNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetCodeNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetCodeName (e 1) := by
  rw [internalSetCodeNameCertificateGraph, eval_hfAuxRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U, A, B, f, c, D, E, g, C, hAccept⟩
    exact boundedInternalSetCodeNameWitness_sound hAccept
  · rintro ⟨hp, hy⟩
    obtain ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, C, _hC, hAccept⟩ :=
      exists_hf_boundedInternalSetCodeNameWitness hp
    exact ⟨U, A, B, f, c, D, E, g, C, hy.symm ▸ hAccept⟩

instance internalSetCodeNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetCodeName p)
      via internalSetCodeNameCertificateGraph :=
  ⟨eval_internalSetCodeNameCertificateGraph_iff⟩

theorem eval_internalSetCodeNameCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetCodeNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e internalSetCodeName.dfn := by
  simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFNameBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Literal local insertion-name computation. Arguments are y,p,f,A,C.
A bounds the actual dependency domain; C bounds only local certificates.
The empty default uses intrinsic pair recognition, never missing support. -/
def boundedInternalSetHFNameStepWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedKPairGraph #5 #3 #2 ⋏
      Semiformula.rel Language.Set.Rel.mem ![#3, #7] ⋏
      Semiformula.rel Language.Set.Rel.mem ![#2, #7] ⋏
      boundedValueGraph #1 #6 #3 ⋏ boundedValueGraph #0 #6 #2 ⋏
      (boundedInternalSetBinaryNameWitness isInsert).subst ![#4, #1, #0, #8])))) ⋎
    (∼boundedIsKPairGraph #1 ⋏ boundedInternalSetEmptyName.subst ![#0])

theorem boundedInternalSetHFNameStepWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetHFNameStepWitness :=
  .or (.bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (.rel _ _) (.and (.rel _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.and (boundedValueGraph_membershipBounded _ _ _)
            ((boundedInternalSetBinaryNameWitness_membershipBounded isInsert).subst _))))))))))
    (.and (boundedIsKPairGraph_membershipBounded _).neg
      (boundedInternalSetEmptyName_membershipBounded.subst _))

/-- Full HF-name verifier with a separate common local-auxiliary support.
Arguments are y, p, U, A, B, f, c, D, E, g, C. -/
def boundedInternalSetHFNameWitness : Semisentence ℒₛₑₜ 11 :=
  boundedHFAuxRecursionWitness boundedInternalSetHFNameStepWitness

theorem boundedInternalSetHFNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetHFNameWitness :=
  boundedHFAuxRecursionWitness_membershipBounded
    boundedInternalSetHFNameStepWitness_membershipBounded

/-- The graph retains an explicit HF-input guard; only the checking
matrix, not its existential prefix, is membership-bounded. -/
def internalSetHFNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  hfAuxRecursionCertificateGraph boundedInternalSetHFNameStepWitness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetHFNameStepWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetHFNameStepWitness ↔
      (∃ q ∈ e 4, ∃ r ∈ e 4, ∃ a ∈ e 4, ∃ b ∈ e 4,
        e 1 = ⟨q, r⟩ₖ ∧ q ∈ e 3 ∧ r ∈ e 3 ∧ a = (e 2) ‘ q ∧ b = (e 2) ‘ r ∧
          V ⊧/![e 0, a, b, e 4] (boundedInternalSetBinaryNameWitness isInsert)) ∨
      (¬ IsKPair (e 1) ∧ e 0 = internalSetEmptyName) := by
  simp [boundedInternalSetHFNameStepWitness, eval_boundedKPairGraph_iff,
    eval_boundedValueGraph_iff, eval_boundedIsKPairGraph_iff,
    -Defined.eval_iff]
  rfl

theorem boundedInternalSetHFNameStepWitness_mono_support {y p f A C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![y, p, f, A, C] boundedInternalSetHFNameStepWitness) :
    V ⊧/![y, p, f, A, D] boundedInternalSetHFNameStepWitness := by
  rw [eval_boundedInternalSetHFNameStepWitness_iff] at h ⊢
  rcases h with h | h
  · obtain ⟨q, hq, r, hr, a, ha, b, hb, hp, hqA, hrA, haEq, hbEq, hName⟩ := h
    exact Or.inl ⟨q, hCD _ hq, r, hCD _ hr, a, hCD _ ha, b, hCD _ hb, hp, hqA, hrA,
      haEq, hbEq, boundedInternalSetBinaryNameWitness_mono_support hCD hName⟩
  · exact Or.inr h

/-- Soundness needs no functionhood, HF or closure premise: the local
matrix checks actual total raw values and actual child-domain membership. -/
theorem boundedInternalSetHFNameStepWitness_sound {y p f A C : V}
    (h : V ⊧/![y, p, f, A, C] boundedInternalSetHFNameStepWitness) :
    y = internalSetHFNameStep p f ∧ ∀ q, internalSetPairChild q p → q ∈ A := by
  classical
  rcases (eval_boundedInternalSetHFNameStepWitness_iff _).mp h with h | h
  · obtain ⟨q, _hq, r, _hr, a, _ha, b, _hb, hp, hqA, hrA, haEq, hbEq, hName⟩ := h
    obtain ⟨_haHF, _hbHF, hy⟩ := boundedInternalSetBinaryNameWitness_sound hName
    change p = ⟨q, r⟩ₖ at hp
    change a = f ‘ q at haEq
    change b = f ‘ r at hbEq
    change y = internalSetInsertName a b at hy
    subst p
    refine ⟨?_, ?_⟩
    · simpa only [internalSetHFNameStep, isKPair_kpair, ite_true, kpair.π₁_kpair,
        kpair.π₂_kpair, haEq, hbEq] using hy
    · intro z hz
      rcases internalSetPairChild_kpair_iff.mp hz with rfl | rfl
      · exact hqA
      · exact hrA
  · obtain ⟨hp, hy⟩ := h
    change ¬ IsKPair p at hp
    change y = internalSetEmptyName at hy
    refine ⟨?_, ?_⟩
    · simpa only [internalSetHFNameStep, hp, ite_false] using hy
    · intro q hq
      exact False.elim (not_internalSetPairChild_of_not_pair hp hq)

/-- Only actual child reads must be HF. In particular the supplied raw
history may be infinite; no full old rank-recursion history is bounded. -/
theorem exists_hf_boundedInternalSetHFNameStepWitness_of_reads {p f A : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetPairChild q p → q ∈ A)
    (hReadHF : ∀ q, internalSetPairChild q p → f ‘ q ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetHFNameStep p f, p, f, A, C] boundedInternalSetHFNameStepWitness := by
  classical
  by_cases hpPair : IsKPair p
  · obtain ⟨q, r, rfl⟩ := hpPair
    have hqHF : q ∈ cumulativeHierarchy (ω : V) := by
      simpa only [kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
    have hrHF : r ∈ cumulativeHierarchy (ω : V) := by
      simpa only [kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
    have haHF := hReadHF q (internalSetPairChild_kpair_left q r)
    have hbHF := hReadHF r (internalSetPairChild_kpair_right q r)
    obtain ⟨E, hE, hName⟩ := exists_hf_boundedInternalSetBinaryNameWitness isInsert haHF hbHF
    let C := insert q (insert r (insert (f ‘ q) (insert (f ‘ r) E)))
    have hC : C ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hqHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hrHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy haHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hbHF hE)))
    have hEC : E ⊆ C := by intro z hz; simp [C, hz]
    refine ⟨C, hC, (eval_boundedInternalSetHFNameStepWitness_iff _).mpr (Or.inl ?_)⟩
    refine ⟨q, by simp [C], r, by simp [C], f ‘ q, by simp [C], f ‘ r, by simp [C],
      rfl, hClosed q (internalSetPairChild_kpair_left q r),
      hClosed r (internalSetPairChild_kpair_right q r), rfl, rfl, ?_⟩
    simp only [internalSetHFNameStep, isKPair_kpair, ite_true, kpair.π₁_kpair, kpair.π₂_kpair]
    exact boundedInternalSetBinaryNameWitness_mono_support hEC hName
  · refine ⟨∅, ?_, (eval_boundedInternalSetHFNameStepWitness_iff _).mpr (Or.inr ?_)⟩
    · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    · exact ⟨hpPair, by simp [internalSetHFNameStep, hpPair]⟩

theorem exists_hf_boundedInternalSetHFNameStepWitness {p f A : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ q, internalSetPairChild q p → q ∈ A) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetHFNameStep p f, p, f, A, C] boundedInternalSetHFNameStepWitness :=
  exists_hf_boundedInternalSetHFNameStepWitness_of_reads hp hClosed
    (fun q _hq ↦ IsOrdinal.ω.value_mem_cumulativeHierarchy hf q)

theorem boundedInternalSetHFNameWitness_sound {y p U A B f c D E g C : V}
    (h : V ⊧/![y, p, U, A, B, f, c, D, E, g, C] boundedInternalSetHFNameWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetHFName p :=
  boundedHFAuxRecursionWitness_sound boundedInternalSetHFNameStepWitness
    internalSetPairChild internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ _ hChild ↦ internalSetPairChild_rank_lt hChild)
    internalSetHFNameStep_isPredecessorLocal
    (fun _ _ _ _ _ hStep ↦ boundedInternalSetHFNameStepWitness_sound hStep) h

/-- Every native HF input, not merely externally quoted syntax, admits
HF witnesses for the bounded name-computation matrix. -/
theorem exists_hf_boundedInternalSetHFNameWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![internalSetHFName p, p, U, A, B, f, c, D, E, g, C]
                boundedInternalSetHFNameWitness := by
  apply exists_hf_boundedHFAuxRecursionWitness boundedInternalSetHFNameStepWitness
    internalSetPairChild internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ _ hChild ↦ internalSetPairChild_rank_lt hChild)
    internalSetHFNameStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x)
    (fun _ _ _ _ _ _ hCD hStep ↦
      boundedInternalSetHFNameStepWitness_mono_support hCD hStep) ?_ hp
  intro A B f p y hfHF hf hLocal hpA _hyB hpy
  have hpDom : p ∈ domain f := mem_domain_of_kpair_mem hpy
  have hDom : domain f = A := domain_eq_of_mem_function hf
  have hyEq : y = internalSetHFNameStep p f :=
    (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hLocal.2.2 p hpDom))
  have hClosed : ∀ q, internalSetPairChild q p → q ∈ A := by
    intro q hqp
    exact hDom ▸ hLocal.2.1 p hpDom q hqp
  have hpHF : p ∈ cumulativeHierarchy (ω : V) :=
    (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
      (domain f) (IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF) p hpDom
  simpa only [hyEq] using exists_hf_boundedInternalSetHFNameStepWitness hpHF hfHF hClosed

theorem internalSetHFName_eq_iff_hf_bounded_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y, p, U, A, B, f, c, D, E, g, C] boundedInternalSetHFNameWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetHFNameWitness hp
  · rintro ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, C, _hC, h⟩
    exact (boundedInternalSetHFNameWitness_sound h).2

theorem eval_internalSetHFName_dfn_iff_hf_bounded_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFName.dfn ↔
      ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
        ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
          ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
            ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
              ∃ C ∈ cumulativeHierarchy (ω : V),
                V ⊧/![y, p, U, A, B, f, c, D, E, g, C] boundedInternalSetHFNameWitness := by
  simpa using internalSetHFName_eq_iff_hf_bounded_certificate hp y

@[simp] theorem eval_internalSetHFNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetHFNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetHFName (e 1) := by
  rw [internalSetHFNameCertificateGraph, eval_hfAuxRecursionCertificateGraph_iff]
  constructor
  · rintro ⟨U, A, B, f, c, D, E, g, C, h⟩
    exact boundedInternalSetHFNameWitness_sound h
  · rintro ⟨hp, hy⟩
    obtain ⟨U, _hU, A, _hA, B, _hB, f, _hf, c, _hc, D, _hD, E, _hE, g, _hg, C, _hC, h⟩ :=
      exists_hf_boundedInternalSetHFNameWitness hp
    exact ⟨U, A, B, f, c, D, E, g, C, hy.symm ▸ h⟩

instance internalSetHFNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetHFName p) via internalSetHFNameCertificateGraph :=
  ⟨eval_internalSetHFNameCertificateGraph_iff⟩

theorem eval_internalSetHFNameCertificateGraph_iff_original {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFNameCertificateGraph ↔ V ⊧/![y, p] internalSetHFName.dfn := by
  simp [hp]
end
end FFL.FirstOrder.SetTheory
