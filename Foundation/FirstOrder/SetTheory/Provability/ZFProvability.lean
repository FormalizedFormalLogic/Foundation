module

public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.ProvabilityOperator
public import Foundation.FirstOrder.SetTheory.Model.Inaccessible
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms

/-!
# Internal ZF and ZFC Provability and Soundness

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### SetProvabilityOperator -/

namespace FFL.FirstOrder.SetTheory
section
open ProvabilityAbstraction

/-- First-order completeness specialized to set-structure models of a theory extending `𝗘𝗤 ℒₛₑₜ`. -/
theorem provable_of_models.{u} (T : Theory ℒₛₑₜ) [𝗘𝗤 ℒₛₑₜ ⪯ T] {σ : Sentence ℒₛₑₜ}
    (h : ∀ (M : Type u) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ σ) :
    T ⊢ σ := by
  apply Theory.Proof.complete.{0, u}
  rw [FFL.FirstOrder.consequence_iff]
  intro M _ _ hT
  have : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := models_of_subtheory hT
  have : (QuotNormalize M)↓[ℒₛₑₜ] ⊧* T :=
    (QuotNormalize.elementary_equiv (M := M)).modelsTheory.mpr hT
  exact (QuotNormalize.elementary_equiv (M := M)).models.mp (h (QuotNormalize M))

/-- A unary set-language predicate, applied to parameter-free names of
native sentence codes, supplies an operator when D1 is actually proved.
Neither D1 nor the remaining derivability conditions are inferred merely
from definability of the predicate. -/
def setCodeProvabilityOperator {T₀ T : Theory ℒₛₑₜ} (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ) :
    ProvabilityOperator T₀ T where
  prov := applyToSetSentenceCode p
  bew_def := hD1

@[simp] theorem setCodeProvabilityOperator_apply {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ)
    (σ : Sentence ℒₛₑₜ) :
    setCodeProvabilityOperator p hD1 σ = applyToSetSentenceCode p σ := rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_setCodeProvabilityOperator {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ)
    (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setCodeProvabilityOperator p hD1 σ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence σ] p :=
  models_applyToSetSentenceCode p σ

@[simp] theorem models_setCodeProvabilityOperator_con {T₀ T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → T₀ ⊢ applyToSetSentenceCode p σ) :
    V↓[ℒₛₑₜ] ⊧ (setCodeProvabilityOperator p hD1).con ↔
      ¬ V ⊧/![SetSyntaxQuotation.quoteSetSentence (⊥ : Sentence ℒₛₑₜ)] p := by
  simp [ProvabilityOperator.con]

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The desired ZF obstruction once the concrete native provability
operator, its fixed point, and the formalized Con(ZF) proof are supplied.
The sentence cZF is an explicit argument, not an alias for external
Entailment.Consistent; this theorem does not construct those missing data. -/
theorem zf_inaccessible_relative_consistency_obstruction
    (B : ProvabilityOperator ZermeloFraenkelInaccessible ZermeloFraenkelInaccessible)
    [B.HBL] (hCon : Entailment.Consistent ZermeloFraenkelInaccessible)
    (hFix : B.HasGodelFixedPoint) {cZF : Sentence ℒₛₑₜ}
    (hReflection : ZermeloFraenkelInaccessible ⊢ cZF) : 𝗭𝗙 ⊬ cZF 🡒 B.con :=
  @ProvabilityOperator.relative_consistency_obstruction _ _ _ B _ _ hCon _ _ hFix _ hReflection

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The analogous conditional ZFC obstruction. All proof-coding and
reflection obligations remain visible in its premises. -/
theorem zfc_inaccessible_relative_consistency_obstruction
    (B : ProvabilityOperator ZermeloFraenkelChoiceInaccessible
      ZermeloFraenkelChoiceInaccessible)
    [B.HBL] (hCon : Entailment.Consistent ZermeloFraenkelChoiceInaccessible)
    (hFix : B.HasGodelFixedPoint) {cZFC : Sentence ℒₛₑₜ}
    (hReflection : ZermeloFraenkelChoiceInaccessible ⊢ cZFC) : 𝗭𝗙𝗖 ⊬ cZFC 🡒 B.con :=
  @ProvabilityOperator.relative_consistency_obstruction _ _ _ B _ _ hCon _ _ hFix _ hReflection
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetZFProvability -/

namespace FFL.FirstOrder.SetTheory
section
/-- Concrete parameter-free native ZF provability, applied to a sentence
code. The theory argument is now the actual native axiom set, not a free
parameter or a quoted enumeration of external axioms. -/
def InternalSetZFProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

def InternalSetZFCProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFCAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

/-- Concrete consistency sentences for the native Tait calculus. As in
the underlying checker, consistency excludes a proof of the empty sequent.
These definitions do not assert the Hilbert--Bernays--Loeb conditions. -/
def setZFConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

def setZFCConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def InternalSetZFProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFAxioms : V) ({p} : V)

def InternalSetZFCProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFCAxioms : V) ({p} : V)

instance InternalSetZFProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFProvable via InternalSetZFProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFProvable.dfn, InternalSetZFProvable]⟩

instance InternalSetZFCProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCProvable via InternalSetZFCProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFCProvable.dfn, InternalSetZFCProvable]⟩

instance InternalSetZFProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFProvable :=
  InternalSetZFProvable.defined.to_definable

instance InternalSetZFCProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFCProvable :=
  InternalSetZFCProvable.defined.to_definable

@[simp] theorem models_setZFConsistency_iff :
    V↓[ℒₛₑₜ] ⊧ setZFConsistency ↔ InternalSetTaitConsistent (internalSetZFAxioms : V) := by
  simp [setZFConsistency, models_iff]

@[simp] theorem models_setZFCConsistency_iff :
    V↓[ℒₛₑₜ] ⊧ setZFCConsistency ↔ InternalSetTaitConsistent (internalSetZFCAxioms : V) := by
  simp [setZFCConsistency, models_iff]

theorem InternalSetZFProvable.to_zfc {p : V} (hp : InternalSetZFProvable p) :
    InternalSetZFCProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFAxioms_subset_internalSetZFCAxioms

theorem models_setZFConsistency_of_models_setZFCConsistency
    (h : V↓[ℒₛₑₜ] ⊧ setZFCConsistency) : V↓[ℒₛₑₜ] ⊧ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    ((models_setZFCConsistency_iff.mp h).anti internalSetZFAxioms_subset_internalSetZFCAxioms)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetReplacementReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native Replacement in a transitive carrier closed under images of its
members. The defining relation is the uniform native evaluator, with the
formula code and the full free-parameter assignment as set parameters.
Neither the native formula nor its free support is assumed standard. -/
theorem internalSetEval_replacementMatrix_of_transitive_image_closure {A ε p : V}
    (hA : IsTransitive A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetReplacementMatrix p) := by
  apply (internalSetEval_replacementMatrix hp hε).mpr
  intro hUnique X hX
  let R (x y : V) : Prop := y ∈ A ∧
    InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p
  have hTuple : ℒₛₑₜ-function₂[V]
      (fun x y ↦ quoteInternalAssignment A ![x, y]) := by
    change ℒₛₑₜ-function₂[V] (fun x y ↦
      assignmentPrepend A (1 : V) x (assignmentPrepend A (0 : V) y ∅))
    exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.const A)
      (Language.DefinableFunction.const (1 : V))
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₄.comp (F := assignmentPrepend)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (0 : V))
        (Language.DefinableFunction.projection 1)
        (Language.DefinableFunction.const (∅ : V)))
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    apply Language.Definable.and
    · zdef
    · exact Language.DefinableRel₅.comp (P := InternalSetEval)
        (Language.DefinableFunction.const A)
        (Language.DefinableFunction.const (ω : V))
        (Language.DefinableFunction.const ε) hTuple
        (Language.DefinableFunction.const p)
  have hRUnique : ∀ x ∈ X, ∃! y : V, R x y := by
    intro x hx
    obtain ⟨y, hy, hP, hU⟩ := hUnique x (hA.transitive _ hX _ hx)
    exact ⟨y, ⟨hy, hP⟩, fun z hz ↦ hU z hz.1 hz.2⟩
  have hSep : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    have := hR
    Language.DefinableRel.comp (P := R) kpair.π₁.definable kpair.π₂.definable
  let f : V := sep (X ×ˢ A) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hSep
  have hfA : f ∈ A ^ X := by
    apply mem_function.intro (fun _ hp ↦ sep_subset _ hp)
    intro x hx
    obtain ⟨y, hyR, hU⟩ := hRUnique x hx
    exact ExistsUnique.intro y
      (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hyR.1⟩,
        by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hyR⟩)
      (fun z hz ↦ hU z (by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hz).2))
  refine ⟨range f, hImage X hX f hfA, ?_⟩
  intro y hy
  constructor
  · intro hyRange
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hyRange
    obtain ⟨hProd, hRxy⟩ := mem_sep_iff.mp hxy
    have hx : x ∈ X := (kpair_mem_iff.mp hProd).1
    have hRxy' : R x y := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRxy
    exact ⟨x, hA.transitive _ hX _ hx, hx, hRxy'.2⟩
  · rintro ⟨x, _hxA, hx, hP⟩
    have hRxy : R x y := ⟨hy, hP⟩
    exact mem_range_iff.mpr ⟨x, mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRxy⟩⟩

/-- Every native Replacement matrix holds in an inaccessible rank stage,
for every valid full native free assignment. Smallness of stage members
and regularity supply the image bound, in ZF without choice. -/
theorem IsInaccessible.internalSetEval_replacementMatrix_cumulativeHierarchy {κ ε p : V}
    (hκ : IsInaccessible κ) (hp : IsInternalSetFormula (ω : V) (2 : V) p)
    (hε : ε ∈ (cumulativeHierarchy κ) ^ (ω : V)) :
    InternalSetEval (cumulativeHierarchy κ) (ω : V) ε ∅
      (internalSetReplacementMatrix p) := by
  apply internalSetEval_replacementMatrix_of_transitive_image_closure
    hκ.isLimitOrdinal.transitive_cumulativeHierarchy _ hp hε
  intro X hX f hf
  exact hκ.2.1.range_mem_cumulativeHierarchy_of_cardLT hκ.isLimitOrdinal
    (hκ.mem_cumulativeHierarchy_cardLT hX) hf

/-- Native universal closures of Replacement matrices are true in every
nonempty transitive carrier with native image closure. The closure may
bind an internally nonstandard number of free parameters. -/
theorem internalSetSatisfies_replacementAxiom_of_transitive_image_closure {A q : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (hq : IsInternalSetReplacementAxiom q) : internalSetSatisfies A q := by
  obtain ⟨p, hp, hClosure⟩ := hq
  apply hClosure.satisfies_of_open_valid hNonempty
  intro ε hε
  exact internalSetEval_replacementMatrix_of_transitive_image_closure hA hImage hp hε

/-- An inaccessible rank stage satisfies every native Replacement axiom,
not just quotations of fixed external schema instances. No axiom of
choice, formula decoding, or external finite-support enumeration is used. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_replacementAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetReplacementAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q := by
  obtain ⟨p, hp, hClosure⟩ := hq
  exact hClosure.satisfies_of_open_valid hκ.isLimitOrdinal.nonempty_cumulativeHierarchy
    (fun _ hε ↦ hκ.internalSetEval_replacementMatrix_cumulativeHierarchy hp hε)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSeparationReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Separation for the uniform native evaluator needs only closure
under subsets of members. The formula and its free-parameter graph may
be internally nonstandard. Ambient Separation uses their fixed uniform
evaluation predicate, never an externally indexed formula translation. -/
theorem internalSetEval_separationMatrix_of_subset_closed {A ε p : V}
    (hClosed : ∀ X ∈ A, ∀ Y : V, Y ⊆ X → Y ∈ A)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hε : ε ∈ A ^ (ω : V)) :
    InternalSetEval A (ω : V) ε ∅ (internalSetSeparationMatrix p) := by
  apply (internalSetEval_separationMatrix hp hε).mpr
  intro X hX
  let Y : V := sep X (InternalSetUnaryTruth A (ω : V) ε p)
    (internalSetUnaryTruth_parameter_definable A (ω : V) ε p)
  have hYX : Y ⊆ X := sep_subset
  refine ⟨Y, hClosed X hX Y hYX, ?_⟩
  intro z _hz
  rw [show z ∈ Y ↔ z ∈ X ∧ InternalSetUnaryTruth A (ω : V) ε p z from mem_sep_iff]
  rfl

/-- Every ordinal rank stage has the native open separation matrix
property. Rank monotonicity supplies subset closure; no cardinal
regularity, strong-limit bound, or choice principle is needed. -/
theorem IsOrdinal.internalSetEval_separationMatrix_cumulativeHierarchy {κ ε p : V}
    (hκ : IsOrdinal κ) (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hε : ε ∈ cumulativeHierarchy κ ^ (ω : V)) :
    InternalSetEval (cumulativeHierarchy κ) (ω : V) ε ∅
      (internalSetSeparationMatrix p) :=
  internalSetEval_separationMatrix_of_subset_closed
    (fun _ hX _ hY ↦ hκ.mem_cumulativeHierarchy_of_subset hX hY) hp hε

/-- Every native separation axiom holds in any nonempty carrier closed
under subsets of its members, including internally nonstandard universal
closures and free-name supports. -/
theorem internalSetSatisfies_separationAxiom_of_subset_closed {A q : V}
    (hNonempty : IsNonempty A)
    (hClosed : ∀ X ∈ A, ∀ Y : V, Y ⊆ X → Y ∈ A)
    (hq : IsInternalSetSeparationAxiom q) : internalSetSatisfies A q := by
  obtain ⟨p, hp, hClosure⟩ := hq
  exact hClosure.satisfies_of_open_valid hNonempty
    (fun _ hε ↦ internalSetEval_separationMatrix_of_subset_closed hClosed hp hε)

/-- Native separation reflection already holds at every nonempty
ordinal rank stage; inaccessible cardinal hypotheses are unnecessary. -/
theorem IsOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsOrdinal κ) (hNonempty : IsNonempty (cumulativeHierarchy κ))
    (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  internalSetSatisfies_separationAxiom_of_subset_closed hNonempty
    (fun _ hX _ hY ↦ hκ.mem_cumulativeHierarchy_of_subset hX hY) hq

/-- Nonzero limit stages are automatically nonempty, so their native
separation satisfaction needs no additional witness. -/
theorem IsLimitOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsLimitOrdinal κ) (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  hκ.1.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom
    hκ.nonempty_cumulativeHierarchy hq

/-- In particular every inaccessible stage satisfies every actual native
separation schema code, not just the quotations of external formulas. -/
theorem IsInaccessible.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom {κ q : V}
    (hκ : IsInaccessible κ) (hq : IsInternalSetSeparationAxiom q) :
    internalSetSatisfies (cumulativeHierarchy κ) q :=
  hκ.isLimitOrdinal.internalSetSatisfies_cumulativeHierarchy_of_separationAxiom hq
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetZFProofQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every external ZF axiom has its exact native code in the actual
native axiom set. This implication does not assume that all native schema
witnesses are externally standard. -/
theorem quoteSetSentence_mem_internalSetZFAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗭𝗙 : Theory ℒₛₑₜ)) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFAxioms : V) :=
  mem_internalSetZFAxioms.mpr (IsInternalSetZFAxiom.of_axiom hσ)

theorem quoteSetSentence_mem_internalSetZFCAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ (𝗭𝗙𝗖 : Theory ℒₛₑₜ)) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFCAxioms : V) :=
  mem_internalSetZFCAxioms.mpr (IsInternalSetZFCAxiom.of_axiom hσ)

/-- An actual external ZF proof quotes to the concrete native checker.
This is a modelwise quotation theorem; formalized D1 remains separate. -/
theorem internalSetZFProvable_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFAxioms h) hσ

theorem internalSetZFCProvable_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    InternalSetZFCProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFCAxioms h) hσ

/-- The fixed provability sentence applied to a named sentence code is
true whenever the corresponding external theorem has a proof. Neither
provability of this instance in ZF nor HBL is implicit in the conclusion. -/
theorem models_zfProvability_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    V↓[ℒₛₑₜ] ⊧ applyToSetSentenceCode InternalSetZFProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFProvable_of_provable (V := V) hσ

theorem models_zfcProvability_of_provable {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    V↓[ℒₛₑₜ] ⊧ applyToSetSentenceCode InternalSetZFCProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFCProvable_of_provable (V := V) hσ

/-- A model of the concrete native consistency sentence implies external
syntactic consistency, by the actual proof-quotation map above. The
converse and the internal consistency-reflection proof are not asserted. -/
theorem consistent_zf_of_models_setZFConsistency (h : V↓[ℒₛₑₜ] ⊧ setZFConsistency) :
    Entailment.Consistent (𝗭𝗙 : Theory ℒₛₑₜ) :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFAxioms hσ)
    (models_setZFConsistency_iff.mp h)

theorem consistent_zfc_of_models_setZFCConsistency (h : V↓[ℒₛₑₜ] ⊧ setZFCConsistency) :
    Entailment.Consistent (𝗭𝗙𝗖 : Theory ℒₛₑₜ) :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFCAxioms hσ)
    (models_setZFCConsistency_iff.mp h)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetInaccessibleProvability -/

namespace FFL.FirstOrder.SetTheory
section
def internalSetZFIAxioms.dfn : Semisentence ℒₛₑₜ 1 :=
  internalSetTheoryExtension.namedDfn internalSetZFAxioms.dfn Axiom.existsInaccessible

def internalSetZFCIAxioms.dfn : Semisentence ℒₛₑₜ 1 :=
  internalSetTheoryExtension.namedDfn internalSetZFCAxioms.dfn Axiom.existsInaccessible

/-- Concrete provability predicates for the two inaccessible extensions.
The extra axiom is a named syntax code, not an assumption that the ambient
model has an inaccessible cardinal or satisfies choice. -/
def InternalSetZFIProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFIAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

def InternalSetZFCIProvable.dfn : Semisentence ℒₛₑₜ 1 := f“p.
  ∃ T, !internalSetZFCIAxioms.dfn T ∧ !InternalSetTaitProvable.dfn T (!singleton.dfn p)”

/-- These closed consistency sentences exclude an empty-sequent proof.
They are not identified here with operator-consistency at falsum. -/
def setZFIConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFIAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

def setZFCIConsistency : Sentence ℒₛₑₜ := f“∃ T,
  !internalSetZFCIAxioms.dfn T ∧ !InternalSetTaitConsistent.dfn T”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetZFIAxioms : V :=
  internalSetTheoryExtension Axiom.existsInaccessible (internalSetZFAxioms : V)

noncomputable def internalSetZFCIAxioms : V :=
  internalSetTheoryExtension Axiom.existsInaccessible (internalSetZFCAxioms : V)

instance internalSetZFIAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFIAxioms : V) via internalSetZFIAxioms.dfn :=
  internalSetTheoryExtension.named_defined internalSetZFAxioms.dfn
    Axiom.existsInaccessible (internalSetZFAxioms : V)

instance internalSetZFCIAxioms.defined :
    ℒₛₑₜ-function₀[V] (internalSetZFCIAxioms : V) via internalSetZFCIAxioms.dfn :=
  internalSetTheoryExtension.named_defined internalSetZFCAxioms.dfn
    Axiom.existsInaccessible (internalSetZFCAxioms : V)

instance internalSetZFIAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFIAxioms : V) :=
  internalSetZFIAxioms.defined.to_definable

instance internalSetZFCIAxioms.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetZFCIAxioms : V) :=
  internalSetZFCIAxioms.defined.to_definable

@[simp] theorem mem_internalSetZFIAxioms {p : V} :
    p ∈ (internalSetZFIAxioms : V) ↔
      p = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        IsInternalSetZFAxiom p := by
  simp only [internalSetZFIAxioms, mem_internalSetTheoryExtension, mem_internalSetZFAxioms]

@[simp] theorem mem_internalSetZFCIAxioms {p : V} :
    p ∈ (internalSetZFCIAxioms : V) ↔
      p = SetSyntaxQuotation.quoteSetSentence Axiom.existsInaccessible ∨
        IsInternalSetZFCAxiom p := by
  simp only [internalSetZFCIAxioms, mem_internalSetTheoryExtension, mem_internalSetZFCAxioms]

theorem internalSetZFAxioms_subset_internalSetZFIAxioms :
    (internalSetZFAxioms : V) ⊆ internalSetZFIAxioms :=
  subset_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFAxioms

theorem internalSetZFCAxioms_subset_internalSetZFCIAxioms :
    (internalSetZFCAxioms : V) ⊆ internalSetZFCIAxioms :=
  subset_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFCAxioms

theorem internalSetZFIAxioms_subset_internalSetZFCIAxioms :
    (internalSetZFIAxioms : V) ⊆ internalSetZFCIAxioms :=
  internalSetTheoryExtension_mono Axiom.existsInaccessible
    internalSetZFAxioms_subset_internalSetZFCAxioms

theorem internalSetZFIAxioms_sentences :
    ∀ p ∈ (internalSetZFIAxioms : V), IsInternalSetSentence p :=
  internalSetTheoryExtension_sentences Axiom.existsInaccessible internalSetZFAxioms_sentences

theorem internalSetZFCIAxioms_sentences :
    ∀ p ∈ (internalSetZFCIAxioms : V), IsInternalSetSentence p :=
  internalSetTheoryExtension_sentences Axiom.existsInaccessible internalSetZFCAxioms_sentences

theorem internalSetZFIAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFIAxioms : V) ⊆ cumulativeHierarchy (ω : V) :=
  fun p hp ↦ (internalSetZFIAxioms_sentences p hp).mem_cumulativeHierarchy_omega

theorem internalSetZFCIAxioms_subset_cumulativeHierarchy_omega :
    (internalSetZFCIAxioms : V) ⊆ cumulativeHierarchy (ω : V) :=
  fun p hp ↦ (internalSetZFCIAxioms_sentences p hp).mem_cumulativeHierarchy_omega

/-- Only forward external axiom inclusion is used; no standardness of
all native schema witnesses is inferred. -/
theorem quoteSetSentence_mem_internalSetZFIAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ ZermeloFraenkelInaccessible) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFIAxioms : V) := by
  rcases hσ with hZF | hI
  · exact internalSetZFAxioms_subset_internalSetZFIAxioms _
      (quoteSetSentence_mem_internalSetZFAxioms hZF)
  · have hEq : σ = Axiom.existsInaccessible := by
      simpa [InaccessibleCardinalExistence] using hI
    subst σ
    exact quote_mem_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFAxioms

theorem quoteSetSentence_mem_internalSetZFCIAxioms {σ : Sentence ℒₛₑₜ}
    (hσ : σ ∈ ZermeloFraenkelChoiceInaccessible) :
    SetSyntaxQuotation.quoteSetSentence (V := V) σ ∈ (internalSetZFCIAxioms : V) := by
  rcases hσ with hZFC | hI
  · exact internalSetZFCAxioms_subset_internalSetZFCIAxioms _
      (quoteSetSentence_mem_internalSetZFCAxioms hZFC)
  · have hEq : σ = Axiom.existsInaccessible := by
      simpa [InaccessibleCardinalExistence] using hI
    subst σ
    exact quote_mem_internalSetTheoryExtension Axiom.existsInaccessible internalSetZFCAxioms

def InternalSetZFIProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFIAxioms : V) ({p} : V)

def InternalSetZFCIProvable (p : V) : Prop :=
  InternalSetTaitProvable (internalSetZFCIAxioms : V) ({p} : V)

instance InternalSetZFIProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFIProvable via InternalSetZFIProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFIProvable.dfn, InternalSetZFIProvable]⟩

instance InternalSetZFCIProvable.defined :
    ℒₛₑₜ-predicate[V] InternalSetZFCIProvable via InternalSetZFCIProvable.dfn :=
  ⟨fun v ↦ by simp [InternalSetZFCIProvable.dfn, InternalSetZFCIProvable]⟩

instance InternalSetZFIProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFIProvable :=
  InternalSetZFIProvable.defined.to_definable

instance InternalSetZFCIProvable.definable : ℒₛₑₜ-predicate[V] InternalSetZFCIProvable :=
  InternalSetZFCIProvable.defined.to_definable

@[simp] theorem models_setZFIConsistency_iff :
    V↓[ℒₛₑₜ] ⊧ setZFIConsistency ↔ InternalSetTaitConsistent (internalSetZFIAxioms : V) := by
  simp [setZFIConsistency, models_iff]

@[simp] theorem models_setZFCIConsistency_iff :
    V↓[ℒₛₑₜ] ⊧ setZFCIConsistency ↔ InternalSetTaitConsistent (internalSetZFCIAxioms : V) := by
  simp [setZFCIConsistency, models_iff]

theorem InternalSetZFProvable.to_zfi {p : V} (hp : InternalSetZFProvable p) :
    InternalSetZFIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFAxioms_subset_internalSetZFIAxioms

theorem InternalSetZFCProvable.to_zfci {p : V} (hp : InternalSetZFCProvable p) :
    InternalSetZFCIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFCAxioms_subset_internalSetZFCIAxioms

theorem InternalSetZFIProvable.to_zfci {p : V} (hp : InternalSetZFIProvable p) :
    InternalSetZFCIProvable p :=
  InternalSetTaitProvable.mono hp internalSetZFIAxioms_subset_internalSetZFCIAxioms

theorem models_setZFConsistency_of_models_setZFIConsistency
    (h : V↓[ℒₛₑₜ] ⊧ setZFIConsistency) : V↓[ℒₛₑₜ] ⊧ setZFConsistency :=
  models_setZFConsistency_iff.mpr
    ((models_setZFIConsistency_iff.mp h).anti internalSetZFAxioms_subset_internalSetZFIAxioms)

theorem models_setZFCConsistency_of_models_setZFCIConsistency
    (h : V↓[ℒₛₑₜ] ⊧ setZFCIConsistency) : V↓[ℒₛₑₜ] ⊧ setZFCConsistency :=
  models_setZFCConsistency_iff.mpr
    ((models_setZFCIConsistency_iff.mp h).anti internalSetZFCAxioms_subset_internalSetZFCIAxioms)

theorem models_setZFIConsistency_of_models_setZFCIConsistency
    (h : V↓[ℒₛₑₜ] ⊧ setZFCIConsistency) : V↓[ℒₛₑₜ] ⊧ setZFIConsistency :=
  models_setZFIConsistency_iff.mpr
    ((models_setZFCIConsistency_iff.mp h).anti internalSetZFIAxioms_subset_internalSetZFCIAxioms)
end
end FFL.FirstOrder.SetTheory

/-! ### SetZFProvabilityOperator -/

namespace FFL.FirstOrder.SetTheory
section
/-- D1 is proved explicitly: quotation of a supplied external proof works
in every model of ZF, so first-order completeness yields a ZF proof of
its concrete provability statement. No model-existence assumption is used. -/
theorem setZFProvability_D1 {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙 ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact models_zfProvability_of_provable (V := M) hσ

/-- The same weak base proves quotation of every supplied ZFC proof.
The native ZFC axiom set can be named and checked in ZF without assuming
that the ambient model satisfies its choice axiom. -/
theorem setZFCProvability_D1 {σ : Sentence ℒₛₑₜ} (hσ : 𝗭𝗙𝗖 ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFCProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact models_zfcProvability_of_provable (V := M) hσ

/-- A concrete native-code provability operator, with D1 supplied by the
theorem above. HBL2, HBL3 and a Gödel fixed point remain separate work. -/
def setZFProvabilityOperator : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 𝗭𝗙 :=
  setCodeProvabilityOperator InternalSetZFProvable.dfn setZFProvability_D1

def setZFCProvabilityOperator : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 𝗭𝗙𝗖 :=
  setCodeProvabilityOperator InternalSetZFCProvable.dfn setZFCProvability_D1

@[simp] theorem setZFProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFProvabilityOperator σ = applyToSetSentenceCode InternalSetZFProvable.dfn σ := rfl

@[simp] theorem setZFCProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFCProvabilityOperator σ = applyToSetSentenceCode InternalSetZFCProvable.dfn σ := rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem models_setZFProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFProvabilityOperator σ ↔
      InternalSetZFProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFProvabilityOperator]

@[simp] theorem models_setZFCProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFCProvabilityOperator σ ↔
      InternalSetZFCProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFCProvabilityOperator]

/-- Operator-consistency is literally nonprovability of the falsum
singleton. Its equivalence to the empty-sequent consistency sentences is
not inferred from the definitions and is not asserted here. -/
@[simp] theorem models_setZFProvabilityOperator_con :
    V↓[ℒₛₑₜ] ⊧ setZFProvabilityOperator.con ↔
      ¬ InternalSetZFProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

@[simp] theorem models_setZFCProvabilityOperator_con :
    V↓[ℒₛₑₜ] ⊧ setZFCProvabilityOperator.con ↔
      ¬ InternalSetZFCProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]
end
end FFL.FirstOrder.SetTheory

/-! ### SetInaccessibleProvabilityOperator -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A supplied external proof quotes into the actual native inaccessible
extension. The ambient model need only satisfy ZF: this is proof syntax,
not soundness of the inaccessible or choice axiom in that model. -/
theorem internalSetZFIProvable_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    InternalSetZFIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFIAxioms h) hσ

theorem internalSetZFCIProvable_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    InternalSetZFCIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) :=
  internalSetTaitProvable_quoteSentence_of_provable
    (fun _ h ↦ quoteSetSentence_mem_internalSetZFCIAxioms h) hσ

theorem models_zfiProvability_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    V↓[ℒₛₑₜ] ⊧ applyToSetSentenceCode InternalSetZFIProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFIProvable_of_provable (V := V) hσ

theorem models_zfciProvability_of_provable {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    V↓[ℒₛₑₜ] ⊧ applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := by
  rw [models_applyToSetSentenceCode]
  simpa using internalSetZFCIProvable_of_provable (V := V) hσ

theorem consistent_zfi_of_models_setZFIConsistency (h : V↓[ℒₛₑₜ] ⊧ setZFIConsistency) :
    Entailment.Consistent ZermeloFraenkelInaccessible :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFIAxioms hσ)
    (models_setZFIConsistency_iff.mp h)

theorem consistent_zfci_of_models_setZFCIConsistency (h : V↓[ℒₛₑₜ] ⊧ setZFCIConsistency) :
    Entailment.Consistent ZermeloFraenkelChoiceInaccessible :=
  consistent_of_internalSetTaitConsistent
    (fun _ hσ ↦ quoteSetSentence_mem_internalSetZFCIAxioms hσ)
    (models_setZFCIConsistency_iff.mp h)

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Completeness upgrades modelwise quotation to actual D1 over base ZF.
No existence or consistency of an inaccessible-extension model is assumed. -/
theorem setZFIProvability_D1 {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelInaccessible ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFIProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact models_zfiProvability_of_provable (V := M) hσ

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem setZFCIProvability_D1 {σ : Sentence ℒₛₑₜ}
    (hσ : ZermeloFraenkelChoiceInaccessible ⊢ σ) :
    𝗭𝗙 ⊢ applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact models_zfciProvability_of_provable (V := M) hσ

/-- These operators carry D1 only. HBL2, HBL3, fixed points and any
internal model-reflection theorem are separate obligations. -/
def setZFIProvabilityOperator :
    ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 ZermeloFraenkelInaccessible :=
  setCodeProvabilityOperator InternalSetZFIProvable.dfn setZFIProvability_D1

def setZFCIProvabilityOperator :
    ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 ZermeloFraenkelChoiceInaccessible :=
  setCodeProvabilityOperator InternalSetZFCIProvable.dfn setZFCIProvability_D1

@[simp] theorem setZFIProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFIProvabilityOperator σ = applyToSetSentenceCode InternalSetZFIProvable.dfn σ := rfl

@[simp] theorem setZFCIProvabilityOperator_apply (σ : Sentence ℒₛₑₜ) :
    setZFCIProvabilityOperator σ = applyToSetSentenceCode InternalSetZFCIProvable.dfn σ := rfl

@[simp] theorem models_setZFIProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFIProvabilityOperator σ ↔
      InternalSetZFIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFIProvabilityOperator]

@[simp] theorem models_setZFCIProvabilityOperator (σ : Sentence ℒₛₑₜ) :
    V↓[ℒₛₑₜ] ⊧ setZFCIProvabilityOperator σ ↔
      InternalSetZFCIProvable (SetSyntaxQuotation.quoteSetSentence (V := V) σ) := by
  simp [setZFCIProvabilityOperator]

@[simp] theorem models_setZFIProvabilityOperator_con :
    V↓[ℒₛₑₜ] ⊧ setZFIProvabilityOperator.con ↔
      ¬ InternalSetZFIProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]

@[simp] theorem models_setZFCIProvabilityOperator_con :
    V↓[ℒₛₑₜ] ⊧ setZFCIProvabilityOperator.con ↔
      ¬ InternalSetZFCIProvable
        (SetSyntaxQuotation.quoteSetSentence (V := V) (⊥ : Sentence ℒₛₑₜ)) := by
  simp [ProvabilityAbstraction.ProvabilityOperator.con]
end
end FFL.FirstOrder.SetTheory

/-! ### SetProvabilityHBL2 -/

namespace FFL.FirstOrder.SetTheory
section
/-- A semantic criterion for actual HBL2 over base ZF. Completeness is
applied only after implication elimination has been established for every
ambient ZF model; no existence or soundness of a target-theory model is
assumed. -/
theorem setProvabilityOperator_hbl2_of_models {T : Theory ℒₛₑₜ}
    (B : ProvabilityAbstraction.ProvabilityOperator 𝗭𝗙 T)
    (hMP : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
      (σ τ : Sentence ℒₛₑₜ),
      M↓[ℒₛₑₜ] ⊧ B (σ 🡒 τ) → M↓[ℒₛₑₜ] ⊧ B σ → M↓[ℒₛₑₜ] ⊧ B τ) : B.HBL2 := by
  refine ⟨?_⟩
  intro σ τ
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.Imp.models_imply] using hMP M σ τ

section Native
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem InternalSetZFProvable.modusPonens {p q : V}
    (hpq : InternalSetZFProvable (internalSetImp p q)) (hp : InternalSetZFProvable p) :
    InternalSetZFProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFCProvable.modusPonens {p q : V}
    (hpq : InternalSetZFCProvable (internalSetImp p q)) (hp : InternalSetZFCProvable p) :
    InternalSetZFCProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFIProvable.modusPonens {p q : V}
    (hpq : InternalSetZFIProvable (internalSetImp p q)) (hp : InternalSetZFIProvable p) :
    InternalSetZFIProvable q := InternalSetTaitProvable.modusPonens hpq hp

theorem InternalSetZFCIProvable.modusPonens {p q : V}
    (hpq : InternalSetZFCIProvable (internalSetImp p q)) (hp : InternalSetZFCIProvable p) :
    InternalSetZFCIProvable q := InternalSetTaitProvable.modusPonens hpq hp

end Native

/-- These are HBL2 instances, not HBL: positive introspection and a
Gödel fixed point have not been supplied. -/
instance setZFProvabilityOperator.hbl2 : setZFProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    rw [models_setZFProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFCProvabilityOperator.hbl2 : setZFCProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    rw [models_setZFCProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFIProvabilityOperator.hbl2 : setZFIProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    rw [models_setZFIProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)

instance setZFCIProvabilityOperator.hbl2 : setZFCIProvabilityOperator.HBL2 :=
  setProvabilityOperator_hbl2_of_models _ (by
    intro M _ _ _ σ τ hpq hp
    rw [models_setZFCIProvabilityOperator] at hpq hp ⊢
    rw [← internalSetImp_quoteSetSentence] at hpq
    exact hpq.modusPonens hp)
end
end FFL.FirstOrder.SetTheory

/-! ### SetTheoryDiagonal -/

namespace FFL.FirstOrder.SetTheory
section
open ProvabilityAbstraction

/-- Apply a unary predicate to the diagonal code computed from its input.
The two bound variables are passed to the fixed graph in output-first order. -/
def setDiagonalTemplate (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 1 :=
  f“x. ∃ y, !internalSetDiagonal.dfn y x ∧ !ψ y”

/-- The open template is named by its finite set expression, not by a
closed term or by the sentence-only code-name API. -/
def setDiagonalSentence (ψ : Semisentence ℒₛₑₜ 1) : Sentence ℒₛₑₜ :=
  (setFormulaCodeExpr (setDiagonalTemplate ψ)).applyTo (setDiagonalTemplate ψ)

section Models
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Only the one fixed external template is quoted here. No external
standardness of arbitrary native syntax or proof codes is assumed. -/
theorem models_setDiagonalSentence (ψ : Semisentence ℒₛₑₜ 1) :
    V↓[ℒₛₑₜ] ⊧ setDiagonalSentence ψ ↔
      V ⊧/![SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ)] ψ := by
  have hDiag : internalSetDiagonal
      (SetSyntaxQuotation.quoteSetSemisentence (V := V) (setDiagonalTemplate ψ)) =
      SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ) :=
    internalSetDiagonal_quoteFormula (setDiagonalTemplate ψ)
  calc
    V↓[ℒₛₑₜ] ⊧ setDiagonalSentence ψ ↔
        V ⊧/![SetSyntaxQuotation.quoteSetSemisentence (setDiagonalTemplate ψ)]
          (setDiagonalTemplate ψ) := by
      simp only [setDiagonalSentence, SetCodeExpr.models_applyTo, value_setFormulaCodeExpr]
    _ ↔ V ⊧/![internalSetDiagonal
        (SetSyntaxQuotation.quoteSetSemisentence (setDiagonalTemplate ψ))] ψ := by
      simp [setDiagonalTemplate]
    _ ↔ V ⊧/![SetSyntaxQuotation.quoteSetSentence (setDiagonalSentence ψ)] ψ := by
      rw [hDiag]

end Models

/-- The parameter-free diagonal lemma, proved in ZF by completeness from
the same fixed quotation identity in every ZF model. No model-existence
assumption and no Hilbert--Bernays--Loeb condition is required. -/
theorem setDiagonalSentence_spec (ψ : Semisentence ℒₛₑₜ 1) :
    𝗭𝗙 ⊢ setDiagonalSentence ψ 🡘 applyToSetSentenceCode ψ (setDiagonalSentence ψ) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.models_iff, models_applyToSetSentenceCode] using
    models_setDiagonalSentence (V := M) ψ

theorem exists_set_diagonal (ψ : Semisentence ℒₛₑₜ 1) :
    ∃ G : Sentence ℒₛₑₜ, 𝗭𝗙 ⊢ G 🡘 applyToSetSentenceCode ψ G :=
  ⟨setDiagonalSentence ψ, setDiagonalSentence_spec ψ⟩

/-- Any operator obtained from a fixed unary native-code predicate has
an actual Goedel fixed point. D1 is only needed to package the operator;
the diagonal construction itself does not use it, HBL2, or HBL3. -/
theorem setCodeProvabilityOperator_isGodelFixedPoint {T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → 𝗭𝗙 ⊢ applyToSetSentenceCode p σ) :
    (setCodeProvabilityOperator p hD1).IsGodelFixedPoint (setDiagonalSentence (∼p)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa [Semantics.models_iff] using models_setDiagonalSentence (V := M) (∼p)

theorem setCodeProvabilityOperator_hasGodelFixedPoint {T : Theory ℒₛₑₜ}
    (p : Semisentence ℒₛₑₜ 1)
    (hD1 : ∀ {σ : Sentence ℒₛₑₜ}, T ⊢ σ → 𝗭𝗙 ⊢ applyToSetSentenceCode p σ) :
    (setCodeProvabilityOperator p hD1).HasGodelFixedPoint :=
  ⟨setDiagonalSentence (∼p), setCodeProvabilityOperator_isGodelFixedPoint p hD1⟩

def setZFGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFProvable.dfn)
def setZFCGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFCProvable.dfn)
def setZFIGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFIProvable.dfn)
def setZFCIGodelSentence : Sentence ℒₛₑₜ := setDiagonalSentence (∼InternalSetZFCIProvable.dfn)

theorem setZFProvabilityOperator_isGodelFixedPoint :
    setZFProvabilityOperator.IsGodelFixedPoint setZFGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFProvable.dfn setZFProvability_D1

theorem setZFCProvabilityOperator_isGodelFixedPoint :
    setZFCProvabilityOperator.IsGodelFixedPoint setZFCGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFCProvable.dfn setZFCProvability_D1

theorem setZFIProvabilityOperator_isGodelFixedPoint :
    setZFIProvabilityOperator.IsGodelFixedPoint setZFIGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFIProvable.dfn setZFIProvability_D1

theorem setZFCIProvabilityOperator_isGodelFixedPoint :
    setZFCIProvabilityOperator.IsGodelFixedPoint setZFCIGodelSentence :=
  setCodeProvabilityOperator_isGodelFixedPoint InternalSetZFCIProvable.dfn setZFCIProvability_D1

theorem setZFProvabilityOperator_hasGodelFixedPoint : setZFProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFGodelSentence, setZFProvabilityOperator_isGodelFixedPoint⟩

theorem setZFCProvabilityOperator_hasGodelFixedPoint :
    setZFCProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFCGodelSentence, setZFCProvabilityOperator_isGodelFixedPoint⟩

theorem setZFIProvabilityOperator_hasGodelFixedPoint :
    setZFIProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFIGodelSentence, setZFIProvabilityOperator_isGodelFixedPoint⟩

theorem setZFCIProvabilityOperator_hasGodelFixedPoint :
    setZFCIProvabilityOperator.HasGodelFixedPoint :=
  ⟨setZFCIGodelSentence, setZFCIProvabilityOperator_isGodelFixedPoint⟩
end
end FFL.FirstOrder.SetTheory

/-! ### SetProvabilityConsistency -/

namespace FFL.FirstOrder.SetTheory
section
section Models
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The two consistency conventions agree by the native cut/weakening
theorem, not by identifying their differently represented sequents. -/
theorem models_setZFConsistency_iff_operator_con :
    V↓[ℒₛₑₜ] ⊧ setZFConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFProvabilityOperator.con := by
  rw [models_setZFConsistency_iff, models_setZFProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFCConsistency_iff_operator_con :
    V↓[ℒₛₑₜ] ⊧ setZFCConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFCProvabilityOperator.con := by
  rw [models_setZFCConsistency_iff, models_setZFCProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFCAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFCAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFIConsistency_iff_operator_con :
    V↓[ℒₛₑₜ] ⊧ setZFIConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFIProvabilityOperator.con := by
  rw [models_setZFIConsistency_iff, models_setZFIProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFIAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFIAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

theorem models_setZFCIConsistency_iff_operator_con :
    V↓[ℒₛₑₜ] ⊧ setZFCIConsistency ↔ V↓[ℒₛₑₜ] ⊧ setZFCIProvabilityOperator.con := by
  rw [models_setZFCIConsistency_iff, models_setZFCIProvabilityOperator_con]
  change InternalSetTaitConsistent (internalSetZFCIAxioms : V) ↔
    ¬ InternalSetTaitProvable (internalSetZFCIAxioms : V) ({internalSetFalsum} : V)
  exact internalSetTaitConsistent_iff_not_provable_falsum

end Models

/-- Actual ZF proofs of the consistency identifications needed for the
abstract second-incompleteness obstruction. These equivalences do not
establish HBL3, a fixed point, or inaccessible-model reflection. -/
theorem setZFConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFConsistency 🡘 setZFProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.models_iff] using models_setZFConsistency_iff_operator_con (V := M)

theorem setZFCConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFCConsistency 🡘 setZFCProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.models_iff] using models_setZFCConsistency_iff_operator_con (V := M)

theorem setZFIConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFIConsistency 🡘 setZFIProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.models_iff] using models_setZFIConsistency_iff_operator_con (V := M)

theorem setZFCIConsistency_iff_operator_con :
    𝗭𝗙 ⊢ setZFCIConsistency 🡘 setZFCIProvabilityOperator.con := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa only [Semantics.models_iff] using models_setZFCIConsistency_iff_operator_con (V := M)
end
end FFL.FirstOrder.SetTheory
