module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.NativeReflection
public import Foundation.FirstOrder.SetTheory.Constructible.Relativization
public import Foundation.FirstOrder.SetTheory.Constructible.SchematicReplay
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms

/-!
# Rank-Tagged Partial Truth and Marker Iteration in L

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructiblePartialTruthOperator -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def closedAtomicTruthFormula : Semisentence ℒₛₑₜ 4 :=
  “v r t u. ∃ e, !isEmpty e ∧ !InternalSetAtomicTruth.dfn e v r t u”

/-- One truth step over L for a candidate with arguments (assignment,
formula code). This is an expanded-language formula, not a satisfaction
predicate for an unbounded class. -/
def constructibleTruthStepFormula (φ : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let ι := Language.toSetWithRelations E
  let R := internalSetRel.dfn.lMap ι
  let N := internalSetNRel.dfn.lMap ι
  let T := internalSetVerum.dfn.lMap ι
  let A := internalSetAnd.dfn.lMap ι
  let O := internalSetOr.dfn.lMap ι
  let U := internalSetAll.dfn.lMap ι
  let S := internalSetExs.dfn.lMap ι
  let AT := closedAtomicTruthFormula.lMap ι
  let C := isConstructibleFormula.lMap ι
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “v p.
    (∃ r t u, !R p r t u ∧ !AT v r t u) ∨
    (∃ r t u, !N p r t u ∧ ¬ !AT v r t u) ∨
    !T p ∨
    (∃ a b, !A p a b ∧ !φ v a ∧ !φ v b) ∨
    (∃ a b, !O p a b ∧ (!φ v a ∨ !φ v b)) ∨
    (∃ a, !U p a ∧ ∀ w, !C w → ∃ q, !P q w v ∧ !φ q a) ∨
    (∃ a, !S p a ∧ ∃ w, !C w ∧ ∃ q, !P q w v ∧ !φ q a)”

/-- Rank coherence, as a formula in just the rank bound. -/
def constructibleTruthCoherentFormula (φ : Semisentence L[E] 2) : Semisentence L[E] 1 :=
  let rk := rank.dfn.lMap (Language.toSetWithRelations E)
  “α. ∀ v p r, !rk r p → r ∈ α → (!φ v p ↔ !(constructibleTruthStepFormula φ) v p)”

def constructibleTruthCoherentSuccSentence (φ : Semisentence L[E] 2) : Sentence L[E] :=
  let O := IsOrdinal.dfn.lMap (Language.toSetWithRelations E)
  let S := succ.dfn.lMap (Language.toSetWithRelations E)
  “∀ α β, !O α → !S β α → !(constructibleTruthCoherentFormula φ) α →
    !(constructibleTruthCoherentFormula (constructibleTruthStepFormula φ)) β”

variable {V : Type*} [s : Tarski.Structure L[E] V]

private def binaryValue (φ : Semisentence L[E] 2) (v p : V) : Prop :=
  Semiformula.Evalb (M := V) ![v, p] φ

private theorem binaryValue_defined (φ : Semisentence L[E] 2) :
    L[E]-relation[V] (binaryValue φ) via φ :=
  ⟨fun e ↦ (congrArg (fun u ↦ Semiformula.Evalb (M := V) u φ)
    (show e = ![e 0, e 1] from Matrix.fun_eq_vec_two e)).to_iff⟩

variable [Nonempty V] [SetStructure V] [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_lMap_eq_standard {E : ℕ → Type} {V : Type*} [SetStructure V]
    {s : Tarski.Structure (Language.setWithRelations E) V}
    (h : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (s := s) e ε (φ.lMap (Language.toSetWithRelations E)) ↔
      Semiformula.Eval (s := standardStructure V) e ε φ := by
  rw [Semiformula.eval_lMap, h]

omit s [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V] in
private theorem closedAtomicTruth_eval (e : Fin 4 → V) :
    Semiformula.Evalb (M := V) e closedAtomicTruthFormula ↔
      InternalSetAtomicTruth (∅ : V) (e 0) (e 1) (e 2) (e 3) := by
  simp [closedAtomicTruthFormula, isEmpty_iff_eq_empty]

theorem eval_constructibleTruthStepFormula (φ : Semisentence L[E] 2) (e : Fin 2 → V) :
    Semiformula.Evalb (M := V) e (constructibleTruthStepFormula φ) ↔
      nativePartialTruthStep IsConstructible (∅ : V)
        (fun v p ↦ Semiformula.Evalb (M := V) ![v, p] φ) (e 0) (e 1) := by
  have hred := expandedSetZF_reduct_standard (E := E) (M := V)
  let := binaryValue_defined (V := V) φ
  simp [constructibleTruthStepFormula, nativePartialTruthStep, Semiformula.eval_substs,
    eval_lMap_eq_standard hred, closedAtomicTruth_eval, eval_isConstructibleFormula]

theorem eval_constructibleTruthCoherentFormula (φ : Semisentence L[E] 2) (e : Fin 1 → V) :
    Semiformula.Evalb (M := V) e (constructibleTruthCoherentFormula φ) ↔
      NativePartialTruthCoherent IsConstructible (∅ : V)
        (fun v p ↦ Semiformula.Evalb (M := V) ![v, p] φ) (e 0) := by
  have hred := expandedSetZF_reduct_standard (E := E) (M := V)
  let := binaryValue_defined (V := V) φ
  simp [constructibleTruthCoherentFormula, NativePartialTruthCoherent,
    Semiformula.eval_substs, eval_lMap_eq_standard hred, eval_constructibleTruthStepFormula]

/-- A single derivation works with every binary predicate supplied as a
symbol, without a soundness or a well-formedness assumption on its extension. -/
theorem expandedZF_proves_constructibleTruthCoherentSucc (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ constructibleTruthCoherentSuccSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  suffices ∀ α : M, IsOrdinal α →
      NativePartialTruthCoherent IsConstructible (∅ : M)
        (fun v p ↦ Semiformula.Evalb (M := M) ![v, p] φ) α →
      NativePartialTruthCoherent IsConstructible (∅ : M)
        (fun v p ↦ Semiformula.Evalb (M := M) ![v, p] (constructibleTruthStepFormula φ))
        (succ α) by
    simpa [models_iff, constructibleTruthCoherentSuccSentence, Semiformula.eval_substs,
      eval_lMap_eq_standard hred, eval_constructibleTruthCoherentFormula] using this
  intro α hα h
  have he : (fun v p ↦ Semiformula.Evalb (M := M) ![v, p] (constructibleTruthStepFormula φ)) =
      nativePartialTruthStep IsConstructible (∅ : M)
        (fun v p ↦ Semiformula.Evalb (M := M) ![v, p] φ) :=
    funext₂ fun v p ↦ propext (eval_constructibleTruthStepFormula φ ![v, p])
  rw [he]
  exact h.succ hα

/-- The generator accepts a native predicate matrix, not just the code of
some externally fixed formula. -/
theorem nativeZFProvable_constructibleTruthCoherentSucc {M : Type*} [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {p : M} (hp : IsInternalSetFormula (∅ : M) (2 : M) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (constructibleTruthCoherentSuccSentence schematicWitnessRelation : Proposition _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleTruthCoherentSucc _)

/-- ZF proves the uniform proof generator with the code of the candidate
bound by an object-language quantifier. -/
theorem zf_proves_schematicConstructibleTruthCoherentSucc :
    𝗭𝗙 ⊢ schematicZFReplaySentence (constructibleTruthCoherentSuccSentence
      schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleTruthCoherentSucc _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedTruth -/

namespace FFL.FirstOrder.SetTheory
section

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- The argument convention is tag, free assignment, bound assignment, code;
the rank tag instead reads its last two arguments as the same ordinal. -/
def rankTaggedHole : Semisentence S₄ 4 := .rel (Language.singleSetRelationSymbol 4) ![#0, #1, #2,
  #3]

def rankTaggedTruth : Semisentence S₄ 3 :=
  let Z := isEmpty.lMap ι
  “ε v p. ∃ z, !Z z ∧ !rankTaggedHole z ε v p”

def rankTaggedRank : Semisentence S₄ 2 :=
  let O := (SetCodeExpr.nat 1).name.lMap ι
  “ε a. ∃ o, !O o ∧ !rankTaggedHole o ε a a”

/-- The free assignment ε is preserved even when a constructible
quantifier witness is prepended to the bound assignment. -/
def rankTaggedTruthStep : Semisentence S₄ 3 :=
  let R := internalSetRel.dfn.lMap ι
  let N := internalSetNRel.dfn.lMap ι
  let T := internalSetVerum.dfn.lMap ι
  let A := internalSetAnd.dfn.lMap ι
  let O := internalSetOr.dfn.lMap ι
  let U := internalSetAll.dfn.lMap ι
  let S := internalSetExs.dfn.lMap ι
  let AT := InternalSetAtomicTruth.dfn.lMap ι
  let C := isConstructibleFormula.lMap ι
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “ε v p.
    (∃ r t u, !R p r t u ∧ !AT ε v r t u) ∨
    (∃ r t u, !N p r t u ∧ ¬ !AT ε v r t u) ∨
    !T p ∨
    (∃ a b, !A p a b ∧ !rankTaggedTruth ε v a ∧ !rankTaggedTruth ε v b) ∨
    (∃ a b, !O p a b ∧ (!rankTaggedTruth ε v a ∨ !rankTaggedTruth ε v b)) ∨
    (∃ a, !U p a ∧ ∀ w, !C w → ∃ q, !P q w v ∧ !rankTaggedTruth ε q a) ∨
    (∃ a, !S p a ∧ ∃ w, !C w ∧ ∃ q, !P q w v ∧ !rankTaggedTruth ε q a)”

def constructibleRankTaggedStep : Semisentence S₄ 4 :=
  let Z := isEmpty.lMap ι
  let O := (SetCodeExpr.nat 1).name.lMap ι
  let S := succ.dfn.lMap ι
  “t ε v p. (!Z t ∧ !rankTaggedTruthStep ε v p) ∨ (!O t ∧ ∃ a, !rankTaggedRank ε a ∧ !S v a)”

def constructibleRankTaggedSeedPure : Semisentence ℒₛₑₜ 4 :=
  “t ε v p. !((SetCodeExpr.nat 1).name) t ∧ !isEmpty v”

def constructibleRankTaggedSeed : Semisentence S₄ 4 :=
  constructibleRankTaggedSeedPure.lMap ι

def rankTaggedBelow : Semisentence ℒₛₑₜ 2 := f“p a. !rank.dfn p ∈ a”

def constructibleRankTaggedGood : Sentence S₄ :=
  let O := IsOrdinal.dfn.lMap ι
  let Eq := (“x y. x = y” : Semisentence ℒₛₑₜ 2).lMap ι
  let B := rankTaggedBelow.lMap ι
  “∀ ε, (∃ a, !rankTaggedRank ε a ∧ ∀ b, !rankTaggedRank ε b → !Eq b a) ∧
    ∀ a, !rankTaggedRank ε a → !O a ∧
      ∀ v p, !B p a → (!rankTaggedTruth ε v p ↔ !rankTaggedTruthStep ε v p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The assertion tracked by the rank-tagged program. The rank does not
depend on the bound assignment or on the formula being tested. -/
def NativeRankTaggedGood (P : (Fin 4 → V) → Prop) : Prop :=
  ∀ ε : V, (∃! a : V, P ![1, ε, a, a]) ∧ ∀ a : V, P ![1, ε, a, a] →
    IsOrdinal a ∧ NativePartialTruthCoherent IsConstructible ε (fun v p ↦ P ![0, ε, v, p]) a

def nativeRankTaggedStep (P : (Fin 4 → V) → Prop) (e : Fin 4 → V) : Prop :=
  (e 0 = 0 ∧ nativePartialTruthStep IsConstructible (e 1) (fun v p ↦ P ![0, e 1, v,
    p]) (e 2) (e 3)) ∨
    (e 0 = 1 ∧ ∃ a : V, P ![1, e 1, a, a] ∧ e 2 = succ a)

@[simp] theorem nativeRankTaggedStep_truth (P : (Fin 4 → V) → Prop) (ε v p : V) :
    nativeRankTaggedStep P ![0, ε, v, p] ↔
      nativePartialTruthStep IsConstructible ε (fun w q ↦ P ![0, ε, w, q]) v p := by
  simp [nativeRankTaggedStep]

@[simp] theorem nativeRankTaggedStep_rank (P : (Fin 4 → V) → Prop) (ε v p : V) :
    nativeRankTaggedStep P ![1, ε, v, p] ↔ ∃ a : V, P ![1, ε, a, a] ∧ v = succ a := by
  simp [nativeRankTaggedStep]

theorem NativeRankTaggedGood.step {P : (Fin 4 → V) → Prop} (h : NativeRankTaggedGood P) :
    NativeRankTaggedGood (nativeRankTaggedStep P) := by
  intro ε
  obtain ⟨⟨a, ha, hu⟩, hgood⟩ := h ε
  obtain ⟨ho, hcoh⟩ := hgood a ha
  refine ⟨⟨succ a, (nativeRankTaggedStep_rank ..).mpr ⟨a, ha, rfl⟩, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨c, hc, rfl⟩ := (nativeRankTaggedStep_rank ..).mp hb
    rw [hu _ hc]
  · rintro b hb
    obtain ⟨c, hc, rfl⟩ := (nativeRankTaggedStep_rank ..).mp hb
    rw [hu _ hc]
    have hrs : (fun v p : V ↦ nativeRankTaggedStep P ![0, ε, v, p]) =
        nativePartialTruthStep IsConstructible ε (fun w q ↦ P ![0, ε, w, q]) :=
      funext₂ fun v p ↦ propext (nativeRankTaggedStep_truth P ε v p)
    rw [hrs]
    let := ho
    exact ⟨IsOrdinal.succ, hcoh.succ ho⟩

theorem nativeRankTaggedGood_seed :
    NativeRankTaggedGood (fun e : Fin 4 → V ↦ e 0 = 1 ∧ e 2 = 0) := by
  intro ε
  refine ⟨⟨0, ⟨rfl, rfl⟩, fun x hx ↦ hx.2⟩, ?_⟩
  rintro a ⟨_, rfl⟩
  exact ⟨IsOrdinal.zero, fun _ _ h ↦ (not_mem_empty h).elim⟩

section Eval
variable (s : Tarski.Structure S₄ V)
local notation "P" => s.rel (Language.singleSetRelationSymbol 4)

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem rankTaggedHole_defined :
    @Defined S₄ V s 4 (fun e ↦ P ![e 0, e 1, e 2, e 3]) rankTaggedHole := by
  refine ⟨fun e ↦ ?_⟩
  change s.rel _ _ ↔ _
  apply Eq.to_iff
  apply congrArg (s.rel (Language.singleSetRelationSymbol 4))
  exact Matrix.fun_eq_vec_four _

variable (hr : s.lMap ι = standardStructure V)
include hr

theorem rankTaggedTruth_defined :
    @Defined S₄ V s 3 (fun e ↦ P ![0, e 0, e 1, e 2]) rankTaggedTruth := by
  let := s
  let := rankTaggedHole_defined s
  exact ⟨fun e ↦ by simp [rankTaggedTruth, eval_lMap_eq_standard hr, isEmpty_iff_eq_empty,
    zero_def]⟩

theorem rankTaggedRank_defined :
    @Defined S₄ V s 2 (fun e ↦ P ![1, e 0, e 1, e 1]) rankTaggedRank := by
  let := s
  let := rankTaggedHole_defined s
  exact ⟨fun e ↦ by simp [rankTaggedRank, eval_lMap_eq_standard hr]⟩

private theorem rankTaggedTruthStep_defined :
    @Defined S₄ V s 3 (fun e ↦ nativePartialTruthStep IsConstructible (e 0)
      (fun v p ↦ P ![0, e 0, v, p]) (e 1) (e 2)) rankTaggedTruthStep := by
  let := s
  let := rankTaggedTruth_defined s hr
  exact ⟨fun e ↦ by simp [rankTaggedTruthStep, nativePartialTruthStep, Semiformula.eval_substs,
    eval_lMap_eq_standard hr, eval_isConstructibleFormula]⟩

theorem eval_constructibleRankTaggedStep (e : Fin 4 → V) :
    Semiformula.Eval (s := s) e Empty.elim constructibleRankTaggedStep ↔
      nativeRankTaggedStep P e := by
  let := s
  let := rankTaggedTruthStep_defined s hr
  let := rankTaggedRank_defined s hr
  simp [constructibleRankTaggedStep, nativeRankTaggedStep, eval_lMap_eq_standard hr,
    isEmpty_iff_eq_empty, zero_def]

theorem eval_constructibleRankTaggedSeed (e : Fin 4 → V) :
    Semiformula.Eval (s := s) e Empty.elim constructibleRankTaggedSeed ↔ e 0 = 1 ∧ e 2 = 0 := by
  rw [constructibleRankTaggedSeed, Semiformula.eval_lMap, hr]
  simp [constructibleRankTaggedSeedPure, isEmpty_iff_eq_empty, zero_def]

theorem eval_constructibleRankTaggedGood :
    Semiformula.Eval (s := s) ![] Empty.elim constructibleRankTaggedGood ↔
      NativeRankTaggedGood P := by
  let := s
  let := rankTaggedTruth_defined s hr
  let := rankTaggedTruthStep_defined s hr
  let := rankTaggedRank_defined s hr
  have hBelow (e : Fin 2 → V) :
      Semiformula.Evalb (M := V) e rankTaggedBelow ↔ rank (e 0) ∈ e 1 := by
    simp [rankTaggedBelow]
  simp [constructibleRankTaggedGood, NativeRankTaggedGood, NativePartialTruthCoherent, ExistsUnique,
    eval_lMap_eq_standard hr, hBelow]

end Eval

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleTarskiFragmentClauses -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- Put a pure set formula into the expanded language without changing
its interpretation in an expansion of the specified membership structure. -/
def expandedPureSetFormula (E : ℕ → Type) {n : ℕ} (p : Semisentence ℒₛₑₜ n) : Semisentence L[E] n :=
  p.lMap (Language.toSetWithRelations E)

instance expandedPureSetFormula.defined {M : Type*} [Nonempty M] [SetStructure M] [s :
  Tarski.Structure L[E] M]
    [hr : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M)] {n : ℕ}
    {p : Semisentence ℒₛₑₜ n} {P : (Fin n → M) → Prop} [Defined P p] :
    Defined P (expandedPureSetFormula E p) :=
  ⟨fun e ↦ Semiformula.eval_lMap.trans (by rw [hr.out]; exact Defined.eval_iff (M := M) (φ := p) e)⟩

def nativeBinaryRelationTagFormula : Semisentence ℒₛₑₜ 1 :=
  f“r. r ∈ !((SetCodeExpr.nat 2).name)”

instance nativeBinaryRelationTagFormula.defined {M : Type*} [SetStructure M] [Nonempty M]
  [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    ℒₛₑₜ-predicate[M] (fun r ↦ r ∈ (2 : M)) via nativeBinaryRelationTagFormula :=
  ⟨fun e ↦ by simp [nativeBinaryRelationTagFormula]⟩

/-- The compositional laws of a candidate on D. The two quantified clauses
range over all of L, including witnesses outside the comparing set. -/
def expandedNativeFragmentClauses (R : Semisentence L[E] 2) : Semisentence L[E] 5 :=
  let tag := expandedPureSetFormula E nativeBinaryRelationTagFormula
  let term := expandedPureSetFormula E IsInternalSetTerm.dfn
  let form := expandedPureSetFormula E IsInternalSetFormula.dfn
  let rel := expandedPureSetFormula E internalSetRel.dfn
  let nrel := expandedPureSetFormula E internalSetNRel.dfn
  let atom := expandedPureSetFormula E InternalSetAtomicTruth.dfn
  let top := expandedPureSetFormula E internalSetVerum.dfn
  let bot := expandedPureSetFormula E internalSetFalsum.dfn
  let conj := expandedPureSetFormula E internalSetAnd.dfn
  let disj := expandedPureSetFormula E internalSetOr.dfn
  let all := expandedPureSetFormula E internalSetAll.dfn
  let exs := expandedPureSetFormula E internalSetExs.dfn
  let suc := expandedPureSetFormula E succ.dfn
  let pre := expandedPureSetFormula E internalSetIntrinsicPrepend.dfn
  let C := expandedPureSetFormula E isConstructibleFormula
  “D X e n v.
    (∀ r, !tag r → ∀ t u, !term X n t → !term X n u → ∀ a, !rel a r t u → a ∈ D →
      (!R v a ↔ !atom e v r t u)) ∧
    (∀ r, !tag r → ∀ t u, !term X n t → !term X n u → ∀ a, !nrel a r t u → a ∈ D →
      (!R v a ↔ ¬ !atom e v r t u)) ∧
    (∀ a, !top a → a ∈ D → !R v a) ∧ (∀ a, !bot a → a ∈ D → ¬ !R v a) ∧
    (∀ p q, !form X n p → !form X n q → ∀ a, !conj a p q → a ∈ D → (!R v a ↔ !R v p ∧ !R v q)) ∧
    (∀ p q, !form X n p → !form X n q → ∀ a, !disj a p q → a ∈ D → (!R v a ↔ !R v p ∨ !R v q)) ∧
    (∀ p k, !suc k n → !form X k p → ∀ a, !all a p → a ∈ D →
      (!R v a ↔ ∀ w z, !C w → !pre z w v → !R z p)) ∧
    (∀ p k, !suc k n → !form X k p → ∀ a, !exs a p → a ∈ D →
      (!R v a ↔ ∃ w z, !C w ∧ !pre z w v ∧ !R z p))”

theorem defined_expandedNativeFragmentClauses {M : Type*} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ]
  ⊧* 𝗭𝗙]
    [s : Tarski.Structure L[E] M] [Tarski.Structure.Eq L[E] M] [Tarski.Structure.Mem L[E] M]
    (hr : s.lMap (Language.toSetWithRelations E) = standardStructure M)
    (φ : Semisentence L[E] 2) (R : M → M → Prop) [L[E]-relation[M] R via φ] :
    Defined (fun e : Fin 5 → M ↦
      NativeFragmentClausesAt IsConstructible R (e 0) (e 1) (e 2) (e 3) (e 4))
      (expandedNativeFragmentClauses φ) := by
  let : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hr⟩
  let : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  refine ⟨fun e ↦ ?_⟩
  have hEval : Semiformula.Eval (s := s) e Empty.elim (expandedNativeFragmentClauses φ) ↔
      (∀ r ∈ (2 : M), ∀ t u : M, IsInternalSetTerm (e 1) (e 3) t → IsInternalSetTerm (e 1) (e 3) u →
        internalSetRel r t u ∈ e 0 →
        (R (e 4) (internalSetRel r t u) ↔ InternalSetAtomicTruth (e 2) (e 4) r t u)) ∧
      (∀ r ∈ (2 : M), ∀ t u : M, IsInternalSetTerm (e 1) (e 3) t → IsInternalSetTerm (e 1) (e 3) u →
        internalSetNRel r t u ∈ e 0 →
        (R (e 4) (internalSetNRel r t u) ↔ ¬InternalSetAtomicTruth (e 2) (e 4) r t u)) ∧
      (internalSetVerum ∈ e 0 → R (e 4) internalSetVerum) ∧
      (internalSetFalsum ∈ e 0 → ¬R (e 4) internalSetFalsum) ∧
      (∀ p q : M, IsInternalSetFormula (e 1) (e 3) p → IsInternalSetFormula (e 1) (e 3) q →
        internalSetAnd p q ∈ e 0 → (R (e 4) (internalSetAnd p q) ↔ R (e 4) p ∧ R (e 4) q)) ∧
      (∀ p q : M, IsInternalSetFormula (e 1) (e 3) p → IsInternalSetFormula (e 1) (e 3) q →
        internalSetOr p q ∈ e 0 → (R (e 4) (internalSetOr p q) ↔ R (e 4) p ∨ R (e 4) q)) ∧
      (∀ p : M, IsInternalSetFormula (e 1) (succ (e 3)) p → internalSetAll p ∈ e 0 →
        (R (e 4) (internalSetAll p) ↔
          ∀ w : M, IsConstructible w → R (internalSetIntrinsicPrepend w (e 4)) p)) ∧
      (∀ p : M, IsInternalSetFormula (e 1) (succ (e 3)) p → internalSetExs p ∈ e 0 →
        (R (e 4) (internalSetExs p) ↔
          ∃ w : M, IsConstructible w ∧ R (internalSetIntrinsicPrepend w (e 4)) p)) := by
    simp [expandedNativeFragmentClauses]
  rw [hEval]
  constructor
  · rintro ⟨hr', hn, ht, hf, ha, ho, hA, hE⟩
    exact ⟨hr', hn, ht, hf, ha, ho, hA, hE⟩
  · intro h
    exact ⟨h.rel, h.nrel, h.verum, h.falsum, h.conj, h.disj, h.all, h.exs⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleTarskiFragmentComparison -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L[" E "]" => Language.setWithRelations E
variable [s : Tarski.Structure L[E] V] [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V]
    [V↓[L[E]] ⊧* (expandedSetZFAxioms E).toTheory] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The same limit stage handles all formula codes in the transitive set D
and all internal finite assignments. It suffices for the supplied truth
candidate to satisfy its clauses on that fragment, for tuples of the stage.
No truth predicate on the entire constructible universe is postulated. -/
theorem expandedSetZF_constructible_fragment_comparison
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    (X ε : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ((∀ n v, IsInternalAssignment (constructibleHierarchy δ) n v →
        NativeFragmentClausesAt IsConstructible R D X ε n v) →
       ∀ n p v, p ∈ D → IsInternalSetFormula X n p →
         IsInternalAssignment (constructibleHierarchy δ) n v →
        (R v p ↔ InternalSetEval (constructibleHierarchy δ) X ε v p)) := by
  let := hR
  let : L[E]-function₁[V] kpair.π₁ := definable_in_setExpansion hred (by infer_instance)
  let : L[E]-function₁[V] kpair.π₂ := definable_in_setExpansion hred (by infer_instance)
  let : L[E]-function₂[V] internalSetIntrinsicPrepend :=
    definable_in_setExpansion hred internalSetIntrinsicPrepend.definable
  let W (i v w : V) := kpair.π₁ i = (0 : V) ↔ R (internalSetIntrinsicPrepend w v) (kpair.π₂ i)
  have hW : L[E]-relation₃[V] W := by unfold W; zdef
  obtain ⟨δ, hδ, hβδ, hFind⟩ :=
    expandedSetZF_constructible_family_witness_closure hred W hW ((2 : V) ×ˢ D) hβ
  let A := constructibleHierarchy δ
  obtain ⟨T, hT⟩ := expandedSetZF_separation_definable hred (internalFiniteAssignments A ×ˢ D)
    (fun z ↦ R (kpair.π₁ z) (kpair.π₂ z)) (by zdef)
  have ht (p : V) (hp : p ∈ D) (n v : V) (hv : IsInternalAssignment A n v) :
      ⟨v, p⟩ₖ ∈ T ↔ R v p := by
    rw [hT]
    simp only [kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, hp,
      hv.mem_internalFiniteAssignments, and_self, true_and]
  refine ⟨δ, hδ, hβδ, fun hLaw n p v hDp hp hv ↦ ?_⟩
  apply nativeFragment_agrees_of_witness_closure hD IsConstructible R
    (fun w hw ↦ isConstructible_of_mem_constructibleHierarchy hδ.1 hw) ht hLaw _ hp hDp hv
  intro q hq m u hu
  have tag (j : V) (hj : j ∈ (2 : V)) :=
    hFind ⟨j, q⟩ₖ (kpair_mem_iff.mpr ⟨hj, hq⟩) m u hu
  constructor
  · simpa only [W, kpair.π₁_kpair, kpair.π₂_kpair, iff_self, true_iff] using tag 0 (by simp)
  · simpa only [W, kpair.π₁_kpair, kpair.π₂_kpair, one_ne_zero, false_iff] using tag 1 (by simp)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedProofs -/

namespace FFL.FirstOrder.SetTheory
section

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

theorem eval_replaceRankTaggedGood {M : Type*} [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (s : Tarski.Structure S₄ M) (hr : s.lMap ι = standardStructure M)
    (body : Semisentence S₄ 4) :
    Semiformula.Eval (s := s) ![] Empty.elim
        (replaceFreshRelation body constructibleRankTaggedGood) ↔
      NativeRankTaggedGood (fun e ↦ Semiformula.Eval (s := s) e Empty.elim body) := by
  rw [eval_replaceFreshRelation]
  exact eval_constructibleRankTaggedGood _ ((freshRelationStructure_reduct s _).trans hr)

/-- Both sides use exactly the same GOOD template. On the right its
fresh symbol has been capture-avoidantly replaced by the step template. -/
theorem expandedZF_proves_constructibleRankTaggedAdvance :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood 🡒 replaceFreshRelation constructibleRankTaggedStep
        constructibleRankTaggedGood := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simp only [Semantics.Imp.models_imply, models_iff,
    eval_constructibleRankTaggedGood s hr, eval_replaceRankTaggedGood s hr]
  rw [show (fun e ↦ Semiformula.Eval (s := s) e Empty.elim constructibleRankTaggedStep) =
    nativeRankTaggedStep (s.rel (Language.singleSetRelationSymbol 4)) from
    funext fun e ↦ propext (eval_constructibleRankTaggedStep s hr e)]
  exact NativeRankTaggedGood.step

/-- No assumption on the interpretation of the additional symbol is
needed to start the program; its seed is pure. -/
theorem expandedZF_proves_constructibleRankTaggedBase :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      replaceFreshRelation constructibleRankTaggedSeed constructibleRankTaggedGood := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  rw [models_iff, eval_replaceRankTaggedGood s hr]
  rw [show (fun e ↦ Semiformula.Eval (s := s) e Empty.elim constructibleRankTaggedSeed) =
    (fun e : Fin 4 → M ↦ e 0 = 1 ∧ e 2 = 0) from
    funext fun e ↦ propext (eval_constructibleRankTaggedSeed s hr e)]
  exact nativeRankTaggedGood_seed

/-- Read the rank slot after *literal* template substitution, at arbitrary
arguments of the enclosing rule. -/
theorem rankTaggedRank_replace_defined {M : Type*} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (s : Tarski.Structure S₄ M) (hr : s.lMap ι = standardStructure M) (body : Semisentence S₄ 4) :
    @Defined S₄ M s 2 (fun e ↦ Semiformula.Eval (s := s) ![1, e 0, e 1, e 1] Empty.elim body)
      (replaceFreshRelation body rankTaggedRank) := by
  refine ⟨fun e ↦ ?_⟩
  rw [eval_replaceFreshRelation]
  exact (rankTaggedRank_defined _ ((freshRelationStructure_reduct s _).trans hr)).iff e

def constructibleRankTaggedMarkerBase : Sentence S₄ :=
  let Z := isEmpty.lMap ι
  “∀ ε a, !(replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank) ε a ↔ !Z a”

def constructibleRankTaggedMarkerAdvance : Sentence S₄ :=
  let S := succ.dfn.lMap ι
  “∀ ε b, !(replaceFreshRelation constructibleRankTaggedStep rankTaggedRank) ε b ↔
    ∃ a, !rankTaggedRank ε a ∧ !S b a”

/-- The seed marker is precisely zero, not merely some ordinal. -/
theorem expandedZF_proves_constructibleRankTaggedMarkerBase :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedMarkerBase := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedRank_replace_defined s hr constructibleRankTaggedSeed
  simp [constructibleRankTaggedMarkerBase, models_iff, eval_lMap_eq_standard hr,
    eval_constructibleRankTaggedSeed s hr, isEmpty_iff_eq_empty, zero_def]

/-- The new marker is precisely the successor of a previous marker.
No assumption of uniqueness or coherence is needed for this code law. -/
theorem expandedZF_proves_constructibleRankTaggedMarkerAdvance :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedMarkerAdvance := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedRank_defined s hr
  let := rankTaggedRank_replace_defined s hr constructibleRankTaggedStep
  simp [constructibleRankTaggedMarkerAdvance, models_iff, eval_lMap_eq_standard hr,
    eval_constructibleRankTaggedStep s hr]

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRankGuardReplay -/

namespace FFL.FirstOrder.SetTheory
section

/-- After opening the two existentials the binder order is F,U,x,a,
whereas the published checker has parameter order x, a, U, F. -/
def rankGuardCertificateBody : Semisentence ℒₛₑₜ 4 :=
  boundedRankLabelWitness.subst ![#2, #3, #1, #0]

def rankGuardCertificate : Semisentence ℒₛₑₜ 2 := ∃¹ (∃¹ rankGuardCertificateBody)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_rankGuardCertificateBody (e : Fin 4 → V) :
    V ⊧/e rankGuardCertificateBody ↔ V ⊧/![e 2, e 3, e 1, e 0] boundedRankLabelWitness := by
  rw [rankGuardCertificateBody, Semiformula.eval_substs]
  apply Eq.to_iff
  apply congrArg (fun u ↦ Semiformula.Evalb (M := V) u boundedRankLabelWitness)
  exact Matrix.fun_eq_vec_four _

/-- The soundness implication has no HF restriction. The finite bound
is needed by the compiler to *supply* the two HF witnesses. -/
theorem zf_proves_rankGuardCertificate_sound :
    𝗭𝗙 ⊢ ∀¹* (rankGuardCertificate 🡒 rankTaggedBelow) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ e : Fin 2 → M,
      (∃ F U : M, M ⊧/![e 0, e 1, F, U] boundedRankLabelWitness) → rank (e 0) ∈ e 1 by
    simpa [models_iff, rankGuardCertificate, rankTaggedBelow,
      eval_rankGuardCertificateBody] using this
  intro e ⟨F, U, h⟩
  exact boundedRankLabelWitness_sound h

/-- A finite true rank bound yields a native ZF proof *at these terms*
in this context. The auxiliary transitive set and the label relation
are introduced and eliminated locally; neither has a name premise. -/
theorem nativeRuleInstance_rankTaggedBelow_of_names
    {x a cx ca b Γ : V} (ha : a ∈ (ω : V)) (hx : rank x ∈ a)
    (hcx : internalSetHFDecode cx = x) (hca : internalSetHFDecode ca = a)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((2 : ℕ) : V)) (hΓ : IsInternalSetSequent Γ)
    (hX : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (0 : V)) (internalSetHFName cx)) Γ))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance b
      rankTaggedBelow) Γ) := by
  obtain ⟨U, hU, F, hF, hEval⟩ := exists_hf_boundedRankLabelWitness ha hx
  have hw : HFWitnessedInstance V rankGuardCertificate ![x, a] :=
    .exs hU (.exs hF (.bounded (boundedRankLabelWitness_bounded.subst _)
      ((eval_rankGuardCertificateBody (F :> U :> ![x, a])).mpr hEval)))
  have hc (i : Fin 2) : internalSetHFDecode (![cx, ca] i) = ![x, a] i :=
    Fin.cases hcx (fun j ↦ Fin.cases hca (fun k ↦ Fin.elim0 k) j) i
  have hN (i : Fin 2) : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (i.val : V)) (internalSetHFName (![cx, ca] i))) Γ) :=
    Fin.cases hX (fun j ↦ Fin.cases hA (fun k ↦ Fin.elim0 k) j) i
  have hC := hw.nativeRule ![cx, ca] hc hb hΓ hN
  have h := nativeZFRule_replay _ zf_proves_rankGuardCertificate_sound hΓ hb
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hC

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructiblePartialTruthSchemas -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L[" E "]" => Language.setWithRelations E
variable [s : Tarski.Structure L[E] V] [Tarski.Structure.Eq L[E] V] [Tarski.Structure.Mem L[E] V]
    [V↓[L[E]] ⊧* (expandedSetZFAxioms E).toTheory] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Only tuples of constructible values are tested. There is no requirement
that the fixed free environment itself be constructible. -/
def ConstructibleFragmentLaws (R : V → V → Prop) (D ε : V) : Prop :=
  ∀ δ, IsLimitOrdinal δ → ∀ n v, IsInternalAssignment (constructibleHierarchy δ) n v →
    NativeFragmentClausesAt IsConstructible R D (ω : V) ε n v

private theorem stage_cover_and_compare
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {ε : V} (hLaw : ConstructibleFragmentLaws R D ε) (B : V) (hB : ∀ x ∈ B, IsConstructible x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ B ⊆ constructibleHierarchy δ ∧
      ∀ n p v, p ∈ D → IsInternalSetFormula (ω : V) n p →
        IsInternalAssignment (constructibleHierarchy δ) n v →
        (R v p ↔ InternalSetEval (constructibleHierarchy δ) (ω : V) ε v p) := by
  obtain ⟨β, hβ, hBβ⟩ := exists_constructibleHierarchy_stage_of_subset hB
  obtain ⟨δ, hδ, hβδ, h⟩ := expandedSetZF_constructible_fragment_comparison hred R hR D hD ω ε hβ
  exact ⟨δ, hδ, subset_trans hBβ (constructibleHierarchy_mono hβ hδ.1 (hδ.1.transitive _ hβδ)),
    h (hLaw δ hδ)⟩

theorem expandedSetZF_fragment_separation
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {X ε p : V} (hLaws : ConstructibleFragmentLaws R D ε) (hX : IsConstructible X)
    (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hDp : p ∈ D) :
    ∃ Y : V, IsConstructible Y ∧ ∀ z : V, z ∈ Y ↔ z ∈ X ∧ R (quoteNativeTuple ![z]) p := by
  have hB (z : V) (hz : z ∈ insert X (range ε)) : IsConstructible z := by
    rcases mem_insert.mp hz with rfl | hr
    · exact hX
    · exact hεL z hr
  obtain ⟨δ, hδ, hBδ, hAgree⟩ := stage_cover_and_compare hred R hR D hD hLaws _ hB
  let A := constructibleHierarchy δ
  have hXA := hBδ X (mem_insert.mpr (.inl rfl))
  have hεA := mem_function_of_mem_function_of_subset hε (fun z hz ↦
    hBδ z (mem_insert.mpr (.inr hz)))
  obtain ⟨Y, hY, hSpec⟩ := exists_constructibleHierarchy_succ_native_separation hδ.1 hXA hp hεA
  refine ⟨Y, isConstructible_of_mem_constructibleHierarchy hδ.1.succ hY, fun z ↦ ?_⟩
  rw [hSpec]
  apply and_congr_right
  intro hz
  have hs : ∀ i : Fin 1, (![z] : Fin 1 → V) i ∈ A :=
    Fin.forall_fin_succ.mpr ⟨(constructibleHierarchy_isTransitive hδ.1).transitive X hXA z hz,
      fun i ↦ i.elim0⟩
  exact ((hAgree _ p _ hDp hp (quoteNativeTuple_valid _ hs)).trans
    (by rw [quoteNativeTuple_eq_quoteInternalAssignment _ hs])).symm

private theorem native_pair_tuple_definable :
    ℒₛₑₜ-function₂[V] (fun x y : V ↦ quoteNativeTuple ![x, y]) := by
  have h : (fun x y : V ↦ quoteNativeTuple ![x, y]) =
      (fun x y : V ↦ doubleton ⟨(0 : V), x⟩ₖ ⟨(1 : V), y⟩ₖ) := by
    funext x y
    apply mem_ext
    intro z
    simp [mem_quoteNativeTuple, Fin.exists_fin_succ]
  rw [h]
  zdef

theorem expandedSetZF_fragment_range
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (R : V → V → Prop) (hR : L[E]-relation[V] R) (D : V) (hD : IsTransitive D)
    {X ε p : V} (hLaws : ConstructibleFragmentLaws R D ε) (hX : IsConstructible X)
    (hε : ε ∈ range ε ^ (ω : V)) (hεL : ∀ z ∈ range ε, IsConstructible z)
    (hp : IsInternalSetFormula (ω : V) (2 : V) p) (hDp : p ∈ D)
    (hUnique : ∀ x ∈ X, ∀ y z : V, IsConstructible y → IsConstructible z →
      R (quoteNativeTuple ![x, y]) p → R (quoteNativeTuple ![x, z]) p → y = z) :
    ∃ Y : V, IsConstructible Y ∧ ∀ y : V, y ∈ Y ↔ IsConstructible y ∧
      ∃ x ∈ X, R (quoteNativeTuple ![x, y]) p := by
  let Q (x y : V) := R (quoteNativeTuple ![x, y]) p
  have hQ : L[E]-relation[V] Q := by
    let := hR
    have ht : L[E]-function₂[V] (fun x y : V ↦ quoteNativeTuple ![x, y]) :=
      definable_in_setExpansion hred native_pair_tuple_definable
    exact Language.DefinableRel.comp (P := R) ht (.const p)
  obtain ⟨γ, hγ, hOut⟩ := expandedSetZF_constructible_witness_stage hred Q hQ X
  let B := insert (constructibleHierarchy γ) (insert X (range ε))
  have hB (z : V) (hz : z ∈ B) : IsConstructible z := by
    rcases mem_insert.mp hz with rfl | hr
    · exact isConstructible_constructibleHierarchy hγ
    rcases mem_insert.mp hr with rfl | hr
    · exact hX
    · exact hεL z hr
  obtain ⟨δ, hδ, hBδ, hAgree⟩ := stage_cover_and_compare hred R hR D hD hLaws B hB
  let A := constructibleHierarchy δ
  have ht := constructibleHierarchy_isTransitive hδ.1
  have hγA := hBδ _ (mem_insert.mpr (.inl rfl))
  have hXA := hBδ X (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))
  have hεA := mem_function_of_mem_function_of_subset hε (fun z hz ↦
    hBδ z (mem_insert.mpr (.inr (mem_insert.mpr (.inr hz)))))
  obtain ⟨Y, hY, hSpec⟩ := exists_constructibleHierarchy_succ_native_range hδ.1 hXA hp hεA
  have heq {x y : V} (hx : x ∈ X) (hy : y ∈ A) :
      R (quoteNativeTuple ![x, y]) p ↔
        InternalSetEval A (ω : V) ε (quoteInternalAssignment A ![x, y]) p := by
    have hs : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ A :=
      Fin.forall_fin_succ.mpr ⟨ht.transitive X hXA x hx, Fin.forall_fin_succ.mpr ⟨hy, fun i ↦
        i.elim0⟩⟩
    exact (hAgree _ p _ hDp hp (quoteNativeTuple_valid _ hs)).trans (by rw
      [quoteNativeTuple_eq_quoteInternalAssignment _ hs])
  refine ⟨Y, isConstructible_of_mem_constructibleHierarchy hδ.1.succ hY, fun y ↦ ?_⟩
  rw [hSpec]
  constructor
  · rintro ⟨hy, x, hx, he⟩
    exact ⟨isConstructible_of_mem_constructibleHierarchy hδ.1 hy, x, hx, (heq hx hy).mpr he⟩
  · rintro ⟨hy, x, hx, he⟩
    obtain ⟨z, hzγ, hz⟩ := hOut x hx ⟨y, hy, he⟩
    obtain rfl := hUnique x hx z y (isConstructible_of_mem_constructibleHierarchy hγ hzγ) hy hz he
    have hyA := ht.transitive _ hγA z hzγ
    exact ⟨hyA, x, hx, (heq hx hyA).mp he⟩

theorem NativePartialTruthCoherent.constructibleFragmentLaws {ε κ : V} {R : V → V → Prop}
    (h : NativePartialTruthCoherent IsConstructible ε R κ) (hκ : IsOrdinal κ) :
    ConstructibleFragmentLaws R (cumulativeHierarchy κ) ε := fun _ _ n v _ ↦ h.clauses hκ _ n v

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleTarskiFragmentSentence -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

/-- A single stage compares every well-typed formula in the transitive fragment
with a supplied candidate, on the hypothesis of the local Tarski laws. The
index bound, fragment, free-variable context and free assignment are ordinary
object variables, not names supplied by the metatheory. -/
def expandedConstructibleFragmentComparisonSentence (R : Semisentence L[E] 2) : Sentence L[E] :=
  let tr := expandedPureSetFormula E IsTransitive.dfn
  let ord := expandedPureSetFormula E IsOrdinal.dfn
  let suc := expandedPureSetFormula E succ.dfn
  let stage := expandedPureSetFormula E constructibleHierarchyFormula
  let assign := expandedPureSetFormula E IsInternalAssignment.nativeDfn
  let form := expandedPureSetFormula E IsInternalSetFormula.dfn
  let eval := expandedPureSetFormula E InternalSetEval.dfn
  let laws := expandedNativeFragmentClauses R
  “∀ D X e β, !tr D → !ord β → ∃ δ A, β ∈ δ ∧ (¬ ∃ γ, !suc δ γ) ∧ !stage A δ ∧
    ((∀ n v, !assign A n v → !laws D X e n v) →
      ∀ n p v, p ∈ D → !form X n p → !assign A n v → (!R v p ↔ !eval A X e v p))”

theorem expandedZF_proves_constructibleFragmentComparison (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructibleFragmentComparisonSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  let : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  let : Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula := ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩
  let R (v p : M) := Semiformula.Evalb (M := M) ![v, p] φ
  let hR : L[E]-relation[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun a ↦ Semiformula.Evalb (M := M) a φ) (show e = ![e 0,
      e 1] from Matrix.fun_eq_vec_two e)).to_iff⟩
  let := defined_expandedNativeFragmentClauses hred φ R
  suffices ∀ D X ε β : M, IsTransitive D → IsOrdinal β → ∃ δ : M, β ∈ δ ∧
      (∀ γ : M, δ ≠ succ γ) ∧ IsOrdinal δ ∧
      ((∀ n v : M, IsInternalAssignment (constructibleHierarchy δ) n v →
          NativeFragmentClausesAt IsConstructible R D X ε n v) →
        ∀ n p v : M, p ∈ D → IsInternalSetFormula X n p →
          IsInternalAssignment (constructibleHierarchy δ) n v →
          (R v p ↔ InternalSetEval (constructibleHierarchy δ) X ε v p)) by
    simpa [expandedConstructibleFragmentComparisonSentence, models_iff] using this
  intro D X ε β hD hβ
  obtain ⟨δ, hδ, hβδ, h⟩ :=
    expandedSetZF_constructible_fragment_comparison hred R hR.to_definable D hD X ε hβ
  exact ⟨δ, hβδ, fun γ hg ↦ mem_irrefl δ (hg ▸ hδ.2.2 γ (hg ▸ mem_succ_self γ)), hδ.1, h⟩

/-- Actual native proof generation, allowing arbitrary internal logical depth
in the binary candidate. The proof does not assume that it is a truth class. -/
theorem nativeZFProvable_schematic_constructible_fragment_comparison {V : Type*} [SetStructure V]
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {p : V} (hp : IsInternalSetFormula (∅ : V) (2 : V) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (expandedConstructibleFragmentComparisonSentence schematicWitnessRelation : Proposition _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructibleFragmentComparison _)

/-- ZF itself quantifies over the candidate codes in the preceding schema. -/
theorem zf_proves_schematicConstructibleFragmentComparison :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructibleFragmentComparisonSentence
      schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructibleFragmentComparison _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedMarkerIteration -/

namespace FFL.FirstOrder.SetTheory
section

/-- Two binary marker predicates and an independent unary name. They can
receive three unrelated native formulas, even at nonstandard depths. -/
abbrev RankMarkerSlots (n : ℕ) :=
  (Language.SingleSetRelation 2 n ⊕ Language.SingleSetRelation 2 n) ⊕ Language.SingleSetRelation 1 n
local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

def rankMarkerPrevious : Semisentence L 2 := .rel (.inr (.inl (.inl ⟨rfl⟩))) ![#0, #1]
def rankMarkerFollowing : Semisentence L 2 := .rel (.inr (.inl (.inr ⟨rfl⟩))) ![#0, #1]
def rankMarkerNumeral : Semisentence L 1 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]

/-- An existential presentation of the successor using the same pure
successor relation as the canonical unary name. -/
def rankMarkerNumeralSucc : Semisentence L 1 :=
  let S := isSucc.lMap ι
  “b. ∃ a, !rankMarkerNumeral a ∧ !S b a”

def rankMarkerAgree (P : Semisentence L 2) (N : Semisentence L 1) : Sentence L :=
  “∀ ε a, !P ε a ↔ !N a”

def rankMarkerRecursion : Sentence L :=
  let S := succ.dfn.lMap ι
  “∀ ε b, !rankMarkerFollowing ε b ↔ ∃ a, !rankMarkerPrevious ε a ∧ !S b a”

/-- Rank transport is an ordinary theorem of expanded ZF, rather than
a semantic reflection principle for the three actual formulas. -/
theorem expandedZF_proves_rankMarkerCongruence :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ rankMarkerRecursion 🡒
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral 🡒
        rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  have hs (e : Fin 2 → M) : Semiformula.Eval (M := M) e Empty.elim isSucc ↔ e 0 =
    succ (e 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm, fun h x ↦
      h ▸ mem_succ_iff⟩
  let B := fun (x y : M) ↦ s.rel (.inr (.inl (.inl ⟨rfl⟩))) ![x, y]
  let D := fun (x y : M) ↦ s.rel (.inr (.inl (.inr ⟨rfl⟩))) ![x, y]
  let N := fun (x : M) ↦ s.rel (.inr (.inr ⟨rfl⟩)) ![x]
  let : L-relation[M] B via rankMarkerPrevious := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) (Matrix.fun_eq_vec_two _)).to_iff⟩
  let : L-relation[M] D via rankMarkerFollowing := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) (Matrix.fun_eq_vec_two _)).to_iff⟩
  let : L-predicate[M] N via rankMarkerNumeral := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) (Matrix.fun_eq_vec_one _)).to_iff⟩
  let : L-predicate[M] (fun b ↦ ∃ a, N a ∧ b = succ a) via rankMarkerNumeralSucc :=
    ⟨fun e ↦ by simp [rankMarkerNumeralSucc, eval_lMap_eq_standard hr, hs]⟩
  suffices (∀ ε b : M, D ε b ↔ ∃ a : M, B ε a ∧ b = succ a) →
      (∀ ε a : M, B ε a ↔ N a) → ∀ ε b : M, D ε b ↔ ∃ a : M, N a ∧ b = succ a by
    simpa [Semantics.Imp.models_imply, models_iff, rankMarkerRecursion, rankMarkerAgree,
      eval_lMap_eq_standard hr] using this
  intro hrec heq ε b
  simp only [hrec ε b, heq ε]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def rankMarkerBodies (prev next name : V) {n : ℕ} : RankMarkerSlots n → V
  | .inl (.inl _) => prev
  | .inl (.inr _) => next
  | .inr _ => name

theorem rankMarkerBodies_typed {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name)
    {n : ℕ} (a : RankMarkerSlots n) :
    IsInternalSetFormula (∅ : V) (n : V) (rankMarkerBodies prev next name a) := by
  rcases a with ((a | a) | a)
  · exact a.down ▸ hp
  · exact a.down ▸ hq
  · exact a.down ▸ hn

/-- With the previous and next marker projections and the canonical
name as independent inputs, turn the two native proof premises into
a proof of exact agreement with the successor name presentation. -/
theorem nativeRankMarkerCongruence {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
    InternalSetZFProvable (I.value (rankMarkerRecursion : Proposition L)) →
      InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral :
        Proposition L)) →
      InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc :
        Proposition L)) := by
  intro I hr h
  have hh := expandedSetZFTheory_replay (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) expandedZF_proves_rankMarkerCongruence
  change InternalSetZFProvable (I.value ((rankMarkerRecursion 🡒
    (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral 🡒 rankMarkerAgree rankMarkerFollowing
      rankMarkerNumeralSucc) :
      Sentence L) : Proposition L)) at hh
  rw [I.value_sentence_imp, I.value_sentence_imp] at hh
  exact (hh.modusPonens hr).modusPonens h

/-- A derivation of the inductive inference at *any internal index*, with
the actual two consecutive rank projections and the independently generated
canonical name of k as its three inputs. This only establishes the
inference, not its premises. -/
theorem nativeRankMarkerIterationInference {start : V}
    (hstart : IsInternalSetFormula (∅ : V) (4 : V) start) {k : V} (hk : k ∈ (ω : V)) :
    let g := schematicPredicateIteration constructibleRankTaggedStep start
    let prev := schematicPredicateStep rankTaggedRank (value g k)
    let next := schematicPredicateStep rankTaggedRank (value g (succ k))
    let name := internalSetCodeName k
    let hp := schematicPredicateStep_typed rankTaggedRank (schematicPredicateIteration_typed _
      hstart k hk)
    let hq := schematicPredicateStep_typed rankTaggedRank (schematicPredicateIteration_typed _
      hstart _ (ω_succ_closed hk))
    let I := nativeSetExpansion (rankMarkerBodies prev next name)
      (rankMarkerBodies_typed hp hq (internalSetCodeName_formula k))
    InternalSetZFProvable (I.value ((rankMarkerRecursion 🡒
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral 🡒 rankMarkerAgree rankMarkerFollowing
        rankMarkerNumeralSucc) :
        Sentence L) : Proposition L)) := by
  intro g prev next name hp hq I
  exact expandedSetZFTheory_replay _ _ expandedZF_proves_rankMarkerCongruence

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedTarskiReplay -/

namespace FFL.FirstOrder.SetTheory
section
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace SetSatisfactionNode

/-- Uniform layout ε,a,v,p,r,t,u, with a the rank marker, p the parent.
No typing assumptions on unused fields or assignments are needed. -/
def rankTaggedConstructor : SetSatisfactionNode → Semisentence ℒₛₑₜ 7
  | .rel => f“ε a v p r t u. !internalSetRel.dfn p r t u”
  | .nrel => f“ε a v p r t u. !internalSetNRel.dfn p r t u”
  | .verum => f“ε a v p r t u. !internalSetVerum.dfn p”
  | .falsum => f“ε a v p r t u. !internalSetFalsum.dfn p”
  | .and => f“ε a v p r t u. !internalSetAnd.dfn p t u”
  | .or => f“ε a v p r t u. !internalSetOr.dfn p t u”
  | .all => f“ε a v p r t u. !internalSetAll.dfn p u”
  | .exs => f“ε a v p r t u. !internalSetExs.dfn p u”

def rankTaggedGuard (k : SetSatisfactionNode) : Semisentence S₄ 7 :=
  let B := rankTaggedBelow.lMap ι
  let K := k.rankTaggedConstructor.lMap ι
  “ε a v p r t u. !rankTaggedRank ε a ∧ !B p a ∧ !K ε a v p r t u”

def rankTaggedSource : Semisentence S₄ 7 := “ε a v p r t u. !rankTaggedTruth ε v p”

/-- Both quantifier reducts retain the original free environment ε and
use the same candidate on the extended bound assignment. -/
def rankTaggedReduct : SetSatisfactionNode → Semisentence S₄ 7
  | .rel =>
    let AT := InternalSetAtomicTruth.dfn.lMap ι
    “ε a v p r t u. !AT ε v r t u”
  | .nrel =>
    let AT := InternalSetAtomicTruth.dfn.lMap ι
    “ε a v p r t u. ¬ !AT ε v r t u”
  | .verum => ⊤
  | .falsum => ⊥
  | .and => “ε a v p r t u. !rankTaggedTruth ε v t ∧ !rankTaggedTruth ε v u”
  | .or => “ε a v p r t u. !rankTaggedTruth ε v t ∨ !rankTaggedTruth ε v u”
  | .all =>
    let C := isConstructibleFormula.lMap ι
    let P := internalSetIntrinsicPrepend.dfn.lMap ι
    “ε a v p r t u. ∀ w, !C w → ∃ q, !P q w v ∧ !rankTaggedTruth ε q u”
  | .exs =>
    let C := isConstructibleFormula.lMap ι
    let P := internalSetIntrinsicPrepend.dfn.lMap ι
    “ε a v p r t u. ∃ w, !C w ∧ ∃ q, !P q w v ∧ !rankTaggedTruth ε q u”

def rankTaggedClause (k : SetSatisfactionNode) : Sentence S₄ :=
  ∀¹* (k.rankTaggedGuard 🡒 (rankTaggedSource 🡘 k.rankTaggedReduct))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def parentCode : SetSatisfactionNode → V → V → V → V
  | .rel, r, t, u => internalSetRel r t u
  | .nrel, r, t, u => internalSetNRel r t u
  | .verum, _, _, _ => internalSetVerum
  | .falsum, _, _, _ => internalSetFalsum
  | .and, _, t, u => internalSetAnd t u
  | .or, _, t, u => internalSetOr t u
  | .all, _, _, u => internalSetAll u
  | .exs, _, _, u => internalSetExs u

private theorem taggedGuard_eval (s : Tarski.Structure S₄ V) (hr : s.lMap ι = standardStructure V)
    (e : Fin 7 → V) (k : SetSatisfactionNode) :
    Semiformula.Eval (s := s) e Empty.elim k.rankTaggedGuard ↔
      s.rel (Language.singleSetRelationSymbol 4) ![1, e 0, e 1, e 1] ∧ rank (e 3) ∈ e 1 ∧
      e 3 = k.parentCode (e 4) (e 5) (e 6) := by
  let := s
  let := rankTaggedRank_defined s hr
  have hBelow (f : Fin 2 →
    V) : Semiformula.Eval (M := V) f Empty.elim rankTaggedBelow ↔
      rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  cases k <;> simp [rankTaggedGuard, rankTaggedConstructor, parentCode, Semiformula.eval_substs,
    eval_lMap_eq_standard hr, hBelow]

private theorem taggedReduct_eval (s : Tarski.Structure S₄ V) (hr : s.lMap ι = standardStructure V)
    (e : Fin 7 → V) (k : SetSatisfactionNode) :
    Semiformula.Eval (s := s) e Empty.elim k.rankTaggedReduct ↔
      nativePartialTruthStep IsConstructible (e 0)
      (fun v p ↦ s.rel (Language.singleSetRelationSymbol 4) ![0, e 0, v, p]) (e 2)
        (k.parentCode (e 4) (e 5) (e 6)) := by
  let := s
  let := rankTaggedTruth_defined s hr
  cases k <;> simp [rankTaggedReduct, parentCode, Semiformula.eval_substs,
    eval_lMap_eq_standard hr, eval_isConstructibleFormula]

/-- The constructor rules are theorems in the expanded object theory.
They do not use set-carrier satisfaction for class truth. -/
theorem expandedZF_proves_rankTaggedClause (k : SetSatisfactionNode) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood 🡒 k.rankTaggedClause := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedTruth_defined s hr
  simp only [models_iff, LogicalConnective.HomClass.map_imply,
    eval_constructibleRankTaggedGood s hr,
    rankTaggedClause, Semiformula.eval_allClosure]
  intro hG e
  have he : Semiformula.Eval (s := s) e Empty.elim rankTaggedSource ↔
      s.rel (Language.singleSetRelationSymbol 4) ![0, e 0, e 2, e 3] := by simp [rankTaggedSource]
  simp only [LogicalConnective.HomClass.map_iff, LogicalConnective.Prop.iff_eq,
    taggedGuard_eval s hr, taggedReduct_eval s hr, he]
  rintro ⟨hm, hb, hp⟩
  have h := ((hG (e 0)).2 (e 1) hm).2 (e 2) (e 3) hb
  rwa [← hp]

/-- Replay against the actual native relation code, with no external
depth bound on that code. -/
theorem nativeZFProvable_rankTaggedClause_imp (k : SetSatisfactionNode) {R : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    InternalSetZFProvable (internalSetImp (schematicPredicateStep constructibleRankTaggedGood R)
      (schematicPredicateStep k.rankTaggedClause R)) := by
  have h := expandedSinglePredicateZF_replay hR (expandedZF_proves_rankTaggedClause k)
  rw [NativeSetRelationAssignment.value_sentence_imp] at h
  simpa only [schematicPredicateStep_eq _ hR] using h

theorem nativeZFProvable_rankTaggedClause (k : SetSatisfactionNode) {R : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (good : InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood R)) :
    InternalSetZFProvable (schematicPredicateStep k.rankTaggedClause R) :=
  (nativeZFProvable_rankTaggedClause_imp k hR).modusPonens good

theorem zf_proves_rankTaggedClause_replay (k : SetSatisfactionNode) :
    𝗭𝗙 ⊢ schematicZFReplaySentence (constructibleRankTaggedGood 🡒 k.rankTaggedClause) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_rankTaggedClause k)

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructiblePartialTruthSchemaSentence -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type}
local notation "L[" E "]" => Language.setWithRelations E

def nativeSchemaEnvironmentFormula : Semisentence ℒₛₑₜ 1 :=
  f“e. e ∈ !function.dfn (!range.dfn e) (!isω) ∧ ∀ z ∈ !range.dfn e, !isConstructibleFormula z”

def nativeSchemaBodyFormula (a : ℕ) : Semisentence ℒₛₑₜ 1 :=
  f“p. !IsInternalSetFormula.dfn (!isω) (!((SetCodeExpr.nat a).name)) p”

def nativeSchemaLimitStageFormula : Semisentence ℒₛₑₜ 2 :=
  f“A d. !constructibleHierarchyFormula A d ∧ d ≠ !isEmpty ∧ ¬ ∃ γ, !succ.dfn d γ”

def expandedFragmentSchemaLaws (R : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let stage := expandedPureSetFormula E nativeSchemaLimitStageFormula
  let tuple := expandedPureSetFormula E IsInternalAssignment.nativeDfn
  let om := expandedPureSetFormula E isω
  let laws := expandedNativeFragmentClauses R
  “D e. ∀ d A, !stage A d → ∀ n v, !tuple A n v → ∀ W, !om W → !laws D W e n v”

def expandedSchemaUnary (R : Semisentence L[E] 2) : Semisentence L[E] 2 :=
  let T := expandedPureSetFormula E (quoteNativeTuple.dfn 1)
  “z p. ∃ v, !T v z ∧ !R v p”

def expandedSchemaBinary (R : Semisentence L[E] 2) : Semisentence L[E] 3 :=
  let T := expandedPureSetFormula E (quoteNativeTuple.dfn 2)
  “x y p. ∃ v, !T v x y ∧ !R v p”

/-- Separation and partial functional Replacement in L for proper-class
candidates. Only formulas in the transitive fragment D are tested. The
omega-assignment need not itself be constructible: only its values must be. -/
def expandedConstructiblePartialTruthSchemaSentence (R : Semisentence L[E] 2) : Sentence L[E] :=
  let tr := expandedPureSetFormula E IsTransitive.dfn
  let C := expandedPureSetFormula E isConstructibleFormula
  let env := expandedPureSetFormula E nativeSchemaEnvironmentFormula
  let body1 := expandedPureSetFormula E (nativeSchemaBodyFormula 1)
  let body2 := expandedPureSetFormula E (nativeSchemaBodyFormula 2)
  let laws := expandedFragmentSchemaLaws R
  let one := expandedSchemaUnary R
  let two := expandedSchemaBinary R
  “∀ D X e, !tr D → !C X → !env e → !laws D e →
    ((∀ p ∈ D, !body1 p → ∃ Y, !C Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !one z p)) ∧
     (∀ p ∈ D, !body2 p →
       (∀ x ∈ X, ∀ y z, !C y → !C z → !two x y p → !two x z p → y = z) →
       ∃ Y, !C Y ∧ ∀ y, y ∈ Y ↔ (!C y ∧ ∃ x ∈ X, !two x y p)))”

variable {M : Type*} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private instance schemaConstructibleDefined : ℒₛₑₜ-predicate[M] IsConstructible via
  isConstructibleFormula :=
  ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩

private instance schemaStageDefined :
    Defined (fun e : Fin 2 → M ↦ IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      constructibleHierarchyFormula :=
  ⟨fun e ↦ eval_constructibleHierarchyFormula e Empty.elim⟩

instance nativeSchemaEnvironmentFormula.defined :
    ℒₛₑₜ-predicate[M] (fun ε ↦ ε ∈ range ε ^ (ω : M) ∧ ∀ z ∈ range ε,
      IsConstructible z) via nativeSchemaEnvironmentFormula :=
  ⟨fun e ↦ by simp [nativeSchemaEnvironmentFormula]⟩

instance nativeSchemaBodyFormula.defined (k : ℕ) :
    ℒₛₑₜ-predicate[M] (IsInternalSetFormula (ω : M) (k : M)) via (nativeSchemaBodyFormula k) :=
  ⟨fun e ↦ by simp [nativeSchemaBodyFormula]⟩

instance nativeSchemaLimitStageFormula.defined :
    Defined (fun e : Fin 2 → M ↦ IsLimitOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1))
      nativeSchemaLimitStageFormula := ⟨fun e ↦ by
  have h : M ⊧/e nativeSchemaLimitStageFormula ↔
      (IsOrdinal (e 1) ∧ e 0 = constructibleHierarchy (e 1)) ∧
        IsNonempty (e 1) ∧ ∀ γ : M, e 1 ≠ succ γ := by
    simp [nativeSchemaLimitStageFormula]
  rw [h]
  constructor
  · rintro ⟨⟨hOrd, hEq⟩, hNe, hNoSucc⟩
    refine ⟨⟨hOrd, ne_empty_iff_isNonempty.mpr hNe, fun x hx ↦ ?_⟩, hEq⟩
    let := hOrd
    let := hOrd.of_mem hx
    rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with hS | hS
    · exact (hNoSucc x hS.symm).elim
    · exact hS
  · rintro ⟨hLim, hEq⟩
    exact ⟨⟨hLim.1, hEq⟩, ne_empty_iff_isNonempty.mp hLim.2.1,
      fun γ hγ ↦ mem_irrefl (e 1) (hγ ▸ hLim.2.2 γ (hγ ▸ mem_succ_self γ))⟩⟩

section Model
variable [s : Tarski.Structure L[E] M] [Tarski.Structure.Eq L[E] M] [Tarski.Structure.Mem L[E] M]

theorem defined_expandedFragmentSchemaLaws (hred : s.lMap (Language.toSetWithRelations E) =
  standardStructure M)
    (φ : Semisentence L[E] 2) (R : M → M → Prop) [L[E]-relation[M] R via φ] :
    L[E]-relation[M] (ConstructibleFragmentLaws R) via (expandedFragmentSchemaLaws φ) := by
  let : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  let := defined_expandedNativeFragmentClauses hred φ R
  refine ⟨fun e ↦ ?_⟩
  simp [expandedFragmentSchemaLaws, ConstructibleFragmentLaws]
end Model

theorem expandedZF_proves_constructiblePartialTruthSchema (φ : Semisentence L[E] 2) :
    (expandedSetZFAxioms E).toTheory ⊢ expandedConstructiblePartialTruthSchemaSentence φ := by
  apply expandedSetZF_provable_of_models.{0} E
  intro M _ _ s _ _ _ _ hred
  let : Fact (s.lMap (Language.toSetWithRelations E) = standardStructure M) := ⟨hred⟩
  let R (v p : M) := Semiformula.Evalb (M := M) ![v, p] φ
  let hR : L[E]-relation[M] R via φ :=
    ⟨fun e ↦ (congrArg (fun a ↦ Semiformula.Evalb (M := M) a φ) (show e = ![e 0,
      e 1] from Matrix.fun_eq_vec_two e)).to_iff⟩
  let := defined_expandedFragmentSchemaLaws hred φ R
  let : L[E]-relation[M] (fun x p ↦ R (quoteNativeTuple ![x]) p) via (expandedSchemaUnary φ) :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 0) = ![e 0] := Matrix.fun_eq_vec_one _
      simp [expandedSchemaUnary, h]⟩
  let : L[E]-relation₃[M] (fun x y p ↦ R (quoteNativeTuple ![x,
    y]) p) via (expandedSchemaBinary φ) :=
    ⟨fun e ↦ by simp [expandedSchemaBinary]⟩
  suffices ∀ D X ε : M, IsTransitive D → IsConstructible X →
      (ε ∈ range ε ^ (ω : M) ∧ ∀ z ∈ range ε, IsConstructible z) →
      ConstructibleFragmentLaws R D ε →
      (∀ p ∈ D, IsInternalSetFormula (ω : M) (1 : M) p →
        ∃ Y : M, IsConstructible Y ∧ ∀ z : M, z ∈ Y ↔ z ∈ X ∧ R (quoteNativeTuple ![z]) p) ∧
      (∀ p ∈ D, IsInternalSetFormula (ω : M) (2 : M) p →
        (∀ x ∈ X, ∀ y z : M, IsConstructible y → IsConstructible z →
          R (quoteNativeTuple ![x, y]) p → R (quoteNativeTuple ![x, z]) p → y = z) →
        ∃ Y : M, IsConstructible Y ∧ ∀ y : M, y ∈ Y ↔ IsConstructible y ∧
          ∃ x ∈ X, R (quoteNativeTuple ![x, y]) p) by
    simpa [expandedConstructiblePartialTruthSchemaSentence, models_iff] using this
  intro D X ε hD hX hε hLaws
  exact ⟨fun p hDp hp ↦
    expandedSetZF_fragment_separation hred R hR.to_definable D hD hLaws hX hε.1 hε.2 hp hDp,
    fun p hDp hp hu ↦
      expandedSetZF_fragment_range hred R hR.to_definable D hD hLaws hX hε.1 hε.2 hp hDp hu⟩

theorem nativeZFProvable_schematic_constructible_partial_truth_schemas {p : M}
    (hp : IsInternalSetFormula (∅ : M) (2 : M) p) :
    InternalSetZFProvable ((nativeSetPredicateExpansion hp).value
      (expandedConstructiblePartialTruthSchemaSentence schematicWitnessRelation : Proposition _)) :=
  expandedSinglePredicateZF_replay hp (expandedZF_proves_constructiblePartialTruthSchema _)

/-- One actual ZF theorem: every well-typed native binary candidate code
has a native proof of the conditional Separation and Replacement assertion. -/
theorem zf_proves_schematicConstructiblePartialTruthSchemas :
    𝗭𝗙 ⊢ schematicZFReplaySentence (expandedConstructiblePartialTruthSchemaSentence
      schematicWitnessRelation) :=
  zf_proves_schematicZFReplaySentence (expandedZF_proves_constructiblePartialTruthSchema _)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankMarkerCertificate -/

namespace FFL.FirstOrder.SetTheory
section
local notation "L" => Language.setWithRelations RankMarkerSlots

/-- The slots used to compare a four-place truth row with an independently
generated numeral. The input z is the pair (row, k), not its interpretation. -/
def rankMarkerCertificateSlots {n : ℕ} : RankMarkerSlots n → Semisentence ℒₛₑₜ 2
  | .inl _ => f“p z. !(schematicPredicateStep.dfn rankTaggedRank) p (!kpair.π₁.dfn z)”
  | .inr _ => f“p z. !internalSetCodeName.dfn p (!kpair.π₂.dfn z)”

def rankMarkerCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  parametricExpansionGraph rankMarkerCertificateSlots
    (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : Proposition L)

/-- The assertion used in *object-language* induction is derivability, not
a satisfaction predicate for arbitrary native formulas in the universe. -/
def rankMarkerCertificateFormula : Semisentence ℒₛₑₜ 2 :=
  f“R k. ∃ q, !rankMarkerCertificateGraph q (!kpair.dfn R k) ∧ !InternalSetZFProvable.dfn q”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
def HasRankMarkerCertificate (R k : V) : Prop := V ⊧/![R, k] rankMarkerCertificateFormula

instance hasRankMarkerCertificate_defined :
    ℒₛₑₜ-relation[V] HasRankMarkerCertificate via rankMarkerCertificateFormula :=
  ⟨fun e ↦ by rw [show e = ![e 0, e 1] from Matrix.fun_eq_vec_two e]; rfl⟩

instance hasRankMarkerCertificate_definable : ℒₛₑₜ-relation[V] HasRankMarkerCertificate :=
  hasRankMarkerCertificate_defined.to_definable

/-- The code proved by a certificate, with no restriction on k being an
external numeral. Changing the unused following-marker slot does not affect
the test: it mentions only the previous marker and the numeral. -/
theorem hasRankMarkerCertificate_iff {R k extra : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (he : IsInternalSetFormula (∅ : V) (2 : V) extra) :
    let M := schematicPredicateStep rankTaggedRank R
    let I := nativeSetExpansion (rankMarkerBodies M extra (internalSetCodeName k))
      (rankMarkerBodies_typed (schematicPredicateStep_typed rankTaggedRank hR) he
        (internalSetCodeName_formula k))
    HasRankMarkerCertificate R k ↔ InternalSetZFProvable
      (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : Proposition L)) := by
  intro M I
  have ht := schematicPredicateStep_typed rankTaggedRank hR
  let J := nativeSetExpansion (rankMarkerBodies M M (internalSetCodeName k))
    (rankMarkerBodies_typed ht ht (internalSetCodeName_formula k))
  have hslot {n : ℕ} (a : RankMarkerSlots n) (p : V) :
      (V ⊧/![p, ⟨R, k⟩ₖ] (rankMarkerCertificateSlots a)) ↔
      p = rankMarkerBodies M M (internalSetCodeName k) a := by
    rcases a with (a|a)
    · cases a <;> simp [rankMarkerCertificateSlots, rankMarkerBodies, M]
    · simp [rankMarkerCertificateSlots, rankMarkerBodies]
  let test := (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : Proposition L)
  have hgraph (q : V) : (V ⊧/![q, ⟨R, k⟩ₖ] rankMarkerCertificateGraph) ↔ q = J.value test :=
    eval_parametricExpansionGraph rankMarkerCertificateSlots _ _ hslot test q
  have hcode : J.value test = I.value test := by rfl
  simp [HasRankMarkerCertificate, rankMarkerCertificateFormula, hgraph, hcode, test]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankMarkerRecurrence -/

namespace FFL.FirstOrder.SetTheory
section
local notation "Lₘ" => Language.setWithRelations RankMarkerSlots
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι₄" => Language.toSetWithRelations (Language.SingleSetRelation 4)

def rankMarkerTemplates (prev next : Semisentence S₄ 2) (name : Semisentence S₄ 1) :
    {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k
  | _, .inl (.inl h) => h.down ▸ prev
  | _, .inl (.inr h) => h.down ▸ next
  | _, .inr h => h.down ▸ name

def rankMarkerStepTemplates : {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k :=
  rankMarkerTemplates rankTaggedRank
  (replaceFreshRelation constructibleRankTaggedStep rankTaggedRank) (isEmpty.lMap ι₄)

def rankMarkerBaseTemplates : {k : ℕ} → RankMarkerSlots k → Semisentence S₄ k := rankMarkerTemplates
  (replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank) rankTaggedRank (isEmpty.lMap ι₄)

def rankMarkerStepSlot {n : ℕ} : RankMarkerSlots n → Prop
  | .inl _ => True
  | .inr _ => False

def rankMarkerBaseSlot {n : ℕ} : RankMarkerSlots n → Prop
  | .inl (.inr _) => False
  | _ => True

@[instance_reducible]
private def markerTemplateStructure {M : Type*} (s : Tarski.Structure S₄ M)
    (prev next : Semisentence S₄ 2) (name : Semisentence S₄ 1) : Tarski.Structure Lₘ M :=
  mixedRelationStructure s (fun j e ↦
    Semiformula.Eval (s := s) e Empty.elim (rankMarkerTemplates prev next name j))

section Slots
variable {M : Type*} (s : Tarski.Structure S₄ M)
  (prev next : Semisentence S₄ 2) (name : Semisentence S₄ 1)
local notation "t" => markerTemplateStructure s prev next name
private theorem markerTemplatePrevious :
    @Defined Lₘ M t 2 (fun e ↦ Semiformula.Eval (s := s) e Empty.elim prev) rankMarkerPrevious := by
  let : Tarski.Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerPrevious, Semiformula.eval_rel₂, Semiterm.val_bvar]
  exact (congrArg (fun v ↦ Semiformula.Eval (s := s) v Empty.elim prev) (Matrix.fun_eq_vec_two (v :=
    e)).symm).to_iff
private theorem markerTemplateFollowing :
    @Defined Lₘ M t 2 (fun e ↦ Semiformula.Eval (s := s) e Empty.elim next)
      rankMarkerFollowing := by
  let : Tarski.Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerFollowing, Semiformula.eval_rel₂, Semiterm.val_bvar]
  exact (congrArg (fun v ↦ Semiformula.Eval (s := s) v Empty.elim next) (Matrix.fun_eq_vec_two (v :=
    e)).symm).to_iff
private theorem markerTemplateNumeral :
    @Defined Lₘ M t 1 (fun e ↦ Semiformula.Eval (s := s) e Empty.elim name) rankMarkerNumeral := by
  let : Tarski.Structure Lₘ M := t
  refine ⟨fun e ↦ ?_⟩
  simp only [rankMarkerNumeral, Semiformula.eval_rel]
  have hEnv : Semiterm.val e Empty.elim ∘ (![#0] : Fin 1 → Semiterm Lₘ Empty 1) = e := by
    funext i; fin_cases i; rfl
  rw [hEnv]
  rfl
end Slots

/-- The actual previous and next predicates satisfy the mixed marker
recursion. Its unary numeral slot is absent, not assumed constructible. -/
theorem expandedZF_proves_rankMarkerStepTemplates :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ replaceSetRelations
      rankMarkerStepTemplates rankMarkerRecursion := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let a := rankTaggedRank
  let b := replaceFreshRelation constructibleRankTaggedStep rankTaggedRank
  let z := isEmpty.lMap ι₄
  let t := markerTemplateStructure s a b z
  have ht : t.lMap (Language.toSetWithRelations RankMarkerSlots) = standardStructure M := hr
  let := markerTemplatePrevious s a b z
  let := markerTemplateFollowing s a b z
  rw [models_iff, eval_replaceSetRelations]
  change Semiformula.Eval (s := t) ![] Empty.elim rankMarkerRecursion
  let := rankTaggedRank_defined s hr
  let := rankTaggedRank_replace_defined s hr constructibleRankTaggedStep
  simp [rankMarkerRecursion, eval_lMap_eq_standard ht, a, b, eval_constructibleRankTaggedStep s hr]

theorem expandedZF_proves_rankMarkerBaseTemplates :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ replaceSetRelations
      rankMarkerBaseTemplates
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let a := replaceFreshRelation constructibleRankTaggedSeed rankTaggedRank
  let b := rankTaggedRank
  let z := isEmpty.lMap ι₄
  let t := markerTemplateStructure s a b z
  let := markerTemplatePrevious s a b z
  let := markerTemplateNumeral s a b z
  let := rankTaggedRank_replace_defined s hr constructibleRankTaggedSeed
  rw [models_iff, eval_replaceSetRelations]
  change Semiformula.Eval (s := t) ![] Empty.elim
    (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral)
  simp [rankMarkerAgree, a, z, eval_lMap_eq_standard hr, eval_constructibleRankTaggedSeed s hr,
    isEmpty_iff_eq_empty, zero_def]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem schematicPredicateStep_emptyName {p : V} (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    schematicPredicateStep (isEmpty.lMap ι₄) p = internalSetCodeName (0 : V) := by
  rw [schematicPredicateStep_eq _ hp, zero_def, internalSetCodeName_empty,
    internalSetEmptyName_quote]
  change (nativeSetPredicateExpansion hp).value (Rewriting.emb (isEmpty.lMap ι₄) :
    Semiproposition S₄ 1) = _
  rw [← Semiformula.lMap_emb]
  change (nativeSetExpansion (fun {_} (_ : Language.SingleSetRelation 4 _) ↦ p)
    (fun {r} (i : Language.SingleSetRelation 4 r) ↦
      show IsInternalSetFormula (∅ : V) (r : V) p from by rw [← i.down]; exact hp)).value _ = _
  rw [nativeSetExpansion_value_lMap]
  rfl

/-- Native ZF proof of the missing recursion premise for the actual rows.
No interpretation of the independent numeral slot is required. -/
theorem nativeRankMarkerRecursion_of_step {p name : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let prev := schematicPredicateStep rankTaggedRank p
    let next := schematicPredicateStep rankTaggedRank (schematicPredicateStep
      constructibleRankTaggedStep p)
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed
      (schematicPredicateStep_typed _ hp) (schematicPredicateStep_typed _
        (schematicPredicateStep_typed _ hp)) hn)
    InternalSetZFProvable (I.value (rankMarkerRecursion : Proposition Lₘ)) := by
  intro prev next I
  have h := expandedSinglePredicateZF_replay hp expandedZF_proves_rankMarkerStepTemplates
  apply Eq.mp (congrArg InternalSetZFProvable ?_) h
  apply nativeSetPredicateExpansion_value_replaceSetRelations hp rankMarkerStepTemplates
    rankMarkerStepSlot
  · intro k j hj
    rcases j with ((j|j)|j)
    · obtain ⟨rfl⟩ := j
      rfl
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_compose _ _ hp
    · exact hj.elim
  · repeat' constructor

/-- The seed row recognizes exactly the compiler's native name of zero.
The following-marker slot may already be any unrelated binary formula. -/
theorem nativeRankMarkerAgree_seed {p next : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hq : IsInternalSetFormula (∅ : V) (2 : V) next) :
    let prev := schematicPredicateStep rankTaggedRank (schematicPredicateStep
      constructibleRankTaggedSeed p)
    let name := internalSetCodeName (0 : V)
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed
      (schematicPredicateStep_typed _ (schematicPredicateStep_typed _ hp)) hq
        (internalSetCodeName_formula 0))
    InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral :
      Proposition Lₘ)) := by
  intro prev name I
  have h := expandedSinglePredicateZF_replay hp expandedZF_proves_rankMarkerBaseTemplates
  apply Eq.mp (congrArg InternalSetZFProvable ?_) h
  apply nativeSetPredicateExpansion_value_replaceSetRelations hp rankMarkerBaseTemplates
    rankMarkerBaseSlot
  · intro k j hj
    rcases j with ((j|j)|j)
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_compose _ _ hp
    · exact hj.elim
    · obtain ⟨rfl⟩ := j
      exact schematicPredicateStep_emptyName hp
  · repeat' constructor

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRankMarkerName -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

/-- Include the guard actually present in the canonical successor-name
AST. In particular the fresh argument variable is inside a universal
binder; an unguarded substitution for the name would give a different code. -/
def rankMarkerCanonicalNumeralSucc : Semisentence L 1 :=
  let G := (internalSetClosedGraphGuard (n := 1) (m := 2) ![0]).lMap ι
  let N : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]
  let A := isSucc.nestFormulae (fun i : Fin 2 ↦
    (“#0 = #((![1,0] : Fin 2 → Fin 2) i).succ” : Semisentence ℒₛₑₜ 3))
  ∃¹ ((∀¹ (G 🡒 N)) ⋏ A.lMap ι)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A call with only variable arguments is precisely the indicated
closed bound renaming. Neither the formula nor its depth is quoted. -/
theorem internalSetPredicateCall_boundIndices {n m : ℕ} (σ : Fin n → Fin m) {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetPredicateCall (ω : V) (m : V) p (fun i ↦ internalSetBvar ((σ i).val : V)) =
      internalSetClosedBoundRename σ p := by
  let v (i : Fin n) := internalSetBvar ((σ i).val : V)
  have ht (i : Fin n) : v i ∈ internalSetTerms (ω : V) (m : V) :=
    mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr
      ⟨ofNat_mem_ω _, (mem_natCast_iff_exists_fin m _).mpr ⟨σ i, rfl⟩⟩)
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω _) (ofNat_mem_ω _)
    (quoteInternalAssignment_valid v ht).2 (internalSetClosedBoundRenamingMap_mem_function σ)
    (IsInternalAssignment.empty _).2 (IsInternalAssignment.empty _).2 (subset_refl _)
      (subset_refl _)
  · intro i hi
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
    exact (quoteInternalAssignment_value v ht j).trans (internalSetClosedBoundRenamingMap_value σ
      j).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

/-- Raw interpretation of an identity-argument atom is exactly the
supplied native formula, even at nonstandard depth. -/
theorem internalSetPredicateCall_boundIdentity {n : ℕ} {p : V}
    (hp : IsInternalSetFormula (∅ : V) (n : V) p) :
    internalSetPredicateCall (ω : V) (n : V) p (fun i : Fin n ↦ internalSetBvar (i.val : V)) =
      p := by
  trans internalSetClosedBoundRename (fun i : Fin n ↦ i) p
  · exact internalSetPredicateCall_boundIndices (fun i : Fin n ↦ i) hp
  apply internalSetSubst_eq_self hp (D := (∅ : V))
  refine ⟨ofNat_mem_ω n, internalSetClosedBoundRenamingMap_mem_function id,
    (IsInternalAssignment.empty _).2, empty_subset _, ?_, fun _ h ↦ (not_mem_empty h).elim⟩
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  exact internalSetClosedBoundRenamingMap_value id j

theorem nativeSetExpansion_value_pure_closed {E : ℕ → Type} (P : {r : ℕ} → E r → V)
    (hP : ∀ {r} (z : E r), IsInternalSetFormula (∅ : V) (r : V) (P z))
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetExpansion P hP).value ((φ.lMap (Language.toSetWithRelations E)) : Semiproposition _
      n) =
      quoteSetSemisentence φ := by
  change (nativeSetExpansion P hP).value (Rewriting.emb (φ.lMap _)) = _
  rw [← Semiformula.lMap_emb, nativeSetExpansion_value_lMap]
  induction n with
  | zero => exact quoteFormula_coe_sentence φ
  | succ n ih =>
    have h := ih (∀¹ φ)
    change quoteFormula setFuncCode setRelCode (natCode (V := V)) (Rew.emb ▹ (∀¹ φ)) =
      internalSetAll (quoteSetSemisentence φ) at h
    rw [Rewriting.app_all, Rew.q_emb] at h
    exact (kpair_iff.mp h).2

/-- Literal code equality with the independently compiled successor
numeral. The unused binary slots and the new unary slot are independent. -/
theorem rankMarker_value_canonicalNumeralSucc {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    (nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)).value
      (rankMarkerCanonicalNumeralSucc : Semiproposition L 1) = internalSetSuccName name := by
  let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
  let G := internalSetClosedGraphGuard (n := 1) (m := 2) ![0]
  let N : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) ![#0]
  let σ : Fin 2 → Fin 2 := ![1, 0]
  let A := isSucc.nestFormulae (fun i : Fin 2 ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ 3))
  change I.value (Rew.emb ▹ (∃¹ ((∀¹ (G.lMap ι 🡒 N)) ⋏ A.lMap ι))) = _
  rw [Rewriting.app_exs, Rew.q_emb, LogicalConnective.HomClass.map_and, Rewriting.app_all,
    Rew.q_emb,
    LogicalConnective.HomClass.map_imply]
  change internalSetExs (internalSetAnd (internalSetAll (internalSetOr (I.value (∼_)) (I.value
    _))) (I.value _)) = _
  rw [I.value_neg]
  have hg := nativeSetExpansion_value_pure_closed (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) G
  have ha := nativeSetExpansion_value_pure_closed (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) A
  change I.value (Rew.emb ▹ G.lMap ι) = _ at hg
  change I.value (Rew.emb ▹ A.lMap ι) = _ at ha
  rw [hg, ha]
  have hN : I.value (Rew.emb ▹ N) = internalSetClosedBoundRename (fun i : Fin 1 ↦
    i.addCast 2) name := by
    change internalSetPredicateCall (ω : V) _ name _ = _
    convert internalSetPredicateCall_boundIndices (fun i : Fin 1 ↦ i.addCast 2) hn using 2
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hN, ← internalSetClosedGraphCall_quote (V := V) σ isSucc]
  unfold internalSetSuccName internalSetClosedGraphCall
  rw [show ((1 : ℕ) : V) = succ (0 : V) from rfl, internalSetAllClosure_succ_commute _ zero_mem_ω,
    internalSetAllClosure_zero]
  rfl

section Comparison
variable [s : Tarski.Structure L V] [Tarski.Structure.Eq L V]
variable (hr : s.lMap ι = standardStructure V)
include hr

omit [Tarski.Structure.Eq L V] in
theorem eval_canonicalRankMarkerSucc (e : Fin 1 → V) :
    Semiformula.Eval (s := s) e Empty.elim rankMarkerCanonicalNumeralSucc ↔
      Semiformula.Eval (s := s) e Empty.elim rankMarkerNumeralSucc := by
  let N := fun x : V ↦ s.rel (.inr (.inr ⟨rfl⟩)) ![x]
  let : L-predicate[V] N via rankMarkerNumeral := ⟨fun _ ↦ by
    change s.rel _ _ ↔ s.rel _ _
    exact (congrArg (s.rel _) (Matrix.fun_eq_vec_one _)).to_iff⟩
  have hg (u : Fin 3 → V) : V ⊧/u (internalSetClosedGraphGuard (n := 1) (m := 2) ![0]) ↔ u 0 =
    u 1 := by
    simp [internalSetClosedGraphGuard, Matrix.conj]
    rfl
  let σ : Fin 2 → Fin 2 := ![1, 0]
  have hs (v : Fin 2 → V) : V ⊧/v isSucc ↔ v 0 = succ (v 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm, fun h x ↦
      h ▸ mem_succ_iff⟩
  have hA (v : Fin 2 → V) :
      V ⊧/v (isSucc.nestFormulae (fun i : Fin 2 ↦ (“#0 = #(σ i).succ” : Semisentence ℒₛₑₜ 3))) ↔
        v 1 = succ (v 0) := by
    rw [Semiformula.eval_nestFormulae_of_eq ![v 1, v 0] (by simp [σ, Fin.forall_fin_succ])]
    exact hs _
  simp [rankMarkerCanonicalNumeralSucc, rankMarkerNumeralSucc, eval_lMap_eq_standard hr, hg, hA,
    hs, N, σ]

end Comparison

theorem expandedZF_proves_rankMarkerCorrectedConclusion :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢
      rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc 🡒
      rankMarkerAgree rankMarkerFollowing rankMarkerCanonicalNumeralSucc := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simp [models_iff, rankMarkerAgree, eval_canonicalRankMarkerSucc hr]

/-- Interpreting the direct application of a semisentence commutes with
arbitrary native predicate assignment; in particular it only depends on
the fully interpreted code of the applied semisentence. -/
theorem NativeSetRelationAssignment.value_closed_application {K : Language} [K.Relational]
    (I : NativeSetRelationAssignment K V) {k m : ℕ} (P : Semisentence K k)
    (v : Fin k → ClosedSemiterm K m) :
    I.value ((P ⇜ v : Semisentence K m) : Semiproposition K m) =
      internalSetPredicateCall (ω : V) (m : V) (I.value (P : Semiproposition K k))
        (fun i ↦ quoteTerm setFuncCode natCode (setVariableTerm (Rew.emb (v i) :
          SyntacticSemiterm K m))) := by
  rw [Rewriting.emb_subst_eq_subst_emb]
  exact I.value_operator P (fun i ↦ Rew.emb (v i))

theorem value_rankMarkerAgree_congr (I J : NativeSetRelationAssignment L V)
    (R R' : Semisentence L 2) (N N' : Semisentence L 1)
    (hR : I.value (R : Semiproposition L 2) = J.value (R' : Semiproposition L 2))
    (hN : I.value (N : Semiproposition L 1) = J.value (N' : Semiproposition L 1)) :
    I.value (rankMarkerAgree R N : Proposition L) =
      J.value (rankMarkerAgree R' N' : Proposition L) := by
  let b : Fin 2 → ClosedSemiterm L 2 := ![#1, #0]
  let u : Fin 1 → ClosedSemiterm L 2 := ![#0]
  have hB : I.value ((R ⇜ b : Semisentence L 2) : Semiproposition L 2) =
      J.value ((R' ⇜ b : Semisentence L 2) : Semiproposition L 2) := by
    rw [I.value_closed_application, J.value_closed_application, hR]
  have hU : I.value ((N ⇜ u : Semisentence L 2) : Semiproposition L 2) =
      J.value ((N' ⇜ u : Semisentence L 2) : Semiproposition L 2) := by
    rw [I.value_closed_application, J.value_closed_application, hN]
  change I.value (Rew.emb ▹ (∀¹ (∀¹ ((∼(R ⇜ b) ⋎ (N ⇜ u)) ⋏ (∼(N ⇜ u) ⋎ (R ⇜ b)))))) =
    J.value (Rew.emb ▹ (∀¹ (∀¹ ((∼(R' ⇜ b) ⋎ (N' ⇜ u)) ⋏ (∼(N' ⇜ u) ⋎ (R' ⇜ b))))))
  simp only [Rewriting.app_all, Rew.q_emb, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg]
  change internalSetAll (internalSetAll (internalSetAnd (internalSetOr (I.value (∼_)) (I.value _))
    (internalSetOr (I.value (∼_)) (I.value _)))) =
    internalSetAll (internalSetAll (internalSetAnd (internalSetOr (J.value (∼_)) (J.value _))
    (internalSetOr (J.value (∼_)) (J.value _))))
  rw [I.value_neg, I.value_neg, J.value_neg, J.value_neg, hB, hU]

/-- Consume the exact conclusion of nativeRankMarkerCongruence. The
result has the unchanged agreement template, the next marker in the
first binary slot, and the actual independently generated successor name
in the unary slot. No typing or depth condition is imposed on their ranks. -/
theorem nativeRankMarkerCanonicalSucc {prev next name : V}
    (hp : IsInternalSetFormula (∅ : V) (2 : V) prev)
    (hq : IsInternalSetFormula (∅ : V) (2 : V) next)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) name) :
    let I := nativeSetExpansion (rankMarkerBodies prev next name) (rankMarkerBodies_typed hp hq hn)
    let J := nativeSetExpansion (rankMarkerBodies next next (internalSetSuccName name))
      (rankMarkerBodies_typed hq hq hn.succName)
    InternalSetZFProvable (I.value (rankMarkerAgree rankMarkerFollowing rankMarkerNumeralSucc :
      Proposition L)) →
      InternalSetZFProvable (J.value (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral :
        Proposition L)) := by
  intro I J h
  have hi := expandedSetZFTheory_replay (rankMarkerBodies prev next name)
    (rankMarkerBodies_typed hp hq hn) expandedZF_proves_rankMarkerCorrectedConclusion
  change InternalSetZFProvable (I.value ((rankMarkerAgree rankMarkerFollowing
    rankMarkerNumeralSucc 🡒
    rankMarkerAgree rankMarkerFollowing rankMarkerCanonicalNumeralSucc : Sentence L) :
      Proposition L)) at hi
  rw [I.value_sentence_imp] at hi
  have hN : J.value (rankMarkerNumeral : Semiproposition L 1) = internalSetSuccName name := by
    change internalSetPredicateCall (ω : V) _ (internalSetSuccName name) _ = _
    convert internalSetPredicateCall_boundIdentity hn.succName using 2
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  have hCode := value_rankMarkerAgree_congr I J rankMarkerFollowing rankMarkerPrevious
    rankMarkerCanonicalNumeralSucc rankMarkerNumeral rfl ((rankMarker_value_canonicalNumeralSucc
      hp hq hn).trans hN.symm)
  exact hCode ▸ hi.modusPonens h

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedContext -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

/-- Closing a matrix and then interpreting it is literally native closure
of the interpreted matrix. The assigned predicates may be nonstandard. -/
theorem value_semisentence_allClosure {n : ℕ} (φ : Semisentence L n) :
    I.value ((∀¹* φ : Sentence L) : Proposition L) =
      internalSetAllClosure (I.value (φ : Semiproposition L n)) (n : V) := by
  induction n with
  | zero => exact (internalSetAllClosure_zero _).symm
  | succ n ih =>
    rw [allClosure_succ, ih, num_succ_def, internalSetAllClosure_succ_commute _ (ofNat_mem_ω n)]
    apply congrArg (fun x ↦ internalSetAllClosure x (n : V))
    change I.value (Rew.emb ▹ (∀¹ φ)) = _
    rw [Rewriting.app_all, Rew.q_emb]
    rfl

/-- The actual native substitution of a tuple of open terms into an
interpreted external matrix. Its free labels need not be external numerals. -/
noncomputable def ruleInstance {n : ℕ} (b : V) (φ : Semisentence L n) : V :=
  internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap (I.value (φ : Semiproposition L n))

theorem ruleInstance_open {n : ℕ} {b : V} (φ : Semisentence L n)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    IsInternalSetOpenFormula (I.ruleInstance b φ) :=
  (I.value_formula _).subst zero_mem_ω hb internalSetFreeIdentityMap_mem_function

theorem ruleInstance_imp {n : ℕ} (b : V) (φ ψ : Semisentence L n) :
    I.ruleInstance b (φ 🡒 ψ) = internalSetImp (I.ruleInstance b φ) (I.ruleInstance b ψ) := by
  have h : I.value ((φ 🡒 ψ : Semisentence L n) : Semiproposition L n) =
      internalSetImp (I.value (φ : Semiproposition L n)) (I.value (ψ : Semiproposition L n)) := by
    change I.value (Rew.emb ▹ (∼φ ⋎ ψ)) = _
    simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg]
    exact congrArg₂ internalSetOr (I.value_neg _) rfl
  unfold ruleInstance
  rw [h]
  change internalSetSubstAt _ _ _ _ (0 : V) (internalSetOr (internalSetNeg _) _) = _
  rw [internalSetSubstAt_or zero_mem_ω, internalSetSubstAt_neg (I.value_formula _) zero_mem_ω]
  rfl

theorem ruleInstance_and {n : ℕ} (b : V) (φ ψ : Semisentence L n) :
    I.ruleInstance b (φ ⋏ ψ) = internalSetAnd (I.ruleInstance b φ) (I.ruleInstance b ψ) :=
  internalSetSubstAt_and zero_mem_ω

/-- Apply a proved universally closed schematic matrix, preserving its
entire side context and accepting any native tuple of open terms. -/
theorem apply_ruleInstance {T Γ b : V} {n : ℕ} (φ : Semisentence L n)
    (h : InternalSetTaitProvable T (insert (I.value ((∀¹* φ : Sentence L) : Proposition L)) Γ))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V)) :
    InternalSetTaitProvable T (insert (I.ruleInstance b φ) Γ) := by
  rw [I.value_semisentence_allClosure φ] at h
  exact h.allClosure_elim_terms (I.value_formula _) hb

end NativeSetRelationAssignment

/-- Two actual signed Tait derivations in a common one-sided context.
This is the input layout of the existing native congruence rules. -/
structure InternalSetSignedEquivalenceIn (T Γ p q : V) : Prop where
  forward : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ))
  backward : InternalSetTaitProvable T (insert (internalSetNeg q) (insert p Γ))

namespace InternalSetSignedEquivalenceIn
variable {T Γ p q r s : V}

theorem symm (h : InternalSetSignedEquivalenceIn T Γ p q) : InternalSetSignedEquivalenceIn T Γ q
  p :=
  ⟨h.backward, h.forward⟩

private theorem signed_cut
    (left : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)))
    (right : InternalSetTaitProvable T (insert (internalSetNeg q) (insert r Γ))) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert r Γ)) := by
  have hΓ : IsInternalSetSequent Γ := left.sequent.subset (by intro x hx; simp [hx])
  have hp := left.sequent.2 (internalSetNeg p) (by simp)
  have hq := left.sequent.2 q (by simp)
  have hr := right.sequent.2 r (by simp)
  let Δ := insert (internalSetNeg p) (insert r Γ)
  have hΔ : IsInternalSetSequent Δ := (hΓ.insert hr).insert hp
  have h₁ : InternalSetTaitProvable T (insert q Δ) := left.weaken (hΔ.insert hq) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp [Δ]
    · rcases mem_insert.mp hx with rfl | hx
      · simp
      · simp [Δ, hx])
  have h₂ : InternalSetTaitProvable T (insert (internalSetNeg q) Δ) :=
    right.weaken (hΔ.insert hq.neg) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · rcases mem_insert.mp hx with rfl | hx
      · simp [Δ]
      · simp [Δ, hx])
  exact h₁.cut h₂ hΔ hq

theorem trans (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T
  Γ q r) :
    InternalSetSignedEquivalenceIn T Γ p r := ⟨signed_cut h.forward h'.forward,
      signed_cut h'.backward h.backward⟩

theorem conj (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T
  Γ r s) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAnd p r) (internalSetAnd q s) :=
  ⟨h.forward.and_congr_context h'.forward, h.backward.and_congr_context h'.backward⟩

theorem disj (h : InternalSetSignedEquivalenceIn T Γ p q) (h' : InternalSetSignedEquivalenceIn T
  Γ r s) :
    InternalSetSignedEquivalenceIn T Γ (internalSetOr p r) (internalSetOr q s) :=
  ⟨h.forward.or_congr_context h'.forward, h.backward.or_congr_context h'.backward⟩

theorem neg (h : InternalSetSignedEquivalenceIn T Γ p q) :
    InternalSetSignedEquivalenceIn T Γ (internalSetNeg p) (internalSetNeg q) := by
  have hp := h.backward.sequent.2 p (by simp)
  have hq := h.forward.sequent.2 q (by simp)
  have swap (a b : V) : insert a (insert b Γ) = insert b (insert a Γ) :=
    by ext x; simp [or_left_comm]
  constructor
  · rw [internalSetNeg_neg hp, swap]
    exact h.backward
  · rw [internalSetNeg_neg hq, swap]
    exact h.forward

end InternalSetSignedEquivalenceIn

namespace SetSatisfactionNode

/-- GOOD and the constructor guard are needed only as contextual proofs;
neither is required to be a theorem on its own. This gives native
derivations of *both* implications in Γ, on the supplied open terms. -/
theorem rankTagged_context_implications (k : SetSatisfactionNode) {R Γ b : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ)) :
    let I := nativeSetPredicateExpansion hR
    let S := I.ruleInstance b rankTaggedSource
    let D := I.ruleInstance b k.rankTaggedReduct
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetImp S D) Γ) ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetImp D S) Γ) := by
  let I := nativeSetPredicateExpansion hR
  have hΓ : IsInternalSetSequent Γ := good.sequent.subset (by intro x hx; simp [hx])
  have h := k.nativeZFProvable_rankTaggedClause_imp hR
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have hRule := hc.modusPonens_context good
  rw [schematicPredicateStep_eq _ hR] at hRule
  let φ := k.rankTaggedGuard 🡒 ((rankTaggedSource 🡒 k.rankTaggedReduct) ⋏ (k.rankTaggedReduct 🡒
    rankTaggedSource))
  have hMat := I.apply_ruleInstance φ hRule hb
  dsimp only [φ] at hMat
  rw [I.ruleInstance_imp, I.ruleInstance_and, I.ruleInstance_imp, I.ruleInstance_imp] at hMat
  have heq := hMat.modusPonens_context hg
  exact ⟨heq.and_elim_left_context, heq.and_elim_right_context⟩

/-- The guarded node is interchangeable with its actual Tarski reduct
under the same side assumptions, even in signed constructor transports. -/
theorem rankTagged_signed_equiv (k : SetSatisfactionNode) {R Γ b : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance b rankTaggedSource)
      ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedReduct) := by
  have h := k.rankTagged_context_implications hR hb good hg
  exact ⟨h.1.imp_expand_context ((nativeSetPredicateExpansion hR).ruleInstance_open _ hb),
    h.2.imp_expand_context ((nativeSetPredicateExpansion hR).ruleInstance_open _ hb)⟩

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedSchemas -/

namespace FFL.FirstOrder.SetTheory
section
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
local notation "lift₄" => expandedPureSetFormula (Language.SingleSetRelation 4)

def rankTaggedSchemaUnary : Semisentence S₄ 3 :=
  let T := lift₄ (quoteNativeTuple.dfn 1)
  “ε x p. ∃ v, !T v x ∧ !rankTaggedTruth ε v p”

def rankTaggedSchemaBinary : Semisentence S₄ 4 :=
  let T := lift₄ (quoteNativeTuple.dfn 2)
  “ε x y p. ∃ v, !T v x y ∧ !rankTaggedTruth ε v p”

/-- Both schemas refer directly to the rank and the truth relation of
the same program, at the same free environment. Even a partial functional
relation suffices for the range assertion. -/
def constructibleRankTaggedSchemas : Sentence S₄ :=
  let C := lift₄ isConstructibleFormula
  let env := lift₄ nativeSchemaEnvironmentFormula
  let unary := lift₄ (nativeSchemaBodyFormula 1)
  let binary := lift₄ (nativeSchemaBodyFormula 2)
  let below := lift₄ rankTaggedBelow
  “∀ ε a, !rankTaggedRank ε a → !env ε → ∀ X, !C X →
    ((∀ p, !unary p → !below p a →
      ∃ Y, !C Y ∧ ∀ z, z ∈ Y ↔ (z ∈ X ∧ !rankTaggedSchemaUnary ε z p)) ∧
     (∀ p, !binary p → !below p a →
       (∀ x ∈ X, ∀ y z, !C y → !C z → !rankTaggedSchemaBinary ε x y p →
         !rankTaggedSchemaBinary ε x z p → y = z) →
       ∃ Y, !C Y ∧ ∀ y, y ∈ Y ↔ (!C y ∧ ∃ x ∈ X, !rankTaggedSchemaBinary ε x y p)))”

variable {M : Type*} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def NativeRankTaggedSchemas (P : (Fin 4 → M) → Prop) : Prop :=
  ∀ ε a : M, P ![1, ε, a, a] → ε ∈ range ε ^ (ω : M) → (∀ z ∈ range ε, IsConstructible z) →
    ∀ X : M, IsConstructible X →
      (∀ p : M, IsInternalSetFormula (ω : M) (1 : M) p → rank p ∈ a →
        ∃ Y : M, IsConstructible Y ∧ ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ![0, ε, quoteNativeTuple ![z], p]) ∧
      (∀ p : M, IsInternalSetFormula (ω : M) (2 : M) p → rank p ∈ a →
        (∀ x ∈ X, ∀ y z : M, IsConstructible y → IsConstructible z →
          P ![0, ε, quoteNativeTuple ![x, y], p] → P ![0, ε, quoteNativeTuple ![x, z], p] → y = z) →
        ∃ Y : M, IsConstructible Y ∧ ∀ y : M, y ∈ Y ↔ IsConstructible y ∧
          ∃ x ∈ X, P ![0, ε, quoteNativeTuple ![x, y], p])

theorem eval_constructibleRankTaggedSchemas [s : Tarski.Structure S₄ M] [Tarski.Structure.Eq S₄ M]
  [Tarski.Structure.Mem S₄ M]
    (hr : s.lMap ι = standardStructure M) :
    Semiformula.Eval (s := s) ![] Empty.elim constructibleRankTaggedSchemas ↔
      NativeRankTaggedSchemas (s.rel (Language.singleSetRelationSymbol 4)) := by
  let : Fact (s.lMap ι = standardStructure M) := ⟨hr⟩
  let := rankTaggedTruth_defined s hr
  let := rankTaggedRank_defined s hr
  let P := s.rel (Language.singleSetRelationSymbol 4)
  let : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  let : ℒₛₑₜ-relation[M] (fun p a ↦ rank p ∈ a) via rankTaggedBelow :=
    ⟨fun e ↦ by simp [rankTaggedBelow]⟩
  let : S₄-relation₃[M] (fun ε x p ↦ P ![0, ε, quoteNativeTuple ![x],
    p]) via rankTaggedSchemaUnary :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 1) = ![e 1] := Matrix.fun_eq_vec_one _
      simp [rankTaggedSchemaUnary, P, h]⟩
  let : S₄-relation₄[M] (fun ε x y p ↦ P ![0, ε, quoteNativeTuple ![x, y],
    p]) via rankTaggedSchemaBinary :=
    ⟨fun e ↦ by simp [rankTaggedSchemaBinary, P]⟩
  simp [constructibleRankTaggedSchemas, NativeRankTaggedSchemas, P]

theorem NativeRankTaggedGood.schemas [s : Tarski.Structure S₄ M] [Tarski.Structure.Eq S₄ M]
    [Tarski.Structure.Mem S₄ M]
    [M↓[S₄] ⊧* (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory]
    (hr : s.lMap ι =
      standardStructure M) (hg : NativeRankTaggedGood (s.rel (Language.singleSetRelationSymbol
        4))) :
    NativeRankTaggedSchemas (s.rel (Language.singleSetRelationSymbol 4)) := by
  let P := s.rel (Language.singleSetRelationSymbol 4)
  let T (ε v p : M) := P ![0, ε, v, p]
  let : S₄-relation₃[M] T := (rankTaggedTruth_defined s hr).to_definable
  intro ε a ha hε hεL X hX
  obtain ⟨ho, hC⟩ := (hg ε).2 a ha
  have hR : S₄-relation[M] (T ε) :=
    Language.DefinableRel₃.comp (P := T) (.const ε) (.projection 0) (.projection 1)
  let D := cumulativeHierarchy a
  have hD : IsTransitive D := cumulativeHierarchy_isTransitive ho
  have hL := hC.constructibleFragmentLaws ho
  exact ⟨fun p hp hpRank ↦
    expandedSetZF_fragment_separation hr (T ε) hR D hD hL hX hε hεL hp
      ((mem_cumulativeHierarchy_iff_rank_lt ho).mpr hpRank),
    fun p hp hpRank hu ↦
      expandedSetZF_fragment_range hr (T ε) hR D hD hL hX hε hεL hp
        ((mem_cumulativeHierarchy_iff_rank_lt ho).mpr hpRank) hu⟩

/-- A coherent rank-tagged program proves both schemas through the rank
it actually names. No rank or environment is supplied by an external choice. -/
theorem expandedZF_proves_constructibleRankTaggedSchemas :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedGood 🡒 constructibleRankTaggedSchemas := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simpa only [Semantics.Imp.models_imply, models_iff,
    eval_constructibleRankTaggedGood s hr, eval_constructibleRankTaggedSchemas hr] using
    NativeRankTaggedGood.schemas hr

end
end FFL.FirstOrder.SetTheory
