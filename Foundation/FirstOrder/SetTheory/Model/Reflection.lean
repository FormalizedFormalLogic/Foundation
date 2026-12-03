module

public import Foundation.FirstOrder.SetTheory.Cardinal.Power
public import Foundation.FirstOrder.SetTheory.Club.SmallSubset
public import Foundation.FirstOrder.SetTheory.Club.Splitting
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Reflection Principle and Witness-Closed Hulls

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### FiniteAssignmentCapture -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Enlarging the carrier preserves every native finite assignment. -/
theorem internalFiniteAssignments_mono {A B : V} (hAB : A ⊆ B) :
    internalFiniteAssignments A ⊆ internalFiniteAssignments B := by
  intro t ht
  have hv := mem_internalFiniteAssignments_iff.mp ht
  exact mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1,mem_function_of_mem_function_of_subset hv.2 hAB⟩


/-- The range of an internally finite assignment is internally finite;
no external standardness of its length is assumed. -/
theorem IsInternalAssignment.finite_range {A n t : V}
    (ht : IsInternalAssignment A n t) : IsFinite (range t) := by
  have he : image t n = range t := by
    ext y
    simp only [mem_image_iff,mem_range_iff]
    exact ⟨fun ⟨i,_hi,hiy⟩ ↦ ⟨i,hiy⟩,
      fun ⟨i,hiy⟩ ↦ ⟨i,(mem_of_mem_functions ht.2 hiy).1,hiy⟩⟩
  rw [← he]
  exact (IsFinite.of_mem_ω ht.1).image_of_mem_function ht.2 (subset_refl n)

/-- Every native finite assignment over a nonempty directed union is
already an assignment over one member of the family. This is the
choice-free compactness needed by all finite-parameter hull arguments. -/
theorem IsInclusionDirected.captures_internalFiniteAssignment {D t : V}
    (hD : IsInclusionDirected D) (ht : t ∈ internalFiniteAssignments (⋃ˢ D)) :
    ∃ B ∈ D, t ∈ internalFiniteAssignments B := by
  have hv := mem_internalFiniteAssignments_iff.mp ht
  obtain ⟨B,hB,hRange⟩ := hD.captures_finite hv.finite_range
    (range_subset_of_mem_function hv.2)
  have := hv.isFunction
  exact ⟨B,hB,mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1,mem_function_of_mem_function_of_subset (IsFunction.mem_function t) hRange⟩⟩
end
end FFL.FirstOrder.SetTheory

/-! ### FormulaReflectionCriterion -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V]

/-- Evaluation of one fixed external formula with its quantifiers restricted
to a class. This is recursion on external syntax, not an ambient truth
predicate for arbitrary internal formula codes. -/
def evalInClass (U : V → Prop) : {n : ℕ} →
    (Fin n → V) → Semisentence ℒₛₑₜ n → Prop
  | _, _, ⊤ => True
  | _, _, ⊥ => False
  | _, e, .rel r v => V ⊧/ e (.rel r v)
  | _, e, .nrel r v => V ⊧/ e (.nrel r v)
  | _, e, φ ⋏ ψ => evalInClass U e φ ∧ evalInClass U e ψ
  | _, e, φ ⋎ ψ => evalInClass U e φ ∨ evalInClass U e ψ
  | _, e, ∀¹ φ => ∀ x, U x → evalInClass U (x :> e) φ
  | _, e, ∃¹ φ => ∃ x, U x ∧ evalInClass U (x :> e) φ

omit [SetStructure V] in
private theorem reflection_tuple_eta {n : ℕ} (e : Fin (n + 1) → V) :
    e 0 :> (fun i : Fin n ↦ e i.succ) = e := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Class evaluation is definable for each fixed formula whenever the
class is definable. Parameters in a definition of the class are allowed. -/
theorem evalInClass_definable (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    Language.Definable ℒₛₑₜ (fun e : Fin n → V ↦ evalInClass U e φ) := by
  have := hU
  induction φ with
  | verum => exact Language.Definable.const True
  | falsum => exact Language.Definable.const False
  | rel r v =>
    exact (show Defined (fun e ↦ V ⊧/ e (.rel r v)) (.rel r v) from
      ⟨fun _ ↦ Iff.rfl⟩).to_definable
  | nrel r v =>
    exact (show Defined (fun e ↦ V ⊧/ e (.nrel r v)) (.nrel r v) from
      ⟨fun _ ↦ Iff.rfl⟩).to_definable
  | and φ ψ ihφ ihψ => exact ihφ.and ihψ
  | or φ ψ ihφ ihψ => exact ihφ.or ihψ
  | all φ ih =>
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 0)
    · simpa only [reflection_tuple_eta] using ih
  | exs φ ih =>
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinablePred.comp (Language.DefinableFunction.projection 0)
    · simpa only [reflection_tuple_eta] using ih

theorem evalInClass_univ {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    evalInClass (fun _ : V ↦ True) e φ ↔ V ⊧/e φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ ψ ihφ ihψ =>
    change (evalInClass (fun _ : V ↦ True) e φ ∧ evalInClass (fun _ : V ↦ True) e ψ) ↔
      (V ⊧/e φ ∧ V ⊧/e ψ)
    exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    change (evalInClass (fun _ : V ↦ True) e φ ∨ evalInClass (fun _ : V ↦ True) e ψ) ↔
      (V ⊧/e φ ∨ V ⊧/e ψ)
    exact or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x : V, True → evalInClass (fun _ : V ↦ True) (x :> e) φ) ↔ ∀ x : V, V ⊧/(x :> e) φ
    simpa only [true_implies] using forall_congr' (fun x ↦ ih (x :> e))
  | exs φ ih =>
    change (∃ x : V, True ∧ evalInClass (fun _ : V ↦ True) (x :> e) φ) ↔ ∃ x : V, V ⊧/(x :> e) φ
    simpa only [true_and] using exists_congr (fun x ↦ ih (x :> e))

private theorem reflection_term_relativize {n : ℕ} (A : V) (e : Fin n → V)
    (t : Semiterm ℒₛₑₜ Empty n) :
    Semiterm.val e (setRelativizedAssignment A Empty.elim)
      (Rew.rewriteMap some t) = Semiterm.val e Empty.elim t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

/-- Class evaluation specializes to the established set relativization,
including empty carriers and parameter tuples not lying in the carrier. -/
theorem evalInClass_mem_iff_evalInSet {n : ℕ} (A : V)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) :
    evalInClass (fun x ↦ x ∈ A) e φ ↔ evalInSet A e Empty.elim φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    unfold evalInClass evalInSet
    simp only [Semiformula.relativizeToSet, Semiformula.eval_rel]
    have hVec : (Semiterm.val e (setRelativizedAssignment A Empty.elim) ∘
        fun i ↦ Rew.rewriteMap some (v i)) = (Semiterm.val e Empty.elim ∘ v) := by
      funext i
      exact reflection_term_relativize A e (v i)
    rw [hVec]
  | nrel r v =>
    unfold evalInClass evalInSet
    simp only [Semiformula.relativizeToSet, Semiformula.eval_nrel]
    have hVec : (Semiterm.val e (setRelativizedAssignment A Empty.elim) ∘
        fun i ↦ Rew.rewriteMap some (v i)) = (Semiterm.val e Empty.elim ∘ v) := by
      funext i
      exact reflection_term_relativize A e (v i)
    rw [hVec]
  | and φ ψ ihφ ihψ =>
    change (evalInClass (fun x ↦ x ∈ A) e φ ∧ evalInClass (fun x ↦ x ∈ A) e ψ) ↔
      (evalInSet A e Empty.elim φ ∧ evalInSet A e Empty.elim ψ)
    exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    change (evalInClass (fun x ↦ x ∈ A) e φ ∨ evalInClass (fun x ↦ x ∈ A) e ψ) ↔
      (evalInSet A e Empty.elim φ ∨ evalInSet A e Empty.elim ψ)
    exact or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x, x ∈ A → evalInClass (fun x ↦ x ∈ A) (x :> e) φ) ↔ _
    simp only [evalInSet, Semiformula.relativizeToSet, Semiformula.eval_ball]
    exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ ih (x :> e)))
  | exs φ ih =>
    change (∃ x, x ∈ A ∧ evalInClass (fun x ↦ x ∈ A) (x :> e) φ) ↔ _
    simp only [evalInSet, Semiformula.relativizeToSet, Semiformula.eval_bexs]
    exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ ih (x :> e)))

/-- A quantifier body and whether it asks for a witness or a counterexample.
Universal quantifiers must contribute counterexample requirements. -/
structure FormulaWitnessRule where
  arity : ℕ
  body : Semisentence ℒₛₑₜ (arity + 1)
  positive : Bool

/-- The finite collection of witness requirements for all subformulas. -/
def formulaWitnessRules : {n : ℕ} → Semisentence ℒₛₑₜ n → List FormulaWitnessRule
  | _, ⊤ => []
  | _, ⊥ => []
  | _, .rel _ _ => []
  | _, .nrel _ _ => []
  | _, φ ⋏ ψ => formulaWitnessRules φ ++ formulaWitnessRules ψ
  | _, φ ⋎ ψ => formulaWitnessRules φ ++ formulaWitnessRules ψ
  | n, ∀¹ φ => ⟨n, φ, false⟩ :: formulaWitnessRules φ
  | n, ∃¹ φ => ⟨n, φ, true⟩ :: formulaWitnessRules φ

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One rule, read from a native finite assignment of parameter values.
The witness is required to be in the ambient class being reflected. -/
def FormulaWitnessRule.Holds (r : FormulaWitnessRule) (U : V → Prop) (t w : V) : Prop :=
  U w ∧ if r.positive then
    evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body
  else ¬evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body

theorem FormulaWitnessRule.holds_definable (r : FormulaWitnessRule)
    (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U) :
    ℒₛₑₜ-relation[V] (r.Holds U) := by
  have := hU
  have hBody : ℒₛₑₜ-relation[V] (fun t w ↦
      evalInClass U (w :> fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) r.body) := by
    apply Language.Definable.substitution (evalInClass_definable U hU r.body)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 1
    · exact Language.DefinableFunction₂.comp (F := fun f x : V ↦ f ‘ x)
        (Language.DefinableFunction.projection (0 : Fin 2))
        (Language.DefinableFunction.const (L := ℒₛₑₜ) ((j : ℕ) : V))
  unfold FormulaWitnessRule.Holds
  cases r.positive <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hBody.not
  · exact (Language.DefinablePred.comp (Language.DefinableFunction.projection 1)).and hBody

/-- Finite rule indices are independent of the hull: a proper transitive
class need not contain the tags used to name its reflection requirements. -/
def formulaWitnessFamily (rs : List FormulaWitnessRule) (U : V → Prop)
    (i t w : V) : Prop :=
  ∃ j : Fin rs.length, i = ((j : ℕ) : V) ∧ (rs[j]).Holds U t w

theorem formulaWitnessFamily_definable (rs : List FormulaWitnessRule)
    (U : V → Prop) (hU : ℒₛₑₜ-predicate[V] U) :
    ℒₛₑₜ-relation₃[V] (formulaWitnessFamily rs U) := by
  unfold formulaWitnessFamily
  apply Language.Definable.fintype_exs
  intro j
  apply Language.Definable.and
  · zdef
  · have := (rs[j]).holds_definable U hU
    exact Language.DefinableRel.comp (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2)

theorem formulaWitnessFamily_at_index (rs : List FormulaWitnessRule)
    (U : V → Prop) (j : Fin rs.length) (t w : V) :
    formulaWitnessFamily rs U ((j : ℕ) : V) t w ↔ (rs[j]).Holds U t w := by
  constructor
  · rintro ⟨k, hk, hw⟩
    have hjk : j = k := Fin.ext ((SetSyntaxQuotation.natCode_eq_iff j.val k.val).mp hk)
    simpa only [← hjk] using hw
  · intro hw
    exact ⟨j, rfl, hw⟩

/-- Reflection for a fixed formula, relative to a possibly proper class. -/
def ReflectsFormulaInClass (U : V → Prop) (H : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) : Prop :=
  ∀ e : Fin n → V, (∀ i, e i ∈ H) →
    (evalInSet H e Empty.elim φ ↔ evalInClass U e φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The finite-formula Tarski--Vaught criterion. No transitivity of the
hull is needed; atomic membership and equality are induced from the ambient
universe. Counterexample closure handles universal quantifiers. -/
theorem reflectsFormulaInClass_of_witness_rules (U : V → Prop) (H : V)
    (hHU : ∀ x ∈ H, U x) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (hRules : ∀ r ∈ formulaWitnessRules φ, ∀ e : Fin r.arity → V,
      (∀ i, e i ∈ H) →
      (∃ w, U w ∧ if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body) →
      ∃ w ∈ H, if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body) :
    ReflectsFormulaInClass U H φ := by
  suffices ∀ e : Fin n → V, (∀ i, e i ∈ H) →
      (evalInClass (fun x ↦ x ∈ H) e φ ↔ evalInClass U e φ) by
    intro e he
    exact (evalInClass_mem_iff_evalInSet H φ e).symm.trans (this e he)
  induction φ with
  | verum => intro _ _; rfl
  | falsum => intro _ _; rfl
  | rel r v => intro _ _; rfl
  | nrel r v => intro _ _; rfl
  | and φ ψ ihφ ihψ =>
    intro e he
    exact and_congr (ihφ (fun r hr ↦ hRules r (List.mem_append_left _ hr)) e he)
      (ihψ (fun r hr ↦ hRules r (List.mem_append_right _ hr)) e he)
  | or φ ψ ihφ ihψ =>
    intro e he
    exact or_congr (ihφ (fun r hr ↦ hRules r (List.mem_append_left _ hr)) e he)
      (ihψ (fun r hr ↦ hRules r (List.mem_append_right _ hr)) e he)
  | @all n φ ih =>
    have ih' := ih (fun r hr ↦ hRules r (List.mem_cons_of_mem _ hr))
    intro e he
    constructor
    · intro h x hx
      by_contra hn
      obtain ⟨w, hw, hNot⟩ := hRules ⟨n, φ, false⟩ (List.mem_cons_self) e he ⟨x, hx, hn⟩
      exact hNot ((ih' (w :> e) (Fin.cases hw he)).mp (h w hw))
    · intro h x hx
      exact (ih' (x :> e) (Fin.cases hx he)).mpr (h x (hHU x hx))
  | @exs n φ ih =>
    have ih' := ih (fun r hr ↦ hRules r (List.mem_cons_of_mem _ hr))
    intro e he
    constructor
    · rintro ⟨x, hx, hφ⟩
      exact ⟨x, hHU x hx, (ih' (x :> e) (Fin.cases hx he)).mp hφ⟩
    · intro h
      obtain ⟨w, hw, hφ⟩ := hRules ⟨n, φ, true⟩ (List.mem_cons_self) e he h
      exact ⟨w, hw, (ih' (w :> e) (Fin.cases hw he)).mpr hφ⟩
end
end FFL.FirstOrder.SetTheory

/-! ### WitnessClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneous witness closure for a set-indexed family of relations.
The index need not be an element of the hull. Every parameter tuple is
an internally finite assignment over the hull. -/
def IsFamilyWitnessClosed (R : V → V → V → Prop) (I H : V) : Prop :=
  ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments H,
    (∃ w : V, R i t w) → ∃ w ∈ H, R i t w

instance IsFamilyWitnessClosed.definable (R : V → V → V → Prop)
    [hR : ℒₛₑₜ-relation₃[V] R] :
    ℒₛₑₜ-relation[V] (IsFamilyWitnessClosed R) := by
  unfold IsFamilyWitnessClosed
  zdef

/-- Witness closure for one fixed definable relation on finite tuples. -/
def IsWitnessClosed (R : V → V → Prop) (H : V) : Prop :=
  ∀ t ∈ internalFiniteAssignments H,
    (∃ w : V, R t w) → ∃ w ∈ H, R t w

instance IsWitnessClosed.definable (R : V → V → Prop)
    [hR : ℒₛₑₜ-relation[V] R] : ℒₛₑₜ-predicate[V] (IsWitnessClosed R) := by
  unfold IsWitnessClosed
  zdef


/-- A rank stage contains a witness for each realized input in D. -/
def WitnessCoverage (R : V → V → Prop) (D γ : V) : Prop :=
  ∀ t ∈ D, (∃ w : V, R t w) → ∃ w ∈ cumulativeHierarchy γ, R t w

/-- The uniquely determined least ordinal collecting all those witnesses. -/
def IsLeastWitnessBound (R : V → V → Prop) (γ D : V) : Prop :=
  IsOrdinal γ ∧ WitnessCoverage R D γ ∧
    ∀ β : V, IsOrdinal β → WitnessCoverage R D β → γ ⊆ β

theorem existsUnique_leastWitnessBound (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) : ∃! γ, IsLeastWitnessBound R γ D := by
  have := hR
  obtain ⟨γ₀, hγ₀, hCov₀⟩ := collection_rank_bound R hR D
  obtain ⟨γ, hCover, hLeast⟩ := exists_minimal
    (fun γ ↦ WitnessCoverage R D γ) (by unfold WitnessCoverage; zdef) ⟨⟨γ₀, hγ₀⟩, hCov₀⟩
  refine ⟨γ.val, ⟨γ.ordinal, hCover, fun β hβ hB ↦ hLeast ⟨β, hβ⟩ hB⟩, ?_⟩
  intro β hβ
  exact subset_antisymm (hβ.2.2 γ.val γ.ordinal hCover) (hLeast ⟨β, hβ.1⟩ hβ.2.1)

/-- The canonical collecting rank, obtained by ordinal minimization. -/
noncomputable def witnessCollectionRankBound (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) : V :=
  Classical.choose (existsUnique_leastWitnessBound R hR D)

private theorem witnessBound_spec (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (D : V) :
    IsLeastWitnessBound R (witnessCollectionRankBound R hR D) D :=
  (Classical.choose_spec (existsUnique_leastWitnessBound R hR D)).1

private instance witnessBound_definable (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) : ℒₛₑₜ-function₁[V] (witnessCollectionRankBound R hR) := by
  have hd : ℒₛₑₜ-relation[V] (IsLeastWitnessBound R) := by
    have := hR
    unfold IsLeastWitnessBound WitnessCoverage
    zdef
  apply hd.of_iff
  intro v
  change v 0 = witnessCollectionRankBound R hR (v 1) ↔ IsLeastWitnessBound R (v 0) (v 1)
  constructor
  · intro h
    rw [h]
    exact witnessBound_spec R hR (v 1)
  · intro h
    have hs := witnessBound_spec R hR (v 1)
    exact subset_antisymm (h.2.2 _ hs.1 hs.2.1) (hs.2.2 _ h.1 h.2.1)

/-- Pack an independent family index and a tuple into one collection input. -/
def familyWitnessRelation (R : V → V → V → Prop) (q w : V) : Prop :=
  R (kpair.π₁ q) (kpair.π₂ q) w

theorem familyWitnessRelation_definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) : ℒₛₑₜ-relation[V] (familyWitnessRelation R) := by
  have := hR
  unfold familyWitnessRelation
  zdef

/-- Canonical choice-free witness enlargement. Collection bounds witnesses
for every indexed finite tuple, and ordinal minimization fixes that bound
uniquely. The entire rank stage is added, not one chosen witness per tuple. -/
noncomputable def familyWitnessClosureStep (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : V :=
  X ∪ cumulativeHierarchy
    (witnessCollectionRankBound (familyWitnessRelation R) (familyWitnessRelation_definable R hR)
      (I ×ˢ internalFiniteAssignments X))

instance familyWitnessClosureStep.definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) :
    ℒₛₑₜ-function₁[V] (familyWitnessClosureStep R hR I) := by
  unfold familyWitnessClosureStep
  zdef

theorem subset_familyWitnessClosureStep (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    X ⊆ familyWitnessClosureStep R hR I X := subset_union_left _ _

theorem familyWitnessClosureStep_collects (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {i t : V}
    (hi : i ∈ I) (ht : t ∈ internalFiniteAssignments X) (hExists : ∃ w : V, R i t w) :
    ∃ w ∈ familyWitnessClosureStep R hR I X, R i t w := by
  have hSpec := witnessBound_spec (familyWitnessRelation R)
    (familyWitnessRelation_definable R hR) (I ×ˢ internalFiniteAssignments X)
  have hPair : ⟨i,t⟩ₖ ∈ I ×ˢ internalFiniteAssignments X := kpair_mem_iff.mpr ⟨hi,ht⟩
  have hReal : ∃ w : V, familyWitnessRelation R ⟨i,t⟩ₖ w := by
    simpa only [familyWitnessRelation,kpair.π₁_kpair,kpair.π₂_kpair] using hExists
  obtain ⟨w,hw,hRw⟩ := hSpec.2.1 _ hPair hReal
  exact ⟨w,mem_union_iff.mpr (.inr hw),
    by simpa only [familyWitnessRelation,kpair.π₁_kpair,kpair.π₂_kpair] using hRw⟩

/-- A canonical witness-closed hull, constructed through all native
natural stages. Its size is unrestricted; cardinal-small hulls require
a separate choice assumption and a different witness-selection bound. -/
noncomputable def familyWitnessHull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : V :=
  ⋃ˢ range (omegaClassIteration (familyWitnessClosureStep R hR I)
    (familyWitnessClosureStep.definable R hR I) X)

instance familyWitnessHull.definable (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) :
    ℒₛₑₜ-function₁[V] (familyWitnessHull R hR I) := by
  unfold familyWitnessHull
  zdef

theorem subset_familyWitnessHull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) : X ⊆ familyWitnessHull R hR I X := by
  let F := familyWitnessClosureStep R hR I
  let f := omegaClassIteration F (familyWitnessClosureStep.definable R hR I) X
  have hf := omegaClassIteration_spec F (familyWitnessClosureStep.definable R hR I) X
  have := hf.1
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← (show domain f = (ω : V) from hf.2.1)]
    exact IsFunction.mem_function f
  have h0 : f ‘ (0 : V) ∈ range f := value_mem_range hff zero_mem_ω
  intro x hx
  apply subset_sUnion_of_mem h0
  exact hf.2.2.1.symm ▸ hx

theorem familyWitnessHull_closed (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    IsFamilyWitnessClosed R I (familyWitnessHull R hR I X) := by
  let F := familyWitnessClosureStep R hR I
  let f := omegaClassIteration F (familyWitnessClosureStep.definable R hR I) X
  have hf := omegaClassIteration_spec F (familyWitnessClosureStep.definable R hR I) X
  have : IsFunction f := hf.1
  have hDomain : domain f = (ω : V) := hf.2.1
  have hFun : f ∈ (range f) ^ (ω : V) := by
    rw [← hDomain]
    exact IsFunction.mem_function f
  have hSucc : ∀ n ∈ (ω : V), f ‘ (succ n) = F (f ‘ n) := hf.2.2.2
  have hStep : ∀ n ∈ (ω : V), f ‘ n ⊆ f ‘ (succ n) := by
    intro n hn
    rw [hSucc n hn]
    exact subset_familyWitnessClosureStep R hR I (f ‘ n)
  have hInc := subsetIncreasing_omega_of_successor hFun hStep
  have hNonempty : (ω : V) ≠ ∅ := by
    intro he
    exact not_mem_empty (he ▸ zero_mem_ω)
  have hDirected := hInc.range_directed IsOrdinal.ω hNonempty
  intro i hi t ht hExists
  change t ∈ internalFiniteAssignments (⋃ˢ range f) at ht
  obtain ⟨B,hB,htB⟩ := hDirected.captures_internalFiniteAssignment ht
  obtain ⟨n,hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hFun hnB).1
  have hValue : f ‘ n = B := value_eq_of_kpair_mem hFun hnB
  have htN : t ∈ internalFiniteAssignments (f ‘ n) := hValue.symm ▸ htB
  obtain ⟨w,hw,hRw⟩ := familyWitnessClosureStep_collects R hR I (f ‘ n) hi htN hExists
  refine ⟨w,?_,hRw⟩
  change w ∈ ⋃ˢ range f
  apply subset_sUnion_of_mem (value_mem_range hFun (ω_succ_closed hn))
  rw [hSucc n hn]
  exact hw

/-- Choice-free simultaneous witness hulls for any native set of
indices. No index is required to belong to the resulting hull. -/
theorem exists_family_witness_closed_hull (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    ∃ H : V, X ⊆ H ∧ IsFamilyWitnessClosed R I H :=
  ⟨familyWitnessHull R hR I X,subset_familyWitnessHull R hR I X,
    familyWitnessHull_closed R hR I X⟩

theorem exists_witnessClosed_superset (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsWitnessClosed R H := by
  let S : V → V → V → Prop := fun _ t w ↦ R t w
  have hS : ℒₛₑₜ-relation₃[V] S := by
    have := hR
    unfold S
    zdef
  obtain ⟨H,hXH,hClosed⟩ := exists_family_witness_closed_hull S hS ({∅} : V) X
  exact ⟨H,hXH,fun t ht hExists ↦ hClosed ∅ (by simp) t ht hExists⟩
end
end FFL.FirstOrder.SetTheory

/-! ### ContinuousTransitiveWitnessClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An ordinal-indexed continuous increasing chain of transitive sets.
No successor power-set bound is needed for witness closure. -/
structure IsContinuousTransitiveChain (F : V → V) : Prop where
  transitive : ∀ α, IsOrdinal α → IsTransitive (F α)
  mono : ∀ α β, IsOrdinal α → IsOrdinal β → α ⊆ β → F α ⊆ F β
  mem_limit : ∀ δ, IsLimitOrdinal δ → ∀ x,
    x ∈ F δ ↔ ∃ α ∈ δ, x ∈ F α

/-- The definable class union of the stages, not a purported set of all stages. -/
def ordinalChainUnion (F : V → V) (x : V) : Prop :=
  ∃ α, IsOrdinal α ∧ x ∈ F α

instance ordinalChainUnion.definable (F : V → V) [hF : ℒₛₑₜ-function₁[V] F] :
    ℒₛₑₜ-predicate[V] (ordinalChainUnion F) := by
  unfold ordinalChainUnion
  zdef

theorem IsContinuousTransitiveChain.transitive_union {F : V → V}
    (hF : IsContinuousTransitiveChain F) : IsTransitiveClass (ordinalChainUnion F) := by
  rintro x ⟨α, hα, hx⟩ y hy
  exact ⟨α, hα, (hF.transitive α hα).transitive x hx y hy⟩

theorem IsContinuousTransitiveChain.subset_union {F : V → V}
    (_hF : IsContinuousTransitiveChain F) {α : V} (hα : IsOrdinal α) :
    ∀ x ∈ F α, ordinalChainUnion F x := fun _ hx ↦ ⟨α, hα, hx⟩


/-- A set of members of the class union is uniformly bounded in a stage.
Replacement collects uniquely least stage indices; no witnesses are chosen. -/
theorem IsContinuousTransitiveChain.exists_stage_of_subset_union {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F) {X : V}
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ α, IsOrdinal α ∧ X ⊆ F α := by
  have := hDef
  let P : V → V → Prop := fun x α ↦ IsOrdinal α ∧ x ∈ F α ∧
    ∀ β, IsOrdinal β → x ∈ F β → α ⊆ β
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; zdef
  have hu : ∀ x ∈ X, ∃! α, P x α := by
    intro x hx
    obtain ⟨α₀, hα₀, hxa₀⟩ := hX x hx
    obtain ⟨α, hxa, hLeast⟩ := exists_minimal
      (fun α ↦ x ∈ F α) (by zdef) ⟨⟨α₀, hα₀⟩, hxa₀⟩
    refine ⟨α.val, ⟨α.ordinal, hxa, fun β hβ hxβ ↦ hLeast ⟨β, hβ⟩ hxβ⟩, ?_⟩
    intro β hβ
    exact subset_antisymm (hβ.2.2 α.val α.ordinal hxa) (hLeast ⟨β, hβ.1⟩ hβ.2.1)
  obtain ⟨B, hB⟩ := replacement_rel_exists_of_mem_existsUnique X P hu hP
  have hOrd : IsOrdinal (⋃ˢ B) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨x, _, hx⟩ := (hB α).mp hα
    exact hx.1)
  refine ⟨⋃ˢ B, hOrd, ?_⟩
  intro x hx
  obtain ⟨α, hα, _⟩ := hu x hx
  exact hF.mono α (⋃ˢ B) hα.1 hOrd
    (subset_sUnion_of_mem ((hB α).mpr ⟨x, hx, hα⟩)) x hα.2.1

/-- Every internally finite subset of a limit stage lies in one earlier stage. -/
theorem IsContinuousTransitiveChain.captures_finite {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ s : V} (hδ : IsLimitOrdinal δ) (hs : IsFinite s) (hsδ : s ⊆ F δ) :
    ∃ α ∈ δ, s ⊆ F α := by
  have := hDef
  have h := finiteSet_induction (P := fun s ↦ s ⊆ F δ → ∃ α ∈ δ, s ⊆ F α)
    (by zdef) (by
      intro _
      have hz : (0 : V) ∈ δ := by
        have := hδ.1
        simpa only [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
          (ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hδ.2.1))
      exact ⟨0, hz, empty_subset _⟩) (by
      intro x s ih hSub
      obtain ⟨α, hα, hsα⟩ := ih (fun y hy ↦ hSub y (mem_insert.mpr (Or.inr hy)))
      obtain ⟨β, hβ, hxβ⟩ := (hF.mem_limit δ hδ x).mp
        (hSub x (mem_insert.mpr (Or.inl rfl)))
      have := hδ.1.of_mem hα
      have := hδ.1.of_mem hβ
      rcases IsOrdinal.subset_or_supset (α := α) (β := β) with hab | hba
      · refine ⟨β, hβ, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with he | hy
        · exact he.symm ▸ hxβ
        · exact hF.mono α β inferInstance inferInstance hab y (hsα y hy)
      · refine ⟨α, hα, ?_⟩
        intro y hy
        rcases mem_insert.mp hy with he | hy
        · exact he.symm ▸ hF.mono β α inferInstance inferInstance hba x hxβ
        · exact hsα y hy) hs
  exact h hsδ

/-- Native finite tuples are captured by an earlier stage even when their
function graphs need not themselves be members of the chain union. -/
theorem IsContinuousTransitiveChain.captures_assignment {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    {δ t : V} (hδ : IsLimitOrdinal δ) (ht : t ∈ internalFiniteAssignments (F δ)) :
    ∃ α ∈ δ, t ∈ internalFiniteAssignments (F α) := by
  have hv := mem_internalFiniteAssignments_iff.mp ht
  obtain ⟨α, hα, hRange⟩ := hF.captures_finite hDef hδ hv.finite_range
    (range_subset_of_mem_function hv.2)
  have := hv.isFunction
  exact ⟨α, hα, mem_internalFiniteAssignments_iff.mpr
    ⟨hv.1, mem_function_of_mem_function_of_subset (IsFunction.mem_function t) hRange⟩⟩

/-- The cumulative hierarchy is a particular continuous transitive chain. -/
theorem cumulativeHierarchy_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (cumulativeHierarchy : V → V) :=
  ⟨fun _ hα ↦ cumulativeHierarchy_isTransitive hα,
    fun _ _ hα hβ h ↦ cumulativeHierarchy_mono hα hβ h,
    fun _ hδ _ ↦ mem_cumulativeHierarchy_limit hδ⟩

/-- One later stage collects the relative-class witnesses for every rule
tag and every native finite tuple from a given stage. Tags need not
belong to any stage. -/
theorem IsContinuousTransitiveChain.exists_witness_stage {F : V → V}
    (hF : IsContinuousTransitiveChain F) (hDef : ℒₛₑₜ-function₁[V] F)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I : V)
    {α : V} (hα : IsOrdinal α) :
    ∃ β, IsOrdinal β ∧ α ∈ β ∧
      ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (F α),
        (∃ w, ordinalChainUnion F w ∧ R i t w) →
          ∃ w ∈ F β, R i t w := by
  have := hDef
  have := hR
  let Q : V → V → Prop := fun q w ↦
    ordinalChainUnion F w ∧ R (kpair.π₁ q) (kpair.π₂ q) w
  have hQ : ℒₛₑₜ-relation[V] Q := by unfold Q; zdef
  obtain ⟨C, hC⟩ := collection_of_definable Q hQ (I ×ˢ internalFiniteAssignments (F α))
  let D : V := {w ∈ C ; ordinalChainUnion F w}
  obtain ⟨ξ, hξ, hD⟩ := hF.exists_stage_of_subset_union hDef
    (X := D) (fun _ hw ↦ (mem_sep_iff.mp hw).2)
  let β := succ (α ∪ ξ)
  have hMax : IsOrdinal (α ∪ ξ) := by
    have := hα
    have := hξ
    rcases IsOrdinal.subset_or_supset (α := α) (β := ξ) with h | h
    · rwa [union_eq_right_of_subset h]
    · rwa [union_eq_left_of_subset h]
  have hβ : IsOrdinal β := hMax.succ
  have hαβ : α ∈ β := by
    have := hα
    have := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left α ξ))
  have hξβ : ξ ∈ β := by
    have := hξ
    have := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right α ξ))
  refine ⟨β, hβ, hαβ, ?_⟩
  intro i hi t ht hEx
  have hExQ : ∃ w, Q ⟨i, t⟩ₖ w := by
    simpa only [Q, kpair.π₁_kpair, kpair.π₂_kpair] using hEx
  obtain ⟨w, hw, hwQ⟩ := hC ⟨i, t⟩ₖ (kpair_mem_iff.mpr ⟨hi, ht⟩) hExQ
  have hwU : ordinalChainUnion F w := hwQ.1
  have hwR : R i t w := by
    simpa only [Q, kpair.π₁_kpair, kpair.π₂_kpair] using hwQ.2
  exact ⟨w, hF.mono ξ β hξ hβ (hβ.transitive ξ hξβ) w
    (hD w (mem_sep_iff.mpr ⟨hw, hwU⟩)), hwR⟩

/-- A definable ordinal step with a later output has arbitrarily late
limit bounds closed under all its iterates. This uses the whole native
omega and does not require countable choice. -/
private theorem exists_limit_of_ordinal_step (g : V → V)
    (hg : ℒₛₑₜ-function₁[V] g)
    (hStep : ∀ α, IsOrdinal α → IsOrdinal (g α) ∧ α ∈ g α)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧
      ∀ α ∈ δ, ∃ ξ ∈ δ, α ⊆ ξ ∧ g ξ ∈ δ := by
  have := hg
  obtain ⟨f, hf, hDom, hZero, hNext⟩ := exists_omega_class_iteration g hg β
  have := hf
  have hff : f ∈ (range f) ^ (ω : V) := by
    rw [← hDom]
    exact IsFunction.mem_function f
  have hOrd : ∀ n ∈ (ω : V), IsOrdinal (f ‘ n) := by
    apply naturalNumber_induction (P := fun n ↦ IsOrdinal (f ‘ n)) (by zdef)
    · exact hZero.symm ▸ hβ
    · intro n hn ih
      rw [hNext n hn]
      exact (hStep _ ih).1
  have hInc n (hn : n ∈ (ω : V)) : f ‘ n ∈ f ‘ (succ n) := by
    rw [hNext n hn]
    exact (hStep _ (hOrd n hn)).2
  let δ := ⋃ˢ range f
  have hRangeOrd : ∀ ξ ∈ range f, IsOrdinal ξ := by
    intro ξ hξ
    obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
    have hn := (mem_of_mem_functions hff hnξ).1
    exact (value_eq_of_kpair_mem hff hnξ) ▸ hOrd n hn
  have hδOrd : IsOrdinal δ := IsOrdinal.sUnion hRangeOrd
  have hMem n (hn : n ∈ (ω : V)) : f ‘ n ∈ δ :=
    mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hff (ω_succ_closed hn), hInc n hn⟩
  have hδLim : IsLimitOrdinal δ := by
    refine ⟨hδOrd, ?_, ?_⟩
    · intro hδ
      have hz := hMem 0 zero_mem_ω
      rw [hδ] at hz
      exact not_mem_empty (by simpa only [zero_def] using hz)
    · intro γ hγ
      obtain ⟨ξ, hξ, hγξ⟩ := mem_sUnion_iff.mp hγ
      obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
      have hn := (mem_of_mem_functions hff hnξ).1
      have hξEq : ξ = f ‘ n := (value_eq_of_kpair_mem hff hnξ).symm
      rw [hξEq] at hγξ
      have hSuccSub : succ γ ⊆ f ‘ n := by
        intro x hx
        rcases mem_succ_iff.mp hx with rfl | hx
        · exact hγξ
        · exact (hOrd n hn).transitive γ hγξ x hx
      have hNextOrd := hOrd (succ n) (ω_succ_closed hn)
      have hSuccMem : succ γ ∈ f ‘ (succ n) := by
        have := hδOrd.of_mem hγ
        have := hOrd n hn
        rcases IsOrdinal.subset_iff.mp hSuccSub with hEq | hMem
        · exact hEq ▸ hInc n hn
        · exact hNextOrd.transitive _ (hInc n hn) _ hMem
      exact mem_sUnion_iff.mpr ⟨f ‘ (succ n), value_mem_range hff (ω_succ_closed hn), hSuccMem⟩
  refine ⟨δ, hδLim, hZero ▸ hMem 0 zero_mem_ω, ?_⟩
  intro α hα
  obtain ⟨ξ, hξ, hαξ⟩ := mem_sUnion_iff.mp hα
  obtain ⟨n, hnξ⟩ := mem_range_iff.mp hξ
  have hn := (mem_of_mem_functions hff hnξ).1
  have hEq := value_eq_of_kpair_mem hff hnξ
  refine ⟨ξ, hEq ▸ hMem n hn, (hRangeOrd ξ hξ).transitive α hαξ, ?_⟩
  rw [← hEq, ← hNext n hn]
  exact hMem (succ n) (ω_succ_closed hn)

private theorem exists_definable_ordinal_choice (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P)
    (hOrd : ∀ α ζ, P α ζ → IsOrdinal ζ)
    (hEx : ∀ α, IsOrdinal α → ∃ ζ, P α ζ) :
    ∃ g : V → V, (ℒₛₑₜ-function₁[V] g) ∧ ∀ α, IsOrdinal α → P α (g α) := by
  classical
  have := hP
  let L : V → V → Prop := fun α ζ ↦
    (IsOrdinal α ∧ P α ζ ∧ ∀ η, P α η → ζ ⊆ η) ∨
      (¬ IsOrdinal α ∧ ζ = (0 : V))
  have hL : ℒₛₑₜ-relation[V] L := by unfold L; zdef
  have hu : ∀ α, ∃! ζ, L α ζ := by
    intro α
    by_cases hα : IsOrdinal α
    · obtain ⟨ζ₀, hp₀⟩ := hEx α hα
      obtain ⟨ζ, hp, hLeast⟩ := exists_minimal
        (fun ζ ↦ P α ζ) (by zdef) ⟨⟨ζ₀, hOrd α ζ₀ hp₀⟩, hp₀⟩
      refine ⟨ζ.val, Or.inl ⟨hα, hp, fun η hη ↦ hLeast ⟨η, hOrd α η hη⟩ hη⟩, ?_⟩
      intro η hη
      rcases hη with ⟨_, hpη, hηLeast⟩ | ⟨hn, _⟩
      · exact subset_antisymm (hηLeast ζ.val hp) (hLeast ⟨η, hOrd α η hpη⟩ hpη)
      · exact (hn hα).elim
    · exact ⟨0, Or.inr ⟨hα, rfl⟩, fun η hη ↦ by
        rcases hη with ⟨h, _⟩ | ⟨_, he⟩
        · exact (hα h).elim
        · exact he⟩
  let g : V → V := fun α ↦ Classical.choose (hu α)
  have hg α : L α (g α) := (Classical.choose_spec (hu α)).1
  have hgDef : ℒₛₑₜ-function₁[V] g := by
    have hd : ℒₛₑₜ-relation[V] (fun ζ α ↦ L α ζ) := by have := hL; zdef
    apply hd.of_iff
    intro v
    exact ⟨fun he ↦ he.symm ▸ hg (v 1),
      fun h ↦ (Classical.choose_spec (hu (v 1))).2 (v 0) h⟩
  refine ⟨g, hgDef, ?_⟩
  intro α hα
  rcases hg α with ⟨_, hp, _⟩ | ⟨hn, _⟩
  · exact hp
  · exact (hn hα).elim

/-- A continuous transitive chain has arbitrarily late limit stages
closed under all witnesses that exist in its class union. The seed only
needs to be bounded in one stage, not to belong to that stage. -/
theorem IsContinuousTransitiveChain.exists_family_witness_closed_limit
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I : V) {X β : V}
    (hβ : IsOrdinal β) (hX : X ⊆ F β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      IsFamilyWitnessClosed (fun i t w ↦ ordinalChainUnion F w ∧ R i t w) I (F δ) := by
  have := hDef
  have := hR
  let P : V → V → Prop := fun α ζ ↦ IsOrdinal ζ ∧ α ∈ ζ ∧
    ∀ i ∈ I, ∀ t ∈ internalFiniteAssignments (F α),
      (∃ w, ordinalChainUnion F w ∧ R i t w) → ∃ w ∈ F ζ, R i t w
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; zdef
  obtain ⟨g, hgDef, hgP⟩ := exists_definable_ordinal_choice P hP
    (fun _ _ hp ↦ hp.1) (fun α hα ↦ hF.exists_witness_stage hDef R hR I hα)
  obtain ⟨δ, hδ, hβδ, hClosed⟩ := exists_limit_of_ordinal_step g hgDef
    (fun α hα ↦ ⟨(hgP α hα).1, (hgP α hα).2.1⟩) hβ
  refine ⟨δ, hδ, hβδ, subset_trans hX
    (hF.mono β δ hβ hδ.1 (hδ.1.transitive β hβδ)), ?_⟩
  intro i hi t ht hEx
  obtain ⟨α, hα, htα⟩ := hF.captures_assignment hDef hδ ht
  obtain ⟨ξ, hξ, hαξ, hgξ⟩ := hClosed α hα
  have htξ := internalFiniteAssignments_mono
    (hF.mono α ξ (hδ.1.of_mem hα) (hδ.1.of_mem hξ) hαξ) t htα
  obtain ⟨w, hw, hwR⟩ := (hgP ξ (hδ.1.of_mem hξ)).2.2 i hi t htξ hEx
  have hwδ := hF.mono (g ξ) δ (hgP ξ (hδ.1.of_mem hξ)).1 hδ.1
    (hδ.1.transitive _ hgξ) w hw
  exact ⟨w, hwδ, hF.subset_union hδ.1 w hwδ, hwR⟩

/-- Memberwise containment in the class union suffices for the seed.
Collection uniformly bounds it before the closure iteration starts. -/
theorem IsContinuousTransitiveChain.exists_family_witness_closed_limit_of_subset_union
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (R : V → V → V → Prop)
    (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      IsFamilyWitnessClosed (fun i t w ↦ ordinalChainUnion F w ∧ R i t w) I (F δ) := by
  obtain ⟨ξ, hξ, hXξ⟩ := hF.exists_stage_of_subset_union hDef hX
  let α := succ (β ∪ ξ)
  have hMax : IsOrdinal (β ∪ ξ) := by
    have := hβ
    have := hξ
    rcases IsOrdinal.subset_or_supset (α := β) (β := ξ) with h | h
    · rwa [union_eq_right_of_subset h]
    · rwa [union_eq_left_of_subset h]
  have hα : IsOrdinal α := hMax.succ
  have hβα : β ∈ α := by
    have := hβ
    have := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_left β ξ))
  have hξα : ξ ∈ α := by
    have := hξ
    have := hMax
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_union_right β ξ))
  obtain ⟨δ, hδ, hαδ, hXδ, hClosed⟩ := hF.exists_family_witness_closed_limit
    hDef R hR I hα (subset_trans hXξ
      (hF.mono ξ α hξ hα (hα.transitive _ hξα)))
  exact ⟨δ, hδ, hδ.1.transitive _ hαδ _ hβα, hXδ, hClosed⟩

/-- Arbitrarily late limit hierarchy stages closed under an arbitrary
set-indexed family of definable witness relations, with no choice axiom. -/
theorem exists_cumulativeHierarchy_family_witness_closed_limit
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsFamilyWitnessClosed R I (cumulativeHierarchy δ) := by
  have hUnion (x : V) : ordinalChainUnion cumulativeHierarchy x :=
    exists_mem_cumulativeHierarchy x
  have hChain := cumulativeHierarchy_isContinuousTransitiveChain (V := V)
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ :=
    hChain.exists_family_witness_closed_limit_of_subset_union
      cumulativeHierarchy.definable R hR I X hβ (fun x _ ↦ hUnion x)
  refine ⟨δ, hδ, hβδ, hXδ, ?_⟩
  intro i hi t ht hEx
  have hEx' : ∃ w, ordinalChainUnion cumulativeHierarchy w ∧ R i t w := by
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w, hUnion w, hw⟩
  obtain ⟨w, hw, _, hwR⟩ := hClosed i hi t ht hEx'
  exact ⟨w, hw, hwR⟩

theorem exists_transitive_family_witness_closed_hull
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ IsFamilyWitnessClosed R I H := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_family_witness_closed_limit R hR I X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩

theorem exists_cumulativeHierarchy_witness_closed_limit
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (X : V)
    {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      IsWitnessClosed R (cumulativeHierarchy δ) := by
  have := hR
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ :=
    exists_cumulativeHierarchy_family_witness_closed_limit
      (fun _ t w ↦ R t w) (by zdef) {(∅ : V)} X hβ
  exact ⟨δ, hδ, hβδ, hXδ, fun t ht hEx ↦ hClosed ∅ (by simp) t ht hEx⟩

theorem exists_transitive_witness_closed_hull
    (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ IsWitnessClosed R H := by
  obtain ⟨δ, hδ, _, hX, hClosed⟩ :=
    exists_cumulativeHierarchy_witness_closed_limit R hR X IsOrdinal.zero
  exact ⟨cumulativeHierarchy δ, hX, cumulativeHierarchy_isTransitive hδ.1, hClosed⟩
end
end FFL.FirstOrder.SetTheory

/-! ### WitnessClosedHullCardinality -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every native finite power of a set bounded by an infinite cardinal
has the same upper bound. Native induction includes internally
nonstandard finite lengths and does not enumerate their indices. -/
theorem function_cardLE_of_finite_domain_of_bound {B n ν : V}
    (hn : n ∈ (ω : V)) (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν)
    (hB : B ≤# ν) : B ^ n ≤# ν := by
  have hAll : ∀ n ∈ (ω : V), B ^ n ≤# ν := by
    apply naturalNumber_induction (P := fun n ↦ B ^ n ≤# ν) (by zdef)
    · have hZero : B ^ (0 : V) = (1 : V) := by
        ext f
        simp only [mem_function_iff,zero_def,empty_prod,subset_empty_iff_eq_empty,
          not_mem_empty,false_implies,forall_const,and_true,one_def',mem_singleton_iff]
      rw [hZero]
      exact (IsFinite.of_mem_ω one_mem_ω).cardLE_of_omega_subset hων
    · intro k _hk ih
      exact (function_insert_cardLE_prod B k k).trans
        ((ih.prod hB).trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le)
  exact hAll n hn

/-- All native finite assignments over a small set form a small set.
The union is indexed by native omega; no external standardness of the
assignment lengths, or countable family of chosen enumerations, occurs. -/
theorem HasChoice.internalFiniteAssignments_cardLE_of_bound (hAC : HasChoice V)
    {B ν : V} (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hB : B ≤# ν) :
    internalFiniteAssignments B ≤# ν := by
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ B ^ n) :=
    Language.DefinableFunction₂.comp (F := fun x y : V ↦ x ^ y)
      (Language.DefinableFunction.const B) (Language.DefinableFunction.projection 0)
  have hMap : ∀ n ∈ (ω : V), B ^ n ∈ ℘ (internalFiniteAssignments B) := fun n hn ↦
    mem_power_iff.mpr (fun t ht ↦
      (show IsInternalAssignment B n t from ⟨hn, ht⟩).mem_internalFiniteAssignments)
  let f := graphOfDefinable (ω : V) (℘ (internalFiniteAssignments B)) (fun n ↦ B ^ n) hDef
  have hf : f ∈ (℘ (internalFiniteAssignments B)) ^ (ω : V) :=
    graphOfDefinable_mem_function hDef hMap
  have hValue (n : V) (hn : n ∈ (ω : V)) : f ‘ n = B ^ n :=
    value_graphOfDefinable hDef hMap hn
  have hEqual : internalFiniteAssignments B = ⋃ˢ range f := by
    apply mem_ext
    intro t
    constructor
    · intro ht
      obtain ⟨n,hn,htn⟩ := mem_internalFiniteAssignments_iff_exists.mp ht
      exact mem_sUnion_iff.mpr ⟨f ‘ n,value_mem_range hf hn,
        (hValue n hn).symm ▸ htn⟩
    · intro ht
      obtain ⟨C,hC,htC⟩ := mem_sUnion_iff.mp ht
      exact mem_power_iff.mp (range_subset_of_mem_function hf C hC) t htC
  rw [hEqual]
  apply hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
  intro C hC
  obtain ⟨n,hnC⟩ := mem_range_iff.mp hC
  have hn := (mem_of_mem_functions hf hnC).1
  have hEq := (value_eq_of_kpair_mem hf hnC).symm.trans (hValue n hn)
  rw [hEq]
  exact function_cardLE_of_finite_domain_of_bound hn hν hων hB

/-- Thin a witness-closed carrier to a small witness-closed subhull.
One set-coded selector is chosen on the realized triggers in the fixed
candidate carrier; subsequent stages are a definable omega iteration
with that selector as a parameter. No class choice is used. -/
theorem exists_small_family_witness_closed_subhull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) {I X A ν : V}
    (hA : IsFamilyWitnessClosed R I A) (hXA : X ⊆ A)
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hI : I ≤# ν) (hX : X ≤# ν) :
    ∃ H, X ⊆ H ∧ H ⊆ A ∧ H ≤# ν ∧ IsFamilyWitnessClosed R I H := by
  have := hR
  let P (u w : V) : Prop := R (kpair.π₁ u) (kpair.π₂ u) w
  have hP : ℒₛₑₜ-relation[V] P := by unfold P; zdef
  let D := sep (I ×ˢ internalFiniteAssignments A) (fun u ↦ ∃ w, P u w) (by
    have := hP
    zdef)
  obtain ⟨g,hg,hChosen⟩ := hAC.select_definable_relation D A P hP (by
    intro u hu
    obtain ⟨hu,hw⟩ := mem_sep_iff.mp hu
    obtain ⟨i,hi,t,ht,rfl⟩ := mem_prod_iff.mp hu
    have hReal : ∃ w, R i t w := by
      simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hw
    simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hA i hi t ht hReal)
  let Z := sep (℘ A) (fun B ↦ B ≤# ν) (by zdef)
  let F : V → V := fun B ↦ B ∪ (g “ (D ∩ (I ×ˢ internalFiniteAssignments B)))
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hF (B : V) (hB : B ∈ Z) : F B ∈ Z := by
    obtain ⟨hBP,hSize⟩ := mem_sep_iff.mp hB
    have hBA := mem_power_iff.mp hBP
    have hDomain : D ∩ (I ×ˢ internalFiniteAssignments B) ⊆ D :=
      fun _ hu ↦ (mem_inter_iff.mp hu).1
    have hImage := hAC.image_cardLE_of_subset hg hDomain
    have hTriggers : D ∩ (I ×ˢ internalFiniteAssignments B) ≤# ν :=
      (cardLE_of_subset (fun _ hu ↦ (mem_inter_iff.mp hu).2)).trans
        ((hI.prod (hAC.internalFiniteAssignments_cardLE_of_bound hν hων hSize)).trans
          (prod_cardEQ_self_of_isCardinal_of_ω_subset hν hων).le)
    exact mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun w hw ↦
      (mem_union_iff.mp hw).elim (hBA w) (image_subset_of_mem_function hg w)),
      hAC.union_cardLE_of_bound hν hων hSize (hImage.trans hTriggers)⟩
  obtain ⟨f,hf,hf0,hfs⟩ := exists_bounded_omega_iteration F hFd
    (mem_sep_iff.mpr ⟨mem_power_iff.mpr hXA,hX⟩ : X ∈ Z) hF
  have hfn (n : V) (hn : n ∈ (ω : V)) : f ‘ n ∈ Z :=
    range_subset_of_mem_function hf _ (value_mem_range hf hn)
  have hStep (n : V) (hn : n ∈ (ω : V)) : f ‘ n ⊆ f ‘ (succ n) := by
    rw [hfs n hn]
    exact subset_union_left _ _
  have hInc := subsetIncreasing_omega_of_successor hf hStep
  let H := ⋃ˢ range f
  have hHA : H ⊆ A := by
    intro w hw
    obtain ⟨B,hB,hwB⟩ := mem_sUnion_iff.mp hw
    exact mem_power_iff.mp (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).1 w hwB
  have hXH : X ⊆ H := hf0 ▸ subset_sUnion_of_mem (value_mem_range hf zero_mem_ω)
  have hHSize : H ≤# ν := hAC.sUnion_cardLE_of_bound hν hων
    ((hAC.range_cardLE hf).trans (cardLE_of_subset hων))
    (fun B hB ↦ (mem_sep_iff.mp (range_subset_of_mem_function hf B hB)).2)
  refine ⟨H,hXH,hHA,hHSize,?_⟩
  intro i hi t ht hReal
  have hωne : (ω : V) ≠ ∅ := by intro he; exact not_mem_empty (he ▸ zero_mem_ω)
  obtain ⟨B,hB,htB⟩ :=
    (hInc.range_directed IsOrdinal.ω hωne).captures_internalFiniteAssignment ht
  obtain ⟨n,hnB⟩ := mem_range_iff.mp hB
  have hn := (mem_of_mem_functions hf hnB).1
  have htN : t ∈ internalFiniteAssignments (f ‘ n) :=
    (value_eq_of_kpair_mem hf hnB).symm ▸ htB
  have htA := internalFiniteAssignments_mono hHA t ht
  have huD : ⟨i,t⟩ₖ ∈ D :=
    mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi, htA⟩,
      by simpa only [P, kpair.π₁_kpair, kpair.π₂_kpair] using hReal⟩
  have huNext : ⟨i,t⟩ₖ ∈ D ∩ (I ×ˢ internalFiniteAssignments (f ‘ n)) :=
    mem_inter_iff.mpr ⟨huD,kpair_mem_iff.mpr ⟨hi,htN⟩⟩
  have hwImage : g ‘ ⟨i,t⟩ₖ ∈ g “ (D ∩ (I ×ˢ internalFiniteAssignments (f ‘ n))) := by
    obtain ⟨w,_hw,huw⟩ := exists_of_mem_function hg _ huD
    exact (value_eq_of_kpair_mem hg huw).symm ▸ mem_image_iff.mpr ⟨_,huNext,huw⟩
  have hwNext : g ‘ ⟨i,t⟩ₖ ∈ f ‘ (succ n) := by
    rw [hfs n hn]
    exact mem_union_iff.mpr (.inr hwImage)
  refine ⟨g ‘ ⟨i,t⟩ₖ,subset_sUnion_of_mem (value_mem_range hf (ω_succ_closed hn)) _ hwNext,?_⟩
  simpa only [P,kpair.π₁_kpair,kpair.π₂_kpair] using hChosen _ huD

/-- A small witness-closed hull for an indexed definable family, with
an arbitrary infinite cardinal bound on the seed and the index set. -/
theorem exists_small_family_witness_closed_hull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V) {ν : V}
    (hν : IsCardinal ν) (hων : (ω : V) ⊆ ν) (hI : I ≤# ν) (hX : X ≤# ν) :
    ∃ H, X ⊆ H ∧ H ≤# ν ∧ IsFamilyWitnessClosed R I H := by
  obtain ⟨A,hXA,hA⟩ := exists_family_witness_closed_hull R hR I X
  obtain ⟨H,hXH,_hHA,hSize,hClosed⟩ :=
    exists_small_family_witness_closed_subhull hAC R hR hA hXA hν hων hI hX
  exact ⟨H,hXH,hSize,hClosed⟩

/-- A finite or countable indexed family has a witness-closed hull
of size at most the seed together with omega. This is the usual
max(|X|,aleph-zero) bound, stated without identifying sets with cardinals. -/
theorem exists_countable_family_small_witness_closed_hull (hAC : HasChoice V)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (I X : V)
    (hI : I ≤# (ω : V)) :
    ∃ H, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ IsFamilyWitnessClosed R I H := by
  have hCard := hAC.card_spec (X ∪ (ω : V))
  have hων : (ω : V) ⊆ card (X ∪ (ω : V)) :=
    (cardLE_iff_subset_of_isCardinal isCardinal_ω hCard.1).mp
      ((cardLE_of_subset (subset_union_right _ _)).trans hCard.2.ge)
  obtain ⟨H,hXH,hSize,hClosed⟩ := exists_small_family_witness_closed_hull hAC R hR I X
    hCard.1 hων (hI.trans (cardLE_of_subset hων))
    ((cardLE_of_subset (subset_union_left _ _)).trans hCard.2.ge)
  exact ⟨H,hXH,hSize.trans hCard.2.le,hClosed⟩
end
end FFL.FirstOrder.SetTheory

/-! ### FormulaReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A finite family of formulas may have different parameter arities. -/
structure FormulaReflectionRequest where
  arity : ℕ
  formula : Semisentence ℒₛₑₜ arity

/-- All quantifier requirements for a finite family, with duplicates harmless. -/
def formulaReflectionRequirements (ps : List FormulaReflectionRequest) : List FormulaWitnessRule :=
  ps.flatMap (fun p ↦ formulaWitnessRules p.formula)

/-- A native set-indexed witness-closed carrier reflects every formula
whose finite list of quantifier requirements it includes. No index is
required to be in the carrier. -/
theorem reflectsFormulaInClass_of_family_witness_closed
    (U : V → Prop) {H : V} (hHU : ∀ x ∈ H, U x)
    (rs : List FormulaWitnessRule)
    (hClosed : IsFamilyWitnessClosed (formulaWitnessFamily rs U) (rs.length : V) H)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (hInclude : ∀ r ∈ formulaWitnessRules φ, r ∈ rs) :
    ReflectsFormulaInClass U H φ := by
  apply reflectsFormulaInClass_of_witness_rules U H hHU φ
  intro r hr e he hEx
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hInclude r hr)
  have hrj : rs[j] = r := hj
  let t := quoteInternalAssignment H e
  have ht : t ∈ internalFiniteAssignments H :=
    (quoteInternalAssignment_valid e he).mem_internalFiniteAssignments
  have hRead : (fun i : Fin r.arity ↦ t ‘ ((i : ℕ) : V)) = e := by
    funext i
    exact quoteInternalAssignment_value e he i
  have hHolds (w : V) : (rs[j]).Holds U t w ↔
      U w ∧ if r.positive then evalInClass U (w :> e) r.body
        else ¬evalInClass U (w :> e) r.body := by
    rw [hrj]
    simp only [FormulaWitnessRule.Holds, hRead]
  have hIndex : ((j : ℕ) : V) ∈ (rs.length : V) :=
    (mem_natCast_iff_exists_fin rs.length _).mpr ⟨j, rfl⟩
  have hEx' : ∃ w, formulaWitnessFamily rs U ((j : ℕ) : V) t w := by
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w, (formulaWitnessFamily_at_index rs U j t w).mpr ((hHolds w).mpr hw)⟩
  obtain ⟨w, hw, hR⟩ := hClosed _ hIndex t ht hEx'
  exact ⟨w, hw, ((hHolds w).mp
    ((formulaWitnessFamily_at_index rs U j t w).mp hR)).2⟩

/-- The same carrier reflects all formulas in a supplied finite family. -/
theorem reflects_formula_family_of_witness_closed (U : V → Prop) {H : V}
    (hHU : ∀ x ∈ H, U x) (ps : List FormulaReflectionRequest)
    (hClosed : IsFamilyWitnessClosed
      (formulaWitnessFamily (formulaReflectionRequirements ps) U)
      ((formulaReflectionRequirements ps).length : V) H) :
    ∀ p ∈ ps, ReflectsFormulaInClass U H p.formula := by
  intro p hp
  apply reflectsFormulaInClass_of_family_witness_closed U hHU
    (formulaReflectionRequirements ps) hClosed p.formula
  intro r hr
  exact List.mem_flatMap.mpr ⟨p, hp, hr⟩

/-- Reflection in the ambient universe for one fixed external formula. -/
def ReflectsFormula (H : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n) : Prop :=
  ∀ e : Fin n → V, (∀ i, e i ∈ H) →
    (evalInSet H e Empty.elim φ ↔ V ⊧/e φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem reflectsFormula_iff_univ {H : V} {n : ℕ} (φ : Semisentence ℒₛₑₜ n) :
    ReflectsFormula H φ ↔ ReflectsFormulaInClass (fun _ : V ↦ True) H φ := by
  simp only [ReflectsFormula, ReflectsFormulaInClass, evalInClass_univ]

/-- Levy reflection for a finite external family, without any choice axiom.
The size of this hull is unrestricted. -/
theorem exists_reflecting_formula_family (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ ∀ p ∈ ps, ReflectsFormula H p.formula := by
  let rs := formulaReflectionRequirements ps
  obtain ⟨H, hXH, hClosed⟩ := exists_family_witness_closed_hull
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True)) (rs.length : V) X
  refine ⟨H, hXH, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

/-- Each fixed set-theoretic predicate reflects in a set containing any
given seed. This is a schema, not a uniform universe truth predicate. -/
theorem exists_reflecting_formula {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hReflect⟩ := exists_reflecting_formula_family [p] X
  exact ⟨H, hXH, hReflect p (List.mem_cons_self)⟩

/-- Under explicit choice the finite-formula hull can be kept no larger
than the seed together with omega, i.e. max(|X|,aleph-zero). Transitivity
is not asserted for this cardinal-small variant. -/
theorem exists_small_reflecting_formula_family (hAC : HasChoice V)
    (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧
      ∀ p ∈ ps, ReflectsFormula H p.formula := by
  let rs := formulaReflectionRequirements ps
  have hI : (rs.length : V) ≤# (ω : V) :=
    cardLE_of_subset (IsOrdinal.ω.transitive _ (ofNat_mem_ω rs.length))
  obtain ⟨H, hXH, hSize, hClosed⟩ := exists_countable_family_small_witness_closed_hull hAC
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True))
    (rs.length : V) X hI
  refine ⟨H, hXH, hSize, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

theorem exists_small_reflecting_formula (hAC : HasChoice V)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ H ≤# (X ∪ (ω : V)) ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hSize, hReflect⟩ := exists_small_reflecting_formula_family hAC [p] X
  exact ⟨H, hXH, hSize, hReflect p (List.mem_cons_self)⟩
end
end FFL.FirstOrder.SetTheory

/-! ### ContinuousTransitiveFormulaReflection -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Reflection at arbitrarily late limit stages of a definable continuous
transitive chain, relative to its class union. The additional successor
power-set bound is unnecessary. -/
theorem IsContinuousTransitiveChain.exists_reflecting_formula_family_limit
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (ps : List FormulaReflectionRequest)
    {X β : V} (hβ : IsOrdinal β) (hX : X ⊆ F β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (ordinalChainUnion F) (F δ) p.formula := by
  let U := ordinalChainUnion F
  let rs := formulaReflectionRequirements ps
  have := hDef
  have hU : ℒₛₑₜ-predicate[V] U := inferInstance
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ := hF.exists_family_witness_closed_limit hDef
    (formulaWitnessFamily rs U) (formulaWitnessFamily_definable rs U hU)
    (rs.length : V) hβ hX
  have hClosed' : IsFamilyWitnessClosed (formulaWitnessFamily rs U) (rs.length : V) (F δ) := by
    intro i hi t ht hEx
    have hEx' : ∃ w, U w ∧ formulaWitnessFamily rs U i t w := by
      obtain ⟨w, hw⟩ := hEx
      obtain ⟨j, hj, hBody⟩ := hw
      exact ⟨w, hBody.1, j, hj, hBody⟩
    obtain ⟨w, hw, _, hR⟩ := hClosed i hi t ht hEx'
    exact ⟨w, hw, hR⟩
  exact ⟨δ, hδ, hβδ, hXδ,
    reflects_formula_family_of_witness_closed U (hF.subset_union hδ.1) ps hClosed'⟩

/-- Each seed whose members lie somewhere in the chain union has a common
stage bound. Reflection stages can be required to exceed any given ordinal. -/
theorem IsContinuousTransitiveChain.exists_reflecting_formula_family_limit_of_subset_union
    {F : V → V} (hF : IsContinuousTransitiveChain F)
    (hDef : ℒₛₑₜ-function₁[V] F) (ps : List FormulaReflectionRequest)
    (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, ordinalChainUnion F x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ F δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (ordinalChainUnion F) (F δ) p.formula := by
  obtain ⟨ξ, hξ, hXξ⟩ := hF.exists_stage_of_subset_union hDef hX
  have hMax : IsOrdinal (β ∪ ξ) := by
    have := hβ
    have := hξ
    rcases IsOrdinal.subset_or_supset (α := β) (β := ξ) with h | h
    · rwa [union_eq_right_of_subset h]
    · rwa [union_eq_left_of_subset h]
  have hXMax : X ⊆ F (β ∪ ξ) := subset_trans hXξ
    (hF.mono ξ (β ∪ ξ) hξ hMax (subset_union_right β ξ))
  obtain ⟨δ, hδ, hMaxδ, hXδ, hReflect⟩ :=
    hF.exists_reflecting_formula_family_limit hDef ps hMax hXMax
  have hβδ : β ∈ δ := by
    have := hβ
    have := hMax
    rcases (IsOrdinal.subset_iff (α := β) (β := β ∪ ξ)).mp
      (subset_union_left β ξ) with he | hm
    · exact he ▸ hMaxδ
    · exact hδ.1.transitive _ hMaxδ β hm
  exact ⟨δ, hδ, hβδ, hXδ, hReflect⟩

/-- Levy reflection in cumulative-hierarchy stages, simultaneously for a
finite family. The ordinal can be required to be limit and arbitrarily late.
This theorem is entirely in ZF. -/
theorem exists_cumulativeHierarchy_reflecting_formula_family_limit
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ∀ p ∈ ps, ReflectsFormula (cumulativeHierarchy δ) p.formula := by
  let rs := formulaReflectionRequirements ps
  obtain ⟨δ, hδ, hβδ, hXδ, hClosed⟩ := exists_cumulativeHierarchy_family_witness_closed_limit
    (formulaWitnessFamily rs (fun _ : V ↦ True))
    (formulaWitnessFamily_definable rs _ (Language.Definable.const True))
    (rs.length : V) X hβ
  refine ⟨δ, hδ, hβδ, hXδ, ?_⟩
  intro p hp
  apply (reflectsFormula_iff_univ p.formula).mpr
  exact reflects_formula_family_of_witness_closed _ (fun _ _ ↦ True.intro) ps hClosed p hp

theorem exists_cumulativeHierarchy_reflecting_formula_limit
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (X : V) {β : V} (hβ : IsOrdinal β) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ cumulativeHierarchy δ ∧
      ReflectsFormula (cumulativeHierarchy δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, hβδ, hXδ, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_family_limit [p] X hβ
  exact ⟨δ, hδ, hβδ, hXδ, hReflect p (List.mem_cons_self)⟩

/-- The transitive reflecting-hull variant follows already from the
limit-rank version. No cardinal-smallness claim is combined with it. -/
theorem exists_transitive_reflecting_formula_family
    (ps : List FormulaReflectionRequest) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ ∀ p ∈ ps, ReflectsFormula H p.formula := by
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_family_limit ps X (IsOrdinal.zero (V := V))
  exact ⟨cumulativeHierarchy δ, hXδ, cumulativeHierarchy_isTransitive hδ.1, hReflect⟩

theorem exists_transitive_reflecting_formula {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) :
    ∃ H : V, X ⊆ H ∧ IsTransitive H ∧ ReflectsFormula H φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨H, hXH, hTrans, hReflect⟩ := exists_transitive_reflecting_formula_family [p] X
  exact ⟨H, hXH, hTrans, hReflect p (List.mem_cons_self)⟩
end
end FFL.FirstOrder.SetTheory
