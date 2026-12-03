module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.RankTaggedContext
public import Foundation.FirstOrder.SetTheory.Constructible.RankTaggedTruth
public import Foundation.FirstOrder.SetTheory.Constructible.Relativization
public import Foundation.FirstOrder.SetTheory.Constructible.SchematicReplay
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms

/-!
# Constructible Row Disquotation and Schema Matrices

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleRowTruthFresh -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "S" => internalSetSyntacticShift
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)

/-- A single set-theoretic function graph for the row test. In particular
it can be used in induction on formula codes of nonstandard finite depth. -/
instance constructibleRowTruth.definable : ℒₛₑₜ-function₄[V] constructibleRowTruth := by
  let : ℒₛₑₜ-function₁[V] constructibleTruthRow := constructibleTruthRow.defined.to_definable
  let f : Fin 3 → (Fin 4 → V) → V := fun i w ↦ (![w 1, w 2, w 3] : Fin 3 → V) i
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) :=
    Fin.cases (.projection 1) (fun j ↦ Fin.cases (.projection 2)
      (fun k ↦ Fin.cases (.projection 3) (fun l ↦ Fin.elim0 l) k) j)
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    (quoteInternalAssignment_function_definable _ f (.const (internalSetTerms (ω : V) 0)) hf)
    (.const ∅) (Language.DefinableFunction₁.comp (F := schematicPredicateStep rankTaggedTruth)
      (Language.DefinableFunction₁.comp (F := constructibleTruthRow) (.projection 0)))

noncomputable abbrev rowHFGuard (c Γ : V) : V := internalSetFreshGuard (internalSetHFName c) Γ

private theorem rowFreshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

theorem rowHFGuard_sequent {Γ : V} (c : V) (hΓ : IsInternalSetSequent Γ) : IsInternalSetSequent
  (rowHFGuard c Γ) :=
  hΓ.shift.insert (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst
    rowFreshTerm).neg

theorem rowHFGuard_name {Γ : V} (c : V) (hΓ : IsInternalSetSequent Γ) : RowHFNameIn (rowHFGuard c
  Γ) z c :=
  internalSetTaitProvable_closed (p := internalSetSyntacticSubst z (internalSetHFName c))
    ((rowHFGuard_sequent c hΓ).insert (((internalSetHFName_formula c).mono_free (empty_subset
      _)).syntacticSubst rowFreshTerm))
    (by simp) (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))

theorem RowHFNameIn.shiftGuard {Γ t c : V} (h : RowHFNameIn Γ t c) (ht : Term t) (d : V) :
    RowHFNameIn (rowHFGuard d Γ) (s t) c := by
  have hΓ := h.sequent.subset (show Γ ⊆
    insert (internalSetSyntacticSubst t (internalSetHFName c)) Γ by intro x hx; simp [hx])
  have hh := h.shift
  rw [internalSetShiftSequent_insert,
    internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) ht] at hh
  exact hh.weaken ((rowHFGuard_sequent d hΓ).insert (((internalSetHFName_formula c).mono_free
    (empty_subset _)).syntacticSubst ht.termFreeShift)) (by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))

/-- Use two temporary HF names. Neither has to be present in the caller's
context or have a closed naming term. The continuation receives actual
proofs for both names in their common context. -/
theorem InternalSetSignedEquivalenceIn.withTwoHFNames {Γ X Y : V} (c d : V)
    (hX : IsInternalSetOpenFormula X) (hY : IsInternalSetOpenFormula Y) (hΓ :
      IsInternalSetSequent Γ)
    (k : let Δ := rowHFGuard d (rowHFGuard c Γ)
      RowHFNameIn Δ (s z) c → RowHFNameIn Δ z d → EqIn Δ (S (S X)) (S (S Y))) :
    EqIn Γ X Y := by
  apply eliminateHFName c hX hY hΓ
  apply eliminateHFName d hX.syntacticShift hY.syntacticShift (rowHFGuard_sequent c hΓ)
  exact k ((rowHFGuard_name c hΓ).shiftGuard rowFreshTerm d) (rowHFGuard_name d
    (rowHFGuard_sequent c hΓ))

namespace SetSatisfactionNode

/-- The binary constructor induction step; the caller supplies only the two
child comparisons, in a context where the proof compiler supplies their names.
No child-name premise survives in the output. -/
theorem rowTruth_binary {Γ a ca ε A v p cp ct cu X Y : V} (disjunction : Bool)
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp =
      (if disjunction then internalSetOr else internalSetAnd) (internalSetHFDecode ct)
        (internalSetHFDecode cu))
    (hX : IsInternalSetOpenFormula X) (hY : IsInternalSetOpenFormula Y)
    (ih : let Δ := rowHFGuard cu (rowHFGuard ct Γ)
      RowHFNameIn Δ (s (s A)) ca → RowHFNameIn Δ (s z) ct → RowHFNameIn Δ z cu →
      EqIn Δ (constructibleRowTruth a (s (s ε)) (s (s v)) (s z)) (S (S X)) ∧
      EqIn Δ (constructibleRowTruth a (s (s ε)) (s (s v)) z) (S (S Y))) :
    EqIn Γ (constructibleRowTruth a ε v p) ((if disjunction then internalSetOr else
      internalSetAnd) X Y) := by
  have hΓ := hNA.sequent.subset (show Γ ⊆
    insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  have hna := (hNA.shiftGuard hA ct).shiftGuard hA.termFreeShift cu
  have hnp := (hNP.shiftGuard hp ct).shiftGuard hp.termFreeShift cu
  have hGoal : IsInternalSetOpenFormula ((if disjunction then internalSetOr else internalSetAnd)
    X Y) := by
    cases disjunction
    · exact isInternalSetFormula_and_iff.mpr ⟨hX, hY⟩
    · exact isInternalSetFormula_or_iff.mpr ⟨hX, hY⟩
  apply InternalSetSignedEquivalenceIn.withTwoHFNames ct cu (constructibleRowTruth_open ha hε hv
    hp) hGoal hΓ
  · dsimp only
    intro hnt hnu
    obtain ⟨ihl, ihr⟩ := ih hna hnt hnu
    rw [constructibleRowTruth_shift ha hε hv hp,
      constructibleRowTruth_shift ha hε.termFreeShift hv.termFreeShift hp.termFreeShift]
    cases disjunction
    · have h := rowTruth_and_named ha hca hε.termFreeShift.termFreeShift
        hA.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift
        hp.termFreeShift.termFreeShift rowFreshTerm.termFreeShift rowFreshTerm hna hnp hnt hnu hr he
      change EqIn _ _ (S (S (internalSetAnd X Y)))
      have H (x y : V) : S (internalSetAnd x y) = internalSetAnd (S x) (S y) :=
        internalSetSubstAt_and zero_mem_ω
      rw [H, H]
      exact h.trans (ihl.conj ihr)
    · have h := rowTruth_or_named ha hca hε.termFreeShift.termFreeShift
        hA.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift
        hp.termFreeShift.termFreeShift rowFreshTerm.termFreeShift rowFreshTerm hna hnp hnt hnu hr he
      change EqIn _ _ (S (S (internalSetOr X Y)))
      have H (x y : V) : S (internalSetOr x y) = internalSetOr (S x) (S y) :=
        internalSetSubstAt_or zero_mem_ω
      rw [H, H]
      exact h.trans (ihl.disj ihr)
end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleTaggedSchemaTuples -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace RankTaggedSchema
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- In the open matrix the witness v is bound variable zero, before
the terms naming the entries of its object assignment. -/
def tupleSlots {m n : ℕ} (x : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.cases 0 (fun j ↦ (x j).succ)

def graph {m n : ℕ} (x : Fin m → Fin n) : Semisentence S₄ (n+1) :=
  Rew.subst (fun i ↦
    (.bvar (tupleSlots x i) : ClosedSemiterm S₄ (n+1))) ▹ ((quoteNativeTuple.dfn m).lMap ι)

def test {n : ℕ} (ε p : Fin n) : Semisentence S₄ (n+1) :=
  Rew.subst (fun i ↦ (.bvar ((![ε.succ, 0, p.succ] : Fin 3 →
    Fin (n+1)) i) : ClosedSemiterm S₄ (n+1))) ▹ rankTaggedTruth

def schema {m n : ℕ} (ε p : Fin n) (x : Fin m → Fin n) : Semisentence S₄ n :=
  ∃¹ (graph x ⋏ test ε p)

theorem unary_shape : schema 0 2 (![1] : Fin 1 → Fin 3) = rankTaggedSchemaUnary := by
  have A : (fun i ↦ (.bvar (tupleSlots (![1] : Fin 1 → Fin 3) i) : ClosedSemiterm S₄ 4)) = ![#0,
    #2] := (Matrix.fun_eq_vec_two _)
  have B : (fun i ↦ (.bvar ((![(0 : Fin 3).succ, 0, (2 : Fin 3).succ] : Fin 3 →
    Fin 4) i) : ClosedSemiterm S₄ 4)) = ![#1, #0, #3] := (Matrix.fun_eq_vec_three _)
  unfold schema graph test
  rw [A, B]
  rfl

theorem binary_shape : schema 0 3 (![1, 2] : Fin 2 → Fin 4) = rankTaggedSchemaBinary := by
  have A : (fun i ↦ (.bvar (tupleSlots (![1, 2] : Fin 2 → Fin 4) i) : ClosedSemiterm S₄ 5)) =
    ![#0, #2, #3] := (Matrix.fun_eq_vec_three _)
  have B : (fun i ↦ (.bvar ((![(0 : Fin 4).succ, 0, (3 : Fin 4).succ] : Fin 3 →
    Fin 5) i) : ClosedSemiterm S₄ 5)) = ![#1, #0, #4] := (Matrix.fun_eq_vec_three _)
  unfold schema graph test
  rw [A, B]
  rfl

private theorem eval_lMap_eq_standard {E : ℕ → Type} {V : Type*} [SetStructure V]
    {s : Tarski.Structure (Language.setWithRelations E) V}
    (h : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (s := s) e ε (φ.lMap (Language.toSetWithRelations E)) ↔
      Semiformula.Eval (s := standardStructure V) e ε φ := by
  rw [Semiformula.eval_lMap, h]

theorem expandedZF_graph_total {m n : ℕ} (x : Fin m → Fin n) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀¹* (∃¹ graph x) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simp [models_iff, graph, Semiformula.eval_substs, eval_lMap_eq_standard hr, tupleSlots]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "sf" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)

theorem open_graph {m n : ℕ} {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (x : Fin m →
  Fin n)
    (b : Fin n → V) (hb : ∀ j, Term (b j)) :
    internalSetSyntacticFree ((nativeSetPredicateExpansion hR).ruleBinder b (graph x)) =
      nativeRuleInstance (quoteNativeTuple (z :> fun j ↦
        sf (b (x j)))) (quoteNativeTuple.dfn m) := by
  let I := nativeSetPredicateExpansion hR
  rw [I.ruleBinder_open b hb, graph, I.ruleInstance_select _ (openedRuleTuple_typed hb)]
  have tuple : (fun i ↦ openedRuleTuple b (tupleSlots x i)) = (z :> fun j ↦ sf (b (x j))) := by
    funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  rw [tuple]
  exact nativeSetExpansion_ruleInstance_pure _ (fun i ↦ i.down ▸ hR) _ _

theorem open_test {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (ε p : Fin n) (b : Fin n → V) (hb : ∀ j,
  Term (b j)) :
    internalSetSyntacticFree ((nativeSetPredicateExpansion (constructibleTruthRow_typed
      ha)).ruleBinder b (test ε p)) =
      constructibleRowTruth a (sf (b ε)) z (sf (b p)) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  rw [I.ruleBinder_open b hb, test]
  exact SetSatisfactionNode.ruleInstance_rowTruth ha (openedRuleTuple b) (openedRuleTuple_typed
    hb) ε.succ 0 p.succ

/-- Any finite tuple may serve as the new bound assignment without
specifying a name for that tuple. The case proof sees its literal tuple
graph under a fresh witness; the target is shifted once. -/
theorem eliminate_tuple {m n : ℕ} {a Γ Q : V} (ha : a ∈ (ω : V)) (ε p : Fin n) (x : Fin m → Fin n)
    (b : Fin n → V) (hb : ∀ j,
      Term (b j)) (hΓ : IsInternalSetSequent Γ) (hQ : IsInternalSetOpenFormula Q)
    (ih : let g := nativeRuleInstance (quoteNativeTuple (z :> fun j ↦
      sf (b (x j)))) (quoteNativeTuple.dfn m)
      InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (insert (internalSetNeg g)
        (internalSetShiftSequent Γ))
        (constructibleRowTruth a (sf (b ε)) z (sf (b p))) (internalSetSyntacticShift Q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple b) (schema ε p x)) Q := by
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have h := expandedSinglePredicateZF_replay hR (expandedZF_graph_total x)
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro y hy; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hy)))
  have he := I.apply_ruleInstance (∃¹ graph x) hc (quoteNativeTuple_mem_function b (fun j ↦
    mem_internalSetTerms.mpr (hb j)))
  rw [I.ruleInstance_exs] at he
  rw [schema, I.ruleInstance_exs, I.ruleBinder_and]
  apply InternalSetSignedEquivalenceIn.exs_total_graph (I.ruleBinder_typed hb _)
    (I.ruleBinder_typed hb _) hQ he
  rw [open_graph hR x b hb, open_test ha ε p b hb]
  exact ih

end RankTaggedSchema
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowRealizedTerms -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

private theorem p2_freshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

/-- Specializing a closed fixed matrix can use an empty free environment:
the identity environment of nativeRuleAt supplies no additional readings. -/
theorem nativeRuleAt_eq_predicateCall {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (b : Fin n → V) (hb : ∀ i, Term (b i)) :
    nativeRuleAt b φ = internalSetPredicateCall ω 0 (quoteSetSemisentence φ) b := by
  have ht i := mem_internalSetTerms.mpr (hb i)
  exact internalSetSubst_eq_of_agree (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    zero_mem_ω zero_mem_ω (quoteInternalAssignment_valid b ht).2 (quoteInternalAssignment_valid b
      ht).2
    internalSetFreeIdentityMap_mem_function (IsInternalAssignment.empty _).2 (empty_subset _)
      (subset_refl _)
    (fun _ _ ↦ rfl) (fun _ h ↦ (not_mem_empty h).elim)

theorem nativeRuleAt_shift {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (b : Fin n → V) (hb : ∀ i,
  Term (b i)) :
    internalSetSyntacticShift (nativeRuleAt b φ) = nativeRuleAt (fun i ↦ s (b i)) φ := by
  rw [nativeRuleAt_eq_predicateCall φ b hb, nativeRuleAt_eq_predicateCall φ _ (fun i ↦
    (hb i).termFreeShift)]
  exact internalSetSyntacticShift_predicateCall b (isInternalSetFormula_quoteSetSemisentence ∅ φ) hb

/-- A positive derivation, as well as a signed comparison, can use a
temporary HF name and then discharge it without changing its side context. -/
theorem rowHFGuard_eliminate {Γ P : V} (c : V) (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula P)
    (h : Proves (insert (internalSetSyntacticShift P) (rowHFGuard c Γ))) :
    Proves (insert P Γ) := by
  apply (internalSetZFProvable_hfName_exists c).exists_name_elim_context
    (internalSetHFName_formula c) (hΓ.insert hp)
  rw [internalSetShiftSequent_insert]
  convert h using 1
  ext u
  simp [rowHFGuard, internalSetFreshGuard, or_left_comm]

theorem RealizedAssignment.entry_shiftGuard {Γ i x v : V} (hx : Term x) (hv : Term v)
    (h : Proves (insert (RealizedAssignment.entry i x v) Γ)) (c : V) :
    Proves (insert (RealizedAssignment.entry i (s x) (s v)) (rowHFGuard c Γ)) := by
  have hΓ := h.sequent.subset (show Γ ⊆ insert _ Γ by intro t ht; simp [ht])
  have hh := h.shift
  rw [internalSetShiftSequent_insert, RealizedAssignment.shift_entry i hx hv] at hh
  apply hh.weaken ((rowHFGuard_sequent c hΓ).insert (hh.sequent.2 _ (mem_insert.mpr (.inl rfl))))
  intro t ht
  rcases mem_insert.mp ht with rfl | ht
  · simp
  · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr ht)))

namespace NamedTermKind
def environment (k : NamedTermKind) (ε v : V) : V := match k with
  | .bound => v
  | .free => ε

/-- Read a free or bound variable from a realized slot in the native
proof context. The index can be an arbitrary internal natural, not just
a standard numeral. Its name is introduced and discharged within the proof. -/
theorem read_of_entry (k : NamedTermKind) {Γ i x ε v t ct : V}
    (hi : i ∈ (ω : V)) (hc : internalSetHFDecode ct = k.code i)
    (hx : Term x) (hε : Term ε) (hv : Term v) (ht : Term t)
    (hn : RowHFNameIn Γ t ct)
    (hRead : Proves (insert (RealizedAssignment.entry i x (k.environment ε v)) Γ)) :
    Proves (insert (nativeRuleAt ![x, ε, v, t] internalSetTermValue.dfn) Γ) := by
  obtain ⟨ci, _, hci⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega hi)
  have hΓ := hn.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  let b : Fin 4 → V := ![x, ε, v, t]
  have hb : ∀ j, Term (b j) := by
    simpa only [b, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
      using And.intro hx (And.intro hε (And.intro hv ht))
  have hp : IsInternalSetOpenFormula (nativeRuleAt b internalSetTermValue.dfn) := by
    rw [nativeRuleAt_eq_predicateCall _ b hb]
    exact (isInternalSetFormula_quoteSetSemisentence ∅ _).predicateCall zero_mem_ω hb
  apply rowHFGuard_eliminate ci hΓ hp
  rw [nativeRuleAt_shift _ b hb]
  let w : Fin 5 → V := ![s x, s ε, s v, s t, z]
  have hw : ∀ j, Term (w j) := by
    simp only [w, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
    exact ⟨hx.termFreeShift, hε.termFreeShift, hv.termFreeShift, ht.termFreeShift, p2_freshTerm⟩
  have hv' : Term (k.environment ε v) := by cases k <;> assumption
  have he := RealizedAssignment.entry_shiftGuard hx hv' hRead ci
  have hi' := rowHFGuard_name ci hΓ
  have hL := RealizedAssignment.lookup_hf hi hci hx.termFreeShift hv'.termFreeShift p2_freshTerm
    he hi'
  have L : w ∘ k.lookup = ![s x, s (k.environment ε v), z] :=
    by cases k <;> exact (Matrix.fun_eq_vec_three _)
  have H := k.replay_of_names w hw (rowHFGuard_sequent ci hΓ) (hc.trans (congrArg k.code hci).symm)
    (hn.shiftGuard ht ci) hi' (by rw [L]; exact hL)
  have E : (fun j ↦ s (b j)) = w ∘ termValue := by
    calc
      _ = ![s x, s ε, s v, s t] := (Matrix.fun_eq_vec_four _)
      _ = _ := (show w ∘ termValue = ![s x, s ε, s v, s t] from (Matrix.fun_eq_vec_four _)).symm
  rwa [E]

end NamedTermKind
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowTruthRelativized -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shifting an open specialization acts pointwise on *both* supplied maps.
The formula, depth and domain of source free names may all be nonstandard. -/
theorem internalSetSyntacticShift_subst_on {D n p b f : V} (hp : IsInternalSetFormula D n p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈
      internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetSyntacticShift (internalSetSubst (ω : V) 0 b f p) =
      internalSetSubst (ω : V) 0 (internalSetFreeShiftTuple b) (internalSetFreeShiftTuple f) p := by
  apply internalSetSubst_comp (D₁ := D) (D₂ := (ω : V)) (D₃ := D) hp
  exact ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω, hb, hf, (IsInternalAssignment.empty _).2,
    internalSetFreeShiftMap_mem_function, internalSetFreeShiftTuple_mem_function hb,
    internalSetFreeShiftTuple_mem_function hf, subset_refl _, subset_refl _, subset_refl _,
    fun _ hi ↦ (internalSetFreeShiftTuple_value hb hi).symm, fun _ hi ↦
      (internalSetFreeShiftTuple_value hf hi).symm⟩

namespace SetSatisfactionNode
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "z" => internalSetFvar (0 : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "sp" => internalSetSyntacticShift

/-- The binary case in a formula-induction proof. The recursive calls now
use the actual shifted free and bound maps, not a shift of an induction goal.
The native parent on the right is literally its specialized relativization. -/
theorem rowTruth_binary_relativized {Γ a ca ε A v p cp ct cu D n b f G x y : V} (disjunction : Bool)
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = (if disjunction then internalSetOr else internalSetAnd) x y)
    (hx : IsInternalSetFormula D n x) (hy : IsInternalSetFormula D n y)
    (hct : internalSetHFDecode ct = x) (hcu : internalSetHFDecode cu = y)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : let Δ := rowHFGuard cu (rowHFGuard ct Γ)
      RowHFNameIn Δ (sf (sf A)) ca → RowHFNameIn Δ (sf z) ct → RowHFNameIn Δ z cu →
      EqIn Δ (constructibleRowTruth a (sf (sf ε)) (sf (sf v)) (sf z))
        (internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G x)) ∧
      EqIn Δ (constructibleRowTruth a (sf (sf ε)) (sf (sf v)) z)
        (internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G y))) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetSubst (ω : V) 0 b f (internalSetRelativize
      G (internalSetHFDecode cp))) := by
  have he' := he
  rw [← hct, ← hcu] at he'
  have hg := hG.mono_free (empty_subset D)
  have hs {q : V} (hq : IsInternalSetFormula D n q) :
      sp (sp (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q))) =
        internalSetSubst (ω : V) 0 (sm (sm b)) (sm (sm f)) (internalSetRelativize G q) :=
    (congrArg sp (internalSetSyntacticShift_subst_on (hq.relativize hg) hb hf)).trans
      (internalSetSyntacticShift_subst_on (hq.relativize hg)
        (internalSetFreeShiftTuple_mem_function hb) (internalSetFreeShiftTuple_mem_function hf))
  have H := rowTruth_binary disjunction ha hca hε hA hv hp hNA hNP hr he'
    ((hx.relativize hg).subst zero_mem_ω hb hf) ((hy.relativize hg).subst zero_mem_ω hb hf)
    (by dsimp only; intro hN hL hR; rw [hs hx, hs hy]; exact ih hN hL hR)
  rw [he]
  cases disjunction
  · rw [ite_eq_right (by decide : ¬ (false = true)), internalSetRelativize_and, internalSetSubst,
    internalSetSubstAt_and zero_mem_ω]
    exact H
  · rw [ite_eq_left rfl, internalSetRelativize_or, internalSetSubst,
    internalSetSubstAt_or zero_mem_ω]
    exact H

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowRealizedAtoms -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "s" => internalSetTermFreeShift
local notation "z" => internalSetFvar (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

/-- One realized variable occurrence, either free or bound. The index is
an internal natural. No syntax-name hypothesis is part of this condition. -/
def RowVariableRead (Γ ε v t x : V) : Prop :=
  ∃ (k : NamedTermKind) (i : V), i ∈ (ω : V) ∧ t = k.code i ∧
    Proves (insert (RealizedAssignment.entry i x (k.environment ε v)) Γ)

namespace RowVariableRead

theorem of_maps {Γ ε v X n b f t : V} (hX : X ⊆ (ω : V))
    (ht : IsInternalSetTerm X n t)
    (hBound : ∀ i ∈ n, Proves (insert (RealizedAssignment.entry i (b ‘ i) v) Γ))
    (hFree : ∀ i ∈ X, Proves (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)) :
    RowVariableRead Γ ε v t (internalSetTermSubst b f t) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact ⟨.bound, i, IsOrdinal.ω.transitive _ ht.1 _ hi, rfl,
    (internalSetTermSubst_bvar _ _ i).symm ▸ hBound i hi⟩
  · exact ⟨.free, i, hX i hi, rfl, (internalSetTermSubst_fvar _ _ i).symm ▸ hFree i hi⟩

theorem hf {Γ ε v t x : V} (h : RowVariableRead Γ ε v t x) : t ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨k, i, hi, rfl, _⟩ := h
  have H := mem_cumulativeHierarchy_omega_of_mem_omega hi
  cases k
  · exact internalSetBvar_mem_cumulativeHierarchy_omega H
  · exact internalSetFvar_mem_cumulativeHierarchy_omega H

theorem shiftGuard {Γ ε v t x : V} (h : RowVariableRead Γ ε v t x)
    (hε : Term ε) (hv : Term v) (hx : Term x) (c : V) :
    RowVariableRead (rowHFGuard c Γ) (s ε) (s v) t (s x) := by
  obtain ⟨k, i, hi, rfl, H⟩ := h
  refine ⟨k, i, hi, rfl, ?_⟩
  cases k
  · exact RealizedAssignment.entry_shiftGuard hx hv H c
  · exact RealizedAssignment.entry_shiftGuard hx hε H c

theorem value {Γ ε v t x T c : V} (h : RowVariableRead Γ ε v t x)
    (hx : Term x) (hε : Term ε) (hv : Term v) (hT : Term T)
    (hc : internalSetHFDecode c = t) (hn : RowHFNameIn Γ T c) :
    Proves (insert (nativeRuleAt ![x, ε, v, T] internalSetTermValue.dfn) Γ) := by
  obtain ⟨k, i, hi, rfl, H⟩ := h
  exact k.read_of_entry hi hc hx hε hv hT hn H

end RowVariableRead

namespace RankTaggedAtom

private theorem p4_freshTerm : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

private theorem literal_shift (neg : Bool) (r x y : V) :
    internalSetSyntacticShift ((if neg then internalSetNRel else internalSetRel) r x y) =
    (if neg then internalSetNRel else internalSetRel) r (s x) (s y) := by
  cases neg
  · exact internalSetSyntacticShift_rel r x y
  · exact internalSetSyntacticShift_nrel r x y

/-- The induction base with both term names and both index names discharged.
The input proofs read only the slots used by the atom. -/
theorem rowTruth_literal (neg : Bool) {Γ a ca ε A v P cp r t u x y : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (hε : Term ε) (hA : Term A)
    (hv : Term v) (hP : Term P) (hx : Term x) (hy : Term y)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ P cp)
    (hc : rank (internalSetHFDecode cp) ∈ a) (hr : r ∈ (2 : V))
    (he : internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel) r t u)
    (ht : RowVariableRead Γ ε v t x) (hu : RowVariableRead Γ ε v u y) :
    EqIn Γ (constructibleRowTruth a ε v P) ((if neg then internalSetNRel else internalSetRel) r x
      y) := by
  obtain ⟨ct, _, hct⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega ht.hf
  obtain ⟨cu, _, hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hu.hf
  obtain ⟨R, rfl⟩ : ∃ R : Language.Set.Rel 2, setRelCode 2 R = r := by
    rcases (mem_two_iff r).mp hr with rfl | rfl
    · exact ⟨.eq, rfl⟩
    · exact ⟨.mem, rfl⟩
  have hΓ := hNA.sequent.subset (show Γ ⊆ insert _ Γ by intro q hq; simp [hq])
  have hLit : IsInternalSetOpenFormula ((if neg then internalSetNRel else internalSetRel)
    (setRelCode 2 R) x y) := by
    cases neg
    · exact isInternalSetFormula_rel_iff.mpr ⟨zero_mem_ω, hr, hx, hy⟩
    · exact isInternalSetFormula_nrel_iff.mpr ⟨zero_mem_ω, hr, hx, hy⟩
  apply InternalSetSignedEquivalenceIn.withTwoHFNames ct cu (constructibleRowTruth_open ha hε hv
    hP) hLit hΓ
  dsimp only
  intro hNT hNU
  rw [constructibleRowTruth_shift ha hε hv hP,
    constructibleRowTruth_shift ha hε.termFreeShift hv.termFreeShift hP.termFreeShift,
      literal_shift, literal_shift]
  let w : Fin 8 → V := ![s (s ε), s (s A), s (s v), s (s P), s z, z, s (s x), s (s y)]
  have hw : ∀ j, Term (w j) := by
    simp only [w, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
    exact ⟨hε.termFreeShift.termFreeShift, hA.termFreeShift.termFreeShift,
      hv.termFreeShift.termFreeShift,
      hP.termFreeShift.termFreeShift, p4_freshTerm.termFreeShift, p4_freshTerm,
        hx.termFreeShift.termFreeShift, hy.termFreeShift.termFreeShift⟩
  have L := (ht.shiftGuard hε hv hx ct).shiftGuard hε.termFreeShift hv.termFreeShift
    hx.termFreeShift cu
  have D := (hu.shiftGuard hε hv hy ct).shiftGuard hε.termFreeShift hv.termFreeShift
    hy.termFreeShift cu
  have hl : w ∘ leftSlots = ![s (s x), s (s ε), s (s v), s z] := (Matrix.fun_eq_vec_four _)
  have hd : w ∘ rightSlots = ![s (s y), s (s ε), s (s v), z] := (Matrix.fun_eq_vec_four _)
  have np := (hNP.shiftGuard hP ct).shiftGuard hP.termFreeShift cu
  apply constructibleRow_signed neg R ha hca w hw ((hNA.shiftGuard hA ct).shiftGuard
    hA.termFreeShift cu)
    ![cp, ct, cu] hc (by
      change internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel)
        (setRelCode 2 R) (internalSetHFDecode ct) (internalSetHFDecode cu)
      rw [hct, hcu]; exact he)
  · exact Fin.cases np (fun j ↦ Fin.cases hNT (fun k ↦ Fin.cases hNU (fun m ↦ Fin.elim0 m) k) j)
  · rw [hl]
    exact L.value hx.termFreeShift.termFreeShift hε.termFreeShift.termFreeShift
      hv.termFreeShift.termFreeShift p4_freshTerm.termFreeShift hct hNT
  · rw [hd]
    exact D.value hy.termFreeShift.termFreeShift hε.termFreeShift.termFreeShift
      hv.termFreeShift.termFreeShift p4_freshTerm hcu hNU

/-- Actual atomic case of relativized disquotation with arbitrary native
free and bound substitution maps. There are no auxiliary naming premises. -/
theorem rowTruth_atom_relativized (neg : Bool) {Γ a ca ε A v P cp G X n b f r t u : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (hε : Term ε) (hA : Term A)
    (hv : Term v) (hP : Term P) (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ P cp)
    (hc : rank (internalSetHFDecode cp) ∈ a) (hr : r ∈ (2 : V))
    (he : internalSetHFDecode cp = (if neg then internalSetNRel else internalSetRel) r t u)
    (hX : X ⊆ (ω : V)) (ht : IsInternalSetTerm X n t) (hu : IsInternalSetTerm X n u)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hBound : ∀ i ∈ n, Proves (insert (RealizedAssignment.entry i (b ‘ i) v) Γ))
    (hFree : ∀ i ∈ X, Proves (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)) :
    EqIn Γ (constructibleRowTruth a ε v P)
      (internalSetSubst ω 0 b f (internalSetRelativize G (internalSetHFDecode cp))) := by
  have H := rowTruth_literal neg ha hca hε hA hv hP (ht.subst hb hf) (hu.subst hb hf) hNA hNP hc
    hr he
    (RowVariableRead.of_maps hX ht hBound hFree) (RowVariableRead.of_maps hX hu hBound hFree)
  rw [he]
  cases neg
  · rw [ite_eq_right (by decide : ¬ false = true), internalSetRelativize_rel, internalSetSubst,
    internalSetSubstAt_rel zero_mem_ω]
    simpa only [internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero,
      Bool.false_eq_true, ite_false] using H
  · rw [ite_eq_left rfl, internalSetRelativize_nrel, internalSetSubst,
    internalSetSubstAt_nrel zero_mem_ω]
    simpa only [internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero, ite_true] using H

end RankTaggedAtom
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaGuards -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation

/-- A local, named grammar certificate for a native schema body. Neither
the support nor the parse certificate has to occur in the context. -/
def schemaBodyCertificateMatrix (n : ℕ) : Semisentence ℒₛₑₜ 2 :=
  (boundedInternalSetNaturalFreeFormulaWitness n).subst ![#1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_schemaBodyCertificateMatrix (n : ℕ) (e : Fin 2 → V) :
    V ⊧/e (schemaBodyCertificateMatrix n) ↔ V ⊧/![e 1,
      e 0] (boundedInternalSetNaturalFreeFormulaWitness n) := by
  rw [schemaBodyCertificateMatrix, Semiformula.eval_substs]
  apply Eq.to_iff
  apply congrArg (fun u ↦
    Semiformula.Evalb (M := V) u (boundedInternalSetNaturalFreeFormulaWitness n))
  exact (Matrix.fun_eq_vec_two _)

private theorem schemaBodyCertificate_sound (n : ℕ) :
    𝗭𝗙 ⊢ ∀¹* ((∃¹ (schemaBodyCertificateMatrix n)) 🡒 nativeSchemaBodyFormula n) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp only [models_iff, Semiformula.eval_allClosure, LogicalConnective.HomClass.map_imply,
    Semiformula.eval_ex, eval_schemaBodyCertificateMatrix]
  intro e h
  obtain ⟨W, hW⟩ := h
  exact ((nativeSchemaBodyFormula.defined n).iff e).mpr
    (boundedInternalSetNaturalFreeFormulaWitness_sound n hW)

/-- Supply the *native proof* that a named body is grammatical, as required
by the actual Separation and Replacement row clauses. Its bound arity is
fixed, but its formula depth and free-variable support may be nonstandard. -/
theorem rowSchemaBody_of_name (n : ℕ) {Γ c t : V} (ht : IsInternalSetTerm (ω : V) 0 t)
    (hp : IsInternalSetFormula (ω : V) (n : V) (internalSetHFDecode c)) (hn : RowHFNameIn Γ t c) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![t]
      (nativeSchemaBodyFormula n)) Γ) := by
  obtain ⟨W, hW, hpW⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWitness n hp
  have hΓ := hn.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  have cert : HFWitnessedInstance V (∃¹ (schemaBodyCertificateMatrix n)) ![internalSetHFDecode c] :=
    .exs hW (.bounded ((boundedInternalSetNaturalFreeFormulaWitness_membershipBounded n).subst _)
      ((eval_schemaBodyCertificateMatrix n _).mpr hpW))
  let b : Fin 1 → V := ![t]
  have hb : ∀ i, b i ∈ internalSetTerms (ω : V) 0 :=
    Fin.cases (mem_internalSetTerms.mpr ht) (fun j ↦ Fin.elim0 j)
  have H := (quoteInternalAssignment_valid b hb).2
  have nz : (quoteInternalAssignment (internalSetTerms (ω : V) 0) b) ‘ (0 : V) = t :=
    quoteInternalAssignment_value b hb 0
  have hc := cert.nativeRule ![c] (Fin.cases rfl (fun j ↦ Fin.elim0 j)) H hΓ
    (Fin.cases ((nz.symm ▸ hn) : RowHFNameIn Γ ((quoteInternalAssignment _ b) ‘ (0 : V)) c) (fun
      j ↦ Fin.elim0 j))
  have h := nativeZFRule_replay _ (schemaBodyCertificate_sound n) hΓ H
  rw [nativeRuleInstance_imp] at h
  exact h.modusPonens_context hc

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowComparisonInduction -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed coding of the six inputs to an optional proof-environment invariant.
Packing avoids any requirement on the internal sizes of the two assignments. -/
noncomputable def rowComparisonInput (Γ n b f ε v : V) : V := ⟨Γ, ⟨n, ⟨b, ⟨f, ⟨ε, v⟩ₖ⟩ₖ⟩ₖ⟩ₖ⟩ₖ

local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple

/-- Native disquotation with arbitrary substitutions. The same rank marker
bounds the whole syntax tree; its name and the input formula's name are
derivations in the current sequent. No proof of a global truth predicate
is included in the hypotheses. -/
def ConstructibleRowComparison (Adm : V → Prop) (G D a ca n q : V) : Prop :=
  ∀ Γ b f ε v A p c : V,
    b ∈ internalSetTerms (ω : V) 0 ^ n → f ∈ internalSetTerms (ω : V) 0 ^ D →
    Term ε → Term v → Term A → Term p →
    Adm (rowComparisonInput Γ n b f ε v) →
    RowHFNameIn Γ A ca → internalSetHFDecode c = q → RowHFNameIn Γ p c → rank q ∈ a →
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetSubst ω 0 b f (internalSetRelativize G q))

theorem constructibleRowComparison_definable (Adm : V →
  Prop) (hAdm : ℒₛₑₜ-predicate[V] Adm) (G D a ca : V) :
    ℒₛₑₜ-relation[V] (ConstructibleRowComparison Adm G D a ca) := by
  let := hAdm
  let : ℒₛₑₜ-relation₄[V] InternalSetSignedEquivalenceIn :=
    InternalSetSignedEquivalenceIn.defined.to_definable
  unfold ConstructibleRowComparison rowComparisonInput RowHFNameIn
  iterate 8 apply Language.Definable.all
  iterate 11
    apply Language.Definable.imp
    · zdef
  exact Language.DefinableRel₄.comp (P := InternalSetSignedEquivalenceIn)
    (.const (internalSetZFAxioms : V)) (.projection 7)
    (Language.DefinableFunction₄.comp (F :=
      constructibleRowTruth) (.const a) (.projection 4) (.projection 3) (.projection 1))
    (Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const (0 : V))
      (.projection 6) (.projection 5) (Language.DefinableFunction₂.comp (F :=
        internalSetRelativize) (.const G) (.projection 9)))

/-- Preservation required to open HF names. This is a property of the
proof environment, not a coherence condition for the truth row. -/
def RowComparisonAdmitsFresh (Adm : V → Prop) : Prop :=
  ∀ (Γ n b f ε v c : V), Adm (rowComparisonInput Γ n b f ε v) →
    Adm (rowComparisonInput (rowHFGuard c Γ) n (sm b) (sm f) (sf ε) (sf v))

namespace ConstructibleRowComparison
open SetSatisfactionNode

private theorem constantCase (verum : Bool) (Adm : V → Prop) {G D a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) (n : V) :
    ConstructibleRowComparison Adm G D a ca n (if verum then internalSetVerum else
      internalSetFalsum) := by
  intro Γ b f ε v A p c _ _ hε hv hA hp _ hNA hc hNP hr
  rw [← hc] at hr
  cases verum
  · have H := rowTruth_falsum_named ha hca hε hA hv hp hNA hNP hr hc
    change EqIn Γ _ (internalSetSubst (ω : V) 0 b f (internalSetRelativize G internalSetFalsum))
    rw [internalSetRelativize_falsum, internalSetSubst, internalSetSubstAt_falsum zero_mem_ω]
    exact H
  · have H := rowTruth_verum_named ha hca hε hA hv hp hNA hNP hr hc
    change EqIn Γ _ (internalSetSubst (ω : V) 0 b f (internalSetRelativize G internalSetVerum))
    rw [internalSetRelativize_verum, internalSetSubst, internalSetSubstAt_verum zero_mem_ω]
    exact H

private theorem binaryCase (disjunction : Bool) {Adm : V →
  Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca n x y : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hx : IsInternalSetFormula D n x) (hy :
      IsInternalSetFormula D n y)
    (ihx : ConstructibleRowComparison Adm G D a ca n x) (ihy : ConstructibleRowComparison Adm G D
      a ca n y) :
    ConstructibleRowComparison Adm G D a ca n ((if disjunction then internalSetOr else
      internalSetAnd) x y) := by
  intro Γ b f ε v A p c hb hf hε hv hA hp hAdm hNA hc hNP hr
  have hrx : rank x ∈ a :=
    (IsOrdinal.nat ha).transitive _ hr _ (by
      cases disjunction
      · exact rank_lt_internalSetAnd_left x y
      · exact rank_lt_internalSetOr_left x y)
  have hry : rank y ∈ a :=
    (IsOrdinal.nat ha).transitive _ hr _ (by
      cases disjunction
      · exact rank_lt_internalSetAnd_right x y
      · exact rank_lt_internalSetOr_right x y)
  obtain ⟨ct, _, hct⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive a ha _ hrx))
  obtain ⟨cu, _, hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive a ha _ hry))
  rw [← hc] at hr ⊢
  apply rowTruth_binary_relativized disjunction ha hca hε hA hv hp hNA hNP hr hc hx hy hct hcu hG
    hb hf
  dsimp only
  intro hName ht hu
  have hAdm' := fresh _ _ _ _ _ _ cu (fresh _ _ _ _ _ _ ct hAdm)
  have hb' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hb)
  have hf' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hf)
  have hZ : Term (internalSetFvar (0 : V)) := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,
    zero_mem_ω⟩
  exact ⟨ihx _ _ _ _ _ _ _ ct hb' hf' hε.termFreeShift.termFreeShift
    hv.termFreeShift.termFreeShift hA.termFreeShift.termFreeShift hZ.termFreeShift hAdm' hName
      hct ht hrx,
    ihy _ _ _ _ _ _ _ cu hb' hf' hε.termFreeShift.termFreeShift hv.termFreeShift.termFreeShift
      hA.termFreeShift.termFreeShift hZ hAdm' hName hcu hu hry⟩

/-- Only the atomic and truly quantified cases remain as callbacks. The
Boolean cases, including the opening and discharge of fresh child names,
are proved here and are not assumptions. Induction is internal, so it
covers nonstandard finite input syntax as well as standard quotations. -/
theorem of_atoms_and_binders {Adm : V →
  Prop} (hAdm : ℒₛₑₜ-predicate[V] Adm) (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca : V} (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (atoms : ∀ (negative : Bool) n r t u, n ∈ (ω : V) → r ∈ (2 : V) →
      IsInternalSetTerm D n t → IsInternalSetTerm D n u →
      ConstructibleRowComparison Adm G D a ca n ((if negative then internalSetNRel else
        internalSetRel) r t u))
    (binders : ∀ (existential : Bool) n q, n ∈ (ω : V) → IsInternalSetFormula D (succ n) q →
      ConstructibleRowComparison Adm G D a ca (succ n) q →
      ConstructibleRowComparison Adm G D a ca n ((if existential then internalSetExs else
        internalSetAll) q))
    {n q : V} (hq : IsInternalSetFormula D n q) : ConstructibleRowComparison Adm G D a ca n q :=
  IsInternalSetFormula.induction _ (constructibleRowComparison_definable Adm hAdm G D a ca)
    (atoms false) (atoms true) (fun n _ ↦ constantCase true Adm ha hca n) (fun n _ ↦
      constantCase false Adm ha hca n)
    (fun _ _ _ ↦ binaryCase false fresh ha hca hG) (fun _ _ _ ↦ binaryCase true fresh ha hca hG)
    (binders false) (binders true) hq

end ConstructibleRowComparison
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportAssignments -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
namespace RankTaggedBinder
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "PIn" => fun Γ p : V ↦ InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "S" => internalSetSyntacticShift
local notation "z" => internalSetFvar (0 : V)

private theorem shiftGuarded {Γ p g : V} (h : PIn Γ p) (hg : IsInternalSetOpenFormula g) :
    PIn (insert g (internalSetShiftSequent Γ)) (S p) := by
  have hΓ := h.sequent.subset (show Γ ⊆ insert p Γ by intro x hx; simp [hx])
  have hh := h.shift
  rw [internalSetShiftSequent_insert] at hh
  exact hh.weaken ((hΓ.shift.insert hg).insert ((h.sequent.2 p (by simp)).syntacticShift)) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · simp [hx])

private theorem fresh_typed : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩

theorem graphAt_open (b : Fin 7 → V) (hv : Term (b 2)) : IsInternalSetOpenFormula (graphAt b) := by
  have h : ∀ i : Fin 3, Term ((![z, sf z, sf (sf (b 2))] : Fin 3 → V) i) := by
    simp only [Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
    exact ⟨fresh_typed, fresh_typed.termFreeShift, hv.termFreeShift.termFreeShift⟩
  exact (isInternalSetFormula_quoteSetSemisentence (ω : V) internalSetIntrinsicPrepend.dfn).subst
    zero_mem_ω
    (quoteNativeTuple_mem_function _ (fun i ↦
      mem_internalSetTerms.mpr (h i))) internalSetFreeIdentityMap_mem_function

theorem outerContext_sequent {Γ : V} (hΓ : IsInternalSetSequent Γ) : IsInternalSetSequent
  (outerContext Γ) :=
  hΓ.shift.insert ((isInternalSetFormula_quoteSetSemisentence (ω : V)
    isConstructibleFormula).syntacticFree.neg)

theorem innerContext_sequent {Γ : V} (b : Fin 7 →
  V) (hΓ : IsInternalSetSequent Γ) (hv : Term (b 2)) :
    IsInternalSetSequent (innerContext Γ b) :=
  (outerContext_sequent hΓ).shift.insert (graphAt_open b hv).neg

theorem graphAt_proof {Γ : V} (b : Fin 7 → V) (hΓ : IsInternalSetSequent Γ) (hv : Term (b 2)) :
    PIn (innerContext Γ b) (graphAt b) :=
  internalSetTaitProvable_closed (p :=
    graphAt b) ((innerContext_sequent b hΓ hv).insert (graphAt_open b hv)) (by simp)
    (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))

theorem inner_shift {Γ p : V} (b : Fin 7 → V) (hv : Term (b 2)) (h : PIn Γ p) :
    PIn (innerContext Γ b) (S (S p)) :=
  shiftGuarded (shiftGuarded h ((isInternalSetFormula_quoteSetSemisentence (ω : V)
    isConstructibleFormula).syntacticFree.neg))
    (graphAt_open b hv).neg

theorem childName_shift {Γ p : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2)) (h : PIn Γ p) :
    PIn (innerContext (rowHFGuard c Γ) b) (S (S (S p))) := by
  apply inner_shift b hv
  exact shiftGuarded h (((internalSetHFName_formula c).mono_free (empty_subset _)).syntacticSubst
    fresh_typed).neg

theorem inner_hfName {Γ x c : V} (b : Fin 7 →
  V) (hv : Term (b 2)) (hx : Term x) (h : RowHFNameIn Γ x c) :
    RowHFNameIn (innerContext Γ b) (sf (sf x)) c := by
  have hh := inner_shift b hv h
  rwa [internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) hx,
    internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) hx.termFreeShift] at hh

theorem childName_realized {Γ m d v : V} (c : V) (b : Fin 7 →
  V) (hv : Term (b 2)) (h : InternalSetRealizedAssignment Γ m d v) :
    InternalSetRealizedAssignment (innerContext (rowHFGuard c Γ) b) m (sm (sm (sm d))) (sf (sf
      (sf v))) := by
  let H := h.shift.weaken (rowHFGuard_sequent c h.1) (by intro x hx; exact mem_insert.mpr (.inr hx))
  let K := H.shift.weaken (outerContext_sequent H.1) (by intro x hx; exact mem_insert.mpr (.inr hx))
  exact K.shift.weaken (innerContext_sequent b H.1 hv) (by intro x hx; exact mem_insert.mpr (.inr
    hx))

/-- Free assignments need no natural-number domain. Only individual
readbacks in D are transported through the three native name shifts. -/
theorem childName_free_entry {Γ D f ε : V} (c : V) (b : Fin 7 → V) (hv : Term (b 2))
    (hε : Term ε) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) {i : V} (hi : i ∈ D)
    (h : PIn Γ (RealizedAssignment.entry i (f ‘ i) ε)) :
    PIn (innerContext (rowHFGuard c Γ) b) (RealizedAssignment.entry i ((sm (sm (sm f))) ‘ i) (sf
      (sf (sf ε)))) := by
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hf _ (value_mem_range hf hi))
  have hh := childName_shift c b hv h
  rw [RealizedAssignment.shift_entry i ht hε,
    RealizedAssignment.shift_entry i ht.termFreeShift hε.termFreeShift,
    RealizedAssignment.shift_entry i ht.termFreeShift.termFreeShift
      hε.termFreeShift.termFreeShift] at hh
  rwa [internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function
    (internalSetFreeShiftTuple_mem_function hf)) hi,
    internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function hf) hi,
      internalSetFreeShiftTuple_value hf hi]

theorem nativeRuleInstance_tuple_shift {m : ℕ} (φ : Semisentence ℒₛₑₜ m) (b : Fin m →
  V) (hb : ∀ i, Term (b i)) :
    S (nativeRuleInstance (quoteNativeTuple b) φ) = nativeRuleInstance (quoteNativeTuple (fun i ↦
      sf (b i))) φ := by
  unfold nativeRuleInstance
  rw [quoteNativeTuple_eq_quoteInternalAssignment b (fun i ↦ mem_internalSetTerms.mpr (hb i)),
    quoteNativeTuple_eq_quoteInternalAssignment _ (fun i ↦
      mem_internalSetTerms.mpr (hb i).termFreeShift)]
  exact internalSetSyntacticShift_subst_quote b (isInternalSetFormula_quoteSetSemisentence (∅ :
    V) φ) hb

theorem childName_unary {Γ v : V} (c : V) (b : Fin 7 →
  V) (hv : Term (b 2)) (ht : Term v) (φ : Semisentence ℒₛₑₜ 1)
    (h : PIn Γ (nativeRuleInstance (quoteNativeTuple ![v]) φ)) :
    PIn (innerContext (rowHFGuard c Γ) b) (nativeRuleInstance (quoteNativeTuple ![sf (sf (sf
      v))]) φ) := by
  have same (x : V) (hx : Term x) : S (nativeRuleInstance (quoteNativeTuple ![x]) φ) =
      nativeRuleInstance (quoteNativeTuple ![sf x]) φ := by
    rw [nativeRuleInstance_tuple_shift φ ![x] (fun i ↦ by simpa only [Fin.eq_zero i,
      Matrix.cons_val_zero] using hx)]
    exact congrArg (fun y ↦ nativeRuleInstance (quoteNativeTuple y) φ) (Matrix.fun_eq_vec_one _)
  have hh := childName_shift c b hv h
  rwa [same v ht, same (sf v) ht.termFreeShift,
    same (sf (sf v)) ht.termFreeShift.termFreeShift] at hh

end RankTaggedBinder
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportRow -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem tuple_ext_values {D A b f : V} (hb : b ∈ A ^ D) (hf : f ∈ A ^ D)
    (h : ∀ i ∈ D, b ‘ i = f ‘ i) : b = f := by
  let := IsFunction.of_mem hf
  apply function_ext hb hf
  intro i hi t _ hit
  exact (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hf).symm ▸ hi)).mp
    ((h i hi).symm.trans (value_eq_of_kpair_mem hb hit))

theorem internalSetOpenedFreeMap_eq_freeShiftTuple {D f : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) : internalSetOpenedFreeMap f =
      internalSetFreeShiftTuple f := by
  apply tuple_ext_values (internalSetOpenedFreeMap_mem_function hf)
    (internalSetFreeShiftTuple_mem_function hf)
  intro x hx; rw [internalSetOpenedFreeMap_value hf hx, internalSetFreeShiftTuple_value hf hx]

/-- After opening both w and the assignment q, index zero of the object
assignment refers to w (now free name one), never to the newer q. -/
theorem internalSetFreeShiftTuple_openedBoundMap {n d : V} (hn : n ∈ (ω : V))
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetFreeShiftTuple (internalSetOpenedBoundMap d) =
      internalSetBoundCons n (internalSetTermFreeShift (internalSetFvar 0))
        (internalSetFreeShiftTuple (internalSetFreeShiftTuple d)) := by
  have hz : IsInternalSetTerm (ω : V) 0 (internalSetFvar 0) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hs := internalSetOpenedBoundMap_mem_function hn hd
  have ht := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function hd)
  apply tuple_ext_values (internalSetFreeShiftTuple_mem_function hs)
    (internalSetBoundCons_mem_function hn ht hz.termFreeShift)
  intro x hx
  rw [internalSetFreeShiftTuple_value hs hx]
  rcases internalAssignmentIndex_cases hn hx with rfl | ⟨j, hj, rfl⟩
  · rw [internalSetOpenedBoundMap_zero hn hd, internalSetBoundCons_zero hn ht hz.termFreeShift]
  · rw [internalSetOpenedBoundMap_succ hn hd hj,
    internalSetBoundCons_succ hn ht hz.termFreeShift hj,
      internalSetFreeShiftTuple_value (internalSetFreeShiftTuple_mem_function hd) hj,
        internalSetFreeShiftTuple_value hd hj]

namespace RankTaggedBinder
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "s" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)

def nodeTuple (ε A v t u : V) : Fin 7 → V := ![ε, A, v, t, t, t, u]

private def Kind.names (k : Kind) (cp cu : V) : Fin k.node.constructorArity → V :=
  match k with | .all => ![cp, cu] | .exs => ![cp, cu]

/-- With the child name available, the actual row call reduces in the
same context. Both target substitution maps are those of the intended
recursive call, not maps merely known to agree in object semantics. -/
theorem row_named (k : Kind) {Γ a ca ε A v t cp u cu D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t) (hu : Term u)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp) (hnu : RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p) (hChild : internalSetHFDecode cu = p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : EqIn (innerContext Γ (nodeTuple ε A v t u)) (constructibleRowTruth a (s (s ε)) z (s (s
      u)))
      (internalSetSubst (ω : V) 0 (internalSetBoundCons n (s z) (sm (sm d))) (sm (sm f))
        (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize
      G (k.quant p))) := by
  let b := nodeTuple ε A v t u
  have hb : ∀ i, Term (b i) := by
    simp only [b, nodeTuple, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]
    exact ⟨hε, hA, hv, ht, ht, ht, hu⟩
  have cRank : rank (internalSetHFDecode (k.names cp cu k.node.rankTaggedParentField)) ∈ a :=
    by cases k <;> exact hr
  have cShape : V ⊧/(fun i ↦ internalSetHFDecode (k.names cp cu i)) k.node.constructorMatrix := by
    cases k
    · exact (eval_boundedInternalSetAll_iff _).mpr
        (by simpa [Kind.names, Kind.quant, hChild] using hParent)
    · exact (eval_boundedInternalSetExs_iff _).mpr
        (by simpa [Kind.names, Kind.quant, hChild] using hParent)
  have cNames (i) : RowHFNameIn Γ (b (k.node.rankTaggedCtorSlots i)) (k.names cp cu i) := by
    cases k <;> exact Fin.cases hnt (fun j ↦ Fin.cases hnu (fun l ↦ Fin.elim0 l) j) i
  have hrule := k.node.namedReduction ha hca b hb hna (k.names cp cu) cRank cShape cNames
  have hΓ := hna.sequent.subset (show Γ ⊆
    insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  apply hrule.trans (reduct_transport k (constructibleTruthRow_typed ha) b hb hΓ hp hd hf ?_)
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSyntacticShift_subst_on (hp.relativize
    (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula))
    (internalSetOpenedBoundMap_mem_function hn hd) (internalSetOpenedFreeMap_mem_function hf),
    internalSetFreeShiftTuple_openedBoundMap hn hd, internalSetOpenedFreeMap_eq_freeShiftTuple hf]
  exact ih

/-- One extra code-name eigenvariable is discharged outside the two actual
binders. Only an HF presentation of the child is needed, not an ambient
term naming it. The callback receives both naming proofs already shifted
into the context one step before the quantified body. -/
theorem row_fresh (k : Kind) {Γ a ca ε A v t cp cu D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p) (hChild : internalSetHFDecode cu = p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (ih : let E := rowHFGuard cu Γ
      let b := nodeTuple (s ε) (s A) (s v) (s t) z
      RowHFNameIn E (s A) ca → RowHFNameIn E z cu →
      EqIn (innerContext E b) (constructibleRowTruth a (s (s (s ε))) z (s (s z)))
        (internalSetSubst (ω : V) 0 (internalSetBoundCons n (s z) (sm (sm (sm d)))) (sm (sm (sm
          f))) (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize
      G (k.quant p))) := by
  have hΓ := hna.sequent.subset (show Γ ⊆
    insert (internalSetSyntacticSubst A (internalSetHFName ca)) Γ by intro x hx; simp [hx])
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hP : IsInternalSetFormula D n (k.quant p) := by
    cases k with
    | all => exact isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩
    | exs => exact isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩
  have hG := isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula
  apply InternalSetSignedEquivalenceIn.eliminateHFName cu (constructibleRowTruth_open ha hε hv ht)
    ((hP.relativize hG).subst zero_mem_ω hd hf) hΓ
  rw [constructibleRowTruth_shift ha hε hv ht,
    internalSetSyntacticShift_subst_on (hP.relativize hG) hd hf]
  have hna' := hna.shiftGuard hA cu
  have hnt' := hnt.shiftGuard ht cu
  have hnu' := rowHFGuard_name cu hΓ
  exact row_named k ha hca hε.termFreeShift hA.termFreeShift hv.termFreeShift ht.termFreeShift
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩) hna' hnt' hnu' hr hp hParent hChild
    (internalSetFreeShiftTuple_mem_function hd) (internalSetFreeShiftTuple_mem_function hf) (ih
      hna' hnu')

end RankTaggedBinder
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowSchemaMatrices -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- The fixed Separation template, with its hole filled by the unary
row projection. Slots are the free environment, rank marker and body code. -/
def rankTaggedSeparationAt : Semisentence S₄ 3 :=
  let C := isConstructibleFormula.lMap ι
  “ε a p. ∀ X, !C X → ∃ Y, !C Y ∧ ∀ z, !C z →
    (z ∈ Y ↔ (z ∈ X ∧ !rankTaggedSchemaUnary ε z p))”

/-- The premise is global unique existence in L, not functionality just
on X. This is the premise of the project's actual Replacement template. -/
def rankTaggedReplacementAt : Semisentence S₄ 3 :=
  let C := isConstructibleFormula.lMap ι
  let B := rankTaggedSchemaBinary
  let F : Semisentence S₄ 3 := “ε a p. ∀ x, !C x → ∃ y, !C y ∧
    (!B ε x y p ∧ ∀ z, !C z → (!B ε x z p → z = y))”
  let S : Semisentence S₄ 3 := “ε a p. ∀ X, !C X → ∃ Y, !C Y ∧ ∀ y, !C y →
    (y ∈ Y ↔ ∃ x, !C x ∧ (x ∈ X ∧ !B ε x y p))”
  F 🡒 S

namespace RankTaggedSchema

def matrix (replacement : Bool) : Semisentence S₄ 3 :=
  if replacement then rankTaggedReplacementAt else rankTaggedSeparationAt

def arity (replacement : Bool) : ℕ := if replacement then 2 else 1

private def M : Semisentence S₄ 3 :=
  Rew.subst (fun i ↦ (.bvar ((![0, 1] : Fin 2 → Fin 3) i) : ClosedSemiterm S₄ 3)) ▹ rankTaggedRank
private def E : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![0] nativeSchemaEnvironmentFormula
private def P (n : ℕ) : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![2] (nativeSchemaBodyFormula n)
private def B : Semisentence ℒₛₑₜ 3 := projectRuleFormula ![2, 1] rankTaggedBelow

private def rule (repl : Bool) : Semisentence S₄ 3 :=
  M 🡒 (E.lMap ι 🡒 ((P (arity repl)).lMap ι 🡒 (B.lMap ι 🡒 matrix repl)))

private theorem rule_provable (repl : Bool) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢
      constructibleRankTaggedSchemas 🡒 ∀¹* (rule repl) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro V _ _ s _ _ _ _ hstd
  let : Fact (s.lMap ι = standardStructure V) := ⟨hstd⟩
  let := rankTaggedRank_defined s hstd
  let := rankTaggedTruth_defined s hstd
  let rel := s.rel (Language.singleSetRelationSymbol 4)
  let : ℒₛₑₜ-predicate[V] IsConstructible via isConstructibleFormula :=
    ⟨fun e ↦ eval_isConstructibleFormula e Empty.elim⟩
  let : ℒₛₑₜ-relation[V] (fun p a ↦ rank p ∈ a) via rankTaggedBelow := ⟨fun e ↦
    by simp [rankTaggedBelow]⟩
  let : S₄-relation₃[V] (fun ε x p ↦ rel ![0, ε, quoteNativeTuple ![x],
    p]) via rankTaggedSchemaUnary :=
    ⟨fun e ↦ by
      have h : (fun _ : Fin 1 ↦ e 1) = ![e 1] := (Matrix.fun_eq_vec_one _)
      simp [rankTaggedSchemaUnary, rel, h]⟩
  let : S₄-relation₄[V] (fun ε x y p ↦ rel ![0, ε, quoteNativeTuple ![x, y],
    p]) via rankTaggedSchemaBinary :=
    ⟨fun e ↦ by simp [rankTaggedSchemaBinary, rel]⟩
  simp only [models_iff, LogicalConnective.HomClass.map_imply,
    eval_constructibleRankTaggedSchemas hstd, Semiformula.eval_allClosure]
  intro H e
  cases repl
  · suffices rel ![1, e 0, e 1, e 1] → e 0 ∈ range (e 0) ^ (ω : V) →
        (∀ z ∈ range (e 0), IsConstructible z) → IsInternalSetFormula (ω : V) (1 : V) (e 2) →
        rank (e 2) ∈ e 1 → ∀ X : V, IsConstructible X → ∃ Y : V, IsConstructible Y ∧
          ∀ z : V, IsConstructible z →
            (z ∈ Y ↔ z ∈ X ∧ rel ![0, e 0, quoteNativeTuple ![z], e 2]) by
      simpa [rule, M, E, P, B, projectRuleFormula, arity, matrix, rankTaggedSeparationAt,
        Semiformula.eval_substs, eval_lMap_eq_standard hstd, rel] using this
    intro hm he heL hp hr X hX
    obtain ⟨Y, hY, h⟩ := (H _ _ hm he heL X hX).1 _ hp hr
    exact ⟨Y, hY, fun z _ ↦ h z⟩
  · suffices rel ![1, e 0, e 1, e 1] → e 0 ∈ range (e 0) ^ (ω : V) →
        (∀ z ∈ range (e 0), IsConstructible z) → IsInternalSetFormula (ω : V) (2 : V) (e 2) →
        rank (e 2) ∈ e 1 →
        (∀ x : V, IsConstructible x → ∃ y : V, IsConstructible y ∧
          rel ![0, e 0, quoteNativeTuple ![x, y], e 2] ∧
          ∀ z : V, IsConstructible z → rel ![0, e 0, quoteNativeTuple ![x, z], e 2] → z = y) →
        ∀ X : V, IsConstructible X → ∃ Y : V, IsConstructible Y ∧
          ∀ y : V, IsConstructible y →
            (y ∈ Y ↔ ∃ x : V, IsConstructible x ∧ x ∈ X ∧
              rel ![0, e 0, quoteNativeTuple ![x, y], e 2]) by
      simpa [rule, M, E, P, B, projectRuleFormula, arity, matrix, rankTaggedReplacementAt,
        Semiformula.eval_substs, eval_lMap_eq_standard hstd, rel] using this
    intro hm he heL hp hr unique X hX
    obtain ⟨Y, hY, h⟩ := (H _ _ hm he heL X hX).2 _ hp hr (fun x hx y z hy hz hxy hxz ↦ by
      obtain ⟨w, _, _, hw⟩ := unique x (hX.mem hx)
      exact (hw y hy hxy).trans (hw z hz hxz).symm)
    refine ⟨Y, hY, fun y hy ↦ ?_⟩
    constructor
    · intro hmem
      obtain ⟨x, hx, hxy⟩ := ((h y).mp hmem).2
      exact ⟨x, hX.mem hx, hx, hxy⟩
    · rintro ⟨x, _, hx, hxy⟩
      exact (h y).mpr ⟨hy, x, hx, hxy⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "Proves" => InternalSetTaitProvable (internalSetZFAxioms : V)

/-- The actual row supplies a derivation of the entire guarded outer schema
matrix at the given environment and body code. Its schema-typing and rank
guards are proved here, not assumed as native provability oracles. -/
theorem matrix_proof (repl : Bool) {a ca c ε A p Γ : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hp : IsInternalSetFormula (ω : V) (arity repl : V) (internalSetHFDecode c))
    (hRank : rank (internalSetHFDecode c) ∈ a)
    (hε : Term ε) (hA : Term A) (hP : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p c)
    (env : Proves (insert (nativeRuleAt ![ε] nativeSchemaEnvironmentFormula) Γ)) :
    Proves (insert ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
      (quoteNativeTuple ![ε, A, p]) (matrix repl)) Γ) := by
  let w : Fin 3 → V := ![ε, A, p]
  have hw : ∀ j, Term (w j) := by
    simpa only [w, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.forall_fin_zero, and_true]
      using And.intro hε (And.intro hA hP)
  have ht j := mem_internalSetTerms.mpr (hw j)
  have hb := quoteNativeTuple_mem_function w ht
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have hΓ := hNA.sequent.subset (show Γ ⊆ insert _ Γ by intro u hu; simp [hu])
  have liftProof {D : V} (h : InternalSetTaitProvable (internalSetZFAxioms : V) {D}) : Proves
    (insert D Γ) :=
    h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
      (by intro u hu; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hu)))
  have ruleProof := expandedSinglePredicateZF_replay hR (rule_provable repl)
  rw [NativeSetRelationAssignment.value_sentence_imp] at ruleProof
  have schemaProof : InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas
    (constructibleTruthRow a)) :=
    (nativeZFProvable_constructibleRankIteration_certificates ha).2
  rw [schematicPredicateStep_eq _ hR] at schemaProof
  have h := I.apply_ruleInstance (rule repl) ((liftProof ruleProof).modusPonens_context
    (liftProof schemaProof)) hb
  dsimp only [rule] at h
  rw [I.ruleInstance_imp, I.ruleInstance_imp, I.ruleInstance_imp, I.ruleInstance_imp] at h
  have hm := (constructibleTruthRow_exact ha).ruleInstance_context_hf hR ha hca hε hA hNA
  have hm' : I.ruleInstance (quoteNativeTuple w) M = I.ruleInstance (quoteNativeTuple ![ε,
    A]) rankTaggedRank := by
    have hεA : ∀ j : Fin 2, (![ε, A] j) ∈ internalSetTerms (ω : V) 0 := by
      simpa [Fin.forall_fin_succ] using
        And.intro (mem_internalSetTerms.mpr hε) (mem_internalSetTerms.mpr hA)
    apply I.ruleInstance_project (![0, 1] : Fin 2 → Fin 3) rankTaggedRank hb
      (quoteNativeTuple_mem_function _ hεA)
    intro i
    rw [quoteNativeTuple_value, quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have pure {k : ℕ} (σ : Fin k → Fin 3) (φ : Semisentence ℒₛₑₜ k) :
      I.ruleInstance (quoteNativeTuple w) ((projectRuleFormula σ φ).lMap ι) =
        nativeRuleAt (w ∘ σ) φ := by
    have H : I.ruleInstance (quoteNativeTuple w) ((projectRuleFormula σ φ).lMap ι) =
        nativeRuleInstance (quoteNativeTuple w) (projectRuleFormula σ φ) :=
      nativeSetExpansion_ruleInstance_pure (fun _ ↦ constructibleTruthRow a) (fun i ↦
        i.down ▸ hR) _ _
    rw [H, quoteNativeTuple_eq_quoteInternalAssignment w ht]
    exact nativeRuleAt_project w hw σ φ
  have E' : w ∘ (![0] : Fin 1 → Fin 3) = ![ε] := (Matrix.fun_eq_vec_one _)
  have P' : w ∘ (![2] : Fin 1 → Fin 3) = ![p] := (Matrix.fun_eq_vec_one _)
  have B' : w ∘ (![2, 1] : Fin 2 → Fin 3) = ![p, A] := (Matrix.fun_eq_vec_two _)
  unfold E P B at h
  rw [hm', pure, pure, pure, E', P', B'] at h
  let W : Fin 2 → V := ![p, A]
  have hW : ∀ i, W i ∈ internalSetTerms (ω : V) 0 := by
    simpa [W, Fin.forall_fin_succ] using And.intro (mem_internalSetTerms.mpr hP)
      (mem_internalSetTerms.mpr hA)
  have z : (quoteInternalAssignment _ W) ‘ (0 : V) = p := quoteInternalAssignment_value W hW 0
  have o : (quoteInternalAssignment _ W) ‘ (1 : V) = A := quoteInternalAssignment_value W hW 1
  have hB := nativeRuleInstance_rankTaggedBelow_of_names ha hRank rfl hca
    (quoteInternalAssignment_valid W hW).2 hΓ
    (z.symm ▸ hNP) (o.symm ▸ hNA)
  exact (((h.modusPonens_context hm).modusPonens_context env).modusPonens_context
    (rowSchemaBody_of_name (arity repl) hP hp hNP)).modusPonens_context hB

end RankTaggedSchema
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowComparisonRankDischarge -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
namespace ConstructibleRowComparison

/-- A rank marker is an implementation detail of the comparison, not an
assumption on the sequent where it will eventually be used. A fresh name is
opened inside both proof directions, used at zero, then eliminated. -/
theorem discharge_rankName {Adm : V → Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D a ca n q Γ b f ε v p c : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hq : IsInternalSetFormula D n q)
    (comparison : ConstructibleRowComparison Adm G D a ca n q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hAdm : Adm (rowComparisonInput Γ n b f ε v))
    (hc : internalSetHFDecode c = q) (hNP : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth a ε v p)
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) := by
  have hΓ : IsInternalSetSequent Γ := hNP.sequent.subset (by intro x hx; simp [hx])
  have hRel := hq.relativize (hG.mono_free (empty_subset D))
  apply InternalSetSignedEquivalenceIn.eliminateHFName ca (constructibleRowTruth_open ha hε hv
    hp) (hRel.subst zero_mem_ω hb hf) hΓ
  rw [constructibleRowTruth_shift ha hε hv hp, internalSetSyntacticShift_subst_on hRel hb hf]
  exact comparison _ _ _ _ _ _ _ c (internalSetFreeShiftTuple_mem_function hb)
    (internalSetFreeShiftTuple_mem_function hf)
    hε.termFreeShift hv.termFreeShift (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,
      zero_mem_ω⟩) hp.termFreeShift
    (fresh _ _ _ _ _ _ ca hAdm) (rowHFGuard_name ca hΓ) hc (hNP.shiftGuard hp ca) hr

/-- Specialization at the successor of the rank of the *actual* formula.
The domain may be ω or any smaller set of variable names from ω. Neither
a code for the rank nor a fresh term naming it appears in the result. -/
theorem at_formula_rank {Adm : V → Prop} (fresh : RowComparisonAdmitsFresh Adm)
    {G D n q Γ b f ε v p c : V} (hD : D ⊆ (ω : V))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hq : IsInternalSetFormula D n q)
    (comparison : ∀ a ca, a ∈ (ω : V) → internalSetHFDecode ca = a →
      ConstructibleRowComparison Adm G D a ca n q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) (hf : f ∈ internalSetTerms (ω : V) 0 ^ D)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hAdm : Adm (rowComparisonInput Γ n b f ε v))
    (hc : internalSetHFDecode c = q) (hNP : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth (succ (rank
      q)) ε v p)
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G q)) := by
  let a := succ (rank q)
  have ha : a ∈ (ω : V) := (hq.mono_free hD).constructibleTruthRow_certificates.1
  obtain ⟨ca, _, hca⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  exact discharge_rankName fresh ha (mem_succ_self _) hG hq (comparison a ca ha hca)
    hb hf hε hv hp hAdm hc hNP

end ConstructibleRowComparison
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowRealizedComparison -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable abbrev rowFiniteGraphAt (v : V) : V :=
  nativeRuleInstance (quoteNativeTuple ![v]) RealizedAssignment.finiteAssignment

instance rowFiniteGraphAt.definable : ℒₛₑₜ-function₁[V] rowFiniteGraphAt := by
  exact Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    (quoteNativeTuple_function_definable (fun i (w : Fin 1 → V) ↦ (![w 0] : Fin 1 → V) i)
      (fun i ↦ Fin.cases (.projection 0) (fun j ↦ Fin.elim0 j) i))
    (.const internalSetFreeIdentityMap) (.const (quoteSetSemisentence
      RealizedAssignment.finiteAssignment))

/-- Unlike a bound tuple, this free environment may have domain all of ω. -/
def RowFreeReadbacks (D Γ f ε : V) : Prop :=
  f ∈ internalSetTerms (ω : V) 0 ^ D ∧ IsInternalSetTerm (ω : V) 0 ε ∧
  ∀ i ∈ D, i ∈ (ω : V) ∧ InternalSetTaitProvable (internalSetZFAxioms : V)
    (insert (RealizedAssignment.entry i (f ‘ i) ε) Γ)

instance RowFreeReadbacks.definable : ℒₛₑₜ-relation₄[V] RowFreeReadbacks := by
  unfold RowFreeReadbacks
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P :=
    IsInternalSetTerm) (.const (ω : V)) (.const 0) (.projection 3)
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  apply Language.Definable.and
  · zdef
  exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction₃.comp (F := RealizedAssignment.entry) (.projection 0)
        (Language.DefinableFunction₂.comp (F :=
          value) (.projection 3) (.projection 0)) (.projection 4)) (.projection 2))

def realizedRowAdmissible (D u : V) : Prop :=
  let t := kpair.π₂ u
  let t' := kpair.π₂ t
  let t'' := kpair.π₂ t'
  let t''' := kpair.π₂ t''
  InternalSetRealizedAssignment (kpair.π₁ u) (kpair.π₁ t) (kpair.π₁ t') (kpair.π₂ t''') ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt (kpair.π₂ t'''))
      (kpair.π₁ u)) ∧
    RowFreeReadbacks D (kpair.π₁ u) (kpair.π₁ t'') (kpair.π₁ t''')

theorem realizedRowAdmissible_definable (D : V) : ℒₛₑₜ-predicate[V] (realizedRowAdmissible D) := by
  unfold realizedRowAdmissible
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef

theorem realizedRowAdmissible_input (D Γ n b f ε v : V) :
    realizedRowAdmissible D (rowComparisonInput Γ n b f ε v) ↔
      InternalSetRealizedAssignment Γ n b v ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ) ∧
        RowFreeReadbacks D Γ f ε := by
  simp only [realizedRowAdmissible, rowComparisonInput, kpair.π₁_kpair, kpair.π₂_kpair]

private theorem derivation_weaken_one {T Γ Δ p : V} (h : InternalSetTaitProvable T (insert p Γ))
    (hΔ : IsInternalSetSequent Δ) (sub : Γ ⊆ Δ) : InternalSetTaitProvable T (insert p Δ) :=
  h.weaken (hΔ.insert (h.sequent.2 _ (by simp))) fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (sub x hx))

theorem rowFiniteGraphAt_shift {v : V} (hv : IsInternalSetTerm (ω : V) 0 v) :
    internalSetSyntacticShift (rowFiniteGraphAt v) =
      rowFiniteGraphAt (internalSetTermFreeShift v) := by
  have H : ∀ i, IsInternalSetTerm (ω : V) 0 ((![v] : Fin 1 → V) i) := by simpa using hv
  have H' : ∀ i, IsInternalSetTerm (ω : V) 0 ((![internalSetTermFreeShift v] : Fin 1 → V) i) :=
    by simpa using hv.termFreeShift
  rw [rowFiniteGraphAt, RealizedAssignment.native_rule_at_eq _ H, RealizedAssignment.shift_at _ H,
    rowFiniteGraphAt, RealizedAssignment.native_rule_at_eq _ H']
  exact congrArg (fun b ↦ nativeRuleAt b RealizedAssignment.finiteAssignment)
    (Matrix.fun_eq_vec_one _)

theorem realizedRowAdmissible_fresh (D : V) : RowComparisonAdmitsFresh (realizedRowAdmissible D)
  := by
  intro Γ n b f ε v c h
  obtain ⟨hB, hV, hF⟩ := (realizedRowAdmissible_input ..).mp h
  have hΔ := rowHFGuard_sequent c hB.1
  have hi : internalSetShiftSequent Γ ⊆ rowHFGuard c Γ := fun _ hx ↦ mem_insert.mpr (.inr hx)
  refine (realizedRowAdmissible_input ..).mpr ⟨hB.shift.weaken hΔ hi, ?_,
    internalSetFreeShiftTuple_mem_function hF.1, hF.2.1.termFreeShift, ?_⟩
  · have H := hV.shift
    rw [internalSetShiftSequent_insert, rowFiniteGraphAt_shift hB.2.2.2.1] at H
    exact derivation_weaken_one H hΔ hi
  · intro i hit
    obtain ⟨hw, H⟩ := hF.2.2 i hit
    refine ⟨hw, ?_⟩
    have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hF.1 _ (value_mem_range hF.1
      hit))
    have S := H.shift
    rw [internalSetShiftSequent_insert, RealizedAssignment.shift_entry i ht hF.2.1] at S
    rw [internalSetFreeShiftTuple_value hF.1 hit]
    exact derivation_weaken_one S hΔ hi

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportRealized -/

namespace FFL.FirstOrder.SetTheory.RankTaggedBinder
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "PIn" => fun Γ p : V ↦ InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)
local notation "finiteAt" =>
  fun v : V ↦ nativeRuleInstance (quoteNativeTuple ![v]) RealizedAssignment.finiteAssignment

/-- The quantified induction case with all three eigenvariables handled
internally. The recursive call is completely uniform: no assumptions
about fresh names, graph correctness, domain length, or ordinal
standardness occur in its interface. -/
theorem row_fresh_realized (k : Kind) {Γ a ca ε A v t cp D n p d f : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (ht : Term t)
    (hna : RowHFNameIn Γ A ca) (hnt : RowHFNameIn Γ t cp)
    (hr : rank (internalSetHFDecode cp) ∈ a) (hp : IsInternalSetFormula D (succ n) p)
    (hParent : internalSetHFDecode cp = k.quant p)
    (hB : InternalSetRealizedAssignment Γ n d v)
    (hV : PIn Γ (finiteAt v)) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D)
    (hF : ∀ i ∈ D, i ∈ (ω : V) ∧ PIn Γ (RealizedAssignment.entry i (f ‘ i) ε))
    (ih : ∀ Δ B F ε' v' A' t' c' : V,
      InternalSetRealizedAssignment Δ (succ n) B v' →
      PIn Δ (finiteAt v') → F ∈ internalSetTerms (ω : V) (0 : V) ^ D →
      Term ε' → Term A' → Term t' →
      (∀ i ∈ D, i ∈ (ω : V) ∧ PIn Δ (RealizedAssignment.entry i (F ‘ i) ε')) →
      RowHFNameIn Δ A' ca → internalSetHFDecode c' = p → RowHFNameIn Δ t' c' → rank p ∈ a →
      EqIn Δ (constructibleRowTruth a ε' v' t') (internalSetSubst (ω : V) 0 B F
        (internalSetRelativize G p))) :
    EqIn Γ (constructibleRowTruth a ε v t) (internalSetSubst (ω : V) 0 d f (internalSetRelativize
      G (k.quant p))) := by
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hrp : rank p ∈ a := by
    have hlt : rank p ∈ rank (k.quant p) := by cases k with
      | all => exact rank_lt_internalSetAll p
      | exs => exact rank_lt_internalSetExs p
    exact (IsOrdinal.nat ha).transitive _ (hParent ▸ hr) _ hlt
  obtain ⟨cu, _, hcu⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
    ((mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr (IsOrdinal.ω.transitive _ ha _ hrp))
  apply row_fresh k ha hca hε hA hv ht hna hnt hr hp hParent hcu hB.2.2.1 hf
  dsimp only
  intro ha' hu'
  let E := rowHFGuard cu Γ
  let b := nodeTuple (sf ε) (sf A) (sf v) (sf t) z
  have hb : Term (b 2) := hv.termFreeShift
  have old := childName_realized cu b hb hB
  have ho := childName_unary cu b hb hv RealizedAssignment.finiteAssignment hV
  have hg := graphAt_proof (Γ := E) b (rowHFGuard_sequent cu hB.1) hb
  have new := old.prepend_graph hz.termFreeShift hz ho hg
  have hf' := internalSetFreeShiftTuple_mem_function (internalSetFreeShiftTuple_mem_function
    (internalSetFreeShiftTuple_mem_function hf))
  have free' (i : V) (hi : i ∈ D) := childName_free_entry cu b hb hε hf hi (hF i hi).2
  exact ih (innerContext E b) _ _ (sf (sf (sf ε))) z (sf (sf (sf A))) (sf (sf z)) cu
    new.1 new.2 hf' hε.termFreeShift.termFreeShift.termFreeShift
      hA.termFreeShift.termFreeShift.termFreeShift
    hz.termFreeShift.termFreeShift (fun i hi ↦ ⟨(hF i hi).1, free' i hi⟩)
    (inner_hfName b hb hA.termFreeShift ha') hcu (inner_hfName b hb hz hu') hrp

end
end FFL.FirstOrder.SetTheory.RankTaggedBinder

/-! ### ConstructibleRowSchemaSyntax -/

namespace FFL.FirstOrder.SetTheory.RankTaggedSchema
section
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- References to a local binder and to one of the three fixed parameters,
respectively, below m binders of a schema. -/
def localSlot {m : ℕ} (i : Fin m) : Fin (3+m) := ⟨i.val, by omega⟩
def paramSlot (m : ℕ) (i : Fin 3) : Fin (3+m) := i.addNat m

def unaryOccurrence {m : ℕ} (σ : Fin 1 → Fin m) : Semisentence S₄ (3+m) :=
  rankTaggedSchemaUnary.subst ![#(paramSlot m 0), #(localSlot (σ 0)), #(paramSlot m 2)]
def binaryOccurrence {m : ℕ} (σ : Fin 2 → Fin m) : Semisentence S₄ (3 + m) :=
  rankTaggedSchemaBinary.subst ![#(paramSlot m 0), #(localSlot (σ 0)), #(localSlot (σ 1)),
    #(paramSlot m 2)]

/-- Build the externally fixed, constructibly guarded schema, leaving
the order and number of occurrences of its native predicate explicit. -/
def outerLayout {n : ℕ} (H : {m : ℕ} → (Fin n → Fin m) → Semisentence S₄ (3 + m)) :
    {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence S₄ (3 + m)
  | _, .rel r i j => .rel (.inl r) ![#(localSlot i), #(localSlot j)]
  | _, .hole σ => H σ
  | _, .neg z => ∼ outerLayout H z
  | _, .and x y => outerLayout H x ⋏ outerLayout H y
  | _, .or x y => outerLayout H x ⋎ outerLayout H y
  | m, .all z =>
    ∀¹ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (3 + m + 1))]) 🡒
      outerLayout H z)
  | m, .exs z =>
    ∃¹ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (3 + m + 1))]) ⋏
      outerLayout H z)

theorem separationAt_layout : rankTaggedSeparationAt =
  outerLayout (@unaryOccurrence) separationTemplate := by rfl
theorem replacementAt_layout : rankTaggedReplacementAt =
  outerLayout (@binaryOccurrence) replacementTemplate := by rfl

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def unaryHoles (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 1 →
  Fin m) : V :=
  I.value (unaryOccurrence σ : Semiproposition S₄ (3 + m))
noncomputable def binaryHoles (I : NativeSetRelationAssignment S₄ V) {m : ℕ} (σ : Fin 2 →
  Fin m) : V :=
  I.value (binaryOccurrence σ : Semiproposition S₄ (3 + m))

end
end FFL.FirstOrder.SetTheory.RankTaggedSchema

/-! ### ConstructibleRowRealizedAtomicComparison -/

namespace FFL.FirstOrder.SetTheory.ConstructibleRowComparison
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Both atom cases of the internal grammar induction, with only the
globally realized environment as input. In particular no syntax names
for the relation, terms, or variable indices escape the base case. -/
theorem realized_atoms {G D a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (negative : Bool) (n r t u : V) (_hn : n ∈ (ω : V)) (hr : r ∈ (2 : V))
    (ht : IsInternalSetTerm D n t) (hu : IsInternalSetTerm D n u) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n
      ((if negative then internalSetNRel else internalSetRel) r t u) := by
  intro Γ b f ε v A p c hb hf hε hv hA hp hAdm hNA hc hNP hRank
  obtain ⟨hB, _, hF⟩ := (realizedRowAdmissible_input D Γ n b f ε v).mp hAdm
  rw [← hc] at hRank ⊢
  exact RankTaggedAtom.rowTruth_atom_relativized negative ha hca hε hA hv hp hNA hNP hRank hr hc
    (fun i hi ↦ (hF.2.2 i hi).1) ht hu hb hf hB.2.2.2.2 (fun i hi ↦ (hF.2.2 i hi).2)

end
end FFL.FirstOrder.SetTheory.ConstructibleRowComparison

/-! ### ConstructibleRowQuantifiedComparison -/

namespace FFL.FirstOrder.SetTheory.RankTaggedBinder
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- The concrete quantified constructor of the native grammar induction.
All three fresh variables (a child name and two witnesses) are internal
to this proof. The sole inductive premise is comparison for the child
itself at the increased arity, with exactly the same admissibility. -/
theorem realizedComparison_quantified {D a ca : V} (ha : a ∈
  (ω : V)) (hca : internalSetHFDecode ca = a)
    (existential : Bool) (n p : V) (_hn : n ∈ (ω : V)) (hp : IsInternalSetFormula D (succ n) p)
    (ih : ConstructibleRowComparison (realizedRowAdmissible D) G D a ca (succ n) p) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n
      ((if existential then internalSetExs else internalSetAll) p) := by
  let k : Kind := if existential then .exs else .all
  have eq : (if existential then internalSetExs else internalSetAll) p = k.quant p :=
    by cases existential <;> rfl
  rw [eq]
  intro Γ d f ε v A t cp _hd hf hε hv hA ht admissible hna hParent hnt hr
  obtain ⟨hB, hV, hF⟩ := (realizedRowAdmissible_input ..).mp admissible
  apply row_fresh_realized k ha hca hε hA hv ht hna hnt (hParent.symm ▸ hr) hp hParent hB hV hf
    hF.2.2
  intro Δ B F ε' v' A' t' c' hb' hv' hf' hε' hA' ht' read hna' hc hnt' hr'
  exact ih Δ B F ε' v' A' t' c' hb'.2.2.1 hf' hε' hb'.2.2.2.1 hA' ht'
    ((realizedRowAdmissible_input ..).mpr ⟨hb', hv', hf', hε', read⟩) hna' hc hnt' hr'

end
end FFL.FirstOrder.SetTheory.RankTaggedBinder

/-! ### ConstructibleRowSchemaLayouts -/

namespace FFL.FirstOrder.SetTheory.RankTaggedSchema
section
open SetSyntaxQuotation InternalSetFormulaTemplate
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem guardValue {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (k : ℕ) :
    (nativeSetPredicateExpansion hR).value
      (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k + 1))]) :
        Semiproposition S₄ (k + 1)) =
      quoteSetSemisentence isConstructibleFormula := by
  let φ := isConstructibleFormula.subst ![(#0 : ClosedSemiterm ℒₛₑₜ (k + 1))]
  have m : φ.lMap ι = (isConstructibleFormula.lMap ι).subst
      ![(#0 : ClosedSemiterm S₄ (k + 1))] := by
    unfold φ
    rw [Semiformula.lMap_subst]
    apply congrArg (fun w ↦ (isConstructibleFormula.lMap ι).subst w)
    exact (Matrix.fun_eq_vec_one _)
  rw [← m]
  exact (nativeSetExpansion_value_pure_closed (fun _ ↦ R) (fun i ↦ i.down ▸ hR) φ).trans
    (quoteSetSemisentence_unaryGuard isConstructibleFormula k)

private theorem allGuardValue {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) {k : ℕ}
    (q : Semisentence S₄ (k + 1)) :
    let I := nativeSetPredicateExpansion hR
    let C := (isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k + 1))]
    I.value ((∀¹ (C 🡒 q) : Semisentence S₄ k) : Semiproposition S₄ k) =
      internalSetAll (internalSetOr (internalSetNeg (quoteSetSemisentence isConstructibleFormula))
        (I.value (q : Semiproposition S₄ (k + 1)))) := by
  let I := nativeSetPredicateExpansion hR
  let C := (isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm S₄ (k + 1))]
  change I.value (Rew.emb ▹ (∀¹ (∼C ⋎ q))) = _
  rw [Rewriting.app_all, Rew.q_emb]
  simp only [LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg]
  exact congrArg internalSetAll (congrArg₂ internalSetOr
    ((I.value_neg _).trans (congrArg internalSetNeg (guardValue hR k))) rfl)

/-- Interpretation commutes with the entire fixed guarded pattern,
without expanding or restricting the depth of the row assigned at holes. -/
theorem outerLayout_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    {n m : ℕ} (T : InternalSetFormulaTemplate n m)
    (H : {k : ℕ} → (Fin n → Fin k) → Semisentence S₄ (3 + k)) :
    let I := nativeSetPredicateExpansion hR
    I.value (outerLayout H T : Semiproposition S₄ (3 + m)) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula)
        (fun {k} σ ↦ I.value (H σ : Semiproposition S₄ (3 + k))) T := by
  let I := nativeSetPredicateExpansion hR
  induction T with
  | @rel m r i j =>
    let v : Fin 2 → SyntacticSemiterm S₄ (3 + m) := fun k ↦ Rew.emb
      ((![#(localSlot i), #(localSlot j)] : Fin 2 → ClosedSemiterm S₄ (3 + m)) k)
    exact nativeSetExpansion_value_rel (E := Language.SingleSetRelation 4) (fun _ ↦ R) (fun z ↦
      z.down ▸ hR) r v
  | hole _ => rfl
  | neg T ih =>
    change I.value (Rew.emb ▹ ∼ (outerLayout H T)) = internalSetNeg _
    rw [LogicalConnective.HomClass.map_neg, I.value_neg]
    exact congrArg internalSetNeg ih
  | and T U ih jh => exact congrArg₂ internalSetAnd ih jh
  | or T U ih jh => exact congrArg₂ internalSetOr ih jh
  | @all m T ih =>
    exact (allGuardValue (k :=
      3+m) hR (outerLayout H T)).trans (congrArg internalSetAll (congrArg₂ internalSetOr rfl ih))
  | @exs m T ih =>
    change I.value (Rew.emb ▹ (∃¹ (((isConstructibleFormula.lMap ι).subst ![(#0 : ClosedSemiterm
      S₄ (3+m+1))]) ⋏
      outerLayout H T))) = _
    rw [Rewriting.app_exs, Rew.q_emb, LogicalConnective.HomClass.map_and]
    exact congrArg internalSetExs (congrArg₂ internalSetAnd (guardValue hR (3+m)) ih)

/-- The source of the unary schema proof is literally the guarded
Separation template, interpreted with the unary tuple projection. -/
theorem separationAt_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    let I := nativeSetPredicateExpansion hR
    I.value (rankTaggedSeparationAt : Semiproposition S₄ 3) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula) (unaryHoles I)
        separationTemplate := by
  rw [separationAt_layout]
  exact outerLayout_value hR separationTemplate (@unaryOccurrence)

/-- The same equality preserves all three occurrences of the binary
predicate in the functionality premise and range conclusion. -/
theorem replacementAt_value {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R) :
    let I := nativeSetPredicateExpansion hR
    I.value (rankTaggedReplacementAt : Semiproposition S₄ 3) =
      guardedLayout (quoteSetSemisentence isConstructibleFormula) (binaryHoles I)
        replacementTemplate := by
  rw [replacementAt_layout]
  exact outerLayout_value hR replacementTemplate (@binaryOccurrence)

end
end FFL.FirstOrder.SetTheory.RankTaggedSchema

/-! ### ConstructibleRowDisquotation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- Every native formula admits disquotation at any sufficiently large row.
This is internal grammar induction: the formula, free labels, binder depth,
and substitutions need not arise by quoting external Lean expressions. -/
theorem IsInternalSetFormula.constructibleRowComparison {D n q a ca : V}
    (hq : IsInternalSetFormula D n q) (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a) :
    ConstructibleRowComparison (realizedRowAdmissible D) G D a ca n q :=
  ConstructibleRowComparison.of_atoms_and_binders (realizedRowAdmissible_definable D)
    (realizedRowAdmissible_fresh D)
    ha hca (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula)
    (ConstructibleRowComparison.realized_atoms ha hca)
      (RankTaggedBinder.realizedComparison_quantified ha hca) hq

/-- Use the same program row for several formulas. A name for the common
rank bound is introduced and discharged inside the proof. -/
theorem IsInternalSetFormula.constructibleRowDisquotationAt {Γ D n q c p b f ε v a : V}
    (hq : IsInternalSetFormula D n q) (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (bound : InternalSetRealizedAssignment Γ n b v)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ))
    (free : RowFreeReadbacks D Γ f ε)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hc : internalSetHFDecode c =
      q) (name : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (constructibleRowTruth a ε v p) (internalSetSubst (ω : V) 0 b f (internalSetRelativize G
        q)) := by
  obtain ⟨ca, _, hca⟩ :=
    exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega
      (mem_cumulativeHierarchy_omega_of_mem_omega ha)
  exact ConstructibleRowComparison.discharge_rankName (realizedRowAdmissible_fresh D) ha hr
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula) hq
      (hq.constructibleRowComparison ha hca)
    bound.2.2.1 free.1 free.2.1 bound.2.2.2.1 hp ((realizedRowAdmissible_input ..).mpr ⟨bound,
      finite, free⟩) hc name

/-- Two actual ZF derivations compare the truth row for q with the
constructible relativization of q specialized at the realized term maps.
The only syntax name in the input is q's own. The caller supplies no
rank name, choice principle, satisfaction assumption, or induction cases. -/
theorem IsInternalSetFormula.constructibleRowDisquotation {Γ D n q c p b f ε v : V}
    (hq : IsInternalSetFormula D n q)
    (bound : InternalSetRealizedAssignment Γ n b v)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (rowFiniteGraphAt v) Γ))
    (free : RowFreeReadbacks D Γ f ε)
    (hp : IsInternalSetTerm (ω : V) 0 p) (hc : internalSetHFDecode c =
      q) (name : RowHFNameIn Γ p c) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (constructibleRowTruth (succ (rank q)) ε v p) (internalSetSubst (ω : V) 0 b f
        (internalSetRelativize G q)) :=
  ConstructibleRowComparison.at_formula_rank (realizedRowAdmissible_fresh D) (fun i hi ↦
    (free.2.2 i hi).1)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula) hq
    (fun _ _ ha hca ↦ hq.constructibleRowComparison ha hca)
    bound.2.2.1 free.1 free.2.1 bound.2.2.2.1 hp ((realizedRowAdmissible_input ..).mpr ⟨bound,
      finite, free⟩) hc name

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleTaggedSchemaDisquotation -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
local notation "sf" => internalSetTermFreeShift
local notation "sm" => internalSetFreeShiftTuple
local notation "z" => internalSetFvar (0 : V)

/-- Enter an eigenvariable context and retain any additional hypotheses,
without requiring the object-language free environment to be finite. -/
theorem RowFreeReadbacks.shift_weaken {D Γ f ε Δ : V} (h : RowFreeReadbacks D Γ f ε)
    (hΔ : IsInternalSetSequent Δ) (inc : internalSetShiftSequent Γ ⊆ Δ) :
    RowFreeReadbacks D Δ (sm f) (sf ε) := by
  refine ⟨internalSetFreeShiftTuple_mem_function h.1, h.2.1.termFreeShift, ?_⟩
  intro i hi
  obtain ⟨hw, hh⟩ := h.2.2 i hi
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function h.1 _ (value_mem_range h.1 hi))
  have hs := hh.shift
  rw [internalSetShiftSequent_insert, RealizedAssignment.shift_entry i ht h.2.1] at hs
  rw [internalSetFreeShiftTuple_value h.1 hi]
  exact ⟨hw, hs.weaken (hΔ.insert (hs.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (inc _ hu)))⟩

namespace RankTaggedSchema

/-- Pointwise schema disquotation for a finite tuple selected from an
arbitrary list of open terms. The tuple witness is created and eliminated
locally and is not required to have a naming term. -/
theorem pointwise {m n : ℕ} {D Γ f a q c : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (m : V) q) (ε p : Fin n) (x : Fin m → Fin n)
    (b : Fin n → V) (hb : ∀ i, Term (b i)) (free : RowFreeReadbacks D Γ f (b ε))
    (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ (b p) c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
      (quoteNativeTuple b) (schema ε p x))
      (internalSetSubst (ω : V) 0 (quoteNativeTuple (fun j ↦
        b (x j))) f (internalSetRelativize G q)) := by
  let w (j : Fin m) := b (x j)
  have hw (j : Fin m) := hb (x j)
  let w' (j : Fin m) := sf (w j)
  have hw' (j : Fin m) : Term (w' j) := (hw j).termFreeShift
  have hz : Term z := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hΓ := name.sequent.subset (show Γ ⊆
    insert (internalSetSyntacticSubst (b p) (internalSetHFName c)) Γ by intro u hu; simp [hu])
  have hW := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  have rel := hq.relativize (isInternalSetFormula_quoteSetSemisentence D isConstructibleFormula)
  apply eliminate_tuple ha ε p x b hb hΓ (rel.subst zero_mem_ω hW free.1)
  let g := nativeRuleInstance (quoteNativeTuple (z :> w')) (quoteNativeTuple.dfn m)
  let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
  have hgr : IsInternalSetOpenFormula g :=
    (isInternalSetFormula_quoteSetSemisentence (ω : V) (quoteNativeTuple.dfn m)).subst zero_mem_ω
      (quoteNativeTuple_mem_function (z :> w') (Fin.cases (mem_internalSetTerms.mpr hz) (fun j ↦
        mem_internalSetTerms.mpr (hw' j))))
      internalSetFreeIdentityMap_mem_function
  have hΔ : IsInternalSetSequent Δ := hΓ.shift.insert hgr.neg
  have hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) :=
    internalSetTaitProvable_closed (p := g) (hΔ.insert hgr) (by simp) (by simp [Δ])
  obtain ⟨bound, finite⟩ := InternalSetRealizedAssignment.of_tupleGraph w' hw' hz hg
  have inc : internalSetShiftSequent Γ ⊆ Δ := fun _ hu ↦ mem_insert.mpr (.inr hu)
  have hn := name.shift
  rw [internalSetShiftSequent_insert,
    internalSetSyntacticShift_subst_of_closed (internalSetHFName_formula c) (hb p)] at hn
  have name' : RowHFNameIn Δ (sf (b p)) c := hn.weaken (hΔ.insert (hn.sequent.2 _ (by simp))) (by
    intro u hu; rcases mem_insert.mp hu with rfl | hu
    · simp
    · exact mem_insert.mpr (.inr (inc _ hu)))
  have H := hq.constructibleRowDisquotationAt ha hr bound finite (free.shift_weaken hΔ inc) (hb
    p).termFreeShift hc name'
  have shiftTuple : sm (quoteNativeTuple w) = quoteNativeTuple w' := by
    rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j)),
      quoteNativeTuple_eq_quoteInternalAssignment w' (fun j ↦ mem_internalSetTerms.mpr (hw' j))]
    exact internalSetFreeShiftTuple_quoteAssignment w hw
  dsimp only
  rw [internalSetSyntacticShift_subst_on rel hW free.1, shiftTuple]
  exact H

/-- The unary predicate used in the Separation replay. Both proofs use
the original free map and substitute exactly x for the sole bound term. -/
theorem unary {D Γ f a q c ε x p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (1 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hx : Term x) (hp : Term p) (hc : internalSetHFDecode c = q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
      (quoteNativeTuple ![ε, x, p]) rankTaggedSchemaUnary)
      (internalSetSubst (ω : V) 0 (quoteNativeTuple ![x]) f (internalSetRelativize G q)) := by
  let b : Fin 3 → V := ![ε, x, p]
  have hb : ∀ i, Term (b i) := by simpa [b,
    Fin.forall_fin_succ] using And.intro free.2.1 (And.intro hx hp)
  have h := pointwise ha hr hq 0 2 (![1] : Fin 1 → Fin 3) b hb free hc name
  have hw : (fun j ↦ b ((![1] : Fin 1 → Fin 3) j)) = ![x] := (Matrix.fun_eq_vec_one _)
  rwa [unary_shape, hw] at h

/-- The binary predicate used in the Replacement replay. Slot zero is
x and slot one is y in the native bound tuple. -/
theorem binary {D Γ f a q c ε x y p : V} (ha : a ∈ (ω : V)) (hr : rank q ∈ a)
    (hq : IsInternalSetFormula D (2 : V) q) (free : RowFreeReadbacks D Γ f ε)
    (hx : Term x) (hy : Term y) (hp : Term p) (hc : internalSetHFDecode c =
      q) (name : RowHFNameIn Γ p c) :
    EqIn Γ ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
      (quoteNativeTuple ![ε, x, y, p]) rankTaggedSchemaBinary)
      (internalSetSubst (ω : V) 0 (quoteNativeTuple ![x, y]) f (internalSetRelativize G q)) := by
  let b : Fin 4 → V := ![ε, x, y, p]
  have hb : ∀ i, Term (b i) := by simpa [b, Fin.forall_fin_succ] using And.intro free.2.1 ⟨hx,
    hy, hp⟩
  have h := pointwise ha hr hq 0 3 (![1, 2] : Fin 2 → Fin 4) b hb free hc name
  have hw : (fun j ↦ b ((![1, 2] : Fin 2 → Fin 4) j)) = ![x, y] := (Matrix.fun_eq_vec_two _)
  rwa [binary_shape, hw] at h

end RankTaggedSchema
end
end FFL.FirstOrder.SetTheory
