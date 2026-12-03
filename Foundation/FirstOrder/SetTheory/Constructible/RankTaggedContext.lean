module

public import Foundation.FirstOrder.SetTheory.Constructible.NativeReflection
public import Foundation.FirstOrder.SetTheory.Constructible.RankTaggedTruth
public import Foundation.FirstOrder.SetTheory.Constructible.Relativization
public import Foundation.FirstOrder.SetTheory.Constructible.SchematicReplay
public import Foundation.FirstOrder.SetTheory.Provability.HFBoundedProofs
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms
public import Foundation.FirstOrder.SetTheory.Provability.TaitEquality

/-!
# Rank-Tagged Contexts, Realized Assignments, and Binder Transport

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleExactNativeRankMarker -/

namespace FFL.FirstOrder.SetTheory
section
private theorem eval_lMap_eq_standard {E : ℕ → Type} {V : Type*} [SetStructure V]
    {s : Tarski.Structure (Language.setWithRelations E) V}
    (h : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (s := s) e ε (φ.lMap (Language.toSetWithRelations E)) ↔
      Semiformula.Eval (s := standardStructure V) e ε φ := by
  rw [Semiformula.eval_lMap, h]

local notation "L" => Language.setWithRelations RankMarkerSlots

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The old and new marker slots coincide in a completed certificate.
Quantifying the typing proofs here allows ordinary rewriting of the numeral
code without rewriting a dependent derivation. -/
private def ExactMarkerNames (M N : V) : Prop :=
  ∃ (hm : IsInternalSetFormula (∅ : V) (2 : V) M) (hn : IsInternalSetFormula (∅ : V) (1 : V) N),
    InternalSetZFProvable ((nativeSetExpansion (rankMarkerBodies M M N) (rankMarkerBodies_typed
      hm hm hn)).value
      (rankMarkerAgree rankMarkerPrevious rankMarkerNumeral : Proposition L))

private theorem certificate_iff_names {R k : V} (hr : IsInternalSetFormula (∅ : V) (4 : V) R) :
    HasRankMarkerCertificate R k ↔
      ExactMarkerNames (schematicPredicateStep rankTaggedRank R) (internalSetCodeName k) := by
  have hm := schematicPredicateStep_typed rankTaggedRank hr
  have h := hasRankMarkerCertificate_iff (k := k) hr hm
  exact ⟨fun hc ↦ ⟨hm, internalSetCodeName_formula k, h.mp hc⟩, fun ⟨_, _, hc⟩ ↦ h.mpr hc⟩

theorem hasRankMarkerCertificate_seed {p : V} (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    HasRankMarkerCertificate (schematicPredicateStep constructibleRankTaggedSeed p) 0 :=
  (hasRankMarkerCertificate_iff (schematicPredicateStep_typed constructibleRankTaggedSeed hp)
    (schematicPredicateStep_typed rankTaggedRank hp)).mpr
    (nativeRankMarkerAgree_seed hp (schematicPredicateStep_typed rankTaggedRank hp))

theorem HasRankMarkerCertificate.advance {R k : V}
    (h : HasRankMarkerCertificate R k) (hr : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈
      (ω : V)) :
    HasRankMarkerCertificate (schematicPredicateStep constructibleRankTaggedStep R) (succ k) := by
  have hp := schematicPredicateStep_typed rankTaggedRank hr
  have hs := schematicPredicateStep_typed constructibleRankTaggedStep hr
  have hq := schematicPredicateStep_typed rankTaggedRank hs
  have hn := internalSetCodeName_formula k
  have prev := (hasRankMarkerCertificate_iff hr hq).mp h
  have next := nativeRankMarkerCongruence hp hq hn (nativeRankMarkerRecursion_of_step hr hn) prev
  have out := nativeRankMarkerCanonicalSucc hp hq hn next
  rw [certificate_iff_names hs, internalSetCodeName_succ hk]
  exact ⟨hq, hn.succName, out⟩

/-- The canonical name of k and the rank predicate of row k are provably
equivalent, including at nonstandard indices of a model's natural numbers. -/
theorem constructibleRankMarkerIteration_exact {p : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) :
    ∀ k ∈ (ω : V), HasRankMarkerCertificate (value
      (schematicPredicateIteration constructibleRankTaggedStep (schematicPredicateStep
        constructibleRankTaggedSeed p)) k) k := by
  let s := schematicPredicateStep constructibleRankTaggedSeed p
  let g := schematicPredicateIteration constructibleRankTaggedStep s
  have hs := schematicPredicateStep_typed constructibleRankTaggedSeed hp
  have hg := schematicPredicateIteration_spec constructibleRankTaggedStep s
  apply naturalNumber_induction (P := fun k : V ↦ HasRankMarkerCertificate (value g k) k)
    (Language.DefinableRel.comp (P := HasRankMarkerCertificate)
      (Language.DefinableFunction₂.comp (F := value) (.const g) (.projection 0)) (.projection 0))
  · simpa only [g, hg.2.2.1] using hasRankMarkerCertificate_seed hp
  · intro k hk ih
    change HasRankMarkerCertificate (value (schematicPredicateIteration
      constructibleRankTaggedStep s) (succ k)) (succ k)
    rw [hg.2.2.2 k hk]
    exact ih.advance (schematicPredicateIteration_typed _ hs k hk) hk

def constructibleExactNativeRankMarkerSentence : Sentence ℒₛₑₜ :=
  f“∀ p, !IsInternalSetFormula.dfn (!isEmpty) (!((SetCodeExpr.nat 4).name)) p →
    ∀ k ∈ !isω, !rankMarkerCertificateFormula
      (!value.dfn (!(schematicPredicateIteration.dfn constructibleRankTaggedStep)
        (!(schematicPredicateStep.dfn constructibleRankTaggedSeed) p)) k) k”

theorem zf_proves_constructibleExactNativeRankMarker : 𝗭𝗙 ⊢
  constructibleExactNativeRankMarkerSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simpa [constructibleExactNativeRankMarkerSentence, models_iff, isEmpty_iff_eq_empty] using
    fun (_ : M) hp ↦ constructibleRankMarkerIteration_exact hp

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNamedNodeReplay -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Project an expanded rule before or after specializing its relation slots,
even when the relation bodies and open terms are nonstandard. -/
theorem NativeSetRelationAssignment.ruleInstance_project {L : Language} [L.Relational]
    (I : NativeSetRelationAssignment L V) {n m : ℕ} (σ : Fin n → Fin m)
    (φ : Semisentence L n) {b a : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (m : V))
    (ha : a ∈ internalSetTerms (ω : V) (0 : V) ^ (n : V))
    (hRead : ∀ i : Fin n, b ‘ ((σ i).val : V) = a ‘ (i.val : V)) :
    I.ruleInstance b (Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ) =
      I.ruleInstance a φ := by
  unfold NativeSetRelationAssignment.ruleInstance
  rw [Semiformula.coe_subst_eq_subst_coe]
  change internalSetSubst _ _ _ _ (I.value (Rew.subst (fun i ↦
    #(σ i)) ▹ (φ : Semiproposition L n))) = _
  rw [I.value_boundRename]
  exact internalSetSubst_boundRename_project σ (I.value_formula _) hb ha hRead

/-- A pure set-language rule may be supplied directly in a native
expanded derivation: its underlying formula is literally unchanged. -/
theorem nativeSetExpansion_ruleInstance_pure {E : ℕ → Type}
    (P : {r : ℕ} → E r → V) (hP : ∀ {r} (z : E r), IsInternalSetFormula (∅ : V) (r : V) (P z))
    {n : ℕ} (b : V) (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetExpansion P hP).ruleInstance b (φ.lMap (Language.toSetWithRelations E)) =
      nativeRuleInstance b φ := by
  unfold NativeSetRelationAssignment.ruleInstance nativeRuleInstance
  apply congrArg (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap)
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

namespace SetSatisfactionNode

/-- Constructor arguments in the tagged layout ε,a,v,p,r,t,u. -/
def rankTaggedCtorSlots : (k : SetSatisfactionNode) → Fin k.constructorArity → Fin 7
  | .rel | .nrel => ![3, 4, 5, 6]
  | .verum | .falsum => ![3]
  | .and | .or => ![3, 5, 6]
  | .all | .exs => ![3, 6]

def rankTaggedParentField (k : SetSatisfactionNode) : Fin k.constructorArity :=
  ⟨0, by cases k <;> decide⟩

theorem rankTaggedParentField_slot (k : SetSatisfactionNode) :
    k.rankTaggedCtorSlots k.rankTaggedParentField = 3 := by cases k <;> rfl

def rankTaggedMarker7 : Semisentence S₄ 7 :=
  Rew.subst (fun i ↦ (.bvar ((![0, 1] : Fin 2 → Fin 7) i) : ClosedSemiterm S₄ 7)) ▹ rankTaggedRank

def rankTaggedBelow7 : Semisentence ℒₛₑₜ 7 :=
  Rew.subst (fun i ↦ (.bvar ((![3, 1] : Fin 2 →
    Fin 7) i) : ClosedSemiterm ℒₛₑₜ 7)) ▹ rankTaggedBelow

def rankTaggedBoundedConstructor (k : SetSatisfactionNode) : Semisentence ℒₛₑₜ 7 :=
  Rew.subst (fun i ↦
    (.bvar (k.rankTaggedCtorSlots i) : ClosedSemiterm ℒₛₑₜ 7)) ▹ k.constructorMatrix

private theorem expandedZF_taggedGuard (k : SetSatisfactionNode) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀¹* (rankTaggedMarker7 🡒
      (rankTaggedBelow7.lMap ι 🡒 (k.rankTaggedBoundedConstructor.lMap ι 🡒 k.rankTaggedGuard))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedRank_defined s hr
  have hBelow (f : Fin 2 → M) :
      Semiformula.Eval (M := M) f Empty.elim rankTaggedBelow ↔
        rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  have hCtor (f : Fin 7 → M) :
      M ⊧/f k.rankTaggedBoundedConstructor ↔
        M ⊧/(fun i ↦ f (k.rankTaggedCtorSlots i)) k.constructorMatrix := by
    change Semiformula.Eval f Empty.elim (Rew.subst _ ▹ _) ↔ _
    rw [Semiformula.eval_rew]
    rfl
  cases k
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetRel_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetNRel_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetVerum_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetFalsum_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetAnd_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetOr_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetAll_iff _).mp hk⟩
  · simpa [models_iff, rankTaggedGuard, rankTaggedConstructor, rankTaggedMarker7,
      rankTaggedBelow7, hCtor, rankTaggedCtorSlots, constructorMatrix,
      Semiformula.eval_substs, eval_lMap_eq_standard hr, hBelow] using
      fun (_ : Fin 7 → M) hm hb hk ↦ ⟨hm, hb, (eval_boundedInternalSetExs_iff _).mp hk⟩

/-- All guards are discharged by actual derivations. Only the constructor's
own fields and the finite rank marker need names; ε and v are unrestricted. -/
theorem rankTagged_guard_of_constructor_names (k : SetSatisfactionNode) {R b Γ a ca : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (marker : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![b ‘ (0 : V),
        b ‘ (1 : V)]) rankTaggedRank) Γ))
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin k.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.rankTaggedCtorSlots i).val : V))
        (internalSetHFName (c i))) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedGuard) Γ) := by
  let I := nativeSetPredicateExpansion hR
  have hΓ : IsInternalSetSequent Γ := marker.sequent.subset (by intro x hx; simp [hx])
  have hfield (i : Fin 7) : b ‘ (i.val : V) ∈ internalSetTerms (ω : V) (0 : V) :=
    range_subset_of_mem_function hb _ (value_mem_range hb ((mem_natCast_iff_exists_fin 7 _).mpr
      ⟨i, rfl⟩))
  let M : Fin 2 → V := ![b ‘ (0 : V), b ‘ (1 : V)]
  let B : Fin 2 → V := ![b ‘ (3 : V), b ‘ (1 : V)]
  have hm : ∀ i, M i ∈ internalSetTerms (ω : V) (0 : V) :=
    Fin.cases (hfield 0) (fun j ↦ Fin.cases (hfield 1) (fun k ↦ Fin.elim0 k) j)
  have hb' : ∀ i, B i ∈ internalSetTerms (ω : V) (0 : V) :=
    Fin.cases (hfield 3) (fun j ↦ Fin.cases (hfield 1) (fun k ↦ Fin.elim0 k) j)
  have hm7 : I.ruleInstance b rankTaggedMarker7 =
    I.ruleInstance (quoteNativeTuple M) rankTaggedRank := by
    apply I.ruleInstance_project _ _ hb (quoteNativeTuple_mem_function M hm)
    intro i
    rw [quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have hb7 : nativeRuleInstance b rankTaggedBelow7 =
    nativeRuleInstance (quoteNativeTuple B) rankTaggedBelow := by
    apply nativeRuleInstance_project _ _ hb (quoteNativeTuple_mem_function B hb')
    intro i
    rw [quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have hp := hNames k.rankTaggedParentField
  rw [k.rankTaggedParentField_slot] at hp
  have hp' : (quoteNativeTuple B) ‘ (0 : V) = b ‘ (3 : V) := quoteNativeTuple_value B 0
  have ha' : (quoteNativeTuple B) ‘ (1 : V) = b ‘ (1 : V) := quoteNativeTuple_value B 1
  have hB := nativeRuleInstance_rankTaggedBelow_of_names ha hrank rfl hca
    (quoteNativeTuple_mem_function B hb')
    hΓ (hp'.symm ▸ hp) (ha'.symm ▸ hA)
  have hK := nativeRuleInstance_bounded_from_selected_names k.rankTaggedCtorSlots
    k.constructorMatrix_bounded hΓ hb c he hNames
  have h := expandedSinglePredicateZF_replay hR (expandedZF_taggedGuard k)
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  let φ := rankTaggedMarker7 🡒 (rankTaggedBelow7.lMap ι 🡒 (k.rankTaggedBoundedConstructor.lMap ι
    🡒 k.rankTaggedGuard))
  have hg := I.apply_ruleInstance φ hc hb
  dsimp only [φ] at hg
  rw [I.ruleInstance_imp, I.ruleInstance_imp, I.ruleInstance_imp, hm7] at hg
  have pure (ψ : Semisentence ℒₛₑₜ 7) : I.ruleInstance b (ψ.lMap ι) = nativeRuleInstance b ψ :=
    nativeSetExpansion_ruleInstance_pure (fun _ ↦ R) (fun i ↦ i.down ▸ hR) b ψ
  rw [pure, pure, hb7] at hg
  exact ((hg.modusPonens_context marker).modusPonens_context hB).modusPonens_context hK

/-- Signed constructor reduction for arbitrary native open terms, with
no residual constructor/rank-bound proof obligation. -/
theorem rankTagged_signed_of_constructor_names (k : SetSatisfactionNode) {R b Γ a ca : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood R) Γ))
    (marker : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![b ‘ (0 : V),
        b ‘ (1 : V)]) rankTaggedRank) Γ))
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin k.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((k.rankTaggedCtorSlots i).val : V))
        (internalSetHFName (c i))) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance b rankTaggedSource)
      ((nativeSetPredicateExpansion hR).ruleInstance b k.rankTaggedReduct) :=
  k.rankTagged_signed_equiv hR hb good (k.rankTagged_guard_of_constructor_names hR hb marker ha
    hca hA c hrank he hNames)

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeRankIteration -/

namespace FFL.FirstOrder.SetTheory
section

/-- At every index of its own ω, ZF can produce a native proof that the
constructible truth approximation is coherent below its marked ordinal.
The rank and truth slots are advanced by the same syntactic iteration. -/
theorem zf_proves_constructibleNativeRankIteration :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep constructibleRankTaggedGood :=
  zf_proves_schematicProgramInvariantSentence _ _ _
    expandedZF_proves_constructibleRankTaggedBase expandedZF_proves_constructibleRankTaggedAdvance

/-- At every native iteration index there is a ZF proof of the joint
Separation and partial Replacement conclusions through the marked rank,
for every admissible tuple of constructible parameters. -/
theorem zf_proves_constructibleNativeRankSchemaIteration :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep constructibleRankTaggedSchemas :=
  zf_proves_schematicProgramInvariant_consequence _ _
    zf_proves_constructibleNativeRankIteration expandedZF_proves_constructibleRankTaggedSchemas

/-- Each of the eight guarded Tarski rules is unconditionally available
as a native proof at every internal round of the very same program. -/
theorem zf_proves_constructibleNativeClauseIteration (node : SetSatisfactionNode) :
    𝗭𝗙 ⊢ schematicProgramInvariantSentence constructibleRankTaggedSeed
      constructibleRankTaggedStep node.rankTaggedClause :=
  zf_proves_schematicProgramInvariant_consequence _ _
    zf_proves_constructibleNativeRankIteration node.expandedZF_proves_rankTaggedClause

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Extract the actual internally provable schema sentence from the program
at a specified native index. No standardness hypothesis on that index. -/
theorem nativeZFProvable_constructibleRankSchemaIteration {p k : V}
    (hp : IsInternalSetFormula (∅ : V) (4 : V) p) (hk : k ∈ (ω : V)) :
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas (value
      (schematicPredicateIteration constructibleRankTaggedStep
        (schematicPredicateStep constructibleRankTaggedSeed p)) k)) :=
  ((models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (inferInstanceAs (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙))
      zf_proves_constructibleNativeRankSchemaIteration)) p hp k hk

/-- The seed is a pure set-language template; falsum supplies a canonical
input. Both certificates below apply to literally the same native predicate. -/
theorem nativeZFProvable_constructibleRankIteration_certificates {k : V} (hk : k ∈ (ω : V)) :
    let P := value (schematicPredicateIteration constructibleRankTaggedStep
      (schematicPredicateStep constructibleRankTaggedSeed (internalSetFalsum : V))) k
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood P) ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas P) := by
  have hp : IsInternalSetFormula (∅ : V) (4 : V) internalSetFalsum :=
    isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4)
  exact ⟨((models_schematicProgramInvariantSentence ..).mp
    (models_of_provable (inferInstanceAs (V↓[ℒₛₑₜ] ⊧* 𝗭𝗙))
      zf_proves_constructibleNativeRankIteration))
      _ hp k hk, nativeZFProvable_constructibleRankSchemaIteration hp hk⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankMarkerContext -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

/-- Applying an interpreted matrix to native open terms agrees literally with
the predicate-call convention (identity versus empty free-name environment). -/
theorem ruleInstance_quoteNativeTuple {n : ℕ} (φ : Semisentence L n) (b : Fin n → V)
    (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    I.ruleInstance (quoteNativeTuple b) φ =
      internalSetPredicateCall ω 0 (I.value (φ : Semiproposition L n)) b := by
  have ht i := mem_internalSetTerms.mpr (hb i)
  unfold ruleInstance internalSetPredicateCall
  rw [quoteNativeTuple_eq_quoteInternalAssignment b ht]
  exact internalSetSubst_eq_of_agree (I.value_semisentence_formula φ) zero_mem_ω zero_mem_ω
    (quoteInternalAssignment_valid b ht).2 (quoteInternalAssignment_valid b ht).2
      internalSetFreeIdentityMap_mem_function
    (IsInternalAssignment.empty _).2 (empty_subset _) (subset_refl _) (fun _ _ ↦ rfl) (fun _ h ↦
      (not_mem_empty h).elim)

/-- Instantiate any atomic slot on arbitrary projections of a supplied native
tuple. There is no need for its entries to quote external variable labels. -/
theorem ruleInstance_rel_projections {n k : ℕ} (a : L.Rel k) (j : Fin k → Fin n)
    (b : Fin n → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    I.ruleInstance (quoteNativeTuple b) (.rel a (fun i ↦ .bvar (j i))) =
      internalSetPredicateCall ω 0 (I.body a) (fun i ↦ b (j i)) := by
  let B := quoteNativeTuple b
  have ht i := mem_internalSetTerms.mpr (hb i)
  change internalSetSubstAt ω 0 B internalSetFreeIdentityMap 0 (internalSetPredicateCall ω (n : V)
    (I.body a) (fun i ↦ internalSetBvar ((j i).val : V))) = _
  apply internalSetSubstAt_predicateCall (I.typed a) (ofNat_mem_ω n) zero_mem_ω
    (by simp) zero_mem_ω (fun i ↦ isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω n,
      (mem_natCast_iff_exists_fin n _).mpr ⟨j i, rfl⟩⟩)
    (fun i ↦ hb (j i))
  · simpa only [internalSetSubstBoundAt_zero,
    internalSetSubstContextAt_zero] using quoteNativeTuple_mem_function b ht
  · simpa only [internalSetSubstFreeAt_zero,
    internalSetSubstContextAt_zero] using (internalSetFreeIdentityMap_mem_function (V := V))
  · intro i
    simp only [internalSetSubstBoundAt_zero, internalSetSubstFreeAt_zero, internalSetTermSubst_bvar]
    exact quoteNativeTuple_value b (j i)
end NativeSetRelationAssignment

theorem internalSetPredicateCall_singleton_eq_syntacticSubst {p t : V}
    (hp : IsInternalSetFormula (∅ : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) 0 t) :
    internalSetPredicateCall (ω : V) 0 p ![t] = internalSetSyntacticSubst t p := by
  have hv (i : Fin 1) : (![t] : Fin 1 → V) i ∈ internalSetTerms (ω : V) 0 :=
    by simpa using mem_internalSetTerms.mpr ht
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω (quoteInternalAssignment_valid _ hv).2
    (internalSetBoundSingletonMap_mem_function ht) (IsInternalAssignment.empty _).2
      internalSetFreeIdentityMap_mem_function
    (subset_refl _) (empty_subset _)
  · intro i hi
    obtain ⟨z, rfl⟩ := (mem_natCast_iff_exists_fin 1 i).mp hi
    obtain rfl : z = 0 := Subsingleton.elim _ _
    exact (quoteInternalAssignment_value _ hv (0 : Fin 1)).trans
      (internalSetBoundSingletonMap_value t).symm
  · exact fun _ h ↦ (not_mem_empty h).elim

local notation "Lₘ" => Language.setWithRelations RankMarkerSlots

/-- An agreement proof in the given sequent and a proof of the name at a
particular open term yield the marker at that very term in the same context.
The following-marker slot is unused and can have an arbitrary code. -/
theorem nativeRankMarkerAgree_context {T Γ M F N ε a : V}
    (hm : IsInternalSetFormula (∅ : V) (2 : V) M) (hf : IsInternalSetFormula (∅ : V) (2 : V) F)
    (hn : IsInternalSetFormula (∅ : V) (1 : V) N)
    (hε : IsInternalSetTerm (ω : V) (0 : V) ε) (ha : IsInternalSetTerm (ω : V) (0 : V) a)
    (hAgree : InternalSetTaitProvable T (insert ((nativeSetExpansion (rankMarkerBodies M F N)
      (rankMarkerBodies_typed hm hf hn)).value (rankMarkerAgree rankMarkerPrevious
        rankMarkerNumeral : Proposition Lₘ)) Γ))
    (hName : InternalSetTaitProvable T (insert (internalSetSyntacticSubst a N) Γ)) :
    InternalSetTaitProvable T (insert (internalSetPredicateCall ω 0 M ![ε, a]) Γ) := by
  let I := nativeSetExpansion (rankMarkerBodies M F N) (rankMarkerBodies_typed hm hf hn)
  let j : Fin 2 → Fin 2 := ![1, 0]
  let l : Fin 1 → Fin 2 := ![0]
  let m : (Language.setWithRelations RankMarkerSlots).Rel 2 := .inr (.inl (.inl ⟨rfl⟩))
  let u : (Language.setWithRelations RankMarkerSlots).Rel 1 := .inr (.inr ⟨rfl⟩)
  let P : Semisentence Lₘ 2 := .rel m (fun i ↦ .bvar (j i))
  let Q : Semisentence Lₘ 2 := .rel u (fun i ↦ .bvar (l i))
  let b : Fin 2 → V := ![a, ε]
  have hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i) := by
    simpa [b, Fin.forall_fin_succ] using And.intro ha hε
  have H := I.apply_ruleInstance ((P 🡒 Q) ⋏ (Q 🡒 P)) (b := quoteNativeTuple b) (Γ := Γ) (T := T)
    hAgree (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb i)))
  rw [I.ruleInstance_and] at H
  have hImp := H.and_elim_right_context
  rw [I.ruleInstance_imp] at hImp
  have hP := I.ruleInstance_rel_projections m j b hb
  have hQ := I.ruleInstance_rel_projections u l b hb
  have hJ : (fun i ↦ b (j i)) = ![ε, a] := (Matrix.fun_eq_vec_two _)
  have hL : (fun i ↦ b (l i)) = ![a] := (Matrix.fun_eq_vec_one _)
  change I.ruleInstance (quoteNativeTuple b) P = internalSetPredicateCall ω 0 M _ at hP
  change I.ruleInstance (quoteNativeTuple b) Q = internalSetPredicateCall ω 0 N _ at hQ
  rw [hJ] at hP
  rw [hL, internalSetPredicateCall_singleton_eq_syntacticSubst hn ha] at hQ
  rw [hP, hQ] at hImp
  exact hImp.modusPonens_context hName

theorem HasRankMarkerCertificate.context {R k Γ ε a : V} (h : HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst
      a (internalSetCodeName k)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetPredicateCall ω 0
      (schematicPredicateStep rankTaggedRank R) ![ε, a]) Γ) := by
  have hm := schematicPredicateStep_typed rankTaggedRank hR
  have hs := (hasRankMarkerCertificate_iff hR hm).mp h
  have hΓ : IsInternalSetSequent Γ := hName.sequent.subset (by intro x hx; simp [hx])
  have hOpen := isInternalSetSequent_singleton_iff.mp hs.sequent
  have hc := hs.weaken (hΓ.insert hOpen) (by intro x hx; exact mem_insert.mpr (.inl
    (mem_singleton_iff.mp hx)))
  exact nativeRankMarkerAgree_context hm hm (internalSetCodeName_formula k) hε ha hc hName

theorem HasRankMarkerCertificate.context_hf {R k Γ ε a c : V} (h : HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈
      (ω : V)) (hc : internalSetHFDecode c = k)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst
      a (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetPredicateCall ω 0
      (schematicPredicateStep rankTaggedRank R) ![ε, a]) Γ) :=
  h.context hR hε ha ((internalSetZFNameImp_hfName_codeName_of_nat hk hc).of_instance ha hName)

theorem HasRankMarkerCertificate.ruleInstance_context_hf {R k Γ ε a c : V} (h :
  HasRankMarkerCertificate R k)
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R) (hk : k ∈
      (ω : V)) (hc : internalSetHFDecode c = k)
    (hε : IsInternalSetTerm (ω : V) 0 ε) (ha : IsInternalSetTerm (ω : V) 0 a)
    (hName : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst
      a (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple ![ε,
        a]) rankTaggedRank) Γ) := by
  rw [(nativeSetPredicateExpansion hR).ruleInstance_quoteNativeTuple _ _
    (by simpa [Fin.forall_fin_succ] using And.intro hε ha)]
  simpa only [schematicPredicateStep_eq _ hR] using h.context_hf hR hk hc hε ha hName

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedContextAtoms -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace RankTaggedAtom

/-- ε,a,v,p,t,u,x,y: the marker a dominates the code p, t and u are
the term codes stored in p, and x, y are their values under ε, v. -/
def inputData (negative : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 8 :=
  let ctor := if negative then internalSetNRel.dfn else internalSetRel.dfn
  let tag := (setRelCodeExpr 2 R).name
  f“ε a v p t u x y. !rankTaggedBelow p a ∧ (∃ z, !tag z ∧ !ctor p z t u) ∧
    !internalSetTermValue.dfn x ε v t ∧ !internalSetTermValue.dfn y ε v u”

def guard (negative : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  let D := (inputData negative R).lMap ι
  “ε a v p t u x y. !rankTaggedRank ε a ∧ !D ε a v p t u x y”

def source : Semisentence S₄ 8 := “ε a v p t u x y. !rankTaggedTruth ε v p”

def primitive (negative : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  (if negative then (Semiformula.nrel R ![#6, #7] : Semisentence ℒₛₑₜ 8)
   else .rel R ![#6, #7]).lMap ι

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_inputData (negative : Bool) (R : Language.Set.Rel 2) (e : Fin 8 → V) :
    V ⊧/e (inputData negative R) ↔ rank (e 3) ∈ e 1 ∧
      e 3 = (if negative then internalSetNRel else internalSetRel) (setRelCode 2 R) (e 4) (e 5) ∧
      e 6 = internalSetTermValue (e 0) (e 2) (e 4) ∧ e 7 =
        internalSetTermValue (e 0) (e 2) (e 5) := by
  have B (f : Fin 2 → V) : V ⊧/f rankTaggedBelow ↔ rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  cases negative <;> simp [inputData, B]

def rule (negative : Bool) (R : Language.Set.Rel 2) : Sentence S₄ :=
  ∀¹* (guard negative R 🡒 (source 🡘 primitive negative R))

/-- An object-theoretic atom rule with the actual x=y or x∈y on the
right, rather than just a symbol for an atomic-truth predicate. -/
theorem expandedZF_proves_rule (negative : Bool) (R : Language.Set.Rel 2) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ constructibleRankTaggedGood 🡒
      rule negative R := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedTruth_defined s hr
  let := rankTaggedRank_defined s hr
  have evalP (e : Fin 8 → M) : Semiformula.Eval (s := s) e Empty.elim (primitive negative R) ↔
      (if negative then ¬ (standardStructure M).rel R ![e 6, e 7]
       else (standardStructure M).rel R ![e 6, e 7]) := by
    rw [primitive, Semiformula.eval_lMap, hr]
    cases negative <;> cases R <;> rfl
  simp only [models_iff, LogicalConnective.HomClass.map_imply,
    eval_constructibleRankTaggedGood s hr,
    rule, Semiformula.eval_allClosure]
  intro good e
  suffices
      (s.rel (Language.singleSetRelationSymbol 4) ![1, e 0, e 1, e 1] ∧
        rank (e 3) ∈ e 1 ∧
        e 3 = (if negative then internalSetNRel else internalSetRel) (setRelCode 2 R) (e 4) (e 5) ∧
        e 6 = internalSetTermValue (e 0) (e 2) (e 4) ∧
        e 7 = internalSetTermValue (e 0) (e 2) (e 5)) →
      (s.rel (Language.singleSetRelationSymbol 4) ![0, e 0, e 2, e 3] ↔
        (if negative then ¬ (standardStructure M).rel R ![e 6, e 7]
         else (standardStructure M).rel R ![e 6, e 7])) by
    simpa [guard, source, Semiformula.eval_substs, eval_lMap_eq_standard hr, eval_inputData,
      evalP] using this
  rintro ⟨marker, below, shape, htx, hty⟩
  have h := ((good (e 0)).2 (e 1) marker).2 (e 2) (e 3) below
  rw [shape] at h
  cases negative <;> cases R <;>
    simpa [setRelCode, shape, htx, hty, rel_eq_iff, rel_mem_iff] using h

/-- On the right side of the compiled rule the open terms from slots
six and seven occur *literally* in the native primitive atom. -/
theorem ruleInstance_primitive {P : V} (hP : IsInternalSetFormula (∅ : V) (4 : V) P)
    (b : V) (negative : Bool) (R : Language.Set.Rel 2) :
    (nativeSetPredicateExpansion hP).ruleInstance b (primitive negative R) =
      (if negative then internalSetNRel else internalSetRel) (setRelCode 2 R)
        (b ‘ (6 : V)) (b ‘ (7 : V)) := by
  let v : Fin 2 → SyntacticSemiterm S₄ 8 := fun i ↦
    Rew.emb ((![#6, #7] : Fin 2 → ClosedSemiterm S₄ 8) i)
  cases negative
  · have h : (nativeSetPredicateExpansion hP).value ((primitive false R : Semisentence S₄ 8) :
    Semiproposition S₄ 8) =
        internalSetRel (setRelCode 2 R) (internalSetBvar (6 : V)) (internalSetBvar (7 : V)) :=
      nativeSetExpansion_value_rel (fun _ ↦ P) (fun i ↦ i.down ▸ hP) R v
    unfold NativeSetRelationAssignment.ruleInstance
    rw [h, internalSetSubst, internalSetSubstAt_rel zero_mem_ω]
    simp
  · have h : (nativeSetPredicateExpansion hP).value ((primitive true R : Semisentence S₄ 8) :
    Semiproposition S₄ 8) =
        internalSetNRel (setRelCode 2 R) (internalSetBvar (6 : V)) (internalSetBvar (7 : V)) :=
      nativeSetExpansion_value_nrel (fun _ ↦ P) (fun i ↦ i.down ▸ hP) R v
    unfold NativeSetRelationAssignment.ruleInstance
    rw [h, internalSetSubst, internalSetSubstAt_nrel zero_mem_ω]
    simp

/-- Both signed derivations under arbitrary assumptions Γ. The input is
a proof of term lookups and constructor/rank data, not disquotation. -/
theorem signed_equivalence {P b Γ : V} (hP : IsInternalSetFormula (∅ : V) (4 : V) P)
    (negative : Bool) (R : Language.Set.Rel 2)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((8 : ℕ) : V))
    (good : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (schematicPredicateStep constructibleRankTaggedGood P) Γ))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert ((nativeSetPredicateExpansion hP).ruleInstance b (guard negative R)) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hP).ruleInstance b source)
      ((if negative then internalSetNRel else internalSetRel) (setRelCode 2 R) (b ‘ (6 : V)) (b ‘
        (7 : V))) := by
  rw [← ruleInstance_primitive hP]
  let I := nativeSetPredicateExpansion hP
  have hΓ : IsInternalSetSequent Γ := good.sequent.subset (by intro x hx; simp [hx])
  have h := expandedSinglePredicateZF_replay hP (expandedZF_proves_rule negative R)
  rw [NativeSetRelationAssignment.value_sentence_imp] at h
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  rw [schematicPredicateStep_eq _ hP] at good
  have hRule := hc.modusPonens_context good
  let D := primitive negative R
  let φ := guard negative R 🡒 ((source 🡒 D) ⋏ (D 🡒 source))
  have hMat := I.apply_ruleInstance φ hRule hb
  dsimp only [φ] at hMat
  rw [I.ruleInstance_imp, I.ruleInstance_and, I.ruleInstance_imp, I.ruleInstance_imp] at hMat
  have heq := hMat.modusPonens_context hg
  exact ⟨heq.and_elim_left_context.imp_expand_context (I.ruleInstance_open source hb),
    heq.and_elim_right_context.imp_expand_context (I.ruleInstance_open D hb)⟩

end RankTaggedAtom
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRankTaggedContextQuantifiers -/

namespace FFL.FirstOrder.SetTheory.InternalSetSignedEquivalenceIn
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {T Γ p q g : V}

private theorem guardDisj_forward (hg : IsInternalSetOpenFormula g)
    (h : InternalSetTaitProvable T (insert (internalSetNeg p) (insert q (insert (internalSetNeg
      g) Γ)))) :
    InternalSetTaitProvable T
      (insert (internalSetNeg (internalSetOr (internalSetNeg g) p)) (insert (internalSetOr
        (internalSetNeg g) q) Γ)) := by
  have hΓ : IsInternalSetSequent Γ := h.sequent.subset (by intro x hx; simp [hx])
  have hq := h.sequent.2 q (by simp)
  have hp := h.sequent.2 (internalSetNeg p) (by simp)
  have swap (a b D : V) : insert a (insert b D) = insert b (insert a D) :=
    by ext x; simp [or_left_comm]
  have idg : InternalSetTaitProvable T (insert (internalSetNeg g) (insert g Γ)) :=
    internalSetTaitProvable_closed (p := g) ((hΓ.insert hg).insert hg.neg) (by simp) (by simp)
  have pos := idg.or_intro_left_context hq
  rw [swap _ g Γ] at pos
  have neg : InternalSetTaitProvable T (insert (internalSetNeg g) (insert q (insert
    (internalSetNeg p) Γ))) := by
    rw [show insert (internalSetNeg g) (insert q (insert (internalSetNeg p) Γ)) =
      insert (internalSetNeg p) (insert q (insert (internalSetNeg g) Γ)) by
      ext x; simp [or_left_comm, or_comm, or_assoc]]
    exact h
  have neg' := neg.or_pack_context
  rw [swap _ (internalSetNeg p) Γ] at neg'
  rw [internalSetNeg_or, internalSetNeg_neg hg]
  exact pos.and_intro_context neg'

/-- A signed equivalence under hypothesis g yields an unconditional
equivalence of the two implications with that antecedent. -/
theorem disj_guard (h : InternalSetSignedEquivalenceIn T (insert (internalSetNeg g) Γ) p q)
    (hg : IsInternalSetOpenFormula g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetOr (internalSetNeg g) p) (internalSetOr
      (internalSetNeg g) q) :=
  ⟨guardDisj_forward hg h.forward, guardDisj_forward hg h.backward⟩

/-- The dual construction gives equivalence of g ∧ p and g ∧ q. -/
theorem conj_guard (h : InternalSetSignedEquivalenceIn T (insert (internalSetNeg g) Γ) p q)
    (hg : IsInternalSetOpenFormula g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAnd g p) (internalSetAnd g q) := by
  have hp := h.backward.sequent.2 p (by simp)
  have hq := h.forward.sequent.2 q (by simp)
  simpa only [internalSetNeg_or, internalSetNeg_neg hg, internalSetNeg_neg hp,
    internalSetNeg_neg hq] using
    (h.neg.disj_guard hg).neg

theorem all {p q : V} (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T (internalSetShiftSequent Γ) (internalSetSyntacticFree
      p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAll p) (internalSetAll q) :=
  ⟨ih.forward.all_congr_context hp hq hΓ, ih.backward.all_congr_context hq hp hΓ⟩

theorem exs {p q : V} (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T (internalSetShiftSequent Γ) (internalSetSyntacticFree
      p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs p) (internalSetExs q) :=
  ⟨ih.forward.exs_congr_context hp hq hΓ, ih.backward.exs_congr_context hq hp hΓ⟩

/-- The induction hypothesis needs to compare the opened children only
when the fresh eigenvariable satisfies the guard. The original side
sequent shifts, including old free-name guards, and is then restored. -/
theorem guarded_all {G : V} (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ
      (internalSetAll (internalSetOr (internalSetNeg G) p))
      (internalSetAll (internalSetOr (internalSetNeg G) q)) := by
  apply all (isInternalSetFormula_or_iff.mpr ⟨hG.neg,
    hp⟩) (isInternalSetFormula_or_iff.mpr ⟨hG.neg, hq⟩) hΓ
  have hFree (x y : V) : internalSetSyntacticFree (internalSetOr x y) =
      internalSetOr (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
        internalSetSubstAt_or zero_mem_ω
  rw [hFree, hFree, internalSetSyntacticFree_neg hG]
  exact ih.disj_guard hG.syntacticFree

theorem guarded_exs {G : V} (hG : IsInternalSetFormula (ω : V) (1 : V) G)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetFormula (ω : V) (1 : V) q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticFree q)) :
    InternalSetSignedEquivalenceIn T Γ
      (internalSetExs (internalSetAnd G p)) (internalSetExs (internalSetAnd G q)) := by
  apply exs (isInternalSetFormula_and_iff.mpr ⟨hG, hp⟩) (isInternalSetFormula_and_iff.mpr ⟨hG,
    hq⟩) hΓ
  have hFree (x y : V) : internalSetSyntacticFree (internalSetAnd x y) =
      internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
        internalSetSubstAt_and zero_mem_ω
  rw [hFree, hFree]
  exact ih.conj_guard hG.syntacticFree

end
end FFL.FirstOrder.SetTheory.InternalSetSignedEquivalenceIn

/-! ### ConstructibleNativeFormulaCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One canonical row, with no choices and no external bound on the
input formula's depth or its finite free-name labels. -/
noncomputable def constructibleTruthRow (k : V) : V :=
  value (schematicPredicateIteration constructibleRankTaggedStep
    (schematicPredicateStep constructibleRankTaggedSeed (internalSetFalsum : V))) k

def constructibleTruthRow.dfn : Semisentence ℒₛₑₜ 2 :=
  f“R k. !value.dfn R (!(schematicPredicateIteration.dfn constructibleRankTaggedStep)
    (!(schematicPredicateStep.dfn constructibleRankTaggedSeed) (!internalSetFalsum.dfn))) k”

instance constructibleTruthRow.defined :
    ℒₛₑₜ-function₁[V] constructibleTruthRow via constructibleTruthRow.dfn :=
  ⟨fun e ↦ by simp [constructibleTruthRow.dfn, constructibleTruthRow]⟩

theorem constructibleTruthRow_typed {k : V} (hk : k ∈ (ω : V)) :
    IsInternalSetFormula (∅ : V) (4 : V) (constructibleTruthRow k) :=
  schematicPredicateIteration_typed _ (schematicPredicateStep_typed constructibleRankTaggedSeed
    (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4))) k hk

theorem constructibleTruthRow_exact {k : V} (hk : k ∈ (ω : V)) :
    HasRankMarkerCertificate (constructibleTruthRow k) k :=
  constructibleRankMarkerIteration_exact (isInternalSetFormula_falsum_iff.mpr (ofNat_mem_ω 4)) k hk

/-- The same rank certificate suffices for all descendants of the input;
the chosen ordinal is one more than the actual set rank of the code. -/
theorem IsInternalSetFormula.constructibleTruthRow_certificates {n p : V}
    (hp : IsInternalSetFormula (ω : V) n p) :
    let k := succ (rank p)
    let R := constructibleTruthRow k
    k ∈ (ω : V) ∧ rank p ∈ k ∧ HasRankMarkerCertificate R k ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood R) ∧
    InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas R) := by
  intro k R
  have hk : k ∈ (ω : V) := ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega
    hp.codeTree.mem_cumulativeHierarchy_omega)
  exact ⟨hk, mem_succ_self _, constructibleTruthRow_exact hk,
    nativeZFProvable_constructibleRankIteration_certificates hk⟩

def constructibleNativeFormulaCertificatesSentence : Sentence ℒₛₑₜ :=
  f“∀ n p, !IsInternalSetFormula.dfn (!isω) n p →
    ∃ k R, !succ.dfn k (!rank.dfn p) ∧ !constructibleTruthRow.dfn R k ∧ k ∈ !isω ∧
      !rankTaggedBelow p k ∧ !rankMarkerCertificateFormula R k ∧
      !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn constructibleRankTaggedGood) R) ∧
      !InternalSetZFProvable.dfn (!(schematicPredicateStep.dfn constructibleRankTaggedSchemas) R)”

/-- A single sentence of ZF, not a family ranging over external formulas. -/
theorem zf_proves_constructibleNativeFormulaCertificates : 𝗭𝗙 ⊢
  constructibleNativeFormulaCertificatesSentence := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices ∀ n p : M, IsInternalSetFormula (ω : M) n p →
      succ (rank p) ∈ (ω : M) ∧ rank p ∈ succ (rank p) ∧
      HasRankMarkerCertificate (constructibleTruthRow (succ (rank p))) (succ (rank p)) ∧
      InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedGood
        (constructibleTruthRow (succ (rank p)))) ∧
      InternalSetZFProvable (schematicPredicateStep constructibleRankTaggedSchemas
        (constructibleTruthRow (succ (rank p)))) by
    simpa [constructibleNativeFormulaCertificatesSentence, models_iff, rankTaggedBelow] using this
  intro n p hp
  have h := hp.constructibleTruthRow_certificates
  exact ⟨h.1, mem_succ_self _, h.2.2⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRealizedAssignment -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

namespace RealizedAssignment

def readBody : Semisentence ℒₛₑₜ 3 := f“z x v. z ∈ !domain.dfn v ∧ !value.dfn x v z”

/-- A genuine universally quantified object-language certificate: an index name
may first become provable after this derivation is shifted or weakened. -/
def test (N : Semisentence L 1) : Semisentence L 2 :=
  ∀¹ ((N ⇜ ![#0]) 🡒 readBody.lMap ι)

def proj {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) : Semisentence L m :=
  Rew.subst (fun i ↦ (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ

def guard : Semisentence L 5 := proj ![0, 1, 2, 3] (nativeBinderAssignmentGuard.lMap ι)
def head : Semisentence L 5 := proj ![2, 3] (test (isEmpty.lMap ι))
def old : Semisentence L 5 := proj ![4, 1] (test rankMarkerNumeral)
def tail : Semisentence L 5 := proj ![4, 3] (test rankMarkerCanonicalNumeralSucc)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section Semantics
variable [s : Tarski.Structure L V] (hr : s.lMap ι = standardStructure V)
include hr

theorem eval_test (N : Semisentence L 1) (e : Fin 2 → V) :
    Semiformula.Eval (s := s) e Empty.elim (test N) ↔
      ∀ z : V, Semiformula.Eval (s := s) ![z] Empty.elim N →
        z ∈ domain (e 1) ∧ e 0 = (e 1) ‘ z := by
  have hB (f : Fin 3 → V) : V ⊧/f readBody ↔ f 0 ∈ domain (f 2) ∧ f 1 = (f 2) ‘ (f 0) :=
    by simp [readBody]
  simp [test, eval_lMap_eq_standard hr, hB]

end Semantics

theorem expanded_rules :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀¹* (guard 🡒 (head ⋏ (old 🡒 tail))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  have hs (e : Fin 2 → M) : M ⊧/e isSucc ↔ e 0 = succ (e 1) := by
    rw [val_isSucc_iff]
    exact ⟨fun h ↦ mem_ext_iff.mpr fun x ↦ (h x).trans mem_succ_iff.symm, fun h x ↦
      h ▸ mem_succ_iff⟩
  simp only [models_iff, Semiformula.eval_allClosure]
  intro e
  have projEval {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) (w : Fin m → M) :
      Semiformula.Eval (s := s) w Empty.elim (proj σ φ) ↔
        Semiformula.Eval (s := s) (w ∘ σ) Empty.elim φ :=
    Semiformula.eval_substs _ _
  have hG (f : Fin 4 → M) : M ⊧/f nativeBinderAssignmentGuard ↔
      f 0 ∈ (ω : M) ∧ f 1 ∈ range (f 1) ^ (f 0) ∧ f 3 =
        internalSetIntrinsicPrepend (f 2) (f 1) := by
    simp [nativeBinderAssignmentGuard]
  have hE (f : Fin 1 → M) : M ⊧/f isEmpty ↔ f 0 = ∅ := by simp [isEmpty_iff_eq_empty]
  suffices (e 0 ∈ (ω : M) ∧ e 1 ∈ range (e 1) ^ (e 0) ∧
        e 3 = internalSetIntrinsicPrepend (e 2) (e 1)) →
      ((∅ : M) ∈ domain (e 3) ∧ e 2 = (e 3) ‘ (∅ : M)) ∧
      ((∀ a : M, s.rel (.inr (.inr ⟨rfl⟩)) ![a] → a ∈ domain (e 1) ∧ e 4 = (e 1) ‘ a) →
        ∀ z : M, (∃ a : M, s.rel (.inr (.inr ⟨rfl⟩)) ![a] ∧ z = succ a) →
          z ∈ domain (e 3) ∧ e 4 = (e 3) ‘ z) by
    simpa [guard, head, old, tail, projEval, eval_test hr, eval_lMap_eq_standard hr, hG, hE,
      eval_canonicalRankMarkerSucc hr, rankMarkerNumeralSucc, rankMarkerNumeral, hs] using this
  rintro ⟨hn, hv, hq⟩
  let A := insert (e 2) (range (e 1))
  have ht : IsInternalAssignment A (e 0) (e 1) :=
    ⟨hn, mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 2 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq, internalSetIntrinsicPrepend_eq ht hw, domain_eq_of_mem_function (ht.prepend hw).2,
    domain_eq_of_mem_function hv]
  let := IsOrdinal.nat hn
  constructor
  · exact ⟨IsOrdinal.empty_mem_iff_nonempty.mpr ⟨_, mem_succ_self _⟩,
    by simpa only [zero_def] using (assignmentPrepend_zero ht hw).symm⟩
  · rintro h z ⟨a, ha, rfl⟩
    obtain ⟨hi, hv'⟩ := h a ha
    let := IsOrdinal.nat (IsOrdinal.ω.transitive _ hn _ hi)
    exact ⟨mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hi)),
      hv'.trans (assignmentPrepend_succ ht hw hi).symm⟩

/-- The raw uniform native matrix. Only the label name varies with the
internal index; no external coding/decoding of its numeral is involved. -/
noncomputable def matrix (name : V) : V :=
  internalSetAll (internalSetImp (internalSetClosedBoundRename (fun _ : Fin 1 ↦ (0 : Fin 3)) name)
    (quoteSetSemisentence readBody))

theorem value_test (P : {r : ℕ} → RankMarkerSlots r → V)
    (hP : ∀ {r} (i : RankMarkerSlots r), IsInternalSetFormula (∅ : V) (r : V) (P i))
    (N : Semisentence L 1) :
    let I := nativeSetExpansion P hP
    I.value (test N : Semiproposition L 2) = matrix (I.value (N : Semiproposition L 1)) := by
  let I := nativeSetExpansion P hP
  let u : Fin 1 → ClosedSemiterm L 3 := ![#0]
  have hU : I.value ((N ⇜ u : Semisentence L 3) : Semiproposition L 3) =
      internalSetClosedBoundRename (fun _ : Fin 1 ↦
        (0 : Fin 3)) (I.value (N : Semiproposition L 1)) := by
    rw [I.value_closed_application]
    apply (congrArg (internalSetPredicateCall (ω : V) (3 : V) _) ?_).trans
      (internalSetPredicateCall_boundIndices (fun _ : Fin 1 ↦
        (0 : Fin 3)) (I.value_semisentence_formula N))
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  let B := readBody.lMap ι
  have hB : I.value (Rew.emb ▹ B) = quoteSetSemisentence readBody :=
    nativeSetExpansion_value_pure_closed P hP readBody
  change I.value (Rew.emb ▹ (∀¹ ((N ⇜ u) 🡒 B))) = _
  simp only [Rewriting.app_all, Rew.q_emb, LogicalConnective.HomClass.map_imply]
  change internalSetAll (internalSetOr (I.value (∼(Rew.emb ▹ (N ⇜ u)))) (I.value (Rew.emb ▹ B))) = _
  rw [I.value_neg, hU, hB]
  rfl

noncomputable def entry (i out v : V) : V :=
  internalSetSubst (ω : V) 0 (quoteNativeTuple ![out,
    v]) internalSetFreeIdentityMap (matrix (internalSetCodeName i))

instance matrix.definable : ℒₛₑₜ-function₁[V] matrix :=
  Language.DefinableFunction₁.comp (F := internalSetAll)
    (Language.DefinableFunction₂.comp (F := internalSetImp)
      (Language.DefinableFunction₁.comp (F := internalSetClosedBoundRename (fun _ : Fin 1 ↦
        (0 : Fin 3))) (.projection 0))
      (.const (quoteSetSemisentence readBody)))

instance entry.definable : ℒₛₑₜ-function₃[V] entry := by
  refine Language.DefinableFunction₅.comp (F := internalSetSubst) (.const (ω : V)) (.const 0)
    ?_ (.const internalSetFreeIdentityMap)
    (Language.DefinableFunction₁.comp (F := matrix) (Language.DefinableFunction₁.comp (F :=
      internalSetCodeName) (.projection 0)))
  exact quoteNativeTuple_function_definable _ (fun j ↦ Fin.cases (.projection 1)
    (fun k ↦ Fin.cases (.projection 2) (fun l ↦ l.elim0) k) j)

theorem ruleInstance_test (P : {r : ℕ} → RankMarkerSlots r → V)
    (hP : ∀ {r} (j : RankMarkerSlots r), IsInternalSetFormula (∅ : V) (r : V) (P j))
    (N : Semisentence L 1) {i out v : V}
    (hn : (nativeSetExpansion P hP).value (N : Semiproposition L 1) = internalSetCodeName i) :
    (nativeSetExpansion P hP).ruleInstance (quoteNativeTuple ![out, v]) (test N) =
      entry i out v := by
  unfold NativeSetRelationAssignment.ruleInstance entry
  rw [value_test P hP N, hn]

private noncomputable def dummy : V := quoteSetSemisentence (⊤ : Semisentence ℒₛₑₜ 2)

private theorem dummy_typed : IsInternalSetFormula (∅ : V) (2 : V) dummy :=
  isInternalSetFormula_quoteSetSemisentence _ (⊤ : Semisentence ℒₛₑₜ 2)

private noncomputable abbrev P (i : V) := @rankMarkerBodies V dummy dummy (internalSetCodeName i)

private theorem typed (i : V) {r : ℕ} (j : RankMarkerSlots r) :
    IsInternalSetFormula (∅ : V) (r : V) (P i j) :=
  rankMarkerBodies_typed dummy_typed dummy_typed (internalSetCodeName_formula i) j

private noncomputable abbrev interp (i : V) := nativeSetExpansion (P i) (typed i)

private theorem name_value (i : V) :
    (interp i).value (rankMarkerNumeral : Semiproposition L 1) = internalSetCodeName i := by
  change internalSetPredicateCall (ω : V) (1 : V) (internalSetCodeName i) _ = _
  apply (congrArg (internalSetPredicateCall (ω : V) (1 : V) _) ?_).trans
    (internalSetPredicateCall_boundIdentity (internalSetCodeName_formula i))
  funext a
  exact Fin.cases rfl (fun j ↦ Fin.elim0 j) a

private theorem project_tuple {n m : ℕ} (I : NativeSetRelationAssignment L V)
    (w : Fin m → V) (hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j)) (σ : Fin n → Fin m)
    (φ : Semisentence L n) :
    I.ruleInstance (quoteNativeTuple w) (proj σ φ) =
      I.ruleInstance (quoteNativeTuple (w ∘ σ)) φ := by
  apply I.ruleInstance_project σ φ (quoteNativeTuple_mem_function _ (fun j ↦
    mem_internalSetTerms.mpr (hw j)))
    (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hw (σ j))))
  intro j
  rw [quoteNativeTuple_value, quoteNativeTuple_value]

private theorem replay {m : ℕ} (i : V) (φ : Semisentence L m)
    (hφ : (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀¹* φ)
    (w : Fin m → V) (hw : ∀ j,
      IsInternalSetTerm (ω : V) 0 (w j)) {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert ((interp i).ruleInstance
      (quoteNativeTuple w) φ) Γ) := by
  have h := expandedSetZFTheory_replay (P i) (typed i) hφ
  have hc := h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  exact (interp i).apply_ruleInstance φ hc (quoteNativeTuple_mem_function _ (fun j ↦
    mem_internalSetTerms.mpr (hw j)))

private theorem guard_entry_rules {i Γ : V} (hi : i ∈ (ω : V)) (w : Fin 5 → V)
    (hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j))
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![w 0, w 1, w 2,
        w 3]) nativeBinderAssignmentGuard) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry 0 (w 2) (w 3)) Γ) ∧
      (InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry i (w 4) (w 1)) Γ) →
        InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry (succ i) (w 4) (w 3))
          Γ)) := by
  let I := interp i
  have hΓ := hg.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := replay i _ expanded_rules w hw hΓ
  change InternalSetTaitProvable _ (insert (I.ruleInstance _ (guard 🡒 (head ⋏ (old 🡒 tail)))) Γ)
    at h
  rw [I.ruleInstance_imp, I.ruleInstance_and, I.ruleInstance_imp] at h
  unfold guard head old tail at h
  rw [project_tuple I w hw, project_tuple I w hw, project_tuple I w hw, project_tuple I w hw] at h
  have hg' : w ∘ (![0, 1, 2, 3] : Fin 4 → Fin 5) = ![w 0, w 1, w 2, w 3] :=
    Matrix.fun_eq_vec_four _
  have hh : w ∘ (![2, 3] : Fin 2 → Fin 5) = ![w 2, w 3] := (Matrix.fun_eq_vec_two _)
  have ho : w ∘ (![4, 1] : Fin 2 → Fin 5) = ![w 4, w 1] := (Matrix.fun_eq_vec_two _)
  have ht : w ∘ (![4, 3] : Fin 2 → Fin 5) = ![w 4, w 3] := (Matrix.fun_eq_vec_two _)
  have hzero : I.value (isEmpty.lMap ι : Semiproposition L 1) = internalSetCodeName 0 := by
    change I.value ((isEmpty.lMap ι : Semisentence L 1) : Semiproposition L 1) =
      internalSetCodeName (∅ : V)
    exact (nativeSetExpansion_value_pure_closed (P i) (typed i) isEmpty).trans
      internalSetCodeName_empty.symm
  have hsucc : I.value (rankMarkerCanonicalNumeralSucc : Semiproposition L 1) =
    internalSetCodeName (succ i) :=
    (rankMarker_value_canonicalNumeralSucc dummy_typed dummy_typed (internalSetCodeName_formula
      i)).trans (internalSetCodeName_succ hi).symm
  rw [hg', hh, ho, ht, nativeSetExpansion_ruleInstance_pure (P i) (typed i),
    ruleInstance_test (P i) (typed i) _ hzero, ruleInstance_test (P i) (typed i) _ (name_value i),
    ruleInstance_test (P i) (typed i) _ hsucc] at h
  have h' := h.modusPonens_context hg
  exact ⟨h'.and_elim_left_context, h'.and_elim_right_context.modusPonens_context⟩

def queried : Semisentence L 3 := .rel (.inr (.inr ⟨rfl⟩)) (fun _ ↦ #2)

private theorem expanded_lookup :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀¹*
      (proj ![0, 1] (test rankMarkerNumeral) 🡒 (queried 🡒 value.dfn.lMap ι)) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simp only [models_iff, Semiformula.eval_allClosure]
  intro e
  have he (f : Fin 3 → M) : M ⊧/f value.dfn ↔ f 0 = (f 1) ‘ (f 2) := by simp
  have hpr : Semiformula.Eval (s := s) e Empty.elim (proj ![0, 1] (test rankMarkerNumeral)) ↔
      Semiformula.Eval (s := s) (e ∘ ![0, 1]) Empty.elim (test rankMarkerNumeral) :=
        Semiformula.eval_substs _ _
  have hq : Semiformula.Eval (s := s) e Empty.elim queried ↔
      s.rel (.inr (.inr ⟨rfl⟩)) ![e 2] := by
    rw [queried, Semiformula.eval_rel]
    have hv : Semiterm.val (s := s) e Empty.elim ∘ (fun _ : Fin 1 ↦ (#2 : Semiterm L Empty 3)) =
        ![e 2] := by funext i; fin_cases i; rfl
    rw [hv]
  suffices (∀ z : M, s.rel (.inr (.inr ⟨rfl⟩)) ![z] → z ∈ domain (e 1) ∧ e 0 = (e 1) ‘ z) →
      s.rel (.inr (.inr ⟨rfl⟩)) ![e 2] → e 0 = (e 1) ‘ (e 2) by
    simp only [LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq,
      hpr, eval_test hr, eval_lMap_eq_standard hr, he, hq,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simpa [rankMarkerNumeral] using this
  intro h hz
  exact (h (e 2) hz).2

theorem lookup_hf {Γ i c out v z : V} (hi : i ∈ (ω : V)) (hc : internalSetHFDecode c = i)
    (hout : IsInternalSetTerm (ω : V) 0 out) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hz : IsInternalSetTerm (ω : V) 0 z)
    (hr : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (entry i out v) Γ))
    (hn : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst z
      (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![out, v,
      z] value.dfn) Γ) := by
  let I := interp i
  let w : Fin 3 → V := ![out, v, z]
  have hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j) := by
    simpa [w, Fin.forall_fin_succ] using And.intro hout (And.intro hv hz)
  have hΓ := hr.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := replay i _ expanded_lookup w hw hΓ
  change InternalSetTaitProvable _ (insert (I.ruleInstance _ (_ 🡒 (queried 🡒 _))) Γ) at h
  have hpr : w ∘ (![0, 1] : Fin 2 → Fin 3) = ![out, v] := (Matrix.fun_eq_vec_two _)
  have hq := I.ruleInstance_rel_projections (.inr (.inr ⟨rfl⟩) : (Language.setWithRelations
    RankMarkerSlots).Rel 1) (fun _ ↦ (2 : Fin 3)) w hw
  change I.ruleInstance (quoteNativeTuple w) queried =
    internalSetPredicateCall (ω : V) 0 (internalSetCodeName i) (fun _ : Fin 1 ↦ z) at hq
  rw [Matrix.constant_eq_singleton,
    internalSetPredicateCall_singleton_eq_syntacticSubst (internalSetCodeName_formula i) hz] at hq
  rw [I.ruleInstance_imp, I.ruleInstance_imp, project_tuple I w hw, hpr,
    ruleInstance_test (P i) (typed i) _ (name_value i),
    hq, nativeSetExpansion_ruleInstance_pure (P i) (typed i),
      quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j))] at h
  exact (h.modusPonens_context hr).modusPonens_context
    ((internalSetZFNameImp_hfName_codeName_of_nat hi hc).of_instance hz hn)

theorem matrix_typed (i : V) : IsInternalSetFormula (∅ : V) (2 : V) (matrix (internalSetCodeName
  i)) := by
  have h := (interp i).value_semisentence_formula (test rankMarkerNumeral)
  rwa [value_test (P i) (typed i), name_value] at h

theorem shift_entry (i : V) {out v : V}
    (hout : IsInternalSetTerm (ω : V) 0 out) (hv : IsInternalSetTerm (ω : V) 0 v) :
    internalSetSyntacticShift (entry i out v) =
      entry i (internalSetTermFreeShift out) (internalSetTermFreeShift v) := by
  let w : Fin 2 → V := ![out, v]
  let w' : Fin 2 → V := ![internalSetTermFreeShift out, internalSetTermFreeShift v]
  have hw : ∀ j, IsInternalSetTerm (ω : V) 0 (w j) := by
    simpa [w, Fin.forall_fin_succ] using And.intro hout hv
  have hw' : ∀ j, IsInternalSetTerm (ω : V) 0 (w' j) := by
    simpa [w', Fin.forall_fin_succ] using And.intro hout.termFreeShift hv.termFreeShift
  have he : (fun j ↦ internalSetTermFreeShift (w j)) = w' := (Matrix.fun_eq_vec_two _)
  unfold entry
  rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun j ↦ mem_internalSetTerms.mpr (hw j)),
    quoteNativeTuple_eq_quoteInternalAssignment w' (fun j ↦ mem_internalSetTerms.mpr (hw' j)),
    internalSetSyntacticShift_subst_quote w (matrix_typed i) hw, he]

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The open term `v` realizes the actual native tuple `terms` in Γ.
Each named slot comes with a uniform proof, not an implication between
provability claims; in particular opening new index names is harmless. -/
def InternalSetRealizedAssignment (Γ n terms v : V) : Prop :=
  IsInternalSetSequent Γ ∧ n ∈ (ω : V) ∧ terms ∈ internalSetTerms (ω : V) (0 : V) ^ n ∧
    IsInternalSetTerm (ω : V) 0 v ∧ ∀ i ∈ n, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (RealizedAssignment.entry i (terms ‘ i) v) Γ)

namespace InternalSetRealizedAssignment
instance definable : ℒₛₑₜ-relation₄[V] InternalSetRealizedAssignment := by
  unfold InternalSetRealizedAssignment
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 0)
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (P :=
    IsInternalSetTerm) (.const (ω : V)) (.const 0) (.projection 3)
  apply Language.Definable.all
  apply Language.Definable.imp
  · zdef
  exact Language.DefinableRel.comp (P := InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
    (Language.DefinableFunction₂.comp (F := insert)
      (Language.DefinableFunction₃.comp (F := RealizedAssignment.entry) (.projection 0)
        (Language.DefinableFunction₂.comp (F :=
          value) (.projection 3) (.projection 0)) (.projection 4))
      (.projection 1))

variable {Γ Δ n b v : V}

theorem term (h : InternalSetRealizedAssignment Γ n b v) {i : V} (hi : i ∈ n) :
    IsInternalSetTerm (ω : V) 0 (b ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function h.2.2.1 _ (value_mem_range h.2.2.1 hi))

theorem empty (hΓ : IsInternalSetSequent Γ) (hv : IsInternalSetTerm (ω : V) 0 v) :
    InternalSetRealizedAssignment Γ 0 ∅ v :=
  ⟨hΓ, zero_mem_ω, (IsInternalAssignment.empty _).2, hv, fun _ h ↦ (not_mem_empty h).elim⟩

theorem weaken (h : InternalSetRealizedAssignment Γ n b v) (hΔ : IsInternalSetSequent Δ) (hsub :
  Γ ⊆ Δ) :
    InternalSetRealizedAssignment Δ n b v := by
  refine ⟨hΔ, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro i hi
  have H := h.2.2.2.2 i hi
  exact H.weaken (hΔ.insert (H.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · simp
    · exact mem_insert.mpr (.inr (hsub x hx)))

theorem shift (h : InternalSetRealizedAssignment Γ n b v) :
    InternalSetRealizedAssignment (internalSetShiftSequent Γ) n (internalSetFreeShiftTuple b)
      (internalSetTermFreeShift v) := by
  refine ⟨h.1.shift, h.2.1, internalSetFreeShiftTuple_mem_function h.2.2.1,
    h.2.2.2.1.termFreeShift, ?_⟩
  intro i hi
  have H := (h.2.2.2.2 i hi).shift
  rw [internalSetShiftSequent_insert, RealizedAssignment.shift_entry i (h.term hi) h.2.2.2.1] at H
  rwa [internalSetFreeShiftTuple_value h.2.2.1 hi]

theorem lookup_hf (h : InternalSetRealizedAssignment Γ n b v) {i c z : V} (hi : i ∈ n)
    (hc : internalSetHFDecode c = i) (hz : IsInternalSetTerm (ω : V) 0 z)
    (hn : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst z
      (internalSetHFName c)) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![b ‘ i, v,
      z] value.dfn) Γ) :=
  RealizedAssignment.lookup_hf (IsOrdinal.ω.transitive _ h.2.1 _ hi) hc (h.term hi) h.2.2.2.1 hz
    (h.2.2.2.2 i hi) hn

theorem prepend (h : InternalSetRealizedAssignment Γ n b v) {k w q : V}
    (hk : IsInternalSetTerm (ω : V) 0 k) (hw : IsInternalSetTerm (ω : V) 0 w) (hq :
      IsInternalSetTerm (ω : V) 0 q)
    (guard : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![k, v, w, q]) nativeBinderAssignmentGuard) Γ)) :
    InternalSetRealizedAssignment Γ (succ n) (internalSetBoundCons n w b) q := by
  refine ⟨h.1, ω_succ_closed h.2.1, internalSetBoundCons_mem_function h.2.1 h.2.2.1 hw, hq, ?_⟩
  intro j hj
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed h.2.1) _ hj) with rfl
    | ⟨i, hi, rfl⟩
  · rw [internalSetBoundCons_zero h.2.1 h.2.2.1 hw]
    have ht : ∀ t, IsInternalSetTerm (ω : V) 0 ((![k, v, w, q, w] : Fin 5 → V) t) := by
      simpa [Fin.forall_fin_succ] using And.intro hk ⟨h.2.2.2.1, hw, hq, hw⟩
    exact (RealizedAssignment.guard_entry_rules zero_mem_ω _ ht guard).1
  · have hin : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat h.2.1).transitive _ lt _ (mem_succ_self i)
    rw [internalSetBoundCons_succ h.2.1 h.2.2.1 hw hin]
    have ht : ∀ t, IsInternalSetTerm (ω : V) 0 ((![k, v, w, q, b ‘ i] : Fin 5 → V) t) := by
      simpa [Fin.forall_fin_succ] using And.intro hk ⟨h.2.2.2.1, hw, hq, h.term hin⟩
    exact (RealizedAssignment.guard_entry_rules hi _ ht guard).2 (h.2.2.2.2 i hin)

/-- Standard eigenvariable convention: old free names are shifted, then the
fresh name zero is pushed before them. Extra side assumptions in Δ are allowed. -/
theorem eigen (h : InternalSetRealizedAssignment Γ n b v) (hΔ : IsInternalSetSequent Δ)
    (hsub : internalSetShiftSequent Γ ⊆ Δ) {k q : V}
    (hk : IsInternalSetTerm (ω : V) 0 k) (hq : IsInternalSetTerm (ω : V) 0 q)
    (guard : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![k, internalSetTermFreeShift v,
        internalSetFvar (0 : V), q]) nativeBinderAssignmentGuard) Δ)) :
    InternalSetRealizedAssignment Δ (succ n) (internalSetEigenTuple n b) q :=
  (h.shift.weaken hΔ hsub).prepend hk (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,
    zero_mem_ω⟩) hq guard

end InternalSetRealizedAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Opening after substituting at the first binder works for any source
free-name domain X, including the empty or internally finite domains. -/
theorem internalSetSyntacticFree_substBody_on {X n p b f : V}
    (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function hf
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hCompose : InternalSetSubstMapsComposeOn
      X (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b) (internalSetShiftMap (ω : V) 0 f) X
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω
      0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) X := by
    refine ⟨ofNat_mem_ω 1, zero_mem_ω, zero_mem_ω, hLift, hShift,
      internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeShiftMap_mem_function, internalSetOpenedBoundMap_mem_function hn hb,
      internalSetOpenedFreeMap_mem_function hf, subset_refl _, subset_refl _, subset_refl _, ?_, ?_⟩
    · intro i hi
      exact (internalSetTermSubstMap_value ((domain_eq_of_mem_function hLift).symm ▸ hi)).symm
    · intro x hx
      exact (internalSetTermSubstMap_value ((domain_eq_of_mem_function hShift).symm ▸ hx)).symm
  apply internalSetSubstAt_comp (D₁ := X) (D₂ := (ω : V)) (D₃ := X)
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  simpa only [show ((1 : ℕ) : V) = succ (0 : V) from rfl, show (1 : V) = succ (0 : V) from rfl,
    internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hCompose

/-- The matrix behind the guarded quantifier after the outer substitution.
The outer maps are lifted once; the guard itself has no free names. -/
noncomputable def internalSetRelativizedBinderBody (G b f p : V) : V :=
  internalSetRelativize G (internalSetSubstAt (ω : V) 0 b f (1 : V) p)

private theorem substBody_typed {X n p b f : V}
    (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈
      internalSetTerms (ω : V) (0 : V) ^ X) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetSubstAt (ω : V) 0 b f (1 : V) p) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have h := (isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩).subst zero_mem_ω hb hf
  rw [internalSetSubst, internalSetSubstAt_all zero_mem_ω] at h
  exact (isInternalSetFormula_all_iff.mp h).2

theorem internalSetRelativizedBinderBody_formula {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈
      internalSetTerms (ω : V) (0 : V) ^ X) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetRelativizedBinderBody G b f p) :=
  (substBody_typed hp hb hf).relativize (hG.mono_free (empty_subset _))

/-- The actual open matrix is the inductive target with the eigenvariable
in bound slot zero and all old terms shifted, on the very same guard. -/
theorem internalSetRelativizedBinderBody_open {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈
      internalSetTerms (ω : V) (0 : V) ^ X) :
    internalSetSyntacticFree (internalSetRelativizedBinderBody G b f p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f)
        (internalSetRelativize G p) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetRelativizedBinderBody,
    internalSetSyntacticFree_relativize (substBody_typed hp hb hf) hG,
    internalSetSyntacticFree_substBody_on hp hb hf,
    internalSetSubst_relativize hp hG zero_mem_ω (ω_succ_closed hn)
      (internalSetOpenedBoundMap_mem_function hn hb)]

theorem internalSetRelativized_all_subst {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetAll p)) =
      internalSetAll (internalSetOr (internalSetNeg G) (internalSetRelativizedBinderBody G b f
        p)) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSubst_relativize (isInternalSetFormula_all_iff.mpr ⟨hn, hp⟩) hG zero_mem_ω hn hb,
    internalSetSubst, internalSetSubstAt_all zero_mem_ω, internalSetRelativize_all]
  rfl

theorem internalSetRelativized_exs_subst {X n G b f p : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetExs p)) =
      internalSetExs (internalSetAnd G (internalSetRelativizedBinderBody G b f p)) := by
  have hn := IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  rw [internalSetSubst_relativize (isInternalSetFormula_exs_iff.mpr ⟨hn, hp⟩) hG zero_mem_ω hn hb,
    internalSetSubst, internalSetSubstAt_exs zero_mem_ω, internalSetRelativize_exs]
  rfl

namespace InternalSetSignedEquivalenceIn

/-- The child comparison may assume that the fresh variable satisfies G.
The conclusion contains the literal simultaneous substitution at the
original guarded quantifier, rather than a propositionally equivalent target. -/
theorem relativized_all {T Γ X n G b f p q : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree q)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f)
        (internalSetRelativize G p))) :
    InternalSetSignedEquivalenceIn T Γ (internalSetAll (internalSetOr (internalSetNeg G) q))
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetAll p))) := by
  rw [internalSetRelativized_all_subst hG hp hb]
  apply guarded_all (hG.mono_free (empty_subset _)) hq (internalSetRelativizedBinderBody_formula
    hG hp hb hf) hΓ
  rwa [internalSetRelativizedBinderBody_open hG hp hb hf]

theorem relativized_exs {T Γ X n G b f p q : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hp : IsInternalSetFormula X (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (hq : IsInternalSetFormula (ω : V) (1 : V) q) (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSyntacticFree q)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f)
        (internalSetRelativize G p))) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetAnd G q))
      (internalSetSubst (ω : V) 0 b f (internalSetRelativize G (internalSetExs p))) := by
  rw [internalSetRelativized_exs_subst hG hp hb]
  apply guarded_exs (hG.mono_free (empty_subset _)) hq (internalSetRelativizedBinderBody_formula
    hG hp hb hf) hΓ
  rwa [internalSetRelativizedBinderBody_open hG hp hb hf]

end InternalSetSignedEquivalenceIn
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportGraph -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace InternalSetSignedEquivalenceIn

/-- Eliminate an auxiliary witness from a signed comparison. Totality
is needed only for the reverse implication; uniqueness is not needed.
The induction hypothesis assumes g at the actual fresh witness, while
the target q contains no such variable and is therefore shifted. -/
theorem exs_total_graph {T Γ g p q : V}
    (hg : IsInternalSetFormula (ω : V) (1 : V) g) (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hq : IsInternalSetOpenFormula q)
    (total : InternalSetTaitProvable T (insert (internalSetExs g) Γ))
    (ih : InternalSetSignedEquivalenceIn T (insert (internalSetNeg (internalSetSyntacticFree g))
      (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetAnd g p)) q := by
  have hΓ : IsInternalSetSequent Γ := total.sequent.subset (by intro x hx; simp [hx])
  have hgp : IsInternalSetFormula (ω : V) (1 : V) (internalSetAnd g p) :=
    isInternalSetFormula_and_iff.mpr ⟨hg, hp⟩
  have hFree : internalSetSyntacticFree (internalSetAnd g p) =
      internalSetAnd (internalSetSyntacticFree g) (internalSetSyntacticFree p) :=
        internalSetSubstAt_and zero_mem_ω
  have hE : IsInternalSetOpenFormula (internalSetExs (internalSetAnd g p)) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, hgp⟩
  have hEg : IsInternalSetOpenFormula (internalSetExs g) :=
    isInternalSetFormula_exs_iff.mpr ⟨zero_mem_ω, hg⟩
  have perm (x y z Δ : V) : insert x (insert y (insert z Δ)) =
    insert z (insert x (insert y Δ)) := by
    ext w; simp [or_left_comm]
  constructor
  · rw [internalSetNeg_exs]
    apply InternalSetTaitProvable.all_intro_context hgp.neg (hΓ.insert hq)
    rw [internalSetSyntacticFree_neg hgp, hFree, internalSetNeg_and, internalSetShiftSequent_insert]
    apply InternalSetTaitProvable.or_pack_context
    rw [← perm]
    exact ih.forward
  · let Δ := insert (internalSetNeg q) Γ
    have hΔ : IsInternalSetSequent Δ := hΓ.insert hq.neg
    let D := insert (internalSetNeg (internalSetSyntacticFree g)) (internalSetShiftSequent Δ)
    have hD : IsInternalSetSequent D := hΔ.shift.insert hg.syntacticFree.neg
    have gCase : InternalSetTaitProvable T (insert (internalSetSyntacticFree g) D) :=
      internalSetTaitProvable_closed (p := internalSetSyntacticFree g) (hD.insert hg.syntacticFree)
        (by simp) (by simp [D])
    have pCase : InternalSetTaitProvable T (insert (internalSetSyntacticFree p) D) := by
      have he : insert (internalSetSyntacticFree p) D =
          insert (internalSetNeg (internalSetSyntacticShift q))
            (insert (internalSetSyntacticFree p) (insert (internalSetNeg
              (internalSetSyntacticFree g)) (internalSetShiftSequent Γ))) := by
        dsimp only [D, Δ]
        rw [internalSetShiftSequent_insert, internalSetSyntacticShift_neg hq]
        exact perm .. 
      exact he.symm ▸ ih.backward
    have gpCase := gCase.and_intro_context pCase
    have swap (x y Z : V) : insert x (insert y Z) = insert y (insert x Z) :=
      by ext w; simp [or_left_comm]
    have case' : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticFree g))
        (insert (internalSetSyntacticFree (internalSetAnd g p)) (internalSetShiftSequent Δ))) := by
      rw [hFree, swap]
      exact gpCase
    have eCase := case'.exs_congr_context hg hgp hΔ
    have eTotal := total.weaken ((hΔ.insert hE).insert hEg) (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      · simp [Δ, hx])
    rw [swap]
    exact eTotal.cut eCase (hΔ.insert hE) hEg

end InternalSetSignedEquivalenceIn

/-- q,w,v: q is the assignment obtained by prepending w to v.
This graph is total for all w, v, with no carrier or typing premise. -/
def intrinsicPrependWitnessBody : Semisentence ℒₛₑₜ 3 :=
  f“q w v. !internalSetIntrinsicPrepend.dfn q w v”

theorem zf_proves_intrinsicPrepend_total : 𝗭𝗙 ⊢ ∀¹* (∃¹ intrinsicPrependWitnessBody) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  simp [models_iff, intrinsicPrependWitnessBody]

noncomputable def nativeIntrinsicPrependWitnessBody (b : V) : V :=
  internalSetSubstAt (ω : V) 0 b internalSetFreeIdentityMap 1 (quoteSetSemisentence
    intrinsicPrependWitnessBody)

/-- The intrinsic extension of an arbitrary assignment has a positive
existence certificate in the native sequent, before choosing any term for it. -/
theorem nativeIntrinsicPrependWitness_exists {Γ b : V} (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (2 : V)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetExs
      (nativeIntrinsicPrependWitnessBody b)) Γ) := by
  have he := nativeZFRule_replay _ zf_proves_intrinsicPrepend_total hΓ hb
  unfold nativeRuleInstance internalSetSubst at he
  change InternalSetTaitProvable _ (insert (internalSetSubstAt _ _ _ _ (0 : V)
    (internalSetExs (quoteSetSemisentence intrinsicPrependWitnessBody))) _) at he
  rw [internalSetSubstAt_exs zero_mem_ω] at he
  exact he

/-- Native witness elimination for the existential assignment extension
in both tagged quantifier clauses. Unrelated assignments in Γ are retained. -/
theorem InternalSetSignedEquivalenceIn.exs_intrinsicPrepend {Γ b p q : V}
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ (2 : V))
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticFree (nativeIntrinsicPrependWitnessBody b)))
        (internalSetShiftSequent Γ))
      (internalSetSyntacticFree p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (internalSetExs (internalSetAnd (nativeIntrinsicPrependWitnessBody b) p)) q := by
  have he := nativeIntrinsicPrependWitness_exists hΓ hb
  have hg := (isInternalSetFormula_exs_iff.mp (he.sequent.2 (internalSetExs
    (nativeIntrinsicPrependWitnessBody b)) (by simp))).2
  exact exs_total_graph hg hp hq he ih

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSignedParameterElimination -/

namespace FFL.FirstOrder.SetTheory
section

/-- Both derivations in the signed comparison are assertions of set theory;
in particular the comparison can be the invariant of native grammar induction. -/
def InternalSetSignedEquivalenceIn.dfn : Semisentence ℒₛₑₜ 4 :=
  f“T Γ p q.
    !InternalSetTaitProvable.dfn T (!insert.dfn (!internalSetNeg.dfn p) (!insert.dfn q Γ)) ∧
    !InternalSetTaitProvable.dfn T (!insert.dfn (!internalSetNeg.dfn q) (!insert.dfn p Γ))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance InternalSetSignedEquivalenceIn.defined :
    ℒₛₑₜ-relation₄[V] InternalSetSignedEquivalenceIn via InternalSetSignedEquivalenceIn.dfn :=
  ⟨fun e ↦ by
    have hEval : V ⊧/e InternalSetSignedEquivalenceIn.dfn ↔
        InternalSetTaitProvable (e 0) (insert (internalSetNeg (e 2)) (insert (e 3) (e 1))) ∧
        InternalSetTaitProvable (e 0) (insert (internalSetNeg (e 3)) (insert (e 2) (e 1))) := by
      simp [InternalSetSignedEquivalenceIn.dfn]
    rw [hEval]
    exact ⟨fun ⟨h, j⟩ ↦ ⟨h, j⟩, fun h ↦ ⟨h.forward, h.backward⟩⟩⟩

namespace InternalSetSignedEquivalenceIn
variable {T Γ p q a : V}

private theorem remove_named_hypothesis
    (ex : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hp : IsInternalSetOpenFormula p)
    (hq : IsInternalSetOpenFormula q) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetTaitProvable T (insert (internalSetNeg (internalSetSyntacticShift p))
      (insert (internalSetSyntacticShift q) (insert
        (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) a))
          (internalSetShiftSequent Γ))))) :
    InternalSetTaitProvable T (insert (internalSetNeg p) (insert q Γ)) := by
  apply ex.exists_name_elim_context ha ((hΓ.insert hq).insert hp.neg)
  rw [internalSetShiftSequent_insert, internalSetShiftSequent_insert,
    internalSetSyntacticShift_neg hp]
  convert h using 1
  ext x
  simp [or_left_comm]

/-- A fresh name can be opened in both proof directions, and then removed.
All side formulas and both compared formulas shift together. No soundness
of the ambient native theory is used. -/
theorem eliminateName
    (ex : InternalSetTaitProvable T ({internalSetExs a} : V))
    (ha : IsInternalSetFormula (∅ : V) (1 : V) a) (hp : IsInternalSetOpenFormula p)
    (hq : IsInternalSetOpenFormula q) (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) a))
        (internalSetShiftSequent Γ))
      (internalSetSyntacticShift p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn T Γ p q :=
  ⟨remove_named_hypothesis ex ha hp hq hΓ h.forward,
    remove_named_hypothesis ex ha hq hp hΓ h.backward⟩

/-- In particular, an auxiliary parameter naming a child syntax code is
local to its comparison, even if its native HF presentation is nonstandard. -/
theorem eliminateHFName (c : V) (hp : IsInternalSetOpenFormula p) (hq : IsInternalSetOpenFormula q)
    (hΓ : IsInternalSetSequent Γ)
    (h : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)
      (insert (internalSetNeg (internalSetSyntacticSubst (internalSetFvar 0) (internalSetHFName c)))
        (internalSetShiftSequent Γ)) (internalSetSyntacticShift p) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ p q :=
  eliminateName (internalSetZFProvable_hfName_exists c) (internalSetHFName_formula c) hp hq hΓ h

end InternalSetSignedEquivalenceIn
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleNativeRowDisquotation -/

namespace FFL.FirstOrder.SetTheory.SetSatisfactionNode
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- At an actual iteration row, the eight local disquotation steps require
neither a separate coherence proof nor a rank-marker premise. The enclosing
formula and its descendants may share a single bound a. Only the ordinal
and the constructor fields (not the assignments) are named. -/
theorem constructibleTruthRow_signed (node : SetSatisfactionNode) {b Γ a ca : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ ((7 : ℕ) : V))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ (1 : V)) (internalSetHFName ca)) Γ))
    (c : Fin node.constructorArity → V)
    (hrank : rank (internalSetHFDecode (c node.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) node.constructorMatrix)
    (hn : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (b ‘ ((node.rankTaggedCtorSlots i).val : V))
        (internalSetHFName (c i))) Γ)) :
    let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      (I.ruleInstance b rankTaggedSource) (I.ruleInstance b node.rankTaggedReduct) := by
  have hΓ : IsInternalSetSequent Γ := hA.sequent.subset (by intro x hx; simp [hx])
  have ht (i : Fin 7) : IsInternalSetTerm (ω : V) 0 (b ‘ (i.val : V)) :=
    mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb
      ((mem_natCast_iff_exists_fin 7 _).mpr ⟨i, rfl⟩)))
  have hm := (constructibleTruthRow_exact ha).ruleInstance_context_hf
    (constructibleTruthRow_typed ha)
    ha hca (ht 0) (ht 1) hA
  have hg := (nativeZFProvable_constructibleRankIteration_certificates ha).1
  have hc := hg.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp hg.sequent))
    (by intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  exact node.rankTagged_signed_of_constructor_names (constructibleTruthRow_typed ha) hb hc hm ha
    hca hA c hrank he hn

end
end FFL.FirstOrder.SetTheory.SetSatisfactionNode

/-! ### InternalSetRealizedAssignmentPrepend -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace RealizedAssignment

def finiteAssignment : Semisentence ℒₛₑₜ 1 := f“v. ∃ k ∈ !isω, v ∈ !function.dfn (!range.dfn v) k”

/-- The semantic finite domain has a witness, but the caller never needs to name it. -/
theorem finite_graph_rules : 𝗭𝗙 ⊢ ∀¹* (projectRuleFormula (![0] : Fin 1 → Fin 3) finiteAssignment 🡒
    (projectRuleFormula ![2, 1, 0] internalSetIntrinsicPrepend.dfn 🡒
      (projectRuleFormula ![2] finiteAssignment ⋏ (∃¹ nativeBinderAssignmentGuard)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hf (f : Fin 1 → M) : M ⊧/f finiteAssignment ↔ ∃ k ∈ (ω : M), f 0 ∈ range (f 0) ^ k :=
    by simp [finiteAssignment]
  have hg (f : Fin 4 → M) : M ⊧/f nativeBinderAssignmentGuard ↔
      f 0 ∈ (ω : M) ∧ f 1 ∈ range (f 1) ^ (f 0) ∧ f 3 =
        internalSetIntrinsicPrepend (f 2) (f 1) := by
    simp [nativeBinderAssignmentGuard]
  have hpr {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
      M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  suffices ∀ e : Fin 3 → M, (∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k) →
      e 2 = internalSetIntrinsicPrepend (e 1) (e 0) →
      (∃ k ∈ (ω : M), e 2 ∈ range (e 2) ^ k) ∧
        ∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k ∧ e 2 = internalSetIntrinsicPrepend (e 1) (e 0) by
    simpa [models_iff, hpr, hf, hg] using this
  rintro e ⟨k, hk, hv⟩ hq
  refine ⟨?_, ⟨k, hk, hv, hq⟩⟩
  let A := insert (e 1) (range (e 0))
  have ht : IsInternalAssignment A k (e 0) :=
    ⟨hk, mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  have hw : e 1 ∈ A := mem_insert.mpr (.inl rfl)
  rw [hq, internalSetIntrinsicPrepend_eq ht hw]
  exact ⟨succ k, ω_succ_closed hk, mem_function_range_of_mem_function (ht.prepend hw).2⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem native_rule_at_eq {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) :
    nativeRuleInstance (quoteNativeTuple w) φ = nativeRuleAt w φ := by
  rw [quoteNativeTuple_eq_quoteInternalAssignment w (fun i ↦ mem_internalSetTerms.mpr (hw i))]
  rfl

theorem shift_at {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) :
    internalSetSyntacticShift (nativeRuleAt w φ) = nativeRuleAt (fun i ↦
      internalSetTermFreeShift (w i)) φ :=
  internalSetSyntacticShift_subst_quote w (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) hw

private theorem graph_consequences {Γ v w q : V}
    (hv : IsInternalSetTerm (ω : V) 0 v) (hw : IsInternalSetTerm (ω : V) 0 w) (hq :
      IsInternalSetTerm (ω : V) 0 q)
    (hFinite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![q, w, v]) internalSetIntrinsicPrepend.dfn) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple ![q]) finiteAssignment) Γ) ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v, w,
      q] (∃¹ nativeBinderAssignmentGuard)) Γ) := by
  let W : Fin 3 → V := ![v, w, q]
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by
    simpa [W, Fin.forall_fin_succ] using And.intro hv (And.intro hw hq)
  have A := (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hW i))).2
  have hΓ := hFinite.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have h := nativeZFRule_replay _ finite_graph_rules hΓ A
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp, nativeRuleInstance_and] at h
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt W (projectRuleFormula _ _))
    (internalSetImp (nativeRuleAt W (projectRuleFormula _ _)) (internalSetAnd (nativeRuleAt W
      (projectRuleFormula _ _)) _))) Γ) at h
  rw [nativeRuleAt_project W hW, nativeRuleAt_project W hW, nativeRuleAt_project W hW] at h
  have h1 : W ∘ (![0] : Fin 1 → Fin 3) = ![v] := (Matrix.fun_eq_vec_one _)
  have h2 : W ∘ (![2, 1, 0] : Fin 3 → Fin 3) = ![q, w, v] := (Matrix.fun_eq_vec_three _)
  have h3 : W ∘ (![2] : Fin 1 → Fin 3) = ![q] := (Matrix.fun_eq_vec_one _)
  rw [h1, h2, h3] at h
  rw [native_rule_at_eq _ (by simpa)] at hFinite ⊢
  rw [native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro hq (And.intro hw hv))]
    at hGraph
  have h' := (h.modusPonens_context hFinite).modusPonens_context hGraph
  exact ⟨h'.and_elim_left_context, h'.and_elim_right_context⟩

/-- Eliminate the fresh witness of a contextual existential, while conserving
an arbitrary native goal independent of that witness. -/
theorem elim_exists_at {Γ target : V} {m : ℕ} (w : Fin m → V) (hw : ∀ i,
  IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ (m + 1)) (hΓ : IsInternalSetSequent Γ) (ht : IsInternalSetOpenFormula
      target)
    (hEx : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃¹ φ)) Γ))
    (caseProof : let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
      let g := nativeRuleAt y φ
      let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticShift
        target) Δ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert target Γ) := by
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
  let g := nativeRuleAt y φ
  let Δ := insert (internalSetNeg g) (internalSetShiftSequent Γ)
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) :=
    Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩) (fun i ↦
      (hw i).termFreeShift)
  have hop : IsInternalSetOpenFormula g :=
    (isInternalSetFormula_quoteSetSemisentence (ω : V) φ).subst
    zero_mem_ω (quoteInternalAssignment_valid y (fun i ↦
      mem_internalSetTerms.mpr (hy i))).2 internalSetFreeIdentityMap_mem_function
  have hΔ := hΓ.shift.insert hop.neg
  have had : InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ) :=
    internalSetTaitProvable_closed (p := g) (hΔ.insert hop) (by exact mem_insert.mpr (.inl rfl))
      (mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))))
  have hcase := caseProof had
  have H : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃¹ φ))
    (insert target Γ)) :=
    hEx.weaken ((hΓ.insert ht).insert (hEx.sequent.2 _ (by simp))) (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert.mpr (.inl rfl)
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  apply H.exs_elim_subst_quote (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ) hw
    (hΓ.insert ht)
  rw [internalSetShiftSequent_insert]
  convert hcase using 1
  ext x
  simp [nativeRuleAt, nativeRuleInstance, quoteSetSemisentence, or_left_comm]

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem internalSetFreeShiftTuple_boundCons {n b w : V} (hn : n ∈ (ω : V))
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hw : IsInternalSetTerm (ω : V) 0 w) :
    internalSetFreeShiftTuple (internalSetBoundCons n w b) =
      internalSetBoundCons n (internalSetTermFreeShift w) (internalSetFreeShiftTuple b) := by
  have hB := internalSetBoundCons_mem_function hn hb hw
  have hS := internalSetFreeShiftTuple_mem_function hb
  apply nativeFunction_eq_of_values (internalSetFreeShiftTuple_mem_function hB)
    (internalSetBoundCons_mem_function hn hS hw.termFreeShift)
  intro j hj
  rw [internalSetFreeShiftTuple_value hB hj]
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hj) with rfl |
    ⟨i, _, rfl⟩
  · rw [internalSetBoundCons_zero hn hS hw.termFreeShift, internalSetBoundCons_zero hn hb hw]
  · have hi : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat hn).transitive _ lt _ (mem_succ_self i)
    rw [internalSetBoundCons_succ hn hS hw.termFreeShift hi,
      internalSetBoundCons_succ hn hb hw hi, internalSetFreeShiftTuple_value hb hi]

namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- Push a graph witness without requiring an open term that names the
previous length. The length witness exists only inside the native proof. -/
theorem prepend_graph {Γ n b v w q : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hw : IsInternalSetTerm (ω : V) 0 w) (hq : IsInternalSetTerm (ω : V) 0 q)
    (hFinite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (hGraph : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![q, w, v]) internalSetIntrinsicPrepend.dfn) Γ)) :
    InternalSetRealizedAssignment Γ (succ n) (internalSetBoundCons n w b) q ∧
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple ![q]) finiteAssignment) Γ) := by
  have hv := h.2.2.2.1
  obtain ⟨hF, hG⟩ := graph_consequences hv hw hq hFinite hGraph
  have hB := internalSetBoundCons_mem_function h.2.1 h.2.2.1 hw
  refine ⟨⟨h.1, ω_succ_closed h.2.1, hB, hq, ?_⟩, hF⟩
  intro j hj
  let out := (internalSetBoundCons n w b) ‘ j
  have ht := mem_internalSetTerms.mp (range_subset_of_mem_function hB _ (value_mem_range hB hj))
  have hopen : IsInternalSetOpenFormula (entry j out q) :=
    ((matrix_typed j).mono_free (empty_subset (ω : V))).subst zero_mem_ω
      (quoteNativeTuple_mem_function ![out, q] (by
        simpa [Fin.forall_fin_succ] using
          And.intro (mem_internalSetTerms.mpr ht) (mem_internalSetTerms.mpr hq)))
      internalSetFreeIdentityMap_mem_function
  let W : Fin 3 → V := ![v, w, q]
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by
    simpa [W, Fin.forall_fin_succ] using And.intro hv (And.intro hw hq)
  apply elim_exists_at W hW nativeBinderAssignmentGuard h.1 hopen hG
  dsimp only []
  intro g
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (W i)
  let Δ := insert (internalSetNeg (nativeRuleAt y nativeBinderAssignmentGuard))
    (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := g.sequent.subset (show Δ ⊆
    insert _ Δ by intro t ht'; simp [ht'])
  have h' := h.shift.weaken hΔ (show internalSetShiftSequent Γ ⊆
    Δ by intro t ht'; exact mem_insert.mpr (.inr ht'))
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) :=
    Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩) (fun i ↦
      (hW i).termFreeShift)
  have hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
    (quoteNativeTuple y) nativeBinderAssignmentGuard) Δ) := by
    rw [native_rule_at_eq y hy]; exact g
  have eqy : y = ![internalSetFvar (0 : V), internalSetTermFreeShift v,
    internalSetTermFreeShift w, internalSetTermFreeShift q] := (Matrix.fun_eq_vec_four _)
  rw [eqy] at hg
  have hh := h'.prepend (hy 0) hw.termFreeShift hq.termFreeShift hg
  have HR := hh.2.2.2.2 j hj
  rw [← internalSetFreeShiftTuple_boundCons h.2.1 h.2.2.1 hw,
    internalSetFreeShiftTuple_value hB hj] at HR
  rw [shift_entry j ht hq]
  exact HR

end InternalSetRealizedAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedTemplateBinder -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The sole bound variable of a fixed closed-free guard is untouched upon
passing an ambient term substitution under a fresh binder. The earlier
relativization/substitution theorem supplies this identity for arbitrary
native depths; cancellation extracts it without re-running induction. -/
theorem internalSetSubstAt_one_closedGuard {n b f G : V} (hn : n ∈ (ω : V))
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (hb : b ∈ internalSetTerms (ω : V) 0 ^ n) :
    internalSetSubstAt (ω : V) 0 b f (1 : V) G = G := by
  have h := internalSetRelativized_exs_subst (f := f) hG
    ((isInternalSetFormula_verum_iff (X := (ω : V))).mpr (ω_succ_closed hn)) hb
  simp only [internalSetRelativize_exs, internalSetRelativize_verum, internalSetSubst,
    internalSetSubstAt_exs zero_mem_ω] at h
  change internalSetExs (internalSetSubstAt (ω : V) 0 b f (1 : V) (internalSetAnd G
    internalSetVerum)) = _ at h
  rw [internalSetSubstAt_and one_mem_ω] at h
  exact (kpair_iff.mp (kpair_iff.mp (kpair_iff.mp h).2).2).1

private theorem substAtOne_typed {D n b f q : V} (hn : n ∈ (ω : V))
    (hq : IsInternalSetFormula D (succ n) q) (hb : b ∈ internalSetTerms (ω : V) 0 ^ n)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ D) :
    IsInternalSetFormula (ω : V) (1 : V) (internalSetSubstAt (ω : V) 0 b f (1 : V) q) := by
  have H := (isInternalSetFormula_all_iff.mpr ⟨hn, hq⟩).subst zero_mem_ω hb hf
  rw [internalSetSubst, internalSetSubstAt_all zero_mem_ω] at H
  exact (isInternalSetFormula_all_iff.mp H).2

namespace InternalSetSignedEquivalenceIn

/-- Binding is compatible with contextual equivalence after arbitrary
independent ambient substitutions on the two sides. The guards need
only be fixed closed-free unary formulas, not domains of a truth theory. -/
theorem guarded_binder_subst {T Γ G X Y m n b c f g p q : V} (existential : Bool)
    (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hp : IsInternalSetFormula X (succ m) p) (hq : IsInternalSetFormula Y (succ n) q)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ m) (hc : c ∈ internalSetTerms (ω : V) 0 ^ n)
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ X) (hg : g ∈ internalSetTerms (ω : V) 0 ^ Y)
    (hΓ : IsInternalSetSequent Γ)
    (ih : InternalSetSignedEquivalenceIn T
      (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p)
      (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap c) (internalSetOpenedFreeMap g) q)) :
    let wrap := if existential then (fun r ↦ internalSetExs (internalSetAnd G r))
      else (fun r ↦ internalSetAll (internalSetOr (internalSetNeg G) r))
    InternalSetSignedEquivalenceIn T Γ (internalSetSubst (ω : V) 0 b f (wrap p))
      (internalSetSubst (ω : V) 0 c g (wrap q)) := by
  have h' := ih
  rw [← internalSetSyntacticFree_substBody_on hp hb hf,
    ← internalSetSyntacticFree_substBody_on hq hc hg] at h'
  cases existential
  · change InternalSetSignedEquivalenceIn T Γ (internalSetSubst _ _ _ _ (internalSetAll
    (internalSetOr (internalSetNeg G) p)))
      (internalSetSubst _ _ _ _ (internalSetAll (internalSetOr (internalSetNeg G) q)))
    simp only [internalSetSubst, internalSetSubstAt_all zero_mem_ω] at ⊢
    change InternalSetSignedEquivalenceIn T Γ (internalSetAll (internalSetSubstAt _ _ b f (1 : V)
      (internalSetOr (internalSetNeg G) p)))
      (internalSetAll (internalSetSubstAt _ _ c g (1 : V) (internalSetOr (internalSetNeg G) q)))
    rw [internalSetSubstAt_or one_mem_ω, internalSetSubstAt_or one_mem_ω,
      internalSetSubstAt_one_closedGuard hm hG.neg hb,
        internalSetSubstAt_one_closedGuard hn hG.neg hc]
    exact guarded_all (hG.mono_free (empty_subset _)) (substAtOne_typed hm hp hb hf)
      (substAtOne_typed hn hq hc hg) hΓ h'
  · change InternalSetSignedEquivalenceIn T Γ (internalSetSubst _ _ _ _ (internalSetExs
    (internalSetAnd G p)))
      (internalSetSubst _ _ _ _ (internalSetExs (internalSetAnd G q)))
    simp only [internalSetSubst, internalSetSubstAt_exs zero_mem_ω] at ⊢
    change InternalSetSignedEquivalenceIn T Γ (internalSetExs (internalSetSubstAt _ _ b f (1 : V)
      (internalSetAnd G p)))
      (internalSetExs (internalSetSubstAt _ _ c g (1 : V) (internalSetAnd G q)))
    rw [internalSetSubstAt_and one_mem_ω, internalSetSubstAt_and one_mem_ω,
      internalSetSubstAt_one_closedGuard hm hG hb, internalSetSubstAt_one_closedGuard hn hG hc]
    exact guarded_exs (hG.mono_free (empty_subset _)) (substAtOne_typed hm hp hb hf)
      (substAtOne_typed hn hq hc hg) hΓ h'

end InternalSetSignedEquivalenceIn
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowTruth -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A row's truth predicate applied to three native *terms*, not three values. -/
noncomputable def constructibleRowTruth (a ε v t : V) : V :=
  internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth (constructibleTruthRow a))
    ![ε, v, t]

theorem constructibleRowTruth_open {a ε v t : V} (ha : a ∈ (ω : V))
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (ht : IsInternalSetTerm (ω : V) 0 t) : IsInternalSetOpenFormula (constructibleRowTruth a ε v
      t) :=
  (schematicPredicateStep_typed rankTaggedTruth (constructibleTruthRow_typed ha)).predicateCall
    zero_mem_ω
    (by simpa [Fin.forall_fin_succ] using And.intro hε (And.intro hv ht))

theorem internalSetSyntacticShift_predicateCall {r : ℕ} {M : V} (p : Fin r → V)
    (hM : IsInternalSetFormula (∅ : V) (r : V) M) (hp : ∀ i, IsInternalSetTerm (ω : V) 0 (p i)) :
    internalSetSyntacticShift (internalSetPredicateCall ω 0 M p) =
      internalSetPredicateCall ω 0 M (fun i ↦ internalSetTermFreeShift (p i)) := by
  apply internalSetSubstAt_predicateCall hM zero_mem_ω zero_mem_ω (by simp) zero_mem_ω hp (fun i
    ↦ (hp i).termFreeShift)
  · simpa using (IsInternalAssignment.empty (internalSetTerms (ω : V) 0)).2
  · simpa using internalSetFreeShiftMap_mem_function (V := V)
  · intro i; simp [internalSetTermFreeShift]

theorem constructibleRowTruth_shift {a ε v t : V} (ha : a ∈ (ω : V))
    (hε : IsInternalSetTerm (ω : V) 0 ε) (hv : IsInternalSetTerm (ω : V) 0 v)
    (ht : IsInternalSetTerm (ω : V) 0 t) :
    internalSetSyntacticShift (constructibleRowTruth a ε v t) =
      constructibleRowTruth a (internalSetTermFreeShift ε) (internalSetTermFreeShift v)
        (internalSetTermFreeShift t) := by
  unfold constructibleRowTruth
  rw [internalSetSyntacticShift_predicateCall _ (schematicPredicateStep_typed rankTaggedTruth
    (constructibleTruthRow_typed ha))
    (by simpa [Fin.forall_fin_succ] using And.intro hε (And.intro hv ht))]
  apply congrArg (internalSetPredicateCall _ _ _)
  exact (Matrix.fun_eq_vec_three _)

namespace SetSatisfactionNode
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

/-- Read the three indicated argument slots. This also works underneath
the fixed (existential, tag-zero) truth projection. -/
theorem ruleInstance_rowTruth {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (t : Fin n → V)
    (ht : ∀ i, IsInternalSetTerm (ω : V) 0 (t i)) (i j k : Fin n) :
    let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
    I.ruleInstance (quoteNativeTuple t) (Rew.subst (fun m ↦ (.bvar ((![i, j, k] : Fin 3 →
      Fin n) m) : ClosedSemiterm S₄ n)) ▹ rankTaggedTruth) =
      constructibleRowTruth a (t i) (t j) (t k) := by
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  let σ : Fin 3 → Fin n := ![i, j, k]
  let b : Fin 3 → V := ![t i, t j, t k]
  have hb : ∀ m, IsInternalSetTerm (ω : V) 0 (b m) := by
    simpa [b, Fin.forall_fin_succ] using And.intro (ht i) (And.intro (ht j) (ht k))
  have h := I.ruleInstance_project σ rankTaggedTruth (quoteNativeTuple_mem_function t (fun i ↦
    mem_internalSetTerms.mpr (ht i)))
    (quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i))) (by
      intro m
      rw [quoteNativeTuple_value, quoteNativeTuple_value]
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.cases rfl (fun u ↦
        Fin.elim0 u) k) j) m)
  rw [I.ruleInstance_quoteNativeTuple _ _ hb] at h
  simpa only [constructibleRowTruth,
    schematicPredicateStep_eq _ (constructibleTruthRow_typed ha)] using h

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportReadback -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Extend an external list of arbitrary native terms by a fresh variable.
The free indices of the old terms are shifted, not their bound indices. -/
noncomputable def openedRuleTuple {m : ℕ} (b : Fin m → V) : Fin (m+1) → V :=
  internalSetFvar (0 : V) :> fun j ↦ internalSetTermFreeShift (b j)

theorem openedRuleTuple_typed {m : ℕ} {b : Fin m → V} (hb : ∀ i,
  IsInternalSetTerm (ω : V) 0 (b i)) :
    ∀ i, IsInternalSetTerm (ω : V) 0 (openedRuleTuple b i) :=
  Fin.cases (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩) fun j ↦ (hb j).termFreeShift

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

noncomputable def ruleBinder {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m + 1)) : V :=
  internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 1 (I.value (φ :
    Semiproposition L (m + 1)))

theorem ruleInstance_all {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m + 1)) :
    I.ruleInstance (quoteNativeTuple b) (∀¹ φ) = internalSetAll (I.ruleBinder b φ) := by
  unfold ruleInstance internalSetSubst
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 0 (I.value
    (Rew.emb ▹ (∀¹ φ))) = _
  rw [Rewriting.app_all, Rew.q_emb]
  exact internalSetSubstAt_all zero_mem_ω

theorem ruleInstance_exs {m : ℕ} (b : Fin m → V) (φ : Semisentence L (m + 1)) :
    I.ruleInstance (quoteNativeTuple b) (∃¹ φ) = internalSetExs (I.ruleBinder b φ) := by
  unfold ruleInstance internalSetSubst
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 0 (I.value
    (Rew.emb ▹ (∃¹ φ))) = _
  rw [Rewriting.app_exs, Rew.q_emb]
  exact internalSetSubstAt_exs zero_mem_ω

theorem ruleBinder_open {m : ℕ} (b : Fin m → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (φ : Semisentence L (m + 1)) :
    internalSetSyntacticFree (I.ruleBinder b φ) =
      I.ruleInstance (quoteNativeTuple (openedRuleTuple b)) φ := by
  have hb' := quoteNativeTuple_mem_function b (fun i ↦ mem_internalSetTerms.mpr (hb i))
  have hp := I.value_formula (φ : Semiproposition L (m+1))
  rw [num_succ_def] at hp
  rw [ruleBinder,
    internalSetSyntacticFree_substBody_on hp hb' internalSetFreeIdentityMap_mem_function]
  have hB := internalSetOpenedBoundMap_mem_function (ofNat_mem_ω m) hb'
  rw [← num_succ_def] at hB
  have hE := quoteNativeTuple_mem_function _ (fun i ↦
    mem_internalSetTerms.mpr (openedRuleTuple_typed hb i))
  apply internalSetSubst_eq_of_agree (I.value_semisentence_formula φ) zero_mem_ω zero_mem_ω
    hB hE (internalSetOpenedFreeMap_mem_function internalSetFreeIdentityMap_mem_function)
    internalSetFreeIdentityMap_mem_function (empty_subset _) (empty_subset _) _ (fun _ h ↦
      (not_mem_empty h).elim)
  intro i hi
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin (m+1) i).mp hi
  rw [quoteNativeTuple_value]
  induction j using Fin.cases with
  | zero => exact internalSetOpenedBoundMap_zero (ofNat_mem_ω m) hb'
  | succ j =>
    change (internalSetOpenedBoundMap (quoteNativeTuple b)) ‘ (((j.val+1 : ℕ)) : V) = _
    rw [num_succ_def, internalSetOpenedBoundMap_succ (ofNat_mem_ω m) hb'
      ((mem_natCast_iff_exists_fin m _).mpr ⟨j, rfl⟩), quoteNativeTuple_value]
    rfl

/-- Refer to any selected tuple of slots in a (possibly nonstandard)
schematic predicate at once. -/
theorem ruleInstance_select {m n : ℕ} (b : Fin m → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (σ : Fin n → Fin m) (φ : Semisentence L n) :
    I.ruleInstance (quoteNativeTuple b) (Rew.subst (fun i ↦
      (.bvar (σ i) : ClosedSemiterm L m)) ▹ φ) =
      I.ruleInstance (quoteNativeTuple (fun i ↦ b (σ i))) φ := by
  apply I.ruleInstance_project σ φ (quoteNativeTuple_mem_function _ (fun i ↦
    mem_internalSetTerms.mpr (hb i)))
    (quoteNativeTuple_mem_function _ (fun i ↦ mem_internalSetTerms.mpr (hb (σ i))))
  intro i; rw [quoteNativeTuple_value, quoteNativeTuple_value]

end NativeSetRelationAssignment

namespace RankTaggedBinder
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

/-- Slot order q,w,ε,a,v,p,r,t,u after the two native openings. -/
def graph : Semisentence S₄ 9 :=
  let P := internalSetIntrinsicPrepend.dfn.lMap ι
  “q w ε a v p r t u. !P q w v”

def child : Semisentence S₄ 9 := “q w ε a v p r t u. !rankTaggedTruth ε q u”

def test : Semisentence S₄ 8 :=
  let C := isConstructibleFormula.lMap ι
  “w ε a v p r t u. !C w”

def witnesses : Semisentence S₄ 8 := ∃¹ (graph ⋏ child)

theorem all_shape : SetSatisfactionNode.all.rankTaggedReduct = ∀¹ (test 🡒 witnesses) := rfl
theorem exs_shape : SetSatisfactionNode.exs.rankTaggedReduct = ∃¹ (test ⋏ witnesses) := rfl

/-- After opening w, both clauses see the same witness body; only the
connective with the constructibility test differs. -/
theorem open_all {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let W := openedRuleTuple b
    internalSetSyntacticFree (I.ruleBinder b (test 🡒 witnesses)) =
      internalSetImp (I.ruleInstance (quoteNativeTuple W) test) (internalSetExs (I.ruleBinder W
        (graph ⋏ child))) := by
  dsimp only
  rw [NativeSetRelationAssignment.ruleBinder_open _ b hb,
    NativeSetRelationAssignment.ruleInstance_imp,
    witnesses, NativeSetRelationAssignment.ruleInstance_exs]

theorem open_exs {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let W := openedRuleTuple b
    internalSetSyntacticFree (I.ruleBinder b (test ⋏ witnesses)) =
      internalSetAnd (I.ruleInstance (quoteNativeTuple W) test) (internalSetExs (I.ruleBinder W
        (graph ⋏ child))) := by
  dsimp only
  rw [NativeSetRelationAssignment.ruleBinder_open _ b hb,
    NativeSetRelationAssignment.ruleInstance_and,
    witnesses, NativeSetRelationAssignment.ruleInstance_exs]

/-- Read the actual twice-opened body, not just its interpretation:
the old ε and child code are shifted twice, fresh zero is the extended
assignment, and the outer witness is now free variable one. -/
theorem open_witness {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    let I := nativeSetPredicateExpansion hR
    let S := fun x : V ↦ internalSetTermFreeShift (internalSetTermFreeShift x)
    internalSetSyntacticFree (I.ruleBinder (openedRuleTuple b) (graph ⋏ child)) =
      internalSetAnd
        (nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V),
          internalSetTermFreeShift (internalSetFvar (0 : V)), S (b 2)])
          internalSetIntrinsicPrepend.dfn)
        (internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth R)
          ![S (b 0), internalSetFvar (0 : V), S (b 6)]) := by
  let I := nativeSetPredicateExpansion hR
  let D := openedRuleTuple (openedRuleTuple b)
  have hD := openedRuleTuple_typed (openedRuleTuple_typed hb)
  have g := I.ruleInstance_select D hD (![0, 1, 4] : Fin 3 →
    Fin 9) (internalSetIntrinsicPrepend.dfn.lMap ι)
  have ch := I.ruleInstance_select D hD (![2, 0, 8] : Fin 3 → Fin 9) rankTaggedTruth
  have A (j : Fin 3 → Fin 9) : (fun i ↦ (.bvar (j i) : ClosedSemiterm S₄ 9)) =
      ![#(j 0), #(j 1), #(j 2)] := (Matrix.fun_eq_vec_three _)
  have B (j : Fin 3 → Fin 9) : (fun i ↦ D (j i)) = ![D (j 0), D (j 1), D (j 2)] :=
    (Matrix.fun_eq_vec_three _)
  rw [A, B] at g ch
  have g' : I.ruleInstance (quoteNativeTuple D) graph =
      I.ruleInstance (quoteNativeTuple ![D 0, D 1,
        D 4]) (internalSetIntrinsicPrepend.dfn.lMap ι) := by
    exact g
  have ch' : I.ruleInstance (quoteNativeTuple D) child = I.ruleInstance (quoteNativeTuple ![D 2,
    D 0, D 8]) rankTaggedTruth := by
    exact ch
  have h3 : ∀ i : Fin 3, IsInternalSetTerm (ω : V) 0 ((![D 2, D 0, D 8] : Fin 3 → V) i) := by
    simpa [Fin.forall_fin_succ] using And.intro (hD 2) (And.intro (hD 0) (hD 8))
  dsimp only
  rw [I.ruleBinder_open _ (openedRuleTuple_typed hb), I.ruleInstance_and, g', ch',
    I.ruleInstance_quoteNativeTuple _ _ h3,
    schematicPredicateStep_eq _ hR]
  exact congrArg₂ internalSetAnd (nativeSetExpansion_ruleInstance_pure _ (fun i ↦
    i.down ▸ hR) _ _) rfl

end RankTaggedBinder
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetConservativeEigenContext -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable abbrev nativeOpenAction (σ p : V) : V := internalSetSubst (ω : V) 0 ∅ σ p
noncomputable abbrev nativeOpenTermAction (σ t : V) : V := internalSetTermSubst ∅ σ t
noncomputable abbrev nativeOpenTupleAction (σ b : V) : V := internalSetTermSubstMap ∅ σ b

/-- Γ and Δ prove exactly the same open formulas after transporting free
variables along σ. The assertion quantifies over native formula codes. -/
def IsConservativeEigenContext (Γ Δ σ : V) : Prop :=
  IsInternalSetSequent Γ ∧ IsInternalSetSequent Δ ∧ σ ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) ∧
    ∀ p : V, IsInternalSetOpenFormula p →
      (InternalSetTaitProvable (internalSetZFAxioms : V) (insert p Γ) ↔
       InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeOpenAction σ p) Δ))

instance IsConservativeEigenContext.definable : ℒₛₑₜ-relation₃[V] IsConservativeEigenContext := by
  unfold IsConservativeEigenContext
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 0)
  apply Language.Definable.and
  · exact Language.DefinablePred.comp (P := IsInternalSetSequent) (.projection 1)
  apply Language.Definable.and
  · zdef
  apply Language.Definable.all
  apply Language.Definable.imp
  · exact Language.DefinableRel₃.comp (P :=
    IsInternalSetFormula) (.const (ω : V)) (.const 0) (.projection 0)
  apply Language.Definable.biconditional
  · exact Language.DefinableRel.comp (P :=
    InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
      (Language.DefinableFunction₂.comp (F := insert) (.projection 0) (.projection 1))
  · exact Language.DefinableRel.comp (P :=
    InternalSetTaitProvable) (.const (internalSetZFAxioms : V))
      (Language.DefinableFunction₂.comp (F := insert) (Language.DefinableFunction₅.comp (F :=
        internalSetSubst)
        (.const (ω : V)) (.const 0) (.const ∅) (.projection 3) (.projection 0)) (.projection 2))

namespace IsConservativeEigenContext
variable {Γ Δ σ p : V}

theorem refl (hΓ : IsInternalSetSequent Γ) : IsConservativeEigenContext Γ Γ
  internalSetFreeIdentityMap := by
  refine ⟨hΓ, hΓ, internalSetFreeIdentityMap_mem_function, ?_⟩
  intro p hp
  change _ ↔ InternalSetTaitProvable _ (insert (internalSetSubst _ _ _ _ p) Γ)
  rw [internalSetSubst_eq_self hp (D := (ω : V)) ⟨zero_mem_ω, (IsInternalAssignment.empty _).2,
    internalSetFreeIdentityMap_mem_function, subset_refl _, fun _ h ↦ (not_mem_empty h).elim,
    fun _ h ↦ internalSetFreeIdentityMap_value h⟩]

theorem open_typed (h : IsConservativeEigenContext Γ Δ σ) (hp : IsInternalSetOpenFormula p) :
  IsInternalSetOpenFormula (nativeOpenAction σ p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty _).2 h.2.2.1

theorem term_typed (h : IsConservativeEigenContext Γ Δ σ) {t : V} (ht : IsInternalSetTerm (ω : V)
  0 t) :
    IsInternalSetTerm (ω : V) 0 (nativeOpenTermAction σ t) :=
  ht.subst (IsInternalAssignment.empty _).2 h.2.2.1

theorem tuple_typed (h : IsConservativeEigenContext Γ Δ σ) {n b : V} (hb : b ∈
  internalSetTerms (ω : V) (0 : V) ^ n) :
    nativeOpenTupleAction σ b ∈ internalSetTerms (ω : V) (0 : V) ^ n :=
  internalSetTermSubstMap_mem_function hb (IsInternalAssignment.empty _).2 h.2.2.1

theorem tuple_value {n b i : V} (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (nativeOpenTupleAction σ b) ‘ i = nativeOpenTermAction σ (b ‘ i) :=
  internalSetTermSubstMap_value ((domain_eq_of_mem_function hb).symm ▸ hi)

theorem shift_action (h : IsConservativeEigenContext Γ Δ σ) (hp : IsInternalSetOpenFormula p) :
    internalSetSyntacticShift (nativeOpenAction σ p) =
      nativeOpenAction (internalSetFreeShiftTuple σ) p := by
  apply internalSetSubst_comp hp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  exact ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω, (IsInternalAssignment.empty _).2, h.2.2.1,
    (IsInternalAssignment.empty _).2,
    internalSetFreeShiftMap_mem_function, (IsInternalAssignment.empty _).2,
      internalSetFreeShiftTuple_mem_function h.2.2.1,
    subset_refl _, subset_refl _, subset_refl _, fun _ hx ↦ (not_mem_empty hx).elim, fun i hi ↦
      (internalSetFreeShiftTuple_value h.2.2.1 hi).symm⟩

theorem shift_term (h : IsConservativeEigenContext Γ Δ σ) {t : V} (ht : IsInternalSetTerm (ω : V)
  0 t) :
    internalSetTermFreeShift (nativeOpenTermAction σ t) =
      nativeOpenTermAction (internalSetFreeShiftTuple σ) t :=
  internalSetTermSubst_comp ht (fun _ hx ↦ (not_mem_empty hx).elim) (fun _ hi ↦
    (internalSetFreeShiftTuple_value h.2.2.1 hi).symm)

theorem action_closed_instance (h : IsConservativeEigenContext Γ Δ σ) {m b p : V}
    (hp : IsInternalSetFormula (∅ : V) m p) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ m) :
    nativeOpenAction σ (internalSetSubst (ω : V) 0 b internalSetFreeIdentityMap p) =
      internalSetSubst (ω : V) 0 (nativeOpenTupleAction σ b) internalSetFreeIdentityMap p := by
  apply internalSetSubst_comp hp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  exact ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω, hb, internalSetFreeIdentityMap_mem_function,
    (IsInternalAssignment.empty _).2, h.2.2.1,
    h.tuple_typed hb, internalSetFreeIdentityMap_mem_function, empty_subset _, subset_refl _,
      empty_subset _,
    fun i hi ↦ (tuple_value hb hi).symm, fun _ hx ↦ (not_mem_empty hx).elim⟩

theorem action_unary (h : IsConservativeEigenContext Γ Δ σ) {t G : V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G) (ht : IsInternalSetTerm (ω : V) 0 t) :
    nativeOpenAction σ (internalSetSyntacticSubst t G) =
      internalSetSyntacticSubst (nativeOpenTermAction σ t) G := by
  apply internalSetSubst_comp hG (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V)) (Y := (ω : V))
  refine ⟨zero_mem_ω, zero_mem_ω, zero_mem_ω, internalSetBoundSingletonMap_mem_function ht,
    internalSetFreeIdentityMap_mem_function,
    (IsInternalAssignment.empty _).2, h.2.2.1,
      internalSetBoundSingletonMap_mem_function (h.term_typed ht),
        internalSetFreeIdentityMap_mem_function,
    empty_subset _, subset_refl _, empty_subset _, ?_, fun _ hx ↦ (not_mem_empty hx).elim⟩
  intro i hi
  obtain rfl : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  rw [internalSetBoundSingletonMap_value, internalSetBoundSingletonMap_value]

/-- Introducing a witness for a proved existential is conservative on *all*
old formulas after free-name transport. This property can itself be iterated
by induction over a nonstandard finite tuple. -/
theorem open_exists (h : IsConservativeEigenContext Γ Δ σ) {m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i)) (φ : Semisentence ℒₛₑₜ (m + 1))
    (hEx : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w (∃¹ φ)) Δ)) :
    let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
    let g := nativeRuleAt y φ
    let Δ' := insert (internalSetNeg g) (internalSetShiftSequent Δ)
    IsConservativeEigenContext Γ Δ' (internalSetFreeShiftTuple σ) ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert g Δ') := by
  let y := internalSetFvar (0 : V) :> fun i ↦ internalSetTermFreeShift (w i)
  let g := nativeRuleAt y φ
  let Δ' := insert (internalSetNeg g) (internalSetShiftSequent Δ)
  have hy : ∀ i, IsInternalSetTerm (ω : V) 0 (y i) := Fin.cases
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩) (fun i ↦ (hw i).termFreeShift)
  have hg : IsInternalSetOpenFormula g :=
    (isInternalSetFormula_quoteSetSemisentence (ω : V) φ).subst zero_mem_ω
    (quoteInternalAssignment_valid y (fun i ↦
      mem_internalSetTerms.mpr (hy i))).2 internalSetFreeIdentityMap_mem_function
  have hΔ : IsInternalSetSequent Δ' := h.2.1.shift.insert hg.neg
  refine ⟨⟨h.1, hΔ, internalSetFreeShiftTuple_mem_function h.2.2.1, ?_⟩,
    internalSetTaitProvable_closed
    (p := g) (hΔ.insert hg) (mem_insert.mpr (.inl rfl)) (mem_insert.mpr (.inr (mem_insert.mpr
      (.inl rfl))))⟩
  intro p hp
  rw [← h.shift_action hp, h.2.2.2 p hp]
  constructor
  · intro H
    have Hs := H.shift
    rw [internalSetShiftSequent_insert] at Hs
    exact Hs.weaken (hΔ.insert (Hs.sequent.2 _ (by simp))) (by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert.mpr (.inl rfl)
      · exact mem_insert.mpr (.inr (mem_insert.mpr (.inr hx))))
  · intro H
    exact RealizedAssignment.elim_exists_at w hw φ h.2.1 (h.open_typed hp) hEx
      (by dsimp only []; intro _; exact H)

end IsConservativeEigenContext
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRealizedFreeEnvironment -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace RealizedAssignment

/-- Every named entry (including its domain check) remains valid. -/
def extendsEnvironment : Semisentence ℒₛₑₜ 2 :=
  f“v ε. ∀ i ∈ !domain.dfn v, i ∈ !domain.dfn ε ∧ !value.dfn ε i = !value.dfn v i”

def constructibleRange : Semisentence ℒₛₑₜ 1 :=
  f“v. ∀ z ∈ !range.dfn v, !isConstructibleFormula z”

/-- Fill the rest of ω with the empty set. This is a genuine, provable
existence of the environment required by the rank-tagged schemas. -/
theorem zf_totalEnvironment :
    𝗭𝗙 ⊢ ∀¹* (finiteAssignment 🡒 (constructibleRange 🡒
      (∃¹ (projectRuleFormula ![0] nativeSchemaEnvironmentFormula ⋏ projectRuleFormula ![1,
        0] extendsEnvironment)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  let : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula := ⟨fun e ↦
    eval_isConstructibleFormula e Empty.elim⟩
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
    M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  have he (e : Fin 2 → M) : M ⊧/e extendsEnvironment ↔
      ∀ i ∈ domain (e 0), i ∈ domain (e 1) ∧ (e 1) ‘ i = (e 0) ‘ i := by simp [extendsEnvironment]
  suffices H : ∀ e : Fin 1 → M, (∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k) →
      (∀ z ∈ range (e 0), IsConstructible z) →
      ∃ ε : M, (ε ∈ range ε ^ (ω : M) ∧ ∀ z ∈ range ε, IsConstructible z) ∧
        ∀ i ∈ domain (e 0), i ∈ domain ε ∧ ε ‘ i = (e 0) ‘ i by
    simpa [models_iff, hp, finiteAssignment, constructibleRange, he] using H
  intro e ⟨k, hk, hv⟩ hL
  let v := e 0
  have hDef : ℒₛₑₜ-function₁[M] (fun i : M ↦ v ‘ i) := by zdef
  let ε := classFunctionRestriction (fun i : M ↦ v ‘ i) hDef (ω : M)
  have hε : IsFunction ε := classFunctionRestriction.isFunction _ _ _
  have hd : domain ε = (ω : M) := domain_classFunctionRestriction _ _ _
  have hg (i : M) (hi : i ∈ (ω : M)) (y : M) : ⟨i, y⟩ₖ ∈ ε ↔ y = v ‘ i := by
    rw [kpair_mem_classFunctionRestriction]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hi, h⟩⟩
  let := hε
  have hTotal := isFunction_iff.mp hε
  rw [hd] at hTotal
  have hDom : domain v = k := domain_eq_of_mem_function hv
  have read (i : M) (hi : i ∈ (ω : M)) : ε ‘ i = v ‘ i :=
    value_eq_of_kpair_mem hTotal ((hg i hi _).mpr rfl)
  refine ⟨ε, ⟨hTotal, ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, hiz⟩ := mem_range_iff.mp hz
    have hi := (mem_of_mem_functions hTotal hiz).1
    rw [(hg i hi z).mp hiz]
    by_cases hi' : i ∈ k
    · exact hL _ (value_mem_range hv hi')
    · have hEmpty : v ‘ i = ∅ := by
        apply isEmpty_iff_eq_empty.mp
        intro t ht
        obtain ⟨_, y, _, hiy⟩ := mem_sep_iff.mp ht
        exact hi' (hDom ▸ mem_domain_iff.mpr ⟨y, hiy⟩)
      rw [hEmpty]; exact isConstructible_empty
  · intro i hi
    have hiω := IsOrdinal.ω.transitive _ hk _ (hDom ▸ hi)
    exact ⟨hd.symm ▸ hiω, read i hiω⟩

local notation "L" => Language.setWithRelations RankMarkerSlots
local notation "ι" => Language.toSetWithRelations RankMarkerSlots

private theorem expanded_extend :
    (expandedSetZFAxioms RankMarkerSlots).toTheory ⊢ ∀¹*
      (proj (![1, 2] : Fin 2 → Fin 3) (extendsEnvironment.lMap ι) 🡒
        (proj ![0, 1] (test rankMarkerNumeral) 🡒 proj ![0, 2] (test rankMarkerNumeral))) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence L n) (e : Fin m → M) :
      Semiformula.Eval (s := s) e Empty.elim (proj σ φ) ↔
        Semiformula.Eval (s := s) (e ∘ σ) Empty.elim φ :=
        Semiformula.eval_substs _ _
  have he (e : Fin 2 → M) : M ⊧/e extendsEnvironment ↔
      ∀ i ∈ domain (e 0), i ∈ domain (e 1) ∧ (e 1) ‘ i = (e 0) ‘ i := by simp [extendsEnvironment]
  suffices H : ∀ e : Fin 3 → M,
      (∀ i ∈ domain (e 1), i ∈ domain (e 2) ∧ (e 2) ‘ i = (e 1) ‘ i) →
      (∀ z : M, Semiformula.Eval (s := s) ![z] Empty.elim rankMarkerNumeral →
        z ∈ domain (e 1) ∧ e 0 = (e 1) ‘ z) →
      ∀ z : M, Semiformula.Eval (s := s) ![z] Empty.elim rankMarkerNumeral →
        z ∈ domain (e 2) ∧ e 0 = (e 2) ‘ z by
    simpa [models_iff, hp, eval_test hr, he, eval_lMap_eq_standard hr] using H
  intro e hE hOld i hi
  obtain ⟨hD, hR⟩ := hOld i hi
  obtain ⟨hd, hRead⟩ := hE i hD
  exact ⟨hd, hR.trans hRead.symm⟩

end RealizedAssignment

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- A free assignment may have domain ω although the schema only mentions
a bounded finite prefix of variables. No proof on the unused tail is needed. -/
theorem extend_environment {Γ n b v ε : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hε : IsInternalSetTerm (ω : V) 0 ε)
    (hE : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v, ε]) extendsEnvironment) Γ)) :
    InternalSetRealizedAssignment Γ n b ε := by
  refine ⟨h.1, h.2.1, h.2.2.1, hε, ?_⟩
  intro i hi
  let D := quoteSetSemisentence (V := V) (⊤ : Semisentence ℒₛₑₜ 2)
  have hD : IsInternalSetFormula (∅ : V) (2 : V) D := isInternalSetFormula_quoteSetSemisentence _ _
  let P := @rankMarkerBodies V D D (internalSetCodeName i)
  let typed {r : ℕ} (j : RankMarkerSlots r) :=
    rankMarkerBodies_typed hD hD (internalSetCodeName_formula i) j
  let I := nativeSetExpansion P typed
  have hn : I.value (rankMarkerNumeral : Semiproposition (Language.setWithRelations
    RankMarkerSlots) 1) = internalSetCodeName i := by
    change internalSetPredicateCall (ω : V) (1 : V) (internalSetCodeName i) _ = _
    apply (congrArg (internalSetPredicateCall (ω : V) (1 : V) _) ?_).trans
      (internalSetPredicateCall_boundIdentity (internalSetCodeName_formula i))
    funext a; exact Fin.cases rfl (fun j ↦ Fin.elim0 j) a
  let W : Fin 3 → V := ![b ‘ i, v, ε]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by
    simpa [W, Fin.forall_fin_succ] using And.intro (h.term hi) (And.intro h.2.2.2.1 hε)
  have HH := expandedSetZFTheory_replay P typed expanded_extend
  have H := I.apply_ruleInstance _ (HH.weaken (h.1.insert (isInternalSetSequent_singleton_iff.mp
    HH.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx))))
      (quoteNativeTuple_mem_function W (fun j ↦ mem_internalSetTerms.mpr (hW j)))
  rw [I.ruleInstance_imp, I.ruleInstance_imp] at H
  have pr (a d : Fin 3) (φ : Semisentence (Language.setWithRelations RankMarkerSlots) 2) :
      I.ruleInstance (quoteNativeTuple W) (proj ![a, d] φ) =
        I.ruleInstance (quoteNativeTuple ![W a, W d]) φ := by
    have hh : ∀ j, IsInternalSetTerm (ω : V) 0 ((![W a, W d] : Fin 2 → V) j) :=
      by simpa [Fin.forall_fin_succ] using And.intro (hW a) (hW d)
    apply I.ruleInstance_project _ _ (quoteNativeTuple_mem_function _ (fun j ↦
      mem_internalSetTerms.mpr (hW j)))
      (quoteNativeTuple_mem_function _ (fun j ↦ mem_internalSetTerms.mpr (hh j)))
    intro j; rw [quoteNativeTuple_value, quoteNativeTuple_value]; exact Fin.cases rfl (fun k ↦
      Fin.cases rfl (fun l ↦ l.elim0) k) j
  rw [pr, pr, pr, nativeSetExpansion_ruleInstance_pure P typed, ruleInstance_test P typed _ hn,
    ruleInstance_test P typed _ hn] at H
  exact (H.modusPonens_context hE).modusPonens_context (h.2.2.2.2 i hi)

end InternalSetRealizedAssignment

namespace InternalSetRealizedAssignment
open RealizedAssignment

/-- Open an actual total constructible free environment for a realized
finite parameter prefix. Its value at the fresh eigenvariable is confined
to the premise; neither the original context nor the result has a name for it. -/
theorem with_free_environment {Γ n b v goal : V} (h : InternalSetRealizedAssignment Γ n b v)
    (hg : IsInternalSetOpenFormula goal)
    (finite : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v]) finiteAssignment) Γ))
    (constructible : InternalSetTaitProvable (internalSetZFAxioms : V) (insert
      (nativeRuleInstance (quoteNativeTuple ![v]) constructibleRange) Γ))
    (useEnv : ∀ Δ : V, IsInternalSetSequent Δ → internalSetShiftSequent Γ ⊆ Δ →
      InternalSetRealizedAssignment Δ n (internalSetFreeShiftTuple b) (internalSetFvar 0) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert
        (nativeRuleInstance (quoteNativeTuple ![internalSetFvar 0])
          nativeSchemaEnvironmentFormula) Δ) →
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticShift goal)
        Δ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert goal Γ) := by
  let W : Fin 1 → V := ![v]
  have hv := h.2.2.2.1
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := by simpa [W] using hv
  let φ := projectRuleFormula (![0] : Fin 1 → Fin 2) nativeSchemaEnvironmentFormula ⋏
    projectRuleFormula ![1, 0] extendsEnvironment
  have hR := nativeZFRule_replay _ zf_totalEnvironment h.1 (quoteNativeTuple_mem_function W (fun
    i ↦ mem_internalSetTerms.mpr (hW i)))
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp] at hR
  have hEx := (hR.modusPonens_context finite).modusPonens_context constructible
  change InternalSetTaitProvable _
    (insert (nativeRuleInstance (quoteNativeTuple W) (∃¹ φ)) Γ) at hEx
  rw [native_rule_at_eq W hW] at hEx
  apply elim_exists_at W hW φ h.1 hg hEx
  dsimp only []
  intro g
  let e := internalSetFvar (0 : V)
  let y := e :> fun i ↦ internalSetTermFreeShift (W i)
  let Δ := insert (internalSetNeg (nativeRuleAt y φ)) (internalSetShiftSequent Γ)
  have hΔ : IsInternalSetSequent Δ := g.sequent.subset (show Δ ⊆
    insert _ Δ by intro x hx; exact mem_insert.mpr (.inr hx))
  have hsub : internalSetShiftSequent Γ ⊆ Δ := fun x hx ↦ mem_insert.mpr (.inr hx)
  have he : IsInternalSetTerm (ω : V) 0 e := isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hy : ∀ j, IsInternalSetTerm (ω : V) 0 (y j) := Fin.cases he (fun j ↦ (hW j).termFreeShift)
  change InternalSetTaitProvable _ (insert (nativeRuleInstance _ (_ ⋏ _)) Δ) at g
  rw [nativeRuleInstance_and] at g
  have H₁ := g.and_elim_left_context
  have H₂ := g.and_elim_right_context
  change InternalSetTaitProvable _ (insert (nativeRuleAt y (projectRuleFormula _ _)) Δ) at H₁ H₂
  rw [nativeRuleAt_project y hy] at H₁ H₂
  have h1 : y ∘ (![0] : Fin 1 → Fin 2) = ![e] := (Matrix.fun_eq_vec_one _)
  have h2 : y ∘ (![1, 0] : Fin 2 → Fin 2) = ![internalSetTermFreeShift v, e] :=
    (Matrix.fun_eq_vec_two _)
  rw [h1, ← native_rule_at_eq _ (by simpa)] at H₁
  have h2t : ∀ i : Fin 2, IsInternalSetTerm (ω : V) 0 (![internalSetTermFreeShift v, e] i) := by
    simpa [Fin.forall_fin_succ] using And.intro hv.termFreeShift he
  rw [h2, ← native_rule_at_eq _ h2t] at H₂
  exact useEnv Δ hΔ hsub ((h.shift.weaken hΔ hsub).extend_environment he H₂) H₁

end InternalSetRealizedAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRealizedSchemaAssignment -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace RealizedAssignment

private def numeralTest (j : ℕ) : Semisentence ℒₛₑₜ 2 :=
  ∀¹ (projectRuleFormula (fun _ : Fin 1 ↦ (0 : Fin 3)) (SetCodeExpr.nat j).name 🡒 readBody)

private theorem tuple_entry_rule {m : ℕ} (j : Fin m) :
    𝗭𝗙 ⊢ ∀¹* (quoteNativeTuple.dfn m 🡒 projectRuleFormula ![j.succ, 0] (numeralTest j)) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have pEval {n k : ℕ} (σ : Fin n → Fin k) (φ : Semisentence ℒₛₑₜ n) (f : Fin k → M) :
    M ⊧/f (projectRuleFormula σ φ) ↔ M ⊧/(f ∘ σ) φ := Semiformula.eval_substs _ _
  have hB (f : Fin 3 → M) : M ⊧/f readBody ↔ f 0 ∈ domain (f 2) ∧ f 1 = (f 2) ‘ (f 0) :=
    by simp [readBody]
  have hN (f : Fin 2 → M) : M ⊧/f (numeralTest j) ↔ (j.val : M) ∈ domain (f 1) ∧ f 0 =
    (f 1) ‘ (j.val : M) := by
    simp [numeralTest, pEval, hB]
  suffices H : ∀ e : Fin (m + 1) → M,
      e 0 = quoteNativeTuple (fun i : Fin m ↦ e i.succ) →
      (j.val : M) ∈ domain (e 0) ∧ e j.succ = (e 0) ‘ (j.val : M) by
    simpa [models_iff, pEval, hN] using H
  intro e he
  rw [he]
  let v := fun i : Fin m ↦ e i.succ
  have hv : quoteNativeTuple v ∈ range (quoteNativeTuple v) ^ (m : M) :=
    mem_function_range_of_mem_function (quoteNativeTuple_mem_function v (fun i ↦
      mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  exact ⟨(domain_eq_of_mem_function hv).symm ▸ (mem_natCast_iff_exists_fin m _).mpr ⟨j, rfl⟩,
    (quoteNativeTuple_value v j).symm⟩

private theorem tuple_finite_rule (m : ℕ) :
    𝗭𝗙 ⊢ ∀¹* (quoteNativeTuple.dfn m 🡒 projectRuleFormula ![0] finiteAssignment) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  have hpr (f : Fin (m + 1) → M) : M ⊧/f (projectRuleFormula ![0] finiteAssignment) ↔
    M ⊧/(f ∘ ![0]) finiteAssignment :=
    Semiformula.eval_substs _ _
  have hf (f : Fin 1 → M) : M ⊧/f finiteAssignment ↔ ∃ k ∈ (ω : M), f 0 ∈ range (f 0) ^ k :=
    by simp [finiteAssignment]
  suffices H : ∀ e : Fin (m + 1) → M,
      e 0 = quoteNativeTuple (fun i : Fin m ↦ e i.succ) →
      ∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k by
    simpa [models_iff, hpr, hf] using H
  intro e he
  rw [he]
  let v := fun i : Fin m ↦ e i.succ
  exact ⟨m, ofNat_mem_ω m,
    mem_function_range_of_mem_function (quoteNativeTuple_mem_function v (fun i ↦
      mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))⟩

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem quote_numeralTest (j : ℕ) :
    quoteSetSemisentence (V := V) (numeralTest j) = matrix (internalSetCodeName (j : V)) := by
  unfold matrix
  rw [internalSetCodeName_nat, internalSetClosedBoundRename_quote]
  exact congrArg internalSetAll (internalSetImp_quoteFormula Empty.elim _ _).symm

end RealizedAssignment

namespace InternalSetRealizedAssignment
open RealizedAssignment
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The actual tuple graph used by the schema's existential supplies all
initial index certificates, as well as the finite-domain proof for binders.
In particular m=1 is Separation and m=2 is Replacement. -/
theorem of_tupleGraph {Γ v : V} {m : ℕ} (w : Fin m → V)
    (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i)) (hv : IsInternalSetTerm (ω : V) 0 v)
    (hg : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
      (quoteNativeTuple (v :> w)) (quoteNativeTuple.dfn m)) Γ)) :
    InternalSetRealizedAssignment Γ (m : V) (quoteNativeTuple w) v ∧
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleInstance
        (quoteNativeTuple ![v]) finiteAssignment) Γ) := by
  let W := v :> w
  have hW : ∀ i, IsInternalSetTerm (ω : V) 0 (W i) := Fin.cases hv hw
  have ht := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  have hΓ := hg.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have A := (quoteInternalAssignment_valid W (fun i ↦ mem_internalSetTerms.mpr (hW i))).2
  rw [native_rule_at_eq W hW] at hg
  have run {k : ℕ} (p : Semisentence ℒₛₑₜ k) (σ : Fin k → Fin (m + 1))
      (h : 𝗭𝗙 ⊢ ∀¹* (quoteNativeTuple.dfn m 🡒 projectRuleFormula σ p)) :
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (W ∘ σ) p) Γ) := by
    have H := nativeZFRule_replay _ h hΓ A
    rw [nativeRuleInstance_imp] at H
    have HH := H.modusPonens_context hg
    change InternalSetTaitProvable _ (insert (nativeRuleAt W (projectRuleFormula σ p)) Γ) at HH
    rwa [nativeRuleAt_project W hW σ] at HH
  constructor
  · refine ⟨hΓ, ofNat_mem_ω m, ht, hv, ?_⟩
    intro i hi
    obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin m i).mp hi
    rw [quoteNativeTuple_value]
    have H := run _ _ (tuple_entry_rule j)
    have P : W ∘ (![j.succ, 0] : Fin 2 → Fin (m + 1)) = ![w j, v] := (Matrix.fun_eq_vec_two _)
    rw [P, ← native_rule_at_eq _ (by simpa [Fin.forall_fin_succ] using And.intro (hw j) hv)] at H
    change InternalSetTaitProvable _ (insert (internalSetSubst _ _ _ _ (quoteSetSemisentence
      (numeralTest j))) Γ) at H
    rwa [quote_numeralTest j] at H
  · have H := run _ _ (tuple_finite_rule m)
    have P : W ∘ (![0] : Fin 1 → Fin (m + 1)) = ![v] := (Matrix.fun_eq_vec_one _)
    rwa [P, ← native_rule_at_eq _ (by simpa)] at H

end InternalSetRealizedAssignment
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedTemplateCongruence -/

namespace FFL.FirstOrder.SetTheory.InternalSetFormulaTemplate
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A predicate occurrence may retain additional parameters after the m
bound variables of the template. The rigid leaves do not depend on them. -/
abbrev HoleFamily (n : ℕ) (V : Type*) := {m : ℕ} → (Fin n → Fin m) → V

noncomputable def guardedLayout {n : ℕ} (G : V) (H : HoleFamily n V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V
  | _, .rel r i j => internalSetRel (setRelCode 2 r) (internalSetBvar (i.val : V))
    (internalSetBvar (j.val : V))
  | _, .hole σ => H σ
  | _, .neg z => internalSetNeg (guardedLayout G H z)
  | _, .and x y => internalSetAnd (guardedLayout G H x) (guardedLayout G H y)
  | _, .or x y => internalSetOr (guardedLayout G H x) (guardedLayout G H y)
  | _, .all z => internalSetAll (internalSetOr (internalSetNeg G) (guardedLayout G H z))
  | _, .exs z => internalSetExs (internalSetAnd G (guardedLayout G H z))

theorem layout_boundRename {n m : ℕ} (a : InternalSetFormulaTemplate n m) (G p : V) :
    guardedLayout G (fun σ ↦ internalSetBoundRename σ p) a = a.guardedValue G p := by
  induction a <;> simp_all only [guardedLayout, guardedValue]

/-- Type all leaves in their true ambient context, allowing d extra
outer parameters (for example: ε, rank marker, formula name). -/
theorem guardedLayout_formula {n m d : ℕ} (a : InternalSetFormulaTemplate n m) {D G : V}
    {H : HoleFamily n V}
    (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hH : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula D ((d + k : ℕ) : V) (H σ)) :
    IsInternalSetFormula D ((d + m : ℕ) : V) (guardedLayout G H a) := by
  have hg (k : ℕ) : IsInternalSetFormula D (succ ((d + k : ℕ) : V)) G := by
    let := IsOrdinal.nat (ofNat_mem_ω (V := V) (d + k))
    apply (hG.mono_free (empty_subset D)).mono_bound (ω_succ_closed (ofNat_mem_ω _))
    intro t ht
    have he : t = (∅ : V) := by simpa only [one_def, mem_singleton_iff, zero_def] using ht
    exact he ▸ IsOrdinal.empty_mem_iff_nonempty.mpr ⟨_, mem_succ_self _⟩
  induction a with
  | @rel m r i j =>
    apply isInternalSetFormula_rel_iff.mpr
    refine ⟨ofNat_mem_ω _, ?_, ?_, ?_⟩
    · cases r <;> simp [setRelCode]
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω _,
        (natCode_mem_iff i.val (d + m)).mpr (by omega)⟩
    · exact isInternalSetTerm_bvar_iff.mpr ⟨ofNat_mem_ω _,
        (natCode_mem_iff j.val (d + m)).mpr (by omega)⟩
  | hole σ => exact hH σ
  | neg z ih => exact ih.neg
  | and x y ih jh => exact isInternalSetFormula_and_iff.mpr ⟨ih, jh⟩
  | or x y ih jh => exact isInternalSetFormula_or_iff.mpr ⟨ih, jh⟩
  | @all m z ih =>
    apply isInternalSetFormula_all_iff.mpr
    exact ⟨ofNat_mem_ω _, isInternalSetFormula_or_iff.mpr ⟨(hg m).neg,
      by simpa only [Nat.add_succ, num_succ_def] using ih⟩⟩
  | @exs m z ih =>
    apply isInternalSetFormula_exs_iff.mpr
    exact ⟨ofNat_mem_ω _, isInternalSetFormula_and_iff.mpr ⟨hg m, by simpa only [Nat.add_succ,
      num_succ_def] using ih⟩⟩

/-- Only actual predicate occurrences of a template generate proof
obligations. At a quantifier the sequent gains a fresh constructibility
assumption and all old free names shift, independently on each side. -/
def HoleComparisons {n : ℕ} (T G : V) (H K : HoleFamily n V) :
    {m : ℕ} → InternalSetFormulaTemplate n m → V → V → V → V → V → Prop
  | _, .rel .., _, _, _, _, _ => True
  | _, .hole σ, Γ, b, f, c, g =>
    InternalSetSignedEquivalenceIn T Γ (internalSetSubst ω 0 b f (H σ))
      (internalSetSubst ω 0 c g (K σ))
  | _, .neg x, Γ, b, f, c, g => HoleComparisons T G H K x Γ b f c g
  | _, .and x y, Γ, b, f, c, g | _, .or x y, Γ, b, f, c, g =>
    HoleComparisons T G H K x Γ b f c g ∧ HoleComparisons T G H K y Γ b f c g
  | _, .all x, Γ, b, f, c, g | _, .exs x, Γ, b, f, c, g => HoleComparisons T G H K x
    (insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ))
    (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) (internalSetOpenedBoundMap c)
      (internalSetOpenedFreeMap g)

private theorem eqIn_self {T Γ p : V} (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetOpenFormula p) :
    InternalSetSignedEquivalenceIn T Γ p p := by
  have h := internalSetTaitProvable_closed (T := T) (p :=
    p) ((hΓ.insert hp).insert hp.neg) (by simp) (by simp)
  exact ⟨h, h⟩

theorem opened_agree {m d e : ℕ} {b c : V}
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((d + m : ℕ) : V))
    (hc : c ∈ internalSetTerms (ω : V) 0 ^ ((e + m : ℕ) : V))
    (h : ∀ i : Fin m, b ‘ (i.val : V) = c ‘ (i.val : V)) (i : Fin (m + 1)) :
    (internalSetOpenedBoundMap b) ‘ (i.val : V) = (internalSetOpenedBoundMap c) ‘ (i.val : V) := by
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact (internalSetOpenedBoundMap_zero (ofNat_mem_ω (d + m)) hb).trans
      (internalSetOpenedBoundMap_zero (ofNat_mem_ω (e + m)) hc).symm
  · simp only [Fin.val_succ, num_succ_def]
    rw [internalSetOpenedBoundMap_succ (i :=
      (j.val : V)) (ofNat_mem_ω _) hb ((natCode_mem_iff j.val (d + m)).mpr (by omega)),
      internalSetOpenedBoundMap_succ (i :=
        (j.val : V)) (ofNat_mem_ω _) hc ((natCode_mem_iff j.val (e + m)).mpr (by omega)), h j]

/-- Contextual signed congruence for the whole guarded schema template.
Extra source/target slots and both free substitutions may differ. -/
theorem signed_of_holes {n m d e : ℕ} (a : InternalSetFormulaTemplate n m)
    {T G X Y Γ b f c g : V} {H K : HoleFamily n V} (hG : IsInternalSetFormula (∅ : V) (1 : V) G)
    (hH : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula X ((d + k : ℕ) : V) (H σ))
    (hK : ∀ {k : ℕ} (σ : Fin n → Fin k), IsInternalSetFormula Y ((e + k : ℕ) : V) (K σ))
    (hΓ : IsInternalSetSequent Γ)
    (hb : b ∈ internalSetTerms (ω : V) 0 ^ ((d + m : ℕ) : V)) (hc : c ∈
      internalSetTerms (ω : V) 0 ^ ((e + m : ℕ) : V))
    (hf : f ∈ internalSetTerms (ω : V) 0 ^ X) (hg : g ∈ internalSetTerms (ω : V) 0 ^ Y)
    (read : ∀ i : Fin m, b ‘ (i.val : V) =
      c ‘ (i.val : V)) (holes : HoleComparisons T G H K a Γ b f c g) :
    InternalSetSignedEquivalenceIn T Γ (internalSetSubst ω 0 b f (guardedLayout G H a))
      (internalSetSubst ω 0 c g (guardedLayout G K a)) := by
  induction a generalizing Γ b c f g with
  | @rel m r i j =>
    have hp := ((guardedLayout_formula (.rel (n := n) r i j) hG hH).subst zero_mem_ω hb hf)
    simp only [guardedLayout, internalSetSubst, internalSetSubstAt_rel zero_mem_ω,
      internalSetSubstBoundAt_zero, internalSetTermSubst_bvar] at hp ⊢
    rw [← read i, ← read j]
    exact eqIn_self hΓ hp
  | hole σ => exact holes
  | neg a ih =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetNeg _))
      (internalSetSubstAt _ _ c g 0 (internalSetNeg _))
    rw [internalSetSubstAt_neg (guardedLayout_formula a hG hH) zero_mem_ω,
      internalSetSubstAt_neg (guardedLayout_formula a hG hK) zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes).neg
  | and a y ih jh =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetAnd _ _))
      (internalSetSubstAt _ _ c g 0 (internalSetAnd _ _))
    rw [internalSetSubstAt_and zero_mem_ω, internalSetSubstAt_and zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes.1).conj (jh hΓ hb hc hf hg read holes.2)
  | or a y ih jh =>
    change InternalSetSignedEquivalenceIn T Γ (internalSetSubstAt _ _ b f 0 (internalSetOr _ _))
      (internalSetSubstAt _ _ c g 0 (internalSetOr _ _))
    rw [internalSetSubstAt_or zero_mem_ω, internalSetSubstAt_or zero_mem_ω]
    exact (ih hΓ hb hc hf hg read holes.1).disj (jh hΓ hb hc hf hg read holes.2)
  | @all m a ih =>
    have h1 := guardedLayout_formula a hG hH
    have h2 := guardedLayout_formula a hG hK
    simp only [Nat.add_succ, num_succ_def] at h1 h2
    have hp := ih (hΓ.shift.insert (hG.mono_free (empty_subset _)).syntacticFree.neg)
      (by simpa only [Nat.add_succ,
        num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hb)
      (by simpa only [Nat.add_succ,
        num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hc)
      (internalSetOpenedFreeMap_mem_function hf) (internalSetOpenedFreeMap_mem_function hg)
        (opened_agree hb hc read) holes
    exact InternalSetSignedEquivalenceIn.guarded_binder_subst false (ofNat_mem_ω _) (ofNat_mem_ω
      _) hG h1 h2 hb hc hf hg hΓ hp
  | @exs m a ih =>
    have h1 := guardedLayout_formula a hG hH
    have h2 := guardedLayout_formula a hG hK
    simp only [Nat.add_succ, num_succ_def] at h1 h2
    have hp := ih (hΓ.shift.insert (hG.mono_free (empty_subset _)).syntacticFree.neg)
      (by simpa only [Nat.add_succ,
        num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hb)
      (by simpa only [Nat.add_succ,
        num_succ_def] using internalSetOpenedBoundMap_mem_function (ofNat_mem_ω _) hc)
      (internalSetOpenedFreeMap_mem_function hf) (internalSetOpenedFreeMap_mem_function hg)
        (opened_agree hb hc read) holes
    exact InternalSetSignedEquivalenceIn.guarded_binder_subst true (ofNat_mem_ω _) (ofNat_mem_ω
      _) hG h1 h2 hb hc hf hg hΓ hp

end
end FFL.FirstOrder.SetTheory.InternalSetFormulaTemplate

/-! ### ConstructibleRowAtomCertificates -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)

namespace RankTaggedAtom

def symbolNumber : Language.Set.Rel 2 → ℕ | .eq => 0 | .mem => 1

/-- A finite certificate for a signed atom. Only the parent and its two
terms are parameters: the equality/membership symbol is witnessed locally. -/
def shapeBody (neg : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 4 :=
  boundedNumeralGraph (symbolNumber R) #0 ⋏
    (if neg then boundedInternalSetNRelGraph else boundedInternalSetRelGraph) #1 #0 #2 #3

private theorem shapeBody_bounded (neg : Bool) (R : Language.Set.Rel 2) :
    IsMembershipBounded (shapeBody neg R) := by
  cases neg
  · exact .and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetRelGraph_membershipBounded _ _ _ _)
  · exact .and (boundedNumeralGraph_membershipBounded _ _)
      (boundedInternalSetNRelGraph_membershipBounded _ _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_shapeBody (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 4 → V) :
    V ⊧/e (shapeBody neg R) ↔ e 0 = setRelCode 2 R ∧
      e 1 = (if neg then internalSetNRel else internalSetRel) (e 0) (e 2) (e 3) := by
  cases neg <;> cases R <;> simp [shapeBody, symbolNumber, setRelCode,
    eval_boundedInternalSetRelGraph_iff, eval_boundedInternalSetNRelGraph_iff,
      eval_boundedNumeralGraph_iff]

def shape (neg : Bool) (R : Language.Set.Rel 2) : Semisentence ℒₛₑₜ 3 := ∃¹ (shapeBody neg R)

private theorem eval_shape (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 3 → V) :
    V ⊧/e (shape neg R) ↔ e 0 = (if neg then internalSetNRel else internalSetRel)
      (setRelCode 2 R) (e 1) (e 2) := by
  change (∃ z : V, V ⊧/(z :> e) (shapeBody neg R)) ↔ _
  simp [eval_shapeBody]

theorem shape_witnessed (neg : Bool) (R : Language.Set.Rel 2) (e : Fin 3 → V)
    (h : e 0 = (if neg then internalSetNRel else internalSetRel) (setRelCode 2 R) (e 1) (e 2)) :
    HFWitnessedInstance V (shape neg R) e := by
  have hHF : setRelCode 2 R ∈ cumulativeHierarchy (ω : V) := by
    apply mem_cumulativeHierarchy_omega_of_mem_omega
    cases R <;> simp [setRelCode]
  exact .exs hHF (.bounded (shapeBody_bounded neg R) ((eval_shapeBody neg R _).mpr ⟨rfl, h⟩))

def markerSlots : Fin 2 → Fin 8 := ![0, 1]
def boundSlots : Fin 2 → Fin 8 := ![3, 1]
def shapeSlots : Fin 3 → Fin 8 := ![3, 4, 5]
def leftSlots : Fin 4 → Fin 8 := ![6, 0, 2, 4]
def rightSlots : Fin 4 → Fin 8 := ![7, 0, 2, 5]

private def marker : Semisentence S₄ 8 :=
  Rew.subst (fun i ↦ (.bvar (markerSlots i) : ClosedSemiterm S₄ 8)) ▹ rankTaggedRank

private def guardRule (neg : Bool) (R : Language.Set.Rel 2) : Semisentence S₄ 8 :=
  marker 🡒 ((projectRuleFormula boundSlots rankTaggedBelow).lMap ι 🡒
    ((projectRuleFormula shapeSlots (shape neg R)).lMap ι 🡒
    ((projectRuleFormula leftSlots internalSetTermValue.dfn).lMap ι 🡒
    ((projectRuleFormula rightSlots internalSetTermValue.dfn).lMap ι 🡒 guard neg R))))

private theorem guardRule_provable (neg : Bool) (R : Language.Set.Rel 2) :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀¹* (guardRule neg R) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  let := rankTaggedRank_defined s hr
  have hB (f : Fin 2 → M) : M ⊧/f rankTaggedBelow ↔ rank (f 0) ∈ f 1 := by simp [rankTaggedBelow]
  simpa [models_iff, guardRule, guard, marker, projectRuleFormula,
    Semiformula.eval_substs, eval_lMap_eq_standard hr, eval_shape, eval_inputData, hB,
    leftSlots, rightSlots, shapeSlots, boundSlots, markerSlots] using
    fun (_ : Fin 8 → M) hm hb hs hx hy ↦ ⟨hm, hb, hs, hx, hy⟩

/-- Reducible projections of pure rule premises agree with direct instances
even when the terms in the assignment are nonstandard. -/
private theorem pure_project {a : V} (ha : a ∈ (ω : V)) {n m : ℕ}
    (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) :
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple w)
      ((projectRuleFormula σ φ).lMap ι) = nativeRuleAt (w ∘ σ) φ := by
  have pure : (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
    (quoteNativeTuple w)
      ((projectRuleFormula σ φ).lMap ι) =
        nativeRuleInstance (quoteNativeTuple w) (projectRuleFormula σ φ) :=
    nativeSetExpansion_ruleInstance_pure (fun _ ↦ constructibleTruthRow a)
      (fun i ↦ i.down ▸ constructibleTruthRow_typed ha) _ _
  rw [pure, quoteNativeTuple_eq_quoteInternalAssignment w (fun i ↦ mem_internalSetTerms.mpr (hw i))]
  exact nativeRuleAt_project w hw σ φ

/-- Atomic disquotation at the actual row. Only the syntax and the rank
have names. Neither assignment, nor either value read from one, needs an
HF name. Both directions are derivations in the original side sequent. -/
theorem constructibleRow_signed (neg : Bool) (R : Language.Set.Rel 2) {a ca Γ : V}
    (ha : a ∈ (ω : V)) (hca : internalSetHFDecode ca = a)
    (w : Fin 8 → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (hA : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w 1) (internalSetHFName ca)) Γ))
    (c : Fin 3 → V) (hc : rank (internalSetHFDecode (c 0)) ∈ a)
    (hs : internalSetHFDecode (c 0) = (if neg then internalSetNRel else internalSetRel)
      (setRelCode 2 R) (internalSetHFDecode (c 1)) (internalSetHFDecode (c 2)))
    (hn : ∀ i, InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (internalSetSyntacticSubst (w (shapeSlots i)) (internalSetHFName (c i))) Γ))
    (hl : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ leftSlots) internalSetTermValue.dfn) Γ))
    (hr : InternalSetTaitProvable (internalSetZFAxioms : V)
      (insert (nativeRuleAt (w ∘ rightSlots) internalSetTermValue.dfn) Γ)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ (constructibleRowTruth a (w 0) (w
      2) (w 3))
      ((if neg then internalSetNRel else internalSetRel) (setRelCode 2 R) (w 6) (w 7)) := by
  let hR := constructibleTruthRow_typed ha
  let I := nativeSetPredicateExpansion hR
  have hΓ := hA.sequent.subset (show Γ ⊆ insert _ Γ by intro x hx; simp [hx])
  have hb := quoteNativeTuple_mem_function w (fun i ↦ mem_internalSetTerms.mpr (hw i))
  let S := w ∘ shapeSlots
  have hS := fun i ↦ mem_internalSetTerms.mpr (hw (shapeSlots i))
  have readS (i : Fin 3) : (quoteInternalAssignment (internalSetTerms (ω : V) 0) S) ‘ (i.val : V) =
      w (shapeSlots i) := quoteInternalAssignment_value S hS i
  have hs' := (shape_witnessed neg R (fun i ↦ internalSetHFDecode (c i)) hs).nativeRule c
    (fun _ ↦ rfl) (quoteInternalAssignment_valid S hS).2 hΓ (fun i ↦ by
      rw [readS i]; exact hn i)
  let B := w ∘ boundSlots
  have hB := fun i ↦ mem_internalSetTerms.mpr (hw (boundSlots i))
  have b0 : (quoteInternalAssignment (internalSetTerms (ω : V) 0) B) ‘ (0 : V) = w 3 :=
    quoteInternalAssignment_value B hB 0
  have b1 : (quoteInternalAssignment (internalSetTerms (ω : V) 0) B) ‘ (1 : V) = w 1 :=
    quoteInternalAssignment_value B hB 1
  have hb' := nativeRuleInstance_rankTaggedBelow_of_names ha hc rfl hca
    (quoteInternalAssignment_valid B hB).2 hΓ
    (b0.symm ▸ hn 0) (b1.symm ▸ hA)
  have hM := (constructibleTruthRow_exact ha).ruleInstance_context_hf hR ha hca (hw 0) (hw 1) hA
  have hm : I.ruleInstance (quoteNativeTuple w) marker =
      I.ruleInstance (quoteNativeTuple ![w 0, w 1]) rankTaggedRank := by
    have hw01 : ∀ j : Fin 2, (![w 0, w 1] j) ∈ internalSetTerms (ω : V) 0 := by
      simpa [Fin.forall_fin_succ] using
        And.intro (mem_internalSetTerms.mpr (hw 0)) (mem_internalSetTerms.mpr (hw 1))
    apply I.ruleInstance_project markerSlots rankTaggedRank hb
      (quoteNativeTuple_mem_function _ hw01)
    intro i
    rw [quoteNativeTuple_value, quoteNativeTuple_value]
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  have liftProof {D : V} (h : InternalSetTaitProvable (internalSetZFAxioms : V) {D}) :
      InternalSetTaitProvable (internalSetZFAxioms : V) (insert D Γ) :=
    h.weaken (hΓ.insert (isInternalSetSequent_singleton_iff.mp h.sequent))
      (by intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have hG := I.apply_ruleInstance (guardRule neg R)
    (liftProof (expandedSinglePredicateZF_replay hR (guardRule_provable neg R))) hb
  dsimp only [guardRule] at hG
  rw [I.ruleInstance_imp, I.ruleInstance_imp, I.ruleInstance_imp, I.ruleInstance_imp,
    I.ruleInstance_imp, hm] at hG
  rw [pure_project ha w hw, pure_project ha w hw, pure_project ha w hw, pure_project ha w hw] at hG
  have g := ((((hG.modusPonens_context hM).modusPonens_context hb').modusPonens_context
    hs').modusPonens_context hl).modusPonens_context hr
  have h := signed_equivalence hR neg R hb (liftProof
    (nativeZFProvable_constructibleRankIteration_certificates ha).1) g
  have src : I.ruleInstance (quoteNativeTuple w) source =
    constructibleRowTruth a (w 0) (w 2) (w 3) := by
    let idx : Fin 3 → Fin 8 := ![0, 2, 3]
    have proj : (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ 8)) = ![#0, #2, #3] :=
      (Matrix.fun_eq_vec_three _)
    have H := SetSatisfactionNode.ruleInstance_rowTruth ha w hw 0 2 3
    change I.ruleInstance _ (Rew.subst (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ 8)) ▹ _) = _ at H
    rw [proj] at H
    exact H
  rw [← src]
  simpa only [show (6 : V) = ((6 : Fin 8).val : V) from rfl,
    show (7 : V) = ((7 : Fin 8).val : V) from rfl, quoteNativeTuple_value] using h

end RankTaggedAtom
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleRowTruthConnectives -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A positive naming derivation, in exactly the given native side sequent. -/
abbrev RowHFNameIn (Γ t c : V) :=
  InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst t
    (internalSetHFName c)) Γ)

namespace SetSatisfactionNode
local notation "Term" => IsInternalSetTerm (ω : V) (0 : V)
local notation "EqIn" => InternalSetSignedEquivalenceIn (internalSetZFAxioms : V)

local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)

private theorem truthProj {n : ℕ} {a : V} (ha : a ∈ (ω : V)) (b : Fin n → V)
    (hb : ∀ i, Term (b i)) (i j k : Fin n) :
    (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance (quoteNativeTuple b)
      (rankTaggedTruth.subst ![#i, #j, #k]) = constructibleRowTruth a (b i) (b j) (b k) := by
  let idx : Fin 3 → Fin n := ![i, j, k]
  have h : (fun m ↦ (.bvar (idx m) : ClosedSemiterm S₄ n)) = ![#i, #j, #k] :=
    (Matrix.fun_eq_vec_three _)
  have H := ruleInstance_rowTruth ha b hb i j k
  change (nativeSetPredicateExpansion _).ruleInstance _ (Rew.subst (fun m ↦
    (.bvar (idx m) : ClosedSemiterm S₄ n)) ▹ _) = _ at H
  rw [h] at H
  exact H

theorem namedReduction (k : SetSatisfactionNode) {Γ a ca : V} (ha : a ∈ (ω : V))
    (hca : internalSetHFDecode ca = a) (b : Fin 7 → V) (hb : ∀ i, Term (b i))
    (hA : RowHFNameIn Γ (b 1) ca) (c : Fin k.constructorArity → V)
    (hr : rank (internalSetHFDecode (c k.rankTaggedParentField)) ∈ a)
    (he : V ⊧/(fun i ↦ internalSetHFDecode (c i)) k.constructorMatrix)
    (hNames : ∀ i, RowHFNameIn Γ (b (k.rankTaggedCtorSlots i)) (c i)) :
    EqIn Γ (constructibleRowTruth a (b 0) (b 2) (b 3))
      ((nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
        (quoteNativeTuple b) k.rankTaggedReduct) := by
  have h := k.constructibleTruthRow_signed ha hca (quoteNativeTuple_mem_function b (fun i ↦
    mem_internalSetTerms.mpr (hb i)))
    (show RowHFNameIn Γ ((quoteNativeTuple b) ‘ ((1 : Fin 7).val : V)) ca by
      rw [quoteNativeTuple_value]; exact hA)
    c hr he (by intro i; rw [quoteNativeTuple_value]; exact hNames i)
  have H : (nativeSetPredicateExpansion (constructibleTruthRow_typed ha)).ruleInstance
    (quoteNativeTuple b)
      rankTaggedSource = _ := truthProj ha b hb 0 2 3
  exact (congrArg (fun X ↦ EqIn Γ X _) H).mp h

/-- The native and clause with its actual coding equation. -/
theorem rowTruth_and_named {Γ a ca ε A v p cp t ct u cu : V} (ha : a ∈
  (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) (ht : Term t) (hu : Term u)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) (hNT : RowHFNameIn Γ t ct) (hNU :
      RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp =
      internalSetAnd (internalSetHFDecode ct) (internalSetHFDecode cu)) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetAnd (constructibleRowTruth a ε v t)
      (constructibleRowTruth a ε v u)) := by
  let b : Fin 7 → V := ![ε, A, v, p, p, t, u]
  have hb : ∀ i, Term (b i) := by simp only [b, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]; exact ⟨hε, hA,
      hv, hp, hp, ht, hu⟩
  let c : Fin 3 → V := ![cp, ct, cu]
  have h := namedReduction .and ha hca b hb hNA c hr
    ((eval_boundedInternalSetAnd_iff _).mpr (by simpa [c] using he)) (by
      exact Fin.cases hNP (fun i ↦ Fin.cases hNT (fun j ↦ Fin.cases hNU (fun k ↦ Fin.elim0 k) j) i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) and.rankTaggedReduct =
      internalSetAnd (constructibleRowTruth a (b 0) (b 2) (b 5)) (constructibleRowTruth a (b 0)
        (b 2) (b 6)) := by
    rw [← truthProj ha b hb 0 2 5, ← truthProj ha b hb 0 2 6]
    exact internalSetSubstAt_and zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native or clause with its actual coding equation. -/
theorem rowTruth_or_named {Γ a ca ε A v p cp t ct u cu : V} (ha : a ∈
  (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p) (ht : Term t) (hu : Term u)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp) (hNT : RowHFNameIn Γ t ct) (hNU :
      RowHFNameIn Γ u cu)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp =
      internalSetOr (internalSetHFDecode ct) (internalSetHFDecode cu)) :
    EqIn Γ (constructibleRowTruth a ε v p) (internalSetOr (constructibleRowTruth a ε v t)
      (constructibleRowTruth a ε v u)) := by
  let b : Fin 7 → V := ![ε, A, v, p, p, t, u]
  have hb : ∀ i, Term (b i) := by simp only [b, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]; exact ⟨hε, hA,
      hv, hp, hp, ht, hu⟩
  let c : Fin 3 → V := ![cp, ct, cu]
  have h := namedReduction .or ha hca b hb hNA c hr
    ((eval_boundedInternalSetOr_iff _).mpr (by simpa [c] using he)) (by
      exact Fin.cases hNP (fun i ↦ Fin.cases hNT (fun j ↦ Fin.cases hNU (fun k ↦ Fin.elim0 k) j) i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) or.rankTaggedReduct =
      internalSetOr (constructibleRowTruth a (b 0) (b 2) (b 5)) (constructibleRowTruth a (b 0) (b
        2) (b 6)) := by
    rw [← truthProj ha b hb 0 2 5, ← truthProj ha b hb 0 2 6]
    exact internalSetSubstAt_or zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native verum clause with its actual coding equation. -/
theorem rowTruth_verum_named {Γ a ca ε A v p cp : V} (ha : a ∈
  (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetVerum) :
    EqIn Γ (constructibleRowTruth a ε v p) internalSetVerum := by
  let b : Fin 7 → V := ![ε, A, v, p, p, p, p]
  have hb : ∀ i, Term (b i) := by simp only [b, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]; exact ⟨hε, hA,
      hv, hp, hp, hp, hp⟩
  let c : Fin 1 → V := ![cp]
  have h := namedReduction .verum ha hca b hb hNA c hr
    ((eval_boundedInternalSetVerum_iff _).mpr (by simpa [c] using he)) (by
      exact Fin.cases hNP (fun i ↦ Fin.elim0 i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) verum.rankTaggedReduct = internalSetVerum :=
    internalSetSubstAt_verum zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

/-- The native falsum clause with its actual coding equation. -/
theorem rowTruth_falsum_named {Γ a ca ε A v p cp : V} (ha : a ∈
  (ω : V)) (hca : internalSetHFDecode ca = a)
    (hε : Term ε) (hA : Term A) (hv : Term v) (hp : Term p)
    (hNA : RowHFNameIn Γ A ca) (hNP : RowHFNameIn Γ p cp)
    (hr : rank (internalSetHFDecode cp) ∈ a)
    (he : internalSetHFDecode cp = internalSetFalsum) :
    EqIn Γ (constructibleRowTruth a ε v p) internalSetFalsum := by
  let b : Fin 7 → V := ![ε, A, v, p, p, p, p]
  have hb : ∀ i, Term (b i) := by simp only [b, Fin.forall_fin_succ, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.forall_fin_zero, and_true]; exact ⟨hε, hA,
      hv, hp, hp, hp, hp⟩
  let c : Fin 1 → V := ![cp]
  have h := namedReduction .falsum ha hca b hb hNA c hr
    ((eval_boundedInternalSetFalsum_iff _).mpr (by simpa [c] using he)) (by
      exact Fin.cases hNP (fun i ↦ Fin.elim0 i))
  let I := nativeSetPredicateExpansion (constructibleTruthRow_typed ha)
  have hD : I.ruleInstance (quoteNativeTuple b) falsum.rankTaggedReduct = internalSetFalsum :=
    internalSetSubstAt_falsum zero_mem_ω
  change EqIn Γ _ (I.ruleInstance _ _) at h
  rw [hD] at h
  exact h

end SetSatisfactionNode
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetRelativizedBinderTransportStep -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace NativeSetRelationAssignment
variable {L : Language} [L.Relational] (I : NativeSetRelationAssignment L V)

theorem ruleBinder_and {n : ℕ} (b : Fin n → V) (φ ψ : Semisentence L (n + 1)) :
    I.ruleBinder b (φ ⋏ ψ) = internalSetAnd (I.ruleBinder b φ) (I.ruleBinder b ψ) := by
  unfold ruleBinder
  change internalSetSubstAt (ω : V) 0 (quoteNativeTuple b) internalSetFreeIdentityMap 1
    (I.value (Rew.emb ▹ (φ ⋏ ψ))) = _
  rw [LogicalConnective.HomClass.map_and]
  exact internalSetSubstAt_and (ofNat_mem_ω 1)

theorem ruleBinder_typed {n : ℕ} {b : Fin n → V} (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i))
    (φ : Semisentence L (n + 1)) : IsInternalSetFormula (ω : V) (1 : V) (I.ruleBinder b φ) := by
  have h := I.ruleInstance_open (∃¹ φ) (quoteNativeTuple_mem_function _ (fun i ↦
    mem_internalSetTerms.mpr (hb i)))
  rw [I.ruleInstance_exs] at h
  exact (isInternalSetFormula_exs_iff.mp h).2

end NativeSetRelationAssignment

namespace RankTaggedBinder
local notation "S₄" => Language.setWithRelations (Language.SingleSetRelation 4)
local notation "ι" => Language.toSetWithRelations (Language.SingleSetRelation 4)
local notation "G" => quoteSetSemisentence (V := V) isConstructibleFormula

/-- Exactly the outer and inner eigenvariable contexts; prepend itself is
not assumed constructible, and the old side formulas are shifted twice. -/
noncomputable def outerContext (Γ : V) : V :=
  insert (internalSetNeg (internalSetSyntacticFree G)) (internalSetShiftSequent Γ)

noncomputable def graphAt (b : Fin 7 → V) : V :=
  nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V),
    internalSetTermFreeShift (internalSetFvar (0 : V)),
    internalSetTermFreeShift (internalSetTermFreeShift (b 2))]) internalSetIntrinsicPrepend.dfn

noncomputable def innerContext (Γ : V) (b : Fin 7 → V) : V :=
  insert (internalSetNeg (graphAt b)) (internalSetShiftSequent (outerContext Γ))

noncomputable def childAt (R : V) (b : Fin 7 → V) : V :=
  internalSetPredicateCall ω 0 (schematicPredicateStep rankTaggedTruth R)
    ![internalSetTermFreeShift (internalSetTermFreeShift (b 0)), internalSetFvar (0 : V),
      internalSetTermFreeShift (internalSetTermFreeShift (b 6))]

private theorem graph_total :
    (expandedSetZFAxioms (Language.SingleSetRelation 4)).toTheory ⊢ ∀¹* (∃¹ graph) := by
  apply expandedSetZF_provable_of_models.{0} _
  intro M _ _ s _ _ _ _ hr
  simp [models_iff, graph, eval_lMap_eq_standard hr, Semiformula.eval_substs]

theorem test_open {R : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) :
    (nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple (openedRuleTuple b)) test =
      internalSetSyntacticFree G := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  let σ : Fin 1 → Fin 8 := ![0]
  have A : (fun i ↦ (.bvar (σ i) : ClosedSemiterm S₄ 8)) = ![#0] := (Matrix.fun_eq_vec_one _)
  have B : (fun i ↦ W (σ i)) = ![internalSetFvar (0 : V)] := (Matrix.fun_eq_vec_one _)
  have h := I.ruleInstance_select W (openedRuleTuple_typed hb) σ (isConstructibleFormula.lMap ι)
  rw [A, B] at h
  apply h.trans
  rw [show I.ruleInstance (quoteNativeTuple ![internalSetFvar (0 : V)])
    (isConstructibleFormula.lMap ι) =
    nativeRuleInstance (quoteNativeTuple ![internalSetFvar (0 : V)]) isConstructibleFormula from
    nativeSetExpansion_ruleInstance_pure _ (fun i ↦ i.down ▸ hR) _ _]
  have ht : IsInternalSetTerm (ω : V) 0 (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩
  have hG := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  apply internalSetSubst_eq_of_agree hG zero_mem_ω zero_mem_ω
    (quoteNativeTuple_mem_function ![internalSetFvar (0 : V)] (fun i ↦
      by simp [mem_internalSetTerms.mpr ht]))
    (internalSetBoundSingletonMap_mem_function ht) internalSetFreeIdentityMap_mem_function
      internalSetFreeShiftMap_mem_function
    (empty_subset _) (empty_subset _) _ (fun _ e ↦ (not_mem_empty e).elim)
  intro i hi
  have hi' : i = (0 : V) := by simpa only [cast_one_def, one_def, mem_singleton_iff] using hi
  subst i
  rw [internalSetBoundSingletonMap_value]
  exact quoteNativeTuple_value ![internalSetFvar (0 : V)] 0

/-- Once the fresh assignment is introduced, the actual child rule is the
recursive premise. Eliminating that witness works in the outer guarded
context and leaves the caller's native side sequent intact. -/
theorem witnesses_transport {R Γ q : V} (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) (hΓ : IsInternalSetSequent Γ)
    (hq : IsInternalSetOpenFormula q)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (innerContext Γ b) (childAt R
      b) (internalSetSyntacticShift q)) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (outerContext Γ)
      (internalSetExs ((nativeSetPredicateExpansion hR).ruleBinder (openedRuleTuple b) (graph ⋏
        child))) q := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  have hW := openedRuleTuple_typed hb
  have hO : IsInternalSetSequent (outerContext Γ) :=
    hΓ.shift.insert ((isInternalSetFormula_quoteSetSemisentence (ω : V)
      isConstructibleFormula).syntacticFree.neg)
  have h := expandedSinglePredicateZF_replay hR graph_total
  have hc := h.weaken (hO.insert (isInternalSetSequent_singleton_iff.mp h.sequent)) (by
    intro x hx; exact mem_insert.mpr (.inl (mem_singleton_iff.mp hx)))
  have he := I.apply_ruleInstance (∃¹ graph) hc (quoteNativeTuple_mem_function W (fun i ↦
    mem_internalSetTerms.mpr (hW i)))
  rw [I.ruleInstance_exs] at he
  rw [I.ruleBinder_and]
  apply InternalSetSignedEquivalenceIn.exs_total_graph (I.ruleBinder_typed hW graph)
    (I.ruleBinder_typed hW child) hq he
  have hRead := open_witness hR b hb
  change internalSetSyntacticFree (I.ruleBinder W (graph ⋏ child)) =
    internalSetAnd (graphAt b) (childAt R b) at hRead
  rw [I.ruleBinder_and] at hRead
  have hF (x y : V) : internalSetSyntacticFree (internalSetAnd x y) =
    internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
    internalSetSubstAt_and zero_mem_ω
  rw [hF] at hRead
  have eqs := kpair_iff.mp (kpair_iff.mp hRead).2
  rw [eqs.1, eqs.2]
  exact ih

/-- Boolean flags only choose the already existing dual quantifier
constructors; the entire witness-handling argument is shared. -/
inductive Kind | all | exs

def Kind.node : Kind → SetSatisfactionNode | .all => .all | .exs => .exs

noncomputable def Kind.quant (k : Kind) (p : V) : V :=
  match k with | .all => internalSetAll p | .exs => internalSetExs p

/-- Native signed disquotation for either quantified *reduct*. The only
recursive comparison is the actual child call, below two fresh binders.
The right side is literal substitution in the original L-relativized code. -/
theorem reduct_transport (k : Kind) {R Γ X n p d f : V}
    (hR : IsInternalSetFormula (∅ : V) (4 : V) R)
    (b : Fin 7 → V) (hb : ∀ i, IsInternalSetTerm (ω : V) 0 (b i)) (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetFormula X (succ n) p)
    (hd : d ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ X)
    (ih : InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) (innerContext Γ b) (childAt R b)
      (internalSetSyntacticShift (internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap d)
        (internalSetOpenedFreeMap f)
        (internalSetRelativize G p)))) :
    InternalSetSignedEquivalenceIn (internalSetZFAxioms : V) Γ
      ((nativeSetPredicateExpansion hR).ruleInstance (quoteNativeTuple b) k.node.rankTaggedReduct)
      (internalSetSubst (ω : V) 0 d f (internalSetRelativize G (k.quant p))) := by
  let I := nativeSetPredicateExpansion hR
  let W := openedRuleTuple b
  have g := isInternalSetFormula_quoteSetSemisentence (∅ : V) isConstructibleFormula
  have go := isInternalSetFormula_quoteSetSemisentence (ω : V) isConstructibleFormula
  have hm := internalSetRelativizedBinderBody_formula g hp hd hf
  have hOpen := internalSetRelativizedBinderBody_open g hp hd hf
  rw [← hOpen] at ih
  have hw := witnesses_transport hR b hb hΓ hm.syntacticFree ih
  have ht := test_open hR b hb
  cases k with
  | all =>
    change InternalSetSignedEquivalenceIn _ _ (I.ruleInstance _
      SetSatisfactionNode.all.rankTaggedReduct) (internalSetSubst _ _ _ _ (internalSetRelativize
        _ (internalSetAll p)))
    rw [all_shape, I.ruleInstance_all, internalSetRelativized_all_subst g hp hd]
    apply InternalSetSignedEquivalenceIn.all (I.ruleBinder_typed hb _)
      (isInternalSetFormula_or_iff.mpr ⟨go.neg, hm⟩) hΓ
    rw [open_all hR b hb, ht]
    have hF (x y : V) : internalSetSyntacticFree (internalSetOr x y) =
      internalSetOr (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
      internalSetSubstAt_or zero_mem_ω
    rw [hF, internalSetSyntacticFree_neg go]
    exact hw.disj_guard go.syntacticFree
  | exs =>
    change InternalSetSignedEquivalenceIn _ _ (I.ruleInstance _
      SetSatisfactionNode.exs.rankTaggedReduct) (internalSetSubst _ _ _ _ (internalSetRelativize
        _ (internalSetExs p)))
    rw [exs_shape, I.ruleInstance_exs, internalSetRelativized_exs_subst g hp hd]
    apply InternalSetSignedEquivalenceIn.exs (I.ruleBinder_typed hb _)
      (isInternalSetFormula_and_iff.mpr ⟨go, hm⟩) hΓ
    rw [open_exs hR b hb, ht]
    have hF (x y : V) : internalSetSyntacticFree (internalSetAnd x y) =
      internalSetAnd (internalSetSyntacticFree x) (internalSetSyntacticFree y) :=
      internalSetSubstAt_and zero_mem_ω
    rw [hF]
    exact hw.conj_guard go.syntacticFree

end RankTaggedBinder
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetConstructiblePrefixStep -/

namespace FFL.FirstOrder.SetTheory
section
open SetSyntaxQuotation
namespace RealizedAssignment

def prefixSeed : Semisentence ℒₛₑₜ 1 := finiteAssignment ⋏ constructibleRange
def prefixStep : Semisentence ℒₛₑₜ 3 :=
  internalSetIntrinsicPrepend.dfn ⋏ projectRuleFormula ![0] constructibleRange

theorem zf_prefixSeed : 𝗭𝗙 ⊢ (∃¹ prefixSeed : Sentence ℒₛₑₜ) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  suffices h : M ⊧/![(∅ : M)] prefixSeed by
    simp only [models_iff, Semiformula.eval_ex]
    exact ⟨∅, h⟩
  simpa [prefixSeed, finiteAssignment, constructibleRange] using
    ⟨0, zero_mem_ω, (IsInternalAssignment.empty _).2⟩

theorem zf_prefixStep : 𝗭𝗙 ⊢ ∀¹* (projectRuleFormula (![0] : Fin 1 → Fin 2) isConstructibleFormula 🡒
    (projectRuleFormula ![1] finiteAssignment 🡒 (projectRuleFormula ![1] constructibleRange 🡒 (∃¹
      prefixStep)))) := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  let : ℒₛₑₜ-predicate[M] IsConstructible via isConstructibleFormula := ⟨fun e ↦
    eval_isConstructibleFormula e Empty.elim⟩
  have hp {n m : ℕ} (σ : Fin n → Fin m) (φ : Semisentence ℒₛₑₜ n) (e : Fin m → M) :
    M ⊧/e (projectRuleFormula σ φ) ↔ M ⊧/(e ∘ σ) φ := Semiformula.eval_substs _ _
  have hc (e : Fin 1 → M) : M ⊧/e constructibleRange ↔ ∀ z ∈ range (e 0), IsConstructible z :=
    by simp [constructibleRange]
  have hf (e : Fin 1 → M) : M ⊧/e finiteAssignment ↔ ∃ k ∈ (ω : M), e 0 ∈ range (e 0) ^ k :=
    by simp [finiteAssignment]
  have hs (e : Fin 3 → M) : M ⊧/e prefixStep ↔
      e 0 = internalSetIntrinsicPrepend (e 1) (e 2) ∧ ∀ z ∈ range (e 0), IsConstructible z :=
        by simp [prefixStep, hp, hc]
  suffices H : ∀ e : Fin 2 → M, IsConstructible (e 0) →
      (∃ k ∈ (ω : M), e 1 ∈ range (e 1) ^ k) → (∀ z ∈ range (e 1), IsConstructible z) →
      ∃ p : M, p = internalSetIntrinsicPrepend (e 0) (e 1) ∧
        ∀ z ∈ range p, IsConstructible z by
    simpa [models_iff, hp, hf, hc, hs] using H
  intro e hw ⟨k, hk, hv⟩ hr
  refine ⟨internalSetIntrinsicPrepend (e 0) (e 1), rfl, fun z hz ↦ ?_⟩
  let A := insert (e 0) (range (e 1))
  have ha : e 0 ∈ A := mem_insert.mpr (.inl rfl)
  have ht : IsInternalAssignment A k (e 1) :=
    ⟨hk, mem_function_of_mem_function_of_subset hv (fun _ h ↦ mem_insert.mpr (.inr h))⟩
  rw [internalSetIntrinsicPrepend_eq ht ha] at hz
  rcases mem_insert.mp (range_subset_of_mem_function (ht.prepend ha).2 z hz) with rfl | h
  · exact hw
  · exact hr _ h

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ctx_shift_at {Γ Δ : V} {m : ℕ} (w : Fin m → V) (hw : ∀ i, IsInternalSetTerm (ω : V) 0 (w i))
    (φ : Semisentence ℒₛₑₜ m) (hΔ : IsInternalSetSequent Δ) (hsub : internalSetShiftSequent Γ ⊆ Δ)
    (h : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt w φ) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt (fun i ↦
      internalSetTermFreeShift (w i)) φ) Δ) := by
  have H := h.shift
  rw [internalSetShiftSequent_insert, shift_at w hw] at H
  exact H.weaken (hΔ.insert (H.sequent.2 _ (by simp))) (by
    intro x hx; rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert.mpr (.inl rfl)
    · exact mem_insert.mpr (.inr (hsub x hx)))

theorem native_prefixStep {Γ w v : V} (hw : IsInternalSetTerm (ω : V) 0 w) (hv :
  IsInternalSetTerm (ω : V) 0 v)
    (hΓ : IsInternalSetSequent Γ)
    (hC : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (internalSetSyntacticSubst w
      (quoteSetSemisentence isConstructibleFormula)) Γ))
    (hF : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v]
      finiteAssignment) Γ))
    (hR : InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![v]
      constructibleRange) Γ)) :
    InternalSetTaitProvable (internalSetZFAxioms : V) (insert (nativeRuleAt ![w,
      v] (∃¹ prefixStep)) Γ) := by
  let W : Fin 2 → V := ![w, v]
  have hW : ∀ j, IsInternalSetTerm (ω : V) 0 (W j) := by
    simpa [W, Fin.forall_fin_succ] using And.intro hw hv
  have H := nativeZFRule_replay _ zf_prefixStep hΓ (quoteInternalAssignment_valid W (fun j ↦
    mem_internalSetTerms.mpr (hW j))).2
  rw [nativeRuleInstance_imp, nativeRuleInstance_imp, nativeRuleInstance_imp] at H
  change InternalSetTaitProvable _ (insert (internalSetImp (nativeRuleAt W (projectRuleFormula _
    _)) (internalSetImp
    (nativeRuleAt W (projectRuleFormula _ _)) (internalSetImp (nativeRuleAt W (projectRuleFormula
      _ _)) _))) _) at H
  rw [nativeRuleAt_project W hW, nativeRuleAt_project W hW, nativeRuleAt_project W hW] at H
  have he0 : W ∘ (![0] : Fin 1 → Fin 2) = ![w] := (Matrix.fun_eq_vec_one _)
  have he1 : W ∘ (![1] : Fin 1 → Fin 2) = ![v] := (Matrix.fun_eq_vec_one _)
  rw [he0, he1] at H
  rw [internalSetSyntacticSubst_eq_quoteAssignment hw] at hC
  exact ((H.modusPonens_context hC).modusPonens_context hF).modusPonens_context hR

end RealizedAssignment

namespace IsConservativeEigenContext
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem shifted_cons {Γ Δ σ n t b : V} (h : IsConservativeEigenContext Γ Δ σ)
    (hn : n ∈ (ω : V)) (ht : IsInternalSetTerm (ω : V) 0 t) (hb : b ∈
      internalSetTerms (ω : V) (0 : V) ^ n) :
    nativeOpenTupleAction (internalSetFreeShiftTuple σ) (internalSetBoundCons n t b) =
      internalSetBoundCons n (internalSetTermFreeShift (nativeOpenTermAction σ t))
        (internalSetFreeShiftTuple (nativeOpenTupleAction σ b)) := by
  have hB := internalSetBoundCons_mem_function hn hb ht
  let hs := internalSetFreeShiftTuple_mem_function h.2.2.1
  have hB' := internalSetFreeShiftTuple_mem_function (h.tuple_typed hb)
  have ht' := (h.term_typed ht).termFreeShift
  apply nativeFunction_eq_of_values (internalSetTermSubstMap_mem_function hB
    (IsInternalAssignment.empty _).2 hs)
    (internalSetBoundCons_mem_function hn hB' ht')
  intro j hj
  rw [tuple_value hB hj]
  rcases mem_ω_eq_zero_or_eq_succ (IsOrdinal.ω.transitive _ (ω_succ_closed hn) _ hj) with rfl |
    ⟨i, _, rfl⟩
  · rw [internalSetBoundCons_zero hn hb ht, internalSetBoundCons_zero hn hB' ht', h.shift_term ht]
  · have hi : i ∈ n := by
      rcases mem_succ_iff.mp hj with eq | lt
      · exact eq ▸ mem_succ_self i
      · exact (IsOrdinal.nat hn).transitive _ lt _ (mem_succ_self i)
    have hm := mem_internalSetTerms.mp (range_subset_of_mem_function hb _ (value_mem_range hb hi))
    rw [internalSetBoundCons_succ hn hb ht hi, internalSetBoundCons_succ hn hB' ht' hi,
      internalSetFreeShiftTuple_value (h.tuple_typed hb) hi, tuple_value hb hi, h.shift_term hm]

end IsConservativeEigenContext
end
end FFL.FirstOrder.SetTheory
