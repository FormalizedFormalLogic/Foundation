module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.Constructible.ConstructibleOver
public import Foundation.FirstOrder.SetTheory.Forcing.BooleanQuotient
public import Foundation.FirstOrder.SetTheory.Forcing.CheckName
public import Foundation.FirstOrder.SetTheory.Forcing.Ordinals
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseZFC

/-!
# Generic Valuations, Truth Lemma, and Boolean Generic Extensions M[G]

Generic interpretation `τ^G`, forcing truth lemma `M[G] ⊧ φ ↔ ⟦φ⟧ ∈ G`, verification
of `ZF`/`ZFC` in `M[G]`, ordinal preservation, and minimality of `M[G]`.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## BooleanGenericValuation -/

namespace FFL.FirstOrder.SetTheory

/-! ### Generic Filter Valuation `vbVal G` and Atomic Equivalences for `M^B`

Given an ambient model `V ⊧ ZF`, a transitive model `M ⊆ V` of `ZF` (not required to be definable
in `V`, nor required to contain all ordinals of `V` — covering both transitive set models and
proper transitive inner models), a complete Boolean algebra `(B, j, m, c, z, o)` inside `M`, and
a filter `G ⊆ B` in `V` (not necessarily in `M`) intersecting every dense subset `D ∈ M` of `B`
(`IsGenericBooleanFilterOn G B j m c z o`), we establish in pure ambient `ZF`:

1. **Ambient valuation map `vbVal G : V → V`** (`x ↦ x^G`): defined by well-founded class
   recursion over `t ∈ domain x` (well-founded via `rank t ∈ rank x`), satisfying:
   - `vbVal_empty`: `vbVal G ∅ = ∅`,
   - `mem_vbVal_iff_of_isFunction`: for any function `x` (in particular every `x ∈ M^B`),
     `y ∈ vbVal G x ↔ ∃ t ∈ domain x, x ‘ t ∈ G ∧ y = vbVal G t`.
2. **Transitive-model absoluteness & generic ultrafilter preservation** (pure `Z` in `V` and `M`):
   - Absoluteness of `IsBooleanAlgebraOn`, `booleanOrder`, `IsDenseBooleanSubset`, and
     `OrdinalPairLT` between `M` and `V`.
   - `IsGenericBooleanFilterOn.isUltrafilter`: every `M`-generic filter `G` on `B` is an
     ultrafilter on `B`.
   - `IsGenericBooleanFilterOn.join_mem_iff`, `meet_mem_iff`, `familyJoin_mem_iff`, and
     `familyMeet_mem_iff`: `G` preserves all joins and meets of sets/families belonging to `M`.
3. **Atomic membership and equality equivalences by pair induction** (pure `ZF`, choice-free):
   - `vbVal_mem_and_eq_iff`, `vbVal_mem_iff_vbMemVal_mem`, `vbVal_eq_iff_vbEqVal_mem`:
     for all `x, y ∈ M^B`,
     `vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G` and
     `vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G`,
     together with their `vbFormulaVal` forms (`vbVal_mem_iff_vbFormulaVal_mem`,
     `vbVal_eq_iff_vbFormulaVal_eq`) and check-name recovery `vbVal_check`:
     `vbVal G (vbCheck o x).val = x.val`. -/

/-! ### Part 1: Ambient Boolean Valuation Map `vbVal G` (Pure Ambient `ZF`) -/

section AmbientValuation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every element of `domain x` has strictly smaller ambient rank than `x`. -/
theorem rank_lt_of_mem_domain {t x : V} (ht : t ∈ domain x) : rank t ∈ rank x := by
  obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
  have ht1 : t ∈ ({t} : V) := by simp
  have ht2 : ({t} : V) ∈ ⟨t, b⟩ₖ := by
    simp only [kpair, pair_eq_doubleton, mem_doubleton_iff, true_or]
  have hOrd := rank_isOrdinal x
  have h1 := rank_lt_of_mem ht1
  have h2 := rank_lt_of_mem ht2
  have h3 := rank_lt_of_mem htb
  exact hOrd.transitive _ h3 _ ((rank_isOrdinal ⟨t, b⟩ₖ).transitive _ h2 _ h1)

/-- The relation `t ∈ domain x` is an internal well-founded, set-like class relation on `V`. -/
theorem domainMem_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x) := by
  constructor
  · intro x _
    exact ⟨domain x, fun y ↦ by simp [relationExtension]⟩
  · intro A _ ⟨x₀, hx₀⟩
    let := rank.definable (V := V)
    obtain ⟨α, hαOrd, ⟨x, hxA, hxRank⟩, hLeast⟩ :=
      exists_least_ordinal_of_exists (fun α : V ↦ ∃ x ∈ A, rank x = α) (by definability)
        ⟨rank x₀, rank_isOrdinal x₀, x₀, hx₀, rfl⟩
    refine ⟨x, hxA, fun y hyA hyDom ↦ ?_⟩
    have hlt : rank y ∈ α := hxRank ▸ rank_lt_of_mem_domain hyDom
    have hSub : α ⊆ rank y := hLeast (rank y) (rank_isOrdinal y) ⟨y, hyA, rfl⟩
    exact mem_irrefl (rank y) (hSub (rank y) hlt)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem vbValTrue_definable : ℒₛₑₜ-predicate[V] (fun _ : V ↦ True) := by
  have hd : ℒₛₑₜ-predicate[V] (fun x : V ↦ x = x) := by definability
  apply hd.of_iff
  intro v
  simp

theorem vbValDomainMem_definable : ℒₛₑₜ-relation[V] (fun t x : V ↦ t ∈ domain x) := by
  definability

/-- Recursion step for `vbVal G`: given `x` and the recursive graph `g` on `domain x`, returns
`{g ‘ t | t ∈ domain x ∧ ∃ b ∈ G, ⟨t, b⟩ₖ ∈ x}`. -/
noncomputable def vbValStep (G x g : V) : V :=
  {y ∈ range g ; ∃ t ∈ domain x, (∃ b ∈ G, ⟨t, b⟩ₖ ∈ x) ∧ ⟨t, y⟩ₖ ∈ g}

@[simp] theorem mem_vbValStep_iff {G x g y : V} :
    y ∈ vbValStep G x g ↔ ∃ t ∈ domain x, (∃ b ∈ G, ⟨t, b⟩ₖ ∈ x) ∧ ⟨t, y⟩ₖ ∈ g := by
  simp only [vbValStep, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨t, ht, hb, hty⟩
    exact ⟨mem_range_of_kpair_mem hty, t, ht, hb, hty⟩

instance vbValStep.definable (G : V) : ℒₛₑₜ-function₂[V] (vbValStep G) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S x g : V ↦
      ∀ y : V, y ∈ S ↔ ∃ t ∈ domain x, (∃ b ∈ G, ⟨t, b⟩ₖ ∈ x) ∧ ⟨t, y⟩ₖ ∈ g) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbValStep G (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_vbValStep_iff]

/-- The ambient Boolean valuation map `vbVal G : V → V` (`x ↦ x^G`), defined by well-founded
class recursion over `t ∈ domain x`. -/
noncomputable def vbVal (G : V) : V → V :=
  classRecursion (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbValStep G) (vbValStep.definable G)

instance vbVal.definable (G : V) : ℒₛₑₜ-function₁[V] (vbVal G) :=
  classRecursion.definable (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbValStep G) (vbValStep.definable G)

/-- Characterization of membership in `vbVal G x` for arbitrary `x : V`. -/
theorem mem_vbVal_iff (G x y : V) :
    y ∈ vbVal G x ↔ ∃ t ∈ domain x, (∃ b ∈ G, ⟨t, b⟩ₖ ∈ x) ∧ y = vbVal G t := by
  have hEq := classRecursion_eq (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbValStep G) (vbValStep.definable G) (x := x) trivial
  change vbVal G x = vbValStep G x (classFunctionRestriction (vbVal G) (vbVal.definable G) _) at hEq
  rw [hEq, mem_vbValStep_iff]
  constructor
  · rintro ⟨t, ht, hb, hty⟩
    obtain ⟨_, hEqy⟩ := kpair_mem_classFunctionRestriction.mp hty
    exact ⟨t, ht, hb, hEqy⟩
  · rintro ⟨t, ht, hb, rfl⟩
    refine ⟨t, ht, hb, kpair_mem_classFunctionRestriction.mpr ⟨?_, rfl⟩⟩
    exact (mem_relationExtensionSet _ _ _ _ _).mpr ⟨trivial, trivial, ht⟩

/-- For any function `x` (in particular any `B`-name `x ∈ M^B`),
`y ∈ vbVal G x ↔ ∃ t ∈ domain x, x ‘ t ∈ G ∧ y = vbVal G t`. -/
theorem mem_vbVal_iff_of_isFunction {G x y : V} (hx : IsFunction x) :
    y ∈ vbVal G x ↔ ∃ t ∈ domain x, x ‘ t ∈ G ∧ y = vbVal G t := by
  let := hx
  rw [mem_vbVal_iff]
  constructor
  · rintro ⟨t, ht, ⟨b, hbG, htb⟩, hEq⟩
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hx.mem_function htb
    exact ⟨t, ht, hVal.symm ▸ hbG, hEq⟩
  · rintro ⟨t, ht, hxtG, hEq⟩
    obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hx.mem_function htb
    exact ⟨t, ht, ⟨b, hVal ▸ hxtG, htb⟩, hEq⟩

/-- The empty name maps to the empty set: `vbVal G ∅ = ∅`. -/
@[simp] theorem vbVal_empty (G : V) : vbVal G (∅ : V) = ∅ := by
  ext y
  rw [mem_vbVal_iff]
  simp only [not_mem_empty, iff_false, not_exists, not_and]
  intro t ht
  obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
  exact False.elim (not_mem_empty htb)

/-- Helper definable subset of `γ ×ˢ γ` collecting rank pairs where the atomic membership or
equality equivalence fails for the packaged rank/valuation graphs `(rF, memF, eqF)` on `S`. -/
noncomputable def vbValBadRankPairs (G γ S rF memF eqF : V) : V :=
  {p ∈ γ ×ˢ γ ;
    ∃ x ∈ S, ∃ y ∈ S,
      rF ‘ x = kpair.π₁ p ∧ rF ‘ y = kpair.π₂ p ∧
      ¬ ((vbVal G x ∈ vbVal G y ↔ memF ‘ ⟨x, y⟩ₖ ∈ G) ∧
         (vbVal G x = vbVal G y ↔ eqF ‘ ⟨x, y⟩ₖ ∈ G))}

@[simp] theorem mem_vbValBadRankPairs_iff {G γ S rF memF eqF p : V} :
    p ∈ vbValBadRankPairs G γ S rF memF eqF ↔
      p ∈ γ ×ˢ γ ∧
      ∃ x ∈ S, ∃ y ∈ S,
        rF ‘ x = kpair.π₁ p ∧ rF ‘ y = kpair.π₂ p ∧
        ¬ ((vbVal G x ∈ vbVal G y ↔ memF ‘ ⟨x, y⟩ₖ ∈ G) ∧
           (vbVal G x = vbVal G y ↔ eqF ‘ ⟨x, y⟩ₖ ∈ G)) := mem_sep_iff

/-- Helper definable subset of `T` where `vbVal G (cF ‘ y) ≠ y`. -/
noncomputable def vbValBadCheckSet (G T cF : V) : V :=
  {y ∈ T ; vbVal G (cF ‘ y) ≠ y}

@[simp] theorem mem_vbValBadCheckSet_iff {G T cF y : V} :
    y ∈ vbValBadCheckSet G T cF ↔ y ∈ T ∧ vbVal G (cF ‘ y) ≠ y := mem_sep_iff

/-- Helper definability lemmas for `M`-internal families used in `vbMemVal` and `vbEqVal`. -/
theorem vbMemTerm_definable (B j m c z x y : V) :
    ℒₛₑₜ-function₁[V] (fun t : V ↦ m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) := by
  let := vbEqVal.definable B j m c z
  definability

theorem vbSubTerm_definable (B j m c z x y : V) :
    ℒₛₑₜ-function₁[V] (fun t : V ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) := by
  let := vbMemVal.definable B j m c z
  definability

theorem vbMemValPair_definable (B j m c z : V) :
    ℒₛₑₜ-function₁[V] (fun p : V ↦ vbMemVal B j m c z (kpair.π₁ p) (kpair.π₂ p)) := by
  let := vbMemVal.definable B j m c z
  definability

theorem vbEqValPair_definable (B j m c z : V) :
    ℒₛₑₜ-function₁[V] (fun p : V ↦ vbEqVal B j m c z (kpair.π₁ p) (kpair.π₂ p)) := by
  let := vbEqVal.definable B j m c z
  definability

end AmbientValuation

/-! ### Part 2: Filter / Ultrafilter Laws and Polymorphic Dense-Set Helpers (Pure `Z`) -/

section FilterLawsAndDenseSets
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

namespace IsBooleanAlgebraOn
variable {B j m c z o F : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem filter_meet_mem_iff (hF : IsBooleanFilterOn F B j m c z o)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    m ‘ ⟨a, b⟩ₖ ∈ F ↔ a ∈ F ∧ b ∈ F := by
  constructor
  · intro hab
    exact ⟨hF.upward hab ha (h.meet_le_left ha hb), hF.upward hab hb (h.meet_le_right ha hb)⟩
  · rintro ⟨haF, hbF⟩
    exact hF.meet_mem haF hbF

theorem ultrafilter_imp_mem_iff (hU : IsBooleanUltrafilterOn F B j m c z o)
    {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    j ‘ ⟨c ‘ a, b⟩ₖ ∈ F ↔ (a ∈ F → b ∈ F) := by
  rw [h.ultrafilter_join_mem_iff hU (h.compl_mem ha) hb, h.ultrafilter_compl_mem_iff hU ha]
  tauto

end IsBooleanAlgebraOn

/-- Helper for `booleanDecideDense` keeping `O = booleanOrder B m c z` abstract for
`definability`. -/
noncomputable def booleanDecideDenseAux (B O c z a : V) : V :=
  {d ∈ B ; d ≠ z ∧ (⟨d, a⟩ₖ ∈ O ∨ ⟨d, c ‘ a⟩ₖ ∈ O)}

/-- Dense set of elements deciding `a`: `{d ∈ B \ {z} | d ≤_B a ∨ d ≤_B c ‘ a}`. -/
noncomputable def booleanDecideDense (B m c z a : V) : V :=
  booleanDecideDenseAux B (booleanOrder B m c z) c z a

@[simp] theorem mem_booleanDecideDense_iff {B m c z a d : V} :
    d ∈ booleanDecideDense B m c z a ↔
      d ∈ B ∧ d ≠ z ∧
      (⟨d, a⟩ₖ ∈ booleanOrder B m c z ∨ ⟨d, c ‘ a⟩ₖ ∈ booleanOrder B m c z) := by
  unfold booleanDecideDense booleanDecideDenseAux
  exact mem_sep_iff

/-- Helper for `booleanJoinDense` keeping `O = booleanOrder B m c z` abstract for `definability`. -/
noncomputable def booleanJoinDenseAux (B O c z S s₀ : V) : V :=
  {d ∈ B ; d ≠ z ∧ (⟨d, c ‘ s₀⟩ₖ ∈ O ∨ ∃ a ∈ S, ⟨d, a⟩ₖ ∈ O)}

/-- Dense set associated to a join `s₀ = ⋁ S`:
`{d ∈ B \ {z} | d ≤_B c ‘ s₀ ∨ ∃ a ∈ S, d ≤_B a}`. -/
noncomputable def booleanJoinDense (B m c z S s₀ : V) : V :=
  booleanJoinDenseAux B (booleanOrder B m c z) c z S s₀

@[simp] theorem mem_booleanJoinDense_iff {B m c z S s₀ d : V} :
    d ∈ booleanJoinDense B m c z S s₀ ↔
      d ∈ B ∧ d ≠ z ∧
      (⟨d, c ‘ s₀⟩ₖ ∈ booleanOrder B m c z ∨ ∃ a ∈ S, ⟨d, a⟩ₖ ∈ booleanOrder B m c z) := by
  unfold booleanJoinDense booleanJoinDenseAux
  exact mem_sep_iff

/-- Helper for `booleanMeetDense` keeping `O = booleanOrder B m c z` abstract for `definability`. -/
noncomputable def booleanMeetDenseAux (B O c z S t₀ : V) : V :=
  {d ∈ B ; d ≠ z ∧ (⟨d, t₀⟩ₖ ∈ O ∨ ∃ a ∈ S, ⟨d, c ‘ a⟩ₖ ∈ O)}

/-- Dense set associated to a meet `t₀ = ⋀ S`:
`{d ∈ B \ {z} | d ≤_B t₀ ∨ ∃ a ∈ S, d ≤_B c ‘ a}`. -/
noncomputable def booleanMeetDense (B m c z S t₀ : V) : V :=
  booleanMeetDenseAux B (booleanOrder B m c z) c z S t₀

@[simp] theorem mem_booleanMeetDense_iff {B m c z S t₀ d : V} :
    d ∈ booleanMeetDense B m c z S t₀ ↔
      d ∈ B ∧ d ≠ z ∧
      (⟨d, t₀⟩ₖ ∈ booleanOrder B m c z ∨ ∃ a ∈ S, ⟨d, c ‘ a⟩ₖ ∈ booleanOrder B m c z) := by
  unfold booleanMeetDense booleanMeetDenseAux
  exact mem_sep_iff

/-- Image of an `I`-indexed definable family `f` inside `B`: `{a ∈ B | ∃ t ∈ I, a = f t}`. -/
noncomputable def booleanFamilySet (B I : V) (f : V → V) (hfDef : ℒₛₑₜ-function₁[V] f) : V :=
  {a ∈ B ; ∃ t ∈ I, a = f t}

@[simp] theorem mem_booleanFamilySet_iff {B I : V} {f : V → V}
    (hfDef : ℒₛₑₜ-function₁[V] f) {a : V} :
    a ∈ booleanFamilySet B I f hfDef ↔ a ∈ B ∧ ∃ t ∈ I, a = f t := by
  unfold booleanFamilySet
  exact mem_sep_iff

theorem IsBooleanAlgebraOn.booleanDecideDense_isDense
    {B j m c z o a : V} (hB : IsBooleanAlgebraOn B j m c z o) (ha : a ∈ B) :
    IsDenseBooleanSubset (booleanDecideDense B m c z a) B m c z := by
  refine ⟨fun d hd ↦ (mem_booleanDecideDense_iff.mp hd).1,
    fun hz ↦ (mem_booleanDecideDense_iff.mp hz).2.1 rfl, fun b hb hbz ↦ ?_⟩
  by_cases hMeet : m ‘ ⟨b, a⟩ₖ = z
  · refine ⟨b, mem_booleanDecideDense_iff.mpr ⟨hb, hbz, Or.inr ?_⟩, hB.order_refl hb⟩
    refine mem_booleanOrder.mpr ⟨hb, hB.compl_mem ha, ?_⟩
    change m ‘ ⟨b, c ‘ (c ‘ a)⟩ₖ = z
    rwa [hB.compl_involutive ha]
  · refine ⟨m ‘ ⟨b, a⟩ₖ, mem_booleanDecideDense_iff.mpr ⟨hB.meet_mem hb ha, hMeet,
      Or.inl (hB.meet_le_right hb ha)⟩, hB.meet_le_left hb ha⟩

theorem IsBooleanAlgebraOn.booleanJoinDense_isDense
    {B j m c z o S s₀ : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hSB : S ⊆ B) (hJoin : IsBooleanJoin B m c z S s₀) :
    IsDenseBooleanSubset (booleanJoinDense B m c z S s₀) B m c z := by
  refine ⟨fun d hd ↦ (mem_booleanJoinDense_iff.mp hd).1,
    fun hz ↦ (mem_booleanJoinDense_iff.mp hz).2.1 rfl, fun b hb hbz ↦ ?_⟩
  by_cases hMeet : m ‘ ⟨b, s₀⟩ₖ = z
  · refine ⟨b, mem_booleanJoinDense_iff.mpr ⟨hb, hbz, Or.inl ?_⟩, hB.order_refl hb⟩
    refine mem_booleanOrder.mpr ⟨hb, hB.compl_mem hJoin.1.1, ?_⟩
    change m ‘ ⟨b, c ‘ (c ‘ s₀)⟩ₖ = z
    rwa [hB.compl_involutive hJoin.1.1]
  · have hEx : ∃ a ∈ S, m ‘ ⟨b, a⟩ₖ ≠ z := by
      by_contra hNone
      push Not at hNone
      have hsLeC : ⟨s₀, c ‘ b⟩ₖ ∈ booleanOrder B m c z := by
        apply hJoin.2 (c ‘ b)
        refine ⟨hB.compl_mem hb, fun a haS ↦ ?_⟩
        have haB := hSB a haS
        refine mem_booleanOrder.mpr ⟨haB, hB.compl_mem hb, ?_⟩
        change m ‘ ⟨a, c ‘ (c ‘ b)⟩ₖ = z
        rw [hB.compl_involutive hb, hB.meet_comm haB hb]
        exact hNone a haS
      have hZero : m ‘ ⟨b, s₀⟩ₖ = z := by
        have hDiff := (mem_booleanOrder.mp hsLeC).2.2
        change m ‘ ⟨s₀, c ‘ (c ‘ b)⟩ₖ = z at hDiff
        rw [hB.compl_involutive hb, hB.meet_comm hJoin.1.1 hb] at hDiff
        exact hDiff
      exact hMeet hZero
    obtain ⟨a, haS, hbaNe⟩ := hEx
    have haB := hSB a haS
    exact ⟨m ‘ ⟨b, a⟩ₖ, mem_booleanJoinDense_iff.mpr ⟨hB.meet_mem hb haB, hbaNe,
      Or.inr ⟨a, haS, hB.meet_le_right hb haB⟩⟩, hB.meet_le_left hb haB⟩

theorem IsBooleanAlgebraOn.booleanMeetDense_isDense
    {B j m c z o S t₀ : V} (hB : IsBooleanAlgebraOn B j m c z o)
    (hSB : S ⊆ B) (hMeet : IsBooleanMeet B m c z S t₀) :
    IsDenseBooleanSubset (booleanMeetDense B m c z S t₀) B m c z := by
  refine ⟨fun d hd ↦ (mem_booleanMeetDense_iff.mp hd).1,
    fun hz ↦ (mem_booleanMeetDense_iff.mp hz).2.1 rfl, fun b hb hbz ↦ ?_⟩
  by_cases hbt : m ‘ ⟨b, t₀⟩ₖ = z
  · have hNotLe : ¬ ⟨b, t₀⟩ₖ ∈ booleanOrder B m c z := by
      intro hLe
      have hEq := (hB.order_iff_meet_eq hb hMeet.1.1).mp hLe
      exact hbz (hEq.symm.trans hbt)
    have hEx : ∃ a ∈ S, ¬ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
      by_contra hLow
      push Not at hLow
      exact hNotLe (hMeet.2 b ⟨hb, hLow⟩)
    obtain ⟨a, haS, hbaNot⟩ := hEx
    have haB := hSB a haS
    have hDiffNe : m ‘ ⟨b, c ‘ a⟩ₖ ≠ z :=
      fun hZero ↦ hbaNot (mem_booleanOrder.mpr ⟨hb, haB, hZero⟩)
    exact ⟨m ‘ ⟨b, c ‘ a⟩ₖ, mem_booleanMeetDense_iff.mpr
      ⟨hB.meet_mem hb (hB.compl_mem haB), hDiffNe,
        Or.inr ⟨a, haS, hB.meet_le_right hb (hB.compl_mem haB)⟩⟩,
      hB.meet_le_left hb (hB.compl_mem haB)⟩
  · exact ⟨m ‘ ⟨b, t₀⟩ₖ, mem_booleanMeetDense_iff.mpr ⟨hB.meet_mem hb hMeet.1.1, hbt,
      Or.inl (hB.meet_le_right hb hMeet.1.1)⟩, hB.meet_le_left hb hMeet.1.1⟩

end FilterLawsAndDenseSets

/-! ### Part 3: Transitive-Model Absoluteness & Generic Filter Preservation -/

section TransitiveBooleanAbsoluteness
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `IsBooleanAlgebraOn` is absolute between a transitive model `M ⊧ Z` and `V`. -/
theorem isBooleanAlgebraOn_subtype_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (B j m c z o : M) :
    IsBooleanAlgebraOn B j m c z o ↔ IsBooleanAlgebraOn B.val j.val m.val c.val z.val o.val := by
  have hjFun : j ∈ B ^ (B ×ˢ B) ↔ j.val ∈ B.val ^ (B.val ×ˢ B.val) := by
    rw [← transitiveSubtype_prod_val hM B B]
    exact mem_function_subtype_iff hM j (B ×ˢ B) B
  have hmFun : m ∈ B ^ (B ×ˢ B) ↔ m.val ∈ B.val ^ (B.val ×ˢ B.val) := by
    rw [← transitiveSubtype_prod_val hM B B]
    exact mem_function_subtype_iff hM m (B ×ˢ B) B
  have hcFun : c ∈ B ^ B ↔ c.val ∈ B.val ^ B.val := mem_function_subtype_iff hM c B B
  have hjVal (a b : M) : (j ‘ ⟨a, b⟩ₖ).val = j.val ‘ ⟨a.val, b.val⟩ₖ := by
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM]
  have hmVal (a b : M) : (m ‘ ⟨a, b⟩ₖ).val = m.val ‘ ⟨a.val, b.val⟩ₖ := by
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM]
  have hcVal (a : M) : (c ‘ a).val = c.val ‘ a.val := value_subtype_val hM c a
  constructor
  · intro h
    refine ⟨hjFun.mp h.1, hmFun.mp h.2.1, hcFun.mp h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun hEq ↦ h.2.2.2.2.2.1 (Subtype.ext hEq), ?_, ?_, ?_⟩
    · intro a ha b hb
      let aM : M := ⟨a, hM B.val B.property a ha⟩
      let bM : M := ⟨b, hM B.val B.property b hb⟩
      obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2.2.2.2.1 aM ha bM hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hjVal] using congrArg Subtype.val h1
      · simpa only [hmVal] using congrArg Subtype.val h2
      · simpa only [hjVal, hmVal] using congrArg Subtype.val h3
      · simpa only [hjVal, hmVal] using congrArg Subtype.val h4
    · intro a ha b hb d hd
      let aM : M := ⟨a, hM B.val B.property a ha⟩
      let bM : M := ⟨b, hM B.val B.property b hb⟩
      let dM : M := ⟨d, hM B.val B.property d hd⟩
      obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2.2.2.2.2.1 aM ha bM hb dM hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hjVal] using congrArg Subtype.val h1
      · simpa only [hmVal] using congrArg Subtype.val h2
      · simpa only [hjVal, hmVal] using congrArg Subtype.val h3
      · simpa only [hjVal, hmVal] using congrArg Subtype.val h4
    · intro a ha
      let aM : M := ⟨a, hM B.val B.property a ha⟩
      obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 aM ha
      exact ⟨by simpa only [hjVal, hcVal] using congrArg Subtype.val h1,
        by simpa only [hmVal, hcVal] using congrArg Subtype.val h2⟩
  · intro h
    refine ⟨hjFun.mpr h.1, hmFun.mpr h.2.1, hcFun.mpr h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      fun hEq ↦ h.2.2.2.2.2.1 (congrArg Subtype.val hEq), ?_, ?_, ?_⟩
    · intro a ha b hb
      obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2.2.2.2.1 a.val ha b.val hb
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
      · simpa only [hjVal] using h1
      · simpa only [hmVal] using h2
      · simpa only [hjVal, hmVal] using h3
      · simpa only [hjVal, hmVal] using h4
    · intro a ha b hb d hd
      obtain ⟨h1, h2, h3, h4⟩ := h.2.2.2.2.2.2.2.1 a.val ha b.val hb d.val hd
      refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
      · simpa only [hjVal] using h1
      · simpa only [hmVal] using h2
      · simpa only [hjVal, hmVal] using h3
      · simpa only [hjVal, hmVal] using h4
    · intro a ha
      obtain ⟨h1, h2⟩ := h.2.2.2.2.2.2.2.2 a.val ha
      exact ⟨Subtype.ext (by simpa only [hjVal, hcVal] using h1),
        Subtype.ext (by simpa only [hmVal, hcVal] using h2)⟩

/-- `booleanDifference` is absolute for transitive models `M ⊧ Z`. -/
theorem booleanDifference_subtype_val
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (m c a b : M) :
    (booleanDifference m c a b).val = booleanDifference m.val c.val a.val b.val := by
  unfold booleanDifference
  rw [value_subtype_val hM, transitiveSubtype_kpair_val hM, value_subtype_val hM]

/-- `booleanOrder` is absolute for transitive models `M ⊧ Z`. -/
theorem booleanOrder_subtype_val
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (B m c z : M) :
    (booleanOrder B m c z).val = booleanOrder B.val m.val c.val z.val := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    let pM : M := ⟨p, hM _ (booleanOrder B m c z).property p hp⟩
    obtain ⟨a, ha, b, hb, hpEq⟩ :=
      mem_prod_iff.mp (sep_subset pM (show pM ∈ booleanOrder B m c z from hp))
    have hOrd := mem_booleanOrder.mp (hpEq ▸ (show pM ∈ booleanOrder B m c z from hp))
    have hpVal : p = ⟨a.val, b.val⟩ₖ :=
      (congrArg Subtype.val hpEq).trans (transitiveSubtype_kpair_val hM a b)
    rw [hpVal, mem_booleanOrder]
    refine ⟨ha, hb, ?_⟩
    simpa only [booleanDifference_subtype_val hM] using congrArg Subtype.val hOrd.2.2
  · intro hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
    have hDiff := (mem_booleanOrder.mp hp).2.2
    let aM : M := ⟨a, hM B.val B.property a ha⟩
    let bM : M := ⟨b, hM B.val B.property b hb⟩
    have hMem : (⟨aM, bM⟩ₖ : M) ∈ booleanOrder B m c z := by
      refine mem_booleanOrder.mpr ⟨ha, hb, Subtype.ext ?_⟩
      simpa only [booleanDifference_subtype_val hM] using hDiff
    exact (transitiveSubtype_kpair_val hM aM bM) ▸ hMem

theorem mem_booleanOrder_subtype_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (B m c z a b : M) :
    ⟨a, b⟩ₖ ∈ booleanOrder B m c z ↔ ⟨a.val, b.val⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
  rw [← booleanOrder_subtype_val hM B m c z, ← transitiveSubtype_kpair_val hM a b]
  rfl

/-- `IsDenseBooleanSubset` is absolute for transitive models `M ⊧ Z`. -/
theorem isDenseBooleanSubset_subtype_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (D B m c z : M) :
    IsDenseBooleanSubset D B m c z ↔ IsDenseBooleanSubset D.val B.val m.val c.val z.val := by
  simp only [IsDenseBooleanSubset, subset_subtype_iff hM]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h b hb hbz
    let bM : M := ⟨b, hM B.val B.property b hb⟩
    obtain ⟨d, hdD, hdb⟩ := h bM hb (fun hEq ↦ hbz (congrArg Subtype.val hEq))
    exact ⟨d.val, hdD, (mem_booleanOrder_subtype_iff hM B m c z d bM).mp hdb⟩
  · intro h b hb hbz
    obtain ⟨d, hdD, hdb⟩ := h b.val hb (fun hEq ↦ hbz (Subtype.ext hEq))
    let dM : M := ⟨d, hM D.val D.property d hdD⟩
    exact ⟨dM, hdD, (mem_booleanOrder_subtype_iff hM B m c z dM b).mpr hdb⟩

/-- `OrdinalPairLT` on ordinal pairs is absolute for transitive models `M ⊧ Z`. -/
theorem ordinalPairLT_kpair_subtype_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) {α₁ β₁ α₂ β₂ : M}
    (hα₁ : IsOrdinal α₁) (hβ₁ : IsOrdinal β₁)
    (hα₂ : IsOrdinal α₂) (hβ₂ : IsOrdinal β₂) :
    OrdinalPairLT ⟨α₁, β₁⟩ₖ ⟨α₂, β₂⟩ₖ ↔
      OrdinalPairLT ⟨α₁.val, β₁.val⟩ₖ ⟨α₂.val, β₂.val⟩ₖ := by
  have hα₁V := (isOrdinal_subtype_iff hM α₁).mp hα₁
  have hβ₁V := (isOrdinal_subtype_iff hM β₁).mp hβ₁
  have hα₂V := (isOrdinal_subtype_iff hM α₂).mp hα₂
  have hβ₂V := (isOrdinal_subtype_iff hM β₂).mp hβ₂
  rw [ordinalPairLT_kpair_iff hα₁ hβ₁ hα₂ hβ₂, ordinalPairLT_kpair_iff hα₁V hβ₁V hα₂V hβ₂V]
  unfold OrdinalLex3 OrdinalLex2 ordinalMax
  have hU1 : (α₁ ∪ β₁).val = α₁.val ∪ β₁.val := transitiveSubtype_union_val hM α₁ β₁
  have hU2 : (α₂ ∪ β₂).val = α₂.val ∪ β₂.val := transitiveSubtype_union_val hM α₂ β₂
  have hMemU : α₁ ∪ β₁ ∈ α₂ ∪ β₂ ↔ α₁.val ∪ β₁.val ∈ α₂.val ∪ β₂.val := by
    change (α₁ ∪ β₁).val ∈ (α₂ ∪ β₂).val ↔ _; rw [hU1, hU2]
  have hEqU : α₁ ∪ β₁ = α₂ ∪ β₂ ↔ α₁.val ∪ β₁.val = α₂.val ∪ β₂.val := by
    rw [← Subtype.val_injective.eq_iff, hU1, hU2]
  have hEqα : α₁ = α₂ ↔ α₁.val = α₂.val := Subtype.val_injective.eq_iff.symm
  exact or_congr hMemU (and_congr hEqU (or_congr Iff.rfl (and_congr hEqα Iff.rfl)))

/-- `G` (a set in ambient `V`, not necessarily in `M`) is an `M`-generic filter on the internal
Boolean algebra `(B, j, m, c, z, o)` of `M`: it is a proper filter on `B.val` intersecting every
dense subset `D ∈ M` of `B`. -/
def IsGenericBooleanFilterOn (G : V) (B j m c z o : M) : Prop :=
  IsBooleanFilterOn G B.val j.val m.val c.val z.val o.val ∧
    ∀ D : M, IsDenseBooleanSubset D B m c z → ∃ d : V, d ∈ G ∧ d ∈ D.val

namespace IsGenericBooleanFilterOn

/-- Every `M`-generic filter on `B` is an ultrafilter on `B`. -/
theorem isUltrafilter (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    IsBooleanUltrafilterOn G B.val j.val m.val c.val z.val o.val := by
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  refine ⟨hGen.1, fun a ha ↦ ?_⟩
  let aM : M := ⟨a, hM B.val B.property a ha⟩
  let D : M := booleanDecideDense B m c z aM
  obtain ⟨d, hdG, hdD⟩ := hGen.2 D (hB.booleanDecideDense_isDense ha)
  let dM : M := ⟨d, hM D.val D.property d hdD⟩
  obtain ⟨_, _, hda | hdc⟩ := mem_booleanDecideDense_iff.mp (show dM ∈ D from hdD)
  · left
    exact hGen.1.upward hdG ha ((mem_booleanOrder_subtype_iff hM B m c z dM aM).mp hda)
  · right
    have hdcV : ⟨d, c.val ‘ a⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
      simpa only [value_subtype_val hM c aM] using
        (mem_booleanOrder_subtype_iff hM B m c z dM (c ‘ aM)).mp hdc
    exact hGen.1.upward hdG (hBV.compl_mem ha) hdcV

/-- `M`-complete join preservation: for any set `S ∈ M` with `S ⊆ B` and join `s₀` in `M`,
`s₀ ∈ G ↔ ∃ a ∈ S, a ∈ G`. -/
theorem join_mem_iff (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o S s₀ : M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (hSB : S ⊆ B) (hJoin : IsBooleanJoin B m c z S s₀) :
    s₀.val ∈ G ↔ ∃ a : M, a ∈ S ∧ a.val ∈ G := by
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  constructor
  · intro hs₀G
    let D : M := booleanJoinDense B m c z S s₀
    obtain ⟨d, hdG, hdD⟩ := hGen.2 D (hB.booleanJoinDense_isDense hSB hJoin)
    let dM : M := ⟨d, hM D.val D.property d hdD⟩
    obtain ⟨_, _, hdC | ⟨a, haS, hda⟩⟩ := mem_booleanJoinDense_iff.mp (show dM ∈ D from hdD)
    · exfalso
      have hdCV : ⟨d, c.val ‘ s₀.val⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
        simpa only [value_subtype_val hM c s₀] using
          (mem_booleanOrder_subtype_iff hM B m c z dM (c ‘ s₀)).mp hdC
      have hcG : c.val ‘ s₀.val ∈ G := hGen.1.upward hdG (hBV.compl_mem hJoin.1.1) hdCV
      exact hBV.filter_complement_not_mem hGen.1 hs₀G hcG
    · exact ⟨a, haS, hGen.1.upward hdG (hSB a haS)
        ((mem_booleanOrder_subtype_iff hM B m c z dM a).mp hda)⟩
  · rintro ⟨a, haS, haG⟩
    exact hGen.1.upward haG hJoin.1.1
      ((mem_booleanOrder_subtype_iff hM B m c z a s₀).mp (hJoin.1.2 a haS))

/-- `M`-complete meet preservation: for any set `S ∈ M` with `S ⊆ B` and meet `t₀` in `M`,
`t₀ ∈ G ↔ ∀ a ∈ S, a ∈ G`. -/
theorem meet_mem_iff (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o S t₀ : M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (hSB : S ⊆ B) (hMeet : IsBooleanMeet B m c z S t₀) :
    t₀.val ∈ G ↔ ∀ a : M, a ∈ S → a.val ∈ G := by
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  have hU := hGen.isUltrafilter hM hB
  constructor
  · intro ht₀G a haS
    exact hGen.1.upward ht₀G (hSB a haS)
      ((mem_booleanOrder_subtype_iff hM B m c z t₀ a).mp (hMeet.1.2 a haS))
  · intro hAll
    by_contra ht₀Not
    have hct₀G : c.val ‘ t₀.val ∈ G := (hBV.ultrafilter_compl_mem_iff hU hMeet.1.1).mpr ht₀Not
    let D : M := booleanMeetDense B m c z S t₀
    obtain ⟨d, hdG, hdD⟩ := hGen.2 D (hB.booleanMeetDense_isDense hSB hMeet)
    let dM : M := ⟨d, hM D.val D.property d hdD⟩
    obtain ⟨_, _, hdt | ⟨a, haS, hdca⟩⟩ := mem_booleanMeetDense_iff.mp (show dM ∈ D from hdD)
    · exact hBV.filter_complement_not_mem hGen.1
        (hGen.1.upward hdG hMeet.1.1 ((mem_booleanOrder_subtype_iff hM B m c z dM t₀).mp hdt)) hct₀G
    · have hdcaV : ⟨d, c.val ‘ a.val⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
        simpa only [value_subtype_val hM c a] using
          (mem_booleanOrder_subtype_iff hM B m c z dM (c ‘ a)).mp hdca
      exact hBV.filter_complement_not_mem hGen.1 (hAll a haS)
        (hGen.1.upward hdG (hBV.compl_mem (hSB a haS)) hdcaV)

/-- `M`-complete family-join preservation for any `M`-definable family `f : M → M` on `I ∈ M`. -/
theorem familyJoin_mem_iff (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o I b : M} {f : M → M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (hfDef : ℒₛₑₜ-function₁[M] f) (hfB : ∀ t ∈ I, f t ∈ B)
    (hJoin : IsBooleanFamilyJoin B m c z I f b) :
    b.val ∈ G ↔ ∃ t : M, t ∈ I ∧ (f t).val ∈ G := by
  let S : M := booleanFamilySet B I f hfDef
  have hSsub : S ⊆ B := fun a ha ↦ ((mem_booleanFamilySet_iff hfDef).mp ha).1
  have hSJoin : IsBooleanJoin B m c z S b := by
    refine ⟨⟨hJoin.1, fun a haS ↦ ?_⟩, fun d hd ↦ hJoin.2.2 d hd.1 fun t ht ↦ ?_⟩
    · obtain ⟨_, t, ht, rfl⟩ := (mem_booleanFamilySet_iff hfDef).mp haS
      exact hJoin.2.1 t ht
    · exact hd.2 (f t) ((mem_booleanFamilySet_iff hfDef).mpr ⟨hfB t ht, t, ht, rfl⟩)
  rw [hGen.join_mem_iff hM hB hSsub hSJoin]
  constructor
  · rintro ⟨a, haS, haG⟩
    obtain ⟨_, t, ht, rfl⟩ := (mem_booleanFamilySet_iff hfDef).mp haS
    exact ⟨t, ht, haG⟩
  · rintro ⟨t, ht, hftG⟩
    exact ⟨f t, (mem_booleanFamilySet_iff hfDef).mpr ⟨hfB t ht, t, ht, rfl⟩, hftG⟩

/-- `M`-complete family-meet preservation for any `M`-definable family `f : M → M` on `I ∈ M`. -/
theorem familyMeet_mem_iff (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o I b : M} {f : M → M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (hfDef : ℒₛₑₜ-function₁[M] f) (hfB : ∀ t ∈ I, f t ∈ B)
    (hMeet : IsBooleanFamilyMeet B m c z I f b) :
    b.val ∈ G ↔ ∀ t : M, t ∈ I → (f t).val ∈ G := by
  let S : M := booleanFamilySet B I f hfDef
  have hSsub : S ⊆ B := fun a ha ↦ ((mem_booleanFamilySet_iff hfDef).mp ha).1
  have hSMeet : IsBooleanMeet B m c z S b := by
    refine ⟨⟨hMeet.1, fun a haS ↦ ?_⟩, fun d hd ↦ hMeet.2.2 d hd.1 fun t ht ↦ ?_⟩
    · obtain ⟨_, t, ht, rfl⟩ := (mem_booleanFamilySet_iff hfDef).mp haS
      exact hMeet.2.1 t ht
    · exact hd.2 (f t) ((mem_booleanFamilySet_iff hfDef).mpr ⟨hfB t ht, t, ht, rfl⟩)
  rw [hGen.meet_mem_iff hM hB hSsub hSMeet]
  constructor
  · intro hAll t ht
    exact hAll (f t) ((mem_booleanFamilySet_iff hfDef).mpr ⟨hfB t ht, t, ht, rfl⟩)
  · intro hAll a haS
    obtain ⟨_, t, ht, rfl⟩ := (mem_booleanFamilySet_iff hfDef).mp haS
    exact hAll t ht

end IsGenericBooleanFilterOn
end TransitiveBooleanAbsoluteness

/-! ### Part 4: Atomic Membership and Equality Equivalences by Pair Induction (Pure `ZF`) -/

section GenericAtomicEquivalence
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Induction step for the atomic membership and equality equivalences at a pair `(x, y)` in `M^B`,
given the induction hypothesis for strictly earlier `OrdinalPairLT` pairs `(x, t)`, `(t, y)`, and
`(s, x)`. -/
theorem vbVal_mem_and_eq_iff_step
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o x y : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (ihEq : ∀ t : M, t ∈ domain y →
      (vbVal G x.val = vbVal G t.val ↔ (vbEqVal B j m c z x t).val ∈ G))
    (ihMemL : ∀ t : M, t ∈ domain x →
      (vbVal G t.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z t y).val ∈ G))
    (ihMemR : ∀ s : M, s ∈ domain y →
      (vbVal G s.val ∈ vbVal G x.val ↔ (vbMemVal B j m c z s x).val ∈ G)) :
    (vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G) ∧
    (vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G) := by
  have hB := hComp.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  have hU := hGen.isUltrafilter hM hB
  have hxFunV : IsFunction x.val :=
    (isFunction_subtype_iff hM x).mp (isFunction_of_inBooleanUniverse hx)
  have hyFunV : IsFunction y.val :=
    (isFunction_subtype_iff hM y).mp (isFunction_of_inBooleanUniverse hy)
  have hMemEquiv : vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G := by
    have hfB : ∀ t ∈ domain y, m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ ∈ B := fun t ht ↦
      hB.meet_mem (vbEqVal_mem hComp hx (inBooleanUniverse_of_mem_domain hy ht))
        (vbVal_mem_carrier hy ht)
    rw [hGen.familyJoin_mem_iff hM hB (vbMemTerm_definable B j m c z x y) hfB
      (vbMemVal_isFamilyJoin hComp hx hy)]
    rw [mem_vbVal_iff_of_isFunction hyFunV]
    constructor
    · rintro ⟨t, htDomV, hytG, hEq⟩
      have htDom : t ∈ (domain y).val := (domain_subtype_val hM y).symm ▸ htDomV
      let tM : M := ⟨t, hM _ (domain y).property t htDom⟩
      have hEqG : (vbEqVal B j m c z x tM).val ∈ G := (ihEq tM htDom).mp hEq
      have hytMG : (y ‘ tM).val ∈ G := (value_subtype_val hM y tM).symm ▸ hytG
      refine ⟨tM, htDom, ?_⟩
      rw [value_subtype_val hM, transitiveSubtype_kpair_val hM]
      exact hGen.1.meet_mem hEqG hytMG
    · rintro ⟨tM, htDom, hMeetG⟩
      rw [value_subtype_val hM, transitiveSubtype_kpair_val hM] at hMeetG
      have htV := inBooleanUniverse_of_mem_domain hy htDom
      have hEqB : vbEqVal B j m c z x tM ∈ B := vbEqVal_mem hComp hx htV
      have hytB : y ‘ tM ∈ B := vbVal_mem_carrier hy htDom
      obtain ⟨hEqG, hytMG⟩ := (hBV.filter_meet_mem_iff hGen.1 hEqB hytB).mp hMeetG
      refine ⟨tM.val, (domain_subtype_val hM y) ▸ htDom,
        (value_subtype_val hM y tM) ▸ hytMG, (ihEq tM htDom).mpr hEqG⟩
  have hEqEquiv : vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G := by
    obtain ⟨hSub1, hSub2, hEqSpec⟩ := vbEqVal_spec hComp hx hy
    have hf1B : ∀ t ∈ domain x, j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ ∈ B := fun t ht ↦
      hB.join_mem (hB.compl_mem (vbVal_mem_carrier hx ht))
        (vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hx ht) hy)
    have hf2B : ∀ s ∈ domain y, j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ ∈ B := fun s hs ↦
      hB.join_mem (hB.compl_mem (vbVal_mem_carrier hy hs))
        (vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hy hs) hx)
    have hSub1Iff : (vbSubVal B j m c z x y).val ∈ G ↔ vbVal G x.val ⊆ vbVal G y.val := by
      rw [hGen.familyMeet_mem_iff hM hB (vbSubTerm_definable B j m c z x y) hf1B hSub1]
      constructor
      · intro hAll w hw
        obtain ⟨t, htDomV, hxtG, rfl⟩ := (mem_vbVal_iff_of_isFunction hxFunV).mp hw
        have htDom : t ∈ (domain x).val := (domain_subtype_val hM x).symm ▸ htDomV
        let tM : M := ⟨t, hM _ (domain x).property t htDom⟩
        have hImp := hAll tM htDom
        rw [value_subtype_val hM, transitiveSubtype_kpair_val hM, value_subtype_val hM] at hImp
        have hxtB : x ‘ tM ∈ B := vbVal_mem_carrier hx htDom
        have hMemB : vbMemVal B j m c z tM y ∈ B :=
          vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hx htDom) hy
        have hMemG := (hBV.ultrafilter_imp_mem_iff hU hxtB hMemB).mp hImp
          ((value_subtype_val hM x tM).symm ▸ hxtG)
        exact (ihMemL tM htDom).mpr hMemG
      · intro hSub tM htDom
        rw [value_subtype_val hM, transitiveSubtype_kpair_val hM, value_subtype_val hM]
        have hxtB : x ‘ tM ∈ B := vbVal_mem_carrier hx htDom
        have hMemB : vbMemVal B j m c z tM y ∈ B :=
          vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hx htDom) hy
        apply (hBV.ultrafilter_imp_mem_iff hU hxtB hMemB).mpr
        intro hxtG
        have htInX : vbVal G tM.val ∈ vbVal G x.val :=
          (mem_vbVal_iff_of_isFunction hxFunV).mpr
            ⟨tM.val, (domain_subtype_val hM x) ▸ htDom, (value_subtype_val hM x tM) ▸ hxtG, rfl⟩
        exact (ihMemL tM htDom).mp (hSub _ htInX)
    have hSub2Iff : (vbSubVal B j m c z y x).val ∈ G ↔ vbVal G y.val ⊆ vbVal G x.val := by
      rw [hGen.familyMeet_mem_iff hM hB (vbSubTerm_definable B j m c z y x) hf2B hSub2]
      constructor
      · intro hAll w hw
        obtain ⟨s, hsDomV, hysG, rfl⟩ := (mem_vbVal_iff_of_isFunction hyFunV).mp hw
        have hsDom : s ∈ (domain y).val := (domain_subtype_val hM y).symm ▸ hsDomV
        let sM : M := ⟨s, hM _ (domain y).property s hsDom⟩
        have hImp := hAll sM hsDom
        rw [value_subtype_val hM, transitiveSubtype_kpair_val hM, value_subtype_val hM] at hImp
        have hysB : y ‘ sM ∈ B := vbVal_mem_carrier hy hsDom
        have hMemB : vbMemVal B j m c z sM x ∈ B :=
          vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hy hsDom) hx
        have hMemG := (hBV.ultrafilter_imp_mem_iff hU hysB hMemB).mp hImp
          ((value_subtype_val hM y sM).symm ▸ hysG)
        exact (ihMemR sM hsDom).mpr hMemG
      · intro hSub sM hsDom
        rw [value_subtype_val hM, transitiveSubtype_kpair_val hM, value_subtype_val hM]
        have hysB : y ‘ sM ∈ B := vbVal_mem_carrier hy hsDom
        have hMemB : vbMemVal B j m c z sM x ∈ B :=
          vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hy hsDom) hx
        apply (hBV.ultrafilter_imp_mem_iff hU hysB hMemB).mpr
        intro hysG
        have hsInY : vbVal G sM.val ∈ vbVal G y.val :=
          (mem_vbVal_iff_of_isFunction hyFunV).mpr
            ⟨sM.val, (domain_subtype_val hM y) ▸ hsDom, (value_subtype_val hM y sM) ▸ hysG, rfl⟩
        exact (ihMemR sM hsDom).mp (hSub _ hsInY)
    have hSub1B : vbSubVal B j m c z x y ∈ B := vbSubVal_mem hComp hx hy
    have hSub2B : vbSubVal B j m c z y x ∈ B := vbSubVal_mem hComp hy hx
    rw [hEqSpec, value_subtype_val hM, transitiveSubtype_kpair_val hM,
      hBV.filter_meet_mem_iff hGen.1 hSub1B hSub2B,
      hSub1Iff, hSub2Iff]
    exact ⟨fun hEq ↦ ⟨hEq ▸ subset_refl _, hEq ▸ subset_refl _⟩,
      fun ⟨h1, h2⟩ ↦ subset_antisymm h1 h2⟩
  exact ⟨hMemEquiv, hEqEquiv⟩

/-- **Fundamental atomic theorem for generic Boolean valuations (pure `ZF`)**:
for any transitive model `M ⊧ ZF` inside `V ⊧ ZF`, complete Boolean algebra `B ∈ M`, and
`M`-generic filter `G ⊆ B` in `V`, for all `x, y ∈ M^B`:
1. `vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G`,
2. `vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G`. -/
theorem vbVal_mem_and_eq_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {x₀ y₀ : M} (hx₀ : InBooleanUniverse B x₀) (hy₀ : InBooleanUniverse B y₀) :
    (vbVal G x₀.val ∈ vbVal G y₀.val ↔ (vbMemVal B j m c z x₀ y₀).val ∈ G) ∧
    (vbVal G x₀.val = vbVal G y₀.val ↔ (vbEqVal B j m c z x₀ y₀).val ∈ G) := by
  -- Capture all names up to `γ₀ = succ (max (vbRank x₀) (vbRank y₀))` in a single set `S₀ ∈ M`.
  let α₀ : M := vbRank B x₀
  let β₀ : M := vbRank B y₀
  have hα₀ : IsOrdinal α₀ := vbRank_isOrdinal B x₀
  have hβ₀ : IsOrdinal β₀ := vbRank_isOrdinal B y₀
  let μ₀ : M := ordinalMax α₀ β₀
  have hμ₀ : IsOrdinal μ₀ := ordinalMax_isOrdinal hα₀ hβ₀
  let γ₀ : M := succ μ₀
  have hγ₀ : IsOrdinal γ₀ := IsOrdinal.succ (α := μ₀)
  let S₀ : M := vbStage B γ₀
  have hMemS₀ (zM : M) (hz : InBooleanUniverse B zM) (hzLt : vbRank B zM ∈ γ₀) : zM ∈ S₀ := by
    let : IsOrdinal (vbRank B zM) := vbRank_isOrdinal B zM
    let : IsOrdinal γ₀ := hγ₀
    have hSuccSub : succ (vbRank B zM) ⊆ γ₀ := fun z hz ↦
      (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hzLt) (hγ₀.toIsTransitive.transitive _ hzLt z)
    exact vbStage_mono B (IsOrdinal.succ (α := vbRank B zM)) hγ₀ hSuccSub zM
      (mem_vbStage_succ_vbRank hz)
  have hInVBofS₀ (zM : M) (hzS : zM ∈ S₀) : InBooleanUniverse B zM := ⟨γ₀, hγ₀, hzS⟩
  have hRankLtOfS₀ (zM : M) (hzS : zM ∈ S₀) : vbRank B zM ∈ γ₀ :=
    vbRank_lt_of_mem_stage hγ₀ hzS
  have hDomInS₀ (zM tM : M) (hzS : zM ∈ S₀) (ht : tM ∈ domain zM) : tM ∈ S₀ :=
    hMemS₀ tM (inBooleanUniverse_of_mem_domain (hInVBofS₀ zM hzS) ht)
      (hγ₀.transitive _ (hRankLtOfS₀ zM hzS) _ (vbRank_lt_of_mem_domain (hInVBofS₀ zM hzS) ht))
  have hx₀Lt : α₀ ∈ γ₀ := by
    have hSub : α₀ ⊆ μ₀ := fun u hu ↦ mem_union_iff.mpr (Or.inl hu)
    let : IsOrdinal α₀ := hα₀
    let : IsOrdinal μ₀ := hμ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hlt
    · exact mem_succ_iff.mpr (Or.inl hEq)
    · exact mem_succ_iff.mpr (Or.inr hlt)
  have hy₀Lt : β₀ ∈ γ₀ := by
    have hSub : β₀ ⊆ μ₀ := fun u hu ↦ mem_union_iff.mpr (Or.inr hu)
    let : IsOrdinal β₀ := hβ₀
    let : IsOrdinal μ₀ := hμ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hlt
    · exact mem_succ_iff.mpr (Or.inl hEq)
    · exact mem_succ_iff.mpr (Or.inr hlt)
  have hx₀S : x₀ ∈ S₀ := hMemS₀ x₀ hx₀ hx₀Lt
  have hy₀S : y₀ ∈ S₀ := hMemS₀ y₀ hy₀ hy₀Lt
  -- Package `vbRank`, `vbMemVal`, `vbEqVal` on `S₀` as set-sized functions in `M`.
  let rM : M := classFunctionRestriction (vbRank B) (vbRank.definable B) S₀
  let memM : M := classFunctionRestriction
    (fun p : M ↦ vbMemVal B j m c z (kpair.π₁ p) (kpair.π₂ p))
    (vbMemValPair_definable B j m c z) (S₀ ×ˢ S₀)
  let eqM : M := classFunctionRestriction
    (fun p : M ↦ vbEqVal B j m c z (kpair.π₁ p) (kpair.π₂ p))
    (vbEqValPair_definable B j m c z) (S₀ ×ˢ S₀)
  have hrVal (zM : M) (hzS : zM ∈ S₀) : rM.val ‘ zM.val = (vbRank B zM).val := by
    rw [← value_subtype_val hM rM zM]
    congr 1
    let := classFunctionRestriction.isFunction (vbRank B) (vbRank.definable B) S₀
    exact value_eq_of_kpair_mem (IsFunction.mem_function rM)
      (kpair_mem_classFunctionRestriction.mpr ⟨hzS, rfl⟩)
  have hmemVal (u v : M) (hu : u ∈ S₀) (hv : v ∈ S₀) :
      memM.val ‘ ⟨u.val, v.val⟩ₖ = (vbMemVal B j m c z u v).val := by
    rw [← transitiveSubtype_kpair_val hM u v, ← value_subtype_val hM memM ⟨u, v⟩ₖ]
    congr 1
    let := classFunctionRestriction.isFunction
      (fun p : M ↦ vbMemVal B j m c z (kpair.π₁ p) (kpair.π₂ p))
      (vbMemValPair_definable B j m c z) (S₀ ×ˢ S₀)
    have hVal : memM ‘ ⟨u, v⟩ₖ = vbMemVal B j m c z (kpair.π₁ ⟨u, v⟩ₖ) (kpair.π₂ ⟨u, v⟩ₖ) :=
      value_eq_of_kpair_mem (IsFunction.mem_function memM)
        (kpair_mem_classFunctionRestriction.mpr ⟨kpair_mem_iff.mpr ⟨hu, hv⟩, rfl⟩)
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hVal
  have heqVal (u v : M) (hu : u ∈ S₀) (hv : v ∈ S₀) :
      eqM.val ‘ ⟨u.val, v.val⟩ₖ = (vbEqVal B j m c z u v).val := by
    rw [← transitiveSubtype_kpair_val hM u v, ← value_subtype_val hM eqM ⟨u, v⟩ₖ]
    congr 1
    let := classFunctionRestriction.isFunction
      (fun p : M ↦ vbEqVal B j m c z (kpair.π₁ p) (kpair.π₂ p))
      (vbEqValPair_definable B j m c z) (S₀ ×ˢ S₀)
    have hVal : eqM ‘ ⟨u, v⟩ₖ = vbEqVal B j m c z (kpair.π₁ ⟨u, v⟩ₖ) (kpair.π₂ ⟨u, v⟩ₖ) :=
      value_eq_of_kpair_mem (IsFunction.mem_function eqM)
        (kpair_mem_classFunctionRestriction.mpr ⟨kpair_mem_iff.mpr ⟨hu, hv⟩, rfl⟩)
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hVal
  -- Form the ambient definable set `Bad ⊆ γ₀.val ×ˢ γ₀.val` of failing rank pairs.
  let Bad : V := vbValBadRankPairs G γ₀.val S₀.val rM.val memM.val eqM.val
  have hγ₀V : IsOrdinal γ₀.val := (isOrdinal_subtype_iff hM γ₀).mp hγ₀
  have hBadOrdPair : ∀ p ∈ Bad, IsOrdinalPair p := by
    intro p hp
    obtain ⟨α, hα, β, hβ, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
    exact IsOrdinalPair.mk (hγ₀V.of_mem hα) (hγ₀V.of_mem hβ)
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    obtain ⟨pMin, hpMinBad, hLeast⟩ := exists_least_ordinalPairLT_of_ne_empty hBadOrdPair hNe
    obtain ⟨hpProd, x, hxSVal, y, hySVal, hrx, hry, hFail⟩ := mem_vbValBadRankPairs_iff.mp hpMinBad
    obtain ⟨α, hα, β, hβ, hpMinEq⟩ := mem_prod_iff.mp hpProd
    let xM : M := ⟨x, hM S₀.val S₀.property x hxSVal⟩
    let yM : M := ⟨y, hM S₀.val S₀.property y hySVal⟩
    have hxVB := hInVBofS₀ xM hxSVal
    have hyVB := hInVBofS₀ yM hySVal
    have hrxEq : (vbRank B xM).val = α := by
      rw [← hrVal xM hxSVal, hrx, hpMinEq, kpair.π₁_kpair]
    have hryEq : (vbRank B yM).val = β := by
      rw [← hrVal yM hySVal, hry, hpMinEq, kpair.π₂_kpair]
    have hpMinRank : pMin = ⟨(vbRank B xM).val, (vbRank B yM).val⟩ₖ := by
      rw [hpMinEq, hrxEq, hryEq]
    -- Every pair `(u, v)` in `S₀` with smaller `OrdinalPairLT` satisfies both equivalences.
    have hBelow (u v : M) (hu : u ∈ S₀) (hv : v ∈ S₀)
        (hlt : OrdinalPairLT ⟨vbRank B u, vbRank B v⟩ₖ ⟨vbRank B xM, vbRank B yM⟩ₖ) :
        (vbVal G u.val ∈ vbVal G v.val ↔ (vbMemVal B j m c z u v).val ∈ G) ∧
        (vbVal G u.val = vbVal G v.val ↔ (vbEqVal B j m c z u v).val ∈ G) := by
      have hltV : OrdinalPairLT ⟨(vbRank B u).val, (vbRank B v).val⟩ₖ pMin := by
        rw [hpMinRank]
        exact (ordinalPairLT_kpair_subtype_iff hM
          (vbRank_isOrdinal B u) (vbRank_isOrdinal B v)
          (vbRank_isOrdinal B xM) (vbRank_isOrdinal B yM)).mp hlt
      have hNotBad : ⟨(vbRank B u).val, (vbRank B v).val⟩ₖ ∉ Bad := by
        intro hInBad
        rcases hLeast _ hInBad with hEq | hGt
        · exact ordinalPairLT_irrefl (hBadOrdPair pMin hpMinBad) (hEq ▸ hltV)
        · exact ordinalPairLT_irrefl (hBadOrdPair pMin hpMinBad)
            (ordinalPairLT_trans (hBadOrdPair pMin hpMinBad) (hBadOrdPair _ hInBad)
              (hBadOrdPair pMin hpMinBad) hGt hltV)
      by_contra hNotHold
      apply hNotBad
      refine mem_vbValBadRankPairs_iff.mpr ⟨kpair_mem_iff.mpr ⟨hRankLtOfS₀ u hu, hRankLtOfS₀ v hv⟩,
        u.val, hu, v.val, hv, ?_, ?_, ?_⟩
      · rw [hrVal u hu, kpair.π₁_kpair]
      · rw [hrVal v hv, kpair.π₂_kpair]
      · simpa only [hmemVal u v hu hv, heqVal u v hu hv] using hNotHold
    have hHold := vbVal_mem_and_eq_iff_step hM hComp hGen hxVB hyVB
      (fun t ht ↦ (hBelow xM t hxSVal (hDomInS₀ yM t hySVal ht)
        (ordinalPairLT_of_snd_lt (vbRank_isOrdinal B xM) (vbRank_isOrdinal B yM)
          (vbRank_lt_of_mem_domain hyVB ht))).2)
      (fun t ht ↦ (hBelow t yM (hDomInS₀ xM t hxSVal ht) hySVal
        (ordinalPairLT_of_fst_lt (vbRank_isOrdinal B xM) (vbRank_isOrdinal B yM)
          (vbRank_lt_of_mem_domain hxVB ht))).1)
      (fun s hs ↦ (hBelow s xM (hDomInS₀ yM s hySVal hs) hxSVal
        (ordinalPairLT_swap_of_snd_lt (vbRank_isOrdinal B xM) (vbRank_isOrdinal B yM)
          (vbRank_lt_of_mem_domain hyVB hs))).1)
    rw [hmemVal xM yM hxSVal hySVal, heqVal xM yM hxSVal hySVal] at hFail
    exact hFail hHold
  by_contra hFail₀
  have hInBad : ⟨α₀.val, β₀.val⟩ₖ ∈ Bad := by
    refine mem_vbValBadRankPairs_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx₀Lt, hy₀Lt⟩,
      x₀.val, hx₀S, y₀.val, hy₀S, ?_, ?_, ?_⟩
    · rw [hrVal x₀ hx₀S, kpair.π₁_kpair]
    · rw [hrVal y₀ hy₀S, kpair.π₂_kpair]
    · simpa only [hmemVal x₀ y₀ hx₀S hy₀S, heqVal x₀ y₀ hx₀S hy₀S] using hFail₀
  rw [hBadEmpty] at hInBad
  exact not_mem_empty hInBad

/-- Membership equivalence for generic valuations:
`vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G`. -/
theorem vbVal_mem_iff_vbMemVal_mem
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {x y : M} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbVal G x.val ∈ vbVal G y.val ↔ (vbMemVal B j m c z x y).val ∈ G :=
  (vbVal_mem_and_eq_iff hM hComp hGen hx hy).1

/-- Equality equivalence for generic valuations:
`vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G`. -/
theorem vbVal_eq_iff_vbEqVal_mem
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {x y : M} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbVal G x.val = vbVal G y.val ↔ (vbEqVal B j m c z x y).val ∈ G :=
  (vbVal_mem_and_eq_iff hM hComp hGen hx hy).2

/-- Atomic membership formula evaluation form:
`vbVal G x.val ∈ vbVal G y.val ↔ ⟦x ∈ y⟧^{M^B} ∈ G`. -/
theorem vbVal_mem_iff_vbFormulaVal_mem
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {x y : M} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbVal G x.val ∈ vbVal G y.val ↔
      (vbFormulaVal B j m c z o ![x, y] Empty.elim (“a b. a ∈ b” : Semisentence ℒₛₑₜ 2)).val ∈ G :=
  vbVal_mem_iff_vbMemVal_mem hM hComp hGen hx hy

/-- Atomic equality formula evaluation form:
`vbVal G x.val = vbVal G y.val ↔ ⟦x = y⟧^{M^B} ∈ G`. -/
theorem vbVal_eq_iff_vbFormulaVal_eq
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {x y : M} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbVal G x.val = vbVal G y.val ↔
      (vbFormulaVal B j m c z o ![x, y] Empty.elim (“a b. a = b” : Semisentence ℒₛₑₜ 2)).val ∈ G :=
  vbVal_eq_iff_vbEqVal_mem hM hComp hGen hx hy

/-- Every canonical check name `x̌` evaluates under any filter `G` containing `o` to `x` itself:
`vbVal G (vbCheck o x).val = x.val`. -/
theorem vbVal_check
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {o : M} (hoG : o.val ∈ G) (x₀ : M) :
    vbVal G (vbCheck o x₀).val = x₀.val := by
  let T : M := transitiveClosure ({x₀} : M)
  have hx₀T : x₀ ∈ T := subset_transitiveClosure ({x₀} : M) x₀ (mem_singleton_iff.mpr rfl)
  have hTTrans : IsTransitive T := transitiveClosure.isTransitive ({x₀} : M)
  let cM : M := classFunctionRestriction (vbCheck o) (vbCheck.definable o) T
  have hcVal (y : M) (hyT : y ∈ T) : cM.val ‘ y.val = (vbCheck o y).val := by
    rw [← value_subtype_val hM cM y]
    congr 1
    let := classFunctionRestriction.isFunction (vbCheck o) (vbCheck.definable o) T
    exact value_eq_of_kpair_mem (IsFunction.mem_function cM)
      (kpair_mem_classFunctionRestriction.mpr ⟨hyT, rfl⟩)
  let Bad : V := vbValBadCheckSet G T.val cM.val
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    let : IsNonempty Bad := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ := foundation Bad
    obtain ⟨hyTVal, hyNe⟩ := mem_vbValBadCheckSet_iff.mp hyBad
    let yM : M := ⟨y, hM T.val T.property y hyTVal⟩
    apply hyNe
    rw [hcVal yM hyTVal]
    have hFunM : IsFunction (vbCheck o yM) :=
      ⟨domain (vbCheck o yM), {o},
        vbCheck_mem_function (B := ({o} : M)) (mem_singleton_iff.mpr rfl) yM⟩
    have hFunV : IsFunction (vbCheck o yM).val :=
      (isFunction_subtype_iff hM (vbCheck o yM)).mp hFunM
    ext w
    rw [mem_vbVal_iff_of_isFunction hFunV]
    constructor
    · rintro ⟨t, htDomV, _, rfl⟩
      have htDom : t ∈ (domain (vbCheck o yM)).val :=
        (domain_subtype_val hM (vbCheck o yM)).symm ▸ htDomV
      let tM : M := ⟨t, hM _ (domain (vbCheck o yM)).property t htDom⟩
      obtain ⟨zM, hzy, htEq⟩ :=
        mem_domain_vbCheck_iff.mp (show tM ∈ domain (vbCheck o yM) from htDom)
      have hzT : zM ∈ T := hTTrans.transitive yM hyTVal zM hzy
      have hzNotBad : zM.val ∉ Bad := fun hzBad ↦ hMin zM.val hzBad hzy
      have hzGood : vbVal G (cM.val ‘ zM.val) = zM.val := by
        by_contra hDiff
        exact hzNotBad (mem_vbValBadCheckSet_iff.mpr ⟨hzT, hDiff⟩)
      rw [hcVal zM hzT] at hzGood
      have htValEq : t = (vbCheck o zM).val := congrArg Subtype.val htEq
      rw [htValEq, hzGood]
      exact hzy
    · intro hwy
      let wM : M := ⟨w, hM yM.val yM.property w hwy⟩
      have hwT : wM ∈ T := hTTrans.transitive yM hyTVal wM hwy
      have hwNotBad : wM.val ∉ Bad := fun hwBad ↦ hMin wM.val hwBad hwy
      have hwGood : vbVal G (cM.val ‘ wM.val) = wM.val := by
        by_contra hDiff
        exact hwNotBad (mem_vbValBadCheckSet_iff.mpr ⟨hwT, hDiff⟩)
      rw [hcVal wM hwT] at hwGood
      have hDomM : vbCheck o wM ∈ domain (vbCheck o yM) :=
        mem_domain_vbCheck_iff.mpr ⟨wM, hwy, rfl⟩
      refine ⟨(vbCheck o wM).val, (domain_subtype_val hM (vbCheck o yM)) ▸ hDomM, ?_, hwGood.symm⟩
      rw [← value_subtype_val hM (vbCheck o yM) (vbCheck o wM), vbCheck_apply hDomM]
      exact hoG
  by_contra hFail
  have hInBad : x₀.val ∈ Bad :=
    mem_vbValBadCheckSet_iff.mpr ⟨hx₀T, by rw [hcVal x₀ hx₀T]; exact hFail⟩
  rw [hBadEmpty] at hInBad
  exact not_mem_empty hInBad

end GenericAtomicEquivalence

end FFL.FirstOrder.SetTheory

/-! ## BooleanGenericExtension -/

namespace FFL.FirstOrder.SetTheory

/-! ### Boolean-Algebra Generic Extension `M[G]`, Truth Lemma, `ZF(C)`, Ordinals, and Minimality

Given an ambient model `V ⊧ ZF`, a transitive model `M ⊆ V` of `ZF`, a complete Boolean algebra
`(B, j, m, c, z, o)` inside `M`, and an `M`-generic filter `G ⊆ B` in `V`
(`IsGenericBooleanFilterOn G B j m c z o`), we define the Boolean generic extension
$$M[G] = \{ \mathrm{vbVal}\; G\; x.val \mid x \in M^B \}$$
(`GenericExtension M B G : Set V`) and prove in pure ambient `ZF`:

1. **Transitivity & Containment of `M`**: `genericExtension_transitive`,
   `genericExtension_nonempty`, `subset_genericExtension` (`M ⊆ M[G]`).
2. **Truth Lemma**: `eval_genericExtension_iff` and `models_genericExtension_iff`:
   for every formula `φ` and `B`-name parameters `e, ε`,
   $$M[G] \models \varphi(\mathrm{vbVal}\; G\; e, \mathrm{vbVal}\; G\; \varepsilon) \iff
     \llbracket \varphi(e, \varepsilon) \rrbracket^{M^B} \in G.$$
3. **`ZF` and `ZFC` in `M[G]`**: `genericExtension_models_Z`, `genericExtension_models_ZF`, and
   under `HasChoice M`, `genericExtension_models_AC`, `genericExtension_models_ZFC`, and
   `genericExtension_hasChoice`.
4. **Same ordinals**: `genericExtension_mem_M_of_isOrdinal` and `genericExtension_ordinal_iff`,
   using `vbOrdinal_isBooleanJoin_set`.
5. **`G ∈ M[G]`**: via the canonical name `vbGenericName B o = { ⟨b̌, b⟩ₖ | b ∈ B } ∈ M^B`
   (`vbVal_vbGenericName`, `filter_mem_genericExtension`).
6. **Minimality**: `vbVal_subtype_val` (absoluteness of `vbVal` for transitive `ZF` models) and
   `genericExtension_minimal`: every transitive model `N ⊧ ZF` with `M ⊆ N` and `G ∈ N` satisfies
   `GenericExtension M B G ⊆ N`. -/

/-! ### Part 1: Bare-`V` Helpers (Check Injectivity, Canonical Name `Ġ`, Ordinal Join Set) -/

section BareVHelpers
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Canonical check-name embedding `vbCheck o` is injective on `V` (pure `ZF`, independent
of `o`). -/
theorem vbCheck_injective (o : V) : ∀ {x y : V}, vbCheck o x = vbCheck o y → x = y := by
  let := vbCheck.definable o
  have hAll : ∀ x : V, ∀ y : V, vbCheck o x = vbCheck o y → x = y := by
    apply membership_induction (P := fun x : V ↦ ∀ y : V, vbCheck o x = vbCheck o y → x = y)
      (by definability)
    intro x ih y hEq
    ext z
    constructor
    · intro hzx
      have hzDom : vbCheck o z ∈ domain (vbCheck o y) := by
        rw [← hEq]
        exact mem_domain_vbCheck_iff.mpr ⟨z, hzx, rfl⟩
      obtain ⟨w, hwy, hzw⟩ := mem_domain_vbCheck_iff.mp hzDom
      have : z = w := ih z hzx w hzw
      exact this ▸ hwy
    · intro hzy
      have hzDom : vbCheck o z ∈ domain (vbCheck o x) := by
        rw [hEq]
        exact mem_domain_vbCheck_iff.mpr ⟨z, hzy, rfl⟩
      obtain ⟨w, hwx, hzw⟩ := mem_domain_vbCheck_iff.mp hzDom
      have : w = z := ih w hwx z hzw.symm
      exact this ▸ hwx
  intro x y hEq
  exact hAll x y hEq

/-- The canonical `B`-name `Ġ = { ⟨b̌, b⟩ₖ | b ∈ B }` for a generic filter on `B`. -/
noncomputable def vbGenericName (B o : V) : V :=
  repl (fun b ↦ ⟨vbCheck o b, b⟩ₖ) (by let := vbCheck.definable o; definability) B

theorem mem_vbGenericName_iff {B o p : V} :
    p ∈ vbGenericName B o ↔ ∃ b ∈ B, p = ⟨vbCheck o b, b⟩ₖ :=
  repl_spec (by let := vbCheck.definable o; definability)

@[simp] theorem kpair_mem_vbGenericName_iff {B o t b : V} :
    ⟨t, b⟩ₖ ∈ vbGenericName B o ↔ b ∈ B ∧ t = vbCheck o b := by
  rw [mem_vbGenericName_iff]
  constructor
  · rintro ⟨b', hb'B, hEq⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj hEq
    exact ⟨hb'B, rfl⟩
  · rintro ⟨hbB, rfl⟩
    exact ⟨b, hbB, rfl⟩

@[simp] theorem mem_domain_vbGenericName_iff {B o t : V} :
    t ∈ domain (vbGenericName B o) ↔ ∃ b ∈ B, t = vbCheck o b := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨hbB, rfl⟩ := kpair_mem_vbGenericName_iff.mp hb
    exact ⟨b, hbB, rfl⟩
  · rintro ⟨b, hbB, rfl⟩
    exact ⟨b, kpair_mem_vbGenericName_iff.mpr ⟨hbB, rfl⟩⟩

theorem vbGenericName_mem_function (B o : V) :
    vbGenericName B o ∈ B ^ domain (vbGenericName B o) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨b, hbB, rfl⟩ := mem_vbGenericName_iff.mp hp
    exact kpair_mem_iff.mpr ⟨mem_domain_vbGenericName_iff.mpr ⟨b, hbB, rfl⟩, hbB⟩
  · intro t ht
    obtain ⟨b, hbB, rfl⟩ := mem_domain_vbGenericName_iff.mp ht
    refine ExistsUnique.intro b (kpair_mem_vbGenericName_iff.mpr ⟨hbB, rfl⟩) ?_
    intro b' hb'
    obtain ⟨_, hEq⟩ := kpair_mem_vbGenericName_iff.mp hb'
    exact vbCheck_injective o hEq.symm

theorem vbGenericName_isFunction (B o : V) : IsFunction (vbGenericName B o) :=
  ⟨domain (vbGenericName B o), B, vbGenericName_mem_function B o⟩

theorem vbGenericName_apply {B o b : V} (hb : b ∈ B) :
    (vbGenericName B o) ‘ (vbCheck o b) = b :=
  value_eq_of_kpair_mem (vbGenericName_mem_function B o)
    (kpair_mem_vbGenericName_iff.mpr ⟨hb, rfl⟩)

theorem vbGenericName_inBooleanUniverse {B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o) :
    InBooleanUniverse B (vbGenericName B o) := by
  apply inBooleanUniverse_of_function_to_carrier (vbGenericName_mem_function B o)
  intro t ht
  obtain ⟨b, _, rfl⟩ := mem_domain_vbGenericName_iff.mp ht
  exact vbCheck_inBooleanUniverse hB b

/-- Existential set-join wrapper around `vbOrdinal_isBooleanJoin_set`, avoiding `let` issues inside
transitive subtype models. -/
theorem vbOrdinal_exists_joinSet {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    ∃ H : V, H ⊆ B ∧
      (∀ b, b ∈ H ↔ ∃ α : V, IsOrdinal α ∧ b = vbEqVal B j m c z x (vbCheck o α)) ∧
      IsBooleanJoin B m c z H (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) := by
  let := vbCheck.definable o
  let := vbEqVal.definable B j m c z
  let H : V := {b ∈ B ; ∃ α : V, IsOrdinal α ∧ b = vbEqVal B j m c z x (vbCheck o α)}
  refine ⟨H, sep_subset, ?_, vbOrdinal_isBooleanJoin_set hComp hx⟩
  intro b
  simp only [H, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨α, hα, rfl⟩
    exact ⟨vbEqVal_mem hComp hx (vbCheck_inBooleanUniverse hComp.1 α), α, hα, rfl⟩

/-- Helper definable subset of `T` for proving absoluteness of `vbVal` across transitive `ZF`
models (kept in bare `V` so `definability` never inspects `Subtype`). -/
noncomputable def vbValBadAbsSet (G T vF : V) : V :=
  {y ∈ T ; vF ‘ y ≠ vbVal G y}

@[simp] theorem mem_vbValBadAbsSet_iff {G T vF y : V} :
    y ∈ vbValBadAbsSet G T vF ↔ y ∈ T ∧ vF ‘ y ≠ vbVal G y := mem_sep_iff

end BareVHelpers

/-! ### Part 2: Subtype Congruence Helpers & Absoluteness of `vbVal` -/

section SubtypeCongrAndAbs
variable {V : Type*} [SetStructure V]

/-- Congruence of `Semiformula.Eval` across propositionally equal subsets `S₁ = S₂` of `V`. -/
theorem evalm_subtype_congr {S₁ S₂ : Set V} (hEq : S₁ = S₂)
    {ξ : Type*} {n : ℕ} (e₁ : Fin n → S₁) (ε₁ : ξ → S₁)
    (e₂ : Fin n → S₂) (ε₂ : ξ → S₂)
    (he : ∀ i, (e₁ i).val = (e₂ i).val) (hε : ∀ a, (ε₁ a).val = (ε₂ a).val)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (M := S₁) e₁ ε₁ φ ↔ Semiformula.Eval (M := S₂) e₂ ε₂ φ := by
  subst hEq
  have he' : e₁ = e₂ := funext fun i ↦ Subtype.ext (he i)
  have hε' : ε₁ = ε₂ := funext fun a ↦ Subtype.ext (hε a)
  subst he'; subst hε'; rfl

theorem models_subtype_congr {S₁ S₂ : Set V} [Nonempty S₁] [Nonempty S₂]
    (hEq : S₁ = S₂) {σ : Sentence ℒₛₑₜ} :
    S₁↓[ℒₛₑₜ] ⊧ σ ↔ S₂↓[ℒₛₑₜ] ⊧ σ := by
  subst hEq; rfl

theorem modelsTheory_subtype_congr {S₁ S₂ : Set V} [Nonempty S₁] [Nonempty S₂]
    (hEq : S₁ = S₂) {T : Theory ℒₛₑₜ} :
    S₁↓[ℒₛₑₜ] ⊧* T ↔ S₂↓[ℒₛₑₜ] ⊧* T := by
  subst hEq; rfl

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- **Absoluteness of `vbVal`** for any transitive model `N ⊧ ZF` inside `V`:
if `G, x ∈ N`, then `(vbVal G x)^N = vbVal G.val x.val`. -/
theorem vbVal_subtype_val {N : Set V} [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hN : ∀ a ∈ N, ∀ b ∈ a, b ∈ N) (G x₀ : N) :
    (vbVal G x₀).val = vbVal G.val x₀.val := by
  let T : N := transitiveClosure ({x₀} : N)
  have hx₀T : x₀ ∈ T := subset_transitiveClosure ({x₀} : N) x₀ (mem_singleton_iff.mpr rfl)
  have hTTrans : IsTransitive T := transitiveClosure.isTransitive ({x₀} : N)
  let vN : N := classFunctionRestriction (vbVal G) (vbVal.definable G) T
  have hvVal (y : N) (hyT : y ∈ T) : vN.val ‘ y.val = (vbVal G y).val := by
    rw [← value_subtype_val hN vN y]
    congr 1
    let := classFunctionRestriction.isFunction (vbVal G) (vbVal.definable G) T
    exact value_eq_of_kpair_mem (IsFunction.mem_function vN)
      (kpair_mem_classFunctionRestriction.mpr ⟨hyT, rfl⟩)
  let Bad : V := vbValBadAbsSet G.val T.val vN.val
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    obtain ⟨y₀, hy₀⟩ := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ :=
      domainMem_isWellFoundedClassRelation.minimal Bad (fun _ _ ↦ trivial) ⟨y₀, hy₀⟩
    obtain ⟨hyTVal, hyNe⟩ := mem_vbValBadAbsSet_iff.mp hyBad
    let yN : N := ⟨y, hN T.val T.property y hyTVal⟩
    apply hyNe
    rw [hvVal yN hyTVal]
    ext w
    rw [mem_vbVal_iff]
    constructor
    · intro hw
      let wN : N := ⟨w, hN (vbVal G yN).val (vbVal G yN).property w hw⟩
      obtain ⟨tN, htDom, ⟨bN, hbG, htb⟩, hwEq⟩ := (mem_vbVal_iff G yN wN).mp hw
      have htT : tN ∈ T := by
        have ht1 : tN ∈ ({tN} : N) := mem_singleton_iff.mpr rfl
        have ht2 : ({tN} : N) ∈ ⟨tN, bN⟩ₖ := by
          simp only [kpair, pair_eq_doubleton, mem_doubleton_iff, true_or]
        exact hTTrans.transitive _
          (hTTrans.transitive _ (hTTrans.transitive yN hyTVal _ htb) _ ht2) _ ht1
      have htDomV : tN.val ∈ domain y := (domain_subtype_val hN yN) ▸ htDom
      have htGood : vN.val ‘ tN.val = vbVal G.val tN.val := by
        by_contra hDiff
        exact hMin tN.val (mem_vbValBadAbsSet_iff.mpr ⟨htT, hDiff⟩) htDomV
      rw [hvVal tN htT] at htGood
      refine ⟨tN.val, htDomV, ⟨bN.val, hbG, (kpair_mem_subtype_iff hN yN tN bN).mp htb⟩, ?_⟩
      exact (congrArg Subtype.val hwEq).trans htGood
    · rintro ⟨t, htDomV, ⟨b, hbG, htbV⟩, rfl⟩
      have htDom : t ∈ (domain yN).val := (domain_subtype_val hN yN).symm ▸ htDomV
      let tN : N := ⟨t, hN _ (domain yN).property t htDom⟩
      let bN : N := ⟨b, hN G.val G.property b hbG⟩
      have htb : ⟨tN, bN⟩ₖ ∈ yN := (kpair_mem_subtype_iff hN yN tN bN).mpr htbV
      have htT : tN ∈ T := by
        have ht1 : tN ∈ ({tN} : N) := mem_singleton_iff.mpr rfl
        have ht2 : ({tN} : N) ∈ ⟨tN, bN⟩ₖ := by
          simp only [kpair, pair_eq_doubleton, mem_doubleton_iff, true_or]
        exact hTTrans.transitive _
          (hTTrans.transitive _ (hTTrans.transitive yN hyTVal _ htb) _ ht2) _ ht1
      have htGood : vN.val ‘ tN.val = vbVal G.val tN.val := by
        by_contra hDiff
        exact hMin tN.val (mem_vbValBadAbsSet_iff.mpr ⟨htT, hDiff⟩) htDomV
      rw [hvVal tN htT] at htGood
      rw [← htGood]
      exact (mem_vbVal_iff G yN (vbVal G tN)).mpr ⟨tN, htDom, ⟨bN, hbG, htb⟩, rfl⟩
  by_contra hFail
  have hInBad : x₀.val ∈ Bad :=
    mem_vbValBadAbsSet_iff.mpr ⟨hx₀T, by rw [hvVal x₀ hx₀T]; exact hFail⟩
  rw [hBadEmpty] at hInBad
  exact not_mem_empty hInBad

end SubtypeCongrAndAbs

/-! ### Part 3: Boolean Generic Extension `M[G]`, Truth Lemma, `ZF(C)`, Ordinals, and Minimality -/

section BooleanGenericExtension
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The Boolean generic extension `M[G] = { vbVal G x.val | x ∈ M^B }` as a subclass of `V`. -/
def GenericExtension (M : Set V) [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (B : M) (G : V) : Set V :=
  { y : V | ∃ x : M, InBooleanUniverse B x ∧ y = vbVal G x.val }

theorem vbVal_mem_genericExtension {B : M} {G : V} {x : M} (hx : InBooleanUniverse B x) :
    vbVal G x.val ∈ GenericExtension M B G :=
  ⟨x, hx, rfl⟩

/-- `GenericExtension M B G` is a transitive class in `V`. -/
theorem genericExtension_transitive (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (B : M) (G : V) :
    ∀ a ∈ GenericExtension M B G, ∀ b ∈ a, b ∈ GenericExtension M B G := by
  rintro a ⟨x, hxVB, rfl⟩ b hb
  have hxFunV : IsFunction x.val :=
    (isFunction_subtype_iff hM x).mp (isFunction_of_inBooleanUniverse hxVB)
  obtain ⟨t, htDomV, _, rfl⟩ := (mem_vbVal_iff_of_isFunction hxFunV).mp hb
  have htDom : t ∈ (domain x).val := (domain_subtype_val hM x).symm ▸ htDomV
  let tM : M := ⟨t, hM _ (domain x).property t htDom⟩
  exact ⟨tM, inBooleanUniverse_of_mem_domain hxVB htDom, rfl⟩

/-- `GenericExtension M B G` is nonempty (contains `vbVal G (∅ : M).val`). -/
instance genericExtension_nonempty (B : M) (G : V) :
    Nonempty (GenericExtension M B G) := by
  have hEmptyVB : InBooleanUniverse B (∅ : M) := by
    refine ⟨succ (0 : M), IsOrdinal.succ (α := (0 : M)), ?_⟩
    rw [vbStage_succ B IsOrdinal.zero, mem_vbSuccStep_iff_domain_range]
    have hFun : IsFunction (∅ : M) := ⟨∅, ∅, by
      apply mem_function.intro
      · intro p hp; exact (not_mem_empty hp).elim
      · intro x hx; exact (not_mem_empty hx).elim⟩
    refine ⟨hFun, fun t ht ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨b, htb⟩ := mem_domain_iff.mp ht; exact (not_mem_empty htb).elim
    · obtain ⟨a, hab⟩ := mem_range_iff.mp hy; exact (not_mem_empty hab).elim
  exact ⟨⟨vbVal G (∅ : M).val, ⟨(∅ : M), hEmptyVB, rfl⟩⟩⟩

/-- Every element of `M` belongs to `GenericExtension M B G` (via its check name `x̌`). -/
theorem subset_genericExtension (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hB : IsBooleanAlgebraOn B j m c z o) (hoG : o.val ∈ G) :
    M ⊆ GenericExtension M B G := by
  intro x hxM
  let xM : M := ⟨x, hxM⟩
  exact ⟨vbCheck o xM, vbCheck_inBooleanUniverse hB xM, (vbVal_check hM hoG xM).symm⟩

private theorem genericExtension_semiterm_val {B : M} {G : V} {ξ : Type*} {n : ℕ}
    (e : Fin n → M) (ε : ξ → M)
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) :
    (Semiterm.val (M := (GenericExtension M B G))
      (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
      (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) t).val =
      vbVal G (Semiterm.val (M := M) e ε t).val := by
  cases t with
  | bvar i => rfl
  | fvar a => rfl
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem semiterm_val_inBooleanUniverse {B : M} {ξ : Type*} {n : ℕ}
    (e : Fin n → M) (ε : ξ → M)
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) :
    InBooleanUniverse B (Semiterm.val (M := M) e ε t) := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

/-- **Truth Lemma for Boolean Generic Extensions (pure `ZF`)**:
a formula holds in `M[G]` at the `G`-valuations of `B`-names `e, ε` if and only if its Boolean
truth value in `M^B` belongs to `G`. -/
theorem eval_genericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → M) (ε : ξ → M)
      (_he : ∀ i, InBooleanUniverse B (e i)) (_hε : ∀ a, InBooleanUniverse B (ε a)),
      Semiformula.Eval (M := (GenericExtension M B G))
        (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (_he i)⟩)
        (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (_hε a)⟩) φ ↔
        (vbFormulaVal B j m c z o e ε φ).val ∈ G := by
  have hB := hComp.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  have hU := hGen.isUltrafilter hM hB
  intro n φ
  induction φ with
  | verum =>
    intro e ε _ _
    change True ↔ o.val ∈ G
    exact ⟨fun _ ↦ hGen.1.one_mem, fun _ ↦ trivial⟩
  | falsum =>
    intro e ε _ _
    change False ↔ z.val ∈ G
    exact ⟨False.elim, hGen.1.zero_not_mem⟩
  | rel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hSub :
          Semiformula.Eval (M := (GenericExtension M B G))
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.rel Language.Set.Rel.eq v) ↔
            vbVal G (Semiterm.val (M := M) e ε (v 0)).val =
              vbVal G (Semiterm.val (M := M) e ε (v 1)).val := by
        change (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 0)) =
            (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 1)) ↔ _
        rw [← Subtype.val_injective.eq_iff, genericExtension_semiterm_val e ε he hε,
          genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      exact vbVal_eq_iff_vbEqVal_mem hM hComp hGen ht0 ht1
    | mem =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hSub :
          Semiformula.Eval (M := (GenericExtension M B G))
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.rel Language.Set.Rel.mem v) ↔
            vbVal G (Semiterm.val (M := M) e ε (v 0)).val ∈
              vbVal G (Semiterm.val (M := M) e ε (v 1)).val := by
        change (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 0)).val ∈
            (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 1)).val ↔ _
        rw [genericExtension_semiterm_val e ε he hε, genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      exact vbVal_mem_iff_vbMemVal_mem hM hComp hGen ht0 ht1
  | nrel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hEqB : vbEqVal B j m c z (Semiterm.val (M := M) e ε (v 0))
          (Semiterm.val (M := M) e ε (v 1)) ∈ B :=
        vbEqVal_mem hComp ht0 ht1
      have hSub :
          Semiformula.Eval (M := (GenericExtension M B G))
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.nrel Language.Set.Rel.eq v) ↔
            vbVal G (Semiterm.val (M := M) e ε (v 0)).val ≠
              vbVal G (Semiterm.val (M := M) e ε (v 1)).val := by
        change (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 0)) ≠
            (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 1)) ↔ _
        rw [← Subtype.val_injective.ne_iff, genericExtension_semiterm_val e ε he hε,
          genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      change _ ↔ (c ‘ (vbEqVal B j m c z (Semiterm.val (M := M) e ε (v 0))
        (Semiterm.val (M := M) e ε (v 1)))).val ∈ G
      rw [value_subtype_val hM, hBV.ultrafilter_compl_mem_iff hU hEqB]
      exact not_congr (vbVal_eq_iff_vbEqVal_mem hM hComp hGen ht0 ht1)
    | mem =>
      have ht0 := semiterm_val_inBooleanUniverse e ε he hε (v 0)
      have ht1 := semiterm_val_inBooleanUniverse e ε he hε (v 1)
      have hMemB : vbMemVal B j m c z (Semiterm.val (M := M) e ε (v 0))
          (Semiterm.val (M := M) e ε (v 1)) ∈ B :=
        vbMemVal_mem hComp ht0 ht1
      have hSub :
          Semiformula.Eval (M := (GenericExtension M B G))
            (fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
            (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
            (.nrel Language.Set.Rel.mem v) ↔
            vbVal G (Semiterm.val (M := M) e ε (v 0)).val ∉
              vbVal G (Semiterm.val (M := M) e ε (v 1)).val := by
        change (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 0)).val ∉
            (Semiterm.val (M := (GenericExtension M B G)) _ _ (v 1)).val ↔ _
        rw [genericExtension_semiterm_val e ε he hε, genericExtension_semiterm_val e ε he hε]
      rw [hSub]
      change _ ↔ (c ‘ (vbMemVal B j m c z (Semiterm.val (M := M) e ε (v 0))
        (Semiterm.val (M := M) e ε (v 1)))).val ∈ G
      rw [value_subtype_val hM, hBV.ultrafilter_compl_mem_iff hU hMemB]
      exact not_congr (vbVal_mem_iff_vbMemVal_mem hM hComp hGen ht0 ht1)
  | and φ ψ ihφ ihψ =>
    intro e ε he hε
    have hφB : vbFormulaVal B j m c z o e ε φ ∈ B := vbFormulaVal_mem hComp he hε φ
    have hψB : vbFormulaVal B j m c z o e ε ψ ∈ B := vbFormulaVal_mem hComp he hε ψ
    change (Semiformula.Eval (M := (GenericExtension M B G)) _ _ φ ∧
        Semiformula.Eval (M := (GenericExtension M B G)) _ _ ψ) ↔
        (m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ).val ∈ G
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM,
      hBV.filter_meet_mem_iff hGen.1 hφB hψB]
    exact and_congr (ihφ e ε he hε) (ihψ e ε he hε)
  | or φ ψ ihφ ihψ =>
    intro e ε he hε
    have hφB : vbFormulaVal B j m c z o e ε φ ∈ B := vbFormulaVal_mem hComp he hε φ
    have hψB : vbFormulaVal B j m c z o e ε ψ ∈ B := vbFormulaVal_mem hComp he hε ψ
    change (Semiformula.Eval (M := (GenericExtension M B G)) _ _ φ ∨
        Semiformula.Eval (M := (GenericExtension M B G)) _ _ ψ) ↔
        (j ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ).val ∈ G
    rw [value_subtype_val hM, transitiveSubtype_kpair_val hM,
      hBV.ultrafilter_join_mem_iff hU hφB hψB]
    exact or_congr (ihφ e ε he hε) (ihψ e ε he hε)
  | all φ ih =>
    intro e ε he hε
    obtain ⟨H, hHB, hH, hMeet⟩ := vbFormulaVal_all_exists_meetSet hComp he hε φ
    change (∀ y : GenericExtension M B G,
        Semiformula.Eval (M := (GenericExtension M B G))
          (y :> fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
          (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) φ) ↔
        (vbFormulaVal B j m c z o e ε (∀¹ φ)).val ∈ G
    rw [hGen.meet_mem_iff hM hB hHB hMeet]
    constructor
    · intro hAll a haH
      obtain ⟨u, huVB, rfl⟩ := (hH a).mp haH
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hInst := hAll ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩
      have hCons :
          ((⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ : GenericExtension M B G) :>
            fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hInst
      exact (ih (u :> e) ε he' hε).mp hInst
    · intro hAll y
      obtain ⟨u, huVB, hyEq⟩ := y.property
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hValG : (vbFormulaVal B j m c z o (u :> e) ε φ).val ∈ G :=
        hAll _ ((hH _).mpr ⟨u, huVB, rfl⟩)
      have hInst := (ih (u :> e) ε he' hε).mpr hValG
      have hEqY : y = ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ := Subtype.ext hyEq
      have hCons :
          (y :> fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        rw [hEqY]; funext i; cases i using Fin.cases <;> rfl
      rwa [hCons]
  | exs φ ih =>
    intro e ε he hε
    obtain ⟨H, hHB, hH, hJoin⟩ := vbFormulaVal_exs_exists_joinSet hComp he hε φ
    change (∃ y : GenericExtension M B G,
        Semiformula.Eval (M := (GenericExtension M B G))
          (y :> fun i ↦ ⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩)
          (fun a ↦ ⟨vbVal G (ε a).val, vbVal_mem_genericExtension (hε a)⟩) φ) ↔
        (vbFormulaVal B j m c z o e ε (∃¹ φ)).val ∈ G
    rw [hGen.join_mem_iff hM hB hHB hJoin]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, huVB, hyEq⟩ := y.property
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hEqY : y = ⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ := Subtype.ext hyEq
      have hCons :
          (y :> fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        rw [hEqY]; funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hy
      exact ⟨_, (hH _).mpr ⟨u, huVB, rfl⟩, (ih (u :> e) ε he' hε).mp hy⟩
    · rintro ⟨a, haH, haG⟩
      obtain ⟨u, huVB, rfl⟩ := (hH a).mp haH
      have he' : ∀ i, InBooleanUniverse B ((u :> e) i) := fun i ↦ Fin.cases huVB he i
      have hInst := (ih (u :> e) ε he' hε).mpr haG
      refine ⟨⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩, ?_⟩
      have hCons :
          ((⟨vbVal G u.val, vbVal_mem_genericExtension huVB⟩ : GenericExtension M B G) :>
            fun i ↦ (⟨vbVal G (e i).val, vbVal_mem_genericExtension (he i)⟩ :
              GenericExtension M B G)) =
          (fun i ↦ (⟨vbVal G ((u :> e) i).val, vbVal_mem_genericExtension (he' i)⟩ :
              GenericExtension M B G)) := by
        funext i; cases i using Fin.cases <;> rfl
      rwa [hCons]

/-- Sentence Truth Lemma: `M[G] ⊧ σ ↔ ⟦σ⟧^{M^B} ∈ G`. -/
theorem models_genericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (σ : Sentence ℒₛₑₜ) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧ σ ↔
      (vbFormulaVal B j m c z o ![] Empty.elim σ).val ∈ G := by
  let e0 : Fin 0 → M := ![]
  let ε0 : Empty → M := Empty.elim
  have he0 : ∀ i : Fin 0, InBooleanUniverse B (e0 i) := fun i ↦ Fin.elim0 i
  have hε0 : ∀ a : Empty, InBooleanUniverse B (ε0 a) := fun a ↦ Empty.elim a
  have hTruth := eval_genericExtension_iff hM hComp hGen σ e0 ε0 he0 hε0
  have heEq :
      (fun i : Fin 0 ↦ (⟨vbVal G (e0 i).val,
        vbVal_mem_genericExtension (he0 i)⟩ : GenericExtension M B G)) = ![] :=
    funext fun i ↦ Fin.elim0 i
  have hεEq :
      (fun a : Empty ↦ (⟨vbVal G (ε0 a).val,
        vbVal_mem_genericExtension (hε0 a)⟩ : GenericExtension M B G)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  rw [heEq, hεEq] at hTruth
  rw [models_iff]
  exact hTruth

/-- Every theory whose axioms evaluate to `o` in `M^B` holds in `M[G]`. -/
theorem genericExtension_models_of_vbModels
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* T := by
  constructor
  intro σ hσ
  apply (models_genericExtension_iff hM hComp hGen σ).mpr
  change (vbFormulaValSentence B j m c z o σ).val ∈ G
  rw [hT σ hσ]
  exact hGen.1.one_mem

/-- `GenericExtension M B G` satisfies `Z` (pure `ZF`). -/
theorem genericExtension_models_Z
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_Z hComp)

/-- `GenericExtension M B G` satisfies `ZF` (pure `ZF`). -/
theorem genericExtension_models_ZF
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_ZF hComp)

/-- If `M` satisfies Choice (`HasChoice M`), then `GenericExtension M B G` satisfies `AC`. -/
theorem genericExtension_models_AC
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_AC hComp hAC)

/-- If `M` satisfies Choice (`HasChoice M`), then `GenericExtension M B G` satisfies `ZFC`. -/
theorem genericExtension_models_ZFC
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M) :
    (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  genericExtension_models_of_vbModels hM hComp hGen (vbModels_ZFC hComp hAC)

/-- If `M` satisfies Choice (`HasChoice M`), then `HasChoice (GenericExtension M B G)`. -/
theorem genericExtension_hasChoice
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) (hAC : HasChoice M)
    [(GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗭] :
    HasChoice (GenericExtension M B G) := by
  have : (GenericExtension M B G)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := genericExtension_models_AC hM hComp hGen hAC
  exact models_AC_iff.mp inferInstance

/-- Every ordinal in `GenericExtension M B G` already belongs to `M` (pure `ZF`). -/
theorem genericExtension_mem_M_of_isOrdinal
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    {α : V} (hαExt : α ∈ GenericExtension M B G) (hαOrd : IsOrdinal α) :
    α ∈ M := by
  obtain ⟨x, hxVB, rfl⟩ := hαExt
  let e1 : Fin 1 → M := ![x]
  let ε0 : Empty → M := Empty.elim
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B (e1 i) := fun i ↦ by
    cases i using Fin.cases with
    | zero => exact hxVB
    | succ j => exact Fin.elim0 j
  have hε0 : ∀ a : Empty, InBooleanUniverse B (ε0 a) := fun a ↦ Empty.elim a
  let yExt : GenericExtension M B G := ⟨vbVal G x.val, vbVal_mem_genericExtension hxVB⟩
  have hValVec : (fun i : Fin 1 ↦ ((![yExt] : Fin 1 → GenericExtension M B G) i).val) =
      ![vbVal G x.val] := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hV : V ⊧/(fun i : Fin 1 ↦ ((![yExt] : Fin 1 → GenericExtension M B G) i).val)
      IsOrdinal.dfn := by
    rw [hValVec]
    exact (IsOrdinal.defined.eval_iff (M := V) ![vbVal G x.val]).mpr hαOrd
  have hEvalStd :
      Semiformula.Eval (M := (GenericExtension M B G)) ![yExt] Empty.elim IsOrdinal.dfn :=
    (eval_isOrdinal_subtype_iff (genericExtension_transitive hM B G) ![yExt]).mpr hV
  have heEq :
      (fun i : Fin 1 ↦ (⟨vbVal G (e1 i).val,
        vbVal_mem_genericExtension (hx1 i)⟩ : GenericExtension M B G)) = ![yExt] := by
    funext i; cases i using Fin.cases with | zero => rfl | succ j => exact Fin.elim0 j
  have hεEq :
      (fun a : Empty ↦ (⟨vbVal G (ε0 a).val,
        vbVal_mem_genericExtension (hε0 a)⟩ : GenericExtension M B G)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  have hTruth := eval_genericExtension_iff hM hComp hGen IsOrdinal.dfn e1 ε0 hx1 hε0
  rw [heEq, hεEq] at hTruth
  have hOrdValG : (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn).val ∈ G :=
    hTruth.mp hEvalStd
  obtain ⟨H, hHB, hH, hJoin⟩ := vbOrdinal_exists_joinSet hComp hxVB
  obtain ⟨b, hbH, hbG⟩ := (hGen.join_mem_iff hM hComp.1 hHB hJoin).mp hOrdValG
  obtain ⟨γ, _, rfl⟩ := (hH b).mp hbH
  have hEq := (vbVal_eq_iff_vbEqVal_mem hM hComp hGen hxVB
    (vbCheck_inBooleanUniverse hComp.1 γ)).mpr hbG
  rw [vbVal_check hM hGen.1.one_mem γ] at hEq
  rw [hEq]
  exact γ.property

/-- `M` and `GenericExtension M B G` have the exact same ordinals. -/
theorem genericExtension_ordinal_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o)
    (α : V) :
    (α ∈ GenericExtension M B G ∧ IsOrdinal α) ↔ (α ∈ M ∧ IsOrdinal α) :=
  ⟨fun ⟨hExt, hOrd⟩ ↦ ⟨genericExtension_mem_M_of_isOrdinal hM hComp hGen hExt hOrd, hOrd⟩,
   fun ⟨hMem, hOrd⟩ ↦ ⟨subset_genericExtension hM hComp.1 hGen.1.one_mem hMem, hOrd⟩⟩

/-- The canonical name `vbGenericName B o` evaluates under `G` to `G` itself. -/
theorem vbVal_vbGenericName
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    vbVal G (vbGenericName B o).val = G := by
  have hFunV : IsFunction (vbGenericName B o).val :=
    (isFunction_subtype_iff hM (vbGenericName B o)).mp (vbGenericName_isFunction B o)
  ext y
  rw [mem_vbVal_iff_of_isFunction hFunV]
  constructor
  · rintro ⟨t, htDomV, hAppG, rfl⟩
    have htDom : t ∈ (domain (vbGenericName B o)).val :=
      (domain_subtype_val hM (vbGenericName B o)).symm ▸ htDomV
    let tM : M := ⟨t, hM _ (domain (vbGenericName B o)).property t htDom⟩
    obtain ⟨bM, hbB, htEq⟩ :=
      mem_domain_vbGenericName_iff.mp (show tM ∈ domain (vbGenericName B o) from htDom)
    have htVal : t = (vbCheck o bM).val := congrArg Subtype.val htEq
    rw [htVal, vbVal_check hM hGen.1.one_mem bM]
    have hApp : (vbGenericName B o).val ‘ (vbCheck o bM).val = bM.val := by
      rw [← value_subtype_val hM (vbGenericName B o) (vbCheck o bM), vbGenericName_apply hbB]
    rw [htVal, hApp] at hAppG
    exact hAppG
  · intro hyG
    have hyB : y ∈ B.val := hGen.1.subset_carrier y hyG
    let yM : M := ⟨y, hM B.val B.property y hyB⟩
    have hDomM : vbCheck o yM ∈ domain (vbGenericName B o) :=
      mem_domain_vbGenericName_iff.mpr ⟨yM, hyB, rfl⟩
    refine ⟨(vbCheck o yM).val, (domain_subtype_val hM (vbGenericName B o)) ▸ hDomM, ?_,
      (vbVal_check hM hGen.1.one_mem yM).symm⟩
    rw [← value_subtype_val hM (vbGenericName B o) (vbCheck o yM)]
    have hApp : (vbGenericName B o) ‘ (vbCheck o yM) = yM := vbGenericName_apply hyB
    rw [hApp]
    exact hyG

/-- The generic filter `G` belongs to `GenericExtension M B G`. -/
theorem filter_mem_genericExtension
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {B j m c z o : M}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hGen : IsGenericBooleanFilterOn G B j m c z o) :
    G ∈ GenericExtension M B G :=
  ⟨vbGenericName B o, vbGenericName_inBooleanUniverse hB, (vbVal_vbGenericName hM hGen).symm⟩

/-- **Minimality of `GenericExtension M B G`** (pure `ZF`):
every transitive model `N ⊧ ZF` containing `M` and `G` contains `GenericExtension M B G`. -/
theorem genericExtension_minimal
    {G : V} {B : M}
    {N : Set V} [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hN : ∀ a ∈ N, ∀ b ∈ a, b ∈ N)
    (hMN : M ⊆ N) (hGN : G ∈ N) :
    GenericExtension M B G ⊆ N := by
  rintro y ⟨x, _, rfl⟩
  let GN : N := ⟨G, hGN⟩
  let xN : N := ⟨x.val, hMN x.property⟩
  rw [← vbVal_subtype_val hN GN xN]
  exact (vbVal GN xN).property

end BooleanGenericExtension

end FFL.FirstOrder.SetTheory
