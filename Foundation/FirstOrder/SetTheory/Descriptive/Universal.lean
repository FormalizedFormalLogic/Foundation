module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Topology.Compact
public import Foundation.FirstOrder.SetTheory.Descriptive.Borel
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous

/-!
# Universal Borel Sets and Strictness of the Borel Hierarchy

This file constructs Baire-space-parameterized universal sets across all
countable levels of the zero-indexed Borel hierarchy ($\Sigma^0_\alpha$ and
$\Pi^0_\alpha$ for $\alpha < \omega_1$) and proves strictness of the Borel
hierarchy on Baire space:

- universal open sets in $\mathrm{ZF}$ via countable basis coding
  (`universalOpenCodeRelation`, `IsSecondCountable.exists_universal_open`,
  `baireSpace_exists_universal_open`);
- continuous Baire-sequence packing (`baireRow`, `baireRowMap`,
  `baireRowMap_continuous`, `exists_baire_sequence_coding`);
- successor and limit universal Borel relations under countable choice
  (`IsUniversalBorelSigma`, `IsUniversalBorelPi`, `varyingBaireRowUnion`,
  `IsSecondCountable.exists_universal_borelSigma_countable`,
  `baireSpace_exists_universal_borelSigma`,
  `baireSpace_exists_universal_borelPi`);
- diagonalization (`antiDiagonal`) yielding strict separation
  (`baireSpace_borelSigma_ne_borelPi`, `baireSpace_borelSigma_ssubset`,
  `baireSpace_borelPi_ssubset`, `baireSpace_borelSigma_ssubset_borelSets`,
  `baireSpace_borelPi_ssubset_borelSets`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel and Analytic Sets).
-/

@[expose] public section
namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Universal open codes and sections -/

/-- Decode successor codes for a countably injected basis; code zero and invalid codes decode to
`∅`. -/
noncomputable def basisCodeValue (e B n : V) : V :=
  ⋃ˢ sep B (fun U ↦ succ (e ‘ U) = n) (by zdef)

instance basisCodeValue.definable : ℒₛₑₜ-function₃[V] basisCodeValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A e B n ↦ ∀ x, x ∈ A ↔
      ∃ U ∈ B, succ (e ‘ U) = n ∧ x ∈ U) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = basisCodeValue (v 1) (v 2) (v 3) ↔ _
  simp only [basisCodeValue, mem_ext_iff, mem_sUnion_iff, mem_sep_iff, and_assoc]

@[simp] theorem mem_basisCodeValue {e B n x : V} :
    x ∈ basisCodeValue e B n ↔ ∃ U ∈ B, succ (e ‘ U) = n ∧ x ∈ U := by
  simp only [basisCodeValue, mem_sUnion_iff, mem_sep_iff]
  tauto

@[simp] theorem basisCodeValue_zero (e B : V) : basisCodeValue e B ∅ = ∅ := by
  apply subset_antisymm _ (empty_subset _)
  intro x hx
  obtain ⟨U, _, he, _⟩ := mem_basisCodeValue.mp hx
  have hm : e ‘ U ∈ succ (e ‘ U) := by simp
  exact (not_mem_empty (he ▸ hm)).elim

theorem basisCodeValue_eq {e B U : V} (he : e ∈ (ω : V) ^ B)
    (hi : Injective e) (hU : U ∈ B) : basisCodeValue e B (succ (e ‘ U)) = U := by
  ext x
  constructor
  · intro hx
    obtain ⟨W, hW, hCode, hxW⟩ := mem_basisCodeValue.mp hx
    have hVal := succ_inj.mp hCode
    obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function he W hW
    obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function he U hU
    have huv : u = v := (value_eq_of_kpair_mem he hu).symm.trans
      (hVal.trans (value_eq_of_kpair_mem he hv))
    subst v
    exact hi W U u hu hv ▸ hxW
  · intro hx
    exact mem_basisCodeValue.mpr ⟨U, hU, rfl, hx⟩

theorem IsBasisFor.basisCodeValue_open {T e B : V} (hT : IsTopologicalSpace T)
    (hB : IsBasisFor T B) (n : V) : basisCodeValue e B n ∈ Topology.topology T :=
  hT.sUnion_mem fun _ hU ↦ hB.mem_topology (mem_sep_iff.mp hU).1

/-- Universal open coding relation oriented as `(point, parameter)`. -/
noncomputable def universalOpenCodeRelation (X e B : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ∃ n ∈ (ω : V), kpair.π₁ p ∈ basisCodeValue e B ((kpair.π₂ p) ‘ n)) (by zdef)

@[simp] theorem pair_mem_universalOpenCodeRelation {X e B x y : V} :
    ⟨x, y⟩ₖ ∈ universalOpenCodeRelation X e B ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∃ n ∈ (ω : V), x ∈ basisCodeValue e B (y ‘ n) := by
  simp only [universalOpenCodeRelation, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

/-- Horizontal section of a binary relation at parameter `y`. -/
noncomputable def relationSection (R X y : V) : V :=
  sep X (fun x ↦ ⟨x, y⟩ₖ ∈ R) (by zdef)

@[simp] theorem mem_relationSection {R X y x : V} :
    x ∈ relationSection R X y ↔ x ∈ X ∧ ⟨x, y⟩ₖ ∈ R := mem_sep_iff

instance relationSection.definable : ℒₛₑₜ-function₃[V] relationSection := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X y ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ ⟨x, y⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = relationSection (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_relationSection]

theorem relationSection_complement {R X Y y : V} (hy : y ∈ Y) :
    relationSection ((X ×ˢ Y) \ R) X y = X \ relationSection R X y := by
  ext x
  simp only [mem_relationSection, mem_sdiff_iff, kpair_mem_iff]
  tauto

theorem IsBasisFor.universalOpenCode_section_open {T e B y : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B)
    (hy : y ∈ (ω : V) ^ (ω : V)) :
    relationSection (universalOpenCodeRelation (Topology.space T) e B)
      (Topology.space T) y ∈ Topology.topology T := by
  let K := sep (Topology.topology T)
    (fun U ↦ ∃ n ∈ (ω : V), U = basisCodeValue e B (y ‘ n)) (by zdef)
  have hEq : relationSection (universalOpenCodeRelation (Topology.space T) e B)
      (Topology.space T) y = ⋃ˢ K := by
    ext x
    constructor
    · intro hx
      obtain ⟨_, _, n, hn, hxn⟩ :=
        pair_mem_universalOpenCodeRelation.mp (mem_relationSection.mp hx).2
      exact mem_sUnion_iff.mpr ⟨basisCodeValue e B (y ‘ n),
        mem_sep_iff.mpr ⟨hB.basisCodeValue_open hT _, n, hn, rfl⟩, hxn⟩
    · intro hx
      obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
      obtain ⟨hOpen, n, hn, hEq⟩ := mem_sep_iff.mp hU
      have hxX := hT.member_subset_space hOpen x hxU
      exact mem_relationSection.mpr ⟨hxX,
        pair_mem_universalOpenCodeRelation.mpr ⟨hxX, hy, n, hn, hEq ▸ hxU⟩⟩
  rw [hEq]
  exact hT.sUnion_mem fun _ hU ↦ (mem_sep_iff.mp hU).1

/-- Canonical parameter value for an open set `U`: keep codes whose decoded basic open lies
inside `U`, and zero out all others. -/
noncomputable def openSetCodeValue (e B U n : V) : V := by
  classical
  exact if basisCodeValue e B n ⊆ U then n else ∅

instance openSetCodeValue_fixed_definable (e B U : V) :
    ℒₛₑₜ-function₁[V] (openSetCodeValue e B U) := by
  have hd : ℒₛₑₜ-relation[V] (fun z n ↦
      (basisCodeValue e B n ⊆ U ∧ z = n) ∨
      (¬ basisCodeValue e B n ⊆ U ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = openSetCodeValue e B U (v 1) ↔ _
  classical
  unfold openSetCodeValue
  split_ifs <;> simp_all

theorem IsBasisFor.exists_universalOpenCode_parameter {T e B U : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B)
    (he : e ∈ (ω : V) ^ B) (hi : Injective e) (hU : U ∈ Topology.topology T) :
    ∃ y ∈ (ω : V) ^ (ω : V),
      relationSection (universalOpenCodeRelation (Topology.space T) e B)
        (Topology.space T) y = U := by
  have hyMap : ∀ n ∈ (ω : V), openSetCodeValue e B U n ∈ (ω : V) := fun n hn ↦ by
    classical
    unfold openSetCodeValue
    split_ifs
    · exact hn
    · exact zero_mem_ω
  let y := graphOfDefinable (ω : V) (ω : V) (openSetCodeValue e B U)
    (openSetCodeValue_fixed_definable e B U)
  have hy : y ∈ (ω : V) ^ (ω : V) :=
    graphOfDefinable_mem_function (openSetCodeValue_fixed_definable e B U) hyMap
  have hv (n : V) (hn : n ∈ (ω : V)) : y ‘ n = openSetCodeValue e B U n :=
    value_graphOfDefinable (openSetCodeValue_fixed_definable e B U) hyMap hn
  refine ⟨y, hy, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨_, _, n, hn, hxn⟩ := pair_mem_universalOpenCodeRelation.mp (mem_relationSection.mp hx).2
    rw [hv n hn] at hxn
    classical
    unfold openSetCodeValue at hxn
    split_ifs at hxn with hSub
    · exact hSub x hxn
    · rw [basisCodeValue_zero] at hxn
      exact (not_mem_empty hxn).elim
  · intro hx
    obtain ⟨W, hW, hxW, hWU⟩ := hB.exists_subset_of_open hU hx
    have hn : succ (e ‘ W) ∈ (ω : V) :=
      ω_succ_closed (range_subset_of_mem_function he _ (value_mem_range he hW))
    have hDecode := basisCodeValue_eq he hi hW
    have hSub : basisCodeValue e B (succ (e ‘ W)) ⊆ U := hDecode.symm ▸ hWU
    have hCode : y ‘ (succ (e ‘ W)) = succ (e ‘ W) := by
      rw [hv _ hn]
      classical
      simp only [openSetCodeValue, hSub, ite_true]
    refine mem_relationSection.mpr ⟨hT.member_subset_space hU x hx,
      pair_mem_universalOpenCodeRelation.mpr ⟨hT.member_subset_space hU x hx, hy,
        succ (e ‘ W), hn, ?_⟩⟩
    rw [hCode, hDecode]
    exact hxW

theorem IsSecondCountable.exists_open_section_coding {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, R ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) ∧
      ∀ U ∈ Topology.topology T, ∃ y ∈ (ω : V) ^ (ω : V),
        relationSection R (Topology.space T) y = U := by
  obtain ⟨B, ⟨e, he, hi⟩, hB⟩ := hSecond
  exact ⟨universalOpenCodeRelation (Topology.space T) e B, sep_subset,
    fun U hU ↦ hB.exists_universalOpenCode_parameter hT he hi hU⟩

theorem baireSpace_isSecondCountable : IsSecondCountable (baireSpace : V) := by
  have hM := baireMetricSpace_isPolishMetricSpace (V := V)
  have hSC : IsSecondCountable (Metric.topologicalSpace (baireMetricSpace : V)) :=
    hM.1.1.secondCountable_of_separable hM.2
  simpa only [baireMetricSpace_topologicalSpace_eq] using hSC

theorem baireSpace_exists_open_section_coding :
    ∃ R : V, R ⊆ ((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V)) ∧
      ∀ U ∈ Topology.topology (baireSpace : V), ∃ y ∈ (ω : V) ^ (ω : V),
        relationSection R ((ω : V) ^ (ω : V)) y = U := by
  simpa only [space_baireSpace] using
    (baireSpace_isSecondCountable (V := V)).exists_open_section_coding
      (baireSpace_isTopologicalSpace (V := V))

theorem baireSpace_carrier_eq :
    Topology.space (baireSpace : V) = (ω : V) ^ (ω : V) :=
  space_baireSpace

/-- Fixing one coordinate of a Baire parameter is an open condition. -/
theorem baire_coordinate_cylinder_open {n k : V} (hn : n ∈ (ω : V))
    (hk : k ∈ (ω : V)) :
    productCylinder (baireFamily : V) (ω : V) n {k} ∈
      Topology.topology (baireSpace : V) := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  rw [baireSpace, topology_productTopologicalSpace, productTopology]
  refine (productSubbasis_isSubbasis_unconditional (baireFamily : V) (ω : V)).mem_subbasisTopology
    (hF.productCylinder_mem_subbasis hn ?_)
  simpa only [baireFamily, constantDiscreteFamily_value (ω : V) hn,
    discreteSpace, Topology.topology_mk, discreteTopology, mem_power_iff,
    singleton_subset_iff_mem] using hk

/-- The coding relation is jointly open, not merely open in each section. -/
theorem IsBasisFor.universalOpenCodeRelation_open {T e B : V}
    (hT : IsTopologicalSpace T) (hB : IsBasisFor T B) :
    universalOpenCodeRelation (Topology.space T) e B ∈
      Topology.topology (binaryProductSpace T (baireSpace : V)) := by
  apply mem_binaryProductSpace_of_local_rectangles hT baireSpace_isTopologicalSpace
  · rw [space_baireSpace]
    exact sep_subset
  · intro x _ y hy hxy
    obtain ⟨_, hyFun, n, hn, hxn⟩ := pair_mem_universalOpenCodeRelation.mp hxy
    have hk : y ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hyFun _ (value_mem_range hyFun hn)
    refine ⟨basisCodeValue e B (y ‘ n), hB.basisCodeValue_open hT _,
      productCylinder (baireFamily : V) (ω : V) n {y ‘ n},
      baire_coordinate_cylinder_open hn hk, hxn, ?_, fun p hp ↦ ?_⟩
    · exact mem_productCylinder_iff.mpr
        ⟨by simpa only [baireSpace, space_productTopologicalSpace] using hy, by simp⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hbSpace, hbEq⟩ := mem_productCylinder_iff.mp hb
      have hbFun : b ∈ (ω : V) ^ (ω : V) := by
        rw [← space_baireSpace, baireSpace, space_productTopologicalSpace]
        exact hbSpace
      have hEq : b ‘ n = y ‘ n := by simpa only [mem_singleton_iff] using hbEq
      exact pair_mem_universalOpenCodeRelation.mpr
        ⟨hT.member_subset_space (hB.basisCodeValue_open hT _) a ha,
          hbFun, n, hn, by simpa only [hEq] using ha⟩

/-- The open universal-set theorem, with parameters in Baire space, in `ZF`. -/
theorem IsSecondCountable.exists_universal_open {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R ∈ Topology.topology (binaryProductSpace T (baireSpace : V)),
      ∀ U ∈ Topology.topology T, ∃ y ∈ Topology.space (baireSpace : V),
        relationSection R (Topology.space T) y = U := by
  obtain ⟨B, ⟨e, he, hi⟩, hB⟩ := hSecond
  refine ⟨universalOpenCodeRelation (Topology.space T) e B,
    hB.universalOpenCodeRelation_open hT, fun U hU ↦ ?_⟩
  simpa only [space_baireSpace] using hB.exists_universalOpenCode_parameter hT he hi hU

theorem baireSpace_exists_universal_open :
    ∃ R ∈ Topology.topology (binaryProductSpace (baireSpace : V) baireSpace),
      ∀ U ∈ Topology.topology (baireSpace : V), ∃ y ∈ Topology.space (baireSpace : V),
        relationSection R (Topology.space (baireSpace : V)) y = U :=
  (baireSpace_isSecondCountable (V := V)).exists_universal_open baireSpace_isTopologicalSpace

/-! ### Universal Borel sets and Baire sequence coding -/

/-- A universal additive-level Borel set, parameterized by Baire space. -/
def IsUniversalBorelSigma (R T α : V) : Prop :=
  R ∈ borelSigma (binaryProductSpace T (baireSpace : V)) α ∧
    ∀ A ∈ borelSigma T α, ∃ y ∈ Topology.space (baireSpace : V),
      relationSection R (Topology.space T) y = A

/-- A universal multiplicative-level Borel set, parameterized by Baire space. -/
def IsUniversalBorelPi (R T α : V) : Prop :=
  R ∈ borelPi (binaryProductSpace T (baireSpace : V)) α ∧
    ∀ A ∈ borelPi T α, ∃ y ∈ Topology.space (baireSpace : V),
      relationSection R (Topology.space T) y = A

theorem IsUniversalBorelSigma.complement {R T α : V}
    (hR : IsUniversalBorelSigma R T α)
    (hSub : R ⊆ Topology.space T ×ˢ Topology.space (baireSpace : V)) :
    IsUniversalBorelPi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T α := by
  refine ⟨?_, fun A hA ↦ ?_⟩
  · apply mem_borelPi.mpr
    rw [space_binaryProductSpace]
    exact ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1,
      by rw [relativeComplement_involutive hSub]; exact hR.1⟩
  · obtain ⟨hAX, hAc⟩ := mem_borelPi.mp hA
    obtain ⟨y, hy, hEq⟩ := hR.2 _ hAc
    exact ⟨y, hy, by rw [relationSection_complement hy, hEq, relativeComplement_involutive hAX]⟩

theorem IsSecondCountable.exists_universal_borelSigma_zero {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsUniversalBorelSigma R T (∅ : V) := by
  simpa only [IsUniversalBorelSigma, borelSigma_zero] using hSecond.exists_universal_open hT

theorem IsSecondCountable.exists_universal_borelPi_zero {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsUniversalBorelPi R T (∅ : V) := by
  obtain ⟨R, hR⟩ := hSecond.exists_universal_borelSigma_zero hT
  have hOpen : R ∈ Topology.topology (binaryProductSpace T (baireSpace : V)) := by
    simpa only [borelSigma_zero] using hR.1
  have hSub := (binaryProductSpace_isTopologicalSpace hT
    (baireSpace_isTopologicalSpace (V := V))).member_subset_space hOpen
  exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩

theorem baireSpace_exists_universal_borelSigma_zero :
    ∃ R : V, IsUniversalBorelSigma R baireSpace ∅ := by
  simpa only [IsUniversalBorelSigma, borelSigma_zero] using
    (baireSpace_exists_universal_open (V := V))

theorem baireSpace_exists_universal_borelPi_zero :
    ∃ R : V, IsUniversalBorelPi R baireSpace ∅ :=
  (baireSpace_isSecondCountable (V := V)).exists_universal_borelPi_zero
    baireSpace_isTopologicalSpace

theorem HasCountableChoice.select_relationSection_parameters
    (hCC : HasCountableChoice V) {I X Y A R : V}
    (hI : I ≤# (ω : V))
    (hCodes : ∀ i ∈ I, ∃ y ∈ Y, relationSection (R ‘ i) X y = A ‘ i) :
    ∃ p ∈ Y ^ I, ∀ i ∈ I, relationSection (R ‘ i) X (p ‘ i) = A ‘ i :=
  hCC.select_definable_relation hI
    (fun i y ↦ relationSection (R ‘ i) X y = A ‘ i) (by zdef) hCodes

/-- The `n`-th row of a Baire parameter, decoded via a pairing `b` of natural numbers. -/
noncomputable def baireRow (b n y : V) : V :=
  sep ((ω : V) ×ˢ (ω : V)) (fun p ↦ kpair.π₂ p = y ‘ (b ‘ ⟨n, kpair.π₁ p⟩ₖ)) (by zdef)

instance baireRow.definable : ℒₛₑₜ-function₃[V] baireRow := by
  have hd : ℒₛₑₜ-relation₄[V] (fun R b n y ↦ ∀ p,
      p ∈ R ↔ p ∈ (ω : V) ×ˢ (ω : V) ∧ kpair.π₂ p = y ‘ (b ‘ ⟨n, kpair.π₁ p⟩ₖ)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireRow (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, baireRow, mem_sep_iff]

@[simp] theorem pair_mem_baireRow {b n y m k : V} :
    ⟨m, k⟩ₖ ∈ baireRow b n y ↔ m ∈ (ω : V) ∧ k ∈ (ω : V) ∧ k = y ‘ (b ‘ ⟨n, m⟩ₖ) := by
  simp only [baireRow, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRow_mem {b n y : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) :
    baireRow b n y ∈ (ω : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro m hm
  have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
  have hv := range_subset_of_mem_function hy _ (value_mem_range hy hbm)
  exact ⟨_, pair_mem_baireRow.mpr ⟨hm, hv, rfl⟩, fun _ hk ↦ (pair_mem_baireRow.mp hk).2.2⟩

theorem baireRow_value {b n y m : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) (hm : m ∈ (ω : V)) :
    (baireRow b n y) ‘ m = y ‘ (b ‘ ⟨n, m⟩ₖ) := by
  have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
  exact value_eq_of_kpair_mem (baireRow_mem hb hn hy)
    (pair_mem_baireRow.mpr ⟨hm, range_subset_of_mem_function hy _ (value_mem_range hy hbm), rfl⟩)

/-- Every internal sequence of Baire points can be packed into one Baire parameter. -/
theorem baireRow_simultaneously_surjective {b p : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hp : p ∈ ((ω : V) ^ (ω : V)) ^ (ω : V)) :
    ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), baireRow b n y = p ‘ n := by
  let F := fun k ↦ (p ‘ (kpair.π₁ ((inverse b) ‘ k))) ‘ (kpair.π₂ ((inverse b) ‘ k))
  have hFDef : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hInto : ∀ k ∈ (ω : V), F k ∈ (ω : V) := fun k hk ↦ by
    have hPair := range_subset_of_mem_function hb.symm.1 _ (value_mem_range hb.symm.1 hk)
    obtain ⟨n, hn, m, hm, he⟩ := mem_prod_iff.mp hPair
    dsimp only [F]
    rw [he, kpair.π₁_kpair, kpair.π₂_kpair]
    have hpn := range_subset_of_mem_function hp _ (value_mem_range hp hn)
    exact range_subset_of_mem_function hpn _ (value_mem_range hpn hm)
  let y := graphOfDefinable (ω : V) (ω : V) F hFDef
  have hy : y ∈ (ω : V) ^ (ω : V) := graphOfDefinable_mem_function hFDef hInto
  refine ⟨y, hy, fun n hn ↦ ?_⟩
  have hpn := range_subset_of_mem_function hp _ (value_mem_range hp hn)
  apply function_ext (baireRow_mem hb.1 hn hy) hpn
  intro m hm k _ hmk
  have hPair : ⟨n, m⟩ₖ ∈ (ω : V) ×ˢ (ω : V) := kpair_mem_iff.mpr ⟨hn, hm⟩
  have hbPair := range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 hPair)
  have hVal : y ‘ (b ‘ ⟨n, m⟩ₖ) = (p ‘ n) ‘ m := by
    rw [value_graphOfDefinable hFDef hInto hbPair]
    dsimp only [F]
    rw [hb.inverse_value_value hPair, kpair.π₁_kpair, kpair.π₂_kpair]
  have hkVal : k = (p ‘ n) ‘ m := (pair_mem_baireRow.mp hmk).2.2.trans hVal
  obtain ⟨z, _, hmz⟩ := exists_of_mem_function hpn m hm
  exact (hkVal.trans (value_eq_of_kpair_mem hpn hmz)).symm ▸ hmz

/-- The internal function sending each Baire parameter to its `n`-th row. -/
noncomputable def baireRowMap (b n : V) : V :=
  sep (((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ kpair.π₂ p = baireRow b n (kpair.π₁ p)) (by zdef)

instance baireRowMap.definable : ℒₛₑₜ-function₂[V] baireRowMap := by
  have hd : ℒₛₑₜ-relation₃[V] (fun f b n ↦ ∀ p,
      p ∈ f ↔ p ∈ ((ω : V) ^ (ω : V)) ×ˢ ((ω : V) ^ (ω : V)) ∧
        kpair.π₂ p = baireRow b n (kpair.π₁ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = baireRowMap (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, baireRowMap, mem_sep_iff]

@[simp] theorem pair_mem_baireRowMap {b n y z : V} :
    ⟨y, z⟩ₖ ∈ baireRowMap b n ↔
      y ∈ (ω : V) ^ (ω : V) ∧ z ∈ (ω : V) ^ (ω : V) ∧ z = baireRow b n y := by
  simp only [baireRowMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRowMap_mem {b n : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) :
    baireRowMap b n ∈ ((ω : V) ^ (ω : V)) ^ ((ω : V) ^ (ω : V)) := by
  apply mem_function.intro sep_subset
  intro y hy
  exact ⟨_, pair_mem_baireRowMap.mpr ⟨hy, baireRow_mem hb hn hy, rfl⟩,
    fun _ hz ↦ (pair_mem_baireRowMap.mp hz).2.2⟩

theorem baireRowMap_value {b n y : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) (hy : y ∈ (ω : V) ^ (ω : V)) :
    (baireRowMap b n) ‘ y = baireRow b n y :=
  value_eq_of_kpair_mem (baireRowMap_mem hb hn)
    (pair_mem_baireRowMap.mpr ⟨hy, baireRow_mem hb hn hy, rfl⟩)

theorem baireRowMap_continuous {b n : V} (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V)))
    (hn : n ∈ (ω : V)) :
    IsContinuousMap (baireRowMap b n) (baireSpace : V) baireSpace := by
  have hF := baireFamily_isTopologicalFamilyOn (V := V)
  have hSub := productSubbasis_isSubbasis_unconditional (baireFamily : V) (ω : V)
  have : IsNonempty (ω : V) := ⟨0, zero_mem_ω⟩
  apply isContinuousMap_of_subbasis (B := productSubbasis (baireFamily : V) (ω : V))
    baireSpace_isTopologicalSpace
  · simpa only [space_baireSpace] using baireRowMap_mem hb hn
  · simp only [baireSpace, topology_productTopologicalSpace,
      space_productTopologicalSpace, productTopology]
  · intro U hU
    exact mem_power_iff.mpr (by
      simpa only [baireSpace, space_productTopologicalSpace] using
        (mem_productSubbasis_or_carrier_iff.mp hU).1)
  · intro C hC
    obtain ⟨_, m, hm, U, hU, rfl⟩ := (mem_productSubbasis_iff hF).mp hC
    have hbm := range_subset_of_mem_function hb _ (value_mem_range hb (kpair_mem_iff.mpr ⟨hn, hm⟩))
    have hEq : filterPreimage (baireRowMap b n) (Topology.space (baireSpace : V))
        (productCylinder (baireFamily : V) (ω : V) m U) =
        productCylinder (baireFamily : V) (ω : V) (b ‘ ⟨n, m⟩ₖ) U := by
      ext y
      simp only [mem_filterPreimage, mem_productCylinder_iff]
      constructor
      · intro hy
        have hyFun : y ∈ (ω : V) ^ (ω : V) := by simpa only [space_baireSpace] using hy.1
        refine ⟨by simpa only [baireSpace, space_productTopologicalSpace] using hy.1, ?_⟩
        simpa only [baireRowMap_value hb hn hyFun, baireRow_value hb hn hyFun hm] using hy.2.2
      · intro hy
        have hyS : y ∈ Topology.space (baireSpace : V) := by
          simpa only [baireSpace, space_productTopologicalSpace] using hy.1
        have hyFun : y ∈ (ω : V) ^ (ω : V) := by simpa only [space_baireSpace] using hyS
        refine ⟨hyS, ?_, ?_⟩
        · rw [baireRowMap_value hb hn hyFun]
          have hm' : baireRow b n y ∈ Topology.space (baireSpace : V) := by
            simpa only [space_baireSpace] using baireRow_mem hb hn hyFun
          simpa only [baireSpace, space_productTopologicalSpace] using hm'
        · simpa only [baireRowMap_value hb hn hyFun, baireRow_value hb hn hyFun hm] using hy.2
    rw [hEq, baireSpace, topology_productTopologicalSpace, productTopology]
    refine hSub.mem_subbasisTopology (hF.productCylinder_mem_subbasis hbm ?_)
    simpa only [baireFamily, constantDiscreteFamily_value (ω : V) hbm,
      constantDiscreteFamily_value (ω : V) hm] using hU

theorem exists_baire_sequence_coding :
    ∃ b : V, Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V) ∧
      (∀ n ∈ (ω : V), IsContinuousMap (baireRowMap b n) (baireSpace : V) baireSpace) ∧
      ∀ p ∈ ((ω : V) ^ (ω : V)) ^ (ω : V),
        ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V), baireRow b n y = p ‘ n := by
  obtain ⟨b, hb⟩ := (prod_cardEQ_self_of_isCardinal_of_ω_subset
    (V := V) isCardinal_ω (subset_refl (ω : V))).exists_bijective
  exact ⟨b, hb, fun _ hn ↦ baireRowMap_continuous hb.1 hn,
    fun _ hp ↦ baireRow_simultaneously_surjective hb hp⟩

theorem HasCountableChoice.pack_relationSection_parameters
    (hCC : HasCountableChoice V) {b X A R : V}
    (hb : Bijective b ((ω : V) ×ˢ (ω : V)) (ω : V))
    (hCodes : ∀ n ∈ (ω : V), ∃ z ∈ (ω : V) ^ (ω : V),
      relationSection (R ‘ n) X z = A ‘ n) :
    ∃ y ∈ (ω : V) ^ (ω : V), ∀ n ∈ (ω : V),
      relationSection (R ‘ n) X (baireRow b n y) = A ‘ n := by
  obtain ⟨p, hp, hSections⟩ := hCC.select_relationSection_parameters (CardLE.refl (ω : V)) hCodes
  obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
  exact ⟨y, hy, fun n hn ↦ by rw [hRows n hn]; exact hSections n hn⟩

/-! ### Successor and countable-ordinal universal Borel sets -/

/-- Existential quantification over the rows of a Baire parameter. -/
noncomputable def baireRowUnion (X b Q : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ∃ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ Q) (by zdef)

@[simp] theorem pair_mem_baireRowUnion {X b Q x y : V} :
    ⟨x, y⟩ₖ ∈ baireRowUnion X b Q ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧ ∃ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ Q := by
  simp only [baireRowUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem baireRowUnion_mem_borelSigma_succ {T b Q α : V}
    (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V))) (hα : IsOrdinal α)
    (hT : IsTopologicalSpace T)
    (hQ : Q ∈ borelPi (binaryProductSpace T (baireSpace : V)) α) :
    baireRowUnion (Topology.space T) b Q ∈
      borelSigma (binaryProductSpace T (baireSpace : V)) (succ α) := by
  let P := binaryProductSpace T (baireSpace : V)
  let F := fun n ↦ filterPreimage
    (binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
      (Topology.space (baireSpace : V)) (baireRowMap b n)) (Topology.space P) Q
  have hFPi (n : V) (hn : n ∈ (ω : V)) : F n ∈ borelPi P α :=
    ((baireRowMap_continuous hb hn).binarySecondMap hT
      baireSpace_isTopologicalSpace).borelPi_preimage hα hQ
  have hFDef : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hFMap : ∀ n ∈ (ω : V), F n ∈ ℘ (Topology.space P) :=
    fun n hn ↦ mem_power_iff.mpr (mem_borelPi.mp (hFPi n hn)).1
  let g := graphOfDefinable (ω : V) (℘ (Topology.space P)) F hFDef
  have hg : g ∈ (℘ (Topology.space P)) ^ (ω : V) := graphOfDefinable_mem_function hFDef hFMap
  have hPair (x y n : V) (hx : x ∈ Topology.space T)
      (hy : y ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
      ⟨x, y⟩ₖ ∈ F n ↔ ⟨x, baireRow b n y⟩ₖ ∈ Q := by
    have hyB : y ∈ Topology.space (baireSpace : V) := by simpa only [space_baireSpace] using hy
    have hf := (baireRowMap_continuous hb hn).1
    simp only [F, mem_filterPreimage, P, space_binaryProductSpace, kpair_mem_iff,
      binarySecondMap_value hf hx hyB, baireRowMap_value hb hn hy, hx, hyB, true_and]
  have hEq : baireRowUnion (Topology.space T) b Q = ⋃ˢ range g := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨_, _, n, hn, hxy⟩ := pair_mem_baireRowUnion.mp hp
      exact mem_sUnion_iff.mpr ⟨F n,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, hFMap n hn, rfl⟩),
        (hPair x y n hx hy hn).mpr hxy⟩
    · intro hp
      obtain ⟨O, hO, hpO⟩ := mem_sUnion_iff.mp hp
      obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
      obtain ⟨hn, _, hOE⟩ := kpair_mem_graphOfDefinable_iff.mp hnO
      rw [hOE] at hpO
      have hpP := (mem_borelPi.mp (hFPi n hn)).1 p hpO
      have hpProd : p ∈ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) := by
        simpa only [P, space_binaryProductSpace, space_baireSpace] using hpP
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
      exact pair_mem_baireRowUnion.mpr ⟨hx, hy, n, hn, (hPair x y n hx hy hn).mp hpO⟩
  have : IsOrdinal α := hα
  have hne : succ α ≠ ∅ := fun he ↦ not_mem_empty (he ▸ mem_succ_self α)
  refine (mem_borelSigma_of_nonzero IsOrdinal.succ hne).mpr ⟨?_, range g,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg (CardLE.refl _), hEq, fun O hO ↦ ?_⟩
  · simpa only [space_binaryProductSpace, space_baireSpace] using
      (show baireRowUnion (Topology.space T) b Q ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) from
        sep_subset)
  · obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
    obtain ⟨hn, _, hOE⟩ := kpair_mem_graphOfDefinable_iff.mp hnO
    exact ⟨α, mem_succ_self α, hOE ▸ hFPi n hn⟩

theorem IsUniversalBorelPi.exists_universal_successor {Q T α : V}
    (hQ : IsUniversalBorelPi Q T α) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hCC : HasCountableChoice V) :
    ∃ R, IsUniversalBorelSigma R T (succ α) := by
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨baireRowUnion (Topology.space T) b Q,
    baireRowUnion_mem_borelSigma_succ hb.1 hα hT hQ.1, fun A hA ↦ ?_⟩
  rw [borelSigma_succ_of_open_subset_first hOpen hα] at hA
  obtain ⟨hAX, K, hKsub, hKc, hAK⟩ := mem_countableUnionFamily.mp hA
  have hEmpty : (∅ : V) ∈ borelPi T α := by
    refine mem_borelPi.mpr ⟨empty_subset _, ?_⟩
    simp only [sdiff_empty]
    exact borelSigma_mono_of_open_subset_first hOpen (show IsOrdinal (∅ : V) from inferInstance)
      hα (empty_subset _) _ (by simpa only [borelSigma_zero] using hT.space_mem_topology)
  have hNonemptyFamily : ∃ L, IsNonempty L ∧ L ⊆ borelPi T α ∧ L ≤# (ω : V) ∧ A = ⋃ˢ L := by
    by_cases hKne : IsNonempty K
    · exact ⟨K, hKne, hKsub, hKc, hAK⟩
    · have hKe : K = ∅ := subset_antisymm (fun x hx ↦ (hKne ⟨x, hx⟩).elim) (empty_subset _)
      refine ⟨{∅}, ⟨∅, by simp⟩, fun _ hU ↦ (mem_singleton_iff.mp hU).symm ▸ hEmpty,
        (IsFinite.singleton (∅ : V)).cardLE_of_omega_subset (subset_refl _),
        by simpa [hKe] using hAK⟩
  obtain ⟨L, hLne, hLsub, hLc, hAL⟩ := hNonemptyFamily
  obtain ⟨a, ha, hRange⟩ := exists_surjection_of_cardLE hLne hLc
  obtain ⟨p, hp, hSections⟩ := hCC.select_definable_relation (CardLE.refl (ω : V))
    (Y := (ω : V) ^ (ω : V)) (fun n z ↦ relationSection Q (Topology.space T) z = a ‘ n)
    (by zdef) fun n hn ↦ by
      simpa only [space_baireSpace] using
        hQ.2 _ (hLsub _ (range_subset_of_mem_function ha _ (value_mem_range ha hn)))
  obtain ⟨y, hy, hRows⟩ := baireRow_simultaneously_surjective hb hp
  refine ⟨y, by simpa only [space_baireSpace] using hy, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, _, n, hn, hxn⟩ := pair_mem_baireRowUnion.mp (mem_relationSection.mp hx).2
    have hxSection := mem_relationSection.mpr ⟨hxX, hxn⟩
    rw [hRows n hn, hSections n hn] at hxSection
    rw [hAL]
    exact mem_sUnion_iff.mpr ⟨a ‘ n,
      range_subset_of_mem_function ha _ (value_mem_range ha hn), hxSection⟩
  · intro hx
    have hxX := hAX x hx
    rw [hAL] at hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnU⟩ := mem_range_iff.mp (hRange.symm ▸ hU)
    have hn := (mem_of_mem_functions ha hnU).1
    have hv := value_eq_of_kpair_mem ha hnU
    have hxSection : x ∈ relationSection Q (Topology.space T) (baireRow b n y) := by
      rw [hRows n hn, hSections n hn, hv]
      exact hxU
    exact mem_relationSection.mpr ⟨hxX, pair_mem_baireRowUnion.mpr
      ⟨hxX, hy, n, hn, (mem_relationSection.mp hxSection).2⟩⟩

theorem IsUniversalBorelSigma.exists_universal_successor {R T α : V}
    (hR : IsUniversalBorelSigma R T α) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hCC : HasCountableChoice V) :
    ∃ U, IsUniversalBorelSigma U T (succ α) := by
  have hP := binaryProductSpace_isTopologicalSpace hT (baireSpace_isTopologicalSpace (V := V))
  have hSub := (borelSets_isSigmaAlgebra (binaryProductSpace T (baireSpace : V))).1.subset_space R
    (hP.borelSigma_subset_borelSets hα R hR.1)
  have hComp := hR.complement (by simpa only [space_binaryProductSpace] using hSub)
  exact hComp.exists_universal_successor hT hOpen hα hCC

theorem baireSpace_open_subset_borelSigma_first :
    Topology.topology (baireSpace : V) ⊆ borelSigma (baireSpace : V) (succ ∅) := by
  have hM := baireMetricSpace_isPolishMetricSpace (V := V)
  have h := hM.1.1.open_subset_borelSigma_first (hM.1.1.secondCountable_of_separable hM.2)
  change Topology.topology (Metric.topologicalSpace (baireMetricSpace : V)) ⊆
    borelSigma (Metric.topologicalSpace (baireMetricSpace : V)) (succ ∅) at h
  simpa only [baireMetricSpace_topologicalSpace_eq] using h

theorem baireSpace_exists_universal_borelSigma_succ {α : V}
    (hCC : HasCountableChoice V) (hα : IsOrdinal α)
    (hUniversal : ∃ R : V, IsUniversalBorelSigma R baireSpace α) :
    ∃ R : V, IsUniversalBorelSigma R baireSpace (succ α) := by
  obtain ⟨R, hR⟩ := hUniversal
  exact hR.exists_universal_successor baireSpace_isTopologicalSpace
    baireSpace_open_subset_borelSigma_first hα hCC

theorem baireSpace_exists_universal_borelSigma_one (hCC : HasCountableChoice V) :
    ∃ R : V, IsUniversalBorelSigma R baireSpace (succ ∅) :=
  baireSpace_exists_universal_borelSigma_succ hCC (show IsOrdinal (∅ : V) from inferInstance)
    baireSpace_exists_universal_borelSigma_zero

/-- A union of sections with a possibly different relation in each row. -/
noncomputable def varyingBaireRowUnion (X b Q : V) : V :=
  sep (X ×ˢ ((ω : V) ^ (ω : V)))
    (fun p ↦ ∃ n ∈ (ω : V), ⟨kpair.π₁ p, baireRow b n (kpair.π₂ p)⟩ₖ ∈ Q ‘ n) (by zdef)

@[simp] theorem pair_mem_varyingBaireRowUnion {X b Q x y : V} :
    ⟨x, y⟩ₖ ∈ varyingBaireRowUnion X b Q ↔
      x ∈ X ∧ y ∈ (ω : V) ^ (ω : V) ∧
        ∃ n ∈ (ω : V), ⟨x, baireRow b n y⟩ₖ ∈ Q ‘ n := by
  simp only [varyingBaireRowUnion, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem varyingBaireRowUnion_mem_borelSigma {T b Q α : V}
    (hb : b ∈ (ω : V) ^ ((ω : V) ×ˢ (ω : V))) (hα : IsOrdinal α) (hne : α ≠ ∅)
    (hT : IsTopologicalSpace T)
    (hQ : ∀ n ∈ (ω : V), ∃ β ∈ α, Q ‘ n ∈ borelPi (binaryProductSpace T (baireSpace : V)) β) :
    varyingBaireRowUnion (Topology.space T) b Q ∈
      borelSigma (binaryProductSpace T (baireSpace : V)) α := by
  let P := binaryProductSpace T (baireSpace : V)
  let F := fun n ↦ filterPreimage
    (binarySecondMap (Topology.space T) (Topology.space (baireSpace : V))
      (Topology.space (baireSpace : V)) (baireRowMap b n)) (Topology.space P) (Q ‘ n)
  have hFPi (n : V) (hn : n ∈ (ω : V)) : ∃ β ∈ α, F n ∈ borelPi P β := by
    obtain ⟨β, hβ, hQβ⟩ := hQ n hn
    exact ⟨β, hβ, ((baireRowMap_continuous hb hn).binarySecondMap hT
      baireSpace_isTopologicalSpace).borelPi_preimage (hα.of_mem hβ) hQβ⟩
  have hFSub (n : V) (hn : n ∈ (ω : V)) : F n ⊆ Topology.space P := by
    obtain ⟨_, _, hβ⟩ := hFPi n hn
    exact (mem_borelPi.mp hβ).1
  have hFDef : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hFMap : ∀ n ∈ (ω : V), F n ∈ ℘ (Topology.space P) :=
    fun n hn ↦ mem_power_iff.mpr (hFSub n hn)
  let g := graphOfDefinable (ω : V) (℘ (Topology.space P)) F hFDef
  have hg : g ∈ (℘ (Topology.space P)) ^ (ω : V) := graphOfDefinable_mem_function hFDef hFMap
  have hPair (x y n : V) (hx : x ∈ Topology.space T)
      (hy : y ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
      ⟨x, y⟩ₖ ∈ F n ↔ ⟨x, baireRow b n y⟩ₖ ∈ Q ‘ n := by
    have hyB : y ∈ Topology.space (baireSpace : V) := by simpa only [space_baireSpace] using hy
    have hf := (baireRowMap_continuous hb hn).1
    simp only [F, mem_filterPreimage, P, space_binaryProductSpace, kpair_mem_iff,
      binarySecondMap_value hf hx hyB, baireRowMap_value hb hn hy, hx, hyB, true_and]
  have hEq : varyingBaireRowUnion (Topology.space T) b Q = ⋃ˢ range g := by
    ext p
    constructor
    · intro hp
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hp).1
      obtain ⟨_, _, n, hn, hxy⟩ := pair_mem_varyingBaireRowUnion.mp hp
      exact mem_sUnion_iff.mpr ⟨F n,
        mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hn, hFMap n hn, rfl⟩),
        (hPair x y n hx hy hn).mpr hxy⟩
    · intro hp
      obtain ⟨O, hO, hpO⟩ := mem_sUnion_iff.mp hp
      obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
      obtain ⟨hn, _, hOE⟩ := kpair_mem_graphOfDefinable_iff.mp hnO
      rw [hOE] at hpO
      have hpProd : p ∈ Topology.space T ×ˢ ((ω : V) ^ (ω : V)) := by
        simpa only [P, space_binaryProductSpace, space_baireSpace] using hFSub n hn p hpO
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
      exact pair_mem_varyingBaireRowUnion.mpr ⟨hx, hy, n, hn, (hPair x y n hx hy hn).mp hpO⟩
  refine (mem_borelSigma_of_nonzero hα hne).mpr ⟨?_, range g,
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg (CardLE.refl _), hEq, fun O hO ↦ ?_⟩
  · simpa only [space_binaryProductSpace, space_baireSpace] using
      (show varyingBaireRowUnion (Topology.space T) b Q ⊆ Topology.space T ×ˢ ((ω : V) ^ (ω : V))
        from sep_subset)
  · obtain ⟨n, hnO⟩ := mem_range_iff.mp hO
    obtain ⟨hn, _, hOE⟩ := kpair_mem_graphOfDefinable_iff.mp hnO
    obtain ⟨β, hβ, hPi⟩ := hFPi n hn
    exact ⟨β, hβ, hOE ▸ hPi⟩

theorem varyingBaireRowUnion_section_eq {X b Q a y : V}
    (hy : y ∈ (ω : V) ^ (ω : V)) (ha : a ∈ (℘ X) ^ (ω : V))
    (hSections : ∀ n ∈ (ω : V), relationSection (Q ‘ n) X (baireRow b n y) = a ‘ n) :
    relationSection (varyingBaireRowUnion X b Q) X y = ⋃ˢ range a := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, _, n, hn, hxn⟩ := pair_mem_varyingBaireRowUnion.mp (mem_relationSection.mp hx).2
    have hxS := mem_relationSection.mpr ⟨hxX, hxn⟩
    rw [hSections n hn] at hxS
    exact mem_sUnion_iff.mpr ⟨a ‘ n, value_mem_range ha hn, hxS⟩
  · intro hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    obtain ⟨n, hnU⟩ := mem_range_iff.mp hU
    have hn := (mem_of_mem_functions ha hnU).1
    have hUeq := value_eq_of_kpair_mem ha hnU
    have hxS : x ∈ relationSection (Q ‘ n) X (baireRow b n y) := by
      rw [hSections n hn, hUeq]; exact hxU
    obtain ⟨hxX, hxQ⟩ := mem_relationSection.mp hxS
    exact mem_relationSection.mpr ⟨hxX, pair_mem_varyingBaireRowUnion.mpr ⟨hxX, hy, n, hn, hxQ⟩⟩

private theorem universalBorelPi_fixed_definable (T : V) :
    ℒₛₑₜ-relation[V] (fun β R ↦ IsUniversalBorelPi R T β) := by
  unfold IsUniversalBorelPi; zdef

private theorem empty_mem_borelPi_of_open_subset_first {T β : V}
    (hT : IsTopologicalSpace T) (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hβ : IsOrdinal β) : (∅ : V) ∈ borelPi T β := by
  refine mem_borelPi.mpr ⟨empty_subset _, ?_⟩
  simp only [sdiff_empty]
  exact borelSigma_mono_of_open_subset_first hOpen (show IsOrdinal (∅ : V) from inferInstance)
    hβ (empty_subset _) _ (by simpa only [borelSigma_zero] using hT.space_mem_topology)

private noncomputable def conditionalBorelPiece (K T x l : V) : V := by
  classical
  exact if x ∈ K ∧ x ∈ borelPi T l then x else ∅

private instance conditionalBorelPiece.definable :
    ℒₛₑₜ-function₄[V] conditionalBorelPiece := by
  have hd : ℒₛₑₜ-relation₅[V] (fun z K T x l ↦
      ((x ∈ K ∧ x ∈ borelPi T l) ∧ z = x) ∨
      (¬ (x ∈ K ∧ x ∈ borelPi T l) ∧ z = ∅)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = conditionalBorelPiece (v 1) (v 2) (v 3) (v 4) ↔ _
  classical
  unfold conditionalBorelPiece
  split_ifs <;> simp_all

/-- Enumerating all earlier levels with countably many slots per level handles successors and
limits uniformly. -/
theorem exists_universal_borelSigma_of_countable_predecessors {T α : V}
    (hCC : HasCountableChoice V) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hα : IsOrdinal α) (hne : α ≠ ∅) (hc : α ≤# (ω : V))
    (hEarlier : ∀ β ∈ α, ∃ R, IsUniversalBorelPi R T β) :
    ∃ R, IsUniversalBorelSigma R T α := by
  let P := binaryProductSpace T (baireSpace : V)
  obtain ⟨q, hq, hqU⟩ := hCC.select_definable_relation hc
    (Y := ℘ (Topology.space P)) (fun β R ↦ IsUniversalBorelPi R T β)
    (universalBorelPi_fixed_definable T) fun β hβ ↦ by
      obtain ⟨R, hR⟩ := hEarlier β hβ
      exact ⟨R, mem_power_iff.mpr (mem_borelPi.mp hR.1).1, hR⟩
  have hProd : α ×ˢ (ω : V) ≤# (ω : V) := (hc.prod (CardLE.refl _)).trans
    (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)).le
  have hαne : IsNonempty α := by
    by_contra hh
    exact hne (subset_antisymm (fun x hx ↦ (hh ⟨x, hx⟩).elim) (empty_subset _))
  obtain ⟨β₀, hβ₀⟩ := hαne
  obtain ⟨c, hcFun, hcRange⟩ := exists_surjection_of_cardLE
    (show IsNonempty (α ×ˢ (ω : V)) from ⟨⟨β₀, ∅⟩ₖ, kpair_mem_iff.mpr ⟨hβ₀, zero_mem_ω⟩⟩) hProd
  let level := fun n ↦ kpair.π₁ (c ‘ n)
  have hLevel (n : V) (hn : n ∈ (ω : V)) : level n ∈ α := by
    obtain ⟨β, hβ, _, _, he⟩ := mem_prod_iff.mp
      (range_subset_of_mem_function hcFun _ (value_mem_range hcFun hn))
    simp only [level, he, kpair.π₁_kpair]; exact hβ
  have hQDef : ℒₛₑₜ-function₁[V] (fun n ↦ q ‘ (level n)) := by unfold level; zdef
  have hQMap : ∀ n ∈ (ω : V), q ‘ (level n) ∈ ℘ (Topology.space P) :=
    fun n hn ↦ range_subset_of_mem_function hq _ (value_mem_range hq (hLevel n hn))
  let Q := graphOfDefinable (ω : V) (℘ (Topology.space P)) (fun n ↦ q ‘ (level n)) hQDef
  have hQ : Q ∈ (℘ (Topology.space P)) ^ (ω : V) := graphOfDefinable_mem_function hQDef hQMap
  have hQv (n : V) (hn : n ∈ (ω : V)) : Q ‘ n = q ‘ (level n) :=
    value_graphOfDefinable hQDef hQMap hn
  have hQU (n : V) (hn : n ∈ (ω : V)) : IsUniversalBorelPi (Q ‘ n) T (level n) :=
    (hQv n hn).symm ▸ hqU _ (hLevel n hn)
  obtain ⟨b, hb, _, _⟩ := exists_baire_sequence_coding (V := V)
  refine ⟨varyingBaireRowUnion (Topology.space T) b Q,
    varyingBaireRowUnion_mem_borelSigma hb.1 hα hne hT
      (fun n hn ↦ ⟨level n, hLevel n hn, (hQU n hn).1⟩), fun A hA ↦ ?_⟩
  obtain ⟨_, K, hKc, hAK, hKlevels⟩ := (mem_borelSigma_of_nonzero hα hne).mp hA
  obtain ⟨e, he, hei⟩ := hKc
  have hInv := inverse_mem_function he hei
  have hInvVal (B : V) (hB : B ∈ K) : (inverse e) ‘ (e ‘ B) = B := by
    obtain ⟨k, _, hBk⟩ := exists_of_mem_function he B hB
    rw [value_eq_of_kpair_mem he hBk]
    exact value_eq_of_kpair_mem hInv (kpair_mem_inverse_iff.mpr hBk)
  let d := fun n ↦ (inverse e) ‘ (kpair.π₂ (c ‘ n))
  let D := fun n ↦ conditionalBorelPiece K T (d n) (level n)
  have hEmpty (n : V) (hn : n ∈ (ω : V)) : (∅ : V) ∈ borelPi T (level n) :=
    empty_mem_borelPi_of_open_subset_first hT hOpen (hα.of_mem (hLevel n hn))
  have hDPi (n : V) (hn : n ∈ (ω : V)) : D n ∈ borelPi T (level n) := by
    classical
    dsimp only [D, conditionalBorelPiece]
    split_ifs with hh
    · exact hh.2
    · exact hEmpty n hn
  have hDDef : ℒₛₑₜ-function₁[V] D := by unfold D d level; zdef
  have haMap : ∀ n ∈ (ω : V), D n ∈ ℘ (Topology.space T) :=
    fun n hn ↦ mem_power_iff.mpr (mem_borelPi.mp (hDPi n hn)).1
  let a := graphOfDefinable (ω : V) (℘ (Topology.space T)) D hDDef
  have ha : a ∈ (℘ (Topology.space T)) ^ (ω : V) := graphOfDefinable_mem_function hDDef haMap
  have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n = D n := value_graphOfDefinable hDDef haMap hn
  have hUnion : ⋃ˢ range a = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨n, hnB⟩ := mem_range_iff.mp hB
      obtain ⟨_, _, hBE⟩ := kpair_mem_graphOfDefinable_iff.mp hnB
      rw [hBE] at hxB
      classical
      dsimp only [D, conditionalBorelPiece] at hxB
      split_ifs at hxB with hh
      · rw [hAK]
        exact mem_sUnion_iff.mpr ⟨d n, hh.1, hxB⟩
      · exact (not_mem_empty hxB).elim
    · intro hx
      rw [hAK] at hx
      obtain ⟨B, hB, hxB⟩ := mem_sUnion_iff.mp hx
      obtain ⟨β, hβ, hBβ⟩ := hKlevels B hB
      have hk := range_subset_of_mem_function he _ (value_mem_range he hB)
      have hPair : ⟨β, e ‘ B⟩ₖ ∈ range c := hcRange.symm ▸ kpair_mem_iff.mpr ⟨hβ, hk⟩
      obtain ⟨n, hnPair⟩ := mem_range_iff.mp hPair
      have hn := (mem_of_mem_functions hcFun hnPair).1
      have hcv := value_eq_of_kpair_mem hcFun hnPair
      have hdv : d n = B := by dsimp only [d]; rw [hcv, kpair.π₂_kpair, hInvVal B hB]
      have hlv : level n = β := by dsimp only [level]; rw [hcv, kpair.π₁_kpair]
      have hDv : D n = B := by
        classical
        simp only [D, conditionalBorelPiece, hdv, hlv, hB, hBβ, and_self, ite_true]
      exact mem_sUnion_iff.mpr ⟨a ‘ n, value_mem_range ha hn, by rw [hav n hn, hDv]; exact hxB⟩
  obtain ⟨y, hy, hSections⟩ := hCC.pack_relationSection_parameters hb (X := Topology.space T)
    (A := a) (R := Q) fun n hn ↦ by
      rw [hav n hn]
      simpa only [space_baireSpace] using (hQU n hn).2 _ (hDPi n hn)
  exact ⟨y, by simpa only [space_baireSpace] using hy,
    (varyingBaireRowUnion_section_eq hy ha hSections).trans hUnion⟩

private theorem universalBorelSigma_countable_definable (T : V) :
    ℒₛₑₜ-predicate[V] (fun α ↦ α ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T α) := by
  unfold IsUniversalBorelSigma; zdef

theorem IsSecondCountable.exists_universal_borelSigma_countable {T α : V}
    (hSecond : IsSecondCountable T) (hT : IsTopologicalSpace T)
    (hOpen : Topology.topology T ⊆ borelSigma T (succ ∅))
    (hCC : HasCountableChoice V) (hα : IsOrdinal α) (hc : α ≤# (ω : V)) :
    ∃ R, IsUniversalBorelSigma R T α := by
  have hall : ∀ γ : Ordinal V, γ.val ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T γ.val := by
    apply transfinite_induction
      (P := fun γ ↦ γ ≤# (ω : V) → ∃ R, IsUniversalBorelSigma R T γ)
      (universalBorelSigma_countable_definable T)
    intro γ ih hγc
    by_cases hz : γ.val = ∅
    · rw [hz]
      exact hSecond.exists_universal_borelSigma_zero hT
    refine exists_universal_borelSigma_of_countable_predecessors hCC hT hOpen γ.ordinal hz hγc
      fun β hβ ↦ ?_
    have hβo := γ.ordinal.of_mem hβ
    obtain ⟨R, hR⟩ := ih ⟨β, hβo⟩ (Ordinal.lt_def.mpr hβ)
      ((cardLE_of_subset (γ.ordinal.transitive β hβ)).trans hγc)
    have hP := binaryProductSpace_isTopologicalSpace hT (baireSpace_isTopologicalSpace (V := V))
    have hSub := (borelSets_isSigmaAlgebra (binaryProductSpace T (baireSpace : V))).1.subset_space R
      (hP.borelSigma_subset_borelSets hβo R hR.1)
    exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩
  exact hall ⟨α, hα⟩ hc

theorem baireSpace_exists_universal_borelSigma (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ R, IsUniversalBorelSigma R (baireSpace : V) α :=
  (baireSpace_isSecondCountable (V := V)).exists_universal_borelSigma_countable
    baireSpace_isTopologicalSpace baireSpace_open_subset_borelSigma_first hCC
    ((hartogs_isOrdinal (ω : V)).of_mem hα) (cardLE_of_mem_hartogs hα)

theorem baireSpace_exists_universal_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ R, IsUniversalBorelPi R (baireSpace : V) α := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma hCC hα
  have hP := binaryProductSpace_isTopologicalSpace (baireSpace_isTopologicalSpace (V := V))
    (baireSpace_isTopologicalSpace (V := V))
  have hSub :=
    (borelSets_isSigmaAlgebra (binaryProductSpace (baireSpace : V) baireSpace)).1.subset_space R
      (hP.borelSigma_subset_borelSets ((hartogs_isOrdinal (ω : V)).of_mem hα) R hR.1)
  exact ⟨_, hR.complement (by simpa only [space_binaryProductSpace] using hSub)⟩

/-! ### Diagonalization and strictness of the Borel hierarchy -/

/-- The set of points whose diagonal pair is absent from `R`. -/
noncomputable def antiDiagonal (R X : V) : V :=
  sep X (fun x ↦ ⟨x, x⟩ₖ ∉ R) (by zdef)

@[simp] theorem mem_antiDiagonal {R X x : V} :
    x ∈ antiDiagonal R X ↔ x ∈ X ∧ ⟨x, x⟩ₖ ∉ R := mem_sep_iff

instance antiDiagonal.definable : ℒₛₑₜ-function₂[V] antiDiagonal := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A R X ↦ ∀ x, x ∈ A ↔ x ∈ X ∧ ⟨x, x⟩ₖ ∉ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = antiDiagonal (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_antiDiagonal]

theorem antiDiagonal_ne_relationSection {R X y : V} (hy : y ∈ X) :
    antiDiagonal R X ≠ relationSection R X y := by
  intro hEq
  by_cases hyy : ⟨y, y⟩ₖ ∈ R
  · have hySection := mem_relationSection.mpr ⟨hy, hyy⟩
    rw [← hEq] at hySection
    exact (mem_antiDiagonal.mp hySection).2 hyy
  · have hyAnti := mem_antiDiagonal.mpr ⟨hy, hyy⟩
    rw [hEq] at hyAnti
    exact hyy (mem_relationSection.mp hyAnti).2

theorem antiDiagonal_eq_complement_preimage (R X : V) :
    antiDiagonal R X = X \ filterPreimage (binaryDiagonalMap X) X R := by
  ext x
  simp only [mem_antiDiagonal, mem_sdiff_iff, mem_filterPreimage]
  constructor
  · intro hx
    exact ⟨hx.1, fun hp ↦ hx.2 (by simpa only [binaryDiagonalMap_value hx.1] using hp.2)⟩
  · intro hx
    exact ⟨hx.1, fun hxx ↦ hx.2 ⟨hx.1, by simpa only [binaryDiagonalMap_value hx.1] using hxx⟩⟩

theorem antiDiagonal_mem_borelPi {T R α : V} (hT : IsTopologicalSpace T)
    (hα : IsOrdinal α) (hR : R ∈ borelSigma (binaryProductSpace T T) α) :
    antiDiagonal R (Topology.space T) ∈ borelPi T α := by
  refine mem_borelPi.mpr ⟨sep_subset, ?_⟩
  rw [antiDiagonal_eq_complement_preimage,
    relativeComplement_involutive fun _ hx ↦ (mem_filterPreimage.mp hx).1]
  exact hT.binaryDiagonalMap_continuous.borelSigma_preimage hα hR

theorem IsUniversalBorelSigma.antiDiagonal_not_mem {R α : V}
    (hR : IsUniversalBorelSigma R (baireSpace : V) α) :
    antiDiagonal R (Topology.space (baireSpace : V)) ∉ borelSigma (baireSpace : V) α := by
  intro hA
  obtain ⟨y, hy, hSection⟩ := hR.2 _ hA
  exact antiDiagonal_ne_relationSection hy hSection.symm

theorem IsUniversalBorelSigma.exists_pi_not_sigma {R α : V}
    (hR : IsUniversalBorelSigma R (baireSpace : V) α) (hα : IsOrdinal α) :
    ∃ A, A ∈ borelPi (baireSpace : V) α ∧ A ∉ borelSigma (baireSpace : V) α :=
  ⟨antiDiagonal R (Topology.space (baireSpace : V)),
    antiDiagonal_mem_borelPi baireSpace_isTopologicalSpace hα hR.1, hR.antiDiagonal_not_mem⟩

theorem baireSpace_exists_borelPi_not_borelSigma (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ A, A ∈ borelPi (baireSpace : V) α ∧ A ∉ borelSigma (baireSpace : V) α := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma hCC hα
  exact hR.exists_pi_not_sigma ((hartogs_isOrdinal (ω : V)).of_mem hα)

theorem baireSpace_exists_borelSigma_not_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    ∃ A, A ∈ borelSigma (baireSpace : V) α ∧ A ∉ borelPi (baireSpace : V) α := by
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  obtain ⟨hAX, hComplement⟩ := mem_borelPi.mp hAPi
  refine ⟨Topology.space (baireSpace : V) \ A, hComplement, fun hPi ↦ ?_⟩
  have hA := (mem_borelPi.mp hPi).2
  rw [relativeComplement_involutive hAX] at hA
  exact hANot hA

theorem baireSpace_borelSigma_ne_borelPi (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelSigma (baireSpace : V) α ≠ borelPi (baireSpace : V) α := by
  obtain ⟨A, hA, hNot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  intro hEq
  exact hNot (hEq.symm ▸ hA)

theorem baireSpace_borelSigma_ssubset (hCC : HasCountableChoice V)
    {α β : V} (hβ : β ∈ hartogs (ω : V)) (hαβ : α ∈ β) :
    borelSigma (baireSpace : V) α ⊊ borelSigma (baireSpace : V) β := by
  have hβo := (hartogs_isOrdinal (ω : V)).of_mem hβ
  have hαo := hβo.of_mem hαβ
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC
    ((hartogs_isOrdinal (ω : V)).transitive β hβ α hαβ)
  have hAβ := borelPi_subset_borelSigma_of_mem hβo hαβ A hAPi
  exact ⟨borelSigma_mono_of_open_subset_first baireSpace_open_subset_borelSigma_first
    hαo hβo (hβo.transitive α hαβ), fun hEq ↦ hANot (hEq.symm ▸ hAβ)⟩

theorem baireSpace_borelPi_ssubset (hCC : HasCountableChoice V)
    {α β : V} (hβ : β ∈ hartogs (ω : V)) (hαβ : α ∈ β) :
    borelPi (baireSpace : V) α ⊊ borelPi (baireSpace : V) β := by
  have hβo := (hartogs_isOrdinal (ω : V)).of_mem hβ
  have hαo := hβo.of_mem hαβ
  obtain ⟨A, hASigma, hANot⟩ := baireSpace_exists_borelSigma_not_borelPi hCC
    ((hartogs_isOrdinal (ω : V)).transitive β hβ α hαβ)
  have hAβ := (baireSpace_isTopologicalSpace (V := V)).borelSigma_subset_borelPi_of_mem
    hβo hαβ A hASigma
  exact ⟨borelPi_mono_of_open_subset_first baireSpace_open_subset_borelSigma_first
    hαo hβo (hβo.transitive α hαβ), fun hEq ↦ hANot (hEq.symm ▸ hAβ)⟩

theorem baireSpace_exists_borelPi_zero_not_borelSigma_zero :
    ∃ A : V, A ∈ borelPi (baireSpace : V) (∅ : V) ∧ A ∉ borelSigma (baireSpace : V) (∅ : V) := by
  obtain ⟨R, hR⟩ := baireSpace_exists_universal_borelSigma_zero (V := V)
  exact hR.exists_pi_not_sigma (show IsOrdinal (∅ : V) from inferInstance)

theorem baireSpace_borelSigma_ssubset_borelSets (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelSigma (baireSpace : V) α ⊊ borelSets (baireSpace : V) := by
  have hαo := (hartogs_isOrdinal (ω : V)).of_mem hα
  obtain ⟨A, hAPi, hANot⟩ := baireSpace_exists_borelPi_not_borelSigma hCC hα
  have hT := baireSpace_isTopologicalSpace (V := V)
  exact ⟨hT.borelSigma_subset_borelSets hαo,
    fun hEq ↦ hANot (hEq.symm ▸ hT.borelPi_subset_borelSets hαo A hAPi)⟩

theorem baireSpace_borelPi_ssubset_borelSets (hCC : HasCountableChoice V)
    {α : V} (hα : α ∈ hartogs (ω : V)) :
    borelPi (baireSpace : V) α ⊊ borelSets (baireSpace : V) := by
  have hαo := (hartogs_isOrdinal (ω : V)).of_mem hα
  obtain ⟨A, hASigma, hANot⟩ := baireSpace_exists_borelSigma_not_borelPi hCC hα
  have hT := baireSpace_isTopologicalSpace (V := V)
  exact ⟨hT.borelPi_subset_borelSets hαo,
    fun hEq ↦ hANot (hEq.symm ▸ hT.borelSigma_subset_borelSets hαo A hASigma)⟩

end FFL.FirstOrder.SetTheory
