module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Saturation

/-!
# Infinite distributivity of Boolean algebras

This file develops infinite (`κ`- and `I`-indexed) distributivity for internal Boolean algebras
over `Z` / `ZF`:
- Matrix rows and branches (`booleanRowValues`, `booleanBranchValues`), distributive witnesses
  (`IsBooleanDistributiveWitness`), indexed distributivity (`BooleanIndexedDistributive`), and
  `κ`-distributivity (`IsCardinalDistributiveBooleanAlgebraOn`),
- Open-dense intersections (`booleanOpenIntersection`, `BooleanOpenDenseIntersectionProperty`),
  common partition refinements (`BooleanPartitionRefinementProperty`), and positive downward
  closures (`booleanDownwardClosure`),
- Equivalence of `I`-distributivity, open-dense intersection, and common partition refinement for
  complete Boolean algebras (`distributive_iff_openDenseIntersection`,
  `distributive_iff_partitionRefinement`, `cardinalDistributive_iff_openDenseIntersection`,
  `cardinalDistributive_iff_partitionRefinement`),
- Complete algebras of subsets (`IsCompleteAlgebraOfSubsetsOn`,
  `powerSet_isCompleteAlgebraOfSubsets`) and complete distributivity of complete set algebras
  (`indexedDistributive_of_complete_sets`, `powerSet_exists_distributive_booleanAlgebra`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Indexed distributivity, open-dense intersections, and partition refinements -/

section DistributivityZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Values in row `i` of matrix `a` with column-index family `J`. -/
noncomputable def booleanRowValues (B a J i : V) : V :=
  sep B (fun b ↦ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b) (by zdef)

/-- Values along the branch selected by the choice function `f ∈ ∏_{i ∈ I} J(i)`. -/
noncomputable def booleanBranchValues (B a I f : V) : V :=
  sep B (fun b ↦ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b) (by zdef)

@[simp] theorem mem_booleanRowValues {B a J i b : V} :
    b ∈ booleanRowValues B a J i ↔ b ∈ B ∧ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b := mem_sep_iff

@[simp] theorem mem_booleanBranchValues {B a I f b : V} :
    b ∈ booleanBranchValues B a I f ↔ b ∈ B ∧ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b := mem_sep_iff

instance booleanRowValues.definable : ℒₛₑₜ-function₄[V] booleanRowValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B a J i : V ↦
      ∀ b, b ∈ R ↔ b ∈ B ∧ ∃ k ∈ J ‘ i, a ‘ ⟨i, k⟩ₖ = b) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanRowValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanRowValues]

instance booleanBranchValues.definable : ℒₛₑₜ-function₄[V] booleanBranchValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B a I f : V ↦
      ∀ b, b ∈ R ↔ b ∈ B ∧ ∃ i ∈ I, a ‘ ⟨i, f ‘ i⟩ₖ = b) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanBranchValues (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanBranchValues]

def IsBooleanRowJoins (u J a I B m c z : V) : Prop :=
  u ∈ B ^ I ∧ ∀ i ∈ I, IsBooleanJoin B m c z (booleanRowValues B a J i) (u ‘ i)

def IsBooleanBranchMeets (v J a I B m c z : V) : Prop :=
  v ∈ B ^ indexedProduct J I ∧ ∀ f ∈ indexedProduct J I,
    IsBooleanMeet B m c z (booleanBranchValues B a I f) (v ‘ f)

instance IsBooleanRowJoins.definable : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦
    IsBooleanRowJoins (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsBooleanRowJoins
  refine Language.Definable.and (by zdef) (Language.Definable.all (Language.Definable.imp (by zdef)
    (Language.Definable.substitution
      (f := ![(fun v : Fin 9 → V ↦ v 5), (fun v ↦ v 6), (fun v ↦ v 7), (fun v ↦ v 8),
        (fun v ↦ booleanRowValues (v 5) (v 3) (v 2) (v 0)), (fun v ↦ value (v 1) (v 0))])
      IsBooleanJoin.definable ?_)))
  intro i
  fin_cases i <;> dsimp <;> first
    | exact Language.DefinableFunction₄.comp (F := booleanRowValues)
        (by zdef) (by zdef) (by zdef) (by zdef)
    | zdef

instance IsBooleanBranchMeets.definable : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦
    IsBooleanBranchMeets (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) := by
  unfold IsBooleanBranchMeets
  refine Language.Definable.and (by zdef) (Language.Definable.all (Language.Definable.imp (by zdef)
    (Language.Definable.substitution
      (f := ![(fun v : Fin 9 → V ↦ v 5), (fun v ↦ v 6), (fun v ↦ v 7), (fun v ↦ v 8),
        (fun v ↦ booleanBranchValues (v 5) (v 3) (v 4) (v 0)), (fun v ↦ value (v 1) (v 0))])
      IsBooleanMeet.definable ?_)))
  intro i
  fin_cases i <;> dsimp <;> first
    | exact Language.DefinableFunction₄.comp (F := booleanBranchValues)
        (by zdef) (by zdef) (by zdef) (by zdef)
    | zdef

/-- Witness for the `I`-indexed distributive law: row joins `u`, branch meets `v`,
meet of row joins `s`, and join of branch meets `t`. -/
def IsBooleanDistributiveWitness (J a u v s t I B m c z : V) : Prop :=
  IsFunction J ∧ domain J = I ∧ a ∈ B ^ indexedDisjointUnion J I ∧
  IsBooleanRowJoins u J a I B m c z ∧ IsBooleanBranchMeets v J a I B m c z ∧
  IsBooleanMeet B m c z (range u) s ∧ IsBooleanJoin B m c z (range v) t

instance IsBooleanDistributiveWitness.definable : Language.Definable ℒₛₑₜ (fun v : Fin 11 → V ↦
    IsBooleanDistributiveWitness (v 0) (v 1) (v 2) (v 3) (v 4)
      (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) := by
  unfold IsBooleanDistributiveWitness
  refine Language.Definable.and (by zdef) (Language.Definable.and (by zdef)
    (Language.Definable.and (by zdef) (Language.Definable.and
      (IsBooleanRowJoins.definable.retraction ![2, 0, 1, 6, 7, 8, 9, 10])
      (Language.Definable.and
        (IsBooleanBranchMeets.definable.retraction ![3, 0, 1, 6, 7, 8, 9, 10])
        (Language.Definable.and ?_ ?_)))))
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 7), (fun v ↦ v 8), (fun v ↦ v 9), (fun v ↦ v 10),
        (fun v ↦ range (v 2)), (fun v ↦ v 4)]) IsBooleanMeet.definable
      (by intro i; fin_cases i <;> dsimp <;> zdef)
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 11 → V ↦ v 7), (fun v ↦ v 8), (fun v ↦ v 9), (fun v ↦ v 10),
        (fun v ↦ range (v 3)), (fun v ↦ v 5)]) IsBooleanJoin.definable
      (by intro i; fin_cases i <;> dsimp <;> zdef)

/-- `I`-indexed distributivity: `⋀_{i ∈ I} ⋁_{k ∈ J(i)} a(i, k) = ⋁_{f ∈ ∏ J} ⋀_{i ∈ I} a(i, f(i))`
whenever all displayed bounds exist. -/
def BooleanIndexedDistributive (B m c z I : V) : Prop :=
  ∀ J a u v s t : V, IsBooleanDistributiveWitness J a u v s t I B m c z → s = t

instance BooleanIndexedDistributive.definable : ℒₛₑₜ-relation₅[V] BooleanIndexedDistributive := by
  unfold BooleanIndexedDistributive
  refine Language.Definable.all (Language.Definable.all (Language.Definable.all
    (Language.Definable.all (Language.Definable.all (Language.Definable.all
      (Language.Definable.imp ?_ (by zdef)))))))
  exact IsBooleanDistributiveWitness.definable.retraction ![5, 4, 3, 2, 1, 0, 10, 6, 7, 8, 9]

/-- `κ`-distributive Boolean algebra: `κ` is a cardinal and `B` is `κ`-indexed distributive. -/
def IsCardinalDistributiveBooleanAlgebraOn (B j m c z o κ : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ IsCardinal κ ∧ BooleanIndexedDistributive B m c z κ

instance IsCardinalDistributiveBooleanAlgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      IsCardinalDistributiveBooleanAlgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsCardinalDistributiveBooleanAlgebraOn
  exact Language.Definable.and (IsBooleanAlgebraOn.definable.retraction ![0, 1, 2, 3, 4, 5])
    (Language.Definable.and (by zdef)
      (BooleanIndexedDistributive.definable.retraction ![0, 2, 3, 4, 6]))

/-- Intersection of an `I`-indexed family of subsets of `B \ {z}` inside `B \ {z}`. -/
noncomputable def booleanOpenIntersection (D I B z : V) : V :=
  sep B (fun b ↦ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i) (by zdef)

@[simp] theorem mem_booleanOpenIntersection {D I B z b : V} :
    b ∈ booleanOpenIntersection D I B z ↔ b ∈ B ∧ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i := mem_sep_iff

instance booleanOpenIntersection.definable : ℒₛₑₜ-function₄[V] booleanOpenIntersection := by
  have hd : ℒₛₑₜ-relation₅[V] (fun H D I B z : V ↦
      ∀ b, b ∈ H ↔ b ∈ B ∧ b ≠ z ∧ ∀ i ∈ I, b ∈ D ‘ i) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanOpenIntersection (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_booleanOpenIntersection]

/-- Every `I`-indexed family of open-dense subsets has open-dense intersection. -/
def BooleanOpenDenseIntersectionProperty (B m c z I : V) : Prop :=
  ∀ D ∈ (℘ B) ^ I, (∀ i ∈ I, IsOpenDenseBooleanSubset (D ‘ i) B m c z) →
    IsOpenDenseBooleanSubset (booleanOpenIntersection D I B z) B m c z

/-- Every `I`-indexed family of partitions of `o` admits a common refining partition. -/
def BooleanPartitionRefinementProperty (B m c z o I : V) : Prop :=
  ∀ P ∈ (℘ B) ^ I, (∀ i ∈ I, IsBooleanPartitionOf (P ‘ i) B m c z o) →
    ∃ Q : V, IsBooleanPartitionOf Q B m c z o ∧
      ∀ i ∈ I, IsBooleanRefinement Q (P ‘ i) B m c z

instance BooleanOpenDenseIntersectionProperty.definable :
    ℒₛₑₜ-relation₅[V] BooleanOpenDenseIntersectionProperty := by
  unfold BooleanOpenDenseIntersectionProperty
  refine Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp
    (Language.Definable.all (Language.Definable.imp (by zdef) ?_)) ?_))
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 7 → V ↦ value (v 1) (v 0)),
        (fun v ↦ v 2), (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5)])
      IsOpenDenseBooleanSubset.definable (by intro i; fin_cases i <;> dsimp <;> zdef)
  · refine Language.Definable.substitution
      (f := ![(fun v : Fin 6 → V ↦ booleanOpenIntersection (v 0) (v 5) (v 1) (v 4)),
        (fun v ↦ v 1), (fun v ↦ v 2), (fun v ↦ v 3), (fun v ↦ v 4)])
      IsOpenDenseBooleanSubset.definable fun i ↦ ?_
    fin_cases i <;> dsimp <;> first
      | exact Language.DefinableFunction₄.comp (F := booleanOpenIntersection)
          (by zdef) (by zdef) (by zdef) (by zdef)
      | zdef

instance BooleanPartitionRefinementProperty.definable :
    Language.DefinableRel₆ ℒₛₑₜ (BooleanPartitionRefinementProperty (V := V)) := by
  unfold BooleanPartitionRefinementProperty
  refine Language.Definable.all (Language.Definable.imp (by zdef) (Language.Definable.imp
    (Language.Definable.all (Language.Definable.imp (by zdef) ?_))
    (Language.Definable.exs (Language.Definable.and
      (IsBooleanPartitionOf.definable.retraction ![0, 2, 3, 4, 5, 6])
      (Language.Definable.all (Language.Definable.imp (by zdef) ?_))))))
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 8 → V ↦ value (v 1) (v 0)), (fun v ↦ v 2),
        (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5), (fun v ↦ v 6)])
      IsBooleanPartitionOf.definable (by intro i; fin_cases i <;> dsimp <;> zdef)
  · exact Language.Definable.substitution
      (f := ![(fun v : Fin 9 → V ↦ v 1), (fun v ↦ value (v 2) (v 0)),
        (fun v ↦ v 3), (fun v ↦ v 4), (fun v ↦ v 5), (fun v ↦ v 6)])
      IsBooleanRefinement.definable (by intro i; fin_cases i <;> dsimp <;> zdef)

/-- Positive downward closure of `H` in `B`. -/
noncomputable def booleanDownwardClosure (H B m c z : V) : V :=
  sep B (fun b ↦ b ≠ z ∧ ∃ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z) (by zdef)

@[simp] theorem mem_booleanDownwardClosure {H B m c z b : V} :
    b ∈ booleanDownwardClosure H B m c z ↔
      b ∈ B ∧ b ≠ z ∧ ∃ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

instance booleanDownwardClosure.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (booleanDownwardClosure (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun D H B m c z : V ↦
      ∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ a ∈ H, b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanDownwardClosure (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_booleanDownwardClosure, mem_booleanOrder, booleanDifference]

/-- Bounded definable choice over an internal set `I` with codomain `Y`. -/
theorem HasChoice.exists_function_of_definableRelation (hAC : HasChoice V)
    (I Y : V) (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (hex : ∀ i ∈ I, ∃ y ∈ Y, R i y) : ∃ f ∈ Y ^ I, ∀ i ∈ I, R i (f ‘ i) := by
  have : ℒₛₑₜ-relation[V] R := hR
  let C : V → V := fun i ↦ sep Y (R i) (by zdef)
  have hCdef : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun S i ↦ ∀ y, y ∈ S ↔ y ∈ Y ∧ R i y) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction Y
  have hqi (i : V) (hi : i ∈ I) : q ‘ (C i) ∈ C i := by
    refine hq _ sep_subset ?_
    obtain ⟨y, hy, hRy⟩ := hex i hi
    exact ⟨y, mem_sep_iff.mpr ⟨hy, hRy⟩⟩
  have hFdef : ℒₛₑₜ-function₁[V] (fun i ↦ q ‘ (C i)) := by zdef
  let f := graphOfDefinable I Y (fun i ↦ q ‘ (C i)) hFdef
  have hf : f ∈ Y ^ I :=
    graphOfDefinable_mem_function hFdef fun i hi ↦ (mem_sep_iff.mp (hqi i hi)).1
  refine ⟨f, hf, fun i hi ↦ ?_⟩
  have he := value_eq_of_kpair_mem hf
    (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, (mem_sep_iff.mp (hqi i hi)).1, rfl⟩)
  exact he.symm ▸ (mem_sep_iff.mp (hqi i hi)).2

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem join_meets_nonzero {H s b : V} (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s)
    (hb : b ∈ B) (hne : m ‘ ⟨s, b⟩ₖ ≠ z) : ∃ a ∈ H, m ‘ ⟨a, b⟩ₖ ≠ z := by
  by_contra hn
  have hall : ∀ a ∈ H, m ‘ ⟨a, b⟩ₖ = z := fun a ha ↦ by by_contra he; exact hn ⟨a, ha, he⟩
  let _ := h.carrierAlgebra
  let bb : {x : V // x ∈ B} := ⟨b, hb⟩
  have hle : ⟨s, c ‘ b⟩ₖ ∈ booleanOrder B m c z := hs.2 _ ⟨h.compl_mem hb, fun a ha ↦ by
    change (⟨a, hH a ha⟩ : {x : V // x ∈ B}) ≤ bbᶜ
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (Subtype.ext (hall a ha)))⟩
  exact hne (congrArg Subtype.val
    (disjoint_iff.mp (le_compl_iff_disjoint_right.mp hle) :
      (⟨s, hs.1.1⟩ : {x : V // x ∈ B}) ⊓ bb = ⊥))

theorem dense_subset_join_one {D : V} (hD : IsDenseBooleanSubset D B m c z) :
    IsBooleanJoin B m c z D o := by
  refine ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hD.1 a ha)⟩, fun d hd ↦ ?_⟩
  let _ := h.carrierAlgebra
  let dd : {x : V // x ∈ B} := ⟨d, hd.1⟩
  have he : d = o := by
    by_contra hne
    have hcne : c ‘ d ≠ z := fun he ↦
      hne (congrArg Subtype.val (compl_eq_bot.mp (Subtype.ext he : ddᶜ = ⊥)))
    obtain ⟨a, ha, had⟩ := hD.2.2 _ (h.compl_mem hd.1) hcne
    have haBot : (⟨a, hD.1 a ha⟩ : {x : V // x ∈ B}) = ⊥ := le_bot_iff.mp (by
      simpa using (le_inf (hd.2 a ha) had : (⟨a, hD.1 a ha⟩ : {x : V // x ∈ B}) ≤ dd ⊓ ddᶜ))
    have haz : a = z := congrArg Subtype.val haBot
    exact hD.2.1 (haz ▸ ha)
  exact he ▸ h.order_refl hd.1

theorem downwardClosure_openDense {H : V} (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H o) :
    IsOpenDenseBooleanSubset (booleanDownwardClosure H B m c z) B m c z :=
  ⟨⟨sep_subset, fun hz ↦ (mem_booleanDownwardClosure.mp hz).2.1 rfl, fun b hb hbz ↦ by
      have hone : m ‘ ⟨o, b⟩ₖ ≠ z := by rw [h.meet_comm h.one_mem hb, h.meet_one hb]; exact hbz
      obtain ⟨a, ha, hne⟩ := h.join_meets_nonzero hH hs hb hone
      exact ⟨m ‘ ⟨a, b⟩ₖ, mem_booleanDownwardClosure.mpr
        ⟨h.meet_mem (hH a ha) hb, hne, a, ha, h.meet_le_left (hH a ha) hb⟩,
        h.meet_le_right (hH a ha) hb⟩⟩,
   fun _ hd b hb hbz hbd ↦ by
     obtain ⟨hdB, _, a, ha, hda⟩ := mem_booleanDownwardClosure.mp hd
     exact mem_booleanDownwardClosure.mpr ⟨hb, hbz, a, ha, h.order_trans hb hdB (hH a ha) hbd hda⟩⟩

theorem distributiveWitness_join_le_meet {J a u v s t I : V}
    (hw : IsBooleanDistributiveWitness J a u v s t I B m c z) :
    ⟨t, s⟩ₖ ∈ booleanOrder B m c z := by
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  refine ht.2 s ⟨hs.1.1, fun b hb ↦ ?_⟩
  obtain ⟨f, hf, rfl⟩ := function_range_preimage hv.1 hb
  refine hs.2 _ ⟨(hv.2 f hf).1.1, fun d hd ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := function_range_preimage hu.1 hd
  have hfi := (mem_indexedProduct.mp hf).2 i hi
  have hab : a ‘ ⟨i, f ‘ i⟩ₖ ∈ B := range_subset_of_mem_function ha _
    (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hfi⟩))
  exact h.order_trans (hv.2 f hf).1.1 hab (hu.2 i hi).1.1
    ((hv.2 f hf).1.2 _ (mem_booleanBranchValues.mpr ⟨hab, i, hi, rfl⟩))
    ((hu.2 i hi).1.2 _ (mem_booleanRowValues.mpr ⟨hab, f ‘ i, hfi, rfl⟩))

end IsBooleanAlgebraOn

/-! ### Complete algebras of subsets and complete distributivity -/

/-- Columns in row `i` whose entries contain `x`. -/
noncomputable def booleanMembershipColumns (J a x i : V) : V :=
  sep (J ‘ i) (fun k ↦ x ∈ a ‘ ⟨i, k⟩ₖ) (by zdef)

instance booleanMembershipColumns.definable : ℒₛₑₜ-function₄[V] booleanMembershipColumns := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C J a x i : V ↦
      ∀ k, k ∈ C ↔ k ∈ J ‘ i ∧ x ∈ a ‘ ⟨i, k⟩ₖ) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanMembershipColumns (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanMembershipColumns, mem_sep_iff]

/-- Algebra of subsets closed under arbitrary literal unions and intersections in `X`. -/
def IsCompleteAlgebraOfSubsetsOn (B X : V) : Prop :=
  IsAlgebraOfSubsetsOn B X ∧ ∀ H, H ⊆ B → ⋃ˢ H ∈ B ∧ intersectionWithin X H ∈ B

instance IsCompleteAlgebraOfSubsetsOn.definable :
    ℒₛₑₜ-relation[V] IsCompleteAlgebraOfSubsetsOn := by
  unfold IsCompleteAlgebraOfSubsetsOn; zdef

theorem powerSet_isCompleteAlgebraOfSubsets (X : V) : IsCompleteAlgebraOfSubsetsOn (℘ X) X :=
  ⟨powerSet_isAlgebraOfSubsets X, fun _ hH ↦
    ⟨mem_power_iff.mpr fun x hx ↦ by
      obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx; exact mem_power_iff.mp (hH A hA) x hxA,
     mem_power_iff.mpr fun _ hx ↦ (mem_intersectionWithin.mp hx).1⟩⟩

namespace IsBooleanAlgebraOn

variable {B j m c X : V} (h : IsBooleanAlgebraOn B j m c ∅ X)
  (hSet : IsCompleteAlgebraOfSubsetsOn B X)
  (hM : ∀ a ∈ B, ∀ b ∈ B, m ‘ ⟨a, b⟩ₖ = a ∩ b)

include h hM in
theorem set_order_iff_subset {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨a, b⟩ₖ ∈ booleanOrder B m c ∅ ↔ a ⊆ b := by
  rw [h.order_iff_meet_eq ha hb, hM a ha b hb]
  exact ⟨fun he _ hx ↦ (mem_inter_iff.mp (he.symm ▸ hx)).2,
    fun hab ↦ mem_ext fun x ↦ ⟨fun hx ↦ (mem_inter_iff.mp hx).1,
      fun hx ↦ mem_inter_iff.mpr ⟨hx, hab x hx⟩⟩⟩

include h hSet hM

theorem set_union_isJoin {H : V} (hH : H ⊆ B) : IsBooleanJoin B m c ∅ H (⋃ˢ H) := by
  have hs := (hSet.2 H hH).1
  refine ⟨⟨hs, fun a ha ↦ (h.set_order_iff_subset hM (hH a ha) hs).mpr (subset_sUnion_of_mem ha)⟩,
    fun d hd ↦ (h.set_order_iff_subset hM hs hd.1).mpr fun x hx ↦ ?_⟩
  obtain ⟨a, ha, hxa⟩ := mem_sUnion_iff.mp hx
  exact (h.set_order_iff_subset hM (hH a ha) hd.1).mp (hd.2 a ha) x hxa

theorem set_intersection_isMeet {H : V} (hH : H ⊆ B) :
    IsBooleanMeet B m c ∅ H (intersectionWithin X H) := by
  have hs := (hSet.2 H hH).2
  exact ⟨⟨hs, fun a ha ↦ (h.set_order_iff_subset hM hs (hH a ha)).mpr
      fun _ hx ↦ (mem_intersectionWithin.mp hx).2 a ha⟩,
    fun d hd ↦ (h.set_order_iff_subset hM hd.1 hs).mpr fun x hx ↦
      mem_intersectionWithin.mpr ⟨hSet.1.subset_space d hd.1 x hx,
        fun a ha ↦ (h.set_order_iff_subset hM hd.1 (hH a ha)).mp (hd.2 a ha) x hx⟩⟩

theorem complete_of_complete_sets : IsCompleteBooleanAlgebraOn B j m c ∅ X :=
  ⟨h, fun _ hH ↦ ⟨⟨_, h.set_union_isJoin hSet hM hH⟩, ⟨_, h.set_intersection_isMeet hSet hM hH⟩⟩⟩

/-- Every complete algebra of subsets is completely distributive (under `HasChoice`). -/
theorem indexedDistributive_of_complete_sets (hAC : HasChoice V) (I : V) :
    BooleanIndexedDistributive B m c ∅ I := by
  intro J a u v s t hw
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  have hrow (i : V) (hi : i ∈ I) : u ‘ i = ⋃ˢ booleanRowValues B a J i :=
    h.booleanJoin_unique (hu.2 i hi) (h.set_union_isJoin hSet hM sep_subset)
  have hbranch (f : V) (hf : f ∈ indexedProduct J I) :
      v ‘ f = intersectionWithin X (booleanBranchValues B a I f) :=
    h.booleanMeet_unique (hv.2 f hf) (h.set_intersection_isMeet hSet hM sep_subset)
  have heS : s = intersectionWithin X (range u) :=
    h.booleanMeet_unique hs (h.set_intersection_isMeet hSet hM (range_subset_of_mem_function hu.1))
  have heT : t = ⋃ˢ range v :=
    h.booleanJoin_unique ht (h.set_union_isJoin hSet hM (range_subset_of_mem_function hv.1))
  have hval (i k : V) (hi : i ∈ I) (hk : k ∈ J ‘ i) : a ‘ ⟨i, k⟩ₖ ∈ B :=
    range_subset_of_mem_function ha _
      (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩))
  refine mem_ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hxS := mem_intersectionWithin.mp (heS ▸ hx)
    have hwit (i : V) (hi : i ∈ I) : ∃ k ∈ J ‘ i, x ∈ a ‘ ⟨i, k⟩ₖ := by
      have hxu := hxS.2 (u ‘ i) (value_mem_range hu.1 hi)
      obtain ⟨_, hb, hxb⟩ := mem_sUnion_iff.mp (hrow i hi ▸ hxu)
      obtain ⟨k, hk, he⟩ := (mem_booleanRowValues.mp hb).2
      exact ⟨k, hk, he.symm ▸ hxb⟩
    let C : V → V := booleanMembershipColumns J a x
    have hCdef : ℒₛₑₜ-function₁[V] C := Language.DefinableFunction₄.comp
      (F := booleanMembershipColumns) (by zdef) (by zdef) (by zdef) (by zdef)
    have hCsub (i : V) (hi : i ∈ I) : C i ⊆ indexedCardinalSup J := fun k hk ↦
      subset_sUnion_of_mem (family_value_mem_range hJ hDom hi) k (mem_sep_iff.mp hk).1
    have hCne (i : V) (hi : i ∈ I) : IsNonempty (C i) := by
      obtain ⟨k, hk, hxk⟩ := hwit i hi; exact ⟨k, mem_sep_iff.mpr ⟨hk, hxk⟩⟩
    obtain ⟨q, _, hq⟩ := hAC.exists_power_choiceFunction (indexedCardinalSup J)
    have hqi (i : V) (hi : i ∈ I) := hq (C i) (hCsub i hi) (hCne i hi)
    have hfDef : ℒₛₑₜ-function₁[V] (fun i ↦ q ‘ (C i)) := by zdef
    let f := graphOfDefinable I (indexedCardinalSup J) (fun i ↦ q ‘ (C i)) hfDef
    have hf : f ∈ (indexedCardinalSup J) ^ I :=
      graphOfDefinable_mem_function hfDef fun i hi ↦ hCsub i hi _ (hqi i hi)
    have hfi (i : V) (hi : i ∈ I) : f ‘ i = q ‘ (C i) :=
      value_eq_of_kpair_mem hf
        (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, hCsub i hi _ (hqi i hi), rfl⟩)
    have hfP : f ∈ indexedProduct J I := mem_indexedProduct.mpr
      ⟨hf, fun i hi ↦ (hfi i hi).symm ▸ (mem_sep_iff.mp (hqi i hi)).1⟩
    have hxvf : x ∈ v ‘ f := by
      rw [hbranch f hfP]
      refine mem_intersectionWithin.mpr ⟨hxS.1, fun _ hb ↦ ?_⟩
      obtain ⟨i, hi, he⟩ := (mem_booleanBranchValues.mp hb).2
      have hxi := (mem_sep_iff.mp (hqi i hi)).2
      rw [← hfi i hi] at hxi
      exact he ▸ hxi
    exact heT.symm ▸ mem_sUnion_iff.mpr ⟨v ‘ f, value_mem_range hv.1 hfP, hxvf⟩
  · obtain ⟨_, hb, hxb⟩ := mem_sUnion_iff.mp (heT ▸ hx)
    obtain ⟨f, hf, rfl⟩ := function_range_preimage hv.1 hb
    have hxf := mem_intersectionWithin.mp (hbranch f hf ▸ hxb)
    refine heS.symm ▸ mem_intersectionWithin.mpr ⟨hxf.1, fun _ hd ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := function_range_preimage hu.1 hd
    have hk := (mem_indexedProduct.mp hf).2 i hi
    have hab := hval i (f ‘ i) hi hk
    have hxa := hxf.2 _ (mem_booleanBranchValues.mpr ⟨hab, i, hi, rfl⟩)
    exact (hrow i hi).symm ▸ mem_sUnion_iff.mpr
      ⟨a ‘ ⟨i, f ‘ i⟩ₖ, mem_booleanRowValues.mpr ⟨hab, f ‘ i, hk, rfl⟩, hxa⟩

theorem cardinalDistributive_of_complete_sets (hAC : HasChoice V) {κ : V} (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c ∅ X κ :=
  ⟨h, hκ, h.indexedDistributive_of_complete_sets hSet hM hAC κ⟩

end IsBooleanAlgebraOn

theorem IsCompleteAlgebraOfSubsetsOn.exists_distributive_booleanAlgebra {B X : V}
    (hSet : IsCompleteAlgebraOfSubsetsOn B X) (hX : IsNonempty X) (hAC : HasChoice V) :
    ∃ j m c : V, IsCompleteBooleanAlgebraOn B j m c ∅ X ∧
      (∀ I : V, BooleanIndexedDistributive B m c ∅ I) ∧
      (∀ a ∈ B, ∀ b ∈ B, j ‘ ⟨a, b⟩ₖ = a ∪ b) ∧
      (∀ a ∈ B, ∀ b ∈ B, m ‘ ⟨a, b⟩ₖ = a ∩ b) ∧
      (∀ a ∈ B, c ‘ a = X \ a) := by
  obtain ⟨j, m, c, h, hj, hm, hc⟩ := hSet.1.exists_booleanAlgebra hX
  exact ⟨j, m, c, h.complete_of_complete_sets hSet hm,
    h.indexedDistributive_of_complete_sets hSet hm hAC, hj, hm, hc⟩

/-- Every nonempty power set is a complete `κ`-distributive Boolean algebra for all
cardinals `κ`. -/
theorem powerSet_exists_distributive_booleanAlgebra {X : V} (hX : IsNonempty X)
    (hAC : HasChoice V) :
    ∃ j m c : V, IsCompleteBooleanAlgebraOn (℘ X) j m c ∅ X ∧
      ∀ κ : V, IsCardinal κ → IsCardinalDistributiveBooleanAlgebraOn (℘ X) j m c ∅ X κ := by
  obtain ⟨j, m, c, h, hd, _⟩ :=
    (powerSet_isCompleteAlgebraOfSubsets X).exists_distributive_booleanAlgebra hX hAC
  exact ⟨j, m, c, h, fun κ hκ ↦ ⟨h.1, hκ, hd κ⟩⟩

end DistributivityZ

/-! ### Characterizations of distributivity for complete Boolean algebras -/

section DistributivityZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem IsCompleteBooleanAlgebraOn.exists_meet_family {B j m c z o I : V}
    (h : IsCompleteBooleanAlgebraOn B j m c z o) (S : V → V)
    (hDef : ℒₛₑₜ-function₁[V] S) (hS : ∀ i ∈ I, S i ⊆ B) :
    ∃ f ∈ B ^ I, ∀ i ∈ I, IsBooleanMeet B m c z (S i) (f ‘ i) := by
  have : ℒₛₑₜ-function₁[V] S := hDef
  have hRel : ℒₛₑₜ-relation[V] (fun i y ↦ IsBooleanMeet B m c z (S i) y) := by
    unfold IsBooleanMeet BooleanLowerBound; zdef
  exact exists_function_of_unique_definableRelation (X := I) (Y := B) _ hRel
    (fun i hi ↦ by
      obtain ⟨y, hy⟩ := (h.2 (S i) (hS i hi)).2
      exact ⟨y, hy, fun _ hw ↦ h.1.booleanMeet_unique hw hy⟩)
    (fun _ _ _ hy ↦ hy.1.1)

private theorem rowPartitionChoice_definable (B m c z o J a u : V) :
    ℒₛₑₜ-relation[V] (fun i P ↦ IsBooleanPartitionOf P B m c z o ∧
      ∀ p ∈ P, ⟨p, c ‘ (u ‘ i)⟩ₖ ∈ booleanOrder B m c z ∨
        ∃ k ∈ J ‘ i, ⟨p, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) := by
  unfold IsBooleanPartitionOf IsBooleanAntichainOn IsBooleanJoin BooleanUpperBound; zdef

private theorem columnChoice_definable (B m c z J a q : V) :
    ℒₛₑₜ-relation[V] (fun i k ↦ k ∈ J ‘ i ∧ ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z) := by
  zdef

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem exists_partition_refining_join_cover (hAC : HasChoice V) {H s : V}
    (hH : H ⊆ B) (hs : IsBooleanJoin B m c z H s) :
    ∃ P : V, IsBooleanPartitionOf P B m c z o ∧ ∀ p ∈ P,
      ⟨p, c ‘ s⟩ₖ ∈ booleanOrder B m c z ∨ ∃ a ∈ H, ⟨p, a⟩ₖ ∈ booleanOrder B m c z := by
  have hCov : insert (c ‘ s) H ⊆ B := fun a ha ↦
    (mem_insert.mp ha).elim (fun he ↦ he ▸ h.compl_mem hs.1.1) (hH a)
  have hJoin : IsBooleanJoin B m c z (insert (c ‘ s) H) o :=
    ⟨⟨h.one_mem, fun a ha ↦ h.le_one (hCov a ha)⟩, fun d hd ↦ by
      have hsd := hs.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩
      have hh := h.join_le hs.1.1 (h.compl_mem hs.1.1) hd.1 hsd
        (hd.2 _ (mem_insert.mpr (Or.inl rfl)))
      rwa [h.join_compl hs.1.1] at hh⟩
  have hOpen := h.downwardClosure_openDense hCov hJoin
  obtain ⟨P, hP, hSub⟩ := h.exists_partition_subset_dense hAC hOpen.1.1 hOpen.1.2.1 hOpen.1.2.2
  refine ⟨P, hP, fun p hp ↦ ?_⟩
  obtain ⟨_, _, a, ha, hpa⟩ := mem_booleanDownwardClosure.mp (hSub p hp)
  exact (mem_insert.mp ha).elim (fun he ↦ Or.inl (he ▸ hpa)) (fun haH ↦ Or.inr ⟨a, haH, hpa⟩)

theorem distributive_of_partitionRefinement (hAC : HasChoice V) {I : V}
    (hRef : BooleanPartitionRefinementProperty B m c z o I) :
    BooleanIndexedDistributive B m c z I := by
  intro J a u v s t hw
  have hts := h.distributiveWitness_join_le_meet hw
  obtain ⟨hJ, hDom, ha, hu, hv, hs, ht⟩ := hw
  have hval (i k : V) (hi : i ∈ I) (hk : k ∈ J ‘ i) : a ‘ ⟨i, k⟩ₖ ∈ B :=
    range_subset_of_mem_function ha _
      (value_mem_range ha ((mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩))
  let R : V → V → Prop := fun i P ↦ IsBooleanPartitionOf P B m c z o ∧
    ∀ p ∈ P, ⟨p, c ‘ (u ‘ i)⟩ₖ ∈ booleanOrder B m c z ∨
      ∃ k ∈ J ‘ i, ⟨p, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z
  have hRex : ∀ i ∈ I, ∃ P ∈ ℘ B, R i P := fun i hi ↦ by
    obtain ⟨P, hP, hCov⟩ := h.exists_partition_refining_join_cover hAC
      (show booleanRowValues B a J i ⊆ B from sep_subset) (hu.2 i hi)
    refine ⟨P, mem_power_iff.mpr hP.1.1, hP, fun p hp ↦ ?_⟩
    rcases hCov p hp with hc | ⟨_, hb, hpb⟩
    · exact Or.inl hc
    · obtain ⟨k, hk, he⟩ := (mem_booleanRowValues.mp hb).2
      exact Or.inr ⟨k, hk, he.symm ▸ hpb⟩
  obtain ⟨P, hP, hPR⟩ := hAC.exists_function_of_definableRelation I (℘ B) R
    (rowPartitionChoice_definable B m c z o J a u) hRex
  obtain ⟨Q, hQ, hQP⟩ := hRef P hP fun i hi ↦ (hPR i hi).1
  let _ := h.carrierAlgebra
  let ss : {x : V // x ∈ B} := ⟨s, hs.1.1⟩
  let tt : {x : V // x ∈ B} := ⟨t, ht.1.1⟩
  have hqBound (q : V) (hq : q ∈ Q) (hqs : m ‘ ⟨q, s⟩ₖ ≠ z) :
      ⟨q, t⟩ₖ ∈ booleanOrder B m c z := by
    have hqB := hQ.1.1 q hq
    let qq : {x : V // x ∈ B} := ⟨q, hqB⟩
    have hColumns : ∀ i ∈ I, ∃ k ∈ J ‘ i, ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z := fun i hi ↦ by
      obtain ⟨p, hp, hqp⟩ := (hQP i hi).2.2 q hq
      have hpB := (hPR i hi).1.1.1 p hp
      rcases (hPR i hi).2 p hp with hpc | ⟨k, hk, hpk⟩
      · have hqu := h.order_trans hqB hpB (h.compl_mem (hu.2 i hi).1.1) hqp hpc
        have hsu := hs.1.2 _ (value_mem_range hu.1 hi)
        let uu : {x : V // x ∈ B} := ⟨u ‘ i, (hu.2 i hi).1.1⟩
        have hh : qq ≤ ssᶜ :=
          le_trans (show qq ≤ uuᶜ from hqu) (compl_le_compl (show ss ≤ uu from hsu))
        exact (hqs (congrArg Subtype.val
          (disjoint_iff.mp (le_compl_iff_disjoint_right.mp hh) : qq ⊓ ss = ⊥))).elim
      · exact ⟨k, hk, h.order_trans hqB hpB (hval i k hi hk) hqp hpk⟩
    obtain ⟨f, hf, hfSpec⟩ := hAC.exists_function_of_definableRelation I (indexedCardinalSup J)
      (fun i k ↦ k ∈ J ‘ i ∧ ⟨q, a ‘ ⟨i, k⟩ₖ⟩ₖ ∈ booleanOrder B m c z)
      (columnChoice_definable B m c z J a q) fun i hi ↦ by
        obtain ⟨k, hk, hqk⟩ := hColumns i hi
        exact ⟨k, subset_sUnion_of_mem (family_value_mem_range hJ hDom hi) k hk, hk, hqk⟩
    have hfProd : f ∈ indexedProduct J I := mem_indexedProduct.mpr ⟨hf, fun i hi ↦ (hfSpec i hi).1⟩
    have hqv : ⟨q, v ‘ f⟩ₖ ∈ booleanOrder B m c z := (hv.2 f hfProd).2 q ⟨hqB, fun _ hb ↦ by
      obtain ⟨i, hi, he⟩ := (mem_booleanBranchValues.mp hb).2; exact he ▸ (hfSpec i hi).2⟩
    exact h.order_trans hqB (hv.2 f hfProd).1.1 ht.1.1 hqv (ht.1.2 _ (value_mem_range hv.1 hfProd))
  have hst : ss ≤ tt := by
    by_contra hn
    have hdiff : booleanDifference m c s t ≠ z := fun he ↦
      hn (mem_booleanOrder.mpr ⟨hs.1.1, ht.1.1, he⟩)
    obtain ⟨q, hq, hqb⟩ :=
      h.partition_meets_nonzero hQ (h.meet_mem hs.1.1 (h.compl_mem ht.1.1)) hdiff
    let qq : {x : V // x ∈ B} := ⟨q, hQ.1.1 q hq⟩
    have hqs : m ‘ ⟨q, s⟩ₖ ≠ z := fun he ↦ by
      have he' : qq ⊓ ss = ⊥ := Subtype.ext he
      exact hqb (congrArg Subtype.val (le_bot_iff.mp
        ((inf_le_inf_left qq inf_le_left).trans_eq he' : qq ⊓ (ss ⊓ ttᶜ) ≤ ⊥)))
    have hqt : qq ≤ tt := hqBound q hq hqs
    exact hqb (congrArg Subtype.val (le_bot_iff.mp
      ((inf_le_inf hqt inf_le_right).trans_eq inf_compl_eq_bot : qq ⊓ (ss ⊓ ttᶜ) ≤ ⊥)))
  exact h.order_antisymm hs.1.1 ht.1.1 hst hts

theorem partitionRefinement_of_openDenseIntersection (hAC : HasChoice V) {I : V}
    (hd : BooleanOpenDenseIntersectionProperty B m c z I) :
    BooleanPartitionRefinementProperty B m c z o I := by
  intro P _ hPart
  have hDdef : ℒₛₑₜ-function₁[V] (fun i ↦ booleanDownwardClosure (P ‘ i) B m c z) :=
    Language.DefinableFunction₅.comp (F := booleanDownwardClosure)
      (by zdef) (by zdef) (by zdef) (by zdef) (by zdef)
  let D := graphOfDefinable I (℘ B) (fun i ↦ booleanDownwardClosure (P ‘ i) B m c z) hDdef
  have hD : D ∈ (℘ B) ^ I :=
    graphOfDefinable_mem_function hDdef fun _ _ ↦ mem_power_iff.mpr sep_subset
  have hval (i : V) (hi : i ∈ I) : D ‘ i = booleanDownwardClosure (P ‘ i) B m c z :=
    value_eq_of_kpair_mem hD
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, mem_power_iff.mpr sep_subset, rfl⟩)
  have hOpen : ∀ i ∈ I, IsOpenDenseBooleanSubset (D ‘ i) B m c z := fun i hi ↦ by
    rw [hval i hi]; exact h.downwardClosure_openDense (hPart i hi).1.1 (hPart i hi).2
  have hInt := hd D hD hOpen
  obtain ⟨Q, hQ, hSub⟩ := h.exists_partition_subset_dense hAC hInt.1.1 hInt.1.2.1 hInt.1.2.2
  refine ⟨Q, hQ, fun i hi ↦ ⟨hQ.1.1, (hPart i hi).1.1, fun q hq ↦ ?_⟩⟩
  have hqi := (mem_booleanOpenIntersection.mp (hSub q hq)).2.2 i hi
  rw [hval i hi] at hqi
  exact (mem_booleanDownwardClosure.mp hqi).2.2

end IsBooleanAlgebraOn

namespace IsCompleteBooleanAlgebraOn

variable {B j m c z o I κ : V} (h : IsCompleteBooleanAlgebraOn B j m c z o)
include h

/-- Distributivity implies open-dense intersection (choice-free, in `ZF`). -/
theorem openDenseIntersection_of_distributive
    (hd : BooleanIndexedDistributive B m c z I) :
    BooleanOpenDenseIntersectionProperty B m c z I := by
  intro D hD hOpen
  have hJ := IsFunction.of_mem hD
  have hDom := domain_eq_of_mem_function hD
  have hDB (i : V) (hi : i ∈ I) : D ‘ i ⊆ B := (hOpen i hi).1.1
  have haMap : ∀ p ∈ indexedDisjointUnion D I, kpair.π₂ p ∈ B := fun p hp ↦ by
    obtain ⟨i, hi, k, _, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod D I p hp)
    simpa using hDB i hi k ((mem_indexedDisjointUnion hJ hDom).mp hp).2
  have haDef : ℒₛₑₜ-function₁[V] (kpair.π₂ : V → V) := by zdef
  let a := graphOfDefinable (indexedDisjointUnion D I) B kpair.π₂ haDef
  have ha : a ∈ B ^ indexedDisjointUnion D I := graphOfDefinable_mem_function haDef haMap
  have hav (i k : V) (hi : i ∈ I) (hk : k ∈ D ‘ i) : a ‘ ⟨i, k⟩ₖ = k := by
    have hmem := (mem_indexedDisjointUnion hJ hDom).mpr ⟨hi, hk⟩
    have hVal := value_eq_of_kpair_mem ha
      (kpair_mem_graphOfDefinable_iff.mpr ⟨hmem, haMap _ hmem, rfl⟩)
    simpa using hVal
  have hrow (i : V) (hi : i ∈ I) : booleanRowValues B a D i = D ‘ i := mem_ext fun b ↦
    ⟨fun hb ↦ by
      obtain ⟨_, k, hk, he⟩ := mem_booleanRowValues.mp hb
      exact ((hav i k hi hk).symm.trans he) ▸ hk,
     fun hb ↦ mem_booleanRowValues.mpr ⟨hDB i hi b hb, b, hb, hav i b hi hb⟩⟩
  have huDef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ o) := by zdef
  let u := graphOfDefinable I B (fun _ ↦ o) huDef
  have hu : u ∈ B ^ I := graphOfDefinable_mem_function huDef fun _ _ ↦ h.1.one_mem
  have huv (i : V) (hi : i ∈ I) : u ‘ i = o :=
    value_eq_of_kpair_mem hu (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, h.1.one_mem, rfl⟩)
  have hRowJoins : IsBooleanRowJoins u D a I B m c z := ⟨hu, fun i hi ↦ by
    rw [huv i hi, hrow i hi]; exact h.1.dense_subset_join_one (hOpen i hi).1⟩
  obtain ⟨v, hv, hvMeets⟩ := h.exists_meet_family (I := indexedProduct D I)
    (booleanBranchValues B a I)
    (Language.DefinableFunction₄.comp (F := booleanBranchValues)
      (by zdef) (by zdef) (by zdef) (by zdef))
    fun _ _ ↦ sep_subset
  have hs : IsBooleanMeet B m c z (range u) o :=
    ⟨⟨h.1.one_mem, fun _ hd ↦ by
      obtain ⟨i, hi, rfl⟩ := function_range_preimage hu hd
      rw [huv i hi]; exact h.1.order_refl h.1.one_mem⟩, fun _ hd ↦ h.1.le_one hd.1⟩
  obtain ⟨t, ht⟩ := (h.2 (range v) (range_subset_of_mem_function hv)).1
  have htOne : IsBooleanJoin B m c z (range v) o :=
    (hd D a u v o t ⟨hJ, hDom, ha, hRowJoins, ⟨hv, hvMeets⟩, hs, ht⟩).symm ▸ ht
  refine ⟨⟨sep_subset, fun hz ↦ (mem_booleanOpenIntersection.mp hz).2.1 rfl, fun b hb hbz ↦ ?_⟩,
    fun d hd b hb hbz hbd ↦ mem_booleanOpenIntersection.mpr ⟨hb, hbz, fun i hi ↦
      (hOpen i hi).2 d ((mem_booleanOpenIntersection.mp hd).2.2 i hi) b hb hbz hbd⟩⟩
  have hne : m ‘ ⟨o, b⟩ₖ ≠ z := by rw [h.1.meet_comm h.1.one_mem hb, h.1.meet_one hb]; exact hbz
  obtain ⟨_, hw, hwne⟩ := h.1.join_meets_nonzero (range_subset_of_mem_function hv) htOne hb hne
  obtain ⟨f, hf, rfl⟩ := function_range_preimage hv hw
  have hwB := (hvMeets f hf).1.1
  refine ⟨m ‘ ⟨v ‘ f, b⟩ₖ,
    mem_booleanOpenIntersection.mpr ⟨h.1.meet_mem hwB hb, hwne, fun i hi ↦ ?_⟩,
    h.1.meet_le_right hwB hb⟩
  have hfi := (mem_indexedProduct.mp hf).2 i hi
  have hfiB := hDB i hi _ hfi
  have hmem : f ‘ i ∈ booleanBranchValues B a I f :=
    mem_booleanBranchValues.mpr ⟨hfiB, i, hi, hav i (f ‘ i) hi hfi⟩
  exact (hOpen i hi).2 _ hfi _ (h.1.meet_mem hwB hb) hwne
    (h.1.order_trans (h.1.meet_mem hwB hb) hwB hfiB (h.1.meet_le_left hwB hb)
      ((hvMeets f hf).1.2 _ hmem))

theorem openDenseIntersection_of_cardinalDistributive
    (hd : IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ) :
    BooleanOpenDenseIntersectionProperty B m c z κ :=
  h.openDenseIntersection_of_distributive hd.2.2

theorem distributive_iff_openDenseIntersection (hAC : HasChoice V) :
    BooleanIndexedDistributive B m c z I ↔ BooleanOpenDenseIntersectionProperty B m c z I :=
  ⟨h.openDenseIntersection_of_distributive, fun hd ↦
    h.1.distributive_of_partitionRefinement hAC
      (h.1.partitionRefinement_of_openDenseIntersection hAC hd)⟩

theorem distributive_iff_partitionRefinement (hAC : HasChoice V) :
    BooleanIndexedDistributive B m c z I ↔ BooleanPartitionRefinementProperty B m c z o I :=
  ⟨fun hd ↦ h.1.partitionRefinement_of_openDenseIntersection hAC
    (h.openDenseIntersection_of_distributive hd), h.1.distributive_of_partitionRefinement hAC⟩

theorem cardinalDistributive_iff_openDenseIntersection (hAC : HasChoice V) (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ ↔
      BooleanOpenDenseIntersectionProperty B m c z κ :=
  ⟨fun hd ↦ h.openDenseIntersection_of_distributive hd.2.2,
   fun hd ↦ ⟨h.1, hκ, (h.distributive_iff_openDenseIntersection hAC).mpr hd⟩⟩

theorem cardinalDistributive_iff_partitionRefinement (hAC : HasChoice V) (hκ : IsCardinal κ) :
    IsCardinalDistributiveBooleanAlgebraOn B j m c z o κ ↔
      BooleanPartitionRefinementProperty B m c z o κ :=
  ⟨fun hd ↦ (h.distributive_iff_partitionRefinement hAC).mp hd.2.2,
   fun hd ↦ ⟨h.1, hκ, (h.distributive_iff_partitionRefinement hAC).mpr hd⟩⟩

end IsCompleteBooleanAlgebraOn

end DistributivityZF

end FFL.FirstOrder.SetTheory
