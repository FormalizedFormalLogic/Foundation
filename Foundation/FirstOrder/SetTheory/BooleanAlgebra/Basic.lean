module

public import Foundation.FirstOrder.SetTheory.Filter.Basic

/-!
# Internal Boolean algebras: laws, order, subalgebras, intervals, atoms, and homomorphisms

This file develops the basic theory of internal Boolean algebras in Zermelo set theory `Z`:
- `IsBooleanAlgebraOn` (set-coded nontrivial Boolean algebras) and `IsAlgebraOfSubsetsOn`
  (realizing algebras of subsets and power sets as Boolean algebras),
- Duality, absorption, idempotence, unique complements, De Morgan's laws, and Boolean difference
  (`booleanDifference`, `BooleanDisjoint`),
- The induced partial order (`booleanOrder`, `order_isPartialOrder`, binary lubs/glbs),
- Subalgebras (`IsBooleanSubalgebraOn`, `isBooleanAlgebra_restrict`,
  `generatedBooleanSubalgebra`),
- Principal intervals (`booleanInterval`, `interval_isBooleanAlgebra`), atoms (`IsBooleanAtom`,
  `IsAtomicBooleanAlgebraOn`, `IsAtomlessBooleanAlgebraOn`), and dense/open-dense subsets
  (`IsBooleanRefinement`, `IsDenseBooleanSubset`, `IsOpenDenseBooleanSubset`),
- Homomorphisms, embeddings, isomorphisms, and equivalence with order isomorphisms
  (`booleanIsomorphism_iff_orderIso`, `booleanEmbedding_iff_isomorphism_subalgebra`).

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

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Definition and algebras of subsets -/

/-- A nontrivial set-coded Boolean algebra `(B, j, m, c, z, o)`. -/
def IsBooleanAlgebraOn (B j m c z o : V) : Prop :=
  j ∈ B ^ (B ×ˢ B) ∧ m ∈ B ^ (B ×ˢ B) ∧ c ∈ B ^ B ∧
  z ∈ B ∧ o ∈ B ∧ z ≠ o ∧
  (∀ a ∈ B, ∀ b ∈ B,
    j ‘ ⟨a, b⟩ₖ = j ‘ ⟨b, a⟩ₖ ∧
    m ‘ ⟨a, b⟩ₖ = m ‘ ⟨b, a⟩ₖ ∧
    j ‘ ⟨a, m ‘ ⟨a, b⟩ₖ⟩ₖ = a ∧
    m ‘ ⟨a, j ‘ ⟨a, b⟩ₖ⟩ₖ = a) ∧
  (∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B,
    j ‘ ⟨j ‘ ⟨a, b⟩ₖ, d⟩ₖ = j ‘ ⟨a, j ‘ ⟨b, d⟩ₖ⟩ₖ ∧
    m ‘ ⟨m ‘ ⟨a, b⟩ₖ, d⟩ₖ = m ‘ ⟨a, m ‘ ⟨b, d⟩ₖ⟩ₖ ∧
    j ‘ ⟨a, m ‘ ⟨b, d⟩ₖ⟩ₖ = m ‘ ⟨j ‘ ⟨a, b⟩ₖ, j ‘ ⟨a, d⟩ₖ⟩ₖ ∧
    m ‘ ⟨a, j ‘ ⟨b, d⟩ₖ⟩ₖ = j ‘ ⟨m ‘ ⟨a, b⟩ₖ, m ‘ ⟨a, d⟩ₖ⟩ₖ) ∧
  (∀ a ∈ B, j ‘ ⟨a, c ‘ a⟩ₖ = o ∧ m ‘ ⟨a, c ‘ a⟩ₖ = z)

instance IsBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanAlgebraOn (V := V)) := by
  unfold IsBooleanAlgebraOn; zdef

/-- An algebra of subsets of `X`. -/
structure IsAlgebraOfSubsetsOn (B X : V) : Prop where
  subset_space : ∀ A ∈ B, A ⊆ X
  empty_mem : ∅ ∈ B
  space_mem : X ∈ B
  union_mem : ∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B
  inter_mem : ∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B
  compl_mem : ∀ A ∈ B, X \ A ∈ B

instance IsAlgebraOfSubsetsOn.definable : ℒₛₑₜ-relation[V] IsAlgebraOfSubsetsOn := by
  have hd : ℒₛₑₜ-relation[V] (fun B X : V ↦
      (∀ A ∈ B, A ⊆ X) ∧ ∅ ∈ B ∧ X ∈ B ∧ (∀ A ∈ B, ∀ C ∈ B, A ∪ C ∈ B) ∧
      (∀ A ∈ B, ∀ C ∈ B, A ∩ C ∈ B) ∧ (∀ A ∈ B, X \ A ∈ B)) := by zdef
  refine hd.of_iff fun v ↦
    ⟨fun h ↦ ⟨h.subset_space, h.empty_mem, h.space_mem, h.union_mem, h.inter_mem, h.compl_mem⟩,
     fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Realize a definable, closed binary operation on `B` as an internal function graph. -/
theorem exists_binaryOperation_on (B : V) (F : V → V → V)
    (hDef : ℒₛₑₜ-function₂[V] F) (hClosed : ∀ a ∈ B, ∀ b ∈ B, F a b ∈ B) :
    ∃ f : V, f ∈ B ^ (B ×ˢ B) ∧ ∀ a ∈ B, ∀ b ∈ B, f ‘ ⟨a, b⟩ₖ = F a b := by
  have hd : ℒₛₑₜ-function₁[V] (fun p ↦ F (kpair.π₁ p) (kpair.π₂ p)) := by zdef
  have hMap : ∀ p ∈ B ×ˢ B, F (kpair.π₁ p) (kpair.π₂ p) ∈ B := fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    simpa using hClosed a ha b hb
  let f := graphOfDefinable (B ×ˢ B) B (fun p ↦ F (kpair.π₁ p) (kpair.π₂ p)) hd
  have hf : f ∈ B ^ (B ×ˢ B) := graphOfDefinable_mem_function hd hMap
  refine ⟨f, hf, fun a ha b hb ↦ value_eq_of_kpair_mem hf
    (kpair_mem_graphOfDefinable_iff.mpr ⟨kpair_mem_iff.mpr ⟨ha, hb⟩, hClosed a ha b hb, by simp⟩)⟩

/-- Union, intersection, and relative complement turn an algebra of subsets of a nonempty space
into an internal Boolean algebra. -/
theorem IsAlgebraOfSubsetsOn.exists_booleanAlgebra {B X : V}
    (hB : IsAlgebraOfSubsetsOn B X) (hX : IsNonempty X) :
    ∃ j m c : V, IsBooleanAlgebraOn B j m c ∅ X ∧
      (∀ A ∈ B, ∀ C ∈ B, j ‘ ⟨A, C⟩ₖ = A ∪ C) ∧
      (∀ A ∈ B, ∀ C ∈ B, m ‘ ⟨A, C⟩ₖ = A ∩ C) ∧
      (∀ A ∈ B, c ‘ A = X \ A) := by
  obtain ⟨j, hj, hjval⟩ := exists_binaryOperation_on B (fun a b ↦ a ∪ b) (by zdef) hB.union_mem
  obtain ⟨m, hm, hmval⟩ := exists_binaryOperation_on B (fun a b ↦ a ∩ b) (by zdef) hB.inter_mem
  have hcDef : ℒₛₑₜ-function₁[V] (fun a : V ↦ X \ a) := by zdef
  let c := graphOfDefinable B B (fun a ↦ X \ a) hcDef
  have hc : c ∈ B ^ B := graphOfDefinable_mem_function hcDef hB.compl_mem
  have hcval : ∀ a ∈ B, c ‘ a = X \ a := fun a ha ↦
    value_eq_of_kpair_mem hc (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hB.compl_mem a ha, rfl⟩)
  refine ⟨j, m, c, ⟨hj, hm, hc, hB.empty_mem, hB.space_mem,
    (ne_empty_iff_isNonempty.mpr hX).symm, ?_, ?_, ?_⟩, hjval, hmval, hcval⟩
  · intro a ha b hb
    simp only [hjval, hmval, ha, hb, hB.union_mem, hB.inter_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_union_iff, mem_inter_iff] <;> tauto
  · intro a ha b hb d hd
    simp only [hjval, hmval, ha, hb, hd, hB.union_mem, hB.inter_mem]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x <;> simp only [mem_union_iff, mem_inter_iff] <;> tauto
  · intro a ha
    rw [hcval a ha, hjval a ha _ (hB.compl_mem a ha), hmval a ha _ (hB.compl_mem a ha)]
    refine ⟨by ext x; have hx := hB.subset_space a ha x
               simp only [mem_union_iff, mem_sdiff_iff]; tauto,
      by ext x; simp only [mem_inter_iff, mem_sdiff_iff, not_mem_empty]; tauto⟩

theorem powerSet_isAlgebraOfSubsets (X : V) : IsAlgebraOfSubsetsOn (℘ X) X where
  subset_space _ hA := mem_power_iff.mp hA
  empty_mem := by simp
  space_mem := by simp
  union_mem _ hA _ hC := mem_power_iff.mpr fun x hx ↦
    (mem_union_iff.mp hx).elim ((mem_power_iff.mp hA) x) ((mem_power_iff.mp hC) x)
  inter_mem _ hA _ _ := mem_power_iff.mpr fun x hx ↦ (mem_power_iff.mp hA) x (mem_inter_iff.mp hx).1
  compl_mem _ _ := mem_power_iff.mpr fun _ hx ↦ (mem_sdiff_iff.mp hx).1

theorem powerSet_exists_booleanAlgebra {X : V} (hX : IsNonempty X) :
    ∃ j m c : V, IsBooleanAlgebraOn (℘ X) j m c ∅ X := by
  obtain ⟨j, m, c, h, _⟩ := (powerSet_isAlgebraOfSubsets X).exists_booleanAlgebra hX
  exact ⟨j, m, c, h⟩

/-! ### Boolean algebra laws and difference -/

/-- Disjointness of two elements `a, b ∈ B` (`a ⊓ b = z`). -/
def BooleanDisjoint (B m z a b : V) : Prop :=
  a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, b⟩ₖ = z

/-- Boolean difference `a ⊓ c(b)`. -/
noncomputable def booleanDifference (m c a b : V) : V := m ‘ ⟨a, c ‘ b⟩ₖ

instance BooleanDisjoint.definable : ℒₛₑₜ-relation₅[V] BooleanDisjoint := by
  unfold BooleanDisjoint; zdef

instance booleanDifference.definable : ℒₛₑₜ-function₄[V] booleanDifference := by
  unfold booleanDifference; zdef

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

local notation:65 a:66 " ⊔ᵇ " b:65 => j ‘ ⟨a, b⟩ₖ
local notation:70 a:71 " ⊓ᵇ " b:70 => m ‘ ⟨a, b⟩ₖ
local notation:max "Cᵇ" a:arg => c ‘ a

theorem join_function : j ∈ B ^ (B ×ˢ B) := h.1
theorem meet_function : m ∈ B ^ (B ×ˢ B) := h.2.1
theorem compl_function : c ∈ B ^ B := h.2.2.1
theorem zero_mem : z ∈ B := h.2.2.2.1
theorem one_mem : o ∈ B := h.2.2.2.2.1
theorem zero_ne_one : z ≠ o := h.2.2.2.2.2.1

theorem join_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ b) ∈ B :=
  range_subset_of_mem_function h.join_function _
    (value_mem_range h.join_function (kpair_mem_iff.mpr ⟨ha, hb⟩))

theorem meet_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ∈ B :=
  range_subset_of_mem_function h.meet_function _
    (value_mem_range h.meet_function (kpair_mem_iff.mpr ⟨ha, hb⟩))

theorem compl_mem {a : V} (ha : a ∈ B) : Cᵇ a ∈ B :=
  range_subset_of_mem_function h.compl_function _ (value_mem_range h.compl_function ha)

theorem join_comm {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ b) = (b ⊔ᵇ a) :=
  (h.2.2.2.2.2.2.1 a ha b hb).1
theorem meet_comm {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) = (b ⊓ᵇ a) :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.1
theorem join_absorb {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊔ᵇ (a ⊓ᵇ b)) = a :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.2.1
theorem meet_absorb {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ (a ⊔ᵇ b)) = a :=
  (h.2.2.2.2.2.2.1 a ha b hb).2.2.2
theorem join_assoc {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ((a ⊔ᵇ b) ⊔ᵇ d) = (a ⊔ᵇ (b ⊔ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).1
theorem meet_assoc {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    ((a ⊓ᵇ b) ⊓ᵇ d) = (a ⊓ᵇ (b ⊓ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.1
theorem join_distrib {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    (a ⊔ᵇ (b ⊓ᵇ d)) = ((a ⊔ᵇ b) ⊓ᵇ (a ⊔ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.2.1
theorem meet_distrib {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) :
    (a ⊓ᵇ (b ⊔ᵇ d)) = ((a ⊓ᵇ b) ⊔ᵇ (a ⊓ᵇ d)) :=
  (h.2.2.2.2.2.2.2.1 a ha b hb d hd).2.2.2
theorem join_compl {a : V} (ha : a ∈ B) : (a ⊔ᵇ Cᵇ a) = o :=
  (h.2.2.2.2.2.2.2.2 a ha).1
theorem meet_compl {a : V} (ha : a ∈ B) : (a ⊓ᵇ Cᵇ a) = z :=
  (h.2.2.2.2.2.2.2.2 a ha).2

/-- Duality: interchanging join/meet and zero/one preserves the Boolean algebra axioms. -/
theorem dual : IsBooleanAlgebraOn B m j c o z :=
  ⟨h.meet_function, h.join_function, h.compl_function, h.one_mem, h.zero_mem, h.zero_ne_one.symm,
    fun _ ha _ hb ↦
      ⟨h.meet_comm ha hb, h.join_comm ha hb, h.meet_absorb ha hb, h.join_absorb ha hb⟩,
    fun _ ha _ hb _ hd ↦
      ⟨h.meet_assoc ha hb hd, h.join_assoc ha hb hd,
        h.meet_distrib ha hb hd, h.join_distrib ha hb hd⟩,
    fun _ ha ↦ ⟨h.meet_compl ha, h.join_compl ha⟩⟩

theorem join_self {a : V} (ha : a ∈ B) : (a ⊔ᵇ a) = a := by
  have he := h.join_absorb ha (h.join_mem ha ha)
  rwa [h.meet_absorb ha ha] at he

theorem meet_self {a : V} (ha : a ∈ B) : (a ⊓ᵇ a) = a := h.dual.join_self ha

theorem join_zero {a : V} (ha : a ∈ B) : (a ⊔ᵇ z) = a := by
  have he := h.join_absorb ha (h.compl_mem ha)
  rwa [h.meet_compl ha] at he

theorem meet_one {a : V} (ha : a ∈ B) : (a ⊓ᵇ o) = a := h.dual.join_zero ha

theorem join_one {a : V} (ha : a ∈ B) : (a ⊔ᵇ o) = o := calc
  (a ⊔ᵇ o) = (a ⊔ᵇ (a ⊔ᵇ Cᵇ a)) := by rw [h.join_compl ha]
  _ = ((a ⊔ᵇ a) ⊔ᵇ Cᵇ a) := (h.join_assoc ha ha (h.compl_mem ha)).symm
  _ = o := by rw [h.join_self ha, h.join_compl ha]

theorem meet_zero {a : V} (ha : a ∈ B) : (a ⊓ᵇ z) = z := h.dual.join_one ha

theorem compl_unique {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hj : (a ⊔ᵇ b) = o) (hm : (a ⊓ᵇ b) = z) : b = Cᵇ a := by
  have hbc : (b ⊓ᵇ Cᵇ a) = b := by
    have he := h.meet_distrib hb ha (h.compl_mem ha)
    rw [h.join_compl ha, h.meet_one hb, h.meet_comm hb ha, hm,
      h.join_comm h.zero_mem (h.meet_mem hb (h.compl_mem ha)),
      h.join_zero (h.meet_mem hb (h.compl_mem ha))] at he
    exact he.symm
  have hcb : (Cᵇ a ⊓ᵇ b) = Cᵇ a := by
    have he := h.meet_distrib (h.compl_mem ha) ha hb
    rw [hj, h.meet_one (h.compl_mem ha), h.meet_comm (h.compl_mem ha) ha,
      h.meet_compl ha, h.join_comm h.zero_mem (h.meet_mem (h.compl_mem ha) hb),
      h.join_zero (h.meet_mem (h.compl_mem ha) hb)] at he
    exact he.symm
  exact hbc.symm.trans ((h.meet_comm hb (h.compl_mem ha)).trans hcb)

theorem compl_involutive {a : V} (ha : a ∈ B) : Cᵇ (Cᵇ a) = a :=
  (h.compl_unique (h.compl_mem ha) ha
    (by rw [h.join_comm (h.compl_mem ha) ha, h.join_compl ha])
    (by rw [h.meet_comm (h.compl_mem ha) ha, h.meet_compl ha])).symm

theorem deMorgan_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    Cᵇ (a ⊔ᵇ b) = (Cᵇ a ⊓ᵇ Cᵇ b) := by
  apply Eq.symm
  apply h.compl_unique (h.join_mem ha hb) (h.meet_mem (h.compl_mem ha) (h.compl_mem hb))
  · have hleft : ((a ⊔ᵇ b) ⊔ᵇ Cᵇ a) = o := by
      rw [h.join_comm ha hb, h.join_assoc hb ha (h.compl_mem ha), h.join_compl ha, h.join_one hb]
    have hright : ((a ⊔ᵇ b) ⊔ᵇ Cᵇ b) = o := by
      rw [h.join_assoc ha hb (h.compl_mem hb), h.join_compl hb, h.join_one ha]
    rw [h.join_distrib (h.join_mem ha hb) (h.compl_mem ha) (h.compl_mem hb),
      hleft, hright, h.meet_self h.one_mem]
  · have hleft : (a ⊓ᵇ (Cᵇ a ⊓ᵇ Cᵇ b)) = z := by
      rw [← h.meet_assoc ha (h.compl_mem ha) (h.compl_mem hb), h.meet_compl ha,
        h.meet_comm h.zero_mem (h.compl_mem hb), h.meet_zero (h.compl_mem hb)]
    have hright : (b ⊓ᵇ (Cᵇ a ⊓ᵇ Cᵇ b)) = z := by
      rw [h.meet_comm (h.compl_mem ha) (h.compl_mem hb),
        ← h.meet_assoc hb (h.compl_mem hb) (h.compl_mem ha), h.meet_compl hb,
        h.meet_comm h.zero_mem (h.compl_mem ha), h.meet_zero (h.compl_mem ha)]
    rw [h.meet_comm (h.join_mem ha hb) (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)),
      h.meet_distrib (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) ha hb,
      h.meet_comm (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) ha,
      h.meet_comm (h.meet_mem (h.compl_mem ha) (h.compl_mem hb)) hb,
      hleft, hright, h.join_self h.zero_mem]

theorem deMorgan_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    Cᵇ (a ⊓ᵇ b) = (Cᵇ a ⊔ᵇ Cᵇ b) := h.dual.deMorgan_join ha hb

theorem disjoint_symm {a b : V} (hd : BooleanDisjoint B m z a b) : BooleanDisjoint B m z b a :=
  ⟨hd.2.1, hd.1, (h.meet_comm hd.2.1 hd.1).trans hd.2.2⟩

theorem difference_mem {a b : V} (ha : a ∈ B) (hb : b ∈ B) : booleanDifference m c a b ∈ B :=
  h.meet_mem ha (h.compl_mem hb)

theorem exists_differenceOperation : ∃ d : V, d ∈ B ^ (B ×ˢ B) ∧
    ∀ a ∈ B, ∀ b ∈ B, d ‘ ⟨a, b⟩ₖ = booleanDifference m c a b :=
  exists_binaryOperation_on B (booleanDifference m c) (by unfold booleanDifference; zdef)
    (fun _ ha _ hb ↦ h.difference_mem ha hb)

end IsBooleanAlgebraOn

/-! ### Boolean partial order -/

/-- The internal Boolean order `a ≤ b` defined by `a ⊓ c(b) = z`. -/
noncomputable def booleanOrder (B m c z : V) : V :=
  sep (B ×ˢ B) (fun p ↦ booleanDifference m c (kpair.π₁ p) (kpair.π₂ p) = z)
    (by unfold booleanDifference; zdef)

@[simp] theorem mem_booleanOrder {B m c z a b : V} :
    ⟨a, b⟩ₖ ∈ booleanOrder B m c z ↔ a ∈ B ∧ b ∈ B ∧ booleanDifference m c a b = z := by
  simp [booleanOrder, and_assoc]

instance booleanOrder.definable : ℒₛₑₜ-function₄[V] booleanOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun R B m c z : V ↦ ∀ p, p ∈ R ↔ p ∈ B ×ˢ B ∧
      booleanDifference m c (kpair.π₁ p) (kpair.π₂ p) = z) := by
    unfold booleanDifference; zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanOrder, mem_sep_iff]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

local notation:65 a:66 " ⊔ᵇ " b:65 => j ‘ ⟨a, b⟩ₖ
local notation:70 a:71 " ⊓ᵇ " b:70 => m ‘ ⟨a, b⟩ₖ
local notation:50 a:51 " ≼ᵇ " b:51 => ⟨a, b⟩ₖ ∈ booleanOrder B m c z

theorem difference_eq_zero_iff_meet_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    booleanDifference m c a b = z ↔ (a ⊓ᵇ b) = a := by
  unfold booleanDifference
  constructor
  · intro he
    have hd := h.meet_distrib ha hb (h.compl_mem hb)
    rw [h.join_compl hb, h.meet_one ha, he, h.join_zero (h.meet_mem ha hb)] at hd
    exact hd.symm
  · intro he
    calc (a ⊓ᵇ c ‘ b) = ((a ⊓ᵇ b) ⊓ᵇ c ‘ b) := by rw [he]
      _ = (a ⊓ᵇ (b ⊓ᵇ c ‘ b)) := h.meet_assoc ha hb (h.compl_mem hb)
      _ = z := by rw [h.meet_compl hb, h.meet_zero ha]

theorem order_iff_meet_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) : a ≼ᵇ b ↔ (a ⊓ᵇ b) = a := by
  simp only [mem_booleanOrder, ha, hb, true_and, h.difference_eq_zero_iff_meet_eq ha hb]

theorem order_iff_join_eq {a b : V} (ha : a ∈ B) (hb : b ∈ B) : a ≼ᵇ b ↔ (a ⊔ᵇ b) = b := by
  rw [h.order_iff_meet_eq ha hb]
  refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
  · calc (a ⊔ᵇ b) = (b ⊔ᵇ (b ⊓ᵇ a)) := by rw [h.meet_comm hb ha, he, h.join_comm hb ha]
      _ = b := h.join_absorb hb ha
  · calc (a ⊓ᵇ b) = (a ⊓ᵇ (a ⊔ᵇ b)) := by rw [he]
      _ = a := h.meet_absorb ha hb

theorem order_refl {a : V} (ha : a ∈ B) : a ≼ᵇ a := (h.order_iff_meet_eq ha ha).mpr (h.meet_self ha)

theorem order_antisymm {a b : V} (ha : a ∈ B) (hb : b ∈ B) (hab : a ≼ᵇ b) (hba : b ≼ᵇ a) :
    a = b :=
  ((h.order_iff_meet_eq ha hb).mp hab).symm.trans
    ((h.meet_comm ha hb).trans ((h.order_iff_meet_eq hb ha).mp hba))

theorem order_trans {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (hab : a ≼ᵇ b) (hbd : b ≼ᵇ d) : a ≼ᵇ d := by
  have he := (h.order_iff_meet_eq ha hb).mp hab
  have hf := (h.order_iff_meet_eq hb hd).mp hbd
  apply (h.order_iff_meet_eq ha hd).mpr
  calc (a ⊓ᵇ d) = ((a ⊓ᵇ b) ⊓ᵇ d) := by rw [he]
    _ = (a ⊓ᵇ (b ⊓ᵇ d)) := h.meet_assoc ha hb hd
    _ = a := by rw [hf, he]

theorem order_isPartialOrder : IsPartialOrderOn (booleanOrder B m c z) B :=
  ⟨sep_subset, fun _ ha ↦ h.order_refl ha,
   fun _ ha _ hb hab hba ↦ h.order_antisymm ha hb hab hba,
   fun _ ha _ hb _ hd hab hbd ↦ h.order_trans ha hb hd hab hbd⟩

theorem zero_le {a : V} (ha : a ∈ B) : z ≼ᵇ a :=
  (h.order_iff_meet_eq h.zero_mem ha).mpr (by rw [h.meet_comm h.zero_mem ha, h.meet_zero ha])

theorem le_one {a : V} (ha : a ∈ B) : a ≼ᵇ o :=
  (h.order_iff_meet_eq ha h.one_mem).mpr (h.meet_one ha)

theorem zero_isLeast : z ∈ B ∧ ∀ a ∈ B, z ≼ᵇ a := ⟨h.zero_mem, fun _ ha ↦ h.zero_le ha⟩

theorem one_isGreatest : o ∈ B ∧ ∀ a ∈ B, a ≼ᵇ o := ⟨h.one_mem, fun _ ha ↦ h.le_one ha⟩

theorem le_join_left {a b : V} (ha : a ∈ B) (hb : b ∈ B) : a ≼ᵇ (a ⊔ᵇ b) :=
  (h.order_iff_meet_eq ha (h.join_mem ha hb)).mpr (h.meet_absorb ha hb)

theorem le_join_right {a b : V} (ha : a ∈ B) (hb : b ∈ B) : b ≼ᵇ (a ⊔ᵇ b) := by
  rw [h.join_comm ha hb]; exact h.le_join_left hb ha

theorem join_le {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (had : a ≼ᵇ d) (hbd : b ≼ᵇ d) : (a ⊔ᵇ b) ≼ᵇ d := by
  apply (h.order_iff_join_eq (h.join_mem ha hb) hd).mpr
  rw [h.join_assoc ha hb hd, (h.order_iff_join_eq hb hd).mp hbd,
    (h.order_iff_join_eq ha hd).mp had]

theorem meet_le_left {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ≼ᵇ a := by
  apply (h.order_iff_join_eq (h.meet_mem ha hb) ha).mpr
  rw [h.join_comm (h.meet_mem ha hb) ha, h.join_absorb ha hb]

theorem meet_le_right {a b : V} (ha : a ∈ B) (hb : b ∈ B) : (a ⊓ᵇ b) ≼ᵇ b := by
  rw [h.meet_comm ha hb]; exact h.meet_le_left hb ha

theorem le_meet {a b d : V} (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B)
    (hda : d ≼ᵇ a) (hdb : d ≼ᵇ b) : d ≼ᵇ (a ⊓ᵇ b) := by
  apply (h.order_iff_meet_eq hd (h.meet_mem ha hb)).mpr
  rw [← h.meet_assoc hd ha hb, (h.order_iff_meet_eq hd ha).mp hda,
    (h.order_iff_meet_eq hd hb).mp hdb]

theorem join_isLeastUpperBound_pair {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    (a ⊔ᵇ b) ∈ B ∧ (∀ x ∈ ({a, b} : V), x ≼ᵇ (a ⊔ᵇ b)) ∧
      ∀ d ∈ B, (∀ x ∈ ({a, b} : V), x ≼ᵇ d) → (a ⊔ᵇ b) ≼ᵇ d :=
  ⟨h.join_mem ha hb, fun x hx ↦ by
      rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
      · exact h.le_join_left ha hb
      · exact h.le_join_right ha hb,
   fun _ hd hBound ↦ h.join_le ha hb hd (hBound a (by simp)) (hBound b (by simp))⟩

theorem meet_isGreatestLowerBound_pair {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    (a ⊓ᵇ b) ∈ B ∧ (∀ x ∈ ({a, b} : V), (a ⊓ᵇ b) ≼ᵇ x) ∧
      ∀ d ∈ B, (∀ x ∈ ({a, b} : V), d ≼ᵇ x) → d ≼ᵇ (a ⊓ᵇ b) :=
  ⟨h.meet_mem ha hb, fun x hx ↦ by
      rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
      · exact h.meet_le_left ha hb
      · exact h.meet_le_right ha hb,
   fun _ hd hBound ↦ h.le_meet ha hb hd (hBound a (by simp)) (hBound b (by simp))⟩

end IsBooleanAlgebraOn

/-! ### Subalgebras and generated subalgebras -/

/-- A subalgebra carrier closed under the ambient Boolean operations. -/
def IsBooleanSubalgebraOn (A B j m c z o : V) : Prop :=
  A ⊆ B ∧ z ∈ A ∧ o ∈ A ∧
  (∀ a ∈ A, ∀ b ∈ A, j ‘ ⟨a, b⟩ₖ ∈ A) ∧
  (∀ a ∈ A, ∀ b ∈ A, m ‘ ⟨a, b⟩ₖ ∈ A) ∧
  (∀ a ∈ A, c ‘ a ∈ A)

instance IsBooleanSubalgebraOn.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsBooleanSubalgebraOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanSubalgebraOn; zdef

namespace IsBooleanSubalgebraOn

variable {A B j m c z o : V} (hA : IsBooleanSubalgebraOn A B j m c z o)
include hA

theorem subset_carrier : A ⊆ B := hA.1
theorem zero_mem : z ∈ A := hA.2.1
theorem one_mem : o ∈ A := hA.2.2.1
theorem join_mem {a b : V} (ha : a ∈ A) (hb : b ∈ A) : j ‘ ⟨a, b⟩ₖ ∈ A := hA.2.2.2.1 a ha b hb
theorem meet_mem {a b : V} (ha : a ∈ A) (hb : b ∈ A) : m ‘ ⟨a, b⟩ₖ ∈ A := hA.2.2.2.2.1 a ha b hb
theorem compl_mem {a : V} (ha : a ∈ A) : c ‘ a ∈ A := hA.2.2.2.2.2 a ha

end IsBooleanSubalgebraOn

theorem restrict_mem_function_of_mapsTo {f X Y A D : V} (hf : f ∈ Y ^ X)
    (hAX : A ⊆ X) (hMap : ∀ a ∈ A, f ‘ a ∈ D) : f ↾ A ∈ D ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨hp, a, ha, b, rfl⟩ := mem_restrict_iff.mp hp
    exact kpair_mem_iff.mpr ⟨ha, value_eq_of_kpair_mem hf hp ▸ hMap a ha⟩
  · intro a ha
    obtain ⟨b, hb, hUnique⟩ := exists_unique_of_mem_function hf a (hAX a ha)
    exact ⟨b, kpair_mem_restrict_iff.mpr ⟨hb, ha⟩,
      fun d hd ↦ hUnique d (kpair_mem_restrict_iff.mp hd).1⟩

theorem restrict_value_eq_on_domain {f X Y A D a : V} (hf : f ∈ Y ^ X)
    (hr : f ↾ A ∈ D ^ A) (ha : a ∈ A) : (f ↾ A) ‘ a = f ‘ a := by
  obtain ⟨b, hb, _⟩ := exists_unique_of_mem_function hr a ha
  exact (value_eq_of_kpair_mem hr hb).trans
    (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hb).1).symm

/-- Restricting the ambient operations to a subalgebra carrier yields a Boolean algebra. -/
theorem IsBooleanSubalgebraOn.isBooleanAlgebra_restrict {A B j m c z o : V}
    (hA : IsBooleanSubalgebraOn A B j m c z o) (h : IsBooleanAlgebraOn B j m c z o) :
    IsBooleanAlgebraOn A (j ↾ (A ×ˢ A)) (m ↾ (A ×ˢ A)) (c ↾ A) z o := by
  have hProd : A ×ˢ A ⊆ B ×ˢ B := fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hA.subset_carrier a ha, hA.subset_carrier b hb⟩
  have hj := restrict_mem_function_of_mapsTo h.join_function hProd (D := A) fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp; exact hA.join_mem ha hb
  have hm := restrict_mem_function_of_mapsTo h.meet_function hProd (D := A) fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp; exact hA.meet_mem ha hb
  have hc := restrict_mem_function_of_mapsTo h.compl_function hA.subset_carrier
    fun _ ha ↦ hA.compl_mem ha
  have hjv : ∀ a ∈ A, ∀ b ∈ A, (j ↾ (A ×ˢ A)) ‘ ⟨a, b⟩ₖ = j ‘ ⟨a, b⟩ₖ :=
    fun _ ha _ hb ↦ restrict_value_eq_on_domain h.join_function hj (kpair_mem_iff.mpr ⟨ha, hb⟩)
  have hmv : ∀ a ∈ A, ∀ b ∈ A, (m ↾ (A ×ˢ A)) ‘ ⟨a, b⟩ₖ = m ‘ ⟨a, b⟩ₖ :=
    fun _ ha _ hb ↦ restrict_value_eq_on_domain h.meet_function hm (kpair_mem_iff.mpr ⟨ha, hb⟩)
  have hcv : ∀ a ∈ A, (c ↾ A) ‘ a = c ‘ a :=
    fun _ ha ↦ restrict_value_eq_on_domain h.compl_function hc ha
  refine ⟨hj, hm, hc, hA.zero_mem, hA.one_mem, h.zero_ne_one, ?_, ?_, ?_⟩
  · intro a ha b hb
    simp only [hjv, hmv, ha, hb, hA.join_mem, hA.meet_mem]
    exact ⟨h.join_comm (hA.1 a ha) (hA.1 b hb), h.meet_comm (hA.1 a ha) (hA.1 b hb),
      h.join_absorb (hA.1 a ha) (hA.1 b hb), h.meet_absorb (hA.1 a ha) (hA.1 b hb)⟩
  · intro a ha b hb d hd
    simp only [hjv, hmv, ha, hb, hd, hA.join_mem, hA.meet_mem]
    exact ⟨h.join_assoc (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.meet_assoc (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.join_distrib (hA.1 a ha) (hA.1 b hb) (hA.1 d hd),
      h.meet_distrib (hA.1 a ha) (hA.1 b hb) (hA.1 d hd)⟩
  · intro a ha
    rw [hcv a ha, hjv a ha _ (hA.compl_mem ha), hmv a ha _ (hA.compl_mem ha)]
    exact ⟨h.join_compl (hA.1 a ha), h.meet_compl (hA.1 a ha)⟩

noncomputable def booleanSubalgebrasContaining (S B j m c z o : V) : V :=
  sep (℘ B) (fun A ↦ IsBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A)
    (by unfold IsBooleanSubalgebraOn; zdef)

@[simp] theorem mem_booleanSubalgebrasContaining {S B j m c z o A : V} :
    A ∈ booleanSubalgebrasContaining S B j m c z o ↔
      IsBooleanSubalgebraOn A B j m c z o ∧ S ⊆ A := by
  simp only [booleanSubalgebrasContaining, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.subset_carrier, h⟩⟩

instance booleanSubalgebrasContaining.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦
      booleanSubalgebrasContaining (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ A,
      A ∈ v 0 ↔ IsBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ A) := by
    unfold IsBooleanSubalgebraOn; zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanSubalgebrasContaining (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_booleanSubalgebrasContaining]

noncomputable def generatedBooleanSubalgebra (S B j m c z o : V) : V :=
  intersectionWithin B (booleanSubalgebrasContaining S B j m c z o)

@[simp] theorem mem_generatedBooleanSubalgebra {S B j m c z o a : V} :
    a ∈ generatedBooleanSubalgebra S B j m c z o ↔
      a ∈ B ∧ ∀ A : V, IsBooleanSubalgebraOn A B j m c z o → S ⊆ A → a ∈ A := by
  simp only [generatedBooleanSubalgebra, mem_intersectionWithin, mem_booleanSubalgebrasContaining]
  exact ⟨fun h ↦ ⟨h.1, fun A hA hS ↦ h.2 A ⟨hA, hS⟩⟩, fun h ↦ ⟨h.1, fun A hA ↦ h.2 A hA.1 hA.2⟩⟩

instance generatedBooleanSubalgebra.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ generatedBooleanSubalgebra (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ a, a ∈ v 0 ↔ a ∈ v 2 ∧
      ∀ A : V, IsBooleanSubalgebraOn A (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) → v 1 ⊆ A → a ∈ A) := by
    unfold IsBooleanSubalgebraOn; zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = generatedBooleanSubalgebra (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_generatedBooleanSubalgebra]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem self_subalgebra : IsBooleanSubalgebraOn B B j m c z o :=
  ⟨subset_refl B, h.zero_mem, h.one_mem, fun _ ha _ hb ↦ h.join_mem ha hb,
    fun _ ha _ hb ↦ h.meet_mem ha hb, fun _ ha ↦ h.compl_mem ha⟩

theorem subalgebra_intersectionWithin {K : V}
    (hK : ∀ A ∈ K, IsBooleanSubalgebraOn A B j m c z o) :
    IsBooleanSubalgebraOn (intersectionWithin B K) B j m c z o :=
  ⟨fun _ ha ↦ (mem_intersectionWithin.mp ha).1,
   mem_intersectionWithin.mpr ⟨h.zero_mem, fun A hA ↦ (hK A hA).zero_mem⟩,
   mem_intersectionWithin.mpr ⟨h.one_mem, fun A hA ↦ (hK A hA).one_mem⟩,
   fun _ ha _ hb ↦ mem_intersectionWithin.mpr
     ⟨h.join_mem (mem_intersectionWithin.mp ha).1 (mem_intersectionWithin.mp hb).1,
      fun A hA ↦ (hK A hA).join_mem ((mem_intersectionWithin.mp ha).2 A hA)
        ((mem_intersectionWithin.mp hb).2 A hA)⟩,
   fun _ ha _ hb ↦ mem_intersectionWithin.mpr
     ⟨h.meet_mem (mem_intersectionWithin.mp ha).1 (mem_intersectionWithin.mp hb).1,
      fun A hA ↦ (hK A hA).meet_mem ((mem_intersectionWithin.mp ha).2 A hA)
        ((mem_intersectionWithin.mp hb).2 A hA)⟩,
   fun _ ha ↦ mem_intersectionWithin.mpr ⟨h.compl_mem (mem_intersectionWithin.mp ha).1,
     fun A hA ↦ (hK A hA).compl_mem ((mem_intersectionWithin.mp ha).2 A hA)⟩⟩

theorem subalgebra_sInter {K : V} (hNe : IsNonempty K)
    (hK : ∀ A ∈ K, IsBooleanSubalgebraOn A B j m c z o) :
    IsBooleanSubalgebraOn (⋂ˢ K) B j m c z o := by
  rw [← intersectionWithin_eq_sInter hNe fun A hA ↦ (hK A hA).subset_carrier]
  exact h.subalgebra_intersectionWithin hK

theorem subalgebrasContaining_nonempty {S : V} (hS : S ⊆ B) :
    IsNonempty (booleanSubalgebrasContaining S B j m c z o) :=
  ⟨B, mem_booleanSubalgebrasContaining.mpr ⟨h.self_subalgebra, hS⟩⟩

theorem generated_isSubalgebra (S : V) :
    IsBooleanSubalgebraOn (generatedBooleanSubalgebra S B j m c z o) B j m c z o :=
  h.subalgebra_intersectionWithin fun _ hA ↦ (mem_booleanSubalgebrasContaining.mp hA).1

omit h in
theorem subset_generated {S : V} (hS : S ⊆ B) : S ⊆ generatedBooleanSubalgebra S B j m c z o :=
  fun a ha ↦ mem_generatedBooleanSubalgebra.mpr ⟨hS a ha, fun _ _ hSA ↦ hSA a ha⟩

omit h in
theorem generated_least {S A : V} (hA : IsBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A) :
    generatedBooleanSubalgebra S B j m c z o ⊆ A :=
  fun _ ha ↦ (mem_generatedBooleanSubalgebra.mp ha).2 A hA hSA

theorem generated_eq_sInter {S : V} (hS : S ⊆ B) :
    generatedBooleanSubalgebra S B j m c z o = ⋂ˢ (booleanSubalgebrasContaining S B j m c z o) :=
  intersectionWithin_eq_sInter (h.subalgebrasContaining_nonempty hS)
    fun _ hA ↦ (mem_booleanSubalgebrasContaining.mp hA).1.subset_carrier

theorem generated_unique {S A : V} (hS : S ⊆ B)
    (hA : IsBooleanSubalgebraOn A B j m c z o) (hSA : S ⊆ A)
    (hLeast : ∀ D : V, IsBooleanSubalgebraOn D B j m c z o → S ⊆ D → A ⊆ D) :
    A = generatedBooleanSubalgebra S B j m c z o :=
  subset_antisymm (hLeast _ (h.generated_isSubalgebra S) (subset_generated hS))
    (generated_least hA hSA)

theorem generated_mono {S T : V} (hST : S ⊆ T) (hT : T ⊆ B) :
    generatedBooleanSubalgebra S B j m c z o ⊆ generatedBooleanSubalgebra T B j m c z o :=
  generated_least (h.generated_isSubalgebra T) (subset_trans hST (subset_generated hT))

omit h in
theorem generated_eq_of_subalgebra {A : V} (hA : IsBooleanSubalgebraOn A B j m c z o) :
    generatedBooleanSubalgebra A B j m c z o = A :=
  subset_antisymm (generated_least hA (subset_refl A)) (subset_generated hA.subset_carrier)

theorem generated_idempotent (S : V) :
    generatedBooleanSubalgebra (generatedBooleanSubalgebra S B j m c z o) B j m c z o =
      generatedBooleanSubalgebra S B j m c z o :=
  generated_eq_of_subalgebra (h.generated_isSubalgebra S)

end IsBooleanAlgebraOn

/-! ### Principal intervals and atoms -/

/-- The principal interval `{x ∈ B | x ⊓ p = x}` below `p`. -/
noncomputable def booleanInterval (B m p : V) : V := {x ∈ B ; m ‘ ⟨x, p⟩ₖ = x}

@[simp] theorem mem_booleanInterval {B m p x : V} :
    x ∈ booleanInterval B m p ↔ x ∈ B ∧ m ‘ ⟨x, p⟩ₖ = x := mem_sep_iff

instance booleanInterval.definable : ℒₛₑₜ-function₃[V] booleanInterval := by
  have hd : ℒₛₑₜ-relation₄[V] (fun I B m p : V ↦ ∀ x, x ∈ I ↔ x ∈ B ∧ m ‘ ⟨x, p⟩ₖ = x) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanInterval (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanInterval]

/-- Relative complementation `x ↦ p ⊓ c(x)` on `booleanInterval B m p`. -/
noncomputable def booleanIntervalComplement (B m c p : V) : V :=
  sep (booleanInterval B m p ×ˢ booleanInterval B m p)
    (fun q ↦ kpair.π₂ q = booleanDifference m c p (kpair.π₁ q))
    (by unfold booleanDifference; zdef)

@[simp] theorem mem_booleanIntervalComplement {B m c p x y : V} :
    ⟨x, y⟩ₖ ∈ booleanIntervalComplement B m c p ↔
      x ∈ booleanInterval B m p ∧ y ∈ booleanInterval B m p ∧ y = booleanDifference m c p x := by
  simp [booleanIntervalComplement, and_assoc]

instance booleanIntervalComplement.definable : ℒₛₑₜ-function₄[V] booleanIntervalComplement := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C B m c p : V ↦ ∀ q,
      q ∈ C ↔ q ∈ booleanInterval B m p ×ˢ booleanInterval B m p ∧
        kpair.π₂ q = booleanDifference m c p (kpair.π₁ q)) := by
    unfold booleanDifference; zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanIntervalComplement (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanIntervalComplement, mem_sep_iff]

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem mem_interval_iff_le {p x : V} (hp : p ∈ B) :
    x ∈ booleanInterval B m p ↔ x ∈ B ∧ ⟨x, p⟩ₖ ∈ booleanOrder B m c z := by
  rw [mem_booleanInterval]
  exact ⟨fun hx ↦ ⟨hx.1, (h.order_iff_meet_eq hx.1 hp).mpr hx.2⟩,
    fun hx ↦ ⟨hx.1, (h.order_iff_meet_eq hx.1 hp).mp hx.2⟩⟩

theorem interval_zero_mem {p : V} (hp : p ∈ B) : z ∈ booleanInterval B m p :=
  (h.mem_interval_iff_le hp).mpr ⟨h.zero_mem, h.zero_le hp⟩

theorem interval_top_mem {p : V} (hp : p ∈ B) : p ∈ booleanInterval B m p :=
  mem_booleanInterval.mpr ⟨hp, h.meet_self hp⟩

theorem interval_join_mem {p x y : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    j ‘ ⟨x, y⟩ₖ ∈ booleanInterval B m p := by
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  obtain ⟨hyB, hyp⟩ := (h.mem_interval_iff_le hp).mp hy
  exact (h.mem_interval_iff_le hp).mpr ⟨h.join_mem hxB hyB, h.join_le hxB hyB hp hxp hyp⟩

theorem interval_meet_mem {p x y : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) (hy : y ∈ booleanInterval B m p) :
    m ‘ ⟨x, y⟩ₖ ∈ booleanInterval B m p := by
  obtain ⟨hxB, hxp⟩ := (h.mem_interval_iff_le hp).mp hx
  have hyB := (mem_booleanInterval.mp hy).1
  exact (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem hxB hyB,
    h.order_trans (h.meet_mem hxB hyB) hxB hp (h.meet_le_left hxB hyB) hxp⟩

theorem interval_relativeComplement_mem {p x : V} (hp : p ∈ B)
    (hx : x ∈ booleanInterval B m p) : booleanDifference m c p x ∈ booleanInterval B m p :=
  (h.mem_interval_iff_le hp).mpr
    ⟨h.meet_mem hp (h.compl_mem (mem_booleanInterval.mp hx).1),
      h.meet_le_left hp (h.compl_mem (mem_booleanInterval.mp hx).1)⟩

theorem intervalComplement_function {p : V} (hp : p ∈ B) :
    booleanIntervalComplement B m c p ∈ booleanInterval B m p ^ booleanInterval B m p :=
  mem_function.intro sep_subset fun x hx ↦
    ⟨booleanDifference m c p x,
      mem_booleanIntervalComplement.mpr ⟨hx, h.interval_relativeComplement_mem hp hx, rfl⟩,
      fun _ hy ↦ (mem_booleanIntervalComplement.mp hy).2.2⟩

theorem intervalComplement_value {p x : V} (hp : p ∈ B) (hx : x ∈ booleanInterval B m p) :
    (booleanIntervalComplement B m c p) ‘ x = booleanDifference m c p x :=
  value_eq_of_kpair_mem (h.intervalComplement_function hp)
    (mem_booleanIntervalComplement.mpr ⟨hx, h.interval_relativeComplement_mem hp hx, rfl⟩)

/-- The principal interval below a nonzero element `p` is a Boolean algebra with relative
complementation. -/
theorem interval_isBooleanAlgebra {p : V} (hp : p ∈ B) (hpz : p ≠ z) :
    let I := booleanInterval B m p
    IsBooleanAlgebraOn I (j ↾ (I ×ˢ I)) (m ↾ (I ×ˢ I))
      (booleanIntervalComplement B m c p) z p := by
  let I := booleanInterval B m p
  change IsBooleanAlgebraOn I (j ↾ (I ×ˢ I)) (m ↾ (I ×ˢ I))
    (booleanIntervalComplement B m c p) z p
  have hSub : I ⊆ B := fun _ hx ↦ (mem_booleanInterval.mp hx).1
  have hProd : I ×ˢ I ⊆ B ×ˢ B := fun q hq ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq
    exact kpair_mem_iff.mpr ⟨hSub x hx, hSub y hy⟩
  have hj := restrict_mem_function_of_mapsTo h.join_function hProd (D := I) fun q hq ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq; exact h.interval_join_mem hp hx hy
  have hm := restrict_mem_function_of_mapsTo h.meet_function hProd (D := I) fun q hq ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hq; exact h.interval_meet_mem hp hx hy
  have hjv : ∀ x ∈ I, ∀ y ∈ I, (j ↾ (I ×ˢ I)) ‘ ⟨x, y⟩ₖ = j ‘ ⟨x, y⟩ₖ :=
    fun _ hx _ hy ↦ restrict_value_eq_on_domain h.join_function hj (kpair_mem_iff.mpr ⟨hx, hy⟩)
  have hmv : ∀ x ∈ I, ∀ y ∈ I, (m ↾ (I ×ˢ I)) ‘ ⟨x, y⟩ₖ = m ‘ ⟨x, y⟩ₖ :=
    fun _ hx _ hy ↦ restrict_value_eq_on_domain h.meet_function hm (kpair_mem_iff.mpr ⟨hx, hy⟩)
  have hJoin : ∀ x ∈ I, ∀ y ∈ I, j ‘ ⟨x, y⟩ₖ ∈ I := fun _ hx _ hy ↦ h.interval_join_mem hp hx hy
  have hMeet : ∀ x ∈ I, ∀ y ∈ I, m ‘ ⟨x, y⟩ₖ ∈ I := fun _ hx _ hy ↦ h.interval_meet_mem hp hx hy
  refine ⟨hj, hm, h.intervalComplement_function hp, h.interval_zero_mem hp,
    h.interval_top_mem hp, hpz.symm, ?_, ?_, ?_⟩
  · intro x hx y hy
    simp only [hjv, hmv, hx, hy, hJoin, hMeet]
    exact ⟨h.join_comm (hSub x hx) (hSub y hy), h.meet_comm (hSub x hx) (hSub y hy),
      h.join_absorb (hSub x hx) (hSub y hy), h.meet_absorb (hSub x hx) (hSub y hy)⟩
  · intro x hx y hy d hd
    simp only [hjv, hmv, hx, hy, hd, hJoin, hMeet]
    exact ⟨h.join_assoc (hSub x hx) (hSub y hy) (hSub d hd),
      h.meet_assoc (hSub x hx) (hSub y hy) (hSub d hd),
      h.join_distrib (hSub x hx) (hSub y hy) (hSub d hd),
      h.meet_distrib (hSub x hx) (hSub y hy) (hSub d hd)⟩
  · intro x hx
    rw [h.intervalComplement_value hp hx,
      hjv x hx _ (h.interval_relativeComplement_mem hp hx),
      hmv x hx _ (h.interval_relativeComplement_mem hp hx)]
    have hxB := hSub x hx
    have hxp := ((h.mem_interval_iff_le hp).mp hx).2
    unfold booleanDifference
    exact ⟨by rw [h.join_distrib hxB hp (h.compl_mem hxB), (h.order_iff_join_eq hxB hp).mp hxp,
        h.join_compl hxB, h.meet_one hp],
      by rw [h.meet_comm hp (h.compl_mem hxB), ← h.meet_assoc hxB (h.compl_mem hxB) hp,
        h.meet_compl hxB, h.meet_comm h.zero_mem hp, h.meet_zero hp]⟩

theorem interval_one : booleanInterval B m o = B :=
  subset_antisymm (fun _ hx ↦ (mem_booleanInterval.mp hx).1)
    fun _ hx ↦ (h.mem_interval_iff_le h.one_mem).mpr ⟨hx, h.le_one hx⟩

theorem interval_zero : booleanInterval B m z = {z} := by
  ext x
  rw [mem_booleanInterval]
  refine ⟨fun hx ↦ by simpa using hx.2.symm.trans (h.meet_zero hx.1), fun hx ↦ ?_⟩
  have he : x = z := by simpa using hx
  subst x
  exact ⟨h.zero_mem, h.meet_self h.zero_mem⟩

end IsBooleanAlgebraOn

/-- An atom: a nonzero element with no elements strictly between `z` and itself. -/
def IsBooleanAtom (B m z a : V) : Prop :=
  a ∈ B ∧ a ≠ z ∧ ∀ b ∈ booleanInterval B m a, b = z ∨ b = a

instance IsBooleanAtom.definable : ℒₛₑₜ-relation₄[V] IsBooleanAtom := by
  unfold IsBooleanAtom; zdef

def IsAtomicBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧
    ∀ a ∈ B, a ≠ z → ∃ b ∈ booleanInterval B m a, IsBooleanAtom B m z b

def IsAtomlessBooleanAlgebraOn (B j m c z o : V) : Prop :=
  IsBooleanAlgebraOn B j m c z o ∧ ∀ a : V, ¬ IsBooleanAtom B m z a

instance IsAtomicBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsAtomicBooleanAlgebraOn (V := V)) := by
  unfold IsAtomicBooleanAlgebraOn IsBooleanAlgebraOn IsBooleanAtom; zdef

instance IsAtomlessBooleanAlgebraOn.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsAtomlessBooleanAlgebraOn (V := V)) := by
  unfold IsAtomlessBooleanAlgebraOn IsBooleanAlgebraOn IsBooleanAtom; zdef

theorem IsAtomicBooleanAlgebraOn.isBooleanAlgebra {B j m c z o : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) : IsBooleanAlgebraOn B j m c z o := h.1

theorem IsAtomlessBooleanAlgebraOn.isBooleanAlgebra {B j m c z o : V}
    (h : IsAtomlessBooleanAlgebraOn B j m c z o) : IsBooleanAlgebraOn B j m c z o := h.1

theorem IsAtomicBooleanAlgebraOn.exists_atom_le {B j m c z o a : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) (ha : a ∈ B) (haz : a ≠ z) :
    ∃ b : V, IsBooleanAtom B m z b ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  obtain ⟨b, hb, hAtom⟩ := h.2 a ha haz
  exact ⟨b, hAtom, ((h.1.mem_interval_iff_le ha).mp hb).2⟩

theorem IsAtomicBooleanAlgebraOn.not_atomless {B j m c z o : V}
    (h : IsAtomicBooleanAlgebraOn B j m c z o) : ¬ IsAtomlessBooleanAlgebraOn B j m c z o := by
  intro hNo
  obtain ⟨a, _, ha⟩ := h.2 o h.1.one_mem h.1.zero_ne_one.symm
  exact hNo.2 a ha

namespace IsBooleanAlgebraOn

variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem atom_iff_minimal_nonzero (a : V) : IsBooleanAtom B m z a ↔
    a ∈ B ∧ a ≠ z ∧ ∀ b ∈ B, ⟨b, a⟩ₖ ∈ booleanOrder B m c z → b = z ∨ b = a :=
  ⟨fun ha ↦ ⟨ha.1, ha.2.1, fun b hb hba ↦ ha.2.2 b ((h.mem_interval_iff_le ha.1).mpr ⟨hb, hba⟩)⟩,
   fun ha ↦ ⟨ha.1, ha.2.1, fun b hb ↦
     ha.2.2 b ((h.mem_interval_iff_le ha.1).mp hb).1 ((h.mem_interval_iff_le ha.1).mp hb).2⟩⟩

theorem atom_iff_interval_eq_pair {a : V} (ha : a ∈ B) (haz : a ≠ z) :
    IsBooleanAtom B m z a ↔ booleanInterval B m a = {z, a} := by
  refine ⟨fun hAtom ↦ subset_antisymm (fun b hb ↦ by simpa using hAtom.2.2 b hb) fun b hb ↦ ?_,
    fun he ↦ ⟨ha, haz, fun b hb ↦ by rw [he] at hb; simpa using hb⟩⟩
  rcases (show b = z ∨ b = a by simpa using hb) with rfl | rfl
  · exact h.interval_zero_mem ha
  · exact h.interval_top_mem ha

theorem atomless_iff_nonzero_has_smaller : IsAtomlessBooleanAlgebraOn B j m c z o ↔
    ∀ a ∈ B, a ≠ z → ∃ b ∈ B, b ≠ z ∧ b ≠ a ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hNo a ha haz
    by_contra hNone
    refine hNo.2 a ⟨ha, haz, fun b hb ↦ ?_⟩
    by_cases hbz : b = z
    · exact Or.inl hbz
    by_cases hba : b = a
    · exact Or.inr hba
    obtain ⟨hbB, hle⟩ := (h.mem_interval_iff_le ha).mp hb
    exact (hNone ⟨b, hbB, hbz, hba, hle⟩).elim
  · intro hSplit
    refine ⟨h, fun a hAtom ↦ ?_⟩
    obtain ⟨b, hb, hbz, hba, hle⟩ := hSplit a hAtom.1 hAtom.2.1
    rcases hAtom.2.2 b ((h.mem_interval_iff_le hAtom.1).mpr ⟨hb, hle⟩) with he | he
    · exact hbz he
    · exact hba he

end IsBooleanAlgebraOn

/-! ### Refinements, dense subsets, and open-dense subsets -/

/-- `A` refines `D` in `B`: every element of `A` lies below some element of `D`. -/
def IsBooleanRefinement (A D B m c z : V) : Prop :=
  A ⊆ B ∧ D ⊆ B ∧ ∀ a ∈ A, ∃ d ∈ D, ⟨a, d⟩ₖ ∈ booleanOrder B m c z

/-- Dense subset of the nonzero elements of `B`. -/
def IsDenseBooleanSubset (D B m c z : V) : Prop :=
  D ⊆ B ∧ z ∉ D ∧ ∀ b ∈ B, b ≠ z → ∃ d ∈ D, ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- Open-dense subset of `B \ {z}`: dense and closed downwards among nonzero elements. -/
def IsOpenDenseBooleanSubset (D B m c z : V) : Prop :=
  IsDenseBooleanSubset D B m c z ∧ ∀ d ∈ D, ∀ b ∈ B, b ≠ z →
    ⟨b, d⟩ₖ ∈ booleanOrder B m c z → b ∈ D

instance IsBooleanRefinement.definable :
    Language.DefinableRel₆ ℒₛₑₜ (IsBooleanRefinement (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun A D B m c z : V ↦
      A ⊆ B ∧ D ⊆ B ∧ ∀ a ∈ A, ∃ d ∈ D,
        a ∈ B ∧ d ∈ B ∧ m ‘ ⟨a, c ‘ d⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsBooleanRefinement, mem_booleanOrder, booleanDifference]

instance IsDenseBooleanSubset.definable : ℒₛₑₜ-relation₅[V] IsDenseBooleanSubset := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D B m c z : V ↦
      D ⊆ B ∧ z ∉ D ∧ ∀ b ∈ B, b ≠ z → ∃ d ∈ D,
        d ∈ B ∧ b ∈ B ∧ m ‘ ⟨d, c ‘ b⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsDenseBooleanSubset, mem_booleanOrder, booleanDifference]

instance IsOpenDenseBooleanSubset.definable : ℒₛₑₜ-relation₅[V] IsOpenDenseBooleanSubset := by
  have hd : ℒₛₑₜ-relation₅[V] (fun D B m c z : V ↦
      (D ⊆ B ∧ z ∉ D ∧ ∀ b ∈ B, b ≠ z → ∃ d ∈ D, d ∈ B ∧ b ∈ B ∧ m ‘ ⟨d, c ‘ b⟩ₖ = z) ∧
      ∀ d ∈ D, ∀ b ∈ B, b ≠ z → (b ∈ B ∧ d ∈ B ∧ m ‘ ⟨b, c ‘ d⟩ₖ = z) → b ∈ D) := by zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsOpenDenseBooleanSubset, IsDenseBooleanSubset, mem_booleanOrder, booleanDifference]

theorem IsBooleanAlgebraOn.refinement_refl {B j m c z o A : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hA : A ⊆ B) : IsBooleanRefinement A A B m c z :=
  ⟨hA, hA, fun a ha ↦ ⟨a, ha, h.order_refl (hA a ha)⟩⟩

theorem IsBooleanAlgebraOn.refinement_trans {B j m c z o A D E : V}
    (h : IsBooleanAlgebraOn B j m c z o)
    (hAD : IsBooleanRefinement A D B m c z) (hDE : IsBooleanRefinement D E B m c z) :
    IsBooleanRefinement A E B m c z :=
  ⟨hAD.1, hDE.2.1, fun a ha ↦ by
    obtain ⟨d, hd, had⟩ := hAD.2.2 a ha
    obtain ⟨e, he, hde⟩ := hDE.2.2 d hd
    exact ⟨e, he, h.order_trans (hAD.1 a ha) (hAD.2.1 d hd) (hDE.2.1 e he) had hde⟩⟩

/-! ### Homomorphisms, embeddings, isomorphisms, and order isomorphisms -/

def IsBooleanHomomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  f ∈ D ^ B ∧ f ‘ z = Z ∧ f ‘ o = O ∧
  (∀ a ∈ B, ∀ b ∈ B, f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ) ∧
  (∀ a ∈ B, ∀ b ∈ B, f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ) ∧
  (∀ a ∈ B, f ‘ (c ‘ a) = C ‘ (f ‘ a))

def IsBooleanEmbedding (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanHomomorphism f B D j m c z o J M C Z O ∧ Injective f

def IsBooleanIsomorphism (f B D j m c z o J M C Z O : V) : Prop :=
  IsBooleanEmbedding f B D j m c z o J M C Z O ∧ range f = D

instance IsBooleanHomomorphism.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanHomomorphism (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanHomomorphism; zdef

instance IsBooleanEmbedding.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanEmbedding (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanEmbedding IsBooleanHomomorphism; zdef

instance IsBooleanIsomorphism.definable : Language.Definable ℒₛₑₜ (fun v : Fin 13 → V ↦
    IsBooleanIsomorphism (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)
      (v 8) (v 9) (v 10) (v 11) (v 12)) := by
  unfold IsBooleanIsomorphism IsBooleanEmbedding IsBooleanHomomorphism; zdef

theorem function_range_preimage {f B D y : V} (hf : f ∈ D ^ B) (hy : y ∈ range f) :
    ∃ x ∈ B, f ‘ x = y := by
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  exact ⟨x, (mem_of_mem_functions hf hxy).1, value_eq_of_kpair_mem hf hxy⟩

theorem function_injective_value {f B D x y : V} (hf : f ∈ D ^ B) (hi : Injective f)
    (hx : x ∈ B) (hy : y ∈ B) (he : f ‘ x = f ‘ y) : x = y := by
  obtain ⟨u, hu, _⟩ := exists_unique_of_mem_function hf x hx
  obtain ⟨v, hv, _⟩ := exists_unique_of_mem_function hf y hy
  have huv : u = v := (value_eq_of_kpair_mem hf hu).symm.trans
    (he.trans (value_eq_of_kpair_mem hf hv))
  subst v
  exact hi x y u hu hv

namespace IsBooleanHomomorphism

variable {f B D j m c z o J M C Z O : V}
variable (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
include hf

theorem mem_function : f ∈ D ^ B := hf.1
theorem map_zero : f ‘ z = Z := hf.2.1
theorem map_one : f ‘ o = O := hf.2.2.1
theorem map_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ := hf.2.2.2.1 a ha b hb
theorem map_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ := hf.2.2.2.2.1 a ha b hb
theorem map_compl {a : V} (ha : a ∈ B) : f ‘ (c ‘ a) = C ‘ (f ‘ a) := hf.2.2.2.2.2 a ha
theorem value_mem {a : V} (ha : a ∈ B) : f ‘ a ∈ D :=
  range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 ha)

theorem range_isSubalgebra (hB : IsBooleanAlgebraOn B j m c z o) :
    IsBooleanSubalgebraOn (range f) D J M C Z O := by
  refine ⟨range_subset_of_mem_function hf.1, hf.map_zero ▸ value_mem_range hf.1 hB.zero_mem,
    hf.map_one ▸ value_mem_range hf.1 hB.one_mem, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_,
    fun x hx ↦ ?_⟩
  · obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.1 hy
    rw [← hf.map_join ha hb]; exact value_mem_range hf.1 (hB.join_mem ha hb)
  · obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    obtain ⟨b, hb, rfl⟩ := function_range_preimage hf.1 hy
    rw [← hf.map_meet ha hb]; exact value_mem_range hf.1 (hB.meet_mem ha hb)
  · obtain ⟨a, ha, rfl⟩ := function_range_preimage hf.1 hx
    rw [← hf.map_compl ha]; exact value_mem_range hf.1 (hB.compl_mem ha)

theorem preserves_order (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanOrder B m c z) : ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := by
  apply (hD.order_iff_meet_eq (hf.value_mem ha) (hf.value_mem hb)).mpr
  rw [← hf.map_meet ha hb, (hB.order_iff_meet_eq ha hb).mp hab]

theorem order_iff_of_injective (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsBooleanAlgebraOn D J M C Z O) (hi : Injective f) {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z :=
  ⟨fun he ↦ (hB.order_iff_meet_eq ha hb).mpr <|
      function_injective_value hf.1 hi (hB.meet_mem ha hb) ha <| by
        rw [hf.map_meet ha hb]
        exact (hD.order_iff_meet_eq (hf.value_mem ha) (hf.value_mem hb)).mp he,
   hf.preserves_order hB hD ha hb⟩

theorem to_range (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    let R := range f
    IsBooleanHomomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O := by
  let R := range f
  have hR := (hf.range_isSubalgebra hB).isBooleanAlgebra_restrict hD
  have hfr : f ∈ R ^ B := by
    have : IsFunction f := IsFunction.of_mem hf.1
    have h := IsFunction.mem_function f
    rwa [domain_eq_of_mem_function hf.1] at h
  refine ⟨hfr, hf.map_zero, hf.map_one, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩
  · rw [restrict_value_eq_on_domain hD.join_function hR.join_function
      (kpair_mem_iff.mpr ⟨value_mem_range hf.1 ha, value_mem_range hf.1 hb⟩)]
    exact hf.map_join ha hb
  · rw [restrict_value_eq_on_domain hD.meet_function hR.meet_function
      (kpair_mem_iff.mpr ⟨value_mem_range hf.1 ha, value_mem_range hf.1 hb⟩)]
    exact hf.map_meet ha hb
  · rw [restrict_value_eq_on_domain hD.compl_function hR.compl_function (value_mem_range hf.1 ha)]
    exact hf.map_compl ha

end IsBooleanHomomorphism

theorem IsBooleanEmbedding.isomorphism_to_range {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanEmbedding f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    let R := range f
    IsBooleanSubalgebraOn R D J M C Z O ∧
    IsBooleanIsomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O :=
  ⟨hf.1.range_isSubalgebra hB, ⟨hf.1.to_range hB hD, hf.2⟩, rfl⟩

theorem IsBooleanIsomorphism.isOrderIso {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanIsomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f :=
  ⟨hf.1.1.1, hf.1.2, hf.2, fun _ ha _ hb ↦ (hf.1.1.order_iff_of_injective hB hD hf.1.2 ha hb).symm⟩

/-- A bijective order isomorphism between Boolean algebras is a Boolean isomorphism. -/
theorem IsOrderIso.isBooleanIsomorphism {f B D j m c z o J M C Z O : V}
    (hf : IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIsomorphism f B D j m c z o J M C Z O := by
  have hVal : ∀ a ∈ B, f ‘ a ∈ D := fun _ ha ↦
    range_subset_of_mem_function hf.1 _ (value_mem_range hf.1 ha)
  have hPre : ∀ y ∈ D, ∃ a ∈ B, f ‘ a = y :=
    fun _ hy ↦ function_range_preimage hf.1 (hf.2.2.1.symm ▸ hy)
  have hFor : ∀ a ∈ B, ∀ b ∈ B, ⟨a, b⟩ₖ ∈ booleanOrder B m c z →
      ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z := fun a ha b hb ↦ (hf.2.2.2 a ha b hb).mp
  have hBack : ∀ a ∈ B, ∀ b ∈ B, ⟨f ‘ a, f ‘ b⟩ₖ ∈ booleanOrder D M C Z →
      ⟨a, b⟩ₖ ∈ booleanOrder B m c z := fun a ha b hb ↦ (hf.2.2.2 a ha b hb).mpr
  have hz : f ‘ z = Z := hD.order_antisymm (hVal z hB.zero_mem) hD.zero_mem
    (by obtain ⟨a, ha, he⟩ := hPre Z hD.zero_mem
        simpa only [he] using hFor z hB.zero_mem a ha (hB.zero_le ha))
    (hD.zero_le (hVal z hB.zero_mem))
  have ho : f ‘ o = O := hD.order_antisymm (hVal o hB.one_mem) hD.one_mem
    (hD.le_one (hVal o hB.one_mem))
    (by obtain ⟨a, ha, he⟩ := hPre O hD.one_mem
        rw [← he]; exact hFor a ha o hB.one_mem (hB.le_one ha))
  have hj : ∀ a ∈ B, ∀ b ∈ B, f ‘ (j ‘ ⟨a, b⟩ₖ) = J ‘ ⟨f ‘ a, f ‘ b⟩ₖ := fun a ha b hb ↦ by
    have hab := hB.join_mem ha hb
    have hfa := hVal a ha
    have hfb := hVal b hb
    apply hD.order_antisymm (hVal _ hab) (hD.join_mem hfa hfb)
    · obtain ⟨d, hd, he⟩ := hPre _ (hD.join_mem hfa hfb)
      rw [← he]
      exact hFor _ hab d hd (hB.join_le ha hb hd
        (hBack a ha d hd (by rw [he]; exact hD.le_join_left hfa hfb))
        (hBack b hb d hd (by rw [he]; exact hD.le_join_right hfa hfb)))
    · exact hD.join_le hfa hfb (hVal _ hab)
        (hFor a ha _ hab (hB.le_join_left ha hb)) (hFor b hb _ hab (hB.le_join_right ha hb))
  have hm : ∀ a ∈ B, ∀ b ∈ B, f ‘ (m ‘ ⟨a, b⟩ₖ) = M ‘ ⟨f ‘ a, f ‘ b⟩ₖ := fun a ha b hb ↦ by
    have hab := hB.meet_mem ha hb
    have hfa := hVal a ha
    have hfb := hVal b hb
    apply hD.order_antisymm (hVal _ hab) (hD.meet_mem hfa hfb)
    · exact hD.le_meet hfa hfb (hVal _ hab)
        (hFor _ hab a ha (hB.meet_le_left ha hb)) (hFor _ hab b hb (hB.meet_le_right ha hb))
    · obtain ⟨d, hd, he⟩ := hPre _ (hD.meet_mem hfa hfb)
      rw [← he]
      exact hFor d hd _ hab (hB.le_meet ha hb hd
        (hBack d hd a ha (by rw [he]; exact hD.meet_le_left hfa hfb))
        (hBack d hd b hb (by rw [he]; exact hD.meet_le_right hfa hfb)))
  have hc : ∀ a ∈ B, f ‘ (c ‘ a) = C ‘ (f ‘ a) := fun a ha ↦
    hD.compl_unique (hVal a ha) (hVal _ (hB.compl_mem ha))
      (by rw [← hj a ha _ (hB.compl_mem ha), hB.join_compl ha, ho])
      (by rw [← hm a ha _ (hB.compl_mem ha), hB.meet_compl ha, hz])
  exact ⟨⟨⟨hf.1, hz, ho, hj, hm, hc⟩, hf.2.1⟩, hf.2.2.1⟩

theorem booleanIsomorphism_iff_orderIso {f B D j m c z o J M C Z O : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIsomorphism f B D j m c z o J M C Z O ↔
      IsOrderIso (booleanOrder B m c z) B (booleanOrder D M C Z) D f :=
  ⟨fun hf ↦ hf.isOrderIso hB hD, fun hf ↦ hf.isBooleanIsomorphism hB hD⟩

theorem booleanEmbedding_iff_isomorphism_subalgebra {f B D j m c z o J M C Z O : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanEmbedding f B D j m c z o J M C Z O ↔
      ∃ R : V, IsBooleanSubalgebraOn R D J M C Z O ∧
        IsBooleanIsomorphism f B R j m c z o (J ↾ (R ×ˢ R)) (M ↾ (R ×ˢ R)) (C ↾ R) Z O := by
  refine ⟨fun hf ↦ ⟨range f, hf.isomorphism_to_range hB hD⟩, fun ⟨R, hR, hf⟩ ↦ ?_⟩
  have hA := hR.isBooleanAlgebra_restrict hD
  have hHom := hf.1.1
  refine ⟨⟨mem_function_of_mem_function_of_subset hHom.1 hR.subset_carrier,
    hHom.map_zero, hHom.map_one, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_, fun a ha ↦ ?_⟩, hf.1.2⟩
  · have he := hHom.map_join ha hb
    rwa [restrict_value_eq_on_domain hD.join_function hA.join_function
      (kpair_mem_iff.mpr ⟨hHom.value_mem ha, hHom.value_mem hb⟩)] at he
  · have he := hHom.map_meet ha hb
    rwa [restrict_value_eq_on_domain hD.meet_function hA.meet_function
      (kpair_mem_iff.mpr ⟨hHom.value_mem ha, hHom.value_mem hb⟩)] at he
  · have he := hHom.map_compl ha
    rwa [restrict_value_eq_on_domain hD.compl_function hA.compl_function (hHom.value_mem ha)] at he

end FFL.FirstOrder.SetTheory
