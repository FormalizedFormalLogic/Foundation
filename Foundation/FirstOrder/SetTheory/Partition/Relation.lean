module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Club.SmallSubsetBasis
public import Foundation.FirstOrder.SetTheory.Filter.Ramsey
public import Foundation.FirstOrder.SetTheory.Partition.DeltaSystem

/-!
# Pair Partitions, Sierpiński Colorings, and Finite Partition Relations

This file establishes the foundational partition calculus and negative pair-partition obstructions
in `ZF` and `ZFC`:
- first binary difference coordinates and the binary lexicographic linear order on `2 ^ κ`
  (`binaryLexRel_isStrictLinearOrder`);
- non-existence of strictly monotone binary lexicographic sequences of length `κ⁺`
  (`no_binaryLex_successor_cardinal_sequence`);
- the `ZF` `κ`-color partition of `[2^κ]^2` with no homogeneous triple
  (`exists_binary_pair_partition`);
- Sierpiński's two-color partition showing `2^κ ↛ (κ⁺, κ⁺)^2`
  (`exists_binary_two_color_partition`, `not_binary_symmetric_pair_partition`);
- asymmetric pair partition relations `X → (μ, ν)^2` (`HasAsymmetricPairPartitionRelation`),
  cardinality transport, target monotonicity, constant-or-injective dichotomy, and the
  dense/sparse forward-neighborhood dichotomy
  (`omega_homogeneous_or_small_forward_neighborhoods`);
- general finite partition relations `X → (μ)^n_ν` (`HasPartitionRelation`), regular-cardinal
  pigeonhole (`HasChoice.exists_large_constant_subset`), arity-one partition relations, passing
  to literal set partitions (`HasPartitionRelation.homogeneous_block`), and the `n = 0` beth
  partition base (`HasChoice.beth_partitionRelation_zero`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Partition Properties).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Unordered pairs and first binary difference -/

theorem pair_cardEQ_two {x y : V} (hxy : x ≠ y) : insert x ({y} : V) ≋ (2 : V) := by
  have hy : ({y} : V) ≋ (1 : V) := by
    simpa [succ, one_def, zero_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := y))
  exact hy.insert_succ (fun h ↦ hxy (mem_singleton_iff.mp h))

theorem pair_mem_subsetsOfCardinality_two {x y X : V} (hx : x ∈ X) (hy : y ∈ X)
    (hxy : x ≠ y) : insert x ({y} : V) ∈ subsetsOfCardinality X 2 :=
  mem_subsetsOfCardinality.mpr ⟨fun _ hz ↦ by
    rcases mem_insert.mp hz with he | hz
    · exact he.symm ▸ hx
    · exact (mem_singleton_iff.mp hz).symm ▸ hy,
    pair_cardEQ_two hxy⟩

theorem mem_subsetsOfCardinality_two_iff {p X : V} :
    p ∈ subsetsOfCardinality X 2 ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ p = insert x ({y} : V) := by
  constructor
  · intro hp
    obtain ⟨hpX, hpTwo⟩ := mem_subsetsOfCardinality.mp hp
    obtain ⟨e, he⟩ := hpTwo.symm.exists_bijective
    have h0 : (0 : V) ∈ (2 : V) := by simp
    have h1 : (1 : V) ∈ (2 : V) := by simp
    obtain ⟨x, hx, h0x⟩ := exists_of_mem_function he.1 0 h0
    obtain ⟨y, hy, h1y⟩ := exists_of_mem_function he.1 1 h1
    have hxy : x ≠ y := fun h ↦ zero_ne_one (he.2.1 0 1 y (h ▸ h0x) h1y)
    refine ⟨x, hpX x hx, y, hpX y hy, hxy, ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨i, hiz⟩ := mem_range_iff.mp (he.2.2.symm ▸ hz)
      rcases (mem_two_iff i).mp (mem_of_mem_functions he.1 hiz).1 with rfl | rfl
      · have heq := (value_eq_of_kpair_mem he.1 hiz).symm.trans (value_eq_of_kpair_mem he.1 h0x)
        exact mem_insert.mpr (Or.inl heq)
      · have heq := (value_eq_of_kpair_mem he.1 hiz).symm.trans (value_eq_of_kpair_mem he.1 h1y)
        exact mem_insert.mpr (Or.inr (mem_singleton_iff.mpr heq))
    · intro hz
      exact (mem_insert.mp hz).elim (fun h ↦ h.symm ▸ hx)
        (fun h ↦ (mem_singleton_iff.mp h).symm ▸ hy)
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact pair_mem_subsetsOfCardinality_two hx hy hxy

/-- `i ∈ κ` is the first coordinate where two members of `p` disagree. -/
def IsFirstBinaryDifference (κ p i : V) : Prop :=
  i ∈ κ ∧ (∀ f ∈ p, ∀ g ∈ p, ∀ j ∈ i, f ‘ j = g ‘ j) ∧
    ∃ f ∈ p, ∃ g ∈ p, f ‘ i ≠ g ‘ i

instance IsFirstBinaryDifference.definable : ℒₛₑₜ-relation₃[V] IsFirstBinaryDifference := by
  unfold IsFirstBinaryDifference
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem IsFirstBinaryDifference.unique {κ p i j : V} (hκ : IsOrdinal κ)
    (hi : IsFirstBinaryDifference κ p i) (hj : IsFirstBinaryDifference κ p j) : i = j := by
  have : IsOrdinal i := hκ.of_mem hi.1
  have : IsOrdinal j := hκ.of_mem hj.1
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · obtain ⟨f, hf, g, hg, hne⟩ := hi.2.2
    exact (hne (hj.2.1 f hf g hg i hij)).elim
  · exact he
  · obtain ⟨f, hf, g, hg, hne⟩ := hj.2.2
    exact (hne (hi.2.1 f hf g hg j hji)).elim

theorem IsFirstBinaryDifference.pair_unequal {κ f g i : V}
    (h : IsFirstBinaryDifference κ (insert f ({g} : V)) i) : f ‘ i ≠ g ‘ i := by
  intro he
  obtain ⟨x, hx, y, hy, hne⟩ := h.2.2
  have hx' : x = f ∨ x = g := by simpa only [mem_insert, mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert, mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp_all

theorem exists_firstBinaryDifference {κ p : V} (hκ : IsOrdinal κ)
    (hp : p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2) : ∃ i, IsFirstBinaryDifference κ p i := by
  obtain ⟨f, hf, g, hg, hfg, rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  have hDiff : ∃ i ∈ κ, f ‘ i ≠ g ‘ i := by
    by_contra hNo
    apply hfg
    apply function_ext hf hg
    intro i hi y _ hiy
    have he : f ‘ i = g ‘ i := by
      by_contra hne
      exact hNo ⟨i, hi, hne⟩
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
    have hyz := (value_eq_of_kpair_mem hf hiy).symm.trans (he.trans (value_eq_of_kpair_mem hg hiz))
    exact hyz.symm ▸ hiz
  obtain ⟨i, hi, hneq⟩ := hDiff
  let D := {j ∈ κ ; f ‘ j ≠ g ‘ j}
  have hDne : IsNonempty D := ⟨i, mem_sep_iff.mpr ⟨hi, hneq⟩⟩
  have hDord : ∀ j ∈ D, IsOrdinal j := fun j hj ↦ hκ.of_mem (mem_sep_iff.mp hj).1
  let j := ⋂ˢ D
  have hjD : j ∈ D := IsOrdinal.sInter_mem (X := D) hDord
  obtain ⟨hjκ, hjDiff⟩ := mem_sep_iff.mp hjD
  have hEarlier (k : V) (hk : k ∈ j) : f ‘ k = g ‘ k := by
    by_contra hne
    have hkD : k ∈ D := mem_sep_iff.mpr ⟨hκ.transitive _ hjκ _ hk, hne⟩
    have : IsNonempty D := hDne
    exact mem_irrefl k (sInter_subset_of_mem_of_nonempty hkD k hk)
  refine ⟨j, hjκ, ?_, f, by simp, g, by simp, hjDiff⟩
  intro x hx y hy k hk
  have hx' : x = f ∨ x = g := by simpa only [mem_insert, mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert, mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · rfl
  · exact hEarlier k hk
  · exact (hEarlier k hk).symm
  · rfl

/-- Every coordinate occurs as a first binary difference. -/
theorem firstBinaryDifference_coordinate_realized {κ i : V} (hκ : IsOrdinal κ) (hi : i ∈ κ) :
    ∃ p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2, IsFirstBinaryDifference κ p i := by
  classical
  have hFdef : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (0 : V)) := inferInstance
  let f := graphOfDefinable κ (2 : V) (fun _ ↦ (0 : V)) hFdef
  have hf : f ∈ (2 : V) ^ κ := graphOfDefinable_mem_function hFdef fun _ _ ↦ by simp
  have hfv (j : V) (hj : j ∈ κ) : f ‘ j = 0 :=
    value_graphOfDefinable hFdef (fun _ _ ↦ by simp) hj
  let G : V → V := fun j ↦ if j = i then (1 : V) else 0
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun y j ↦ (j = i ∧ y = 1) ∨ (j ≠ i ∧ y = 0)) := by definability
    apply hd.of_iff
    intro v
    change v 0 = (if v 1 = i then (1 : V) else 0) ↔ _
    split_ifs with h <;> simp [h]
  have hGmap : ∀ j ∈ κ, G j ∈ (2 : V) := fun j _ ↦ by dsimp [G]; split_ifs <;> simp
  let g := graphOfDefinable κ (2 : V) G hG
  have hg : g ∈ (2 : V) ^ κ := graphOfDefinable_mem_function hG hGmap
  have hgv (j : V) (hj : j ∈ κ) : g ‘ j = G j := value_graphOfDefinable hG hGmap hj
  have hgi : g ‘ i = 1 := by rw [hgv i hi]; simp [G]
  have hfi := hfv i hi
  have hneq : f ‘ i ≠ g ‘ i := by rw [hfi, hgi]; exact zero_ne_one
  have hfg : f ≠ g := fun he ↦ hneq (congrArg (fun z : V ↦ z ‘ i) he)
  refine ⟨insert f ({g} : V), pair_mem_subsetsOfCardinality_two hf hg hfg,
    hi, ?_, f, by simp, g, by simp, hneq⟩
  intro x hx y hy j hj
  have hjκ := hκ.transitive _ hi _ hj
  have hgj : g ‘ j = 0 := by
    rw [hgv j hjκ]
    simp [G, ne_of_mem hj]
  have hx' : x = f ∨ x = g := by simpa only [mem_insert, mem_singleton_iff] using hx
  have hy' : y = f ∨ y = g := by simpa only [mem_insert, mem_singleton_iff] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> simp [hfv j hjκ, hgj]

/-! ### Binary lexicographic order and monotone sequence obstructions -/

/-- Oriented first disagreement; `u = 0`, `v = 1` is the usual binary lexicographic order. -/
def BinaryLexBefore (κ u v f g : V) : Prop :=
  ∃ i ∈ κ, f ‘ i = u ∧ g ‘ i = v ∧ ∀ j ∈ i, f ‘ j = g ‘ j

instance BinaryLexBefore.definable : ℒₛₑₜ-relation₅[V] BinaryLexBefore := by
  unfold BinaryLexBefore
  definability

/-- The strict binary lexicographic order on `2 ^ κ`. -/
def BinaryLexLT (κ f g : V) : Prop := BinaryLexBefore κ 0 1 f g

instance BinaryLexLT.definable : ℒₛₑₜ-relation₃[V] BinaryLexLT := by
  unfold BinaryLexLT
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem BinaryLexBefore.ne {κ u v f g : V} (h : BinaryLexBefore κ u v f g)
    (huv : u ≠ v) : f ≠ g := by
  rintro rfl
  obtain ⟨_, _, hfu, hfv, _⟩ := h
  exact huv (hfu.symm.trans hfv)

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem BinaryLexBefore.reverse {κ u v f g : V} (h : BinaryLexBefore κ u v f g) :
    BinaryLexBefore κ v u g f := by
  obtain ⟨i, hi, hfu, hgv, hpre⟩ := h
  exact ⟨i, hi, hgv, hfu, fun j hj ↦ (hpre j hj).symm⟩

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem BinaryLexBefore.trans {κ u v f g h : V} (hκ : IsOrdinal κ) (huv : u ≠ v)
    (hfg : BinaryLexBefore κ u v f g) (hgh : BinaryLexBefore κ u v g h) :
    BinaryLexBefore κ u v f h := by
  obtain ⟨i, hi, hfi, hgi, hpre⟩ := hfg
  obtain ⟨j, hj, hgj, hhj, hpre'⟩ := hgh
  have : IsOrdinal i := hκ.of_mem hi
  have : IsOrdinal j := hκ.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact ⟨i, hi, hfi, (hpre' i hij).symm.trans hgi,
      fun k hk ↦ (hpre k hk).trans (hpre' k ((hκ.of_mem hj).transitive _ hij _ hk))⟩
  · subst j
    exact (huv (hgj.symm.trans hgi)).elim
  · exact ⟨j, hj, (hpre j hji).trans hgj, hhj,
      fun k hk ↦ (hpre k ((hκ.of_mem hi).transitive _ hji _ hk)).trans (hpre' k hk)⟩

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Once earlier coordinates agree, lexicographic increase cannot move away from the upper digit. -/
theorem BinaryLexBefore.upper_digit_persists {κ u v f g α : V}
    (hκ : IsOrdinal κ) (huv : u ≠ v) (hα : α ∈ κ)
    (hfg : BinaryLexBefore κ u v f g) (hpre : ∀ ξ ∈ α, f ‘ ξ = g ‘ ξ)
    (hfα : f ‘ α = v) : g ‘ α = v := by
  obtain ⟨i, hi, hfi, hgi, hearlier⟩ := hfg
  have : IsOrdinal i := hκ.of_mem hi
  have : IsOrdinal α := hκ.of_mem hα
  rcases IsOrdinal.mem_trichotomy (α := i) (β := α) with hiα | he | hαi
  · exact (huv (hfi.symm.trans ((hpre i hiα).trans hgi))).elim
  · subst i
    exact (huv (hfi.symm.trans hfα)).elim
  · exact (hearlier α hαi).symm.trans hfα

theorem binaryLexLT_trichotomy {κ f g : V} (hκ : IsOrdinal κ)
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) :
    BinaryLexLT κ f g ∨ f = g ∨ BinaryLexLT κ g f := by
  by_cases he : f = g
  · exact Or.inr (Or.inl he)
  obtain ⟨i, hDiff⟩ := exists_firstBinaryDifference hκ (pair_mem_subsetsOfCardinality_two hf hg he)
  have hneq := hDiff.pair_unequal
  have hpre : ∀ j ∈ i, f ‘ j = g ‘ j := fun j hj ↦ hDiff.2.1 f (by simp) g (by simp) j hj
  have hfv := range_subset_of_mem_function hf _ (value_mem_range hf hDiff.1)
  have hgv := range_subset_of_mem_function hg _ (value_mem_range hg hDiff.1)
  rcases (mem_two_iff _).mp hfv with hf0 | hf1 <;> rcases (mem_two_iff _).mp hgv with hg0 | hg1
  · exact (hneq (hf0.trans hg0.symm)).elim
  · exact Or.inl ⟨i, hDiff.1, hf0, hg1, hpre⟩
  · exact Or.inr (Or.inr ⟨i, hDiff.1, hg0, hf1, fun j hj ↦ (hpre j hj).symm⟩)
  · exact (hneq (hf1.trans hg1.symm)).elim

/-- The binary lexicographic relation as a set on `(2 ^ κ) ×ˢ (2 ^ κ)`. -/
noncomputable def binaryLexRel (κ : V) : V :=
  {p ∈ ((2 : V) ^ κ) ×ˢ ((2 : V) ^ κ) ; BinaryLexLT κ (kpair.π₁ p) (kpair.π₂ p)}

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem kpair_mem_binaryLexRel {κ f g : V} : ⟨f, g⟩ₖ ∈ binaryLexRel κ ↔
    f ∈ (2 : V) ^ κ ∧ g ∈ (2 : V) ^ κ ∧ BinaryLexLT κ f g := by
  simp only [binaryLexRel, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance binaryLexRel.definable : ℒₛₑₜ-function₁[V] binaryLexRel := by
  have hd : ℒₛₑₜ-relation[V] (fun R κ ↦ ∀ p, p ∈ R ↔
      p ∈ (((2 : V) ^ κ) ×ˢ ((2 : V) ^ κ)) ∧
        BinaryLexLT κ (kpair.π₁ p) (kpair.π₂ p)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binaryLexRel (v 1) ↔ _
  simp only [mem_ext_iff, binaryLexRel, mem_sep_iff]

theorem binaryLexRel_isStrictLinearOrder {κ : V} (hκ : IsOrdinal κ) :
    IsStrictLinearOrderOn (binaryLexRel κ) ((2 : V) ^ κ) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro f _ hff
    exact (kpair_mem_binaryLexRel.mp hff).2.2.ne zero_ne_one rfl
  · intro f hf g _ h hh hfg hgh
    exact kpair_mem_binaryLexRel.mpr ⟨hf, hh,
      (kpair_mem_binaryLexRel.mp hfg).2.2.trans hκ zero_ne_one (kpair_mem_binaryLexRel.mp hgh).2.2⟩
  · intro f hf g hg
    rcases binaryLexLT_trichotomy hκ hf hg with h | h | h
    · exact Or.inl (kpair_mem_binaryLexRel.mpr ⟨hf, hg, h⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (kpair_mem_binaryLexRel.mpr ⟨hg, hf, h⟩))

def BinaryCoordinateTailConstant (f μ α β : V) : Prop :=
  β ∈ μ ∧ ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → (f ‘ i) ‘ α = (f ‘ j) ‘ α

instance BinaryCoordinateTailConstant.definable :
    ℒₛₑₜ-relation₄[V] BinaryCoordinateTailConstant := by
  unfold BinaryCoordinateTailConstant
  definability

def BinaryPrefixTailConstant (f μ α β : V) : Prop :=
  β ∈ μ ∧ ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → ∀ ξ ∈ α, (f ‘ i) ‘ ξ = (f ‘ j) ‘ ξ

instance BinaryPrefixTailConstant.definable : ℒₛₑₜ-relation₄[V] BinaryPrefixTailConstant := by
  unfold BinaryPrefixTailConstant
  definability

/-- Regularity combines fewer than `μ` coordinate-stabilization bounds. -/
theorem combine_binaryCoordinateTailBounds (hAC : HasChoice V) {f μ α : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ) (hα : α ∈ μ)
    (hEach : ∀ ξ ∈ α, ∃ β, BinaryCoordinateTailConstant f μ ξ β) :
    ∃ β, BinaryPrefixTailConstant f μ α β := by
  obtain ⟨b, hb, hbSpec⟩ := hAC.select_definable_relation α μ
    (fun ξ β ↦ BinaryCoordinateTailConstant f μ ξ β) (by definability)
    fun ξ hξ ↦ by obtain ⟨β, hβ⟩ := hEach ξ hξ; exact ⟨β, hβ.1, hβ⟩
  have hαcf : α ∈ cofinality μ := (show cofinality μ = μ from hr).symm ▸ hα
  obtain ⟨β, hβ, hBound⟩ := function_mem_smaller_base_of_lt_cofinality hμ hωμ hαcf hb
  refine ⟨β, hβ, fun i hi j hj hβi hβj ξ hξ ↦ ?_⟩
  have hbξ : b ‘ ξ ∈ β := range_subset_of_mem_function hBound _ (value_mem_range hBound hξ)
  have hbξβ : b ‘ ξ ⊆ β := (hμ.1.of_mem hβ).transitive _ hbξ
  exact (hbSpec ξ hξ).2 i hi j hj (subset_trans hbξβ hβi) (subset_trans hbξβ hβj)

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem binary_eq_of_ne_common {x y v : V}
    (hx : x ∈ (2 : V)) (hy : y ∈ (2 : V)) (hv : v ∈ (2 : V))
    (hxv : x ≠ v) (hyv : y ≠ v) : x = y := by
  rcases (mem_two_iff _).mp hx with h | h <;>
    rcases (mem_two_iff _).mp hy with h' | h' <;>
    rcases (mem_two_iff _).mp hv with h'' | h'' <;> simp_all

/-- Weakly monotone sequences in the oriented binary lexicographic order. -/
def IsBinaryLexMonotoneSequence (f μ κ u v : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j →
    BinaryLexBefore κ u v (f ‘ i) (f ‘ j) ∨ f ‘ i = f ‘ j

instance IsBinaryLexMonotoneSequence.definable :
    ℒₛₑₜ-relation₅[V] IsBinaryLexMonotoneSequence := by
  unfold IsBinaryLexMonotoneSequence
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- After an earlier prefix stabilizes, one more binary coordinate stabilizes. -/
theorem binaryCoordinateTailConstant_of_prefix {f μ κ u v α β : V}
    (hκ : IsOrdinal κ) (hμ : IsOrdinal μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hSeq : IsBinaryLexMonotoneSequence f μ κ u v) (hα : α ∈ κ)
    (hPrefix : BinaryPrefixTailConstant f μ α β) :
    ∃ γ, BinaryCoordinateTailConstant f μ α γ := by
  by_cases hUpper : ∃ i ∈ μ, β ⊆ i ∧ (f ‘ i) ‘ α = v
  · obtain ⟨i, hi, hβi, hiv⟩ := hUpper
    have hAfter (j : V) (hj : j ∈ μ) (hij : i ⊆ j) : (f ‘ j) ‘ α = v := by
      have : IsOrdinal i := hμ.of_mem hi
      have : IsOrdinal j := hμ.of_mem hj
      rcases IsOrdinal.subset_iff.mp hij with he | hlt
      · exact he ▸ hiv
      · rcases hSeq.2 i hi j hj hlt with hlt' | he
        · exact hlt'.upper_digit_persists hκ huv hα
            (hPrefix.2 i hi j hj hβi (subset_trans hβi hij)) hiv
        · exact congrArg (fun z : V ↦ z ‘ α) he ▸ hiv
    exact ⟨i, hi, fun j hj k hk hij hik ↦ (hAfter j hj hij).trans (hAfter k hk hik).symm⟩
  · refine ⟨β, hPrefix.1, fun i hi j hj hβi hβj ↦ ?_⟩
    have hiF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hi)
    have hjF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hj)
    exact binary_eq_of_ne_common
      (range_subset_of_mem_function hiF _ (value_mem_range hiF hα))
      (range_subset_of_mem_function hjF _ (value_mem_range hjF hα)) hv
      (fun he ↦ hUpper ⟨i, hi, hβi, he⟩) (fun he ↦ hUpper ⟨j, hj, hβj, he⟩)

/-- A lexicographically monotone sequence whose regular length exceeds the number of coordinates
is eventually constant. -/
theorem binaryLexMonotone_eventually_constant (hAC : HasChoice V) {f μ κ u v : V}
    (hκ : IsOrdinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ)
    (hκμ : κ ∈ μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hSeq : IsBinaryLexMonotoneSequence f μ κ u v) :
    ∃ β ∈ μ, ∀ i ∈ μ, ∀ j ∈ μ, β ⊆ i → β ⊆ j → f ‘ i = f ‘ j := by
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → ∃ β, BinaryCoordinateTailConstant f μ α.val β := by
    apply transfinite_induction
      (P := fun α : V ↦ α ∈ κ → ∃ β, BinaryCoordinateTailConstant f μ α β) (by definability)
    intro α ih hα
    have hEach : ∀ ξ ∈ α.val, ∃ β, BinaryCoordinateTailConstant f μ ξ β := fun ξ hξ ↦
      ih ⟨ξ, α.ordinal.of_mem hξ⟩ (Ordinal.lt_def.mpr hξ) (hκ.transitive _ hα _ hξ)
    obtain ⟨β, hβ⟩ := combine_binaryCoordinateTailBounds hAC hμ hr hωμ
      (hμ.1.transitive _ hκμ _ hα) hEach
    exact binaryCoordinateTailConstant_of_prefix hκ hμ.1 huv hv hSeq hα hβ
  obtain ⟨β, hβ⟩ := combine_binaryCoordinateTailBounds hAC hμ hr hωμ hκμ
    (fun α hα ↦ hAll ⟨α, hκ.of_mem hα⟩ hα)
  refine ⟨β, hβ.1, fun i hi j hj hβi hβj ↦ ?_⟩
  have hiF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hi)
  have hjF := range_subset_of_mem_function hSeq.1 _ (value_mem_range hSeq.1 hj)
  apply function_ext hiF hjF
  intro ξ hξ y _ hξy
  obtain ⟨z, _, hξz⟩ := exists_of_mem_function hjF ξ hξ
  have he := (value_eq_of_kpair_mem hiF hξy).symm.trans
    ((hβ.2 i hi j hj hβi hβj ξ hξ).trans (value_eq_of_kpair_mem hjF hξz))
  exact he.symm ▸ hξz

def IsBinaryLexIncreasingSequence (f μ κ : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexLT κ (f ‘ i) (f ‘ j)

def IsBinaryLexDecreasingSequence (f μ κ : V) : Prop :=
  f ∈ (((2 : V) ^ κ) ^ μ) ∧ ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexLT κ (f ‘ j) (f ‘ i)

instance IsBinaryLexIncreasingSequence.definable :
    ℒₛₑₜ-relation₃[V] IsBinaryLexIncreasingSequence := by
  unfold IsBinaryLexIncreasingSequence
  definability

instance IsBinaryLexDecreasingSequence.definable :
    ℒₛₑₜ-relation₃[V] IsBinaryLexDecreasingSequence := by
  unfold IsBinaryLexDecreasingSequence
  definability

theorem not_binaryLex_strict_sequence_of_regular (hAC : HasChoice V) {f μ κ u v : V}
    (hκ : IsOrdinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ) (hωμ : (ω : V) ⊆ μ)
    (hκμ : κ ∈ μ) (huv : u ≠ v) (hv : v ∈ (2 : V))
    (hf : f ∈ (((2 : V) ^ κ) ^ μ))
    (hStrict : ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → BinaryLexBefore κ u v (f ‘ i) (f ‘ j)) : False := by
  obtain ⟨β, hβ, hConstant⟩ := binaryLexMonotone_eventually_constant hAC hκ hμ hr hωμ hκμ huv hv
    ⟨hf, fun i hi j hj hij ↦ Or.inl (hStrict i hi j hj hij)⟩
  have hSucc := (isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ).succ_mem hβ
  exact (hStrict β hβ (succ β) hSucc (mem_succ_self β)).ne huv
    (hConstant β hβ (succ β) hSucc (subset_refl β) (fun _ hx ↦ mem_succ_iff.mpr (Or.inr hx)))

/-- For infinite `κ`, the binary lexicographic order has neither an increasing nor a decreasing
sequence of length `κ⁺`. -/
theorem no_binaryLex_successor_cardinal_sequence (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ¬ ∃ f, IsBinaryLexIncreasingSequence f (hartogs κ) κ ∨
      IsBinaryLexDecreasingSequence f (hartogs κ) κ := by
  have hθ := hartogs_isCardinal κ
  have hκθ := self_mem_hartogs_of_isOrdinal hκ.1
  have hωθ := subset_trans hωκ (hθ.1.transitive _ hκθ)
  have hr := hAC.hartogs_isRegular hκ hωκ
  rintro ⟨f, hf | hf⟩
  · exact not_binaryLex_strict_sequence_of_regular hAC hκ.1 hθ hr hωθ hκθ zero_ne_one
      (by simp) hf.1 hf.2
  · exact not_binaryLex_strict_sequence_of_regular hAC hκ.1 hθ hr hωθ hκθ one_ne_zero
      (by simp) hf.1 fun i hi j hj hij ↦ (hf.2 i hi j hj hij).reverse

/-! ### `ZF` `κ`-color pair partition on `2^κ` and Sierpiński's two-color partition -/

noncomputable def binaryDifferenceBlock (κ i : V) : V :=
  {p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ; IsFirstBinaryDifference κ p i}

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem mem_binaryDifferenceBlock {κ i p : V} : p ∈ binaryDifferenceBlock κ i ↔
    p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ∧ IsFirstBinaryDifference κ p i := mem_sep_iff

instance binaryDifferenceBlock.definable : ℒₛₑₜ-function₂[V] binaryDifferenceBlock := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B κ i ↦ ∀ p, p ∈ B ↔
      p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ∧ IsFirstBinaryDifference κ p i) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = binaryDifferenceBlock (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_binaryDifferenceBlock]

noncomputable def binaryDifferencePartition (κ : V) : V :=
  repl (fun i ↦ binaryDifferenceBlock κ i)
    (Language.DefinableFunction₂.comp (F := binaryDifferenceBlock) inferInstance inferInstance) κ

@[simp] theorem mem_binaryDifferencePartition {κ B : V} :
    B ∈ binaryDifferencePartition κ ↔ ∃ i ∈ κ, B = binaryDifferenceBlock κ i := by
  simp only [binaryDifferencePartition, repl_spec]

instance binaryDifferencePartition.definable : ℒₛₑₜ-function₁[V] binaryDifferencePartition := by
  have hd : ℒₛₑₜ-relation[V] (fun P κ ↦ ∀ B, B ∈ P ↔
      ∃ i ∈ κ, B = binaryDifferenceBlock κ i) := by definability
  apply hd.of_iff
  intro v
  change v 0 = binaryDifferencePartition (v 1) ↔ _
  simp only [mem_ext_iff, mem_binaryDifferencePartition]

theorem binaryDifferencePartition_isPartition {κ : V} (hκ : IsOrdinal κ) :
    IsPartitionOn (binaryDifferencePartition κ) (subsetsOfCardinality ((2 : V) ^ κ) 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_binaryDifferencePartition.mp hB
    obtain ⟨p, hp, hDiff⟩ := firstBinaryDifference_coordinate_realized hκ hi
    exact ⟨fun _ hp ↦ (mem_binaryDifferenceBlock.mp hp).1,
      p, mem_binaryDifferenceBlock.mpr ⟨hp, hDiff⟩⟩
  · ext p
    constructor
    · intro hp
      obtain ⟨B, hB, hpB⟩ := mem_sUnion_iff.mp hp
      obtain ⟨i, _, rfl⟩ := mem_binaryDifferencePartition.mp hB
      exact (mem_binaryDifferenceBlock.mp hpB).1
    · intro hp
      obtain ⟨i, hi⟩ := exists_firstBinaryDifference hκ hp
      exact mem_sUnion_iff.mpr ⟨binaryDifferenceBlock κ i,
        mem_binaryDifferencePartition.mpr ⟨i, hi.1, rfl⟩, mem_binaryDifferenceBlock.mpr ⟨hp, hi⟩⟩
  · intro B hB D hD hBD
    obtain ⟨i, _, rfl⟩ := mem_binaryDifferencePartition.mp hB
    obtain ⟨j, _, rfl⟩ := mem_binaryDifferencePartition.mp hD
    apply subset_empty_iff_eq_empty.mp
    intro p hp
    obtain ⟨hpi, hpj⟩ := mem_inter_iff.mp hp
    have he :=
      (mem_binaryDifferenceBlock.mp hpi).2.unique hκ (mem_binaryDifferenceBlock.mp hpj).2
    exact (hBD (congrArg (binaryDifferenceBlock κ) he)).elim

theorem binaryDifferencePartition_cardEQ {κ : V} (hκ : IsOrdinal κ) :
    binaryDifferencePartition κ ≋ κ := by
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ binaryDifferenceBlock κ i) :=
    Language.DefinableFunction₂.comp (F := binaryDifferenceBlock) inferInstance inferInstance
  have hMap : ∀ i ∈ κ, binaryDifferenceBlock κ i ∈ binaryDifferencePartition κ :=
    fun i hi ↦ mem_binaryDifferencePartition.mpr ⟨i, hi, rfl⟩
  let f := graphOfDefinable κ (binaryDifferencePartition κ) (fun i ↦ binaryDifferenceBlock κ i) hDef
  have hf : f ∈ (binaryDifferencePartition κ) ^ κ := graphOfDefinable_mem_function hDef hMap
  have hInj : Injective f := by
    intro i j B hiB hjB
    obtain ⟨hi, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hiB
    obtain ⟨_, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hjB
    have he := he₁.symm.trans he₂
    obtain ⟨p, hp, hDiff⟩ := firstBinaryDifference_coordinate_realized hκ hi
    have hpj := he ▸ mem_binaryDifferenceBlock.mpr ⟨hp, hDiff⟩
    exact hDiff.unique hκ (mem_binaryDifferenceBlock.mp hpj).2
  have hRange : range f = binaryDifferencePartition κ := by
    apply subset_antisymm (range_subset_of_mem_function hf)
    intro B hB
    obtain ⟨i, hi, rfl⟩ := mem_binaryDifferencePartition.mp hB
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hi, hMap i hi, rfl⟩)
  exact (CardEQ.of_bijective ⟨hf, hInj, hRange⟩).symm

/-- Three binary values cannot be pairwise different at a single coordinate. -/
theorem binaryDifferenceBlock_no_triangle {κ i f g h : V}
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) (hh : h ∈ (2 : V) ^ κ)
    (hfg : insert f ({g} : V) ∈ binaryDifferenceBlock κ i)
    (hfh : insert f ({h} : V) ∈ binaryDifferenceBlock κ i)
    (hgh : insert g ({h} : V) ∈ binaryDifferenceBlock κ i) : False := by
  have hDiff := (mem_binaryDifferenceBlock.mp hfg).2
  have hnfg := hDiff.pair_unequal
  have hnfh := (mem_binaryDifferenceBlock.mp hfh).2.pair_unequal
  have hngh := (mem_binaryDifferenceBlock.mp hgh).2.pair_unequal
  have hfv := range_subset_of_mem_function hf _ (value_mem_range hf hDiff.1)
  have hgv := range_subset_of_mem_function hg _ (value_mem_range hg hDiff.1)
  have hhv := range_subset_of_mem_function hh _ (value_mem_range hh hDiff.1)
  rcases (mem_two_iff _).mp hfv with he | he <;>
    rcases (mem_two_iff _).mp hgv with he' | he' <;>
    rcases (mem_two_iff _).mp hhv with he'' | he'' <;> simp_all

theorem binaryDifferencePartition_splits_triple {κ H f g h : V} (hκ : IsOrdinal κ)
    (hH : H ⊆ (2 : V) ^ κ) (hf : f ∈ H) (hg : g ∈ H) (hh : h ∈ H)
    (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
      ∃ B ∈ binaryDifferencePartition κ, ∃ D ∈ binaryDifferencePartition κ,
        B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  have hP := binaryDifferencePartition_isPartition hκ
  obtain ⟨B, hB, hpB⟩ :=
    hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hf) (hH _ hg) hfg)
  obtain ⟨D, hD, hqD⟩ :=
    hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hf) (hH _ hh) hfh)
  by_cases hBD : B = D
  · obtain ⟨E, hE, hrE⟩ :=
      hP.block_of_point (pair_mem_subsetsOfCardinality_two (hH _ hg) (hH _ hh) hgh)
    have hBE : B ≠ E := by
      intro he
      obtain ⟨i, _, hBi⟩ := mem_binaryDifferencePartition.mp hB
      exact binaryDifferenceBlock_no_triangle (hH _ hf) (hH _ hg) (hH _ hh)
        (hBi ▸ hpB) (hBi ▸ hBD.symm ▸ hqD) (hBi ▸ he.symm ▸ hrE)
    exact ⟨_, pair_mem_subsetsOfCardinality_two hf hg hfg,
      _, pair_mem_subsetsOfCardinality_two hg hh hgh, B, hB, E, hE, hBE, hpB, hrE⟩
  · exact ⟨_, pair_mem_subsetsOfCardinality_two hf hg hfg,
      _, pair_mem_subsetsOfCardinality_two hf hh hfh, B, hB, D, hD, hBD, hpB, hqD⟩

theorem binaryDifferencePartition_splits_of_three_cardLE {κ H : V} (hκ : IsOrdinal κ)
    (hH : H ⊆ (2 : V) ^ κ) (hThree : (3 : V) ≤# H) :
    ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
      ∃ B ∈ binaryDifferencePartition κ, ∃ D ∈ binaryDifferencePartition κ,
        B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  obtain ⟨e, he, hInj⟩ := hThree
  have h0 : (0 : V) ∈ (3 : V) := mem_succ_iff.mpr (Or.inr (show (0 : V) ∈ (2 : V) by simp))
  have h1 : (1 : V) ∈ (3 : V) := mem_succ_iff.mpr (Or.inr (show (1 : V) ∈ (2 : V) by simp))
  have h2 : (2 : V) ∈ (3 : V) := mem_succ_self _
  have hPair (i : V) (hi : i ∈ (3 : V)) : ⟨i, e ‘ i⟩ₖ ∈ e := by
    obtain ⟨y, _, hiy⟩ := exists_of_mem_function he i hi
    exact (value_eq_of_kpair_mem he hiy).symm ▸ hiy
  have hNe (i j : V) (hi : i ∈ (3 : V)) (hj : j ∈ (3 : V)) (hne : i ≠ j) : e ‘ i ≠ e ‘ j :=
    fun h ↦ hne (hInj i j (e ‘ j) (h ▸ hPair i hi) (hPair j hj))
  exact binaryDifferencePartition_splits_triple hκ hH
    (range_subset_of_mem_function he _ (value_mem_range he h0))
    (range_subset_of_mem_function he _ (value_mem_range he h1))
    (range_subset_of_mem_function he _ (value_mem_range he h2))
    (hNe 0 1 h0 h1 zero_ne_one) (hNe 0 2 h0 h2 (ne_of_mem (by simp)))
    (hNe 1 2 h1 h2 (ne_of_mem (by simp)))

/-- In `ZF`, a `κ`-sized partition of `[2^κ]^2` has no homogeneous subset of size `≥ 3`. -/
theorem exists_binary_pair_partition {κ : V} (hκ : IsCardinal κ) :
    ∃ P, IsPartitionOn P (subsetsOfCardinality ((2 : V) ^ κ) 2) ∧ P ≋ κ ∧
      ∀ H ⊆ (2 : V) ^ κ, (3 : V) ≤# H →
        ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
          ∃ B ∈ P, ∃ D ∈ P, B ≠ D ∧ p ∈ B ∧ q ∈ D :=
  ⟨binaryDifferencePartition κ, binaryDifferencePartition_isPartition hκ.1,
    binaryDifferencePartition_cardEQ hκ.1,
    fun _ hH hThree ↦ binaryDifferencePartition_splits_of_three_cardLE hκ.1 hH hThree⟩

/-- A cardinal-sized subset of a well-order contains an increasing sequence of that length. -/
lemma IsWellOrderOn.exists_cardinal_sequence {R X H μ : V}
    (hR : IsWellOrderOn R X) (hH : H ⊆ X) (hμ : IsCardinal μ) (hSize : μ ≋ H) :
    ∃ f ∈ H ^ μ, ∀ i ∈ μ, ∀ j ∈ μ, i ∈ j → ⟨f ‘ i, f ‘ j⟩ₖ ∈ R := by
  obtain ⟨hα, e, he⟩ := wellOrderTypeVal_spec _ _ (hR.restrict_subset hH)
  have hSub :=
    hμ.subset_of_cardEQ_of_isOrdinal hα (hSize.trans (CardEQ.of_bijective he.bijective).symm)
  have hDef : ℒₛₑₜ-function₁[V] (fun i : V ↦ e ‘ i) :=
    Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance
  have hMap : ∀ i ∈ μ, e ‘ i ∈ H :=
    fun i hi ↦ range_subset_of_mem_function he.1 _ (value_mem_range he.1 (hSub _ hi))
  let f := graphOfDefinable μ H (fun i ↦ e ‘ i) hDef
  have hf : f ∈ H ^ μ := graphOfDefinable_mem_function hDef hMap
  have hv (i : V) (hi : i ∈ μ) : f ‘ i = e ‘ i := value_graphOfDefinable hDef hMap hi
  refine ⟨f, hf, fun i hi j hj hij ↦ ?_⟩
  rw [hv i hi, hv j hj]
  exact (mem_inter_iff.mp ((he.2.2.2 i (hSub _ hi) j (hSub _ hj)).mp
    (kpair_mem_memRelOn_iff.mpr ⟨hSub _ hi, hSub _ hj, hij⟩))).1

/-- Pairs in `[2^κ]^2` on which the well-ordering `R` agrees with `BinaryLexLT κ`. -/
noncomputable def binaryAgreementPairs (κ R : V) : V :=
  {p ∈ subsetsOfCardinality ((2 : V) ^ κ) 2 ;
    ∃ f ∈ p, ∃ g ∈ p, ⟨f, g⟩ₖ ∈ R ∧ BinaryLexLT κ f g}

lemma pair_mem_binaryAgreementPairs {κ R f g : V}
    (hR : IsStrictLinearOrderOn R ((2 : V) ^ κ))
    (hf : f ∈ (2 : V) ^ κ) (hg : g ∈ (2 : V) ^ κ) (hfg : ⟨f, g⟩ₖ ∈ R) :
    insert f ({g} : V) ∈ binaryAgreementPairs κ R ↔ BinaryLexLT κ f g := by
  have hn : f ≠ g := by intro h; subst g; exact hR.irrefl hf hfg
  constructor
  · intro h
    obtain ⟨_, a, ha, b, hb, hab, hlex⟩ := mem_sep_iff.mp h
    simp only [mem_insert, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hR.irrefl hf hab)
    · exact hlex
    · exact False.elim (hR.asymm hf hg hfg hab)
    · exact False.elim (hR.irrefl hg hab)
  · intro h
    exact mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hf hg hn,
      f, by simp, g, by simp, hfg, h⟩

/-- Both Sierpiński colors occur on every `κ⁺`-sized subset of `2 ^ κ`. -/
theorem binaryAgreementPairs_splits (hAC : HasChoice V) {κ R H : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hR : IsWellOrderOn R ((2 : V) ^ κ)) (hH : H ⊆ (2 : V) ^ κ)
    (hSize : H ≋ hartogs κ) :
    (∃ p ∈ subsetsOfCardinality H 2, p ∈ binaryAgreementPairs κ R) ∧
    (∃ p ∈ subsetsOfCardinality H 2, p ∉ binaryAgreementPairs κ R) := by
  classical
  obtain ⟨f, hf, hOrd⟩ := hR.exists_cardinal_sequence hH (hartogs_isCardinal κ) hSize.symm
  have hv (i : V) (hi : i ∈ hartogs κ) : f ‘ i ∈ H :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hp (i : V) (hi : i ∈ hartogs κ) (j : V) (hj : j ∈ hartogs κ) (hij : i ∈ j) :
      insert (f ‘ i) ({f ‘ j} : V) ∈ subsetsOfCardinality H 2 :=
    pair_mem_subsetsOfCardinality_two (hv i hi) (hv j hj) fun he ↦
      hR.1.irrefl (hH _ (hv i hi)) (he.symm ▸ hOrd i hi j hj hij)
  have hc (i : V) (hi : i ∈ hartogs κ) (j : V) (hj : j ∈ hartogs κ) (hij : i ∈ j) :=
    pair_mem_binaryAgreementPairs hR.1 (hH _ (hv i hi)) (hH _ (hv j hj)) (hOrd i hi j hj hij)
  have hf' := mem_function_of_mem_function_of_subset hf hH
  constructor
  · by_contra hn
    apply no_binaryLex_successor_cardinal_sequence hAC hκ hωκ
    refine ⟨f, Or.inr ⟨hf', fun i hi j hj hij ↦ ?_⟩⟩
    rcases binaryLexLT_trichotomy hκ.1 (hH _ (hv i hi)) (hH _ (hv j hj)) with hl | he | hl
    · exact False.elim (hn ⟨_, hp i hi j hj hij, (hc i hi j hj hij).mpr hl⟩)
    · exact False.elim (hR.1.irrefl (hH _ (hv i hi)) (he.symm ▸ hOrd i hi j hj hij))
    · exact hl
  · by_contra hn
    apply no_binaryLex_successor_cardinal_sequence hAC hκ hωκ
    refine ⟨f, Or.inl ⟨hf', fun i hi j hj hij ↦ ?_⟩⟩
    apply (hc i hi j hj hij).mp
    by_contra hh
    exact hn ⟨_, hp i hi j hj hij, hh⟩

/-- Sierpiński's two-color partition: `2^κ ↛ (κ⁺)^2_2`. -/
theorem exists_binary_two_color_partition (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    ∃ P, IsPartitionOn P (subsetsOfCardinality ((2 : V) ^ κ) 2) ∧ P ≋ (2 : V) ∧
      ∀ H ⊆ (2 : V) ^ κ, H ≋ hartogs κ →
        ∃ p ∈ subsetsOfCardinality H 2, ∃ q ∈ subsetsOfCardinality H 2,
          ∃ B ∈ P, ∃ D ∈ P, B ≠ D ∧ p ∈ B ∧ q ∈ D := by
  classical
  obtain ⟨R, hR⟩ := hAC.hasWellOrdering ((2 : V) ^ κ)
  let Q := subsetsOfCardinality ((2 : V) ^ κ) 2
  let A := binaryAgreementPairs κ R
  let B := Q \ A
  have hAQ : A ⊆ Q := sep_subset
  have hBQ : B ⊆ Q := fun _ h ↦ (mem_sdiff_iff.mp h).1
  have hSize := hAC.card_spec ((2 : V) ^ κ)
  have hLE : hartogs κ ≤# ((2 : V) ^ κ) := by
    apply (cardLE_of_subset (hartogs_least κ _ hSize.1.1 ?_)).trans hSize.2.le
    intro h
    exact (cardLT_power κ).2 ((two_pow_cardEQ_power κ).ge.trans (hSize.2.ge.trans h))
  obtain ⟨H, hH⟩ := isNonempty_subsetsOfCardinality_iff.mpr hLE
  have hHs := mem_subsetsOfCardinality.mp hH
  obtain ⟨⟨p, hp, hpA⟩, ⟨q, hq, hqA⟩⟩ := binaryAgreementPairs_splits hAC hκ hωκ hR hHs.1 hHs.2
  have hLift {H p : V} (hH : H ⊆ (2 : V) ^ κ) (hp : p ∈ subsetsOfCardinality H 2) : p ∈ Q := by
    have hh := mem_subsetsOfCardinality.mp hp
    exact mem_subsetsOfCardinality.mpr ⟨subset_trans hh.1 hH, hh.2⟩
  have hqB : q ∈ B := mem_sdiff_iff.mpr ⟨hLift hHs.1 hq, hqA⟩
  have hn : A ≠ B := fun he ↦ (mem_sdiff_iff.mp (he ▸ (show p ∈ A from hpA))).2 hpA
  have hDis : A ∩ B = ∅ := by
    apply subset_empty_iff_eq_empty.mp
    intro x hx
    have hh := mem_inter_iff.mp hx
    exact False.elim ((mem_sdiff_iff.mp hh.2).2 hh.1)
  refine ⟨insert A ({B} : V), ?_, pair_cardEQ_two hn, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro C hC
      rcases mem_insert.mp hC with he | he
      · subst C; exact ⟨hAQ, ⟨p, hpA⟩⟩
      · have he := mem_singleton_iff.mp he
        subst C; exact ⟨hBQ, ⟨q, hqB⟩⟩
    · apply subset_antisymm
      · intro x hx
        obtain ⟨C, hC, hxC⟩ := mem_sUnion_iff.mp hx
        rcases mem_insert.mp hC with he | he
        · exact hAQ _ (he ▸ hxC)
        · exact hBQ _ ((mem_singleton_iff.mp he) ▸ hxC)
      · intro x hx
        by_cases ha : x ∈ A
        · exact mem_sUnion_iff.mpr ⟨A, by simp, ha⟩
        · exact mem_sUnion_iff.mpr ⟨B, by simp, mem_sdiff_iff.mpr ⟨hx, ha⟩⟩
    · intro C hC D hD hne
      simp only [mem_insert, mem_singleton_iff] at hC hD
      rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
      · exact False.elim (hne rfl)
      · exact hDis
      · simpa [inter_comm] using hDis
      · exact False.elim (hne rfl)
  · intro H hH hSize
    obtain ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqa⟩⟩ := binaryAgreementPairs_splits hAC hκ hωκ hR hH hSize
    exact ⟨p, hp, q, hq, A, by simp, B, by simp, hn, hpa, mem_sdiff_iff.mpr ⟨hLift hH hq, hqa⟩⟩

/-! ### Asymmetric pair partition relations and obstructions -/

/-- Two labeled color classes covering `[X]^2`. -/
def IsTwoColorPairPartition (X R B : V) : Prop :=
  R ∪ B = subsetsOfCardinality X 2 ∧ R ∩ B = ∅

instance IsTwoColorPairPartition.definable : ℒₛₑₜ-relation₃[V] IsTwoColorPairPartition := by
  unfold IsTwoColorPairPartition
  definability

/-- The asymmetric pair partition relation `X → (μ, ν)^2`. -/
def HasAsymmetricPairPartitionRelation (X μ ν : V) : Prop :=
  ∀ R B, IsTwoColorPairPartition X R B →
    (∃ H, H ⊆ X ∧ H ≋ μ ∧ subsetsOfCardinality H 2 ⊆ R) ∨
    (∃ H, H ⊆ X ∧ H ≋ ν ∧ subsetsOfCardinality H 2 ⊆ B)

instance HasAsymmetricPairPartitionRelation.definable :
    ℒₛₑₜ-relation₃[V] HasAsymmetricPairPartitionRelation := by
  unfold HasAsymmetricPairPartitionRelation
  definability

/-- Forward neighbors in the second color, restricted to a reservoir `A`. -/
noncomputable def forwardPairNeighbors (B A x : V) : V :=
  {y ∈ A ; x ∈ y ∧ insert x ({y} : V) ∈ B}

@[simp] lemma mem_forwardPairNeighbors {B A x y : V} :
    y ∈ forwardPairNeighbors B A x ↔ y ∈ A ∧ x ∈ y ∧ insert x ({y} : V) ∈ B := mem_sep_iff

instance forwardPairNeighbors.definable : ℒₛₑₜ-function₃[V] forwardPairNeighbors := by
  have hd : ℒₛₑₜ-relation₄[V] (fun N B A x ↦ ∀ y,
      y ∈ N ↔ y ∈ A ∧ x ∈ y ∧ insert x ({y} : V) ∈ B) := by definability
  apply hd.of_iff
  intro v
  change v 0 = forwardPairNeighbors (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_forwardPairNeighbors]

omit [V↓[ℒₛₑₜ] ⊧* 𝗭] in
lemma unordered_pair_comm (x y : V) : insert x ({y} : V) = insert y ({x} : V) := by
  ext z
  simp only [mem_insert, mem_singleton_iff, or_comm]

/-- Homogeneous ordered pairs of sequence values yield a homogeneous range. -/
theorem pair_homogeneous_range {f θ X B : V} (hθ : IsOrdinal θ) (hf : f ∈ X ^ θ)
    (hPairs : ∀ i ∈ θ, ∀ j ∈ θ, i ∈ j → insert (f ‘ i) ({f ‘ j} : V) ∈ B) :
    subsetsOfCardinality (range f) 2 ⊆ B := by
  intro p hp
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  obtain ⟨i, hix⟩ := mem_range_iff.mp hx
  obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
  have hi := (mem_of_mem_functions hf hix).1
  have hj := (mem_of_mem_functions hf hjy).1
  have hixv := value_eq_of_kpair_mem hf hix
  have hjyv := value_eq_of_kpair_mem hf hjy
  have : IsOrdinal i := hθ.of_mem hi
  have : IsOrdinal j := hθ.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · simpa only [hixv, hjyv] using hPairs i hi j hj hij
  · exact False.elim (hxy ((IsFunction.of_mem hf).unique (he ▸ hix) hjy))
  · rw [unordered_pair_comm]
    simpa only [hixv, hjyv] using hPairs j hj i hi hji

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem injective_of_mem_increasing {f θ X : V} (hθ : IsOrdinal θ) (hf : f ∈ X ^ θ)
    (hInc : ∀ i ∈ θ, ∀ j ∈ θ, i ∈ j → f ‘ i ∈ f ‘ j) : Injective f := by
  intro i j x hix hjx
  have hi := (mem_of_mem_functions hf hix).1
  have hj := (mem_of_mem_functions hf hjx).1
  have : IsOrdinal i := hθ.of_mem hi
  have : IsOrdinal j := hθ.of_mem hj
  have hiv := value_eq_of_kpair_mem hf hix
  have hjv := value_eq_of_kpair_mem hf hjx
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact False.elim (mem_irrefl x (by simpa only [hiv, hjv] using hInc i hi j hj hij))
  · exact he
  · exact False.elim (mem_irrefl x (by simpa only [hiv, hjv] using hInc j hj i hi hji))

/-- Dense forward neighborhoods produce an `ω`-sized second-color homogeneous set. -/
theorem exists_omega_homogeneous_of_large_forward_neighborhoods (hAC : HasChoice V) {κ B : V}
    (hDense : ∀ A ⊆ κ, A ≋ κ → ∃ x ∈ A, forwardPairNeighbors B A x ≋ κ) :
    ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B := by
  let D := subsetsOfCardinality κ κ
  obtain ⟨g, hg, hgSpec⟩ := hAC.select_definable_relation D κ
    (fun A x ↦ x ∈ A ∧ forwardPairNeighbors B A x ≋ κ) (by definability) fun A hA ↦ by
      have hh := mem_subsetsOfCardinality.mp hA
      obtain ⟨x, hx, hNe⟩ := hDense A hh.1 hh.2
      exact ⟨x, hh.1 _ hx, hx, hNe⟩
  let Step : V → V := fun A ↦ forwardPairNeighbors B A (g ‘ A)
  have hStepDef : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  have hStep (A : V) (hA : A ∈ D) : Step A ∈ D :=
    mem_subsetsOfCardinality.mpr ⟨subset_trans (show Step A ⊆ A from sep_subset)
      (mem_subsetsOfCardinality.mp hA).1, (hgSpec A hA).2⟩
  obtain ⟨a, ha, _, has⟩ := exists_bounded_omega_iteration Step hStepDef
    (mem_subsetsOfCardinality.mpr ⟨subset_refl κ, CardEQ.refl κ⟩ : κ ∈ D) hStep
  have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n ∈ D :=
    range_subset_of_mem_function ha _ (value_mem_range ha hn)
  have hDec (n : V) (hn : n ∈ (ω : V)) : a ‘ (succ n) ⊆ a ‘ n := by
    rw [has n hn]
    exact sep_subset
  have hTail : ∀ j ∈ (ω : V), ∀ i ∈ j, a ‘ j ⊆ a ‘ (succ i) := by
    apply naturalNumber_induction (P := fun j ↦ ∀ i ∈ j, a ‘ j ⊆ a ‘ (succ i)) (by definability)
    · intro i hi
      simp only [zero_def, not_mem_empty] at hi
    · intro j hj ih i hi
      rcases mem_succ_iff.mp hi with he | hi
      · exact he ▸ subset_refl (a ‘ (succ j))
      · exact subset_trans (hDec j hj) (ih i hi)
  have hFdef : ℒₛₑₜ-function₁[V] (fun n : V ↦ g ‘ (a ‘ n)) :=
    Language.DefinableFunction₂.comp (F := value) inferInstance
      (Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance)
  have hFmap : ∀ n ∈ (ω : V), g ‘ (a ‘ n) ∈ κ :=
    fun n hn ↦ range_subset_of_mem_function hg _ (value_mem_range hg (hav n hn))
  let f := graphOfDefinable (ω : V) κ (fun n ↦ g ‘ (a ‘ n)) hFdef
  have hf : f ∈ κ ^ (ω : V) := graphOfDefinable_mem_function hFdef hFmap
  have hv (n : V) (hn : n ∈ (ω : V)) : f ‘ n = g ‘ (a ‘ n) :=
    value_graphOfDefinable hFdef hFmap hn
  have hPairs (i : V) (hi : i ∈ (ω : V)) (j : V) (hj : j ∈ (ω : V)) (hij : i ∈ j) :
      f ‘ i ∈ f ‘ j ∧ insert (f ‘ i) ({f ‘ j} : V) ∈ B := by
    have hx : g ‘ (a ‘ j) ∈ a ‘ (succ i) := hTail j hj i hij _ (hgSpec _ (hav j hj)).1
    rw [has i hi] at hx
    have hh := mem_forwardPairNeighbors.mp hx
    simpa only [hv i hi, hv j hj] using hh.2
  have hInj := injective_of_mem_increasing isCardinal_ω.1 hf
    fun i hi j hj hij ↦ (hPairs i hi j hj hij).1
  exact ⟨range f, range_subset_of_mem_function hf,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hf, hInj, rfl⟩).symm,
    pair_homogeneous_range isCardinal_ω.1 hf fun i hi j hj hij ↦ (hPairs i hi j hj hij).2⟩

/-- Either there is an `ω`-sized second-color homogeneous set, or a `κ`-sized reservoir where
every point has `< κ` forward second-color neighbors. -/
theorem omega_homogeneous_or_small_forward_neighborhoods (hAC : HasChoice V) (κ B : V) :
    (∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) ∨
    ∃ A, A ⊆ κ ∧ A ≋ κ ∧ ∀ x ∈ A, forwardPairNeighbors B A x <# κ := by
  classical
  by_cases hDense : ∀ A ⊆ κ, A ≋ κ → ∃ x ∈ A, forwardPairNeighbors B A x ≋ κ
  · exact Or.inl (exists_omega_homogeneous_of_large_forward_neighborhoods hAC hDense)
  · right
    push Not at hDense
    obtain ⟨A, hA, hSize, hSmall⟩ := hDense
    refine ⟨A, hA, hSize, fun x hx ↦ ?_⟩
    have hle : forwardPairNeighbors B A x ≤# κ :=
      (cardLE_of_subset (show forwardPairNeighbors B A x ⊆ A from sep_subset)).trans hSize.le
    exact ⟨hle, fun h ↦ hSmall x hx ⟨hle, h⟩⟩

/-- Asymmetric pair partition relations transfer along an injection of the ambient set. -/
theorem HasAsymmetricPairPartitionRelation.of_cardLE {X Y μ ν : V}
    (h : HasAsymmetricPairPartitionRelation X μ ν) (hXY : X ≤# Y) :
    HasAsymmetricPairPartitionRelation Y μ ν := by
  obtain ⟨f, hf, hInj⟩ := hXY
  intro R B hPart
  let R' := {s ∈ subsetsOfCardinality X 2 ; (f “ s) ∈ R}
  let B' := {s ∈ subsetsOfCardinality X 2 ; (f “ s) ∈ B}
  have hImage {s : V} (hs : s ∈ subsetsOfCardinality X 2) :
      (f “ s) ∈ subsetsOfCardinality Y 2 := by
    have hh := mem_subsetsOfCardinality.mp hs
    exact mem_subsetsOfCardinality.mpr
      ⟨subset_trans (image_mono hh.1) (image_subset_of_mem_function hf),
        (image_cardEQ_of_injective hf hInj hh.1).trans hh.2⟩
  have hPull : IsTwoColorPairPartition X R' B' := by
    constructor
    · apply subset_antisymm
      · intro s hs
        rcases mem_union_iff.mp hs with hs | hs
        · exact (mem_sep_iff.mp hs).1
        · exact (mem_sep_iff.mp hs).1
      · intro s hs
        have him := hImage hs
        rw [← hPart.1] at him
        rcases mem_union_iff.mp him with hr | hb
        · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨hs, hr⟩))
        · exact mem_union_iff.mpr (Or.inr (mem_sep_iff.mpr ⟨hs, hb⟩))
    · apply subset_antisymm _ (empty_subset _)
      intro s hs
      have hh := mem_inter_iff.mp hs
      have him := mem_inter_iff.mpr ⟨(mem_sep_iff.mp hh.1).2, (mem_sep_iff.mp hh.2).2⟩
      exact False.elim (not_mem_empty (hPart.2 ▸ him))
  have hTransfer {C C' H : V} (hC : ∀ s ∈ C', (f “ s) ∈ C)
      (hHom : subsetsOfCardinality H 2 ⊆ C') :
      subsetsOfCardinality (f “ H) 2 ⊆ C := by
    intro q hq
    have hq' := mem_subsetsOfCardinality.mp hq
    obtain ⟨a, ha, he, haq⟩ := exists_subset_preimage_of_injective hf hInj hq'.1
    exact he ▸ hC a (hHom _ (mem_subsetsOfCardinality.mpr ⟨ha, haq.trans hq'.2⟩))
  rcases h R' B' hPull with ⟨H, hH, hSize, hHom⟩ | ⟨H, hH, hSize, hHom⟩
  · exact Or.inl ⟨(f “ H), subset_trans (image_mono hH) (image_subset_of_mem_function hf),
      (image_cardEQ_of_injective hf hInj hH).trans hSize,
      hTransfer (fun _ hs ↦ (mem_sep_iff.mp hs).2) hHom⟩
  · exact Or.inr ⟨(f “ H), subset_trans (image_mono hH) (image_subset_of_mem_function hf),
      (image_cardEQ_of_injective hf hInj hH).trans hSize,
      hTransfer (fun _ hs ↦ (mem_sep_iff.mp hs).2) hHom⟩

theorem HasAsymmetricPairPartitionRelation.cardEQ_iff {X Y μ ν : V} (hXY : X ≋ Y) :
    HasAsymmetricPairPartitionRelation X μ ν ↔ HasAsymmetricPairPartitionRelation Y μ ν :=
  ⟨fun h ↦ h.of_cardLE hXY.le, fun h ↦ h.of_cardLE hXY.ge⟩

theorem IsTwoColorPairPartition.of_subset {X R : V} (hR : R ⊆ subsetsOfCardinality X 2) :
    IsTwoColorPairPartition X R (subsetsOfCardinality X 2 \ R) := by
  constructor
  · apply subset_antisymm
    · intro p hp
      exact (mem_union_iff.mp hp).elim (hR p) (fun h ↦ (mem_sdiff_iff.mp h).1)
    · intro p hp
      by_cases hr : p ∈ R
      · exact mem_union_iff.mpr (Or.inl hr)
      · exact mem_union_iff.mpr (Or.inr (mem_sdiff_iff.mpr ⟨hp, hr⟩))
  · apply subset_empty_iff_eq_empty.mp
    intro p hp
    have hh := mem_inter_iff.mp hp
    exact False.elim ((mem_sdiff_iff.mp hh.2).2 hh.1)

theorem HasAsymmetricPairPartitionRelation.mono_targets {X μ ν μ' ν' : V}
    (h : HasAsymmetricPairPartitionRelation X μ ν) (hμ : μ' ≤# μ) (hν : ν' ≤# ν) :
    HasAsymmetricPairPartitionRelation X μ' ν' := by
  have shrink {H C τ σ : V} (hH : H ⊆ X) (hSize : H ≋ τ)
      (hHom : subsetsOfCardinality H 2 ⊆ C) (hστ : σ ≤# τ) :
      ∃ K, K ⊆ X ∧ K ≋ σ ∧ subsetsOfCardinality K 2 ⊆ C := by
    obtain ⟨K, hK⟩ := isNonempty_subsetsOfCardinality_iff.mpr (hστ.trans hSize.ge)
    have hk := mem_subsetsOfCardinality.mp hK
    refine ⟨K, subset_trans hk.1 hH, hk.2, fun p hp ↦ ?_⟩
    have hh := mem_subsetsOfCardinality.mp hp
    exact hHom p (mem_subsetsOfCardinality.mpr ⟨subset_trans hh.1 hk.1, hh.2⟩)
  intro R B hPart
  rcases h R B hPart with ⟨H, hH, hS, hHom⟩ | ⟨H, hH, hS, hHom⟩
  · exact Or.inl (shrink hH hS hHom hμ)
  · exact Or.inr (shrink hH hS hHom hν)

/-- Coloring pairs by image equality shows `X → (κ, κ)^2` gives a `κ`-sized subset on which
`f` is either constant or injective. -/
theorem HasAsymmetricPairPartitionRelation.large_constant_or_injective {X Y κ f : V}
    (h : HasAsymmetricPairPartitionRelation X κ κ) (hf : f ∈ Y ^ X) :
    ∃ H, H ⊆ X ∧ H ≋ κ ∧
      ((∀ x ∈ H, ∀ y ∈ H, f ‘ x = f ‘ y) ∨ Injective (f ↾ H)) := by
  let R := {p ∈ subsetsOfCardinality X 2 ; ∀ x ∈ p, ∀ y ∈ p, f ‘ x = f ‘ y}
  have hp {x y : V} (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) :
      insert x ({y} : V) ∈ R ↔ f ‘ x = f ‘ y := by
    constructor
    · intro hh
      exact (mem_sep_iff.mp hh).2 x (by simp) y (by simp)
    · intro he
      refine mem_sep_iff.mpr ⟨pair_mem_subsetsOfCardinality_two hx hy hne, ?_⟩
      intro a ha b hb
      simp only [mem_insert, mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exact he
      · exact he.symm
      · rfl
  rcases h R _ (IsTwoColorPairPartition.of_subset
    (show R ⊆ subsetsOfCardinality X 2 from sep_subset))
    with ⟨H, hH, hSize, hHom⟩ | ⟨H, hH, hSize, hHom⟩
  · refine ⟨H, hH, hSize, Or.inl fun x hx y hy ↦ ?_⟩
    by_cases he : x = y
    · rw [he]
    · exact (hp (hH _ hx) (hH _ hy) he).mp
        (hHom _ (pair_mem_subsetsOfCardinality_two hx hy he))
  · refine ⟨H, hH, hSize, Or.inr ?_⟩
    intro x y z hxz hyz
    have hx := (kpair_mem_restrict_iff.mp hxz).2
    have hy := (kpair_mem_restrict_iff.mp hyz).2
    by_contra hne
    have hn := (mem_sdiff_iff.mp (hHom _ (pair_mem_subsetsOfCardinality_two hx hy hne))).2
    apply hn
    apply (hp (hH _ hx) (hH _ hy) hne).mpr
    exact (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hxz).1).trans
      (value_eq_of_kpair_mem hf (kpair_mem_restrict_iff.mp hyz).1).symm

/-- Sierpiński's coloring obstructs a symmetric successor-sized homogeneous set:
`2^μ ↛ (μ⁺, μ⁺)^2`. -/
theorem not_binary_symmetric_pair_partition (hAC : HasChoice V) {μ : V}
    (hμ : IsCardinal μ) (hω : (ω : V) ⊆ μ) :
    ¬ HasAsymmetricPairPartitionRelation ((2 : V) ^ μ) (hartogs μ) (hartogs μ) := by
  intro h
  obtain ⟨W, hW⟩ := hAC.hasWellOrdering ((2 : V) ^ μ)
  let R := binaryAgreementPairs μ W
  rcases h R (subsetsOfCardinality ((2 : V) ^ μ) 2 \ R) (IsTwoColorPairPartition.of_subset
    (show R ⊆ subsetsOfCardinality ((2 : V) ^ μ) 2 from sep_subset))
    with ⟨H, hH, hSize, hHom⟩ | ⟨H, hH, hSize, hHom⟩
  · obtain ⟨p, hp, hn⟩ := (binaryAgreementPairs_splits hAC hμ hω hW hH hSize).2
    exact hn (hHom p hp)
  · obtain ⟨p, hp, hr⟩ := (binaryAgreementPairs_splits hAC hμ hω hW hH hSize).1
    exact (mem_sdiff_iff.mp (hHom p hp)).2 hr

/-! ### General finite partition relations -/

/-- Homogeneity of `H` for a coloring `f` of `n`-element subsets. -/
def IsHomogeneousFor (f H n : V) : Prop :=
  ∃ c, ∀ s ∈ subsetsOfCardinality H n, f ‘ s = c

instance IsHomogeneousFor.definable : ℒₛₑₜ-relation₃[V] IsHomogeneousFor := by
  unfold IsHomogeneousFor
  definability

/-- The internal partition relation `X → (μ)^n_ν`. -/
def HasPartitionRelation (X μ n ν : V) : Prop :=
  ∀ C, C ≤# ν → ∀ f ∈ C ^ subsetsOfCardinality X n,
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ IsHomogeneousFor f H n

instance HasPartitionRelation.definable : ℒₛₑₜ-relation₄[V] HasPartitionRelation := by
  unfold HasPartitionRelation
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
lemma subsetsOfCardinality_mono {H X n : V} (h : H ⊆ X) :
    subsetsOfCardinality H n ⊆ subsetsOfCardinality X n := fun _ hs ↦ by
  obtain ⟨hs, he⟩ := mem_subsetsOfCardinality.mp hs
  exact mem_subsetsOfCardinality.mpr ⟨subset_trans hs h, he⟩

lemma singleton_cardEQ_one (x : V) : ({x} : V) ≋ (1 : V) := by
  simpa [succ, one_def, zero_def] using (CardEQ.refl (∅ : V)).insert_succ (not_mem_empty (x := x))

lemma mem_subsetsOfCardinality_one_iff {s X : V} :
    s ∈ subsetsOfCardinality X 1 ↔ ∃ x ∈ X, s = {x} := by
  constructor
  · intro hs
    obtain ⟨hsX, he⟩ := mem_subsetsOfCardinality.mp hs
    obtain ⟨e, he, hi⟩ := he.le
    have hsne : IsNonempty s := by
      by_contra hn
      have hz : s = ∅ := subset_empty_iff_eq_empty.mp fun x hx ↦ False.elim (hn ⟨x, hx⟩)
      have hsize := (mem_subsetsOfCardinality.mp hs).2.ge
      obtain ⟨g, hg, _⟩ := hsize
      obtain ⟨y, hy, _⟩ := exists_of_mem_function hg 0 zero_mem_one
      exact not_mem_empty (hz ▸ hy)
    obtain ⟨x, hx⟩ := hsne
    refine ⟨x, hsX _ hx, ?_⟩
    ext y
    constructor
    · intro hy
      obtain ⟨a, ha, hya⟩ := exists_of_mem_function he y hy
      obtain ⟨b, hb, hxb⟩ := exists_of_mem_function he x hx
      have ha0 : a = 0 := by simpa [one_def] using ha
      have hb0 : b = 0 := by simpa [one_def] using hb
      have hab : a = b := ha0.trans hb0.symm
      exact mem_singleton_iff.mpr (hi y x b (hab ▸ hya) hxb)
    · intro hy
      exact (mem_singleton_iff.mp hy).symm ▸ hx
  · rintro ⟨x, hx, rfl⟩
    exact mem_subsetsOfCardinality.mpr ⟨fun _ hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx,
      singleton_cardEQ_one x⟩

/-- Regular-cardinal pigeonhole principle under explicit object-level choice. -/
theorem HasChoice.exists_large_constant_subset (hAC : HasChoice V) {κ C f : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ)
    (hC : C <# κ) (hf : f ∈ C ^ κ) :
    ∃ H, H ⊆ κ ∧ H ≋ κ ∧ ∃ c ∈ C, ∀ x ∈ H, f ‘ x = c := by
  classical
  let fibers : V := {A ∈ ℘ κ ; ∃ c ∈ C, ∀ x, x ∈ A ↔ x ∈ κ ∧ f ‘ x = c}
  have hDef : ℒₛₑₜ-function₁[V] (fun c ↦ {x ∈ κ ; f ‘ x = c}) := by
    have hd : ℒₛₑₜ-relation[V] (fun A c : V ↦ ∀ x, x ∈ A ↔ x ∈ κ ∧ f ‘ x = c) := by
      definability
    apply hd.of_iff
    intro v
    change v 0 = {x ∈ κ ; f ‘ x = v 1} ↔ _
    simp only [mem_ext_iff, mem_sep_iff]
  let g := graphOfDefinable C (℘ κ) (fun c ↦ {x ∈ κ ; f ‘ x = c}) hDef
  have hMap : ∀ c ∈ C, {x ∈ κ ; f ‘ x = c} ∈ ℘ κ := fun _ _ ↦ mem_power_iff.mpr sep_subset
  have hg : g ∈ (℘ κ) ^ C := graphOfDefinable_mem_function hDef hMap
  have hRange : range g = fibers := by
    ext A
    constructor
    · intro hA
      obtain ⟨c, hc⟩ := mem_range_iff.mp hA
      obtain ⟨hcC, hAκ, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hc
      exact mem_sep_iff.mpr ⟨hAκ, c, hcC, fun _ ↦ mem_sep_iff⟩
    · intro hA
      obtain ⟨_, c, hc, he⟩ := mem_sep_iff.mp hA
      have hEq : A = {x ∈ κ ; f ‘ x = c} := mem_ext_iff.mpr fun x ↦ by simpa using he x
      exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr
        ⟨hc, hEq ▸ hMap c hc, hEq⟩)
  have hUnion : ⋃ˢ fibers = κ := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨A, hA, hx⟩ := mem_sUnion_iff.mp hx
      exact mem_power_iff.mp (mem_sep_iff.mp hA).1 x hx
    · intro x hx
      have hc := range_subset_of_mem_function hf _ (value_mem_range hf hx)
      refine mem_sUnion_iff.mpr ⟨{y ∈ κ ; f ‘ y = f ‘ x}, ?_, by simp [hx]⟩
      exact mem_sep_iff.mpr ⟨mem_power_iff.mpr sep_subset, f ‘ x, hc, fun _ ↦ by simp⟩
  have hSmall : fibers <# κ := by
    have hle : fibers ≤# C := hRange ▸ hAC.range_cardLE hg
    exact ⟨hle.trans hC.1, fun h ↦ hC.2 (h.trans hle)⟩
  have hLarge : ∃ A ∈ fibers, κ ≤# A := by
    by_contra hn
    have hu := hAC.sUnion_cardLT_of_regular hκ hr hω hSmall fun A hA ↦
      ⟨cardLE_of_subset (mem_power_iff.mp (mem_sep_iff.mp hA).1), fun h ↦ hn ⟨A, hA, h⟩⟩
    exact hu.2 (hUnion.symm ▸ CardLE.refl κ)
  obtain ⟨A, hA, hκA⟩ := hLarge
  obtain ⟨hA, c, hc, hEq⟩ := mem_sep_iff.mp hA
  have hAκ := mem_power_iff.mp hA
  exact ⟨A, hAκ, ⟨cardLE_of_subset hAκ, hκA⟩, c, hc, fun x hx ↦ ((hEq x).mp hx).2⟩

/-- The arity-one partition relation `κ → (κ)^1_ν` for any uncountable regular `κ` and `ν < κ`. -/
theorem HasChoice.partitionRelation_one (hAC : HasChoice V) {κ ν : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ∈ κ) (hν : ν <# κ) :
    HasPartitionRelation κ κ 1 ν := by
  intro C hC f hf
  have hDef : ℒₛₑₜ-function₁[V] (fun x : V ↦ f ‘ ({x} : V)) := by definability
  have hMap : ∀ x ∈ κ, f ‘ ({x} : V) ∈ C := fun x hx ↦
    range_subset_of_mem_function hf _ (value_mem_range hf
      (mem_subsetsOfCardinality_one_iff.mpr ⟨x, hx, rfl⟩))
  let g := graphOfDefinable κ C (fun x ↦ f ‘ ({x} : V)) hDef
  have hg : g ∈ C ^ κ := graphOfDefinable_mem_function hDef hMap
  have hCκ : C <# κ := ⟨hC.trans hν.1, fun h ↦ hν.2 (h.trans hC)⟩
  obtain ⟨H, hH, hSize, c, _, hConstant⟩ := hAC.exists_large_constant_subset hκ hr hω hCκ hg
  refine ⟨H, hH, hSize, c, fun s hs ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_subsetsOfCardinality_one_iff.mp hs
  exact (value_graphOfDefinable hDef hMap (hH _ hx)).symm.trans (hConstant x hx)

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Passing from labeled colorings to literal partitions into nonempty blocks. -/
theorem HasPartitionRelation.homogeneous_block {X μ n ν P : V}
    (hArrow : HasPartitionRelation X μ n ν)
    (hP : IsPartitionOn P (subsetsOfCardinality X n)) (hColors : P ≤# ν) (hn : n ≤# μ) :
    ∃ H, H ⊆ X ∧ H ≋ μ ∧ ∃ B ∈ P, subsetsOfCardinality H n ⊆ B := by
  let F : V → V := fun s ↦ ⋃ˢ {B ∈ P ; s ∈ B}
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have hd : ℒₛₑₜ-relation[V] (fun A s : V ↦
        ∀ x, x ∈ A ↔ ∃ B, (B ∈ P ∧ s ∈ B) ∧ x ∈ B) := by definability
    apply hd.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    simp only [mem_ext_iff, F, mem_sUnion_iff, mem_sep_iff]
  have hValue {s B : V} (hB : B ∈ P) (hs : s ∈ B) : F s = B := by
    have he : {D ∈ P ; s ∈ D} = ({B} : V) := by
      ext D
      simp only [mem_sep_iff, mem_singleton_iff]
      constructor
      · intro hd
        exact hP.eq_of_common_mem hd.1 hB hd.2 hs
      · rintro rfl
        exact ⟨hB, hs⟩
    simp [F, he]
  have hMap : ∀ s ∈ subsetsOfCardinality X n, F s ∈ P := fun s hs ↦ by
    obtain ⟨B, hB, hsB⟩ := hP.block_of_point hs
    exact (hValue hB hsB).symm ▸ hB
  let f := graphOfDefinable (subsetsOfCardinality X n) P F hDef
  have hf : f ∈ P ^ subsetsOfCardinality X n := graphOfDefinable_mem_function hDef hMap
  obtain ⟨H, hH, hSize, c, hHom⟩ := hArrow P hColors f hf
  obtain ⟨s, hs⟩ := isNonempty_subsetsOfCardinality_iff.mpr (hn.trans hSize.ge)
  have hsX := subsetsOfCardinality_mono hH _ hs
  have hfc : f ‘ s = c := hHom s hs
  have hc : c ∈ P := hfc ▸ range_subset_of_mem_function hf _ (value_mem_range hf hsX)
  refine ⟨H, hH, hSize, c, hc, fun t ht ↦ ?_⟩
  have htX := subsetsOfCardinality_mono hH _ ht
  obtain ⟨B, hB, htB⟩ := hP.block_of_point htX
  have he : B = c := (hValue hB htB).symm.trans
    ((value_graphOfDefinable hDef hMap htX).symm.trans (hHom t ht))
  exact he ▸ htB

/-- The `n = 0` base of the finite beth partition theorem: `ℶ₀⁺ → (ω₁)^1_ω`. -/
theorem HasChoice.beth_partitionRelation_zero (hAC : HasChoice V) :
    HasPartitionRelation (hartogs (beth (0 : V))) (hartogs (ω : V)) 1 ω := by
  rw [beth_zero]
  have hh := hartogs_isCardinal (ω : V)
  have hωh := self_mem_hartogs_of_isOrdinal (isCardinal_ω (V := V)).1
  exact hAC.partitionRelation_one hh (hAC.hartogs_isRegular isCardinal_ω (subset_refl _))
    hωh ((cardLT_iff_mem_of_isCardinal isCardinal_ω hh).mpr hωh)

end FFL.FirstOrder.SetTheory
