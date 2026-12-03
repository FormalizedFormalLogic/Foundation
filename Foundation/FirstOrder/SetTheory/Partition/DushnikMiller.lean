module

public import Foundation.FirstOrder.SetTheory.Partition.Relation

/-!
# The Erdős–Dushnik–Miller Partition Theorem

This file establishes the Erdős–Dushnik–Miller asymmetric pair partition theorem
`κ → (κ, ω)^2` for every infinite cardinal `κ` (and hence `X → (X, ω)^2` for every infinite
set `X`) under explicit object-level choice:
- set-bounded transfinite ordinal recursion (`exists_bounded_ordinal_recursion`);
- small unions below cofinality (`HasChoice.sUnion_cardLT_of_lt_cofinality`) and for arbitrary
  infinite regular cardinals including `ω` (`HasChoice.sUnion_cardLT_of_infinite_regular`);
- the regular-cardinal case `HasChoice.asymmetric_pair_partition_of_regular` (with specializations
  to `ω` and successor cardinals);
- block thinning and cofinal assembly for the singular-cardinal case
  (`HasChoice.thin_regular_block_small_union`, `HasChoice.asymmetric_pair_partition_of_singular`);
- the general theorem (`HasChoice.asymmetric_pair_partition` and
  `HasChoice.asymmetric_pair_partition_of_infinite`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Partition Properties, Theorem 9.7).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Set-bounded ordinal recursion -/

/-- Set-bounded ordinal recursion with access to the entire earlier graph. -/
theorem exists_bounded_ordinal_recursion (Step : V → V)
    (hDef : ℒₛₑₜ-function₁[V] Step) {θ M : V} (hθ : IsOrdinal θ)
    (hClosed : ∀ i ∈ θ, ∀ r ∈ M ^ i, Step r ∈ M) :
    ∃ F ∈ M ^ θ, ∀ i ∈ θ, ∃ r ∈ M ^ i,
      range r = (F “ i) ∧ F ‘ i = Step r := by
  let v := Replacement.transfiniteRec Step hDef
  have hvd : ℒₛₑₜ-function₁[V] v := Replacement.transfiniteRec_definable hDef
  have hPairDef : ℒₛₑₜ-function₁[V] (fun β : V ↦ ⟨β, v β⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) inferInstance hvd
  let R : V → V := fun α ↦ repl (fun β ↦ ⟨β, v β⟩ₖ) hPairDef α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    refine mem_function.intro (fun p hp ↦ ?_) (fun β hβα ↦ ?_)
    · obtain ⟨β, hβα, rfl⟩ := (repl_spec hPairDef).mp hp
      exact kpair_mem_iff.mpr ⟨hβα, hPrev β hβα⟩
    · refine ExistsUnique.intro (v β) ((repl_spec hPairDef).mpr ⟨β, hβα, rfl⟩) fun y hy ↦ ?_
      obtain ⟨_, _, he⟩ := (repl_spec hPairDef).mp hy
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      rfl
  have hVal (α : V) (hα : IsOrdinal α) : v α = Step (R α) := by
    simpa only [v, R] using Replacement.transfiniteRec_spec Step hDef ⟨α, hα⟩
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.transitive _ hαθ _ hβ)
    rw [hVal α.val α.ordinal]
    exact hClosed α.val hαθ _ hm
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α, hθ.of_mem hα⟩ hα
  let F := graphOfDefinable θ M v hvd
  have hF : F ∈ M ^ θ := graphOfDefinable_mem_function hvd hMem
  have hFV (i : V) (hi : i ∈ θ) : F ‘ i = v i := value_graphOfDefinable hvd hMem hi
  refine ⟨F, hF, fun i hi ↦ ⟨R i, hRmem i fun j hj ↦ hMem j (hθ.transitive _ hi _ hj), ?_, ?_⟩⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨j, hjx⟩ := mem_range_iff.mp hx
      obtain ⟨j', hj', he⟩ := (repl_spec hPairDef).mp hjx
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      have hjθ := hθ.transitive _ hi _ hj'
      exact mem_image_iff.mpr ⟨j, hj',
        kpair_mem_graphOfDefinable_iff.mpr ⟨hjθ, hMem j hjθ, rfl⟩⟩
    · intro hx
      obtain ⟨j, hj, hjx⟩ := mem_image_iff.mp hx
      obtain ⟨_, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hjx
      exact mem_range_of_kpair_mem ((repl_spec hPairDef).mpr ⟨j, hj, rfl⟩)
  · exact (hFV i hi).trans (hVal i (hθ.of_mem hi))

/-! ### Small unions below cofinality and at infinite regular cardinals -/

/-- Fewer than `cf κ` many sets of size `< κ` have union of size `< κ`. -/
theorem HasChoice.sUnion_cardLT_of_lt_cofinality (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ∈ κ)
    (hH : H <# cofinality κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  have hωκ := hκ.1.transitive _ hω
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hc := cofinality_isCardinal hl
  obtain ⟨α, hα, e, he⟩ := exists_small_ordinal_enumeration hc.1 hH
  have hv (i : V) (hi : i ∈ α) : e ‘ i ∈ H :=
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)
  have hCard (i : V) (hi : i ∈ α) : card (e ‘ i) ∈ κ := by
    have hs := hSmall _ (hv i hi)
    have hp := hAC.card_spec (e ‘ i)
    exact (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hp.2.le)⟩
  have hFdef : ℒₛₑₜ-function₁[V] (fun i : V ↦ card (e ‘ i)) := by definability
  let f := graphOfDefinable α κ (fun i ↦ card (e ‘ i)) hFdef
  have hf : f ∈ κ ^ α := graphOfDefinable_mem_function hFdef hCard
  obtain ⟨σ, hσ, hBound⟩ := function_mem_smaller_base_of_lt_cofinality hκ hωκ hα hf
  have hακ := cofinality_subset hl _ hα
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    have : IsOrdinal a := hκ.1.of_mem ha
    have : IsOrdinal b := hκ.1.of_mem hb
    rcases IsOrdinal.subset_or_supset (α := a) (β := b) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let θ := (ω : V) ∪ (α ∪ σ)
  have hθ : θ ∈ κ := hmax hω (hmax hακ hσ)
  have hθc := hAC.card_spec θ
  have hθκ := card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hθ) hθ
  have hωθ : (ω : V) ⊆ θ := subset_union_left _ _
  have hαθ : α ⊆ θ := subset_trans (subset_union_left _ _) (subset_union_right _ _)
  have hσθ : σ ⊆ θ := subset_trans (subset_union_right _ _) (subset_union_right _ _)
  have hωc : (ω : V) ⊆ card θ := (cardLE_iff_subset_of_isCardinal isCardinal_ω hθc.1).mp
    ((cardLE_of_subset hωθ).trans hθc.2.ge)
  have hHc : H ≤# card θ := (CardEQ.of_bijective he).ge.trans
    ((cardLE_of_subset hαθ).trans hθc.2.ge)
  have hAc : ∀ A ∈ H, A ≤# card θ := by
    intro A hA
    obtain ⟨i, hiA⟩ := mem_range_iff.mp (he.2.2.symm ▸ hA)
    have hi := (mem_of_mem_functions he.1 hiA).1
    have heA := value_eq_of_kpair_mem he.1 hiA
    have hec : f ‘ i = card (e ‘ i) := value_graphOfDefinable hFdef hCard hi
    have hm : card A ∈ σ := by
      rw [← heA, ← hec]
      exact range_subset_of_mem_function hBound _ (value_mem_range hBound hi)
    exact (hAC.card_spec A).2.ge.trans ((cardLE_of_subset
      (subset_trans ((hκ.1.of_mem hσ).transitive _ hm) hσθ)).trans hθc.2.ge)
  have hu := hAC.sUnion_cardLE_of_bound hθc.1 hωc hHc hAc
  have ht := (cardLT_iff_mem_of_isCardinal hθc.1 hκ).mpr hθκ
  exact ⟨hu.trans ht.1, fun h ↦ ht.2 (h.trans hu)⟩

/-- The small-union bound for every infinite regular cardinal, including `ω`. -/
theorem HasChoice.sUnion_cardLT_of_infinite_regular (hAC : HasChoice V) {H κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hH : H <# κ) (hSmall : ∀ A ∈ H, A <# κ) : ⋃ˢ H <# κ := by
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.subset_iff.mp hω with he | hω
  · subst κ
    have hFin {X : V} (hX : X <# (ω : V)) : IsFinite X := by
      obtain ⟨n, hn, _, he⟩ := exists_small_ordinal_enumeration isCardinal_ω.1 hX
      exact ⟨n, hn, (CardEQ.of_bijective he).symm⟩
    have hu := (hFin hH).sUnion fun A hA ↦ hFin (hSmall A hA)
    exact ⟨hu.cardLE_of_omega_subset (subset_refl _),
      hu.not_cardLE_of_omega_subset (subset_refl _)⟩
  · exact hAC.sUnion_cardLT_of_regular hκ hr hω hH hSmall

/-! ### Regular-cardinal asymmetric pair partition -/

/-- Extending a small history upwards in the first color at an infinite regular cardinal. -/
theorem exists_first_color_extension_of_regular (hAC : HasChoice V) {κ R B A T : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ y ∈ A, forwardPairNeighbors B A y <# κ)
    (hT : T ⊆ A) (hTs : T <# κ) :
    ∃ x ∈ A, ∀ y ∈ T, y ∈ x ∧ insert y ({x} : V) ∈ R := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  let bad : V → V := fun y ↦ succ y ∪ forwardPairNeighbors B A y
  have hbad (y : V) (hy : y ∈ T) : bad y <# κ := by
    have hs := hLim.succ_mem (hA _ (hT _ hy))
    have hle := cardLE_of_subset (hκ.1.transitive _ hs)
    exact hAC.union_cardLT hω ⟨hle, fun h ↦ hκ.2 _ hs ⟨hle, h⟩⟩ (hSmall y (hT y hy))
  have hBadDef : ℒₛₑₜ-function₁[V] bad := by unfold bad; definability
  have hBadMap : ∀ y ∈ T, bad y ∈ ℘ κ := fun y hy ↦ mem_power_iff.mpr fun z hz ↦ by
    rcases mem_union_iff.mp hz with hz | hz
    · exact hκ.1.transitive _ (hLim.succ_mem (hA _ (hT _ hy))) _ hz
    · exact hA _ (mem_forwardPairNeighbors.mp hz).1
  let b := graphOfDefinable T (℘ κ) bad hBadDef
  have hb : b ∈ (℘ κ) ^ T := graphOfDefinable_mem_function hBadDef hBadMap
  have hRange : range b <# κ := ⟨(hAC.range_cardLE hb).trans hTs.1,
    fun h ↦ hTs.2 (h.trans (hAC.range_cardLE hb))⟩
  have hEach : ∀ D ∈ range b, D <# κ := by
    intro D hD
    obtain ⟨y, hyD⟩ := mem_range_iff.mp hD
    obtain ⟨hy, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hyD
    exact hbad y hy
  have hUnion := hAC.sUnion_cardLT_of_infinite_regular hκ hr hω hRange hEach
  have hExists : ∃ x ∈ A, x ∉ ⋃ˢ range b := by
    by_contra hn
    push Not at hn
    exact hUnion.2 (hSize.ge.trans (cardLE_of_subset hn))
  obtain ⟨x, hx, hxBad⟩ := hExists
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hNot : x ∉ bad y := fun h ↦ hxBad (mem_sUnion_iff.mpr
    ⟨bad y, mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hy, hBadMap y hy, rfl⟩), h⟩)
  have hNotSucc : x ∉ succ y := fun h ↦ hNot (mem_union_iff.mpr (Or.inl h))
  have hyx : y ∈ x := by
    have : IsOrdinal y := hκ.1.of_mem (hA _ (hT _ hy))
    have : IsOrdinal x := hκ.1.of_mem (hA _ hx)
    rcases IsOrdinal.mem_trichotomy (α := y) (β := x) with h | he | h
    · exact h
    · exact False.elim (hNotSucc (he ▸ mem_succ_self y))
    · exact False.elim (hNotSucc (mem_succ_iff.mpr (Or.inr h)))
  have hNotB : insert y ({x} : V) ∉ B := fun h ↦ hNot
    (mem_union_iff.mpr (Or.inr (mem_forwardPairNeighbors.mpr ⟨hx, hyx, h⟩)))
  have hPair : insert y ({x} : V) ∈ subsetsOfCardinality κ 2 :=
    pair_mem_subsetsOfCardinality_two (hA _ (hT _ hy)) (hA _ hx)
      fun he ↦ mem_irrefl x (he ▸ hyx)
  rw [← hPart.1] at hPair
  exact ⟨hyx, (mem_union_iff.mp hPair).resolve_right hNotB⟩

/-- The sparse branch of the asymmetric pair theorem for infinite regular `κ`. -/
theorem exists_large_first_color_of_regular (hAC : HasChoice V) {κ R B A : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ y ∈ A, forwardPairNeighbors B A y <# κ) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  let D := subsetsBelowCardinality A κ
  obtain ⟨g, hg, hgSpec⟩ := hAC.select_definable_relation D A
    (fun T x ↦ ∀ y ∈ T, y ∈ x ∧ insert y ({x} : V) ∈ R) (by definability) fun T hT ↦ by
      have ht := (mem_subsetsBelowCardinality_iff_of_isCardinal hκ).mp hT
      exact exists_first_color_extension_of_regular hAC hκ hr hω hPart hA hSize hSmall ht.1 ht.2
  obtain ⟨F, hF, hInj, hSpec⟩ := exists_fresh_cardinal_sequence hAC hκ hg
    fun T hT hx ↦ mem_irrefl _ (hgSpec T hT _ hx).1
  have hPairs (i : V) (hi : i ∈ κ) (j : V) (hj : j ∈ κ) (hij : i ∈ j) :
      insert (F ‘ i) ({F ‘ j} : V) ∈ R := by
    obtain ⟨_, _, hix⟩ := exists_of_mem_function hF i hi
    have hiImage : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hix).symm ▸
      mem_image_iff.mpr ⟨i, hij, hix⟩
    rw [(hSpec j hj).2]
    exact (hgSpec _ (hSpec j hj).1 _ hiImage).2
  exact ⟨range F, range_subset_of_mem_function hF,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hF, hInj, rfl⟩).symm,
    pair_homogeneous_range hκ.1 hF hPairs⟩

/-- Every infinite regular cardinal satisfies `κ → (κ, ω)^2` under `AC`. -/
theorem HasChoice.asymmetric_pair_partition_of_regular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hr : IsRegular κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  intro R B hPart
  rcases omega_homogeneous_or_small_forward_neighborhoods hAC κ B
    with hBlue | ⟨A, hA, hSize, hSmall⟩
  · exact Or.inr hBlue
  · obtain ⟨H, hH, hSizeH, hRed⟩ :=
      exists_large_first_color_of_regular hAC hκ hr hω hPart hA hSize hSmall
    exact Or.inl ⟨H, subset_trans hH hA, hSizeH, hRed⟩

/-- Ramsey's pair theorem on `ω`: `ω → (ω, ω)^2`. -/
theorem HasChoice.asymmetric_pair_partition_omega (hAC : HasChoice V) :
    HasAsymmetricPairPartitionRelation (ω : V) ω ω := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (isCardinal_ω (V := V)) (subset_refl _)
  have hr : IsRegular (ω : V) := subset_antisymm
    (cofinality_subset hl)
    (omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hl))
  exact hAC.asymmetric_pair_partition_of_regular isCardinal_ω hr (subset_refl _)

/-- Every infinite successor cardinal satisfies `κ⁺ → (κ⁺, ω)^2`. -/
theorem HasChoice.asymmetric_pair_partition_successor (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation (hartogs κ) (hartogs κ) (ω : V) := by
  have hs := hartogs_isCardinal κ
  exact hAC.asymmetric_pair_partition_of_regular hs (hAC.hartogs_isRegular hκ hω)
    (subset_trans hω (hs.1.transitive _ (self_mem_hartogs_of_isOrdinal hκ.1)))

/-! ### Singular-cardinal block thinning and cofinal assembly -/

/-- A regular-sized block above `cf κ` can be thinned without losing size so that the union of
its assigned small sets still has size `< κ`. -/
theorem HasChoice.thin_regular_block_small_union (hAC : HasChoice V) {κ μ X A g : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hr : IsRegular μ)
    (hωμ : (ω : V) ∈ μ) (hμκ : μ ∈ κ) (hcμ : cofinality κ <# μ)
    (hX : X ⊆ A) (hSize : X ≋ μ) (hg : g ∈ (℘ κ) ^ A)
    (hSmall : ∀ x ∈ X, g ‘ x <# κ) :
    ∃ Y, Y ⊆ X ∧ Y ≋ μ ∧ ⋃ˢ (g “ Y) <# κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  obtain ⟨c, hc⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hl)
  have hcv (i : V) (hi : i ∈ cofinality κ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc.1.1 _ (value_mem_range hc.1.1 hi)
  obtain ⟨e, he⟩ := hSize.symm.exists_bijective
  have hev (i : V) (hi : i ∈ μ) : e ‘ i ∈ X :=
    range_subset_of_mem_function he.1 _ (value_mem_range he.1 hi)
  obtain ⟨b, hb, hbSpec⟩ := hAC.select_definable_relation μ (cofinality κ)
    (fun t i ↦ card (g ‘ (e ‘ t)) ∈ c ‘ i) (by definability) fun t ht ↦ by
      have hs := hSmall _ (hev t ht)
      have hp := hAC.card_spec (g ‘ (e ‘ t))
      have hm : card (g ‘ (e ‘ t)) ∈ κ := (cardLT_iff_mem_of_isCardinal hp.1 hκ.1).mp
        ⟨hp.2.le.trans hs.1, fun h ↦ hs.2 (h.trans hp.2.le)⟩
      rw [← hc.2.2] at hm
      obtain ⟨v, hv, hmv⟩ := mem_sUnion_iff.mp hm
      obtain ⟨i, hiv⟩ := mem_range_iff.mp hv
      have hi := (mem_of_mem_functions hc.1.1 hiv).1
      exact ⟨i, hi, by simpa only [value_eq_of_kpair_mem hc.1.1 hiv] using hmv⟩
  obtain ⟨I, hI, hISize, j, hj, hConst⟩ := hAC.exists_large_constant_subset hμ hr hωμ hcμ hb
  let Y := e “ I
  have hYX : Y ⊆ X := subset_trans (image_mono hI) (image_subset_of_mem_function he.1)
  have hYSize : Y ≋ μ := (image_cardEQ_of_injective he.1 he.2.1 hI).trans hISize
  have hBound (y : V) (hy : y ∈ Y) : card (g ‘ y) ∈ c ‘ j := by
    obtain ⟨t, ht, hty⟩ := mem_image_iff.mp hy
    have hh := hbSpec t (hI _ ht)
    rw [hConst t ht, value_eq_of_kpair_mem he.1 hty] at hh
    exact hh
  have hβκ : μ ∪ (c ‘ j) ∈ κ := by
    have : IsOrdinal μ := hμ.1
    have : IsOrdinal (c ‘ j) := hκ.1.1.of_mem (hcv j hj)
    rcases IsOrdinal.subset_or_supset (α := μ) (β := c ‘ j) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hcv j hj
    · exact (union_eq_iff_right.mpr h).symm ▸ hμκ
  let θ := hartogs (μ ∪ (c ‘ j))
  have hθκ : θ ∈ κ := hκ.hartogs_mem hβκ
  have hβθ : μ ∪ (c ‘ j) ⊆ θ := (hartogs_isOrdinal _).transitive _
    (self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hβκ))
  have hμθ : μ ⊆ θ := subset_trans (subset_union_left _ _) hβθ
  have hcθ : c ‘ j ⊆ θ := subset_trans (subset_union_right _ _) hβθ
  have hωθ : (ω : V) ⊆ θ := subset_trans (hμ.1.transitive _ hωμ) hμθ
  have hFamily : (g “ Y) ≤# θ :=
    (hAC.range_cardLE (restrict_mem_function_of_subset hg (subset_trans hYX hX))).trans
      (hYSize.le.trans (cardLE_of_subset hμθ))
  have hEach : ∀ D ∈ (g “ Y), D ≤# θ := by
    intro D hD
    obtain ⟨y, hy, hyD⟩ := mem_image_iff.mp hD
    have hm := hBound y hy
    rw [value_eq_of_kpair_mem hg hyD] at hm
    exact (hAC.card_spec D).2.ge.trans (cardLE_of_subset
      (subset_trans ((hκ.1.1.of_mem (hcv j hj)).transitive _ hm) hcθ))
  have hu := hAC.sUnion_cardLE_of_bound (hartogs_isCardinal _) hωθ hFamily hEach
  have ht := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal _) hκ.1).mpr hθκ
  exact ⟨Y, hYX, hYSize, hu.trans ht.1, fun h ↦ ht.2 (h.trans hu)⟩

theorem IsTwoColorPairPartition.on_subset {X Y R B : V}
    (h : IsTwoColorPairPartition X R B) (hYX : Y ⊆ X) :
    IsTwoColorPairPartition Y (R ∩ subsetsOfCardinality Y 2) (B ∩ subsetsOfCardinality Y 2) := by
  have hp : subsetsOfCardinality Y 2 ⊆ subsetsOfCardinality X 2 := subsetsOfCardinality_mono hYX
  constructor
  · apply subset_antisymm
    · intro s hs
      exact (mem_union_iff.mp hs).elim (fun hs ↦ (mem_inter_iff.mp hs).2)
        (fun hs ↦ (mem_inter_iff.mp hs).2)
    · intro s hs
      have hh := hp s hs
      rw [← h.1] at hh
      exact (mem_union_iff.mp hh).elim
        (fun hr ↦ mem_union_iff.mpr (Or.inl (mem_inter_iff.mpr ⟨hr, hs⟩)))
        (fun hb ↦ mem_union_iff.mpr (Or.inr (mem_inter_iff.mpr ⟨hb, hs⟩)))
  · apply subset_antisymm _ (empty_subset _)
    intro s hs
    have hh := mem_inter_iff.mp hs
    exact False.elim (not_mem_empty (h.2 ▸ mem_inter_iff.mpr
      ⟨(mem_inter_iff.mp hh.1).1, (mem_inter_iff.mp hh.2).1⟩))

/-- Arbitrarily large first-color blocks with small total forbidden set can be found outside any
prescribed small set at a singular cardinal. -/
theorem exists_large_small_forbidden_pair_block (hAC : HasChoice V) {κ R B A g D β : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hg : g ∈ (℘ κ) ^ A) (hSmall : ∀ x ∈ A, g ‘ x <# κ)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B)
    (hD : D <# κ) (hβ : β ∈ κ) :
    ∃ H, H ⊆ A \ D ∧ β ≤# H ∧ subsetsOfCardinality H 2 ⊆ R ∧ ⋃ˢ (g “ H) <# κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hωc := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hl)
  have hmax {a b : V} (ha : a ∈ κ) (hb : b ∈ κ) : a ∪ b ∈ κ := by
    have : IsOrdinal a := hκ.1.1.of_mem ha
    have : IsOrdinal b := hκ.1.1.of_mem hb
    rcases IsOrdinal.subset_or_supset (α := a) (β := b) with h | h
    · exact (union_eq_iff_left.mpr h).symm ▸ hb
    · exact (union_eq_iff_right.mpr h).symm ▸ ha
  let γ := cofinality κ ∪ β
  have hγκ : γ ∈ κ := hmax hSing hβ
  have hcγ : cofinality κ ⊆ γ := subset_union_left _ _
  have hβγ : β ⊆ γ := subset_union_right _ _
  have hωγ : (ω : V) ⊆ γ := subset_trans hωc hcγ
  let μ := hartogs γ
  have hμ := hartogs_isCardinal γ
  have hμκ : μ ∈ κ := hκ.hartogs_mem hγκ
  have hγμ : γ ∈ μ := self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hγκ)
  have hγμSub : γ ⊆ μ := hμ.1.transitive _ hγμ
  have hωμ : (ω : V) ∈ μ := by
    have : IsOrdinal γ := hκ.1.1.of_mem hγκ
    rcases IsOrdinal.subset_iff.mp hωγ with he | hm
    · exact he.symm ▸ hγμ
    · exact hμ.1.transitive _ hγμ _ hm
  have hcμ : cofinality κ <# μ :=
    ⟨cardLE_of_subset (subset_trans hcγ hγμSub),
      fun h ↦ hartogs_not_cardLE γ (h.trans (cardLE_of_subset hcγ))⟩
  have hRest := hAC.sdiff_cardEQ_of_small hκ.2.1 hSize hD
  have hRestκ : A \ D ⊆ κ := fun x hx ↦ hA x (mem_sdiff_iff.mp hx).1
  have hRel := (hAC.asymmetric_pair_partition_of_regular hμ
    (hAC.hartogs_isRegular_of_omega_subset (subset_trans hωγ hγμSub))
    (subset_trans hωγ hγμSub)).of_cardLE
      ((cardLE_of_subset (hκ.1.1.transitive _ hμκ)).trans hRest.ge)
  have hRed : ∃ X, X ⊆ A \ D ∧ X ≋ μ ∧ subsetsOfCardinality X 2 ⊆ R := by
    rcases hRel _ _ (hPart.on_subset hRestκ) with ⟨X, hX, hXS, hHom⟩ | ⟨X, hX, hXS, hHom⟩
    · exact ⟨X, hX, hXS, fun s hs ↦ (mem_inter_iff.mp (hHom s hs)).1⟩
    · exact False.elim (hNoBlue ⟨X, subset_trans hX hRestκ, hXS,
        fun s hs ↦ (mem_inter_iff.mp (hHom s hs)).1⟩)
  obtain ⟨X, hX, hXS, hHom⟩ := hRed
  have hXA : X ⊆ A := fun x hx ↦ (mem_sdiff_iff.mp (hX x hx)).1
  obtain ⟨Y, hYX, hYS, hYU⟩ := hAC.thin_regular_block_small_union hκ hμ
    (hAC.hartogs_isRegular_of_omega_subset (subset_trans hωγ hγμSub)) hωμ hμκ hcμ
    hXA hXS hg fun x hx ↦ hSmall x (hXA x hx)
  refine ⟨Y, subset_trans hYX hX, (cardLE_of_subset (subset_trans hβγ hγμSub)).trans hYS.ge,
    ?_, hYU⟩
  intro s hs
  exact hHom s (subsetsOfCardinality_mono hYX s hs)

/-- Assemble cofinally large homogeneous blocks while avoiding forbidden sets of earlier blocks. -/
theorem exists_large_pair_homogeneous_of_singular_forbidden (hAC : HasChoice V)
    {κ R B A g : V} (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hg : g ∈ (℘ κ) ^ A) (hSmall : ∀ x ∈ A, g ‘ x <# κ)
    (hAvoid : ∀ x ∈ A, ∀ y ∈ A, y ∉ g ‘ x → insert x ({y} : V) ∈ R)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hc := cofinality_isCardinal hl
  have hωc := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hl)
  have hωκ : (ω : V) ∈ κ := by
    have : IsOrdinal (cofinality κ) := hc.1
    rcases IsOrdinal.subset_iff.mp hωc with he | hm
    · exact he.symm ▸ hSing
    · exact hκ.1.1.transitive _ hSing _ hm
  obtain ⟨c, hcFam, _, hcv, _, hcSup⟩ := hκ.exists_cofinal_cardinal_family
  let M := {H ∈ ℘ A ; subsetsOfCardinality H 2 ⊆ R ∧ ⋃ˢ (g “ H) <# κ}
  have hMA {H : V} (hH : H ∈ M) : H ⊆ A := mem_power_iff.mp (mem_sep_iff.mp hH).1
  have hMR {H : V} (hH : H ∈ M) : subsetsOfCardinality H 2 ⊆ R := (mem_sep_iff.mp hH).2.1
  have hMS {H : V} (hH : H ∈ M) : ⋃ˢ (g “ H) <# κ := (mem_sep_iff.mp hH).2.2
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ (℘ κ) ^ M, ∀ H ∈ M, q ‘ H = ⋃ˢ (g “ H) := by
    have hqDef : ℒₛₑₜ-function₁[V] (fun H : V ↦ ⋃ˢ (g “ H)) := by definability
    have hqMap : ∀ H ∈ M, ⋃ˢ (g “ H) ∈ ℘ κ := fun H _ ↦ mem_power_iff.mpr fun z hz ↦ by
      obtain ⟨D, hD, hzD⟩ := mem_sUnion_iff.mp hz
      obtain ⟨x, _, hxD⟩ := mem_image_iff.mp hD
      exact mem_power_iff.mp (mem_of_mem_functions hg hxD).2 z hzD
    exact ⟨graphOfDefinable M (℘ κ) (fun H ↦ ⋃ˢ (g “ H)) hqDef,
      graphOfDefinable_mem_function hqDef hqMap,
      fun H hH ↦ value_graphOfDefinable hqDef hqMap hH⟩
  let small := subsetsBelowCardinality M (cofinality κ)
  let D : V → V := fun W ↦ ⋃ˢ (q “ W)
  have hD (W : V) (hW : W ∈ small) : D W <# κ := by
    have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hc).mp hW
    have hi := hAC.range_cardLE (restrict_mem_function_of_subset hq hh.1)
    have hs : (q “ W) <# cofinality κ := ⟨hi.trans hh.2.1, fun h ↦ hh.2.2 (h.trans hi)⟩
    apply hAC.sUnion_cardLT_of_lt_cofinality hκ.1 hωκ hs
    intro E hE
    obtain ⟨H, hH, hHE⟩ := mem_image_iff.mp hE
    have he := value_eq_of_kpair_mem hq hHE
    rw [← he, hqv H (hh.1 _ hH)]
    exact hMS (hh.1 _ hH)
  obtain ⟨choose, hChoose, hChooseSpec⟩ := hAC.select_definable_relation
    ((cofinality κ) ×ˢ small) M
    (fun p H ↦ H ⊆ A \ D (kpair.π₂ p) ∧ (c ‘ (kpair.π₁ p)) ≤# H)
    (by unfold D; definability) fun p hp ↦ by
      obtain ⟨i, hi, W, hW, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨H, hH, hBound, hHom, hU⟩ := exists_large_small_forbidden_pair_block hAC hκ hSing
        hPart hA hSize hg hSmall hNoBlue (hD W hW) (hcv i hi)
      refine ⟨H, mem_sep_iff.mpr ⟨mem_power_iff.mpr fun x hx ↦
        (mem_sdiff_iff.mp (hH x hx)).1, hHom, hU⟩, ?_⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hH hBound
  have hHistory (i : V) (hi : i ∈ cofinality κ) (r : V) (hr : r ∈ M ^ i) : range r ∈ small := by
    have hle := hAC.range_cardLE hr
    have hiC := cardLE_of_subset (hc.1.transitive _ hi)
    exact (mem_subsetsBelowCardinality_iff_of_isCardinal hc).mpr
      ⟨range_subset_of_mem_function hr, hle.trans hiC, fun h ↦ hc.2 i hi ⟨hiC, h.trans hle⟩⟩
  let Step : V → V := fun r ↦ choose ‘ (⟨domain r, range r⟩ₖ)
  have hStepDef : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  obtain ⟨F, hF, hFRec⟩ := exists_bounded_ordinal_recursion Step hStepDef hc.1 fun i hi r hr ↦ by
    have hp : ⟨domain r, range r⟩ₖ ∈ ((cofinality κ) ×ˢ small) := by
      rw [domain_eq_of_mem_function hr]
      exact kpair_mem_iff.mpr ⟨hi, hHistory i hi r hr⟩
    exact range_subset_of_mem_function hChoose _ (value_mem_range hChoose hp)
  have hFM (i : V) (hi : i ∈ cofinality κ) : F ‘ i ∈ M :=
    range_subset_of_mem_function hF _ (value_mem_range hF hi)
  have hFS (i : V) (hi : i ∈ cofinality κ) :
      F ‘ i ⊆ A \ D (F “ i) ∧ (c ‘ i) ≤# (F ‘ i) := by
    obtain ⟨r, hr, hRange, hVal⟩ := hFRec i hi
    have hHist := hHistory i hi r hr
    have hp := kpair_mem_iff.mpr ⟨hi, hHist⟩
    have hh := hChooseSpec ⟨i, range r⟩ₖ hp
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hh
    have he : F ‘ i = choose ‘ (⟨i, range r⟩ₖ) := by
      rw [hVal]
      unfold Step
      rw [domain_eq_of_mem_function hr]
    rw [← he, hRange] at hh
    exact hh
  let U := ⋃ˢ range F
  have hUA : U ⊆ A := fun x hx ↦ by
    obtain ⟨H, hH, hxH⟩ := mem_sUnion_iff.mp hx
    exact hMA (range_subset_of_mem_function hF _ hH) _ hxH
  have hSizeU : U ≋ κ := by
    have hp := hAC.card_spec U
    have hSup : indexedCardinalSup c ⊆ card U := hcFam.sup_subset fun i hi ↦
      (cardLE_iff_subset_of_isCardinal (hcFam.2.2 i hi) hp.1).mp
        ((hFS i hi).2.trans ((cardLE_of_subset
          (subset_sUnion_of_mem (value_mem_range hF hi))).trans hp.2.ge))
    rw [hcSup] at hSup
    exact ⟨cardLE_of_subset (subset_trans hUA hA), (cardLE_of_subset hSup).trans hp.2.le⟩
  have hCross (i : V) (hi : i ∈ cofinality κ) (j : V) (hj : j ∈ cofinality κ) (hij : i ∈ j)
      (x : V) (hx : x ∈ F ‘ i) (y : V) (hy : y ∈ F ‘ j) : insert x ({y} : V) ∈ R := by
    apply hAvoid x (hMA (hFM i hi) _ hx) y (hMA (hFM j hj) _ hy)
    intro hyBad
    have hNot := (mem_sdiff_iff.mp ((hFS j hj).1 y hy)).2
    have hiPair : ⟨i, F ‘ i⟩ₖ ∈ F := by
      obtain ⟨_, _, hiz⟩ := exists_of_mem_function hF i hi
      exact (value_eq_of_kpair_mem hF hiz).symm ▸ hiz
    have hiImage : F ‘ i ∈ (F “ j) := mem_image_iff.mpr ⟨i, hij, hiPair⟩
    have hxPair : ⟨x, g ‘ x⟩ₖ ∈ g := by
      obtain ⟨_, _, hxz⟩ := exists_of_mem_function hg x (hMA (hFM i hi) _ hx)
      exact (value_eq_of_kpair_mem hg hxz).symm ▸ hxz
    have hyU : y ∈ ⋃ˢ (g “ (F ‘ i)) := mem_sUnion_iff.mpr
      ⟨g ‘ x, mem_image_iff.mpr ⟨x, hx, hxPair⟩, hyBad⟩
    have hqPair : ⟨F ‘ i, ⋃ˢ (g “ (F ‘ i))⟩ₖ ∈ q := by
      obtain ⟨z, _, hz⟩ := exists_of_mem_function hq (F ‘ i) (hFM i hi)
      have hzEq := (value_eq_of_kpair_mem hq hz).symm.trans (hqv _ (hFM i hi))
      exact hzEq ▸ hz
    exact hNot (mem_sUnion_iff.mpr ⟨⋃ˢ (g “ (F ‘ i)),
      mem_image_iff.mpr ⟨F ‘ i, hiImage, hqPair⟩, hyU⟩)
  refine ⟨U, hUA, hSizeU, fun p hp ↦ ?_⟩
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_subsetsOfCardinality_two_iff.mp hp
  obtain ⟨I, hI, hxI⟩ := mem_sUnion_iff.mp hx
  obtain ⟨J, hJ, hyJ⟩ := mem_sUnion_iff.mp hy
  obtain ⟨i, hiI⟩ := mem_range_iff.mp hI
  obtain ⟨j, hjJ⟩ := mem_range_iff.mp hJ
  have hi := (mem_of_mem_functions hF hiI).1
  have hj := (mem_of_mem_functions hF hjJ).1
  have hxFi : x ∈ F ‘ i := (value_eq_of_kpair_mem hF hiI).symm ▸ hxI
  have hyFj : y ∈ F ‘ j := (value_eq_of_kpair_mem hF hjJ).symm ▸ hyJ
  have : IsOrdinal i := hc.1.of_mem hi
  have : IsOrdinal j := hc.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact hCross i hi j hj hij x hxFi y hyFj
  · exact hMR (hFM j hj) _ (pair_mem_subsetsOfCardinality_two (he ▸ hxFi) hyFj hxy)
  · rw [unordered_pair_comm]
    exact hCross j hj i hi hji y hyFj x hxFi

/-- The sparse-neighborhood branch at a singular cardinal. -/
theorem exists_large_first_color_of_singular (hAC : HasChoice V) {κ R B A : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ)
    (hPart : IsTwoColorPairPartition κ R B) (hA : A ⊆ κ) (hSize : A ≋ κ)
    (hSmall : ∀ x ∈ A, forwardPairNeighbors B A x <# κ)
    (hNoBlue : ¬ ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B) :
    ∃ H, H ⊆ A ∧ H ≋ κ ∧ subsetsOfCardinality H 2 ⊆ R := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  let bad : V → V := fun x ↦ succ x ∪ forwardPairNeighbors B A x
  have hbad (x : V) (hx : x ∈ A) : bad x <# κ := by
    have hs := hl.succ_mem (hA _ hx)
    have hle := cardLE_of_subset (hκ.1.1.transitive _ hs)
    exact hAC.union_cardLT hκ.2.1 ⟨hle, fun h ↦ hκ.1.2 _ hs ⟨hle, h⟩⟩ (hSmall x hx)
  have hBadDef : ℒₛₑₜ-function₁[V] bad := by unfold bad; definability
  have hBadMap : ∀ x ∈ A, bad x ∈ ℘ κ := fun x hx ↦ mem_power_iff.mpr fun z hz ↦ by
    rcases mem_union_iff.mp hz with hz | hz
    · exact hκ.1.1.transitive _ (hl.succ_mem (hA _ hx)) _ hz
    · exact hA _ (mem_forwardPairNeighbors.mp hz).1
  let g := graphOfDefinable A (℘ κ) bad hBadDef
  have hg : g ∈ (℘ κ) ^ A := graphOfDefinable_mem_function hBadDef hBadMap
  have hv (x : V) (hx : x ∈ A) : g ‘ x = bad x := value_graphOfDefinable hBadDef hBadMap hx
  apply exists_large_pair_homogeneous_of_singular_forbidden hAC hκ hSing hPart hA hSize hg
    (fun x hx ↦ (hv x hx).symm ▸ hbad x hx) ?_ hNoBlue
  intro x hx y hy hNot
  rw [hv x hx] at hNot
  have hNotSucc : y ∉ succ x := fun h ↦ hNot (mem_union_iff.mpr (Or.inl h))
  have hxy : x ∈ y := by
    have : IsOrdinal x := hκ.1.1.of_mem (hA _ hx)
    have : IsOrdinal y := hκ.1.1.of_mem (hA _ hy)
    rcases IsOrdinal.mem_trichotomy (α := x) (β := y) with h | he | h
    · exact h
    · exact False.elim (hNotSucc (he ▸ mem_succ_self x))
    · exact False.elim (hNotSucc (mem_succ_iff.mpr (Or.inr h)))
  have hNotB : insert x ({y} : V) ∉ B := fun h ↦ hNot
    (mem_union_iff.mpr (Or.inr (mem_forwardPairNeighbors.mpr ⟨hy, hxy, h⟩)))
  have hPair := pair_mem_subsetsOfCardinality_two (hA _ hx) (hA _ hy)
    fun he ↦ mem_irrefl y (he ▸ hxy)
  rw [← hPart.1] at hPair
  exact (mem_union_iff.mp hPair).resolve_right hNotB

/-- The asymmetric pair partition relation `κ → (κ, ω)^2` at singular cardinals. -/
theorem HasChoice.asymmetric_pair_partition_of_singular (hAC : HasChoice V) {κ : V}
    (hκ : IsLimitCardinal κ) (hSing : cofinality κ ∈ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  intro R B hPart
  by_cases hBlue : ∃ H, H ⊆ κ ∧ H ≋ (ω : V) ∧ subsetsOfCardinality H 2 ⊆ B
  · exact Or.inr hBlue
  · rcases omega_homogeneous_or_small_forward_neighborhoods hAC κ B
      with h | ⟨A, hA, hSize, hSmall⟩
    · exact False.elim (hBlue h)
    · obtain ⟨H, hH, hHS, hHom⟩ :=
        exists_large_first_color_of_singular hAC hκ hSing hPart hA hSize hSmall hBlue
      exact Or.inl ⟨H, subset_trans hH hA, hHS, hHom⟩

/-! ### The Erdős–Dushnik–Miller theorem -/

/-- **Erdős–Dushnik–Miller theorem**: under explicit object-level choice, every infinite cardinal
satisfies `κ → (κ, ω)^2`. -/
theorem HasChoice.asymmetric_pair_partition (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    HasAsymmetricPairPartitionRelation κ κ (ω : V) := by
  by_cases hr : IsRegular κ
  · exact hAC.asymmetric_pair_partition_of_regular hκ hr hω
  · have hlim : IsLimitCardinal κ := by
      by_contra hn
      exact hr (hAC.regular_of_not_limitCardinal hκ hω hn)
    have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
    have hSing : cofinality κ ∈ κ := by
      have : IsOrdinal κ := hκ.1
      have : IsOrdinal (cofinality κ) := (cofinality_isCardinal hl).1
      rcases IsOrdinal.subset_iff.mp (cofinality_subset hl) with he | hm
      · exact False.elim (hr he)
      · exact hm
    exact hAC.asymmetric_pair_partition_of_singular hlim hSing

/-- Set formulation of Erdős–Dushnik–Miller: every infinite set satisfies `X → (X, ω)^2`. -/
theorem HasChoice.asymmetric_pair_partition_of_infinite (hAC : HasChoice V) {X : V}
    (hX : ¬ IsFinite X) : HasAsymmetricPairPartitionRelation X X (ω : V) := by
  have hp := hAC.card_spec X
  have hh :=
    (hAC.asymmetric_pair_partition hp.1 (hAC.omega_subset_card_of_infinite hX)).of_cardLE hp.2.le
  intro R B hPart
  rcases hh R B hPart with ⟨H, hH, hSize, hHom⟩ | hBlue
  · exact Or.inl ⟨H, hH, hSize.trans hp.2, hHom⟩
  · exact Or.inr hBlue

end FFL.FirstOrder.SetTheory
