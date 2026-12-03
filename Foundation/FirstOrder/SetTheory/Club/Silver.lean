module

public import Foundation.FirstOrder.SetTheory.Club.Splitting

/-!
# Almost-Disjoint Functions, Reduction of SCH to Countable Cofinality, and Silver's Theorem

This file proves the cardinal-arithmetic applications of clubs and stationary sets from Jech's
Chapter 8:

- bounds on almost-disjoint families of functions with stationary normal or successor bounds
  (`almostDisjoint_cardLE_of_normal_bounds`,
  `almostDisjoint_cardLE_successor_of_uniform_stationary_bounds`),
- normal cofinal cardinal sequences and closure clubs for small powers
  (`normal_sequence_small_powers_club`, `countableCofinalityBelow_stationary`,
  `IsLimitCardinal.exists_normal_cofinal_cardinal_sequence`),
- truncation coding and stationary local gimel transfer
  (`power_cofinality_cardEQ_successor_of_stationary_normal_sequence`,
  `gimel_eq_successor_of_stationary_normal_sequence`),
- the reduction of the Singular Cardinals Hypothesis to countable cofinality
  (`hasSCH_iff_countableCofinalitySCH`),
- **Silver's theorem**: if GCH holds below a singular cardinal `κ` of uncountable cofinality, then
  GCH holds at `κ` (`HasGCHBelow.two_power_cardEQ_successor`).

## References

- [Jec03, Chapter 8, Theorems 8.12–8.13]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Bounded function codes and small predecessor bounds -/

/-- Total functions on `μ` whose range lies in some ordinal strictly below `κ`. -/
noncomputable def boundedOrdinalFunctions (κ μ : V) : V :=
  ⋃ˢ range (smallerBasePowerFamily κ μ)

instance boundedOrdinalFunctions.definable : ℒₛₑₜ-function₂[V] boundedOrdinalFunctions := by
  unfold boundedOrdinalFunctions; definability

theorem mem_boundedOrdinalFunctions {κ μ g : V} (hκ : IsOrdinal κ) :
    g ∈ boundedOrdinalFunctions κ μ ↔ ∃ b ∈ κ, g ∈ b ^ μ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ
  refine ⟨fun hg ↦ ?_, fun ⟨b, hb, hg⟩ ↦ ?_⟩
  · obtain ⟨P, hP, hgP⟩ := mem_sUnion_iff.mp hg
    obtain ⟨b, hbP⟩ := mem_range_iff.mp hP
    have hb := (mem_of_mem_functions hf hbP).1
    have he := value_eq_of_kpair_mem hf hbP
    rw [smallerBasePowerFamily_value hκ hb] at he
    exact ⟨b, hb, he.symm ▸ hgP⟩
  · have hP := value_mem_range hf hb
    rw [smallerBasePowerFamily_value hκ hb] at hP
    exact mem_sUnion_iff.mpr ⟨b ^ μ, hP, hg⟩

theorem HasChoice.boundedOrdinalFunctions_cardLE (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hs : SmallBasePowers κ μ) :
    boundedOrdinalFunctions κ μ ≤# κ := by
  refine hAC.sUnion_cardLE_of_bound hκ hωκ
    (hAC.range_cardLE (smallerBasePowerFamily_mem hκ.1)) fun P hP ↦ ?_
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  obtain ⟨b, hbP⟩ := mem_range_iff.mp hP
  have hb := (mem_of_mem_functions hf hbP).1
  have he := value_eq_of_kpair_mem hf hbP
  rw [smallerBasePowerFamily_value hκ.1 hb] at he
  rw [← he]
  have ho := hκ.1.of_mem hb
  exact ((card_cardEQ_of_isOrdinal ho).ge.function_base μ).trans
    (hs (card b) (card_mem_of_mem_of_isCardinal hκ ho hb) (card_isCardinal_of_isOrdinal ho)).1

/-- A bounded partial assignment extends by zero to a bounded total function. -/
theorem exists_bounded_extension {f S μ κ b : V} (hκ : IsLimitOrdinal κ)
    (hS : S ⊆ μ) (hb : b ∈ κ) (hval : ∀ i ∈ S, f ‘ i ∈ b) :
    ∃ g ∈ boundedOrdinalFunctions κ μ, ∀ i ∈ S, g ‘ i = f ‘ i := by
  classical
  have : IsOrdinal b := hκ.isOrdinal.of_mem hb
  have h0 : (0 : V) ∈ succ b := by
    rcases IsOrdinal.mem_trichotomy (0 : V) b with hm | he | hm
    · exact mem_succ_iff.mpr (Or.inr hm)
    · exact mem_succ_iff.mpr (Or.inl he)
    · simp [zero_def] at hm
  let g := sep (μ ×ˢ succ b) (fun p ↦
    (kpair.π₁ p ∈ S ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (kpair.π₁ p ∉ S ∧ kpair.π₂ p = 0)) (by definability)
  have hspec (i y : V) : ⟨i, y⟩ₖ ∈ g ↔ i ∈ μ ∧ y ∈ succ b ∧
      ((i ∈ S ∧ y = f ‘ i) ∨ (i ∉ S ∧ y = 0)) := by simp [g, and_assoc]
  have hf : g ∈ (succ b) ^ μ := mem_function.intro sep_subset fun i hi ↦ by
    by_cases hiS : i ∈ S
    · exact ⟨f ‘ i,
        (hspec _ _).mpr ⟨hi, mem_succ_iff.mpr (Or.inr (hval i hiS)), Or.inl ⟨hiS, rfl⟩⟩,
        fun _ hy ↦ ((hspec _ _).mp hy).2.2.elim And.right fun h ↦ (h.1 hiS).elim⟩
    · exact ⟨0, (hspec _ _).mpr ⟨hi, h0, Or.inr ⟨hiS, rfl⟩⟩,
        fun _ hy ↦ ((hspec _ _).mp hy).2.2.elim (fun h ↦ (hiS h.1).elim) And.right⟩
  exact ⟨g, (mem_boundedOrdinalFunctions hκ.isOrdinal).mpr ⟨succ b, hκ.succ_mem hb, hf⟩,
    fun i hi ↦ value_eq_of_kpair_mem hf ((hspec _ _).mpr
      ⟨hS i hi, mem_succ_iff.mpr (Or.inr (hval i hi)), Or.inl ⟨hi, rfl⟩⟩)⟩

/-- `R`-predecessors of `x` within `X`. -/
noncomputable def predecessorsWithin (R X x : V) : V :=
  sep X (fun y ↦ ⟨y, x⟩ₖ ∈ R) (by definability)

@[simp] theorem mem_predecessorsWithin {R X x y : V} :
    y ∈ predecessorsWithin R X x ↔ y ∈ X ∧ ⟨y, x⟩ₖ ∈ R := mem_sep_iff

instance predecessorsWithin.definable : ℒₛₑₜ-function₃[V] predecessorsWithin := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A R X x ↦
      ∀ y, y ∈ A ↔ y ∈ X ∧ ⟨y, x⟩ₖ ∈ R) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = predecessorsWithin (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_predecessorsWithin]

/-- A total comparison on `X` with at most `κ` predecessors at each point has `|X| ≤ κ⁺`. -/
theorem HasChoice.cardLE_hartogs_of_small_predecessors (hAC : HasChoice V)
    {R X κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (ht : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ⟨x, y⟩ₖ ∈ R ∨ ⟨y, x⟩ₖ ∈ R)
    (hp : ∀ x ∈ X, predecessorsWithin R X x ≤# κ) : X ≤# hartogs κ := by
  by_contra hn
  let θ := hartogs κ
  have hθ := hartogs_isCardinal κ
  have hκθ : κ ⊆ θ := hθ.1.transitive _ (self_mem_hartogs_of_isOrdinal hκ.1)
  have hωθ := subset_trans hωκ hκθ
  have hθX : θ ≤# X := by
    have : IsOrdinal θ := hθ.1
    have : IsOrdinal (card X) := (hAC.card_spec X).1.1
    rcases IsOrdinal.subset_or_supset θ (card X) with h | h
    · exact (cardLE_of_subset h).trans (hAC.card_spec X).2.le
    · exact (hn ((hAC.card_spec X).2.ge.trans (cardLE_of_subset h))).elim
  obtain ⟨e, he, hinj⟩ := hθX
  let B := range e
  have hB : B ⊆ X := range_subset_of_mem_function he
  have hθB : θ ≋ B := CardEQ.of_bijective ⟨mem_function_range_of_mem_function he, hinj, rfl⟩
  have hDef : ℒₛₑₜ-function₁[V] (predecessorsWithin R X) := by definability
  have hMap : ∀ x ∈ B, predecessorsWithin R X x ∈ ℘ X := fun _ _ ↦ mem_power_iff.mpr sep_subset
  let q := graphOfDefinable B (℘ X) (predecessorsWithin R X) hDef
  have hq : q ∈ (℘ X) ^ B := graphOfDefinable_mem_function hDef hMap
  have hv (x : V) (hx : x ∈ B) : q ‘ x = predecessorsWithin R X x :=
    value_graphOfDefinable hDef hMap hx
  have hu : ⋃ˢ range q ≤# θ := hAC.sUnion_cardLE_of_bound hθ hωθ
    ((hAC.range_cardLE hq).trans hθB.ge) fun A hA ↦ by
      obtain ⟨x, hxA⟩ := mem_range_iff.mp hA
      have hx := (mem_of_mem_functions hq hxA).1
      have heq := value_eq_of_kpair_mem hq hxA
      rw [hv x hx] at heq
      exact heq ▸ (hp x (hB x hx)).trans (cardLE_of_subset hκθ)
  have hall : B ∪ ⋃ˢ range q ≤# θ := hAC.union_cardLE_of_bound hθ hωθ hθB.ge hu
  have hex : ∃ x ∈ X, x ∉ B ∪ ⋃ˢ range q := by
    by_contra hh
    push Not at hh
    exact hn ((cardLE_of_subset hh).trans hall)
  obtain ⟨x, hx, hxout⟩ := hex
  have hBP : B ⊆ predecessorsWithin R X x := fun y hy ↦ by
    have hne : y ≠ x := fun heq ↦ hxout (mem_union_iff.mpr (Or.inl (heq ▸ hy)))
    refine mem_predecessorsWithin.mpr ⟨hB y hy, ?_⟩
    rcases ht y (hB y hy) x hx hne with h | h
    · exact h
    · exact (hxout (mem_union_iff.mpr (Or.inr (mem_sUnion_iff.mpr
        ⟨q ‘ y, value_mem_range hq hy, (hv y hy).symm ▸ mem_predecessorsWithin.mpr ⟨hx, h⟩⟩)))).elim
  exact hartogs_not_cardLE κ (hθB.le.trans ((cardLE_of_subset hBP).trans (hp x hx)))

/-! ### Almost-disjoint functions, compression, and stationary ultrafilter order -/

/-- Two functions on `α` are almost disjoint if they disagree strictly above some `β ∈ α`. -/
def AreAlmostDisjointOn (f g α : V) : Prop :=
  IsOrdinal α ∧ f ∈ (range f) ^ α ∧ g ∈ (range g) ^ α ∧
    ∃ β ∈ α, ∀ i ∈ α, β ∈ i → f ‘ i ≠ g ‘ i

/-- A family of functions on `α` whose distinct members are pairwise almost disjoint. -/
def IsAlmostDisjointFamilyOn (F α : V) : Prop :=
  IsOrdinal α ∧ (∀ f ∈ F, f ∈ (range f) ^ α) ∧
    ∀ f ∈ F, ∀ g ∈ F, f ≠ g → AreAlmostDisjointOn f g α

instance AreAlmostDisjointOn.definable : ℒₛₑₜ-relation₃[V] AreAlmostDisjointOn := by
  unfold AreAlmostDisjointOn; definability

instance IsAlmostDisjointFamilyOn.definable : ℒₛₑₜ-relation[V] IsAlmostDisjointFamilyOn := by
  unfold IsAlmostDisjointFamilyOn; definability

theorem AreAlmostDisjointOn.symm {f g α : V} (h : AreAlmostDisjointOn f g α) :
    AreAlmostDisjointOn g f α := by
  obtain ⟨ho, hf, hg, β, hβ, hh⟩ := h
  exact ⟨ho, hg, hf, β, hβ, fun i hi hβi he ↦ hh i hi hβi he.symm⟩

theorem AreAlmostDisjointOn.not_agree_on_unbounded {f g S α : V}
    (h : AreAlmostDisjointOn f g α) (hS : IsUnboundedInOrdinal S α) :
    ¬ ∀ i ∈ S, f ‘ i = g ‘ i := fun he ↦ by
  obtain ⟨β, hβ, hh⟩ := h.2.2.2
  obtain ⟨i, hi, hβi⟩ := mem_sUnion_iff.mp (hS.2.2.symm ▸ hβ)
  exact hh i (hS.2.1 i hi) hβi (he i hi)

/-- Stationary domination by a normal sequence yields a stationary uniformly bounded subset. -/
theorem stationarily_bounded_of_normal_domination (hAC : HasChoice V)
    {f c S μ κ : V} (hμ : IsCardinal μ) (hreg : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hS : IsStationaryInOrdinal S μ)
    (hdom : ∀ i ∈ S, f ‘ i ∈ c ‘ i) :
    ∃ T, IsStationaryInOrdinal T μ ∧ T ⊆ S ∧ ∃ b ∈ κ, ∀ i ∈ T, f ‘ i ∈ b := by
  let T := S ∩ limitOrdinalsBelow μ
  have hT : IsStationaryInOrdinal T μ := hS.inter_club
    (limitOrdinalsBelow_club hμ hω) hμ hreg hω
  obtain ⟨r, hr, hrel⟩ := hAC.select_definable_relation T μ
    (fun i j ↦ j ∈ i ∧ f ‘ i ∈ c ‘ j) (by definability) fun i hi ↦ by
      obtain ⟨hiS, hiL⟩ := mem_inter_iff.mp hi
      obtain ⟨hiμ, hiLim⟩ := mem_limitOrdinalsBelow.mp hiL
      have hb := hdom i hiS
      rw [hc.2.2.2 i hiμ hiLim] at hb
      obtain ⟨y, hy, hfy⟩ := mem_sUnion_iff.mp hb
      obtain ⟨j, hji, hjy⟩ := mem_image_iff.mp hy
      exact ⟨j, hμ.1.transitive i hiμ j hji, hji,
        (value_eq_of_kpair_mem hc.2.2.1.1 hjy).symm ▸ hfy⟩
  obtain ⟨j, hj, U, hUT, hU, he⟩ := pressingDown hAC hμ hreg hω hT
    ⟨hr, fun i hi ↦ (hrel i hi).1⟩
  refine ⟨U, hU, fun i hi ↦ (mem_inter_iff.mp (hUT i hi)).1,
    c ‘ j, range_subset_of_mem_function hc.2.2.1.1 _ (value_mem_range hc.2.2.1.1 hj),
    fun i hi ↦ ?_⟩
  have hh := (hrel i (hUT i hi)).2
  rwa [he i hi] at hh

/-- `f` is bounded on some stationary set `S ⊆ μ` by some normal cofinal sequence into `κ`. -/
def HasStationaryNormalBound (f μ κ : V) : Prop :=
  ∃ c S, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
    IsStationaryInOrdinal S μ ∧ ∀ i ∈ S, f ‘ i ∈ c ‘ i

instance HasStationaryNormalBound.definable : ℒₛₑₜ-relation₃[V] HasStationaryNormalBound := by
  unfold HasStationaryNormalBound; definability

/-- Counting lemma for almost-disjoint families with bounded stationary restrictions. -/
theorem almostDisjoint_cardLE_of_stationarily_bounded (hAC : HasChoice V)
    {F κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hb : ∀ f ∈ F, ∃ T, IsStationaryInOrdinal T μ ∧ ∃ b ∈ κ, ∀ i ∈ T, f ‘ i ∈ b) :
    F ≤# κ := by
  let W := (℘ μ) ×ˢ boundedOrdinalFunctions κ μ
  obtain ⟨q, hq, hrel⟩ := hAC.select_definable_relation F W
    (fun f p ↦ IsStationaryInOrdinal (kpair.π₁ p) μ ∧
      ∀ i ∈ kpair.π₁ p, (kpair.π₂ p) ‘ i = f ‘ i) (by definability) fun f hf ↦ by
      obtain ⟨T, hT, b, hbκ, hfT⟩ := hb f hf
      obtain ⟨g, hg, he⟩ := exists_bounded_extension
        (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ) hT.2.1 hbκ hfT
      exact ⟨⟨T, g⟩ₖ, kpair_mem_iff.mpr ⟨mem_power_iff.mpr hT.2.1, hg⟩, by
        simpa using And.intro hT he⟩
  have hinj : Injective q := fun f g _ hfp hgp ↦ by
    have hf := (mem_of_mem_functions hq hfp).1
    have hg := (mem_of_mem_functions hq hgp).1
    have hrF := hrel f hf
    have hrG := hrel g hg
    rw [value_eq_of_kpair_mem hq hfp] at hrF
    rw [value_eq_of_kpair_mem hq hgp] at hrG
    by_contra hne
    obtain ⟨β, hβ, hdiff⟩ := (hF.2.2 f hf g hg hne).2.2.2
    obtain ⟨i, hi, hβi⟩ := hrF.1.exists_above hμ hωμ hβ
    exact hdiff i (hrF.1.2.1 i hi) hβi ((hrF.2 i hi).symm.trans (hrG.2 i hi))
  have hp : ℘ μ ≤# κ := (two_pow_cardEQ_power μ).ge.trans
    (hs 2 (hωκ _ two_mem_ω) (isCardinal_of_mem_ω two_mem_ω)).1
  exact (show F ≤# W from ⟨q, hq, hinj⟩).trans
    ((hp.prod (hAC.boundedOrdinalFunctions_cardLE hκ hωκ hs)).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).le)

theorem almostDisjoint_cardLE_of_normal_bounds (hAC : HasChoice V)
    {F κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hb : ∀ f ∈ F, HasStationaryNormalBound f μ κ) : F ≤# κ :=
  almostDisjoint_cardLE_of_stationarily_bounded hAC hκ hωκ hμ hωμ hs hF fun f hf ↦ by
    obtain ⟨c, S, hc, _, hS, hdom⟩ := hb f hf
    obtain ⟨T, hT, _, b, hbκ, hbT⟩ :=
      stationarily_bounded_of_normal_domination hAC hμ hreg hωμ hc hS hdom
    exact ⟨T, hT, b, hbκ, hbT⟩

theorem almostDisjoint_cardLE_of_cofinality_bounds (hAC : HasChoice V)
    {F κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ) (hs : SmallBasePowers κ (cofinality κ))
    (hF : IsAlmostDisjointFamilyOn F (cofinality κ))
    (hb : ∀ f ∈ F, HasStationaryNormalBound f (cofinality κ) κ) : F ≤# κ :=
  let hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  almostDisjoint_cardLE_of_normal_bounds hAC hκ hωκ
    (cofinality_isCardinal hlim) (cofinality_isRegular hlim) hωcf hs hF hb

theorem kpair_self_not_mem_ordinal {κ x : V} (hκ : IsOrdinal κ) : ⟨κ, x⟩ₖ ∉ κ := fun h ↦ by
  have h1 : ({κ} : V) ∈ ⟨κ, x⟩ₖ := by simp [kpair]
  have h2 : κ ∈ ({κ} : V) := by simp
  exact mem_irrefl κ (hκ.transitive _ (hκ.transitive _ h _ h1) _ h2)

/-- Compress values in `f(i)`, tagging all others with `κ` to keep coordinatewise injectivity. -/
noncomputable def compressedValue (κ S f E p : V) : V := by
  classical
  exact if kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)
    then (E ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p) else ⟨κ, kpair.π₂ p⟩ₖ

instance compressedValue_definable (κ S f E : V) :
    ℒₛₑₜ-function₁[V] (compressedValue κ S f E) := by
  have hd : ℒₛₑₜ-relation[V] (fun y p ↦
    ((kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)) ∧ y = (E ‘ (kpair.π₁ p)) ‘ (kpair.π₂ p)) ∨
    (¬ (kpair.π₁ p ∈ S ∧ kpair.π₂ p ∈ f ‘ (kpair.π₁ p)) ∧ y = ⟨κ, kpair.π₂ p⟩ₖ)) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = compressedValue κ S f E (v 1) ↔ _
  unfold compressedValue
  split_ifs <;> simp_all

theorem compressedValue_injective {κ S f E i x y : V} (hκ : IsOrdinal κ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (he : compressedValue κ S f E ⟨i, x⟩ₖ = compressedValue κ S f E ⟨i, y⟩ₖ) : x = y := by
  classical
  simp only [compressedValue, kpair.π₁_kpair, kpair.π₂_kpair] at he
  split_ifs at he with hx hy hy
  · exact function_injective_value (hE i hx.1).1 (hE i hx.1).2 hx.2 hy.2 he
  · exact (kpair_self_not_mem_ordinal hκ (he ▸
      range_subset_of_mem_function (hE i hx.1).1 _ (value_mem_range (hE i hx.1).1 hx.2))).elim
  · exact (kpair_self_not_mem_ordinal hκ (he.symm ▸
      range_subset_of_mem_function (hE i hy.1).1 _ (value_mem_range (hE i hy.1).1 hy.2))).elim
  · exact (kpair_inj he).2

noncomputable def compressedGraph (κ S f E μ g : V) : V :=
  repl (fun i ↦ ⟨i, compressedValue κ S f E ⟨i, g ‘ i⟩ₖ⟩ₖ) (by definability) μ

theorem kpair_mem_compressedGraph {κ S f E μ g i y : V} :
    ⟨i, y⟩ₖ ∈ compressedGraph κ S f E μ g ↔
      i ∈ μ ∧ y = compressedValue κ S f E ⟨i, g ‘ i⟩ₖ := by
  simp only [compressedGraph, repl_spec]
  refine ⟨fun ⟨j, hj, he⟩ ↦ ?_, fun ⟨hi, hy⟩ ↦ ⟨i, hi, hy ▸ rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := kpair_inj he
  exact ⟨hj, rfl⟩

instance compressedGraph_definable (κ S f E μ : V) :
    ℒₛₑₜ-function₁[V] (compressedGraph κ S f E μ) := by
  have hd : ℒₛₑₜ-relation[V] (fun A g ↦ ∀ p, p ∈ A ↔
      ∃ i ∈ μ, p = ⟨i, compressedValue κ S f E ⟨i, g ‘ i⟩ₖ⟩ₖ) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = compressedGraph κ S f E μ (v 1) ↔ _
  simp only [mem_ext_iff, compressedGraph, repl_spec]

theorem compressedGraph_mem (κ S f E μ g : V) :
    compressedGraph κ S f E μ g ∈ (range (compressedGraph κ S f E μ g)) ^ μ :=
  mem_function.intro
    (fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := (repl_spec _).mp hp
      exact kpair_mem_iff.mpr ⟨hi, mem_range_iff.mpr ⟨i, hp⟩⟩)
    (fun i hi ↦ ⟨_, kpair_mem_compressedGraph.mpr ⟨hi, rfl⟩,
      fun _ hy ↦ (kpair_mem_compressedGraph.mp hy).2⟩)

theorem compressedGraph_value {κ S f E μ g i : V} (hi : i ∈ μ) :
    (compressedGraph κ S f E μ g) ‘ i = compressedValue κ S f E ⟨i, g ‘ i⟩ₖ :=
  value_eq_of_kpair_mem (compressedGraph_mem _ _ _ _ _ _) (kpair_mem_compressedGraph.mpr ⟨hi, rfl⟩)

theorem compressedGraph_almostDisjoint {κ S f E μ g h : V}
    (hκ : IsOrdinal κ) (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (had : AreAlmostDisjointOn g h μ) :
    AreAlmostDisjointOn (compressedGraph κ S f E μ g) (compressedGraph κ S f E μ h) μ := by
  obtain ⟨β, hβ, hh⟩ := had.2.2.2
  refine ⟨had.1, compressedGraph_mem _ _ _ _ _ _, compressedGraph_mem _ _ _ _ _ _, β, hβ,
    fun i hi hβi he ↦ ?_⟩
  rw [compressedGraph_value hi, compressedGraph_value hi] at he
  exact hh i hi hβi (compressedValue_injective hκ hE he)

theorem compressedGraph_ne {κ S f E μ g h : V}
    (hκ : IsOrdinal κ) (hμ : IsLimitOrdinal μ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i))
    (had : AreAlmostDisjointOn g h μ) :
    compressedGraph κ S f E μ g ≠ compressedGraph κ S f E μ h := fun he ↦ by
  obtain ⟨β, hβ, hh⟩ := (compressedGraph_almostDisjoint hκ hE had).2.2.2
  exact hh (succ β) (hμ.succ_mem hβ) (mem_succ_self β) (by rw [he])

/-- Uniformly choose injections for all coordinates of one successor-bounded function. -/
theorem exists_coordinate_compressions (hAC : HasChoice V) {κ S f c μ : V}
    (hκ : IsOrdinal κ) (hS : S ⊆ μ) (hf : f ∈ (range f) ^ μ)
    (hc : c ∈ κ ^ μ) (hb : ∀ i ∈ S, f ‘ i ∈ hartogs (c ‘ i)) :
    ∃ E, ∀ i ∈ S, E ‘ i ∈ (c ‘ i) ^ (f ‘ i) ∧ Injective (E ‘ i) := by
  obtain ⟨E, _, he⟩ := hAC.select_definable_relation S (℘ ((⋃ˢ range f) ×ˢ κ))
    (fun i e ↦ e ∈ (c ‘ i) ^ (f ‘ i) ∧ Injective e) (by definability) fun i hi ↦ by
      obtain ⟨e, he, hinj⟩ := cardLE_of_mem_hartogs (hb i hi)
      have hcκ := range_subset_of_mem_function hc _ (value_mem_range hc (hS i hi))
      exact ⟨e, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function he)
        (prod_subset_prod_of_subset (subset_sUnion_of_mem (value_mem_range hf (hS i hi)))
          (hκ.transitive _ hcκ))), he, hinj⟩
  exact ⟨E, he⟩

/-- Internal replacement of an almost-disjoint family by its injective compression. -/
theorem exists_compressed_family {κ S f E μ F : V} (hκ : IsOrdinal κ)
    (hμ : IsLimitOrdinal μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hE : ∀ i ∈ S, E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i)) :
    ∃ q, q ∈ (range q) ^ F ∧ Injective q ∧ IsAlmostDisjointFamilyOn (range q) μ ∧
      ∀ g ∈ F, q ‘ g = compressedGraph κ S f E μ g := by
  have hDef : ℒₛₑₜ-function₁[V] (fun g ↦ ⟨g, compressedGraph κ S f E μ g⟩ₖ) := by definability
  let q := repl (fun g ↦ ⟨g, compressedGraph κ S f E μ g⟩ₖ) hDef F
  have hq : q ∈ (range q) ^ F := mem_function.intro
    (fun p hp ↦ by
      obtain ⟨g, hg, rfl⟩ := (repl_spec hDef).mp hp
      exact kpair_mem_iff.mpr ⟨hg, mem_range_iff.mpr ⟨g, hp⟩⟩)
    (fun g hg ↦ ⟨compressedGraph κ S f E μ g, (repl_spec hDef).mpr ⟨g, hg, rfl⟩,
      fun _ hw ↦ by
        obtain ⟨_, _, hEq⟩ := (repl_spec hDef).mp hw
        obtain ⟨rfl, rfl⟩ := kpair_inj hEq; rfl⟩)
  have hv (g : V) (hg : g ∈ F) : q ‘ g = compressedGraph κ S f E μ g :=
    value_eq_of_kpair_mem hq ((repl_spec hDef).mpr ⟨g, hg, rfl⟩)
  have hinj : Injective q := fun g h _ hgp hhp ↦ by
    have hg := (mem_of_mem_functions hq hgp).1
    have hh := (mem_of_mem_functions hq hhp).1
    by_contra hne
    exact compressedGraph_ne hκ hμ hE (hF.2.2 g hg h hh hne)
      ((hv g hg).symm.trans ((value_eq_of_kpair_mem hq hgp).trans
        ((value_eq_of_kpair_mem hq hhp).symm.trans (hv h hh))))
  have hpre (a : V) (ha : a ∈ range q) : ∃ g ∈ F, a = compressedGraph κ S f E μ g := by
    obtain ⟨g, hga⟩ := mem_range_iff.mp ha
    have hg := (mem_of_mem_functions hq hga).1
    exact ⟨g, hg, (value_eq_of_kpair_mem hq hga).symm.trans (hv g hg)⟩
  refine ⟨q, hq, hinj, ⟨hμ.isOrdinal, fun a ha ↦ ?_, fun a ha b hb hab ↦ ?_⟩, hv⟩
  · obtain ⟨g, _, rfl⟩ := hpre a ha
    exact compressedGraph_mem _ _ _ _ _ _
  · obtain ⟨g, hg, rfl⟩ := hpre a ha
    obtain ⟨h, hh, rfl⟩ := hpre b hb
    exact compressedGraph_almostDisjoint hκ hE (hF.2.2 g hg h hh fun he ↦ hab (he ▸ rfl))

theorem exists_stationary_ultrafilter (hAC : HasChoice V) {S μ : V}
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hS : IsStationaryInOrdinal S μ) :
    ∃ U, IsUltrafilterOn U μ ∧ clubFilter μ ⊆ U ∧ S ∈ U ∧
      ∀ A ∈ U, IsStationaryInOrdinal A μ := by
  have hF := clubFilter_isFilter hμ hreg hω
  have hn : μ \ S ∉ clubFilter μ := fun h ↦ by
    obtain ⟨_, C, hC, hSub⟩ := mem_clubFilter.mp h
    obtain ⟨i, hi⟩ := hS.2.2 C hC
    obtain ⟨hiS, hiC⟩ := mem_inter_iff.mp hi
    exact (mem_sdiff_iff.mp (hSub i hiC)).2 hiS
  obtain ⟨U, hU, hSub⟩ := hAC.exists_ultrafilter_of_finiteIntersectionProperty
    ⟨ω, hω⟩ (S := insert S (clubFilter μ))
    (fun A hA ↦ (mem_insert.mp hA).elim (fun he ↦ he ▸ hS.2.1) (hF.subset_space A))
    (hF.insert_hasFiniteIntersectionProperty hn)
  have hClub : clubFilter μ ⊆ U := fun A hA ↦ hSub A (mem_insert.mpr (Or.inr hA))
  exact ⟨U, hU, hClub, hSub S (mem_insert.mpr (Or.inl rfl)), fun A hA ↦
    ⟨hμ.1, hU.1.subset_space A hA, fun C hC ↦
      hU.1.member_nonempty (hU.1.inter_mem A hA C (hClub C hC.mem_clubFilter))⟩⟩

/-- Set of coordinates `i ∈ S` where `f(i) ∈ g(i)`. -/
noncomputable def ordinalComparisonSet (f g S : V) : V :=
  sep S (fun i ↦ f ‘ i ∈ g ‘ i) (by definability)

@[simp] theorem mem_ordinalComparisonSet {f g S i : V} :
    i ∈ ordinalComparisonSet f g S ↔ i ∈ S ∧ f ‘ i ∈ g ‘ i := mem_sep_iff

instance ordinalComparisonSet.definable : ℒₛₑₜ-function₃[V] ordinalComparisonSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f g S ↦
      ∀ i, i ∈ A ↔ i ∈ S ∧ f ‘ i ∈ g ‘ i) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = ordinalComparisonSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_ordinalComparisonSet]

theorem ordinalComparisonSet_irrefl {U S μ f : V} (hU : IsFilterOn U μ) :
    ordinalComparisonSet f f S ∉ U := by
  have he : ordinalComparisonSet f f S = ∅ := mem_ext fun i ↦ by
    simp only [mem_ordinalComparisonSet, not_mem_empty, iff_false]
    exact fun h ↦ mem_irrefl (f ‘ i) h.2
  exact he.symm ▸ hU.empty_not_mem

theorem ordinalComparisonSet_trans {U S μ f g h : V} (hU : IsFilterOn U μ)
    (hS : S ⊆ μ) (hh : ∀ i ∈ S, IsOrdinal (h ‘ i))
    (hfg : ordinalComparisonSet f g S ∈ U) (hgh : ordinalComparisonSet g h S ∈ U) :
    ordinalComparisonSet f h S ∈ U :=
  hU.upward _ (hU.inter_mem _ hfg _ hgh) _
    (fun i hi ↦ by
      obtain ⟨hi1, hi2⟩ := mem_inter_iff.mp hi
      obtain ⟨hiS, hfi⟩ := mem_ordinalComparisonSet.mp hi1
      exact mem_ordinalComparisonSet.mpr ⟨hiS,
        (hh i hiS).transitive _ (mem_ordinalComparisonSet.mp hi2).2 _ hfi⟩)
    fun i hi ↦ hS i (mem_ordinalComparisonSet.mp hi).1

theorem ordinalComparisonSet_total {U S μ f g : V} (hU : IsUltrafilterOn U μ)
    (ht : ContainsFinalSegments U μ) (hS : S ∈ U)
    (hf : ∀ i ∈ S, IsOrdinal (f ‘ i)) (hg : ∀ i ∈ S, IsOrdinal (g ‘ i))
    (had : AreAlmostDisjointOn f g μ) :
    ordinalComparisonSet f g S ∈ U ∨ ordinalComparisonSet g f S ∈ U := by
  rcases hU.2 (ordinalComparisonSet f g S)
    (fun i hi ↦ hU.1.subset_space S hS i (mem_ordinalComparisonSet.mp hi).1) with h | h
  · exact Or.inl h
  · right
    obtain ⟨β, hβ, hdiff⟩ := had.2.2.2
    refine hU.1.upward _ (hU.1.inter_mem _ (hU.1.inter_mem S hS _ (ht β hβ)) _ h) _ (fun i hi ↦ ?_)
      fun i hi ↦ hU.1.subset_space S hS i (mem_ordinalComparisonSet.mp hi).1
    obtain ⟨hi1, hi2⟩ := mem_inter_iff.mp hi
    obtain ⟨hiS, hiTail⟩ := mem_inter_iff.mp hi1
    obtain ⟨hiμ, hiβ⟩ := mem_sdiff_iff.mp hiTail
    have hβi := (ordinal_not_mem_succ_iff (had.1.of_mem hiμ) (had.1.of_mem hβ)).mp hiβ
    have : IsOrdinal (f ‘ i) := hf i hiS
    have : IsOrdinal (g ‘ i) := hg i hiS
    refine mem_ordinalComparisonSet.mpr ⟨hiS, ?_⟩
    rcases IsOrdinal.mem_trichotomy (f ‘ i) (g ‘ i) with hh | hh | hh
    · exact ((mem_sdiff_iff.mp hi2).2 (mem_ordinalComparisonSet.mpr ⟨hiS, hh⟩)).elim
    · exact (hdiff i hiμ hβi hh).elim
    · exact hh

/-- `f` is bounded on a fixed stationary set `S ⊆ μ` by `hartogs (c ‘ i)` for some normal cofinal
sequence `c : μ → κ`. -/
def HasSuccessorNormalBoundOn (f S μ κ : V) : Prop :=
  ∃ c, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
    ∀ i ∈ S, f ‘ i ∈ hartogs (c ‘ i)

instance HasSuccessorNormalBoundOn.definable :
    ℒₛₑₜ-relation₄[V] HasSuccessorNormalBoundOn := by
  unfold HasSuccessorNormalBoundOn; definability

theorem almostDisjoint_cardLE_successor_of_uniform_stationary_bounds (hAC : HasChoice V)
    {F S κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hs : SmallBasePowers κ μ) (hF : IsAlmostDisjointFamilyOn F μ)
    (hS : IsStationaryInOrdinal S μ) (hb : ∀ f ∈ F, HasSuccessorNormalBoundOn f S μ κ) :
    F ≤# hartogs κ := by
  obtain ⟨U, hU, hClub, hSU, hStat⟩ := exists_stationary_ultrafilter hAC hμ hreg hωμ hS
  have ht : ContainsFinalSegments U μ := fun i hi ↦
    hClub _ (clubFilter_containsFinalSegments hμ hωμ i hi)
  have hOrd (f : V) (hf : f ∈ F) (i : V) (hi : i ∈ S) : IsOrdinal (f ‘ i) := by
    obtain ⟨c, _, _, hc⟩ := hb f hf
    exact (hartogs_isOrdinal _).of_mem (hc i hi)
  let R := sep (F ×ˢ F) (fun p ↦
    ordinalComparisonSet (kpair.π₁ p) (kpair.π₂ p) S ∈ U) (by definability)
  have hR (g f : V) : ⟨g, f⟩ₖ ∈ R ↔ g ∈ F ∧ f ∈ F ∧ ordinalComparisonSet g f S ∈ U := by
    simp [R, and_assoc]
  refine hAC.cardLE_hartogs_of_small_predecessors hκ hωκ (R := R) (fun g hg f hf hne ↦
    (ordinalComparisonSet_total hU ht hSU (hOrd g hg) (hOrd f hf)
      (hF.2.2 g hg f hf hne)).elim
      (fun h ↦ Or.inl ((hR g f).mpr ⟨hg, hf, h⟩))
      (fun h ↦ Or.inr ((hR f g).mpr ⟨hf, hg, h⟩))) fun f hf ↦ ?_
  obtain ⟨c, hc, hcof, hbound⟩ := hb f hf
  obtain ⟨E, hE⟩ := exists_coordinate_compressions hAC hκ.1 hS.2.1 (hF.2.1 f hf) hc.2.2.1.1 hbound
  have hEK (i : V) (hi : i ∈ S) : E ‘ i ∈ κ ^ (f ‘ i) ∧ Injective (E ‘ i) :=
    ⟨mem_function_of_mem_function_of_subset (hE i hi).1
      (hκ.1.transitive _ (range_subset_of_mem_function hc.2.2.1.1 _
        (value_mem_range hc.2.2.1.1 (hS.2.1 i hi)))), (hE i hi).2⟩
  let P := predecessorsWithin R F f
  have hPF : P ⊆ F := sep_subset
  have hPad : IsAlmostDisjointFamilyOn P μ :=
    ⟨hF.1, fun g hg ↦ hF.2.1 g (hPF g hg),
      fun g hg h hh hne ↦ hF.2.2 g (hPF g hg) h (hPF h hh) hne⟩
  obtain ⟨q, hq, hinj, hQad, hv⟩ := exists_compressed_family hκ.1
    (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hωμ)) hPad hEK
  have hQ : range q ≤# κ := almostDisjoint_cardLE_of_normal_bounds hAC hκ hωκ hμ hreg hωμ hs hQad
    fun a ha ↦ by
      obtain ⟨g, hga⟩ := mem_range_iff.mp ha
      have hg := (mem_of_mem_functions hq hga).1
      have hcomp := ((hR g f).mp (mem_predecessorsWithin.mp hg).2).2.2
      refine ⟨c, ordinalComparisonSet g f S, hc, hcof, hStat _ hcomp, fun i hi ↦ ?_⟩
      obtain ⟨hiS, hgfi⟩ := mem_ordinalComparisonSet.mp hi
      rw [← value_eq_of_kpair_mem hq hga, hv g hg, compressedGraph_value (hS.2.1 i hiS)]
      simpa [compressedValue, hiS, hgfi] using
        range_subset_of_mem_function (hE i hiS).1 _ (value_mem_range (hE i hiS).1 hgfi)
  exact (CardEQ.of_bijective ⟨hq, hinj, rfl⟩).le.trans hQ

theorem almostDisjoint_cardLE_successor_of_cofinality_bounds (hAC : HasChoice V)
    {F S κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ) (hs : SmallBasePowers κ (cofinality κ))
    (hF : IsAlmostDisjointFamilyOn F (cofinality κ))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hb : ∀ f ∈ F, HasSuccessorNormalBoundOn f S (cofinality κ) κ) : F ≤# hartogs κ :=
  let hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  almostDisjoint_cardLE_successor_of_uniform_stationary_bounds hAC hκ hωκ
    (cofinality_isCardinal hlim) (cofinality_isRegular hlim) hωcf hs hF hS hb

/-! ### Normal cardinal sequences, countable-cofinality points, and power clubs -/

theorem IsNormalOrdinalFunction.exists_cofinal_restriction {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    ∃ g, IsCofinalFunction g δ (c ‘ δ) := by
  have hf := hc.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ c ‘ i) := by definability
  have hMap : ∀ i ∈ δ, c ‘ i ∈ c ‘ δ := fun i hi ↦
    hc.2.2.1.2 i (hc.1.transitive δ hδ i hi) δ hδ hi
  let g := graphOfDefinable δ (c ‘ δ) (fun i ↦ c ‘ i) hDef
  have hg : g ∈ (c ‘ δ) ^ δ := graphOfDefinable_mem_function hDef hMap
  have he (i : V) (hi : i ∈ δ) : g ‘ i = c ‘ i := value_graphOfDefinable hDef hMap hi
  refine ⟨g, ⟨hg, fun i hi j hj hij ↦ ?_⟩, range_subset_of_mem_function hg,
    subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · rw [he i hi, he j hj]
    exact hc.2.2.1.2 i (hc.1.transitive δ hδ i hi) j (hc.1.transitive δ hδ j hj) hij
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact (hc.2.1.of_mem (hv δ hδ)).transitive y (range_subset_of_mem_function hg y hy) x hxy
  · rw [hc.2.2.2 δ hδ hl] at hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨i, hi, hiy⟩ := mem_image_iff.mp hy
    exact mem_sUnion_iff.mpr ⟨g ‘ i, value_mem_range hg hi,
      (he i hi).symm ▸ (value_eq_of_kpair_mem hf hiy).symm ▸ hxy⟩

theorem IsNormalOrdinalFunction.cofinality_value_subset {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    cofinality (c ‘ δ) ⊆ δ := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  exact cofinality_least ⟨δ, hl.isOrdinal, g, hg⟩ hl.isOrdinal ⟨g, hg⟩

theorem IsNormalOrdinalFunction.isLimitOrdinal_value {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    IsLimitOrdinal (c ‘ δ) := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  have ho := hc.2.1.of_mem (range_subset_of_mem_function hc.2.2.1.1 _
    (value_mem_range hc.2.2.1.1 hδ))
  have hn : c ‘ δ ≠ 0 := fun he ↦ by
    have hh := hc.2.2.1.index_subset_value hc.1 hc.2.1 hδ _
      (omega_subset_of_isLimitOrdinal hl _ zero_mem_ω)
    simp [he, zero_def] at hh
  have he : range g ∩ c ‘ δ = range g := mem_ext fun x ↦
    ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hg.2.1 x h⟩⟩
  exact (show IsOrdinalLimitPoint (range g) (c ‘ δ) from
    ⟨ho, hn, by rw [he]; exact hg.2.2⟩).isLimitOrdinal

theorem IsNormalOrdinalFunction.cofinality_value_eq {c μ κ δ : V}
    (hc : IsNormalOrdinalFunction c μ κ) (hδ : δ ∈ μ) (hl : IsLimitOrdinal δ) :
    cofinality (c ‘ δ) = cofinality δ := by
  obtain ⟨g, hg⟩ := hc.exists_cofinal_restriction hδ hl
  have hlim := hc.isLimitOrdinal_value hδ hl
  exact cofinality_eq_of_isNondecreasing_of_isCofinal hl hlim
    ⟨hg.1.1, fun i hi j hj hij ↦
      (hlim.isOrdinal.of_mem (range_subset_of_mem_function hg.1.1 _
        (value_mem_range hg.1.1 hj))).transitive _ (hg.1.2 i hi j hj hij)⟩ hg.2

/-- Closure points in the index cardinal give a club of terms closed under small `μ`-powers. -/
theorem normal_sequence_small_powers_club (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ) :
    ∃ C, IsClubInOrdinal C μ ∧ ∀ i ∈ C,
      IsLimitOrdinal i ∧ (ω : V) ∈ i ∧ SmallBasePowers (c ‘ i) μ := by
  have hf := hc.2.2.1.1
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hf _ (value_mem_range hf hi)
  obtain ⟨q, hq, hqSpec⟩ := hAC.select_definable_relation μ μ
    (fun i j ↦ card ((c ‘ i) ^ μ) ∈ c ‘ j) (by definability) fun i hi ↦ by
      have hsmall := hs _ (hv i hi) (hcard i hi)
      have hp : card ((c ‘ i) ^ μ) ∈ κ :=
        (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ).mp
          ⟨(hAC.card_spec _).2.le.trans hsmall.1, fun h ↦ hsmall.2 (h.trans (hAC.card_spec _).2.le)⟩
      obtain ⟨y, hy, hpy⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hp)
      obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
      exact ⟨j, (mem_of_mem_functions hf hjy).1, (value_eq_of_kpair_mem hf hjy).symm ▸ hpy⟩
  obtain ⟨_, D, hD, hd⟩ := mem_nonstationaryIdeal_iff.mp
    (bounded_nonstationary hμ hωμ hωμ (subset_refl (succ (ω : V))))
  let C := (ordinalFunctionClosurePoints q μ ∩ limitOrdinalsBelow μ) ∩ D
  have hC : IsClubInOrdinal C μ :=
    ((ordinalFunctionClosurePoints_club hAC hμ hreg hωμ hq).inter
      (limitOrdinalsBelow_club hμ hωμ) hμ hreg hωμ).inter hD hμ hreg hωμ
  refine ⟨C, hC, fun δ hδ ↦ ?_⟩
  obtain ⟨hδ1, hδD⟩ := mem_inter_iff.mp hδ
  obtain ⟨hδQ, hδL⟩ := mem_inter_iff.mp hδ1
  obtain ⟨hδμ, hlim⟩ := mem_limitOrdinalsBelow.mp hδL
  have hωδ := (ordinal_not_mem_succ_iff hlim.isOrdinal isCardinal_ω.1).mp
    fun h ↦ not_mem_empty (hd ▸ mem_inter_iff.mpr ⟨hδD, h⟩)
  refine ⟨hlim, hωδ, fun ν hνδ hν ↦ ?_⟩
  have hh := hνδ
  rw [hc.2.2.2 δ hδμ hlim] at hh
  obtain ⟨y, hy, hνy⟩ := mem_sUnion_iff.mp hh
  obtain ⟨i, hiδ, hiy⟩ := mem_image_iff.mp hy
  have hiμ := hμ.1.transitive δ hδμ i hiδ
  have hνci : ν ∈ c ‘ i := (value_eq_of_kpair_mem hf hiy).symm ▸ hνy
  have hqiδ := (mem_ordinalFunctionClosurePoints.mp hδQ).2 i hiδ
  have hqiμ := hμ.1.transitive δ hδμ _ hqiδ
  have hpδ : card ((c ‘ i) ^ μ) ∈ c ‘ δ :=
    (hcard δ hδμ).1.transitive _ (hc.2.2.1.2 _ hqiμ δ hδμ hqiδ) _ (hqSpec i hiμ)
  have hlt := (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 (hcard δ hδμ)).mpr hpδ
  have hle : ν ^ μ ≤# card ((c ‘ i) ^ μ) :=
    ((cardLE_of_subset ((hcard i hiμ).1.transitive _ hνci)).function_base μ).trans
      (hAC.card_spec _).2.ge
  exact ⟨hle.trans hlt.1, fun h ↦ hlt.2 (h.trans hle)⟩

theorem normal_sequence_successor_powers_club (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hlocal : ∀ i ∈ μ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    ∃ C, IsClubInOrdinal C μ ∧ ∀ i ∈ C, (c ‘ i) ^ μ ≋ hartogs (c ‘ i) := by
  obtain ⟨C, hC, hGood⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  refine ⟨C, hC, fun i hi ↦ ?_⟩
  obtain ⟨hlim, hωi, hsi⟩ := hGood i hi
  have hiμ := hC.1.2.1 i hi
  have hωci : (ω : V) ⊆ c ‘ i := subset_trans (hlim.isOrdinal.transitive _ hωi)
    (hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ)
  have hcf := subset_trans (hc.cofinality_value_subset hiμ hlim) (hμ.1.transitive _ hiμ)
  have he := hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le (hcard i hiμ) hωci hμ hsi hcf
  refine (hAC.card_spec ((c ‘ i) ^ μ)).2.symm.trans ?_
  rw [he]
  exact (hAC.gimel_spec _).2.trans (hlocal i hiμ)

theorem cofinality_omega_eq : cofinality (ω : V) = ω :=
  let hl := isLimitOrdinal_of_isCardinal_of_ω_subset (V := V) isCardinal_ω (subset_refl _)
  subset_antisymm (cofinality_subset hl)
    (omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hl))

/-- Limit ordinals of countable cofinality strictly below `μ`. -/
noncomputable def countableCofinalityBelow (μ : V) : V :=
  sep μ (fun i ↦ IsLimitOrdinal i ∧ cofinality i = ω) (by definability)

@[simp] theorem mem_countableCofinalityBelow {i μ : V} :
    i ∈ countableCofinalityBelow μ ↔ i ∈ μ ∧ IsLimitOrdinal i ∧ cofinality i = ω := mem_sep_iff

/-- Every club in a regular uncountable cardinal meets the points of countable cofinality. -/
theorem countableCofinalityBelow_stationary {μ : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hω : (ω : V) ∈ μ) :
    IsStationaryInOrdinal (countableCofinalityBelow μ) μ :=
  ⟨hμ.1, fun _ hi ↦ (mem_countableCofinalityBelow.mp hi).1, fun C hC ↦ by
    obtain ⟨d, hd, hiso⟩ := hC.exists_normal_enumeration hμ hr (hμ.1.transitive _ hω)
    have hl := isLimitOrdinal_of_isCardinal_of_ω_subset (V := V) isCardinal_ω (subset_refl _)
    have hv : d ‘ (ω : V) ∈ C := hiso.2.2.1 ▸ value_mem_range hiso.1 hω
    exact ⟨d ‘ (ω : V), mem_inter_iff.mpr ⟨mem_countableCofinalityBelow.mpr ⟨hC.1.2.1 _ hv,
      hd.2.isLimitOrdinal_value hω hl, (hd.2.cofinality_value_eq hω hl).trans cofinality_omega_eq⟩,
      hv⟩⟩⟩

theorem IsNormalOrdinalFunction.stationary_countable_cofinality_above
    {c μ κ b : V} (hc : IsNormalOrdinalFunction c μ κ)
    (hcof : IsCofinal (range c) κ) (hμ : IsCardinal μ)
    (hr : IsRegular μ) (hω : (ω : V) ∈ μ) (hb : b ∈ κ) :
    ∃ S, IsStationaryInOrdinal S μ ∧ ∀ i ∈ S,
      IsLimitOrdinal i ∧ cofinality (c ‘ i) = ω ∧ b ∈ c ‘ i := by
  obtain ⟨y, hy, hby⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hb)
  obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
  have hj := (mem_of_mem_functions hc.2.2.1.1 hjy).1
  have hbj : b ∈ c ‘ j := (value_eq_of_kpair_mem hc.2.2.1.1 hjy).symm ▸ hby
  let S := countableCofinalityBelow μ \ succ j
  refine ⟨S, (countableCofinalityBelow_stationary hμ hr hω).above hμ hr hω hj, fun i hi ↦ ?_⟩
  obtain ⟨hiC, hin⟩ := mem_sdiff_iff.mp hi
  obtain ⟨hiμ, hlim, hcf⟩ := mem_countableCofinalityBelow.mp hiC
  have hji := (ordinal_not_mem_succ_iff hlim.isOrdinal (hμ.1.of_mem hj)).mp hin
  have hci := hc.2.1.of_mem (range_subset_of_mem_function hc.2.2.1.1 _
    (value_mem_range hc.2.2.1.1 hiμ))
  exact ⟨hlim, (hc.cofinality_value_eq hiμ hlim).trans hcf,
    hci.transitive _ (hc.2.2.1.2 j hj i hiμ hji) _ hbj⟩

/-- A nondecreasing cofinal family of cardinals indexed by a regular uncountable `μ` refines to a
normal cofinal sequence of cardinals. -/
theorem normal_cardinal_sequence_of_nondecreasing (hAC : HasChoice V) {F μ κ : V}
    (hμ : IsCardinal μ) (hr : IsRegular μ) (hω : (ω : V) ∈ μ)
    (hκ : IsOrdinal κ) (hF : IsCardinalFamilyOn F μ)
    (hMono : IsNondecreasingFamilyOn F μ) (hBound : ∀ i ∈ μ, F ‘ i ∈ κ)
    (hSup : indexedCardinalSup F = κ) :
    ∃ c, IsNormalOrdinalFunction c μ κ ∧ IsCofinal (range c) κ ∧
      ∀ i ∈ μ, IsCardinal (c ‘ i) := by
  have hSup' : ⋃ˢ range F = κ := hSup
  have hR : range F ⊆ κ := fun y hy ↦ by
    obtain ⟨i, hiy⟩ := mem_range_iff.mp hy
    have hi : i ∈ μ := hF.2.1 ▸ mem_domain_of_kpair_mem hiy
    exact value_eq_of_kpair_mem (family_mem_function hF.1 hF.2.1) hiy ▸ hBound i hi
  have hf : F ∈ κ ^ μ := mem_function_of_mem_function_of_subset
    (family_mem_function hF.1 hF.2.1) hR
  obtain ⟨q, hq, hqv⟩ := hAC.select_definable_relation μ μ
    (fun i j ↦ F ‘ i ∈ F ‘ j) (by definability) fun i hi ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hSup'.symm ▸ hBound i hi)
      obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
      exact ⟨j, (mem_of_mem_functions hf hjy).1, (value_eq_of_kpair_mem hf hjy).symm ▸ hxy⟩
  have hD := ordinalFunctionClosurePoints_club hAC hμ hr hω hq
  obtain ⟨d, hd, hiso⟩ := hD.exists_normal_enumeration hμ hr (hμ.1.transitive _ hω)
  have hdF := hd.2.2.2.1.1
  have hdμ (i : V) (hi : i ∈ μ) : d ‘ i ∈ μ :=
    range_subset_of_mem_function hdF _ (value_mem_range hdF hi)
  have hdD (i : V) (hi : i ∈ μ) : d ‘ i ∈ ordinalFunctionClosurePoints q μ :=
    hiso.2.2.1 ▸ value_mem_range hiso.1 hi
  have hAd (i : V) (hi : i ∈ μ) : IsCardinal (⋃ˢ (F “ i)) := isCardinal_sUnion fun _ hy ↦ by
    obtain ⟨j, hj, hjy⟩ := mem_image_iff.mp hy
    exact value_eq_of_kpair_mem hf hjy ▸ hF.2.2 j (hμ.1.transitive i hi j hj)
  have hASub (i : V) (hi : i ∈ μ) : ⋃ˢ (F “ i) ⊆ F ‘ i := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    obtain ⟨j, hj, hjy⟩ := mem_image_iff.mp hy
    have hjμ := hμ.1.transitive i hi j hj
    exact hMono j hjμ i hi ((hμ.1.of_mem hi).transitive _ hj) x
      ((value_eq_of_kpair_mem hf hjy).symm ▸ hxy)
  have hAκ (i : V) (hi : i ∈ μ) : ⋃ˢ (F “ i) ∈ κ := by
    have : IsOrdinal (⋃ˢ (F “ i)) := (hAd i hi).1
    have : IsOrdinal (F ‘ i) := (hF.2.2 i hi).1
    rcases IsOrdinal.subset_iff.mp (hASub i hi) with he | hm
    · exact he.symm ▸ hBound i hi
    · exact hκ.transitive _ (hBound i hi) _ hm
  have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ ⋃ˢ (F “ (d ‘ i))) := by definability
  have hMap : ∀ i ∈ μ, ⋃ˢ (F “ (d ‘ i)) ∈ κ := fun i hi ↦ hAκ _ (hdμ i hi)
  let c := graphOfDefinable μ κ (fun i ↦ ⋃ˢ (F “ (d ‘ i))) hDef
  have hc : c ∈ κ ^ μ := graphOfDefinable_mem_function hDef hMap
  have hv (i : V) (hi : i ∈ μ) : c ‘ i = ⋃ˢ (F “ (d ‘ i)) := value_graphOfDefinable hDef hMap hi
  have hcκ (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc _ (value_mem_range hc hi)
  have hmem (i : V) (hi : i ∈ μ) (t : V) (ht : t ∈ d ‘ i) {x : V} (hx : x ∈ F ‘ t) : x ∈ c ‘ i :=
    (hv i hi).symm ▸ mem_sUnion_iff.mpr
      ⟨F ‘ t, ordinal_function_value_mem_image hf (hμ.1.transitive _ (hdμ i hi) _ ht) ht, hx⟩
  have hstrict : IsStrictIncreasingFunction c μ κ := ⟨hc, fun i hi j hj hij ↦ by
    have hdij := hd.2.2.2.1.2 i hi j hj hij
    have hqd := (mem_ordinalFunctionClosurePoints.mp (hdD j hj)).2 _ hdij
    have hFi : F ‘ (d ‘ i) ∈ c ‘ j := hmem j hj _ hqd (hqv _ (hdμ i hi))
    have : IsOrdinal (c ‘ i) := hκ.of_mem (hcκ i hi)
    have : IsOrdinal (F ‘ (d ‘ i)) := (hF.2.2 _ (hdμ i hi)).1
    rcases IsOrdinal.subset_iff.mp ((hv i hi).symm ▸ hASub _ (hdμ i hi)) with he | hm
    · exact he.symm ▸ hFi
    · exact (hκ.of_mem (hcκ j hj)).transitive _ hFi _ hm⟩
  have hn : IsNormalOrdinalFunction c μ κ := ⟨hμ.1, hκ, hstrict, fun δ hδ hl ↦
    subset_antisymm
      (fun x hx ↦ by
        rw [hv δ hδ] at hx
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        obtain ⟨t, ht, hty⟩ := mem_image_iff.mp hy
        rw [hd.2.2.2.2 δ hδ hl] at ht
        obtain ⟨z, hz, htz⟩ := mem_sUnion_iff.mp ht
        obtain ⟨j, hjδ, hjz⟩ := mem_image_iff.mp hz
        have hj := hμ.1.transitive δ hδ j hjδ
        exact mem_sUnion_iff.mpr ⟨c ‘ j, ordinal_function_value_mem_image hc hj hjδ,
          hmem j hj t ((value_eq_of_kpair_mem hdF hjz).symm ▸ htz)
            ((value_eq_of_kpair_mem hf hty).symm ▸ hxy)⟩)
      (fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        obtain ⟨j, hjδ, hjy⟩ := mem_image_iff.mp hy
        exact (hκ.of_mem (hcκ δ hδ)).transitive _
          (hstrict.2 j (hμ.1.transitive δ hδ j hjδ) δ hδ hjδ) _
          ((value_eq_of_kpair_mem hc hjy).symm ▸ hxy))⟩
  refine ⟨c, hn, ⟨range_subset_of_mem_function hc,
    subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩,
    fun i hi ↦ (hv i hi).symm ▸ hAd _ (hdμ i hi)⟩
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.transitive y (range_subset_of_mem_function hc y hy) x hxy
  · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp (hSup'.symm ▸ hx)
    obtain ⟨t, hty⟩ := mem_range_iff.mp hy
    have ht := (mem_of_mem_functions hf hty).1
    have hdcof := hd.2.2.2.1.cofinal_self
      (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hω))
    obtain ⟨z, hz, htz⟩ := mem_sUnion_iff.mp (hdcof.2.symm ▸ ht)
    obtain ⟨i, hiz⟩ := mem_range_iff.mp hz
    have hi := (mem_of_mem_functions hdF hiz).1
    exact mem_sUnion_iff.mpr ⟨c ‘ i, value_mem_range hc hi,
      hmem i hi t ((value_eq_of_kpair_mem hdF hiz).symm ▸ htz)
        ((value_eq_of_kpair_mem hf hty).symm ▸ hxy)⟩

theorem IsLimitCardinal.exists_normal_cofinal_cardinal_sequence
    (hAC : HasChoice V) {κ : V} (hκ : IsLimitCardinal κ)
    (hω : (ω : V) ∈ cofinality κ) :
    ∃ c, IsNormalOrdinalFunction c (cofinality κ) κ ∧ IsCofinal (range c) κ ∧
      ∀ i ∈ cofinality κ, IsCardinal (c ‘ i) := by
  obtain ⟨F, hF, hm, hb, _, hs⟩ := hκ.exists_cofinal_cardinal_family
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  exact normal_cardinal_sequence_of_nondecreasing hAC
    (cofinality_isCardinal hl) (cofinality_isRegular hl) hω hκ.1.1 hF hm hb hs

/-! ### Truncation coding and stationary local gimel transfer -/

/-- Replace values of `f` outside `b` by `0`, retaining the full domain `μ`. -/
noncomputable def truncatedFunction (f b μ : V) : V :=
  sep (μ ×ˢ (b ∪ {0})) (fun p ↦
    (f ‘ (kpair.π₁ p) ∈ b ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (f ‘ (kpair.π₁ p) ∉ b ∧ kpair.π₂ p = 0)) (by definability)

theorem kpair_mem_truncatedFunction {f b μ i y : V} :
    ⟨i, y⟩ₖ ∈ truncatedFunction f b μ ↔ i ∈ μ ∧ y ∈ b ∪ {0} ∧
      ((f ‘ i ∈ b ∧ y = f ‘ i) ∨ (f ‘ i ∉ b ∧ y = 0)) := by
  simp [truncatedFunction, and_assoc]

instance truncatedFunction.definable : ℒₛₑₜ-function₃[V] truncatedFunction := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f b μ ↦ ∀ p, p ∈ A ↔
    p ∈ μ ×ˢ (b ∪ {0}) ∧ ((f ‘ (kpair.π₁ p) ∈ b ∧ kpair.π₂ p = f ‘ (kpair.π₁ p)) ∨
    (f ‘ (kpair.π₁ p) ∉ b ∧ kpair.π₂ p = 0))) := by definability
  refine hd.of_iff fun v ↦ ?_
  change v 0 = truncatedFunction (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, truncatedFunction, mem_sep_iff]

theorem truncatedFunction_mem (f b μ : V) : truncatedFunction f b μ ∈ (b ∪ {0}) ^ μ := by
  classical
  refine mem_function.intro sep_subset fun i hi ↦ ?_
  by_cases hb : f ‘ i ∈ b
  · exact ⟨f ‘ i,
      kpair_mem_truncatedFunction.mpr ⟨hi, mem_union_iff.mpr (Or.inl hb), Or.inl ⟨hb, rfl⟩⟩,
      fun _ hy ↦ (kpair_mem_truncatedFunction.mp hy).2.2.elim And.right fun h ↦ (h.1 hb).elim⟩
  · exact ⟨0, kpair_mem_truncatedFunction.mpr ⟨hi, by simp, Or.inr ⟨hb, rfl⟩⟩,
      fun _ hy ↦ (kpair_mem_truncatedFunction.mp hy).2.2.elim (fun h ↦ (hb h.1).elim) And.right⟩

theorem truncatedFunction_value_of_mem {f b μ i : V} (hi : i ∈ μ) (hb : f ‘ i ∈ b) :
    (truncatedFunction f b μ) ‘ i = f ‘ i :=
  value_eq_of_kpair_mem (truncatedFunction_mem _ _ _)
    (kpair_mem_truncatedFunction.mpr ⟨hi, mem_union_iff.mpr (Or.inl hb), Or.inl ⟨hb, rfl⟩⟩)

theorem function_ne_has_different_value {f g X Y : V} (hf : f ∈ Y ^ X) (hg : g ∈ Y ^ X)
    (hne : f ≠ g) : ∃ x ∈ X, f ‘ x ≠ g ‘ x := by
  by_contra hh
  push Not at hh
  refine hne (function_ext hf hg fun x hx y _ hxy ↦ ?_)
  obtain ⟨z, _, hxz⟩ := exists_of_mem_function hg x hx
  have he : z = y := (value_eq_of_kpair_mem hg hxz).symm.trans
    ((hh x hx).symm.trans (value_eq_of_kpair_mem hf hxy))
  exact he ▸ hxz

theorem IsCofinalFunction.eventually_contains_pair {c μ κ x y : V}
    (hc : IsCofinalFunction c μ κ) (hμ : IsOrdinal μ) (hκ : IsOrdinal κ)
    (hx : x ∈ κ) (hy : y ∈ κ) :
    ∃ β ∈ μ, ∀ i ∈ μ, β ∈ i → x ∈ c ‘ i ∧ y ∈ c ‘ i := by
  have hget (z : V) (hz : z ∈ κ) : ∃ j ∈ μ, z ∈ c ‘ j := by
    obtain ⟨a, ha, hza⟩ := mem_sUnion_iff.mp (hc.2.2.symm ▸ hz)
    obtain ⟨j, hja⟩ := mem_range_iff.mp ha
    exact ⟨j, (mem_of_mem_functions hc.1.1 hja).1, (value_eq_of_kpair_mem hc.1.1 hja).symm ▸ hza⟩
  obtain ⟨j, hj, hxj⟩ := hget x hx
  obtain ⟨k, hk, hyk⟩ := hget y hy
  have : IsOrdinal j := hμ.of_mem hj
  have : IsOrdinal k := hμ.of_mem hk
  obtain ⟨β, hβ, hjβ, hkβ⟩ : ∃ β ∈ μ, j ⊆ β ∧ k ⊆ β :=
    (IsOrdinal.subset_or_supset j k).elim (fun h ↦ ⟨k, hk, h, subset_refl _⟩)
      fun h ↦ ⟨j, hj, subset_refl _, h⟩
  refine ⟨β, hβ, fun i hi hβi ↦ ?_⟩
  have hji (a : V) (ha : a ∈ μ) (hab : a ⊆ β) : a ∈ i := by
    have : IsOrdinal a := hμ.of_mem ha
    have : IsOrdinal β := hμ.of_mem hβ
    exact (IsOrdinal.subset_iff.mp hab).elim (fun he ↦ he.symm ▸ hβi)
      ((hμ.of_mem hi).transitive β hβi a)
  have hci := hκ.of_mem (range_subset_of_mem_function hc.1.1 _ (value_mem_range hc.1.1 hi))
  exact ⟨hci.transitive _ (hc.1.2 j hj i hi (hji j hj hjβ)) _ hxj,
    hci.transitive _ (hc.1.2 k hk i hi (hji k hk hkβ)) _ hyk⟩

theorem truncation_codes_almostDisjoint {f g a b c E μ κ : V}
    (hμ : IsOrdinal μ) (hκ : IsOrdinal κ) (hc : IsCofinalFunction c μ κ)
    (hf : f ∈ κ ^ μ) (hg : g ∈ κ ^ μ) (hne : f ≠ g)
    (ha : a ∈ κ ^ μ) (hb : b ∈ κ ^ μ)
    (hE : ∀ i ∈ μ, E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i))
    (hav : ∀ i ∈ μ, a ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ))
    (hbv : ∀ i ∈ μ, b ‘ i = (E ‘ i) ‘ (truncatedFunction g (c ‘ i) μ)) :
    AreAlmostDisjointOn a b μ := by
  obtain ⟨x, hx, hdiff⟩ := function_ne_has_different_value hf hg hne
  obtain ⟨β, hβ, hcap⟩ := hc.eventually_contains_pair hμ hκ
    (range_subset_of_mem_function hf _ (value_mem_range hf hx))
    (range_subset_of_mem_function hg _ (value_mem_range hg hx))
  refine ⟨hμ, mem_function_range_of_mem_function ha, mem_function_range_of_mem_function hb, β, hβ,
    fun i hi hβi he ↦ ?_⟩
  rw [hav i hi, hbv i hi] at he
  have ht := function_injective_value (hE i hi).1 (hE i hi).2
    (truncatedFunction_mem f (c ‘ i) μ) (truncatedFunction_mem g (c ‘ i) μ) he
  have hv := congrArg (fun t : V ↦ t ‘ x) ht
  change (truncatedFunction f (c ‘ i) μ) ‘ x = (truncatedFunction g (c ‘ i) μ) ‘ x at hv
  rw [truncatedFunction_value_of_mem hx (hcap i hi hβi).1,
    truncatedFunction_value_of_mem hx (hcap i hi hβi).2] at hv
  exact hdiff hv

theorem exists_truncation_encoders (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hc : c ∈ κ ^ μ) (hs : SmallBasePowers κ μ) :
    ∃ E, ∀ i ∈ μ,
      (E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i)) ∧
      E ‘ i ∈ (card ((c ‘ i ∪ {0}) ^ μ)) ^ ((c ‘ i ∪ {0}) ^ μ) := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hv (i : V) (hi : i ∈ μ) : c ‘ i ∈ κ :=
    range_subset_of_mem_function hc _ (value_mem_range hc hi)
  have hsub (i : V) (hi : i ∈ μ) : c ‘ i ∪ {0} ⊆ succ (c ‘ i) := fun x hx ↦ by
    rcases mem_union_iff.mp hx with hx | hx
    · exact mem_succ_iff.mpr (Or.inr hx)
    · rw [mem_singleton_iff.mp hx]
      have : IsOrdinal (c ‘ i) := hκ.1.of_mem (hv i hi)
      rcases IsOrdinal.mem_trichotomy (0 : V) (c ‘ i) with hm | he | hm
      · exact mem_succ_iff.mpr (Or.inr hm)
      · exact mem_succ_iff.mpr (Or.inl he)
      · simp [zero_def] at hm
  have hp (i : V) (hi : i ∈ μ) : card ((c ‘ i ∪ {0}) ^ μ) ∈ κ := by
    have hsucc := hlim.succ_mem (hv i hi)
    have ho := hκ.1.of_mem hsucc
    have hb := hs (card (succ (c ‘ i)))
      (card_mem_of_mem_of_isCardinal hκ ho hsucc) (card_isCardinal_of_isOrdinal ho)
    have hle : (c ‘ i ∪ {0}) ^ μ ≤# (card (succ (c ‘ i))) ^ μ :=
      ((cardLE_of_subset (hsub i hi)).trans (card_cardEQ_of_isOrdinal ho).ge).function_base μ
    exact (cardLT_iff_mem_of_isCardinal (hAC.card_spec _).1 hκ).mp
      ⟨(hAC.card_spec _).2.le.trans (hle.trans hb.1),
       fun h ↦ hb.2 (h.trans ((hAC.card_spec _).2.le.trans hle))⟩
  obtain ⟨E, _, he⟩ := hAC.select_definable_relation μ (℘ ((κ ^ μ) ×ˢ κ))
    (fun i e ↦ e ∈ (card ((c ‘ i ∪ {0}) ^ μ)) ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective e)
    (by definability) fun i hi ↦ by
      obtain ⟨e, he, hinj⟩ := (hAC.card_spec ((c ‘ i ∪ {0}) ^ μ)).2.ge
      exact ⟨e, mem_power_iff.mpr (subset_trans (subset_prod_of_mem_function he)
        (prod_subset_prod_of_subset
          (function_subset_function_of_subset
            (subset_trans (hsub i hi) (hκ.1.transitive _ (hlim.succ_mem (hv i hi)))) μ)
          (hκ.1.transitive _ (hp i hi)))), he, hinj⟩
  exact ⟨E, fun i hi ↦ ⟨⟨mem_function_of_mem_function_of_subset (he i hi).1
    (hκ.1.transitive _ (hp i hi)), (he i hi).2⟩, (he i hi).1⟩⟩

/-- Coding every truncation yields an almost-disjoint family as large as `κ ^ μ`. -/
theorem exists_truncation_family (hAC : HasChoice V) {c E μ κ : V}
    (hκ : IsOrdinal κ) (hμ : IsLimitOrdinal μ) (hc : IsCofinalFunction c μ κ)
    (hE : ∀ i ∈ μ, E ‘ i ∈ κ ^ ((c ‘ i ∪ {0}) ^ μ) ∧ Injective (E ‘ i)) :
    ∃ q, q ∈ (κ ^ μ) ^ (κ ^ μ) ∧ Injective q ∧ IsAlmostDisjointFamilyOn (range q) μ ∧
      ∀ f ∈ κ ^ μ, ∀ i ∈ μ, (q ‘ f) ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ) := by
  obtain ⟨q, hq, hval⟩ := hAC.select_definable_relation (κ ^ μ) (κ ^ μ)
    (fun f a ↦ ∀ i ∈ μ, a ‘ i = (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ)) (by definability)
    fun f _ ↦ by
      have hDef : ℒₛₑₜ-function₁[V] (fun i ↦ (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ)) := by
        definability
      have hMap : ∀ i ∈ μ, (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ) ∈ κ := fun i hi ↦
        range_subset_of_mem_function (hE i hi).1 _
          (value_mem_range (hE i hi).1 (truncatedFunction_mem _ _ _))
      exact ⟨graphOfDefinable μ κ (fun i ↦ (E ‘ i) ‘ (truncatedFunction f (c ‘ i) μ)) hDef,
        graphOfDefinable_mem_function hDef hMap,
        fun i hi ↦ value_graphOfDefinable hDef hMap hi⟩
  have hqf (f : V) (hf : f ∈ κ ^ μ) : q ‘ f ∈ κ ^ μ :=
    range_subset_of_mem_function hq _ (value_mem_range hq hf)
  have had (f : V) (hf : f ∈ κ ^ μ) (g : V) (hg : g ∈ κ ^ μ) (hne : f ≠ g) :
      AreAlmostDisjointOn (q ‘ f) (q ‘ g) μ :=
    truncation_codes_almostDisjoint hμ.isOrdinal hκ hc hf hg hne (hqf f hf) (hqf g hg)
      hE (hval f hf) (hval g hg)
  have hinj : Injective q := fun f g _ hfa hga ↦ by
    have hf := (mem_of_mem_functions hq hfa).1
    have hg := (mem_of_mem_functions hq hga).1
    by_contra hne
    obtain ⟨β, hβ, hh⟩ := (had f hf g hg hne).2.2.2
    exact hh (succ β) (hμ.succ_mem hβ) (mem_succ_self β)
      (by rw [value_eq_of_kpair_mem hq hfa, value_eq_of_kpair_mem hq hga])
  have hpre (a : V) (ha : a ∈ range q) : ∃ f ∈ κ ^ μ, a = q ‘ f := by
    obtain ⟨f, hfa⟩ := mem_range_iff.mp ha
    exact ⟨f, (mem_of_mem_functions hq hfa).1, (value_eq_of_kpair_mem hq hfa).symm⟩
  refine ⟨q, hq, hinj, ⟨hμ.isOrdinal,
    fun a ha ↦ mem_function_range_of_mem_function (range_subset_of_mem_function hq a ha),
    fun a ha b hb hne ↦ ?_⟩, hval⟩
  obtain ⟨f, hf, rfl⟩ := hpre a ha
  obtain ⟨g, hg, rfl⟩ := hpre b hb
  exact had f hf g hg fun he ↦ hne (he ▸ rfl)

theorem normal_sequence_power_cardLE_successor_of_stationary (hAC : HasChoice V) {c μ κ S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hS : IsStationaryInOrdinal S μ)
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ μ ≤# hartogs κ := by
  obtain ⟨C, hC, hGood⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  obtain ⟨E, hE⟩ := exists_truncation_encoders hAC hκ hωκ hc.2.2.1.1 hs
  obtain ⟨q, hq, hinj, hAD, hv⟩ := exists_truncation_family hAC hκ.1
    (isLimitOrdinal_of_isCardinal_of_ω_subset hμ (hμ.1.transitive _ hωμ))
    ⟨hc.2.2.1, hcof⟩ fun i hi ↦ (hE i hi).1
  have hQ : range q ≤# hartogs κ :=
    almostDisjoint_cardLE_successor_of_uniform_stationary_bounds hAC hκ hωκ hμ hreg hωμ hs hAD
      (hS.inter_club hC hμ hreg hωμ) fun a ha ↦ by
        obtain ⟨f, hfa⟩ := mem_range_iff.mp ha
        have hf := (mem_of_mem_functions hq hfa).1
        refine ⟨c, hc, hcof, fun i hi ↦ ?_⟩
        obtain ⟨hiS, hiC⟩ := mem_inter_iff.mp hi
        have hiμ := hC.1.2.1 i hiC
        obtain ⟨hlim, hωi, hsi⟩ := hGood i hiC
        have hiOrd := hlim.isOrdinal
        have hωci : (ω : V) ⊆ c ‘ i := subset_trans (hiOrd.transitive _ hωi)
          (hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ)
        have hcf := subset_trans (hc.cofinality_value_subset hiμ hlim) (hμ.1.transitive _ hiμ)
        have he := hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le
          (hcard i hiμ) hωci hμ hsi hcf
        have hCP : (c ‘ i) ^ μ ≋ hartogs (c ‘ i) := by
          refine (hAC.card_spec ((c ‘ i) ^ μ)).2.symm.trans ?_
          rw [he]
          exact (hAC.gimel_spec _).2.trans (hlocal i hiS)
        have h0ci : (0 : V) ∈ c ‘ i := hc.2.2.1.index_subset_value hc.1 hc.2.1 hiμ
          0 (hiOrd.transitive _ hωi _ zero_mem_ω)
        have hAi : c ‘ i ∪ {0} = c ‘ i := mem_ext fun x ↦ by
          simp only [mem_union_iff, mem_singleton_iff]
          exact ⟨fun h ↦ h.elim id fun he ↦ he.symm ▸ h0ci, Or.inl⟩
        have hCardEq : card ((c ‘ i) ^ μ) = hartogs (c ‘ i) :=
          IsCardinal.eq_of_cardEQ (hAC.card_spec _).1 (hartogs_isCardinal _)
            ((hAC.card_spec _).2.trans hCP)
        rw [← value_eq_of_kpair_mem hq hfa, hv f hf i hiμ]
        have hout := range_subset_of_mem_function (hE i hiμ).2 _
          (value_mem_range (hE i hiμ).2 (truncatedFunction_mem f (c ‘ i) μ))
        rwa [hAi, hCardEq] at hout
  exact (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hq, hinj, rfl⟩).le.trans hQ

theorem normal_sequence_power_cardLE_successor (hAC : HasChoice V) {c μ κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hμ : IsCardinal μ) (hreg : IsRegular μ) (hωμ : (ω : V) ∈ μ)
    (hc : IsNormalOrdinalFunction c μ κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ μ, IsCardinal (c ‘ i)) (hs : SmallBasePowers κ μ)
    (hlocal : ∀ i ∈ μ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ μ ≤# hartogs κ := by
  obtain ⟨C, hC, _⟩ := normal_sequence_small_powers_club hAC hκ hμ hreg hωμ hc hcof hcard hs
  exact normal_sequence_power_cardLE_successor_of_stationary hAC hκ hωκ hμ hreg hωμ
    hc hcof hcard hs (hC.stationary hμ hreg hωμ) fun i hi ↦ hlocal i (hC.1.2.1 i hi)

/-- A stationary set of local successor values of gimel along a normal cofinal sequence forces
`κ ^ cf(κ) ≋ κ⁺`. -/
theorem power_cofinality_cardEQ_successor_of_stationary_normal_sequence
    (hAC : HasChoice V) {κ c S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := normal_sequence_power_cardLE_successor_of_stationary hAC hκ hωκ
    (cofinality_isCardinal hlim) (cofinality_isRegular hlim) hωcf hc hcof hcard hs hS hlocal
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    fun h ↦ not_cardLE_power_cofinality hκ hωκ (hp.2.ge.trans h)
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

theorem power_cofinality_cardEQ_successor_of_normal_sequence (hAC : HasChoice V) {κ c : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hlocal : ∀ i ∈ cofinality κ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := normal_sequence_power_cardLE_successor hAC hκ hωκ
    (cofinality_isCardinal hlim) (cofinality_isRegular hlim) hωcf hc hcof hcard hs hlocal
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    fun h ↦ not_cardLE_power_cofinality hκ hωκ (hp.2.ge.trans h)
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

theorem gimel_eq_successor_of_stationary_normal_sequence
    (hAC : HasChoice V) {κ c S : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hS : IsStationaryInOrdinal S (cofinality κ))
    (hlocal : ∀ i ∈ S, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    gimel κ = hartogs κ :=
  IsCardinal.eq_of_cardEQ (hAC.gimel_spec κ).1 (hartogs_isCardinal κ)
    ((hAC.gimel_spec κ).2.trans
      (power_cofinality_cardEQ_successor_of_stationary_normal_sequence
        hAC hκ hωκ hωcf hs hc hcof hcard hS hlocal))

theorem gimel_eq_successor_of_normal_sequence (hAC : HasChoice V) {κ c : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hωcf : (ω : V) ∈ cofinality κ)
    (hs : SmallBasePowers κ (cofinality κ))
    (hc : IsNormalOrdinalFunction c (cofinality κ) κ) (hcof : IsCofinal (range c) κ)
    (hcard : ∀ i ∈ cofinality κ, IsCardinal (c ‘ i))
    (hlocal : ∀ i ∈ cofinality κ, (c ‘ i) ^ cofinality (c ‘ i) ≋ hartogs (c ‘ i)) :
    gimel κ = hartogs κ :=
  IsCardinal.eq_of_cardEQ (hAC.gimel_spec κ).1 (hartogs_isCardinal κ)
    ((hAC.gimel_spec κ).2.trans
      (power_cofinality_cardEQ_successor_of_normal_sequence
        hAC hκ hωκ hωcf hs hc hcof hcard hlocal))

/-! ### Reduction of SCH to countable cofinality and Silver's theorem -/

/-- The countable-cofinality fragment of the Singular Cardinals Hypothesis. -/
def HasCountableCofinalitySCH (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∀ κ : V, IsCardinal κ → (ω : V) ∈ κ → cofinality κ = ω →
    (2 : V) ^ (ω : V) <# κ → κ ^ (ω : V) ≋ hartogs κ

theorem HasSCH.countableCofinality (hS : HasSCH V) : HasCountableCofinalitySCH V :=
  fun _ hκ hωκ hcf hb ↦ by
    have hb' : (2 : V) ^ cofinality _ <# _ := hcf.symm ▸ hb
    simpa only [hcf] using hS.power_cofinality hκ (hκ.1.transitive _ hωκ) hb'

theorem smallBasePowers_of_SCH_below (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hb : (2 : V) ^ μ <# κ)
    (hBelow : ∀ ρ ∈ κ, IsCardinal ρ → (ω : V) ⊆ ρ →
      (2 : V) ^ cofinality ρ <# ρ → ρ ^ cofinality ρ ≋ hartogs ρ) :
    SmallBasePowers κ μ := fun ν hνκ hν ↦ by
  have : IsOrdinal ν := hν.1
  have : IsOrdinal μ := hμ.1
  by_cases hνμ : ν ⊆ μ
  · have hle := function_cardLE_two_pow_of_subsets hμ hωμ hνμ (subset_refl μ)
    exact ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
  have hμν : μ ⊆ ν := (IsOrdinal.subset_or_supset ν μ).resolve_left hνμ
  have hων := subset_trans hωμ hμν
  rcases hAC.power_cardEQ_trichotomy hν hων hμ hωμ with he | he | ⟨ρ, hρ, hμρ, hρν, hCμ, he⟩
  · exact ⟨he.le.trans hb.1, fun h ↦ hb.2 (h.trans he.le)⟩
  · have hlt := (cardLT_iff_mem_of_isCardinal hν hκ.1).mpr hνκ
    exact ⟨he.le.trans hlt.1, fun h ↦ hlt.2 (h.trans he.le)⟩
  · have hρκ : ρ ∈ κ := by
      have : IsOrdinal ρ := hρ.1
      exact (IsOrdinal.subset_iff.mp hρν).elim (fun hh ↦ hh.symm ▸ hνκ) (hκ.1.1.transitive _ hνκ _)
    have hωρ := subset_trans hωμ (hρ.1.transitive _ hμρ)
    have hlim := isLimitOrdinal_of_isCardinal_of_ω_subset hρ hωρ
    have hC := cofinality_isCardinal hlim
    have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hlim)
    have hBinary := function_cardLE_of_domain_subset (X := (2 : V)) ⟨0, by simp⟩ hCμ
    by_cases hLarge : ρ ≤# (2 : V) ^ cofinality ρ
    · have hTwo : (2 : V) ≤# ρ := cardLE_of_subset
        (subset_trans (isCardinal_ω.1.transitive _ two_mem_ω) hωρ)
      have hAbsorb := function_cardEQ_two_pow_of_cardLE hC hωC hTwo hLarge
      have hle := he.le.trans ((hAC.gimel_spec ρ).2.le.trans (hAbsorb.le.trans hBinary))
      exact ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
    · have hs : (2 : V) ^ cofinality ρ <# ρ := by
        refine ⟨?_, hLarge⟩
        have hp := hAC.card_spec ((2 : V) ^ cofinality ρ)
        have : IsOrdinal (card ((2 : V) ^ cofinality ρ)) := hp.1.1
        have : IsOrdinal ρ := hρ.1
        rcases IsOrdinal.subset_or_supset (card ((2 : V) ^ cofinality ρ)) ρ with h | h
        · exact hp.2.ge.trans (cardLE_of_subset h)
        · exact (hLarge ((cardLE_of_subset h).trans hp.2.le)).elim
      have hEq := he.trans ((hAC.gimel_spec ρ).2.trans (hBelow ρ hρκ hρ hωρ hs))
      have hlt :=
        (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal ρ) hκ.1).mpr (hκ.hartogs_mem hρκ)
      exact ⟨hEq.le.trans hlt.1, fun h ↦ hlt.2 (h.trans hEq.le)⟩

theorem HasCountableCofinalitySCH.power_cofinality_of_smallBasePowers
    (hS : HasCountableCofinalitySCH V) (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hωcf : (ω : V) ∈ cofinality κ)
    (hb : (2 : V) ^ cofinality κ <# κ)
    (hs : SmallBasePowers κ (cofinality κ)) :
    κ ^ cofinality κ ≋ hartogs κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hμ := cofinality_isCardinal hl
  have hr := cofinality_isRegular hl
  have hωμ := hμ.1.transitive _ hωcf
  have hκL := hAC.isLimitCardinal_of_small_powers_of_cofinality_le hκ hωκ hμ hs (subset_refl _)
  obtain ⟨c, hc, hcof, hcard⟩ := hκL.exists_normal_cofinal_cardinal_sequence hAC hωcf
  have hp := hAC.card_spec ((2 : V) ^ (ω : V))
  have hle : (2 : V) ^ (ω : V) ≤# (2 : V) ^ cofinality κ :=
    function_cardLE_of_domain_subset ⟨0, by simp⟩ hωμ
  have hbω : (2 : V) ^ (ω : V) <# κ := ⟨hle.trans hb.1, fun h ↦ hb.2 (h.trans hle)⟩
  have hbκ : card ((2 : V) ^ (ω : V)) ∈ κ :=
    (cardLT_iff_mem_of_isCardinal hp.1 hκ).mp
      ⟨hp.2.le.trans hbω.1, fun h ↦ hbω.2 (h.trans hp.2.le)⟩
  obtain ⟨S, hStat, hTerms⟩ := hc.stationary_countable_cofinality_above hcof hμ hr hωcf hbκ
  refine power_cofinality_cardEQ_successor_of_stationary_normal_sequence
    hAC hκ hωκ hωcf hs hc hcof hcard hStat fun i hi ↦ ?_
  obtain ⟨_, hcf, hbi⟩ := hTerms i hi
  have hci := hcard i (hStat.2.1 i hi)
  have hlt := (cardLT_iff_mem_of_isCardinal hp.1 hci).mpr hbi
  have hbi' : (2 : V) ^ (ω : V) <# c ‘ i :=
    ⟨hp.2.ge.trans hlt.1, fun h ↦ hlt.2 (h.trans hp.2.ge)⟩
  rw [hcf]
  exact hS _ hci (exponent_mem_of_binary_power_cardLT isCardinal_ω hci hbi') hcf hbi'

/-- Under choice, the countable-cofinality fragment implies the full SCH. -/
theorem HasCountableCofinalitySCH.hasSCH (hS : HasCountableCofinalitySCH V)
    (hAC : HasChoice V) : HasSCH V := by
  refine hasSCH_iff_binary_power.mpr ?_
  let P : V → Prop := fun κ ↦ IsCardinal κ → (ω : V) ⊆ κ →
    (2 : V) ^ cofinality κ <# κ → κ ^ cofinality κ ≋ hartogs κ
  have hP : ℒₛₑₜ-predicate[V] P := by dsimp [P]; definability
  have hall : ∀ κ : Ordinal V, P κ.val := by
    apply transfinite_induction (P := P) hP
    intro α ih hκ hωκ hb
    have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    have hμ := cofinality_isCardinal hl
    have hωμ := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hl)
    have hcfκ := exponent_mem_of_binary_power_cardLT hμ hκ hb
    have hκL : IsLimitCardinal α.val := by
      by_contra hn
      have hr : cofinality α.val = α.val := hAC.regular_of_not_limitCardinal hκ hωκ hn
      rw [hr] at hcfκ
      exact mem_irrefl α.val hcfκ
    by_cases he : cofinality α.val = (ω : V)
    · have hωα : (ω : V) ∈ α.val := he ▸ hcfκ
      have hb' : (2 : V) ^ (ω : V) <# α.val := he ▸ hb
      simpa only [he] using hS α.val hκ hωα he hb'
    have hωcf : (ω : V) ∈ cofinality α.val := by
      have : IsOrdinal (cofinality α.val) := hμ.1
      exact (IsOrdinal.subset_iff.mp hωμ).elim (fun hh ↦ (he hh.symm).elim) id
    have hs : SmallBasePowers α.val (cofinality α.val) :=
      smallBasePowers_of_SCH_below hAC hκL hμ hωμ hb fun ρ hρα hρ hωρ hbρ ↦
        ih ⟨ρ, hρ.1⟩ (Ordinal.lt_def.mpr hρα) hρ hωρ hbρ
    exact hS.power_cofinality_of_smallBasePowers hAC hκ hωκ hωcf hb hs
  exact fun κ hκ hωκ hb ↦ hall ⟨κ, hκ.1⟩ hκ hωκ hb

theorem hasSCH_iff_countableCofinalitySCH (hAC : HasChoice V) :
    HasSCH V ↔ HasCountableCofinalitySCH V :=
  ⟨HasSCH.countableCofinality, fun h ↦ h.hasSCH hAC⟩

/-- GCH restricted to infinite cardinals strictly below `κ`. -/
def HasGCHBelow (κ : V) : Prop :=
  ∀ μ ∈ κ, IsCardinal μ → (ω : V) ⊆ μ → (2 : V) ^ μ ≋ hartogs μ

instance HasGCHBelow.definable : ℒₛₑₜ-predicate[V] (HasGCHBelow (V := V)) := by
  unfold HasGCHBelow; definability

theorem HasGCH.below (hG : HasGCH V) (κ : V) : HasGCHBelow κ :=
  fun _ _ hμ hωμ ↦ hG.two_power hμ hωμ

theorem HasGCHBelow.strongLimit {κ : V} (hG : HasGCHBelow κ)
    (hκ : IsLimitCardinal κ) : IsStrongLimitCardinal κ :=
  ⟨hκ.1, hκ.2.1, fun μ hμκ hμ ↦ by
    have : IsOrdinal μ := hμ.1
    rcases IsOrdinal.mem_trichotomy μ (ω : V) with hf | he | hi
    · exact ((IsFinite.of_mem_ω two_mem_ω).function_nat hf).cardLT_of_omega_subset hκ.2.1
    · have he' := hG μ hμκ hμ (he ▸ subset_refl _)
      have hs := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal μ) hκ.1).mpr (hκ.hartogs_mem hμκ)
      exact ⟨he'.le.trans hs.1, fun h ↦ hs.2 (h.trans he'.le)⟩
    · have he' := hG μ hμκ hμ (hμ.1.transitive _ hi)
      have hs := (cardLT_iff_mem_of_isCardinal (hartogs_isCardinal μ) hκ.1).mpr (hκ.hartogs_mem hμκ)
      exact ⟨he'.le.trans hs.1, fun h ↦ hs.2 (h.trans he'.le)⟩⟩

theorem power_cofinality_cardEQ_successor_of_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTwo : (2 : V) ^ κ ≋ hartogs κ) : κ ^ cofinality κ ≋ hartogs κ := by
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hu := (function_cardLE_two_pow_base hκ hωκ (cofinality_subset hl)).trans hTwo.le
  have hp := hAC.card_spec (κ ^ cofinality κ)
  have hlow := hartogs_least κ (card (κ ^ cofinality κ)) hp.1.1
    fun h ↦ not_cardLE_power_cofinality hκ hωκ (hp.2.ge.trans h)
  exact ⟨hu, (cardLE_of_subset hlow).trans hp.2.le⟩

/-- **Silver's theorem**: GCH below a singular cardinal `κ` of uncountable cofinality implies GCH
at `κ`. -/
theorem HasGCHBelow.two_power_cardEQ_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    (2 : V) ^ κ ≋ hartogs κ := by
  have hκL : IsLimitCardinal κ := by
    by_contra hn
    have hr : cofinality κ = κ := hAC.regular_of_not_limitCardinal hκ hωκ hn
    rw [hr] at hSing
    exact mem_irrefl κ hSing
  have hStrong := hG.strongLimit hκL
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hμ := cofinality_isCardinal hl
  have hr := cofinality_isRegular hl
  have hs : SmallBasePowers κ (cofinality κ) :=
    fun ν hνκ hν ↦ hStrong.power_cardLT hν hνκ hμ hSing
  obtain ⟨c, hc, hcof, hcard⟩ := hκL.exists_normal_cofinal_cardinal_sequence hAC hωcf
  have hωκ' : (ω : V) ∈ κ := hκ.1.transitive _ hSing _ hωcf
  obtain ⟨S, hStat, hTerms⟩ := hc.stationary_countable_cofinality_above hcof hμ hr hωcf hωκ'
  have hGim : κ ^ cofinality κ ≋ hartogs κ :=
    power_cofinality_cardEQ_successor_of_stationary_normal_sequence
      hAC hκ hωκ hωcf hs hc hcof hcard hStat fun i hi ↦ by
        have hiμ := hStat.2.1 i hi
        have hci := hcard i hiμ
        have hωci := hci.1.transitive _ (hTerms i hi).2.2
        have hciκ := range_subset_of_mem_function hc.2.2.1.1 _ (value_mem_range hc.2.2.1.1 hiμ)
        exact power_cofinality_cardEQ_successor_of_two_power hAC hci hωci (hG _ hciκ hci hωci)
  exact (hAC.strongLimit_two_power_cardEQ hStrong).trans hGim

theorem HasGCHBelow.powerSet_cardEQ_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    ℘ κ ≋ hartogs κ :=
  (two_pow_cardEQ_power κ).symm.trans (hG.two_power_cardEQ_successor hAC hκ hωκ hSing hωcf)

theorem HasGCHBelow.card_two_power_eq_successor (hAC : HasChoice V) {κ : V}
    (hG : HasGCHBelow κ) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hSing : cofinality κ ∈ κ) (hωcf : (ω : V) ∈ cofinality κ) :
    card ((2 : V) ^ κ) = hartogs κ :=
  card_eq_of_cardinal_equinumerous (hartogs_isCardinal κ)
    (hG.two_power_cardEQ_successor hAC hκ hωκ hSing hωcf)

end FFL.FirstOrder.SetTheory
