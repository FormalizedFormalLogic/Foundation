module

public import Foundation.FirstOrder.SetTheory.Partition.DeltaSystem
public import Foundation.FirstOrder.SetTheory.Tree.SuslinNormal

/-!
# Equivalence of Suslin Trees and Suslin Lines

This file proves the equivalence between the existence of a Suslin tree and the existence of a
Suslin line in `ZFC`:
- domain and range cardinality bounds for arbitrary relations (`HasChoice.domain_cardLE`,
  `HasChoice.relation_range_cardLE`, `HasChoice.relation_endpoints_cardLE`);
- Suslin lines (`IsOrderOpenInterval`, `HasCountableIntervalCondition`, `IsSuslinLine`), closed
  intervals and endpoint-avoiding nesting (`orderClosedInterval`, `endpointInterval`,
  `HasEndpointAvoidance`, `IsSuslinLine.exists_endpoint_avoiding_sequence`);
- reverse-inclusion interval trees of a Suslin line (`intervalSequenceOrder`,
  `IsSuslinLine.intervalOrder_antichains_countable`,
  `IsDenselyOrderedOn.countable_increasing_family`,
  `IsSuslinLine.intervalOrder_chains_countable`, `IsSuslinLine.exists_suslinTree`);
- lexicographic branch orders of a rationally-labeled normal Suslin tree (`BranchLexLT`,
  `treeBranchOrder`, `HasRationalSuccessorLabels.branchOrder_dense`,
  `IsSuslinTree.branchOrder_countableIntervalCondition`,
  `IsSuslinTree.branchOrder_isSuslinLine`);
- the main equivalence (`exists_suslinLine_iff_exists_suslinTree`).

## References
- [Jec03], Theorem 9.19 (Suslin's Problem: Equivalence of Suslin Lines and Suslin Trees).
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

/-! ### Relation endpoint cardinality bounds -/

/-- Choosing one pair above each first coordinate bounds the domain by the relation. -/
theorem HasChoice.domain_cardLE (hAC : HasChoice V) (A : V) : domain A ≤# A := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation (domain A) A
    (fun x p ↦ kpair.π₁ p = x) (by zdef) fun x hx ↦ by
      obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
      exact ⟨⟨x, y⟩ₖ, hxy, by simp⟩
  refine ⟨f, hf, fun x y p hxp hyp ↦ ?_⟩
  have hx := hs x (mem_of_mem_functions hf hxp).1
  have hy := hs y (mem_of_mem_functions hf hyp).1
  rw [value_eq_of_kpair_mem hf hxp] at hx
  rw [value_eq_of_kpair_mem hf hyp] at hy
  exact hx.symm.trans hy

/-- Choosing one pair below each second coordinate bounds the range of any relation. -/
theorem HasChoice.relation_range_cardLE (hAC : HasChoice V) (A : V) : range A ≤# A := by
  obtain ⟨f, hf, hs⟩ := hAC.select_definable_relation (range A) A
    (fun x p ↦ kpair.π₂ p = x) (by zdef) fun x hx ↦ by
      obtain ⟨y, hyx⟩ := mem_range_iff.mp hx
      exact ⟨⟨y, x⟩ₖ, hyx, by simp⟩
  refine ⟨f, hf, fun x y p hxp hyp ↦ ?_⟩
  have hx := hs x (mem_of_mem_functions hf hxp).1
  have hy := hs y (mem_of_mem_functions hf hyp).1
  rw [value_eq_of_kpair_mem hf hxp] at hx
  rw [value_eq_of_kpair_mem hf hyp] at hy
  exact hx.symm.trans hy

theorem HasChoice.relation_endpoints_cardLE (hAC : HasChoice V) {A κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hA : A ≤# κ) :
    domain A ∪ range A ≤# κ :=
  hAC.union_cardLE_of_bound hκ hωκ ((hAC.domain_cardLE A).trans hA)
    ((hAC.relation_range_cardLE A).trans hA)

/-! ### Suslin lines and closed-interval nesting -/

/-- A nonempty open interval `(a, b)` in `(X, R)`. -/
def IsOrderOpenInterval (R X U : V) : Prop :=
  IsNonempty U ∧ ∃ a ∈ X, ∃ b ∈ X, U = orderOpenInterval R X a b

instance IsOrderOpenInterval.definable : ℒₛₑₜ-relation₃[V] IsOrderOpenInterval := by
  unfold IsOrderOpenInterval
  zdef

/-- Every pairwise disjoint family of nonempty open intervals is countable. -/
def HasCountableIntervalCondition (R X : V) : Prop :=
  ∀ F, (∀ U ∈ F, IsOrderOpenInterval R X U) →
    (∀ U ∈ F, ∀ W ∈ F, U ≠ W → U ∩ W = ∅) → F ≤# (ω : V)

instance HasCountableIntervalCondition.definable :
    ℒₛₑₜ-relation[V] HasCountableIntervalCondition := by
  unfold HasCountableIntervalCondition
  zdef

/-- A Suslin line: densely linearly ordered, ccc for open intervals, and nonseparable. -/
def IsSuslinLine (R X : V) : Prop :=
  IsDenselyOrderedOn R X ∧ HasCountableIntervalCondition R X ∧
    ∀ D, D ≤# (ω : V) → ¬ IsOrderDenseSubset R X D

instance IsSuslinLine.definable : ℒₛₑₜ-relation[V] IsSuslinLine := by
  unfold IsSuslinLine
  zdef

theorem IsSuslinLine.no_countable_topologically_dense_subset {R X D : V}
    (h : IsSuslinLine R X) (hD : D ≤# (ω : V)) : ¬ IsDense (orderSpace R X) D :=
  fun hd ↦ h.2.2 D hD (hd.orderDenseSubset h.1)

theorem IsSuslinLine.orderSpace_isTopologicalSpace {R X : V} (_h : IsSuslinLine R X) :
    IsTopologicalSpace (orderSpace R X) := SetTheory.orderSpace_isTopologicalSpace R X

/-- Closed intervals `[a, b]` using the strict order `R`, with endpoints explicitly included. -/
noncomputable def orderClosedInterval (R X a b : V) : V :=
  sep X (fun x ↦ (x = a ∨ ⟨a, x⟩ₖ ∈ R) ∧ (x = b ∨ ⟨x, b⟩ₖ ∈ R)) (by zdef)

@[simp] theorem mem_orderClosedInterval {R X a b x : V} :
    x ∈ orderClosedInterval R X a b ↔
      x ∈ X ∧ (x = a ∨ ⟨a, x⟩ₖ ∈ R) ∧ (x = b ∨ ⟨x, b⟩ₖ ∈ R) := mem_sep_iff

instance orderClosedInterval.definable : ℒₛₑₜ-function₄[V] orderClosedInterval := by
  have hd : ℒₛₑₜ-relation₅[V] (fun y R X a b ↦
    ∀ x, x ∈ y ↔ x ∈ X ∧ (x = a ∨ ⟨a, x⟩ₖ ∈ R) ∧
      (x = b ∨ ⟨x, b⟩ₖ ∈ R)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = orderClosedInterval (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_orderClosedInterval]

theorem orderClosedInterval_endpoints {R X a b : V}
    (ha : a ∈ X) (hb : b ∈ X) (hab : ⟨a, b⟩ₖ ∈ R) :
    a ∈ orderClosedInterval R X a b ∧ b ∈ orderClosedInterval R X a b :=
  ⟨mem_orderClosedInterval.mpr ⟨ha, Or.inl rfl, Or.inr hab⟩,
    mem_orderClosedInterval.mpr ⟨hb, Or.inr hab, Or.inl rfl⟩⟩

theorem orderClosedInterval_subset_open {R X a b c d : V}
    (hR : IsStrictLinearOrderOn R X) (ha : a ∈ X) (hb : b ∈ X)
    (hc : c ∈ X) (hd : d ∈ X) (hac : ⟨a, c⟩ₖ ∈ R) (hdb : ⟨d, b⟩ₖ ∈ R) :
    orderClosedInterval R X c d ⊆ orderOpenInterval R X a b := by
  intro x hx
  obtain ⟨hxX, hcx, hxd⟩ := mem_orderClosedInterval.mp hx
  refine mem_orderOpenInterval.mpr ⟨hxX, ?_, ?_⟩
  · rcases hcx with rfl | hcx
    · exact hac
    · exact hR.trans ha hc hxX hac hcx
  · rcases hxd with rfl | hxd
    · exact hdb
    · exact hR.trans hxX hd hb hxd hdb

/-- An interval meeting an older interval but avoiding both its endpoints lies strictly inside. -/
theorem orderClosedInterval_inside_of_meets_of_avoids_endpoints
    {R X a b c d x : V} (hR : IsStrictLinearOrderOn R X)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hx : x ∈ orderClosedInterval R X a b)
    (hy : x ∈ orderClosedInterval R X c d)
    (hna : a ∉ orderClosedInterval R X c d)
    (hnb : b ∉ orderClosedInterval R X c d) :
    orderClosedInterval R X c d ⊆ orderOpenInterval R X a b := by
  obtain ⟨hxX, hax, hxb⟩ := mem_orderClosedInterval.mp hx
  obtain ⟨_, hcx, hxd⟩ := mem_orderClosedInterval.mp hy
  have had : a = d ∨ ⟨a, d⟩ₖ ∈ R := by
    rcases hax with rfl | hax
    · exact hxd
    · rcases hxd with rfl | hxd
      · exact Or.inr hax
      · exact Or.inr (hR.trans ha hxX hd hax hxd)
  have hcb : b = c ∨ ⟨c, b⟩ₖ ∈ R := by
    rcases hcx with rfl | hcx
    · rcases hxb with hh | hh
      · exact Or.inl hh.symm
      · exact Or.inr hh
    · rcases hxb with rfl | hxb
      · exact Or.inr hcx
      · exact Or.inr (hR.trans hc hxX hb hcx hxb)
  have hac : ⟨a, c⟩ₖ ∈ R := by
    rcases hR.trichotomy ha hc with hh | hh | hh
    · exact hh
    · exact False.elim (hna (mem_orderClosedInterval.mpr ⟨ha, Or.inl hh, had⟩))
    · exact False.elim (hna (mem_orderClosedInterval.mpr ⟨ha, Or.inr hh, had⟩))
  have hdb : ⟨d, b⟩ₖ ∈ R := by
    rcases hR.trichotomy hd hb with hh | hh | hh
    · exact hh
    · exact False.elim (hnb (mem_orderClosedInterval.mpr ⟨hb, hcb, Or.inl hh.symm⟩))
    · exact False.elim (hnb (mem_orderClosedInterval.mpr ⟨hb, hcb, Or.inr hh⟩))
  exact orderClosedInterval_subset_open hR ha hb hc hd hac hdb

/-- Nonseparability supplies an open gap avoiding any countable set. -/
theorem IsSuslinLine.exists_open_gap {R X D : V} (h : IsSuslinLine R X)
    (hDX : D ⊆ X) (hD : D ≤# (ω : V)) :
    ∃ a ∈ X, ∃ b ∈ X, ⟨a, b⟩ₖ ∈ R ∧
      ∀ x ∈ orderOpenInterval R X a b, x ∉ D := by
  by_contra hn
  apply h.2.2 D hD
  refine ⟨hDX, fun a ha b hb hab ↦ ?_⟩
  by_contra hm
  exact hn ⟨a, ha, b, hb, hab, fun x hx hxD ↦ hm ⟨x, hxD, (mem_orderOpenInterval.mp hx).2⟩⟩

/-- Shrinking the open gap gives a nonsingleton closed interval avoiding `D`. -/
theorem IsSuslinLine.exists_closed_gap {R X D : V} (h : IsSuslinLine R X)
    (hDX : D ⊆ X) (hD : D ≤# (ω : V)) :
    ∃ c ∈ X, ∃ d ∈ X, ⟨c, d⟩ₖ ∈ R ∧
      ∀ x ∈ orderClosedInterval R X c d, x ∉ D := by
  obtain ⟨a, ha, b, hb, hab, hgap⟩ := h.exists_open_gap hDX hD
  obtain ⟨c, hc, hac, hcb⟩ := h.1.2 a ha b hb hab
  obtain ⟨d, hd, hcd, hdb⟩ := h.1.2 c hc b hb hcb
  exact ⟨c, hc, d, hd, hcd, fun x hx ↦
    hgap x (orderClosedInterval_subset_open h.1.1 ha hb hc hd hac hdb x hx)⟩

/-- The closed interval encoded by an endpoint pair. -/
noncomputable def endpointInterval (R X p : V) : V :=
  orderClosedInterval R X (kpair.π₁ p) (kpair.π₂ p)

instance endpointInterval.definable : ℒₛₑₜ-function₃[V] endpointInterval := by
  have hd : ℒₛₑₜ-relation₄[V] (fun I R X p ↦ ∀ x, x ∈ I ↔
    x ∈ X ∧ (x = kpair.π₁ p ∨ ⟨kpair.π₁ p, x⟩ₖ ∈ R) ∧
      (x = kpair.π₂ p ∨ ⟨x, kpair.π₂ p⟩ₖ ∈ R)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = endpointInterval (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, endpointInterval, mem_orderClosedInterval]

@[simp] theorem endpointInterval_pair (R X a b : V) :
    endpointInterval R X ⟨a, b⟩ₖ = orderClosedInterval R X a b := by
  simp only [endpointInterval, kpair.π₁_kpair, kpair.π₂_kpair]

/-- Later intervals avoid every endpoint used at an earlier stage. -/
def HasEndpointAvoidance (R X F θ : V) : Prop :=
  ∀ i ∈ θ, ∀ x ∈ endpointInterval R X (F ‘ i),
    x ∉ domain (F “ i) ∪ range (F “ i)

instance HasEndpointAvoidance.definable : ℒₛₑₜ-relation₄[V] HasEndpointAvoidance := by
  unfold HasEndpointAvoidance
  zdef

/-- A Suslin line supplies `ω₁` distinct closed intervals avoiding all earlier endpoints. -/
theorem IsSuslinLine.exists_endpoint_avoiding_sequence {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ F ∈ R ^ hartogs (ω : V), Injective F ∧
      HasEndpointAvoidance R X F (hartogs (ω : V)) := by
  let D := subsetsBelowCardinality R (hartogs (ω : V))
  let Next : V → V → Prop := fun A p ↦ p ∉ A ∧
    ∀ x ∈ endpointInterval R X p, x ∉ domain A ∪ range A
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; zdef
  have ht : ∀ A ∈ D, ∃ p ∈ R, Next A p := by
    intro A hA
    obtain ⟨hAR, μ, hμ, _, he⟩ := mem_subsetsBelowCardinality.mp hA
    have hCount : A ≤# (ω : V) := he.le.trans (cardLE_of_mem_hartogs hμ)
    have hProd : A ⊆ X ×ˢ X := subset_trans hAR h.1.1.1
    have hDX : domain A ∪ range A ⊆ X := fun x hx ↦
      (mem_union_iff.mp hx).elim
        (domain_subset_of_subset_prod hProd x) (range_subset_of_subset_prod hProd x)
    obtain ⟨a, ha, b, hb, hab, hgap⟩ := h.exists_closed_gap hDX
      (hAC.relation_endpoints_cardLE isCardinal_ω (subset_refl _) hCount)
    refine ⟨⟨a, b⟩ₖ, hab, ?_, ?_⟩
    · intro hp
      exact hgap a (orderClosedInterval_endpoints ha hb hab).1
        (mem_union_iff.mpr (Or.inl (mem_domain_iff.mpr ⟨b, hp⟩)))
    · simpa only [endpointInterval_pair] using hgap
  obtain ⟨g, hg, hs⟩ := hAC.select_definable_relation D R Next hd ht
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_ordinal_sequence hAC hg fun A hA ↦ (hs A hA).1
  refine ⟨F, hF, hInj, fun i hi ↦ ?_⟩
  rw [(hStep i hi).2]
  exact (hs _ (hStep i hi).1).2

theorem IsStrictLinearOrderOn.endpoint_spec {R X p : V}
    (hR : IsStrictLinearOrderOn R X) (hp : p ∈ R) :
    kpair.π₁ p ∈ X ∧ kpair.π₂ p ∈ X ∧
      ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ ∈ R ∧ p = ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (hR.1 _ hp)
  simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
    (show a ∈ X ∧ b ∈ X ∧ ⟨a, b⟩ₖ ∈ R ∧ ⟨a, b⟩ₖ = ⟨a, b⟩ₖ from ⟨ha, hb, hp, rfl⟩)

theorem IsStrictLinearOrderOn.endpointInterval_endpoints {R X p : V}
    (hR : IsStrictLinearOrderOn R X) (hp : p ∈ R) :
    kpair.π₁ p ∈ endpointInterval R X p ∧ kpair.π₂ p ∈ endpointInterval R X p := by
  have hs := hR.endpoint_spec hp
  exact orderClosedInterval_endpoints hs.1 hs.2.1 hs.2.2.1

theorem HasEndpointAvoidance.earlier_endpoints {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j) :
    kpair.π₁ (F ‘ i) ∉ endpointInterval R X (F ‘ j) ∧
      kpair.π₂ (F ‘ i) ∉ endpointInterval R X (F ‘ j) := by
  obtain ⟨p, hp, hip⟩ := exists_of_mem_function hF i hi
  have hv := value_eq_of_kpair_mem hF hip
  have hpI : F ‘ i ∈ (F “ j) := hv.symm ▸ mem_image_iff.mpr ⟨i, hij, hip⟩
  have hs := hR.endpoint_spec (hv.symm ▸ hp)
  have hpI' : ⟨kpair.π₁ (F ‘ i), kpair.π₂ (F ‘ i)⟩ₖ ∈ (F “ j) := hs.2.2.2 ▸ hpI
  exact ⟨fun hx ↦ h j hj _ hx (mem_union_iff.mpr (Or.inl (mem_domain_iff.mpr ⟨_, hpI'⟩))),
    fun hx ↦ h j hj _ hx (mem_union_iff.mpr (Or.inr (mem_range_iff.mpr ⟨_, hpI'⟩)))⟩

theorem HasEndpointAvoidance.not_earlier_subset {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j) :
    ¬ endpointInterval R X (F ‘ i) ⊆ endpointInterval R X (F ‘ j) := fun hs ↦
  (h.earlier_endpoints hR hF hi hj hij).1
    (hs _ (hR.endpointInterval_endpoints
      (range_subset_of_mem_function hF _ (value_mem_range hF hi))).1)

theorem HasEndpointAvoidance.meeting_nested {R X F θ i j x : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ) (hij : i ∈ j)
    (hxi : x ∈ endpointInterval R X (F ‘ i))
    (hxj : x ∈ endpointInterval R X (F ‘ j)) :
    endpointInterval R X (F ‘ j) ⊆
      orderOpenInterval R X (kpair.π₁ (F ‘ i)) (kpair.π₂ (F ‘ i)) := by
  have hiS := hR.endpoint_spec (range_subset_of_mem_function hF _ (value_mem_range hF hi))
  have hjS := hR.endpoint_spec (range_subset_of_mem_function hF _ (value_mem_range hF hj))
  have hn := h.earlier_endpoints hR hF hi hj hij
  exact orderClosedInterval_inside_of_meets_of_avoids_endpoints hR
    hiS.1 hiS.2.1 hjS.1 hjS.2.1 hxi hxj hn.1 hn.2

theorem orderOpenInterval_subset_closed (R X a b : V) :
    orderOpenInterval R X a b ⊆ orderClosedInterval R X a b := fun _ hx ↦ by
  have hh := mem_orderOpenInterval.mp hx
  exact mem_orderClosedInterval.mpr ⟨hh.1, Or.inr hh.2.1, Or.inr hh.2.2⟩

/-- Inclusion of distinct intervals can only point backwards in the enumeration. -/
theorem HasEndpointAvoidance.subset_index_le {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) (hi : i ∈ θ) (hj : j ∈ θ)
    (hs : endpointInterval R X (F ‘ j) ⊆ endpointInterval R X (F ‘ i)) :
    i = j ∨ i ∈ j := by
  rcases hθ.trichotomy i hi j hj with hij | he | hji
  · exact Or.inr hij
  · exact Or.inl he
  · exact (h.not_earlier_subset hR hF hj hi hji hs).elim

/-! ### Countable interval families and the interval tree of a Suslin line -/

/-- Indexed form of the countable interval condition. -/
theorem HasCountableIntervalCondition.countable_index_set {R X f A : V}
    (h : HasCountableIntervalCondition R X) (hf : f ∈ (℘ X) ^ A)
    (hOpen : ∀ a ∈ A, IsOrderOpenInterval R X (f ‘ a))
    (hDisj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → (f ‘ a) ∩ (f ‘ b) = ∅) :
    A ≤# (ω : V) := by
  have hRange : range f ≤# (ω : V) := by
    apply h (range f)
    · intro U hU
      obtain ⟨a, haU⟩ := mem_range_iff.mp hU
      exact (value_eq_of_kpair_mem hf haU) ▸ hOpen a (mem_of_mem_functions hf haU).1
    · intro U hU W hW hne
      obtain ⟨a, haU⟩ := mem_range_iff.mp hU
      obtain ⟨b, hbW⟩ := mem_range_iff.mp hW
      have ha := (mem_of_mem_functions hf haU).1
      have hb := (mem_of_mem_functions hf hbW).1
      have hvU := value_eq_of_kpair_mem hf haU
      have hvW := value_eq_of_kpair_mem hf hbW
      have hab : a ≠ b := fun he ↦ hne (hvU.symm.trans (he ▸ hvW))
      simpa only [hvU, hvW] using hDisj a ha b hb hab
  apply (show A ≤# range f from ⟨f, mem_function_range_of_mem_function hf, ?_⟩).trans hRange
  intro a b U haU hbU
  by_contra hne
  have ha := (mem_of_mem_functions hf haU).1
  have hb := (mem_of_mem_functions hf hbU).1
  have hvU := value_eq_of_kpair_mem hf haU
  have hvW := value_eq_of_kpair_mem hf hbU
  obtain ⟨x, hx⟩ := (hOpen a ha).1
  have hxb : x ∈ f ‘ b := hvW.symm ▸ (hvU ▸ hx)
  have hxI := mem_inter_iff.mpr ⟨hx, hxb⟩
  rw [hDisj a ha b hb hne] at hxI
  exact not_mem_empty hxI

/-- The open interval `(π₁ p, π₂ p)` encoded by an endpoint pair. -/
noncomputable def endpointInterior (R X p : V) : V :=
  orderOpenInterval R X (kpair.π₁ p) (kpair.π₂ p)

instance endpointInterior.definable : ℒₛₑₜ-function₃[V] endpointInterior := by
  have hd : ℒₛₑₜ-relation₄[V] (fun U R X p ↦ ∀ x, x ∈ U ↔
    x ∈ X ∧ ⟨kpair.π₁ p, x⟩ₖ ∈ R ∧ ⟨x, kpair.π₂ p⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = endpointInterior (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, endpointInterior, mem_orderOpenInterval]

theorem endpointInterior_subset (R X p : V) : endpointInterior R X p ⊆ X :=
  fun _ hx ↦ (mem_orderOpenInterval.mp hx).1

theorem endpointInterior_subset_interval (R X p : V) :
    endpointInterior R X p ⊆ endpointInterval R X p :=
  orderOpenInterval_subset_closed _ _ _ _

theorem IsDenselyOrderedOn.endpointInterior_isOpenInterval {R X p : V}
    (h : IsDenselyOrderedOn R X) (hp : p ∈ R) :
    IsOrderOpenInterval R X (endpointInterior R X p) := by
  have hs := h.1.endpoint_spec hp
  obtain ⟨x, hx, hax, hxb⟩ := h.2 _ hs.1 _ hs.2.1 hs.2.2.1
  exact ⟨⟨x, mem_orderOpenInterval.mpr ⟨hx, hax, hxb⟩⟩, _, hs.1, _, hs.2.1, rfl⟩

/-- A well-ordered strictly increasing family in a dense ccc order is countable. -/
theorem IsDenselyOrderedOn.countable_increasing_family {R X θ A e : V}
    (h : IsDenselyOrderedOn R X) (hCCC : HasCountableIntervalCondition R X)
    (hAC : HasChoice V) (hθ : IsOrdinal θ) (hA : A ⊆ θ) (he : e ∈ X ^ A)
    (hInc : ∀ a ∈ A, ∀ b ∈ A, a ∈ b → ⟨e ‘ a, e ‘ b⟩ₖ ∈ R) : A ≤# (ω : V) := by
  let E := sep A (fun a ↦ ∃ b ∈ A, a ∈ b) (by zdef)
  have hEA : E ⊆ A := sep_subset
  let Next : V → V → Prop := fun a b ↦ a ∈ b ∧ ∀ c ∈ A, a ∈ c → b = c ∨ b ∈ c
  have hd : ℒₛₑₜ-relation[V] Next := by unfold Next; zdef
  have ht : ∀ a ∈ E, ∃ b ∈ A, Next a b := by
    intro a ha
    obtain ⟨_, z, hz, haz⟩ := mem_sep_iff.mp ha
    let B := sep A (fun b ↦ a ∈ b) (by zdef)
    have hBA : B ⊆ A := sep_subset
    have : IsOrdinal θ := hθ
    obtain ⟨b, hb, hLeast⟩ := (wellOrderOn_memRelOn_subset (subset_trans hBA hA)).2
      B (subset_refl _) ⟨z, mem_sep_iff.mpr ⟨hz, haz⟩⟩
    have hb' := mem_sep_iff.mp hb
    refine ⟨b, hb'.1, hb'.2, fun c hc hac ↦ ?_⟩
    rcases hLeast c (mem_sep_iff.mpr ⟨hc, hac⟩) with heq | hbc
    · exact Or.inl heq.symm
    · exact Or.inr (kpair_mem_memRelOn_iff.mp hbc).2.2
  obtain ⟨s, hs, hNext⟩ := hAC.select_definable_relation E A Next hd ht
  have hVal (a : V) (ha : a ∈ A) : e ‘ a ∈ X :=
    range_subset_of_mem_function he _ (value_mem_range he ha)
  have hS (a : V) (ha : a ∈ E) : s ‘ a ∈ A :=
    range_subset_of_mem_function hs _ (value_mem_range hs ha)
  have hgDef : ℒₛₑₜ-function₁[V] (fun a ↦ orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a))) := by zdef
  have hgMap : ∀ a ∈ E, orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a)) ∈ ℘ X :=
    fun _ _ ↦ mem_power_iff.mpr fun _ hx ↦ (mem_orderOpenInterval.mp hx).1
  let g := graphOfDefinable E (℘ X) (fun a ↦ orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a))) hgDef
  have hg : g ∈ (℘ X) ^ E := graphOfDefinable_mem_function hgDef hgMap
  have hgVal (a : V) (ha : a ∈ E) : g ‘ a = orderOpenInterval R X (e ‘ a) (e ‘ (s ‘ a)) :=
    value_graphOfDefinable hgDef hgMap ha
  have hSeparate : ∀ a ∈ E, ∀ b ∈ E, a ∈ b →
      ∀ x, x ∈ g ‘ a → x ∈ g ‘ b → False := by
    intro a ha b hb hab x hxa hxb
    rw [hgVal a ha] at hxa
    rw [hgVal b hb] at hxb
    have hxa' := mem_orderOpenInterval.mp hxa
    have hxb' := mem_orderOpenInterval.mp hxb
    have hxBelow : ⟨x, e ‘ b⟩ₖ ∈ R := by
      rcases (hNext a ha).2 b (hEA _ hb) hab with heq | hlt
      · simpa only [heq] using hxa'.2.2
      · exact h.1.trans hxa'.1 (hVal _ (hS a ha)) (hVal _ (hEA _ hb))
          hxa'.2.2 (hInc _ (hS a ha) _ (hEA _ hb) hlt)
    exact h.1.asymm hxa'.1 (hVal _ (hEA _ hb)) hxBelow hxb'.2.1
  have hCount : E ≤# (ω : V) := by
    apply hCCC.countable_index_set hg
    · intro a ha
      have haX := hVal _ (hEA _ ha)
      have hsX := hVal _ (hS a ha)
      have hlt := hInc _ (hEA _ ha) _ (hS a ha) (hNext a ha).1
      obtain ⟨x, hx, hax, hxs⟩ := h.2 _ haX _ hsX hlt
      rw [hgVal a ha]
      exact ⟨⟨x, mem_orderOpenInterval.mpr ⟨hx, hax, hxs⟩⟩, _, haX, _, hsX, rfl⟩
    · intro a ha b hb hne
      ext x
      constructor
      · intro hx
        have hh := mem_inter_iff.mp hx
        rcases hθ.trichotomy a (hA _ (hEA _ ha)) b (hA _ (hEA _ hb)) with hab | heq | hba
        · exact (hSeparate a ha b hb hab x hh.1 hh.2).elim
        · exact (hne heq).elim
        · exact (hSeparate b hb a ha hba x hh.2 hh.1).elim
      · intro hx
        exact (not_mem_empty hx).elim
  by_cases hLast : ∃ m ∈ A, ∀ b ∈ A, m ∉ b
  · obtain ⟨m, hm, hMax⟩ := hLast
    have hCover : A ⊆ E ∪ {m} := by
      intro a ha
      rcases hθ.trichotomy a (hA _ ha) m (hA _ hm) with ham | heq | hma
      · exact mem_union_iff.mpr (Or.inl (mem_sep_iff.mpr ⟨ha, m, hm, ham⟩))
      · exact mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr heq))
      · exact (hMax a ha hma).elim
    exact (cardLE_of_subset hCover).trans (hAC.union_cardLE_of_bound isCardinal_ω
      (subset_refl _) hCount ((IsFinite.singleton m).cardLE_of_omega_subset (subset_refl _)))
  · apply (cardLE_of_subset (Y := E) ?_).trans hCount
    intro a ha
    refine mem_sep_iff.mpr ⟨ha, ?_⟩
    by_contra hn
    exact hLast ⟨a, ha, fun b hb hab ↦ hn ⟨b, hb, hab⟩⟩

/-- Reverse inclusion of the intervals, with their ordinal indices as nodes. -/
noncomputable def intervalSequenceOrder (R X F θ : V) : V :=
  sep (θ ×ˢ θ) (fun p ↦ endpointInterval R X (F ‘ (kpair.π₂ p)) ⊆
    endpointInterval R X (F ‘ (kpair.π₁ p))) (by zdef)

instance intervalSequenceOrder.definable : ℒₛₑₜ-function₄[V] intervalSequenceOrder := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S R X F θ ↦ ∀ p, p ∈ S ↔
    p ∈ θ ×ˢ θ ∧ endpointInterval R X (F ‘ (kpair.π₂ p)) ⊆
      endpointInterval R X (F ‘ (kpair.π₁ p))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = intervalSequenceOrder (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, intervalSequenceOrder, mem_sep_iff]

@[simp] theorem kpair_mem_intervalSequenceOrder {R X F θ i j : V} :
    ⟨i, j⟩ₖ ∈ intervalSequenceOrder R X F θ ↔ i ∈ θ ∧ j ∈ θ ∧
      endpointInterval R X (F ‘ j) ⊆ endpointInterval R X (F ‘ i) := by
  simp only [intervalSequenceOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem HasEndpointAvoidance.intervalOrder_advances {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hij : ⟨i, j⟩ₖ ∈ intervalSequenceOrder R X F θ) (hne : i ≠ j) : i ∈ j := by
  have hh := kpair_mem_intervalSequenceOrder.mp hij
  exact (h.subset_index_le hR hθ hF hh.1 hh.2.1 hh.2.2).resolve_left hne

theorem HasEndpointAvoidance.intervalOrder_isPartialOrder {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) :
    IsPartialOrderOn (intervalSequenceOrder R X F θ) θ := by
  refine ⟨sep_subset, fun i hi ↦ kpair_mem_intervalSequenceOrder.mpr ⟨hi, hi, subset_refl _⟩,
    ?_, ?_⟩
  · intro i _ j hj hij hji
    by_contra hne
    have hlt := h.intervalOrder_advances hR hθ hF hij hne
    have hgt := h.intervalOrder_advances hR hθ hF hji (Ne.symm hne)
    exact mem_irrefl j ((hθ.of_mem hj).transitive _ hlt _ hgt)
  · intro i hi _ _ k hk hij hjk
    exact kpair_mem_intervalSequenceOrder.mpr ⟨hi, hk,
      subset_trans (kpair_mem_intervalSequenceOrder.mp hjk).2.2
        (kpair_mem_intervalSequenceOrder.mp hij).2.2⟩

theorem HasEndpointAvoidance.intervalOrder_predecessors_chain {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) {k : V} (hk : k ∈ θ) :
    IsChainOn (intervalSequenceOrder R X F θ) θ
      (treePredecessors (intervalSequenceOrder R X F θ) θ k) := by
  refine ⟨fun _ hi ↦ (mem_treePredecessors.mp hi).1, fun i hi j hj ↦ ?_⟩
  have hi' := mem_treePredecessors.mp hi
  have hj' := mem_treePredecessors.mp hj
  have hx := (hR.endpointInterval_endpoints
    (range_subset_of_mem_function hF _ (value_mem_range hF hk))).1
  have hxi := (kpair_mem_intervalSequenceOrder.mp hi'.2.1).2.2 _ hx
  have hxj := (kpair_mem_intervalSequenceOrder.mp hj'.2.1).2.2 _ hx
  rcases hθ.trichotomy i hi'.1 j hj'.1 with hij | he | hji
  · exact Or.inl (kpair_mem_intervalSequenceOrder.mpr ⟨hi'.1, hj'.1,
      subset_trans (h.meeting_nested hR hF hi'.1 hj'.1 hij hxi hxj)
        (orderOpenInterval_subset_closed _ _ _ _)⟩)
  · subst j
    exact Or.inl (kpair_mem_intervalSequenceOrder.mpr ⟨hi'.1, hi'.1, subset_refl _⟩)
  · exact Or.inr (kpair_mem_intervalSequenceOrder.mpr ⟨hj'.1, hi'.1,
      subset_trans (h.meeting_nested hR hF hj'.1 hi'.1 hji hxj hxi)
        (orderOpenInterval_subset_closed _ _ _ _)⟩)

/-- Endpoint avoidance ensures the reverse-inclusion order is a set tree. -/
theorem HasEndpointAvoidance.intervalOrder_isSetTree {R X F θ : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ) :
    IsSetTree (intervalSequenceOrder R X F θ) θ :=
  (h.intervalOrder_isPartialOrder hR hθ hF).isSetTree_of_ordinal_indices hθ
    (fun _ _ _ _ hij hne ↦ h.intervalOrder_advances hR hθ hF hij hne)
    (fun _ hk ↦ h.intervalOrder_predecessors_chain hR hθ hF hk)

theorem HasEndpointAvoidance.antichain_interiors_disjoint {R X F θ A : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hA : IsTreeAntichain (intervalSequenceOrder R X F θ) θ A)
    {i j : V} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    endpointInterior R X (F ‘ i) ∩ endpointInterior R X (F ‘ j) = ∅ := by
  ext x
  constructor
  · intro hx
    have hxi := endpointInterior_subset_interval R X (F ‘ i) x (mem_inter_iff.mp hx).1
    have hxj := endpointInterior_subset_interval R X (F ‘ j) x (mem_inter_iff.mp hx).2
    have hn := hA.2 i hi j hj hne
    rcases hθ.trichotomy i (hA.1 _ hi) j (hA.1 _ hj) with hij | he | hji
    · exact (hn.1 (kpair_mem_intervalSequenceOrder.mpr ⟨hA.1 _ hi, hA.1 _ hj,
        subset_trans (h.meeting_nested hR hF (hA.1 _ hi) (hA.1 _ hj) hij hxi hxj)
          (orderOpenInterval_subset_closed _ _ _ _)⟩)).elim
    · exact (hne he).elim
    · exact (hn.2 (kpair_mem_intervalSequenceOrder.mpr ⟨hA.1 _ hj, hA.1 _ hi,
        subset_trans (h.meeting_nested hR hF (hA.1 _ hj) (hA.1 _ hi) hji hxj hxi)
          (orderOpenInterval_subset_closed _ _ _ _)⟩)).elim
  · intro hx
    exact (not_mem_empty hx).elim

theorem IsSuslinLine.intervalOrder_antichains_countable {R X F θ : V}
    (h : IsSuslinLine R X) (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hAvoid : HasEndpointAvoidance R X F θ) {A : V}
    (hA : IsTreeAntichain (intervalSequenceOrder R X F θ) θ A) : A ≤# (ω : V) := by
  have hgDef : ℒₛₑₜ-function₁[V] (fun i ↦ endpointInterior R X (F ‘ i)) := by zdef
  have hgMap : ∀ i ∈ A, endpointInterior R X (F ‘ i) ∈ ℘ X :=
    fun i _ ↦ mem_power_iff.mpr (endpointInterior_subset R X (F ‘ i))
  let g := graphOfDefinable A (℘ X) (fun i ↦ endpointInterior R X (F ‘ i)) hgDef
  have hg : g ∈ (℘ X) ^ A := graphOfDefinable_mem_function hgDef hgMap
  have hv (i : V) (hi : i ∈ A) : g ‘ i = endpointInterior R X (F ‘ i) :=
    value_graphOfDefinable hgDef hgMap hi
  apply h.2.1.countable_index_set hg
  · intro i hi
    rw [hv i hi]
    exact h.1.endpointInterior_isOpenInterval
      (range_subset_of_mem_function hF _ (value_mem_range hF (hA.1 _ hi)))
  · intro i hi j hj hne
    rw [hv i hi, hv j hj]
    exact hAvoid.antichain_interiors_disjoint h.1.1 hθ hF hA hi hj hne

theorem IsSuslinLine.exists_omegaOne_interval_tree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ F ∈ R ^ hartogs (ω : V), Injective F ∧
      HasEndpointAvoidance R X F (hartogs (ω : V)) ∧
      IsSetTree (intervalSequenceOrder R X F (hartogs (ω : V))) (hartogs (ω : V)) ∧
      ∀ A, IsTreeAntichain (intervalSequenceOrder R X F (hartogs (ω : V)))
        (hartogs (ω : V)) A → A ≤# (ω : V) := by
  obtain ⟨F, hF, hInj, hAvoid⟩ := h.exists_endpoint_avoiding_sequence hAC
  exact ⟨F, hF, hInj, hAvoid,
    hAvoid.intervalOrder_isSetTree h.1.1 (hartogs_isOrdinal _) hF,
    fun _ hA ↦ h.intervalOrder_antichains_countable (hartogs_isOrdinal _) hF hAvoid hA⟩

theorem HasEndpointAvoidance.intervalOrder_left_endpoint_lt {R X F θ i j : V}
    (h : HasEndpointAvoidance R X F θ) (hR : IsStrictLinearOrderOn R X)
    (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hij : ⟨i, j⟩ₖ ∈ intervalSequenceOrder R X F θ) (hne : i ≠ j) :
    ⟨kpair.π₁ (F ‘ i), kpair.π₁ (F ‘ j)⟩ₖ ∈ R := by
  have hh := kpair_mem_intervalSequenceOrder.mp hij
  have hlt := h.intervalOrder_advances hR hθ hF hij hne
  have hxj := (hR.endpointInterval_endpoints
    (range_subset_of_mem_function hF _ (value_mem_range hF hh.2.1))).1
  have hxi := hh.2.2 _ hxj
  exact (mem_orderOpenInterval.mp
    (h.meeting_nested hR hF hh.1 hh.2.1 hlt hxi hxj _ hxj)).2.1

theorem IsSuslinLine.intervalOrder_chains_countable {R X F θ : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) (hθ : IsOrdinal θ) (hF : F ∈ R ^ θ)
    (hAvoid : HasEndpointAvoidance R X F θ) {C : V}
    (hC : IsChainOn (intervalSequenceOrder R X F θ) θ C) : C ≤# (ω : V) := by
  have heDef : ℒₛₑₜ-function₁[V] (fun i ↦ kpair.π₁ (F ‘ i)) := by zdef
  have heMap : ∀ i ∈ C, kpair.π₁ (F ‘ i) ∈ X := fun i hi ↦
    (h.1.1.endpoint_spec (range_subset_of_mem_function hF _ (value_mem_range hF (hC.1 _ hi)))).1
  let e := graphOfDefinable C X (fun i ↦ kpair.π₁ (F ‘ i)) heDef
  have he : e ∈ X ^ C := graphOfDefinable_mem_function heDef heMap
  have hv (i : V) (hi : i ∈ C) : e ‘ i = kpair.π₁ (F ‘ i) := value_graphOfDefinable heDef heMap hi
  apply h.1.countable_increasing_family h.2.1 hAC hθ hC.1 he
  intro i hi j hj hij
  rw [hv i hi, hv j hj]
  have hne : i ≠ j := fun heq ↦ mem_irrefl j (heq ▸ hij)
  rcases hC.2 i hi j hj with hOrder | hOrder
  · exact hAvoid.intervalOrder_left_endpoint_lt h.1.1 hθ hF hOrder hne
  · have hji := hAvoid.intervalOrder_advances h.1.1 hθ hF hOrder (Ne.symm hne)
    exact (mem_irrefl j ((hθ.of_mem (hC.1 _ hj)).transitive _ hij _ hji)).elim

/-- The reverse-inclusion interval tree of a Suslin line is a Suslin tree. -/
theorem IsSuslinLine.exists_suslinTree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ S : V, IsSuslinTree S (hartogs (ω : V)) := by
  obtain ⟨F, hF, _, hAvoid, hTree, hAntichains⟩ := h.exists_omegaOne_interval_tree hAC
  refine ⟨intervalSequenceOrder R X F (hartogs (ω : V)),
    hTree.isSuslinTree_of_uncountable hAC (hartogs_not_cardLE _) ?_ hAntichains⟩
  intro C hC
  exact h.intervalOrder_chains_countable hAC (hartogs_isOrdinal _) hF hAvoid hC

theorem exists_suslinTree_of_exists_suslinLine (hAC : HasChoice V)
    (h : ∃ R X : V, IsSuslinLine R X) : ∃ S T : V, IsSuslinTree S T := by
  obtain ⟨R, X, hLine⟩ := h
  obtain ⟨S, hTree⟩ := hLine.exists_suslinTree hAC
  exact ⟨S, hartogs (ω : V), hTree⟩

theorem IsSuslinLine.exists_normal_suslinTree {R X : V}
    (h : IsSuslinLine R X) (hAC : HasChoice V) :
    ∃ S T : V, IsSuslinTree S T ∧ IsNormalTree S T := by
  obtain ⟨S, hTree⟩ := h.exists_suslinTree hAC
  exact hTree.exists_normal hAC

/-! ### Lexicographic branch order of a normal Suslin tree -/

/-- Compare branches at distinct immediate successors of a common node. -/
def BranchLexLT (R T L B C : V) : Prop :=
  ∃ p ∈ T, ∃ x ∈ B, ∃ y ∈ C, ⟨x, y⟩ₖ ∈ treeSuccessorOrder R T L p

instance BranchLexLT.definable : ℒₛₑₜ-relation₅[V] BranchLexLT := by
  unfold BranchLexLT
  zdef

theorem HasRationalSuccessorLabels.branchLex_irrefl {R T L B : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hB : IsMaximalChainOn R T B) : ¬ BranchLexLT R T L B B := by
  rintro ⟨p, hp, x, hx, y, hy, hxy⟩
  have hs := kpair_mem_treeSuccessorOrder.mp hxy
  have hEq := hT.eq_of_height_eq_on_chain hB.1 hx hy
    (hT.siblings_height_eq (mem_treeImmediateSuccessors.mp hs.1).2
      (mem_treeImmediateSuccessors.mp hs.2.1).2)
  exact (hL.dense hp).1.irrefl hs.1 (hEq.symm ▸ hxy)

theorem HasRationalSuccessorLabels.branchLex_trans {R T L A B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hA : IsMaximalChainOn R T A) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C)
    (hAB : BranchLexLT R T L A B) (hBC : BranchLexLT R T L B C) :
    BranchLexLT R T L A C := by
  obtain ⟨p, hp, x, hx, y, hy, hxy⟩ := hAB
  obtain ⟨q, hq, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp hxy
  have ht := kpair_mem_treeSuccessorOrder.mp huv
  have hxI := (mem_treeImmediateSuccessors.mp hs.1).2
  have hyI := (mem_treeImmediateSuccessors.mp hs.2.1).2
  have huI := (mem_treeImmediateSuccessors.mp ht.1).2
  have hvI := (mem_treeImmediateSuccessors.mp ht.2.1).2
  have : IsOrdinal (treeNodeHeight R T y) := (hT.nodeHeight_spec hyI.2.1).1
  have : IsOrdinal (treeNodeHeight R T u) := (hT.nodeHeight_spec huI.2.1).1
  rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T y) (treeNodeHeight R T u) with hlt | he | hgt
  · have hyu := hT.predecessor_of_height_mem_on_chain hB.1 hy hu hlt
    have hyv : y ∈ treePredecessors R T v := (hT.siblings_predecessors_eq huI hvI) ▸ hyu
    have hyC := (hC.downwardClosed hT).2 v hv y hyv
    exact ⟨p, hp, x, hx, y, hyC, hxy⟩
  · have hyu := hT.eq_of_height_eq_on_chain hB.1 hy hu he
    have hpu : IsImmediateTreeSuccessor R T p u := hyu ▸ hyI
    have hpq := hT.immediate_parent_unique hpu huI
    have huv' : ⟨y, v⟩ₖ ∈ treeSuccessorOrder R T L p := by
      rw [hyu, hpq]
      exact huv
    have hvS : v ∈ treeImmediateSuccessors R T p := (kpair_mem_treeSuccessorOrder.mp huv').2.1
    exact ⟨p, hp, x, hx, v, hv, (hL.dense hp).1.trans hs.1 hs.2.1 hvS hxy huv'⟩
  · have huy := hT.predecessor_of_height_mem_on_chain hB.1 hu hy hgt
    have hux : u ∈ treePredecessors R T x := (hT.siblings_predecessors_eq hxI hyI).symm ▸ huy
    have huA := (hA.downwardClosed hT).2 x hx u hux
    exact ⟨q, hq, u, huA, v, hv, huv⟩

theorem HasRationalSuccessorLabels.branchLex_trichotomy {R T L B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T)
    (hB : IsMaximalChainOn R T B) (hC : IsMaximalChainOn R T C) :
    BranchLexLT R T L B C ∨ B = C ∨ BranchLexLT R T L C B := by
  by_cases he : B = C
  · exact Or.inr (Or.inl he)
  obtain ⟨p, hp, x, hx, y, hy, hxy, hxI, hyI, _⟩ :=
    hN.exists_sibling_branch_divergence hB hC he
  have hxS : x ∈ treeImmediateSuccessors R T p := mem_treeImmediateSuccessors.mpr ⟨hxI.2.1, hxI⟩
  have hyS : y ∈ treeImmediateSuccessors R T p := mem_treeImmediateSuccessors.mpr ⟨hyI.2.1, hyI⟩
  rcases (hL.dense hp).1.trichotomy hxS hyS with hr | heq | hr
  · exact Or.inl ⟨p, hp, x, hx, y, hy, hr⟩
  · exact (hxy heq).elim
  · exact Or.inr (Or.inr ⟨p, hp, y, hy, x, hx, hr⟩)

/-- The set-coded lexicographic order on the maximal branches of `(T, R)`. -/
noncomputable def treeBranchOrder (R T L : V) : V :=
  sep (treeBranches R T ×ˢ treeBranches R T)
    (fun p ↦ BranchLexLT R T L (kpair.π₁ p) (kpair.π₂ p)) (by zdef)

@[simp] theorem kpair_mem_treeBranchOrder {R T L B C : V} :
    ⟨B, C⟩ₖ ∈ treeBranchOrder R T L ↔
      B ∈ treeBranches R T ∧ C ∈ treeBranches R T ∧ BranchLexLT R T L B C := by
  simp only [treeBranchOrder, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance treeBranchOrder.definable : ℒₛₑₜ-function₃[V] treeBranchOrder := by
  have hd : ℒₛₑₜ-relation₄[V] (fun S R T L ↦ ∀ p, p ∈ S ↔
    p ∈ treeBranches R T ×ˢ treeBranches R T ∧
      BranchLexLT R T L (kpair.π₁ p) (kpair.π₂ p)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = treeBranchOrder (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, treeBranchOrder, mem_sep_iff]

theorem HasRationalSuccessorLabels.branchOrder_isStrictLinearOrder {R T L : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T) :
    IsStrictLinearOrderOn (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro B hB hBB
    exact hL.branchLex_irrefl hN.1 (mem_treeBranches.mp hB) (kpair_mem_treeBranchOrder.mp hBB).2.2
  · intro A hA B hB C hC hAB hBC
    exact kpair_mem_treeBranchOrder.mpr ⟨hA, hC,
      hL.branchLex_trans hN.1 (mem_treeBranches.mp hA) (mem_treeBranches.mp hB)
        (mem_treeBranches.mp hC) (kpair_mem_treeBranchOrder.mp hAB).2.2
        (kpair_mem_treeBranchOrder.mp hBC).2.2⟩
  · intro B hB C hC
    rcases hL.branchLex_trichotomy hN (mem_treeBranches.mp hB) (mem_treeBranches.mp hC) with
      hh | hh | hh
    · exact Or.inl (kpair_mem_treeBranchOrder.mpr ⟨hB, hC, hh⟩)
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (kpair_mem_treeBranchOrder.mpr ⟨hC, hB, hh⟩))

/-- An intermediate sibling gives a whole branch cone inside an interval. -/
theorem HasRationalSuccessorLabels.cone_between {R T L B C : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hAC : HasChoice V) (hB : B ∈ treeBranches R T) (hC : C ∈ treeBranches R T)
    (hBC : BranchLexLT R T L B C) :
    ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧
      treeBranchCone R T x ⊆ orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C := by
  obtain ⟨p, hp, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp huv
  obtain ⟨x, hx, hux, hxv⟩ := (hL.dense hp).2 u hs.1 v hs.2.1 huv
  have hxT := (mem_treeImmediateSuccessors.mp hx).1
  refine ⟨x, hxT, hT.branchCone_nonempty hAC hxT, fun D hD ↦ ?_⟩
  have hd := mem_treeBranchCone.mp hD
  have hdB := mem_treeBranches.mpr hd.1
  exact mem_orderOpenInterval.mpr ⟨hdB,
    kpair_mem_treeBranchOrder.mpr ⟨hB, hdB, p, hp, u, hu, x, hd.2, hux⟩,
    kpair_mem_treeBranchOrder.mpr ⟨hdB, hC, p, hp, x, hd.2, v, hv, hxv⟩⟩

theorem HasRationalSuccessorLabels.branchOrder_dense {R T L : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T) (hAC : HasChoice V) :
    IsDenselyOrderedOn (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨hL.branchOrder_isStrictLinearOrder hN, fun B hB C hC hBC ↦ ?_⟩
  obtain ⟨_, _, ⟨D, hD⟩, hSub⟩ := hL.cone_between hN.1 hAC hB hC
    (kpair_mem_treeBranchOrder.mp hBC).2.2
  have hd := mem_orderOpenInterval.mp (hSub D hD)
  exact ⟨D, hd.1, hd.2⟩

theorem branchLex_change_left_inside_cone {R T L B C D x : V}
    (hT : IsSetTree R T) (hB : IsMaximalChainOn R T B)
    (hC : IsMaximalChainOn R T C) (hD : IsMaximalChainOn R T D)
    (hxB : x ∈ B) (hxD : x ∈ D) (hxC : x ∉ C)
    (hBC : BranchLexLT R T L B C) : BranchLexLT R T L D C := by
  obtain ⟨p, hp, u, hu, v, hv, huv⟩ := hBC
  have hs := kpair_mem_treeSuccessorOrder.mp huv
  have huI := (mem_treeImmediateSuccessors.mp hs.1).2
  have hvI := (mem_treeImmediateSuccessors.mp hs.2.1).2
  have : IsOrdinal (treeNodeHeight R T u) := (hT.nodeHeight_spec huI.2.1).1
  have : IsOrdinal (treeNodeHeight R T x) := (hT.nodeHeight_spec (hB.1.1 _ hxB)).1
  have huD : u ∈ D := by
    rcases IsOrdinal.mem_trichotomy (treeNodeHeight R T u) (treeNodeHeight R T x) with
      hlt | he | hgt
    · exact (hD.downwardClosed hT).2 x hxD u
        (hT.predecessor_of_height_mem_on_chain hB.1 hu hxB hlt)
    · exact (hT.eq_of_height_eq_on_chain hB.1 hu hxB he).symm ▸ hxD
    · have hxu := hT.predecessor_of_height_mem_on_chain hB.1 hxB hu hgt
      have hxv : x ∈ treePredecessors R T v := (hT.siblings_predecessors_eq huI hvI) ▸ hxu
      exact (hxC ((hC.downwardClosed hT).2 v hv x hxv)).elim
  exact ⟨p, hp, u, huD, v, hv, huv⟩

theorem HasRationalSuccessorLabels.branchCone_convex {R T L x B C D : V}
    (hL : HasRationalSuccessorLabels R T L) (hT : IsSetTree R T)
    (hB : B ∈ treeBranchCone R T x) (hC : C ∈ treeBranchCone R T x)
    (hD : D ∈ orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C) :
    D ∈ treeBranchCone R T x := by
  have hb := mem_treeBranchCone.mp hB
  have hc := mem_treeBranchCone.mp hC
  have hd := mem_orderOpenInterval.mp hD
  have hdChain := mem_treeBranches.mp hd.1
  refine mem_treeBranchCone.mpr ⟨hdChain, ?_⟩
  by_contra hn
  have hCD := branchLex_change_left_inside_cone hT hb.1 hdChain hc.1 hb.2 hc.2 hn
    (kpair_mem_treeBranchOrder.mp hd.2.1).2.2
  exact hL.branchLex_irrefl hT hc.1 (hL.branchLex_trans hT hc.1 hdChain hc.1 hCD
    (kpair_mem_treeBranchOrder.mp hd.2.2).2.2)

/-- Every branch cone contains a nonempty open interval. -/
theorem HasRationalSuccessorLabels.interval_inside_cone {R T L x : V}
    (hL : HasRationalSuccessorLabels R T L) (hN : IsNormalTree R T)
    (hAC : HasChoice V) (hx : x ∈ T) :
    ∃ B ∈ treeBranches R T, ∃ C ∈ treeBranches R T,
      ⟨B, C⟩ₖ ∈ treeBranchOrder R T L ∧
      orderOpenInterval (treeBranchOrder R T L) (treeBranches R T) B C ⊆ treeBranchCone R T x := by
  obtain ⟨u, hu, _⟩ := (hL.2 x hx).exists_value (rationalOfNat_mem_rationals (V := V) zero_mem_ω)
  obtain ⟨⟨v, hv, hvu⟩, ⟨w, hw, huw⟩⟩ := hL.noEndpoints hx u hu
  have hvI := (mem_treeImmediateSuccessors.mp hv).2
  have hwI := (mem_treeImmediateSuccessors.mp hw).2
  obtain ⟨B, hB, hvB⟩ := hN.1.exists_branch_through hAC hvI.2.1
  obtain ⟨C, hC, hwC⟩ := hN.1.exists_branch_through hAC hwI.2.1
  have hBcone : B ∈ treeBranchCone R T x := mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hB,
    (mem_treeBranches.mp hB).mem_of_below hN.1 hvB hx (mem_treePredecessors.mp hvI.2.2.1).2.1⟩
  have hCcone : C ∈ treeBranchCone R T x := mem_treeBranchCone.mpr ⟨mem_treeBranches.mp hC,
    (mem_treeBranches.mp hC).mem_of_below hN.1 hwC hx (mem_treePredecessors.mp hwI.2.2.1).2.1⟩
  have hvw := (hL.dense hx).1.trans hv hu hw hvu huw
  exact ⟨B, hB, C, hC, kpair_mem_treeBranchOrder.mpr ⟨hB, hC, x, hx, v, hvB, w, hwC, hvw⟩,
    fun D hD ↦ hL.branchCone_convex hN.1 hBcone hCcone hD⟩

/-- Disjoint sets containing nonempty branch cones form a countable family. -/
theorem IsSuslinTree.countable_disjoint_family_with_cones {R T H : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V)
    (hCone : ∀ U ∈ H, ∃ x ∈ T, IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ⊆ U)
    (hDisj : ∀ U ∈ H, ∀ W ∈ H, U ≠ W → U ∩ W = ∅) : H ≤# (ω : V) := by
  obtain ⟨g, hg, hs⟩ := hAC.select_definable_relation H T
    (fun U x ↦ IsNonempty (treeBranchCone R T x) ∧ treeBranchCone R T x ⊆ U)
    (by zdef) hCone
  have hConeDisj : ∀ U ∈ H, ∀ W ∈ H, U ≠ W →
      treeBranchCone R T (g ‘ U) ∩ treeBranchCone R T (g ‘ W) = ∅ := by
    intro U hU W hW hne
    ext B
    constructor
    · intro hB
      have hh := mem_inter_iff.mp hB
      have hBW := mem_inter_iff.mpr ⟨(hs U hU).2 B hh.1, (hs W hW).2 B hh.2⟩
      rw [hDisj U hU W hW hne] at hBW
      exact (not_mem_empty hBW).elim
    · intro hB
      exact (not_mem_empty hB).elim
  have hInj : Injective g := by
    intro U W x hUx hWx
    have hU := (mem_of_mem_functions hg hUx).1
    have hW := (mem_of_mem_functions hg hWx).1
    have he := (value_eq_of_kpair_mem hg hUx).trans (value_eq_of_kpair_mem hg hWx).symm
    by_contra hn
    obtain ⟨B, hB⟩ := (hs U hU).1
    have hBW : B ∈ treeBranchCone R T (g ‘ U) ∩ treeBranchCone R T (g ‘ W) :=
      mem_inter_iff.mpr ⟨hB, he ▸ hB⟩
    rw [hConeDisj U hU W hW hn] at hBW
    exact not_mem_empty hBW
  have hRange : range g ≤# (ω : V) := by
    apply h.countable_disjoint_branchCone_indices hAC (range_subset_of_mem_function hg)
    intro x hx y hy hne
    obtain ⟨U, hUx⟩ := mem_range_iff.mp hx
    obtain ⟨W, hWy⟩ := mem_range_iff.mp hy
    have hU := (mem_of_mem_functions hg hUx).1
    have hW := (mem_of_mem_functions hg hWy).1
    have hvx := value_eq_of_kpair_mem hg hUx
    have hvy := value_eq_of_kpair_mem hg hWy
    have hUW : U ≠ W := fun he ↦ hne (hvx.symm.trans (he ▸ hvy))
    simpa only [hvx, hvy] using hConeDisj U hU W hW hUW
  exact (show H ≤# range g from ⟨g, mem_function_range_of_mem_function hg, hInj⟩).trans hRange

theorem IsSuslinTree.branchOrder_countableIntervalCondition {R T L : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V)
    (hL : HasRationalSuccessorLabels R T L) :
    HasCountableIntervalCondition (treeBranchOrder R T L) (treeBranches R T) := by
  intro H hOpen hDisj
  apply h.countable_disjoint_family_with_cones hAC ?_ hDisj
  intro U hU
  obtain ⟨⟨D, hD⟩, B, hB, C, hC, he⟩ := hOpen U hU
  rw [he] at hD ⊢
  have hd := mem_orderOpenInterval.mp hD
  have hBC := (hL.branchOrder_isStrictLinearOrder hN).trans hB hd.1 hC hd.2.1 hd.2.2
  exact hL.cone_between h.1 hAC hB hC (kpair_mem_treeBranchOrder.mp hBC).2.2

theorem IsSuslinTree.branchOrder_isSuslinLine {R T L : V}
    (h : IsSuslinTree R T) (hN : IsNormalTree R T) (hAC : HasChoice V)
    (hL : HasRationalSuccessorLabels R T L) :
    IsSuslinLine (treeBranchOrder R T L) (treeBranches R T) := by
  refine ⟨hL.branchOrder_dense hN hAC, h.branchOrder_countableIntervalCondition hN hAC hL, ?_⟩
  intro D hCount hDense
  obtain ⟨x, hx, _, hAvoid⟩ := h.exists_branchCone_avoiding_countable hAC hDense.1 hCount
  obtain ⟨B, hB, C, hC, hBC, hSub⟩ := hL.interval_inside_cone hN hAC hx
  obtain ⟨E, hED, hBE, hEC⟩ := hDense.2 B hB C hC hBC
  have hEI := mem_orderOpenInterval.mpr ⟨hDense.1 _ hED, hBE, hEC⟩
  have hECone := mem_inter_iff.mpr ⟨hSub E hEI, hED⟩
  rw [hAvoid] at hECone
  exact not_mem_empty hECone

theorem IsSuslinTree.exists_suslinLine {R T : V}
    (h : IsSuslinTree R T) (hAC : HasChoice V) : ∃ S X : V, IsSuslinLine S X := by
  obtain ⟨R', T', hT', hN'⟩ := h.exists_normal hAC
  obtain ⟨L, hL⟩ := hT'.exists_rational_successor_labels hN' hAC
  exact ⟨treeBranchOrder R' T' L, treeBranches R' T', hT'.branchOrder_isSuslinLine hN' hAC hL⟩

/-- Under `AC`, a Suslin line exists if and only if a Suslin tree exists. -/
theorem exists_suslinLine_iff_exists_suslinTree (hAC : HasChoice V) :
    (∃ R X : V, IsSuslinLine R X) ↔ ∃ S T : V, IsSuslinTree S T :=
  ⟨exists_suslinTree_of_exists_suslinLine hAC, fun ⟨_, _, h⟩ ↦ h.exists_suslinLine hAC⟩

end FFL.FirstOrder.SetTheory
