module

public import Foundation.FirstOrder.SetTheory.Real.Rational
public import Foundation.FirstOrder.SetTheory.Topology.Basic
public import Foundation.FirstOrder.SetTheory.Tree.Cut

/-!
# Order Topology, Prefix-Closed Function Trees, and Existence of Aronszajn Trees

This file constructs an Aronszajn tree in `ZFC` via coherent systems of bounded increasing
rational sequences, along with the order-topology and prefix-closed function-tree infrastructure
reused for Suslin lines and weakly compact trees:
- order topology (`orderLowerRay`, `orderUpperRay`, `orderOpenInterval`, `orderTopology`,
  `orderSpace`, `IsDenselyOrderedOn`, `IsOrderDenseSubset`, `IsDense.orderDenseSubset`);
- rational order copies (`HasNoOrderEndpoints`, `rationalOrderCopy`,
  `Bijective.rationalOrderCopy_dense`, `Bijective.rationalOrderCopy_noEndpoints`);
- bounded strictly increasing rational sequences (`IsIncreasingRationalSequence`,
  `IsRationalUpperBound`, `HasRationalHeadroom`), successor extensions
  (`rationalSequenceAppend`, `rationalSuccessorLevel`), directed unions, and limit extensions
  (`exists_bounded_rational_limit_extension`, `exists_countable_rational_limit_level`);
- coherent rational level systems (`IsRationalLevelSystem`) and transfinite construction of an
  `ω₁`-system (`exists_omegaOne_rationalLevelSystem`);
- prefix-closed function trees (`IsPrefixClosedFunctionFamily`,
  `IsPrefixClosedFunctionFamily.isSetTree`, `IsPrefixClosedFunctionFamily.nodeHeight_eq`);
- proof that every chain in the `ω₁` rational level system is countable and existence of an
  Aronszajn tree in `ZFC` (`exists_aronszajnTree`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Aronszajn Trees, Theorem 9.16).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Order topology and rational order copies -/

/-- The open lower ray `{x ∈ X ; x < a}` in `(X, R)`. -/
noncomputable def orderLowerRay (R X a : V) : V := initialSegment R X a

/-- The open upper ray `{x ∈ X ; a < x}` in `(X, R)`. -/
noncomputable def orderUpperRay (R X a : V) : V := initialSegment (inverse R) X a

instance orderLowerRay.definable : ℒₛₑₜ-function₃[V] orderLowerRay := by
  unfold orderLowerRay; zdef

instance orderUpperRay.definable : ℒₛₑₜ-function₃[V] orderUpperRay := by
  unfold orderUpperRay; zdef

@[simp] lemma mem_orderLowerRay {R X a x : V} :
    x ∈ orderLowerRay R X a ↔ x ∈ X ∧ ⟨x, a⟩ₖ ∈ R := mem_initialSegment_iff

@[simp] lemma mem_orderUpperRay {R X a x : V} :
    x ∈ orderUpperRay R X a ↔ x ∈ X ∧ ⟨a, x⟩ₖ ∈ R := by
  simp [orderUpperRay, mem_initialSegment_iff]

/-- The open interval `(a, b)` in `(X, R)`. -/
noncomputable def orderOpenInterval (R X a b : V) : V :=
  orderUpperRay R X a ∩ orderLowerRay R X b

instance orderOpenInterval.definable : ℒₛₑₜ-function₄[V] orderOpenInterval := by
  unfold orderOpenInterval; zdef

@[simp] lemma mem_orderOpenInterval {R X a b x : V} :
    x ∈ orderOpenInterval R X a b ↔ x ∈ X ∧ ⟨a, x⟩ₖ ∈ R ∧ ⟨x, b⟩ₖ ∈ R := by
  simp only [orderOpenInterval, mem_inter_iff, mem_orderUpperRay, mem_orderLowerRay]
  exact ⟨fun ⟨⟨hx, ha⟩, _, hb⟩ ↦ ⟨hx, ha, hb⟩, fun ⟨hx, ha, hb⟩ ↦ ⟨⟨hx, ha⟩, hx, hb⟩⟩

/-- Subbasis of rays (together with `X`) generating the order topology. -/
noncomputable def orderRaySubbasis (R X : V) : V :=
  sep (℘ X)
    (fun U ↦ U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a) (by zdef)

@[simp] lemma mem_orderRaySubbasis {R X U : V} :
    U ∈ orderRaySubbasis R X ↔ U ⊆ X ∧
      (U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a) := by
  simp [orderRaySubbasis]

instance orderRaySubbasis.definable : ℒₛₑₜ-function₂[V] orderRaySubbasis := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S R X ↦ ∀ U, U ∈ S ↔ U ⊆ X ∧
    (U = X ∨ ∃ a ∈ X, U = orderLowerRay R X a ∨ U = orderUpperRay R X a)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = orderRaySubbasis (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_orderRaySubbasis]

theorem orderRaySubbasis_isSubbasis (R X : V) : IsSubbasisOn (orderRaySubbasis R X) X := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion_iff.mp hx
    exact (mem_orderRaySubbasis.mp hU).1 x hxU
  · intro x hx
    exact mem_sUnion_iff.mpr ⟨X, mem_orderRaySubbasis.mpr ⟨subset_refl _, Or.inl rfl⟩, hx⟩

noncomputable def orderTopology (R X : V) : V := subbasisTopology (orderRaySubbasis R X) X

noncomputable def orderSpace (R X : V) : V := Topology.mk X (orderTopology R X)

instance orderTopology.definable : ℒₛₑₜ-function₂[V] orderTopology := by
  unfold orderTopology; zdef

instance orderSpace.definable : ℒₛₑₜ-function₂[V] orderSpace := by
  unfold orderSpace; zdef

theorem orderTopology_isTopology (R X : V) : IsTopologyOn (orderTopology R X) X :=
  (orderRaySubbasis_isSubbasis R X).subbasisTopology_isTopologyOn

theorem orderSpace_isTopologicalSpace (R X : V) : IsTopologicalSpace (orderSpace R X) := by
  simpa only [IsTopologicalSpace, orderSpace, Topology.space_mk, Topology.topology_mk] using
    orderTopology_isTopology R X

private lemma mem_subbasisTopology_of_mem {S X U : V} (hUX : U ⊆ X) (hUS : U ∈ S) :
    U ∈ subbasisTopology S X := by
  refine mem_basisTopology_iff.mpr ⟨hUX, fun x hx ↦ ⟨U, ?_, hx, subset_refl U⟩⟩
  refine mem_sep_iff.mpr ⟨mem_power_iff.mpr hUX, {U},
    fun _ hz ↦ mem_singleton_iff.mp hz ▸ hUS, IsFinite.singleton U,
    ⟨U, mem_singleton_iff.mpr rfl⟩, ?_⟩
  ext z
  simp only [mem_sInter_iff, mem_singleton_iff]
  exact ⟨fun hz ↦ ⟨⟨U, mem_singleton_iff.mpr rfl⟩, fun _ hEq ↦ hEq ▸ hz⟩,
    fun ⟨_, h⟩ ↦ h U rfl⟩

theorem orderOpenInterval_mem_topology {R X a b : V} (ha : a ∈ X) (hb : b ∈ X) :
    orderOpenInterval R X a b ∈ orderTopology R X := by
  apply (orderTopology_isTopology R X).2.2.2.2
  · exact mem_subbasisTopology_of_mem (initialSegment_subset _ _ _)
      (mem_orderRaySubbasis.mpr ⟨initialSegment_subset _ _ _, Or.inr ⟨a, ha, Or.inr rfl⟩⟩)
  · exact mem_subbasisTopology_of_mem (initialSegment_subset _ _ _)
      (mem_orderRaySubbasis.mpr ⟨initialSegment_subset _ _ _, Or.inr ⟨b, hb, Or.inl rfl⟩⟩)

/-- A strict linear order on `X` with a point strictly between any two ordered elements. -/
def IsDenselyOrderedOn (R X : V) : Prop :=
  IsStrictLinearOrderOn R X ∧ ∀ a ∈ X, ∀ b ∈ X, ⟨a, b⟩ₖ ∈ R →
    ∃ x ∈ X, ⟨a, x⟩ₖ ∈ R ∧ ⟨x, b⟩ₖ ∈ R

instance IsDenselyOrderedOn.definable : ℒₛₑₜ-relation[V] IsDenselyOrderedOn := by
  unfold IsDenselyOrderedOn
  zdef

/-- An order-dense subset of `(X, R)`. -/
def IsOrderDenseSubset (R X D : V) : Prop :=
  D ⊆ X ∧ ∀ a ∈ X, ∀ b ∈ X, ⟨a, b⟩ₖ ∈ R →
    ∃ x ∈ D, ⟨a, x⟩ₖ ∈ R ∧ ⟨x, b⟩ₖ ∈ R

instance IsOrderDenseSubset.definable : ℒₛₑₜ-relation₃[V] IsOrderDenseSubset := by
  unfold IsOrderDenseSubset
  zdef

/-- Topological density in the order topology implies order density. -/
theorem IsDense.orderDenseSubset {R X D : V} (h : IsDense (orderSpace R X) D)
    (hR : IsDenselyOrderedOn R X) : IsOrderDenseSubset R X D := by
  refine ⟨by simpa only [orderSpace, Topology.space_mk] using h.1, ?_⟩
  intro a ha b hb hab
  obtain ⟨z, hz, haz, hzb⟩ := hR.2 a ha b hb hab
  have hzI : z ∈ orderOpenInterval R X a b := mem_orderOpenInterval.mpr ⟨hz, haz, hzb⟩
  have hn : IsNeighborhood (orderSpace R X) z (orderOpenInterval R X a b) := by
    refine ⟨?_, orderOpenInterval R X a b, ?_, hzI, subset_refl _⟩
    · simpa only [orderSpace, Topology.space_mk] using
        (show orderOpenInterval R X a b ⊆ X from fun _ hx ↦ (mem_orderOpenInterval.mp hx).1)
    · simpa only [orderSpace, Topology.topology_mk] using orderOpenInterval_mem_topology ha hb
  obtain ⟨x, hx⟩ := h.2 z (by simpa only [orderSpace, Topology.space_mk] using hz) _ hn
  have hi := mem_orderOpenInterval.mp (mem_inter_iff.mp hx).1
  exact ⟨x, (mem_inter_iff.mp hx).2, hi.2⟩

/-- `(A, S)` has neither a least nor a greatest element. -/
def HasNoOrderEndpoints (S A : V) : Prop := ∀ x ∈ A,
  (∃ y ∈ A, ⟨y, x⟩ₖ ∈ S) ∧ (∃ y ∈ A, ⟨x, y⟩ₖ ∈ S)

instance HasNoOrderEndpoints.definable : ℒₛₑₜ-relation[V] HasNoOrderEndpoints := by
  unfold HasNoOrderEndpoints
  zdef

/-! ### Rational order bridges -/

lemma rationalLT_mem_left {x y : V} (h : rationalLT x y) : x ∈ (rationals : V) := by
  obtain ⟨z₁, hz₁, n₁, hn₁, hpos₁, _, _, _, _, _, rfl, _, _⟩ := h
  refine rationalMk_mem_rationals hz₁ hn₁ fun h0 ↦ ?_
  have hlt : (0 : IntSet V) < ⟨n₁, hn₁⟩ := hpos₁
  exact (ne_of_gt hlt) (IntSet.ext h0)

lemma rationalLT_mem_right {x y : V} (h : rationalLT x y) : y ∈ (rationals : V) := by
  obtain ⟨_, _, _, _, _, z₂, hz₂, n₂, hn₂, hpos₂, _, rfl, _⟩ := h
  refine rationalMk_mem_rationals hz₂ hn₂ fun h0 ↦ ?_
  have hlt : (0 : IntSet V) < ⟨n₂, hn₂⟩ := hpos₂
  exact (ne_of_gt hlt) (IntSet.ext h0)

lemma rationalLT_asymm {x y : V} (h₁ : rationalLT x y) (h₂ : rationalLT y x) : False :=
  lt_asymm (a := (⟨x, rationalLT_mem_left h₁⟩ : RatSet V))
    (b := ⟨y, rationalLT_mem_right h₁⟩) h₁ h₂

lemma rationalLT_trans {x y z : V} (h₁ : rationalLT x y) (h₂ : rationalLT y z) :
    rationalLT x z :=
  lt_trans (a := (⟨x, rationalLT_mem_left h₁⟩ : RatSet V))
    (b := ⟨y, rationalLT_mem_right h₁⟩) (c := ⟨z, rationalLT_mem_right h₂⟩) h₁ h₂

lemma rationalLT_trichotomy {x y : V} (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    x = y ∨ rationalLT x y ∨ rationalLT y x := by
  rcases lt_trichotomy (⟨x, hx⟩ : RatSet V) ⟨y, hy⟩ with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · exact Or.inl (congrArg RatSet.val heq)
  · exact Or.inr (Or.inr hgt)

lemma exists_rational_between {x y : V} (h : rationalLT x y) :
    ∃ q ∈ (rationals : V), rationalLT x q ∧ rationalLT q y := by
  obtain ⟨m, hxm, hmy⟩ := RatSet.exists_between
    (q := (⟨x, rationalLT_mem_left h⟩ : RatSet V)) (r := ⟨y, rationalLT_mem_right h⟩) h
  exact ⟨m.val, m.mem, hxm, hmy⟩

lemma exists_rational_lt {x : V} (hx : x ∈ (rationals : V)) :
    ∃ p ∈ (rationals : V), rationalLT p x := by
  let q : RatSet V := ⟨x, hx⟩
  exact ⟨(q - 1).val, (q - 1).mem, sub_lt_self q zero_lt_one⟩

lemma exists_nat_gt_rational {x : V} (hx : x ∈ (rationals : V)) :
    ∃ n ∈ (ω : V), rationalLT x (rationalOfNat n) := by
  obtain ⟨n, hn⟩ := RatSet.archimedean ⟨x, hx⟩
  exact ⟨n.val, n.mem, hn⟩

/-- Pull back the rational order along a labeling function `e : A → ℚ`. -/
noncomputable def rationalOrderCopy (e A : V) : V :=
  {p ∈ A ×ˢ A ; rationalLT (e ‘ (kpair.π₁ p)) (e ‘ (kpair.π₂ p))}

instance rationalOrderCopy.definable : ℒₛₑₜ-function₂[V] rationalOrderCopy := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S e A ↦ ∀ p, p ∈ S ↔
    p ∈ A ×ˢ A ∧ rationalLT (e ‘ (kpair.π₁ p)) (e ‘ (kpair.π₂ p))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = rationalOrderCopy (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, rationalOrderCopy, mem_sep_iff]

@[simp] theorem kpair_mem_rationalOrderCopy {e A x y : V} :
    ⟨x, y⟩ₖ ∈ rationalOrderCopy e A ↔ x ∈ A ∧ y ∈ A ∧ rationalLT (e ‘ x) (e ‘ y) := by
  simp only [rationalOrderCopy, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

theorem Bijective.exists_value {e A Q : V} (h : Bijective e A Q) {q : V} (hq : q ∈ Q) :
    ∃ x ∈ A, e ‘ x = q := by
  obtain ⟨x, hxq⟩ := mem_range_iff.mp (h.2.2.symm ▸ hq)
  exact ⟨x, (mem_of_mem_functions h.1 hxq).1, value_eq_of_kpair_mem h.1 hxq⟩

theorem Bijective.eq_of_value_eq {e A Q x y : V} (h : Bijective e A Q)
    (hx : x ∈ A) (hy : y ∈ A) (he : e ‘ x = e ‘ y) : x = y := by
  obtain ⟨u, _, hxu⟩ := exists_of_mem_function h.1 x hx
  obtain ⟨v, _, hyv⟩ := exists_of_mem_function h.1 y hy
  have huv := (value_eq_of_kpair_mem h.1 hxu).symm.trans (he.trans (value_eq_of_kpair_mem h.1 hyv))
  exact h.2.1 x y u hxu (huv.symm ▸ hyv)

theorem Bijective.rationalOrderCopy_dense {e A : V} (h : Bijective e A (rationals : V)) :
    IsDenselyOrderedOn (rationalOrderCopy e A) A := by
  have hVal (x : V) (hx : x ∈ A) : e ‘ x ∈ (rationals : V) :=
    range_subset_of_mem_function h.1 _ (value_mem_range h.1 hx)
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x _ hxx
    have hh := (kpair_mem_rationalOrderCopy.mp hxx).2.2
    exact rationalLT_asymm hh hh
  · intro x hx y _ z hz hxy hyz
    exact kpair_mem_rationalOrderCopy.mpr ⟨hx, hz,
      rationalLT_trans (kpair_mem_rationalOrderCopy.mp hxy).2.2
        (kpair_mem_rationalOrderCopy.mp hyz).2.2⟩
  · intro x hx y hy
    rcases rationalLT_trichotomy (hVal x hx) (hVal y hy) with he | hxy | hyx
    · exact Or.inr (Or.inl (h.eq_of_value_eq hx hy he))
    · exact Or.inl (kpair_mem_rationalOrderCopy.mpr ⟨hx, hy, hxy⟩)
    · exact Or.inr (Or.inr (kpair_mem_rationalOrderCopy.mpr ⟨hy, hx, hyx⟩))
  · intro x hx y hy hxy
    obtain ⟨q, hq, hxq, hqy⟩ := exists_rational_between (kpair_mem_rationalOrderCopy.mp hxy).2.2
    obtain ⟨z, hz, hzq⟩ := h.exists_value hq
    exact ⟨z, hz, kpair_mem_rationalOrderCopy.mpr ⟨hx, hz, hzq.symm ▸ hxq⟩,
      kpair_mem_rationalOrderCopy.mpr ⟨hz, hy, hzq.symm ▸ hqy⟩⟩

theorem Bijective.rationalOrderCopy_noEndpoints {e A : V}
    (h : Bijective e A (rationals : V)) : HasNoOrderEndpoints (rationalOrderCopy e A) A := by
  intro x hx
  have hxQ := range_subset_of_mem_function h.1 _ (value_mem_range h.1 hx)
  obtain ⟨p, hp, hpx⟩ := exists_rational_lt hxQ
  obtain ⟨n, hn, hxn⟩ := exists_nat_gt_rational hxQ
  obtain ⟨y, hy, hyp⟩ := h.exists_value hp
  obtain ⟨z, hz, hzn⟩ := h.exists_value (rationalOfNat_mem_rationals hn)
  exact ⟨⟨y, hy, kpair_mem_rationalOrderCopy.mpr ⟨hy, hx, hyp.symm ▸ hpx⟩⟩,
    ⟨z, hz, kpair_mem_rationalOrderCopy.mpr ⟨hx, hz, hzn.symm ▸ hxn⟩⟩⟩

/-! ### Bounded strictly increasing rational sequences -/

/-- A strictly increasing rational-valued sequence of ordinal length `α`. -/
def IsIncreasingRationalSequence (f α : V) : Prop :=
  IsOrdinal α ∧ f ∈ (rationals : V) ^ α ∧
    ∀ i ∈ α, ∀ j ∈ α, i ∈ j → rationalLT (f ‘ i) (f ‘ j)

instance IsIncreasingRationalSequence.definable :
    ℒₛₑₜ-relation[V] IsIncreasingRationalSequence := by
  unfold IsIncreasingRationalSequence
  zdef

def IsRationalUpperBound (f q : V) : Prop :=
  q ∈ (rationals : V) ∧ ∀ x ∈ range f, rationalLT x q

instance IsRationalUpperBound.definable : ℒₛₑₜ-relation[V] IsRationalUpperBound := by
  unfold IsRationalUpperBound
  zdef

/-- A uniform rational upper bound strictly below `q`. -/
def HasRationalHeadroom (f q : V) : Prop :=
  q ∈ (rationals : V) ∧ ∃ r, IsRationalUpperBound f r ∧ rationalLT r q

instance HasRationalHeadroom.definable : ℒₛₑₜ-relation[V] HasRationalHeadroom := by
  unfold HasRationalHeadroom
  zdef

theorem IsRationalUpperBound.mono {f r q : V} (h : IsRationalUpperBound f r)
    (hrq : rationalLT r q) : IsRationalUpperBound f q :=
  ⟨rationalLT_mem_right hrq, fun x hx ↦ rationalLT_trans (h.2 x hx) hrq⟩

theorem HasRationalHeadroom.upperBound {f q : V} (h : HasRationalHeadroom f q) :
    IsRationalUpperBound f q := by
  obtain ⟨_, r, hr, hrq⟩ := h
  exact hr.mono hrq

theorem IsIncreasingRationalSequence.injective {f α : V} (h : IsIncreasingRationalSequence f α) :
    Injective f := by
  intro i j q hiq hjq
  have hi := (mem_of_mem_functions h.2.1 hiq).1
  have hj := (mem_of_mem_functions h.2.1 hjq).1
  have hvi := value_eq_of_kpair_mem h.2.1 hiq
  have hvj := value_eq_of_kpair_mem h.2.1 hjq
  rcases h.1.trichotomy i hi j hj with hij | he | hji
  · have hh := h.2.2 i hi j hj hij
    rw [hvi, hvj] at hh
    exact (rationalLT_asymm hh hh).elim
  · exact he
  · have hh := h.2.2 j hj i hi hji
    rw [hvi, hvj] at hh
    exact (rationalLT_asymm hh hh).elim

theorem IsIncreasingRationalSequence.domain_countable {f α : V}
    (h : IsIncreasingRationalSequence f α) : α ≤# (ω : V) :=
  (show α ≤# (rationals : V) from ⟨f, h.2.1, h.injective⟩).trans rationals_cardEQ_omega.le

theorem IsIncreasingRationalSequence.restrict {f α β : V}
    (h : IsIncreasingRationalSequence f α) (hβ : IsOrdinal β) (hβα : β ⊆ α) :
    IsIncreasingRationalSequence (f ↾ β) β := by
  have hf := restrict_mem_function_of_subset h.2.1 hβα
  refine ⟨hβ, hf, fun i hi j hj hij ↦ ?_⟩
  rw [restrict_value_eq_of_mem_function h.2.1 hβα hi,
    restrict_value_eq_of_mem_function h.2.1 hβα hj]
  exact h.2.2 i (hβα _ hi) j (hβα _ hj) hij

theorem IsRationalUpperBound.of_subset {f g q : V} (h : IsRationalUpperBound g q)
    (hfg : f ⊆ g) : IsRationalUpperBound f q :=
  ⟨h.1, fun x hx ↦ by
    obtain ⟨i, hix⟩ := mem_range_iff.mp hx
    exact h.2 x (mem_range_iff.mpr ⟨i, hfg _ hix⟩)⟩

theorem HasRationalHeadroom.of_subset {f g q : V} (h : HasRationalHeadroom g q)
    (hfg : f ⊆ g) : HasRationalHeadroom f q := by
  obtain ⟨hq, r, hr, hrq⟩ := h
  exact ⟨hq, r, hr.of_subset hfg, hrq⟩

theorem empty_increasingRationalSequence : IsIncreasingRationalSequence (∅ : V) ∅ :=
  ⟨inferInstance, by simp [mem_function_iff], fun _ hi ↦ (not_mem_empty hi).elim⟩

theorem empty_hasRationalHeadroom {q : V} (hq : q ∈ (rationals : V)) :
    HasRationalHeadroom (∅ : V) q := by
  obtain ⟨r, hr, hrq⟩ := exists_rational_lt hq
  exact ⟨hq, r, ⟨hr, by simp⟩, hrq⟩

/-- Append value `s` at coordinate `α` to a sequence `f` of length `α`. -/
noncomputable def rationalSequenceAppend (f α s : V) : V := insert ⟨α, s⟩ₖ f

instance rationalSequenceAppend.definable : ℒₛₑₜ-function₃[V] rationalSequenceAppend := by
  unfold rationalSequenceAppend
  zdef

theorem rationalSequenceAppend_mem_function {f α s : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) :
    rationalSequenceAppend f α s ∈ (rationals : V) ^ succ α := by
  have : IsFunction f := IsFunction.of_mem hf
  have hn : α ∉ domain f := by rw [domain_eq_of_mem_function hf]; exact mem_irrefl _
  have : IsFunction (rationalSequenceAppend f α s) := IsFunction.insert f α s hn
  have hd : domain (rationalSequenceAppend f α s) = succ α := by
    simp only [rationalSequenceAppend, domain_insert, domain_eq_of_mem_function hf]
    rfl
  have hr : range (rationalSequenceAppend f α s) ⊆ (rationals : V) := fun q hq ↦ by
    rw [rationalSequenceAppend, range_insert] at hq
    exact (mem_insert.mp hq).elim (fun he ↦ he ▸ hs) (range_subset_of_mem_function hf q)
  have hh := IsFunction.mem_function (rationalSequenceAppend f α s)
  rw [hd] at hh
  exact mem_function_of_mem_function_of_subset hh hr

theorem rationalSequenceAppend_value_old {f α s i : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) (hi : i ∈ α) :
    (rationalSequenceAppend f α s) ‘ i = f ‘ i := by
  obtain ⟨_, _, hiq⟩ := exists_of_mem_function hf i hi
  exact (value_eq_of_kpair_mem (rationalSequenceAppend_mem_function hf hs)
    (mem_insert.mpr (Or.inr hiq))).trans (value_eq_of_kpair_mem hf hiq).symm

theorem rationalSequenceAppend_value_last {f α s : V}
    (hf : f ∈ (rationals : V) ^ α) (hs : s ∈ (rationals : V)) :
    (rationalSequenceAppend f α s) ‘ α = s :=
  value_eq_of_kpair_mem (rationalSequenceAppend_mem_function hf hs) (mem_insert.mpr (Or.inl rfl))

theorem IsIncreasingRationalSequence.append {f α s : V}
    (h : IsIncreasingRationalSequence f α) (hs : IsRationalUpperBound f s) :
    IsIncreasingRationalSequence (rationalSequenceAppend f α s) (succ α) := by
  have : IsOrdinal α := h.1
  refine ⟨IsOrdinal.succ, rationalSequenceAppend_mem_function h.2.1 hs.1, ?_⟩
  intro i _ j hj hij
  rcases mem_succ_iff.mp hj with rfl | hjα
  · rw [rationalSequenceAppend_value_old h.2.1 hs.1 hij,
      rationalSequenceAppend_value_last h.2.1 hs.1]
    exact hs.2 _ (value_mem_range h.2.1 hij)
  · have hiα := h.1.transitive _ hjα _ hij
    rw [rationalSequenceAppend_value_old h.2.1 hs.1 hiα,
      rationalSequenceAppend_value_old h.2.1 hs.1 hjα]
    exact h.2.2 i hiα j hjα hij

theorem IsRationalUpperBound.append {f α s q : V}
    (h : IsRationalUpperBound f q) (hsq : rationalLT s q) :
    IsRationalUpperBound (rationalSequenceAppend f α s) q :=
  ⟨h.1, fun x hx ↦ by
    rw [rationalSequenceAppend, range_insert] at hx
    exact (mem_insert.mp hx).elim (fun he ↦ he ▸ hsq) (h.2 x)⟩

theorem IsIncreasingRationalSequence.exists_append_with_headroom {f α q : V}
    (h : IsIncreasingRationalSequence f α) (hq : HasRationalHeadroom f q) :
    ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
      IsIncreasingRationalSequence (rationalSequenceAppend f α s) (succ α) ∧
      HasRationalHeadroom (rationalSequenceAppend f α s) q := by
  obtain ⟨hqQ, r, hr, hrq⟩ := hq
  obtain ⟨s, hs, hrs, hsq⟩ := exists_rational_between hrq
  obtain ⟨t, _, hst, htq⟩ := exists_rational_between hsq
  have hfs := hr.mono hrs
  exact ⟨s, hs, hfs, h.append hfs, hqQ, t, (hfs.mono hst).append hst, htq⟩

theorem rationalSequenceAppend_restrict {f α s : V} (hf : f ∈ (rationals : V) ^ α) :
    (rationalSequenceAppend f α s) ↾ α = f := by
  have : IsFunction f := IsFunction.of_mem hf
  rw [rationalSequenceAppend, restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl α)]
  exact IsFunction.restrict_eq_self f α (by rw [domain_eq_of_mem_function hf])

/-! ### Coherent directed unions and limit extensions -/

theorem increasingRationalSequence_sUnion {C α : V} (hα : IsOrdinal α)
    (hseq : ∀ f ∈ C, IsIncreasingRationalSequence f (domain f))
    (hdir : ∀ f ∈ C, ∀ g ∈ C, ∃ h ∈ C, f ⊆ h ∧ g ⊆ h)
    (hdom : ∀ i, i ∈ α ↔ ∃ f ∈ C, i ∈ domain f) :
    IsIncreasingRationalSequence (⋃ˢ C) α := by
  have hcoh : ∀ f ∈ C, ∀ g ∈ C, ∀ x y z, ⟨x, y⟩ₖ ∈ f → ⟨x, z⟩ₖ ∈ g → y = z := by
    intro f hf g hg x y z hxy hxz
    obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
    exact (value_eq_of_kpair_mem (hseq h hh).2.1 (hfh _ hxy)).symm.trans
      (value_eq_of_kpair_mem (hseq h hh).2.1 (hgh _ hxz))
  have : IsFunction (⋃ˢ C) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ IsFunction.of_mem (hseq f hf).2.1) hcoh
  have hd : domain (⋃ˢ C) = α := by
    ext i
    constructor
    · intro hi
      obtain ⟨_, hq⟩ := mem_domain_iff.mp hi
      obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hq
      exact (hdom i).mpr ⟨f, hf, mem_domain_of_kpair_mem hif⟩
    · intro hi
      obtain ⟨f, hf, hif⟩ := (hdom i).mp hi
      obtain ⟨_, hq⟩ := mem_domain_iff.mp hif
      exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hf, hq⟩)
  have hr : range (⋃ˢ C) ⊆ (rationals : V) := fun _ hq ↦ by
    obtain ⟨_, hi⟩ := mem_range_iff.mp hq
    obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hi
    exact (mem_of_mem_functions (hseq f hf).2.1 hif).2
  have hu : ⋃ˢ C ∈ (rationals : V) ^ α := by
    have hh := mem_function_of_mem_function_of_subset (IsFunction.mem_function (⋃ˢ C)) hr
    rwa [hd] at hh
  refine ⟨hα, hu, fun i hi j hj hij ↦ ?_⟩
  obtain ⟨f, hf, hif⟩ := (hdom i).mp hi
  obtain ⟨g, hg, hjg⟩ := (hdom j).mp hj
  obtain ⟨h, hh, hfh, hgh⟩ := hdir f hf g hg
  obtain ⟨_, _, hqi⟩ := exists_of_mem_function (hseq f hf).2.1 i hif
  obtain ⟨_, _, hqj⟩ := exists_of_mem_function (hseq g hg).2.1 j hjg
  have hiH := hfh _ hqi
  have hjH := hgh _ hqj
  have hlt := (hseq h hh).2.2 i (mem_domain_of_kpair_mem hiH) j (mem_domain_of_kpair_mem hjH) hij
  rw [value_eq_of_kpair_mem (hseq h hh).2.1 hiH, value_eq_of_kpair_mem (hseq h hh).2.1 hjH] at hlt
  rw [value_eq_of_kpair_mem hu (mem_sUnion_iff.mpr ⟨f, hf, hqi⟩),
    value_eq_of_kpair_mem hu (mem_sUnion_iff.mpr ⟨g, hg, hqj⟩)]
  exact hlt

theorem rationalUpperBound_sUnion {C q : V} (hq : q ∈ (rationals : V))
    (hbound : ∀ f ∈ C, IsRationalUpperBound f q) :
    IsRationalUpperBound (⋃ˢ C) q :=
  ⟨hq, fun x hx ↦ by
    obtain ⟨_, hi⟩ := mem_range_iff.mp hx
    obtain ⟨f, hf, hif⟩ := mem_sUnion_iff.mp hi
    exact (hbound f hf).2 x (mem_range_of_kpair_mem hif)⟩

theorem rationalHeadroom_sUnion {C r q : V} (hrq : rationalLT r q)
    (hbound : ∀ f ∈ C, IsRationalUpperBound f r) :
    HasRationalHeadroom (⋃ˢ C) q :=
  ⟨rationalLT_mem_right hrq, r, rationalUpperBound_sUnion (rationalLT_mem_left hrq) hbound, hrq⟩

theorem increasingRationalSequence_sUnion_restrict {C α f : V}
    (hu : IsIncreasingRationalSequence (⋃ˢ C) α)
    (hf : f ∈ C) (hseq : IsIncreasingRationalSequence f (domain f)) :
    (⋃ˢ C) ↾ (domain f) = f := by
  have hd : domain f ⊆ α := fun _ hi ↦ by
    obtain ⟨_, hq⟩ := mem_domain_iff.mp hi
    exact (mem_of_mem_functions hu.2.1 (mem_sUnion_iff.mpr ⟨f, hf, hq⟩)).1
  apply Eq.symm
  apply function_eq_of_subset hseq.2.1 (restrict_mem_function_of_subset hu.2.1 hd)
  intro p hp
  obtain ⟨i, hi, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hseq.2.1 p hp)
  exact kpair_mem_restrict_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f, hf, hp⟩, hi⟩

/-- Limit-stage extension engine driven by a surjection `e : ω → α`. -/
theorem exists_bounded_rational_limit_extension (hAC : HasChoice V)
    {H α e f r q : V} (hα : IsOrdinal α)
    (he : e ∈ α ^ (ω : V)) (heRange : range e = α)
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, HasRationalHeadroom g r → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h r)
    (hf : f ∈ H) (hfr : HasRationalHeadroom f r) (hrq : rationalLT r q) :
    ∃ u, IsIncreasingRationalSequence u α ∧ f ⊆ u ∧
      HasRationalHeadroom u q ∧ ∀ β ∈ α, (u ↾ β) ∈ H := by
  let B := sep H (fun g ↦ HasRationalHeadroom g r) (by zdef)
  have hfB : f ∈ B := mem_sep_iff.mpr ⟨hf, hfr⟩
  have hev (n : V) (hn : n ∈ (ω : V)) : e ‘ n ∈ α :=
    range_subset_of_mem_function he _ (value_mem_range he hn)
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation ((ω : V) ×ˢ B) B
    (fun p h ↦ kpair.π₂ p ⊆ h ∧ e ‘ (kpair.π₁ p) ∈ domain h) (by zdef) fun p hp ↦ by
      obtain ⟨n, hn, g, hg, rfl⟩ := mem_prod_iff.mp hp
      obtain ⟨hgH, hgr⟩ := mem_sep_iff.mp hg
      obtain ⟨h, hh, hgh, hih, hhr⟩ := hext g hgH hgr _ (hev n hn)
      exact ⟨h, mem_sep_iff.mpr ⟨hh, hhr⟩,
        by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hgh hih⟩
  let F : V → V := fun p ↦ ⟨succ (kpair.π₁ p), t ‘ p⟩ₖ
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hF (p : V) (hp : p ∈ (ω : V) ×ˢ B) : F p ∈ (ω : V) ×ˢ B := by
    obtain ⟨n, hn, g, hg, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨by simpa [F] using ω_succ_closed hn,
      range_subset_of_mem_function ht _ (value_mem_range ht (kpair_mem_iff.mpr ⟨hn, hg⟩))⟩
  obtain ⟨s, hs, hs0, hss⟩ := exists_bounded_omega_iteration F hFd
    (kpair_mem_iff.mpr ⟨zero_mem_ω, hfB⟩) hF
  have hsv (n : V) (hn : n ∈ (ω : V)) : s ‘ n ∈ (ω : V) ×ˢ B :=
    range_subset_of_mem_function hs _ (value_mem_range hs hn)
  have hFirst : ∀ n ∈ (ω : V), kpair.π₁ (s ‘ n) = n := by
    apply naturalNumber_induction (P := fun n ↦ kpair.π₁ (s ‘ n) = n) (by zdef)
    · rw [hs0, kpair.π₁_kpair]
    · intro n hn ih
      rw [hss n hn]
      simp only [F, kpair.π₁_kpair, ih]
  have hSecond (n : V) (hn : n ∈ (ω : V)) : kpair.π₂ (s ‘ n) ∈ B := by
    obtain ⟨_, _, g, hg, hh⟩ := mem_prod_iff.mp (hsv n hn)
    simpa only [hh, kpair.π₂_kpair] using hg
  have hGdef : ℒₛₑₜ-function₁[V] (fun n : V ↦ kpair.π₂ (s ‘ n)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂)
      (Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance)
  let g := graphOfDefinable (ω : V) B (fun n ↦ kpair.π₂ (s ‘ n)) hGdef
  have hg : g ∈ B ^ (ω : V) := graphOfDefinable_mem_function hGdef hSecond
  have hgv (n : V) (hn : n ∈ (ω : V)) : g ‘ n = kpair.π₂ (s ‘ n) :=
    value_graphOfDefinable hGdef hSecond hn
  have hStep (n : V) (hn : n ∈ (ω : V)) :
      g ‘ n ⊆ g ‘ (succ n) ∧ e ‘ n ∈ domain (g ‘ (succ n)) := by
    have hh := hts _ (hsv n hn)
    rw [← hgv n hn, hFirst n hn] at hh
    have hv : g ‘ (succ n) = t ‘ (s ‘ n) := by
      rw [hgv _ (ω_succ_closed hn), hss n hn]
      simp only [F, kpair.π₂_kpair]
    rwa [hv]
  have hInc := subsetIncreasing_omega_of_successor hg fun n hn ↦ (hStep n hn).1
  have hDirected := hInc.range_directed IsOrdinal.ω
    (ne_empty_iff_isNonempty.mpr ⟨0, zero_mem_ω⟩)
  have hInH (a : V) (ha : a ∈ range g) : a ∈ H :=
    (mem_sep_iff.mp (range_subset_of_mem_function hg a ha)).1
  have hCoverage : ∀ i, i ∈ α ↔ ∃ a ∈ range g, i ∈ domain a := by
    intro i
    constructor
    · intro hi
      obtain ⟨n, hni⟩ := mem_range_iff.mp (heRange.symm ▸ hi)
      have hn := (mem_of_mem_functions he hni).1
      refine ⟨g ‘ (succ n), value_mem_range hg (ω_succ_closed hn), ?_⟩
      simpa only [value_eq_of_kpair_mem he hni] using (hStep n hn).2
    · rintro ⟨a, ha, hi⟩
      exact hdom a (hInH a ha) i hi
  have hu := increasingRationalSequence_sUnion hα
    (fun a ha ↦ hseq a (hInH a ha)) hDirected.2 hCoverage
  refine ⟨⋃ˢ range g, hu, ?_, ?_, ?_⟩
  · have h0 : g ‘ 0 = f := by rw [hgv _ zero_mem_ω, hs0, kpair.π₂_kpair]
    exact subset_sUnion_of_mem (h0 ▸ value_mem_range hg zero_mem_ω)
  · exact rationalHeadroom_sUnion hrq fun a ha ↦
      (mem_sep_iff.mp (range_subset_of_mem_function hg a ha)).2.upperBound
  · intro β hβ
    obtain ⟨a, ha, hβa⟩ := (hCoverage β).mp hβ
    have hEq := increasingRationalSequence_sUnion_restrict hu ha (hseq a (hInH a ha))
    have hsub : β ⊆ domain a := (hseq a (hInH a ha)).1.transitive _ hβa
    have hEq' := congrArg (fun v : V ↦ v ↾ β) hEq
    rw [restrict_restrict_of_subset hsub] at hEq'
    rw [hEq']
    exact hrestrict a (hInH a ha) β hβa

/-! ### Successor and limit levels of rational level systems -/

noncomputable def rationalSuccessorLevel (A α : V) : V :=
  {g ∈ (rationals : V) ^ succ α ;
    ∃ f ∈ A, ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
      g = rationalSequenceAppend f α s}

theorem mem_rationalSuccessorLevel {g A α : V} :
    g ∈ rationalSuccessorLevel A α ↔
      g ∈ (rationals : V) ^ succ α ∧
      ∃ f ∈ A, ∃ s ∈ (rationals : V), IsRationalUpperBound f s ∧
        g = rationalSequenceAppend f α s := mem_sep_iff

theorem rationalSuccessorLevel_increasing {A α g : V}
    (hA : ∀ f ∈ A, IsIncreasingRationalSequence f α)
    (hg : g ∈ rationalSuccessorLevel A α) :
    IsIncreasingRationalSequence g (succ α) := by
  obtain ⟨_, f, hf, _, _, hs, rfl⟩ := mem_rationalSuccessorLevel.mp hg
  exact (hA f hf).append hs

theorem rationalSuccessorLevel_restrict {A α g : V}
    (hA : ∀ f ∈ A, IsIncreasingRationalSequence f α)
    (hg : g ∈ rationalSuccessorLevel A α) : (g ↾ α) ∈ A := by
  obtain ⟨_, f, hf, _, _, _, rfl⟩ := mem_rationalSuccessorLevel.mp hg
  rw [rationalSequenceAppend_restrict (hA f hf).2.1]
  exact hf

theorem rationalSuccessorLevel_extends {A α f q : V}
    (hf : f ∈ A) (h : IsIncreasingRationalSequence f α)
    (hq : HasRationalHeadroom f q) :
    ∃ g ∈ rationalSuccessorLevel A α, f ⊆ g ∧ HasRationalHeadroom g q := by
  obtain ⟨s, hs, hfs, hg, hb⟩ := h.exists_append_with_headroom hq
  exact ⟨rationalSequenceAppend f α s,
    mem_rationalSuccessorLevel.mpr ⟨hg.2.1, f, hf, s, hs, hfs, rfl⟩,
    fun _ hx ↦ mem_insert.mpr (Or.inr hx), hb⟩

theorem rationalSuccessorLevel_countable {A α : V}
    (hA : ∀ f ∈ A, f ∈ (rationals : V) ^ α) (hc : A ≤# (ω : V)) :
    rationalSuccessorLevel A α ≤# (ω : V) := by
  let F : V → V := fun p ↦ rationalSequenceAppend (kpair.π₁ p) α (kpair.π₂ p)
  have hd : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hm : ∀ p ∈ A ×ˢ (rationals : V), F p ∈ (rationals : V) ^ succ α := fun p hp ↦ by
    obtain ⟨f, hf, s, hs, rfl⟩ := mem_prod_iff.mp hp
    simpa [F] using rationalSequenceAppend_mem_function (hA f hf) hs
  let e := graphOfDefinable (A ×ˢ (rationals : V)) ((rationals : V) ^ succ α) F hd
  have he : e ∈ ((rationals : V) ^ succ α) ^ (A ×ˢ (rationals : V)) :=
    graphOfDefinable_mem_function hd hm
  have hsub : rationalSuccessorLevel A α ⊆ range e := fun g hg ↦ by
    obtain ⟨_, f, hf, s, hs, _, rfl⟩ := mem_rationalSuccessorLevel.mp hg
    have hp : ⟨f, s⟩ₖ ∈ A ×ˢ (rationals : V) := kpair_mem_iff.mpr ⟨hf, hs⟩
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hp, by simpa [F] using hm _ hp, by simp [F]⟩)
  have hp : A ×ˢ (rationals : V) ≤# (ω : V) :=
    (CardLE.prod hc rationals_cardEQ_omega.le).trans
      (prod_cardEQ_self_of_isCardinal_of_ω_subset (isCardinal_ω (V := V)) (subset_refl _)).le
  exact (cardLE_of_subset hsub).trans (range_cardLE_omega_of_mem_function_of_cardLE_omega he hp)

theorem exists_countable_rational_limit_level (hAC : HasChoice V)
    {H α e : V} (hα : IsOrdinal α)
    (he : e ∈ α ^ (ω : V)) (heRange : range e = α)
    (hCount : H ≤# (ω : V))
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, ∀ q, HasRationalHeadroom g q → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h q) :
    ∃ A, A ≤# (ω : V) ∧
      (∀ u ∈ A, IsIncreasingRationalSequence u α ∧ (∃ q, HasRationalHeadroom u q) ∧
        ∀ β ∈ α, (u ↾ β) ∈ H) ∧
      ∀ f ∈ H, ∀ q, HasRationalHeadroom f q →
        ∃ u ∈ A, f ⊆ u ∧ HasRationalHeadroom u q := by
  let D := sep (H ×ˢ (rationals : V))
    (fun p ↦ HasRationalHeadroom (kpair.π₁ p) (kpair.π₂ p)) (by zdef)
  let P : V → V → Prop := fun p u ↦
    IsIncreasingRationalSequence u α ∧ kpair.π₁ p ⊆ u ∧
      HasRationalHeadroom u (kpair.π₂ p) ∧ ∀ β ∈ α, (u ↾ β) ∈ H
  have hPd : ℒₛₑₜ-relation[V] P := by unfold P; zdef
  have hTotal : ∀ p ∈ D, ∃ u ∈ (rationals : V) ^ α, P p u := by
    intro p hp
    obtain ⟨hpProd, hpHead⟩ := mem_sep_iff.mp hp
    obtain ⟨f, hf, q, _, rfl⟩ := mem_prod_iff.mp hpProd
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hpHead
    obtain ⟨_, s, hs, hsq⟩ := hpHead
    obtain ⟨r, hr, hsr, hrq⟩ := exists_rational_between hsq
    have hfr : HasRationalHeadroom f r := ⟨hr, s, hs, hsr⟩
    obtain ⟨u, hu, hfu, huq, hres⟩ := exists_bounded_rational_limit_extension hAC
      hα he heRange hseq hdom hrestrict
      (fun g hg hgr i hi ↦ hext g hg r hgr i hi) hf hfr hrq
    exact ⟨u, hu.2.1,
      by simpa only [P, kpair.π₁_kpair, kpair.π₂_kpair] using And.intro hu ⟨hfu, huq, hres⟩⟩
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation D ((rationals : V) ^ α) P hPd hTotal
  have hD : D ≤# (ω : V) :=
    (cardLE_of_subset (fun _ hp ↦ (mem_sep_iff.mp hp).1)).trans
      ((CardLE.prod hCount rationals_cardEQ_omega.le).trans
        (prod_cardEQ_self_of_isCardinal_of_ω_subset (isCardinal_ω (V := V)) (subset_refl _)).le)
  refine ⟨range t, range_cardLE_omega_of_mem_function_of_cardLE_omega ht hD, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hpu⟩ := mem_range_iff.mp hu
    have hp := (mem_of_mem_functions ht hpu).1
    have hs := hts p hp
    rw [value_eq_of_kpair_mem ht hpu] at hs
    exact ⟨hs.1, ⟨kpair.π₂ p, hs.2.2.1⟩, hs.2.2.2⟩
  · intro f hf q hq
    have hp : ⟨f, q⟩ₖ ∈ D := mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨hf, hq.1⟩, by simpa only [kpair.π₁_kpair, kpair.π₂_kpair]⟩
    refine ⟨t ‘ ⟨f, q⟩ₖ, value_mem_range ht hp, ?_⟩
    have hs := hts _ hp
    exact ⟨by simpa only [kpair.π₁_kpair] using hs.2.1,
      by simpa only [kpair.π₂_kpair] using hs.2.2.1⟩

theorem exists_countable_rational_limit_level_of_countable (hAC : HasChoice V)
    {H α : V} (hα : IsLimitOrdinal α) (hαCount : α ≤# (ω : V))
    (hCount : H ≤# (ω : V))
    (hseq : ∀ g ∈ H, IsIncreasingRationalSequence g (domain g))
    (hdom : ∀ g ∈ H, domain g ⊆ α)
    (hrestrict : ∀ g ∈ H, ∀ β ∈ domain g, (g ↾ β) ∈ H)
    (hext : ∀ g ∈ H, ∀ q, HasRationalHeadroom g q → ∀ i ∈ α,
      ∃ h ∈ H, g ⊆ h ∧ i ∈ domain h ∧ HasRationalHeadroom h q) :
    ∃ A, A ≤# (ω : V) ∧
      (∀ u ∈ A, IsIncreasingRationalSequence u α ∧ (∃ q, HasRationalHeadroom u q) ∧
        ∀ β ∈ α, (u ↾ β) ∈ H) ∧
      ∀ f ∈ H, ∀ q, HasRationalHeadroom f q →
        ∃ u ∈ A, f ⊆ u ∧ HasRationalHeadroom u q := by
  have hc : (ω : V) ≋ α := ⟨cardLE_of_subset (omega_subset_of_isLimitOrdinal hα), hαCount⟩
  obtain ⟨e, he⟩ := hc.exists_bijective
  exact exists_countable_rational_limit_level hAC hα.1 he.1 he.2.2
    hCount hseq hdom hrestrict hext

/-! ### Coherent rational level systems and transfinite recursion -/

def IsBoundedRationalLevel (A α : V) : Prop :=
  A ≤# (ω : V) ∧ IsNonempty A ∧
    ∀ f ∈ A, IsIncreasingRationalSequence f α ∧ ∃ q, HasRationalHeadroom f q

instance IsBoundedRationalLevel.definable : ℒₛₑₜ-relation[V] IsBoundedRationalLevel := by
  unfold IsBoundedRationalLevel
  zdef

/-- A `θ`-indexed coherent system of countable bounded rational levels. -/
def IsRationalLevelSystem (F θ : V) : Prop :=
  IsOrdinal θ ∧ IsFunction F ∧ domain F = θ ∧
    (∀ α ∈ θ, IsBoundedRationalLevel (F ‘ α) α) ∧
    (∀ α ∈ θ, ∀ β ∈ α, ∀ f ∈ F ‘ α, (f ↾ β) ∈ F ‘ β) ∧
    ∀ β ∈ θ, ∀ α ∈ β, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
      ∃ g ∈ F ‘ β, f ⊆ g ∧ HasRationalHeadroom g q

instance IsRationalLevelSystem.definable : ℒₛₑₜ-relation[V] IsRationalLevelSystem := by
  unfold IsRationalLevelSystem
  zdef

theorem IsRationalLevelSystem.mem_function {F θ : V} (h : IsRationalLevelSystem F θ) :
    F ∈ (range F) ^ θ := by
  have : IsFunction F := h.2.1
  simpa only [h.2.2.1] using IsFunction.mem_function F

theorem IsRationalLevelSystem.level {F θ α : V} (h : IsRationalLevelSystem F θ)
    (hα : α ∈ θ) : IsBoundedRationalLevel (F ‘ α) α := h.2.2.2.1 α hα

theorem IsRationalLevelSystem.mem_union_iff {F θ f : V} (h : IsRationalLevelSystem F θ) :
    f ∈ ⋃ˢ range F ↔ ∃ α ∈ θ, f ∈ F ‘ α := by
  constructor
  · intro hf
    obtain ⟨A, hA, hfA⟩ := mem_sUnion_iff.mp hf
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    exact ⟨α, (mem_of_mem_functions h.mem_function hαA).1,
      (value_eq_of_kpair_mem h.mem_function hαA).symm ▸ hfA⟩
  · rintro ⟨α, hα, hf⟩
    exact mem_sUnion_iff.mpr ⟨F ‘ α, value_mem_range h.mem_function hα, hf⟩

theorem IsRationalLevelSystem.union_node {F θ f : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    IsIncreasingRationalSequence f (domain f) ∧ domain f ∈ θ ∧
      f ∈ F ‘ (domain f) ∧ ∃ q, HasRationalHeadroom f q := by
  obtain ⟨α, hα, hf⟩ := h.mem_union_iff.mp hf
  have hs := (h.level hα).2.2 f hf
  rw [domain_eq_of_mem_function hs.1.2.1]
  exact ⟨hs.1, hα, hf, hs.2⟩

theorem IsRationalLevelSystem.union_countable {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hc : θ ≤# (ω : V)) : ⋃ˢ range F ≤# (ω : V) := by
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega h.mem_function hc)
  intro A hA
  obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
  have hα := (mem_of_mem_functions h.mem_function hαA).1
  exact (value_eq_of_kpair_mem h.mem_function hαA) ▸ (h.level hα).1

theorem IsRationalLevelSystem.union_restrict {F θ f β : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) (hβ : β ∈ domain f) : (f ↾ β) ∈ ⋃ˢ range F := by
  have hn := h.union_node hf
  exact h.mem_union_iff.mpr ⟨β, h.1.transitive _ hn.2.1 _ hβ,
    h.2.2.2.2.1 _ hn.2.1 β hβ f hn.2.2.1⟩

theorem IsRationalLevelSystem.union_extends {F θ f q i : V}
    (h : IsRationalLevelSystem F θ) (hl : IsLimitOrdinal θ)
    (hf : f ∈ ⋃ˢ range F) (hq : HasRationalHeadroom f q) (hi : i ∈ θ) :
    ∃ g ∈ ⋃ˢ range F, f ⊆ g ∧ i ∈ domain g ∧ HasRationalHeadroom g q := by
  have hn := h.union_node hf
  rcases h.1.trichotomy i hi (domain f) hn.2.1 with hid | he | hdi
  · exact ⟨f, hf, subset_refl _, hid, hq⟩
  · have hs := hl.succ_mem hn.2.1
    obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 _ hs _ (mem_succ_self _) f hn.2.2.1 q hq
    have hd := domain_eq_of_mem_function ((h.level hs).2.2 g hg).1.2.1
    exact ⟨g, h.mem_union_iff.mpr ⟨_, hs, hg⟩, hfg, by rw [hd, he]; exact mem_succ_self _, hgq⟩
  · have hs := hl.succ_mem hi
    obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 _ hs _ (mem_succ_iff.mpr (Or.inr hdi))
      f hn.2.2.1 q hq
    have hd := domain_eq_of_mem_function ((h.level hs).2.2 g hg).1.2.1
    exact ⟨g, h.mem_union_iff.mpr ⟨_, hs, hg⟩, hfg, by rw [hd]; exact mem_succ_self _, hgq⟩

theorem IsRationalLevelSystem.exists_limit_level {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hl : IsLimitOrdinal θ) (hc : θ ≤# (ω : V)) :
    ∃ A, IsBoundedRationalLevel A θ ∧
      (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
      ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  obtain ⟨A, hA, hNodes, hExt⟩ := exists_countable_rational_limit_level_of_countable
    hAC hl hc (h.union_countable hAC hc)
    (fun f hf ↦ (h.union_node hf).1)
    (fun f hf ↦ h.1.transitive _ (h.union_node hf).2.1)
    (fun f hf β hβ ↦ h.union_restrict hf hβ)
    (fun f hf q hq i hi ↦ h.union_extends hl hf hq hi)
  have hNon : IsNonempty A := by
    obtain ⟨α, hα⟩ := ne_empty_iff_isNonempty.mp hl.2.1
    obtain ⟨f, hf⟩ := (h.level hα).2.1
    obtain ⟨q, hq⟩ := ((h.level hα).2.2 f hf).2
    obtain ⟨g, hg, _⟩ := hExt f (h.mem_union_iff.mpr ⟨α, hα, hf⟩) q hq
    exact ⟨g, hg⟩
  refine ⟨A, ⟨hA, hNon, fun f hf ↦ ⟨(hNodes f hf).1, (hNodes f hf).2.1⟩⟩, ?_, ?_⟩
  · intro f hf β hβ
    have hn := h.union_node ((hNodes f hf).2.2 β hβ)
    have hd := domain_eq_of_mem_function
      (restrict_mem_function_of_subset (hNodes f hf).1.2.1 (h.1.transitive _ hβ))
    simpa only [hd] using hn.2.2.1
  · intro α hα f hf q hq
    exact hExt f (h.mem_union_iff.mpr ⟨α, hα, hf⟩) q hq

theorem empty_boundedRationalLevel : IsBoundedRationalLevel ({∅} : V) ∅ := by
  refine ⟨(IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _),
    ⟨∅, mem_singleton_iff.mpr rfl⟩, ?_⟩
  intro f hf
  have he := mem_singleton_iff.mp hf
  subst f
  exact ⟨empty_increasingRationalSequence, rationalOfNat 0,
    empty_hasRationalHeadroom (rationalOfNat_mem_rationals zero_mem_ω)⟩

theorem IsBoundedRationalLevel.successor {A α : V} (h : IsBoundedRationalLevel A α) :
    IsBoundedRationalLevel (rationalSuccessorLevel A α) (succ α) := by
  refine ⟨rationalSuccessorLevel_countable (fun f hf ↦ (h.2.2 f hf).1.2.1) h.1, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := h.2.1
    obtain ⟨q, hq⟩ := (h.2.2 f hf).2
    obtain ⟨g, hg, _⟩ := rationalSuccessorLevel_extends hf (h.2.2 f hf).1 hq
    exact ⟨g, hg⟩
  · intro g hg
    refine ⟨rationalSuccessorLevel_increasing (fun f hf ↦ (h.2.2 f hf).1) hg, ?_⟩
    obtain ⟨_, f, hf, s, hs, hfs, rfl⟩ := mem_rationalSuccessorLevel.mp hg
    obtain ⟨n, hn, hsn⟩ := exists_nat_gt_rational hs
    obtain ⟨m, hm, hnm⟩ := exists_nat_gt_rational (rationalOfNat_mem_rationals hn)
    exact ⟨rationalOfNat m, rationalOfNat_mem_rationals hm, rationalOfNat n,
      (hfs.mono hsn).append hsn, hnm⟩

theorem IsRationalLevelSystem.exists_successor_level {F α : V}
    (h : IsRationalLevelSystem F (succ α)) :
    ∃ A, IsBoundedRationalLevel A (succ α) ∧
      (∀ f ∈ A, ∀ β ∈ succ α, (f ↾ β) ∈ F ‘ β) ∧
      ∀ β ∈ succ α, ∀ f ∈ F ‘ β, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  have hα := mem_succ_self α
  have hL := h.level hα
  refine ⟨rationalSuccessorLevel (F ‘ α) α, hL.successor, ?_, ?_⟩
  · intro f hf β hβ
    have hfα := rationalSuccessorLevel_restrict (fun f hf ↦ (hL.2.2 f hf).1) hf
    rcases mem_succ_iff.mp hβ with rfl | hβα
    · exact hfα
    · have hh := h.2.2.2.2.1 α hα β hβα (f ↾ α) hfα
      have hsub : β ⊆ α := (h.1.of_mem hα).transitive _ hβα
      simpa only [restrict_restrict_of_subset hsub] using hh
  · intro β hβ f hf q hq
    rcases mem_succ_iff.mp hβ with rfl | hβα
    · exact rationalSuccessorLevel_extends hf (hL.2.2 f hf).1 hq
    · obtain ⟨g, hg, hfg, hgq⟩ := h.2.2.2.2.2 α hα β hβα f hf q hq
      obtain ⟨u, hu, hgu, huq⟩ := rationalSuccessorLevel_extends hg (hL.2.2 g hg).1 hgq
      exact ⟨u, hu, subset_trans hfg hgu, huq⟩

theorem IsRationalLevelSystem.exists_next_level {F θ : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hc : θ ≤# (ω : V)) :
    ∃ A, IsBoundedRationalLevel A θ ∧
      (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
      ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
        ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q := by
  by_cases hz : θ = ∅
  · subst θ
    exact ⟨{∅}, empty_boundedRationalLevel, by simp, by simp⟩
  · by_cases hs : ∃ α, θ = succ α
    · obtain ⟨α, rfl⟩ := hs
      exact h.exists_successor_level
    · refine h.exists_limit_level hAC ⟨h.1, hz, fun β hβ ↦ ?_⟩ hc
      have : IsOrdinal θ := h.1
      have : IsOrdinal (succ β) := (h.1.of_mem hβ).succ
      have hsub : succ β ⊆ θ := fun x hx ↦
        (mem_succ_iff.mp hx).elim (fun he ↦ he.symm ▸ hβ) (h.1.transitive _ hβ x)
      rcases IsOrdinal.subset_iff.mp hsub with he | hm
      · exact (hs ⟨β, he.symm⟩).elim
      · exact hm

def IsNextRationalLevel (A F θ : V) : Prop :=
  IsBoundedRationalLevel A θ ∧
    (∀ f ∈ A, ∀ β ∈ θ, (f ↾ β) ∈ F ‘ β) ∧
    ∀ α ∈ θ, ∀ f ∈ F ‘ α, ∀ q, HasRationalHeadroom f q →
      ∃ g ∈ A, f ⊆ g ∧ HasRationalHeadroom g q

instance IsNextRationalLevel.definable : ℒₛₑₜ-relation₃[V] IsNextRationalLevel := by
  unfold IsNextRationalLevel
  zdef

theorem IsBoundedRationalLevel.mem_ambient {A α κ : V} (h : IsBoundedRationalLevel A α)
    (hακ : α ⊆ κ) : A ∈ ℘ (℘ (κ ×ˢ (rationals : V))) := by
  apply mem_power_iff.mpr
  intro f hf
  apply mem_power_iff.mpr
  intro p hp
  obtain ⟨i, hi, q, hq, rfl⟩ := mem_prod_iff.mp
    (subset_prod_of_mem_function (h.2.2 f hf).1.2.1 p hp)
  exact kpair_mem_iff.mpr ⟨hακ i hi, hq⟩

theorem IsRationalLevelSystem.mem_ambient {F θ κ : V} (h : IsRationalLevelSystem F θ)
    (hθκ : θ ⊆ κ) : F ∈ ℘ (κ ×ˢ ℘ (℘ (κ ×ˢ (rationals : V)))) := by
  apply mem_power_iff.mpr
  intro p hp
  obtain ⟨i, hi, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function h.mem_function p hp)
  have he := value_eq_of_kpair_mem h.mem_function hp
  exact kpair_mem_iff.mpr ⟨hθκ i hi, he ▸
    (h.level hi).mem_ambient (subset_trans (h.1.transitive _ hi) hθκ)⟩

theorem exists_rationalLevelSystem_of_step {κ : V} (hκ : IsOrdinal κ)
    (Step : V → V) (hd : ℒₛₑₜ-function₁[V] Step)
    (hStep : ∀ θ ∈ κ, ∀ F, IsRationalLevelSystem F θ → IsNextRationalLevel (Step F) F θ) :
    ∃ F, IsRationalLevelSystem F κ := by
  let v := Replacement.transfiniteRec Step hd
  have hvd : ℒₛₑₜ-function₁[V] v := Replacement.transfiniteRec_definable hd
  have hPairDef : ℒₛₑₜ-function₁[V] (fun i : V ↦ ⟨i, v i⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) inferInstance hvd
  let R : V → V := fun α ↦ repl (fun i ↦ ⟨i, v i⟩ₖ) hPairDef α
  have hRd : ℒₛₑₜ-function₁[V] R := by
    have hh : ℒₛₑₜ-relation[V] (fun y x ↦ ∀ p, p ∈ y ↔ ∃ i ∈ x, p = ⟨i, v i⟩ₖ) := by
      zdef
    apply hh.of_iff
    intro w
    change w 0 = R (w 1) ↔ _
    simp only [mem_ext_iff, R, repl_spec hPairDef]
  have hRfun (α : V) : IsFunction (R α) := by
    refine ⟨α, range (R α), mem_function.intro ?_ ?_⟩
    · intro p hp
      obtain ⟨i, hi, rfl⟩ := (repl_spec hPairDef).mp hp
      exact kpair_mem_iff.mpr ⟨hi, mem_range_iff.mpr ⟨i, hp⟩⟩
    · intro x hx
      refine ⟨v x, (repl_spec hPairDef).mpr ⟨x, hx, rfl⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, _, he⟩ := (repl_spec hPairDef).mp hy
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      rfl
  have hRdom (α : V) : domain (R α) = α := by
    ext i
    constructor
    · intro hi
      obtain ⟨_, hy⟩ := mem_domain_iff.mp hi
      obtain ⟨i', hi', he⟩ := (repl_spec hPairDef).mp hy
      exact (kpair_iff.mp he).1 ▸ hi'
    · intro hi
      exact mem_domain_of_kpair_mem ((repl_spec hPairDef).mpr ⟨i, hi, rfl⟩)
  have hRf (α : V) : R α ∈ (range (R α)) ^ α := by
    have : IsFunction (R α) := hRfun α
    simpa only [hRdom α] using IsFunction.mem_function (R α)
  have hRV (α i : V) (hi : i ∈ α) : (R α) ‘ i = v i :=
    value_eq_of_kpair_mem (hRf α) ((repl_spec hPairDef).mpr ⟨i, hi, rfl⟩)
  have hVal (α : V) (hα : IsOrdinal α) : v α = Step (R α) := by
    simpa only [v, R] using Replacement.transfiniteRec_spec Step hd ⟨α, hα⟩
  have hBuild (α : V) (hα : IsOrdinal α)
      (hPrev : ∀ β ∈ α, IsNextRationalLevel (v β) (R β) β) :
      IsRationalLevelSystem (R α) α := by
    refine ⟨hα, hRfun α, hRdom α, ?_, ?_, ?_⟩
    · intro β hβ
      rw [hRV α β hβ]
      exact (hPrev β hβ).1
    · intro β hβ γ hγ f hf
      rw [hRV α β hβ] at hf
      rw [hRV α γ (hα.transitive _ hβ _ hγ), ← hRV β γ hγ]
      exact (hPrev β hβ).2.1 f hf γ hγ
    · intro β hβ γ hγ f hf q hq
      rw [hRV α γ (hα.transitive _ hβ _ hγ), ← hRV β γ hγ] at hf
      rw [hRV α β hβ]
      exact (hPrev β hβ).2.2 γ hγ f hf q hq
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → IsNextRationalLevel (v α.val) (R α.val) α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ∈ κ → IsNextRationalLevel (v α) (R α) α) (by zdef)
    intro α ih hακ
    have hs := hBuild α.val α.ordinal fun β hβ ↦
      ih ⟨β, α.ordinal.of_mem hβ⟩ (Ordinal.lt_def.mpr hβ) (hκ.transitive _ hακ _ hβ)
    rw [hVal α.val α.ordinal]
    exact hStep α.val hακ (R α.val) hs
  exact ⟨R κ, hBuild κ hκ fun β hβ ↦ hAll ⟨β, hκ.of_mem hβ⟩ hβ⟩

theorem exists_rationalLevelSystem (hAC : HasChoice V) {κ : V} (hκ : IsOrdinal κ)
    (hCount : ∀ θ ∈ κ, θ ≤# (ω : V)) : ∃ F, IsRationalLevelSystem F κ := by
  let M := ℘ (℘ (κ ×ˢ (rationals : V)))
  let D := sep (℘ (κ ×ˢ M))
    (fun F ↦ domain F ∈ κ ∧ IsRationalLevelSystem F (domain F)) (by zdef)
  obtain ⟨t, ht, hts⟩ := hAC.select_definable_relation D M
    (fun F A ↦ IsNextRationalLevel A F (domain F)) (by zdef) fun F hF ↦ by
      obtain ⟨_, hθ, hs⟩ := mem_sep_iff.mp hF
      obtain ⟨A, hA⟩ := hs.exists_next_level hAC (hCount _ hθ)
      exact ⟨A, hA.1.mem_ambient (hκ.transitive _ hθ), hA⟩
  let Step : V → V := fun F ↦ t ‘ F
  have hd : ℒₛₑₜ-function₁[V] Step := by unfold Step; zdef
  apply exists_rationalLevelSystem_of_step hκ Step hd
  intro θ hθ F hF
  have hFD : F ∈ D := mem_sep_iff.mpr ⟨hF.mem_ambient (hκ.transitive _ hθ),
    hF.2.2.1.symm ▸ hθ, hF.2.2.1.symm ▸ hF⟩
  have hh := hts F hFD
  simpa only [hF.2.2.1] using hh

theorem exists_omegaOne_rationalLevelSystem (hAC : HasChoice V) :
    ∃ F : V, IsRationalLevelSystem F (hartogs (ω : V)) :=
  exists_rationalLevelSystem hAC (hartogs_isCardinal _).1 fun _ hθ ↦ cardLE_of_mem_hartogs hθ

/-! ### Prefix-closed function trees and existence of an Aronszajn tree -/

theorem domain_subset_of_relation_subset {f g : V} (h : f ⊆ g) : domain f ⊆ domain g := by
  intro i hi
  obtain ⟨_, hq⟩ := mem_domain_iff.mp hi
  exact mem_domain_of_kpair_mem (h _ hq)

/-- A family of ordinal-domain `C`-valued functions closed under proper initial restrictions. -/
def IsPrefixClosedFunctionFamily (T C : V) : Prop :=
  ∀ f ∈ T, IsOrdinal (domain f) ∧ f ∈ C ^ domain f ∧ ∀ α ∈ domain f, f ↾ α ∈ T

instance IsPrefixClosedFunctionFamily.definable :
    ℒₛₑₜ-relation[V] IsPrefixClosedFunctionFamily := by
  unfold IsPrefixClosedFunctionFamily
  zdef

theorem IsPrefixClosedFunctionFamily.predecessor_iff {T C f g : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    g ∈ treePredecessors (inclusionOrder T) T f ↔ ∃ α ∈ domain f, g = f ↾ α := by
  have hn := h f hf
  constructor
  · intro hg
    obtain ⟨hg, hr, hne⟩ := mem_treePredecessors.mp hg
    have hgn := h g hg
    have hs := (mem_inclusionOrder.mp hr).2.2
    have hd := domain_subset_of_relation_subset hs
    have : IsOrdinal (domain f) := hn.1
    have : IsOrdinal (domain g) := hgn.1
    have hlt : domain g ∈ domain f := by
      rcases IsOrdinal.subset_iff.mp hd with he | hm
      · exact (hne (function_eq_of_subset (he ▸ hgn.2.1) hn.2.1 hs)).elim
      · exact hm
    refine ⟨domain g, hlt, ?_⟩
    apply function_eq_of_subset hgn.2.1 (restrict_mem_function_of_subset hn.2.1 hd)
    intro p hp
    obtain ⟨i, hi, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hgn.2.1 p hp)
    exact kpair_mem_restrict_iff.mpr ⟨hs _ hp, hi⟩
  · rintro ⟨α, hα, rfl⟩
    have hm := hn.2.2 α hα
    refine mem_treePredecessors.mpr ⟨hm, mem_inclusionOrder.mpr ⟨hm, hf, restrict_subset _ _⟩, ?_⟩
    intro he
    have hd := congrArg domain he
    rw [domain_eq_of_mem_function
      (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα))] at hd
    exact mem_irrefl _ (hd ▸ hα)

theorem IsPrefixClosedFunctionFamily.predecessor_orderIso {T C f : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    ∃ e, IsOrderIso (memRelOn (domain f)) (domain f)
      (treePredecessorOrder (inclusionOrder T) T f)
      (treePredecessors (inclusionOrder T) T f) e := by
  let P := treePredecessors (inclusionOrder T) T f
  have hn := h f hf
  have hm (α : V) (hα : α ∈ domain f) : f ↾ α ∈ P := (h.predecessor_iff hf).mpr ⟨α, hα, rfl⟩
  have hDef : ℒₛₑₜ-function₁[V] (fun α : V ↦ f ↾ α) := by zdef
  let e := graphOfDefinable (domain f) P (fun α ↦ f ↾ α) hDef
  have he : e ∈ P ^ domain f := graphOfDefinable_mem_function hDef hm
  have hv (α : V) (hα : α ∈ domain f) : e ‘ α = f ↾ α := value_graphOfDefinable hDef hm hα
  have hd (α : V) (hα : α ∈ domain f) : domain (f ↾ α) = α :=
    domain_eq_of_mem_function (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα))
  have hi : Injective e := by
    intro α β g hag hbg
    obtain ⟨ha, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hag
    obtain ⟨hb, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hbg
    have hh := congrArg domain (he₁.symm.trans he₂)
    simpa only [hd α ha, hd β hb] using hh
  have hr : range e = P := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro g hg
    obtain ⟨α, hα, rfl⟩ := (h.predecessor_iff hf).mp hg
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hα, hm α hα, rfl⟩)
  refine ⟨e, he, hi, hr, ?_⟩
  intro α hα β hβ
  rw [hv α hα, hv β hβ, kpair_mem_memRelOn_iff, kpair_mem_treePredecessorOrder]
  constructor
  · rintro ⟨_, _, hab⟩
    have hs : (f ↾ α) ⊆ f ↾ β := fun p hp ↦ by
      obtain ⟨i, hi, _, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function
        (restrict_mem_function_of_subset hn.2.1 (hn.1.transitive _ hα)) p hp)
      exact kpair_mem_restrict_iff.mpr ⟨(kpair_mem_restrict_iff.mp hp).1,
        (hn.1.of_mem hβ).transitive _ hab _ hi⟩
    refine ⟨hm α hα, hm β hβ, mem_inclusionOrder.mpr ⟨hn.2.2 α hα, hn.2.2 β hβ, hs⟩, ?_⟩
    intro hh
    have heq := congrArg domain hh
    rw [hd α hα, hd β hβ] at heq
    exact mem_irrefl β (heq ▸ hab)
  · rintro ⟨_, _, hr, hn'⟩
    have hs := domain_subset_of_relation_subset (mem_inclusionOrder.mp hr).2.2
    rw [hd α hα, hd β hβ] at hs
    have : IsOrdinal α := (h f hf).1.of_mem hα
    have : IsOrdinal β := (h f hf).1.of_mem hβ
    refine ⟨hα, hβ, ?_⟩
    rcases IsOrdinal.subset_iff.mp hs with hh | hh
    · exact (hn' (hh ▸ rfl)).elim
    · exact hh

theorem IsPrefixClosedFunctionFamily.isSetTree {T C : V} (h : IsPrefixClosedFunctionFamily T C) :
    IsSetTree (inclusionOrder T) T := by
  refine ⟨inclusionOrder_isPartialOrderOn T, fun f hf ↦ ?_⟩
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  have : IsOrdinal (domain f) := (h f hf).1
  exact he.wellOrderOn (wellOrderOn_memRelOn_subset (subset_refl _))
    fun _ hp ↦ (mem_inter_iff.mp hp).2

theorem IsPrefixClosedFunctionFamily.nodeHeight_eq {T C f : V}
    (h : IsPrefixClosedFunctionFamily T C) (hf : f ∈ T) :
    treeNodeHeight (inclusionOrder T) T f = domain f := by
  obtain ⟨e, he⟩ := h.predecessor_orderIso hf
  have hw := h.isSetTree.2 f hf
  have hh := (wellOrderTypeVal_eq_iff_isOrderIso hw).mpr ⟨(h f hf).1, e, he⟩
  simpa only [treeNodeHeight, wellOrderTypeValTotal_of_wellOrderOn hw] using hh.symm

theorem IsRationalLevelSystem.isPrefixClosedFunctionFamily {F θ : V}
    (h : IsRationalLevelSystem F θ) :
    IsPrefixClosedFunctionFamily (⋃ˢ range F) (rationals : V) := fun _f hf ↦
  ⟨(h.union_node hf).1.1, (h.union_node hf).1.2.1, fun _β hβ ↦ h.union_restrict hf hβ⟩

theorem IsRationalLevelSystem.isSetTree {F θ : V} (h : IsRationalLevelSystem F θ) :
    IsSetTree (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) :=
  h.isPrefixClosedFunctionFamily.isSetTree

theorem IsRationalLevelSystem.nodeHeight_eq {F θ f : V} (h : IsRationalLevelSystem F θ)
    (hf : f ∈ ⋃ˢ range F) :
    treeNodeHeight (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) f = domain f :=
  h.isPrefixClosedFunctionFamily.nodeHeight_eq hf

theorem IsRationalLevelSystem.chains_countable {F θ C : V} (h : IsRationalLevelSystem F θ)
    (hAC : HasChoice V) (hC : IsChainOn (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) C) :
    C ≤# (ω : V) := by
  let D := {β ∈ θ ; ∃ f ∈ C, β = domain f}
  let α := ⋃ˢ D
  have hα : IsOrdinal α := IsOrdinal.sUnion fun _ hβ ↦ h.1.of_mem (mem_sep_iff.mp hβ).1
  have hn (f : V) (hf : f ∈ C) := h.union_node (hC.1 f hf)
  have hd (f : V) (hf : f ∈ C) : domain f ∈ D := mem_sep_iff.mpr ⟨(hn f hf).2.1, f, hf, rfl⟩
  have hsub (f : V) (hf : f ∈ C) : domain f ⊆ α := subset_sUnion_of_mem (hd f hf)
  have hdir : ∀ f ∈ C, ∀ g ∈ C, ∃ a ∈ C, f ⊆ a ∧ g ⊆ a := fun f hf g hg ↦
    (hC.2 f hf g hg).elim
      (fun hh ↦ ⟨g, hg, (mem_inclusionOrder.mp hh).2.2, subset_refl _⟩)
      (fun hh ↦ ⟨f, hf, subset_refl _, (mem_inclusionOrder.mp hh).2.2⟩)
  have hcover : ∀ i, i ∈ α ↔ ∃ f ∈ C, i ∈ domain f := by
    intro i
    constructor
    · intro hi
      obtain ⟨β, hβ, hiβ⟩ := mem_sUnion_iff.mp hi
      obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp hβ
      exact ⟨f, hf, hiβ⟩
    · rintro ⟨f, hf, hi⟩
      exact hsub f hf i hi
  have hu := increasingRationalSequence_sUnion hα (fun f hf ↦ (hn f hf).1) hdir hcover
  have hInto (f : V) (hf : f ∈ C) : domain f ∈ succ α := by
    have : IsOrdinal α := hα
    have : IsOrdinal (domain f) := (hn f hf).1.1
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (hsub f hf))
  let e := graphOfDefinable C (succ α) domain inferInstance
  have he : e ∈ (succ α) ^ C := graphOfDefinable_mem_function inferInstance hInto
  have hi : Injective e := by
    intro f g β hfβ hgβ
    obtain ⟨hf, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hfβ
    obtain ⟨hg, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hgβ
    have hdEq := he₁.symm.trans he₂
    rcases hC.2 f hf g hg with hh | hh
    · exact function_eq_of_subset (hdEq ▸ (hn f hf).1.2.1) (hn g hg).1.2.1
        (mem_inclusionOrder.mp hh).2.2
    · exact (function_eq_of_subset (hdEq.symm ▸ (hn g hg).1.2.1) (hn f hf).1.2.1
        (mem_inclusionOrder.mp hh).2.2).symm
  exact (show C ≤# succ α from ⟨e, he, hi⟩).trans (hAC.succ_countable hu.domain_countable)

theorem IsRationalLevelSystem.treeLevel_eq {F θ α : V} (h : IsRationalLevelSystem F θ)
    (hα : α ∈ θ) :
    treeLevel (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) α = F ‘ α := by
  ext f
  constructor
  · intro hf
    obtain ⟨hfT, hh⟩ := mem_treeLevel.mp hf
    rw [h.nodeHeight_eq hfT] at hh
    exact hh ▸ (h.union_node hfT).2.2.1
  · intro hf
    have hfT := h.mem_union_iff.mpr ⟨α, hα, hf⟩
    exact mem_treeLevel.mpr ⟨hfT, (h.nodeHeight_eq hfT).trans
      (domain_eq_of_mem_function ((h.level hα).2.2 f hf).1.2.1)⟩

theorem IsRationalLevelSystem.countable_treeLevels {F θ : V} (h : IsRationalLevelSystem F θ) :
    HasCountableTreeLevels (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) := by
  intro α
  by_cases hα : α ∈ θ
  · rw [h.treeLevel_eq hα]
    exact (h.level hα).1
  · apply cardLE_of_subset
    intro f hf
    obtain ⟨hfT, hh⟩ := mem_treeLevel.mp hf
    rw [h.nodeHeight_eq hfT] at hh
    exact (hα (hh ▸ (h.union_node hfT).2.1)).elim

theorem IsRationalLevelSystem.heightSpectrum_eq {F θ : V} (h : IsRationalLevelSystem F θ) :
    treeHeightSpectrum (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) = θ := by
  ext α
  constructor
  · intro hα
    obtain ⟨f, hf, rfl⟩ := mem_treeHeightSpectrum.mp hα
    rw [h.nodeHeight_eq hf]
    exact (h.union_node hf).2.1
  · intro hα
    obtain ⟨f, hf⟩ := (h.level hα).2.1
    have hfT := h.mem_union_iff.mpr ⟨α, hα, hf⟩
    refine mem_treeHeightSpectrum.mpr ⟨f, hfT, ?_⟩
    rw [h.nodeHeight_eq hfT, domain_eq_of_mem_function ((h.level hα).2.2 f hf).1.2.1]

theorem IsRationalLevelSystem.heightSup_eq {F θ : V} (h : IsRationalLevelSystem F θ)
    (hl : IsLimitOrdinal θ) :
    treePredecessorHeightSup (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) = θ := by
  rw [treePredecessorHeightSup, h.heightSpectrum_eq, hl.sUnion_eq]

theorem IsRationalLevelSystem.isAronszajnTree {F : V}
    (h : IsRationalLevelSystem F (hartogs (ω : V))) (hAC : HasChoice V) :
    IsAronszajnTree (inclusionOrder (⋃ˢ range F)) (⋃ˢ range F) := by
  have hκ := hartogs_isCardinal (ω : V)
  have hω : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal isCardinal_ω.1
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ (hκ.1.transitive _ hω)
  exact ⟨h.isSetTree, h.heightSup_eq hl, h.countable_treeLevels,
    fun _ hC ↦ h.chains_countable hAC hC⟩

/-- **Existence of an Aronszajn tree** in `ZFC`. -/
theorem exists_aronszajnTree (hAC : HasChoice V) : ∃ R T : V, IsAronszajnTree R T := by
  obtain ⟨F, hF⟩ := exists_omegaOne_rationalLevelSystem hAC
  exact ⟨inclusionOrder (⋃ˢ range F), ⋃ˢ range F, hF.isAronszajnTree hAC⟩

end FFL.FirstOrder.SetTheory
