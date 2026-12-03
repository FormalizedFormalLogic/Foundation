module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Topology.BaireCategory

/-!
# Extended Nonnegative Reals and Series

This file develops the extended nonnegative half-line `[0, ∞]` in `ZF`, using the full
rational set `rationals` as `∞` and Dedekind lower cuts for finite nonnegative reals:

- `RealSet V` bridge lemmas for real ordering and multiplication;
- `nonnegativeRealInfinity`, `extendedNonnegativeReals`, order `extendedNonnegativeRealLE`,
  addition `extendedNonnegativeRealAdd`, and order completeness (`extendedNonnegativeSupremum`,
  `extendedNonnegativeInfimum`);
- internal partial sums (`IsExtendedNonnegativePartialSumSequence`) and extended series sums
  (`HasExtendedNonnegativeSum`), compatibility with `HasNonnegativeRealSum`, monotonicity,
  subseries bounds, one-term and two-term series, and choice-free positive summable error
  budgets (`exists_positive_summable_budget_zf`, `exists_positive_extendedSummable_budget_zf`);
- indexed extended sums via finite subsums (`IsFiniteIndexedExtendedSubsum`,
  `HasIndexedExtendedSum`), row-cost packaging (`exists_indexedExtendedRowCosts`),
  injective/bijective relabelling invariance, finite deletion/reordering/rotation,
  rectangular bounds, and exact termwise series addition (`HasExtendedNonnegativeSum.add_eq`).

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

/-! ### Additional real arithmetic bridges -/

lemma realLE_total {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE x y ∨ realLE y x :=
  le_total (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩

lemma realMul_comm {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul x y = realMul y x :=
  congrArg RealSet.val (mul_comm (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩)

lemma realMul_one_right {x : V} (hx : x ∈ (reals : V)) : realMul x realOne = x :=
  congrArg RealSet.val (mul_one (⟨x, hx⟩ : RealSet V))

lemma realMul_distrib_left {x y z : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hz : z ∈ (reals : V)) : realMul (realAdd x y) z = realAdd (realMul x z) (realMul y z) :=
  congrArg RealSet.val (add_mul (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩ ⟨z, hz⟩)

lemma realMul_pos {x y : V} (hx : realLT realZero x) (hy : realLT realZero y) :
    realLT realZero (realMul x y) :=
  mul_pos (a := (⟨x, hx.2.1⟩ : RealSet V)) (b := ⟨y, hy.2.1⟩) hx hy

lemma realZero_le_realMul {x y : V} (hx : realLE realZero x) (hy : realLE realZero y) :
    realLE realZero (realMul x y) :=
  mul_nonneg (a := (⟨x, hx.2.1⟩ : RealSet V)) (b := ⟨y, hy.2.1⟩) hx hy

lemma realLE_mul_right_of_pos {x y r : V} (h : realLE x y) (hr : realLT realZero r) :
    realLE (realMul x r) (realMul y r) := by
  change (⟨x, h.1⟩ : RealSet V) * ⟨r, hr.2.1⟩ ≤ ⟨y, h.2.1⟩ * ⟨r, hr.2.1⟩
  exact mul_le_mul_of_nonneg_right h (le_of_lt hr)

lemma realLT_mul_right_of_pos {x y r : V} (h : realLT x y) (hr : realLT realZero r) :
    realLT (realMul x r) (realMul y r) := by
  change (⟨x, h.1⟩ : RealSet V) * ⟨r, hr.2.1⟩ < ⟨y, h.2.1⟩ * ⟨r, hr.2.1⟩
  exact mul_lt_mul_of_pos_right h hr

lemma real_ne_zero_of_pos {x : V} (hx : realLT realZero x) : x ≠ realZero := fun he ↦
  realLT_irrefl (he ▸ hx)

lemma realHalf_pos : realLT (realZero : V) (realHalf : V) := by
  change (0 : RealSet V) < ⟨realHalf, realHalf_mem_reals⟩
  rw [realHalf_eq_inv_two]
  have h2 : (0 : RealSet V) < 2 := by linarith [zero_lt_one (α := RealSet V)]
  exact inv_pos.mpr h2

lemma realMul_half_add_self {x : V} (hx : x ∈ (reals : V)) :
    realAdd (realMul x realHalf) (realMul x realHalf) = x := by
  apply congrArg RealSet.val (a₁ := (⟨x, hx⟩ : RealSet V) * ⟨realHalf, realHalf_mem_reals⟩ +
    ⟨x, hx⟩ * ⟨realHalf, realHalf_mem_reals⟩) (a₂ := ⟨x, hx⟩)
  rw [realHalf_eq_inv_two]
  have h2 : (2 : RealSet V) ≠ 0 := by linarith [zero_lt_one (α := RealSet V)]
  field_simp [h2]
  ring

lemma realMul_half_lt_self {x : V} (hx : realLT realZero x) :
    realLT (realMul x realHalf) x := by
  change (⟨x, hx.2.1⟩ : RealSet V) * ⟨realHalf, realHalf_mem_reals⟩ < ⟨x, hx.2.1⟩
  rw [realHalf_eq_inv_two]
  have h2 : (0 : RealSet V) < 2 := by linarith [zero_lt_one (α := RealSet V)]
  have hlt : (2 : RealSet V)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; exact Or.inr (by linarith [zero_lt_one (α := RealSet V)])
  simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hx

lemma realMin_pos {x y : V} (hx : realLT realZero x) (hy : realLT realZero y) :
    realLT realZero (realMin x y) := by
  have hm := RealSet.realMin_eq_min ⟨x, hx.2.1⟩ ⟨y, hy.2.1⟩
  change (0 : RealSet V) < ⟨realMin x y, realMin_mem_reals hx.2.1 hy.2.1⟩
  have : (⟨realMin x y, realMin_mem_reals hx.2.1 hy.2.1⟩ : RealSet V) =
      min ⟨x, hx.2.1⟩ ⟨y, hy.2.1⟩ := RealSet.ext hm
  rw [this]
  exact lt_min hx hy

lemma realMin_le_left {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE (realMin x y) x := by
  have hm := RealSet.realMin_eq_min ⟨x, hx⟩ ⟨y, hy⟩
  change (⟨realMin x y, realMin_mem_reals hx hy⟩ : RealSet V) ≤ ⟨x, hx⟩
  have : (⟨realMin x y, realMin_mem_reals hx hy⟩ : RealSet V) = min ⟨x, hx⟩ ⟨y, hy⟩ :=
    RealSet.ext hm
  rw [this]
  exact min_le_left _ _

lemma realMin_le_right {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE (realMin x y) y := by
  have hm := RealSet.realMin_eq_min ⟨x, hx⟩ ⟨y, hy⟩
  change (⟨realMin x y, realMin_mem_reals hx hy⟩ : RealSet V) ≤ ⟨y, hy⟩
  have : (⟨realMin x y, realMin_mem_reals hx hy⟩ : RealSet V) = min ⟨x, hx⟩ ⟨y, hy⟩ :=
    RealSet.ext hm
  rw [this]
  exact min_le_right _ _

lemma realAdd_neg_add_right {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x (realNeg y)) y = x :=
  congrArg RealSet.val (neg_add_cancel_right (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩)

lemma realAdd_add_left_neg {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd (realAdd x y) (realNeg x) = y :=
  congrArg RealSet.val (a₁ := (⟨x, hx⟩ : RealSet V) + ⟨y, hy⟩ + -⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (by ring)

/-! ### Extended nonnegative reals `[0, ∞]` -/

/-- Positive infinity represented as the full rational lower cut. -/
noncomputable def nonnegativeRealInfinity : V := rationals

instance nonnegativeRealInfinity.definable :
    ℒₛₑₜ-predicate[V] (· = (nonnegativeRealInfinity : V)) := by
  unfold nonnegativeRealInfinity; zdef

/-- The extended nonnegative reals `[0, ∞]`. -/
noncomputable def extendedNonnegativeReals : V :=
  sep (℘ (rationals : V)) (fun x ↦ x = nonnegativeRealInfinity ∨ realLE realZero x)
    (by unfold realZero; zdef)

instance extendedNonnegativeReals.definable :
    ℒₛₑₜ-predicate[V] (· = (extendedNonnegativeReals : V)) := by
  unfold extendedNonnegativeReals realZero; zdef

@[simp] theorem mem_extendedNonnegativeReals {x : V} :
    x ∈ (extendedNonnegativeReals : V) ↔
      x = nonnegativeRealInfinity ∨ realLE realZero x := by
  constructor
  · exact fun hx ↦ (mem_sep_iff.mp hx).2
  · intro hx
    refine mem_sep_iff.mpr ⟨mem_power_iff.mpr ?_, hx⟩
    rcases hx with rfl | hx
    · exact subset_refl _
    · exact subset_rationals_of_mem_reals hx.2.1

theorem nonnegativeRealInfinity_not_real :
    (nonnegativeRealInfinity : V) ∉ (reals : V) :=
  fun h ↦ (mem_reals_iff.mp h).2.2.1 rfl

theorem ne_nonnegativeRealInfinity_of_real {x : V} (hx : x ∈ (reals : V)) :
    x ≠ nonnegativeRealInfinity := fun he ↦ nonnegativeRealInfinity_not_real (he ▸ hx)

@[simp] theorem infinity_mem_extendedNonnegativeReals :
    (nonnegativeRealInfinity : V) ∈ (extendedNonnegativeReals : V) :=
  mem_extendedNonnegativeReals.mpr (Or.inl rfl)

@[simp] theorem zero_mem_extendedNonnegativeReals :
    (realZero : V) ∈ (extendedNonnegativeReals : V) :=
  mem_extendedNonnegativeReals.mpr (Or.inr (realLE_refl realZero_mem_reals))

/-- Extended order on `[0, ∞]`, agreeing with inclusion of lower cuts. -/
def extendedNonnegativeRealLE (x y : V) : Prop :=
  x ∈ (extendedNonnegativeReals : V) ∧ y ∈ (extendedNonnegativeReals : V) ∧ x ⊆ y

instance extendedNonnegativeRealLE.definable : ℒₛₑₜ-relation[V] extendedNonnegativeRealLE := by
  unfold extendedNonnegativeRealLE; zdef

theorem extendedNonnegativeRealLE_refl {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x x := ⟨hx, hx, subset_refl x⟩

theorem extendedNonnegativeRealLE_trans {x y z : V}
    (hxy : extendedNonnegativeRealLE x y) (hyz : extendedNonnegativeRealLE y z) :
    extendedNonnegativeRealLE x z := ⟨hxy.1, hyz.2.1, subset_trans hxy.2.2 hyz.2.2⟩

theorem extendedNonnegativeRealLE_antisymm {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hyx : extendedNonnegativeRealLE y x) : x = y :=
  subset_antisymm hxy.2.2 hyx.2.2

theorem extendedNonnegativeRealLE_infinity {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x nonnegativeRealInfinity :=
  ⟨hx, infinity_mem_extendedNonnegativeReals, mem_power_iff.mp (mem_sep_iff.mp hx).1⟩

theorem zero_extendedNonnegativeRealLE {x : V} (hx : x ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE realZero x := by
  refine ⟨zero_mem_extendedNonnegativeReals, hx, ?_⟩
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · exact subset_rationals_of_mem_reals realZero_mem_reals
  · exact hx.2.2

theorem extendedNonnegativeRealLE_total {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE x y ∨ extendedNonnegativeRealLE y x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hxFinite
  · exact Or.inr (extendedNonnegativeRealLE_infinity hy)
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hyFinite
  · exact Or.inl (extendedNonnegativeRealLE_infinity hx)
  rcases realLE_total hxFinite.2.1 hyFinite.2.1 with hxy | hyx
  · exact Or.inl ⟨hx, hy, hxy.2.2⟩
  · exact Or.inr ⟨hy, hx, hyx.2.2⟩

theorem extendedNonnegativeRealLE_of_not_reverse {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hNot : ¬ extendedNonnegativeRealLE y x) : extendedNonnegativeRealLE x y :=
  (extendedNonnegativeRealLE_total hx hy).resolve_right hNot

theorem realLE.to_extendedNonnegativeRealLE {x y : V}
    (hxy : realLE x y) (hx : realLE realZero x) : extendedNonnegativeRealLE x y :=
  ⟨mem_extendedNonnegativeReals.mpr (Or.inr hx),
    mem_extendedNonnegativeReals.mpr (Or.inr (realLE_trans hx hxy)), hxy.2.2⟩

/-- Addition on `[0, ∞]`, with `∞` absorbing. -/
noncomputable def extendedNonnegativeRealAdd (x y : V) : V := by
  classical
  exact if x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity
    then nonnegativeRealInfinity else realAdd x y

instance extendedNonnegativeRealAdd.definable :
    ℒₛₑₜ-function₂[V] extendedNonnegativeRealAdd := by
  have h : ℒₛₑₜ-relation₃[V] (fun z x y ↦
      ((x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity) ∧ z = nonnegativeRealInfinity) ∨
      (¬(x = nonnegativeRealInfinity ∨ y = nonnegativeRealInfinity) ∧ z = realAdd x y)) := by zdef
  apply h.of_iff
  intro v
  change v 0 = extendedNonnegativeRealAdd (v 1) (v 2) ↔ _
  classical
  unfold extendedNonnegativeRealAdd
  split_ifs <;> simp_all

@[simp] theorem extendedNonnegativeRealAdd_infinity_left (y : V) :
    extendedNonnegativeRealAdd nonnegativeRealInfinity y = nonnegativeRealInfinity := by
  simp [extendedNonnegativeRealAdd]

@[simp] theorem extendedNonnegativeRealAdd_infinity_right (x : V) :
    extendedNonnegativeRealAdd x nonnegativeRealInfinity = nonnegativeRealInfinity := by
  simp [extendedNonnegativeRealAdd]

theorem extendedNonnegativeRealAdd_eq_realAdd {x y : V}
    (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    extendedNonnegativeRealAdd x y = realAdd x y := by
  simp [extendedNonnegativeRealAdd, ne_nonnegativeRealInfinity_of_real hx,
    ne_nonnegativeRealInfinity_of_real hy]

theorem extendedNonnegativeRealAdd_mem {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd x y ∈ (extendedNonnegativeReals : V) := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1]
  exact mem_extendedNonnegativeReals.mpr (Or.inr (realZero_le_realAdd hx hy))

theorem extendedNonnegativeRealAdd_comm {x y : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd x y = extendedNonnegativeRealAdd y x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hy.2.1 hx.2.1]
  exact realAdd_comm hx.2.1 hy.2.1

theorem extendedNonnegativeRealAdd_zero_right {x : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) : extendedNonnegativeRealAdd x realZero = x := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 realZero_mem_reals,
    realAdd_zero_right hx.2.1]

theorem extendedNonnegativeRealAdd_assoc {x y z : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hz : z ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x y) z =
      extendedNonnegativeRealAdd x (extendedNonnegativeRealAdd y z) := by
  rcases mem_extendedNonnegativeReals.mp hx with rfl | hx
  · simp
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hy
  · simp
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hz
  · simp
  rw [extendedNonnegativeRealAdd_eq_realAdd hx.2.1 hy.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hy.2.1 hz.2.1,
    extendedNonnegativeRealAdd_eq_realAdd (realAdd_mem_reals hx.2.1 hy.2.1) hz.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hx.2.1 (realAdd_mem_reals hy.2.1 hz.2.1)]
  exact realAdd_assoc hx.2.1 hy.2.1 hz.2.1

theorem extendedNonnegativeRealAdd_shuffle {x y z w : V}
    (hx : x ∈ (extendedNonnegativeReals : V)) (hy : y ∈ (extendedNonnegativeReals : V))
    (hz : z ∈ (extendedNonnegativeReals : V)) (hw : w ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x y)
      (extendedNonnegativeRealAdd z w) =
      extendedNonnegativeRealAdd (extendedNonnegativeRealAdd x z)
        (extendedNonnegativeRealAdd y w) := by
  rw [extendedNonnegativeRealAdd_assoc hx hy (extendedNonnegativeRealAdd_mem hz hw),
    ← extendedNonnegativeRealAdd_assoc hy hz hw,
    extendedNonnegativeRealAdd_comm hy hz,
    extendedNonnegativeRealAdd_assoc hz hy hw,
    ← extendedNonnegativeRealAdd_assoc hx hz (extendedNonnegativeRealAdd_mem hy hw)]

theorem extendedNonnegativeRealLE_add_left {x y z : V}
    (hz : z ∈ (extendedNonnegativeReals : V)) (hxy : extendedNonnegativeRealLE x y) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd z x)
      (extendedNonnegativeRealAdd z y) := by
  have hx := hxy.1
  have hy := hxy.2.1
  rcases mem_extendedNonnegativeReals.mp hz with rfl | hzFinite
  · simp only [extendedNonnegativeRealAdd_infinity_left]
    exact extendedNonnegativeRealLE_refl infinity_mem_extendedNonnegativeReals
  rcases mem_extendedNonnegativeReals.mp hy with rfl | hyFinite
  · rw [extendedNonnegativeRealAdd_infinity_right]
    exact extendedNonnegativeRealLE_infinity (extendedNonnegativeRealAdd_mem hz hx)
  have hxFinite : realLE realZero x := by
    rcases mem_extendedNonnegativeReals.mp hx with hxTop | hxFinite
    · have hTopSub : (rationals : V) ⊆ y := by
        simpa only [hxTop, nonnegativeRealInfinity] using hxy.2.2
      exact (ne_nonnegativeRealInfinity_of_real hyFinite.2.1
        (subset_antisymm (subset_rationals_of_mem_reals hyFinite.2.1) hTopSub)).elim
    · exact hxFinite
  rw [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hxFinite.2.1,
    extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hyFinite.2.1]
  have hh := realLE_add_left hzFinite.2.1 ⟨hxFinite.2.1, hyFinite.2.1, hxy.2.2⟩
  exact ⟨by simpa only [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hxFinite.2.1] using
      extendedNonnegativeRealAdd_mem hz hx,
    by simpa only [extendedNonnegativeRealAdd_eq_realAdd hzFinite.2.1 hyFinite.2.1] using
      extendedNonnegativeRealAdd_mem hz hy, hh.2.2⟩

theorem extendedNonnegativeRealLE_add_right {x y z : V}
    (hxy : extendedNonnegativeRealLE x y) (hz : z ∈ (extendedNonnegativeReals : V)) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd x z)
      (extendedNonnegativeRealAdd y z) := by
  rw [extendedNonnegativeRealAdd_comm hxy.1 hz, extendedNonnegativeRealAdd_comm hxy.2.1 hz]
  exact extendedNonnegativeRealLE_add_left hz hxy

theorem extendedNonnegativeRealLE.finite_of_right_real {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hy : y ∈ (reals : V)) : x ∈ (reals : V) := by
  rcases mem_extendedNonnegativeReals.mp hxy.1 with hxTop | hxFinite
  · have hTopSub : (rationals : V) ⊆ y := by
      simpa only [hxTop, nonnegativeRealInfinity] using hxy.2.2
    exact (ne_nonnegativeRealInfinity_of_real hy
      (subset_antisymm (subset_rationals_of_mem_reals hy) hTopSub)).elim
  · exact hxFinite.2.1

theorem extendedNonnegativeRealLE.to_realLE {x y : V}
    (hxy : extendedNonnegativeRealLE x y) (hy : y ∈ (reals : V)) : realLE x y :=
  ⟨hxy.finite_of_right_real hy, hy, hxy.2.2⟩

/-! ### Extended suprema and infima -/

def IsExtendedNonnegativeUpperBound (A u : V) : Prop :=
  u ∈ (extendedNonnegativeReals : V) ∧ ∀ x ∈ A, extendedNonnegativeRealLE x u

def IsExtendedNonnegativeSupremum (A s : V) : Prop :=
  IsExtendedNonnegativeUpperBound A s ∧
    ∀ u, IsExtendedNonnegativeUpperBound A u → extendedNonnegativeRealLE s u

instance IsExtendedNonnegativeUpperBound.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeUpperBound := by
  unfold IsExtendedNonnegativeUpperBound; zdef

instance IsExtendedNonnegativeSupremum.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeSupremum := by
  unfold IsExtendedNonnegativeSupremum; zdef

/-- Extended supremum on `[0, ∞]`, with empty supremum `0` and unbounded supremum `∞`. -/
noncomputable def extendedNonnegativeSupremum (A : V) : V := by
  classical
  exact if IsBoundedAbove (A ∪ {realZero}) then ⋃ˢ (A ∪ {realZero}) else nonnegativeRealInfinity

instance extendedNonnegativeSupremum.definable :
    ℒₛₑₜ-function₁[V] extendedNonnegativeSupremum := by
  have hd : ℒₛₑₜ-relation[V] (fun s A ↦
      (IsBoundedAbove (A ∪ {realZero}) ∧ s = ⋃ˢ (A ∪ {realZero})) ∨
      (¬ IsBoundedAbove (A ∪ {realZero}) ∧ s = nonnegativeRealInfinity)) := by
    unfold realZero; zdef
  apply hd.of_iff
  intro v
  change v 0 = extendedNonnegativeSupremum (v 1) ↔ _
  classical
  unfold extendedNonnegativeSupremum
  split_ifs with h <;> simp [h]

theorem extendedNonnegativeSupremum_spec {A : V}
    (hA : A ⊆ (extendedNonnegativeReals : V)) :
    IsExtendedNonnegativeSupremum A (extendedNonnegativeSupremum A) := by
  classical
  let B := A ∪ {(realZero : V)}
  have hz : (realZero : V) ∈ B := mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
  have hAB : A ⊆ B := fun _ hx ↦ mem_union_iff.mpr (Or.inl hx)
  have hFiniteUpper : ∀ u, IsExtendedNonnegativeUpperBound A u →
      u ∈ (reals : V) → IsUpperBound B u := fun u hu huR ↦
    ⟨huR, fun x hx ↦ by
      have hxu : extendedNonnegativeRealLE x u := by
        rcases mem_union_iff.mp hx with hx | hx
        · exact hu.2 x hx
        · rw [mem_singleton_iff.mp hx]; exact zero_extendedNonnegativeRealLE hu.1
      exact hxu.to_realLE huR⟩
  by_cases hBound : IsBoundedAbove B
  · obtain ⟨u₀, hu₀⟩ := hBound
    have hBnd : IsBoundedAbove B := ⟨u₀, hu₀⟩
    have hBsub : B ⊆ (reals : V) := fun x hx ↦ (hu₀.2 x hx).1
    have hSup := sUnion_isLeastUpperBound hBsub ⟨realZero, hz⟩ hBnd
    have hNonneg := hSup.1.2 realZero hz
    have hsE := mem_extendedNonnegativeReals.mpr (Or.inr hNonneg)
    have he : extendedNonnegativeSupremum A = ⋃ˢ B := by
      simp only [extendedNonnegativeSupremum, B, hBnd, ite_true]
    rw [he]
    refine ⟨⟨hsE, fun x hx ↦ ⟨hA x hx, hsE, (hSup.1.2 x (hAB x hx)).2.2⟩⟩, fun u hu ↦ ?_⟩
    rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
    · exact extendedNonnegativeRealLE_infinity hsE
    · exact ⟨hsE, hu.1, (hSup.2 u (hFiniteUpper u hu huFinite.2.1)).2.2⟩
  · have he : extendedNonnegativeSupremum A = nonnegativeRealInfinity := by
      simp only [extendedNonnegativeSupremum, B, hBound, ite_false]
    rw [he]
    refine ⟨⟨infinity_mem_extendedNonnegativeReals,
      fun x hx ↦ extendedNonnegativeRealLE_infinity (hA x hx)⟩, fun u hu ↦ ?_⟩
    rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
    · exact extendedNonnegativeRealLE_refl infinity_mem_extendedNonnegativeReals
    · exact (hBound ⟨u, hFiniteUpper u hu huFinite.2.1⟩).elim

theorem IsExtendedNonnegativeSupremum.unique {A s t : V}
    (hs : IsExtendedNonnegativeSupremum A s) (ht : IsExtendedNonnegativeSupremum A t) : s = t :=
  extendedNonnegativeRealLE_antisymm (hs.2 t ht.1) (ht.2 s hs.1)

@[simp] theorem extendedNonnegativeSupremum_empty :
    extendedNonnegativeSupremum (∅ : V) = realZero := by
  have hs := extendedNonnegativeSupremum_spec (empty_subset (extendedNonnegativeReals : V))
  exact hs.unique ⟨⟨zero_mem_extendedNonnegativeReals, fun _ hx ↦ (not_mem_empty hx).elim⟩,
    fun _ hu ↦ zero_extendedNonnegativeRealLE hu.1⟩

theorem extendedNonnegativeSupremum_eq_infinity_of_mem {A : V}
    (hA : A ⊆ (extendedNonnegativeReals : V)) (hTop : nonnegativeRealInfinity ∈ A) :
    extendedNonnegativeSupremum A = nonnegativeRealInfinity := by
  have hs := extendedNonnegativeSupremum_spec hA
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_infinity hs.1.1) (hs.1.2 _ hTop)

def IsExtendedNonnegativeLowerBound (A l : V) : Prop :=
  l ∈ (extendedNonnegativeReals : V) ∧ ∀ x ∈ A, extendedNonnegativeRealLE l x

def IsExtendedNonnegativeInfimum (A s : V) : Prop :=
  IsExtendedNonnegativeLowerBound A s ∧
    ∀ l, IsExtendedNonnegativeLowerBound A l → extendedNonnegativeRealLE l s

instance IsExtendedNonnegativeLowerBound.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeLowerBound := by
  unfold IsExtendedNonnegativeLowerBound; zdef

instance IsExtendedNonnegativeInfimum.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativeInfimum := by
  unfold IsExtendedNonnegativeInfimum; zdef

noncomputable def extendedNonnegativeLowerBounds (A : V) : V :=
  sep (extendedNonnegativeReals : V) (fun l ↦ ∀ x ∈ A, extendedNonnegativeRealLE l x) (by zdef)

instance extendedNonnegativeLowerBounds.definable :
    ℒₛₑₜ-function₁[V] extendedNonnegativeLowerBounds := by
  have hd : ℒₛₑₜ-relation[V] (fun L A ↦ ∀ l,
      l ∈ L ↔ l ∈ (extendedNonnegativeReals : V) ∧ ∀ x ∈ A, extendedNonnegativeRealLE l x) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = extendedNonnegativeLowerBounds (v 1) ↔ _
  simp only [extendedNonnegativeLowerBounds, mem_ext_iff, mem_sep_iff]

noncomputable def extendedNonnegativeInfimum (A : V) : V :=
  extendedNonnegativeSupremum (extendedNonnegativeLowerBounds A)

instance extendedNonnegativeInfimum.definable :
    ℒₛₑₜ-function₁[V] extendedNonnegativeInfimum := by
  unfold extendedNonnegativeInfimum; zdef

theorem extendedNonnegativeInfimum_spec {A : V} (hA : A ⊆ (extendedNonnegativeReals : V)) :
    IsExtendedNonnegativeInfimum A (extendedNonnegativeInfimum A) := by
  have hSup := extendedNonnegativeSupremum_spec
    (show extendedNonnegativeLowerBounds A ⊆ (extendedNonnegativeReals : V) from sep_subset)
  exact ⟨⟨hSup.1.1, fun x hx ↦ hSup.2 x ⟨hA x hx, fun _ hl ↦ (mem_sep_iff.mp hl).2 x hx⟩⟩,
    fun l hl ↦ hSup.1.2 l (mem_sep_iff.mpr hl)⟩

theorem IsExtendedNonnegativeInfimum.unique {A s t : V}
    (hs : IsExtendedNonnegativeInfimum A s) (ht : IsExtendedNonnegativeInfimum A t) : s = t :=
  extendedNonnegativeRealLE_antisymm (ht.2 s hs.1) (hs.2 t ht.1)

@[simp] theorem extendedNonnegativeInfimum_empty :
    extendedNonnegativeInfimum (∅ : V) = nonnegativeRealInfinity := by
  have hs := extendedNonnegativeInfimum_spec (empty_subset (extendedNonnegativeReals : V))
  exact hs.unique ⟨⟨infinity_mem_extendedNonnegativeReals, fun _ hx ↦ (not_mem_empty hx).elim⟩,
    fun _ hl ↦ extendedNonnegativeRealLE_infinity hl.1⟩

theorem extendedNonnegativeInfimum_antitone {A B : V}
    (hA : A ⊆ (extendedNonnegativeReals : V))
    (hB : B ⊆ (extendedNonnegativeReals : V)) (hAB : A ⊆ B) :
    extendedNonnegativeRealLE (extendedNonnegativeInfimum B) (extendedNonnegativeInfimum A) := by
  have hsA := extendedNonnegativeInfimum_spec hA
  have hsB := extendedNonnegativeInfimum_spec hB
  exact hsA.2 _ ⟨hsB.1.1, fun x hx ↦ hsB.1.2 x (hAB x hx)⟩

/-! ### Extended nonnegative series and partial sums -/

def IsExtendedNonnegativePartialSumSequence (a p : V) : Prop :=
  a ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧
  p ∈ (extendedNonnegativeReals : V) ^ (ω : V) ∧ p ‘ (0 : V) = realZero ∧
  ∀ n ∈ (ω : V), p ‘ (succ n) = extendedNonnegativeRealAdd (p ‘ n) (a ‘ n)

instance IsExtendedNonnegativePartialSumSequence.definable :
    ℒₛₑₜ-relation[V] IsExtendedNonnegativePartialSumSequence := by
  unfold IsExtendedNonnegativePartialSumSequence realZero; zdef

/-- Every extended nonnegative series has a unique sum in `[0, ∞]`. -/
def HasExtendedNonnegativeSum (a s : V) : Prop :=
  ∃ p, IsExtendedNonnegativePartialSumSequence a p ∧ IsExtendedNonnegativeSupremum (range p) s

instance HasExtendedNonnegativeSum.definable : ℒₛₑₜ-relation[V] HasExtendedNonnegativeSum := by
  unfold HasExtendedNonnegativeSum; zdef

theorem exists_extendedNonnegativePartialSumSequence {a : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V)) :
    ∃ p, IsExtendedNonnegativePartialSumSequence a p := by
  let F : V → V := fun z ↦
    ⟨succ (kpair.π₁ z), extendedNonnegativeRealAdd (kpair.π₂ z) (a ‘ (kpair.π₁ z))⟩ₖ
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hL : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (∅ : V)) := by zdef
  let T : V → V := succLimitRec ⟨(0 : V), (realZero : V)⟩ₖ F hF (fun _ ↦ ∅) hL
  have hT : ℒₛₑₜ-function₁[V] T := succLimitRec_definable _ hF hL
  have h0 : T 0 = ⟨(0 : V), (realZero : V)⟩ₖ := succLimitRec_zero _ hF hL
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) := by
    have : IsOrdinal n := IsOrdinal.nat hn
    exact succLimitRec_succ _ hF hL
  have hinv : ∀ n ∈ (ω : V), kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (extendedNonnegativeReals : V) := by
    apply naturalNumber_induction (fun n ↦ kpair.π₁ (T n) = n ∧
      kpair.π₂ (T n) ∈ (extendedNonnegativeReals : V)) (by zdef)
    · simpa only [h0, kpair.π₁_kpair, kpair.π₂_kpair] using
        And.intro (rfl : (0 : V) = 0) (zero_mem_extendedNonnegativeReals (V := V))
    · intro n hn ih
      have haR := range_subset_of_mem_function ha _ (value_mem_range ha hn)
      simpa [hsucc n hn, F, ih.1] using
        And.intro (rfl : succ n = succ n) (extendedNonnegativeRealAdd_mem ih.2 haR)
  have hpDef : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (T n)) := by zdef
  let p := graphOfDefinable (ω : V) extendedNonnegativeReals (fun n ↦ kpair.π₂ (T n)) hpDef
  have hp : p ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hpDef fun n hn ↦ (hinv n hn).2
  have hv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = kpair.π₂ (T n) :=
    value_graphOfDefinable hpDef (fun n hn ↦ (hinv n hn).2) hn
  refine ⟨p, ha, hp, by simpa [h0] using hv 0 zero_mem_ω, fun n hn ↦ ?_⟩
  rw [hv (succ n) (ω_succ_closed hn), hsucc n hn, hv n hn]
  simp [F, (hinv n hn).1]

theorem IsExtendedNonnegativePartialSumSequence.value_unique {a p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence a q) :
    ∀ n ∈ (ω : V), p ‘ n = q ‘ n := by
  apply naturalNumber_induction (fun n ↦ p ‘ n = q ‘ n) (by zdef)
  · exact hp.2.2.1.trans hq.2.2.1.symm
  · intro n hn ih; rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih]

theorem IsExtendedNonnegativePartialSumSequence.unique {a p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence a q) : p = q := by
  apply function_ext hp.2.1 hq.2.1
  intro n hn y _ hny
  have hy : q ‘ n = y := (hp.value_unique hq n hn).symm.trans (value_eq_of_kpair_mem hp.2.1 hny)
  obtain ⟨z, _, hz⟩ := exists_of_mem_function hq.2.1 n hn
  exact ((value_eq_of_kpair_mem hq.2.1 hz).symm.trans hy) ▸ hz

theorem exists_extendedNonnegativeSum {a : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V)) :
    ∃ s, HasExtendedNonnegativeSum a s := by
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  exact ⟨extendedNonnegativeSupremum (range p), p, hp,
    extendedNonnegativeSupremum_spec (range_subset_of_mem_function hp.2.1)⟩

theorem HasExtendedNonnegativeSum.unique {a s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum a t) : s = t := by
  obtain ⟨p, hp, hps⟩ := hs
  obtain ⟨q, hq, hqt⟩ := ht
  rw [← hp.unique hq] at hqt
  exact hps.unique hqt

theorem HasExtendedNonnegativeSum.mem_extendedNonnegativeReals {a s : V}
    (hs : HasExtendedNonnegativeSum a s) : s ∈ (extendedNonnegativeReals : V) := by
  obtain ⟨_, _, hSup⟩ := hs
  exact hSup.1.1

theorem HasExtendedNonnegativeSum.eq_infinity_of_term {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V))
    (hTerm : a ‘ n = nonnegativeRealInfinity) : s = nonnegativeRealInfinity := by
  obtain ⟨p, hp, hSup⟩ := hs
  have hNext : p ‘ (succ n) = nonnegativeRealInfinity := by
    rw [hp.2.2.2 n hn, hTerm, extendedNonnegativeRealAdd_infinity_right]
  have hTop : (nonnegativeRealInfinity : V) ∈ range p :=
    hNext ▸ value_mem_range hp.2.1 (ω_succ_closed hn)
  exact extendedNonnegativeRealLE_antisymm
    (extendedNonnegativeRealLE_infinity hSup.1.1) (hSup.1.2 _ hTop)

/-- A one-term series padded by zeros sums to that term, including `∞`. -/
theorem hasExtendedNonnegativeSum_of_one_term {a x : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ (ω : V))
    (hx : x ∈ (extendedNonnegativeReals : V)) (h0 : a ‘ (0 : V) = x)
    (hTail : ∀ n ∈ (ω : V), n ≠ 0 → a ‘ n = realZero) : HasExtendedNonnegativeSum a x := by
  classical
  obtain ⟨p, hp⟩ := exists_extendedNonnegativePartialSumSequence ha
  have hP : ∀ n ∈ (ω : V), p ‘ n = if n = 0 then realZero else x := by
    let P : V → Prop := fun n ↦ (n = 0 ∧ p ‘ n = realZero) ∨ (n ≠ 0 ∧ p ‘ n = x)
    have hDef : ℒₛₑₜ-predicate[V] P := by unfold P realZero; zdef
    have hAll : ∀ n ∈ (ω : V), P n := by
      apply naturalNumber_induction (P := P) hDef
      · exact Or.inl ⟨rfl, hp.2.2.1⟩
      · intro n hn ih
        refine Or.inr ⟨fun he ↦ ?_, ?_⟩
        · have hh := mem_succ_self n
          rw [he, zero_def] at hh
          exact not_mem_empty hh
        · rw [hp.2.2.2 n hn]
          rcases ih with ⟨rfl, hpn⟩ | ⟨hn0, hpn⟩
          · rw [hpn, h0, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
              extendedNonnegativeRealAdd_zero_right hx]
          · rw [hpn, hTail n hn hn0, extendedNonnegativeRealAdd_zero_right hx]
    intro n hn
    rcases hAll n hn with ⟨hn0, hv⟩ | ⟨hn0, hv⟩
    · subst hn0; simpa only [ite_true] using hv
    · simp only [hn0, ite_false]; exact hv
  have h1 : p ‘ (succ (0 : V)) = x := by
    rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1, h0,
      extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
      extendedNonnegativeRealAdd_zero_right hx]
  refine ⟨p, hp, ⟨⟨hx, fun v hv ↦ ?_⟩, fun u hu ↦
    hu.2 x (h1 ▸ value_mem_range hp.2.1 (ω_succ_closed zero_mem_ω))⟩⟩
  obtain ⟨n, hnv⟩ := mem_range_iff.mp hv
  have hn := (mem_of_mem_functions hp.2.1 hnv).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnv, hP n hn]
  split_ifs
  · exact zero_extendedNonnegativeRealLE hx
  · exact extendedNonnegativeRealLE_refl hx

theorem mem_extendedSequence_of_nonnegative {a : V}
    (ha : a ∈ (reals : V) ^ (ω : V))
    (hn : ∀ n ∈ (ω : V), realLE realZero (a ‘ n)) :
    a ∈ (extendedNonnegativeReals : V) ^ (ω : V) := by
  apply mem_function.intro
  · intro z hz
    obtain ⟨n, hnω, v, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function ha z hz)
    have hnv := value_eq_of_kpair_mem ha hz
    exact kpair_mem_iff.mpr ⟨hnω, mem_extendedNonnegativeReals.mpr (Or.inr (hnv ▸ hn n hnω))⟩
  · exact exists_unique_of_mem_function ha

theorem HasNonnegativeRealSum.to_extended {a s : V} (hs : HasNonnegativeRealSum a s) :
    HasExtendedNonnegativeSum a s := by
  obtain ⟨hNonneg, p, hp, hSup⟩ := hs
  have hpNonneg : ∀ n ∈ (ω : V), realLE realZero (p ‘ n) := by
    apply naturalNumber_induction (fun n ↦ realLE realZero (p ‘ n)) (by unfold realZero; zdef)
    · rw [hp.2.2.1]; exact realLE_refl realZero_mem_reals
    · intro n hn ih
      rw [hp.2.2.2 n hn]
      exact realZero_le_realAdd ih (hNonneg n hn)
  have haE := mem_extendedSequence_of_nonnegative hp.1 hNonneg
  have hpE := mem_extendedSequence_of_nonnegative hp.2.1 hpNonneg
  have hsNonneg : realLE realZero s := by
    simpa only [hp.2.2.1] using hSup.1.2 _ (value_mem_range hp.2.1 zero_mem_ω)
  have hsE := mem_extendedNonnegativeReals.mpr (Or.inr hsNonneg)
  refine ⟨p, ⟨haE, hpE, hp.2.2.1, fun n hn ↦ ?_⟩,
    ⟨⟨hsE, fun v hv ↦ ⟨range_subset_of_mem_function hpE v hv, hsE, (hSup.1.2 v hv).2.2⟩⟩,
      fun u hu ↦ ?_⟩⟩
  · rw [extendedNonnegativeRealAdd_eq_realAdd
      (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
      (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))]
    exact hp.2.2.2 n hn
  · rcases mem_extendedNonnegativeReals.mp hu.1 with rfl | huFinite
    · exact extendedNonnegativeRealLE_infinity hsE
    · exact ⟨hsE, hu.1, (hSup.2 u ⟨huFinite.2.1,
        fun x hx ↦ (hu.2 x hx).to_realLE huFinite.2.1⟩).2.2⟩

theorem IsExtendedNonnegativePartialSumSequence.mono {a b p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hab : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (a ‘ n) (b ‘ n)) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE (p ‘ n) (q ‘ n) := by
  apply naturalNumber_induction (fun n ↦ extendedNonnegativeRealLE (p ‘ n) (q ‘ n)) (by zdef)
  · rw [hp.2.2.1, hq.2.2.1]
    exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
  · intro n hn ih
    rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
    exact extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right ih
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)) (hab n hn))

theorem HasExtendedNonnegativeSum.mono {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hab : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (a ‘ n) (b ‘ n)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  refine hSup.2 _ ⟨hTop.1.1, fun z hz ↦ ?_⟩
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnz]
  exact extendedNonnegativeRealLE_trans (hp.mono hq hab n hn)
    (hTop.1.2 _ (value_mem_range hq.2.1 hn))

theorem IsExtendedNonnegativePartialSumSequence.term_le_next {a p n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (a ‘ n) (p ‘ (succ n)) := by
  have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
  have hpn := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  rw [hp.2.2.2 n hn, extendedNonnegativeRealAdd_comm hpn ha]
  simpa only [extendedNonnegativeRealAdd_zero_right ha] using
    extendedNonnegativeRealLE_add_left ha (zero_extendedNonnegativeRealLE hpn)

theorem HasExtendedNonnegativeSum.term_le {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (a ‘ n) s := by
  obtain ⟨p, hp, hSup⟩ := hs
  exact extendedNonnegativeRealLE_trans (hp.term_le_next hn)
    (hSup.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))

theorem HasExtendedNonnegativeSum.term_real_of_sum_real {a s n : V}
    (hs : HasExtendedNonnegativeSum a s) (hFinite : s ∈ (reals : V)) (hn : n ∈ (ω : V)) :
    a ‘ n ∈ (reals : V) :=
  (hs.term_le hn).finite_of_right_real hFinite

/-! ### Choice-free positive summable error budgets -/

/-- Strictly positive summable errors below any positive budget, in `ZF`. -/
theorem exists_positive_summable_budget_zf {b : V} (hb : realLT realZero b) :
    ∃ a ∈ (reals : V) ^ (ω : V), ∃ s,
      HasNonnegativeRealSum a s ∧ realLT s b ∧
      ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
  obtain ⟨q, _, h0r, hrb⟩ := exists_rational_between_reals hb
  let r := realOfRational q
  have hgDef : ℒₛₑₜ-function₁[V] (realOfRational : V → V) := inferInstance
  let g := graphOfDefinable (rationals : V) reals realOfRational hgDef
  have hg : g ∈ (reals : V) ^ (rationals : V) :=
    graphOfDefinable_mem_function hgDef fun _ hx ↦ realOfRational_mem_reals hx
  let Q := range g
  have hQ : Q ≤# (ω : V) :=
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg rationals_cardEQ_omega.le
  let C : V → V := fun x ↦ sep Q (fun y ↦ realLT x y ∧ realLT y r) (by zdef)
  have hCd : ℒₛₑₜ-function₁[V] C := by
    have hd : ℒₛₑₜ-relation[V] (fun A x ↦ ∀ y, y ∈ A ↔ y ∈ Q ∧ realLT x y ∧ realLT y r) := by zdef
    apply hd.of_iff
    intro v
    change v 0 = C (v 1) ↔ _
    simp only [C, mem_ext_iff, mem_sep_iff]
  obtain ⟨c, _, hc⟩ := exists_countablePowerChoice hQ
  let F : V → V := fun x ↦ c ‘ (C x)
  have hFd : ℒₛₑₜ-function₁[V] F := by unfold F; zdef
  have hstep {x : V} (hx : realLT x r) : realLT x (F x) ∧ realLT (F x) r := by
    have hne : IsNonempty (C x) := by
      obtain ⟨t, ht, hxt, htr⟩ := exists_rational_between_reals hx
      have hgv : g ‘ t = realOfRational t :=
        value_graphOfDefinable hgDef (fun _ hx ↦ realOfRational_mem_reals hx) ht
      exact ⟨realOfRational t, mem_sep_iff.mpr ⟨hgv ▸ value_mem_range hg ht, hxt, htr⟩⟩
    exact (mem_sep_iff.mp (hc (C x) sep_subset hne)).2
  have hL : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (∅ : V)) := by zdef
  let T : V → V := succLimitRec (realZero : V) F hFd (fun _ ↦ ∅) hL
  have hTd : ℒₛₑₜ-function₁[V] T := succLimitRec_definable _ hFd hL
  have h0 : T 0 = realZero := succLimitRec_zero _ hFd hL
  have hsucc (n : V) (hn : n ∈ (ω : V)) : T (succ n) = F (T n) := by
    have : IsOrdinal n := IsOrdinal.nat hn
    exact succLimitRec_succ _ hFd hL
  have hTr : ∀ n ∈ (ω : V), realLT (T n) r := by
    apply naturalNumber_induction (fun n ↦ realLT (T n) r) (by zdef)
    · rw [h0]; exact h0r
    · intro n hn ih; rw [hsucc n hn]; exact (hstep ih).2
  let p := graphOfDefinable (ω : V) reals T hTd
  have hp : p ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function hTd fun n hn ↦ (hTr n hn).1
  have hpv (n : V) (hn : n ∈ (ω : V)) : p ‘ n = T n :=
    value_graphOfDefinable hTd (fun n hn ↦ (hTr n hn).1) hn
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) :=
    range_subset_of_mem_function hp _ (value_mem_range hp hn)
  have haDef : ℒₛₑₜ-function₁[V] (fun n ↦ realAdd (p ‘ (succ n)) (realNeg (p ‘ n))) := by zdef
  have haMap : ∀ n ∈ (ω : V), realAdd (p ‘ (succ n)) (realNeg (p ‘ n)) ∈ (reals : V) :=
    fun n hn ↦ realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn))
  let a := graphOfDefinable (ω : V) reals (fun n ↦ realAdd (p ‘ (succ n)) (realNeg (p ‘ n))) haDef
  have ha : a ∈ (reals : V) ^ (ω : V) := graphOfDefinable_mem_function haDef haMap
  have hav (n : V) (hn : n ∈ (ω : V)) : a ‘ n = realAdd (p ‘ (succ n)) (realNeg (p ‘ n)) :=
    value_graphOfDefinable haDef haMap hn
  have hpos : ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := fun n hn ↦ by
    rw [hav n hn]
    apply (realLT_iff_realZero_LT_add_neg (hpR n hn) (hpR _ (ω_succ_closed hn))).mp
    rw [hpv n hn, hpv _ (ω_succ_closed hn), hsucc n hn]
    exact (hstep (hTr n hn)).1
  have hpart : IsRealPartialSumSequence a p := by
    refine ⟨ha, hp, (hpv 0 zero_mem_ω).trans h0, fun n hn ↦ ?_⟩
    rw [hav n hn, realAdd_comm (hpR n hn)
      (realAdd_mem_reals (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn))),
      realAdd_assoc (hpR _ (ω_succ_closed hn)) (realNeg_mem_reals (hpR n hn)) (hpR n hn),
      realAdd_left_neg (hpR n hn), realAdd_zero_right (hpR _ (ω_succ_closed hn))]
  have hub : IsUpperBound (range p) r := ⟨h0r.2.1, fun z hz ↦ by
    obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
    have hn := (mem_of_mem_functions hp hnz).1
    rw [← value_eq_of_kpair_mem hp hnz, hpv n hn]
    exact realLE_of_realLT (hTr n hn)⟩
  obtain ⟨s, hs⟩ := exists_nonnegativeRealSum_of_bounded hpart
    (fun n hn ↦ realLE_of_realLT (hpos n hn)) ⟨r, hub⟩
  have hsr : realLE s r := by
    obtain ⟨p', hp', hlub⟩ := hs.2
    rw [hp'.unique hpart] at hlub
    exact hlub.2 r hub
  exact ⟨a, ha, s, hs, realLT_of_realLE_of_realLT hsr hrb, hpos⟩

theorem exists_positive_extendedSummable_budget_zf {b : V} (hb : realLT realZero b) :
    ∃ a ∈ (extendedNonnegativeReals : V) ^ (ω : V), ∃ s,
      HasExtendedNonnegativeSum a s ∧ realLT s b ∧
      ∀ n ∈ (ω : V), realLT realZero (a ‘ n) := by
  obtain ⟨a, ha, s, hs, hsb, hpos⟩ := exists_positive_summable_budget_zf hb
  exact ⟨a, mem_extendedSequence_of_nonnegative ha
    (fun n hn ↦ realLE_of_realLT (hpos n hn)), s, hs.to_extended, hsb, hpos⟩

/-! ### Subseries, two-term sums, and indexed extended sums -/

theorem IsExtendedNonnegativePartialSumSequence.le_next {a p n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (p ‘ n) (p ‘ (succ n)) := by
  have hpn := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
  have han := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
  rw [hp.2.2.2 n hn]
  simpa only [extendedNonnegativeRealAdd_zero_right hpn] using
    extendedNonnegativeRealLE_add_left hpn (zero_extendedNonnegativeRealLE han)

theorem IsExtendedNonnegativePartialSumSequence.index_mono {a p : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) :
    ∀ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → extendedNonnegativeRealLE (p ‘ m) (p ‘ n) := by
  have h : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), m ⊆ n →
      extendedNonnegativeRealLE (p ‘ m) (p ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ ∀ m ∈ (ω : V), m ⊆ n → extendedNonnegativeRealLE (p ‘ m) (p ‘ n)) (by zdef)
    · intro m _ hm0
      rw [subset_antisymm hm0 (empty_subset m)]
      exact extendedNonnegativeRealLE_refl
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 zero_mem_ω))
    · intro n hn ih m hm hmn
      have : IsOrdinal m := IsOrdinal.nat hm
      have : IsOrdinal n := IsOrdinal.nat hn
      rcases IsOrdinal.mem_trichotomy m n with hLt | hEq | hGt
      · exact extendedNonnegativeRealLE_trans
          (ih m hm ((IsOrdinal.nat hn).transitive _ hLt)) (hp.le_next hn)
      · subst m; exact hp.le_next hn
      · rw [subset_antisymm hmn (Ordinal.subset_succ_iff.mpr hGt)]
        exact extendedNonnegativeRealLE_refl
          (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))
  exact fun m hm n hn hmn ↦ h n hn m hm hmn

theorem IsExtendedNonnegativePartialSumSequence.subseries_bound {a b p q e : V}
    (hp : IsExtendedNonnegativePartialSumSequence b p)
    (hq : IsExtendedNonnegativePartialSumSequence a q)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), succ (e ‘ n) ⊆ e ‘ (succ n))
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ (e ‘ n))) :
    ∀ n ∈ (ω : V), extendedNonnegativeRealLE (p ‘ n) (q ‘ (e ‘ n)) := by
  have hE : ∀ n ∈ (ω : V), e ‘ n ∈ (ω : V) :=
    fun _ hn ↦ range_subset_of_mem_function he _ (value_mem_range he hn)
  apply naturalNumber_induction
    (fun n ↦ extendedNonnegativeRealLE (p ‘ n) (q ‘ (e ‘ n))) (by zdef)
  · rw [hp.2.2.1]
    exact zero_extendedNonnegativeRealLE
      (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 (hE 0 zero_mem_ω)))
  · intro n hn ih
    rw [hp.2.2.2 n hn]
    have hAdd := extendedNonnegativeRealLE_trans
      (extendedNonnegativeRealLE_add_right ih
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
      (extendedNonnegativeRealLE_add_left
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 (hE n hn))) (hTerms n hn))
    rw [← hq.2.2.2 (e ‘ n) (hE n hn)] at hAdd
    exact extendedNonnegativeRealLE_trans hAdd
      (hq.index_mono _ (ω_succ_closed (hE n hn)) _ (hE _ (ω_succ_closed hn)) (hStep n hn))

theorem HasExtendedNonnegativeSum.subseries_le {a b s t e : V}
    (hs : HasExtendedNonnegativeSum b s) (ht : HasExtendedNonnegativeSum a t)
    (he : e ∈ (ω : V) ^ (ω : V))
    (hStep : ∀ n ∈ (ω : V), succ (e ‘ n) ⊆ e ‘ (succ n))
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE (b ‘ n) (a ‘ (e ‘ n))) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  refine hSup.2 _ ⟨hTop.1.1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hp.2.1 hnx]
  exact extendedNonnegativeRealLE_trans (hp.subseries_bound hq he hStep hTerms n hn)
    (hTop.1.2 _ (value_mem_range hq.2.1
      (range_subset_of_mem_function he _ (value_mem_range he hn))))

theorem HasExtendedNonnegativeSum.eq_add_of_two_terms {a s x y : V}
    (h : HasExtendedNonnegativeSum a s) (h0 : a ‘ (0 : V) = x) (h1 : a ‘ (1 : V) = y)
    (ht : ∀ n ∈ (ω : V), n ≠ 0 → n ≠ 1 → a ‘ n = realZero) :
    s = extendedNonnegativeRealAdd x y := by
  obtain ⟨p, hp, hs⟩ := h
  have h10 : (1 : V) = succ (0 : V) := by
    ext z; simp [one_def, zero_def, mem_succ_iff]
  have hx : x ∈ (extendedNonnegativeReals : V) :=
    h0 ▸ range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hy : y ∈ (extendedNonnegativeReals : V) :=
    h1 ▸ range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 one_mem_ω)
  have hp1 : p ‘ (1 : V) = x := by
    simpa [h10, hp.2.2.1, h0, extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals hx,
      extendedNonnegativeRealAdd_zero_right hx] using hp.2.2.2 0 zero_mem_ω
  have hp2 : p ‘ (succ (1 : V)) = extendedNonnegativeRealAdd x y := by
    rw [hp.2.2.2 1 one_mem_ω, hp1, h1]
  have hcases : ∀ n ∈ (ω : V), p ‘ n = realZero ∨ p ‘ n = x ∨
      p ‘ n = extendedNonnegativeRealAdd x y := by
    apply naturalNumber_induction (fun n ↦ p ‘ n = realZero ∨ p ‘ n = x ∨
      p ‘ n = extendedNonnegativeRealAdd x y) (by unfold realZero; zdef)
    · exact Or.inl hp.2.2.1
    · intro n hn ih
      by_cases hn0 : n = 0
      · subst n; exact Or.inr (Or.inl (by rwa [← h10]))
      by_cases hn1 : n = 1
      · subst n; exact Or.inr (Or.inr hp2)
      have hpR := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn)
      simpa only [hp.2.2.2 n hn, ht n hn hn0 hn1,
        extendedNonnegativeRealAdd_zero_right hpR] using ih
  have hxy := extendedNonnegativeRealAdd_mem hx hy
  have hxle : extendedNonnegativeRealLE x (extendedNonnegativeRealAdd x y) := by
    simpa only [extendedNonnegativeRealAdd_zero_right hx] using
      extendedNonnegativeRealLE_add_left hx (zero_extendedNonnegativeRealLE hy)
  refine extendedNonnegativeRealLE_antisymm (hs.2 _ ⟨hxy, fun z hz ↦ ?_⟩)
    (by simpa only [hp2] using hs.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed one_mem_ω)))
  obtain ⟨n, hnz⟩ := mem_range_iff.mp hz
  have hn := (mem_of_mem_functions hp.2.1 hnz).1
  have hv := value_eq_of_kpair_mem hp.2.1 hnz
  rcases hcases n hn with hh | hh | hh
  · rw [← hv, hh]; exact zero_extendedNonnegativeRealLE hxy
  · rw [← hv, hh]; exact hxle
  · rw [← hv, hh]; exact extendedNonnegativeRealLE_refl hxy

/-- A finite subsum of an indexed extended nonnegative family. -/
def IsFiniteIndexedExtendedSubsum (a I s : V) : Prop :=
  ∃ J, J ⊆ I ∧ ∃ n ∈ (ω : V), ∃ e, Bijective e n J ∧
    ∃ t p, IsExtendedNonnegativePartialSumSequence t p ∧
      (∀ m ∈ n, t ‘ m = a ‘ (e ‘ m)) ∧ s = p ‘ n

instance IsFiniteIndexedExtendedSubsum.definable :
    ℒₛₑₜ-relation₃[V] IsFiniteIndexedExtendedSubsum := by
  unfold IsFiniteIndexedExtendedSubsum; zdef

noncomputable def finiteExtendedSubsums (a I : V) : V :=
  sep (extendedNonnegativeReals : V) (fun s ↦ IsFiniteIndexedExtendedSubsum a I s) (by zdef)

@[simp] theorem mem_finiteExtendedSubsums {a I s : V} :
    s ∈ finiteExtendedSubsums a I ↔ s ∈ (extendedNonnegativeReals : V) ∧
      IsFiniteIndexedExtendedSubsum a I s := mem_sep_iff

instance finiteExtendedSubsums.definable : ℒₛₑₜ-function₂[V] finiteExtendedSubsums := by
  have h : ℒₛₑₜ-relation₃[V] (fun S a I ↦ ∀ s, s ∈ S ↔
      s ∈ (extendedNonnegativeReals : V) ∧ IsFiniteIndexedExtendedSubsum a I s) := by zdef
  apply h.of_iff
  intro v
  change v 0 = finiteExtendedSubsums (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteExtendedSubsums]

/-- Indexed extended sum: the extended supremum of all finite subsums. -/
def HasIndexedExtendedSum (a I s : V) : Prop :=
  a ∈ (extendedNonnegativeReals : V) ^ I ∧
    IsExtendedNonnegativeSupremum (finiteExtendedSubsums a I) s

instance HasIndexedExtendedSum.definable : ℒₛₑₜ-relation₃[V] HasIndexedExtendedSum := by
  unfold HasIndexedExtendedSum; zdef

theorem exists_indexedExtendedSum {a I : V}
    (ha : a ∈ (extendedNonnegativeReals : V) ^ I) :
    ∃ s, HasIndexedExtendedSum a I s :=
  ⟨extendedNonnegativeSupremum (finiteExtendedSubsums a I), ha,
    extendedNonnegativeSupremum_spec sep_subset⟩

theorem HasIndexedExtendedSum.unique {a I s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum a I t) : s = t :=
  hs.2.unique ht.2

theorem IsExtendedNonnegativePartialSumSequence.partialSum_mem_finiteExtendedSubsums
    {a p n : V} (hp : IsExtendedNonnegativePartialSumSequence a p) (hn : n ∈ (ω : V)) :
    p ‘ n ∈ finiteExtendedSubsums a ω := by
  have hid : Bijective (identity n) n n :=
    ⟨identity_mem_function n, identity_injective n, by
      ext x; simp only [mem_range_iff, kpair_mem_identity_iff]
      exact ⟨fun ⟨_, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩⟩
  refine mem_finiteExtendedSubsums.mpr ⟨range_subset_of_mem_function hp.2.1 _
    (value_mem_range hp.2.1 hn), n, IsOrdinal.ω.transitive _ hn,
    n, hn, identity n, hid, a, p, hp, fun m hm ↦ ?_, rfl⟩
  rw [value_eq_of_kpair_mem (identity_mem_function n) (kpair_mem_identity_iff.mpr ⟨hm, rfl⟩)]

theorem HasExtendedNonnegativeSum.le_indexedExtendedSum {a s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum a ω t) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  refine hSup.2 _ ⟨ht.2.1.1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hp.2.1 hnx).1
  exact ht.2.1.2 x ((value_eq_of_kpair_mem hp.2.1 hnx) ▸
    hp.partialSum_mem_finiteExtendedSubsums hn)

theorem IsExtendedNonnegativePartialSumSequence.prefix_mono {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q) (hN : N ∈ (ω : V))
    (hab : ∀ i ∈ N, extendedNonnegativeRealLE (a ‘ i) (b ‘ i)) :
    extendedNonnegativeRealLE (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N → extendedNonnegativeRealLE (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → extendedNonnegativeRealLE (p ‘ n) (q ‘ n)) (by zdef)
    · intro _
      rw [hp.2.2.1, hq.2.2.1]
      exact extendedNonnegativeRealLE_refl zero_mem_extendedNonnegativeReals
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn]
      exact extendedNonnegativeRealLE_trans
        (extendedNonnegativeRealLE_add_right (ih hnSub)
          (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)))
        (extendedNonnegativeRealLE_add_left
          (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)) (hab n hnN))
  exact h N hN (subset_refl N)

theorem IsExtendedNonnegativePartialSumSequence.prefix_eq {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hab : ∀ i ∈ N, a ‘ i = b ‘ i) : p ‘ N = q ‘ N := by
  apply extendedNonnegativeRealLE_antisymm
  · refine hp.prefix_mono hq hN fun i hi ↦ ?_
    rw [hab i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _
        (value_mem_range hq.1 (IsOrdinal.ω.transitive _ hN _ hi)))
  · refine hq.prefix_mono hp hN fun i hi ↦ ?_
    rw [hab i hi]
    exact extendedNonnegativeRealLE_refl
      (range_subset_of_mem_function hq.1 _
        (value_mem_range hq.1 (IsOrdinal.ω.transitive _ hN _ hi)))

theorem finiteExtendedSubsum_witness_unique {a e t u p q n : V} (hn : n ∈ (ω : V))
    (hp : IsExtendedNonnegativePartialSumSequence t p)
    (hq : IsExtendedNonnegativePartialSumSequence u q)
    (ht : ∀ i ∈ n, t ‘ i = a ‘ (e ‘ i)) (hu : ∀ i ∈ n, u ‘ i = a ‘ (e ‘ i)) : p ‘ n = q ‘ n :=
  hp.prefix_eq hq hn (fun i hi ↦ (ht i hi).trans (hu i hi).symm)

/-- Packaging the uniquely determined indexed row sums of an internal family in `ZF`. -/
theorem exists_indexedExtendedRowCosts {H B R μ : V}
    (hR : R ∈ (℘ B) ^ H) (hμ : μ ∈ (extendedNonnegativeReals : V) ^ B) :
    ∃ ν ∈ (extendedNonnegativeReals : V) ^ H,
      ∀ A ∈ H, HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (ν ‘ A) := by
  have hRowB : ∀ A ∈ H, R ‘ A ⊆ B := fun A hA ↦
    mem_power_iff.mp (range_subset_of_mem_function hR _ (value_mem_range hR hA))
  have hRestr : ∀ A ∈ H, μ ↾ (R ‘ A) ∈ (extendedNonnegativeReals : V) ^ (R ‘ A) :=
    fun A hA ↦ restrict_mem_function_of_mapsTo hμ (hRowB A hA) fun D hD ↦
      range_subset_of_mem_function hμ _ (value_mem_range hμ (hRowB A hA D hD))
  let S : V → V := fun A ↦ extendedNonnegativeSupremum (finiteExtendedSubsums (μ ↾ (R ‘ A)) (R ‘ A))
  have hSDef : ℒₛₑₜ-function₁[V] S := by unfold S; zdef
  have hSpec (A : V) (hA : A ∈ H) : HasIndexedExtendedSum (μ ↾ (R ‘ A)) (R ‘ A) (S A) :=
    ⟨hRestr A hA, extendedNonnegativeSupremum_spec sep_subset⟩
  have hSMap : ∀ A ∈ H, S A ∈ (extendedNonnegativeReals : V) := fun A hA ↦ (hSpec A hA).2.1.1
  let ν := graphOfDefinable H extendedNonnegativeReals S hSDef
  have hν : ν ∈ (extendedNonnegativeReals : V) ^ H := graphOfDefinable_mem_function hSDef hSMap
  exact ⟨ν, hν, fun A hA ↦ by rw [value_graphOfDefinable hSDef hSMap hA]; exact hSpec A hA⟩

theorem IsFiniteIndexedExtendedSubsum.transport {a b I Y e s : V}
    (hs : IsFiniteIndexedExtendedSubsum a I s)
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    IsFiniteIndexedExtendedSubsum b Y s := by
  obtain ⟨J, hJI, n, hn, f, hf, t, p, hp, ht, hsp⟩ := hs
  have hfI : f ∈ I ^ n := mem_function_of_mem_function_of_subset hf.1 hJI
  have hg : compose f e ∈ Y ^ n := compose_function hfI he
  have hgBij : Bijective (compose f e) n (range (compose f e)) :=
    ⟨mem_function_range_of_mem_function hg, compose_injective hf.2.1 hInj, rfl⟩
  refine ⟨range (compose f e), range_subset_of_mem_function hg,
    n, hn, compose f e, hgBij, t, p, hp, fun i hi ↦ ?_, hsp⟩
  rw [ht i hi, hTerms (f ‘ i) (range_subset_of_mem_function hfI _ (value_mem_range hfI hi)),
    value_compose_eq hfI he hi]

theorem finiteExtendedSubsums_subset_of_injective_relabelling {a b I Y e : V}
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    finiteExtendedSubsums a I ⊆ finiteExtendedSubsums b Y := fun _ hs ↦ by
  obtain ⟨hsE, hs⟩ := mem_finiteExtendedSubsums.mp hs
  exact mem_finiteExtendedSubsums.mpr ⟨hsE, hs.transport he hInj hTerms⟩

theorem HasIndexedExtendedSum.le_of_injective_relabelling {a b I Y e s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b Y t)
    (he : e ∈ Y ^ I) (hInj : Injective e)
    (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t :=
  hs.2.2 _ ⟨ht.2.1.1, fun x hx ↦
    ht.2.1.2 x (finiteExtendedSubsums_subset_of_injective_relabelling he hInj hTerms x hx)⟩

theorem finiteExtendedSubsums_eq_of_bijective_relabelling {a b I Y e : V}
    (he : Bijective e I Y) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) :
    finiteExtendedSubsums a I = finiteExtendedSubsums b Y := by
  apply subset_antisymm
  · exact finiteExtendedSubsums_subset_of_injective_relabelling he.1 he.2.1 hTerms
  · refine finiteExtendedSubsums_subset_of_injective_relabelling he.symm.1 he.symm.2.1
      fun y hy ↦ ?_
    have hi := range_subset_of_mem_function he.symm.1 _ (value_mem_range he.symm.1 hy)
    have hInv : e ‘ ((inverse e) ‘ y) = y := by
      obtain ⟨i, _, hyi⟩ := exists_of_mem_function he.symm.1 y hy
      rw [value_eq_of_kpair_mem he.symm.1 hyi]
      exact value_eq_of_kpair_mem he.1 (kpair_mem_inverse_iff.mp hyi)
    simpa only [hInv] using (hTerms ((inverse e) ‘ y) hi).symm

theorem HasIndexedExtendedSum.eq_of_bijective_relabelling {a b I Y e s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e I Y) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ (e ‘ i)) : s = t := by
  have hSup := hs.2
  rw [finiteExtendedSubsums_eq_of_bijective_relabelling he hTerms] at hSup
  exact hSup.unique ht.2

theorem HasExtendedNonnegativeSum.le_relabelled_indexedSum {a b Y e s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasIndexedExtendedSum b Y t)
    (he : Bijective e (ω : V) Y) (hTerms : ∀ i ∈ (ω : V), a ‘ i = b ‘ (e ‘ i)) :
    extendedNonnegativeRealLE s t := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨u, hu⟩ := exists_indexedExtendedSum hp.1
  have hsu : extendedNonnegativeRealLE s u :=
    (show HasExtendedNonnegativeSum a s from ⟨p, hp, hSup⟩).le_indexedExtendedSum hu
  rwa [hu.eq_of_bijective_relabelling ht he hTerms] at hsu

theorem HasIndexedExtendedSum.le_of_subset {a b I J s t : V}
    (hs : HasIndexedExtendedSum a I s) (ht : HasIndexedExtendedSum b J t)
    (hIJ : I ⊆ J) (hTerms : ∀ i ∈ I, a ‘ i = b ‘ i) :
    extendedNonnegativeRealLE s t := by
  have he : identity I ∈ J ^ I :=
    mem_function_of_mem_function_of_subset (identity_mem_function I) hIJ
  have hValues : ∀ i ∈ I, a ‘ i = b ‘ ((identity I) ‘ i) := fun i hi ↦ by
    have hId : (identity I) ‘ i = i := value_eq_of_kpair_mem
      (identity_mem_function I) (kpair_mem_identity_iff.mpr ⟨hi, rfl⟩)
    exact (hTerms i hi).trans (congrArg (fun z ↦ b ‘ z) hId).symm
  exact hs.le_of_injective_relabelling ht he (identity_injective I) hValues

/-! ### Finite addition, deletion, reordering, rotation, and exact series addition -/

theorem IsExtendedNonnegativePartialSumSequence.prefix_add {a b c p q r N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hr : IsExtendedNonnegativePartialSumSequence c r) (hN : N ∈ (ω : V))
    (hTerms : ∀ i ∈ N, c ‘ i = extendedNonnegativeRealAdd (a ‘ i) (b ‘ i)) :
    r ‘ N = extendedNonnegativeRealAdd (p ‘ N) (q ‘ N) := by
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n)) (by zdef)
    · intro _
      rw [hp.2.2.1, hq.2.2.1, hr.2.2.1,
        extendedNonnegativeRealAdd_zero_right zero_mem_extendedNonnegativeReals]
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hr.2.2.2 n hn, hp.2.2.2 n hn, hq.2.2.2 n hn, ih hnSub, hTerms n hnN]
      exact extendedNonnegativeRealAdd_shuffle
        (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hn))
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
        (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  exact h N hN (subset_refl N)

theorem exists_extendedSumSequence {a b p q : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q) :
    ∃ c r, IsExtendedNonnegativePartialSumSequence c r ∧
      (∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) ∧
      ∀ n ∈ (ω : V), r ‘ n = extendedNonnegativeRealAdd (p ‘ n) (q ‘ n) := by
  have hcDef : ℒₛₑₜ-function₁[V] (fun n ↦ extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) := by zdef
  have hcMap : ∀ n ∈ (ω : V), extendedNonnegativeRealAdd (a ‘ n) (b ‘ n) ∈
      (extendedNonnegativeReals : V) := fun n hn ↦ extendedNonnegativeRealAdd_mem
    (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn))
    (range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn))
  let c := graphOfDefinable (ω : V) extendedNonnegativeReals
    (fun n ↦ extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) hcDef
  have hc : c ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hcDef hcMap
  have hVal : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n) :=
    fun _ hn ↦ value_graphOfDefinable hcDef hcMap hn
  obtain ⟨r, hr⟩ := exists_extendedNonnegativePartialSumSequence hc
  exact ⟨c, r, hr, hVal, fun n hn ↦ hp.prefix_add hq hr hn
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hn _ hi))⟩

theorem IsExtendedNonnegativePartialSumSequence.delete_term {a b p q k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hZero : b ‘ k = realZero)
    (hOther : ∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i) :
    ∀ N ∈ (ω : V), k ∈ N → p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k) := by
  have hak := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hk)
  apply naturalNumber_induction
    (fun N ↦ k ∈ N → p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k)) (by zdef)
  · intro h; exact (not_mem_empty h).elim
  · intro n hn ih hkn
    rcases mem_succ_iff.mp hkn with hEq | hkn
    · subst k
      have hPrefix : ∀ i ∈ n, a ‘ i = b ‘ i := fun i hi ↦
        (hOther i (IsOrdinal.ω.transitive _ hn _ hi) (fun he ↦ mem_irrefl n (he ▸ hi))).symm
      have hpq := hp.prefix_eq hq hn hPrefix
      have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, hZero, extendedNonnegativeRealAdd_zero_right hqn, hpq]
    · have hnk : n ≠ k := fun he ↦ mem_irrefl k (he ▸ hkn)
      have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
      have han := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hkn, hOther n hn hnk,
        extendedNonnegativeRealAdd_assoc hqn hak han,
        extendedNonnegativeRealAdd_comm hak han,
        ← extendedNonnegativeRealAdd_assoc hqn han hak]

theorem exists_deletedTermSequence {a p k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p) (hk : k ∈ (ω : V)) :
    ∃ b q, IsExtendedNonnegativePartialSumSequence b q ∧ b ‘ k = realZero ∧
      (∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i) ∧
      ∀ N ∈ (ω : V), k ∈ N → p ‘ N = extendedNonnegativeRealAdd (q ‘ N) (a ‘ k) := by
  classical
  let F : V → V := fun i ↦ if i = k then realZero else a ‘ i
  have hDef : ℒₛₑₜ-function₁[V] F := by
    have h : ℒₛₑₜ-relation[V] (fun z i ↦
        (i = k ∧ z = realZero) ∨ (i ≠ k ∧ z = a ‘ i)) := by unfold realZero; zdef
    apply h.of_iff
    intro v
    change v 0 = F (v 1) ↔ _
    dsimp [F]
    split_ifs <;> simp_all
  have hFMap : ∀ i ∈ (ω : V), F i ∈ (extendedNonnegativeReals : V) := fun i hi ↦ by
    dsimp [F]
    split_ifs
    · exact zero_mem_extendedNonnegativeReals
    · exact range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hi)
  let b := graphOfDefinable (ω : V) extendedNonnegativeReals F hDef
  have hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hDef hFMap
  have hVal : ∀ i ∈ (ω : V), b ‘ i = F i := fun _ hi ↦ value_graphOfDefinable hDef hFMap hi
  have hZero : b ‘ k = realZero := by simpa only [F, ite_true] using hVal k hk
  have hOther : ∀ i ∈ (ω : V), i ≠ k → b ‘ i = a ‘ i := fun i hi hik ↦ by
    simpa only [F, hik, ite_false] using hVal i hi
  obtain ⟨q, hq⟩ := exists_extendedNonnegativePartialSumSequence hb
  exact ⟨b, q, hq, hZero, hOther, hp.delete_term hq hk hZero hOther⟩

theorem IsExtendedNonnegativePartialSumSequence.adjacent_swap {a b p q k : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hPrefix : ∀ i ∈ k, a ‘ i = b ‘ i)
    (hFirst : b ‘ k = a ‘ (succ k)) (hSecond : b ‘ (succ k) = a ‘ k) :
    p ‘ (succ (succ k)) = q ‘ (succ (succ k)) := by
  have hpk := range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hk)
  have hak := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hk)
  have has := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (ω_succ_closed hk))
  have hEq := hp.prefix_eq hq hk hPrefix
  rw [hp.2.2.2 (succ k) (ω_succ_closed hk), hq.2.2.2 (succ k) (ω_succ_closed hk),
    hp.2.2.2 k hk, hq.2.2.2 k hk, hFirst, hSecond, ← hEq,
    extendedNonnegativeRealAdd_assoc hpk hak has,
    extendedNonnegativeRealAdd_assoc hpk has hak,
    extendedNonnegativeRealAdd_comm hak has]

theorem IsExtendedNonnegativePartialSumSequence.tail_eq {a b p q K : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hK : K ∈ (ω : V)) (hAt : p ‘ K = q ‘ K)
    (hTail : ∀ i ∈ (ω : V), K ⊆ i → a ‘ i = b ‘ i) :
    ∀ n ∈ (ω : V), K ⊆ n → p ‘ n = q ‘ n := by
  apply naturalNumber_induction (fun n ↦ K ⊆ n → p ‘ n = q ‘ n) (by zdef)
  · intro hSub
    exact (subset_antisymm hSub (empty_subset K)) ▸ hAt
  · intro n hn ih hSub
    have : IsOrdinal K := IsOrdinal.nat hK
    have : IsOrdinal n := IsOrdinal.nat hn
    rcases IsOrdinal.mem_trichotomy K n with hLt | hEq | hGt
    · have hKn : K ⊆ n := (IsOrdinal.nat hn).transitive _ hLt
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hKn, hTail n hn hKn]
    · have hKn : K ⊆ n := hEq ▸ subset_refl K
      rw [hp.2.2.2 n hn, hq.2.2.2 n hn, ih hKn, hTail n hn hKn]
    · exact (subset_antisymm hSub (Ordinal.subset_succ_iff.mpr hGt)) ▸ hAt

theorem IsExtendedNonnegativePartialSumSequence.adjacent_swap_at_later_index
    {a b p q k N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hk : k ∈ (ω : V)) (hN : N ∈ (ω : V)) (hBound : succ (succ k) ⊆ N)
    (hPrefix : ∀ i ∈ k, a ‘ i = b ‘ i)
    (hFirst : b ‘ k = a ‘ (succ k)) (hSecond : b ‘ (succ k) = a ‘ k)
    (hTail : ∀ i ∈ (ω : V), succ (succ k) ⊆ i → a ‘ i = b ‘ i) :
    p ‘ N = q ‘ N :=
  hp.tail_eq hq (ω_succ_closed (ω_succ_closed hk))
    (hp.adjacent_swap hq hk hPrefix hFirst hSecond) hTail N hN hBound

theorem IsExtendedNonnegativePartialSumSequence.prefix_shift {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q)
    (hN : N ∈ (ω : V)) (hShift : ∀ i ∈ N, b ‘ i = a ‘ (succ i)) :
    p ‘ (succ N) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ N) := by
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have h : ∀ n ∈ (ω : V), n ⊆ N →
      p ‘ (succ n) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ n) := by
    apply naturalNumber_induction
      (fun n ↦ n ⊆ N → p ‘ (succ n) = extendedNonnegativeRealAdd (a ‘ (0 : V)) (q ‘ n)) (by zdef)
    · intro _
      rw [hp.2.2.2 0 zero_mem_ω, hp.2.2.1, hq.2.2.1,
        extendedNonnegativeRealAdd_comm zero_mem_extendedNonnegativeReals ha0]
    · intro n hn ih hSub
      have hnN : n ∈ N := hSub n (mem_succ_self n)
      have hnSub : n ⊆ N := fun x hx ↦ hSub x (mem_succ_iff.mpr (Or.inr hx))
      rw [hp.2.2.2 (succ n) (ω_succ_closed hn), ih hnSub, hq.2.2.2 n hn, hShift n hnN]
      exact extendedNonnegativeRealAdd_assoc ha0
        (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn))
        (range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 (ω_succ_closed hn)))
  exact h N hN (subset_refl N)

theorem IsExtendedNonnegativePartialSumSequence.prefix_rotate {a b p q N : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hq : IsExtendedNonnegativePartialSumSequence b q) (hN : N ∈ (ω : V))
    (hShift : ∀ i ∈ N, b ‘ i = a ‘ (succ i)) (hLast : b ‘ N = a ‘ (0 : V)) :
    p ‘ (succ N) = q ‘ (succ N) := by
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hqN := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hN)
  rw [hp.prefix_shift hq hN hShift, hq.2.2.2 N hN, hLast, extendedNonnegativeRealAdd_comm ha0 hqN]

theorem HasExtendedNonnegativeSum.shift_le {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hShift : ∀ i ∈ (ω : V), b ‘ i = a ‘ (succ i)) :
    extendedNonnegativeRealLE t s := by
  obtain ⟨p, hp, hSup⟩ := hs
  obtain ⟨q, hq, hTop⟩ := ht
  refine hTop.2 _ ⟨hSup.1.1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hq.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hq.2.1 hnx]
  have hEq := hp.prefix_shift hq hn (fun i hi ↦ hShift i (IsOrdinal.ω.transitive _ hn _ hi))
  have hqn := range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)
  have ha0 := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 zero_mem_ω)
  have hBound := extendedNonnegativeRealLE_add_left hqn (zero_extendedNonnegativeRealLE ha0)
  rw [extendedNonnegativeRealAdd_zero_right hqn,
    extendedNonnegativeRealAdd_comm hqn ha0, ← hEq] at hBound
  exact extendedNonnegativeRealLE_trans hBound
    (hSup.1.2 _ (value_mem_range hp.2.1 (ω_succ_closed hn)))

theorem IsExtendedNonnegativePartialSumSequence.le_sum {a p s n : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hs : HasExtendedNonnegativeSum a s) (hn : n ∈ (ω : V)) :
    extendedNonnegativeRealLE (p ‘ n) s := by
  obtain ⟨q, hq, hSup⟩ := hs
  rw [hp.value_unique hq n hn]
  exact hSup.1.2 _ (value_mem_range hq.2.1 hn)

theorem rectangularPartialSum_le {A P c b r s m k : V}
    (hRows : ∀ i ∈ (ω : V), IsExtendedNonnegativePartialSumSequence (A ‘ i) (P ‘ i))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hTotal : HasExtendedNonnegativeSum c s)
    (hRect : IsExtendedNonnegativePartialSumSequence b r)
    (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V))
    (hTerms : ∀ i ∈ m, b ‘ i = (P ‘ i) ‘ k) :
    extendedNonnegativeRealLE (r ‘ m) s := by
  obtain ⟨q, hq, hSup⟩ := hTotal
  have hBound : extendedNonnegativeRealLE (r ‘ m) (q ‘ m) := by
    refine hRect.prefix_mono hq hm fun i hi ↦ ?_
    rw [hTerms i hi]
    have hiω := IsOrdinal.ω.transitive _ hm _ hi
    exact (hRows i hiω).le_sum (hCosts i hiω) hk
  exact extendedNonnegativeRealLE_trans hBound (hSup.1.2 _ (value_mem_range hq.2.1 hm))

theorem exists_rectangularPartialSums {A P c s k : V}
    (hRows : ∀ i ∈ (ω : V), IsExtendedNonnegativePartialSumSequence (A ‘ i) (P ‘ i))
    (hCosts : ∀ i ∈ (ω : V), HasExtendedNonnegativeSum (A ‘ i) (c ‘ i))
    (hTotal : HasExtendedNonnegativeSum c s) (hk : k ∈ (ω : V)) :
    ∃ b r, IsExtendedNonnegativePartialSumSequence b r ∧
      (∀ i ∈ (ω : V), b ‘ i = (P ‘ i) ‘ k) ∧
      ∀ m ∈ (ω : V), extendedNonnegativeRealLE (r ‘ m) s := by
  have hbDef : ℒₛₑₜ-function₁[V] (fun i ↦ (P ‘ i) ‘ k) := by zdef
  have hbMap : ∀ i ∈ (ω : V), (P ‘ i) ‘ k ∈ (extendedNonnegativeReals : V) := fun i hi ↦
    range_subset_of_mem_function (hRows i hi).2.1 _ (value_mem_range (hRows i hi).2.1 hk)
  let b := graphOfDefinable (ω : V) extendedNonnegativeReals (fun i ↦ (P ‘ i) ‘ k) hbDef
  have hb : b ∈ (extendedNonnegativeReals : V) ^ (ω : V) :=
    graphOfDefinable_mem_function hbDef hbMap
  have hVal : ∀ i ∈ (ω : V), b ‘ i = (P ‘ i) ‘ k := fun _ hi ↦
    value_graphOfDefinable hbDef hbMap hi
  obtain ⟨r, hr⟩ := exists_extendedNonnegativePartialSumSequence hb
  exact ⟨b, r, hr, hVal, fun m hm ↦ rectangularPartialSum_le hRows hCosts hTotal hr hm hk
    (fun i hi ↦ hVal i (IsOrdinal.ω.transitive _ hm _ hi))⟩

theorem HasExtendedNonnegativeSum.add_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) :
    extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨r, hr, hU⟩ := hu
  refine hU.2 _ ⟨extendedNonnegativeRealAdd_mem hS.1.1 hT.1.1, fun x hx ↦ ?_⟩
  obtain ⟨n, hnx⟩ := mem_range_iff.mp hx
  have hn := (mem_of_mem_functions hr.2.1 hnx).1
  rw [← value_eq_of_kpair_mem hr.2.1 hnx,
    hp.prefix_add hq hr hn (fun i hi ↦ hTerms i (IsOrdinal.ω.transitive _ hn _ hi))]
  exact extendedNonnegativeRealLE_trans
    (extendedNonnegativeRealLE_add_right (hS.1.2 _ (value_mem_range hp.2.1 hn))
      (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hn)))
    (extendedNonnegativeRealLE_add_left hS.1.1 (hT.1.2 _ (value_mem_range hq.2.1 hn)))

theorem HasExtendedNonnegativeSum.le_add_of_terms_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V),
      extendedNonnegativeRealLE (c ‘ n) (extendedNonnegativeRealAdd (a ‘ n) (b ‘ n))) :
    extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  have hs' : HasExtendedNonnegativeSum a s := ⟨p, hp, hS⟩
  have ht' : HasExtendedNonnegativeSum b t := ⟨q, hq, hT⟩
  obtain ⟨d, _, hr, hVal, _⟩ := exists_extendedSumSequence hp hq
  obtain ⟨v, hv⟩ := exists_extendedNonnegativeSum hr.1
  exact extendedNonnegativeRealLE_trans
    (hu.mono hv fun n hn ↦ by rw [hVal n hn]; exact hTerms n hn) (hs'.add_le ht' hv hVal)

theorem exists_extendedSumSeries {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t) :
    ∃ c u, HasExtendedNonnegativeSum c u ∧
      (∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) ∧
      extendedNonnegativeRealLE u (extendedNonnegativeRealAdd s t) := by
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨c, _, hr, hVal, _⟩ := exists_extendedSumSequence hp hq
  obtain ⟨u, hu⟩ := exists_extendedNonnegativeSum hr.1
  exact ⟨c, u, hu, hVal,
    (show HasExtendedNonnegativeSum a s from ⟨p, hp, hS⟩).add_le ⟨q, hq, hT⟩ hu hVal⟩

theorem IsExtendedNonnegativePartialSumSequence.real_supremum {a p s : V}
    (hp : IsExtendedNonnegativePartialSumSequence a p)
    (hSup : IsExtendedNonnegativeSupremum (range p) s) (hs : s ∈ (reals : V)) :
    IsLeastUpperBound (range p) s := by
  refine ⟨⟨hs, fun x hx ↦ (hSup.1.2 x hx).to_realLE hs⟩, fun u hu ↦ ?_⟩
  have h0 : realLE realZero u := by
    simpa only [hp.2.2.1] using hu.2 _ (value_mem_range hp.2.1 zero_mem_ω)
  have huE := mem_extendedNonnegativeReals.mpr (Or.inr h0)
  exact (hSup.2 u ⟨huE, fun x hx ↦ ⟨(hSup.1.2 x hx).1, huE, (hu.2 x hx).2.2⟩⟩).to_realLE hu.1

private theorem shift_real_add_bound {x y z : V}
    (h : realLE (realAdd x y) z) (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realLE x (realAdd z (realNeg y)) := by
  simpa only [realAdd_assoc hx hy (realNeg_mem_reals hy),
    realAdd_right_neg hy, realAdd_zero_right hx] using
    realLE_add_right h (realNeg_mem_reals hy)

private theorem unshift_real_add_bound {x y z : V}
    (h : realLE x (realAdd z (realNeg y))) (hy : y ∈ (reals : V)) (hz : z ∈ (reals : V)) :
    realLE (realAdd x y) z := by
  simpa only [realAdd_assoc hz (realNeg_mem_reals hy) hy,
    realAdd_left_neg hy, realAdd_zero_right hz] using realLE_add_right h hy

/-- Exact termwise addition of extended nonnegative series, including divergent totals. -/
theorem HasExtendedNonnegativeSum.add_eq {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) :
    u = extendedNonnegativeRealAdd s t := by
  apply extendedNonnegativeRealLE_antisymm (hs.add_le ht hu hTerms)
  rcases FFL.FirstOrder.SetTheory.mem_extendedNonnegativeReals.mp
      hu.mem_extendedNonnegativeReals with hInf | hu0
  · rw [hInf]
    exact extendedNonnegativeRealLE_infinity
      (extendedNonnegativeRealAdd_mem
        hs.mem_extendedNonnegativeReals ht.mem_extendedNonnegativeReals)
  have huR := hu0.2.1
  obtain ⟨p, hp, hS⟩ := hs
  obtain ⟨q, hq, hT⟩ := ht
  obtain ⟨r, hr, hU⟩ := hu
  have hs' : HasExtendedNonnegativeSum a s := ⟨p, hp, hS⟩
  have ht' : HasExtendedNonnegativeSum b t := ⟨q, hq, hT⟩
  have hu' : HasExtendedNonnegativeSum c u := ⟨r, hr, hU⟩
  have hsu : extendedNonnegativeRealLE s u := hs'.mono hu' fun n hn ↦ by
    rw [hTerms n hn]
    have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
    have hb := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
    simpa only [extendedNonnegativeRealAdd_zero_right ha] using
      extendedNonnegativeRealLE_add_left ha (zero_extendedNonnegativeRealLE hb)
  have htu : extendedNonnegativeRealLE t u := ht'.mono hu' fun n hn ↦ by
    rw [hTerms n hn]
    have ha := range_subset_of_mem_function hp.1 _ (value_mem_range hp.1 hn)
    have hb := range_subset_of_mem_function hq.1 _ (value_mem_range hq.1 hn)
    rw [extendedNonnegativeRealAdd_comm ha hb]
    simpa only [extendedNonnegativeRealAdd_zero_right hb] using
      extendedNonnegativeRealLE_add_left hb (zero_extendedNonnegativeRealLE ha)
  have hsR := hsu.finite_of_right_real huR
  have htR := htu.finite_of_right_real huR
  have hpR (n : V) (hn : n ∈ (ω : V)) : p ‘ n ∈ (reals : V) :=
    (hS.1.2 _ (value_mem_range hp.2.1 hn)).finite_of_right_real hsR
  have hqR (n : V) (hn : n ∈ (ω : V)) : q ‘ n ∈ (reals : V) :=
    (hT.1.2 _ (value_mem_range hq.2.1 hn)).finite_of_right_real htR
  have hDiag (n : V) (hn : n ∈ (ω : V)) :
      extendedNonnegativeRealLE (extendedNonnegativeRealAdd (p ‘ n) (q ‘ n)) u := by
    rw [← hp.prefix_add hq hr hn (fun i hi ↦ hTerms i (IsOrdinal.ω.transitive _ hn _ hi))]
    exact hU.1.2 _ (value_mem_range hr.2.1 hn)
  have hMixed (i : V) (hi : i ∈ (ω : V)) (j : V) (hj : j ∈ (ω : V)) :
      realLE (realAdd (p ‘ i) (q ‘ j)) u := by
    have : IsOrdinal i := IsOrdinal.nat hi
    have : IsOrdinal j := IsOrdinal.nat hj
    have hBound : extendedNonnegativeRealLE (extendedNonnegativeRealAdd (p ‘ i) (q ‘ j)) u := by
      rcases IsOrdinal.subset_or_supset (α := i) (β := j) with hij | hji
      · exact extendedNonnegativeRealLE_trans
          (extendedNonnegativeRealLE_add_right (hp.index_mono i hi j hj hij)
            (range_subset_of_mem_function hq.2.1 _ (value_mem_range hq.2.1 hj)))
          (hDiag j hj)
      · exact extendedNonnegativeRealLE_trans
          (extendedNonnegativeRealLE_add_left
            (range_subset_of_mem_function hp.2.1 _ (value_mem_range hp.2.1 hi))
            (hq.index_mono j hj i hi hji)) (hDiag i hi)
    rw [extendedNonnegativeRealAdd_eq_realAdd (hpR i hi) (hqR j hj)] at hBound
    exact hBound.to_realLE huR
  have hSL := hp.real_supremum hS hsR
  have hTL := hq.real_supremum hT htR
  have hPt (i : V) (hi : i ∈ (ω : V)) : realLE (p ‘ i) (realAdd u (realNeg t)) := by
    have htB : realLE t (realAdd u (realNeg (p ‘ i))) := hTL.2 _
      ⟨realAdd_mem_reals huR (realNeg_mem_reals (hpR i hi)), fun y hy ↦ by
        obtain ⟨j, hjy⟩ := mem_range_iff.mp hy
        have hj := (mem_of_mem_functions hq.2.1 hjy).1
        rw [← value_eq_of_kpair_mem hq.2.1 hjy]
        apply shift_real_add_bound (hx := hqR j hj) (hy := hpR i hi)
        rw [realAdd_comm (hqR j hj) (hpR i hi)]
        exact hMixed i hi j hj⟩
    have hAdd := unshift_real_add_bound htB (hpR i hi) huR
    rw [realAdd_comm htR (hpR i hi)] at hAdd
    exact shift_real_add_bound hAdd (hpR i hi) htR
  have hsB : realLE s (realAdd u (realNeg t)) := hSL.2 _
    ⟨realAdd_mem_reals huR (realNeg_mem_reals htR), fun x hx ↦ by
      obtain ⟨i, hix⟩ := mem_range_iff.mp hx
      have hi := (mem_of_mem_functions hp.2.1 hix).1
      rw [← value_eq_of_kpair_mem hp.2.1 hix]
      exact hPt i hi⟩
  have hFinal := unshift_real_add_bound hsB htR huR
  rw [extendedNonnegativeRealAdd_eq_realAdd hsR htR]
  exact ⟨by simpa only [extendedNonnegativeRealAdd_eq_realAdd hsR htR] using
    extendedNonnegativeRealAdd_mem hS.1.1 hT.1.1, hU.1.1, hFinal.2.2⟩

theorem exists_exactExtendedSumSeries {a b s t : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t) :
    ∃ c, HasExtendedNonnegativeSum c (extendedNonnegativeRealAdd s t) ∧
      ∀ n ∈ (ω : V), c ‘ n = extendedNonnegativeRealAdd (a ‘ n) (b ‘ n) := by
  obtain ⟨c, _, hu, hVal, _⟩ := exists_extendedSumSeries hs ht
  exact ⟨c, (hs.add_eq ht hu hVal) ▸ hu, hVal⟩

theorem HasExtendedNonnegativeSum.add_le_of_terms_add_le {a b c s t u : V}
    (hs : HasExtendedNonnegativeSum a s) (ht : HasExtendedNonnegativeSum b t)
    (hu : HasExtendedNonnegativeSum c u)
    (hTerms : ∀ n ∈ (ω : V), extendedNonnegativeRealLE
      (extendedNonnegativeRealAdd (a ‘ n) (b ‘ n)) (c ‘ n)) :
    extendedNonnegativeRealLE (extendedNonnegativeRealAdd s t) u := by
  obtain ⟨d, hd, hVal⟩ := exists_exactExtendedSumSeries hs ht
  exact hd.mono hu (fun n hn ↦ by rw [hVal n hn]; exact hTerms n hn)

end FFL.FirstOrder.SetTheory
