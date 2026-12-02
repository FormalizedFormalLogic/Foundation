module

public import Foundation.FirstOrder.SetTheory.Real.Rational

/-!
# The complete ordered field of real numbers

This file constructs the real numbers `reals` inside `ZF` as open lower Dedekind cuts of
`rationals`, defines real arithmetic, order, absolute value, minimum, and multiplicative
inverses with full first-order definability, bundles `RealSet V` with `Field`, `LinearOrder`, and
`IsStrictOrderedRing` instances, and proves Dedekind completeness, density of rationals, the
Archimedean property, and `reals ≤# (2 ^ ω)`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Dedekind cuts -/

/-- `A` is an open lower Dedekind cut of `rationals`. -/
def IsRealCut (A : V) : Prop :=
  A ⊆ rationals ∧
  IsNonempty A ∧
  A ≠ rationals ∧
  (∀ q ∈ A, ∀ r ∈ (rationals : V), rationalLT r q → r ∈ A) ∧
  (∀ q ∈ A, ∃ r ∈ A, rationalLT q r)

instance IsRealCut.definable : ℒₛₑₜ-predicate[V] IsRealCut := by
  unfold IsRealCut; definability

/-- The set of real numbers `ℝ = {A ∈ ℘ ℚ | IsRealCut A}`. -/
noncomputable def reals : V := {A ∈ ℘ (rationals : V) ; IsRealCut A}

@[simp] lemma mem_reals_iff {A : V} : A ∈ (reals : V) ↔ IsRealCut A := by
  simp only [reals, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1, h⟩⟩

instance mem_reals.definable : ℒₛₑₜ-predicate[V] (fun x ↦ x ∈ (reals : V)) := by
  definability

/-- Order relation `x ≤ y` on `reals` (`x ∈ reals ∧ y ∈ reals ∧ x ⊆ y`). -/
def realLE (x y : V) : Prop := x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊆ y

/-- Strict order relation `x < y` on `reals` (`x ∈ reals ∧ y ∈ reals ∧ x ⊊ y`). -/
def realLT (x y : V) : Prop := x ∈ (reals : V) ∧ y ∈ (reals : V) ∧ x ⊊ y

instance realLE.definable : ℒₛₑₜ-relation[V] realLE := by unfold realLE; definability

instance realLT.definable : ℒₛₑₜ-relation[V] realLT := by unfold realLT; definability

/-- Canonical embedding `ℚ → ℝ` sending `q` to `{r ∈ ℚ | r < q}`. -/
noncomputable def realOfRational (q : V) : V := {r ∈ (rationals : V) ; rationalLT r q}

instance realOfRational.definable : ℒₛₑₜ-function₁[V] realOfRational := by
  have h : (fun A q : V ↦ A = realOfRational q) =
      fun A q ↦ ∀ r, r ∈ A ↔ r ∈ (rationals : V) ∧ rationalLT r q := by
    funext A q; exact propext (by simp only [mem_ext_iff, realOfRational, mem_sep_iff])
  change ℒₛₑₜ-relation[V] (fun A q ↦ A = realOfRational q)
  rw [h]; definability

@[simp] lemma mem_realOfRational_iff {q r : V} :
    r ∈ realOfRational q ↔ r ∈ (rationals : V) ∧ rationalLT r q := by
  simp [realOfRational]

noncomputable def realOfNat (n : V) : V := realOfRational (rationalOfNat n)
noncomputable def realZero : V := realOfRational (rationalOfNat 0)
noncomputable def realOne : V := realOfRational (rationalOfNat 1)
noncomputable def realHalf : V := realOfRational (rationalMk (integerOfNat 1) (integerOfNat 2))

instance realOfNat.definable : ℒₛₑₜ-function₁[V] realOfNat := by unfold realOfNat; definability

lemma realOfRational_mem_reals {q : V} (hq : q ∈ (rationals : V)) :
    realOfRational q ∈ (reals : V) := by
  let Q : RatSet V := ⟨q, hq⟩
  refine mem_reals_iff.mpr ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact ⟨(Q - 1).val, mem_realOfRational_iff.mpr ⟨(Q - 1).mem, by change Q - 1 < Q; linarith⟩⟩
  · intro hEq
    have hmem : q ∈ realOfRational q := hEq.symm ▸ hq
    exact lt_irrefl Q (mem_realOfRational_iff.mp hmem).2
  · intro r₁ hr₁ r₂ hr₂ hlt
    obtain ⟨hr₁Q, h1⟩ := mem_realOfRational_iff.mp hr₁
    have h1' : (⟨r₁, hr₁Q⟩ : RatSet V) < Q := h1
    have h2' : (⟨r₂, hr₂⟩ : RatSet V) < ⟨r₁, hr₁Q⟩ := hlt
    exact mem_realOfRational_iff.mpr ⟨hr₂, lt_trans h2' h1'⟩
  · intro r hr
    obtain ⟨hrQ, hlt⟩ := mem_realOfRational_iff.mp hr
    obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between (q := ⟨r, hrQ⟩) (r := Q) hlt
    exact ⟨m.val, mem_realOfRational_iff.mpr ⟨m.mem, hm₂⟩, hm₁⟩

lemma realZero_mem_reals : (realZero : V) ∈ (reals : V) :=
  realOfRational_mem_reals (rationalOfNat_mem_rationals zero_mem_ω)

lemma realOne_mem_reals : (realOne : V) ∈ (reals : V) :=
  realOfRational_mem_reals (rationalOfNat_mem_rationals one_mem_ω)

lemma realOfNat_mem_reals {n : V} (hn : n ∈ (ω : V)) : realOfNat n ∈ (reals : V) :=
  realOfRational_mem_reals (rationalOfNat_mem_rationals hn)

/-! ### Bundled internal reals `RealSet V`: order and additive group -/

/-- Elements of `reals` inside `V`, equipped with `Field`, `LinearOrder`, and
`IsStrictOrderedRing`. -/
@[ext]
structure RealSet (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  val : V
  mem : val ∈ (reals : V)

namespace RealSet

lemma isRealCut (x : RealSet V) : IsRealCut x.val := mem_reals_iff.mp x.mem

lemma mem_rat {x : RealSet V} {q : V} (hq : q ∈ x.val) : q ∈ (rationals : V) :=
  x.isRealCut.1 q hq

lemma exists_mem (x : RealSet V) : ∃ q : RatSet V, q.val ∈ x.val := by
  obtain ⟨q, hq⟩ := x.isRealCut.2.1.nonempty
  exact ⟨⟨q, x.mem_rat hq⟩, hq⟩

lemma exists_not_mem (x : RealSet V) : ∃ q : RatSet V, q.val ∉ x.val := by
  by_contra hAll
  apply x.isRealCut.2.2.1
  ext q
  exact ⟨x.isRealCut.1 q, fun hq ↦ by
    by_contra hqx; exact hAll ⟨⟨q, hq⟩, hqx⟩⟩

lemma mem_of_lt {x : RealSet V} {q r : RatSet V} (hq : q.val ∈ x.val) (h : r < q) :
    r.val ∈ x.val :=
  x.isRealCut.2.2.2.1 q.val hq r.val r.mem h

lemma exists_gt_mem {x : RealSet V} {q : RatSet V} (hq : q.val ∈ x.val) :
    ∃ r : RatSet V, r.val ∈ x.val ∧ q < r := by
  obtain ⟨r, hr, hlt⟩ := x.isRealCut.2.2.2.2 q.val hq
  exact ⟨⟨r, x.mem_rat hr⟩, hr, hlt⟩

lemma lt_of_mem_of_not_mem {x : RealSet V} {q r : RatSet V}
    (hq : q.val ∈ x.val) (hr : r.val ∉ x.val) : q < r := by
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hlt
  · exact hr hq
  · exact hr (x.mem_of_lt hq hlt)

lemma ext_rat {x y : RealSet V} (h : ∀ q : RatSet V, q.val ∈ x.val ↔ q.val ∈ y.val) : x = y := by
  apply RealSet.ext; ext q
  exact ⟨fun hq ↦ (h ⟨q, x.mem_rat hq⟩).mp hq, fun hq ↦ (h ⟨q, y.mem_rat hq⟩).mpr hq⟩

noncomputable def ofRat (q : RatSet V) : RealSet V :=
  ⟨realOfRational q.val, realOfRational_mem_reals q.mem⟩

@[simp] lemma mem_ofRat_iff {q r : RatSet V} : r.val ∈ (ofRat q).val ↔ r < q := by
  simp only [ofRat, mem_realOfRational_iff, r.mem, true_and]; rfl

instance : LE (RealSet V) := ⟨fun x y ↦ realLE x.val y.val⟩
instance : LT (RealSet V) := ⟨fun x y ↦ realLT x.val y.val⟩

lemma le_iff {x y : RealSet V} : x ≤ y ↔ ∀ q : RatSet V, q.val ∈ x.val → q.val ∈ y.val :=
  ⟨fun h q hq ↦ h.2.2 q.val hq, fun h ↦ ⟨x.mem, y.mem, fun q hq ↦ h ⟨q, x.mem_rat hq⟩ hq⟩⟩

lemma lt_iff {x y : RealSet V} : x < y ↔ ∃ q : RatSet V, q.val ∈ y.val ∧ q.val ∉ x.val := by
  constructor
  · rintro ⟨_, _, hsub, hne⟩
    by_contra hall
    apply hne
    ext q
    exact ⟨hsub q, fun hq ↦ by by_contra hqx; exact hall ⟨⟨q, y.mem_rat hq⟩, hq, hqx⟩⟩
  · rintro ⟨q, hqy, hqx⟩
    refine ⟨x.mem, y.mem, fun r hr ↦ ?_, fun hEq ↦ hqx (hEq ▸ hqy)⟩
    exact y.mem_of_lt hqy (x.lt_of_mem_of_not_mem (q := ⟨r, x.mem_rat hr⟩) hr hqx)

noncomputable instance : LinearOrder (RealSet V) where
  le_refl x := ⟨x.mem, x.mem, subset_refl x.val⟩
  le_trans x _ z h₁ h₂ := ⟨x.mem, z.mem, subset_trans h₁.2.2 h₂.2.2⟩
  le_antisymm _ _ h₁ h₂ := RealSet.ext (subset_antisymm h₁.2.2 h₂.2.2)
  le_total x y := by
    by_cases h : x ≤ y
    · exact Or.inl h
    · right
      rw [le_iff] at h ⊢
      push Not at h
      obtain ⟨q, hqx, hqy⟩ := h
      intro r hry
      exact x.mem_of_lt hqx (y.lt_of_mem_of_not_mem hry hqy)
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      obtain ⟨q, hqy, hqx⟩ := lt_iff.mp h
      exact ⟨⟨x.mem, y.mem, h.2.2.1⟩, fun hge ↦ hqx (hge.2.2 q.val hqy)⟩
    · rintro ⟨hle, hnot⟩
      exact ⟨x.mem, y.mem, hle.2.2, fun hEq ↦ hnot ⟨y.mem, x.mem, by rw [hEq]⟩⟩
  toDecidableLE := Classical.decRel _

lemma ofRat_le_iff {q r : RatSet V} : ofRat q ≤ ofRat r ↔ q ≤ r := by
  constructor
  · intro h
    by_contra hlt
    obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between (not_le.mp hlt)
    have : m < r := mem_ofRat_iff.mp (h.2.2 m.val (mem_ofRat_iff.mpr hm₂))
    linarith
  · intro h
    refine ⟨(ofRat q).mem, (ofRat r).mem, fun a ha ↦ ?_⟩
    obtain ⟨haQ, hlt⟩ := mem_realOfRational_iff.mp ha
    exact mem_realOfRational_iff.mpr ⟨haQ, lt_of_lt_of_le (a := ⟨a, haQ⟩) hlt h⟩

lemma ofRat_lt_iff {q r : RatSet V} : ofRat q < ofRat r ↔ q < r := by
  rw [lt_iff_not_ge, lt_iff_not_ge, ofRat_le_iff]

/-- **Archimedean step lemma**: for any real cut `x` and rational step `ε > 0`, there exist
rationals `a ∈ x` and `b ∉ x` with `b - a = ε`. -/
lemma exists_rat_gap (x : RealSet V) {ε : RatSet V} (hε : 0 < ε) :
    ∃ a b : RatSet V, a.val ∈ x.val ∧ b.val ∉ x.val ∧ b - a = ε := by
  obtain ⟨a₀, ha₀⟩ := x.exists_mem
  obtain ⟨b₀, hb₀⟩ := x.exists_not_mem
  obtain ⟨n₀, hn₀⟩ := RatSet.archimedean ((b₀ - a₀) / ε)
  let N (k : V) : V := rationalAdd a₀.val (rationalMul (rationalOfNat k) ε.val)
  have hN : ℒₛₑₜ-function₁[V] N := by unfold N; definability
  have hNmem : ∀ k ∈ (ω : V), N k ∈ (rationals : V) := fun k hk ↦
    rationalAdd_mem_rationals a₀.mem
      (rationalMul_mem_rationals (rationalOfNat_mem_rationals hk) ε.mem)
  have hP : ℒₛₑₜ-predicate[V] (fun k ↦ k ∈ (ω : V) ∧ N k ∉ x.val) := by
    have := hN; definability
  have hex : ∃ k : Ordinal V, k.val ∈ (ω : V) ∧ N k.val ∉ x.val := by
    refine ⟨⟨n₀.val, IsOrdinal.nat n₀.mem⟩, n₀.mem, fun hmem ↦ ?_⟩
    let qn : RatSet V := ⟨rationalOfNat n₀.val, rationalOfNat_mem_rationals n₀.mem⟩
    have hlt : b₀ < a₀ + qn * ε := by
      have h1 : (b₀ - a₀) / ε < qn := hn₀
      have h2 : b₀ - a₀ < qn * ε := (div_lt_iff₀ hε).mp h1
      linarith
    exact hb₀ (x.mem_of_lt (q := a₀ + qn * ε) hmem hlt)
  obtain ⟨k, ⟨hkω, hkNot⟩, hleast⟩ := exists_minimal _ hP hex
  rcases mem_ω_eq_zero_or_eq_succ hkω with hk0 | ⟨m, hmω, hsucc⟩
  · exfalso
    have h0 : (⟨N k.val, hNmem k.val hkω⟩ : RatSet V) = a₀ := by
      change a₀ + (⟨rationalOfNat k.val, rationalOfNat_mem_rationals hkω⟩ : RatSet V) * ε = a₀
      have hz : (⟨rationalOfNat k.val, rationalOfNat_mem_rationals hkω⟩ : RatSet V) = 0 :=
        RatSet.ext (by simp [hk0])
      rw [hz, zero_mul, add_zero]
    have hEq : N k.val = a₀.val := congrArg RatSet.val h0
    exact hkNot (hEq ▸ ha₀)
  · have hmMem : N m ∈ x.val := by
      by_contra hmNot
      have hle : k ≤ ⟨m, IsOrdinal.nat hmω⟩ := hleast ⟨m, IsOrdinal.nat hmω⟩ ⟨hmω, hmNot⟩
      exact not_lt_of_ge hle (Ordinal.lt_def.mpr (hsucc ▸ mem_succ_self m))
    refine ⟨⟨N m, hNmem m hmω⟩, ⟨N k.val, hNmem k.val hkω⟩, hmMem, hkNot, ?_⟩
    have hsuccRat : (⟨rationalOfNat k.val, rationalOfNat_mem_rationals hkω⟩ : RatSet V) =
        ⟨rationalOfNat m, rationalOfNat_mem_rationals hmω⟩ + 1 := by
      have hsucc1 : (⟨rationalOfNat (succ m),
          rationalOfNat_mem_rationals (ω_succ_closed hmω)⟩ : RatSet V) =
          ⟨rationalOfNat m, rationalOfNat_mem_rationals hmω⟩ + 1 := by
        change RatSet.mkFrac (IntSet.mkPair ⟨succ m, ω_succ_closed hmω⟩ 0) 1
            (_root_.one_ne_zero (α := IntSet V)) =
          RatSet.mkFrac (IntSet.mkPair ⟨m, hmω⟩ 0) 1 (_root_.one_ne_zero (α := IntSet V)) + 1
        rw [RatSet.one_eq_mkFrac, RatSet.add_mkFrac, RatSet.mkFrac_eq_iff]
        simp only [mul_one]
        rw [IntSet.one_eq_mkPair, IntSet.add_mkPair, IntSet.mkPair_eq_iff]
        simp only [NatSet.ext_iff, NatSet.add_val, NatSet.one_val, NatSet.zero_val]
        have : IsOrdinal m := IsOrdinal.nat hmω
        have h1 : (1 : V) = succ (0 : V) := rfl
        rw [ordAdd_zero, ordAdd_zero, h1, ordAdd_succ, ordAdd_zero, ordAdd_zero]
      exact RatSet.ext (by
        change rationalOfNat k.val = _
        rw [hsucc]
        exact congrArg RatSet.val hsucc1)
    change (a₀ + ⟨rationalOfNat k.val, rationalOfNat_mem_rationals hkω⟩ * ε) -
      (a₀ + ⟨rationalOfNat m, rationalOfNat_mem_rationals hmω⟩ * ε) = ε
    rw [hsuccRat]; ring

end RealSet

/-! ### Real addition and negation -/

/-- Addition of Dedekind cuts: `{q ∈ ℚ | ∃ a ∈ x, ∃ b ∈ y, q = a + b}`. -/
noncomputable def realAdd (x y : V) : V :=
  {q ∈ (rationals : V) ; ∃ a ∈ x, ∃ b ∈ y, q = rationalAdd a b}

/-- Negation of a Dedekind cut: `{q ∈ ℚ | ∃ r ∈ ℚ, q < r ∧ -r ∉ x}`. -/
noncomputable def realNeg (x : V) : V :=
  {q ∈ (rationals : V) ; ∃ r ∈ (rationals : V), rationalLT q r ∧ rationalNeg r ∉ x}

instance realAdd.definable : ℒₛₑₜ-function₂[V] realAdd := by
  have h : (fun z x y : V ↦ z = realAdd x y) =
      fun z x y ↦ ∀ q, q ∈ z ↔ q ∈ (rationals : V) ∧ ∃ a ∈ x, ∃ b ∈ y, q = rationalAdd a b := by
    funext z x y; exact propext (by simp only [mem_ext_iff, realAdd, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = realAdd x y)
  rw [h]; definability

instance realNeg.definable : ℒₛₑₜ-function₁[V] realNeg := by
  have h : (fun y x : V ↦ y = realNeg x) =
      fun y x ↦ ∀ q, q ∈ y ↔ q ∈ (rationals : V) ∧
        ∃ r ∈ (rationals : V), rationalLT q r ∧ rationalNeg r ∉ x := by
    funext y x; exact propext (by simp only [mem_ext_iff, realNeg, mem_sep_iff])
  change ℒₛₑₜ-relation[V] (fun y x ↦ y = realNeg x)
  rw [h]; definability

lemma realAdd_mem_reals {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realAdd x y ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩; let Y : RealSet V := ⟨y, hy⟩
  refine mem_reals_iff.mpr ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := X.exists_mem; obtain ⟨b, hb⟩ := Y.exists_mem
    exact ⟨(a + b).val, mem_sep_iff.mpr ⟨(a + b).mem, a.val, ha, b.val, hb, rfl⟩⟩
  · obtain ⟨a, ha⟩ := X.exists_not_mem; obtain ⟨b, hb⟩ := Y.exists_not_mem
    intro hEq
    have hmem : (a + b).val ∈ realAdd x y := hEq.symm ▸ (a + b).mem
    obtain ⟨_, a', ha', b', hb', hadd⟩ := mem_sep_iff.mp hmem
    have h1 := X.lt_of_mem_of_not_mem (q := ⟨a', X.mem_rat ha'⟩) ha' ha
    have h2 := Y.lt_of_mem_of_not_mem (q := ⟨b', Y.mem_rat hb'⟩) hb' hb
    have h3 : a + b = ⟨a', X.mem_rat ha'⟩ + ⟨b', Y.mem_rat hb'⟩ := RatSet.ext hadd
    linarith
  · intro q hq r hr hlt
    obtain ⟨hqQ, a, ha, b, hb, hadd⟩ := mem_sep_iff.mp hq
    let A : RatSet V := ⟨a, X.mem_rat ha⟩; let B : RatSet V := ⟨b, Y.mem_rat hb⟩
    let Q : RatSet V := ⟨q, hqQ⟩; let R : RatSet V := ⟨r, hr⟩
    have hQ : Q = A + B := RatSet.ext hadd
    have hlt' : R - B < A := by linarith [show R < Q from hlt]
    exact mem_sep_iff.mpr ⟨hr, (R - B).val, X.mem_of_lt ha hlt', b, hb,
      congrArg RatSet.val (by ring : R = (R - B) + B)⟩
  · intro q hq
    obtain ⟨hqQ, a, ha, b, hb, hadd⟩ := mem_sep_iff.mp hq
    let A : RatSet V := ⟨a, X.mem_rat ha⟩; let B : RatSet V := ⟨b, Y.mem_rat hb⟩
    obtain ⟨a', ha', hlt⟩ := X.exists_gt_mem (q := A) ha
    refine ⟨(a' + B).val, mem_sep_iff.mpr ⟨(a' + B).mem, a'.val, ha', b, hb, rfl⟩, ?_⟩
    change ⟨q, hqQ⟩ < a' + B
    have hQ : (⟨q, hqQ⟩ : RatSet V) = A + B := RatSet.ext hadd
    linarith

lemma realNeg_mem_reals {x : V} (hx : x ∈ (reals : V)) : realNeg x ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩
  refine mem_reals_iff.mpr ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := X.exists_not_mem
    refine ⟨(-b - 1).val, mem_sep_iff.mpr ⟨(-b - 1).mem, (-b).val, (-b).mem, ?_, ?_⟩⟩
    · change -b - 1 < -b; linarith
    · have hnn : rationalNeg (-b).val = b.val := congrArg RatSet.val (neg_neg b)
      rw [hnn]; exact hb
  · obtain ⟨a, ha⟩ := X.exists_mem
    intro hEq
    have hmem : (-a).val ∈ realNeg x := hEq.symm ▸ (-a).mem
    obtain ⟨_, r, hrQ, hlt, hrNot⟩ := mem_sep_iff.mp hmem
    let R : RatSet V := ⟨r, hrQ⟩
    have hlt' : -R < a := by linarith [show -a < R from hlt]
    exact hrNot (X.mem_of_lt ha hlt')
  · intro q hq r hr hlt
    obtain ⟨hqQ, s, hsQ, hqs, hsNot⟩ := mem_sep_iff.mp hq
    have h1 : (⟨r, hr⟩ : RatSet V) < ⟨q, hqQ⟩ := hlt
    have h2 : (⟨q, hqQ⟩ : RatSet V) < ⟨s, hsQ⟩ := hqs
    exact mem_sep_iff.mpr ⟨hr, s, hsQ, lt_trans h1 h2, hsNot⟩
  · intro q hq
    obtain ⟨hqQ, s, hsQ, hqs, hsNot⟩ := mem_sep_iff.mp hq
    obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between (q := ⟨q, hqQ⟩) (r := ⟨s, hsQ⟩) hqs
    exact ⟨m.val, mem_sep_iff.mpr ⟨m.mem, s, hsQ, hm₂, hsNot⟩, hm₁⟩

namespace RealSet

noncomputable instance : Zero (RealSet V) := ⟨⟨realZero, realZero_mem_reals⟩⟩
noncomputable instance : One (RealSet V) := ⟨⟨realOne, realOne_mem_reals⟩⟩
noncomputable instance : Add (RealSet V) :=
  ⟨fun x y ↦ ⟨realAdd x.val y.val, realAdd_mem_reals x.mem y.mem⟩⟩
noncomputable instance : Neg (RealSet V) :=
  ⟨fun x ↦ ⟨realNeg x.val, realNeg_mem_reals x.mem⟩⟩

@[simp] lemma zero_val : (0 : RealSet V).val = realZero := rfl
@[simp] lemma one_val : (1 : RealSet V).val = realOne := rfl
@[simp] lemma add_val (x y : RealSet V) : (x + y).val = realAdd x.val y.val := rfl
@[simp] lemma neg_val (x : RealSet V) : (-x).val = realNeg x.val := rfl

lemma zero_eq_ofRat : (0 : RealSet V) = ofRat 0 := rfl
lemma one_eq_ofRat : (1 : RealSet V) = ofRat 1 := rfl

lemma mem_add_iff {x y : RealSet V} {q : RatSet V} :
    q.val ∈ (x + y).val ↔ ∃ a b : RatSet V, a.val ∈ x.val ∧ b.val ∈ y.val ∧ q = a + b := by
  simp only [add_val, realAdd, mem_sep_iff, q.mem, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, hEq⟩
    exact ⟨⟨a, x.mem_rat ha⟩, ⟨b, y.mem_rat hb⟩, ha, hb, RatSet.ext hEq⟩
  · rintro ⟨a, b, ha, hb, hEq⟩
    exact ⟨a.val, ha, b.val, hb, congrArg RatSet.val hEq⟩

lemma mem_neg_iff {x : RealSet V} {q : RatSet V} :
    q.val ∈ (-x).val ↔ ∃ r : RatSet V, q < r ∧ (-r).val ∉ x.val := by
  simp only [neg_val, realNeg, mem_sep_iff, q.mem, true_and]
  exact ⟨fun ⟨r, hr, h1, h2⟩ ↦ ⟨⟨r, hr⟩, h1, h2⟩, fun ⟨r, h1, h2⟩ ↦ ⟨r.val, r.mem, h1, h2⟩⟩

noncomputable instance : AddCommGroup (RealSet V) where
  add_assoc x y z := ext_rat fun q ↦ by
    simp only [mem_add_iff]
    constructor
    · rintro ⟨ab, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
      exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, by ring⟩
    · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
      exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, by ring⟩
  zero_add x := ext_rat fun q ↦ by
    simp only [mem_add_iff, zero_eq_ofRat, mem_ofRat_iff]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩; exact x.mem_of_lt hb (by linarith)
    · intro hq
      obtain ⟨r, hr, hlt⟩ := x.exists_gt_mem hq
      exact ⟨q - r, r, by linarith, hr, by ring⟩
  add_zero x := ext_rat fun q ↦ by
    simp only [mem_add_iff, zero_eq_ofRat, mem_ofRat_iff]
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩; exact x.mem_of_lt ha (by linarith)
    · intro hq
      obtain ⟨r, hr, hlt⟩ := x.exists_gt_mem hq
      exact ⟨r, q - r, hr, by linarith, by ring⟩
  add_comm x y := ext_rat fun q ↦ by
    simp only [mem_add_iff]
    exact ⟨fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by linarith⟩,
      fun ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, by linarith⟩⟩
  neg_add_cancel x := ext_rat fun q ↦ by
    simp only [mem_add_iff, mem_neg_iff, zero_eq_ofRat, mem_ofRat_iff]
    constructor
    · rintro ⟨a, b, ⟨r, har, hrNot⟩, hb, rfl⟩
      have hbr : b < -r := x.lt_of_mem_of_not_mem hb hrNot
      linarith
    · intro hq
      have h2 : (0 : RatSet V) < 2 := by linarith [zero_lt_one (α := RatSet V)]
      have hε : 0 < -q / 2 := div_pos (by linarith) h2
      obtain ⟨b, c, hb, hc, hcb⟩ := x.exists_rat_gap hε
      refine ⟨q - b, b, ⟨-c, ?_, ?_⟩, hb, by ring⟩
      · have hmul : 2 * (-q / 2) = -q := by field_simp [ne_of_gt h2]
        linarith
      · simpa [show (-(-c)).val = c.val from congrArg RatSet.val (neg_neg c)] using hc
  nsmul := nsmulRec
  zsmul := zsmulRec

lemma add_le_add_left_real {x y : RealSet V} (h : x ≤ y) (z : RealSet V) : z + x ≤ z + y :=
  le_iff.mpr fun q hq ↦ by
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_add_iff.mp hq
    exact mem_add_iff.mpr ⟨a, b, ha, h.2.2 b.val hb, rfl⟩

noncomputable instance : IsOrderedAddMonoid (RealSet V) where
  add_le_add_left _ _ h z := by
    rw [add_comm _ z, add_comm _ z]; exact add_le_add_left_real h z

lemma ofRat_add (q r : RatSet V) : ofRat (q + r) = ofRat q + ofRat r := ext_rat fun s ↦ by
  simp only [mem_ofRat_iff, mem_add_iff]
  constructor
  · intro hs
    have h2 : (0 : RatSet V) < 2 := by linarith [zero_lt_one (α := RatSet V)]
    have hε : 0 < (q + r - s) / 2 := div_pos (by linarith) h2
    exact ⟨q - (q + r - s) / 2, r - (q + r - s) / 2, by linarith, by linarith,
      by field_simp [ne_of_gt h2]; ring⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; linarith

lemma ofRat_neg (q : RatSet V) : ofRat (-q) = -ofRat q := ext_rat fun s ↦ by
  simp only [mem_ofRat_iff, mem_neg_iff]
  constructor
  · intro hs
    obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between hs
    exact ⟨m, hm₁, not_lt.mpr (by linarith)⟩
  · rintro ⟨r, hsr, hrNot⟩
    have : q ≤ -r := not_lt.mp hrNot
    linarith

end RealSet

/-! ### Real multiplication, absolute value, minimum, and inversion -/

/-- Product of two nonnegative Dedekind cuts. -/
noncomputable def realMulNonneg (x y : V) : V :=
  {q ∈ (rationals : V) ;
    rationalLT q (rationalOfNat 0) ∨
    ∃ a ∈ x, ∃ b ∈ y, rationalLE (rationalOfNat 0) a ∧ rationalLE (rationalOfNat 0) b ∧
      q = rationalMul a b}

instance realMulNonneg.definable : ℒₛₑₜ-function₂[V] realMulNonneg := by
  have h : (fun z x y : V ↦ z = realMulNonneg x y) =
      fun z x y ↦ ∀ q, q ∈ z ↔ q ∈ (rationals : V) ∧
        (rationalLT q (rationalOfNat 0) ∨
          ∃ a ∈ x, ∃ b ∈ y, rationalLE (rationalOfNat 0) a ∧ rationalLE (rationalOfNat 0) b ∧
            q = rationalMul a b) := by
    funext z x y; exact propext (by simp only [mem_ext_iff, realMulNonneg, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = realMulNonneg x y)
  rw [h]; definability

lemma realMulNonneg_mem_reals {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V))
    (hx0 : realLE realZero x) (hy0 : realLE realZero y) :
    realMulNonneg x y ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩; let Y : RealSet V := ⟨y, hy⟩
  refine mem_reals_iff.mpr ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact ⟨(-1 : RatSet V).val, mem_sep_iff.mpr ⟨(-1 : RatSet V).mem,
      Or.inl (show (-1 : RatSet V) < 0 by linarith [zero_lt_one (α := RatSet V)])⟩⟩
  · obtain ⟨a, ha⟩ := X.exists_not_mem; obtain ⟨b, hb⟩ := Y.exists_not_mem
    have ha0 : 0 ≤ a := by
      by_contra hlt; exact ha (hx0.2.2 a.val (RealSet.mem_ofRat_iff.mpr (not_le.mp hlt)))
    have hb0 : 0 ≤ b := by
      by_contra hlt; exact hb (hy0.2.2 b.val (RealSet.mem_ofRat_iff.mpr (not_le.mp hlt)))
    intro hEq
    have hmem : (a * b).val ∈ realMulNonneg x y := hEq.symm ▸ (a * b).mem
    rcases (mem_sep_iff.mp hmem).2 with hneg | ⟨a', ha', b', hb', ha'0, hb'0, hmul⟩
    · exact not_lt_of_ge (mul_nonneg ha0 hb0) hneg
    · have h1 := X.lt_of_mem_of_not_mem (q := ⟨a', X.mem_rat ha'⟩) ha' ha
      have h2 := Y.lt_of_mem_of_not_mem (q := ⟨b', Y.mem_rat hb'⟩) hb' hb
      have h3 : a * b = ⟨a', X.mem_rat ha'⟩ * ⟨b', Y.mem_rat hb'⟩ := RatSet.ext hmul
      have h4 : (⟨a', X.mem_rat ha'⟩ : RatSet V) * ⟨b', Y.mem_rat hb'⟩ < a * b := by
        calc (⟨a', X.mem_rat ha'⟩ : RatSet V) * ⟨b', Y.mem_rat hb'⟩
            ≤ a * ⟨b', Y.mem_rat hb'⟩ := mul_le_mul_of_nonneg_right (le_of_lt h1) hb'0
          _ < a * b := mul_lt_mul_of_pos_left h2 (lt_of_le_of_lt ha'0 h1)
      exact ne_of_lt h4 h3.symm
  · intro q hq r hr hlt
    obtain ⟨hqQ, hqCase⟩ := mem_sep_iff.mp hq
    let Q : RatSet V := ⟨q, hqQ⟩; let R : RatSet V := ⟨r, hr⟩
    have hRQ : R < Q := hlt
    by_cases hR0 : R < 0
    · exact mem_sep_iff.mpr ⟨hr, Or.inl hR0⟩
    · have hRnn : 0 ≤ R := not_lt.mp hR0
      rcases hqCase with hQneg | ⟨a, ha, b, hb, ha0, hb0, hmul⟩
      · exact (not_lt_of_ge hRnn (lt_trans hRQ hQneg)).elim
      · let A : RatSet V := ⟨a, X.mem_rat ha⟩; let B : RatSet V := ⟨b, Y.mem_rat hb⟩
        have hQ : Q = A * B := RatSet.ext hmul
        have hQpos : 0 < Q := lt_of_le_of_lt hRnn hRQ
        have hBpos : 0 < B := by
          by_contra hB0
          have : B = 0 := le_antisymm (not_lt.mp hB0) hb0
          rw [this, mul_zero] at hQ; linarith
        have hRBlt : R / B < A := (div_lt_iff₀ hBpos).mpr (by rw [← hQ]; exact hRQ)
        exact mem_sep_iff.mpr ⟨hr, Or.inr ⟨(R / B).val, X.mem_of_lt ha hRBlt, b, hb,
          div_nonneg hRnn (le_of_lt hBpos), hb0,
          congrArg RatSet.val (by field_simp [ne_of_gt hBpos] : R = (R / B) * B)⟩⟩
  · intro q hq
    obtain ⟨hqQ, hqCase⟩ := mem_sep_iff.mp hq
    let Q : RatSet V := ⟨q, hqQ⟩
    rcases hqCase with hQneg | ⟨a, ha, b, hb, ha0, hb0, hmul⟩
    · obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between (show Q < 0 from hQneg)
      exact ⟨m.val, mem_sep_iff.mpr ⟨m.mem, Or.inl hm₂⟩, hm₁⟩
    · let A : RatSet V := ⟨a, X.mem_rat ha⟩; let B : RatSet V := ⟨b, Y.mem_rat hb⟩
      have ha0' : 0 ≤ A := ha0; have hb0' : 0 ≤ B := hb0
      have hQ : Q = A * B := RatSet.ext hmul
      obtain ⟨a', ha', haLt⟩ := X.exists_gt_mem (q := A) ha
      obtain ⟨b', hb', hbLt⟩ := Y.exists_gt_mem (q := B) hb
      have hlt : A * B < a' * b' := by
        calc A * B ≤ a' * B := mul_le_mul_of_nonneg_right (le_of_lt haLt) hb0'
          _ < a' * b' := mul_lt_mul_of_pos_left hbLt (lt_of_le_of_lt ha0' haLt)
      exact ⟨(a' * b').val, mem_sep_iff.mpr ⟨(a' * b').mem, Or.inr ⟨a'.val, ha', b'.val, hb',
        le_trans ha0' (le_of_lt haLt), le_trans hb0' (le_of_lt hbLt), rfl⟩⟩,
        show Q < a' * b' from hQ.symm ▸ hlt⟩

/-- Full multiplication on `reals` by sign cases. -/
noncomputable def realMul (x y : V) : V := by
  classical
  exact if realLE realZero x then
    if realLE realZero y then realMulNonneg x y else realNeg (realMulNonneg x (realNeg y))
  else
    if realLE realZero y then realNeg (realMulNonneg (realNeg x) y)
    else realMulNonneg (realNeg x) (realNeg y)

instance realMul.definable : ℒₛₑₜ-function₂[V] realMul := by
  have h : (fun z x y : V ↦ z = realMul x y) =
      fun z x y ↦
        (realLE realZero x ∧ realLE realZero y ∧ z = realMulNonneg x y) ∨
        (realLE realZero x ∧ ¬realLE realZero y ∧ z = realNeg (realMulNonneg x (realNeg y))) ∨
        (¬realLE realZero x ∧ realLE realZero y ∧ z = realNeg (realMulNonneg (realNeg x) y)) ∨
        (¬realLE realZero x ∧ ¬realLE realZero y ∧ z = realMulNonneg (realNeg x) (realNeg y)) := by
    funext z x y
    apply propext
    by_cases hx : realLE realZero x <;> by_cases hy : realLE realZero y <;>
      simp [realMul, hx, hy]
  change ℒₛₑₜ-relation₃[V] (fun z x y ↦ z = realMul x y)
  rw [h]; definability

/-- Absolute value on `reals` (for Dedekind cuts, `|x| = x ∪ (-x)`!). -/
noncomputable def realAbs (x : V) : V := x ∪ realNeg x

/-- Minimum of two Dedekind cuts (`min x y = x ∩ y`!). -/
noncomputable def realMin (x y : V) : V := x ∩ y

instance realAbs.definable : ℒₛₑₜ-function₁[V] realAbs := by unfold realAbs; definability

instance realMin.definable : ℒₛₑₜ-function₂[V] realMin := by unfold realMin; definability

/-- Multiplicative inverse of a positive Dedekind cut. -/
noncomputable def realInvPos (x : V) : V :=
  {q ∈ (rationals : V) ;
    rationalLE q (rationalOfNat 0) ∨
    ∃ r ∈ (rationals : V), rationalLT (rationalOfNat 0) r ∧ rationalLT q r ∧
      rationalInv r ∉ x}

instance realInvPos.definable : ℒₛₑₜ-function₁[V] realInvPos := by
  have h : (fun y x : V ↦ y = realInvPos x) =
      fun y x ↦ ∀ q, q ∈ y ↔ q ∈ (rationals : V) ∧
        (rationalLE q (rationalOfNat 0) ∨
          ∃ r ∈ (rationals : V), rationalLT (rationalOfNat 0) r ∧ rationalLT q r ∧
            rationalInv r ∉ x) := by
    funext y x; exact propext (by simp only [mem_ext_iff, realInvPos, mem_sep_iff])
  change ℒₛₑₜ-relation[V] (fun y x ↦ y = realInvPos x)
  rw [h]; definability

/-- Multiplicative inverse on `reals` (with `realInv realZero = realZero`). -/
noncomputable def realInv (x : V) : V := by
  classical
  exact if realLT realZero x then realInvPos x
  else if realLT x realZero then realNeg (realInvPos (realNeg x))
  else realZero

instance realInv.definable : ℒₛₑₜ-function₁[V] realInv := by
  have h : (fun y x : V ↦ y = realInv x) =
      fun y x ↦ (realLT realZero x ∧ y = realInvPos x) ∨
        (¬realLT realZero x ∧ realLT x realZero ∧ y = realNeg (realInvPos (realNeg x))) ∨
        (¬realLT realZero x ∧ ¬realLT x realZero ∧ y = realZero) := by
    funext y x
    apply propext
    by_cases h1 : realLT realZero x <;> by_cases h2 : realLT x realZero <;>
      simp [realInv, h1, h2]
  change ℒₛₑₜ-relation[V] (fun y x ↦ y = realInv x)
  rw [h]; definability

lemma realInvPos_mem_reals {x : V} (hx : x ∈ (reals : V)) (hxPos : realLT realZero x) :
    realInvPos x ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩
  obtain ⟨a₀, ha₀X, ha₀Not⟩ := RealSet.lt_iff.mp (show (0 : RealSet V) < X from hxPos)
  have ha₀nn : 0 ≤ a₀ := not_lt.mp fun h ↦ ha₀Not (RealSet.mem_ofRat_iff.mpr h)
  obtain ⟨a₁, ha₁X, ha₁gt⟩ := X.exists_gt_mem ha₀X
  have ha₁pos : 0 < a₁ := lt_of_le_of_lt ha₀nn ha₁gt
  refine mem_reals_iff.mpr ⟨sep_subset, ?_, ?_, ?_, ?_⟩
  · exact ⟨(0 : RatSet V).val, mem_sep_iff.mpr ⟨(0 : RatSet V).mem,
      Or.inl (le_refl (0 : RatSet V))⟩⟩
  · intro hEq
    have hmem : a₁⁻¹.val ∈ realInvPos x := hEq.symm ▸ a₁⁻¹.mem
    rcases (mem_sep_iff.mp hmem).2 with hle | ⟨r, hrQ, hrPos, hlt, hrNot⟩
    · exact not_lt_of_ge hle (inv_pos.mpr ha₁pos)
    · let R : RatSet V := ⟨r, hrQ⟩
      have hinvLt : R⁻¹ < a₁ := by
        rw [inv_lt_comm₀ hrPos ha₁pos]; exact hlt
      exact hrNot (X.mem_of_lt ha₁X hinvLt)
  · intro q hq r hr hlt
    obtain ⟨hqQ, hqCase⟩ := mem_sep_iff.mp hq
    let Q : RatSet V := ⟨q, hqQ⟩; let R : RatSet V := ⟨r, hr⟩
    have hRQ : R < Q := hlt
    rcases hqCase with hle | ⟨s, hsQ, hsPos, hqs, hsNot⟩
    · have hQ0 : Q ≤ 0 := hle
      exact mem_sep_iff.mpr ⟨hr, Or.inl (le_trans (le_of_lt hRQ) hQ0)⟩
    · have hQS : Q < ⟨s, hsQ⟩ := hqs
      exact mem_sep_iff.mpr ⟨hr, Or.inr ⟨s, hsQ, hsPos, lt_trans hRQ hQS, hsNot⟩⟩
  · intro q hq
    obtain ⟨hqQ, hqCase⟩ := mem_sep_iff.mp hq
    let Q : RatSet V := ⟨q, hqQ⟩
    rcases hqCase with hle | ⟨s, hsQ, hsPos, hqs, hsNot⟩
    · have hQ0 : Q ≤ 0 := hle
      obtain ⟨b, hbNot⟩ := X.exists_not_mem
      have hbPos : 0 < b := lt_trans ha₁pos (X.lt_of_mem_of_not_mem ha₁X hbNot)
      have hbInvPos : 0 < b⁻¹ := inv_pos.mpr hbPos
      obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between hbInvPos
      refine ⟨m.val, mem_sep_iff.mpr ⟨m.mem, Or.inr ⟨b⁻¹.val, b⁻¹.mem, hbInvPos, hm₂, ?_⟩⟩,
        lt_of_le_of_lt hQ0 hm₁⟩
      have hinv : rationalInv b⁻¹.val = b.val := congrArg RatSet.val (inv_inv b)
      rw [hinv]; exact hbNot
    · obtain ⟨m, hm₁, hm₂⟩ := RatSet.exists_between (q := Q) (r := ⟨s, hsQ⟩) hqs
      exact ⟨m.val, mem_sep_iff.mpr ⟨m.mem, Or.inr ⟨s, hsQ, hsPos, hm₂, hsNot⟩⟩, hm₁⟩

lemma realMul_mem_reals {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMul x y ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩; let Y : RealSet V := ⟨y, hy⟩
  by_cases hX : realLE realZero x <;> by_cases hY : realLE realZero y
  · simpa [realMul, hX, hY] using realMulNonneg_mem_reals hx hy hX hY
  · have hYn : realLE realZero (-Y).val :=
      neg_nonneg.mpr (le_of_lt (not_le.mp (show ¬ (0 ≤ Y) from hY)))
    simpa [realMul, hX, hY] using realNeg_mem_reals (realMulNonneg_mem_reals hx (-Y).mem hX hYn)
  · have hXn : realLE realZero (-X).val :=
      neg_nonneg.mpr (le_of_lt (not_le.mp (show ¬ (0 ≤ X) from hX)))
    simpa [realMul, hX, hY] using realNeg_mem_reals (realMulNonneg_mem_reals (-X).mem hy hXn hY)
  · have hXn : realLE realZero (-X).val :=
      neg_nonneg.mpr (le_of_lt (not_le.mp (show ¬ (0 ≤ X) from hX)))
    have hYn : realLE realZero (-Y).val :=
      neg_nonneg.mpr (le_of_lt (not_le.mp (show ¬ (0 ≤ Y) from hY)))
    simpa [realMul, hX, hY] using realMulNonneg_mem_reals (-X).mem (-Y).mem hXn hYn

lemma realInv_mem_reals {x : V} (hx : x ∈ (reals : V)) : realInv x ∈ (reals : V) := by
  let X : RealSet V := ⟨x, hx⟩
  by_cases h1 : realLT realZero x
  · simpa [realInv, h1] using realInvPos_mem_reals hx h1
  · by_cases h2 : realLT x realZero
    · simpa [realInv, h1, h2] using
        realNeg_mem_reals (realInvPos_mem_reals (-X).mem (neg_pos.mpr (show X < 0 from h2)))
    · have hzero : (realZero : V) ∈ (reals : V) := realZero_mem_reals
      simpa [realInv, h1, h2] using hzero

namespace RealSet

noncomputable instance : Mul (RealSet V) :=
  ⟨fun x y ↦ ⟨realMul x.val y.val, realMul_mem_reals x.mem y.mem⟩⟩
noncomputable instance : Inv (RealSet V) :=
  ⟨fun x ↦ ⟨realInv x.val, realInv_mem_reals x.mem⟩⟩

@[simp] lemma mul_val (x y : RealSet V) : (x * y).val = realMul x.val y.val := rfl
@[simp] lemma inv_val (x : RealSet V) : x⁻¹.val = realInv x.val := rfl

private lemma realMul_of_nn_nn {x y : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    realMul x.val y.val = realMulNonneg x.val y.val := by
  have hx' : realLE realZero x.val := hx; have hy' : realLE realZero y.val := hy
  simp [realMul, hx', hy']

private lemma realMul_of_nn_neg {x y : RealSet V} (hx : 0 ≤ x) (hy : ¬ (0 ≤ y)) :
    realMul x.val y.val = realNeg (realMulNonneg x.val (realNeg y.val)) := by
  have hx' : realLE realZero x.val := hx; have hy' : ¬ realLE realZero y.val := hy
  simp [realMul, hx', hy']

private lemma realMul_of_neg_nn {x y : RealSet V} (hx : ¬ (0 ≤ x)) (hy : 0 ≤ y) :
    realMul x.val y.val = realNeg (realMulNonneg (realNeg x.val) y.val) := by
  have hx' : ¬ realLE realZero x.val := hx; have hy' : realLE realZero y.val := hy
  simp [realMul, hx', hy']

private lemma realMul_of_neg_neg {x y : RealSet V} (hx : ¬ (0 ≤ x)) (hy : ¬ (0 ≤ y)) :
    realMul x.val y.val = realMulNonneg (realNeg x.val) (realNeg y.val) := by
  have hx' : ¬ realLE realZero x.val := hx; have hy' : ¬ realLE realZero y.val := hy
  simp [realMul, hx', hy']

private lemma mem_mul_of_nonneg_iff {x y : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) {q : RatSet V} :
    q.val ∈ (x * y).val ↔
      q < 0 ∨ ∃ a b : RatSet V, a.val ∈ x.val ∧ b.val ∈ y.val ∧ 0 ≤ a ∧ 0 ≤ b ∧ q = a * b := by
  have heq : (x * y).val = realMulNonneg x.val y.val := realMul_of_nn_nn hx hy
  rw [heq, realMulNonneg, mem_sep_iff]
  simp only [q.mem, true_and]
  constructor
  · rintro (h | ⟨a, ha, b, hb, ha0, hb0, hmul⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨a, x.mem_rat ha⟩, ⟨b, y.mem_rat hb⟩, ha, hb, ha0, hb0, RatSet.ext hmul⟩
  · rintro (h | ⟨a, b, ha, hb, ha0, hb0, hmul⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a.val, ha, b.val, hb, ha0, hb0, congrArg RatSet.val hmul⟩

private lemma mul_zero_of_nonneg {x : RealSet V} (hx : 0 ≤ x) : x * 0 = 0 := ext_rat fun q ↦ by
  rw [mem_mul_of_nonneg_iff hx (le_refl 0), zero_eq_ofRat, mem_ofRat_iff]
  refine ⟨fun h ↦ ?_, Or.inl⟩
  rcases h with hneg | ⟨a, b, _, hb, _, hb0, rfl⟩
  · exact hneg
  · exact (not_lt_of_ge hb0 (mem_ofRat_iff.mp hb)).elim

private lemma mul_comm_of_nonneg {x y : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = y * x :=
  ext_rat fun q ↦ by
    rw [mem_mul_of_nonneg_iff hx hy, mem_mul_of_nonneg_iff hy hx]
    constructor <;> rintro (h | ⟨a, b, ha, hb, ha0, hb0, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hb0, ha0, by ring⟩
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hb0, ha0, by ring⟩

private lemma mul_nonneg_real {x y : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y :=
  le_iff.mpr fun _ hq ↦ (mem_mul_of_nonneg_iff hx hy).mpr (Or.inl (mem_ofRat_iff.mp hq))

private lemma mul_pos_of_pos {x y : RealSet V} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨a₀, ha₀x, ha₀0⟩ := lt_iff.mp hx
  obtain ⟨b₀, hb₀y, hb₀0⟩ := lt_iff.mp hy
  obtain ⟨a, ha, haGt⟩ := x.exists_gt_mem ha₀x
  obtain ⟨b, hb, hbGt⟩ := y.exists_gt_mem hb₀y
  have haPos : 0 < a := lt_of_le_of_lt (not_lt.mp fun h ↦ ha₀0 (mem_ofRat_iff.mpr h)) haGt
  have hbPos : 0 < b := lt_of_le_of_lt (not_lt.mp fun h ↦ hb₀0 (mem_ofRat_iff.mpr h)) hbGt
  refine lt_iff.mpr ⟨a * b, (mem_mul_of_nonneg_iff (le_of_lt hx) (le_of_lt hy)).mpr
    (Or.inr ⟨a, b, ha, hb, le_of_lt haPos, le_of_lt hbPos, rfl⟩), ?_⟩
  rw [zero_eq_ofRat, mem_ofRat_iff]
  exact not_lt.mpr (le_of_lt (mul_pos haPos hbPos))

private lemma mul_neg_right (x y : RealSet V) : x * (-y) = -(x * y) := by
  by_cases hy0 : y = 0
  · subst hy0; rw [neg_zero]
    by_cases hx : 0 ≤ x
    · rw [mul_zero_of_nonneg hx, neg_zero]
    · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
      have h1 : x * 0 = -((-x) * 0) := RealSet.ext
        (by rw [mul_val, neg_val, mul_val, realMul_of_neg_nn hx (le_refl 0),
          realMul_of_nn_nn hxn (le_refl 0), neg_val])
      rw [h1, mul_zero_of_nonneg hxn, neg_zero, neg_zero]
  · have hnn_y : realNeg (realNeg y.val) = y.val := congrArg RealSet.val (neg_neg y)
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · have hyn : ¬ (0 ≤ -y) := fun h ↦ hy0 (le_antisymm (neg_nonneg.mp h) hy)
      exact RealSet.ext (by
        rw [mul_val, realMul_of_nn_neg hx hyn, neg_val (x * y), mul_val, realMul_of_nn_nn hx hy,
          neg_val, hnn_y])
    · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
      apply RealSet.ext
      rw [mul_val, realMul_of_nn_nn hx hyn, neg_val (x * y), mul_val, realMul_of_nn_neg hx hy,
        neg_val]
      have hnn := realMulNonneg_mem_reals x.mem (-y).mem hx hyn
      exact congrArg RealSet.val (neg_neg (⟨realMulNonneg x.val (-y).val, hnn⟩ : RealSet V)).symm
    · have hyn : ¬ (0 ≤ -y) := fun h ↦ hy0 (le_antisymm (neg_nonneg.mp h) hy)
      have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
      apply RealSet.ext
      rw [mul_val, realMul_of_neg_neg hx hyn, neg_val (x * y), mul_val, realMul_of_neg_nn hx hy,
        neg_val, hnn_y]
      have hnn := realMulNonneg_mem_reals (-x).mem y.mem hxn hy
      exact congrArg RealSet.val (neg_neg (⟨realMulNonneg (-x).val y.val, hnn⟩ : RealSet V)).symm
    · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
      exact RealSet.ext (by
        rw [mul_val, realMul_of_neg_nn hx hyn, neg_val (x * y), mul_val, realMul_of_neg_neg hx hy,
          neg_val])

private lemma mul_comm_real (x y : RealSet V) : x * y = y * x := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · exact mul_comm_of_nonneg hx hy
  · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have hL : (-y) * x = -(y * x) := by
      apply RealSet.ext
      rw [mul_val, realMul_of_nn_nn hyn hx, neg_val (y * x), mul_val, realMul_of_neg_nn hy hx,
        neg_val]
      have hnn := realMulNonneg_mem_reals (-y).mem x.mem hyn hx
      exact congrArg RealSet.val (neg_neg (⟨realMulNonneg (-y).val x.val, hnn⟩ : RealSet V)).symm
    have h1 : x * (-y) = (-y) * x := mul_comm_of_nonneg hx hyn
    rw [mul_neg_right, hL] at h1
    exact neg_inj.mp h1
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have h1 : x * y = -((-x) * y) := RealSet.ext
      (by rw [mul_val, realMul_of_neg_nn hx hy, neg_val, mul_val, realMul_of_nn_nn hxn hy, neg_val])
    rw [h1, mul_comm_of_nonneg hxn hy, mul_neg_right, neg_neg]
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have h1 : x * y = (-x) * (-y) := RealSet.ext (by
      rw [mul_val, realMul_of_neg_neg hx hy, mul_val, realMul_of_nn_nn hxn hyn, neg_val, neg_val])
    have h2 : y * x = (-y) * (-x) := RealSet.ext (by
      rw [mul_val, realMul_of_neg_neg hy hx, mul_val, realMul_of_nn_nn hyn hxn, neg_val, neg_val])
    rw [h1, h2, mul_comm_of_nonneg hxn hyn]

private lemma mul_neg_left (x y : RealSet V) : (-x) * y = -(x * y) := by
  rw [mul_comm_real, mul_neg_right, mul_comm_real]

private lemma one_mul_of_nonneg {x : RealSet V} (hx : 0 ≤ x) : 1 * x = x := ext_rat fun q ↦ by
  have h01 : (0 : RealSet V) ≤ 1 := ofRat_le_iff.mpr (le_of_lt zero_lt_one)
  rw [mem_mul_of_nonneg_iff h01 hx]
  constructor
  · rintro (hneg | ⟨a, b, ha, hb, ha0, hb0, rfl⟩)
    · exact hx.2.2 q.val (mem_ofRat_iff.mpr hneg)
    · have ha1 : a < 1 := mem_ofRat_iff.mp ha
      rcases eq_or_lt_of_le hb0 with rfl | hbPos
      · rw [mul_zero]; exact hb
      · exact x.mem_of_lt hb (mul_lt_of_lt_one_left hbPos ha1)
  · intro hq
    by_cases hq0 : q < 0
    · exact Or.inl hq0
    · have hqnn : 0 ≤ q := not_lt.mp hq0
      obtain ⟨b, hb, hlt⟩ := x.exists_gt_mem hq
      have hbPos : 0 < b := lt_of_le_of_lt hqnn hlt
      exact Or.inr ⟨q / b, b,
        mem_ofRat_iff (q := 1).mpr ((div_lt_iff₀ hbPos).mpr (by simpa using hlt)), hb,
        div_nonneg hqnn (le_of_lt hbPos), le_of_lt hbPos,
        by field_simp [ne_of_gt hbPos]⟩

private lemma one_mul_real (x : RealSet V) : 1 * x = x := by
  by_cases hx : 0 ≤ x
  · exact one_mul_of_nonneg hx
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have := one_mul_of_nonneg hxn
    rw [mul_neg_right] at this
    exact neg_inj.mp this

private lemma mul_assoc_of_nonneg {x y z : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (x * y) * z = x * (y * z) := ext_rat fun q ↦ by
  have hxy : 0 ≤ x * y := mul_nonneg_real hx hy
  have hyz : 0 ≤ y * z := mul_nonneg_real hy hz
  rw [mem_mul_of_nonneg_iff hxy hz, mem_mul_of_nonneg_iff hx hyz]
  constructor
  · rintro (hneg | ⟨ab, c, hab, hc, hab0, hc0, rfl⟩)
    · exact Or.inl hneg
    · rcases (mem_mul_of_nonneg_iff hx hy).mp hab with hneg | ⟨a, b, ha, hb, ha0, hb0, rfl⟩
      · exact (not_lt_of_ge hab0 hneg).elim
      · refine Or.inr ⟨a, b * c, ha, (mem_mul_of_nonneg_iff hy hz).mpr
          (Or.inr ⟨b, c, hb, hc, hb0, hc0, rfl⟩), ha0, mul_nonneg hb0 hc0, by ring⟩
  · rintro (hneg | ⟨a, bc, ha, hbc, ha0, hbc0, rfl⟩)
    · exact Or.inl hneg
    · rcases (mem_mul_of_nonneg_iff hy hz).mp hbc with hneg | ⟨b, c, hb, hc, hb0, hc0, rfl⟩
      · exact (not_lt_of_ge hbc0 hneg).elim
      · refine Or.inr ⟨a * b, c, (mem_mul_of_nonneg_iff hx hy).mpr
          (Or.inr ⟨a, b, ha, hb, ha0, hb0, rfl⟩), hc, mul_nonneg ha0 hb0, hc0, by ring⟩

private lemma mul_assoc_real (x y z : RealSet V) : (x * y) * z = x * (y * z) := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · exact mul_assoc_of_nonneg hx hy hz
  · have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    have h := mul_assoc_of_nonneg hx hy hzn
    simp only [mul_neg_right] at h; exact neg_inj.mp h
  · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have h := mul_assoc_of_nonneg hx hyn hz
    simp only [mul_neg_right, mul_neg_left] at h; exact neg_inj.mp h
  · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    have h := mul_assoc_of_nonneg hx hyn hzn
    simpa only [mul_neg_right, mul_neg_left, neg_neg] using h
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have h := mul_assoc_of_nonneg hxn hy hz
    simp only [mul_neg_left] at h; exact neg_inj.mp h
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    have h := mul_assoc_of_nonneg hxn hy hzn
    simpa only [mul_neg_right, mul_neg_left, neg_neg] using h
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have h := mul_assoc_of_nonneg hxn hyn hz
    simpa only [mul_neg_right, mul_neg_left, neg_neg] using h
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    have h := mul_assoc_of_nonneg hxn hyn hzn
    simp only [mul_neg_right, mul_neg_left, neg_neg] at h; exact neg_inj.mp h

private lemma left_distrib_of_nonneg {x y z : RealSet V} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * (y + z) = x * y + x * z := by
  rcases eq_or_lt_of_le hx with rfl | hxPos
  · rw [mul_comm_real 0 (y + z), mul_comm_real 0 y, mul_comm_real 0 z,
      mul_zero_of_nonneg (add_nonneg hy hz), mul_zero_of_nonneg hy, mul_zero_of_nonneg hz, add_zero]
  rcases eq_or_lt_of_le hy with rfl | hyPos
  · rw [zero_add, mul_zero_of_nonneg hx, zero_add]
  rcases eq_or_lt_of_le hz with rfl | hzPos
  · rw [add_zero, mul_zero_of_nonneg hx, add_zero]
  have hyz : 0 ≤ y + z := add_nonneg hy hz
  have h0xy : (0 : RatSet V).val ∈ (x * y).val := by
    obtain ⟨q, hq, hq0⟩ := lt_iff.mp (mul_pos_of_pos hxPos hyPos)
    have hqnn : 0 ≤ q := not_lt.mp (by simpa [zero_eq_ofRat] using hq0)
    rcases eq_or_lt_of_le hqnn with rfl | hqPos
    · exact hq
    · exact (x * y).mem_of_lt hq hqPos
  have h0xz : (0 : RatSet V).val ∈ (x * z).val := by
    obtain ⟨q, hq, hq0⟩ := lt_iff.mp (mul_pos_of_pos hxPos hzPos)
    have hqnn : 0 ≤ q := not_lt.mp (by simpa [zero_eq_ofRat] using hq0)
    rcases eq_or_lt_of_le hqnn with rfl | hqPos
    · exact hq
    · exact (x * z).mem_of_lt hq hqPos
  have h0y : (0 : RatSet V).val ∈ y.val := by
    obtain ⟨q, hq, hq0⟩ := lt_iff.mp hyPos
    rcases eq_or_lt_of_le (not_lt.mp (by simpa [zero_eq_ofRat] using hq0)) with rfl | hqPos
    · exact hq
    · exact y.mem_of_lt hq hqPos
  have h0z : (0 : RatSet V).val ∈ z.val := by
    obtain ⟨q, hq, hq0⟩ := lt_iff.mp hzPos
    rcases eq_or_lt_of_le (not_lt.mp (by simpa [zero_eq_ofRat] using hq0)) with rfl | hqPos
    · exact hq
    · exact z.mem_of_lt hq hqPos
  have h2 : (0 : RatSet V) < 2 := by linarith [zero_lt_one (α := RatSet V)]
  refine ext_rat fun q ↦ ?_
  rw [mem_mul_of_nonneg_iff hx hyz, mem_add_iff]
  constructor
  · rintro (hneg | ⟨a, bc, ha, hbc, ha0, hbc0, rfl⟩)
    · have hq2 : q / 2 < 0 := (div_lt_iff₀ h2).mpr (by linarith)
      exact ⟨q / 2, q / 2, (mem_mul_of_nonneg_iff hx hy).mpr (Or.inl hq2),
        (mem_mul_of_nonneg_iff hx hz).mpr (Or.inl hq2), by field_simp [ne_of_gt h2]; ring⟩
    · rcases eq_or_lt_of_le ha0 with rfl | haPos
      · exact ⟨0, 0, h0xy, h0xz, by ring⟩
      · obtain ⟨b, c, hb, hc, rfl⟩ := mem_add_iff.mp hbc
        have h1 : (a * b).val ∈ (x * y).val := by
          by_cases hb0 : 0 ≤ b
          · exact (mem_mul_of_nonneg_iff hx hy).mpr (Or.inr ⟨a, b, ha, hb, ha0, hb0, rfl⟩)
          · exact (mem_mul_of_nonneg_iff hx hy).mpr
              (Or.inl (mul_neg_of_pos_of_neg haPos (not_le.mp hb0)))
        have h2' : (a * c).val ∈ (x * z).val := by
          by_cases hc0 : 0 ≤ c
          · exact (mem_mul_of_nonneg_iff hx hz).mpr (Or.inr ⟨a, c, ha, hc, ha0, hc0, rfl⟩)
          · exact (mem_mul_of_nonneg_iff hx hz).mpr
              (Or.inl (mul_neg_of_pos_of_neg haPos (not_le.mp hc0)))
        exact ⟨a * b, a * c, h1, h2', by ring⟩
  · rintro ⟨u, v, hu, hv, rfl⟩
    by_cases huv : u + v < 0
    · exact Or.inl huv
    · rcases (mem_mul_of_nonneg_iff hx hy).mp hu with huNeg | ⟨a₁, b, ha₁, hb, ha₁0, hb0, rfl⟩
      · rcases (mem_mul_of_nonneg_iff hx hz).mp hv with hvNeg | ⟨a₂, c, ha₂, hc, ha₂0, hc0, rfl⟩
        · linarith
        · have hcYZ : c.val ∈ (y + z).val := mem_add_iff.mpr ⟨0, c, h0y, hc, by ring⟩
          have hvMem : (a₂ * c).val ∈ (x * (y + z)).val :=
            (mem_mul_of_nonneg_iff hx hyz).mpr (Or.inr ⟨a₂, c, ha₂, hcYZ, ha₂0, hc0, rfl⟩)
          exact (mem_mul_of_nonneg_iff hx hyz).mp
            ((x * (y + z)).mem_of_lt hvMem (by linarith))
      · rcases (mem_mul_of_nonneg_iff hx hz).mp hv with hvNeg | ⟨a₂, c, ha₂, hc, ha₂0, hc0, rfl⟩
        · have hbYZ : b.val ∈ (y + z).val := mem_add_iff.mpr ⟨b, 0, hb, h0z, by ring⟩
          have huMem : (a₁ * b).val ∈ (x * (y + z)).val :=
            (mem_mul_of_nonneg_iff hx hyz).mpr (Or.inr ⟨a₁, b, ha₁, hbYZ, ha₁0, hb0, rfl⟩)
          exact (mem_mul_of_nonneg_iff hx hyz).mp
            ((x * (y + z)).mem_of_lt huMem (by linarith))
        · let a := max a₁ a₂
          have ha : a.val ∈ x.val := by
            rcases le_total a₁ a₂ with hle | hle
            · simpa [a, max_eq_right hle] using ha₂
            · simpa [a, max_eq_left hle] using ha₁
          have ha0 : 0 ≤ a := le_trans ha₁0 (le_max_left a₁ a₂)
          have hbc : (b + c).val ∈ (y + z).val := mem_add_iff.mpr ⟨b, c, hb, hc, rfl⟩
          have hle : a₁ * b + a₂ * c ≤ a * (b + c) := by
            have h1 : a₁ * b ≤ a * b := mul_le_mul_of_nonneg_right (le_max_left a₁ a₂) hb0
            have h2' : a₂ * c ≤ a * c := mul_le_mul_of_nonneg_right (le_max_right a₁ a₂) hc0
            linarith
          have hprod : (a * (b + c)).val ∈ (x * (y + z)).val :=
            (mem_mul_of_nonneg_iff hx hyz).mpr
              (Or.inr ⟨a, b + c, ha, hbc, ha0, add_nonneg hb0 hc0, rfl⟩)
          rcases eq_or_lt_of_le hle with hEq | hlt
          · exact (mem_mul_of_nonneg_iff hx hyz).mp (hEq ▸ hprod)
          · exact (mem_mul_of_nonneg_iff hx hyz).mp ((x * (y + z)).mem_of_lt hprod hlt)

private lemma left_distrib_of_nonneg_left {x : RealSet V} (hx : 0 ≤ x) (y z : RealSet V) :
    x * (y + z) = x * y + x * z := by
  by_cases hy : 0 ≤ y <;> by_cases hz : 0 ≤ z
  · exact left_distrib_of_nonneg hx hy hz
  · have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    by_cases hyz : 0 ≤ y + z
    · have h := left_distrib_of_nonneg hx hyz hzn
      rw [add_assoc, add_neg_cancel, add_zero, mul_neg_right] at h
      exact eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using h.symm)
    · have hyzn : 0 ≤ -(y + z) := neg_nonneg.mpr (le_of_lt (not_le.mp hyz))
      have h := left_distrib_of_nonneg hx hy hyzn
      have hsum : y + -(y + z) = -z := by abel
      rw [hsum, mul_neg_right, mul_neg_right] at h
      have h' : x * (y + z) + -(x * z) = x * y := by
        calc x * (y + z) + -(x * z) = x * (y + z) + (x * y + -(x * (y + z))) := by rw [h]
          _ = x * y := by abel
      calc x * (y + z) = (x * (y + z) + -(x * z)) + x * z := by abel
        _ = x * y + x * z := by rw [h']
  · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    rw [add_comm y z, add_comm (x * y) (x * z)]
    by_cases hzy : 0 ≤ z + y
    · have h := left_distrib_of_nonneg hx hzy hyn
      rw [add_assoc, add_neg_cancel, add_zero, mul_neg_right] at h
      exact eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using h.symm)
    · have hzyn : 0 ≤ -(z + y) := neg_nonneg.mpr (le_of_lt (not_le.mp hzy))
      have h := left_distrib_of_nonneg hx hz hzyn
      have hsum : z + -(z + y) = -y := by abel
      rw [hsum, mul_neg_right, mul_neg_right] at h
      have h' : x * (z + y) + -(x * y) = x * z := by
        calc x * (z + y) + -(x * y) = x * (z + y) + (x * z + -(x * (z + y))) := by rw [h]
          _ = x * z := by abel
      calc x * (z + y) = (x * (z + y) + -(x * y)) + x * y := by abel
        _ = x * z + x * y := by rw [h']
  · have hyn : 0 ≤ -y := neg_nonneg.mpr (le_of_lt (not_le.mp hy))
    have hzn : 0 ≤ -z := neg_nonneg.mpr (le_of_lt (not_le.mp hz))
    have h := left_distrib_of_nonneg hx hyn hzn
    have hsum : -y + -z = -(y + z) := by abel
    rw [hsum, mul_neg_right, mul_neg_right, mul_neg_right, ← neg_add] at h
    exact neg_inj.mp h

private lemma left_distrib_real (x y z : RealSet V) : x * (y + z) = x * y + x * z := by
  by_cases hx : 0 ≤ x
  · exact left_distrib_of_nonneg_left hx y z
  · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
    have h := left_distrib_of_nonneg_left hxn y z
    rw [mul_neg_left, mul_neg_left, mul_neg_left, ← neg_add] at h
    exact neg_inj.mp h

private lemma mem_inv_of_pos_iff {x : RealSet V} (hx : 0 < x) {q : RatSet V} :
    q.val ∈ x⁻¹.val ↔ q ≤ 0 ∨ ∃ r : RatSet V, 0 < r ∧ q < r ∧ r⁻¹.val ∉ x.val := by
  have hx' : realLT realZero x.val := hx
  have heq : x⁻¹.val = realInvPos x.val := by
    change realInv x.val = realInvPos x.val; simp [realInv, hx']
  rw [heq, realInvPos, mem_sep_iff]
  simp only [q.mem, true_and]
  constructor
  · rintro (h | ⟨r, hrQ, hrPos, hqr, hrNot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, hrQ⟩, hrPos, hqr, hrNot⟩
  · rintro (h | ⟨r, hrPos, hqr, hrNot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r.val, r.mem, hrPos, hqr, hrNot⟩

private lemma inv_pos_of_pos {x : RealSet V} (hx : 0 < x) : 0 < x⁻¹ := by
  refine lt_iff.mpr ⟨0, (mem_inv_of_pos_iff hx).mpr (Or.inl (le_refl 0)), ?_⟩
  rw [zero_eq_ofRat, mem_ofRat_iff]; exact lt_irrefl 0

private lemma mul_inv_cancel_of_pos {x : RealSet V} (hx : 0 < x) : x * x⁻¹ = 1 := by
  have hinvPos : 0 < x⁻¹ := inv_pos_of_pos hx
  have hx0 : 0 ≤ x := le_of_lt hx
  have hinv0 : 0 ≤ x⁻¹ := le_of_lt hinvPos
  have h0prod : (0 : RatSet V).val ∈ (x * x⁻¹).val := by
    obtain ⟨q, hq, hq0⟩ := lt_iff.mp (mul_pos_of_pos hx hinvPos)
    rcases eq_or_lt_of_le (not_lt.mp (by simpa [zero_eq_ofRat] using hq0)) with rfl | hqPos
    · exact hq
    · exact (x * x⁻¹).mem_of_lt hq hqPos
  refine ext_rat fun q ↦ ?_
  rw [mem_mul_of_nonneg_iff hx0 hinv0, one_eq_ofRat, mem_ofRat_iff]
  constructor
  · rintro (hneg | ⟨a, b, ha, hb, ha0, hb0, rfl⟩)
    · exact lt_trans hneg zero_lt_one
    · rcases eq_or_lt_of_le hb0 with rfl | hbPos
      · rw [mul_zero]; exact zero_lt_one
      · rcases (mem_inv_of_pos_iff hx).mp hb with hle | ⟨r, hrPos, hbr, hrNot⟩
        · exact (not_lt_of_ge hle hbPos).elim
        · have har : a < r⁻¹ := x.lt_of_mem_of_not_mem ha hrNot
          have h1 : a * b ≤ a * r := mul_le_mul_of_nonneg_left (le_of_lt hbr) ha0
          have h2 : a * r < r⁻¹ * r := mul_lt_mul_of_pos_right har hrPos
          rw [inv_mul_cancel₀ (ne_of_gt hrPos)] at h2
          exact lt_of_le_of_lt h1 h2
  · intro hq1
    by_cases hqNeg : q < 0
    · exact Or.inl hqNeg
    · rcases eq_or_lt_of_le (not_lt.mp hqNeg) with rfl | hqPos
      · exact (mem_mul_of_nonneg_iff hx0 hinv0).mp h0prod
      · obtain ⟨a₀, ha₀x, ha₀0⟩ := lt_iff.mp hx
        obtain ⟨a₁, ha₁x, ha₁gt⟩ := x.exists_gt_mem ha₀x
        have ha₁Pos : 0 < a₁ :=
          lt_of_le_of_lt (not_lt.mp fun h ↦ ha₀0 (mem_ofRat_iff.mpr h)) ha₁gt
        have h2 : (0 : RatSet V) < 2 := by linarith [zero_lt_one (α := RatSet V)]
        have ha1Half : 0 < a₁ / 2 := div_pos ha₁Pos h2
        have hqInvGt : 1 < q⁻¹ := (one_lt_inv₀ hqPos).mpr hq1
        let ε : RatSet V := min (a₁ / 2) ((a₁ / 2) * (q⁻¹ - 1))
        have hεPos : 0 < ε := lt_min ha1Half (mul_pos ha1Half (sub_pos.mpr hqInvGt))
        obtain ⟨a, c, ha, hc, hca⟩ := x.exists_rat_gap hεPos
        have ha1c : a₁ < c := x.lt_of_mem_of_not_mem ha₁x hc
        have hε1 : ε ≤ a₁ / 2 := min_le_left _ _
        have hε2 : ε ≤ (a₁ / 2) * (q⁻¹ - 1) := min_le_right _ _
        have haGt : a₁ / 2 < a := by
          have hhalf : a₁ / 2 + a₁ / 2 = a₁ := by field_simp [ne_of_gt h2]; ring
          linarith
        have haPos : 0 < a := lt_trans ha1Half haGt
        have hcPos : 0 < c := lt_trans ha₁Pos ha1c
        have hcaLt : c < a * q⁻¹ := by
          have hmul : (a₁ / 2) * (q⁻¹ - 1) < a * (q⁻¹ - 1) :=
            mul_lt_mul_of_pos_right haGt (sub_pos.mpr hqInvGt)
          have : a + a * (q⁻¹ - 1) = a * q⁻¹ := by ring
          linarith
        have hqaLt : q / a < c⁻¹ := by
          have h1 : q * c < a := by
            have := mul_lt_mul_of_pos_right hcaLt hqPos
            rw [mul_assoc, inv_mul_cancel₀ (ne_of_gt hqPos), mul_one, mul_comm] at this
            exact this
          have h2' : (q / a) * c < 1 := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ haPos, one_mul]; exact h1
          have h3 := mul_lt_mul_of_pos_right h2' (inv_pos.mpr hcPos)
          rwa [mul_assoc, mul_inv_cancel₀ (ne_of_gt hcPos), mul_one, one_mul] at h3
        obtain ⟨b, hb1, hb2⟩ := RatSet.exists_between hqaLt
        have hbPos : 0 < b := lt_trans (div_pos hqPos haPos) hb1
        have hbInv : b.val ∈ x⁻¹.val := (mem_inv_of_pos_iff hx).mpr
          (Or.inr ⟨c⁻¹, inv_pos.mpr hcPos, hb2, by
            have hinv : rationalInv c⁻¹.val = c.val := congrArg RatSet.val (inv_inv c)
            change rationalInv c⁻¹.val ∉ x.val; rw [hinv]; exact hc⟩)
        have habMem : (a * b).val ∈ (x * x⁻¹).val :=
          (mem_mul_of_nonneg_iff hx0 hinv0).mpr
            (Or.inr ⟨a, b, ha, hbInv, le_of_lt haPos, le_of_lt hbPos, rfl⟩)
        have hqLt : q < a * b := by
          have := mul_lt_mul_of_pos_left hb1 haPos
          rwa [mul_div_cancel₀ q (ne_of_gt haPos)] at this
        exact (mem_mul_of_nonneg_iff hx0 hinv0).mp ((x * x⁻¹).mem_of_lt habMem hqLt)

private lemma inv_neg_of_neg {x : RealSet V} (hx : x < 0) : x⁻¹ = -((-x)⁻¹) := by
  have hxNot : ¬ realLT realZero x.val := not_lt_of_gt hx
  have hx' : realLT x.val realZero := hx
  have hnxPos : realLT realZero (realNeg x.val) := neg_pos.mpr hx
  apply RealSet.ext
  change realInv x.val = realNeg (realInv (realNeg x.val))
  simp [realInv, hxNot, hx', hnxPos]

private lemma mul_inv_cancel_real (x : RealSet V) (hx : x ≠ 0) : x * x⁻¹ = 1 := by
  rcases lt_trichotomy 0 x with hPos | rfl | hNeg
  · exact mul_inv_cancel_of_pos hPos
  · exact (hx rfl).elim
  · rw [inv_neg_of_neg hNeg, mul_neg_right, ← mul_neg_left]
    exact mul_inv_cancel_of_pos (neg_pos.mpr hNeg)

noncomputable instance : Field (RealSet V) where
  left_distrib x y z := by exact left_distrib_real x y z
  right_distrib x y z := by
    rw [mul_comm_real, left_distrib_real, mul_comm_real, mul_comm_real z y]
  zero_mul x := by
    rw [mul_comm_real]
    by_cases hx : 0 ≤ x
    · exact mul_zero_of_nonneg hx
    · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
      have h := mul_zero_of_nonneg hxn
      rw [mul_neg_left] at h; exact neg_eq_zero.mp h
  mul_zero x := by
    by_cases hx : 0 ≤ x
    · exact mul_zero_of_nonneg hx
    · have hxn : 0 ≤ -x := neg_nonneg.mpr (le_of_lt (not_le.mp hx))
      have h := mul_zero_of_nonneg hxn
      rw [mul_neg_left] at h; exact neg_eq_zero.mp h
  mul_assoc x y z := by exact mul_assoc_real x y z
  one_mul x := by exact one_mul_real x
  mul_one x := by rw [mul_comm_real, one_mul_real]
  mul_comm x y := by exact mul_comm_real x y
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    have h01 : (0 : RealSet V) < 1 := ofRat_lt_iff.mpr zero_lt_one
    exact ne_of_lt h01 h⟩
  mul_inv_cancel x hx := by exact mul_inv_cancel_real x hx
  inv_zero := by
    apply RealSet.ext; change realInv realZero = realZero
    have hnot : ¬ realLT (realZero : V) realZero := lt_irrefl (0 : RealSet V)
    simp [realInv, hnot]
  nnqsmul := _
  qsmul := _

noncomputable instance : IsStrictOrderedRing (RealSet V) where
  add_le_add_left _ _ h z := by
    rw [add_comm _ z, add_comm _ z]; exact add_le_add_left_real h z
  le_of_add_le_add_left x _ _ h := by
    have h' := add_le_add_left_real h (-x)
    simpa using h'
  zero_le_one := ofRat_le_iff.mpr (le_of_lt zero_lt_one)
  exists_pair_ne := ⟨0, 1, _root_.zero_ne_one⟩
  mul_lt_mul_of_pos_left x hx y z hyz := by
    have hsub : 0 < z - y := sub_pos.mpr hyz
    have hprod : 0 < x * (z - y) := mul_pos_of_pos hx hsub
    rw [mul_sub] at hprod
    exact sub_pos.mp hprod
  mul_lt_mul_of_pos_right x hx y z hyz := by
    rw [mul_comm y x, mul_comm z x]
    have hsub : 0 < z - y := sub_pos.mpr hyz
    have hprod : 0 < x * (z - y) := mul_pos_of_pos hx hsub
    rw [mul_sub] at hprod
    exact sub_pos.mp hprod

/-! ### Homomorphism `ofRat`, `realAbs`, `realMin`, and `realHalf` -/

lemma ofRat_mul (q r : RatSet V) : ofRat (q * r) = ofRat q * ofRat r := by
  have hnn : ∀ {a b : RatSet V}, 0 ≤ a → 0 ≤ b → ofRat (a * b) = ofRat a * ofRat b := by
    intro a b ha hb
    refine ext_rat fun s ↦ ?_
    rw [mem_ofRat_iff, mem_mul_of_nonneg_iff (ofRat_le_iff.mpr ha) (ofRat_le_iff.mpr hb)]
    constructor
    · intro hs
      by_cases hsNeg : s < 0
      · exact Or.inl hsNeg
      · have hs0 : 0 ≤ s := not_lt.mp hsNeg
        have habPos : 0 < a * b := lt_of_le_of_lt hs0 hs
        have haPos : 0 < a := by
          rcases eq_or_lt_of_le ha with rfl | h
          · rw [zero_mul] at habPos; exact (lt_irrefl 0 habPos).elim
          · exact h
        have hbPos : 0 < b := by
          rcases eq_or_lt_of_le hb with rfl | h
          · rw [mul_zero] at habPos; exact (lt_irrefl 0 habPos).elim
          · exact h
        have hsba : s / b < a := (div_lt_iff₀ hbPos).mpr hs
        obtain ⟨a', ha'1, ha'2⟩ := RatSet.exists_between hsba
        have ha'Pos : 0 < a' := lt_of_le_of_lt (div_nonneg hs0 (le_of_lt hbPos)) ha'1
        have hba' : s / a' < b := by
          rw [div_lt_iff₀ ha'Pos]
          have := mul_lt_mul_of_pos_right ha'1 hbPos
          rwa [div_mul_cancel₀ s (ne_of_gt hbPos), mul_comm] at this
        exact Or.inr ⟨a', s / a', mem_ofRat_iff.mpr ha'2, mem_ofRat_iff.mpr hba',
          le_of_lt ha'Pos, div_nonneg hs0 (le_of_lt ha'Pos),
          by field_simp [ne_of_gt ha'Pos]⟩
    · rintro (hneg | ⟨a', b', ha', hb', ha'0, hb'0, rfl⟩)
      · exact lt_of_lt_of_le hneg (mul_nonneg ha hb)
      · have ha'Lt : a' < a := mem_ofRat_iff.mp ha'
        have hb'Lt : b' < b := mem_ofRat_iff.mp hb'
        calc a' * b' ≤ a * b' := mul_le_mul_of_nonneg_right (le_of_lt ha'Lt) hb'0
          _ < a * b := mul_lt_mul_of_pos_left hb'Lt (lt_of_le_of_lt ha'0 ha'Lt)
  by_cases hq : 0 ≤ q <;> by_cases hr : 0 ≤ r
  · exact hnn hq hr
  · have hrn : 0 ≤ -r := neg_nonneg.mpr (le_of_lt (not_le.mp hr))
    have h := hnn hq hrn
    rw [mul_neg, ofRat_neg, ofRat_neg, mul_neg] at h; exact neg_inj.mp h
  · have hqn : 0 ≤ -q := neg_nonneg.mpr (le_of_lt (not_le.mp hq))
    have h := hnn hqn hr
    rw [neg_mul, ofRat_neg, ofRat_neg, neg_mul] at h; exact neg_inj.mp h
  · have hqn : 0 ≤ -q := neg_nonneg.mpr (le_of_lt (not_le.mp hq))
    have hrn : 0 ≤ -r := neg_nonneg.mpr (le_of_lt (not_le.mp hr))
    simpa [ofRat_neg] using hnn hqn hrn

lemma realAbs_eq_abs (x : RealSet V) : realAbs x.val = |x|.val := by
  by_cases hx : 0 ≤ x
  · have hneg : -x ≤ x := by linarith
    rw [abs_of_nonneg hx, realAbs]
    ext q; simp only [mem_union_iff]
    exact ⟨fun h ↦ h.elim id (fun hq ↦ hneg.2.2 q hq), Or.inl⟩
  · have hxle : x ≤ -x := by linarith
    rw [abs_of_neg (not_le.mp hx), realAbs]
    ext q; simp only [mem_union_iff]
    exact ⟨fun h ↦ h.elim (fun hq ↦ hxle.2.2 q hq) id, Or.inr⟩

lemma realMin_eq_min (x y : RealSet V) : realMin x.val y.val = (min x y).val := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, realMin]
    ext q; simp only [mem_inter_iff]
    exact ⟨And.left, fun hq ↦ ⟨hq, h.2.2 q hq⟩⟩
  · rw [min_eq_right (le_of_lt (not_le.mp h)), realMin]
    ext q; simp only [mem_inter_iff]
    exact ⟨And.right, fun hq ↦ ⟨(le_of_lt (not_le.mp h)).2.2 q hq, hq⟩⟩

/-! ### Rational density and Archimedean property -/

lemma exists_ofRat_between {x y : RealSet V} (h : x < y) :
    ∃ q : RatSet V, x < ofRat q ∧ ofRat q < y := by
  obtain ⟨q₁, hq₁y, hq₁x⟩ := lt_iff.mp h
  obtain ⟨q, hqy, hqGt⟩ := y.exists_gt_mem hq₁y
  refine ⟨q, lt_iff.mpr ⟨q₁, mem_ofRat_iff.mpr hqGt, hq₁x⟩,
    lt_iff.mpr ⟨q, hqy, fun hmem ↦ lt_irrefl q (mem_ofRat_iff.mp hmem)⟩⟩

lemma exists_ofNat_gt (x : RealSet V) :
    ∃ n : NatSet V, x < ⟨realOfNat n.val, realOfNat_mem_reals n.mem⟩ := by
  obtain ⟨q, hqNot⟩ := x.exists_not_mem
  obtain ⟨n, hn⟩ := q.archimedean
  refine ⟨n, lt_iff.mpr ⟨q, mem_realOfRational_iff.mpr ⟨q.mem, hn⟩, hqNot⟩⟩

end RealSet

lemma realAbs_mem_reals {x : V} (hx : x ∈ (reals : V)) : realAbs x ∈ (reals : V) := by
  rw [RealSet.realAbs_eq_abs ⟨x, hx⟩]; exact (|⟨x, hx⟩| : RealSet V).mem

lemma realMin_mem_reals {x y : V} (hx : x ∈ (reals : V)) (hy : y ∈ (reals : V)) :
    realMin x y ∈ (reals : V) := by
  rw [RealSet.realMin_eq_min ⟨x, hx⟩ ⟨y, hy⟩]; exact (min (⟨x, hx⟩ : RealSet V) ⟨y, hy⟩).mem

lemma realHalf_mem_reals : (realHalf : V) ∈ (reals : V) := by
  have h2ω : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  have h2ne : integerOfNat (2 : V) ≠ integerOfNat 0 := fun h ↦ by
    have h20 : (2 : V) = 0 := (integerOfNat_eq_iff h2ω zero_mem_ω).mp h
    have h12 : (1 : V) ∈ (2 : V) := mem_succ_self (1 : V)
    exact not_mem_empty (zero_def (V := V) ▸ h20 ▸ h12)
  exact realOfRational_mem_reals
    (rationalMk_mem_rationals (integerOfNat_mem_integers one_mem_ω)
      (integerOfNat_mem_integers h2ω) h2ne)

lemma realHalf_eq_inv_two :
    (⟨realHalf, realHalf_mem_reals⟩ : RealSet V) = (2 : RealSet V)⁻¹ := by
  have h2ω : (2 : V) ∈ (ω : V) := ω_succ_closed one_mem_ω
  have h2Int : (⟨integerOfNat (2 : V), integerOfNat_mem_integers h2ω⟩ : IntSet V) = 2 := by
    rw [← one_add_one_eq_two]
    change IntSet.mkPair ⟨(2 : V), h2ω⟩ 0 = 1 + 1
    rw [IntSet.one_eq_mkPair, IntSet.add_mkPair, IntSet.mkPair_eq_iff]
    simp only [NatSet.ext_iff, NatSet.add_val, NatSet.one_val, NatSet.zero_val]
    have : IsOrdinal (1 : V) := IsOrdinal.nat one_mem_ω
    have h1 : (1 : V) = succ (0 : V) := rfl
    have h2 : (2 : V) = succ (1 : V) := rfl
    rw [ordAdd_zero, ordAdd_zero, h1, ordAdd_succ, ordAdd_zero, ← h1, ordAdd_zero, ← h2]
  have h2ne : (2 : IntSet V) ≠ 0 := by linarith [zero_lt_one (α := IntSet V)]
  have hq : (⟨rationalMk (integerOfNat 1) (integerOfNat 2),
      rationalMk_mem_rationals (integerOfNat_mem_integers one_mem_ω)
        (integerOfNat_mem_integers h2ω) (fun h ↦ h2ne (h2Int ▸ IntSet.ext h))⟩ : RatSet V) =
      (2 : RatSet V)⁻¹ := by
    have h2rat : (2 : RatSet V) = RatSet.mkFrac 2 1 (_root_.one_ne_zero (α := IntSet V)) := by
      calc (2 : RatSet V) = 1 + 1 := one_add_one_eq_two.symm
        _ = RatSet.mkFrac 1 1 (_root_.one_ne_zero (α := IntSet V)) +
            RatSet.mkFrac 1 1 (_root_.one_ne_zero (α := IntSet V)) := rfl
        _ = RatSet.mkFrac 2 1 (_root_.one_ne_zero (α := IntSet V)) := by
          rw [RatSet.add_mkFrac, RatSet.mkFrac_eq_iff]; ring
    rw [h2rat, RatSet.inv_mkFrac 2 1 h2ne (_root_.one_ne_zero (α := IntSet V))]
    apply RatSet.ext; exact congrArg (rationalMk (integerOfNat 1)) (congrArg IntSet.val h2Int)
  have hof2 : RealSet.ofRat (2 : RatSet V) = 2 := by
    calc RealSet.ofRat (2 : RatSet V) = RealSet.ofRat (1 + 1) := by rw [one_add_one_eq_two]
      _ = RealSet.ofRat 1 + RealSet.ofRat 1 := RealSet.ofRat_add 1 1
      _ = 2 := one_add_one_eq_two
  have hhalf : (⟨realHalf, realHalf_mem_reals⟩ : RealSet V) = RealSet.ofRat ((2 : RatSet V)⁻¹) :=
    RealSet.ext (congrArg realOfRational (congrArg RatSet.val hq))
  rw [hhalf]
  have h2neQ : (2 : RatSet V) ≠ 0 := by linarith [zero_lt_one (α := RatSet V)]
  have hmul : RealSet.ofRat ((2 : RatSet V)⁻¹) * 2 = 1 := by
    rw [← hof2, ← RealSet.ofRat_mul, inv_mul_cancel₀ h2neQ]; rfl
  exact eq_inv_of_mul_eq_one_left hmul

/-! ### Dedekind completeness -/

/-- `u` is an upper bound of `A ⊆ reals`. -/
def IsUpperBound (A u : V) : Prop :=
  u ∈ (reals : V) ∧ ∀ x ∈ A, realLE x u

/-- `A` has an upper bound in `reals`. -/
def IsBoundedAbove (A : V) : Prop :=
  ∃ u, IsUpperBound A u

/-- `u` is the least upper bound (supremum) of `A`. -/
def IsLeastUpperBound (A u : V) : Prop :=
  IsUpperBound A u ∧ ∀ v, IsUpperBound A v → realLE u v

instance IsUpperBound.definable : ℒₛₑₜ-relation[V] IsUpperBound := by
  unfold IsUpperBound; definability

instance IsBoundedAbove.definable : ℒₛₑₜ-predicate[V] IsBoundedAbove := by
  unfold IsBoundedAbove; definability

instance IsLeastUpperBound.definable : ℒₛₑₜ-relation[V] IsLeastUpperBound := by
  unfold IsLeastUpperBound; definability

/-- **Dedekind completeness**: the union `⋃ˢ A` of any nonempty bounded-above subset `A ⊆ reals`
is a real cut. -/
theorem sUnion_isRealCut {A : V} (hA : A ⊆ reals) (hne : IsNonempty A) (hb : IsBoundedAbove A) :
    ⋃ˢ A ∈ (reals : V) := by
  obtain ⟨x₀, hx₀A⟩ := hne.nonempty
  obtain ⟨u, huR, huBound⟩ := hb
  let X₀ : RealSet V := ⟨x₀, hA x₀ hx₀A⟩
  let U : RealSet V := ⟨u, huR⟩
  refine mem_reals_iff.mpr ⟨fun q hq ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.mp hq
    exact (mem_reals_iff.mp (hA x hxA)).1 q hqx
  · obtain ⟨q, hq⟩ := X₀.exists_mem
    exact ⟨q.val, mem_sUnion_iff.mpr ⟨x₀, hx₀A, hq⟩⟩
  · obtain ⟨q, hqNot⟩ := U.exists_not_mem
    intro hEq
    have hqMem : q.val ∈ ⋃ˢ A := hEq.symm ▸ q.mem
    obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.mp hqMem
    exact hqNot ((huBound x hxA).2.2 q.val hqx)
  · intro q hq r hr hlt
    obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.mp hq
    exact mem_sUnion_iff.mpr ⟨x, hxA, (mem_reals_iff.mp (hA x hxA)).2.2.2.1 q hqx r hr hlt⟩
  · intro q hq
    obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.mp hq
    obtain ⟨r, hrx, hlt⟩ := (mem_reals_iff.mp (hA x hxA)).2.2.2.2 q hqx
    exact ⟨r, mem_sUnion_iff.mpr ⟨x, hxA, hrx⟩, hlt⟩

/-- `⋃ˢ A` is the least upper bound of any nonempty bounded-above subset `A ⊆ reals`. -/
theorem sUnion_isLeastUpperBound {A : V} (hA : A ⊆ reals) (hne : IsNonempty A)
    (hb : IsBoundedAbove A) : IsLeastUpperBound A (⋃ˢ A) :=
  ⟨⟨sUnion_isRealCut hA hne hb, fun x hxA ↦
      ⟨hA x hxA, sUnion_isRealCut hA hne hb, fun q hqx ↦ mem_sUnion_iff.mpr ⟨x, hxA, hqx⟩⟩⟩,
   fun v ⟨hvR, hv⟩ ↦ ⟨sUnion_isRealCut hA hne hb, hvR, fun q hq ↦ by
     obtain ⟨x, hxA, hqx⟩ := mem_sUnion_iff.mp hq
     exact (hv x hxA).2.2 q hqx⟩⟩

/-! ### Cardinality upper bound `reals ≤# 2 ^ ω` -/

/-- The set of real numbers injects into the Cantor space `2 ^ ω`. -/
theorem reals_cardLE_cantor : (reals : V) ≤# (2 : V) ^ (ω : V) :=
  (cardLE_of_subset sep_subset).trans
    ((CardEQ.power rationals_cardEQ_omega).trans (two_pow_cardEQ_power (ω : V)).symm).le

end FFL.FirstOrder.SetTheory
