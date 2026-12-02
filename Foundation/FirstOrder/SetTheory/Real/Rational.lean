module

public import Foundation.FirstOrder.SetTheory.Real.Integer
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Tactic.FieldSimp

/-!
# The ordered field of rational numbers

This file constructs the rational numbers `rationals` inside `ZF` as the field-of-fractions
quotient of `integers`, proves `rationals ≋ ω`, defines rational arithmetic and order, and
equips `RatSet V` with `Field`, `LinearOrder`, and `IsStrictOrderedRing` instances together with
density and the Archimedean property.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Construction of the rationals `ℚ` -/

/-- Carrier of fraction representatives `ℤ × (ℤ \ {0})`. -/
noncomputable def rationalRep : V :=
  (integers : V) ×ˢ ((integers : V) \ {integerOfNat (0 : V)})

/-- Equivalence relation `⟨z₁, n₁⟩ₖ ~ ⟨z₂, n₂⟩ₖ ↔ z₁ * n₂ = z₂ * n₁` on `rationalRep`. -/
noncomputable def rationalRel : V :=
  {p ∈ rationalRep ×ˢ rationalRep ;
    ∃ z₁ n₁ z₂ n₂, p = ⟨⟨z₁, n₁⟩ₖ, ⟨z₂, n₂⟩ₖ⟩ₖ ∧ integerMul z₁ n₂ = integerMul z₂ n₁}

instance rationalRel.definable : ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ (rationalRel : V)) := by
  unfold rationalRel rationalRep; definability

@[simp] lemma kpair_mem_rationalRel_iff {z₁ n₁ z₂ n₂ : V} :
    ⟨⟨z₁, n₁⟩ₖ, ⟨z₂, n₂⟩ₖ⟩ₖ ∈ (rationalRel : V) ↔
      z₁ ∈ (integers : V) ∧ n₁ ∈ (integers : V) ∧ n₁ ≠ integerOfNat 0 ∧
      z₂ ∈ (integers : V) ∧ n₂ ∈ (integers : V) ∧ n₂ ≠ integerOfNat 0 ∧
      integerMul z₁ n₂ = integerMul z₂ n₁ := by
  simp [rationalRel, rationalRep, and_assoc]

lemma rationalRel_isEquivalenceOn : IsEquivalenceOn (rationalRel : V) rationalRep := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hnI, hn0⟩ := mem_sdiff_iff.mp hn
    exact kpair_mem_rationalRel_iff.mpr ⟨hz, hnI, mem_singleton_iff.not.mp hn0, hz, hnI,
      mem_singleton_iff.not.mp hn0, rfl⟩
  · intro p hp q hq hpq
    obtain ⟨z₁, hz₁, n₁, hn₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z₂, hz₂, n₂, hn₂, rfl⟩ := mem_prod_iff.mp hq
    obtain ⟨hn₁I, hn₁0⟩ := mem_sdiff_iff.mp hn₁
    obtain ⟨hn₂I, hn₂0⟩ := mem_sdiff_iff.mp hn₂
    exact kpair_mem_rationalRel_iff.mpr ⟨hz₂, hn₂I, mem_singleton_iff.not.mp hn₂0,
      hz₁, hn₁I, mem_singleton_iff.not.mp hn₁0, (kpair_mem_rationalRel_iff.mp hpq).2.2.2.2.2.2.symm⟩
  · intro p hp q hq r hr hpq hqr
    obtain ⟨z₁, hz₁, n₁, hn₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨z₂, hz₂, n₂, hn₂, rfl⟩ := mem_prod_iff.mp hq
    obtain ⟨z₃, hz₃, n₃, hn₃, rfl⟩ := mem_prod_iff.mp hr
    obtain ⟨hn₁I, hn₁0⟩ := mem_sdiff_iff.mp hn₁
    obtain ⟨hn₂I, hn₂0⟩ := mem_sdiff_iff.mp hn₂
    obtain ⟨hn₃I, hn₃0⟩ := mem_sdiff_iff.mp hn₃
    let Z₁ : IntSet V := ⟨z₁, hz₁⟩; let N₁ : IntSet V := ⟨n₁, hn₁I⟩
    let Z₂ : IntSet V := ⟨z₂, hz₂⟩; let N₂ : IntSet V := ⟨n₂, hn₂I⟩
    let Z₃ : IntSet V := ⟨z₃, hz₃⟩; let N₃ : IntSet V := ⟨n₃, hn₃I⟩
    have h1 : Z₁ * N₂ = Z₂ * N₁ := IntSet.ext (kpair_mem_rationalRel_iff.mp hpq).2.2.2.2.2.2
    have h2 : Z₂ * N₃ = Z₃ * N₂ := IntSet.ext (kpair_mem_rationalRel_iff.mp hqr).2.2.2.2.2.2
    have hN₂ : N₂ ≠ 0 := fun h ↦ mem_singleton_iff.not.mp hn₂0 (congrArg IntSet.val h)
    have hprod : (Z₁ * N₃ - Z₃ * N₁) * N₂ = 0 := by
      calc (Z₁ * N₃ - Z₃ * N₁) * N₂
          = (Z₁ * N₂) * N₃ - (Z₃ * N₂) * N₁ := by ring
        _ = (Z₂ * N₁) * N₃ - (Z₂ * N₃) * N₁ := by rw [h1, ← h2]
        _ = 0 := by ring
    have hEq : Z₁ * N₃ = Z₃ * N₁ := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hN₂)
    exact kpair_mem_rationalRel_iff.mpr ⟨hz₁, hn₁I, mem_singleton_iff.not.mp hn₁0,
      hz₃, hn₃I, mem_singleton_iff.not.mp hn₃0, congrArg IntSet.val hEq⟩

/-- The set of rational numbers `ℚ = rationalRep / rationalRel`. -/
noncomputable def rationals : V := quotientSet rationalRel rationalRep

/-- Fraction `z / n` in `rationals`. -/
noncomputable def rationalMk (z n : V) : V := eqClass rationalRel rationalRep ⟨z, n⟩ₖ

/-- Canonical embedding `ℤ → ℚ`. -/
noncomputable def rationalOfInt (z : V) : V := rationalMk z (integerOfNat 1)

/-- Canonical embedding `ω → ℚ`. -/
noncomputable def rationalOfNat (n : V) : V := rationalOfInt (integerOfNat n)

instance rationalMk.definable : ℒₛₑₜ-function₂[V] rationalMk := by
  unfold rationalMk; definability

instance rationalOfInt.definable : ℒₛₑₜ-function₁[V] rationalOfInt := by
  unfold rationalOfInt; definability

instance rationalOfNat.definable : ℒₛₑₜ-function₁[V] rationalOfNat := by
  unfold rationalOfNat; definability

lemma rationalMk_mem_rationals {z n : V} (hz : z ∈ (integers : V))
    (hn : n ∈ (integers : V)) (hn0 : n ≠ integerOfNat 0) :
    rationalMk z n ∈ (rationals : V) :=
  eqClass_mem_quotientSet (kpair_mem_iff.mpr ⟨hz, mem_sdiff_iff.mpr ⟨hn,
    mem_singleton_iff.not.mpr hn0⟩⟩)

lemma rationalOfInt_mem_rationals {z : V} (hz : z ∈ (integers : V)) :
    rationalOfInt z ∈ (rationals : V) :=
  rationalMk_mem_rationals hz (integerOfNat_mem_integers one_mem_ω)
    (fun h ↦ zero_ne_one ((integerOfNat_eq_iff zero_mem_ω one_mem_ω).mp h.symm))

lemma rationalOfNat_mem_rationals {n : V} (hn : n ∈ (ω : V)) :
    rationalOfNat n ∈ (rationals : V) :=
  rationalOfInt_mem_rationals (integerOfNat_mem_integers hn)

lemma rationalMk_eq_iff {z₁ n₁ z₂ n₂ : V}
    (hz₁ : z₁ ∈ (integers : V)) (hn₁ : n₁ ∈ (integers : V)) (hn₁0 : n₁ ≠ integerOfNat 0)
    (hz₂ : z₂ ∈ (integers : V)) (hn₂ : n₂ ∈ (integers : V)) (hn₂0 : n₂ ≠ integerOfNat 0) :
    rationalMk z₁ n₁ = rationalMk z₂ n₂ ↔ integerMul z₁ n₂ = integerMul z₂ n₁ := by
  rw [rationalMk, rationalMk, rationalRel_isEquivalenceOn.eqClass_eq_iff
    (kpair_mem_iff.mpr ⟨hz₁, mem_sdiff_iff.mpr ⟨hn₁, mem_singleton_iff.not.mpr hn₁0⟩⟩)
    (kpair_mem_iff.mpr ⟨hz₂, mem_sdiff_iff.mpr ⟨hn₂, mem_singleton_iff.not.mpr hn₂0⟩⟩)]
  simp [hz₁, hn₁, hn₁0, hz₂, hn₂, hn₂0]

lemma exists_rationalMk_of_mem_rationals {q : V} (hq : q ∈ (rationals : V)) :
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V), n ≠ integerOfNat 0 ∧ q = rationalMk z n := by
  obtain ⟨p, hp, rfl⟩ := exists_eqClass_of_mem_quotientSet hq
  obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨hnI, hn0⟩ := mem_sdiff_iff.mp hn
  exact ⟨z, hz, n, hnI, mem_singleton_iff.not.mp hn0, rfl⟩

lemma exists_rationalMk_pos_den {q : V} (hq : q ∈ (rationals : V)) :
    ∃ z ∈ (integers : V), ∃ n ∈ (integers : V), integerLT (integerOfNat 0) n ∧
      q = rationalMk z n := by
  obtain ⟨z, hz, n, hn, hn0, rfl⟩ := exists_rationalMk_of_mem_rationals hq
  let Z : IntSet V := ⟨z, hz⟩
  let N : IntSet V := ⟨n, hn⟩
  have hN0 : N ≠ 0 := fun h ↦ hn0 (congrArg IntSet.val h)
  rcases lt_or_gt_of_ne hN0 with hlt | hgt
  · have hpos : (0 : IntSet V) < -N := neg_pos.mpr hlt
    have hne : (-N).val ≠ integerOfNat 0 := fun h ↦ ne_of_gt hpos (IntSet.ext h)
    refine ⟨(-Z).val, (-Z).mem, (-N).val, (-N).mem, hpos, ?_⟩
    rw [rationalMk_eq_iff hz hn hn0 (-Z).mem (-N).mem hne]
    exact congrArg IntSet.val (show Z * (-N) = (-Z) * N by ring)
  · exact ⟨z, hz, n, hn, hgt, rfl⟩

/-- `rationals` is countably infinite (`rationals ≋ ω`). -/
theorem rationals_cardEQ_omega : (rationals : V) ≋ (ω : V) := by
  constructor
  · let F : V → V := fun p ↦ eqClass rationalRel rationalRep p
    have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
    have hmap : ∀ p ∈ (rationalRep : V), F p ∈ (rationals : V) := fun _ hp ↦
      eqClass_mem_quotientSet hp
    have hran : range (graphOfDefinable rationalRep rationals F hF) = rationals := by
      ext q
      simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
      constructor
      · rintro ⟨_, _, hq, _⟩; exact hq
      · intro hq
        obtain ⟨p, hp, rfl⟩ := exists_eqClass_of_mem_quotientSet hq
        exact ⟨p, hp, hq, rfl⟩
    have hsub : (rationalRep : V) ⊆ ((integers : V) ×ˢ (integers : V)) := fun p hp ↦ by
      obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod_iff.mp hp
      exact kpair_mem_iff.mpr ⟨hz, (mem_sdiff_iff.mp hn).1⟩
    have hrep : (rationalRep : V) ≤# (ω : V) :=
      (cardLE_of_subset hsub).trans
        ((CardEQ.prod integers_cardEQ_omega integers_cardEQ_omega).le.trans
          (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl ω)).le)
    exact hran ▸ range_cardLE_omega_of_mem_function_of_cardLE_omega
      (graphOfDefinable_mem_function hF hmap) hrep
  · refine ⟨graphOfDefinable ω rationals rationalOfNat rationalOfNat.definable,
      graphOfDefinable_mem_function rationalOfNat.definable (fun _ ↦ rationalOfNat_mem_rationals),
      fun m n q h₁ h₂ ↦ ?_⟩
    obtain ⟨hm, _, hq₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨hn, _, hq₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    have h1ne : integerOfNat (1 : V) ≠ integerOfNat 0 :=
      fun h ↦ zero_ne_one ((integerOfNat_eq_iff zero_mem_ω one_mem_ω).mp h.symm)
    have hmul := (rationalMk_eq_iff (integerOfNat_mem_integers hm)
      (integerOfNat_mem_integers one_mem_ω) h1ne
      (integerOfNat_mem_integers hn) (integerOfNat_mem_integers one_mem_ω) h1ne).mp
      (hq₁.symm.trans hq₂)
    have hInt : (⟨integerOfNat m, integerOfNat_mem_integers hm⟩ : IntSet V) * 1 =
        ⟨integerOfNat n, integerOfNat_mem_integers hn⟩ * 1 := IntSet.ext hmul
    simp only [mul_one] at hInt
    exact (integerOfNat_eq_iff hm hn).mp (congrArg IntSet.val hInt)

/-! ### Operations and order on `rationals` -/

noncomputable def rationalAddRep (p q : V) : V :=
  ⟨integerAdd (integerMul (kpair.π₁ p) (kpair.π₂ q)) (integerMul (kpair.π₁ q) (kpair.π₂ p)),
   integerMul (kpair.π₂ p) (kpair.π₂ q)⟩ₖ

noncomputable def rationalMulRep (p q : V) : V :=
  ⟨integerMul (kpair.π₁ p) (kpair.π₁ q), integerMul (kpair.π₂ p) (kpair.π₂ q)⟩ₖ

noncomputable def rationalNegRep (p : V) : V := ⟨integerNeg (kpair.π₁ p), kpair.π₂ p⟩ₖ

noncomputable def rationalInvRep (p : V) : V := by
  classical
  exact if kpair.π₁ p = integerOfNat 0 then ⟨integerOfNat 0, integerOfNat 1⟩ₖ
  else ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ

instance rationalAddRep.definable : ℒₛₑₜ-function₂[V] rationalAddRep := by
  unfold rationalAddRep; definability

instance rationalMulRep.definable : ℒₛₑₜ-function₂[V] rationalMulRep := by
  unfold rationalMulRep; definability

instance rationalNegRep.definable : ℒₛₑₜ-function₁[V] rationalNegRep := by
  unfold rationalNegRep; definability

instance rationalInvRep.definable : ℒₛₑₜ-function₁[V] rationalInvRep := by
  have h : (fun y p : V ↦ y = rationalInvRep p) =
      fun y p ↦ (kpair.π₁ p = integerOfNat 0 ∧ y = ⟨integerOfNat 0, integerOfNat 1⟩ₖ) ∨
        (kpair.π₁ p ≠ integerOfNat 0 ∧ y = ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ) := by
    funext y p
    apply propext
    by_cases h0 : kpair.π₁ p = integerOfNat 0 <;> simp [rationalInvRep, h0]
  change ℒₛₑₜ-relation[V] (fun y p ↦ y = rationalInvRep p)
  rw [h]; definability

private lemma rationalAddRep_mem {p q : V} (hp : p ∈ (rationalRep : V))
    (hq : q ∈ (rationalRep : V)) : rationalAddRep p q ∈ (rationalRep : V) := by
  obtain ⟨z₁, hz₁, n₁, hn₁, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨z₂, hz₂, n₂, hn₂, rfl⟩ := mem_prod_iff.mp hq
  obtain ⟨hn₁I, hn₁0⟩ := mem_sdiff_iff.mp hn₁
  obtain ⟨hn₂I, hn₂0⟩ := mem_sdiff_iff.mp hn₂
  have hne : (⟨n₁, hn₁I⟩ : IntSet V) * ⟨n₂, hn₂I⟩ ≠ 0 :=
    mul_ne_zero (fun h ↦ mem_singleton_iff.not.mp hn₁0 (congrArg IntSet.val h))
      (fun h ↦ mem_singleton_iff.not.mp hn₂0 (congrArg IntSet.val h))
  simpa [rationalAddRep, rationalRep] using kpair_mem_iff.mpr
    ⟨integerAdd_mem_integers (integerMul_mem_integers hz₁ hn₂I) (integerMul_mem_integers hz₂ hn₁I),
     mem_sdiff_iff.mpr ⟨integerMul_mem_integers hn₁I hn₂I,
       mem_singleton_iff.not.mpr fun h ↦ hne (IntSet.ext h)⟩⟩

private lemma rationalAddRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (rationalRep : V)) (hp₂ : p₂ ∈ (rationalRep : V))
    (hq₁ : q₁ ∈ (rationalRep : V)) (hq₂ : q₂ ∈ (rationalRep : V))
    (hp : ⟨p₁, p₂⟩ₖ ∈ (rationalRel : V)) (hq : ⟨q₁, q₂⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalAddRep p₁ q₁, rationalAddRep p₂ q₂⟩ₖ ∈ (rationalRel : V) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
  obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := mem_prod_iff.mp hq₁
  obtain ⟨c₂, hc₂, d₂, hd₂, rfl⟩ := mem_prod_iff.mp hq₂
  obtain ⟨hb₁I, hb₁0⟩ := mem_sdiff_iff.mp hb₁; obtain ⟨hb₂I, hb₂0⟩ := mem_sdiff_iff.mp hb₂
  obtain ⟨hd₁I, hd₁0⟩ := mem_sdiff_iff.mp hd₁; obtain ⟨hd₂I, hd₂0⟩ := mem_sdiff_iff.mp hd₂
  let A₁ : IntSet V := ⟨a₁, ha₁⟩; let B₁ : IntSet V := ⟨b₁, hb₁I⟩
  let A₂ : IntSet V := ⟨a₂, ha₂⟩; let B₂ : IntSet V := ⟨b₂, hb₂I⟩
  let C₁ : IntSet V := ⟨c₁, hc₁⟩; let D₁ : IntSet V := ⟨d₁, hd₁I⟩
  let C₂ : IntSet V := ⟨c₂, hc₂⟩; let D₂ : IntSet V := ⟨d₂, hd₂I⟩
  have h1 : A₁ * B₂ = A₂ * B₁ := IntSet.ext (kpair_mem_rationalRel_iff.mp hp).2.2.2.2.2.2
  have h2 : C₁ * D₂ = C₂ * D₁ := IntSet.ext (kpair_mem_rationalRel_iff.mp hq).2.2.2.2.2.2
  have hEq : (A₁ * D₁ + C₁ * B₁) * (B₂ * D₂) = (A₂ * D₂ + C₂ * B₂) * (B₁ * D₁) := by
    calc (A₁ * D₁ + C₁ * B₁) * (B₂ * D₂)
        = (A₁ * B₂) * D₁ * D₂ + (C₁ * D₂) * B₁ * B₂ := by ring
      _ = (A₂ * B₁) * D₁ * D₂ + (C₂ * D₁) * B₁ * B₂ := by rw [h1, h2]
      _ = (A₂ * D₂ + C₂ * B₂) * (B₁ * D₁) := by ring
  have hm1 := rationalAddRep_mem hp₁ hq₁
  have hm2 := rationalAddRep_mem hp₂ hq₂
  obtain ⟨_, hn1, hn10⟩ : integerAdd (integerMul a₁ d₁) (integerMul c₁ b₁) ∈ (integers : V) ∧
      integerMul b₁ d₁ ∈ (integers : V) ∧ integerMul b₁ d₁ ≠ integerOfNat 0 := by
    simpa [rationalAddRep, rationalRep] using hm1
  obtain ⟨_, hn2, hn20⟩ : integerAdd (integerMul a₂ d₂) (integerMul c₂ b₂) ∈ (integers : V) ∧
      integerMul b₂ d₂ ∈ (integers : V) ∧ integerMul b₂ d₂ ≠ integerOfNat 0 := by
    simpa [rationalAddRep, rationalRep] using hm2
  simpa [rationalAddRep] using kpair_mem_rationalRel_iff.mpr
    ⟨(A₁ * D₁ + C₁ * B₁).mem, hn1, hn10, (A₂ * D₂ + C₂ * B₂).mem, hn2, hn20,
      congrArg IntSet.val hEq⟩

private lemma rationalMulRep_mem {p q : V} (hp : p ∈ (rationalRep : V))
    (hq : q ∈ (rationalRep : V)) : rationalMulRep p q ∈ (rationalRep : V) := by
  obtain ⟨z₁, hz₁, n₁, hn₁, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨z₂, hz₂, n₂, hn₂, rfl⟩ := mem_prod_iff.mp hq
  obtain ⟨hn₁I, hn₁0⟩ := mem_sdiff_iff.mp hn₁
  obtain ⟨hn₂I, hn₂0⟩ := mem_sdiff_iff.mp hn₂
  have hne : (⟨n₁, hn₁I⟩ : IntSet V) * ⟨n₂, hn₂I⟩ ≠ 0 :=
    mul_ne_zero (fun h ↦ mem_singleton_iff.not.mp hn₁0 (congrArg IntSet.val h))
      (fun h ↦ mem_singleton_iff.not.mp hn₂0 (congrArg IntSet.val h))
  simpa [rationalMulRep, rationalRep] using kpair_mem_iff.mpr
    ⟨integerMul_mem_integers hz₁ hz₂, mem_sdiff_iff.mpr ⟨integerMul_mem_integers hn₁I hn₂I,
       mem_singleton_iff.not.mpr fun h ↦ hne (IntSet.ext h)⟩⟩

private lemma rationalMulRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (rationalRep : V)) (hp₂ : p₂ ∈ (rationalRep : V))
    (hq₁ : q₁ ∈ (rationalRep : V)) (hq₂ : q₂ ∈ (rationalRep : V))
    (hp : ⟨p₁, p₂⟩ₖ ∈ (rationalRel : V)) (hq : ⟨q₁, q₂⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalMulRep p₁ q₁, rationalMulRep p₂ q₂⟩ₖ ∈ (rationalRel : V) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
  obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := mem_prod_iff.mp hq₁
  obtain ⟨c₂, hc₂, d₂, hd₂, rfl⟩ := mem_prod_iff.mp hq₂
  obtain ⟨hb₁I, hb₁0⟩ := mem_sdiff_iff.mp hb₁; obtain ⟨hb₂I, hb₂0⟩ := mem_sdiff_iff.mp hb₂
  obtain ⟨hd₁I, hd₁0⟩ := mem_sdiff_iff.mp hd₁; obtain ⟨hd₂I, hd₂0⟩ := mem_sdiff_iff.mp hd₂
  let A₁ : IntSet V := ⟨a₁, ha₁⟩; let B₁ : IntSet V := ⟨b₁, hb₁I⟩
  let A₂ : IntSet V := ⟨a₂, ha₂⟩; let B₂ : IntSet V := ⟨b₂, hb₂I⟩
  let C₁ : IntSet V := ⟨c₁, hc₁⟩; let D₁ : IntSet V := ⟨d₁, hd₁I⟩
  let C₂ : IntSet V := ⟨c₂, hc₂⟩; let D₂ : IntSet V := ⟨d₂, hd₂I⟩
  have h1 : A₁ * B₂ = A₂ * B₁ := IntSet.ext (kpair_mem_rationalRel_iff.mp hp).2.2.2.2.2.2
  have h2 : C₁ * D₂ = C₂ * D₁ := IntSet.ext (kpair_mem_rationalRel_iff.mp hq).2.2.2.2.2.2
  have hEq : (A₁ * C₁) * (B₂ * D₂) = (A₂ * C₂) * (B₁ * D₁) := by
    calc (A₁ * C₁) * (B₂ * D₂) = (A₁ * B₂) * (C₁ * D₂) := by ring
      _ = (A₂ * B₁) * (C₂ * D₁) := by rw [h1, h2]
      _ = (A₂ * C₂) * (B₁ * D₁) := by ring
  have hm1 := rationalMulRep_mem hp₁ hq₁
  have hm2 := rationalMulRep_mem hp₂ hq₂
  obtain ⟨_, hn1, hn10⟩ : integerMul a₁ c₁ ∈ (integers : V) ∧
      integerMul b₁ d₁ ∈ (integers : V) ∧ integerMul b₁ d₁ ≠ integerOfNat 0 := by
    simpa [rationalMulRep, rationalRep] using hm1
  obtain ⟨_, hn2, hn20⟩ : integerMul a₂ c₂ ∈ (integers : V) ∧
      integerMul b₂ d₂ ∈ (integers : V) ∧ integerMul b₂ d₂ ≠ integerOfNat 0 := by
    simpa [rationalMulRep, rationalRep] using hm2
  simpa [rationalMulRep] using kpair_mem_rationalRel_iff.mpr
    ⟨(A₁ * C₁).mem, hn1, hn10, (A₂ * C₂).mem, hn2, hn20, congrArg IntSet.val hEq⟩

private lemma rationalNegRep_mem {p : V} (hp : p ∈ (rationalRep : V)) :
    rationalNegRep p ∈ (rationalRep : V) := by
  obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod_iff.mp hp
  simpa [rationalNegRep, rationalRep] using kpair_mem_iff.mpr ⟨integerNeg_mem_integers hz, hn⟩

private lemma rationalNegRep_compat {p q : V}
    (hp : p ∈ (rationalRep : V)) (hq : q ∈ (rationalRep : V))
    (hpq : ⟨p, q⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalNegRep p, rationalNegRep q⟩ₖ ∈ (rationalRel : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
  obtain ⟨hbI, hb0⟩ := mem_sdiff_iff.mp hb; obtain ⟨hdI, hd0⟩ := mem_sdiff_iff.mp hd
  have h : (⟨a, ha⟩ : IntSet V) * ⟨d, hdI⟩ = ⟨c, hc⟩ * ⟨b, hbI⟩ :=
    IntSet.ext (kpair_mem_rationalRel_iff.mp hpq).2.2.2.2.2.2
  have h' : (-⟨a, ha⟩ : IntSet V) * ⟨d, hdI⟩ = (-⟨c, hc⟩) * ⟨b, hbI⟩ := by
    calc (-⟨a, ha⟩ : IntSet V) * ⟨d, hdI⟩ = -(⟨a, ha⟩ * ⟨d, hdI⟩) := by ring
      _ = -(⟨c, hc⟩ * ⟨b, hbI⟩) := by rw [h]
      _ = (-⟨c, hc⟩) * ⟨b, hbI⟩ := by ring
  simpa [rationalNegRep] using kpair_mem_rationalRel_iff.mpr
    ⟨integerNeg_mem_integers ha, hbI, mem_singleton_iff.not.mp hb0,
     integerNeg_mem_integers hc, hdI, mem_singleton_iff.not.mp hd0, congrArg IntSet.val h'⟩

private lemma rationalInvRep_mem {p : V} (hp : p ∈ (rationalRep : V)) :
    rationalInvRep p ∈ (rationalRep : V) := by
  obtain ⟨z, hz, n, hn, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨hnI, _⟩ := mem_sdiff_iff.mp hn
  by_cases hz0 : z = integerOfNat 0
  · have h1ne : integerOfNat (1 : V) ≠ integerOfNat 0 :=
      fun h ↦ zero_ne_one ((integerOfNat_eq_iff zero_mem_ω one_mem_ω).mp h.symm)
    simpa [rationalInvRep, hz0, rationalRep] using kpair_mem_iff.mpr
      ⟨integerOfNat_mem_integers zero_mem_ω, mem_sdiff_iff.mpr
        ⟨integerOfNat_mem_integers one_mem_ω, mem_singleton_iff.not.mpr h1ne⟩⟩
  · simpa [rationalInvRep, hz0, rationalRep] using kpair_mem_iff.mpr
      ⟨hnI, mem_sdiff_iff.mpr ⟨hz, mem_singleton_iff.not.mpr hz0⟩⟩

private lemma rationalInvRep_compat {p q : V}
    (hp : p ∈ (rationalRep : V)) (hq : q ∈ (rationalRep : V))
    (hpq : ⟨p, q⟩ₖ ∈ (rationalRel : V)) :
    ⟨rationalInvRep p, rationalInvRep q⟩ₖ ∈ (rationalRel : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
  obtain ⟨hbI, hb0⟩ := mem_sdiff_iff.mp hb; obtain ⟨hdI, hd0⟩ := mem_sdiff_iff.mp hd
  let A : IntSet V := ⟨a, ha⟩; let B : IntSet V := ⟨b, hbI⟩
  let C : IntSet V := ⟨c, hc⟩; let D : IntSet V := ⟨d, hdI⟩
  have hB0 : B ≠ 0 := fun h ↦ mem_singleton_iff.not.mp hb0 (congrArg IntSet.val h)
  have hD0 : D ≠ 0 := fun h ↦ mem_singleton_iff.not.mp hd0 (congrArg IntSet.val h)
  have h : A * D = C * B := IntSet.ext (kpair_mem_rationalRel_iff.mp hpq).2.2.2.2.2.2
  have hiff : a = integerOfNat 0 ↔ c = integerOfNat 0 := by
    constructor <;> intro h0
    · have hA0 : A = 0 := IntSet.ext h0
      have hCB : C * B = 0 := by rw [← h, hA0, zero_mul]
      exact congrArg IntSet.val ((mul_eq_zero.mp hCB).resolve_right hB0)
    · have hC0 : C = 0 := IntSet.ext h0
      have hAD : A * D = 0 := by rw [h, hC0, zero_mul]
      exact congrArg IntSet.val ((mul_eq_zero.mp hAD).resolve_right hD0)
  by_cases ha0 : a = integerOfNat 0
  · have hc0 : c = integerOfNat 0 := hiff.mp ha0
    have h1ne : integerOfNat (1 : V) ≠ integerOfNat 0 :=
      fun h ↦ zero_ne_one ((integerOfNat_eq_iff zero_mem_ω one_mem_ω).mp h.symm)
    simpa [rationalInvRep, ha0, hc0] using kpair_mem_rationalRel_iff.mpr
      ⟨integerOfNat_mem_integers zero_mem_ω, integerOfNat_mem_integers one_mem_ω, h1ne,
       integerOfNat_mem_integers zero_mem_ω, integerOfNat_mem_integers one_mem_ω, h1ne, rfl⟩
  · have hc0 : c ≠ integerOfNat 0 := fun hc0 ↦ ha0 (hiff.mpr hc0)
    have h' : B * C = D * A := by
      calc B * C = C * B := by ring
        _ = A * D := h.symm
        _ = D * A := by ring
    simpa [rationalInvRep, ha0, hc0] using kpair_mem_rationalRel_iff.mpr
      ⟨hbI, ha, ha0, hdI, hc, hc0, congrArg IntSet.val h'⟩

noncomputable def rationalAdd (x y : V) : V :=
  quotientLift₂ rationalRel rationalRep rationalAddRep x y

noncomputable def rationalMul (x y : V) : V :=
  quotientLift₂ rationalRel rationalRep rationalMulRep x y

noncomputable def rationalNeg (x : V) : V :=
  quotientLift rationalRel rationalRep rationalNegRep x

noncomputable def rationalInv (x : V) : V :=
  quotientLift rationalRel rationalRep rationalInvRep x

instance rationalAdd.definable : ℒₛₑₜ-function₂[V] rationalAdd := by
  unfold rationalAdd; definability

instance rationalMul.definable : ℒₛₑₜ-function₂[V] rationalMul := by
  unfold rationalMul; definability

instance rationalNeg.definable : ℒₛₑₜ-function₁[V] rationalNeg := by
  unfold rationalNeg; definability

instance rationalInv.definable : ℒₛₑₜ-function₁[V] rationalInv := by
  unfold rationalInv; definability

lemma rationalAdd_mem_rationals {x y : V} (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalAdd x y ∈ (rationals : V) :=
  rationalRel_isEquivalenceOn.quotientLift₂_mem_quotientSet
    rationalRel_isEquivalenceOn rationalRel_isEquivalenceOn
    (fun _ hu _ hv ↦ rationalAddRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ rationalAddRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂) hx hy

lemma rationalMul_mem_rationals {x y : V} (hx : x ∈ (rationals : V)) (hy : y ∈ (rationals : V)) :
    rationalMul x y ∈ (rationals : V) :=
  rationalRel_isEquivalenceOn.quotientLift₂_mem_quotientSet
    rationalRel_isEquivalenceOn rationalRel_isEquivalenceOn
    (fun _ hu _ hv ↦ rationalMulRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ rationalMulRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂) hx hy

lemma rationalNeg_mem_rationals {x : V} (hx : x ∈ (rationals : V)) :
    rationalNeg x ∈ (rationals : V) :=
  rationalRel_isEquivalenceOn.quotientLift_mem_quotientSet rationalRel_isEquivalenceOn
    (fun _ hu ↦ rationalNegRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ rationalNegRep_compat hu₁ hu₂ h) hx

lemma rationalInv_mem_rationals {x : V} (hx : x ∈ (rationals : V)) :
    rationalInv x ∈ (rationals : V) :=
  rationalRel_isEquivalenceOn.quotientLift_mem_quotientSet rationalRel_isEquivalenceOn
    (fun _ hu ↦ rationalInvRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ rationalInvRep_compat hu₁ hu₂ h) hx

lemma rationalAdd_eq {z₁ n₁ z₂ n₂ : V}
    (hz₁ : z₁ ∈ (integers : V)) (hn₁ : n₁ ∈ (integers : V)) (hn₁0 : n₁ ≠ integerOfNat 0)
    (hz₂ : z₂ ∈ (integers : V)) (hn₂ : n₂ ∈ (integers : V)) (hn₂0 : n₂ ≠ integerOfNat 0) :
    rationalAdd (rationalMk z₁ n₁) (rationalMk z₂ n₂) =
      rationalMk (integerAdd (integerMul z₁ n₂) (integerMul z₂ n₁)) (integerMul n₁ n₂) := by
  rw [rationalAdd, rationalMk, rationalMk, rationalRel_isEquivalenceOn.quotientLift₂_eq_eqClass
    rationalRel_isEquivalenceOn rationalRel_isEquivalenceOn
    (fun _ hu _ hv ↦ rationalAddRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ rationalAddRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂)
    (kpair_mem_iff.mpr ⟨hz₁, mem_sdiff_iff.mpr ⟨hn₁, mem_singleton_iff.not.mpr hn₁0⟩⟩)
    (kpair_mem_iff.mpr ⟨hz₂, mem_sdiff_iff.mpr ⟨hn₂, mem_singleton_iff.not.mpr hn₂0⟩⟩)]
  simp [rationalMk, rationalAddRep]

lemma rationalMul_eq {z₁ n₁ z₂ n₂ : V}
    (hz₁ : z₁ ∈ (integers : V)) (hn₁ : n₁ ∈ (integers : V)) (hn₁0 : n₁ ≠ integerOfNat 0)
    (hz₂ : z₂ ∈ (integers : V)) (hn₂ : n₂ ∈ (integers : V)) (hn₂0 : n₂ ≠ integerOfNat 0) :
    rationalMul (rationalMk z₁ n₁) (rationalMk z₂ n₂) =
      rationalMk (integerMul z₁ z₂) (integerMul n₁ n₂) := by
  rw [rationalMul, rationalMk, rationalMk, rationalRel_isEquivalenceOn.quotientLift₂_eq_eqClass
    rationalRel_isEquivalenceOn rationalRel_isEquivalenceOn
    (fun _ hu _ hv ↦ rationalMulRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ rationalMulRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂)
    (kpair_mem_iff.mpr ⟨hz₁, mem_sdiff_iff.mpr ⟨hn₁, mem_singleton_iff.not.mpr hn₁0⟩⟩)
    (kpair_mem_iff.mpr ⟨hz₂, mem_sdiff_iff.mpr ⟨hn₂, mem_singleton_iff.not.mpr hn₂0⟩⟩)]
  simp [rationalMk, rationalMulRep]

lemma rationalNeg_eq {z n : V} (hz : z ∈ (integers : V)) (hn : n ∈ (integers : V))
    (hn0 : n ≠ integerOfNat 0) :
    rationalNeg (rationalMk z n) = rationalMk (integerNeg z) n := by
  rw [rationalNeg, rationalMk, rationalRel_isEquivalenceOn.quotientLift_eq_eqClass
    rationalRel_isEquivalenceOn
    (fun _ hu ↦ rationalNegRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ rationalNegRep_compat hu₁ hu₂ h)
    (kpair_mem_iff.mpr ⟨hz, mem_sdiff_iff.mpr ⟨hn, mem_singleton_iff.not.mpr hn0⟩⟩)]
  simp [rationalMk, rationalNegRep]

lemma rationalInv_eq_of_ne_zero {z n : V} (hz : z ∈ (integers : V)) (hn : n ∈ (integers : V))
    (hz0 : z ≠ integerOfNat 0) (hn0 : n ≠ integerOfNat 0) :
    rationalInv (rationalMk z n) = rationalMk n z := by
  rw [rationalInv, rationalMk, rationalRel_isEquivalenceOn.quotientLift_eq_eqClass
    rationalRel_isEquivalenceOn
    (fun _ hu ↦ rationalInvRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ rationalInvRep_compat hu₁ hu₂ h)
    (kpair_mem_iff.mpr ⟨hz, mem_sdiff_iff.mpr ⟨hn, mem_singleton_iff.not.mpr hn0⟩⟩)]
  simp [rationalMk, rationalInvRep, hz0]

lemma rationalInv_zero : rationalInv (rationalOfNat (0 : V)) = rationalOfNat 0 := by
  have h1ne : integerOfNat (1 : V) ≠ integerOfNat 0 :=
    fun h ↦ zero_ne_one ((integerOfNat_eq_iff zero_mem_ω one_mem_ω).mp h.symm)
  rw [rationalInv, rationalOfNat, rationalOfInt, rationalMk,
    rationalRel_isEquivalenceOn.quotientLift_eq_eqClass rationalRel_isEquivalenceOn
      (fun _ hu ↦ rationalInvRep_mem hu)
      (fun _ hu₁ _ hu₂ h ↦ rationalInvRep_compat hu₁ hu₂ h)
      (kpair_mem_iff.mpr ⟨integerOfNat_mem_integers zero_mem_ω,
        mem_sdiff_iff.mpr ⟨integerOfNat_mem_integers one_mem_ω, mem_singleton_iff.not.mpr h1ne⟩⟩)]
  simp [rationalInvRep]

/-- Order relation `x ≤ y` on `rationals`. -/
def rationalLE (x y : V) : Prop :=
  ∃ z₁ ∈ (integers : V), ∃ n₁ ∈ (integers : V), integerLT (integerOfNat 0) n₁ ∧
  ∃ z₂ ∈ (integers : V), ∃ n₂ ∈ (integers : V), integerLT (integerOfNat 0) n₂ ∧
    x = rationalMk z₁ n₁ ∧ y = rationalMk z₂ n₂ ∧
    integerLE (integerMul z₁ n₂) (integerMul z₂ n₁)

/-- Strict order relation `x < y` on `rationals`. -/
def rationalLT (x y : V) : Prop :=
  ∃ z₁ ∈ (integers : V), ∃ n₁ ∈ (integers : V), integerLT (integerOfNat 0) n₁ ∧
  ∃ z₂ ∈ (integers : V), ∃ n₂ ∈ (integers : V), integerLT (integerOfNat 0) n₂ ∧
    x = rationalMk z₁ n₁ ∧ y = rationalMk z₂ n₂ ∧
    integerLT (integerMul z₁ n₂) (integerMul z₂ n₁)

instance rationalLE.definable : ℒₛₑₜ-relation[V] rationalLE := by
  unfold rationalLE; definability

instance rationalLT.definable : ℒₛₑₜ-relation[V] rationalLT := by
  unfold rationalLT; definability

/-! ### Bundled internal rationals `RatSet V` -/

/-- Elements of `rationals` inside `V`, equipped with `Field`, `LinearOrder`, and
`IsStrictOrderedRing`. -/
@[ext]
structure RatSet (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  val : V
  mem : val ∈ (rationals : V)

namespace RatSet

noncomputable def mkFrac (z n : IntSet V) (hn : n ≠ 0) : RatSet V :=
  ⟨rationalMk z.val n.val, rationalMk_mem_rationals z.mem n.mem (fun h ↦ hn (IntSet.ext h))⟩

lemma exists_mkFrac_pos (q : RatSet V) :
    ∃ (z n : IntSet V) (hn : 0 < n), q = mkFrac z n (ne_of_gt hn) := by
  obtain ⟨z, hz, n, hn, hpos, hEq⟩ := exists_rationalMk_pos_den q.mem
  exact ⟨⟨z, hz⟩, ⟨n, hn⟩, hpos, RatSet.ext hEq⟩

lemma mkFrac_eq_iff {z₁ n₁ z₂ n₂ : IntSet V} {hn₁ : n₁ ≠ 0} {hn₂ : n₂ ≠ 0} :
    mkFrac z₁ n₁ hn₁ = mkFrac z₂ n₂ hn₂ ↔ z₁ * n₂ = z₂ * n₁ := by
  simp only [RatSet.ext_iff, mkFrac, rationalMk_eq_iff z₁.mem n₁.mem (fun h ↦ hn₁ (IntSet.ext h))
    z₂.mem n₂.mem (fun h ↦ hn₂ (IntSet.ext h)), IntSet.ext_iff, IntSet.mul_val]

noncomputable instance : Zero (RatSet V) :=
  ⟨⟨rationalOfNat 0, rationalOfNat_mem_rationals zero_mem_ω⟩⟩
noncomputable instance : One (RatSet V) :=
  ⟨⟨rationalOfNat 1, rationalOfNat_mem_rationals one_mem_ω⟩⟩
noncomputable instance : Add (RatSet V) :=
  ⟨fun x y ↦ ⟨rationalAdd x.val y.val, rationalAdd_mem_rationals x.mem y.mem⟩⟩
noncomputable instance : Mul (RatSet V) :=
  ⟨fun x y ↦ ⟨rationalMul x.val y.val, rationalMul_mem_rationals x.mem y.mem⟩⟩
noncomputable instance : Neg (RatSet V) :=
  ⟨fun x ↦ ⟨rationalNeg x.val, rationalNeg_mem_rationals x.mem⟩⟩
noncomputable instance : Inv (RatSet V) :=
  ⟨fun x ↦ ⟨rationalInv x.val, rationalInv_mem_rationals x.mem⟩⟩

@[simp] lemma zero_val : (0 : RatSet V).val = rationalOfNat 0 := rfl
@[simp] lemma one_val : (1 : RatSet V).val = rationalOfNat 1 := rfl
@[simp] lemma add_val (x y : RatSet V) : (x + y).val = rationalAdd x.val y.val := rfl
@[simp] lemma mul_val (x y : RatSet V) : (x * y).val = rationalMul x.val y.val := rfl
@[simp] lemma neg_val (x : RatSet V) : (-x).val = rationalNeg x.val := rfl
@[simp] lemma inv_val (x : RatSet V) : x⁻¹.val = rationalInv x.val := rfl

lemma zero_eq_mkFrac : (0 : RatSet V) = mkFrac 0 1 (_root_.one_ne_zero (α := IntSet V)) := rfl
lemma one_eq_mkFrac : (1 : RatSet V) = mkFrac 1 1 (_root_.one_ne_zero (α := IntSet V)) := rfl

lemma add_mkFrac (z₁ n₁ z₂ n₂ : IntSet V) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    mkFrac z₁ n₁ hn₁ + mkFrac z₂ n₂ hn₂ =
      mkFrac (z₁ * n₂ + z₂ * n₁) (n₁ * n₂) (mul_ne_zero hn₁ hn₂) :=
  RatSet.ext (rationalAdd_eq z₁.mem n₁.mem (fun h ↦ hn₁ (IntSet.ext h))
    z₂.mem n₂.mem (fun h ↦ hn₂ (IntSet.ext h)))

lemma mul_mkFrac (z₁ n₁ z₂ n₂ : IntSet V) (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) :
    mkFrac z₁ n₁ hn₁ * mkFrac z₂ n₂ hn₂ =
      mkFrac (z₁ * z₂) (n₁ * n₂) (mul_ne_zero hn₁ hn₂) :=
  RatSet.ext (rationalMul_eq z₁.mem n₁.mem (fun h ↦ hn₁ (IntSet.ext h))
    z₂.mem n₂.mem (fun h ↦ hn₂ (IntSet.ext h)))

lemma neg_mkFrac (z n : IntSet V) (hn : n ≠ 0) :
    -mkFrac z n hn = mkFrac (-z) n hn :=
  RatSet.ext (rationalNeg_eq z.mem n.mem (fun h ↦ hn (IntSet.ext h)))

lemma inv_mkFrac (z n : IntSet V) (hz : z ≠ 0) (hn : n ≠ 0) :
    (mkFrac z n hn)⁻¹ = mkFrac n z hz :=
  RatSet.ext (rationalInv_eq_of_ne_zero z.mem n.mem
    (fun h ↦ hz (IntSet.ext h)) (fun h ↦ hn (IntSet.ext h)))

noncomputable instance : Field (RatSet V) where
  add_assoc x y z := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
    simp only [add_mkFrac, mkFrac_eq_iff]; ring
  zero_add x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [zero_eq_mkFrac, add_mkFrac, mkFrac_eq_iff]; ring
  add_zero x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [zero_eq_mkFrac, add_mkFrac, mkFrac_eq_iff]; ring
  add_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    simp only [add_mkFrac, mkFrac_eq_iff]; ring
  neg_add_cancel x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [neg_mkFrac, add_mkFrac, zero_eq_mkFrac, mkFrac_eq_iff]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
    simp only [add_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  right_distrib x y z := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
    simp only [add_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  zero_mul x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [zero_eq_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  mul_zero x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [zero_eq_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  mul_assoc x y z := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
    simp only [mul_mkFrac, mkFrac_eq_iff]; ring
  one_mul x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [one_eq_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  mul_one x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    simp only [one_eq_mkFrac, mul_mkFrac, mkFrac_eq_iff]; ring
  mul_comm x y := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    simp only [mul_mkFrac, mkFrac_eq_iff]; ring
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    rw [zero_eq_mkFrac, one_eq_mkFrac, mkFrac_eq_iff] at h
    simp at h⟩
  mul_inv_cancel x hx := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    have ha : a ≠ 0 := fun ha0 ↦ hx (by rw [ha0, zero_eq_mkFrac, mkFrac_eq_iff]; ring)
    rw [inv_mkFrac a b ha (ne_of_gt hb), mul_mkFrac, one_eq_mkFrac, mkFrac_eq_iff]; ring
  inv_zero := RatSet.ext rationalInv_zero
  nnqsmul := _
  qsmul := _

instance : LE (RatSet V) := ⟨fun x y ↦ rationalLE x.val y.val⟩
instance : LT (RatSet V) := ⟨fun x y ↦ rationalLT x.val y.val⟩

lemma le_mkFrac_iff {z₁ n₁ z₂ n₂ : IntSet V} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    mkFrac z₁ n₁ (ne_of_gt hn₁) ≤ mkFrac z₂ n₂ (ne_of_gt hn₂) ↔ z₁ * n₂ ≤ z₂ * n₁ := by
  refine ⟨?_, fun h ↦ ⟨z₁.val, z₁.mem, n₁.val, n₁.mem, hn₁,
    z₂.val, z₂.mem, n₂.val, n₂.mem, hn₂, rfl, rfl, h⟩⟩
  rintro ⟨a, ha, b, hb, hbpos, c, hc, d, hd, hdpos, h1, h2, hle⟩
  let A : IntSet V := ⟨a, ha⟩; let B : IntSet V := ⟨b, hb⟩
  let C : IntSet V := ⟨c, hc⟩; let D : IntSet V := ⟨d, hd⟩
  have heq1 : z₁ * B = A * n₁ :=
    mkFrac_eq_iff (hn₁ := ne_of_gt hn₁) (hn₂ := ne_of_gt hbpos).mp (RatSet.ext h1)
  have heq2 : z₂ * D = C * n₂ :=
    mkFrac_eq_iff (hn₁ := ne_of_gt hn₂) (hn₂ := ne_of_gt hdpos).mp (RatSet.ext h2)
  have hBD : (0 : IntSet V) < B * D := mul_pos hbpos hdpos
  have hle' : A * D ≤ C * B := hle
  have hmul : (z₁ * n₂) * (B * D) ≤ (z₂ * n₁) * (B * D) := by
    have hL : (z₁ * n₂) * (B * D) = (A * D) * (n₁ * n₂) := by
      calc (z₁ * n₂) * (B * D) = (z₁ * B) * n₂ * D := by ring
        _ = (A * n₁) * n₂ * D := by rw [heq1]
        _ = (A * D) * (n₁ * n₂) := by ring
    have hR : (z₂ * n₁) * (B * D) = (C * B) * (n₁ * n₂) := by
      calc (z₂ * n₁) * (B * D) = (z₂ * D) * n₁ * B := by ring
        _ = (C * n₂) * n₁ * B := by rw [heq2]
        _ = (C * B) * (n₁ * n₂) := by ring
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_right hle' (le_of_lt (mul_pos hn₁ hn₂))
  exact le_of_mul_le_mul_right hmul hBD

lemma lt_mkFrac_iff {z₁ n₁ z₂ n₂ : IntSet V} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    mkFrac z₁ n₁ (ne_of_gt hn₁) < mkFrac z₂ n₂ (ne_of_gt hn₂) ↔ z₁ * n₂ < z₂ * n₁ := by
  refine ⟨?_, fun h ↦ ⟨z₁.val, z₁.mem, n₁.val, n₁.mem, hn₁,
    z₂.val, z₂.mem, n₂.val, n₂.mem, hn₂, rfl, rfl, h⟩⟩
  rintro ⟨a, ha, b, hb, hbpos, c, hc, d, hd, hdpos, h1, h2, hlt⟩
  let A : IntSet V := ⟨a, ha⟩; let B : IntSet V := ⟨b, hb⟩
  let C : IntSet V := ⟨c, hc⟩; let D : IntSet V := ⟨d, hd⟩
  have heq1 : z₁ * B = A * n₁ :=
    mkFrac_eq_iff (hn₁ := ne_of_gt hn₁) (hn₂ := ne_of_gt hbpos).mp (RatSet.ext h1)
  have heq2 : z₂ * D = C * n₂ :=
    mkFrac_eq_iff (hn₁ := ne_of_gt hn₂) (hn₂ := ne_of_gt hdpos).mp (RatSet.ext h2)
  have hBD : (0 : IntSet V) < B * D := mul_pos hbpos hdpos
  have hlt' : A * D < C * B := hlt
  have hmul : (z₁ * n₂) * (B * D) < (z₂ * n₁) * (B * D) := by
    have hL : (z₁ * n₂) * (B * D) = (A * D) * (n₁ * n₂) := by
      calc (z₁ * n₂) * (B * D) = (z₁ * B) * n₂ * D := by ring
        _ = (A * n₁) * n₂ * D := by rw [heq1]
        _ = (A * D) * (n₁ * n₂) := by ring
    have hR : (z₂ * n₁) * (B * D) = (C * B) * (n₁ * n₂) := by
      calc (z₂ * n₁) * (B * D) = (z₂ * D) * n₁ * B := by ring
        _ = (C * n₂) * n₁ * B := by rw [heq2]
        _ = (C * B) * (n₁ * n₂) := by ring
    rw [hL, hR]
    exact mul_lt_mul_of_pos_right hlt' (mul_pos hn₁ hn₂)
  exact lt_of_mul_lt_mul_right hmul (le_of_lt hBD)

noncomputable instance : LinearOrder (RatSet V) where
  le_refl x := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos; rw [le_mkFrac_iff hb hb]
  le_trans x y z h₁ h₂ := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
    rw [le_mkFrac_iff hb hd] at h₁
    rw [le_mkFrac_iff hd hf] at h₂
    rw [le_mkFrac_iff hb hf]
    have hmul : (a * f) * d ≤ (e * b) * d := by
      calc (a * f) * d = (a * d) * f := by ring
        _ ≤ (c * b) * f := mul_le_mul_of_nonneg_right h₁ (le_of_lt hf)
        _ = (c * f) * b := by ring
        _ ≤ (e * d) * b := mul_le_mul_of_nonneg_right h₂ (le_of_lt hb)
        _ = (e * b) * d := by ring
    exact le_of_mul_le_mul_right hmul hd
  le_antisymm x y h₁ h₂ := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    rw [le_mkFrac_iff hb hd] at h₁; rw [le_mkFrac_iff hd hb] at h₂
    exact mkFrac_eq_iff.mpr (le_antisymm h₁ h₂)
  le_total x y := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    simp only [le_mkFrac_iff hb hd, le_mkFrac_iff hd hb]; exact le_total _ _
  lt_iff_le_not_ge x y := by
    obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
    obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
    simp only [le_mkFrac_iff hb hd, le_mkFrac_iff hd hb, lt_mkFrac_iff hb hd]
    exact lt_iff_le_not_ge
  toDecidableLE := Classical.decRel _

private lemma add_le_add_left_aux {x y : RatSet V} (h : x ≤ y) (z : RatSet V) :
    z + x ≤ z + y := by
  obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
  obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
  obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
  rw [le_mkFrac_iff hb hd] at h
  rw [add_mkFrac, add_mkFrac, le_mkFrac_iff (mul_pos hf hb) (mul_pos hf hd)]
  have h1 : (a * d) * (f * f) ≤ (c * b) * (f * f) :=
    mul_le_mul_of_nonneg_right h (le_of_lt (mul_pos hf hf))
  linarith

private lemma mul_lt_mul_of_pos_left_aux {x y z : RatSet V} (hx : 0 < x) (hyz : y < z) :
    x * y < x * z := by
  obtain ⟨a, b, hb, rfl⟩ := x.exists_mkFrac_pos
  obtain ⟨c, d, hd, rfl⟩ := y.exists_mkFrac_pos
  obtain ⟨e, f, hf, rfl⟩ := z.exists_mkFrac_pos
  rw [zero_eq_mkFrac, lt_mkFrac_iff zero_lt_one hb] at hx
  rw [lt_mkFrac_iff hd hf] at hyz
  rw [mul_mkFrac, mul_mkFrac, lt_mkFrac_iff (mul_pos hb hd) (mul_pos hb hf)]
  have hapos : 0 < a := by simpa using hx
  have h1 : (c * f) * (a * b) < (e * d) * (a * b) :=
    mul_lt_mul_of_pos_right hyz (mul_pos hapos hb)
  calc (a * c) * (b * f) = (c * f) * (a * b) := by ring
    _ < (e * d) * (a * b) := h1
    _ = (a * e) * (b * d) := by ring

noncomputable instance : IsStrictOrderedRing (RatSet V) where
  add_le_add_left _ _ h z := by
    rw [add_comm _ z, add_comm _ z]; exact add_le_add_left_aux h z
  le_of_add_le_add_left x _ _ h := by
    have h' := add_le_add_left_aux h (-x)
    simpa using h'
  zero_le_one := by
    rw [zero_eq_mkFrac, one_eq_mkFrac, le_mkFrac_iff zero_lt_one zero_lt_one]; simp
  exists_pair_ne := ⟨0, 1, _root_.zero_ne_one⟩
  mul_lt_mul_of_pos_left _ hx _ _ hyz := mul_lt_mul_of_pos_left_aux hx hyz
  mul_lt_mul_of_pos_right x hx y z hyz := by
    rw [mul_comm y x, mul_comm z x]
    exact mul_lt_mul_of_pos_left_aux hx hyz

/-! ### Density and Archimedean property -/

lemma exists_between {q r : RatSet V} (h : q < r) : ∃ m : RatSet V, q < m ∧ m < r := by
  have h2 : (0 : RatSet V) < 2 := by linarith [zero_lt_one (α := RatSet V)]
  refine ⟨(q + r) / 2, (lt_div_iff₀ h2).mpr (by linarith), (div_lt_iff₀ h2).mpr (by linarith)⟩

/-- Every rational is strictly bounded above by some internal natural number `n ∈ ω`. -/
lemma archimedean (q : RatSet V) :
    ∃ n : NatSet V, q < ⟨rationalOfNat n.val, rationalOfNat_mem_rationals n.mem⟩ := by
  obtain ⟨z, d, hd, rfl⟩ := q.exists_mkFrac_pos
  obtain ⟨m, hm | hm⟩ := z.eq_ofNat_or_neg_ofNat
  · let s : NatSet V := ⟨succ m.val, ω_succ_closed m.mem⟩
    refine ⟨s, ?_⟩
    change mkFrac z d (ne_of_gt hd) <
      mkFrac (IntSet.mkPair s 0) 1 (_root_.one_ne_zero (α := IntSet V))
    rw [lt_mkFrac_iff hd zero_lt_one]
    have hd1 : (1 : IntSet V) ≤ d := by
      obtain ⟨k, hk | hk⟩ := d.eq_ofNat_or_neg_ofNat
      · rw [hk, IntSet.zero_eq_mkPair, IntSet.lt_mkPair_iff] at hd
        have hk0 : (0 : V) ∈ k.val := NatSet.lt_def.mp (by simpa using hd)
        have h1k : (1 : V) ⊆ k.val := fun x hx ↦ by
          have : x = 0 := by simpa [one_def, zero_def] using hx
          exact this ▸ hk0
        rw [hk, IntSet.one_eq_mkPair, IntSet.le_mkPair_iff]
        simpa [NatSet.le_def] using h1k
      · exfalso
        rw [hk, IntSet.zero_eq_mkPair, IntSet.neg_mkPair, IntSet.lt_mkPair_iff] at hd
        exact not_lt_of_ge (NatSet.le_def.mpr (empty_subset k.val)) (by simpa using hd)
    have hms : z < IntSet.mkPair s 0 := by
      rw [hm, IntSet.lt_mkPair_iff]
      simp [NatSet.lt_def, s]
    have hpos : (0 : IntSet V) < IntSet.mkPair s 0 := by
      rw [IntSet.zero_eq_mkPair, IntSet.lt_mkPair_iff]
      have hsne : s.val ≠ 0 := fun h ↦ by
        have hm0 : m.val ∈ (0 : V) := h ▸ mem_succ_self m.val
        exact not_mem_empty (zero_def (V := V) ▸ hm0)
      simpa [NatSet.lt_def] using zero_mem_of_ne_zero_mem_ω s.mem hsne
    calc z * 1 = z := mul_one z
      _ < IntSet.mkPair s 0 := hms
      _ = IntSet.mkPair s 0 * 1 := (mul_one _).symm
      _ ≤ IntSet.mkPair s 0 * d := mul_le_mul_of_nonneg_left hd1 (le_of_lt hpos)
  · refine ⟨1, ?_⟩
    change mkFrac z d (ne_of_gt hd) < 1
    rw [one_eq_mkFrac, lt_mkFrac_iff hd zero_lt_one]
    have hzle : z ≤ 0 := by
      rw [hm, IntSet.neg_mkPair, IntSet.zero_eq_mkPair, IntSet.le_mkPair_iff]
      simpa using NatSet.le_def.mpr (empty_subset m.val)
    linarith

end RatSet

end FFL.FirstOrder.SetTheory
