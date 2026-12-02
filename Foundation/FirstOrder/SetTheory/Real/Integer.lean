module

public import Foundation.FirstOrder.SetTheory.Quotient
public import Foundation.FirstOrder.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Arithmetic on `ω` and the ring of integers

This file proves the commutative ordered semiring laws for `ordAdd` and `ordMul` on `ω`, bundles
`ω` as `NatSet V`, constructs the integers `integers` inside `ZF` as the Grothendieck quotient
`(ω ×ˢ ω) / ~`, proves `integers ≋ ω`, and equips `IntSet V` with `CommRing`, `LinearOrder`, and
`IsStrictOrderedRing` instances so `ring`, `linarith`, and `grind` operate directly on internal
integers.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Commutative arithmetic on `ω` -/

lemma ordAdd_succ_left_of_mem_ω {m n : V} (hn : n ∈ (ω : V)) :
    ordAdd (succ m) n = succ (ordAdd m n) := by
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordAdd (succ m) x = succ (ordAdd m x)) := by definability
  refine naturalNumber_induction (P := fun x ↦ ordAdd (succ m) x = succ (ordAdd m x)) hP
    (by simp) (fun k hk ih ↦ ?_) n hn
  have : IsOrdinal k := IsOrdinal.nat hk
  rw [ordAdd_succ, ordAdd_succ, ih]

lemma ordAdd_comm_of_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    ordAdd m n = ordAdd n m := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordAdd m x = ordAdd x m) := by definability
  refine naturalNumber_induction (P := fun x ↦ ordAdd m x = ordAdd x m) hP
    (by rw [ordAdd_zero, ordAdd_zero_left]) (fun k hk ih ↦ ?_) n hn
  have : IsOrdinal k := IsOrdinal.nat hk
  rw [ordAdd_succ, ordAdd_succ_left_of_mem_ω hm, ih]

lemma ordMul_succ_left_of_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    ordMul (succ m) n = ordAdd (ordMul m n) n := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordMul (succ m) x = ordAdd (ordMul m x) x) := by
    definability
  refine naturalNumber_induction (P := fun x ↦ ordMul (succ m) x = ordAdd (ordMul m x) x) hP
    (by simp [zero_def]) (fun k hk ih ↦ ?_) n hn
  have : IsOrdinal k := IsOrdinal.nat hk
  have : IsOrdinal (ordMul m k) := inferInstance
  have hmkω : ordMul m k ∈ (ω : V) := ordMul_mem_ω hm hk
  rw [ordMul_succ, ordMul_succ, ih, ordAdd_succ, ordAdd_succ,
    ordAdd_assoc (ordMul m k) k m, ordAdd_comm_of_mem_ω hk hm,
    ← ordAdd_assoc (ordMul m k) m k]

lemma ordMul_comm_of_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    ordMul m n = ordMul n m := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordMul m x = ordMul x m) := by definability
  refine naturalNumber_induction (P := fun x ↦ ordMul m x = ordMul x m) hP
    (by rw [ordMul_zero, ordMul_zero_left]) (fun k hk ih ↦ ?_) n hn
  have : IsOrdinal k := IsOrdinal.nat hk
  rw [ordMul_succ, ordMul_succ_left_of_mem_ω hk hm, ih]

lemma ordMul_add_distrib_right_of_mem_ω {a b c : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) :
    ordMul (ordAdd a b) c = ordAdd (ordMul a c) (ordMul b c) := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  have : IsOrdinal c := IsOrdinal.nat hc
  rw [ordMul_comm_of_mem_ω (ordAdd_mem_ω ha hb) hc, ordMul_add_distrib_left,
    ordMul_comm_of_mem_ω hc ha, ordMul_comm_of_mem_ω hc hb]

lemma zero_mem_of_ne_zero_mem_ω {n : V} (hn : n ∈ (ω : V)) (hn0 : n ≠ 0) : (0 : V) ∈ n := by
  have : IsOrdinal n := IsOrdinal.nat hn
  rcases IsOrdinal.mem_trichotomy (0 : V) n with h | h | h
  · exact h
  · exact (hn0 h.symm).elim
  · rw [zero_def] at h; exact (not_mem_empty h).elim

lemma ordAdd_inj_left_of_mem_ω {a b c : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V))
    (h : ordAdd a c = ordAdd b c) : a = b := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  have : IsOrdinal c := IsOrdinal.nat hc
  rw [ordAdd_comm_of_mem_ω ha hc, ordAdd_comm_of_mem_ω hb hc] at h
  exact ordAdd_inj_right c h

lemma ordAdd_lt_iff_left_of_mem_ω {a b c : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) :
    ordAdd a c ∈ ordAdd b c ↔ a ∈ b := by
  have : IsOrdinal a := IsOrdinal.nat ha
  have : IsOrdinal b := IsOrdinal.nat hb
  have : IsOrdinal c := IsOrdinal.nat hc
  rw [ordAdd_comm_of_mem_ω ha hc, ordAdd_comm_of_mem_ω hb hc, ordAdd_lt_iff_right]

/-! ### Bundled internal natural numbers `NatSet V` -/

/-- Elements of `ω` inside `V`, equipped with `CommSemiring`, `LinearOrder`, and
`IsStrictOrderedRing`. -/
@[ext]
structure NatSet (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] where
  val : V
  mem : val ∈ (ω : V)

namespace NatSet

instance (n : NatSet V) : IsOrdinal n.val := IsOrdinal.nat n.mem

noncomputable instance : Zero (NatSet V) := ⟨⟨0, zero_mem_ω⟩⟩
noncomputable instance : One (NatSet V) := ⟨⟨1, one_mem_ω⟩⟩
noncomputable instance : Add (NatSet V) :=
  ⟨fun a b ↦ ⟨ordAdd a.val b.val, ordAdd_mem_ω a.mem b.mem⟩⟩
noncomputable instance : Mul (NatSet V) :=
  ⟨fun a b ↦ ⟨ordMul a.val b.val, ordMul_mem_ω a.mem b.mem⟩⟩

@[simp] lemma zero_val : (0 : NatSet V).val = 0 := rfl
@[simp] lemma one_val : (1 : NatSet V).val = 1 := rfl
@[simp] lemma add_val (a b : NatSet V) : (a + b).val = ordAdd a.val b.val := rfl
@[simp] lemma mul_val (a b : NatSet V) : (a * b).val = ordMul a.val b.val := rfl

noncomputable instance : CommSemiring (NatSet V) where
  add_assoc a b c := NatSet.ext (ordAdd_assoc a.val b.val c.val)
  zero_add a := NatSet.ext (ordAdd_zero_left a.val)
  add_zero a := NatSet.ext (ordAdd_zero a.val)
  add_comm a b := NatSet.ext (ordAdd_comm_of_mem_ω a.mem b.mem)
  nsmul := nsmulRec
  left_distrib a b c := NatSet.ext (ordMul_add_distrib_left a.val b.val c.val)
  right_distrib a b c := NatSet.ext (ordMul_add_distrib_right_of_mem_ω a.mem b.mem c.mem)
  zero_mul a := NatSet.ext (ordMul_zero_left a.val)
  mul_zero a := NatSet.ext (ordMul_zero a.val)
  mul_assoc a b c := NatSet.ext (ordMul_assoc a.val b.val c.val)
  one_mul a := NatSet.ext (ordMul_one_left a.val)
  mul_one a := NatSet.ext (ordMul_one_right a.val)
  mul_comm a b := NatSet.ext (ordMul_comm_of_mem_ω a.mem b.mem)

instance : LE (NatSet V) := ⟨fun a b ↦ a.val ⊆ b.val⟩
instance : LT (NatSet V) := ⟨fun a b ↦ a.val ∈ b.val⟩

lemma le_def {a b : NatSet V} : a ≤ b ↔ a.val ⊆ b.val := Iff.rfl
lemma lt_def {a b : NatSet V} : a < b ↔ a.val ∈ b.val := Iff.rfl

noncomputable instance : LinearOrder (NatSet V) where
  le_refl a := subset_refl a.val
  le_trans _ _ _ := subset_trans
  le_antisymm _ _ h₁ h₂ := NatSet.ext (subset_antisymm h₁ h₂)
  le_total a b := IsOrdinal.subset_or_supset a.val b.val
  lt_iff_le_not_ge a b := by
    simp only [le_def, lt_def, IsOrdinal.mem_iff_subset_and_not_subset]
  toDecidableLE := Classical.decRel _

noncomputable instance : IsStrictOrderedRing (NatSet V) where
  add_le_add_left a b h c := by
    rw [add_comm a c, add_comm b c]
    exact ordAdd_mono_right c.val h
  le_of_add_le_add_left a b c h := by
    change b.val ⊆ c.val
    rcases IsOrdinal.subset_or_supset b.val c.val with hbc | hcb
    · exact hbc
    · rcases IsOrdinal.subset_iff.mp hcb with hEq | hlt
      · rw [hEq]
      · exfalso
        have hlt' : ordAdd a.val c.val ∈ ordAdd a.val b.val := ordAdd_strictMono_right a.val hlt
        exact mem_irrefl _ (h _ hlt')
  zero_le_one := by change (0 : V) ⊆ (1 : V); simp [zero_def]
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg NatSet.val h)⟩
  mul_lt_mul_of_pos_left a ha b c hbc := ordMul_strictMono_right ha hbc
  mul_lt_mul_of_pos_right a ha b c hbc := by
    change ordMul b.val a.val ∈ ordMul c.val a.val
    rw [ordMul_comm_of_mem_ω b.mem a.mem, ordMul_comm_of_mem_ω c.mem a.mem]
    exact ordMul_strictMono_right ha hbc

lemma le_of_add_le_add_right {a b c : NatSet V} (h : a + c ≤ b + c) : a ≤ b :=
  le_of_add_le_add_left (a := c) (by rwa [add_comm c a, add_comm c b])

lemma lt_of_add_lt_add_right {a b c : NatSet V} (h : a + c < b + c) : a < b := by
  by_contra hge
  exact not_lt_of_ge (add_le_add (not_lt.mp hge) (le_refl c)) h

lemma add_right_cancel {a b c : NatSet V} (h : a + c = b + c) : a = b :=
  NatSet.ext (ordAdd_inj_left_of_mem_ω a.mem b.mem c.mem (congrArg NatSet.val h))

lemma add_left_cancel {a b c : NatSet V} (h : a + b = a + c) : b = c :=
  NatSet.ext (ordAdd_inj_right a.val (congrArg NatSet.val h))

lemma exists_add_of_le {a b : NatSet V} (h : a ≤ b) : ∃ d : NatSet V, a + d = b := by
  obtain ⟨δ, hδ, _⟩ := existsUnique_ordAdd_eq_of_subset h
  have hδsub : δ.val ⊆ b.val := hδ ▸ subset_ordAdd_right a.val δ.val
  have hδω : δ.val ∈ (ω : V) := by
    rcases IsOrdinal.subset_iff.mp hδsub with hEq | hlt
    · exact hEq ▸ b.mem
    · exact IsTransitive.ω.transitive b.val b.mem δ.val hlt
  exact ⟨⟨δ.val, hδω⟩, NatSet.ext hδ⟩

end NatSet

/-! ### Construction of the integers `ℤ` -/

/-- Carrier of representatives for integers: `ω ×ˢ ω`, representing `a - b`. -/
noncomputable def integerRep : V := (ω : V) ×ˢ (ω : V)

/-- Equivalence relation `⟨a, b⟩ₖ ~ ⟨c, d⟩ₖ ↔ a + d = c + b` on `ω ×ˢ ω`. -/
noncomputable def integerRel : V :=
  {p ∈ integerRep ×ˢ integerRep ;
    ∃ a b c d, p = ⟨⟨a, b⟩ₖ, ⟨c, d⟩ₖ⟩ₖ ∧ ordAdd a d = ordAdd c b}

instance integerRel.definable : ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ (integerRel : V)) := by
  unfold integerRel integerRep; definability

@[simp] lemma kpair_mem_integerRel_iff {a b c d : V} :
    ⟨⟨a, b⟩ₖ, ⟨c, d⟩ₖ⟩ₖ ∈ (integerRel : V) ↔
      a ∈ (ω : V) ∧ b ∈ (ω : V) ∧ c ∈ (ω : V) ∧ d ∈ (ω : V) ∧ ordAdd a d = ordAdd c b := by
  simp [integerRel, integerRep, and_assoc]

lemma integerRel_isEquivalenceOn : IsEquivalenceOn (integerRel : V) integerRep := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_integerRel_iff.mpr ⟨ha, hb, ha, hb, rfl⟩
  · intro p hp q hq hpq
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
    exact kpair_mem_integerRel_iff.mpr
      ⟨hc, hd, ha, hb, (kpair_mem_integerRel_iff.mp hpq).2.2.2.2.symm⟩
  · intro p hp q hq r hr hpq hqr
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
    obtain ⟨e, he, f, hf, rfl⟩ := mem_prod_iff.mp hr
    have h1 : (⟨a, ha⟩ : NatSet V) + ⟨d, hd⟩ = ⟨c, hc⟩ + ⟨b, hb⟩ :=
      NatSet.ext (kpair_mem_integerRel_iff.mp hpq).2.2.2.2
    have h2 : (⟨c, hc⟩ : NatSet V) + ⟨f, hf⟩ = ⟨e, he⟩ + ⟨d, hd⟩ :=
      NatSet.ext (kpair_mem_integerRel_iff.mp hqr).2.2.2.2
    have h3 : (⟨a, ha⟩ : NatSet V) + ⟨f, hf⟩ + (⟨c, hc⟩ + ⟨d, hd⟩) =
        ⟨e, he⟩ + ⟨b, hb⟩ + (⟨c, hc⟩ + ⟨d, hd⟩) := by
      calc (⟨a, ha⟩ : NatSet V) + ⟨f, hf⟩ + (⟨c, hc⟩ + ⟨d, hd⟩)
          = (⟨a, ha⟩ + ⟨d, hd⟩) + (⟨c, hc⟩ + ⟨f, hf⟩) := by ring
        _ = (⟨c, hc⟩ + ⟨b, hb⟩) + (⟨e, he⟩ + ⟨d, hd⟩) := by rw [h1, h2]
        _ = ⟨e, he⟩ + ⟨b, hb⟩ + (⟨c, hc⟩ + ⟨d, hd⟩) := by ring
    exact kpair_mem_integerRel_iff.mpr
      ⟨ha, hb, he, hf, congrArg NatSet.val (NatSet.add_right_cancel h3)⟩

/-- The set of integers `ℤ = (ω ×ˢ ω) / integerRel`. -/
noncomputable def integers : V := quotientSet integerRel integerRep

/-- Constructor `[a, b]` representing `a - b` in `integers`. -/
noncomputable def integerMk (a b : V) : V := eqClass integerRel integerRep ⟨a, b⟩ₖ

/-- Canonical embedding `ω → integers`. -/
noncomputable def integerOfNat (n : V) : V := integerMk n 0

instance integerMk.definable : ℒₛₑₜ-function₂[V] integerMk := by
  unfold integerMk; definability

instance integerOfNat.definable : ℒₛₑₜ-function₁[V] integerOfNat := by
  unfold integerOfNat; definability

lemma integerMk_mem_integers {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    integerMk a b ∈ (integers : V) :=
  eqClass_mem_quotientSet (kpair_mem_iff.mpr ⟨ha, hb⟩)

lemma integerOfNat_mem_integers {n : V} (hn : n ∈ (ω : V)) :
    integerOfNat n ∈ (integers : V) :=
  integerMk_mem_integers hn zero_mem_ω

lemma integerMk_eq_iff {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V)) :
    integerMk a b = integerMk c d ↔ ordAdd a d = ordAdd c b := by
  rw [integerMk, integerMk, integerRel_isEquivalenceOn.eqClass_eq_iff
    (kpair_mem_iff.mpr ⟨ha, hb⟩) (kpair_mem_iff.mpr ⟨hc, hd⟩)]
  simp [ha, hb, hc, hd]

lemma exists_integerMk_of_mem_integers {z : V} (hz : z ∈ (integers : V)) :
    ∃ a ∈ (ω : V), ∃ b ∈ (ω : V), z = integerMk a b := by
  obtain ⟨p, hp, rfl⟩ := exists_eqClass_of_mem_quotientSet hz
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  exact ⟨a, ha, b, hb, rfl⟩

lemma integerOfNat_eq_iff {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    integerOfNat m = integerOfNat n ↔ m = n := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal n := IsOrdinal.nat hn
  simp [integerOfNat, integerMk_eq_iff hm zero_mem_ω hn zero_mem_ω]

/-- `integers` is countably infinite (`integers ≋ ω`). -/
theorem integers_cardEQ_omega : (integers : V) ≋ (ω : V) := by
  constructor
  · let F : V → V := fun p ↦ eqClass integerRel integerRep p
    have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
    have hmap : ∀ p ∈ (integerRep : V), F p ∈ (integers : V) := fun _ hp ↦
      eqClass_mem_quotientSet hp
    have hran : range (graphOfDefinable integerRep integers F hF) = integers := by
      ext z
      simp only [mem_range_iff, kpair_mem_graphOfDefinable_iff]
      constructor
      · rintro ⟨_, _, hz, _⟩; exact hz
      · intro hz
        obtain ⟨p, hp, rfl⟩ := exists_eqClass_of_mem_quotientSet hz
        exact ⟨p, hp, hz, rfl⟩
    have hrep : (integerRep : V) ≤# (ω : V) :=
      (prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl ω)).le
    exact hran ▸ range_cardLE_omega_of_mem_function_of_cardLE_omega
      (graphOfDefinable_mem_function hF hmap) hrep
  · refine ⟨graphOfDefinable ω integers integerOfNat integerOfNat.definable,
      graphOfDefinable_mem_function integerOfNat.definable (fun _ ↦ integerOfNat_mem_integers),
      fun m n z h₁ h₂ ↦ ?_⟩
    obtain ⟨hm, _, hz₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨hn, _, hz₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    exact (integerOfNat_eq_iff hm hn).mp (hz₁.symm.trans hz₂)

/-! ### Operations and order on `integers` -/

noncomputable def integerAddRep (p q : V) : V :=
  ⟨ordAdd (kpair.π₁ p) (kpair.π₁ q), ordAdd (kpair.π₂ p) (kpair.π₂ q)⟩ₖ

noncomputable def integerMulRep (p q : V) : V :=
  ⟨ordAdd (ordMul (kpair.π₁ p) (kpair.π₁ q)) (ordMul (kpair.π₂ p) (kpair.π₂ q)),
   ordAdd (ordMul (kpair.π₁ p) (kpair.π₂ q)) (ordMul (kpair.π₂ p) (kpair.π₁ q))⟩ₖ

noncomputable def integerNegRep (p : V) : V := ⟨kpair.π₂ p, kpair.π₁ p⟩ₖ

instance integerAddRep.definable : ℒₛₑₜ-function₂[V] integerAddRep := by
  unfold integerAddRep; definability

instance integerMulRep.definable : ℒₛₑₜ-function₂[V] integerMulRep := by
  unfold integerMulRep; definability

instance integerNegRep.definable : ℒₛₑₜ-function₁[V] integerNegRep := by
  unfold integerNegRep; definability

private lemma integerAddRep_mem {p q : V} (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V)) :
    integerAddRep p q ∈ (integerRep : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
  simpa [integerAddRep, integerRep] using kpair_mem_iff.mpr ⟨ordAdd_mem_ω ha hc, ordAdd_mem_ω hb hd⟩

private lemma integerAddRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (integerRep : V)) (hp₂ : p₂ ∈ (integerRep : V))
    (hq₁ : q₁ ∈ (integerRep : V)) (hq₂ : q₂ ∈ (integerRep : V))
    (hp : ⟨p₁, p₂⟩ₖ ∈ (integerRel : V)) (hq : ⟨q₁, q₂⟩ₖ ∈ (integerRel : V)) :
    ⟨integerAddRep p₁ q₁, integerAddRep p₂ q₂⟩ₖ ∈ (integerRel : V) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
  obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := mem_prod_iff.mp hq₁
  obtain ⟨c₂, hc₂, d₂, hd₂, rfl⟩ := mem_prod_iff.mp hq₂
  have h1 : (⟨a₁, ha₁⟩ : NatSet V) + ⟨b₂, hb₂⟩ = ⟨a₂, ha₂⟩ + ⟨b₁, hb₁⟩ :=
    NatSet.ext (kpair_mem_integerRel_iff.mp hp).2.2.2.2
  have h2 : (⟨c₁, hc₁⟩ : NatSet V) + ⟨d₂, hd₂⟩ = ⟨c₂, hc₂⟩ + ⟨d₁, hd₁⟩ :=
    NatSet.ext (kpair_mem_integerRel_iff.mp hq).2.2.2.2
  have h3 : (⟨a₁, ha₁⟩ : NatSet V) + ⟨c₁, hc₁⟩ + (⟨b₂, hb₂⟩ + ⟨d₂, hd₂⟩) =
      ⟨a₂, ha₂⟩ + ⟨c₂, hc₂⟩ + (⟨b₁, hb₁⟩ + ⟨d₁, hd₁⟩) := by
    calc (⟨a₁, ha₁⟩ : NatSet V) + ⟨c₁, hc₁⟩ + (⟨b₂, hb₂⟩ + ⟨d₂, hd₂⟩)
        = (⟨a₁, ha₁⟩ + ⟨b₂, hb₂⟩) + (⟨c₁, hc₁⟩ + ⟨d₂, hd₂⟩) := by ring
      _ = (⟨a₂, ha₂⟩ + ⟨b₁, hb₁⟩) + (⟨c₂, hc₂⟩ + ⟨d₁, hd₁⟩) := by rw [h1, h2]
      _ = ⟨a₂, ha₂⟩ + ⟨c₂, hc₂⟩ + (⟨b₁, hb₁⟩ + ⟨d₁, hd₁⟩) := by ring
  simpa [integerAddRep] using kpair_mem_integerRel_iff.mpr
    ⟨ordAdd_mem_ω ha₁ hc₁, ordAdd_mem_ω hb₁ hd₁, ordAdd_mem_ω ha₂ hc₂, ordAdd_mem_ω hb₂ hd₂,
      congrArg NatSet.val h3⟩

private lemma integerMulRep_mem {p q : V} (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V)) :
    integerMulRep p q ∈ (integerRep : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
  simpa [integerMulRep, integerRep] using kpair_mem_iff.mpr
    ⟨ordAdd_mem_ω (ordMul_mem_ω ha hc) (ordMul_mem_ω hb hd),
     ordAdd_mem_ω (ordMul_mem_ω ha hd) (ordMul_mem_ω hb hc)⟩

private lemma integerMulRep_compat {p₁ p₂ q₁ q₂ : V}
    (hp₁ : p₁ ∈ (integerRep : V)) (hp₂ : p₂ ∈ (integerRep : V))
    (hq₁ : q₁ ∈ (integerRep : V)) (hq₂ : q₂ ∈ (integerRep : V))
    (hp : ⟨p₁, p₂⟩ₖ ∈ (integerRel : V)) (hq : ⟨q₁, q₂⟩ₖ ∈ (integerRel : V)) :
    ⟨integerMulRep p₁ q₁, integerMulRep p₂ q₂⟩ₖ ∈ (integerRel : V) := by
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
  obtain ⟨c₁, hc₁, d₁, hd₁, rfl⟩ := mem_prod_iff.mp hq₁
  obtain ⟨c₂, hc₂, d₂, hd₂, rfl⟩ := mem_prod_iff.mp hq₂
  let A₁ : NatSet V := ⟨a₁, ha₁⟩; let B₁ : NatSet V := ⟨b₁, hb₁⟩
  let A₂ : NatSet V := ⟨a₂, ha₂⟩; let B₂ : NatSet V := ⟨b₂, hb₂⟩
  let C₁ : NatSet V := ⟨c₁, hc₁⟩; let D₁ : NatSet V := ⟨d₁, hd₁⟩
  let C₂ : NatSet V := ⟨c₂, hc₂⟩; let D₂ : NatSet V := ⟨d₂, hd₂⟩
  have h1 : A₁ + B₂ = A₂ + B₁ := NatSet.ext (kpair_mem_integerRel_iff.mp hp).2.2.2.2
  have h2 : C₁ + D₂ = C₂ + D₁ := NatSet.ext (kpair_mem_integerRel_iff.mp hq).2.2.2.2
  have hL : (A₁ * C₁ + B₁ * D₁) + (A₂ * D₁ + B₂ * C₁) =
      (A₂ * C₁ + B₂ * D₁) + (A₁ * D₁ + B₁ * C₁) := by
    calc (A₁ * C₁ + B₁ * D₁) + (A₂ * D₁ + B₂ * C₁)
        = (A₁ + B₂) * C₁ + (A₂ + B₁) * D₁ := by ring
      _ = (A₂ + B₁) * C₁ + (A₁ + B₂) * D₁ := by rw [h1]
      _ = (A₂ * C₁ + B₂ * D₁) + (A₁ * D₁ + B₁ * C₁) := by ring
  have hR : (A₂ * C₁ + B₂ * D₁) + (A₂ * D₂ + B₂ * C₂) =
      (A₂ * C₂ + B₂ * D₂) + (A₂ * D₁ + B₂ * C₁) := by
    calc (A₂ * C₁ + B₂ * D₁) + (A₂ * D₂ + B₂ * C₂)
        = A₂ * (C₁ + D₂) + B₂ * (C₂ + D₁) := by ring
      _ = A₂ * (C₂ + D₁) + B₂ * (C₁ + D₂) := by rw [h2]
      _ = (A₂ * C₂ + B₂ * D₂) + (A₂ * D₁ + B₂ * C₁) := by ring
  have hr1 : ⟨integerMulRep ⟨a₁, b₁⟩ₖ ⟨c₁, d₁⟩ₖ, integerMulRep ⟨a₂, b₂⟩ₖ ⟨c₁, d₁⟩ₖ⟩ₖ ∈
      (integerRel : V) := by
    simpa [integerMulRep] using kpair_mem_integerRel_iff.mpr
      ⟨ordAdd_mem_ω (ordMul_mem_ω ha₁ hc₁) (ordMul_mem_ω hb₁ hd₁),
       ordAdd_mem_ω (ordMul_mem_ω ha₁ hd₁) (ordMul_mem_ω hb₁ hc₁),
       ordAdd_mem_ω (ordMul_mem_ω ha₂ hc₁) (ordMul_mem_ω hb₂ hd₁),
       ordAdd_mem_ω (ordMul_mem_ω ha₂ hd₁) (ordMul_mem_ω hb₂ hc₁),
       congrArg NatSet.val hL⟩
  have hr2 : ⟨integerMulRep ⟨a₂, b₂⟩ₖ ⟨c₁, d₁⟩ₖ, integerMulRep ⟨a₂, b₂⟩ₖ ⟨c₂, d₂⟩ₖ⟩ₖ ∈
      (integerRel : V) := by
    simpa [integerMulRep] using kpair_mem_integerRel_iff.mpr
      ⟨ordAdd_mem_ω (ordMul_mem_ω ha₂ hc₁) (ordMul_mem_ω hb₂ hd₁),
       ordAdd_mem_ω (ordMul_mem_ω ha₂ hd₁) (ordMul_mem_ω hb₂ hc₁),
       ordAdd_mem_ω (ordMul_mem_ω ha₂ hc₂) (ordMul_mem_ω hb₂ hd₂),
       ordAdd_mem_ω (ordMul_mem_ω ha₂ hd₂) (ordMul_mem_ω hb₂ hc₂),
       congrArg NatSet.val hR⟩
  exact integerRel_isEquivalenceOn.transitive _ (integerMulRep_mem hp₁ hq₁)
    _ (integerMulRep_mem hp₂ hq₁) _ (integerMulRep_mem hp₂ hq₂) hr1 hr2

private lemma integerNegRep_mem {p : V} (hp : p ∈ (integerRep : V)) :
    integerNegRep p ∈ (integerRep : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  simpa [integerNegRep, integerRep] using kpair_mem_iff.mpr ⟨hb, ha⟩

private lemma integerNegRep_compat {p q : V}
    (hp : p ∈ (integerRep : V)) (hq : q ∈ (integerRep : V))
    (hpq : ⟨p, q⟩ₖ ∈ (integerRel : V)) :
    ⟨integerNegRep p, integerNegRep q⟩ₖ ∈ (integerRel : V) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_prod_iff.mp hq
  have h : (⟨a, ha⟩ : NatSet V) + ⟨d, hd⟩ = ⟨c, hc⟩ + ⟨b, hb⟩ :=
    NatSet.ext (kpair_mem_integerRel_iff.mp hpq).2.2.2.2
  have h' : (⟨b, hb⟩ : NatSet V) + ⟨c, hc⟩ = ⟨d, hd⟩ + ⟨a, ha⟩ := by
    calc (⟨b, hb⟩ : NatSet V) + ⟨c, hc⟩ = ⟨c, hc⟩ + ⟨b, hb⟩ := by ring
      _ = ⟨a, ha⟩ + ⟨d, hd⟩ := h.symm
      _ = ⟨d, hd⟩ + ⟨a, ha⟩ := by ring
  simpa [integerNegRep] using kpair_mem_integerRel_iff.mpr
    ⟨hb, ha, hd, hc, congrArg NatSet.val h'⟩

noncomputable def integerAdd (x y : V) : V :=
  quotientLift₂ integerRel integerRep integerAddRep x y

noncomputable def integerMul (x y : V) : V :=
  quotientLift₂ integerRel integerRep integerMulRep x y

noncomputable def integerNeg (x : V) : V :=
  quotientLift integerRel integerRep integerNegRep x

instance integerAdd.definable : ℒₛₑₜ-function₂[V] integerAdd := by
  unfold integerAdd; definability

instance integerMul.definable : ℒₛₑₜ-function₂[V] integerMul := by
  unfold integerMul; definability

instance integerNeg.definable : ℒₛₑₜ-function₁[V] integerNeg := by
  unfold integerNeg; definability

lemma integerAdd_mem_integers {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerAdd x y ∈ (integers : V) :=
  integerRel_isEquivalenceOn.quotientLift₂_mem_quotientSet
    integerRel_isEquivalenceOn integerRel_isEquivalenceOn
    (fun _ hu _ hv ↦ integerAddRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ integerAddRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂) hx hy

lemma integerMul_mem_integers {x y : V} (hx : x ∈ (integers : V)) (hy : y ∈ (integers : V)) :
    integerMul x y ∈ (integers : V) :=
  integerRel_isEquivalenceOn.quotientLift₂_mem_quotientSet
    integerRel_isEquivalenceOn integerRel_isEquivalenceOn
    (fun _ hu _ hv ↦ integerMulRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ integerMulRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂) hx hy

lemma integerNeg_mem_integers {x : V} (hx : x ∈ (integers : V)) :
    integerNeg x ∈ (integers : V) :=
  integerRel_isEquivalenceOn.quotientLift_mem_quotientSet integerRel_isEquivalenceOn
    (fun _ hu ↦ integerNegRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ integerNegRep_compat hu₁ hu₂ h) hx

lemma integerAdd_eq {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V)) :
    integerAdd (integerMk a b) (integerMk c d) = integerMk (ordAdd a c) (ordAdd b d) := by
  rw [integerAdd, integerMk, integerMk, integerRel_isEquivalenceOn.quotientLift₂_eq_eqClass
    integerRel_isEquivalenceOn integerRel_isEquivalenceOn
    (fun _ hu _ hv ↦ integerAddRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ integerAddRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂)
    (kpair_mem_iff.mpr ⟨ha, hb⟩) (kpair_mem_iff.mpr ⟨hc, hd⟩)]
  simp [integerMk, integerAddRep]

lemma integerMul_eq {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V)) :
    integerMul (integerMk a b) (integerMk c d) =
      integerMk (ordAdd (ordMul a c) (ordMul b d)) (ordAdd (ordMul a d) (ordMul b c)) := by
  rw [integerMul, integerMk, integerMk, integerRel_isEquivalenceOn.quotientLift₂_eq_eqClass
    integerRel_isEquivalenceOn integerRel_isEquivalenceOn
    (fun _ hu _ hv ↦ integerMulRep_mem hu hv)
    (fun _ hu₁ _ hu₂ _ hv₁ _ hv₂ h₁ h₂ ↦ integerMulRep_compat hu₁ hu₂ hv₁ hv₂ h₁ h₂)
    (kpair_mem_iff.mpr ⟨ha, hb⟩) (kpair_mem_iff.mpr ⟨hc, hd⟩)]
  simp [integerMk, integerMulRep]

lemma integerNeg_eq {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    integerNeg (integerMk a b) = integerMk b a := by
  rw [integerNeg, integerMk, integerRel_isEquivalenceOn.quotientLift_eq_eqClass
    integerRel_isEquivalenceOn
    (fun _ hu ↦ integerNegRep_mem hu)
    (fun _ hu₁ _ hu₂ h ↦ integerNegRep_compat hu₁ hu₂ h)
    (kpair_mem_iff.mpr ⟨ha, hb⟩)]
  simp [integerMk, integerNegRep]

/-- Order relation `x ≤ y` on `integers`. -/
def integerLE (x y : V) : Prop :=
  ∃ a ∈ (ω : V), ∃ b ∈ (ω : V), ∃ c ∈ (ω : V), ∃ d ∈ (ω : V),
    x = integerMk a b ∧ y = integerMk c d ∧ ordAdd a d ⊆ ordAdd c b

/-- Strict order relation `x < y` on `integers`. -/
def integerLT (x y : V) : Prop :=
  ∃ a ∈ (ω : V), ∃ b ∈ (ω : V), ∃ c ∈ (ω : V), ∃ d ∈ (ω : V),
    x = integerMk a b ∧ y = integerMk c d ∧ ordAdd a d ∈ ordAdd c b

instance integerLE.definable : ℒₛₑₜ-relation[V] integerLE := by
  unfold integerLE; definability

instance integerLT.definable : ℒₛₑₜ-relation[V] integerLT := by
  unfold integerLT; definability

lemma integerLE_mk_iff {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V)) :
    integerLE (integerMk a b) (integerMk c d) ↔ ordAdd a d ⊆ ordAdd c b := by
  refine ⟨?_, fun h ↦ ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, h⟩⟩
  rintro ⟨a', ha', b', hb', c', hc', d', hd', h1, h2, hle⟩
  let A : NatSet V := ⟨a, ha⟩; let B : NatSet V := ⟨b, hb⟩
  let C : NatSet V := ⟨c, hc⟩; let D : NatSet V := ⟨d, hd⟩
  let A' : NatSet V := ⟨a', ha'⟩; let B' : NatSet V := ⟨b', hb'⟩
  let C' : NatSet V := ⟨c', hc'⟩; let D' : NatSet V := ⟨d', hd'⟩
  have heq1 : A + B' = A' + B := NatSet.ext ((integerMk_eq_iff ha hb ha' hb').mp h1)
  have heq2 : C + D' = C' + D := NatSet.ext ((integerMk_eq_iff hc hd hc' hd').mp h2)
  have hle' : A' + D' ≤ C' + B' := hle
  have hsum : (A + D) + (B' + C') ≤ (C + B) + (B' + C') := by
    calc (A + D) + (B' + C') = (A + B') + (C' + D) := by ring
      _ = (A' + B) + (C + D') := by rw [heq1, ← heq2]
      _ = (A' + D') + (C + B) := by ring
      _ ≤ (C' + B') + (C + B) := add_le_add hle' (le_refl (C + B))
      _ = (C + B) + (B' + C') := by ring
  exact NatSet.le_of_add_le_add_right hsum

lemma integerLT_mk_iff {a b c d : V}
    (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) (hc : c ∈ (ω : V)) (hd : d ∈ (ω : V)) :
    integerLT (integerMk a b) (integerMk c d) ↔ ordAdd a d ∈ ordAdd c b := by
  refine ⟨?_, fun h ↦ ⟨a, ha, b, hb, c, hc, d, hd, rfl, rfl, h⟩⟩
  rintro ⟨a', ha', b', hb', c', hc', d', hd', h1, h2, hlt⟩
  let A : NatSet V := ⟨a, ha⟩; let B : NatSet V := ⟨b, hb⟩
  let C : NatSet V := ⟨c, hc⟩; let D : NatSet V := ⟨d, hd⟩
  let A' : NatSet V := ⟨a', ha'⟩; let B' : NatSet V := ⟨b', hb'⟩
  let C' : NatSet V := ⟨c', hc'⟩; let D' : NatSet V := ⟨d', hd'⟩
  have heq1 : A + B' = A' + B := NatSet.ext ((integerMk_eq_iff ha hb ha' hb').mp h1)
  have heq2 : C + D' = C' + D := NatSet.ext ((integerMk_eq_iff hc hd hc' hd').mp h2)
  have hlt' : A' + D' < C' + B' := hlt
  have hsum : (A + D) + (B' + C') < (C + B) + (B' + C') := by
    calc (A + D) + (B' + C') = (A + B') + (C' + D) := by ring
      _ = (A' + B) + (C + D') := by rw [heq1, ← heq2]
      _ = (A' + D') + (C + B) := by ring
      _ < (C' + B') + (C + B) := add_lt_add_of_lt_of_le hlt' (le_refl (C + B))
      _ = (C + B) + (B' + C') := by ring
  exact NatSet.lt_of_add_lt_add_right hsum

/-! ### Bundled internal integers `IntSet V` -/

/-- Elements of `integers` inside `V`, equipped with `CommRing`, `LinearOrder`, and
`IsStrictOrderedRing`. -/
@[ext]
structure IntSet (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] where
  val : V
  mem : val ∈ (integers : V)

namespace IntSet

noncomputable def mkPair (a b : NatSet V) : IntSet V :=
  ⟨integerMk a.val b.val, integerMk_mem_integers a.mem b.mem⟩

lemma exists_mkPair (x : IntSet V) : ∃ a b : NatSet V, x = mkPair a b := by
  obtain ⟨a, ha, b, hb, hEq⟩ := exists_integerMk_of_mem_integers x.mem
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, IntSet.ext hEq⟩

lemma mkPair_eq_iff {a b c d : NatSet V} : mkPair a b = mkPair c d ↔ a + d = c + b := by
  simp only [IntSet.ext_iff, mkPair, integerMk_eq_iff a.mem b.mem c.mem d.mem,
    NatSet.ext_iff, NatSet.add_val]

noncomputable instance : Zero (IntSet V) := ⟨⟨integerOfNat 0, integerOfNat_mem_integers zero_mem_ω⟩⟩
noncomputable instance : One (IntSet V) := ⟨⟨integerOfNat 1, integerOfNat_mem_integers one_mem_ω⟩⟩
noncomputable instance : Add (IntSet V) :=
  ⟨fun x y ↦ ⟨integerAdd x.val y.val, integerAdd_mem_integers x.mem y.mem⟩⟩
noncomputable instance : Mul (IntSet V) :=
  ⟨fun x y ↦ ⟨integerMul x.val y.val, integerMul_mem_integers x.mem y.mem⟩⟩
noncomputable instance : Neg (IntSet V) :=
  ⟨fun x ↦ ⟨integerNeg x.val, integerNeg_mem_integers x.mem⟩⟩

@[simp] lemma zero_val : (0 : IntSet V).val = integerOfNat 0 := rfl
@[simp] lemma one_val : (1 : IntSet V).val = integerOfNat 1 := rfl
@[simp] lemma add_val (x y : IntSet V) : (x + y).val = integerAdd x.val y.val := rfl
@[simp] lemma mul_val (x y : IntSet V) : (x * y).val = integerMul x.val y.val := rfl
@[simp] lemma neg_val (x : IntSet V) : (-x).val = integerNeg x.val := rfl

lemma zero_eq_mkPair : (0 : IntSet V) = mkPair 0 0 := rfl
lemma one_eq_mkPair : (1 : IntSet V) = mkPair 1 0 := rfl

lemma add_mkPair (a b c d : NatSet V) : mkPair a b + mkPair c d = mkPair (a + c) (b + d) :=
  IntSet.ext (integerAdd_eq a.mem b.mem c.mem d.mem)

lemma mul_mkPair (a b c d : NatSet V) :
    mkPair a b * mkPair c d = mkPair (a * c + b * d) (a * d + b * c) :=
  IntSet.ext (integerMul_eq a.mem b.mem c.mem d.mem)

lemma neg_mkPair (a b : NatSet V) : -mkPair a b = mkPair b a :=
  IntSet.ext (integerNeg_eq a.mem b.mem)

noncomputable instance : CommRing (IntSet V) where
  add_assoc x y z := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [add_mkPair, mkPair_eq_iff]; ring
  zero_add x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [zero_eq_mkPair, add_mkPair, mkPair_eq_iff]; ring
  add_zero x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [zero_eq_mkPair, add_mkPair, mkPair_eq_iff]; ring
  add_comm x y := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    simp only [add_mkPair, mkPair_eq_iff]; ring
  neg_add_cancel x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [neg_mkPair, add_mkPair, zero_eq_mkPair, mkPair_eq_iff]; ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [add_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  right_distrib x y z := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [add_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  zero_mul x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [zero_eq_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  mul_zero x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [zero_eq_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  mul_assoc x y z := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [mul_mkPair, mkPair_eq_iff]; ring
  one_mul x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [one_eq_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  mul_one x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    simp only [one_eq_mkPair, mul_mkPair, mkPair_eq_iff]; ring
  mul_comm x y := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    simp only [mul_mkPair, mkPair_eq_iff]; ring

instance : LE (IntSet V) := ⟨fun x y ↦ integerLE x.val y.val⟩
instance : LT (IntSet V) := ⟨fun x y ↦ integerLT x.val y.val⟩

lemma le_mkPair_iff {a b c d : NatSet V} : mkPair a b ≤ mkPair c d ↔ a + d ≤ c + b :=
  integerLE_mk_iff a.mem b.mem c.mem d.mem

lemma lt_mkPair_iff {a b c d : NatSet V} : mkPair a b < mkPair c d ↔ a + d < c + b :=
  integerLT_mk_iff a.mem b.mem c.mem d.mem

noncomputable instance : LinearOrder (IntSet V) where
  le_refl x := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair; rw [le_mkPair_iff]
  le_trans x y z h₁ h₂ := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    rw [le_mkPair_iff] at h₁ h₂ ⊢
    have hsum : (a + f) + (c + d) ≤ (e + b) + (c + d) := by
      calc (a + f) + (c + d) = (a + d) + (c + f) := by ring
        _ ≤ (c + b) + (e + d) := add_le_add h₁ h₂
        _ = (e + b) + (c + d) := by ring
    exact NatSet.le_of_add_le_add_right hsum
  le_antisymm x y h₁ h₂ := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    rw [le_mkPair_iff] at h₁ h₂; rw [mkPair_eq_iff]; exact le_antisymm h₁ h₂
  le_total x y := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    simp only [le_mkPair_iff]; exact le_total _ _
  lt_iff_le_not_ge x y := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    simp only [le_mkPair_iff, lt_mkPair_iff]; exact lt_iff_le_not_ge
  toDecidableLE := Classical.decRel _

private lemma mul_lt_mul_of_pos_left_aux {x y z : IntSet V} (hx : 0 < x) (hyz : y < z) :
    x * y < x * z := by
  obtain ⟨a, b, rfl⟩ := x.exists_mkPair
  obtain ⟨c, d, rfl⟩ := y.exists_mkPair
  obtain ⟨e, f, rfl⟩ := z.exists_mkPair
  rw [zero_eq_mkPair, lt_mkPair_iff] at hx
  rw [lt_mkPair_iff] at hyz
  have hba : b < a := by simpa using hx
  obtain ⟨m, hm⟩ := NatSet.exists_add_of_le (le_of_lt hba)
  have hmpos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := le_antisymm (not_lt.mp h0) (NatSet.le_def.mpr (by simp [zero_def]))
    rw [hm0, add_zero] at hm
    exact ne_of_lt hba hm
  obtain ⟨n, hn⟩ := NatSet.exists_add_of_le (le_of_lt hyz)
  have hnpos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := le_antisymm (not_lt.mp h0) (NatSet.le_def.mpr (by simp [zero_def]))
    rw [hn0, add_zero] at hn
    exact ne_of_lt hyz hn
  have hmn : 0 < m * n := mul_pos hmpos hnpos
  simp only [mul_mkPair, lt_mkPair_iff]
  have heq : (a * c + b * d) + (a * f + b * e) + m * n = (a * e + b * f) + (a * d + b * c) := by
    calc (a * c + b * d) + (a * f + b * e) + m * n
        = (b + m) * c + b * d + (b + m) * f + b * e + m * n := by rw [← hm]; ring
      _ = b * (c + f) + b * (d + e) + m * (c + f + n) := by ring
      _ = b * (c + f) + b * (d + e) + m * (e + d) := by rw [hn]
      _ = (b + m) * e + b * f + (b + m) * d + b * c := by ring
      _ = (a * e + b * f) + (a * d + b * c) := by rw [hm]; ring
  rw [← heq]
  exact lt_add_of_pos_right _ hmn

noncomputable instance : IsStrictOrderedRing (IntSet V) where
  add_le_add_left x y h z := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [add_mkPair, le_mkPair_iff] at h ⊢
    calc (a + e) + (d + f) = (a + d) + (e + f) := by ring
      _ ≤ (c + b) + (e + f) := add_le_add h (le_refl (e + f))
      _ = (c + e) + (b + f) := by ring
  le_of_add_le_add_left x y z h := by
    obtain ⟨a, b, rfl⟩ := x.exists_mkPair
    obtain ⟨c, d, rfl⟩ := y.exists_mkPair
    obtain ⟨e, f, rfl⟩ := z.exists_mkPair
    simp only [add_mkPair, le_mkPair_iff] at h ⊢
    have hsum : (c + f) + (a + b) ≤ (e + d) + (a + b) := by
      calc (c + f) + (a + b) = (a + c) + (b + f) := by ring
        _ ≤ (a + e) + (b + d) := h
        _ = (e + d) + (a + b) := by ring
    exact NatSet.le_of_add_le_add_right hsum
  zero_le_one := by
    rw [zero_eq_mkPair, one_eq_mkPair, le_mkPair_iff]; simp
  exists_pair_ne := ⟨0, 1, fun h ↦ by
    rw [zero_eq_mkPair, one_eq_mkPair, mkPair_eq_iff] at h
    simp at h⟩
  mul_lt_mul_of_pos_left _ hx _ _ hyz := mul_lt_mul_of_pos_left_aux hx hyz
  mul_lt_mul_of_pos_right x hx y z hyz := by
    rw [mul_comm y x, mul_comm z x]
    exact mul_lt_mul_of_pos_left_aux hx hyz

lemma ofNat_mkPair (n : NatSet V) :
    (⟨integerOfNat n.val, integerOfNat_mem_integers n.mem⟩ : IntSet V) = mkPair n 0 := rfl

lemma eq_ofNat_or_neg_ofNat (x : IntSet V) :
    ∃ n : NatSet V, x = mkPair n 0 ∨ x = -mkPair n 0 := by
  obtain ⟨a, b, rfl⟩ := x.exists_mkPair
  rcases le_total b a with h | h
  · obtain ⟨n, hn⟩ := NatSet.exists_add_of_le h
    exact ⟨n, Or.inl (mkPair_eq_iff.mpr (by rw [add_zero, add_comm, hn]))⟩
  · obtain ⟨n, hn⟩ := NatSet.exists_add_of_le h
    exact ⟨n, Or.inr (by rw [neg_mkPair, mkPair_eq_iff, zero_add, hn])⟩

end IntSet

end FFL.FirstOrder.SetTheory
