module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic

@[expose] public section
/-!

# Multiset

-/

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Mulltiset is a finitely supported mapping in $\mathbb{N} \to \mathbb{N}$ -/
def IsMultiset (s : V) : Prop := IsMapping s ∧ 0 ∉ range s

def _root_.FFL.FirstOrder.Arithmetic.isMultisetDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. !isMappingDef s ∧ ∃ r <⁺ 2 * s, !rangeDef r s ∧ 0 ∉ r”

instance isMultiset_defined : 𝚺ᴬ₀-Predicate[V] IsMultiset via isMultisetDef :=
  .mk fun v ↦ by simp [isMultisetDef, IsMultiset]

instance isMultiset_definable : 𝚺ᴬ₀-Predicate[V] IsMultiset :=
  isMultiset_defined.to_definable

instance isMultiset_definable'
    (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) : ℌ-Predicate[V] IsMultiset :=
  isMultiset_definable.of_zero

namespace IsMultiset

@[simp] lemma emptyset : IsMultiset (∅ : V) := ⟨by simp, by simp⟩

noncomputable abbrev count (s x : V) : V := IsMapping.zget s x

@[simp] lemma count_emptyset (x : V) : count (∅ : V) x = 0 := by
  simp [count, IsMapping.zget]

lemma count_le (s x : V) : count s x ≤ s := by
  by_cases h : IsMapping s ∧ x ∈ domain s
  · exact le_trans (le_pair_right x (count s x))
      (le_of_lt (lt_of_mem (h.1.zget_mem h.2)))
  · simp [count, IsMapping.zget_prop_not (not_and_or.mp h)]

noncomputable def union (s t : V) : V :=
  let f := fun x ↦ ⟪x, count s x + count t x⟫
  have : 𝚺ᴬ₁-Function₁ f := by definability
  hfsImage f (domain s ∪ domain t)

scoped infix:65 " +ₘ " => IsMultiset.union

lemma mem_union_iff {s t p : V} :
    p ∈ s +ₘ t ↔ ∃ x ∈ domain s ∪ domain t, p = ⟪x, count s x + count t x⟫ := by
  let f := fun x ↦ ⟪x, count s x + count t x⟫
  have : 𝚺ᴬ₁-Function₁ f := by definability
  simpa [union, f] using (mem_hfsImage_iff (f := f) (s := domain s ∪ domain t) (y := p))

lemma pair_mem_union_iff {s t x y : V} :
    ⟪x, y⟫ ∈ s +ₘ t ↔ x ∈ domain s ∪ domain t ∧ y = count s x + count t x := by
  constructor
  · intro h
    obtain ⟨z, hz, hp⟩ := mem_union_iff.mp h
    obtain ⟨rfl, hy⟩ := pair_ext_iff.mp hp
    exact ⟨hz, hy⟩
  · rintro ⟨hx, rfl⟩
    exact mem_union_iff.mpr ⟨x, hx, rfl⟩

@[simp] lemma domain_union (s t : V) : domain (s +ₘ t) = domain s ∪ domain t :=
  mem_ext (by simp [mem_domain_iff, pair_mem_union_iff])

lemma union_isMapping (s t : V) : IsMapping (s +ₘ t) := by
  intro x hx
  have hdom : x ∈ domain s ∪ domain t := by simpa [domain_union] using hx
  exact ExistsUnique.intro (count s x + count t x)
    (pair_mem_union_iff.mpr ⟨hdom, rfl⟩)
    (fun y hy ↦ (pair_mem_union_iff.mp hy).2)

@[simp] lemma count_union (s t x : V) : count (s +ₘ t) x = count s x + count t x := by
  by_cases hx : x ∈ domain s ∪ domain t
  · exact (union_isMapping s t).zget_eq_of_mem (pair_mem_union_iff.mpr ⟨hx, rfl⟩)
  · have h₁ : x ∉ domain s := fun h ↦ hx (mem_cup_iff.mpr (Or.inl h))
    have h₂ : x ∉ domain t := fun h ↦ hx (mem_cup_iff.mpr (Or.inr h))
    have h₃ : x ∉ domain (s +ₘ t) := by simpa only [domain_union] using hx
    simp [count, IsMapping.zget_prop_not (Or.inr h₁),
      IsMapping.zget_prop_not (Or.inr h₂),
      IsMapping.zget_prop_not (Or.inr h₃)]

lemma count_ne_zero_of_mem_domain {s x : V} (h : IsMultiset s) (hx : x ∈ domain s) :
    count s x ≠ 0 := by
  intro hz
  exact h.2 (mem_range_iff.mpr ⟨x, by simpa [count, hz] using h.1.zget_mem hx⟩)

lemma mem_domain_iff_count_ne_zero {s x : V} (h : IsMultiset s) :
    x ∈ domain s ↔ count s x ≠ 0 := by
  constructor
  · exact count_ne_zero_of_mem_domain h
  · intro hn
    by_contra hx
    exact hn (IsMapping.zget_prop_not (Or.inr hx))

lemma pair_mem_iff_count {s x y : V} (h : IsMultiset s) :
    ⟪x, y⟫ ∈ s ↔ count s x = y ∧ count s x ≠ 0 := by
  constructor
  · intro hp
    exact ⟨h.1.zget_eq_of_mem hp,
      count_ne_zero_of_mem_domain h (mem_domain_of_pair_mem hp)⟩
  · rintro ⟨hy, hn⟩
    have hx := (mem_domain_iff_count_ne_zero h).mpr hn
    simpa [count, hy] using h.1.zget_mem hx

lemma ext {s t : V} (hs : IsMultiset s) (ht : IsMultiset t)
    (h : ∀ x, count s x = count t x) : s = t := by
  apply mem_ext
  intro p
  have hp : ⟪π₁ p, π₂ p⟫ ∈ s ↔ ⟪π₁ p, π₂ p⟫ ∈ t := by
    rw [pair_mem_iff_count hs, pair_mem_iff_count ht, h (π₁ p)]
  simpa only [pair_unpair] using hp

lemma union_isMultiset {s t : V} (hs : IsMultiset s) (ht : IsMultiset t) :
    IsMultiset (s +ₘ t) := by
  constructor
  · exact union_isMapping s t
  · intro hz
    obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    obtain ⟨hdom, hadd⟩ := pair_mem_union_iff.mp hx
    rcases mem_cup_iff.mp hdom with hxs | hxt
    · have hne := count_ne_zero_of_mem_domain hs hxs
      have hpos : 0 < count s x + count t x :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (by simp)
      exact (ne_of_gt hpos) hadd.symm
    · have hne := count_ne_zero_of_mem_domain ht hxt
      have hpos : 0 < count s x + count t x :=
        lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (by simp)
      exact (ne_of_gt hpos) hadd.symm

@[simp] lemma union_empty {s : V} (hs : IsMultiset s) : s +ₘ ∅ = s :=
  ext (union_isMultiset hs emptyset) hs (fun x ↦ by simp)

@[simp] lemma empty_union {s : V} (hs : IsMultiset s) : (∅ : V) +ₘ s = s :=
  ext (union_isMultiset emptyset hs) hs (fun x ↦ by simp)

lemma union_comm {s t : V} (hs : IsMultiset s) (ht : IsMultiset t) :
    s +ₘ t = t +ₘ s :=
  ext (union_isMultiset hs ht) (union_isMultiset ht hs) (fun x ↦ by simp [add_comm])

lemma union_assoc {s t u : V} (hs : IsMultiset s) (ht : IsMultiset t)
    (hu : IsMultiset u) : (s +ₘ t) +ₘ u = s +ₘ (t +ₘ u) :=
  ext (union_isMultiset (union_isMultiset hs ht) hu)
    (union_isMultiset hs (union_isMultiset ht hu)) (fun x ↦ by simp [add_assoc])

def _root_.FFL.FirstOrder.Arithmetic.multisetUnionDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “u s t. ∃ ds <⁺ 2 * s, !domainDef ds s ∧ ∃ dt <⁺ 2 * t, !domainDef dt t ∧
    ∃ d <⁺ 2 * (ds + dt), !unionDef d ds dt ∧
      (∀ p ∈' u, ∃ x ∈' d, ∃ a <⁺ s, !zgetDef a s x ∧ ∃ b <⁺ t,
        !zgetDef b t x ∧ !pairDef p x (a + b)) ∧
      (∀ x ∈' d, ∃ a <⁺ s, !zgetDef a s x ∧ ∃ b <⁺ t,
        !zgetDef b t x ∧ ∃ p ∈' u, !pairDef p x (a + b))”

private lemma union_graph {u s t : V} :
    (∃ ds ≤ 2 * s, ds = domain s ∧ ∃ dt ≤ 2 * t, dt = domain t ∧
      ∃ d ≤ 2 * (ds + dt), d = ds ∪ dt ∧
        (∀ p ∈ u, ∃ x ∈ d, ∃ a ≤ s, a = count s x ∧ ∃ b ≤ t,
          b = count t x ∧ p = ⟪x, a + b⟫) ∧
        (∀ x ∈ d, ∃ a ≤ s, a = count s x ∧ ∃ b ≤ t,
          b = count t x ∧ ∃ p ∈ u, p = ⟪x, a + b⟫)) ↔ u = s +ₘ t := by
  constructor
  · rintro ⟨_, _, rfl, _, _, rfl, _, _, rfl, h₁, h₂⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, a, _, rfl, b, _, rfl, rfl⟩ := h₁ p hp
      exact mem_union_iff.mpr ⟨x, hx, rfl⟩
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_union_iff.mp hp
      obtain ⟨_, _, rfl, _, _, rfl, p, hp, rfl⟩ := h₂ x hx
      exact hp
  · rintro rfl
    exact ⟨domain s, by simp, rfl, domain t, by simp, rfl,
      domain s ∪ domain t, by simp, rfl,
      fun p hp ↦ by
        obtain ⟨x, hx, rfl⟩ := mem_union_iff.mp hp
        exact ⟨x, hx, count s x, count_le s x, rfl,
          count t x, count_le t x, rfl, rfl⟩,
      fun x hx ↦ ⟨count s x, count_le s x, rfl,
        count t x, count_le t x, rfl, ⟪x, count s x + count t x⟫,
        mem_union_iff.mpr ⟨x, hx, rfl⟩, rfl⟩⟩

instance union_defined : 𝚺ᴬ₀-Function₂ (union : V → V → V) via multisetUnionDef :=
  .mk fun v ↦ by simpa [multisetUnionDef] using union_graph (V := V) (u := v 0)

instance union_definable : 𝚺ᴬ₀-Function₂ (union : V → V → V) :=
  union_defined.to_definable


private lemma pair_count_le_log {s x : V} (hx : x ∈ domain s) :
    ⟪x, count s x⟫ ≤ log (s + 1) := by
  rcases mem_domain_iff.mp hx with ⟨y, hp⟩
  by_cases hs : IsMapping s
  · exact le_trans (le_log_of_mem (hs.zget_mem hx)) (log_monotone (by simp))
  · have hcount : count s x = 0 :=
      IsMapping.zget_prop_not (Or.inl hs)
    calc
      ⟪x, count s x⟫ = ⟪x, 0⟫ := by simp [hcount]
      _ ≤ ⟪x, y⟫ := pair_le_pair_right x (by simp)
      _ ≤ log (s + 1) := le_trans (le_log_of_mem hp) (log_monotone (by simp))

private lemma union_bound_exp (s t : V) :
    s +ₘ t < Exp.exp (2 * (log (s + 1) + log (t + 1)) + 1) := by
  apply lt_exp_iff.mpr
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_union_iff.mp hp
  have hmain : ⟪x, count s x + count t x⟫ ≤
      2 * (log (s + 1) + log (t + 1)) := by
    rcases mem_cup_iff.mp hx with hs | ht
    · by_cases ht : x ∈ domain t
      · calc
          ⟪x, count s x + count t x⟫ ≤
              2 * (⟪x, count s x⟫ + ⟪x, count t x⟫) :=
            pair_add_right_le x _ _
          _ ≤ 2 * (log (s + 1) + log (t + 1)) :=
            mul_le_mul_left (add_le_add (pair_count_le_log hs) (pair_count_le_log ht))
      · have hcount : count t x = 0 := IsMapping.zget_prop_not (Or.inr ht)
        simpa [hcount] using le_trans (pair_count_le_log hs)
          (le_trans (le_self_add : log (s + 1) ≤ log (s + 1) + log (t + 1)) le_two_mul_left)
    · by_cases hs : x ∈ domain s
      · calc
          ⟪x, count s x + count t x⟫ ≤
              2 * (⟪x, count s x⟫ + ⟪x, count t x⟫) :=
            pair_add_right_le x _ _
          _ ≤ 2 * (log (s + 1) + log (t + 1)) :=
            mul_le_mul_left (add_le_add (pair_count_le_log hs) (pair_count_le_log ht))
      · have hcount : count s x = 0 := IsMapping.zget_prop_not (Or.inr hs)
        simpa [hcount] using le_trans (pair_count_le_log ht)
          (le_trans (le_add_self : log (t + 1) ≤ log (s + 1) + log (t + 1)) le_two_mul_left)
  exact lt_of_le_of_lt hmain (by simp)

@[simp] lemma union_polybound (s t : V) :
    s +ₘ t ≤ 2 * (s + 1) ^ 2 * (t + 1) ^ 2 := by
  have hs : Exp.exp (log (s + 1)) ≤ s + 1 := exp_log_le_self (by simp)
  have ht : Exp.exp (log (t + 1)) ≤ t + 1 := exp_log_le_self (by simp)
  calc
    s +ₘ t ≤ Exp.exp (2 * (log (s + 1) + log (t + 1)) + 1) :=
      le_of_lt (union_bound_exp s t)
    _ = 2 * (Exp.exp (log (s + 1))) ^ 2 * (Exp.exp (log (t + 1))) ^ 2 := by
      simp [two_mul, exp_add, sq, add_mul, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ 2 * (s + 1) ^ 2 * (t + 1) ^ 2 := by
      exact mul_le_mul (mul_le_mul_left (sq_le_sq.mpr hs)) (sq_le_sq.mpr ht) (by simp) (by simp)

instance : Bounded₂ (union : V → V → V) :=
  ⟨‘s t. 2 * (s + 1)² * (t + 1)²’, fun _ ↦ by simp⟩

instance union_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (union : V → V → V) := union_definable.of_zero

end IsMultiset

end FFL.FirstOrder.Arithmetic
