module

public import Foundation.FirstOrder.Arithmetic.HFS.Basic

/-!
# Finite multisets in arithmetic

The representation by a finite graph of positive multiplicities is specific to this
formalization. It supports induction by deleting one occurrence and maps that are
injective on the support, as needed for coded LK sequents.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A finite map whose values are positive multiplicities. -/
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
  by_cases hs : IsMapping s
  · exact le_trans (le_log_of_mem (hs.zget_mem hx)) (log_monotone (by simp))
  · obtain ⟨y, hp⟩ := mem_domain_iff.mp hx
    have hcount : count s x = 0 := IsMapping.zget_prop_not (Or.inl hs)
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
    by_cases hs : x ∈ domain s
    · by_cases ht : x ∈ domain t
      · exact le_trans (pair_add_right_le x _ _)
          (mul_le_mul_left (add_le_add (pair_count_le_log hs) (pair_count_le_log ht)))
      · have hcount : count t x = 0 := IsMapping.zget_prop_not (Or.inr ht)
        simpa [hcount] using le_trans (pair_count_le_log hs)
          (le_trans (le_self_add : log (s + 1) ≤ log (s + 1) + log (t + 1)) le_two_mul_left)
    · have ht : x ∈ domain t := (mem_cup_iff.mp hx).resolve_left hs
      have hcount : count s x = 0 := IsMapping.zget_prop_not (Or.inr hs)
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
      gcongr <;> simp

instance : Bounded₂ (union : V → V → V) :=
  ⟨‘s t. 2 * (s + 1)² * (t + 1)²’, fun _ ↦ by simp⟩

instance union_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₂ (union : V → V → V) := union_definable.of_zero

lemma union_absolute (s t : ℕ) : ((s +ₘ t : ℕ) : V) = (s : V) +ₘ (t : V) := by
  have := DefinedFunction.sigmaZero_absolute_func V (k := 2)
      (f := fun v ↦ (v 0 : ℕ) +ₘ (v 1 : ℕ)) (f' := fun v ↦ (v 0 : V) +ₘ (v 1 : V))
      (φ := multisetUnionDef) union_defined union_defined ![s, t]
  simpa using this

section union

variable {s t u x : V}

lemma union_right_comm (hs : IsMultiset s) (ht : IsMultiset t) (hu : IsMultiset u) :
    (s +ₘ t) +ₘ u = (s +ₘ u) +ₘ t := by
  rw [union_assoc hs ht hu, union_comm ht hu, ← union_assoc hs hu ht]

lemma union_left_comm (hs : IsMultiset s) (ht : IsMultiset t) (hu : IsMultiset u) :
    s +ₘ (t +ₘ u) = t +ₘ (s +ₘ u) := by
  rw [← union_assoc hs ht hu, union_comm hs ht, union_assoc ht hs hu]

lemma mem_domain_of_count_pos (h : 0 < count s x) : x ∈ domain s := by
  by_contra hx
  have hz : count s x = 0 := IsMapping.zget_prop_not (Or.inr hx)
  exact (ne_of_gt h) hz

lemma count_pos_of_mem_domain (hs : IsMultiset s) (hx : x ∈ domain s) :
    0 < count s x :=
  pos_iff_ne_zero.mpr (count_ne_zero_of_mem_domain hs hx)

lemma union_eq_empty_iff (hs : IsMultiset s) (ht : IsMultiset t) :
    s +ₘ t = ∅ ↔ s = ∅ ∧ t = ∅ := by
  constructor
  · intro h
    have hcount : ∀ x, count s x + count t x = 0 := fun x ↦ by
      simpa [h] using (count_union s t x).symm
    exact ⟨ext hs emptyset fun x ↦ by have := hcount x; simp_all,
      ext ht emptyset fun x ↦ by have := hcount x; simp_all⟩
  · rintro ⟨rfl, rfl⟩
    simp

end union

section singleton

variable {s p x y : V}

noncomputable def singleton (x : V) : V := {⟪x, 1⟫}

scoped notation "⦃" x "⦄ₘ" => IsMultiset.singleton x

@[simp] lemma mem_singleton_iff : p ∈ ⦃x⦄ₘ ↔ p = ⟪x, 1⟫ := by
  simp [singleton]

@[simp] lemma domain_singleton (x : V) : domain (⦃x⦄ₘ : V) = {x} := by
  simp [singleton]

@[simp] lemma singleton_isMultiset (x : V) : IsMultiset (⦃x⦄ₘ : V) := by
  constructor
  · simp [singleton]
  intro hz
  obtain ⟨y, hy⟩ := mem_range_iff.mp hz
  have h1 : (0 : V) = 1 := (pair_ext_iff.mp (mem_singleton_iff.mp hy)).2
  exact zero_ne_one h1

lemma count_singleton (x y : V) : count (⦃x⦄ₘ : V) y = if y = x then 1 else 0 := by
  by_cases hy : y = x
  · subst hy
    have h : ⟪y, 1⟫ ∈ ⦃y⦄ₘ := mem_singleton_iff.mpr rfl
    simpa using (singleton_isMultiset y).1.zget_eq_of_mem h
  · have hdom : y ∉ domain (⦃x⦄ₘ : V) := by simp [hy]
    simp [hy, count, IsMapping.zget_prop_not (Or.inr hdom)]

@[simp] lemma count_singleton_self (x : V) : count (⦃x⦄ₘ : V) x = 1 := by
  simp [count_singleton]

@[simp] lemma singleton_inj : (⦃x⦄ₘ : V) = ⦃y⦄ₘ ↔ x = y := by
  simp [singleton]

@[simp] lemma singleton_ne_empty (x : V) : (⦃x⦄ₘ : V) ≠ ∅ := by
  intro h
  have : (⟪x, 1⟫ : V) ∈ (∅ : V) := h ▸ mem_singleton_iff.mpr rfl
  simp at this

def _root_.FFL.FirstOrder.Arithmetic.multisetSingletonDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “s x. ∃ p < s, !pairDef p x 1 ∧ !insertDef s p 0”

private lemma singleton_graph :
    (∃ p < s, p = ⟪x, 1⟫ ∧ s = insert p 0) ↔ s = ⦃x⦄ₘ := by
  constructor
  · rintro ⟨_, _, rfl, rfl⟩
    simp [singleton, singleton_eq_insert, emptyset_def]
  · rintro rfl
    exact ⟨⟪x, 1⟫, lt_of_mem (mem_singleton_iff.mpr rfl), rfl, by
      simp [singleton, singleton_eq_insert, emptyset_def]⟩

instance singleton_defined :
    𝚺ᴬ₀-Function₁ (singleton : V → V) via multisetSingletonDef :=
  .mk fun v ↦ by simpa [multisetSingletonDef] using singleton_graph (V := V) (s := v 0)

instance singleton_definable : 𝚺ᴬ₀-Function₁ (singleton : V → V) :=
  singleton_defined.to_definable

instance singleton_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (singleton : V → V) := singleton_definable.of_zero

lemma singleton_absolute (x : ℕ) : ((⦃x⦄ₘ : ℕ) : V) = ⦃(x : V)⦄ₘ := by
  have := DefinedFunction.sigmaZero_absolute_func V (k := 1)
      (f := fun v ↦ ⦃(v 0 : ℕ)⦄ₘ) (f' := fun v ↦ ⦃(v 0 : V)⦄ₘ)
      (φ := multisetSingletonDef) singleton_defined singleton_defined ![x]
  simpa using this

end singleton

section induction

variable {s x y p : V}

open Classical in
noncomputable def eraseOne (s x : V) : V :=
  if count s x ≤ 1 then bitRemove ⟪x, count s x⟫ s
  else insert ⟪x, count s x - 1⟫ (bitRemove ⟪x, count s x⟫ s)

private lemma mem_eraseOne_iff :
    p ∈ eraseOne s x ↔
      (p ∈ s ∧ p ≠ ⟪x, count s x⟫) ∨ (1 < count s x ∧ p = ⟪x, count s x - 1⟫) := by
  by_cases h1 : count s x ≤ 1
  · have hlt : ¬(1 < count s x) := not_lt.mpr h1
    simp [eraseOne, h1, hlt, and_comm]
  · have hlt : 1 < count s x := lt_of_not_ge h1
    simp [eraseOne, h1, hlt, or_comm, and_comm]

lemma eraseOne_isMultiset (hs : IsMultiset s) : IsMultiset (eraseOne s x) := by
  by_cases h1 : count s x ≤ 1
  · constructor
    · exact hs.1.of_subset (by simp [eraseOne, h1])
    intro hz
    obtain ⟨y, hy⟩ := mem_range_iff.mp hz
    have hmem : ⟪y, 0⟫ ∈ bitRemove ⟪x, count s x⟫ s := by simpa [eraseOne, h1] using hy
    exact hs.2 (mem_range_iff.mpr ⟨y, (mem_bitRemove_iff.mp hmem).2⟩)
  · have hlt : 1 < count s x := lt_of_not_ge h1
    have hnotdom : x ∉ domain (bitRemove ⟪x, count s x⟫ s) := by
      intro hx
      obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
      obtain ⟨hne, hmem⟩ := mem_bitRemove_iff.mp hy
      exact hne (congrArg (⟪x, ·⟫) (hs.1.zget_eq_of_mem hmem).symm)
    have hmap : IsMapping (eraseOne s x) := by
      simpa [eraseOne, h1] using (hs.1.of_subset (by simp)).insert (y := count s x - 1) hnotdom
    constructor
    · exact hmap
    intro hz
    obtain ⟨y, hy⟩ := mem_range_iff.mp hz
    rcases mem_eraseOne_iff.mp hy with ⟨hmem, _⟩ | ⟨_, heq⟩
    · exact hs.2 (mem_range_iff.mpr ⟨y, hmem⟩)
    · have hzero : count s x - 1 = 0 := (pair_ext_iff.mp heq).2.symm
      have : 0 < count s x - 1 := pos_sub_iff_lt.mpr hlt
      exact (ne_of_gt this) hzero

lemma count_eraseOne (hs : IsMultiset s) :
    count (eraseOne s x) y = if y = x then count s x - 1 else count s y := by
  have he : IsMultiset (eraseOne s x) := eraseOne_isMultiset hs
  by_cases hy : y = x
  · subst hy
    by_cases h1 : count s y ≤ 1
    · have hsub : count s y - 1 = 0 := sub_eq_zero_iff_le.mpr h1
      have hndom : y ∉ domain (eraseOne s y) := by
        intro hdom
        obtain ⟨c, hc⟩ := mem_domain_iff.mp hdom
        rcases mem_eraseOne_iff.mp hc with ⟨hmem, hne⟩ | ⟨hlt, _⟩
        · exact hne (congrArg (⟪y, ·⟫) (hs.1.zget_eq_of_mem hmem).symm)
        · exact (not_lt.mpr h1) hlt
      simp [hsub, count, IsMapping.zget_prop_not (Or.inr hndom)]
    · have hlt : 1 < count s y := lt_of_not_ge h1
      have hmem : ⟪y, count s y - 1⟫ ∈ eraseOne s y :=
        mem_eraseOne_iff.mpr (Or.inr ⟨hlt, rfl⟩)
      simpa using he.1.zget_eq_of_mem hmem
  · by_cases hdom : y ∈ domain s
    · have hmem : ⟪y, count s y⟫ ∈ eraseOne s x :=
        mem_eraseOne_iff.mpr (Or.inl ⟨hs.1.zget_mem hdom, fun h ↦ hy (pair_ext_iff.mp h).1⟩)
      simpa [hy] using he.1.zget_eq_of_mem hmem
    · have hndom : y ∉ domain (eraseOne s x) := by
        intro h
        obtain ⟨c, hc⟩ := mem_domain_iff.mp h
        rcases mem_eraseOne_iff.mp hc with ⟨hmem, _⟩ | ⟨_, heq⟩
        · exact hdom (mem_domain_of_pair_mem hmem)
        · exact hy (pair_ext_iff.mp heq).1
      simp [hy, count, IsMapping.zget_prop_not (Or.inr hdom),
        IsMapping.zget_prop_not (Or.inr hndom)]

lemma eraseOne_union_singleton (hs : IsMultiset s) (hx : x ∈ domain s) :
    eraseOne s x +ₘ ⦃x⦄ₘ = s := by
  apply ext (union_isMultiset (eraseOne_isMultiset hs) (singleton_isMultiset x)) hs
  intro y
  have hpos : 1 ≤ count s x := by simpa using succ_le_iff_lt.mpr (count_pos_of_mem_domain hs hx)
  by_cases hy : y = x
  · subst hy
    simp [count_eraseOne hs, sub_add_self_of_le hpos]
  · simp [count_eraseOne hs, count_singleton, hy]

lemma eraseOne_lt (hs : IsMultiset s) (hx : x ∈ domain s) : eraseOne s x < s := by
  have hmem : ⟪x, count s x⟫ ∈ s := hs.1.zget_mem hx
  by_cases h1 : count s x ≤ 1
  · simpa [eraseOne, h1] using bitRemove_lt_of_mem hmem
  · have hlt : 1 < count s x := lt_of_not_ge h1
    have hsublt : count s x - 1 < count s x := by
      have hadd : count s x - 1 + 1 = count s x := sub_add_self_of_le (le_of_lt hlt)
      calc count s x - 1 < count s x - 1 + 1 := by simp
        _ = count s x := hadd
    have hnotmem : ⟪x, count s x - 1⟫ ∉ bitRemove ⟪x, count s x⟫ s := by
      intro h
      have h2 := (mem_bitRemove_iff.mp h).2
      have heq := hs.1.zget_eq_of_mem h2
      exact (ne_of_lt hsublt) heq.symm
    have hexplt : Exp.exp ⟪x, count s x - 1⟫ < Exp.exp ⟪x, count s x⟫ :=
      exp_monotone.mpr (pair_lt_pair_right x hsublt)
    have hle : Exp.exp ⟪x, count s x⟫ ≤ s := exp_le_of_mem hmem
    have heq : eraseOne s x = s - Exp.exp ⟪x, count s x⟫ + Exp.exp ⟪x, count s x - 1⟫ := by
      simp only [eraseOne, h1, ↓reduceIte, insert_eq, bitInsert, hnotmem]
      simp [bitRemove, hmem]
    rw [heq]
    calc
      s - Exp.exp ⟪x, count s x⟫ + Exp.exp ⟪x, count s x - 1⟫
        < s - Exp.exp ⟪x, count s x⟫ + Exp.exp ⟪x, count s x⟫ := by
          simpa [add_comm] using add_lt_add_left hexplt (s - Exp.exp ⟪x, count s x⟫)
      _ = s := sub_add_self_of_le hle

variable {Γ : SigmaPiDelta} {P : V → Prop}

theorem induction (hP : Γᴬ_[1]-Predicate P)
    (hempty : P ∅) (hcons : ∀ x s, IsMultiset s → P s → P (s +ₘ ⦃x⦄ₘ)) :
    ∀ s, IsMultiset s → P s := by
  have hQ : Γᴬ_[1]-Predicate fun s ↦ IsMultiset s → P s := by definability
  apply InductionOnHierarchy.order_induction_sigma Γ 1 hQ
  intro s ih hs
  rcases eq_empty_or_nonempty (domain s) with hdom | ⟨x, hx⟩
  · have hs0 : s = ∅ := ext hs emptyset fun x ↦ by
      have : x ∉ domain s := by simp [hdom]
      simp [count, IsMapping.zget_prop_not (Or.inr this)]
    exact hs0 ▸ hempty
  · have hstep := hcons x (eraseOne s x) (eraseOne_isMultiset hs)
      (ih _ (eraseOne_lt hs hx) (eraseOne_isMultiset hs))
    rwa [eraseOne_union_singleton hs hx] at hstep

@[elab_as_elim]
lemma induction_sigmaOne (hP : 𝚺ᴬ₁-Predicate P)
    (hempty : P ∅) (hcons : ∀ x s, IsMultiset s → P s → P (s +ₘ ⦃x⦄ₘ)) :
    ∀ s, IsMultiset s → P s :=
  induction hP hempty hcons

@[elab_as_elim]
lemma induction_piOne (hP : 𝚷ᴬ₁-Predicate P)
    (hempty : P ∅) (hcons : ∀ x s, IsMultiset s → P s → P (s +ₘ ⦃x⦄ₘ)) :
    ∀ s, IsMultiset s → P s :=
  induction hP hempty hcons

end induction

section dedup_sub

variable {u s t p x y : V}

noncomputable def dedup (s : V) : V :=
  let f : V → V := fun x ↦ ⟪x, 1⟫
  have : 𝚺ᴬ₁-Function₁ f := by definability
  hfsImage f (domain s)

lemma mem_dedup_iff : p ∈ dedup s ↔ ∃ x ∈ domain s, p = ⟪x, 1⟫ := by
  let f : V → V := fun x ↦ ⟪x, 1⟫
  have : 𝚺ᴬ₁-Function₁ f := by definability
  simpa [dedup, f] using mem_hfsImage_iff (f := f) (s := domain s) (y := p)

@[simp] lemma pair_mem_dedup_iff :
    ⟪x, y⟫ ∈ dedup s ↔ x ∈ domain s ∧ y = 1 := by
  constructor
  · intro h
    obtain ⟨z, hz, hp⟩ := mem_dedup_iff.mp h
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hp
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact mem_dedup_iff.mpr ⟨x, hx, rfl⟩

@[simp] lemma domain_dedup (s : V) : domain (dedup s) = domain s :=
  mem_ext fun x ↦ by simp [mem_domain_iff]

@[simp] lemma dedup_isMultiset (s : V) : IsMultiset (dedup s) := by
  constructor
  · intro x hx
    have hdom : x ∈ domain s := by simpa using hx
    exact ExistsUnique.intro 1 (pair_mem_dedup_iff.mpr ⟨hdom, rfl⟩)
      fun y hy ↦ (pair_mem_dedup_iff.mp hy).2
  · intro hz
    obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    exact zero_ne_one (pair_mem_dedup_iff.mp hx).2

open Classical in
lemma count_dedup (s x : V) : count (dedup s) x = if x ∈ domain s then 1 else 0 := by
  by_cases hx : x ∈ domain s
  · simpa [hx] using (dedup_isMultiset s).1.zget_eq_of_mem (pair_mem_dedup_iff.mpr ⟨hx, rfl⟩)
  · have hndom : x ∉ domain (dedup s) := by simp [hx]
    simp [hx, count, IsMapping.zget_prop_not (Or.inr hndom)]

@[simp] lemma dedup_empty : dedup (∅ : V) = ∅ :=
  ext (dedup_isMultiset ∅) emptyset fun x ↦ by simp [count_dedup]

def _root_.FFL.FirstOrder.Arithmetic.multisetDedupDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “u s. ∃ d <⁺ 2 * s, !domainDef d s ∧
    (∀ p ∈' u, ∃ x ∈' d, !pairDef p x 1) ∧
    (∀ x ∈' d, ∃ p ∈' u, !pairDef p x 1)”

private lemma dedup_graph :
    (∃ d ≤ 2 * s, d = domain s ∧
      (∀ p ∈ u, ∃ x ∈ d, p = ⟪x, 1⟫) ∧
      (∀ x ∈ d, ∃ p ∈ u, p = ⟪x, 1⟫)) ↔ u = dedup s := by
  constructor
  · rintro ⟨_, _, rfl, h₁, h₂⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := h₁ p hp
      exact mem_dedup_iff.mpr ⟨x, hx, rfl⟩
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_dedup_iff.mp hp
      obtain ⟨p, hp, rfl⟩ := h₂ x hx
      exact hp
  · rintro rfl
    exact ⟨domain s, by simp, rfl,
      fun p hp ↦ mem_dedup_iff.mp hp,
      fun x hx ↦ ⟨⟪x, 1⟫, mem_dedup_iff.mpr ⟨x, hx, rfl⟩, rfl⟩⟩

instance dedup_defined : 𝚺ᴬ₀-Function₁ (dedup : V → V) via multisetDedupDef :=
  .mk fun v ↦ by simpa [multisetDedupDef] using dedup_graph (V := V) (u := v 0)

instance dedup_definable : 𝚺ᴬ₀-Function₁ (dedup : V → V) := dedup_defined.to_definable

instance dedup_definable' (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₁ (dedup : V → V) := dedup_definable.of_zero

lemma sub_exists_unique (s t : V) :
    ∃! u : V, ∀ p, p ∈ u ↔
      ∃ x ∈ domain s, count t x < count s x ∧ p = ⟪x, count s x - count t x⟫ := by
  have hP : 𝚺ᴬ₁-Predicate fun p ↦
      ∃ x ∈ domain s, count t x < count s x ∧ p = ⟪x, count s x - count t x⟫ := by definability
  apply finite_comprehension₁! hP
  use s
  rintro _ ⟨x, hx, hlt, rfl⟩
  have hle : count s x - count t x ≤ count s x := by simp
  by_cases hs : IsMapping s
  · exact lt_of_le_of_lt (pair_le_pair_right x hle) (lt_of_mem (hs.zget_mem hx))
  · have hc : count s x = 0 := IsMapping.zget_prop_not (Or.inl hs)
    exact absurd (hc ▸ hlt : count t x < 0) (not_lt.mpr zero_le)

noncomputable def sub (s t : V) : V := Classical.choose! (sub_exists_unique s t)

scoped infix:65 " -ₘ " => IsMultiset.sub

lemma mem_sub_iff :
    p ∈ s -ₘ t ↔ ∃ x ∈ domain s, count t x < count s x ∧ p = ⟪x, count s x - count t x⟫ :=
  Classical.choose!_spec (sub_exists_unique s t) p

lemma pair_mem_sub_iff :
    ⟪x, y⟫ ∈ s -ₘ t ↔ x ∈ domain s ∧ count t x < count s x ∧ y = count s x - count t x := by
  constructor
  · intro h
    obtain ⟨z, hz, hlt, hp⟩ := mem_sub_iff.mp h
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hp
    exact ⟨hz, hlt, rfl⟩
  · rintro ⟨hx, hlt, rfl⟩
    exact mem_sub_iff.mpr ⟨x, hx, hlt, rfl⟩

lemma domain_sub_subset (s t : V) : domain (s -ₘ t) ⊆ domain s := fun x hx ↦ by
  obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
  exact (pair_mem_sub_iff.mp hy).1

lemma sub_isMultiset (s t : V) : IsMultiset (s -ₘ t) := by
  constructor
  · intro x hx
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
    obtain ⟨hdom, hlt, rfl⟩ := pair_mem_sub_iff.mp hy
    exact ExistsUnique.intro (count s x - count t x) (pair_mem_sub_iff.mpr ⟨hdom, hlt, rfl⟩)
      fun y' hy' ↦ (pair_mem_sub_iff.mp hy').2.2
  · intro hz
    obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    obtain ⟨_, hlt, hzero⟩ := pair_mem_sub_iff.mp hx
    exact (ne_of_gt (pos_sub_iff_lt.mpr hlt)) hzero.symm

lemma count_sub (s t x : V) : count (s -ₘ t) x = count s x - count t x := by
  by_cases hlt : count t x < count s x
  · have hdom : x ∈ domain s := mem_domain_of_count_pos (lt_of_le_of_lt zero_le hlt)
    exact (sub_isMultiset s t).1.zget_eq_of_mem (pair_mem_sub_iff.mpr ⟨hdom, hlt, rfl⟩)
  · have hsub : count s x - count t x = 0 := sub_eq_zero_iff_le.mpr (not_lt.mp hlt)
    have hndom : x ∉ domain (s -ₘ t) := by
      intro hdom
      obtain ⟨y, hy⟩ := mem_domain_iff.mp hdom
      exact hlt (pair_mem_sub_iff.mp hy).2.1
    simp [hsub, count, IsMapping.zget_prop_not (Or.inr hndom)]

lemma union_sub_of_count_le (hs : IsMultiset s) (ht : IsMultiset t)
    (h : ∀ x, count t x ≤ count s x) : t +ₘ (s -ₘ t) = s :=
  ext (union_isMultiset ht (sub_isMultiset s t)) hs fun x ↦ by
    rw [count_union, count_sub, add_tsub_self_of_le (h x)]

end dedup_sub

section injMap

noncomputable def injMap (f : V → V) [𝚺ᴬ₁-Function₁ f] (s : V) : V :=
  let g : V → V := fun p ↦ ⟪f (π₁ p), π₂ p⟫
  have : 𝚺ᴬ₁-Function₁ g := by definability
  hfsImage g s

variable {f : V → V} [𝚺ᴬ₁-Function₁ f] {s t x y q c : V}

lemma mem_injMap_iff :
    q ∈ injMap f s ↔ ∃ p ∈ s, q = ⟪f (π₁ p), π₂ p⟫ := by
  let g : V → V := fun p ↦ ⟪f (π₁ p), π₂ p⟫
  have : 𝚺ᴬ₁-Function₁ g := by definability
  simpa [injMap, g] using mem_hfsImage_iff (f := g) (s := s) (y := q)

lemma pair_mem_injMap_iff :
    ⟪y, c⟫ ∈ injMap f s ↔ ∃ x, ⟪x, c⟫ ∈ s ∧ f x = y := by
  constructor
  · intro h
    obtain ⟨p, hp, heq⟩ := mem_injMap_iff.mp h
    obtain ⟨hf, hc⟩ := pair_ext_iff.mp heq
    exact ⟨π₁ p, by simpa [hc] using hp, hf.symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_injMap_iff.mpr ⟨⟪x, c⟫, hx, by simp⟩

@[simp] lemma domain_injMap (s : V) : domain (injMap f s) = hfsImage f (domain s) :=
  mem_ext fun y ↦ by
    simp only [mem_domain_iff, pair_mem_injMap_iff, mem_hfsImage_iff]
    constructor
    · rintro ⟨c, x, hx, rfl⟩
      exact ⟨x, ⟨c, hx⟩, rfl⟩
    · rintro ⟨x, ⟨c, hx⟩, rfl⟩
      exact ⟨c, x, hx, rfl⟩

lemma injMap_isMultiset (hs : IsMultiset s)
    (hinj : ∀ x ∈ domain s, ∀ y ∈ domain s, f x = f y → x = y) :
    IsMultiset (injMap f s) := by
  constructor
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_hfsImage_iff.mp (by simpa [domain_injMap] using hy)
    apply ExistsUnique.intro (count s x) (pair_mem_injMap_iff.mpr ⟨x, hs.1.zget_mem hx, rfl⟩)
    intro c hc
    obtain ⟨x', hx', hfx⟩ := pair_mem_injMap_iff.mp hc
    have hxx' : x' = x := hinj x' (mem_domain_of_pair_mem hx') x hx hfx
    subst hxx'
    exact (hs.1.zget_eq_of_mem hx').symm
  · intro hz
    obtain ⟨y, hy⟩ := mem_range_iff.mp hz
    obtain ⟨x, hx, _⟩ := pair_mem_injMap_iff.mp hy
    exact hs.2 (mem_range_iff.mpr ⟨x, hx⟩)

lemma count_injMap_apply (hs : IsMultiset s)
    (hinj : ∀ a ∈ domain s, ∀ b ∈ domain s, f a = f b → a = b) (hx : x ∈ domain s) :
    count (injMap f s) (f x) = count s x :=
  (injMap_isMultiset hs hinj).1.zget_eq_of_mem (pair_mem_injMap_iff.mpr ⟨x, hs.1.zget_mem hx, rfl⟩)

lemma count_injMap_of_not_mem (hy : y ∉ hfsImage f (domain s)) :
    count (injMap f s) y = 0 :=
  IsMapping.zget_prop_not (Or.inr (by simpa [domain_injMap] using hy))

@[simp] lemma injMap_empty : injMap f (∅ : V) = ∅ :=
  mem_ext fun q ↦ by simp [mem_injMap_iff]

@[simp] lemma injMap_singleton (x : V) : injMap f (⦃x⦄ₘ : V) = ⦃f x⦄ₘ :=
  mem_ext fun q ↦ by simp [mem_injMap_iff]

private lemma count_injMap_of_injOn (hs : IsMultiset s)
    (hinj : ∀ a ∈ domain s, ∀ b ∈ domain s, f a = f b → a = b)
    (hx : ∀ a ∈ domain s, f a = f x → a = x) :
    count (injMap f s) (f x) = count s x := by
  by_cases h : x ∈ domain s
  · exact count_injMap_apply hs hinj h
  · have hn : f x ∉ hfsImage f (domain s) := by
      intro hm
      obtain ⟨a, ha, he⟩ := mem_hfsImage_iff.mp hm
      exact h (hx a ha he.symm ▸ ha)
    exact (count_injMap_of_not_mem hn).trans (IsMapping.zget_prop_not (Or.inr h)).symm

lemma injMap_union (hs : IsMultiset s) (ht : IsMultiset t)
    (hinj : ∀ x ∈ domain s ∪ domain t, ∀ y ∈ domain s ∪ domain t, f x = f y → x = y) :
    injMap f (s +ₘ t) = injMap f s +ₘ injMap f t := by
  have hinj_s : ∀ x ∈ domain s, ∀ y ∈ domain s, f x = f y → x = y :=
    fun x hx y hy ↦ hinj x (by simp [hx]) y (by simp [hy])
  have hinj_t : ∀ x ∈ domain t, ∀ y ∈ domain t, f x = f y → x = y :=
    fun x hx y hy ↦ hinj x (by simp [hx]) y (by simp [hy])
  have hinj_st : ∀ x ∈ domain (s +ₘ t), ∀ y ∈ domain (s +ₘ t), f x = f y → x = y := by
    simpa using hinj
  apply ext (injMap_isMultiset (union_isMultiset hs ht) hinj_st)
    (union_isMultiset (injMap_isMultiset hs hinj_s) (injMap_isMultiset ht hinj_t))
  intro y
  by_cases hy : y ∈ hfsImage f (domain s ∪ domain t)
  · obtain ⟨x, hx, rfl⟩ := mem_hfsImage_iff.mp hy
    have h₁ := count_injMap_of_injOn (x := x) hs hinj_s
      (fun a ha ↦ hinj a (by simp [ha]) x hx)
    have h₂ := count_injMap_of_injOn (x := x) ht hinj_t
      (fun a ha ↦ hinj a (by simp [ha]) x hx)
    simp [count_injMap_apply (x := x) (union_isMultiset hs ht) hinj_st (by simpa using hx), h₁, h₂]
  · have hns : y ∉ hfsImage f (domain s) := fun h ↦ hy (hfsImage_subset_of_subset (by simp) h)
    have hnt : y ∉ hfsImage f (domain t) := fun h ↦ hy (hfsImage_subset_of_subset (by simp) h)
    rw [count_injMap_of_not_mem (by simpa using hy), count_union,
      count_injMap_of_not_mem hns, count_injMap_of_not_mem hnt, add_zero]

lemma injMap_id_of_eqOn (hf : ∀ x ∈ domain s, f x = x) : injMap f s = s :=
  mem_ext fun q ↦ by
    constructor
    · intro h
      obtain ⟨p, hp, rfl⟩ := mem_injMap_iff.mp h
      have hdom : π₁ p ∈ domain s := mem_domain_iff.mpr ⟨π₂ p, by simpa using hp⟩
      simpa [hf (π₁ p) hdom] using hp
    · intro hq
      have hdom : π₁ q ∈ domain s := mem_domain_iff.mpr ⟨π₂ q, by simpa using hq⟩
      exact mem_injMap_iff.mpr ⟨q, hq, by simp [hf (π₁ q) hdom]⟩

variable {g : V → V} [𝚺ᴬ₁-Function₁ g]

lemma injMap_congr
    (hfg : ∀ x ∈ domain s, f x = g x) : injMap f s = injMap g s :=
  mem_ext fun q ↦ by
    simp only [mem_injMap_iff]
    constructor <;> rintro ⟨p, hp, rfl⟩ <;>
      exact ⟨p, hp, by simp [hfg (π₁ p) (mem_domain_iff.mpr ⟨π₂ p, by simpa using hp⟩)]⟩

lemma injMap_comp (s : V) :
    injMap g (injMap f s) =
      have : 𝚺ᴬ₁-Function₁ (fun x ↦ g (f x)) := by definability
      injMap (fun x ↦ g (f x)) s :=
  mem_ext fun q ↦ by
    have : 𝚺ᴬ₁-Function₁ (fun x ↦ g (f x)) := by definability
    simp only [mem_injMap_iff]
    constructor
    · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
      exact ⟨r, hr, by simp⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨⟪f (π₁ r), π₂ r⟫, ⟨r, hr, rfl⟩, by simp⟩

private lemma injMap_graph (u s : V) :
    u = injMap f s ↔
      (∀ q ∈ u, ∃ p ∈ s, q = ⟪f (π₁ p), π₂ p⟫) ∧ (∀ p ∈ s, ⟪f (π₁ p), π₂ p⟫ ∈ u) := by
  constructor
  · rintro rfl
    exact ⟨fun q hq ↦ mem_injMap_iff.mp hq, fun p hp ↦ mem_injMap_iff.mpr ⟨p, hp, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro q
    constructor
    · intro hq; exact mem_injMap_iff.mpr (h₁ q hq)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := mem_injMap_iff.mp hq
      exact h₂ p hp

noncomputable def injMap.graph (δ : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “u s. (∀ q ∈' u, ∃ p ∈' s, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ c <⁺ p, !pi₂Def c p ∧
      ∃ y, !δ y x ∧ !pairDef q y c) ∧
    (∀ p ∈' s, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ c <⁺ p, !pi₂Def c p ∧
      ∃ y, !δ y x ∧ ∃ q ∈' u, !pairDef q y c)”

abbrev injMap.defined (f : V → V) [𝚺ᴬ₁-Function₁ f] (δ : 𝚺ᴬ₁.Semisentence 2)
    [𝚺ᴬ₁-Function₁ f via δ] :
    𝚺ᴬ₁-Function₁[V] (injMap f) via (injMap.graph δ) :=
  .mk fun v ↦ by simp [injMap.graph, injMap_graph]

abbrev injMap.definable (f : V → V) [𝚺ᴬ₁-Function₁ f] (δ : 𝚺ᴬ₁.Semisentence 2)
    [𝚺ᴬ₁-Function₁ f via δ] :
    𝚺ᴬ₁-Function₁[V] injMap f := (injMap.defined f δ).to_definable

end injMap

end IsMultiset

end FFL.FirstOrder.Arithmetic
