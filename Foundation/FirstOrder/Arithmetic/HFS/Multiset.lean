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

def _root_.FFL.FirstOrder.Arithmetic.multisetUnionDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u s t. ∃ ds, !domainDef ds s ∧ ∃ dt, !domainDef dt t ∧
    ∃ d, !unionDef d ds dt ∧
      (∀ p ∈' u, ∃ x ∈' d, ∃ a, !zgetDef a s x ∧ ∃ b,
        !zgetDef b t x ∧ !pairDef p x (a + b)) ∧
      (∀ x ∈' d, ∃ a, !zgetDef a s x ∧ ∃ b,
        !zgetDef b t x ∧ ∃ p, !pairDef p x (a + b) ∧ p ∈ u)”

private lemma union_graph {u s t : V} :
    (∃ ds, ds = domain s ∧ ∃ dt, dt = domain t ∧ ∃ d, d = ds ∪ dt ∧
      (∀ p ∈ u, ∃ x ∈ d, p = ⟪x, count s x + count t x⟫) ∧
      (∀ x ∈ d, ⟪x, count s x + count t x⟫ ∈ u)) ↔ u = s +ₘ t := by
  constructor
  · rintro ⟨_, rfl, _, rfl, _, rfl, h₁, h₂⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      exact mem_union_iff.mpr (h₁ p hp)
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_union_iff.mp hp
      exact h₂ x hx
  · rintro rfl
    exact ⟨domain s, rfl, domain t, rfl, domain s ∪ domain t, rfl,
      fun p hp ↦ mem_union_iff.mp hp,
      fun x hx ↦ mem_union_iff.mpr ⟨x, hx, rfl⟩⟩

instance union_defined : 𝚺ᴬ₁-Function₂ (union : V → V → V) via multisetUnionDef :=
  .mk fun v ↦ by simpa [multisetUnionDef] using union_graph (V := V) (u := v 0)

instance union_definable : 𝚺ᴬ₁-Function₂ (union : V → V → V) :=
  union_defined.to_definable


end IsMultiset

end FFL.FirstOrder.Arithmetic
