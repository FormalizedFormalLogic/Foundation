module

public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import Foundation.FirstOrder.SetTheory.Recursion.SuccLimit

/-!
# Class foundation, the cumulative hierarchy, rank, and collection

This file develops the core consequences of the axiom of foundation (regularity) over internal
`Z` / `ZF`:
- Minimality and idempotence lemmas extending `TransitiveClosure.transClosure`,
- Class foundation (`exists_mem_minimal_of_definable`) and membership induction
  (`membership_induction`, `membership_induction_on_class`),
- The cumulative hierarchy `V_α` (`cumulativeHierarchy`) defined via `Recursion.SuccLimit`,
- Von Neumann rank (`rank`), showing every set belongs to the cumulative hierarchy,
- The collection schema (`Axiom.collectionSchema`) derived internally in `ZF` via rank bounds.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 6]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Transitive closure minimality -/

namespace TransitiveClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem transClosure_minimal {X T : V} (hT : IsTransitive T) (hXT : X ⊆ T) :
    transClosure X ⊆ T := by
  intro x hx
  obtain ⟨n, hnω, hxn⟩ := mem_transClosure_iff.mp hx
  exact itersUnion_subset_of_isTransitive hXT hT hnω x hxn

theorem transClosure_subset_iff {X T : V} (hT : IsTransitive T) :
    transClosure X ⊆ T ↔ X ⊆ T :=
  ⟨fun h ↦ subset_trans self_subset_transClosure h, transClosure_minimal hT⟩

@[simp] theorem transClosure_idempotent (X : V) :
    transClosure (transClosure X) = transClosure X :=
  transClosure_eq_self_iff.mpr inferInstance

end TransitiveClosure

/-! ### Class foundation and membership induction -/

section ClassFoundation

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- Separation and Foundation give a class-minimal element whenever a definable class meets a
transitive set. Minimality holds in the whole class, not only in the bounding set. -/
theorem exists_mem_minimal_of_isTransitive (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    {T : V} (hT : IsTransitive T) (hNonempty : ∃ a ∈ T, P a) :
    ∃ x ∈ T, P x ∧ ∀ y ∈ x, ¬ P y := by
  let S : V := {x ∈ T ; P x}
  obtain ⟨a, haT, haP⟩ := hNonempty
  have : IsNonempty S := ⟨a, mem_sep_iff.mpr ⟨haT, haP⟩⟩
  obtain ⟨x, hxS, hMin⟩ := foundation S
  obtain ⟨hxT, hxP⟩ := mem_sep_iff.mp hxS
  refine ⟨x, hxT, hxP, fun y hyx hyP ↦ ?_⟩
  exact hMin y (mem_sep_iff.mpr ⟨hT.transitive x hxT y hyx, hyP⟩) hyx

/-- Closure of a class under taking members. -/
def IsTransitiveClass (C : V → Prop) : Prop :=
  ∀ x : V, C x → ∀ y ∈ x, C y

end ClassFoundation

section MembershipInduction

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Localized class foundation: starting from any member of a definable class, find a minimal
member in the transitive closure of its singleton. -/
theorem exists_mem_minimal_in_transClosure (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    {a : V} (ha : P a) :
    ∃ x ∈ TransitiveClosure.transClosure ({a} : V), P x ∧ ∀ y ∈ x, ¬ P y :=
  exists_mem_minimal_of_isTransitive P hP inferInstance
    ⟨a, TransitiveClosure.self_subset_transClosure a (by simp), ha⟩

/-- Every nonempty definable class has a membership-minimal element. -/
theorem exists_mem_minimal_of_definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hNonempty : ∃ a : V, P a) :
    ∃ x : V, P x ∧ ∀ y ∈ x, ¬ P y := by
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨x, _, hx, hMin⟩ := exists_mem_minimal_in_transClosure P hP ha
  exact ⟨x, hx, hMin⟩

/-- Membership induction on a definable transitive class. -/
theorem membership_induction_on_class (C P : V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hP : ℒₛₑₜ-predicate[V] P)
    (hTrans : IsTransitiveClass C)
    (hStep : ∀ x : V, C x → (∀ y ∈ x, P y) → P x) : ∀ x : V, C x → P x := by
  by_contra! hNo
  obtain ⟨x, ⟨hxC, hxP⟩, hMin⟩ := exists_mem_minimal_of_definable
    (fun x ↦ C x ∧ ¬ P x) (by zdef) hNo
  exact hxP (hStep x hxC fun y hy ↦ by_contra fun hn ↦ hMin y hy ⟨hTrans x hxC y hy, hn⟩)

/-- Membership induction over the entire universe `V`. -/
theorem membership_induction (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hStep : ∀ x : V, (∀ y ∈ x, P y) → P x) : ∀ x : V, P x := fun x ↦
  membership_induction_on_class (fun _ ↦ True) P (by zdef) hP
    (fun _ _ _ _ ↦ trivial) (fun x _ ↦ hStep x) x trivial

end MembershipInduction

/-! ### The cumulative hierarchy `V_α` -/

section CumulativeHierarchy

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

lemma IsTransitive.subset_power {X : V} (hX : IsTransitive X) : X ⊆ ℘ X :=
  fun x hx ↦ mem_power_iff.mpr (hX.transitive x hx)

lemma IsTransitive.power {X : V} (hX : IsTransitive X) : IsTransitive (℘ X) :=
  ⟨fun _ hx y hy ↦ mem_power_iff.mpr (hX.transitive y (mem_power_iff.mp hx y hy))⟩

end CumulativeHierarchy

section CumulativeHierarchyZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Blueprint for the cumulative hierarchy: `V_∅ = ∅`, `V_{α+1} = ℘ V_α`,
`V_λ = ⋃_{β < λ} V_β`. -/
def cumulativeHierarchyBlueprint : Recursion.SuccLimit.Blueprint 0 :=
  .sUnion isEmpty f“y prev β. !power.dfn y prev”

noncomputable def cumulativeHierarchyConstruction :
    Recursion.SuccLimit.Construction V cumulativeHierarchyBlueprint where
  zero _ := ∅
  succ _ _ prev := ℘ prev
  limit _ f := ⋃ˢ range f
  zero_defined := .mk fun v ↦ by
    simp [cumulativeHierarchyBlueprint, Recursion.SuccLimit.Blueprint.sUnion, isEmpty_iff_eq_empty]
  succ_defined := .mk fun v ↦ by
    simp [cumulativeHierarchyBlueprint, Recursion.SuccLimit.Blueprint.sUnion]
  limit_defined := .mk fun v ↦ by
    simp [cumulativeHierarchyBlueprint, Recursion.SuccLimit.Blueprint.sUnion]

/-- The `α`-th stage `V_α` of the cumulative hierarchy (or `∅` if `¬IsOrdinal α`). -/
noncomputable def cumulativeHierarchy (α : V) : V :=
  cumulativeHierarchyConstruction.result ![] α

def cumulativeHierarchy.dfn : SetTheorySemisentence 2 := cumulativeHierarchyBlueprint.resultDef

instance cumulativeHierarchy.defined :
    ℒₛₑₜ-function₁[V] cumulativeHierarchy via cumulativeHierarchy.dfn := .mk fun v ↦ by
  simpa [cumulativeHierarchy, cumulativeHierarchy.dfn, Matrix.empty_eq] using
    cumulativeHierarchyConstruction.result_defined.iff v

instance cumulativeHierarchy.definable : ℒₛₑₜ-function₁[V] cumulativeHierarchy :=
  cumulativeHierarchy.defined.to_definable

@[simp] theorem cumulativeHierarchy_empty : cumulativeHierarchy (∅ : V) = ∅ :=
  cumulativeHierarchyConstruction.result_empty ![]

@[simp] theorem cumulativeHierarchy_zero : cumulativeHierarchy (0 : V) = ∅ := by
  rw [zero_def, cumulativeHierarchy_empty]

@[simp] theorem cumulativeHierarchy_succ {α : V} (hα : IsOrdinal α) :
    cumulativeHierarchy (succ α) = ℘ cumulativeHierarchy α :=
  cumulativeHierarchyConstruction.result_succ ![] α

theorem cumulativeHierarchy_limit {α : V} (hα : IsLimitOrdinal α) :
    cumulativeHierarchy α = ⋃ˢ repl cumulativeHierarchy cumulativeHierarchy.definable α :=
  cumulativeHierarchyConstruction.result_limit_sUnion ![] (fun _ ↦ rfl) hα

theorem mem_cumulativeHierarchy_limit {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ cumulativeHierarchy α ↔ ∃ β ∈ α, x ∈ cumulativeHierarchy β := by
  simpa [cumulativeHierarchy] using
    cumulativeHierarchyConstruction.mem_result_limit_sUnion_iff ![] (fun _ ↦ rfl) hα (x := x)

theorem cumulativeHierarchy_isTransitive {α : V} (hα : IsOrdinal α) :
    IsTransitive (cumulativeHierarchy α) := by
  suffices ∀ γ : Ordinal V, IsTransitive (cumulativeHierarchy γ.val) from this ⟨α, hα⟩
  apply transfinite_induction_cases (fun γ ↦ IsTransitive (cumulativeHierarchy γ)) (by zdef)
  · rw [cumulativeHierarchy_empty]; infer_instance
  · intro γ ih
    rw [Ordinal.succ_val, cumulativeHierarchy_succ γ.ordinal]
    exact ih.power
  · intro γ hlim ih
    refine ⟨fun x hx y hy ↦ ?_⟩
    obtain ⟨β, hβ, hxβ⟩ := (mem_cumulativeHierarchy_limit hlim).mp hx
    have hT := ih ⟨β, γ.ordinal.of_mem hβ⟩ hβ
    exact (mem_cumulativeHierarchy_limit hlim).mpr ⟨β, hβ, hT.transitive x hxβ y hy⟩

theorem cumulativeHierarchy_subset_succ {α : V} (hα : IsOrdinal α) :
    cumulativeHierarchy α ⊆ cumulativeHierarchy (succ α) := by
  rw [cumulativeHierarchy_succ hα]
  exact (cumulativeHierarchy_isTransitive hα).subset_power

theorem cumulativeHierarchy_subset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ⊆ cumulativeHierarchy β := by
  suffices ∀ γ : Ordinal V, ∀ ξ ∈ γ.val, cumulativeHierarchy ξ ⊆ cumulativeHierarchy γ.val from
    this ⟨β, hβ⟩ α hαβ
  apply transfinite_induction_cases
    (fun γ : V ↦ ∀ ξ ∈ γ, cumulativeHierarchy ξ ⊆ cumulativeHierarchy γ) (by zdef)
  · intro ξ hξ; exact (not_mem_empty hξ).elim
  · intro γ ih ξ hξ
    rw [Ordinal.succ_val]
    rcases mem_succ_iff.mp hξ with rfl | hξγ
    · exact cumulativeHierarchy_subset_succ γ.ordinal
    · exact subset_trans (ih ξ hξγ) (cumulativeHierarchy_subset_succ γ.ordinal)
  · intro γ hlim _ ξ hξ x hx
    exact (mem_cumulativeHierarchy_limit hlim).mpr ⟨ξ, hξ, hx⟩

theorem cumulativeHierarchy_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hαβ : α ⊆ β) : cumulativeHierarchy α ⊆ cumulativeHierarchy β := by
  rcases IsOrdinal.subset_iff.mp hαβ with rfl | hm
  · exact subset_refl _
  · exact cumulativeHierarchy_subset_of_mem hβ hm

theorem cumulativeHierarchy_mem_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ∈ cumulativeHierarchy β := by
  have hα : IsOrdinal α := hβ.of_mem hαβ
  apply cumulativeHierarchy_mono (IsOrdinal.succ (α := α)) hβ (Ordinal.subset_succ_iff.mpr hαβ)
  rw [cumulativeHierarchy_succ hα]
  simp

theorem cumulativeHierarchy_ssubset_of_mem {α β : V} (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    cumulativeHierarchy α ⊊ cumulativeHierarchy β := by
  refine ⟨cumulativeHierarchy_subset_of_mem hβ hαβ, fun he ↦ ?_⟩
  have hm := cumulativeHierarchy_mem_of_mem hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

theorem ordinal_subset_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    α ⊆ cumulativeHierarchy α := by
  suffices ∀ γ : Ordinal V, γ.val ⊆ cumulativeHierarchy γ.val from this ⟨α, hα⟩
  apply transfinite_induction_cases (fun γ : V ↦ γ ⊆ cumulativeHierarchy γ) (by zdef)
  · exact empty_subset _
  · intro γ ih x hx
    rw [Ordinal.succ_val, cumulativeHierarchy_succ γ.ordinal]
    apply mem_power_iff.mpr
    rcases mem_succ_iff.mp hx with rfl | hxγ
    · exact ih
    · exact subset_trans (γ.ordinal.transitive x hxγ) ih
  · intro γ hlim ih x hx
    have hxOrd : IsOrdinal x := γ.ordinal.of_mem hx
    apply (mem_cumulativeHierarchy_limit hlim).mpr
    refine ⟨succ x, hlim.succ_mem hx, ?_⟩
    rw [cumulativeHierarchy_succ hxOrd]
    exact mem_power_iff.mpr (ih ⟨x, hxOrd⟩ hx)

/-! ### Von Neumann rank -/

/-- Replacement of uniquely least membership stages bounds any set of hierarchy-covered members. -/
theorem exists_cumulativeHierarchy_of_members {X : V}
    (hX : ∀ x ∈ X, ∃ α : V, IsOrdinal α ∧ x ∈ cumulativeHierarchy α) :
    ∃ α : V, IsOrdinal α ∧ X ∈ cumulativeHierarchy α := by
  let R : V → V → Prop := fun x α ↦ IsOrdinal α ∧ x ∈ cumulativeHierarchy α ∧
    ∀ β : V, IsOrdinal β → x ∈ cumulativeHierarchy β → α ⊆ β
  have hR : ℒₛₑₜ-relation[V] R := by zdef
  have hUnique : ∀ x ∈ X, ∃! α : V, R x α := by
    intro x hx
    obtain ⟨α₀, hα₀Ord, hα₀⟩ := hX x hx
    obtain ⟨α, hm, hleast⟩ := exists_minimal (fun α ↦ x ∈ cumulativeHierarchy α) (by zdef)
      ⟨⟨α₀, hα₀Ord⟩, hα₀⟩
    refine ⟨α.val, ⟨α.ordinal, hm, fun β hβ hxm ↦ hleast ⟨β, hβ⟩ hxm⟩, fun β hb ↦ ?_⟩
    exact subset_antisymm (hb.2.2 α.val α.ordinal hm) (hleast ⟨β, hb.1⟩ hb.2.1)
  obtain ⟨B, hB⟩ := replacement_rel_exists_of_mem_existsUnique X R hUnique hR
  have hOrd : IsOrdinal (⋃ˢ B) := IsOrdinal.sUnion fun α hα ↦ by
    obtain ⟨_, _, hx⟩ := (hB α).mp hα
    exact hx.1
  refine ⟨succ (⋃ˢ B), inferInstance, ?_⟩
  rw [cumulativeHierarchy_succ hOrd]
  apply mem_power_iff.mpr
  intro x hx
  obtain ⟨α, hα, _⟩ := hUnique x hx
  exact cumulativeHierarchy_mono hα.1 hOrd (subset_sUnion_of_mem ((hB α).mpr ⟨x, hx, hα⟩)) x hα.2.1

/-- Every set occurs in the cumulative hierarchy `V = ⋃_α V_α`. -/
theorem exists_mem_cumulativeHierarchy (X : V) :
    ∃ α : V, IsOrdinal α ∧ X ∈ cumulativeHierarchy α := by
  by_contra hNo
  let P : V → Prop := fun x ↦ ¬ ∃ α : V, IsOrdinal α ∧ x ∈ cumulativeHierarchy α
  obtain ⟨x, hx, hMin⟩ := exists_mem_minimal_of_definable P (by zdef) ⟨X, hNo⟩
  exact hx (exists_cumulativeHierarchy_of_members fun y hy ↦ Classical.not_not.mp (hMin y hy))

theorem exists_subset_cumulativeHierarchy (X : V) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ cumulativeHierarchy α := by
  obtain ⟨α, ho, hm⟩ := exists_mem_cumulativeHierarchy X
  exact ⟨α, ho, (cumulativeHierarchy_isTransitive ho).transitive X hm⟩

/-- `α` is the rank of `X`: the least ordinal with `X ⊆ V_α`. -/
def IsRank (X α : V) : Prop :=
  IsOrdinal α ∧ X ⊆ cumulativeHierarchy α ∧
    ∀ β : V, IsOrdinal β → X ⊆ cumulativeHierarchy β → α ⊆ β

def IsRank.dfn : SetTheorySemisentence 2 :=
  f“X α. !IsOrdinal.dfn α ∧ X ⊆ !cumulativeHierarchy.dfn α ∧
    ∀ β, !IsOrdinal.dfn β → X ⊆ !cumulativeHierarchy.dfn β → α ⊆ β”

instance IsRank.defined : ℒₛₑₜ-relation[V] IsRank via IsRank.dfn :=
  ⟨fun v ↦ by simp [IsRank.dfn, IsRank]⟩

instance IsRank.definable : ℒₛₑₜ-relation[V] IsRank := IsRank.defined.to_definable

theorem existsUnique_isRank (X : V) : ∃! α : V, IsRank X α := by
  obtain ⟨α₀, hα₀Ord, hα₀⟩ := exists_subset_cumulativeHierarchy X
  obtain ⟨α, hs, hleast⟩ := exists_minimal (fun α ↦ X ⊆ cumulativeHierarchy α) (by zdef)
    ⟨⟨α₀, hα₀Ord⟩, hα₀⟩
  refine ⟨α.val, ⟨α.ordinal, hs, fun β hβ hX ↦ hleast ⟨β, hβ⟩ hX⟩, fun β hb ↦ ?_⟩
  exact subset_antisymm (hb.2.2 α.val α.ordinal hs) (hleast ⟨β, hb.1⟩ hb.2.1)

/-- The von Neumann rank of a set `X`: the least ordinal `α` with `X ⊆ V_α`. -/
noncomputable def rank (X : V) : V :=
  Classical.choose! (existsUnique_isRank X)

theorem rank_spec (X : V) : IsRank X (rank X) :=
  Classical.choose!_spec (existsUnique_isRank X)

theorem rank_eq_iff {X α : V} : α = rank X ↔ IsRank X α :=
  ⟨fun h ↦ h ▸ rank_spec X, fun h ↦ (existsUnique_isRank X).unique h (rank_spec X)⟩

def rank.dfn : SetTheorySemisentence 2 := “α X. !IsRank.dfn X α”

instance rank.defined : ℒₛₑₜ-function₁[V] rank via rank.dfn :=
  ⟨fun v ↦ by simp [rank.dfn, rank_eq_iff]⟩

instance rank.definable : ℒₛₑₜ-function₁[V] rank := rank.defined.to_definable

theorem rank_isOrdinal (X : V) : IsOrdinal (rank X) := (rank_spec X).1

theorem subset_cumulativeHierarchy_rank (X : V) : X ⊆ cumulativeHierarchy (rank X) :=
  (rank_spec X).2.1

theorem rank_le_of_subset_cumulativeHierarchy {X α : V} (hα : IsOrdinal α)
    (hX : X ⊆ cumulativeHierarchy α) : rank X ⊆ α :=
  (rank_spec X).2.2 α hα hX

theorem subset_cumulativeHierarchy_iff_rank_le {X α : V} (hα : IsOrdinal α) :
    X ⊆ cumulativeHierarchy α ↔ rank X ⊆ α :=
  ⟨rank_le_of_subset_cumulativeHierarchy hα, fun h ↦ subset_trans
    (subset_cumulativeHierarchy_rank X) (cumulativeHierarchy_mono (rank_isOrdinal X) hα h)⟩

theorem mem_cumulativeHierarchy_succ_rank (X : V) :
    X ∈ cumulativeHierarchy (succ (rank X)) := by
  rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
  exact mem_power_iff.mpr (subset_cumulativeHierarchy_rank X)

/-- Membership in a stage `V_α` already occurs as inclusion in some earlier stage `V_β`
(`β ∈ α`). -/
theorem exists_subset_stage_of_mem_cumulativeHierarchy {α X : V} (hα : IsOrdinal α)
    (hX : X ∈ cumulativeHierarchy α) : ∃ β ∈ α, X ⊆ cumulativeHierarchy β := by
  suffices ∀ γ : Ordinal V, ∀ X ∈ cumulativeHierarchy γ.val,
      ∃ β ∈ γ.val, X ⊆ cumulativeHierarchy β from this ⟨α, hα⟩ X hX
  apply transfinite_induction_cases
    (fun γ : V ↦ ∀ X ∈ cumulativeHierarchy γ, ∃ β ∈ γ, X ⊆ cumulativeHierarchy β) (by zdef)
  · intro X hX; rw [cumulativeHierarchy_empty] at hX; exact (not_mem_empty hX).elim
  · intro γ _ X hX
    rw [Ordinal.succ_val, cumulativeHierarchy_succ γ.ordinal] at hX
    exact ⟨γ.val, mem_succ_self γ.val, mem_power_iff.mp hX⟩
  · intro γ hlim ih X hX
    obtain ⟨β, hβ, hXβ⟩ := (mem_cumulativeHierarchy_limit hlim).mp hX
    obtain ⟨δ, hδ, hXδ⟩ := ih ⟨β, γ.ordinal.of_mem hβ⟩ hβ X hXβ
    exact ⟨δ, γ.ordinal.transitive β hβ δ hδ, hXδ⟩

theorem rank_mem_of_mem_cumulativeHierarchy {X α : V} (hα : IsOrdinal α)
    (hX : X ∈ cumulativeHierarchy α) : rank X ∈ α := by
  obtain ⟨β, hβ, hs⟩ := exists_subset_stage_of_mem_cumulativeHierarchy hα hX
  have : IsOrdinal (rank X) := rank_isOrdinal X
  have hβOrd : IsOrdinal β := hα.of_mem hβ
  rcases IsOrdinal.subset_iff.mp (rank_le_of_subset_cumulativeHierarchy hβOrd hs) with he | hm
  · rwa [he]
  · exact hα.transitive β hβ _ hm

theorem mem_cumulativeHierarchy_iff_rank_lt {X α : V} (hα : IsOrdinal α) :
    X ∈ cumulativeHierarchy α ↔ rank X ∈ α := by
  refine ⟨rank_mem_of_mem_cumulativeHierarchy hα, fun h ↦ ?_⟩
  have : IsOrdinal (rank X) := rank_isOrdinal X
  exact cumulativeHierarchy_mono (IsOrdinal.succ (α := rank X)) hα
    (Ordinal.subset_succ_iff.mpr h) X (mem_cumulativeHierarchy_succ_rank X)

theorem rank_lt_of_mem {X Y : V} (hXY : X ∈ Y) : rank X ∈ rank Y :=
  rank_mem_of_mem_cumulativeHierarchy (rank_isOrdinal Y) (subset_cumulativeHierarchy_rank Y X hXY)

theorem rank_mono {X Y : V} (hXY : X ⊆ Y) : rank X ⊆ rank Y :=
  rank_le_of_subset_cumulativeHierarchy (rank_isOrdinal Y)
    (subset_trans hXY (subset_cumulativeHierarchy_rank Y))

theorem rank_ordinal {α : V} (hα : IsOrdinal α) : rank α = α := by
  suffices ∀ γ : Ordinal V, rank γ.val = γ.val from this ⟨α, hα⟩
  apply transfinite_induction (fun γ ↦ rank γ = γ) (by zdef)
  intro γ ih
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy γ.ordinal
      (ordinal_subset_cumulativeHierarchy γ.ordinal)
  · intro β hβ
    have h := rank_lt_of_mem hβ
    rwa [ih ⟨β, γ.ordinal.of_mem hβ⟩ hβ] at h

@[simp] theorem rank_empty : rank (∅ : V) = ∅ := rank_ordinal inferInstance

/-! ### The collection schema -/

namespace Axiom

/-- Collection for a ternary formula, with its third argument a parameter. -/
def collectionSchema (φ : SetTheorySemisentence 3) : SetTheorySentence :=
  “∀ p A, ∃ B, ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ B, !φ x y p”

end Axiom

/-- A single stage `V_γ` contains a witness for every element of `A` admitting one. -/
theorem collection_rank_bound (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧
      ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y := by
  let D : V := {x ∈ A ; ∃ y, R x y}
  let L : V → V → Prop := fun x α ↦ IsOrdinal α ∧
    (∃ y : V, R x y ∧ rank y = α) ∧
    ∀ β : V, IsOrdinal β → (∃ y : V, R x y ∧ rank y = β) → α ⊆ β
  have hL : ℒₛₑₜ-relation[V] L := by zdef
  have hUnique : ∀ x ∈ D, ∃! α : V, L x α := by
    intro x hx
    obtain ⟨_, y, hy⟩ := mem_sep_iff.mp hx
    obtain ⟨α, hw, hleast⟩ := exists_minimal (fun α ↦ ∃ y : V, R x y ∧ rank y = α) (by zdef)
      ⟨⟨rank y, rank_isOrdinal y⟩, y, hy, rfl⟩
    refine ⟨α.val, ⟨α.ordinal, hw, fun β hβ hwb ↦ hleast ⟨β, hβ⟩ hwb⟩, fun β hb ↦ ?_⟩
    exact subset_antisymm (hb.2.2 α.val α.ordinal hw) (hleast ⟨β, hb.1⟩ hb.2.1)
  obtain ⟨S, hS⟩ := replacement_rel_exists_of_mem_existsUnique D L hUnique hL
  have hOrd : IsOrdinal (⋃ˢ S) := IsOrdinal.sUnion fun α hα ↦ by
    obtain ⟨_, _, hx⟩ := (hS α).mp hα
    exact hx.1
  refine ⟨succ (⋃ˢ S), inferInstance, fun x hxA hx ↦ ?_⟩
  have hxD : x ∈ D := mem_sep_iff.mpr ⟨hxA, hx⟩
  obtain ⟨α, hα, _⟩ := hUnique x hxD
  have hαS := (hS α).mpr ⟨x, hxD, hα⟩
  obtain ⟨y, hy, hry⟩ := hα.2.1
  refine ⟨y, ?_, hy⟩
  rw [cumulativeHierarchy_succ hOrd, mem_power_iff]
  apply (subset_cumulativeHierarchy_iff_rank_le hOrd).mpr
  rw [hry]
  exact subset_sUnion_of_mem hαS

theorem collection_of_definable (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    ∃ B : V, ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ B, R x y := by
  obtain ⟨γ, _, hγ⟩ := collection_rank_bound R hR A
  exact ⟨cumulativeHierarchy γ, hγ⟩

/-- Parameterized collection schema with argument order input, witness, parameter. -/
theorem collection_with_parameter (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R) (p A : V) :
    ∃ B : V, ∀ x ∈ A, (∃ y : V, R x y p) → ∃ y ∈ B, R x y p :=
  collection_of_definable (fun x y ↦ R x y p) (by zdef) A

/-- Total-on-the-domain formulation of collection. -/
theorem collection_of_total (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) {A : V}
    (hTotal : ∀ x ∈ A, ∃ y : V, R x y) :
    ∃ B : V, ∀ x ∈ A, ∃ y ∈ B, R x y := by
  obtain ⟨B, hB⟩ := collection_of_definable R hR A
  exact ⟨B, fun x hx ↦ hB x hx (hTotal x hx)⟩

theorem models_collectionSchema_of_defined (φ : SetTheorySemisentence 3)
    (R : V → V → V → Prop) (hR : ℒₛₑₜ-relation₃[V] R via φ) :
    V↓[ℒₛₑₜ] ⊧ Axiom.collectionSchema φ := by
  simpa [models_iff, Axiom.collectionSchema, hR.iff] using
    (fun p A : V ↦ collection_with_parameter R hR.to_definable p A)

/-- Every instance of the collection schema holds in every model of `ZF`. -/
theorem models_collectionSchema (φ : SetTheorySemisentence 3) :
    V↓[ℒₛₑₜ] ⊧ Axiom.collectionSchema φ := by
  let R : V → V → V → Prop := fun x y p ↦ φ.Evalb ![x, y, p]
  have hR : ℒₛₑₜ-relation₃[V] R via φ := .mk fun v ↦ by
    change φ.Evalb v ↔ φ.Evalb ![v 0, v 1, v 2]
    have hv : ![v 0, v 1, v 2] = v := by
      funext i
      match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
    rw [hv]
  exact models_collectionSchema_of_defined φ R hR

end CumulativeHierarchyZF

end FFL.FirstOrder.SetTheory
