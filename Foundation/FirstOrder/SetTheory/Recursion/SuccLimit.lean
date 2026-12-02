module

public import Foundation.FirstOrder.SetTheory.Recursion.Blueprint

/-!
# Transfinite recursion by zero, successor, and limit cases

This file defines limit ordinals (`IsLimitOrdinal`), case-split transfinite induction, and a
`Recursion.SuccLimit` blueprint wrapper over `Recursion.Blueprint` for defining functions on the
ordinals by zero, successor, and limit clauses.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 2]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Limit ordinals and case trichotomy -/

/-- A set `α` is a limit ordinal if it is a nonempty ordinal closed under `succ`. -/
def IsLimitOrdinal (α : V) : Prop :=
  IsOrdinal α ∧ α ≠ ∅ ∧ ∀ β ∈ α, succ β ∈ α

def IsLimitOrdinal.dfn : SetTheorySemisentence 1 :=
  “α. !IsOrdinal.dfn α ∧ ¬!isEmpty α ∧ ∀ β ∈ α, ∃ γ, !SetTheory.succ.dfn γ β ∧ γ ∈ α”

instance IsLimitOrdinal.defined : ℒₛₑₜ-predicate[V] IsLimitOrdinal via IsLimitOrdinal.dfn :=
  ⟨fun v ↦ by simp [IsLimitOrdinal.dfn, IsLimitOrdinal, isEmpty_iff_eq_empty]⟩

instance IsLimitOrdinal.definable : ℒₛₑₜ-predicate[V] IsLimitOrdinal :=
  IsLimitOrdinal.defined.to_definable

namespace IsLimitOrdinal

variable {α : V}

lemma isOrdinal (h : IsLimitOrdinal α) : IsOrdinal α := h.1

lemma ne_empty (h : IsLimitOrdinal α) : α ≠ ∅ := h.2.1

lemma succ_mem (h : IsLimitOrdinal α) {β : V} (hβ : β ∈ α) : succ β ∈ α := h.2.2 β hβ

@[simp] lemma not_zero : ¬IsLimitOrdinal (∅ : V) := fun h ↦ h.ne_empty rfl

@[simp] lemma not_succ (β : V) : ¬IsLimitOrdinal (succ β) := fun h ↦
  mem_irrefl (succ β) (h.succ_mem (mem_succ_self β))

@[simp] lemma succ_ne_empty (β : V) : succ β ≠ ∅ := fun h ↦
  not_mem_empty (h ▸ mem_succ_self β)

lemma omega : IsLimitOrdinal (ω : V) :=
  ⟨inferInstance, fun h ↦ not_mem_empty (h ▸ empty_mem_ω), fun _ ↦ ω_succ_closed⟩

lemma sUnion_eq (h : IsLimitOrdinal α) : ⋃ˢ α = α := by
  ext x
  simp only [mem_sUnion_iff]
  exact ⟨fun ⟨β, hβα, hxβ⟩ ↦ h.1.transitive β hβα x hxβ,
    fun hxα ↦ ⟨succ x, h.succ_mem hxα, mem_succ_self x⟩⟩

end IsLimitOrdinal

/-- Every ordinal is `∅`, a successor ordinal `succ β`, or a limit ordinal. -/
lemma IsOrdinal.zero_or_succ_or_limit {α : V} [hα : IsOrdinal α] :
    α = ∅ ∨ (∃ β : V, IsOrdinal β ∧ α = succ β) ∨ IsLimitOrdinal α := by
  by_cases h0 : α = ∅
  · exact Or.inl h0
  by_cases hs : ∃ β : V, α = succ β
  · obtain ⟨β, rfl⟩ := hs
    exact Or.inr <| Or.inl ⟨β, IsOrdinal.of_mem (mem_succ_self β), rfl⟩
  · right; right
    refine ⟨hα, h0, fun β hβα ↦ ?_⟩
    have : IsOrdinal β := IsOrdinal.of_mem hβα
    have h₁ : succ β ⊆ α := Ordinal.subset_succ_iff.mpr hβα
    rcases IsOrdinal.subset_iff.mp h₁ with h₂ | h₂
    · exact (hs ⟨β, h₂.symm⟩).elim
    · exact h₂

lemma Ordinal.zero_or_succ_or_limit (α : Ordinal V) :
    α = ⊥ ∨ (∃ β : Ordinal V, α = β.succ) ∨ IsLimitOrdinal α.val := by
  rcases IsOrdinal.zero_or_succ_or_limit (α := α.val) with h0 | ⟨β, hβ, hEq⟩ | hlim
  · exact Or.inl (Ordinal.ext h0)
  · exact Or.inr <| Or.inl ⟨⟨β, hβ⟩, Ordinal.ext hEq⟩
  · exact Or.inr <| Or.inr hlim

/-- Transfinite induction split into zero, successor, and limit cases. -/
lemma transfinite_induction_cases (P : V → Prop) (hP : ℒₛₑₜ-predicate P)
    (h0 : P ∅)
    (hs : ∀ β : Ordinal V, P β → P β.succ)
    (hl : ∀ α : Ordinal V, IsLimitOrdinal α.val → (∀ β < α, P β) → P α) :
    ∀ α : Ordinal V, P α := by
  apply transfinite_induction P hP
  intro α ih
  rcases α.zero_or_succ_or_limit with rfl | ⟨β, rfl⟩ | hlim
  · exact h0
  · exact hs β (ih β (Ordinal.lt_succ β))
  · exact hl α hlim ih

/-! ### Minimal ordinals and strictly increasing ordinal functions -/

lemma strictIncreasing_not_mem_self {F : V → V} (hF : ℒₛₑₜ-function₁[V] F)
    (hstrict : ∀ {β γ : V}, IsOrdinal β → IsOrdinal γ → β ∈ γ → F β ∈ F γ)
    {α : V} [hα : IsOrdinal α] : F α ∉ α := by
  intro hlt
  have hP : ℒₛₑₜ-predicate[V] (fun ξ ↦ F ξ ∈ ξ) := by definability
  obtain ⟨α₀, hα₀, hleast⟩ := exists_minimal _ hP ⟨⟨α, hα⟩, hlt⟩
  have hFα₀ : IsOrdinal (F α₀) := IsOrdinal.of_mem hα₀
  have h₁ : F (F α₀) ∈ F α₀ := hstrict hFα₀ α₀.ordinal hα₀
  have h₂ : α₀ ≤ ⟨F α₀, hFα₀⟩ := hleast ⟨F α₀, hFα₀⟩ h₁
  exact mem_irrefl (F α₀) (h₂ _ hα₀)

lemma strictIncreasing_subset_value {F : V → V} (hF : ℒₛₑₜ-function₁[V] F)
    (hstrict : ∀ {β γ : V}, IsOrdinal β → IsOrdinal γ → β ∈ γ → F β ∈ F γ)
    (hord : ∀ {α : V}, IsOrdinal α → IsOrdinal (F α))
    {α : V} [hα : IsOrdinal α] : α ⊆ F α := by
  have : IsOrdinal (F α) := hord hα
  have hnot : F α ∉ α := strictIncreasing_not_mem_self hF hstrict
  rcases IsOrdinal.mem_trichotomy (F α) α with h | h | h
  · exact (hnot h).elim
  · rw [h]
  · exact IsOrdinal.subset_iff.mpr (Or.inr h)

/-! ### Graph of a definable function on an ordinal -/

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The set-function graph `{⟨β, g β⟩ₖ | β ∈ α}` of a definable unary operation `g` on `α`. -/
noncomputable def replGraph (g : V → V) (hg : ℒₛₑₜ-function₁[V] g) (α : V) : V :=
  repl (fun β ↦ ⟨β, g β⟩ₖ) (by definability) α

@[simp] lemma mem_replGraph_iff {g : V → V} {hg : ℒₛₑₜ-function₁[V] g} {α p : V} :
    p ∈ replGraph g hg α ↔ ∃ β ∈ α, p = ⟨β, g β⟩ₖ :=
  repl_spec _

@[simp] lemma kpair_mem_replGraph_iff {g : V → V} {hg : ℒₛₑₜ-function₁[V] g} {α β y : V} :
    ⟨β, y⟩ₖ ∈ replGraph g hg α ↔ β ∈ α ∧ y = g β := by
  simp only [mem_replGraph_iff, kpair_iff]
  exact ⟨fun ⟨β', hβ', h1, h2⟩ ↦ ⟨h1 ▸ hβ', h2.trans (congrArg g h1.symm)⟩,
    fun ⟨hβ, hy⟩ ↦ ⟨β, hβ, rfl, hy⟩⟩

@[simp] lemma domain_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) (α : V) :
    domain (replGraph g hg α) = α := by
  ext x
  simp only [mem_domain_iff, kpair_mem_replGraph_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨g x, hx, rfl⟩⟩

@[simp] lemma range_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) (α : V) :
    range (replGraph g hg α) = repl g hg α := by
  ext y
  simp only [mem_range_iff, kpair_mem_replGraph_iff, repl_spec]

lemma isFunction_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) (α : V) :
    IsFunction (replGraph g hg α) := by
  apply isFunction_iff.mpr
  apply mem_function_iff.mpr
  constructor
  · intro p hp
    obtain ⟨β, _, rfl⟩ := mem_replGraph_iff.mp hp
    exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hp, mem_range_of_kpair_mem hp⟩
  · intro x hx
    rw [domain_replGraph] at hx
    exact ExistsUnique.intro (g x) (kpair_mem_replGraph_iff.mpr ⟨hx, rfl⟩)
      (fun _ hy ↦ (kpair_mem_replGraph_iff.mp hy).2)

lemma seq_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) {α : V} [hα : IsOrdinal α] :
    Seq (replGraph g hg α) :=
  ⟨isFunction_replGraph hg α, α, domain_replGraph hg α, hα⟩

@[simp] lemma lh_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) {α : V} [IsOrdinal α] :
    lh (replGraph g hg α) = α :=
  (seq_replGraph hg).lh_eq_of (domain_replGraph hg α)

@[simp] lemma znth_replGraph {g : V → V} (hg : ℒₛₑₜ-function₁[V] g) {α β : V} [IsOrdinal α]
    (hβ : β ∈ α) : znth (replGraph g hg α) β = g β :=
  (seq_replGraph hg).znth_eq_of_mem (kpair_mem_replGraph_iff.mpr ⟨hβ, rfl⟩)

/-- Full recursion equation for `Recursion.Construction.result` at any ordinal `α`. -/
lemma Recursion.Construction.result_eq_map_replGraph {k : ℕ} {p : Recursion.Blueprint k}
    (c : Recursion.Construction V p) (v : Fin k → V) (α : V) [hα : IsOrdinal α] :
    c.result v α = c.map v (replGraph (c.result v) (c.result_definable' v) α) := by
  obtain ⟨f, hf, hlhf, hmemf⟩ := c.result_spec_of_isOrdinal v α
  have hval : c.result v α = c.map v (f ↾ α) :=
    (hf.2 α (hlhf ▸ mem_succ_self α) (c.result v α)).mp hmemf
  have hrestrict : f ↾ α = replGraph (c.result v) (c.result_definable' v) α := by
    ext q
    rw [mem_restrict_iff, mem_replGraph_iff]
    constructor
    · rintro ⟨hqf, β, hβα, y, rfl⟩
      exact ⟨β, hβα, congrArg (kpair β) (c.result_eq_of_mem v β hf hqf)⟩
    · rintro ⟨β, hβα, rfl⟩
      have hβlh : β ∈ lh f := hlhf ▸ mem_succ_iff.mpr (Or.inr hβα)
      obtain ⟨y, hβy⟩ := hf.1.exists hβlh
      have hy : y = c.result v β := c.result_eq_of_mem v β hf hβy
      exact ⟨hy ▸ hβy, β, hβα, c.result v β, rfl⟩
  exact hrestrict ▸ hval

/-! ### Case-split transfinite recursion blueprint -/

namespace Recursion.SuccLimit

/-- Blueprint for transfinite recursion split into zero, successor, and limit clauses.
- `zero` defines the value at `∅` (output, then `k` parameters).
- `succ` defines the step at `succ β` (output, previous value, `β`, then `k` parameters).
- `limit` defines the value at a limit ordinal from the attempt sequence `f` (output, `f`, then `k`
  parameters). -/
structure Blueprint (k : ℕ) where
  zero : SetTheorySemisentence (k + 1)
  succ : SetTheorySemisentence (k + 3)
  limit : SetTheorySemisentence (k + 2)

/-- Blueprint whose limit clause takes `⋃ˢ range f`. -/
def Blueprint.sUnion {k : ℕ} (zero : SetTheorySemisentence (k + 1))
    (succ : SetTheorySemisentence (k + 3)) : Blueprint k where
  zero := zero
  succ := succ
  limit := f“y f. y = !sUnion.dfn (!range.dfn f)”

/-- Underlying `Recursion.Blueprint` dispatching on whether `lh f` is `∅`, a successor, or a limit
ordinal. -/
def Blueprint.toRecursion {k : ℕ} (p : Blueprint k) : Recursion.Blueprint k where
  graph :=
    “y f. ∃ l, !lh.dfn l f ∧
      ((!isEmpty l ∧ !p.zero y ⋯) ∨
       (∃ β, !SetTheory.succ.dfn l β ∧ ∃ prev, !znth.dfn prev f β ∧ !p.succ y prev β ⋯) ∨
       (!IsLimitOrdinal.dfn l ∧ !p.limit y f ⋯))”

def Blueprint.resultDef {k : ℕ} (p : Blueprint k) : SetTheorySemisentence (k + 2) :=
  p.toRecursion.result_dfn

variable (V)

/-- Concrete model-level realization of a `SuccLimit.Blueprint`. -/
structure Construction {k : ℕ} (p : Blueprint k) where
  zero : (Fin k → V) → V
  succ : (Fin k → V) → V → V → V
  limit : (Fin k → V) → V → V
  zero_defined : DefinedFunction zero p.zero
  succ_defined : DefinedFunction (fun v ↦ succ (v ·.succ.succ) (v 1) (v 0)) p.succ
  limit_defined : DefinedFunction (fun v ↦ limit (v ·.succ) (v 0)) p.limit

variable {V}

namespace Construction

variable {k : ℕ} {p : Blueprint k} (c : Construction V p)

open Classical in
/-- Dispatch function feeding into `Recursion.Construction`. -/
noncomputable def map (v : Fin k → V) (f : V) : V :=
  if lh f = ∅ then c.zero v
  else if h : ∃ β, lh f = SetTheory.succ β then c.succ v h.choose (znth f h.choose)
  else c.limit v f

lemma map_of_lh_empty (v : Fin k → V) {f : V} (h : lh f = ∅) :
    c.map v f = c.zero v := by
  classical simp [map, h]

lemma map_of_lh_succ (v : Fin k → V) {f β : V} (h : lh f = SetTheory.succ β) :
    c.map v f = c.succ v β (znth f β) := by
  classical
  have hne : lh f ≠ ∅ := fun h0 ↦ not_mem_empty (h0 ▸ h ▸ mem_succ_self β)
  have hex : ∃ γ, lh f = SetTheory.succ γ := ⟨β, h⟩
  have hch : hex.choose = β := succ_inj.mp (hex.choose_spec.symm.trans h)
  simp [map, hne, hex, hch]

lemma map_of_isLimitOrdinal (v : Fin k → V) {f : V} (h : IsLimitOrdinal (lh f)) :
    c.map v f = c.limit v f := by
  classical
  have hns : ¬∃ β, lh f = SetTheory.succ β := fun ⟨β, hEq⟩ ↦
    IsLimitOrdinal.not_succ β (hEq ▸ h)
  simp [map, h.ne_empty, hns]

lemma map_defined :
    DefinedFunction (fun v ↦ c.map (v ·.succ) (v 0)) p.toRecursion.graph := .mk fun v ↦ by
  let y := v 0
  let f := v 1
  let w : Fin k → V := fun i ↦ v i.succ.succ
  have hEval : p.toRecursion.graph.Evalb v ↔
      (lh f = ∅ ∧ y = c.zero w) ∨
      (∃ β, lh f = SetTheory.succ β ∧ y = c.succ w β (znth f β)) ∨
      (IsLimitOrdinal (lh f) ∧ y = c.limit w f) := by
    simp [Blueprint.toRecursion, y, f, w, isEmpty_iff_eq_empty,
      c.zero_defined.iff, c.succ_defined.iff, c.limit_defined.iff]
  rw [hEval]
  have : IsOrdinal (lh f) := isOrdinal_lh f
  rcases IsOrdinal.zero_or_succ_or_limit (α := lh f) with h0 | ⟨β, _, hs⟩ | hlim
  · simp [c.map_of_lh_empty w h0, h0, y, f, w, eq_comm (a := (∅ : V))]
  · simp [c.map_of_lh_succ w hs, hs, y, f, w]
  · have hns : ∀ γ : V, lh f ≠ SetTheory.succ γ := fun γ hEq ↦
      IsLimitOrdinal.not_succ γ (hEq ▸ hlim)
    simp [c.map_of_isLimitOrdinal w hlim, hlim.ne_empty, hlim, hns, y, f, w]

/-- Underlying `Recursion.Construction`. -/
noncomputable def toRecursion : Recursion.Construction V p.toRecursion where
  map := c.map
  map_defined := c.map_defined

/-- Value of the transfinite recursion at ordinal `α` (or `∅` if `¬IsOrdinal α`). -/
noncomputable def result (v : Fin k → V) (α : V) : V :=
  c.toRecursion.result v α

lemma result_defined :
    DefinedFunction (fun v ↦ c.result (v ·.succ) (v 0)) p.resultDef :=
  c.toRecursion.result_defined

@[simp] lemma result_defined_iff (v : Fin (k + 2) → V) :
    p.resultDef.Evalb v ↔ v 0 = c.result (v ·.succ.succ) (v 1) :=
  c.result_defined.iff v

instance result_definable :
    (ℒₛₑₜ).DefinableFunction (fun v ↦ c.result (v ·.succ) (v 0) : (Fin (k + 1) → V) → V) :=
  c.result_defined.to_definable

instance result_definable' (v : Fin k → V) : ℒₛₑₜ-function₁ (c.result v) :=
  c.toRecursion.result_definable' v

@[simp] lemma result_empty (v : Fin k → V) : c.result v ∅ = c.zero v := by
  have h := c.toRecursion.result_empty v
  exact h.trans (c.map_of_lh_empty v lh_empty)

@[simp] lemma result_zero (v : Fin k → V) : c.result v 0 = c.zero v :=
  zero_def (V := V) ▸ c.result_empty v

@[simp] lemma result_succ (v : Fin k → V) (β : V) [IsOrdinal β] :
    c.result v (SetTheory.succ β) = c.succ v β (c.result v β) := by
  have h₁ := c.toRecursion.result_eq_map_replGraph v (SetTheory.succ β)
  have h₂ : lh (replGraph (c.result v) (c.result_definable' v) (SetTheory.succ β)) =
      SetTheory.succ β := lh_replGraph _
  have h₃ : znth (replGraph (c.result v) (c.result_definable' v) (SetTheory.succ β)) β =
      c.result v β := znth_replGraph _ (mem_succ_self β)
  exact h₁.trans ((c.map_of_lh_succ v h₂).trans (congrArg (c.succ v β) h₃))

lemma result_limit (v : Fin k → V) {α : V} (hα : IsLimitOrdinal α) :
    c.result v α = c.limit v (replGraph (c.result v) (c.result_definable' v) α) := by
  have : IsOrdinal α := hα.isOrdinal
  have h₁ := c.toRecursion.result_eq_map_replGraph v α
  have h₂ : IsLimitOrdinal (lh (replGraph (c.result v) (c.result_definable' v) α)) :=
    (lh_replGraph (α := α) _).symm ▸ hα
  exact h₁.trans (c.map_of_isLimitOrdinal v h₂)

lemma result_limit_sUnion (v : Fin k → V) (hlim : ∀ f : V, c.limit v f = ⋃ˢ range f)
    {α : V} (hα : IsLimitOrdinal α) :
    c.result v α = ⋃ˢ repl (c.result v) (c.result_definable' v) α := by
  rw [c.result_limit v hα, hlim, range_replGraph]

lemma mem_result_limit_sUnion_iff (v : Fin k → V) (hlim : ∀ f : V, c.limit v f = ⋃ˢ range f)
    {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ c.result v α ↔ ∃ β ∈ α, x ∈ c.result v β := by
  rw [c.result_limit_sUnion v hlim hα]
  simp only [mem_sUnion_iff, repl_spec]
  exact ⟨fun ⟨_, ⟨β, hβα, rfl⟩, hx⟩ ↦ ⟨β, hβα, hx⟩,
    fun ⟨β, hβα, hx⟩ ↦ ⟨c.result v β, ⟨β, hβα, rfl⟩, hx⟩⟩

end Construction

end Recursion.SuccLimit

end ZF

end FFL.FirstOrder.SetTheory
