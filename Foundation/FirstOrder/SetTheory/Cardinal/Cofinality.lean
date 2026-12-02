module

public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic

/-!
# Cofinality, regular cardinals, and König's corollary

This file develops cofinality in `Z` and `ZF`:
- cofinal subsets (`IsCofinal`), strictly increasing and nondecreasing functions, cofinal
  functions (`IsCofinalFunction`), and `cofinality` (`cf`),
- limit, regular (`IsRegular`), and weakly inaccessible (`IsWeaklyInaccessible`) cardinals,
- `cofinality (cofinality α) = cofinality α` and regularity and cardinality of `cofinality α`,
- equivalence between `cofinality κ` and the small covering number `coveringNumber κ` for
  infinite cardinals,
- König's corollary in pure `ZF`: `κ <# (κ ^ cofinality κ)` for every infinite cardinal `κ`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 3]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Cofinal subsets and functions -/

/-- `A` is a cofinal subset of `X` (`A ⊆ X` and `⋃ˢ A = X`). -/
def IsCofinal (A X : V) : Prop :=
  A ⊆ X ∧ ⋃ˢ A = X

instance IsCofinal.definable : ℒₛₑₜ-relation[V] IsCofinal := by
  unfold IsCofinal; definability

/-- `f : α → X` is strictly increasing with respect to `∈`. -/
def IsStrictIncreasingFunction (f α X : V) : Prop :=
  f ∈ X ^ α ∧ ∀ β ∈ α, ∀ γ ∈ α, β ∈ γ → f ‘ β ∈ f ‘ γ

instance IsStrictIncreasingFunction.definable : ℒₛₑₜ-relation₃[V] IsStrictIncreasingFunction := by
  unfold IsStrictIncreasingFunction; definability

/-- `f : α → X` is nondecreasing with respect to `⊆`. -/
def IsNondecreasingFunction (f α X : V) : Prop :=
  f ∈ X ^ α ∧ ∀ β ∈ α, ∀ γ ∈ α, β ∈ γ → f ‘ β ⊆ f ‘ γ

instance IsNondecreasingFunction.definable : ℒₛₑₜ-relation₃[V] IsNondecreasingFunction := by
  unfold IsNondecreasingFunction; definability

/-- `f : α → X` is a strictly increasing function with cofinal range in `X`. -/
def IsCofinalFunction (f α X : V) : Prop :=
  IsStrictIncreasingFunction f α X ∧ IsCofinal (range f) X

instance IsCofinalFunction.definable : ℒₛₑₜ-relation₃[V] IsCofinalFunction := by
  unfold IsCofinalFunction; definability

/-- `X` admits a cofinal function from some ordinal. -/
def HasCofinalFunction (X : V) : Prop :=
  ∃ α, IsOrdinal α ∧ ∃ f, IsCofinalFunction f α X

instance HasCofinalFunction.definable : ℒₛₑₜ-predicate[V] HasCofinalFunction := by
  unfold HasCofinalFunction; definability

lemma existsUnique_cofinality (X : V) (hX : HasCofinalFunction X) :
    ∃! α : V, IsOrdinal α ∧ (∃ f, IsCofinalFunction f α X) ∧
      ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → α ⊆ ξ := by
  obtain ⟨α₀, hα₀, f₀, hf₀⟩ := hX
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ ∃ f, IsCofinalFunction f α X) := by definability
  obtain ⟨β, hβ, hleast⟩ := exists_minimal _ hP ⟨⟨α₀, hα₀⟩, f₀, hf₀⟩
  refine ExistsUnique.intro β.val ⟨β.ordinal, hβ, fun ξ hξ hξex ↦
    Ordinal.le_def.mp (hleast ⟨ξ, hξ⟩ hξex)⟩ fun γ ⟨hγord, hγex, hγleast⟩ ↦ ?_
  exact subset_antisymm (hγleast β.val β.ordinal hβ) (Ordinal.le_def.mp (hleast ⟨γ, hγord⟩ hγex))

/-- The cofinality `cofinality X` (`cf(X)`): the least ordinal admitting a cofinal function into
`X` (or `∅` if none exists). -/
noncomputable def cofinality (X : V) : V := by
  classical
  exact if hX : HasCofinalFunction X then
    Classical.choose! (existsUnique_cofinality X hX)
  else ∅

lemma cofinality_spec {X : V} (hX : HasCofinalFunction X) :
    IsOrdinal (cofinality X) ∧ (∃ f, IsCofinalFunction f (cofinality X) X) ∧
    ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → cofinality X ⊆ ξ := by
  simp only [cofinality, hX, ↓reduceDIte]
  exact Classical.choose!_spec (existsUnique_cofinality X hX)

lemma cofinality_isOrdinal {X : V} (hX : HasCofinalFunction X) : IsOrdinal (cofinality X) :=
  (cofinality_spec hX).1

lemma cofinality_hasFunction {X : V} (hX : HasCofinalFunction X) :
    ∃ f, IsCofinalFunction f (cofinality X) X := (cofinality_spec hX).2.1

lemma cofinality_least {X ξ : V} (hX : HasCofinalFunction X) (hξ : IsOrdinal ξ)
    (h : ∃ g, IsCofinalFunction g ξ X) : cofinality X ⊆ ξ :=
  (cofinality_spec hX).2.2 ξ hξ h

lemma cofinality_eq_total_iff (X α : V) :
    α = cofinality X ↔
      (IsOrdinal α ∧ (∃ f, IsCofinalFunction f α X) ∧
        ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → α ⊆ ξ) ∨
      (¬ HasCofinalFunction X ∧ α = ∅) := by
  by_cases hX : HasCofinalFunction X
  · simp only [cofinality, hX, ↓reduceDIte, not_true_eq_false, false_and, or_false]
    exact Classical.choose!_eq_iff_right (existsUnique_cofinality X hX)
  · simp only [cofinality, hX, ↓reduceDIte, not_false_eq_true, true_and]
    exact ⟨Or.inr, fun h ↦ h.elim (fun ⟨h1, h2, _⟩ ↦ (hX ⟨α, h1, h2⟩).elim) id⟩

instance cofinality.definable : ℒₛₑₜ-function₁[V] cofinality := by
  have h : (fun α X : V ↦ α = cofinality X) =
      fun α X ↦ (IsOrdinal α ∧ (∃ f, IsCofinalFunction f α X) ∧
          ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → α ⊆ ξ) ∨
        (¬ HasCofinalFunction X ∧ α = ∅) := by
    funext α X; exact propext (cofinality_eq_total_iff X α)
  change ℒₛₑₜ-relation[V] (fun α X ↦ α = cofinality X)
  rw [h]; definability

/-- `κ` is regular if `cofinality κ = κ`. -/
def IsRegular (κ : V) : Prop := cofinality κ = κ

instance IsRegular.definable : ℒₛₑₜ-predicate[V] IsRegular := by
  unfold IsRegular; definability

/-! ### Basic properties of cofinality -/

lemma IsLimitOrdinal.empty_mem {α : V} (h : IsLimitOrdinal α) : (∅ : V) ∈ α := by
  have : IsOrdinal α := h.isOrdinal
  rcases IsOrdinal.mem_trichotomy (∅ : V) α with hlt | hEq | hgt
  · exact hlt
  · exact (h.ne_empty hEq.symm).elim
  · exact (not_mem_empty hgt).elim

lemma IsCofinalFunction.mem_iff {f α X x : V} (h : IsCofinalFunction f α X) :
    x ∈ X ↔ ∃ β ∈ α, x ∈ f ‘ β := by
  rw [← h.2.2, SetTheory.mem_sUnion_iff]
  constructor
  · rintro ⟨y, hyRan, hxy⟩
    obtain ⟨β, hβy⟩ := mem_range_iff.mp hyRan
    have hβα : β ∈ α := domain_eq_of_mem_function h.1.1 ▸ mem_domain_of_kpair_mem hβy
    exact ⟨β, hβα, (value_eq_of_kpair_mem h.1.1 hβy).symm ▸ hxy⟩
  · rintro ⟨β, hβα, hxf⟩
    exact ⟨f ‘ β, value_mem_range h.1.1 hβα, hxf⟩

lemma identity_isCofinalFunction {α : V} (hα : IsLimitOrdinal α) :
    IsCofinalFunction (identity α) α α := by
  have hid := identity_mem_function α
  have hval {x : V} (hx : x ∈ α) : (identity α) ‘ x = x :=
    value_eq_of_kpair_mem hid (kpair_mem_identity_iff.mpr ⟨hx, rfl⟩)
  refine ⟨⟨hid, fun β hβ γ hγ hlt ↦ by rwa [hval hβ, hval hγ]⟩,
    range_subset_of_mem_function hid, ?_⟩
  have hran : range (identity α) = α := by ext y; simp [mem_range_iff]
  rw [hran]
  exact hα.sUnion_eq

lemma hasCofinalFunction_of_isLimitOrdinal {α : V} (hα : IsLimitOrdinal α) :
    HasCofinalFunction α :=
  ⟨α, hα.isOrdinal, identity α, identity_isCofinalFunction hα⟩

lemma IsCofinalFunction.comp {f α β g X : V} [IsOrdinal X]
    (hf : IsCofinalFunction f α β) (hg : IsCofinalFunction g β X) :
    IsCofinalFunction (compose f g) α X := by
  have hcomp : compose f g ∈ X ^ α := compose_function hf.1.1 hg.1.1
  refine ⟨⟨hcomp, fun ξ hξ ζ hζ hlt ↦ ?_⟩, range_subset_of_mem_function hcomp, ?_⟩
  · rw [value_compose_eq hf.1.1 hg.1.1 hξ, value_compose_eq hf.1.1 hg.1.1 hζ]
    exact hg.1.2 _ (value_mem_of_mem_function hf.1.1 hξ) _ (value_mem_of_mem_function hf.1.1 hζ)
      (hf.1.2 ξ hξ ζ hζ hlt)
  · apply subset_antisymm
    · intro x hx
      obtain ⟨y, hyRan, hxy⟩ := mem_sUnion_iff.mp hx
      exact IsOrdinal.toIsTransitive.transitive y (range_subset_of_mem_function hcomp y hyRan) x hxy
    · intro x hxX
      obtain ⟨δ, hδβ, hxδ⟩ := hg.mem_iff.mp hxX
      obtain ⟨ξ, hξα, hδf⟩ := hf.mem_iff.mp hδβ
      have hfg : g ‘ δ ∈ (compose f g) ‘ ξ := by
        rw [value_compose_eq hf.1.1 hg.1.1 hξα]
        exact hg.1.2 δ hδβ (f ‘ ξ) (value_mem_of_mem_function hf.1.1 hξα) hδf
      have hord : IsOrdinal ((compose f g) ‘ ξ) :=
        IsOrdinal.of_mem (value_mem_of_mem_function hcomp hξα)
      exact mem_sUnion_iff.mpr ⟨(compose f g) ‘ ξ, value_mem_range hcomp hξα,
        hord.transitive (g ‘ δ) hfg x hxδ⟩

lemma cofinality_subset {α : V} (hα : IsLimitOrdinal α) : cofinality α ⊆ α :=
  cofinality_least (hasCofinalFunction_of_isLimitOrdinal hα) hα.isOrdinal
    ⟨identity α, identity_isCofinalFunction hα⟩

lemma cofinality_isLimitOrdinal {α : V} (hα : IsLimitOrdinal α) :
    IsLimitOrdinal (cofinality α) := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hα
  have hord : IsOrdinal (cofinality α) := cofinality_isOrdinal hHas
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
  rcases IsOrdinal.zero_or_succ_or_limit (α := cofinality α) with h0 | ⟨β, hβord, hsucc⟩ | hlim
  · exfalso
    obtain ⟨γ, hγ, _⟩ := hf.mem_iff.mp hα.empty_mem
    exact not_mem_empty (h0 ▸ hγ)
  · exfalso
    have hβcf : β ∈ cofinality α := hsucc ▸ mem_succ_self β
    have hfβ : f ‘ β ∈ α := value_mem_of_mem_function hf.1.1 hβcf
    have hsuccf : succ (f ‘ β) ∈ α := hα.succ_mem hfβ
    obtain ⟨γ, hγcf, hlt⟩ := hf.mem_iff.mp hsuccf
    have hγord : IsOrdinal γ := IsOrdinal.of_mem (h := hord) hγcf
    have hfγsub : f ‘ γ ⊆ f ‘ β := by
      rcases mem_succ_iff.mp (hsucc ▸ hγcf) with rfl | hγβ
      · exact subset_refl _
      · exact (IsOrdinal.of_mem (h := hα.isOrdinal) hfβ).transitive _ (hf.1.2 γ hγcf β hβcf hγβ)
    exact mem_irrefl (f ‘ β) (hfγsub (f ‘ β) (IsTransitive.mem_trans
      (IsOrdinal.of_mem (h := hα.isOrdinal) (value_mem_of_mem_function hf.1.1 hγcf)).toIsTransitive
      (mem_succ_self (f ‘ β)) hlt))
  · exact hlim

/-- Idempotence of cofinality: `cofinality (cofinality α) = cofinality α`. -/
theorem cofinality_cofinality_eq {α : V} (hα : IsLimitOrdinal α) :
    cofinality (cofinality α) = cofinality α := by
  have hlim : IsLimitOrdinal (cofinality α) := cofinality_isLimitOrdinal hα
  have hHas := hasCofinalFunction_of_isLimitOrdinal hα
  have hHas' := hasCofinalFunction_of_isLimitOrdinal hlim
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHas'
  obtain ⟨g, hg⟩ := cofinality_hasFunction hHas
  have : IsOrdinal α := hα.isOrdinal
  exact subset_antisymm (cofinality_subset hlim)
    (cofinality_least hHas (cofinality_isOrdinal hHas') ⟨compose f g, hf.comp hg⟩)

theorem cofinality_isRegular {α : V} (hα : IsLimitOrdinal α) : IsRegular (cofinality α) :=
  cofinality_cofinality_eq hα

/-! ### Small covering number -/

/-- `f : α → ℘ X` covers `X` by subsets strictly smaller than `X`. -/
def IsSmallCoveringFunction (f α X : V) : Prop :=
  f ∈ ℘ X ^ α ∧ (∀ Y ∈ range f, Y <# X) ∧ ⋃ˢ range f = X

instance IsSmallCoveringFunction.definable : ℒₛₑₜ-relation₃[V] IsSmallCoveringFunction := by
  unfold IsSmallCoveringFunction; definability

def HasSmallCoveringFunction (X : V) : Prop :=
  ∃ α, IsOrdinal α ∧ ∃ f, IsSmallCoveringFunction f α X

instance HasSmallCoveringFunction.definable : ℒₛₑₜ-predicate[V] HasSmallCoveringFunction := by
  unfold HasSmallCoveringFunction; definability

lemma existsUnique_coveringNumber (X : V) (hX : HasSmallCoveringFunction X) :
    ∃! α : V, IsOrdinal α ∧ (∃ f, IsSmallCoveringFunction f α X) ∧
      ∀ ξ, IsOrdinal ξ → (∃ g, IsSmallCoveringFunction g ξ X) → α ⊆ ξ := by
  obtain ⟨α₀, hα₀, f₀, hf₀⟩ := hX
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦ ∃ f, IsSmallCoveringFunction f α X) := by definability
  obtain ⟨β, hβ, hleast⟩ := exists_minimal _ hP ⟨⟨α₀, hα₀⟩, f₀, hf₀⟩
  refine ExistsUnique.intro β.val ⟨β.ordinal, hβ, fun ξ hξ hξex ↦
    Ordinal.le_def.mp (hleast ⟨ξ, hξ⟩ hξex)⟩ fun γ ⟨hγord, hγex, hγleast⟩ ↦ ?_
  exact subset_antisymm (hγleast β.val β.ordinal hβ) (Ordinal.le_def.mp (hleast ⟨γ, hγord⟩ hγex))

/-- The least ordinal `α` such that `X` is a union of `α` subsets each strictly smaller than `X`
(or `∅` if none exists). -/
noncomputable def coveringNumber (X : V) : V := by
  classical
  exact if hX : HasSmallCoveringFunction X then
    Classical.choose! (existsUnique_coveringNumber X hX)
  else ∅

lemma coveringNumber_spec {X : V} (hX : HasSmallCoveringFunction X) :
    IsOrdinal (coveringNumber X) ∧ (∃ f, IsSmallCoveringFunction f (coveringNumber X) X) ∧
    ∀ ξ, IsOrdinal ξ → (∃ g, IsSmallCoveringFunction g ξ X) → coveringNumber X ⊆ ξ := by
  simp only [coveringNumber, hX, ↓reduceDIte]
  exact Classical.choose!_spec (existsUnique_coveringNumber X hX)

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Limit and weakly inaccessible cardinals -/

/-- `κ` is a limit cardinal: an infinite cardinal that is not a Hartogs successor. -/
def IsLimitCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ¬ ∃ ξ, κ = hartogs ξ

instance IsLimitCardinal.definable : ℒₛₑₜ-predicate[V] IsLimitCardinal := by
  unfold IsLimitCardinal; definability

/-- `κ` is weakly inaccessible if it is an uncountable regular limit cardinal. -/
def IsWeaklyInaccessible (κ : V) : Prop :=
  IsLimitCardinal κ ∧ IsRegular κ ∧ κ ≠ ω

instance IsWeaklyInaccessible.definable : ℒₛₑₜ-predicate[V] IsWeaklyInaccessible := by
  unfold IsWeaklyInaccessible; definability

/-! ### Order type of a subset of an ordinal -/

lemma memRelOn_subset_eq {α X : V} (hX : X ⊆ α) :
    memRelOn X = memRelOn α ∩ (X ×ˢ X) := by
  ext p
  simp only [memRelOn, mem_inter_iff, mem_sep_iff]
  constructor
  · rintro ⟨hp, x, y, rfl, hlt⟩
    obtain ⟨hx, hy⟩ := kpair_mem_iff.mp hp
    exact ⟨⟨kpair_mem_iff.mpr ⟨hX x hx, hX y hy⟩, x, y, rfl, hlt⟩, hp⟩
  · rintro ⟨⟨_, x, y, rfl, hlt⟩, hp⟩
    exact ⟨hp, x, y, rfl, hlt⟩

lemma wellOrderOn_memRelOn_subset {α X : V} [IsOrdinal α] (hX : X ⊆ α) :
    IsWellOrderOn (memRelOn X) X := by
  rw [memRelOn_subset_eq hX]
  exact wellOrderOn_memRelOn.restrict_subset hX

lemma subset_of_isOrderIso_memRelOn_subset {α β X f : V} [IsOrdinal α] [hβ : IsOrdinal β]
    (hX : X ⊆ α) (hf : IsOrderIso (memRelOn β) β (memRelOn X) X f) : β ⊆ α := by
  have hle : ∀ γ : Ordinal V, γ.val ∈ β → γ.val ⊆ f ‘ γ.val := by
    apply transfinite_induction (fun γ ↦ γ ∈ β → γ ⊆ f ‘ γ) (by definability)
    intro γ ih hγβ x hxγ
    have hξβ : x ∈ β := hβ.transitive γ.val hγβ x hxγ
    have hξord : IsOrdinal x := IsOrdinal.of_mem (h := hβ) hξβ
    have hsub : x ⊆ f ‘ x := ih ⟨x, hξord⟩ hxγ hξβ
    have hlt : f ‘ x ∈ f ‘ γ.val :=
      (kpair_mem_memRelOn_iff.mp ((hf.rel_iff hξβ hγβ).mp
        (kpair_mem_memRelOn_iff.mpr ⟨hξβ, hγβ, hxγ⟩))).2.2
    have hordγ : IsOrdinal (f ‘ γ.val) :=
      IsOrdinal.of_mem (hX _ (value_mem_of_mem_function hf.1 hγβ))
    have hordx : IsOrdinal (f ‘ x) :=
      IsOrdinal.of_mem (hX _ (value_mem_of_mem_function hf.1 hξβ))
    rcases IsOrdinal.subset_iff.mp hsub with hEq | hmem
    · exact hEq.symm ▸ hlt
    · exact hordγ.transitive (f ‘ x) hlt x hmem
  intro γ hγβ
  have hγord : IsOrdinal γ := IsOrdinal.of_mem (h := hβ) hγβ
  have hfγ : f ‘ γ ∈ α := hX _ (value_mem_of_mem_function hf.1 hγβ)
  have hsub : γ ⊆ f ‘ γ := hle ⟨γ, hγord⟩ hγβ
  have : IsOrdinal (f ‘ γ) := IsOrdinal.of_mem hfγ
  rcases IsOrdinal.subset_iff.mp hsub with hEq | hmem
  · exact hEq ▸ hfγ
  · exact IsOrdinal.toIsTransitive.transitive (f ‘ γ) hfγ γ hmem

lemma wellOrderTypeVal_memRelOn_subset_subset {α X : V} [IsOrdinal α] (hX : X ⊆ α) :
    wellOrderTypeVal (memRelOn X) X (wellOrderOn_memRelOn_subset hX) ⊆ α := by
  obtain ⟨hord, f, hf⟩ := wellOrderTypeVal_spec (memRelOn X) X (wellOrderOn_memRelOn_subset hX)
  exact subset_of_isOrderIso_memRelOn_subset hX hf

/-! ### Reducing nondecreasing and arbitrary cofinal functions -/

lemma cofinality_subset_of_isNondecreasing {α β f : V} (hα : IsLimitOrdinal α)
    [hβ : IsOrdinal β] (hf : IsNondecreasingFunction f β α) (hcof : IsCofinal (range f) α) :
    cofinality α ⊆ β := by
  let S : V := {δ ∈ β ; ∀ ξ ∈ δ, f ‘ ξ ∈ f ‘ δ}
  have hSsub : S ⊆ β := sep_subset
  let γ := wellOrderTypeVal (memRelOn S) S (wellOrderOn_memRelOn_subset hSsub)
  obtain ⟨hγord, h, hh⟩ := wellOrderTypeVal_spec (memRelOn S) S (wellOrderOn_memRelOn_subset hSsub)
  have hγβ : γ ⊆ β := wellOrderTypeVal_memRelOn_subset_subset hSsub
  have hfS : f ↾ S ∈ α ^ S := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨hpf, x, hxS, y, rfl⟩ := mem_restrict_iff.mp hp
      exact kpair_mem_iff.mpr
        ⟨hxS, range_subset_of_mem_function hf.1 y (mem_range_of_kpair_mem hpf)⟩
    · intro x hxS
      obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x (hSsub x hxS)
      have : IsFunction f := IsFunction.of_mem hf.1
      exact ExistsUnique.intro y (kpair_mem_restrict_iff.mpr ⟨hxy, hxS⟩)
        fun y' hy' ↦ IsFunction.unique (kpair_mem_restrict_iff.mp hy').1 hxy
  have hvalS {x : V} (hxS : x ∈ S) : (f ↾ S) ‘ x = f ‘ x := by
    obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.1 x (hSsub x hxS)
    exact (value_eq_of_kpair_mem hfS (kpair_mem_restrict_iff.mpr ⟨hxy, hxS⟩)).trans
      (value_eq_of_kpair_mem hf.1 hxy).symm
  let g := compose h (f ↾ S)
  have hgfun : g ∈ α ^ γ := compose_function hh.1 hfS
  have hgcof : IsCofinalFunction g γ α := by
    refine ⟨⟨hgfun, fun ξ₁ hξ₁ ξ₂ hξ₂ hlt ↦ ?_⟩, range_subset_of_mem_function hgfun, ?_⟩
    · have hs₁ : h ‘ ξ₁ ∈ S := value_mem_of_mem_function hh.1 hξ₁
      have hs₂ : h ‘ ξ₂ ∈ S := value_mem_of_mem_function hh.1 hξ₂
      have hltS : h ‘ ξ₁ ∈ h ‘ ξ₂ :=
        (kpair_mem_memRelOn_iff.mp ((hh.rel_iff hξ₁ hξ₂).mp
          (kpair_mem_memRelOn_iff.mpr ⟨hξ₁, hξ₂, hlt⟩))).2.2
      rw [value_compose_eq hh.1 hfS hξ₁, value_compose_eq hh.1 hfS hξ₂, hvalS hs₁, hvalS hs₂]
      exact (mem_sep_iff.mp hs₂).2 (h ‘ ξ₁) hltS
    · apply subset_antisymm
      · intro x hx
        obtain ⟨y, hyRan, hxy⟩ := mem_sUnion_iff.mp hx
        exact hα.isOrdinal.transitive y (range_subset_of_mem_function hgfun y hyRan) x hxy
      · intro x hxα
        have hxU : x ∈ ⋃ˢ range f := hcof.2.symm ▸ hxα
        obtain ⟨y, hyRan, hxy⟩ := mem_sUnion_iff.mp hxU
        obtain ⟨δ₀, hδ₀y⟩ := mem_range_iff.mp hyRan
        have hδ₀β : δ₀ ∈ β := domain_eq_of_mem_function hf.1 ▸ mem_domain_of_kpair_mem hδ₀y
        have hP : ℒₛₑₜ-predicate[V] (fun δ ↦ δ ∈ β ∧ x ∈ f ‘ δ) := by definability
        obtain ⟨δ, ⟨hδβ, hxδ⟩, hmin⟩ := exists_minimal _ hP
          ⟨⟨δ₀, IsOrdinal.of_mem (h := hβ) hδ₀β⟩, hδ₀β,
            (value_eq_of_kpair_mem hf.1 hδ₀y).symm ▸ hxy⟩
        have hδS : δ.val ∈ S := by
          refine mem_sep_iff.mpr ⟨hδβ, fun ξ hξδ ↦ ?_⟩
          have hξβ : ξ ∈ β := hβ.transitive δ.val hδβ ξ hξδ
          have hξord : IsOrdinal ξ := IsOrdinal.of_mem (h := hβ) hξβ
          have hxnot : x ∉ f ‘ ξ := fun hxξ ↦ not_lt_of_ge (hmin ⟨ξ, hξord⟩ ⟨hξβ, hxξ⟩) hξδ
          have hsub : f ‘ ξ ⊆ f ‘ δ.val := hf.2 ξ hξβ δ.val hδβ hξδ
          have : IsOrdinal (f ‘ ξ) := IsOrdinal.of_mem (h := hα.isOrdinal)
            (value_mem_of_mem_function hf.1 hξβ)
          have : IsOrdinal (f ‘ δ.val) := IsOrdinal.of_mem (h := hα.isOrdinal)
            (value_mem_of_mem_function hf.1 hδβ)
          rcases IsOrdinal.subset_iff.mp hsub with hEq | hlt
          · exact (hxnot (hEq.symm ▸ hxδ)).elim
          · exact hlt
        obtain ⟨ξ, hξδ⟩ := mem_range_iff.mp (hh.range_eq.symm ▸ hδS)
        have hξγ : ξ ∈ γ := by
          change ξ ∈ wellOrderTypeVal (memRelOn S) S (wellOrderOn_memRelOn_subset hSsub)
          exact hh.domain_eq ▸ mem_domain_of_kpair_mem hξδ
        have hEqg : g ‘ ξ = f ‘ δ.val := by
          rw [value_compose_eq hh.1 hfS hξγ, value_eq_of_kpair_mem hh.1 hξδ, hvalS hδS]
        exact mem_sUnion_iff.mpr ⟨g ‘ ξ, value_mem_range hgfun hξγ, hEqg.symm ▸ hxδ⟩
  exact subset_trans
    (cofinality_least (hasCofinalFunction_of_isLimitOrdinal hα) hγord ⟨g, hgcof⟩) hγβ

/-- Any function `f : β → α` with cofinal range in a limit ordinal `α` satisfies
`cofinality α ⊆ β`. -/
theorem cofinality_subset_of_mem_function_of_isCofinal {α β f : V} (hα : IsLimitOrdinal α)
    [hβ : IsOrdinal β] (hf : f ∈ α ^ β) (hcof : IsCofinal (range f) α) :
    cofinality α ⊆ β := by
  have hP : ℒₛₑₜ-predicate[V] (fun δ ↦ δ ⊆ β ∧ ⋃ˢ image f δ = α) := by definability
  have himgβ : image f β = range f := by
    ext y
    simp only [mem_image_iff, mem_range_iff]
    exact ⟨fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩,
      fun ⟨x, hxy⟩ ↦ ⟨x, domain_eq_of_mem_function hf ▸ mem_domain_of_kpair_mem hxy, hxy⟩⟩
  obtain ⟨δ, ⟨hδsub, hδeq⟩, hleast⟩ :=
    exists_minimal _ hP ⟨⟨β, hβ⟩, subset_refl β, by rw [himgβ, hcof.2]⟩
  have hδlim : IsLimitOrdinal δ.val := by
    rcases δ.zero_or_succ_or_limit with h0 | ⟨η, hsucc⟩ | hlim
    · exfalso
      have hxα : (∅ : V) ∈ α := hα.empty_mem
      rw [← hδeq, h0, Ordinal.bot_val_eq] at hxα
      obtain ⟨y, hy, _⟩ := mem_sUnion_iff.mp hxα
      obtain ⟨z, hz, _⟩ := mem_image_iff.mp hy
      exact not_mem_empty hz
    · exfalso
      have hηδ : η.val ∈ δ.val := hsucc ▸ Ordinal.lt_succ η
      have hηβ : η.val ∈ β := hδsub η.val hηδ
      have hηsub : η.val ⊆ β := hβ.transitive η.val hηβ
      have hηord : IsOrdinal (⋃ˢ image f η.val) := IsOrdinal.sUnion fun y hy ↦
        IsOrdinal.of_mem (h := hα.isOrdinal) (image_subset_of_mem_function hf y hy)
      have hηlt : ⋃ˢ image f η.val ∈ α := by
        have hsub : ⋃ˢ image f η.val ⊆ α := fun x hx ↦ by
          obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
          exact hα.isOrdinal.transitive y (image_subset_of_mem_function hf y hy) x hxy
        have : IsOrdinal α := hα.isOrdinal
        rcases IsOrdinal.subset_iff.mp hsub with hEq | hlt
        · exact (not_lt_of_ge (hleast η ⟨hηsub, hEq⟩) hηδ).elim
        · exact hlt
      have hfη : f ‘ η.val ∈ α := value_mem_of_mem_function hf hηβ
      let M := (⋃ˢ image f η.val) ∪ (f ‘ η.val)
      have hMα : M ∈ α := by
        have : IsOrdinal (f ‘ η.val) := IsOrdinal.of_mem (h := hα.isOrdinal) hfη
        rcases IsOrdinal.subset_or_supset (⋃ˢ image f η.val) (f ‘ η.val) with h | h
        · simpa [M, union_eq_right_of_subset h] using hfη
        · simpa [M, union_eq_left_of_subset h] using hηlt
      have hMord : IsOrdinal M := IsOrdinal.of_mem (h := hα.isOrdinal) hMα
      have hsuccMax : succ M ∈ α := hα.succ_mem hMα
      rw [← hδeq, mem_sUnion_iff] at hsuccMax
      obtain ⟨y, hy, hmem⟩ := hsuccMax
      obtain ⟨ξ, hξs, hξy⟩ := mem_image_iff.mp hy
      have hξs' : ξ ∈ succ η.val := by rwa [← Ordinal.succ_val, ← hsucc]
      have hySubM : y ⊆ M := by
        rcases mem_succ_iff.mp hξs' with rfl | hξη
        · have hyEq : y = f ‘ η.val := (value_eq_of_kpair_mem hf hξy).symm
          exact hyEq ▸ subset_union_right (⋃ˢ image f η.val) (f ‘ η.val)
        · exact subset_trans (subset_sUnion_of_mem (mem_image_of_kpair_mem hξη hξy))
            (subset_union_left (⋃ˢ image f η.val) (f ‘ η.val))
      have hMy : M ∈ y :=
        (IsOrdinal.of_mem (h := hα.isOrdinal) (image_subset_of_mem_function hf y hy)).transitive
          (succ M) hmem M (mem_succ_self M)
      exact mem_irrefl M (hySubM M hMy)
    · exact hlim
  let G : V → V := fun ξ ↦ ⋃ˢ image f ξ
  have hG : ℒₛₑₜ-function₁[V] G := by unfold G; definability
  have hmap : ∀ ξ ∈ δ.val, G ξ ∈ α := by
    intro ξ hξδ
    have hξord : IsOrdinal ξ := IsOrdinal.of_mem (h := δ.ordinal) hξδ
    have hξsub : ξ ⊆ β := subset_trans (δ.ordinal.transitive ξ hξδ) hδsub
    have hGord : IsOrdinal (G ξ) := IsOrdinal.sUnion fun y hy ↦
      IsOrdinal.of_mem (h := hα.isOrdinal) (image_subset_of_mem_function hf y hy)
    have hGsub : G ξ ⊆ α := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hα.isOrdinal.transitive y (image_subset_of_mem_function hf y hy) x hxy
    have : IsOrdinal α := hα.isOrdinal
    rcases IsOrdinal.subset_iff.mp hGsub with hEq | hlt
    · exact (not_lt_of_ge (hleast ⟨ξ, hξord⟩ ⟨hξsub, hEq⟩) hξδ).elim
    · exact hlt
  let g := graphOfDefinable δ.val α G hG
  have hgfun : g ∈ α ^ δ.val := graphOfDefinable_mem_function hG hmap
  have hgnondec : IsNondecreasingFunction g δ.val α := by
    refine ⟨hgfun, fun ξ₁ hξ₁ ξ₂ hξ₂ hlt ↦ ?_⟩
    rw [value_graphOfDefinable hG hmap hξ₁, value_graphOfDefinable hG hmap hξ₂]
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact mem_sUnion_iff.mpr ⟨y, image_mono
      ((IsOrdinal.of_mem (h := δ.ordinal) hξ₂).transitive ξ₁ hlt) y hy, hxy⟩
  have hgcof : IsCofinal (range g) α := by
    refine ⟨range_subset_of_mem_function hgfun, subset_antisymm ?_ ?_⟩
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hα.isOrdinal.transitive y (range_subset_of_mem_function hgfun y hy) x hxy
    · intro x hxα
      rw [← hδeq, mem_sUnion_iff] at hxα
      obtain ⟨y, hy, hxy⟩ := hxα
      obtain ⟨η, hηδ, hηy⟩ := mem_image_iff.mp hy
      have hsucc : succ η ∈ δ.val := hδlim.succ_mem hηδ
      have hxG : x ∈ G (succ η) :=
        mem_sUnion_iff.mpr ⟨y, mem_image_of_kpair_mem (mem_succ_self η) hηy, hxy⟩
      exact mem_sUnion_iff.mpr ⟨g ‘ (succ η), value_mem_range hgfun hsucc,
        (value_graphOfDefinable hG hmap hsucc).symm ▸ hxG⟩
  have : IsOrdinal δ.val := δ.ordinal
  exact subset_trans (cofinality_subset_of_isNondecreasing hα hgnondec hgcof) hδsub

/-- The cofinality of a limit ordinal is a regular cardinal. -/
theorem cofinality_isCardinal {α : V} (hα : IsLimitOrdinal α) : IsCardinal (cofinality α) := by
  have hHas := hasCofinalFunction_of_isLimitOrdinal hα
  have hcfOrd : IsOrdinal (cofinality α) := cofinality_isOrdinal hHas
  refine ⟨hcfOrd, fun β hβ heq ↦ ?_⟩
  have : IsOrdinal β := IsOrdinal.of_mem (h := hcfOrd) hβ
  obtain ⟨e, he⟩ := heq.exists_bijective
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
  have hcomp : compose e f ∈ α ^ β := compose_function he.1 hf.1.1
  have hran : range (compose e f) = range f := by
    ext y
    simp only [mem_range_iff, kpair_mem_compose_iff]
    constructor
    · rintro ⟨_, γ, _, hγy⟩; exact ⟨γ, hγy⟩
    · rintro ⟨γ, hγy⟩
      have hγcf : γ ∈ cofinality α :=
        domain_eq_of_mem_function hf.1.1 ▸ mem_domain_of_kpair_mem hγy
      obtain ⟨ξ, hξγ⟩ := mem_range_iff.mp (he.range_eq.symm ▸ hγcf)
      exact ⟨ξ, γ, hξγ, hγy⟩
  have hsub := cofinality_subset_of_mem_function_of_isCofinal hα hcomp (hran.symm ▸ hf.2)
  exact mem_irrefl β (hsub β hβ)

lemma cofinality_subset_card_of_isCofinal {α X : V} (hα : IsLimitOrdinal α)
    (hX : IsCofinal X α) : cofinality α ⊆ card X := by
  have : IsOrdinal α := hα.isOrdinal
  have hwo := wellOrderOn_memRelOn_subset (α := α) (X := X) hX.1
  obtain ⟨hτord, f, hf⟩ := wellOrderTypeVal_spec (memRelOn X) X hwo
  have hXc : ∃ κ, IsCardinal κ ∧ κ ≋ X := by
    obtain ⟨κ, hκ, hκeq⟩ := exists_isCardinal_cardEQ_of_isOrdinal hτord
    exact ⟨κ, hκ, hκeq.trans (CardEQ.of_bijective hf.bijective)⟩
  obtain ⟨e, he⟩ := (card_cardEQ hXc).exists_bijective
  have heFun : e ∈ α ^ card X := mem_function_of_mem_function_of_subset he.1 hX.1
  have : IsOrdinal (card X) := (card_isCardinal hXc).1
  exact cofinality_subset_of_mem_function_of_isCofinal hα heFun (he.range_eq.symm ▸ hX)

/-! ### Covering number equals cofinality for infinite cardinals -/

lemma hasSmallCoveringFunction_of_isCardinal_of_ω_subset {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) : HasSmallCoveringFunction κ := by
  have hlim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  obtain ⟨f, hf⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hlim)
  have hcfOrd := cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hlim)
  refine ⟨cofinality κ, hcfOrd, f, ?_, ?_, hf.2.2⟩
  · exact mem_function_of_mem_function_of_subset hf.1.1 fun y hy ↦
      mem_power_iff.mpr (hκ.1.transitive y hy)
  · intro Y hY
    have hYκ : Y ∈ κ := hf.2.1 Y hY
    refine ⟨cardLE_of_subset (hκ.1.transitive Y hYκ), fun hle ↦ ?_⟩
    exact hκ.2 Y hYκ ⟨cardLE_of_subset (hκ.1.transitive Y hYκ), hle⟩

private lemma definable_kpair_rel {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] :
    ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) := by definability

private lemma definable_least_in_rel {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] (A B P : V) :
    ℒₛₑₜ-predicate[V] (fun q ↦ ∃ x ∈ A, ∃ p ∈ B, q = ⟨x, p⟩ₖ ∧
      R x p ∧ ∀ p' ∈ B, R x p' → p' = p ∨ ⟨p, p'⟩ₖ ∈ P) := by definability

private lemma definable_least_not_mem {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] (A B : V) :
    ℒₛₑₜ-predicate[V] (fun p ↦ ∃ i ∈ A, ∃ y ∈ B, ¬ R i y ∧ p = ⟨i, y⟩ₖ ∧
      ∀ z ∈ B, ¬ R i z → y ⊆ z) := by definability

private lemma definable_not_rel_right {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] (B i : V) :
    ℒₛₑₜ-predicate[V] (fun y ↦ y ∈ B ∧ ¬ R i y) := by definability

private lemma definable_rel_right {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] (i : V) :
    ℒₛₑₜ-predicate[V] (fun y ↦ R i y) := by definability

private lemma definable_inPre (B g : V) {T : V → V} [ℒₛₑₜ-function₁[V] T] :
    ℒₛₑₜ-relation[V] (fun x p ↦ p ∈ B ∧ ∃ e,
      IsOrderIso (memRelOn (T (kpair.π₁ p))) (T (kpair.π₁ p))
        (memRelOn (g ‘ (kpair.π₁ p))) (g ‘ (kpair.π₁ p)) e ∧
      ⟨kpair.π₂ p, x⟩ₖ ∈ e) := by definability

/-- For every infinite cardinal `κ`, the least number of `<# κ` subsets covering `κ` equals
`cofinality κ`. -/
theorem coveringNumber_eq_cofinality_of_isCardinal_of_ω_subset {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) : coveringNumber κ = cofinality κ := by
  have hlim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hHasCof := hasCofinalFunction_of_isLimitOrdinal hlim
  have hHasCov := hasSmallCoveringFunction_of_isCardinal_of_ω_subset hκ hω
  obtain ⟨hcovOrd, ⟨g, hgFun, hgSmall, hgCov⟩, hcovLeast⟩ := coveringNumber_spec hHasCov
  have hle₁ : coveringNumber κ ⊆ cofinality κ := by
    obtain ⟨f, hf⟩ := cofinality_hasFunction hHasCof
    refine hcovLeast (cofinality κ) (cofinality_isOrdinal hHasCof) ⟨f, ?_, ?_, hf.2.2⟩
    · exact mem_function_of_mem_function_of_subset hf.1.1 fun y hy ↦
        mem_power_iff.mpr (hκ.1.transitive y hy)
    · intro Y hY
      have hYκ : Y ∈ κ := hf.2.1 Y hY
      exact ⟨cardLE_of_subset (hκ.1.transitive Y hYκ), fun hle ↦
        hκ.2 Y hYκ ⟨cardLE_of_subset (hκ.1.transitive Y hYκ), hle⟩⟩
  have hle₂ : cofinality κ ⊆ coveringNumber κ := by
    let α := coveringNumber κ
    have hαOrd : IsOrdinal α := hcovOrd
    have hcfOrd : IsOrdinal (cofinality κ) := cofinality_isOrdinal hHasCof
    by_contra hnotSub
    have hαlt : α ∈ cofinality κ := by
      rcases IsOrdinal.mem_trichotomy α (cofinality κ) with h | hEq | hgt
      · exact h
      · exact (hnotSub (hEq ▸ subset_refl _)).elim
      · exact (hnotSub (hαOrd.transitive _ hgt)).elim
    have hακ : α ∈ κ := cofinality_subset hlim α hαlt
    let T : V → V := fun ξ ↦ wellOrderTypeValTotal (memRelOn (g ‘ ξ)) (g ‘ ξ)
    have hT : ℒₛₑₜ-function₁[V] T := by unfold T; definability
    have hTlt : ∀ ξ ∈ α, T ξ ∈ κ := by
      have : IsOrdinal κ := hκ.1
      intro ξ hξ
      have hYran : g ‘ ξ ∈ range g := value_mem_range hgFun hξ
      have hYsub : g ‘ ξ ⊆ κ := mem_power_iff.mp (range_subset_of_mem_function hgFun _ hYran)
      have hwo := wellOrderOn_memRelOn_subset (α := κ) hYsub
      have hTeq : T ξ = wellOrderTypeVal (memRelOn (g ‘ ξ)) (g ‘ ξ) hwo :=
        wellOrderTypeValTotal_of_wellOrderOn hwo
      have hTsub : T ξ ⊆ κ := hTeq ▸ wellOrderTypeVal_memRelOn_subset_subset hYsub
      obtain ⟨hτord, e, he⟩ := wellOrderTypeVal_spec (memRelOn (g ‘ ξ)) (g ‘ ξ) hwo
      have : IsOrdinal (T ξ) := hTeq ▸ hτord
      rcases IsOrdinal.subset_iff.mp hTsub with hEq | hlt
      · exact ((hgSmall _ hYran).2 ((hEq ▸ hTeq ▸ (CardEQ.of_bijective he.bijective).le))).elim
      · exact hlt
    let t := graphOfDefinable α κ T hT
    have htFun : t ∈ κ ^ α := graphOfDefinable_mem_function hT hTlt
    have hUord : IsOrdinal (⋃ˢ range t) := IsOrdinal.sUnion fun y hy ↦
      IsOrdinal.of_mem (h := hκ.1) (range_subset_of_mem_function htFun y hy)
    have hUsub : ⋃ˢ range t ⊆ κ := fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hκ.1.transitive y (range_subset_of_mem_function htFun y hy) x hxy
    have hUlt : ⋃ˢ range t ∈ κ := by
      have : IsOrdinal κ := hκ.1
      rcases IsOrdinal.subset_iff.mp hUsub with hEq | hlt
      · exfalso
        have hcof : cofinality κ ⊆ α := cofinality_subset_of_mem_function_of_isCofinal hlim htFun
          ⟨range_subset_of_mem_function htFun, hEq⟩
        exact mem_irrefl α (hcof α hαlt)
      · exact hlt
    let μ := succ (⋃ˢ range t)
    have hμκ : μ ∈ κ := hlim.succ_mem hUlt
    have hμOrd : IsOrdinal μ := IsOrdinal.of_mem (h := hκ.1) hμκ
    have hTsubμ : ∀ ξ ∈ α, T ξ ⊆ μ := fun ξ hξ ↦
      subset_trans (subset_sUnion_of_mem ((value_graphOfDefinable hT hTlt hξ) ▸
        value_mem_range htFun hξ)) (fun x hx ↦ mem_succ_iff.mpr (Or.inr hx))
    let P := orderProdRel (memRelOn α) α (memRelOn μ) μ
    have hPwo : IsWellOrderOn P (α ×ˢ μ) :=
      orderProd_isWellOrderOn wellOrderOn_memRelOn wellOrderOn_memRelOn
    let InPre : V → V → Prop := fun x p ↦
      p ∈ α ×ˢ μ ∧ ∃ e,
        IsOrderIso (memRelOn (T (kpair.π₁ p))) (T (kpair.π₁ p))
          (memRelOn (g ‘ (kpair.π₁ p))) (g ‘ (kpair.π₁ p)) e ∧
        ⟨kpair.π₂ p, x⟩ₖ ∈ e
    have hInPre : ℒₛₑₜ-relation[V] InPre := @definable_inPre V _ _ _ (α ×ˢ μ) g T hT
    let ψ : V := sep (κ ×ˢ (α ×ˢ μ)) (fun q ↦
      ∃ x ∈ κ, ∃ p ∈ α ×ˢ μ, q = ⟨x, p⟩ₖ ∧
        InPre x p ∧ ∀ p' ∈ α ×ˢ μ, InPre x p' → p' = p ∨ ⟨p, p'⟩ₖ ∈ P)
      (@definable_least_in_rel V _ _ _ InPre hInPre κ (α ×ˢ μ) P)
    have hψFun : ψ ∈ (α ×ˢ μ) ^ κ := by
      have : IsOrdinal κ := hκ.1
      apply mem_function.intro sep_subset
      intro x hxκ
      have hxU : x ∈ ⋃ˢ range g := hgCov.symm ▸ hxκ
      obtain ⟨Y, hYran, hxY⟩ := mem_sUnion_iff.mp hxU
      obtain ⟨ξ, hξY⟩ := mem_range_iff.mp hYran
      have hξα : ξ ∈ α := by
        change ξ ∈ coveringNumber κ
        exact domain_eq_of_mem_function hgFun ▸ mem_domain_of_kpair_mem hξY
      have hgξ : g ‘ ξ = Y := value_eq_of_kpair_mem hgFun hξY
      have hYsub : g ‘ ξ ⊆ κ :=
        mem_power_iff.mp (range_subset_of_mem_function hgFun _ (hgξ ▸ hYran))
      have hwo := wellOrderOn_memRelOn_subset (α := κ) hYsub
      have hTeq : T ξ = wellOrderTypeVal (memRelOn (g ‘ ξ)) (g ‘ ξ) hwo :=
        wellOrderTypeValTotal_of_wellOrderOn hwo
      obtain ⟨_, e, he⟩ := wellOrderTypeVal_spec (memRelOn (g ‘ ξ)) (g ‘ ξ) hwo
      rw [← hTeq] at he
      obtain ⟨η, hηx⟩ := mem_range_iff.mp (he.range_eq.symm ▸ (hgξ.symm ▸ hxY))
      have hηT : η ∈ T ξ := he.domain_eq ▸ mem_domain_of_kpair_mem hηx
      let PreX : V := sep (α ×ˢ μ) (fun p ↦ InPre x p)
        (@definable_rel_right V _ _ _ InPre hInPre x)
      have hPreNe : IsNonempty PreX :=
        ⟨⟨ξ, η⟩ₖ, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hξα, hTsubμ ξ hξα η hηT⟩,
          kpair_mem_iff.mpr ⟨hξα, hTsubμ ξ hξα η hηT⟩, e, by simpa using he, by simpa using hηx⟩⟩
      obtain ⟨p, hpPre, hpMin⟩ := hPwo.2 PreX sep_subset hPreNe
      have hpProd : p ∈ α ×ˢ μ := sep_subset p hpPre
      have hpIn : InPre x p := (mem_sep_iff.mp hpPre).2
      have hpMin' : ∀ p' ∈ α ×ˢ μ, InPre x p' → p' = p ∨ ⟨p, p'⟩ₖ ∈ P := fun p' hp' hIn ↦
        hpMin p' (mem_sep_iff.mpr ⟨hp', hIn⟩)
      refine ExistsUnique.intro p (mem_sep_iff.mpr
        ⟨kpair_mem_iff.mpr ⟨hxκ, hpProd⟩, x, hxκ, p, hpProd, rfl, hpIn, hpMin'⟩) fun p' hp' ↦ ?_
      obtain ⟨_, x', _, p'', _, hEq, hp'In, hp'Min⟩ := mem_sep_iff.mp hp'
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      have hp'Pre : p' ∈ PreX := mem_sep_iff.mpr ⟨hp'In.1, hp'In⟩
      have hp'Least : IsLeastOf P PreX p' :=
        ⟨hp'Pre, fun q hq ↦ hp'Min q (sep_subset q hq) (mem_sep_iff.mp hq).2⟩
      exact IsLeastOf.unique hPwo.1 sep_subset hp'Least ⟨hpPre, hpMin⟩
    have hψInj : Injective ψ := by
      intro x₁ x₂ p h₁ h₂
      obtain ⟨_, x₁', _, p₁, _, hEq₁, hp₁In, _⟩ := mem_sep_iff.mp h₁
      obtain ⟨_, x₂', _, p₂, _, hEq₂, hp₂In, _⟩ := mem_sep_iff.mp h₂
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq₁
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq₂
      obtain ⟨hpProd, e₁, he₁, hx₁⟩ := hp₁In
      obtain ⟨_, e₂, he₂, hx₂⟩ := hp₂In
      have hξα : kpair.π₁ p ∈ α := by
        obtain ⟨ξ, hξ, _, _, hEq⟩ := mem_prod_iff.mp hpProd
        simpa [hEq] using hξ
      have hTord : IsOrdinal (T (kpair.π₁ p)) := IsOrdinal.of_mem (h := hκ.1) (hTlt _ hξα)
      have heEq : e₁ = e₂ := IsOrderIso.unique_of_wellOrder wellOrderOn_memRelOn he₁ he₂
      have : IsFunction e₁ := IsFunction.of_mem he₁.1
      exact IsFunction.unique hx₁ (heEq ▸ hx₂)
    have hκle : κ ≤# (α ×ˢ μ) := ⟨ψ, hψFun, hψInj⟩
    have hmulMem : cardMul α μ ∈ κ := cardMul_mem_of_isCardinal_of_mem hκ hω hακ hμκ
    have hmulSpec := cardMul_spec_of_isOrdinal (α := α) (β := μ)
    have hsub := hκ.subset_of_cardLE_of_isCardinal hmulSpec.1 (hκle.trans hmulSpec.2.ge)
    exact mem_irrefl (cardMul α μ) (hsub _ hmulMem)
  exact subset_antisymm hle₁ hle₂

/-! ### König's corollary -/

/-- **König's corollary** in pure `ZF`: for every infinite cardinal `κ`,
`¬ (κ ^ cofinality κ) ≤# κ`. -/
theorem not_cardLE_power_cofinality {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ¬ (κ ^ cofinality κ) ≤# κ := by
  have hlim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hHasCof := hasCofinalFunction_of_isLimitOrdinal hlim
  obtain ⟨h, hh⟩ := cofinality_hasFunction hHasCof
  rintro ⟨e, heFun, heInj⟩
  let InA : V → V → Prop := fun i y ↦
    y ∈ κ ∧ ∃ g ∈ κ ^ cofinality κ, ∃ x ∈ h ‘ i, ⟨g, x⟩ₖ ∈ e ∧ ⟨i, y⟩ₖ ∈ g
  have hInA : ℒₛₑₜ-relation[V] InA := by unfold InA; definability
  have hAne : ∀ i ∈ cofinality κ, ∃ y ∈ κ, ¬ InA i y := by
    intro i hi
    have hhiκ : h ‘ i ∈ κ := value_mem_of_mem_function hh.1.1 hi
    let Ai : V := sep κ (fun y ↦ InA i y) (@definable_rel_right V _ _ _ InA hInA i)
    have hAsub : Ai ⊆ κ := sep_subset
    have hAle : Ai ≤# h ‘ i := by
      let R : V → V → Prop := fun y x ↦
        x ∈ h ‘ i ∧ (∃ g ∈ κ ^ cofinality κ, ⟨g, x⟩ₖ ∈ e ∧ ⟨i, y⟩ₖ ∈ g) ∧
        ∀ x' ∈ h ‘ i, (∃ g ∈ κ ^ cofinality κ, ⟨g, x'⟩ₖ ∈ e ∧ ⟨i, y⟩ₖ ∈ g) → x ⊆ x'
      have hR : ℒₛₑₜ-relation[V] R := by unfold R; definability
      let phi : V := sep (Ai ×ˢ (h ‘ i)) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
        (@definable_kpair_rel V _ _ _ R hR)
      have hphiFun : phi ∈ (h ‘ i) ^ Ai := by
        apply mem_function.intro sep_subset
        intro y hyA
        obtain ⟨_, _, g₀, hg₀, x₀, hx₀, hg₀x₀, hiy⟩ := mem_sep_iff.mp hyA
        have hhiOrd : IsOrdinal (h ‘ i) := IsOrdinal.of_mem (h := hκ.1) hhiκ
        have hP : ℒₛₑₜ-predicate[V]
            (fun x ↦ x ∈ h ‘ i ∧ ∃ g ∈ κ ^ cofinality κ, ⟨g, x⟩ₖ ∈ e ∧ ⟨i, y⟩ₖ ∈ g) := by
          definability
        obtain ⟨x, ⟨hxh, hex⟩, hmin⟩ := exists_minimal _ hP
          ⟨⟨x₀, IsOrdinal.of_mem (h := hhiOrd) hx₀⟩, hx₀, g₀, hg₀, hg₀x₀, hiy⟩
        refine ExistsUnique.intro x.val (by
          simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, R]
          exact ⟨⟨hyA, hxh⟩, hxh, hex, fun x' hx' hex' ↦
            Ordinal.le_def.mp (hmin ⟨x', IsOrdinal.of_mem (h := hhiOrd) hx'⟩ ⟨hx', hex'⟩)⟩)
          fun x' hx' ↦ ?_
        simp only [mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair, R] at hx'
        obtain ⟨_, hx'h, hex', hmin'⟩ := hx'
        exact subset_antisymm (hmin' x.val hxh hex)
          (Ordinal.le_def.mp (hmin ⟨x', IsOrdinal.of_mem (h := hhiOrd) hx'h⟩ ⟨hx'h, hex'⟩))
      have hphiInj : Injective phi := by
        intro y₁ y₂ x h₁ h₂
        simp only [phi, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair, R] at h₁ h₂
        obtain ⟨_, _, ⟨g₁, hg₁, hgx₁, hiy₁⟩, _⟩ := h₁
        obtain ⟨_, _, ⟨g₂, hg₂, hgx₂, hiy₂⟩, _⟩ := h₂
        have hgEq : g₁ = g₂ := heInj g₁ g₂ x hgx₁ hgx₂
        have : IsFunction g₁ := IsFunction.of_mem hg₁
        exact IsFunction.unique hiy₁ (hgEq ▸ hiy₂)
      exact ⟨phi, hphiFun, hphiInj⟩
    by_contra hEmp
    have hEq : Ai = κ := by
      ext y
      exact ⟨hAsub y, fun hyκ ↦ by
        by_contra hyA
        exact hEmp ⟨y, hyκ, fun hIn ↦ hyA (mem_sep_iff.mpr ⟨hyκ, hIn⟩)⟩⟩
    exact hκ.2 (h ‘ i) hhiκ ⟨cardLE_of_subset (hκ.1.transitive _ hhiκ), hEq ▸ hAle⟩
  let D : V := sep (cofinality κ ×ˢ κ) (fun p ↦
    ∃ i ∈ cofinality κ, ∃ y ∈ κ, ¬ InA i y ∧ p = ⟨i, y⟩ₖ ∧
      ∀ z ∈ κ, ¬ InA i z → y ⊆ z) (@definable_least_not_mem V _ _ _ InA hInA (cofinality κ) κ)
  have hDfun : D ∈ κ ^ cofinality κ := by
    apply mem_function.intro sep_subset
    intro i hi
    obtain ⟨y₀, hy₀κ, hy₀nA⟩ := hAne i hi
    have hP : ℒₛₑₜ-predicate[V] (fun y ↦ y ∈ κ ∧ ¬ InA i y) :=
      @definable_not_rel_right V _ _ _ InA hInA κ i
    obtain ⟨y, ⟨hyκ, hynA⟩, hmin⟩ := exists_minimal _ hP
      ⟨⟨y₀, IsOrdinal.of_mem (h := hκ.1) hy₀κ⟩, hy₀κ, hy₀nA⟩
    refine ExistsUnique.intro y.val (mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨hi, hyκ⟩, i, hi, y.val, hyκ, hynA, rfl,
        fun z hzκ hznA ↦ Ordinal.le_def.mp (hmin ⟨z, IsOrdinal.of_mem (h := hκ.1) hzκ⟩
          ⟨hzκ, hznA⟩)⟩) fun y' hy' ↦ ?_
    obtain ⟨_, _, _, y'', hy''κ, hy''nA, hEq, hmin'⟩ := mem_sep_iff.mp hy'
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
    exact subset_antisymm (hmin' y.val hyκ hynA)
      (Ordinal.le_def.mp (hmin ⟨y', IsOrdinal.of_mem (h := hκ.1) hy''κ⟩ ⟨hy''κ, hy''nA⟩))
  obtain ⟨x, hxκ, hDx⟩ := exists_of_mem_function heFun D hDfun
  obtain ⟨i, hi, hxh⟩ := hh.mem_iff.mp hxκ
  obtain ⟨y, hyκ, hiy⟩ := exists_of_mem_function hDfun i hi
  obtain ⟨_, _, _, y', _, hy'nA, hEq, _⟩ := mem_sep_iff.mp hiy
  obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
  exact hy'nA ⟨hyκ, D, hDfun, x, hxh, hDx, hiy⟩

theorem cardLT_power_cofinality {κ : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    κ <# (κ ^ cofinality κ) := by
  have hlim : IsLimitOrdinal κ := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hcfLim : IsLimitOrdinal (cofinality κ) := cofinality_isLimitOrdinal hlim
  have hi₀ : (∅ : V) ∈ cofinality κ := hcfLim.empty_mem
  refine ⟨?_, not_cardLE_power_cofinality hκ hω⟩
  let F : V → V := fun x ↦ cofinality κ ×ˢ {x}
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; definability
  have hmap : ∀ x ∈ κ, F x ∈ κ ^ cofinality κ := by
    intro x hx
    apply mem_function.intro
    · intro p hp
      obtain ⟨i, hi, z, hz, rfl⟩ := mem_prod_iff.mp hp
      exact kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mp hz ▸ hx⟩
    · intro i hi
      exact ExistsUnique.intro x (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)
        fun y hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  refine ⟨graphOfDefinable κ (κ ^ cofinality κ) F hF,
    graphOfDefinable_mem_function hF hmap, fun x₁ x₂ g h₁ h₂ ↦ ?_⟩
  obtain ⟨_, _, hg₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
  obtain ⟨_, _, hg₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
  have hmem : ⟨∅, x₁⟩ₖ ∈ F x₂ :=
    (hg₁.symm.trans hg₂) ▸ kpair_mem_iff.mpr ⟨hi₀, mem_singleton_iff.mpr rfl⟩
  exact mem_singleton_iff.mp (kpair_mem_iff.mp hmem).2

end ZF

end FFL.FirstOrder.SetTheory
