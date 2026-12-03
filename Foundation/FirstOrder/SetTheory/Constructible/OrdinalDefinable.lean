module

public import Foundation.FirstOrder.SetTheory.Cardinal.Cofinality
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski

/-!
# Ordinal Definable Sets OD, OD(A), and OD over A

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### OrdinalDefinable -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Ordinal Definable Sets (`OD`) and the Myhill–Scott Characterization

We formalize the class `OD` of ordinal-definable sets in pure ambient `ZF`:
1. For each ordinal `γ`, let `cumulativeStagesBelow γ = {V_β | β ∈ γ}`, endowed with its
   canonical well-ordering `cumulativeStagesOrder γ` induced by `β ∈ β'`, and let
   `odStage γ = godelClosure (cumulativeStagesBelow γ)`.
2. Using `godelOrderingHullOrder`, each stage `odStage γ` carries a canonical definable
   well-ordering `odStageOrder γ`. Combining these by least stage produces a definable
   strict class well-ordering `odLess` on `IsOrdinalDefinable x := ∃ γ, IsOrdinal γ ∧ x ∈
     odStage γ`.
3. Applying Mostowski collapse (`transitiveCollapse`) to `(IsOrdinalDefinable, odLess)` yields
   a definable, order-preserving class injection `odOrdinalIndex : OD ↪ Ord`, together with
   explicit parameter-free first-order defining formulas (`Semisentence ℒₛₑₜ`) for every step.
4. **Myhill–Scott equivalence** (`isOrdinalDefinable_iff_externallyOrdinalDefinable`):
   a set `X` belongs to `IsOrdinalDefinable` iff there exists a first-order formula
   `φ(x, α₁, …, αₖ)` (`Semisentence ℒₛₑₜ (k + 1)`) and ordinals `α₁, …, αₖ` such that
   `∀ x, x ∈ X ↔ V ⊧/(x :> α) φ`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable abbrev ordinalMax (α β : V) : V := α ∪ β

private theorem ordinalMax_isOrdinal {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    IsOrdinal (ordinalMax α β) := by
  let := hα; let := hβ; exact IsOrdinal.union

private theorem exists_least_ordinal_of_exists (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hEx : ∃ α : V, IsOrdinal α ∧ P α) :
    ∃ α : V, IsOrdinal α ∧ P α ∧ ∀ β : V, IsOrdinal β → P β → α ⊆ β := by
  obtain ⟨α, ⟨hα, hp⟩, hMin⟩ := exists_mem_minimal_of_definable
    (fun β : V ↦ IsOrdinal β ∧ P β) (IsOrdinal.definable.and hP) hEx
  refine ⟨α, hα, hp, fun β hβ hPβ ↦ ?_⟩
  let := hα; let := hβ
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hLt | rfl | hGt
  · exact hβ.transitive _ hLt
  · exact subset_refl α
  · exact (hMin β hGt ⟨hβ, hPβ⟩).elim

/-! ### Rank of Cumulative Hierarchy Stages and Uniform Ordinal Extraction -/

theorem rank_cumulativeHierarchy {α : V} (hα : IsOrdinal α) :
    rank (cumulativeHierarchy α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα (subset_refl _)
  · have hRank := rank_mono (ordinal_subset_cumulativeHierarchy hα)
    rwa [rank_ordinal hα] at hRank

theorem cumulativeHierarchy_inj_on_ordinals {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hEq : cumulativeHierarchy α = cumulativeHierarchy β) : α = β := by
  have h := congrArg rank hEq
  rwa [rank_cumulativeHierarchy hα, rank_cumulativeHierarchy hβ] at h

theorem ordinal_mem_cumulativeHierarchy_iff {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ cumulativeHierarchy α ↔ β ∈ α := by
  rw [mem_cumulativeHierarchy_iff_rank_lt hα, rank_ordinal hβ]

/-! ### Cumulative Stage Sets `{V_β | β ∈ γ}` and Their Canonical Well-Ordering -/

/-- The set `{V_β | β ∈ γ}` of cumulative hierarchy stages strictly below `γ`. -/
noncomputable def cumulativeStagesBelow (γ : V) : V :=
  range (classFunctionRestriction cumulativeHierarchy cumulativeHierarchy.definable γ)

instance cumulativeStagesBelow.definable : ℒₛₑₜ-function₁[V] cumulativeStagesBelow := by
  unfold cumulativeStagesBelow
  zdef

theorem mem_cumulativeStagesBelow {γ Y : V} :
    Y ∈ cumulativeStagesBelow γ ↔ ∃ β ∈ γ, Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesBelow, mem_range_iff, kpair_mem_classFunctionRestriction]

theorem cumulativeStagesBelow_mono {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesBelow α ⊆ cumulativeStagesBelow β := by
  intro Y hY
  obtain ⟨ξ, hξα, rfl⟩ := mem_cumulativeStagesBelow.mp hY
  exact mem_cumulativeStagesBelow.mpr ⟨ξ, hαβ ξ hξα, rfl⟩

/-- Canonical strict well-ordering on `{V_β | β ∈ γ}` ordered by index `α ∈ β`. -/
noncomputable def cumulativeStagesOrder (γ : V) : V :=
  {p ∈ cumulativeStagesBelow γ ×ˢ cumulativeStagesBelow γ ;
    ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ p = ⟨cumulativeHierarchy α, cumulativeHierarchy β⟩ₖ}

instance cumulativeStagesOrder.definable : ℒₛₑₜ-function₁[V] cumulativeStagesOrder := by
  have hd : ℒₛₑₜ-relation[V] (fun R γ ↦ ∀ p : V, p ∈ R ↔
      p ∈ cumulativeStagesBelow γ ×ˢ cumulativeStagesBelow γ ∧
        ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ p = ⟨cumulativeHierarchy α, cumulativeHierarchy β⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = cumulativeStagesOrder (v 1) ↔ _
  simp only [mem_ext_iff, cumulativeStagesOrder, mem_sep_iff]

theorem kpair_mem_cumulativeStagesOrder {γ X Y : V} :
    ⟨X, Y⟩ₖ ∈ cumulativeStagesOrder γ ↔
      ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ X = cumulativeHierarchy α ∧ Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesOrder, mem_sep_iff, kpair_mem_iff, mem_cumulativeStagesBelow,
    kpair_iff]
  constructor
  · rintro ⟨_, α, hα, β, hβ, hαβ, hX, hY⟩
    exact ⟨α, hα, β, hβ, hαβ, hX, hY⟩
  · rintro ⟨α, hα, β, hβ, hαβ, rfl, rfl⟩
    exact ⟨⟨⟨α, hα, rfl⟩, ⟨β, hβ, rfl⟩⟩, α, hα, β, hβ, hαβ, rfl, rfl⟩

theorem cumulativeStagesOrder_isWellOrderOn {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (cumulativeStagesOrder γ) (cumulativeStagesBelow γ) := by
  refine ⟨⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro X _ hXX
    obtain ⟨α, hαγ, β, hβγ, hαβ, hXα, hXβ⟩ := kpair_mem_cumulativeStagesOrder.mp hXX
    have hEq := cumulativeHierarchy_inj_on_ordinals (hγ.of_mem hαγ) (hγ.of_mem hβγ)
      (hXα.symm.trans hXβ)
    exact mem_irrefl α (hEq ▸ hαβ)
  · intro X Y Z _ _ _ hXY hYZ
    obtain ⟨α, hαγ, β, hβγ, hαβ, rfl, rfl⟩ := kpair_mem_cumulativeStagesOrder.mp hXY
    obtain ⟨β', hβ'γ, δ, hδγ, hβ'δ, hEqβ, rfl⟩ := kpair_mem_cumulativeStagesOrder.mp hYZ
    have hβEq := cumulativeHierarchy_inj_on_ordinals (hγ.of_mem hβγ) (hγ.of_mem hβ'γ) hEqβ
    subst hβEq
    exact kpair_mem_cumulativeStagesOrder.mpr
      ⟨α, hαγ, δ, hδγ, hγ.transitive β hβγ α hαβ |> fun _ ↦ (hγ.of_mem hδγ).transitive β hβ'δ α hαβ,
        rfl, rfl⟩
  · intro X hX Y hY
    obtain ⟨α, hαγ, rfl⟩ := mem_cumulativeStagesBelow.mp hX
    obtain ⟨β, hβγ, rfl⟩ := mem_cumulativeStagesBelow.mp hY
    let := hγ.of_mem hαγ
    let := hγ.of_mem hβγ
    rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hLt | rfl | hGt
    · exact Or.inl (kpair_mem_cumulativeStagesOrder.mpr ⟨α, hαγ, β, hβγ, hLt, rfl, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (kpair_mem_cumulativeStagesOrder.mpr ⟨β, hβγ, α, hαγ, hGt, rfl, rfl⟩))
  · intro A hASub hANe
    obtain ⟨X₀, hX₀A⟩ := hANe.nonempty
    obtain ⟨α₀, hα₀γ, rfl⟩ := mem_cumulativeStagesBelow.mp (hASub X₀ hX₀A)
    obtain ⟨α, hαOrd, ⟨hαγ, hMemA⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun β ↦ β ∈ γ ∧ cumulativeHierarchy β ∈ A) (by zdef)
      ⟨α₀, hγ.of_mem hα₀γ, hα₀γ, hX₀A⟩
    refine ⟨cumulativeHierarchy α, hMemA, ?_⟩
    intro Y hYA
    obtain ⟨β, hβγ, rfl⟩ := mem_cumulativeStagesBelow.mp (hASub Y hYA)
    let := hαOrd
    let := hγ.of_mem hβγ
    rcases IsOrdinal.subset_iff.mp (hLeast β (hγ.of_mem hβγ) ⟨hβγ, hYA⟩) with rfl | hLt
    · exact Or.inl rfl
    · exact Or.inr (kpair_mem_cumulativeStagesOrder.mpr ⟨α, hαγ, β, hβγ, hLt, rfl, rfl⟩)

/-! ### Gödel-Closure Stages `odStage γ` and Canonical Well-Orders `odStageOrder γ` -/

/-- The `γ`-th Gödel-closure stage `godelClosure {V_β | β ∈ γ}`. -/
noncomputable def odStage (γ : V) : V :=
  godelClosure (cumulativeStagesBelow γ)

instance odStage.definable : ℒₛₑₜ-function₁[V] odStage := by
  unfold odStage
  zdef

theorem odStage_closed (γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odStage γ) :=
  godelClosure_closed (cumulativeStagesBelow γ)

theorem odStage_mono {α β : V} (hαβ : α ⊆ β) : odStage α ⊆ odStage β :=
  godelClosure_mono (cumulativeStagesBelow_mono hαβ)

theorem cumulativeHierarchy_mem_odStage {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odStage γ :=
  subset_godelClosure _ _ (mem_cumulativeStagesBelow.mpr ⟨β, hβγ, rfl⟩)

/-- Uniform extraction of ordinals from cumulative stages via the `Δ₀` predicate `IsOrdinal`:
for every ordinal `β ∈ γ`, `β = {z ∈ V_β | IsOrdinal z} ∈ odStage γ`. -/
theorem ordinal_mem_odStage {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odStage γ := by
  obtain ⟨Y, hYMem, hYSpec⟩ := (odStage_closed γ).exists_bounded_separation
    IsOrdinal.dfn isOrdinal_membershipBounded (cumulativeHierarchy_mem_odStage hβγ)
    ![] (fun i ↦ Fin.elim0 i)
  have hYEq : Y = β := by
    apply mem_ext
    intro z
    rw [hYSpec z]
    have hOrdDef : Semiformula.Evalb (M := V) (z :> ![]) IsOrdinal.dfn ↔ IsOrdinal z := by
      simp [IsOrdinal.defined.eval_iff]
    rw [hOrdDef]
    constructor
    · rintro ⟨hzV, hzOrd⟩
      exact (ordinal_mem_cumulativeHierarchy_iff hβ hzOrd).mp hzV
    · intro hzβ
      exact ⟨ordinal_subset_cumulativeHierarchy hβ z hzβ, hβ.of_mem hzβ⟩
  exact hYEq ▸ hYMem

/-- Canonical definable well-ordering on `odStage γ = godelClosure {V_β | β ∈ γ}`. -/
noncomputable def odStageOrder (γ : V) : V :=
  godelOrderingHullOrder (cumulativeStagesOrder γ) (cumulativeStagesBelow γ)

instance odStageOrder.definable : ℒₛₑₜ-function₁[V] odStageOrder := by
  unfold odStageOrder
  zdef

theorem odStageOrder_isWellOrderOn {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (odStageOrder γ) (odStage γ) :=
  godelOrderingHullOrder_isWellOrderOn (cumulativeStagesOrder_isWellOrderOn hγ)

/-! ### The Internal Class `OD` (`IsOrdinalDefinable`) and Its Definable Well-Ordering -/

/-- Internal definition of the class `OD`: sets belonging to the Gödel-operation closure of
`{V_β | β ∈ γ}` for some ordinal `γ`. -/
def IsOrdinalDefinable (x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odStage γ

instance IsOrdinalDefinable.definable : ℒₛₑₜ-predicate[V] IsOrdinalDefinable := by
  unfold IsOrdinalDefinable
  zdef

theorem isOrdinalDefinable_cumulativeHierarchy {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinable (cumulativeHierarchy β) :=
  ⟨succ β, hβ.succ, cumulativeHierarchy_mem_odStage (mem_succ_self β)⟩

theorem isOrdinalDefinable_of_isOrdinal {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinable β :=
  ⟨succ β, hβ.succ, ordinal_mem_odStage hβ (mem_succ_self β)⟩

theorem isOrdinalDefinable_isClosedUnderGodelOperations :
    IsClosedUnderGodelOperations (IsOrdinalDefinable (V := V)) := by
  have hBinary (i : Fin 5) {a b : V} (ha : IsOrdinalDefinable a) (hb : IsOrdinalDefinable b) :
      IsOrdinalDefinable (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, (odStage_closed (ordinalMax α β)).binaryOperation i
      (odStage_mono (subset_union_left α β) a haα)
      (odStage_mono (subset_union_right α β) b hbβ)⟩
  have hUnary (i : Fin 5) {a : V} (ha : IsOrdinalDefinable a) :
      IsOrdinalDefinable (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odStage_closed α).unaryOperation i haα⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBinary 0 ha hb
  · intro a b ha hb; exact hBinary 1 ha hb
  · intro a b ha hb; exact hBinary 2 ha hb
  · intro a b ha hb; exact hBinary 3 ha hb
  · intro a b ha hb; exact hBinary 4 ha hb
  · intro a ha; exact hUnary 0 ha
  · intro a ha; exact hUnary 1 ha
  · intro a ha; exact hUnary 2 ha
  · intro a ha; exact hUnary 3 ha
  · intro a ha; exact hUnary 4 ha

/-- `γ` is the least ordinal stage `odStage γ` containing `x`. -/
def IsODRank (γ x : V) : Prop :=
  IsOrdinal γ ∧ x ∈ odStage γ ∧ ∀ β ∈ γ, x ∉ odStage β

instance IsODRank.definable : ℒₛₑₜ-relation[V] IsODRank := by
  unfold IsODRank
  zdef

theorem existsUnique_isODRank {x : V} (hx : IsOrdinalDefinable x) :
    ∃! γ : V, IsODRank γ x := by
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists
    (fun β ↦ x ∈ odStage β) (by zdef) hx
  refine ⟨γ, ⟨hγ, hxγ, ?_⟩, ?_⟩
  · intro β hβγ hxβ
    exact mem_irrefl β (hLeast β (hγ.of_mem hβγ) hxβ β hβγ)
  · rintro δ ⟨hδ, hxδ, hMinδ⟩
    let := hγ
    let := hδ
    rcases IsOrdinal.mem_trichotomy (α := γ) (β := δ) with hLt | hEq | hGt
    · exact (hMinδ γ hLt hxγ).elim
    · exact hEq.symm
    · exact (mem_irrefl δ (hLeast δ hδ hxδ δ hGt)).elim

/-- Least Gödel-closure ordinal stage containing `x` (returning `0` off `OD`). -/
noncomputable def odRank (x : V) : V := by
  classical
  exact if h : IsOrdinalDefinable x then Classical.choose! (existsUnique_isODRank h) else 0

theorem odRank_spec {x : V} (hx : IsOrdinalDefinable x) : IsODRank (odRank x) x := by
  simp only [odRank, dite_eq_left hx]
  exact Classical.choose!_spec (existsUnique_isODRank hx)

theorem odRank_eq_of_isODRank {γ x : V} (h : IsODRank γ x) : odRank x = γ := by
  have hx : IsOrdinalDefinable x := ⟨γ, h.1, h.2.1⟩
  exact (existsUnique_isODRank hx).unique (odRank_spec hx) h

instance odRank.definable : ℒₛₑₜ-function₁[V] odRank := by
  have hd : ℒₛₑₜ-relation[V] (fun γ x ↦
      IsODRank γ x ∨ (¬ IsOrdinalDefinable x ∧ γ = 0)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = odRank (v 1) ↔ _
  by_cases hx : IsOrdinalDefinable (v 1)
  · constructor
    · intro hEq; rw [hEq]; exact Or.inl (odRank_spec hx)
    · rintro (hR | ⟨hNot, _⟩)
      · exact (odRank_eq_of_isODRank hR).symm
      · exact (hNot hx).elim
  · unfold odRank
    rw [dite_eq_right hx]
    constructor
    · intro hEq; exact Or.inr ⟨hx, hEq⟩
    · rintro (hR | ⟨_, hEq⟩)
      · exact (hx ⟨v 0, hR.1, hR.2.1⟩).elim
      · exact hEq

/-- The canonical definable strict class well-ordering of `OD`: ordered first by least
stage `odRank`, then by the canonical Gödel-closure well-order `odStageOrder`. -/
def odLess (x y : V) : Prop :=
  ∃ α β : V, IsODRank α x ∧ IsODRank β y ∧
    (α ∈ β ∨ (α = β ∧ ⟨x, y⟩ₖ ∈ odStageOrder α))

instance odLess.definable : ℒₛₑₜ-relation[V] odLess := by
  unfold odLess
  zdef

theorem odLess_support {x y : V} (h : odLess x y) :
    IsOrdinalDefinable x ∧ IsOrdinalDefinable y := by
  obtain ⟨α, β, hα, hβ, _⟩ := h
  exact ⟨⟨α, hα.1, hα.2.1⟩, ⟨β, hβ.1, hβ.2.1⟩⟩

theorem odLess_iff {x y : V} (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ↔
      odRank x ∈ odRank y ∨ (odRank x = odRank y ∧ ⟨x, y⟩ₖ ∈ odStageOrder (odRank x)) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hOrd⟩
    rw [odRank_eq_of_isODRank hα, odRank_eq_of_isODRank hβ]
    exact hOrd
  · intro hOrd
    exact ⟨odRank x, odRank y, odRank_spec hx, odRank_spec hy, hOrd⟩

theorem odLess_irrefl (x : V) : ¬ odLess x x := by
  intro h
  have hx := (odLess_support h).1
  rcases (odLess_iff hx hx).mp h with hLt | ⟨_, hPair⟩
  · exact mem_irrefl _ hLt
  · exact (odStageOrder_isWellOrderOn (odRank_spec hx).1).1.irrefl (odRank_spec hx).2.1 hPair

theorem odLess_trans {x y z : V} (hxy : odLess x y) (hyz : odLess y z) : odLess x z := by
  have hx := (odLess_support hxy).1
  have hy := (odLess_support hxy).2
  have hz := (odLess_support hyz).2
  have h1 := (odLess_iff hx hy).mp hxy
  have h2 := (odLess_iff hy hz).mp hyz
  apply (odLess_iff hx hz).mpr
  rcases h1 with hLt1 | ⟨hEq1, hP1⟩
  · rcases h2 with hLt2 | ⟨hEq2, _⟩
    · exact Or.inl ((odRank_spec hz).1.transitive _ hLt2 _ hLt1)
    · exact Or.inl (hEq2 ▸ hLt1)
  · rcases h2 with hLt2 | ⟨hEq2, hP2⟩
    · exact Or.inl (hEq1.symm ▸ hLt2)
    · refine Or.inr ⟨hEq1.trans hEq2, ?_⟩
      have hWO := odStageOrder_isWellOrderOn (odRank_spec hx).1
      rw [← hEq1] at hP2
      exact hWO.1.trans (odRank_spec hx).2.1 (hEq1 ▸ (odRank_spec hy).2.1)
        ((hEq1.trans hEq2) ▸ (odRank_spec hz).2.1) hP1 hP2

theorem odLess_asymm {x y : V} (hxy : odLess x y) : ¬ odLess y x :=
  fun hyx ↦ odLess_irrefl x (odLess_trans hxy hyx)

theorem odLess_trichotomy {x y : V} (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ∨ x = y ∨ odLess y x := by
  let := (odRank_spec hx).1
  let := (odRank_spec hy).1
  rcases IsOrdinal.mem_trichotomy (α := odRank x) (β := odRank y) with hLt | hEq | hGt
  · exact Or.inl ((odLess_iff hx hy).mpr (Or.inl hLt))
  · have hWO := odStageOrder_isWellOrderOn (odRank_spec hx).1
    rcases hWO.1.trichotomy (odRank_spec hx).2.1 (hEq ▸ (odRank_spec hy).2.1) with h1 | rfl | h2
    · exact Or.inl ((odLess_iff hx hy).mpr (Or.inr ⟨hEq, h1⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odLess_iff hy hx).mpr (Or.inr ⟨hEq.symm, hEq ▸ h2⟩)))
  · exact Or.inr (Or.inr ((odLess_iff hy hx).mpr (Or.inl hGt)))

theorem odLess_isSetLikeClassRelation :
    IsSetLikeClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  intro x hx
  let E : V := {y ∈ odStage (odRank x) ; odLess y x}
  refine ⟨E, fun y ↦ ?_⟩
  change y ∈ {y ∈ odStage (odRank x) ; odLess y x} ↔ IsOrdinalDefinable y ∧ odLess y x
  rw [mem_sep_iff]
  constructor
  · rintro ⟨hyM, hLess⟩
    exact ⟨⟨odRank x, (odRank_spec hx).1, hyM⟩, hLess⟩
  · rintro ⟨hy, hLess⟩
    refine ⟨?_, hLess⟩
    rcases (odLess_iff hy hx).mp hLess with hLt | ⟨hEq, _⟩
    · exact odStage_mono ((odRank_spec hx).1.transitive (odRank y) hLt) y (odRank_spec hy).2.1
    · exact hEq ▸ (odRank_spec hy).2.1

theorem odLess_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  refine ⟨odLess_isSetLikeClassRelation, ?_⟩
  intro A hA ⟨a₀, ha₀⟩
  obtain ⟨γ, hγ, ⟨a₁, ha₁, hRank₁⟩, hLeastγ⟩ := exists_least_ordinal_of_exists
    (fun β ↦ ∃ a ∈ A, odRank a = β) (by zdef)
    ⟨odRank a₀, (odRank_spec (hA a₀ ha₀)).1, a₀, ha₀, rfl⟩
  let B : V := {a ∈ A ; odRank a = γ}
  have hBSub : B ⊆ odStage γ := by
    intro a ha
    obtain ⟨haA, haR⟩ := mem_sep_iff.mp ha
    exact haR ▸ (odRank_spec (hA a haA)).2.1
  have hBNe : IsNonempty B := ⟨⟨a₁, mem_sep_iff.mpr ⟨ha₁, hRank₁⟩⟩⟩
  obtain ⟨m, hmB, hLeastM⟩ := (odStageOrder_isWellOrderOn hγ).2 B hBSub hBNe
  obtain ⟨hmA, hmR⟩ := mem_sep_iff.mp hmB
  refine ⟨m, hmA, fun y hyA hyLess ↦ ?_⟩
  have hy := hA y hyA
  have hm := hA m hmA
  rcases (odLess_iff hy hm).mp hyLess with hLt | ⟨hEq, hPair⟩
  · rw [hmR] at hLt
    exact mem_irrefl (odRank y) (hLeastγ (odRank y) (odRank_spec hy).1 ⟨y, hyA, rfl⟩ _ hLt)
  · have hyB : y ∈ B := mem_sep_iff.mpr ⟨hyA, hEq.trans hmR⟩
    rcases hLeastM y hyB with rfl | hmPair
    · exact odLess_irrefl y hyLess
    · rw [hEq.trans hmR] at hPair
      exact (odStageOrder_isWellOrderOn hγ).1.asymm (hBSub m hmB) (hBSub y hyB) hmPair hPair

theorem odLess_isExtensionalClassRelation :
    IsExtensionalClassRelation (IsOrdinalDefinable (V := V)) odLess := by
  intro x hx y hy hEq
  rcases odLess_trichotomy hx hy with hxy | rfl | hyx
  · exact (odLess_irrefl x ((hEq x hx).mpr hxy)).elim
  · rfl
  · exact (odLess_irrefl y ((hEq y hy).mp hyx)).elim

/-! ### Definable Class Injection `odOrdinalIndex : OD ↪ Ord` -/

/-- Canonical ordinal index of each `OD` set, obtained as the Mostowski collapse of
`(IsOrdinalDefinable, odLess)`. -/
noncomputable def odOrdinalIndex : V → V :=
  transitiveCollapse IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation

instance odOrdinalIndex.definable : ℒₛₑₜ-function₁[V] odOrdinalIndex :=
  transitiveCollapse.definable IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation

theorem mem_odOrdinalIndex {x z : V} (hx : IsOrdinalDefinable x) :
    z ∈ odOrdinalIndex x ↔ ∃ y : V, IsOrdinalDefinable y ∧ odLess y x ∧ z = odOrdinalIndex y :=
  mem_transitiveCollapse IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable odLess_isWellFoundedClassRelation hx

theorem odOrdinalIndex_injective {x y : V}
    (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y)
    (hEq : odOrdinalIndex x = odOrdinalIndex y) : x = y :=
  transitiveCollapse_injective IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable
    odLess_isWellFoundedClassRelation odLess_isExtensionalClassRelation x hx y hy hEq

theorem odOrdinalIndex_mem_iff {x y : V}
    (hx : IsOrdinalDefinable x) (hy : IsOrdinalDefinable y) :
    odLess x y ↔ odOrdinalIndex x ∈ odOrdinalIndex y :=
  transitiveCollapse_rel_iff_mem IsOrdinalDefinable odLess
    IsOrdinalDefinable.definable odLess.definable
    odLess_isWellFoundedClassRelation odLess_isExtensionalClassRelation hx hy

/-- Every value `odOrdinalIndex x` for `x ∈ OD` is an ordinal. -/
theorem odOrdinalIndex_isOrdinal {x : V} (hx : IsOrdinalDefinable x) :
    IsOrdinal (odOrdinalIndex x) := by
  apply isOrdinal_iff.mpr
  refine ⟨⟨?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨u, hu, hux, rfl⟩ := (mem_odOrdinalIndex hx).mp ha
    obtain ⟨w, hw, hwu, rfl⟩ := (mem_odOrdinalIndex hu).mp hb
    exact (mem_odOrdinalIndex hx).mpr ⟨w, hw, odLess_trans hwu hux, rfl⟩
  · intro a ha b hb
    obtain ⟨u, hu, _, rfl⟩ := (mem_odOrdinalIndex hx).mp ha
    obtain ⟨w, hw, _, rfl⟩ := (mem_odOrdinalIndex hx).mp hb
    rcases odLess_trichotomy hu hw with hLt | rfl | hGt
    · exact Or.inl ((odOrdinalIndex_mem_iff hu hw).mp hLt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odOrdinalIndex_mem_iff hw hu).mp hGt))

/-! ### Parameter-Free First-Order Definitions (`Semisentence ℒₛₑₜ`) for `OD` -/

private instance godelClosure.defined :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

private instance godelOrderingHullOrder.defined :
    ℒₛₑₜ-function₂[V] godelOrderingHullOrder via godelOrderingHullOrderFormula :=
  ⟨fun v ↦ eval_godelOrderingHullOrderFormula v Empty.elim⟩

def IsCumulativeStagesBelow (S γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesBelow γ

def IsCumulativeStagesBelow.dfn : Semisentence ℒₛₑₜ 2 := f“S γ.
  !IsOrdinal.dfn γ ∧ ∀ Y, Y ∈ S ↔ ∃ β ∈ γ, !IsCumulativeHierarchyValue.dfn Y β”

instance IsCumulativeStagesBelow.defined :
    ℒₛₑₜ-relation[V] IsCumulativeStagesBelow via IsCumulativeStagesBelow.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsCumulativeStagesBelow.dfn ↔
      IsOrdinal (v 1) ∧ ∀ Y : V, Y ∈ v 0 ↔ ∃ β ∈ v 1, IsCumulativeHierarchyValue Y β := by
    simp [IsCumulativeStagesBelow.dfn]
  rw [hRaw]
  change (IsOrdinal (v 1) ∧ ∀ Y : V, Y ∈ v 0 ↔ ∃ β ∈ v 1, IsCumulativeHierarchyValue Y β) ↔
    IsOrdinal (v 1) ∧ v 0 = cumulativeStagesBelow (v 1)
  refine and_congr_right fun hγ ↦ ?_
  rw [mem_ext_iff]
  refine forall_congr' fun Y ↦ iff_congr Iff.rfl ?_
  rw [mem_cumulativeStagesBelow]
  exact exists_congr fun β ↦ and_congr_right fun hβγ ↦ by
    simp [IsCumulativeHierarchyValue, hγ.of_mem hβγ]

def IsCumulativeStagesOrder (R γ : V) : Prop :=
  IsOrdinal γ ∧ R = cumulativeStagesOrder γ

def IsCumulativeStagesOrder.dfn : Semisentence ℒₛₑₜ 2 := f“R γ.
  !IsOrdinal.dfn γ ∧ ∀ p, p ∈ R ↔
    ∃ α ∈ γ, ∃ β ∈ γ, α ∈ β ∧ ∃ X, ∃ Y,
      !IsCumulativeHierarchyValue.dfn X α ∧ !IsCumulativeHierarchyValue.dfn Y β ∧
      p = !kpair.dfn X Y”

instance IsCumulativeStagesOrder.defined :
    ℒₛₑₜ-relation[V] IsCumulativeStagesOrder via IsCumulativeStagesOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsCumulativeStagesOrder.dfn ↔
      IsOrdinal (v 1) ∧ ∀ p : V, p ∈ v 0 ↔
        ∃ α ∈ v 1, ∃ β ∈ v 1, α ∈ β ∧ ∃ X Y : V,
          IsCumulativeHierarchyValue X α ∧ IsCumulativeHierarchyValue Y β ∧ p = ⟨X, Y⟩ₖ := by
    simp [IsCumulativeStagesOrder.dfn]
  rw [hRaw]
  change (IsOrdinal (v 1) ∧ ∀ p : V, p ∈ v 0 ↔
      ∃ α ∈ v 1, ∃ β ∈ v 1, α ∈ β ∧ ∃ X Y : V,
        IsCumulativeHierarchyValue X α ∧ IsCumulativeHierarchyValue Y β ∧ p = ⟨X, Y⟩ₖ) ↔
    IsOrdinal (v 1) ∧ v 0 = cumulativeStagesOrder (v 1)
  refine and_congr_right fun hγ ↦ ?_
  rw [mem_ext_iff]
  refine forall_congr' fun p ↦ iff_congr Iff.rfl ?_
  simp only [cumulativeStagesOrder, mem_sep_iff, mem_prod_iff, mem_cumulativeStagesBelow]
  constructor
  · rintro ⟨α, hαγ, β, hβγ, hαβ, X, Y, ⟨_, rfl⟩, ⟨_, rfl⟩, rfl⟩
    exact ⟨⟨cumulativeHierarchy α, ⟨α, hαγ, rfl⟩, cumulativeHierarchy β, ⟨β, hβγ, rfl⟩, rfl⟩,
      α, hαγ, β, hβγ, hαβ, rfl⟩
  · rintro ⟨_, α, hαγ, β, hβγ, hαβ, rfl⟩
    exact ⟨α, hαγ, β, hβγ, hαβ, cumulativeHierarchy α, cumulativeHierarchy β,
      ⟨hγ.of_mem hαγ, rfl⟩, ⟨hγ.of_mem hβγ, rfl⟩, rfl⟩

def IsODStage (M γ : V) : Prop :=
  IsOrdinal γ ∧ M = odStage γ

def IsODStage.dfn : Semisentence ℒₛₑₜ 2 := f“M γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesBelow.dfn S γ ∧ !godelClosureFormula M S”

instance IsODStage.defined : ℒₛₑₜ-relation[V] IsODStage via IsODStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODStage.dfn, IsODStage, IsCumulativeStagesBelow, odStage]

def IsODStageOrder (W γ : V) : Prop :=
  IsOrdinal γ ∧ W = odStageOrder γ

def IsODStageOrder.dfn : Semisentence ℒₛₑₜ 2 := f“W γ.
  !IsOrdinal.dfn γ ∧ ∃ R, ∃ S,
    !IsCumulativeStagesOrder.dfn R γ ∧ !IsCumulativeStagesBelow.dfn S γ ∧
    !godelOrderingHullOrderFormula W R S”

instance IsODStageOrder.defined : ℒₛₑₜ-relation[V] IsODStageOrder via IsODStageOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODStageOrder.dfn, IsODStageOrder, IsCumulativeStagesOrder,
    IsCumulativeStagesBelow, odStageOrder]

def IsOrdinalDefinable.dfn : Semisentence ℒₛₑₜ 1 := f“x.
  ∃ γ, ∃ M, !IsODStage.dfn M γ ∧ x ∈ M”

instance IsOrdinalDefinable.defined :
    ℒₛₑₜ-predicate[V] IsOrdinalDefinable via IsOrdinalDefinable.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinable.dfn, IsOrdinalDefinable, IsODStage]

def IsODRank.dfn : Semisentence ℒₛₑₜ 2 := f“γ x.
  (∃ M, !IsODStage.dfn M γ ∧ x ∈ M) ∧ ∀ β ∈ γ, ∀ N, !IsODStage.dfn N β → x ∉ N”

instance IsODRank.defined : ℒₛₑₜ-relation[V] IsODRank via IsODRank.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsODRank.dfn ↔
      (∃ M : V, IsODStage M (v 0) ∧ v 1 ∈ M) ∧
        ∀ β ∈ v 0, ∀ N : V, IsODStage N β → v 1 ∉ N := by
    simp [IsODRank.dfn]
  rw [hRaw]
  change ((∃ M : V, IsODStage M (v 0) ∧ v 1 ∈ M) ∧
      ∀ β ∈ v 0, ∀ N : V, IsODStage N β → v 1 ∉ N) ↔
    IsOrdinal (v 0) ∧ v 1 ∈ odStage (v 0) ∧ ∀ β ∈ v 0, v 1 ∉ odStage β
  constructor
  · rintro ⟨⟨M, ⟨hγ, rfl⟩, hxM⟩, hMin⟩
    exact ⟨hγ, hxM, fun β hβγ hxβ ↦ hMin β hβγ (odStage β) ⟨hγ.of_mem hβγ, rfl⟩ hxβ⟩
  · rintro ⟨hγ, hxγ, hMin⟩
    refine ⟨⟨odStage (v 0), ⟨hγ, rfl⟩, hxγ⟩, ?_⟩
    rintro β hβγ N ⟨_, rfl⟩ hxβ
    exact hMin β hβγ hxβ

def odLess.dfn : Semisentence ℒₛₑₜ 2 := f“x y.
  ∃ α, ∃ β, !IsODRank.dfn α x ∧ !IsODRank.dfn β y ∧
    (α ∈ β ∨ (α = β ∧ ∃ W, !IsODStageOrder.dfn W α ∧ !kpair.dfn x y ∈ W))”

instance odLess.defined : ℒₛₑₜ-relation[V] odLess via odLess.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v odLess.dfn ↔
      ∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
        (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODStageOrder W α ∧ ⟨v 0, v 1⟩ₖ ∈ W)) := by
    simp [odLess.dfn]
  rw [hRaw]
  change (∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
      (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODStageOrder W α ∧ ⟨v 0, v 1⟩ₖ ∈ W))) ↔
    ∃ α β : V, IsODRank α (v 0) ∧ IsODRank β (v 1) ∧
      (α ∈ β ∨ (α = β ∧ ⟨v 0, v 1⟩ₖ ∈ odStageOrder α))
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦
      or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨W, ⟨_, rfl⟩, hMem⟩
    exact hMem
  · intro hMem
    exact ⟨odStageOrder α, ⟨hα.1, rfl⟩, hMem⟩

/-! ### Parameter-Free Characterization of `odOrdinalIndex` and Equivalence with External OD -/

/-- The relation `ξ = odOrdinalIndex x` restricted to `x ∈ OD`. -/
def IsODOrdinalIndex (ξ x : V) : Prop :=
  IsOrdinalDefinable x ∧ ξ = odOrdinalIndex x

def IsODOrdinalIndex.dfn : Semisentence ℒₛₑₜ 2 := f“ξ x.
  !IsOrdinalDefinable.dfn x ∧ !IsOrdinal.dfn ξ ∧
    ∃ f, !IsFunction.dfn f ∧
      (∀ y, y ∈ !domain.dfn f ↔ !odLess.dfn y x) ∧
      (∀ z, z ∈ !range.dfn f ↔ z ∈ ξ) ∧
      ∀ a ∈ !domain.dfn f, ∀ b ∈ !domain.dfn f,
        !odLess.dfn a b ↔ !value.dfn f a ∈ !value.dfn f b”

theorem isODOrdinalIndex_iff_exists_iso {ξ x : V} :
    IsODOrdinalIndex ξ x ↔
      IsOrdinalDefinable x ∧ IsOrdinal ξ ∧
        ∃ f : V, IsFunction f ∧
          (∀ y, y ∈ domain f ↔ odLess y x) ∧
          (∀ z, z ∈ range f ↔ z ∈ ξ) ∧
          ∀ a ∈ domain f, ∀ b ∈ domain f, odLess a b ↔ f ‘ a ∈ f ‘ b := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, odOrdinalIndex_isOrdinal hx, ?_⟩
    let I := relationExtensionSet IsOrdinalDefinable odLess
      odLess_isWellFoundedClassRelation.setLike x
    let f := classFunctionRestriction odOrdinalIndex odOrdinalIndex.definable I
    have hDom (y : V) : y ∈ domain f ↔ odLess y x := by
      rw [domain_classFunctionRestriction, mem_relationExtensionSet]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, (odLess_support h).1, h⟩⟩
    have hRan : range f = odOrdinalIndex x :=
      (transitiveCollapse_eq IsOrdinalDefinable odLess
        IsOrdinalDefinable.definable odLess.definable
        odLess_isWellFoundedClassRelation hx).symm
    have hfVal (a : V) (ha : a ∈ domain f) : f ‘ a = odOrdinalIndex a := by
      have haI : a ∈ I := by rwa [domain_classFunctionRestriction] at ha
      let := classFunctionRestriction.isFunction odOrdinalIndex odOrdinalIndex.definable I
      have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
      exact value_eq_of_kpair_mem hfFun (kpair_mem_classFunctionRestriction.mpr ⟨haI, rfl⟩)
    refine ⟨f, classFunctionRestriction.isFunction _ _ _, hDom, fun z ↦ by rw [hRan], ?_⟩
    intro a ha b hb
    rw [hfVal a ha, hfVal b hb]
    exact odOrdinalIndex_mem_iff (odLess_support ((hDom a).mp ha)).1
      (odLess_support ((hDom b).mp hb)).1
  · rintro ⟨hx, hξ, f, hf, hDom, hRan, hIso⟩
    refine ⟨hx, ?_⟩
    let := hf
    have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hAgree : ∀ a ∈ domain f, f ‘ a = odOrdinalIndex a := by
      by_contra hNot
      push Not at hNot
      let Bad : V := {a ∈ domain f ; f ‘ a ≠ odOrdinalIndex a}
      have hBadSub : ∀ a ∈ Bad, IsOrdinalDefinable a := fun a ha ↦
        (odLess_support ((hDom a).mp (mem_sep_iff.mp ha).1)).1
      have hBadNe : ∃ a, a ∈ Bad := by
        obtain ⟨a, ha, hNe⟩ := hNot
        exact ⟨a, mem_sep_iff.mpr ⟨ha, hNe⟩⟩
      obtain ⟨a, haBad, hMin⟩ :=
        odLess_isWellFoundedClassRelation.minimal Bad hBadSub hBadNe
      obtain ⟨haDom, haNe⟩ := mem_sep_iff.mp haBad
      have haOD : IsOrdinalDefinable a := (odLess_support ((hDom a).mp haDom)).1
      have hLow (b : V) (hbDom : b ∈ domain f) (hba : odLess b a) :
          f ‘ b = odOrdinalIndex b := by
        by_contra hbNe
        exact hMin b (mem_sep_iff.mpr ⟨hbDom, hbNe⟩) hba
      apply haNe
      apply mem_ext
      intro z
      rw [mem_odOrdinalIndex haOD]
      constructor
      · intro hz
        have hfaRan : f ‘ a ∈ range f := value_mem_range hfFun haDom
        have hzRan : z ∈ range f := (hRan z).mpr (hξ.transitive _ ((hRan _).mp hfaRan) z hz)
        obtain ⟨b, hb⟩ := mem_range_iff.mp hzRan
        have hbDom : b ∈ domain f := mem_domain_of_kpair_mem hb
        have hfb : f ‘ b = z := value_eq_of_kpair_mem hfFun hb
        have hba : odLess b a := (hIso b hbDom a haDom).mpr (hfb.symm ▸ hz)
        exact ⟨b, (odLess_support hba).1, hba, hfb.symm.trans (hLow b hbDom hba)⟩
      · rintro ⟨b, _, hba, rfl⟩
        have hbDom : b ∈ domain f := (hDom b).mpr (odLess_trans hba ((hDom a).mp haDom))
        rw [← hLow b hbDom hba]
        exact (hIso b hbDom a haDom).mp hba
    apply mem_ext
    intro z
    rw [mem_odOrdinalIndex hx, ← hRan z]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := mem_range_iff.mp hz
      have haDom : a ∈ domain f := mem_domain_of_kpair_mem ha
      have hfa : f ‘ a = z := value_eq_of_kpair_mem hfFun ha
      exact ⟨a, (odLess_support ((hDom a).mp haDom)).1, (hDom a).mp haDom,
        hfa.symm.trans (hAgree a haDom)⟩
    · rintro ⟨a, _, hax, rfl⟩
      have haDom : a ∈ domain f := (hDom a).mpr hax
      rw [← hAgree a haDom]
      exact value_mem_range hfFun haDom

instance IsODOrdinalIndex.defined :
    ℒₛₑₜ-relation[V] IsODOrdinalIndex via IsODOrdinalIndex.dfn := by
  refine ⟨fun v ↦ ?_⟩
  rw [isODOrdinalIndex_iff_exists_iso]
  simp [IsODOrdinalIndex.dfn]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique `OD` set with
canonical ordinal index `ξ`. -/
def odMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 2 := f“x ξ.
  ∃ Z, !IsODOrdinalIndex.dfn ξ Z ∧ x ∈ Z”

theorem eval_odMemberByOrdinal (x ξ : V) :
    (V ⊧/![x, ξ] odMemberByOrdinal.dfn) ↔ ∃ Z : V, IsODOrdinalIndex ξ Z ∧ x ∈ Z := by
  simp [odMemberByOrdinal.dfn]

/-! ### External Ordinal Definability and Myhill–Scott Equivalence -/

/-- A set `X` is externally ordinal-definable if there exists a first-order set-theoretic
formula `φ(x, y₁, …, yₖ)` and ordinals `α₁, …, αₖ` such that `X = {x | V ⊧ φ(x, α₁, …, αₖ)}`. -/
def IsExternallyOrdinalDefinable (X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 1)) (α : Fin k → V),
    (∀ i, IsOrdinal (α i)) ∧ ∀ x : V, x ∈ X ↔ V ⊧/(x :> α) φ

/-- Every element of `OD` is externally ordinal-definable using a single ordinal parameter
(`odOrdinalIndex X`) and the fixed formula `odMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinable.externallyOrdinalDefinable {X : V} (hX : IsOrdinalDefinable X) :
    IsExternallyOrdinalDefinable X := by
  refine ⟨1, odMemberByOrdinal.dfn, ![odOrdinalIndex X],
    Fin.cases (odOrdinalIndex_isOrdinal hX) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> ![odOrdinalIndex X]) = ![x, odOrdinalIndex X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [hVec, eval_odMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hX, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odOrdinalIndex_injective hZ hX hIdx.symm
    exact hEq ▸ hxZ

/-- Every externally ordinal-definable set belongs to `odStage (succ δ)` for a reflecting
cumulative stage `V_δ` capturing `X` and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinable.ordinalDefinable {X : V}
    (hX : IsExternallyOrdinalDefinable X) : IsOrdinalDefinable X := by
  obtain ⟨k, φ, α, hα, hDef⟩ := hX
  have hBoundOrd : ∀ (m : ℕ) (β : Fin m → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro m β hβ
    induction m with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  obtain ⟨γ₀, hγ₀, hαSub⟩ := hBoundOrd k α hα
  let β₀ := ordinalMax (rank X) γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal (rank_isOrdinal X) hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_union_left (rank X) γ₀) (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hαMemδ (i : Fin k) : α i ∈ δ := by
    have hSub : α i ⊆ β₀ := subset_trans (hαSub i) (subset_union_right (rank X) γ₀)
    let := hα i
    let := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ (α i) hLt
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hαOD (i : Fin k) : α i ∈ odStage (succ δ) :=
    ordinal_mem_odStage (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i)))
  obtain ⟨B, hBMem, hBSpec⟩ := (odStage_closed (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odStage (mem_succ_self δ)) α hαOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> α) (Fin.cases hxV hαMemVδ)
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> α) (Fin.cases hxV hαMemVδ)
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem:** A set is externally ordinal-definable (definable by a first-order
formula with ordinal parameters) if and only if it belongs to the Gödel-operation closure of
`{V_β | β ∈ γ}` for some ordinal `γ`. -/
theorem isOrdinalDefinable_iff_externallyOrdinalDefinable (X : V) :
    IsOrdinalDefinable X ↔ IsExternallyOrdinalDefinable X :=
  ⟨IsOrdinalDefinable.externallyOrdinalDefinable, IsExternallyOrdinalDefinable.ordinalDefinable⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free binary
formula `φ(x, α)` at an ordinal parameter `α` is ordinal-definable. -/
theorem isOrdinalDefinable_of_defined_with_ordinal {X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 2) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, α] φ) :
    IsOrdinalDefinable X := by
  apply IsExternallyOrdinalDefinable.ordinalDefinable
  refine ⟨1, φ, ![α], Fin.cases hα (fun i ↦ Fin.elim0 i), fun x ↦ ?_⟩
  have hVec : (x :> ![α]) = ![x, α] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  rw [hVec]
  exact hSpec x

end
end FFL.FirstOrder.SetTheory

/-! ### OrdinalDefinableFrom -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Sets Ordinal-Definable from a Parameter `A` (`OD_A`)

We generalize `OrdinalDefinable.lean` to allow a fixed parameter set `A` in addition to
ordinals:
1. For each ordinal `γ`, let `cumulativeStagesWithParam A γ = insert A {V_β | β ∈ γ}`,
   endowed with its canonical well-ordering `cumulativeStagesWithParamOrder A γ` (extending
   `cumulativeStagesOrder γ` by placing `A` at the top when `A ∉ {V_β | β ∈ γ}`), and let
   `odFromStage A γ = godelClosure (cumulativeStagesWithParam A γ)`.
2. Applying `godelOrderingHullOrder` well-orders every stage `odFromStage A γ`, inducing a
   definable strict class well-ordering `odFromLess A` on `IsOrdinalDefinableFrom A` and a
   definable order-preserving class injection `odFromOrdinalIndex A : OD_A ↪ Ord`.
3. **Myhill–Scott equivalence for `OD_A`**
  (`isOrdinalDefinableFrom_iff_externallyOrdinalDefinableFrom`):
   a set `X` belongs to `IsOrdinalDefinableFrom A` iff there exists a parameter-free formula
   `φ(x, A, α₁, …, αₖ)` (`Semisentence ℒₛₑₜ (k + 2)`) and ordinals `α₁, …, αₖ` such that
   `∀ x, x ∈ X ↔ V ⊧/(x :> A :> α) φ`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Seed Sets `{V_β | β ∈ γ} ∪ {A}` and Their Canonical Well-Ordering -/

/-- The seed set `{V_β | β ∈ γ} ∪ {A}` of cumulative stages below `γ` together with `A`. -/
noncomputable def cumulativeStagesWithParam (A γ : V) : V :=
  insert A (cumulativeStagesBelow γ)

instance cumulativeStagesWithParam.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithParam A) := by
  unfold cumulativeStagesWithParam
  zdef

theorem mem_cumulativeStagesWithParam {A γ Y : V} :
    Y ∈ cumulativeStagesWithParam A γ ↔ Y = A ∨ ∃ β ∈ γ, Y = cumulativeHierarchy β := by
  simp only [cumulativeStagesWithParam, mem_insert, mem_cumulativeStagesBelow]

theorem self_mem_cumulativeStagesWithParam (A γ : V) :
    A ∈ cumulativeStagesWithParam A γ :=
  mem_insert.mpr (Or.inl rfl)

theorem cumulativeStagesBelow_subset_withParam (A γ : V) :
    cumulativeStagesBelow γ ⊆ cumulativeStagesWithParam A γ :=
  fun _ h ↦ mem_insert.mpr (Or.inr h)

theorem cumulativeStagesWithParam_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesWithParam A α ⊆ cumulativeStagesWithParam A β := by
  intro Y hY
  rcases mem_insert.mp hY with rfl | hY'
  · exact mem_insert.mpr (Or.inl rfl)
  · exact mem_insert.mpr (Or.inr (cumulativeStagesBelow_mono hαβ Y hY'))

/-- Canonical strict well-ordering on `insert A {V_β | β ∈ γ}`: identical to
`cumulativeStagesOrder γ` when `A ∈ {V_β | β ∈ γ}`, and otherwise placing `A` strictly
after every `V_β` (`β ∈ γ`). -/
noncomputable def cumulativeStagesWithParamOrder (A γ : V) : V :=
  {p ∈ cumulativeStagesWithParam A γ ×ˢ cumulativeStagesWithParam A γ ;
    p ∈ cumulativeStagesOrder γ ∨
      (A ∉ cumulativeStagesBelow γ ∧ ∃ X ∈ cumulativeStagesBelow γ, p = ⟨X, A⟩ₖ)}

instance cumulativeStagesWithParamOrder.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithParamOrder A) := by
  have hd : ℒₛₑₜ-relation[V] (fun R γ ↦ ∀ p : V, p ∈ R ↔
      p ∈ cumulativeStagesWithParam A γ ×ˢ cumulativeStagesWithParam A γ ∧
        (p ∈ cumulativeStagesOrder γ ∨
          (A ∉ cumulativeStagesBelow γ ∧ ∃ X ∈ cumulativeStagesBelow γ, p = ⟨X, A⟩ₖ))) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = cumulativeStagesWithParamOrder A (v 1) ↔ _
  simp only [mem_ext_iff, cumulativeStagesWithParamOrder, mem_sep_iff]

theorem cumulativeStagesWithParamOrder_isWellOrderOn (A : V) {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (cumulativeStagesWithParamOrder A γ) (cumulativeStagesWithParam A γ) := by
  by_cases hA : A ∈ cumulativeStagesBelow γ
  · have hCarrier : cumulativeStagesWithParam A γ = cumulativeStagesBelow γ := by
      apply mem_ext; intro Y
      simp only [cumulativeStagesWithParam, mem_insert]
      exact ⟨fun h ↦ h.elim (fun hEq ↦ hEq ▸ hA) id, Or.inr⟩
    have hOrder : cumulativeStagesWithParamOrder A γ = cumulativeStagesOrder γ := by
      apply mem_ext; intro p
      simp only [cumulativeStagesWithParamOrder, mem_sep_iff, hCarrier, hA, not_true_eq_false,
        false_and, or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(cumulativeStagesOrder_isWellOrderOn hγ).1.subset_prod p h, h⟩⟩
    rw [hCarrier, hOrder]
    exact cumulativeStagesOrder_isWellOrderOn hγ
  · have hCarrier : cumulativeStagesWithParam A γ = cumulativeStagesBelow γ ∪ ({A} : V) := by
      apply mem_ext; intro Y
      simp only [cumulativeStagesWithParam, mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
    have hDisj : cumulativeStagesBelow γ ∩ ({A} : V) = ∅ := by
      apply mem_ext; intro Y
      simp only [mem_inter_iff, mem_singleton_iff, not_mem_empty, iff_false]
      rintro ⟨hY, rfl⟩
      exact hA hY
    have hOrder : cumulativeStagesWithParamOrder A γ =
        orderedUnionRel (cumulativeStagesOrder γ) (cumulativeStagesBelow γ) ∅ ({A} : V) := by
      apply mem_ext; intro p
      simp only [cumulativeStagesWithParamOrder, mem_sep_iff, hCarrier, hA, not_false_eq_true,
        true_and]
      constructor
      · rintro ⟨_, hpOrd | ⟨X, hX, rfl⟩⟩
        · obtain ⟨X, hX, Y, hY, rfl⟩ :=
            mem_prod_iff.mp ((cumulativeStagesOrder_isWellOrderOn hγ).1.subset_prod p hpOrd)
          exact kpair_mem_orderedUnionRel_iff.mpr (Or.inl ⟨hX, hY, hpOrd⟩)
        · exact orderedUnionRel_left_before_right hX (mem_singleton_iff.mpr rfl)
      · intro hp
        have hSub := (orderedUnion_isWellOrderOn hDisj (cumulativeStagesOrder_isWellOrderOn hγ)
          (singleton_isWellOrderOn A)).1.subset_prod p hp
        obtain ⟨X, hX, Y, hY, rfl⟩ := mem_prod_iff.mp hSub
        refine ⟨hSub, ?_⟩
        rcases kpair_mem_orderedUnionRel_iff.mp hp with
          ⟨_, _, hOrd⟩ | ⟨hX', hYA⟩ | ⟨_, _, hEmpty⟩
        · exact Or.inl hOrd
        · rw [mem_singleton_iff.mp hYA]
          exact Or.inr ⟨X, hX', rfl⟩
        · exact (not_mem_empty hEmpty).elim
    rw [hCarrier, hOrder]
    exact orderedUnion_isWellOrderOn hDisj (cumulativeStagesOrder_isWellOrderOn hγ)
      (singleton_isWellOrderOn A)

/-! ### Gödel-Closure Stages `odFromStage A γ` and Canonical Well-Orders -/

/-- The `γ`-th Gödel-closure stage `godelClosure ({V_β | β ∈ γ} ∪ {A})`. -/
noncomputable def odFromStage (A γ : V) : V :=
  godelClosure (cumulativeStagesWithParam A γ)

instance odFromStage.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromStage A) := by
  unfold odFromStage
  zdef

theorem odFromStage_closed (A γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odFromStage A γ) :=
  godelClosure_closed (cumulativeStagesWithParam A γ)

theorem odFromStage_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    odFromStage A α ⊆ odFromStage A β :=
  godelClosure_mono (cumulativeStagesWithParam_mono A hαβ)

theorem odStage_subset_odFromStage (A γ : V) :
    odStage γ ⊆ odFromStage A γ :=
  godelClosure_mono (cumulativeStagesBelow_subset_withParam A γ)

theorem self_mem_odFromStage (A γ : V) : A ∈ odFromStage A γ :=
  subset_godelClosure _ _ (self_mem_cumulativeStagesWithParam A γ)

theorem cumulativeHierarchy_mem_odFromStage (A : V) {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odFromStage A γ :=
  odStage_subset_odFromStage A γ _ (cumulativeHierarchy_mem_odStage hβγ)

theorem ordinal_mem_odFromStage (A : V) {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odFromStage A γ :=
  odStage_subset_odFromStage A γ _ (ordinal_mem_odStage hβ hβγ)

/-- Canonical definable well-ordering on `odFromStage A γ`. -/
noncomputable def odFromStageOrder (A γ : V) : V :=
  godelOrderingHullOrder (cumulativeStagesWithParamOrder A γ) (cumulativeStagesWithParam A γ)

instance odFromStageOrder.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromStageOrder A) := by
  unfold odFromStageOrder
  zdef

theorem odFromStageOrder_isWellOrderOn (A : V) {γ : V} (hγ : IsOrdinal γ) :
    IsWellOrderOn (odFromStageOrder A γ) (odFromStage A γ) :=
  godelOrderingHullOrder_isWellOrderOn (cumulativeStagesWithParamOrder_isWellOrderOn A hγ)

/-! ### The Internal Class `OD_A` (`IsOrdinalDefinableFrom A`) and Its Well-Ordering -/

/-- Internal definition of `OD_A`: sets belonging to `godelClosure ({V_β | β ∈ γ} ∪ {A})`
for some ordinal `γ`. -/
def IsOrdinalDefinableFrom (A x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odFromStage A γ

instance IsOrdinalDefinableFrom.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsOrdinalDefinableFrom A) := by
  unfold IsOrdinalDefinableFrom
  zdef

theorem isOrdinalDefinableFrom_self (A : V) : IsOrdinalDefinableFrom A A :=
  ⟨0, IsOrdinal.zero, self_mem_odFromStage A 0⟩

theorem isOrdinalDefinableFrom_of_isOrdinalDefinable (A : V) {x : V}
    (hx : IsOrdinalDefinable x) : IsOrdinalDefinableFrom A x := by
  obtain ⟨γ, hγ, hxγ⟩ := hx
  exact ⟨γ, hγ, odStage_subset_odFromStage A γ x hxγ⟩

theorem isOrdinalDefinableFrom_of_isOrdinal (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableFrom A β :=
  isOrdinalDefinableFrom_of_isOrdinalDefinable A (isOrdinalDefinable_of_isOrdinal hβ)

theorem isOrdinalDefinableFrom_cumulativeHierarchy (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableFrom A (cumulativeHierarchy β) :=
  isOrdinalDefinableFrom_of_isOrdinalDefinable A (isOrdinalDefinable_cumulativeHierarchy hβ)

theorem isOrdinalDefinableFrom_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsOrdinalDefinableFrom A) := by
  have hBinary (i : Fin 5) {a b : V}
      (ha : IsOrdinalDefinableFrom A a) (hb : IsOrdinalDefinableFrom A b) :
      IsOrdinalDefinableFrom A (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    have hMax := ordinalMax_isOrdinal hα hβ
    refine ⟨ordinalMax α β, hMax, (odFromStage_closed A (ordinalMax α β)).binaryOperation i
      (odFromStage_mono A (subset_union_left α β) a haα)
      (odFromStage_mono A (subset_union_right α β) b hbβ)⟩
  have hUnary (i : Fin 5) {a : V} (ha : IsOrdinalDefinableFrom A a) :
      IsOrdinalDefinableFrom A (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odFromStage_closed A α).unaryOperation i haα⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBinary 0 ha hb
  · intro a b ha hb; exact hBinary 1 ha hb
  · intro a b ha hb; exact hBinary 2 ha hb
  · intro a b ha hb; exact hBinary 3 ha hb
  · intro a b ha hb; exact hBinary 4 ha hb
  · intro a ha; exact hUnary 0 ha
  · intro a ha; exact hUnary 1 ha
  · intro a ha; exact hUnary 2 ha
  · intro a ha; exact hUnary 3 ha
  · intro a ha; exact hUnary 4 ha

/-- `γ` is the least ordinal stage `odFromStage A γ` containing `x`. -/
def IsODFromRank (A γ x : V) : Prop :=
  IsOrdinal γ ∧ x ∈ odFromStage A γ ∧ ∀ β ∈ γ, x ∉ odFromStage A β

instance IsODFromRank.definable (A : V) : ℒₛₑₜ-relation[V] (IsODFromRank A) := by
  unfold IsODFromRank
  zdef

theorem existsUnique_isODFromRank {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    ∃! γ : V, IsODFromRank A γ x := by
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists
    (fun β ↦ x ∈ odFromStage A β) (by zdef) hx
  refine ⟨γ, ⟨hγ, hxγ, ?_⟩, ?_⟩
  · intro β hβγ hxβ
    exact mem_irrefl β (hLeast β (hγ.of_mem hβγ) hxβ β hβγ)
  · rintro δ ⟨hδ, hxδ, hMinδ⟩
    let := hγ
    let := hδ
    rcases IsOrdinal.mem_trichotomy (α := γ) (β := δ) with hLt | hEq | hGt
    · exact (hMinδ γ hLt hxγ).elim
    · exact hEq.symm
    · exact (mem_irrefl δ (hLeast δ hδ hxδ δ hGt)).elim

noncomputable def odFromRank (A x : V) : V := by
  classical
  exact if h : IsOrdinalDefinableFrom A x then Classical.choose! (existsUnique_isODFromRank h)
    else 0

theorem odFromRank_spec {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    IsODFromRank A (odFromRank A x) x := by
  simp only [odFromRank, dite_eq_left hx]
  exact Classical.choose!_spec (existsUnique_isODFromRank hx)

theorem odFromRank_eq_of_isODFromRank {A γ x : V} (h : IsODFromRank A γ x) :
    odFromRank A x = γ := by
  have hx : IsOrdinalDefinableFrom A x := ⟨γ, h.1, h.2.1⟩
  exact (existsUnique_isODFromRank hx).unique (odFromRank_spec hx) h

instance odFromRank.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromRank A) := by
  have hd : ℒₛₑₜ-relation[V] (fun γ x ↦
      IsODFromRank A γ x ∨ (¬ IsOrdinalDefinableFrom A x ∧ γ = 0)) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = odFromRank A (v 1) ↔ _
  by_cases hx : IsOrdinalDefinableFrom A (v 1)
  · constructor
    · intro hEq; rw [hEq]; exact Or.inl (odFromRank_spec hx)
    · rintro (hR | ⟨hNot, _⟩)
      · exact (odFromRank_eq_of_isODFromRank hR).symm
      · exact (hNot hx).elim
  · unfold odFromRank
    rw [dite_eq_right hx]
    constructor
    · intro hEq; exact Or.inr ⟨hx, hEq⟩
    · rintro (hR | ⟨_, hEq⟩)
      · exact (hx ⟨v 0, hR.1, hR.2.1⟩).elim
      · exact hEq

/-- The canonical definable strict class well-ordering of `OD_A`. -/
def odFromLess (A x y : V) : Prop :=
  ∃ α β : V, IsODFromRank A α x ∧ IsODFromRank A β y ∧
    (α ∈ β ∨ (α = β ∧ ⟨x, y⟩ₖ ∈ odFromStageOrder A α))

instance odFromLess.definable (A : V) : ℒₛₑₜ-relation[V] (odFromLess A) := by
  unfold odFromLess
  zdef

theorem odFromLess_support {A x y : V} (h : odFromLess A x y) :
    IsOrdinalDefinableFrom A x ∧ IsOrdinalDefinableFrom A y := by
  obtain ⟨α, β, hα, hβ, _⟩ := h
  exact ⟨⟨α, hα.1, hα.2.1⟩, ⟨β, hβ.1, hβ.2.1⟩⟩

theorem odFromLess_iff {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ↔
      odFromRank A x ∈ odFromRank A y ∨
        (odFromRank A x = odFromRank A y ∧ ⟨x, y⟩ₖ ∈ odFromStageOrder A (odFromRank A x)) := by
  constructor
  · rintro ⟨α, β, hα, hβ, hOrd⟩
    rw [odFromRank_eq_of_isODFromRank hα, odFromRank_eq_of_isODFromRank hβ]
    exact hOrd
  · intro hOrd
    exact ⟨odFromRank A x, odFromRank A y, odFromRank_spec hx, odFromRank_spec hy, hOrd⟩

theorem odFromLess_irrefl (A x : V) : ¬ odFromLess A x x := by
  intro h
  have hx := (odFromLess_support h).1
  rcases (odFromLess_iff hx hx).mp h with hLt | ⟨_, hPair⟩
  · exact mem_irrefl _ hLt
  · exact (odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1).1.irrefl
      (odFromRank_spec hx).2.1 hPair

theorem odFromLess_trans {A x y z : V}
    (hxy : odFromLess A x y) (hyz : odFromLess A y z) : odFromLess A x z := by
  have hx := (odFromLess_support hxy).1
  have hy := (odFromLess_support hxy).2
  have hz := (odFromLess_support hyz).2
  have h1 := (odFromLess_iff hx hy).mp hxy
  have h2 := (odFromLess_iff hy hz).mp hyz
  apply (odFromLess_iff hx hz).mpr
  rcases h1 with hLt1 | ⟨hEq1, hP1⟩
  · rcases h2 with hLt2 | ⟨hEq2, _⟩
    · exact Or.inl ((odFromRank_spec hz).1.transitive _ hLt2 _ hLt1)
    · exact Or.inl (hEq2 ▸ hLt1)
  · rcases h2 with hLt2 | ⟨hEq2, hP2⟩
    · exact Or.inl (hEq1.symm ▸ hLt2)
    · refine Or.inr ⟨hEq1.trans hEq2, ?_⟩
      have hWO := odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1
      rw [← hEq1] at hP2
      exact hWO.1.trans (odFromRank_spec hx).2.1 (hEq1 ▸ (odFromRank_spec hy).2.1)
        ((hEq1.trans hEq2) ▸ (odFromRank_spec hz).2.1) hP1 hP2

theorem odFromLess_trichotomy {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ∨ x = y ∨ odFromLess A y x := by
  let := (odFromRank_spec hx).1
  let := (odFromRank_spec hy).1
  rcases IsOrdinal.mem_trichotomy (α := odFromRank A x) (β := odFromRank A y) with
    hLt | hEq | hGt
  · exact Or.inl ((odFromLess_iff hx hy).mpr (Or.inl hLt))
  · have hWO := odFromStageOrder_isWellOrderOn A (odFromRank_spec hx).1
    rcases hWO.1.trichotomy (odFromRank_spec hx).2.1 (hEq ▸ (odFromRank_spec hy).2.1) with
      h1 | rfl | h2
    · exact Or.inl ((odFromLess_iff hx hy).mpr (Or.inr ⟨hEq, h1⟩))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odFromLess_iff hy hx).mpr (Or.inr ⟨hEq.symm, hEq ▸ h2⟩)))
  · exact Or.inr (Or.inr ((odFromLess_iff hy hx).mpr (Or.inl hGt)))

theorem odFromLess_isSetLikeClassRelation (A : V) :
    IsSetLikeClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  intro x hx
  let E : V := {y ∈ odFromStage A (odFromRank A x) ; odFromLess A y x}
  refine ⟨E, fun y ↦ ?_⟩
  change y ∈ {y ∈ odFromStage A (odFromRank A x) ; odFromLess A y x} ↔
    IsOrdinalDefinableFrom A y ∧ odFromLess A y x
  rw [mem_sep_iff]
  constructor
  · rintro ⟨hyM, hLess⟩
    exact ⟨⟨odFromRank A x, (odFromRank_spec hx).1, hyM⟩, hLess⟩
  · rintro ⟨hy, hLess⟩
    refine ⟨?_, hLess⟩
    rcases (odFromLess_iff hy hx).mp hLess with hLt | ⟨hEq, _⟩
    · exact odFromStage_mono A ((odFromRank_spec hx).1.transitive (odFromRank A y) hLt) y
        (odFromRank_spec hy).2.1
    · exact hEq ▸ (odFromRank_spec hy).2.1

theorem odFromLess_isWellFoundedClassRelation (A : V) :
    IsWellFoundedClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  refine ⟨odFromLess_isSetLikeClassRelation A, ?_⟩
  intro S hS ⟨a₀, ha₀⟩
  obtain ⟨γ, hγ, ⟨a₁, ha₁, hRank₁⟩, hLeastγ⟩ := exists_least_ordinal_of_exists
    (fun β ↦ ∃ a ∈ S, odFromRank A a = β) (by zdef)
    ⟨odFromRank A a₀, (odFromRank_spec (hS a₀ ha₀)).1, a₀, ha₀, rfl⟩
  let B : V := {a ∈ S ; odFromRank A a = γ}
  have hBSub : B ⊆ odFromStage A γ := by
    intro a ha
    obtain ⟨haS, haR⟩ := mem_sep_iff.mp ha
    exact haR ▸ (odFromRank_spec (hS a haS)).2.1
  have hBNe : IsNonempty B := ⟨⟨a₁, mem_sep_iff.mpr ⟨ha₁, hRank₁⟩⟩⟩
  obtain ⟨m, hmB, hLeastM⟩ := (odFromStageOrder_isWellOrderOn A hγ).2 B hBSub hBNe
  obtain ⟨hmS, hmR⟩ := mem_sep_iff.mp hmB
  refine ⟨m, hmS, fun y hyS hyLess ↦ ?_⟩
  have hy := hS y hyS
  have hm := hS m hmS
  rcases (odFromLess_iff hy hm).mp hyLess with hLt | ⟨hEq, hPair⟩
  · rw [hmR] at hLt
    exact mem_irrefl (odFromRank A y)
      (hLeastγ (odFromRank A y) (odFromRank_spec hy).1 ⟨y, hyS, rfl⟩ _ hLt)
  · have hyB : y ∈ B := mem_sep_iff.mpr ⟨hyS, hEq.trans hmR⟩
    rcases hLeastM y hyB with rfl | hmPair
    · exact odFromLess_irrefl A y hyLess
    · rw [hEq.trans hmR] at hPair
      exact (odFromStageOrder_isWellOrderOn A hγ).1.asymm (hBSub m hmB) (hBSub y hyB) hmPair hPair

theorem odFromLess_isExtensionalClassRelation (A : V) :
    IsExtensionalClassRelation (IsOrdinalDefinableFrom A) (odFromLess A) := by
  intro x hx y hy hEq
  rcases odFromLess_trichotomy hx hy with hxy | rfl | hyx
  · exact (odFromLess_irrefl A x ((hEq x hx).mpr hxy)).elim
  · rfl
  · exact (odFromLess_irrefl A y ((hEq y hy).mp hyx)).elim

/-! ### Definable Class Injection `odFromOrdinalIndex A : OD_A ↪ Ord` -/

/-- Canonical ordinal index of each set in `OD_A`, obtained as the Mostowski collapse of
`(IsOrdinalDefinableFrom A, odFromLess A)`. -/
noncomputable def odFromOrdinalIndex (A : V) : V → V :=
  transitiveCollapse (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A)

instance odFromOrdinalIndex.definable (A : V) : ℒₛₑₜ-function₁[V] (odFromOrdinalIndex A) :=
  transitiveCollapse.definable (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A)

theorem mem_odFromOrdinalIndex {A x z : V} (hx : IsOrdinalDefinableFrom A x) :
    z ∈ odFromOrdinalIndex A x ↔
      ∃ y : V, IsOrdinalDefinableFrom A y ∧ odFromLess A y x ∧ z = odFromOrdinalIndex A y :=
  mem_transitiveCollapse (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) hx

theorem odFromOrdinalIndex_injective {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y)
    (hEq : odFromOrdinalIndex A x = odFromOrdinalIndex A y) : x = y :=
  transitiveCollapse_injective (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) (odFromLess_isExtensionalClassRelation A)
    x hx y hy hEq

theorem odFromOrdinalIndex_mem_iff {A x y : V}
    (hx : IsOrdinalDefinableFrom A x) (hy : IsOrdinalDefinableFrom A y) :
    odFromLess A x y ↔ odFromOrdinalIndex A x ∈ odFromOrdinalIndex A y :=
  transitiveCollapse_rel_iff_mem (IsOrdinalDefinableFrom A) (odFromLess A)
    (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
    (odFromLess_isWellFoundedClassRelation A) (odFromLess_isExtensionalClassRelation A) hx hy

/-- Every value `odFromOrdinalIndex A x` for `x ∈ OD_A` is an ordinal. -/
theorem odFromOrdinalIndex_isOrdinal {A x : V} (hx : IsOrdinalDefinableFrom A x) :
    IsOrdinal (odFromOrdinalIndex A x) := by
  apply isOrdinal_iff.mpr
  refine ⟨⟨?_⟩, ?_⟩
  · intro a ha b hb
    obtain ⟨u, hu, hux, rfl⟩ := (mem_odFromOrdinalIndex hx).mp ha
    obtain ⟨w, hw, hwu, rfl⟩ := (mem_odFromOrdinalIndex hu).mp hb
    exact (mem_odFromOrdinalIndex hx).mpr ⟨w, hw, odFromLess_trans hwu hux, rfl⟩
  · intro a ha b hb
    obtain ⟨u, hu, _, rfl⟩ := (mem_odFromOrdinalIndex hx).mp ha
    obtain ⟨w, hw, _, rfl⟩ := (mem_odFromOrdinalIndex hx).mp hb
    rcases odFromLess_trichotomy hu hw with hLt | rfl | hGt
    · exact Or.inl ((odFromOrdinalIndex_mem_iff hu hw).mp hLt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((odFromOrdinalIndex_mem_iff hw hu).mp hGt))

/-! ### Parameter-Free First-Order Definitions (`Semisentence ℒₛₑₜ`) for `OD_A` -/

private instance godelClosure.definedFrom :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

private instance godelOrderingHullOrder.definedFrom :
    ℒₛₑₜ-function₂[V] godelOrderingHullOrder via godelOrderingHullOrderFormula :=
  ⟨fun v ↦ eval_godelOrderingHullOrderFormula v Empty.elim⟩

def IsCumulativeStagesWithParam (S A γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesWithParam A γ

def IsCumulativeStagesWithParam.dfn : Semisentence ℒₛₑₜ 3 := f“S A γ.
  !IsOrdinal.dfn γ ∧ ∃ B, !IsCumulativeStagesBelow.dfn B γ ∧ ∀ Y, Y ∈ S ↔ Y = A ∨ Y ∈ B”

instance IsCumulativeStagesWithParam.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithParam via IsCumulativeStagesWithParam.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsCumulativeStagesWithParam.dfn ↔
      IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesBelow B (v 2) ∧
        ∀ Y : V, Y ∈ v 0 ↔ Y = v 1 ∨ Y ∈ B := by
    simp [IsCumulativeStagesWithParam.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesBelow B (v 2) ∧
      ∀ Y : V, Y ∈ v 0 ↔ Y = v 1 ∨ Y ∈ B) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithParam (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨B, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro Y
    rw [hMem Y, cumulativeStagesWithParam, mem_insert]
  · intro hEq
    refine ⟨cumulativeStagesBelow (v 2), ⟨hγ, rfl⟩, fun Y ↦ ?_⟩
    rw [hEq, cumulativeStagesWithParam, mem_insert]

def IsCumulativeStagesWithParamOrder (R A γ : V) : Prop :=
  IsOrdinal γ ∧ R = cumulativeStagesWithParamOrder A γ

def IsCumulativeStagesWithParamOrder.dfn : Semisentence ℒₛₑₜ 3 := f“R A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, ∃ B, ∃ Q,
    !IsCumulativeStagesWithParam.dfn S A γ ∧
    !IsCumulativeStagesBelow.dfn B γ ∧
    !IsCumulativeStagesOrder.dfn Q γ ∧
    ∀ p, p ∈ R ↔ p ∈ !prod.dfn S S ∧ (p ∈ Q ∨ (A ∉ B ∧ ∃ X ∈ B, p = !kpair.dfn X A))”

instance IsCumulativeStagesWithParamOrder.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithParamOrder via IsCumulativeStagesWithParamOrder.dfn
      := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsCumulativeStagesWithParamOrder.dfn ↔
      IsOrdinal (v 2) ∧ ∃ S B Q : V,
        IsCumulativeStagesWithParam S (v 1) (v 2) ∧
        IsCumulativeStagesBelow B (v 2) ∧
        IsCumulativeStagesOrder Q (v 2) ∧
        ∀ p : V, p ∈ v 0 ↔
          p ∈ S ×ˢ S ∧ (p ∈ Q ∨ (v 1 ∉ B ∧ ∃ X ∈ B, p = ⟨X, v 1⟩ₖ)) := by
    simp [IsCumulativeStagesWithParamOrder.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ S B Q : V,
      IsCumulativeStagesWithParam S (v 1) (v 2) ∧
      IsCumulativeStagesBelow B (v 2) ∧
      IsCumulativeStagesOrder Q (v 2) ∧
      ∀ p : V, p ∈ v 0 ↔
        p ∈ S ×ˢ S ∧ (p ∈ Q ∨ (v 1 ∉ B ∧ ∃ X ∈ B, p = ⟨X, v 1⟩ₖ))) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithParamOrder (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨S, B, Q, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro p
    rw [hMem p, cumulativeStagesWithParamOrder, mem_sep_iff]
  · intro hEq
    refine ⟨cumulativeStagesWithParam (v 1) (v 2), cumulativeStagesBelow (v 2),
      cumulativeStagesOrder (v 2), ⟨hγ, rfl⟩, ⟨hγ, rfl⟩, ⟨hγ, rfl⟩, fun p ↦ ?_⟩
    rw [hEq, cumulativeStagesWithParamOrder, mem_sep_iff]

def IsODFromStage (M A γ : V) : Prop :=
  IsOrdinal γ ∧ M = odFromStage A γ

def IsODFromStage.dfn : Semisentence ℒₛₑₜ 3 := f“M A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesWithParam.dfn S A γ ∧ !godelClosureFormula M S”

instance IsODFromStage.defined :
    ℒₛₑₜ-relation₃[V] IsODFromStage via IsODFromStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODFromStage.dfn, IsODFromStage, IsCumulativeStagesWithParam, odFromStage]

def IsODFromStageOrder (W A γ : V) : Prop :=
  IsOrdinal γ ∧ W = odFromStageOrder A γ

def IsODFromStageOrder.dfn : Semisentence ℒₛₑₜ 3 := f“W A γ.
  !IsOrdinal.dfn γ ∧ ∃ R, ∃ S,
    !IsCumulativeStagesWithParamOrder.dfn R A γ ∧
    !IsCumulativeStagesWithParam.dfn S A γ ∧
    !godelOrderingHullOrderFormula W R S”

instance IsODFromStageOrder.defined :
    ℒₛₑₜ-relation₃[V] IsODFromStageOrder via IsODFromStageOrder.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODFromStageOrder.dfn, IsODFromStageOrder, IsCumulativeStagesWithParamOrder,
    IsCumulativeStagesWithParam, odFromStageOrder]

def IsOrdinalDefinableFrom.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  ∃ γ, ∃ M, !IsODFromStage.dfn M A γ ∧ x ∈ M”

instance IsOrdinalDefinableFrom.defined :
    ℒₛₑₜ-relation[V] IsOrdinalDefinableFrom via IsOrdinalDefinableFrom.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinableFrom.dfn, IsOrdinalDefinableFrom, IsODFromStage]

def IsODFromRank.dfn : Semisentence ℒₛₑₜ 3 := f“A γ x.
  (∃ M, !IsODFromStage.dfn M A γ ∧ x ∈ M) ∧
    ∀ β ∈ γ, ∀ N, !IsODFromStage.dfn N A β → x ∉ N”

instance IsODFromRank.defined :
    ℒₛₑₜ-relation₃[V] IsODFromRank via IsODFromRank.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsODFromRank.dfn ↔
      (∃ M : V, IsODFromStage M (v 0) (v 1) ∧ v 2 ∈ M) ∧
        ∀ β ∈ v 1, ∀ N : V, IsODFromStage N (v 0) β → v 2 ∉ N := by
    simp [IsODFromRank.dfn]
  rw [hRaw]
  change ((∃ M : V, IsODFromStage M (v 0) (v 1) ∧ v 2 ∈ M) ∧
      ∀ β ∈ v 1, ∀ N : V, IsODFromStage N (v 0) β → v 2 ∉ N) ↔
    IsOrdinal (v 1) ∧ v 2 ∈ odFromStage (v 0) (v 1) ∧ ∀ β ∈ v 1, v 2 ∉ odFromStage (v 0) β
  constructor
  · rintro ⟨⟨M, ⟨hγ, rfl⟩, hxM⟩, hMin⟩
    exact ⟨hγ, hxM, fun β hβγ hxβ ↦ hMin β hβγ (odFromStage (v 0) β) ⟨hγ.of_mem hβγ, rfl⟩ hxβ⟩
  · rintro ⟨hγ, hxγ, hMin⟩
    refine ⟨⟨odFromStage (v 0) (v 1), ⟨hγ, rfl⟩, hxγ⟩, ?_⟩
    rintro β hβγ N ⟨_, rfl⟩ hxβ
    exact hMin β hβγ hxβ

def odFromLess.dfn : Semisentence ℒₛₑₜ 3 := f“A x y.
  ∃ α, ∃ β, !IsODFromRank.dfn A α x ∧ !IsODFromRank.dfn A β y ∧
    (α ∈ β ∨ (α = β ∧ ∃ W, !IsODFromStageOrder.dfn W A α ∧ !kpair.dfn x y ∈ W))”

instance odFromLess.defined :
    ℒₛₑₜ-relation₃[V] odFromLess via odFromLess.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v odFromLess.dfn ↔
      ∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
        (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODFromStageOrder W (v 0) α ∧ ⟨v 1, v 2⟩ₖ ∈ W)) := by
    simp [odFromLess.dfn]
  rw [hRaw]
  change (∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
      (α ∈ β ∨ (α = β ∧ ∃ W : V, IsODFromStageOrder W (v 0) α ∧ ⟨v 1, v 2⟩ₖ ∈ W))) ↔
    ∃ α β : V, IsODFromRank (v 0) α (v 1) ∧ IsODFromRank (v 0) β (v 2) ∧
      (α ∈ β ∨ (α = β ∧ ⟨v 1, v 2⟩ₖ ∈ odFromStageOrder (v 0) α))
  refine exists_congr fun α ↦ exists_congr fun β ↦
    and_congr_right fun hα ↦ and_congr_right fun _ ↦
      or_congr Iff.rfl (and_congr_right fun _ ↦ ?_)
  constructor
  · rintro ⟨W, ⟨_, rfl⟩, hMem⟩
    exact hMem
  · intro hMem
    exact ⟨odFromStageOrder (v 0) α, ⟨hα.1, rfl⟩, hMem⟩

/-- The ternary relation `ξ = odFromOrdinalIndex A x` restricted to `x ∈ OD_A`. -/
def IsODFromOrdinalIndex (ξ A x : V) : Prop :=
  IsOrdinalDefinableFrom A x ∧ ξ = odFromOrdinalIndex A x

def IsODFromOrdinalIndex.dfn : Semisentence ℒₛₑₜ 3 := f“ξ A x.
  !IsOrdinalDefinableFrom.dfn A x ∧ !IsOrdinal.dfn ξ ∧
    ∃ f, !IsFunction.dfn f ∧
      (∀ y, y ∈ !domain.dfn f ↔ !odFromLess.dfn A y x) ∧
      (∀ z, z ∈ !range.dfn f ↔ z ∈ ξ) ∧
      ∀ a ∈ !domain.dfn f, ∀ b ∈ !domain.dfn f,
        !odFromLess.dfn A a b ↔ !value.dfn f a ∈ !value.dfn f b”

theorem isODFromOrdinalIndex_iff_exists_iso {ξ A x : V} :
    IsODFromOrdinalIndex ξ A x ↔
      IsOrdinalDefinableFrom A x ∧ IsOrdinal ξ ∧
        ∃ f : V, IsFunction f ∧
          (∀ y, y ∈ domain f ↔ odFromLess A y x) ∧
          (∀ z, z ∈ range f ↔ z ∈ ξ) ∧
          ∀ a ∈ domain f, ∀ b ∈ domain f, odFromLess A a b ↔ f ‘ a ∈ f ‘ b := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, odFromOrdinalIndex_isOrdinal hx, ?_⟩
    let I := relationExtensionSet (IsOrdinalDefinableFrom A) (odFromLess A)
      (odFromLess_isWellFoundedClassRelation A).setLike x
    let f := classFunctionRestriction (odFromOrdinalIndex A) (odFromOrdinalIndex.definable A) I
    have hDom (y : V) : y ∈ domain f ↔ odFromLess A y x := by
      rw [domain_classFunctionRestriction, mem_relationExtensionSet]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx, (odFromLess_support h).1, h⟩⟩
    have hRan : range f = odFromOrdinalIndex A x :=
      (transitiveCollapse_eq (IsOrdinalDefinableFrom A) (odFromLess A)
        (IsOrdinalDefinableFrom.definable A) (odFromLess.definable A)
        (odFromLess_isWellFoundedClassRelation A) hx).symm
    have hfVal (a : V) (ha : a ∈ domain f) : f ‘ a = odFromOrdinalIndex A a := by
      have haI : a ∈ I := by rwa [domain_classFunctionRestriction] at ha
      let := classFunctionRestriction.isFunction (odFromOrdinalIndex A)
        (odFromOrdinalIndex.definable A) I
      have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
      exact value_eq_of_kpair_mem hfFun (kpair_mem_classFunctionRestriction.mpr ⟨haI, rfl⟩)
    refine ⟨f, classFunctionRestriction.isFunction _ _ _, hDom, fun z ↦ by rw [hRan], ?_⟩
    intro a ha b hb
    rw [hfVal a ha, hfVal b hb]
    exact odFromOrdinalIndex_mem_iff (odFromLess_support ((hDom a).mp ha)).1
      (odFromLess_support ((hDom b).mp hb)).1
  · rintro ⟨hx, hξ, f, hf, hDom, hRan, hIso⟩
    refine ⟨hx, ?_⟩
    let := hf
    have hfFun : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hAgree : ∀ a ∈ domain f, f ‘ a = odFromOrdinalIndex A a := by
      by_contra hNot
      push Not at hNot
      let Bad : V := {a ∈ domain f ; f ‘ a ≠ odFromOrdinalIndex A a}
      have hBadSub : ∀ a ∈ Bad, IsOrdinalDefinableFrom A a := fun a ha ↦
        (odFromLess_support ((hDom a).mp (mem_sep_iff.mp ha).1)).1
      have hBadNe : ∃ a, a ∈ Bad := by
        obtain ⟨a, ha, hNe⟩ := hNot
        exact ⟨a, mem_sep_iff.mpr ⟨ha, hNe⟩⟩
      obtain ⟨a, haBad, hMin⟩ :=
        (odFromLess_isWellFoundedClassRelation A).minimal Bad hBadSub hBadNe
      obtain ⟨haDom, haNe⟩ := mem_sep_iff.mp haBad
      have haOD : IsOrdinalDefinableFrom A a := (odFromLess_support ((hDom a).mp haDom)).1
      have hLow (b : V) (hbDom : b ∈ domain f) (hba : odFromLess A b a) :
          f ‘ b = odFromOrdinalIndex A b := by
        by_contra hbNe
        exact hMin b (mem_sep_iff.mpr ⟨hbDom, hbNe⟩) hba
      apply haNe
      apply mem_ext
      intro z
      rw [mem_odFromOrdinalIndex haOD]
      constructor
      · intro hz
        have hfaRan : f ‘ a ∈ range f := value_mem_range hfFun haDom
        have hzRan : z ∈ range f := (hRan z).mpr (hξ.transitive _ ((hRan _).mp hfaRan) z hz)
        obtain ⟨b, hb⟩ := mem_range_iff.mp hzRan
        have hbDom : b ∈ domain f := mem_domain_of_kpair_mem hb
        have hfb : f ‘ b = z := value_eq_of_kpair_mem hfFun hb
        have hba : odFromLess A b a := (hIso b hbDom a haDom).mpr (hfb.symm ▸ hz)
        exact ⟨b, (odFromLess_support hba).1, hba, hfb.symm.trans (hLow b hbDom hba)⟩
      · rintro ⟨b, _, hba, rfl⟩
        have hbDom : b ∈ domain f := (hDom b).mpr (odFromLess_trans hba ((hDom a).mp haDom))
        rw [← hLow b hbDom hba]
        exact (hIso b hbDom a haDom).mp hba
    apply mem_ext
    intro z
    rw [mem_odFromOrdinalIndex hx, ← hRan z]
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := mem_range_iff.mp hz
      have haDom : a ∈ domain f := mem_domain_of_kpair_mem ha
      have hfa : f ‘ a = z := value_eq_of_kpair_mem hfFun ha
      exact ⟨a, (odFromLess_support ((hDom a).mp haDom)).1, (hDom a).mp haDom,
        hfa.symm.trans (hAgree a haDom)⟩
    · rintro ⟨a, _, hax, rfl⟩
      have haDom : a ∈ domain f := (hDom a).mpr hax
      rw [← hAgree a haDom]
      exact value_mem_range hfFun haDom

instance IsODFromOrdinalIndex.defined :
    ℒₛₑₜ-relation₃[V] IsODFromOrdinalIndex via IsODFromOrdinalIndex.dfn := by
  refine ⟨fun v ↦ ?_⟩
  rw [isODFromOrdinalIndex_iff_exists_iso]
  simp [IsODFromOrdinalIndex.dfn]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique set in `OD_A` with
canonical ordinal index `ξ`. -/
def odFromMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 3 := f“x A ξ.
  ∃ Z, !IsODFromOrdinalIndex.dfn ξ A Z ∧ x ∈ Z”

theorem eval_odFromMemberByOrdinal (x A ξ : V) :
    (V ⊧/![x, A, ξ] odFromMemberByOrdinal.dfn) ↔
      ∃ Z : V, IsODFromOrdinalIndex ξ A Z ∧ x ∈ Z := by
  simp [odFromMemberByOrdinal.dfn]

/-! ### External Ordinal Definability from `A` and Myhill–Scott Equivalence -/

/-- A set `X` is externally ordinal-definable from `A` if there exists a parameter-free
first-order formula `φ(x, A, α₁, …, αₖ)` and ordinals `α₁, …, αₖ` such that
`∀ x, x ∈ X ↔ V ⊧ φ(x, A, α₁, …, αₖ)`. -/
def IsExternallyOrdinalDefinableFrom (A X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 2)) (α : Fin k → V),
    (∀ i, IsOrdinal (α i)) ∧ ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> α) φ

/-- Every element of `OD_A` is externally ordinal-definable from `A` using a single ordinal
parameter (`odFromOrdinalIndex A X`) and the fixed formula `odFromMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinableFrom.externallyOrdinalDefinableFrom {A X : V}
    (hX : IsOrdinalDefinableFrom A X) : IsExternallyOrdinalDefinableFrom A X := by
  refine ⟨1, odFromMemberByOrdinal.dfn, ![odFromOrdinalIndex A X],
    Fin.cases (odFromOrdinalIndex_isOrdinal hX) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> A :> ![odFromOrdinalIndex A X]) = ![x, A, odFromOrdinalIndex A X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m => exact Fin.elim0 m
  rw [hVec, eval_odFromMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hX, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odFromOrdinalIndex_injective hZ hX hIdx.symm
    exact hEq ▸ hxZ

/-- Every set externally ordinal-definable from `A` belongs to `odFromStage A (succ δ)` for a
reflecting cumulative stage `V_δ` capturing `X`, `A`, and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom {A X : V}
    (hX : IsExternallyOrdinalDefinableFrom A X) : IsOrdinalDefinableFrom A X := by
  obtain ⟨k, φ, α, hα, hDef⟩ := hX
  have hBoundOrd : ∀ (m : ℕ) (β : Fin m → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro m β hβ
    induction m with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  obtain ⟨γ₀, hγ₀, hαSub⟩ := hBoundOrd k α hα
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₀ := ordinalMax β₁ γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₁ hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_trans (subset_union_left (rank X) (rank A)) (subset_union_left β₁ γ₀))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    have hSub : rank A ⊆ β₀ :=
      subset_trans (subset_union_right (rank X) (rank A)) (subset_union_left β₁ γ₀)
    have hLt : rank A ∈ δ := by
      let := rank_isOrdinal A
      let := hβ₀
      rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
      · exact hEq ▸ hβ₀δ
      · exact hδ.1.transitive β₀ hβ₀δ (rank A) hLt
    exact (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr hLt
  have hαMemδ (i : Fin k) : α i ∈ δ := by
    have hSub : α i ⊆ β₀ := subset_trans (hαSub i) (subset_union_right β₁ γ₀)
    let := hα i
    let := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ (α i) hLt
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hParamsOD : ∀ i : Fin (k + 1), (A :> α) i ∈ odFromStage A (succ δ) :=
    Fin.cases (self_mem_odFromStage A (succ δ))
      (fun i ↦ ordinal_mem_odFromStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i))))
  obtain ⟨B, hBMem, hBSpec⟩ := (odFromStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odFromStage A (mem_succ_self δ)) (A :> α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> α) (Fin.cases hxV (Fin.cases hAMemVδ hαMemVδ))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> α) (Fin.cases hxV (Fin.cases hAMemVδ hαMemVδ))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem for `OD_A`:** A set is definable by a first-order formula with
parameter `A` and ordinal parameters if and only if it belongs to the Gödel-operation closure
of `{V_β | β ∈ γ} ∪ {A}` for some ordinal `γ`. -/
theorem isOrdinalDefinableFrom_iff_externallyOrdinalDefinableFrom (A X : V) :
    IsOrdinalDefinableFrom A X ↔ IsExternallyOrdinalDefinableFrom A X :=
  ⟨IsOrdinalDefinableFrom.externallyOrdinalDefinableFrom,
   IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free ternary
formula `φ(x, A, α)` at parameter `A` and ordinal `α` belongs to `OD_A`. -/
theorem isOrdinalDefinableFrom_of_defined_with_param_ordinal {A X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 3) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, A, α] φ) :
    IsOrdinalDefinableFrom A X := by
  apply IsExternallyOrdinalDefinableFrom.ordinalDefinableFrom
  refine ⟨1, φ, ![α], Fin.cases hα (fun i ↦ Fin.elim0 i), fun x ↦ ?_⟩
  have hVec : (x :> A :> ![α]) = ![x, A, α] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m => exact Fin.elim0 m
  rw [hVec]
  exact hSpec x

end
end FFL.FirstOrder.SetTheory

/-! ### OrdinalDefinableOver -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Ordinal Definable Sets over a Parameter Set and Its Elements (`OD(A)`)

We formalize the class `OD(A)` of sets ordinal-definable from a set `A` together with
finitely many elements (or an internal finite sequence of elements) of `A`, in pure ambient `ZF`:
1. For each ordinal `γ`, let
   `cumulativeStagesWithElements A γ = {V_β | β ∈ γ} ∪ {A} ∪ A`,
   and let `odOverStage A γ = godelClosure (cumulativeStagesWithElements A γ)`.
2. Every element of `odOverStage A γ` is supported by an internally finite subset `F ⊆ A`,
   equivalently by an internal finite sequence `s ∈ internalFiniteAssignments A` (`s ∈ A^n`, `n ∈
     ω`):
   `X ∈ odOverStage A γ ↔ ∃ s ∈ internalFiniteAssignments A, X ∈ odFromStage ⟨A, s⟩ₖ γ`
   (`mem_odOverStage_iff_exists_internalFiniteAssignment`,
   `mem_odOverStage_iff_exists_finite_subset`).
3. Consequently, `IsOrdinalDefinableOver A X ↔ ∃ s ∈ internalFiniteAssignments A,
  IsOrdinalDefinableFrom ⟨A, s⟩ₖ X`
   (`isOrdinalDefinableOver_iff_exists_odFrom_kpair`), giving an exact equivalence with external
   first-order zdef from ordinals, `A`, and a finite sequence `s ∈ internalFiniteAssignments A`
   (`isOrdinalDefinableOver_iff_externallyOrdinalDefinableOver`).
4. Because `A` need not be well-orderable in ambient `ZF`, `OD(A)` does not in general carry a
   definable well-ordering; instead, every `X ∈ OD(A)` is pinned down via the canonical ordinal
   index inside `OD_{⟨A, s⟩ₖ}` for its supporting finite sequence `s`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Generator Sets `{V_β | β ∈ γ} ∪ {A} ∪ A` and Gödel-Closure Stages `odOverStage A γ` -/

/-- The generator set `{V_β | β ∈ γ} ∪ {A} ∪ A` consisting of all cumulative stages strictly
below `γ`, the set `A` itself, and every element of `A`. -/
noncomputable def cumulativeStagesWithElements (A γ : V) : V :=
  cumulativeStagesWithParam A γ ∪ A

instance cumulativeStagesWithElements.definable (A : V) :
    ℒₛₑₜ-function₁[V] (cumulativeStagesWithElements A) := by
  unfold cumulativeStagesWithElements
  zdef

theorem mem_cumulativeStagesWithElements {A γ Y : V} :
    Y ∈ cumulativeStagesWithElements A γ ↔
      (∃ β ∈ γ, Y = cumulativeHierarchy β) ∨ Y = A ∨ Y ∈ A := by
  simp only [cumulativeStagesWithElements, mem_union_iff, mem_cumulativeStagesWithParam]
  constructor
  · rintro ((rfl | h) | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rintro (h | rfl | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr h

theorem cumulativeStagesWithParam_subset_withElements (A γ : V) :
    cumulativeStagesWithParam A γ ⊆ cumulativeStagesWithElements A γ :=
  subset_union_left _ _

theorem self_subset_cumulativeStagesWithElements (A γ : V) :
    A ⊆ cumulativeStagesWithElements A γ :=
  subset_union_right _ _

theorem self_mem_cumulativeStagesWithElements (A γ : V) :
    A ∈ cumulativeStagesWithElements A γ :=
  cumulativeStagesWithParam_subset_withElements A γ _ (self_mem_cumulativeStagesWithParam A γ)

theorem cumulativeStagesWithElements_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    cumulativeStagesWithElements A α ⊆ cumulativeStagesWithElements A β := by
  intro Y hY
  rcases mem_union_iff.mp hY with hParam | hMem
  · exact mem_union_iff.mpr (Or.inl (cumulativeStagesWithParam_mono A hαβ _ hParam))
  · exact mem_union_iff.mpr (Or.inr hMem)

/-- The `γ`-th Gödel-closure stage `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)`. -/
noncomputable def odOverStage (A γ : V) : V :=
  godelClosure (cumulativeStagesWithElements A γ)

instance odOverStage.definable (A : V) : ℒₛₑₜ-function₁[V] (odOverStage A) := by
  unfold odOverStage
  zdef

theorem odOverStage_closed (A γ : V) :
    IsClosedUnderGodelOperations (fun z ↦ z ∈ odOverStage A γ) :=
  godelClosure_closed (cumulativeStagesWithElements A γ)

theorem odOverStage_mono (A : V) {α β : V} (hαβ : α ⊆ β) :
    odOverStage A α ⊆ odOverStage A β :=
  godelClosure_mono (cumulativeStagesWithElements_mono A hαβ)

theorem odFromStage_subset_odOverStage (A γ : V) :
    odFromStage A γ ⊆ odOverStage A γ :=
  godelClosure_mono (cumulativeStagesWithParam_subset_withElements A γ)

theorem odStage_subset_odOverStage (A γ : V) :
    odStage γ ⊆ odOverStage A γ :=
  subset_trans (odStage_subset_odFromStage A γ) (odFromStage_subset_odOverStage A γ)

theorem self_mem_odOverStage (A γ : V) : A ∈ odOverStage A γ :=
  subset_godelClosure _ _ (self_mem_cumulativeStagesWithElements A γ)

theorem mem_odOverStage_of_mem {A a : V} (ha : a ∈ A) (γ : V) : a ∈ odOverStage A γ :=
  subset_godelClosure _ _ (self_subset_cumulativeStagesWithElements A γ a ha)

theorem self_subset_odOverStage (A γ : V) : A ⊆ odOverStage A γ :=
  fun _ ha ↦ mem_odOverStage_of_mem ha γ

theorem empty_mem_odOverStage (A γ : V) : (∅ : V) ∈ odOverStage A γ :=
  (odOverStage_closed A γ).empty_of_nonempty ⟨A, self_mem_odOverStage A γ⟩

theorem cumulativeHierarchy_mem_odOverStage (A : V) {β γ : V} (hβγ : β ∈ γ) :
    cumulativeHierarchy β ∈ odOverStage A γ :=
  odFromStage_subset_odOverStage A γ _ (cumulativeHierarchy_mem_odFromStage A hβγ)

theorem ordinal_mem_odOverStage (A : V) {β γ : V} (hβ : IsOrdinal β) (hβγ : β ∈ γ) :
    β ∈ odOverStage A γ :=
  odFromStage_subset_odOverStage A γ _ (ordinal_mem_odFromStage A hβ hβγ)

/-- Every internal finite sequence of elements of `A` (`s ∈ A^n`, `n ∈ ω`) belongs to
`odOverStage A γ` for every `γ`. -/
theorem internalFiniteAssignment_mem_odOverStage {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    s ∈ odOverStage A γ :=
  (odOverStage_closed A γ).assignment_mem (empty_mem_odOverStage A γ)
    (mem_internalFiniteAssignments_iff.mp hs) (self_subset_odOverStage A γ)

/-- For any internal finite sequence `s ∈ internalFiniteAssignments A`, the entire stage
`odFromStage ⟨A, s⟩ₖ γ` is contained in `odOverStage A γ`. -/
theorem odFromStage_kpair_subset_odOverStage {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    odFromStage ⟨A, s⟩ₖ γ ⊆ odOverStage A γ := by
  apply godelClosure_minimal _ (odOverStage_closed A γ)
  intro Y hY
  rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
  · exact (odOverStage_closed A γ).kpair (self_mem_odOverStage A γ)
      (internalFiniteAssignment_mem_odOverStage hs γ)
  · exact cumulativeHierarchy_mem_odOverStage A hβγ

/-! ### Extracting Coordinates and Finite Sequences Inside `odFromStage ⟨A, s⟩ₖ γ` -/

private theorem domain_singleton_kpair (a b : V) :
    domain ({(⟨a, b⟩ₖ : V)} : V) = ({a} : V) := by
  apply mem_ext; intro x
  simp only [mem_domain_iff, mem_singleton_iff, kpair_iff]
  constructor
  · rintro ⟨y, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨b, rfl, rfl⟩

private theorem inverse_singleton_kpair (a b : V) :
    inverse ({(⟨a, b⟩ₖ : V)} : V) = ({(⟨b, a⟩ₖ : V)} : V) := by
  apply mem_ext; intro p
  simp only [mem_inverse_iff, mem_singleton_iff, kpair_iff]
  constructor
  · rintro ⟨x, y, ⟨rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨a, b, ⟨rfl, rfl⟩, rfl⟩

/-- Any Gödel-closed set containing a Kuratowski pair `⟨a, b⟩ₖ` contains both `a` and `b`. -/
theorem IsClosedUnderGodelOperations.kpair_fst {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {a b : V} (hp : U ⟨a, b⟩ₖ) : U a := by
  have hDom : U ({a} : V) := by
    rw [← domain_singleton_kpair a b]
    exact hU.domain (hU.singleton hp)
  have hUn : ⋃ˢ ({a} : V) = a := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hU.sUnion hDom

theorem IsClosedUnderGodelOperations.kpair_snd {U : V → Prop}
    (hU : IsClosedUnderGodelOperations U) {a b : V} (hp : U ⟨a, b⟩ₖ) : U b := by
  have hInv : U ({(⟨b, a⟩ₖ : V)} : V) := by
    rw [← inverse_singleton_kpair a b]
    exact hU.inverse (hU.singleton hp)
  have hDom : U ({b} : V) := by
    rw [← domain_singleton_kpair b a]
    exact hU.domain hInv
  have hUn : ⋃ˢ ({b} : V) = b := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hU.sUnion hDom

theorem odFromStage_kpair_contains_fst (A s γ : V) : A ∈ odFromStage ⟨A, s⟩ₖ γ :=
  (odFromStage_closed ⟨A, s⟩ₖ γ).kpair_fst (self_mem_odFromStage ⟨A, s⟩ₖ γ)

theorem odFromStage_kpair_contains_snd (A s γ : V) : s ∈ odFromStage ⟨A, s⟩ₖ γ :=
  (odFromStage_closed ⟨A, s⟩ₖ γ).kpair_snd (self_mem_odFromStage ⟨A, s⟩ₖ γ)

/-- Every value `a ∈ range s` of an internal finite sequence `s ∈ internalFiniteAssignments A`
belongs to `odFromStage ⟨A, s⟩ₖ γ`. -/
theorem range_subset_odFromStage_kpair {A s : V}
    (hs : s ∈ internalFiniteAssignments A) (γ : V) :
    range s ⊆ odFromStage ⟨A, s⟩ₖ γ := by
  have hAssign := mem_internalFiniteAssignments_iff.mp hs
  have hClosed := odFromStage_closed ⟨A, s⟩ₖ γ
  have hEmpty : (∅ : V) ∈ odFromStage ⟨A, s⟩ₖ γ :=
    hClosed.empty_of_nonempty ⟨⟨A, s⟩ₖ, self_mem_odFromStage ⟨A, s⟩ₖ γ⟩
  have hsMem : s ∈ odFromStage ⟨A, s⟩ₖ γ := odFromStage_kpair_contains_snd A s γ
  have hRanMem : range s ∈ odFromStage ⟨A, s⟩ₖ γ := by
    rw [← domain_inverse s]
    exact hClosed.domain (hClosed.inverse hsMem)
  intro a ha
  obtain ⟨i, hia⟩ := mem_range_iff.mp ha
  have hiDom : i ∈ domain s := mem_domain_of_kpair_mem hia
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ hAssign.1 _ hiDom
  have hiMem : i ∈ odFromStage ⟨A, s⟩ₖ γ := hClosed.naturals_subset hEmpty i hiω
  have hInter : s ∩ (({i} : V) ×ˢ range s) ∈ odFromStage ⟨A, s⟩ₖ γ :=
    hClosed.inter hsMem (hClosed.prod (hClosed.singleton hiMem) hRanMem)
  have hInterEq : s ∩ (({i} : V) ×ˢ range s) = ({(⟨i, a⟩ₖ : V)} : V) := by
    apply mem_ext; intro p
    simp only [mem_inter_iff, mem_prod_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hp, x, rfl, y, _, rfl⟩
      have hya : y = a := by
        have h1 := value_eq_of_kpair_mem hAssign.2 hp
        have h2 := value_eq_of_kpair_mem hAssign.2 hia
        exact h1.symm.trans h2
      rw [hya]
    · rintro rfl
      exact ⟨hia, i, rfl, a, ha, rfl⟩
  rw [hInterEq] at hInter
  have hDom : ({a} : V) ∈ odFromStage ⟨A, s⟩ₖ γ := by
    rw [← domain_singleton_kpair a i, ← inverse_singleton_kpair i a]
    exact hClosed.domain (hClosed.inverse hInter)
  have hUn : ⋃ˢ ({a} : V) = a := by
    apply mem_ext; intro z; simp
  exact hUn ▸ hClosed.sUnion hDom

/-! ### Finite-Subset and Finite-Sequence Support of `odOverStage A γ` -/

/-- Every internally finite subset `F ⊆ A` is the range of an internal finite sequence
`s ∈ internalFiniteAssignments A`. -/
theorem exists_internalFiniteAssignment_range_eq {A F : V} (hFA : F ⊆ A) (hFin : IsFinite F) :
    ∃ s ∈ internalFiniteAssignments A, range s = F := by
  obtain ⟨n, hn, hFn⟩ := hFin
  obtain ⟨s, hsBij⟩ := CardEQ.exists_bijective (And.intro hFn.2 hFn.1)
  have hsAssign : IsInternalAssignment A n s :=
    ⟨hn, mem_function_of_mem_function_of_subset hsBij.mem_function hFA⟩
  exact ⟨s, hsAssign.mem_internalFiniteAssignments, hsBij.range_eq⟩

private theorem empty_mem_internalFiniteAssignments (A : V) :
    (∅ : V) ∈ internalFiniteAssignments A := by
  apply IsInternalAssignment.mem_internalFiniteAssignments (n := (0 : V))
  refine ⟨zero_mem_ω, ?_⟩
  apply mem_function.intro
  · exact empty_subset _
  · intro x hx
    exact (not_mem_empty hx).elim

private theorem singleton_assignment_mem_internalFiniteAssignments {A a : V} (ha : a ∈ A) :
    ({(⟨(0 : V), a⟩ₖ : V)} : V) ∈ internalFiniteAssignments A := by
  apply IsInternalAssignment.mem_internalFiniteAssignments (n := (1 : V))
  refine ⟨ofNat_mem_ω 1, ?_⟩
  apply mem_function.intro
  · intro p hp
    rw [mem_singleton_iff.mp hp]
    exact kpair_mem_iff.mpr ⟨by simp [one_def], ha⟩
  · intro x hx
    have hx0 : x = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hx
    subst hx0
    refine ExistsUnique.intro a (mem_singleton_iff.mpr rfl) ?_
    intro y hy
    exact (kpair_inj (mem_singleton_iff.mp hy)).2

private noncomputable def odFromPairStage (A γ s : V) : V :=
  odFromStage ⟨A, s⟩ₖ γ

private instance odFromPairStage.definable (A γ : V) :
    ℒₛₑₜ-function₁[V] (odFromPairStage A γ) := by
  unfold odFromPairStage odFromStage cumulativeStagesWithParam
  zdef

/-- **Finite-sequence support of `odOverStage A γ`**: a set belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` if and only if it belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {⟨A, s⟩ₖ})` for some internal finite sequence
`s ∈ internalFiniteAssignments A`. -/
theorem mem_odOverStage_iff_exists_internalFiniteAssignment {A γ X : V} :
    X ∈ odOverStage A γ ↔
      ∃ s ∈ internalFiniteAssignments A, X ∈ odFromStage ⟨A, s⟩ₖ γ := by
  constructor
  · intro hX
    let U : V → Prop := fun z ↦
      ∃ s ∈ internalFiniteAssignments A, z ∈ odFromStage ⟨A, s⟩ₖ γ
    have hUDef : ℒₛₑₜ-predicate[V] U := by
      change ℒₛₑₜ-predicate[V] (fun z ↦ ∃ s ∈ internalFiniteAssignments A, z ∈
        odFromPairStage A γ s)
      zdef
    have hSubStage {s₁ s₂ : V} (hs₁ : s₁ ∈ internalFiniteAssignments A)
        (hs₂ : s₂ ∈ internalFiniteAssignments A) (hRan : range s₁ ⊆ range s₂) :
        odFromStage ⟨A, s₁⟩ₖ γ ⊆ odFromStage ⟨A, s₂⟩ₖ γ := by
      apply godelClosure_minimal _ (odFromStage_closed ⟨A, s₂⟩ₖ γ)
      intro Y hY
      rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
      · have hClosed := odFromStage_closed ⟨A, s₂⟩ₖ γ
        have hEmpty : (∅ : V) ∈ odFromStage ⟨A, s₂⟩ₖ γ :=
          hClosed.empty_of_nonempty ⟨⟨A, s₂⟩ₖ, self_mem_odFromStage ⟨A, s₂⟩ₖ γ⟩
        have hAssign₁ := mem_internalFiniteAssignments_iff.mp hs₁
        have hAssign₁Ran : IsInternalAssignment (range s₁) (domain s₁) s₁ :=
          ⟨hAssign₁.1, mem_function_range_of_mem_function hAssign₁.2⟩
        have hs₁Mem : s₁ ∈ odFromStage ⟨A, s₂⟩ₖ γ :=
          hClosed.assignment_mem hEmpty hAssign₁Ran
            (subset_trans hRan (range_subset_odFromStage_kpair hs₂ γ))
        exact hClosed.kpair (odFromStage_kpair_contains_fst A s₂ γ) hs₁Mem
      · exact cumulativeHierarchy_mem_odFromStage ⟨A, s₂⟩ₖ hβγ
    have hUClosed : IsClosedUnderGodelOperations U := by
      have hBin (i : Fin 5) {x y : V} (hx : U x) (hy : U y) : U (godelBinaryOperation i x y) := by
        obtain ⟨s₁, hs₁, hx₁⟩ := hx
        obtain ⟨s₂, hs₂, hy₂⟩ := hy
        have hFin₁ : IsFinite (range s₁) := (mem_internalFiniteAssignments_iff.mp hs₁).finite_range
        have hFin₂ : IsFinite (range s₂) := (mem_internalFiniteAssignments_iff.mp hs₂).finite_range
        have hSubA : range s₁ ∪ range s₂ ⊆ A := by
          intro z hz
          rcases mem_union_iff.mp hz with h1 | h2
          · exact range_subset_of_mem_function (mem_internalFiniteAssignments_iff.mp hs₁).2 z h1
          · exact range_subset_of_mem_function (mem_internalFiniteAssignments_iff.mp hs₂).2 z h2
        obtain ⟨s, hs, hsRan⟩ := exists_internalFiniteAssignment_range_eq hSubA (hFin₁.union hFin₂)
        refine ⟨s, hs, (odFromStage_closed ⟨A, s⟩ₖ γ).binaryOperation i ?_ ?_⟩
        · exact hSubStage hs₁ hs (hsRan.symm ▸ subset_union_left _ _) x hx₁
        · exact hSubStage hs₂ hs (hsRan.symm ▸ subset_union_right _ _) y hy₂
      have hUn (i : Fin 5) {x : V} (hx : U x) : U (godelUnaryOperation i x) := by
        obtain ⟨s, hs, hx⟩ := hx
        exact ⟨s, hs, (odFromStage_closed ⟨A, s⟩ₖ γ).unaryOperation i hx⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b ha hb; exact hBin 0 ha hb
      · intro a b ha hb; exact hBin 1 ha hb
      · intro a b ha hb; exact hBin 2 ha hb
      · intro a b ha hb; exact hBin 3 ha hb
      · intro a b ha hb; exact hBin 4 ha hb
      · intro a ha; exact hUn 0 ha
      · intro a ha; exact hUn 1 ha
      · intro a ha; exact hUn 2 ha
      · intro a ha; exact hUn 3 ha
      · intro a ha; exact hUn 4 ha
    apply godelClosure_mem_definableClosedClass hUDef hUClosed _ X hX
    intro g hg
    rcases mem_cumulativeStagesWithElements.mp hg with ⟨β, hβγ, rfl⟩ | hEqA | hgA
    · exact ⟨∅, empty_mem_internalFiniteAssignments A,
        cumulativeHierarchy_mem_odFromStage ⟨A, (∅ : V)⟩ₖ hβγ⟩
    · rw [hEqA]
      exact ⟨∅, empty_mem_internalFiniteAssignments A,
        odFromStage_kpair_contains_fst A (∅ : V) γ⟩
    · refine ⟨{(⟨(0 : V), g⟩ₖ : V)}, singleton_assignment_mem_internalFiniteAssignments hgA, ?_⟩
      apply range_subset_odFromStage_kpair (singleton_assignment_mem_internalFiniteAssignments
        hgA) γ
      exact mem_range_iff.mpr ⟨(0 : V), mem_singleton_iff.mpr rfl⟩
  · rintro ⟨s, hs, hXs⟩
    exact odFromStage_kpair_subset_odOverStage hs γ X hXs

/-- **Finite-subset support of `odOverStage A γ`**: a set belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` if and only if it belongs to
`godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ F)` for some internally finite subset `F ⊆ A`. -/
theorem mem_odOverStage_iff_exists_finite_subset {A γ X : V} :
    X ∈ odOverStage A γ ↔
      ∃ F : V, F ⊆ A ∧ IsFinite F ∧
        X ∈ godelClosure (cumulativeStagesWithParam A γ ∪ F) := by
  constructor
  · intro hX
    obtain ⟨s, hs, hXs⟩ := mem_odOverStage_iff_exists_internalFiniteAssignment.mp hX
    have hAssign := mem_internalFiniteAssignments_iff.mp hs
    refine ⟨range s, range_subset_of_mem_function hAssign.2, hAssign.finite_range, ?_⟩
    have hSub : odFromStage ⟨A, s⟩ₖ γ ⊆ godelClosure (cumulativeStagesWithParam A γ ∪ range s) := by
      apply godelClosure_minimal _ (godelClosure_closed _)
      intro Y hY
      have hClosed := godelClosure_closed (cumulativeStagesWithParam A γ ∪ range s)
      have hAMem : A ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
        subset_godelClosure _ _ (mem_union_iff.mpr (Or.inl (self_mem_cumulativeStagesWithParam A
          γ)))
      have hEmpty : (∅ : V) ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
        hClosed.empty_of_nonempty ⟨A, hAMem⟩
      rcases mem_cumulativeStagesWithParam.mp hY with rfl | ⟨β, hβγ, rfl⟩
      · have hAssignRan : IsInternalAssignment (range s) (domain s) s :=
          ⟨hAssign.1, mem_function_range_of_mem_function hAssign.2⟩
        have hsMem : s ∈ godelClosure (cumulativeStagesWithParam A γ ∪ range s) :=
          hClosed.assignment_mem hEmpty hAssignRan
            (subset_trans (subset_union_right _ _) (subset_godelClosure _))
        exact hClosed.kpair hAMem hsMem
      · exact subset_godelClosure _ _ (mem_union_iff.mpr
          (Or.inl (cumulativeStagesBelow_subset_withParam A γ _
            (mem_cumulativeStagesBelow.mpr ⟨β, hβγ, rfl⟩))))
    exact hSub X hXs
  · rintro ⟨F, hFA, _, hXF⟩
    refine godelClosure_mono ?_ X hXF
    intro Y hY
    rcases mem_union_iff.mp hY with hParam | hMemF
    · exact mem_union_iff.mpr (Or.inl hParam)
    · exact mem_union_iff.mpr (Or.inr (hFA Y hMemF))

/-! ### The Internal Class `OD(A)` (`IsOrdinalDefinableOver A`) -/

/-- Internal definition of the class `OD(A)`: sets belonging to the Gödel-operation closure
`odOverStage A γ = godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` for some ordinal `γ`. -/
def IsOrdinalDefinableOver (A x : V) : Prop :=
  ∃ γ : V, IsOrdinal γ ∧ x ∈ odOverStage A γ

instance IsOrdinalDefinableOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsOrdinalDefinableOver A) := by
  unfold IsOrdinalDefinableOver
  zdef

theorem isOrdinalDefinableOver_iff_exists_odFrom_kpair {A X : V} :
    IsOrdinalDefinableOver A X ↔
      ∃ s ∈ internalFiniteAssignments A, IsOrdinalDefinableFrom ⟨A, s⟩ₖ X := by
  constructor
  · rintro ⟨γ, hγ, hX⟩
    obtain ⟨s, hs, hXs⟩ := mem_odOverStage_iff_exists_internalFiniteAssignment.mp hX
    exact ⟨s, hs, γ, hγ, hXs⟩
  · rintro ⟨s, hs, γ, hγ, hXs⟩
    exact ⟨γ, hγ, odFromStage_kpair_subset_odOverStage hs γ X hXs⟩

theorem isOrdinalDefinableOver_self (A : V) : IsOrdinalDefinableOver A A :=
  ⟨0, IsOrdinal.zero, self_mem_odOverStage A 0⟩

theorem isOrdinalDefinableOver_of_mem {A a : V} (ha : a ∈ A) : IsOrdinalDefinableOver A a :=
  ⟨0, IsOrdinal.zero, mem_odOverStage_of_mem ha 0⟩

theorem isOrdinalDefinableOver_of_isOrdinalDefinableFrom {A x : V}
    (hx : IsOrdinalDefinableFrom A x) : IsOrdinalDefinableOver A x := by
  obtain ⟨γ, hγ, hxγ⟩ := hx
  exact ⟨γ, hγ, odFromStage_subset_odOverStage A γ x hxγ⟩

theorem isOrdinalDefinableOver_of_isOrdinalDefinable (A : V) {x : V}
    (hx : IsOrdinalDefinable x) : IsOrdinalDefinableOver A x :=
  isOrdinalDefinableOver_of_isOrdinalDefinableFrom
    (isOrdinalDefinableFrom_of_isOrdinalDefinable A hx)

theorem isOrdinalDefinableOver_of_isOrdinal (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableOver A β :=
  isOrdinalDefinableOver_of_isOrdinalDefinable A (isOrdinalDefinable_of_isOrdinal hβ)

theorem isOrdinalDefinableOver_cumulativeHierarchy (A : V) {β : V} (hβ : IsOrdinal β) :
    IsOrdinalDefinableOver A (cumulativeHierarchy β) :=
  isOrdinalDefinableOver_of_isOrdinalDefinable A (isOrdinalDefinable_cumulativeHierarchy hβ)

theorem isOrdinalDefinableOver_of_internalFiniteAssignment {A s : V}
    (hs : s ∈ internalFiniteAssignments A) : IsOrdinalDefinableOver A s :=
  ⟨0, IsOrdinal.zero, internalFiniteAssignment_mem_odOverStage hs 0⟩

/-- `OD(A)` is closed under all ten Gödel operations. -/
theorem isOrdinalDefinableOver_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsOrdinalDefinableOver A) := by
  have hBin (i : Fin 5) {a b : V}
      (ha : IsOrdinalDefinableOver A a) (hb : IsOrdinalDefinableOver A b) :
      IsOrdinalDefinableOver A (godelBinaryOperation i a b) := by
    obtain ⟨α, hα, haα⟩ := ha
    obtain ⟨β, hβ, hbβ⟩ := hb
    let γ := ordinalMax α β
    have hγ : IsOrdinal γ := ordinalMax_isOrdinal hα hβ
    refine ⟨γ, hγ, (odOverStage_closed A γ).binaryOperation i ?_ ?_⟩
    · exact odOverStage_mono A (subset_union_left α β) a haα
    · exact odOverStage_mono A (subset_union_right α β) b hbβ
  have hUn (i : Fin 5) {a : V} (ha : IsOrdinalDefinableOver A a) :
      IsOrdinalDefinableOver A (godelUnaryOperation i a) := by
    obtain ⟨α, hα, haα⟩ := ha
    exact ⟨α, hα, (odOverStage_closed A α).unaryOperation i haα⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; exact hBin 0 ha hb
  · intro a b ha hb; exact hBin 1 ha hb
  · intro a b ha hb; exact hBin 2 ha hb
  · intro a b ha hb; exact hBin 3 ha hb
  · intro a b ha hb; exact hBin 4 ha hb
  · intro a ha; exact hUn 0 ha
  · intro a ha; exact hUn 1 ha
  · intro a ha; exact hUn 2 ha
  · intro a ha; exact hUn 3 ha
  · intro a ha; exact hUn 4 ha

/-! ### Explicit Parameter-Free First-Order Formulas (`Semisentence ℒₛₑₜ`) for `OD(A)` -/

private instance godelClosure.definedOver :
    ℒₛₑₜ-function₁[V] godelClosure via godelClosureFormula :=
  ⟨fun v ↦ eval_godelClosureFormula v Empty.elim⟩

def IsCumulativeStagesWithElements (S A γ : V) : Prop :=
  IsOrdinal γ ∧ S = cumulativeStagesWithElements A γ

def IsCumulativeStagesWithElements.dfn : Semisentence ℒₛₑₜ 3 := f“S A γ.
  !IsOrdinal.dfn γ ∧ ∃ B, !IsCumulativeStagesWithParam.dfn B A γ ∧
    ∀ Y, Y ∈ S ↔ Y ∈ B ∨ Y ∈ A”

instance IsCumulativeStagesWithElements.defined :
    ℒₛₑₜ-relation₃[V] IsCumulativeStagesWithElements via IsCumulativeStagesWithElements.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsCumulativeStagesWithElements.dfn ↔
      IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesWithParam B (v 1) (v 2) ∧
        ∀ Y : V, Y ∈ v 0 ↔ Y ∈ B ∨ Y ∈ v 1 := by
    simp [IsCumulativeStagesWithElements.dfn]
  rw [hRaw]
  change (IsOrdinal (v 2) ∧ ∃ B : V, IsCumulativeStagesWithParam B (v 1) (v 2) ∧
      ∀ Y : V, Y ∈ v 0 ↔ Y ∈ B ∨ Y ∈ v 1) ↔
    IsOrdinal (v 2) ∧ v 0 = cumulativeStagesWithElements (v 1) (v 2)
  refine and_congr_right fun hγ ↦ ?_
  constructor
  · rintro ⟨B, ⟨_, rfl⟩, hMem⟩
    apply mem_ext; intro Y
    rw [hMem Y, cumulativeStagesWithElements, mem_union_iff]
  · intro hEq
    refine ⟨cumulativeStagesWithParam (v 1) (v 2), ⟨hγ, rfl⟩, fun Y ↦ ?_⟩
    rw [hEq, cumulativeStagesWithElements, mem_union_iff]

def IsODOverStage (M A γ : V) : Prop :=
  IsOrdinal γ ∧ M = odOverStage A γ

def IsODOverStage.dfn : Semisentence ℒₛₑₜ 3 := f“M A γ.
  !IsOrdinal.dfn γ ∧ ∃ S, !IsCumulativeStagesWithElements.dfn S A γ ∧ !godelClosureFormula M S”

instance IsODOverStage.defined :
    ℒₛₑₜ-relation₃[V] IsODOverStage via IsODOverStage.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsODOverStage.dfn, IsODOverStage, IsCumulativeStagesWithElements, odOverStage]

def IsOrdinalDefinableOver.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  ∃ γ, ∃ M, !IsODOverStage.dfn M A γ ∧ x ∈ M”

instance IsOrdinalDefinableOver.defined :
    ℒₛₑₜ-relation[V] IsOrdinalDefinableOver via IsOrdinalDefinableOver.dfn := by
  refine ⟨fun v ↦ ?_⟩
  simp [IsOrdinalDefinableOver.dfn, IsOrdinalDefinableOver, IsODOverStage]

/-- The single parameter-free formula `x ∈ Z` where `Z` is the unique set in `OD_{⟨A, s⟩ₖ}`
with canonical ordinal index `ξ`. -/
def odOverMemberByOrdinal.dfn : Semisentence ℒₛₑₜ 4 := f“x A s ξ.
  !odFromMemberByOrdinal.dfn x (!kpair.dfn A s) ξ”

theorem eval_odOverMemberByOrdinal (x A s ξ : V) :
    (V ⊧/![x, A, s, ξ] odOverMemberByOrdinal.dfn) ↔
      ∃ Z : V, IsODFromOrdinalIndex ξ ⟨A, s⟩ₖ Z ∧ x ∈ Z := by
  simp [odOverMemberByOrdinal.dfn, odFromMemberByOrdinal.dfn]

/-! ### External Definability from Ordinals, `A`, and a Finite Sequence of Elements of `A` -/

/-- A set `X` is externally ordinal-definable over `A` if there exists a parameter-free
first-order formula `φ(x, A, s, α₁, …, αₖ)`, an internal finite sequence
`s ∈ internalFiniteAssignments A` of elements of `A`, and ordinals `α₁, …, αₖ` such that
`∀ x, x ∈ X ↔ V ⊧ φ(x, A, s, α₁, …, αₖ)`. -/
def IsExternallyOrdinalDefinableOver (A X : V) : Prop :=
  ∃ (k : ℕ) (φ : Semisentence ℒₛₑₜ (k + 3)) (s : V) (α : Fin k → V),
    s ∈ internalFiniteAssignments A ∧
    (∀ i, IsOrdinal (α i)) ∧
    ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> s :> α) φ

/-- Every element of `OD(A)` is externally definable from `A`, a supporting finite sequence
`s ∈ internalFiniteAssignments A`, and a single ordinal (`odFromOrdinalIndex ⟨A, s⟩ₖ X`) via
the fixed parameter-free formula `odOverMemberByOrdinal.dfn`. -/
theorem IsOrdinalDefinableOver.externallyOrdinalDefinableOver {A X : V}
    (hX : IsOrdinalDefinableOver A X) : IsExternallyOrdinalDefinableOver A X := by
  obtain ⟨s, hs, hXFrom⟩ := isOrdinalDefinableOver_iff_exists_odFrom_kpair.mp hX
  refine ⟨1, odOverMemberByOrdinal.dfn, s, ![odFromOrdinalIndex ⟨A, s⟩ₖ X], hs,
    Fin.cases (odFromOrdinalIndex_isOrdinal hXFrom) (fun i ↦ Fin.elim0 i), ?_⟩
  intro x
  have hVec : (x :> A :> s :> ![odFromOrdinalIndex ⟨A, s⟩ₖ X]) =
      ![x, A, s, odFromOrdinalIndex ⟨A, s⟩ₖ X] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k =>
        cases k using Fin.cases with
        | zero => rfl
        | succ m =>
          cases m using Fin.cases with
          | zero => rfl
          | succ n => exact Fin.elim0 n
  rw [hVec, eval_odOverMemberByOrdinal]
  constructor
  · intro hxX
    exact ⟨X, ⟨hXFrom, rfl⟩, hxX⟩
  · rintro ⟨Z, ⟨hZ, hIdx⟩, hxZ⟩
    have hEq : Z = X := odFromOrdinalIndex_injective hZ hXFrom hIdx.symm
    exact hEq ▸ hxZ

/-- Every set externally definable from ordinals, `A`, and a finite sequence
`s ∈ internalFiniteAssignments A` belongs to `odOverStage A (succ δ)` for a reflecting
cumulative stage `V_δ` capturing `X`, `A`, `s`, and all ordinal parameters. -/
theorem IsExternallyOrdinalDefinableOver.ordinalDefinableOver {A X : V}
    (hX : IsExternallyOrdinalDefinableOver A X) : IsOrdinalDefinableOver A X := by
  obtain ⟨k, φ, s, α, hs, hα, hDef⟩ := hX
  have hBoundOrd : ∀ (m : ℕ) (β : Fin m → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro m β hβ
    induction m with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  obtain ⟨γ₀, hγ₀, hαSub⟩ := hBoundOrd k α hα
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₂ := ordinalMax β₁ (rank s)
  have hβ₂ : IsOrdinal β₂ := ordinalMax_isOrdinal hβ₁ (rank_isOrdinal s)
  let β₀ := ordinalMax β₂ γ₀
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₂ hγ₀
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hLtOfSub {θ : V} (hθ : IsOrdinal θ) (hSub : θ ⊆ β₀) : θ ∈ δ := by
    let := hθ
    let := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ θ hLt
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans
        (subset_trans (subset_trans (subset_union_left (rank X) (rank A))
          (subset_union_left β₁ (rank s))) (subset_union_left β₂ γ₀))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal A)
      (subset_trans (subset_trans (subset_union_right (rank X) (rank A))
        (subset_union_left β₁ (rank s))) (subset_union_left β₂ γ₀))
  have hsMemVδ : s ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal s)
      (subset_trans (subset_union_right β₁ (rank s)) (subset_union_left β₂ γ₀))
  have hαMemδ (i : Fin k) : α i ∈ δ :=
    hLtOfSub (hα i) (subset_trans (hαSub i) (subset_union_right β₂ γ₀))
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hParamsOD : ∀ i : Fin (k + 2), (A :> s :> α) i ∈ odOverStage A (succ δ) :=
    Fin.cases (self_mem_odOverStage A (succ δ))
      (Fin.cases (internalFiniteAssignment_mem_odOverStage hs (succ δ))
        (fun i ↦ ordinal_mem_odOverStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i)))))
  obtain ⟨B, hBMem, hBSpec⟩ := (odOverStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odOverStage A (mem_succ_self δ)) (A :> s :> α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> s :> α)
        (Fin.cases hxV (Fin.cases hAMemVδ (Fin.cases hsMemVδ hαMemVδ)))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> s :> α)
        (Fin.cases hxV (Fin.cases hAMemVδ (Fin.cases hsMemVδ hαMemVδ)))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

/-- **Myhill–Scott Theorem for `OD(A)`:** A set belongs to the Gödel-operation closure of
`{V_β | β ∈ γ} ∪ {A} ∪ A` for some ordinal `γ` if and only if it is definable by a first-order
formula from ordinals, `A`, and an internal finite sequence of elements of `A`. -/
theorem isOrdinalDefinableOver_iff_externallyOrdinalDefinableOver (A X : V) :
    IsOrdinalDefinableOver A X ↔ IsExternallyOrdinalDefinableOver A X :=
  ⟨IsOrdinalDefinableOver.externallyOrdinalDefinableOver,
   IsExternallyOrdinalDefinableOver.ordinalDefinableOver⟩

/-- Convenience criterion: any set whose membership is defined by a parameter-free ternary
formula `φ(x, A, α)` at parameter `A` and ordinal `α` belongs to `OD(A)`. -/
theorem isOrdinalDefinableOver_of_defined_with_param_ordinal {A X α : V} (hα : IsOrdinal α)
    (φ : Semisentence ℒₛₑₜ 3) (hSpec : ∀ x : V, x ∈ X ↔ V ⊧/![x, A, α] φ) :
    IsOrdinalDefinableOver A X :=
  isOrdinalDefinableOver_of_isOrdinalDefinableFrom
    (isOrdinalDefinableFrom_of_defined_with_param_ordinal hα φ hSpec)

/-- Any set definable by a parameter-free formula from `A`, any external finite tuple
`a₁, …, aₘ ∈ A`, and ordinals `α₁, …, αₖ` belongs to `OD(A)`. -/
theorem isOrdinalDefinableOver_of_external_tuple {A X : V} {m k : ℕ}
    (φ : Semisentence ℒₛₑₜ (k + m + 2))
    (a : Fin m → V) (ha : ∀ j, a j ∈ A)
    (α : Fin k → V) (hα : ∀ i, IsOrdinal (α i))
    (hDef : ∀ x : V, x ∈ X ↔ V ⊧/(x :> A :> Matrix.appendr a α) φ) :
    IsOrdinalDefinableOver A X := by
  have hBoundOrd : ∀ (n : ℕ) (β : Fin n → V), (∀ i, IsOrdinal (β i)) →
      ∃ γ : V, IsOrdinal γ ∧ ∀ i, β i ⊆ γ := by
    intro n β hβ
    induction n with
    | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
    | succ n ih =>
      obtain ⟨γ, hγ, hTail⟩ := ih (fun i ↦ β i.succ) (fun i ↦ hβ i.succ)
      have hMax := ordinalMax_isOrdinal (hβ 0) hγ
      refine ⟨ordinalMax (β 0) γ, hMax, fun i ↦ ?_⟩
      exact Fin.cases (subset_union_left (β 0) γ)
        (fun j ↦ subset_trans (hTail j) (subset_union_right (β 0) γ)) i
  have hAppendProp : ∀ {P : V → Prop} {n : ℕ} (u : Fin n → V) (w : Fin k → V),
      (∀ j, P (u j)) → (∀ i, P (w i)) → ∀ i : Fin (k + n), P (Matrix.appendr u w i) := by
    intro P n u w hu hw
    induction n with
    | zero =>
      intro i
      simpa only [Matrix.empty_eq, Matrix.appendr_nil] using hw i
    | succ n ih =>
      intro i
      rw [show u = u 0 :> (fun j ↦ u j.succ) from (Matrix.cons_head_tail u).symm,
        Matrix.appendr_cons]
      exact Fin.cases (hu 0) (fun j ↦ ih (fun r ↦ u r.succ) (fun r ↦ hu r.succ) j) i
  obtain ⟨γ₁, hγ₁, haSub⟩ := hBoundOrd m (fun j ↦ rank (a j)) (fun j ↦ rank_isOrdinal (a j))
  obtain ⟨γ₂, hγ₂, hαSub⟩ := hBoundOrd k α hα
  let β₁ := ordinalMax (rank X) (rank A)
  have hβ₁ : IsOrdinal β₁ := ordinalMax_isOrdinal (rank_isOrdinal X) (rank_isOrdinal A)
  let β₂ := ordinalMax γ₁ γ₂
  have hβ₂ : IsOrdinal β₂ := ordinalMax_isOrdinal hγ₁ hγ₂
  let β₀ := ordinalMax β₁ β₂
  have hβ₀ : IsOrdinal β₀ := ordinalMax_isOrdinal hβ₁ hβ₂
  obtain ⟨δ, hδ, hβ₀δ, _, hReflect⟩ :=
    exists_cumulativeHierarchy_reflecting_formula_limit φ (∅ : V) hβ₀
  have hLtOfSub {θ : V} (hθ : IsOrdinal θ) (hSub : θ ⊆ β₀) : θ ∈ δ := by
    let := hθ
    let := hβ₀
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hLt
    · exact hEq ▸ hβ₀δ
    · exact hδ.1.transitive β₀ hβ₀δ θ hLt
  have hXSubδ : X ⊆ cumulativeHierarchy δ := by
    have hRankδ : rank X ⊆ δ :=
      subset_trans (subset_trans (subset_union_left (rank X) (rank A)) (subset_union_left β₁ β₂))
        (hδ.1.transitive β₀ hβ₀δ)
    exact (subset_cumulativeHierarchy_iff_rank_le hδ.1).mpr hRankδ
  have hAMemVδ : A ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal A)
      (subset_trans (subset_union_right (rank X) (rank A)) (subset_union_left β₁ β₂))
  have haMemVδ (j : Fin m) : a j ∈ cumulativeHierarchy δ := by
    apply (mem_cumulativeHierarchy_iff_rank_lt hδ.1).mpr
    exact hLtOfSub (rank_isOrdinal (a j))
      (subset_trans (subset_trans (haSub j) (subset_union_left γ₁ γ₂)) (subset_union_right β₁ β₂))
  have hαMemδ (i : Fin k) : α i ∈ δ :=
    hLtOfSub (hα i)
      (subset_trans (subset_trans (hαSub i) (subset_union_right γ₁ γ₂)) (subset_union_right β₁ β₂))
  have hαMemVδ (i : Fin k) : α i ∈ cumulativeHierarchy δ :=
    ordinal_subset_cumulativeHierarchy hδ.1 (α i) (hαMemδ i)
  have hTupleVδ : ∀ i : Fin (k + m), Matrix.appendr a α i ∈ cumulativeHierarchy δ :=
    hAppendProp a α haMemVδ hαMemVδ
  have hTupleOD : ∀ i : Fin (k + m), Matrix.appendr a α i ∈ odOverStage A (succ δ) :=
    hAppendProp a α (fun j ↦ mem_odOverStage_of_mem (ha j) (succ δ))
      (fun i ↦ ordinal_mem_odOverStage A (hα i) (mem_succ_iff.mpr (Or.inr (hαMemδ i))))
  have hParamsOD : ∀ i : Fin (k + m + 1), (A :> Matrix.appendr a α) i ∈ odOverStage A (succ δ) :=
    Fin.cases (self_mem_odOverStage A (succ δ)) hTupleOD
  obtain ⟨B, hBMem, hBSpec⟩ := (odOverStage_closed A (succ δ)).exists_setFormula_separation φ
    (cumulativeHierarchy_mem_odOverStage A (mem_succ_self δ)) (A :> Matrix.appendr a α) hParamsOD
  have hBEq : B = X := by
    apply mem_ext
    intro x
    rw [hBSpec x]
    constructor
    · rintro ⟨hxV, hxEval⟩
      have hRef := hReflect (x :> A :> Matrix.appendr a α)
        (Fin.cases hxV (Fin.cases hAMemVδ hTupleVδ))
      exact (hDef x).mpr (hRef.mp hxEval)
    · intro hxX
      have hxV : x ∈ cumulativeHierarchy δ := hXSubδ x hxX
      have hRef := hReflect (x :> A :> Matrix.appendr a α)
        (Fin.cases hxV (Fin.cases hAMemVδ hTupleVδ))
      exact ⟨hxV, hRef.mpr ((hDef x).mp hxX)⟩
  exact ⟨succ δ, hδ.1.succ, hBEq ▸ hBMem⟩

end
end FFL.FirstOrder.SetTheory
