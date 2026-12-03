module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Constructible.ConstructibleOver
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Constructible.OrdinalDefinable
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet

/-!
# Hereditarily Ordinal Definable Sets HOD and ZFC/ZF Satisfaction

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### HereditarilyOrdinalDefinable -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Hereditarily Ordinal Definable Sets (`HOD`)

We define the class `HOD` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD`, and establish:
1. `HOD` is a transitive class containing all ordinals (`hodClass_isTransitive`,
   `isHereditarilyOrdinalDefinable_of_isOrdinal`).
2. `HOD` is closed under all ten Gödel operations (`hod_isClosedUnderGodelOperations`).
3. For every ordinal `α`, the stage `hodStage α = V_α ∩ HOD` is defined by a parameter-free
   formula with ordinal parameter `α`, hence `hodStage α ∈ OD` and `hodStage α ∈ HOD`
   (`hodStage_mem_hod`), giving almost-universality (`hod_almostUniversal`) and a
   continuous transitive chain covering `HOD` (`hodStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Parameter-Free Definition of `transitiveClosure` -/

def transitiveClosure.dfn : Semisentence ℒₛₑₜ 2 := f“T X.
  !IsTransitive.dfn T ∧ (∀ z ∈ X, z ∈ T) ∧
    ∀ S, (!IsTransitive.dfn S ∧ ∀ z ∈ X, z ∈ S) → ∀ w ∈ T, w ∈ S”

instance transitiveClosure.defined :
    ℒₛₑₜ-function₁[V] transitiveClosure via transitiveClosure.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v transitiveClosure.dfn ↔
      IsTransitive (v 0) ∧ (v 1 ⊆ v 0) ∧ ∀ S : V, IsTransitive S ∧ (v 1 ⊆ S) → v 0 ⊆ S := by
    simp [transitiveClosure.dfn, subset_def]
  rw [hRaw]
  change (IsTransitive (v 0) ∧ (v 1 ⊆ v 0) ∧ ∀ S : V, IsTransitive S ∧ (v 1 ⊆ S) → v 0 ⊆ S) ↔
    v 0 = transitiveClosure (v 1)
  constructor
  · rintro ⟨hT, hSub, hMin⟩
    exact subset_antisymm
      (hMin (transitiveClosure (v 1)) ⟨transitiveClosure.isTransitive _,
        subset_transitiveClosure _⟩)
      (transitiveClosure_minimal hT hSub)
  · intro hEq
    rw [hEq]
    exact ⟨transitiveClosure.isTransitive _, subset_transitiveClosure _,
      fun _ ⟨hS, hSub⟩ ↦ transitiveClosure_minimal hS hSub⟩

/-! ### The Class `HOD` (`IsHereditarilyOrdinalDefinable`) -/

/-- A set `x` is hereditarily ordinal-definable if every element of `TC({x}) = {x} ∪ TC(x)`
belongs to `OD`. -/
def IsHereditarilyOrdinalDefinable (x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinable y

theorem isHereditarilyOrdinalDefinable_iff_tc {x : V} :
    IsHereditarilyOrdinalDefinable x ↔
      IsOrdinalDefinable x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinable y := by
  simp only [IsHereditarilyOrdinalDefinable, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinable.dfn : Semisentence ℒₛₑₜ 1 := f“x.
  !IsOrdinalDefinable.dfn x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinable.dfn y”

instance IsHereditarilyOrdinalDefinable.defined :
    ℒₛₑₜ-predicate[V] IsHereditarilyOrdinalDefinable via IsHereditarilyOrdinalDefinable.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsHereditarilyOrdinalDefinable.dfn ↔
      IsOrdinalDefinable (v 0) ∧
        ∀ T : V, T = transitiveClosure (v 0) → ∀ y ∈ T, IsOrdinalDefinable y := by
    simp [IsHereditarilyOrdinalDefinable.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinable_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 0)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinable.definable :
    ℒₛₑₜ-predicate[V] IsHereditarilyOrdinalDefinable :=
  IsHereditarilyOrdinalDefinable.defined.to_definable

def hodClass : Set V := {x | IsHereditarilyOrdinalDefinable x}

/-- The induced membership structure on `HOD`. -/
abbrev HereditarilyOrdinalDefinable (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] := {x : V // IsHereditarilyOrdinalDefinable x}

instance hodSetStructure : SetStructure (HereditarilyOrdinalDefinable V) :=
  submodel (hodClass (V := V))

@[simp] theorem hod_mem_iff {x y : HereditarilyOrdinalDefinable V} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinable.ordinalDefinable {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsOrdinalDefinable x :=
  (isHereditarilyOrdinalDefinable_iff_tc.mp hx).1

/-- `HOD` is a transitive class. -/
theorem hodClass_isTransitive :
    IsTransitiveClass (IsHereditarilyOrdinalDefinable (V := V)) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinable.mem {x y : V}
    (hx : IsHereditarilyOrdinalDefinable x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinable y :=
  hodClass_isTransitive x hx y hy

/-- An `OD` set all of whose members lie in `HOD` itself lies in `HOD`. -/
theorem isHereditarilyOrdinalDefinable_of_od_of_subset {X : V}
    (hOD : IsOrdinalDefinable X) (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinable y) :
    IsHereditarilyOrdinalDefinable X := by
  apply isHereditarilyOrdinalDefinable_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinable y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinable y) (by zdef)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact hSub y hy
    · intro n hn ih y hy
      rw [unionIterate_succ X hn] at hy
      obtain ⟨w, hwn, hyw⟩ := mem_sUnion_iff.mp hy
      exact (ih w hwn).mem hyw
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_transitiveClosure.mp hy
  exact (hIter n hn y hyn).ordinalDefinable

theorem isHereditarilyOrdinalDefinable_iff_members {x : V} :
    IsHereditarilyOrdinalDefinable x ↔
      IsOrdinalDefinable x ∧ ∀ y ∈ x, IsHereditarilyOrdinalDefinable y :=
  ⟨fun hx ↦ ⟨hx.ordinalDefinable, fun _ hy ↦ hx.mem hy⟩,
   fun ⟨hOD, hSub⟩ ↦ isHereditarilyOrdinalDefinable_of_od_of_subset hOD hSub⟩

/-- Every ordinal belongs to `HOD`. -/
theorem isHereditarilyOrdinalDefinable_of_isOrdinal {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable α := by
  apply isHereditarilyOrdinalDefinable_iff_tc.mpr
  refine ⟨isOrdinalDefinable_of_isOrdinal hα, ?_⟩
  rw [transitiveClosure_eq_self hα.toIsTransitive]
  intro β hβα
  exact isOrdinalDefinable_of_isOrdinal (hα.of_mem hβα)

@[simp] theorem isHereditarilyOrdinalDefinable_empty :
    IsHereditarilyOrdinalDefinable (∅ : V) :=
  isHereditarilyOrdinalDefinable_of_isOrdinal (by simpa only [zero_def] using (IsOrdinal.zero (V
    := V)))

instance hodNonempty : Nonempty (HereditarilyOrdinalDefinable V) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinable_empty⟩⟩

theorem isHereditarilyOrdinalDefinable_omega :
    IsHereditarilyOrdinalDefinable (ω : V) :=
  isHereditarilyOrdinalDefinable_of_isOrdinal inferInstance

/-! ### Closure of `HOD` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinable.doubleton {a b : V}
    (ha : IsHereditarilyOrdinalDefinable a) (hb : IsHereditarilyOrdinalDefinable b) :
    IsHereditarilyOrdinalDefinable (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinable_of_od_of_subset
    (isOrdinalDefinable_isClosedUnderGodelOperations.doubleton ha.ordinalDefinable
      hb.ordinalDefinable)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinable.singleton {a : V}
    (ha : IsHereditarilyOrdinalDefinable a) :
    IsHereditarilyOrdinalDefinable ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinable.kpair {a b : V}
    (ha : IsHereditarilyOrdinalDefinable a) (hb : IsHereditarilyOrdinalDefinable b) :
    IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinable.of_kpair_left {a b : V}
    (h : IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinable a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinable.of_kpair_right {a b : V}
    (h : IsHereditarilyOrdinalDefinable (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinable b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD` is closed under all ten Gödel operations. -/
theorem hod_isClosedUnderGodelOperations :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinable (V := V)) := by
  have hOD := isOrdinalDefinable_isClosedUnderGodelOperations (V := V)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.prod ha.ordinalDefinable hb.ordinalDefinable)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinable hb.ordinalDefinable)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.diff ha.ordinalDefinable hb.ordinalDefinable)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinable_of_od_of_subset
      (hOD.inter ha.ordinalDefinable hb.ordinalDefinable)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.sUnion ha.ordinalDefinable)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.domain ha.ordinalDefinable)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.inverse ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.tripleCycle ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinable_of_od_of_subset (hOD.tripleSwap ha.ordinalDefinable)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD`. -/
noncomputable def hodStage (α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinable x}

instance hodStage.definable : ℒₛₑₜ-function₁[V] hodStage := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinable x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = hodStage (v 1) ↔ _
  simp only [mem_ext_iff, hodStage, mem_sep_iff]

@[simp] theorem mem_hodStage {α x : V} :
    x ∈ hodStage α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinable x :=
  mem_sep_iff

/-- Parameter-free binary formula expressing `x ∈ V_α ∩ HOD` at ordinal `α`:
`x ∈ V_α` and every element of `TC({x})` belongs to `godelClosure {V_β | β ∈ γ}` for some
ordinal `γ`. -/
def hodStageMem.dfn : Semisentence ℒₛₑₜ 2 := f“x α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧ !IsHereditarilyOrdinalDefinable.dfn x”

theorem eval_hodStageMem {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, α] hodStageMem.dfn) ↔ x ∈ hodStage α := by
  have hRaw : (V ⊧/![x, α] hodStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinable x := by
    simp [hodStageMem.dfn]
  rw [hRaw, mem_hodStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD ∈ OD` (defined with the single ordinal parameter `α`). -/
theorem hodStage_isOrdinalDefinable {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinable (hodStage α) :=
  isOrdinalDefinable_of_defined_with_ordinal hα hodStageMem.dfn
    (fun x ↦ (eval_hodStageMem hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD ∈ HOD`. -/
theorem hodStage_mem_hod {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable (hodStage α) :=
  isHereditarilyOrdinalDefinable_of_od_of_subset (hodStage_isOrdinalDefinable hα)
    (fun _ hx ↦ (mem_hodStage.mp hx).2)

/-- **Almost-universality of `HOD`**: every set `X ⊆ HOD` is contained in a set `Y ∈ HOD`
(namely `V_{rank X} ∩ HOD`). -/
theorem hod_almostUniversal {X : V} (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinable x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ X ⊆ Y :=
  ⟨hodStage (rank X), hodStage_mem_hod (rank_isOrdinal X),
    fun x hx ↦ mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodStage_isTransitive {α : V} (hα : IsOrdinal α) : IsTransitive (hodStage α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodStage.mp hx
  exact mem_hodStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodStage_mono {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodStage α ⊆ hodStage β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodStage.mp hx
  exact mem_hodStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodStage_limit {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodStage δ ↔ ∃ β ∈ δ, x ∈ hodStage β := by
  simp only [mem_hodStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD` form a continuous transitive chain whose union is `HOD`. -/
theorem hodStage_isContinuousTransitiveChain :
    IsContinuousTransitiveChain (hodStage (V := V)) :=
  ⟨fun _ hα ↦ hodStage_isTransitive hα,
   fun _ _ hα hβ h ↦ hodStage_mono hα hβ h,
   fun _ hδ _ ↦ mem_hodStage_limit hδ⟩

theorem ordinalChainUnion_hodStage_eq :
    ordinalChainUnion (hodStage (V := V)) = IsHereditarilyOrdinalDefinable := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodStage_reflecting_formula_limit {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinable x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodStage δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinable (V := V)) (hodStage δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    hodStage_isContinuousTransitiveChain.exists_reflecting_formula_family_limit_of_subset_union
      hodStage.definable [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hod_eval_iff {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinable V) :
    ((HereditarilyOrdinalDefinable V) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodClass (V := V)) φ e

theorem hod_modelsSentence_iff (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hod_eval_iff σ ![]

end
end FFL.FirstOrder.SetTheory

/-! ### HODZFC -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### `HOD ⊧ ZFC`

We prove that in any ambient model of pure `ZF`:
1. **`HOD ⊧ ZF`**: follows directly from transitivity of `HOD`, closure of `HOD` under the
   ten Gödel operations (`hod_isClosedUnderGodelOperations`), and `V_α ∩ HOD ∈ HOD`
   (`hodStage_mem_hod`) via Lévy reflection along the continuous transitive chain
   `α ↦ V_α ∩ HOD`.
2. **`HOD ⊧ AC`**: for every ordinal `α`, restricting the canonical class injection
   `odOrdinalIndex : OD ↪ Ord` to `hodStage α = V_α ∩ HOD` produces a function
   `hodOrderInjection α` definable with the single ordinal parameter `α` whose elements
   (and hence transitive closure) lie in `HOD`; therefore `hodOrderInjection α ∈ HOD`,
   witnessing a well-ordering of every set inside `HOD`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD` -/

/-- The relative power set `℘(X) ∩ HOD`. -/
noncomputable def hodPower (X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinable (V := V)) IsHereditarilyOrdinalDefinable.definable

@[simp] theorem mem_hodPower {X Y : V} :
    Y ∈ hodPower X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinable Y := by
  simp only [hodPower, mem_sep_iff, mem_power_iff]

theorem mem_hodPower_iff_of_hod {X Y : V} (hY : IsHereditarilyOrdinalDefinable Y) :
    Y ∈ hodPower X ↔ Y ⊆ X := by
  simp only [mem_hodPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinable.hodPower {X : V}
    (hX : IsHereditarilyOrdinalDefinable X) :
    IsHereditarilyOrdinalDefinable (SetTheory.hodPower X) := by
  have hSubStage : SetTheory.hodPower X ⊆ hodStage (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodPower.mp hY
    apply mem_hodStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := hod_isClosedUnderGodelOperations.exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodStage_mem_hod (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodPower X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodPower]
    have hSubEval : Semiformula.Evalb (M := V) (Y :> ![X]) isSubsetOf ↔ Y ⊆ X := by
      have hVec : (Y :> ![X]) = ![Y, X] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
      rw [hVec]
      exact Defined.eval_iff (M := V) (φ := isSubsetOf) ![Y, X]
    rw [hSubEval]
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_hodSepBoundMap {n m : ℕ} (M : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin m → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M ((Rew.map b (id : Empty → Empty)) ▹ φ) eM Empty.elim
  have hRight : Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M φ (eM ∘ b) Empty.elim
  have hMap : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (M := {x : V // x ∈ M})
        b (id : Empty → Empty) eM Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem hodSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodSepBoundMap M φ (hodSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodStage_of_finite {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinable (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodStage α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax : IsOrdinal (succ (rank (e 0)) ∪ β) := by
      let := hα0; let := hβ; exact IsOrdinal.union
    refine ⟨succ (rank (e 0)) ∪ β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodStage_mono hα0 hMax (subset_union_left _ _) _
        (mem_hodStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodStage_mono hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hod_separation {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinable (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinable X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodStage_of_finite (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodStage_reflecting_formula_limit φ
    (hodStage α) (fun x hx ↦ (mem_hodStage.mp hx).2)
  have hXδ : X ∈ hodStage δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodStage δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := hod_isClosedUnderGodelOperations.exists_setFormula_separation
    (hodSepFormula φ) (hodStage_mem_hod hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodSepFormula_eval (hodStage δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodStage δ := (hodStage_isTransitive hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodSepFormula_eval (hodStage δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hod_replacement {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinable (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinable X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinable y ∧
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinable Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinable y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinable y ∧
    evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinable (V := V))
        IsHereditarilyOrdinalDefinable.definable φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinable (V := V))
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨B, hB⟩ := collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinable y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      obtain ⟨hMem, hRxy⟩ := mem_sep_iff.mp hxy
      obtain ⟨hx, _⟩ := kpair_mem_iff.mp hMem
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hRxy
      exact ⟨hRxy.1, x, hx, hRxy.2⟩
    · rintro ⟨hy, x, hx, hφ⟩
      obtain ⟨y', hy'B, hRy'⟩ := hB x hx
      have hyEq : y = y' := (hUnique x hx).unique ⟨hy, hφ⟩ hRy'
      subst hyEq
      refine mem_range_iff.mpr ⟨x, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy'B⟩, ?_⟩⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRy'
  obtain ⟨B, hBH, hBound⟩ := hod_almostUniversal
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hod_separation
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodClass (V := V))
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodClass (V := V))
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD ⊧ ZF` -/

theorem hod_modelsSeparation (φ : Semiproposition ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinable V
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := hod_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hod_separation
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hod_modelsZermelo : (HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := HereditarilyOrdinalDefinable V
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := hodClass (V := V))
      (fun a ha b hb ↦ hodClass_isTransitive a ha b hb) x y
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, isHereditarilyOrdinalDefinable_empty⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
    | extensionality =>
      suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
        simpa [M, models_iff] using this
      intro x y
      constructor
      · rintro rfl; exact fun _ ↦ Iff.rfl
      · intro h
        apply Subtype.ext
        exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
          ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
    | pairing =>
      suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
        simpa [M, models_iff] using this
      intro x y
      refine ⟨⟨doubleton x.val y.val, x.property.doubleton y.property⟩, ?_⟩
      intro w
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
        simpa [M, models_iff] using this
      intro x
      refine ⟨⟨⋃ˢ x.val, hod_isClosedUnderGodelOperations.sUnion x.property⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def, closedSetTermIndex] using this
      intro x
      refine ⟨⟨hodPower x.val, x.property.hodPower⟩, ?_⟩
      intro z
      exact (mem_hodPower_iff_of_hod z.property).trans (hSub z x).symm
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
      refine ⟨⟨ω, isHereditarilyOrdinalDefinable_omega⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, e.property.mem hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            rcases (hSucc ⟨z, x'.property.mem hz⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, x.property.mem hz⟩).mpr (Or.inr hz)
        change x'.val ∈ (ω : V)
        rw [hSuccVal]
        exact ω_succ_closed hx
    | foundation =>
      suffices ∀ x : M, (∃ z : M, z ∈ x) →
          ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
        simpa [M, models_iff, isNonempty_def] using this
      intro x hx
      let : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
      obtain ⟨y, hyx, hMin⟩ := foundation x.val
      exact ⟨⟨y, x.property.mem hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · rcases hSep with ⟨φ⟩
    exact hod_modelsSeparation φ

theorem hod_modelsReplacement (φ : Semiproposition ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinable V
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := hod_eval_iff (V := V) (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinable y ∧
      evalInClass (IsHereditarilyOrdinalDefinable (V := V)) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hod_replacement
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- **`HOD ⊧ ZF`**: in ambient pure `ZF`, the class `HOD` satisfies full `ZF`. -/
theorem hod_modelsZF : (HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with hZ | hRepl
  · exact models_theory_iff.mp (hod_modelsZermelo (V := V)) _ hZ
  · rcases hRepl with ⟨φ⟩
    exact hod_modelsReplacement φ

theorem hod_evalInClass_ZF {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinable (V := V)) ![] σ :=
  (hod_modelsSentence_iff σ).mp (models_theory_iff.mp (hod_modelsZF (V := V)) _ hσ)

/-! ### Ordinal Injection inside `HOD` and `HOD ⊧ ZFC` -/

/-- Restriction of the canonical class injection `odOrdinalIndex : OD ↪ Ord` to `V_α ∩ HOD`. -/
noncomputable def hodOrderInjection (α : V) : V :=
  classFunctionRestriction odOrdinalIndex odOrdinalIndex.definable (hodStage α)

instance hodOrderInjection.definable : ℒₛₑₜ-function₁[V] hodOrderInjection := by
  unfold hodOrderInjection
  zdef

theorem mem_hodOrderInjection {α p : V} :
    p ∈ hodOrderInjection α ↔ ∃ x ∈ hodStage α, p = ⟨x, odOrdinalIndex x⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_hodOrderInjection {α x ξ : V} :
    ⟨x, ξ⟩ₖ ∈ hodOrderInjection α ↔ x ∈ hodStage α ∧ ξ = odOrdinalIndex x :=
  kpair_mem_classFunctionRestriction

/-- Parameter-free binary formula specifying membership in `hodOrderInjection α` with the
single ordinal parameter `α`. -/
def hodOrderInjectionMem.dfn : Semisentence ℒₛₑₜ 2 := f“p α.
  ∃ x, ∃ ξ, !hodStageMem.dfn x α ∧ !IsODOrdinalIndex.dfn ξ x ∧ p = !kpair.dfn x ξ”

theorem eval_hodOrderInjectionMem {α : V} (hα : IsOrdinal α) (p : V) :
    (V ⊧/![p, α] hodOrderInjectionMem.dfn) ↔ p ∈ hodOrderInjection α := by
  have hRaw : (V ⊧/![p, α] hodOrderInjectionMem.dfn) ↔
      ∃ x ξ : V, (V ⊧/![x, α] hodStageMem.dfn) ∧ IsODOrdinalIndex ξ x ∧ p = ⟨x, ξ⟩ₖ := by
    simp [hodOrderInjectionMem.dfn]
  rw [hRaw, mem_hodOrderInjection]
  constructor
  · rintro ⟨x, ξ, hx, ⟨_, rfl⟩, rfl⟩
    exact ⟨x, (eval_hodStageMem hα x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxH : IsHereditarilyOrdinalDefinable x := (mem_hodStage.mp hx).2
    exact ⟨x, odOrdinalIndex x, (eval_hodStageMem hα x).mpr hx, ⟨hxH.ordinalDefinable, rfl⟩, rfl⟩

/-- For every ordinal `α`, `hodOrderInjection α ∈ OD` (definable with parameter `α`). -/
theorem hodOrderInjection_isOrdinalDefinable {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinable (hodOrderInjection α) :=
  isOrdinalDefinable_of_defined_with_ordinal hα hodOrderInjectionMem.dfn
    (fun p ↦ (eval_hodOrderInjectionMem hα p).symm)

/-- For every ordinal `α`, `hodOrderInjection α ∈ HOD` (its elements are pairs `⟨x, ξ⟩ₖ`
of `HOD` sets and ordinals, so its entire transitive closure lies in `HOD`). -/
theorem hodOrderInjection_mem_hod {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinable (hodOrderInjection α) := by
  apply isHereditarilyOrdinalDefinable_of_od_of_subset (hodOrderInjection_isOrdinalDefinable hα)
  intro p hp
  obtain ⟨x, hxStage, rfl⟩ := mem_hodOrderInjection.mp hp
  have hxH : IsHereditarilyOrdinalDefinable x := (mem_hodStage.mp hxStage).2
  exact hxH.kpair
    (isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal hxH.ordinalDefinable))

end

private noncomputable def hodPullbackOrder {W : Type*} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X f : W) : W :=
  {p ∈ X ×ˢ X ; ∃ a ∈ X, ∃ b ∈ X, ∃ ξ η : W,
    p = ⟨a, b⟩ₖ ∧ ⟨a, ξ⟩ₖ ∈ f ∧ ⟨b, η⟩ₖ ∈ f ∧ ξ ∈ η}

section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section HODModel
attribute [local instance] hod_modelsZermelo hod_modelsZF
local instance : Nonempty (hodClass (V := V)) := hodNonempty
local instance : (hodClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭 := hod_modelsZermelo
local instance : (hodClass (V := V))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hod_modelsZF

/-- Inside `HOD`, every set `X` admits an injection into the ordinals (`hodOrderInjection (rank X)`)
and is therefore well-orderable. -/
theorem hod_hasWellOrdering : HasWellOrdering (HereditarilyOrdinalDefinable V) := by
  intro X
  let M := HereditarilyOrdinalDefinable V
  let α : V := rank X.val
  have hα : IsOrdinal α := rank_isOrdinal X.val
  let fH : M := ⟨hodOrderInjection α, hodOrderInjection_mem_hod hα⟩
  have hKPair (a b : M) : (⟨a, b⟩ₖ : M).val = ⟨a.val, b.val⟩ₖ :=
    kpair_subtype_eq (U := hodClass (V := V)) hodClass_isTransitive a b
  let R : M := hodPullbackOrder X fH
  have hPairMem (a b : M) (ha : a ∈ X) (hb : b ∈ X) :
      ⟨a, b⟩ₖ ∈ R ↔ odOrdinalIndex a.val ∈ odOrdinalIndex b.val := by
    simp only [R, hodPullbackOrder, mem_sep_iff, kpair_mem_iff, ha, hb, true_and]
    constructor
    · rintro ⟨a', _, b', _, ξ, η, hEq, hfa, hfb, hξη⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      have h1 : ⟨a.val, ξ.val⟩ₖ ∈ hodOrderInjection α := by
        rw [← hKPair]; exact hfa
      have h2 : ⟨b.val, η.val⟩ₖ ∈ hodOrderInjection α := by
        rw [← hKPair]; exact hfb
      rw [← (kpair_mem_hodOrderInjection.mp h1).2, ← (kpair_mem_hodOrderInjection.mp h2).2]
      exact hξη
    · intro hLt
      have haStage : a.val ∈ hodStage α :=
        mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X.val a.val ha, a.property⟩
      have hbStage : b.val ∈ hodStage α :=
        mem_hodStage.mpr ⟨subset_cumulativeHierarchy_rank X.val b.val hb, b.property⟩
      let ξ : M := ⟨odOrdinalIndex a.val,
        isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal
          a.property.ordinalDefinable)⟩
      let η : M := ⟨odOrdinalIndex b.val,
        isHereditarilyOrdinalDefinable_of_isOrdinal (odOrdinalIndex_isOrdinal
          b.property.ordinalDefinable)⟩
      refine ⟨a, ha, b, hb, ξ, η, rfl, ?_, ?_, hLt⟩
      · change (⟨a, ξ⟩ₖ : M).val ∈ hodOrderInjection α
        rw [hKPair]
        exact kpair_mem_hodOrderInjection.mpr ⟨haStage, rfl⟩
      · change (⟨b, η⟩ₖ : M).val ∈ hodOrderInjection α
        rw [hKPair]
        exact kpair_mem_hodOrderInjection.mpr ⟨hbStage, rfl⟩
  refine ⟨R, ⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hxx
    exact mem_irrefl _ ((hPairMem x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPairMem x z hx hz).mpr
      ((odOrdinalIndex_isOrdinal z.property.ordinalDefinable).transitive _
        ((hPairMem y z hy hz).mp hyz) _ ((hPairMem x y hx hy).mp hxy))
  · intro x hx y hy
    rcases odLess_trichotomy x.property.ordinalDefinable y.property.ordinalDefinable with
      hLt | hEq | hGt
    · exact Or.inl ((hPairMem x y hx hy).mpr
        ((odOrdinalIndex_mem_iff x.property.ordinalDefinable y.property.ordinalDefinable).mp hLt))
    · exact Or.inr (Or.inl (Subtype.ext hEq))
    · exact Or.inr (Or.inr ((hPairMem y x hy hx).mpr
        ((odOrdinalIndex_mem_iff y.property.ordinalDefinable x.property.ordinalDefinable).mp hGt)))
  · intro A hAX hANe
    obtain ⟨a₀, ha₀⟩ := hANe.nonempty
    have hASubOD : ∀ u ∈ A.val, IsOrdinalDefinable u := fun u hu ↦
      (A.property.mem hu).ordinalDefinable
    obtain ⟨m, hmA, hMin⟩ :=
      odLess_isWellFoundedClassRelation.minimal A.val hASubOD ⟨a₀.val, ha₀⟩
    let mM : M := ⟨m, A.property.mem hmA⟩
    refine ⟨mM, hmA, fun a haA ↦ ?_⟩
    rcases odLess_trichotomy mM.property.ordinalDefinable a.property.ordinalDefinable with
      hLt | hEq | hGt
    · exact Or.inr ((hPairMem mM a (hAX mM hmA) (hAX a haA)).mpr
        ((odOrdinalIndex_mem_iff mM.property.ordinalDefinable a.property.ordinalDefinable).mp hLt))
    · exact Or.inl (Subtype.ext hEq.symm)
    · exact (hMin a.val haA hGt).elim

/-- Inside `HOD`, the Axiom of Choice holds. -/
theorem hod_hasChoice : HasChoice (HereditarilyOrdinalDefinable V) :=
  (hod_hasWellOrdering (V := V)).hasChoice

/-- **`HOD ⊧ ZFC`**: in any model of pure `ZF`, the class `HOD` satisfies full `ZFC`. -/
theorem hod_modelsZFC : (HereditarilyOrdinalDefinable V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  Semantics.ModelsSet.union_iff.mpr ⟨hod_modelsZF, models_AC_iff.mpr hod_hasChoice⟩

end HODModel

end
end FFL.FirstOrder.SetTheory

/-! ### HereditarilyOrdinalDefinableFrom -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Hereditarily Ordinal Definable Sets from a Parameter `A` (`HOD_A`)

We define the class `HOD_A` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD_A`, and establish:
1. `HOD_A` is a transitive class containing all ordinals and extending `HOD`
   (`hodFromClass_isTransitive`, `isHereditarilyOrdinalDefinableFrom_of_isOrdinal`,
   `isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable`).
2. `HOD_A` is closed under all ten Gödel operations (`hodFrom_isClosedUnderGodelOperations`).
3. For every ordinal `α`, `hodFromStage A α = V_α ∩ HOD_A` is specified by a parameter-free
   formula at `(A, α)`, hence `hodFromStage A α ∈ OD_A` and `hodFromStage A α ∈ HOD_A`
   (`hodFromStage_mem_hodFrom`), yielding almost-universality (`hodFrom_almostUniversal`) and
   a continuous transitive chain covering `HOD_A` (`hodFromStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The Class `HOD_A` (`IsHereditarilyOrdinalDefinableFrom A`) -/

/-- A set `x` is hereditarily ordinal-definable from `A` if every element of
`TC({x}) = {x} ∪ TC(x)` belongs to `OD_A`. -/
def IsHereditarilyOrdinalDefinableFrom (A x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinableFrom A y

theorem isHereditarilyOrdinalDefinableFrom_iff_tc {A x : V} :
    IsHereditarilyOrdinalDefinableFrom A x ↔
      IsOrdinalDefinableFrom A x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinableFrom A y := by
  simp only [IsHereditarilyOrdinalDefinableFrom, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinableFrom.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  !IsOrdinalDefinableFrom.dfn A x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinableFrom.dfn A y”

instance IsHereditarilyOrdinalDefinableFrom.defined :
    ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableFrom via
      IsHereditarilyOrdinalDefinableFrom.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsHereditarilyOrdinalDefinableFrom.dfn ↔
      IsOrdinalDefinableFrom (v 0) (v 1) ∧
        ∀ T : V, T = transitiveClosure (v 1) → ∀ y ∈ T, IsOrdinalDefinableFrom (v 0) y := by
    simp [IsHereditarilyOrdinalDefinableFrom.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinableFrom_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 1)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinableFrom.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsHereditarilyOrdinalDefinableFrom A) := by
  have hRel : ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableFrom :=
    IsHereditarilyOrdinalDefinableFrom.defined.to_definable
  exact Language.DefinableRel.comp (P := IsHereditarilyOrdinalDefinableFrom)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

def hodFromClass (A : V) : Set V := {x | IsHereditarilyOrdinalDefinableFrom A x}

/-- The induced membership structure on `HOD_A`. -/
abbrev HereditarilyOrdinalDefinableFrom (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (A : V) := {x : V // IsHereditarilyOrdinalDefinableFrom A x}

instance hodFromSetStructure (A : V) : SetStructure (HereditarilyOrdinalDefinableFrom V A) :=
  submodel (hodFromClass A)

@[simp] theorem hodFrom_mem_iff {A : V} {x y : HereditarilyOrdinalDefinableFrom V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinableFrom.ordinalDefinableFrom {A x : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) : IsOrdinalDefinableFrom A x :=
  (isHereditarilyOrdinalDefinableFrom_iff_tc.mp hx).1

/-- `HOD_A` is a transitive class. -/
theorem hodFromClass_isTransitive (A : V) :
    IsTransitiveClass (IsHereditarilyOrdinalDefinableFrom A) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinableFrom.mem {A x y : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinableFrom A y :=
  hodFromClass_isTransitive A x hx y hy

/-- An `OD_A` set all of whose members lie in `HOD_A` itself lies in `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_of_od_of_subset {A X : V}
    (hOD : IsOrdinalDefinableFrom A X)
    (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinableFrom A y) :
    IsHereditarilyOrdinalDefinableFrom A X := by
  apply isHereditarilyOrdinalDefinableFrom_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableFrom A y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableFrom A y)
      (by zdef)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact hSub y hy
    · intro n hn ih y hy
      rw [unionIterate_succ X hn] at hy
      obtain ⟨w, hwn, hyw⟩ := mem_sUnion_iff.mp hy
      exact (ih w hwn).mem hyw
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_transitiveClosure.mp hy
  exact (hIter n hn y hyn).ordinalDefinableFrom

theorem isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable (A : V) {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsHereditarilyOrdinalDefinableFrom A x :=
  fun y hy ↦ isOrdinalDefinableFrom_of_isOrdinalDefinable A (hx y hy)

/-- Every ordinal belongs to `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A α :=
  isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A
    (isHereditarilyOrdinalDefinable_of_isOrdinal hα)

@[simp] theorem isHereditarilyOrdinalDefinableFrom_empty (A : V) :
    IsHereditarilyOrdinalDefinableFrom A (∅ : V) :=
  isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A
    isHereditarilyOrdinalDefinable_empty

instance hodFromNonempty (A : V) : Nonempty (HereditarilyOrdinalDefinableFrom V A) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinableFrom_empty A⟩⟩

theorem isHereditarilyOrdinalDefinableFrom_omega (A : V) :
    IsHereditarilyOrdinalDefinableFrom A (ω : V) :=
  isHereditarilyOrdinalDefinableFrom_of_isOrdinal A inferInstance

/-- Whenever every element of `A` lies in `HOD_A` (for instance, when `A` is a set of
ordinals), `A` itself belongs to `HOD_A`. -/
theorem isHereditarilyOrdinalDefinableFrom_self_of_subset {A : V}
    (hSub : ∀ y ∈ A, IsHereditarilyOrdinalDefinableFrom A y) :
    IsHereditarilyOrdinalDefinableFrom A A :=
  isHereditarilyOrdinalDefinableFrom_of_od_of_subset (isOrdinalDefinableFrom_self A) hSub

theorem isHereditarilyOrdinalDefinableFrom_self_of_subset_ordinals {A : V}
    (hOrd : ∀ y ∈ A, IsOrdinal y) : IsHereditarilyOrdinalDefinableFrom A A :=
  isHereditarilyOrdinalDefinableFrom_self_of_subset
    (fun y hy ↦ isHereditarilyOrdinalDefinableFrom_of_isOrdinal A (hOrd y hy))

/-! ### Closure of `HOD_A` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinableFrom.doubleton {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a)
    (hb : IsHereditarilyOrdinalDefinableFrom A b) :
    IsHereditarilyOrdinalDefinableFrom A (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
    ((isOrdinalDefinableFrom_isClosedUnderGodelOperations A).doubleton
      ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinableFrom.singleton {A a : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a) :
    IsHereditarilyOrdinalDefinableFrom A ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinableFrom.kpair {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableFrom A a)
    (hb : IsHereditarilyOrdinalDefinableFrom A b) :
    IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinableFrom.of_kpair_left {A a b : V}
    (h : IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableFrom A a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinableFrom.of_kpair_right {A a b : V}
    (h : IsHereditarilyOrdinalDefinableFrom A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableFrom A b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD_A` is closed under all ten Gödel operations. -/
theorem hodFrom_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinableFrom A) := by
  have hOD := isOrdinalDefinableFrom_isClosedUnderGodelOperations A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.prod ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.diff ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.inter ha.ordinalDefinableFrom hb.ordinalDefinableFrom)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.sUnion ha.ordinalDefinableFrom)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.domain ha.ordinalDefinableFrom)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hOD.inverse ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.tripleCycle ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
      (hOD.tripleSwap ha.ordinalDefinableFrom)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD_A` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD_A`. -/
noncomputable def hodFromStage (A α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinableFrom A x}

instance hodFromStage.definable (A : V) : ℒₛₑₜ-function₁[V] (hodFromStage A) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableFrom A x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = hodFromStage A (v 1) ↔ _
  simp only [mem_ext_iff, hodFromStage, mem_sep_iff]

@[simp] theorem mem_hodFromStage {A α x : V} :
    x ∈ hodFromStage A α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableFrom A x :=
  mem_sep_iff

/-- Parameter-free ternary formula expressing `x ∈ V_α ∩ HOD_A` at `(x, A, α)`. -/
def hodFromStageMem.dfn : Semisentence ℒₛₑₜ 3 := f“x A α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧
    !IsHereditarilyOrdinalDefinableFrom.dfn A x”

theorem eval_hodFromStageMem (A : V) {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, A, α] hodFromStageMem.dfn) ↔ x ∈ hodFromStage A α := by
  have hRaw : (V ⊧/![x, A, α] hodFromStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinableFrom A x := by
    simp [hodFromStageMem.dfn]
  rw [hRaw, mem_hodFromStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD_A ∈ OD_A`. -/
theorem hodFromStage_isOrdinalDefinableFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableFrom A (hodFromStage A α) :=
  isOrdinalDefinableFrom_of_defined_with_param_ordinal hα hodFromStageMem.dfn
    (fun x ↦ (eval_hodFromStageMem A hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD_A ∈ HOD_A`. -/
theorem hodFromStage_mem_hodFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A (hodFromStage A α) :=
  isHereditarilyOrdinalDefinableFrom_of_od_of_subset (hodFromStage_isOrdinalDefinableFrom A hα)
    (fun _ hx ↦ (mem_hodFromStage.mp hx).2)

/-- **Almost-universality of `HOD_A`**: every set `X ⊆ HOD_A` is contained in a set in `HOD_A`
(namely `V_{rank X} ∩ HOD_A`). -/
theorem hodFrom_almostUniversal (A : V) {X : V}
    (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableFrom A x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ X ⊆ Y :=
  ⟨hodFromStage A (rank X), hodFromStage_mem_hodFrom A (rank_isOrdinal X),
    fun x hx ↦ mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodFromStage_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (hodFromStage A α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodFromStage.mp hx
  exact mem_hodFromStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodFromStage_mono (A : V) {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodFromStage A α ⊆ hodFromStage A β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodFromStage.mp hx
  exact mem_hodFromStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodFromStage_limit (A : V) {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodFromStage A δ ↔ ∃ β ∈ δ, x ∈ hodFromStage A β := by
  simp only [mem_hodFromStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD_A` form a continuous transitive chain whose union is `HOD_A`. -/
theorem hodFromStage_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (hodFromStage A) :=
  ⟨fun _ hα ↦ hodFromStage_isTransitive A hα,
   fun _ _ hα hβ h ↦ hodFromStage_mono A hα hβ h,
   fun _ hδ _ ↦ mem_hodFromStage_limit A hδ⟩

theorem ordinalChainUnion_hodFromStage_eq (A : V) :
    ordinalChainUnion (hodFromStage A) = IsHereditarilyOrdinalDefinableFrom A := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodFromStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodFromStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodFromStage_reflecting_formula_limit (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableFrom A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodFromStage A δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinableFrom A) (hodFromStage A δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    (hodFromStage_isContinuousTransitiveChain
      A).exists_reflecting_formula_family_limit_of_subset_union
      (hodFromStage.definable A) [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodFromStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodFromStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hodFrom_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinableFrom V A) :
    ((HereditarilyOrdinalDefinableFrom V A) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodFromClass A) φ e

theorem hodFrom_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hodFrom_eval_iff A σ ![]

end
end FFL.FirstOrder.SetTheory

/-! ### HODFromZFC -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### `HOD_A ⊧ ZFC`

For any set `A` in any model of pure `ZF`:
1. **`HOD_A ⊧ ZF`**: follows from transitivity of `HOD_A`, closure under all ten Gödel
   operations (`hodFrom_isClosedUnderGodelOperations`), and `V_α ∩ HOD_A ∈ HOD_A`
   (`hodFromStage_mem_hodFrom`) via Lévy reflection along the continuous transitive chain
   `α ↦ V_α ∩ HOD_A`.
2. **`HOD_A ⊧ AC`**: for every ordinal `α`, restricting `odFromOrdinalIndex A : OD_A ↪ Ord`
   to `hodFromStage A α = V_α ∩ HOD_A` gives a set `hodFromOrderInjection A α` definable from
   `(A, α)` whose elements (and transitive closure) lie in `HOD_A`, hence
   `hodFromOrderInjection A α ∈ HOD_A`, well-ordering every set inside `HOD_A`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD_A` -/

/-- The relative power set `℘(X) ∩ HOD_A`. -/
noncomputable def hodFromPower (A X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinableFrom A) (IsHereditarilyOrdinalDefinableFrom.definable A)

@[simp] theorem mem_hodFromPower {A X Y : V} :
    Y ∈ hodFromPower A X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinableFrom A Y := by
  simp only [hodFromPower, mem_sep_iff, mem_power_iff]

theorem mem_hodFromPower_iff_of_hodFrom {A X Y : V}
    (hY : IsHereditarilyOrdinalDefinableFrom A Y) :
    Y ∈ hodFromPower A X ↔ Y ⊆ X := by
  simp only [mem_hodFromPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinableFrom.hodFromPower {A X : V}
    (hX : IsHereditarilyOrdinalDefinableFrom A X) :
    IsHereditarilyOrdinalDefinableFrom A (SetTheory.hodFromPower A X) := by
  have hSubStage : SetTheory.hodFromPower A X ⊆ hodFromStage A (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodFromPower.mp hY
    apply mem_hodFromStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := (hodFrom_isClosedUnderGodelOperations A).exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodFromStage_mem_hodFrom A (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodFromPower A X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodFromPower]
    have hSubEval : Semiformula.Evalb (M := V) (Y :> ![X]) isSubsetOf ↔ Y ⊆ X := by
      have hVec : (Y :> ![X]) = ![Y, X] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
      rw [hVec]
      exact Defined.eval_iff (M := V) (φ := isSubsetOf) ![Y, X]
    rw [hSubEval]
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodFromStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodFromPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodFromSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodFromSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodFromSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_hodFromSepBoundMap {n m : ℕ} (M : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin m → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M ((Rew.map b (id : Empty → Empty)) ▹ φ) eM Empty.elim
  have hRight : Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M φ (eM ∘ b) Empty.elim
  have hMap : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (M := {x : V // x ∈ M})
        b (id : Empty → Empty) eM Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem hodFromSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodFromSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodFromSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodFromSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodFromSepBoundMap M φ (hodFromSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodFromStage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodFromStage A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax : IsOrdinal (succ (rank (e 0)) ∪ β) := by
      let := hα0; let := hβ; exact IsOrdinal.union
    refine ⟨succ (rank (e 0)) ∪ β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodFromStage_mono A hα0 hMax (subset_union_left _ _) _
        (mem_hodFromStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodFromStage_mono A hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hodFrom_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableFrom A X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinableFrom A) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodFromStage_of_finite A (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodFromStage_reflecting_formula_limit A φ
    (hodFromStage A α) (fun x hx ↦ (mem_hodFromStage.mp hx).2)
  have hXδ : X ∈ hodFromStage A δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodFromStage A δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := (hodFrom_isClosedUnderGodelOperations A).exists_setFormula_separation
    (hodFromSepFormula φ) (hodFromStage_mem_hodFrom A hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodFromSepFormula_eval (hodFromStage A δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodFromStage A δ := (hodFromStage_isTransitive A hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodFromSepFormula_eval (hodFromStage A δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hodFrom_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableFrom A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableFrom A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinableFrom A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableFrom A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinableFrom A y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinableFrom A y ∧
    evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinableFrom A)
        (IsHereditarilyOrdinalDefinableFrom.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinableFrom A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨B, hB⟩ := collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinableFrom A y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      obtain ⟨hMem, hRxy⟩ := mem_sep_iff.mp hxy
      obtain ⟨hx, _⟩ := kpair_mem_iff.mp hMem
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hRxy
      exact ⟨hRxy.1, x, hx, hRxy.2⟩
    · rintro ⟨hy, x, hx, hφ⟩
      obtain ⟨y', hy'B, hRy'⟩ := hB x hx
      have hyEq : y = y' := (hUnique x hx).unique ⟨hy, hφ⟩ hRy'
      subst hyEq
      refine mem_range_iff.mpr ⟨x, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy'B⟩, ?_⟩⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRy'
  obtain ⟨B, hBH, hBound⟩ := hodFrom_almostUniversal A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hodFrom_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodFromClass A)
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodFromClass A)
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD_A ⊧ ZF` -/

theorem hodFrom_modelsSeparation (A : V) (φ : Semiproposition ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinableFrom V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := hodFrom_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hodFrom_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hodFrom_modelsZermelo (A : V) : (HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := HereditarilyOrdinalDefinableFrom V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := hodFromClass A)
      (fun a ha b hb ↦ hodFromClass_isTransitive A a ha b hb) x y
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, isHereditarilyOrdinalDefinableFrom_empty A⟩, fun y hy ↦ not_mem_empty (x :=
        y.val) hy⟩
    | extensionality =>
      suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
        simpa [M, models_iff] using this
      intro x y
      constructor
      · rintro rfl; exact fun _ ↦ Iff.rfl
      · intro h
        apply Subtype.ext
        exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
          ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
    | pairing =>
      suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
        simpa [M, models_iff] using this
      intro x y
      refine ⟨⟨doubleton x.val y.val, x.property.doubleton y.property⟩, ?_⟩
      intro w
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
        simpa [M, models_iff] using this
      intro x
      refine ⟨⟨⋃ˢ x.val, (hodFrom_isClosedUnderGodelOperations A).sUnion x.property⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def, closedSetTermIndex] using this
      intro x
      refine ⟨⟨hodFromPower A x.val, x.property.hodFromPower⟩, ?_⟩
      intro z
      exact (mem_hodFromPower_iff_of_hodFrom z.property).trans (hSub z x).symm
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
      refine ⟨⟨ω, isHereditarilyOrdinalDefinableFrom_omega A⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, e.property.mem hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            rcases (hSucc ⟨z, x'.property.mem hz⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, x.property.mem hz⟩).mpr (Or.inr hz)
        change x'.val ∈ (ω : V)
        rw [hSuccVal]
        exact ω_succ_closed hx
    | foundation =>
      suffices ∀ x : M, (∃ z : M, z ∈ x) →
          ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
        simpa [M, models_iff, isNonempty_def] using this
      intro x hx
      let : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
      obtain ⟨y, hyx, hMin⟩ := foundation x.val
      exact ⟨⟨y, x.property.mem hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · rcases hSep with ⟨φ⟩
    exact hodFrom_modelsSeparation A φ

theorem hodFrom_modelsReplacement (A : V) (φ : Semiproposition ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinableFrom V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := hodFrom_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinableFrom A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableFrom A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hodFrom_replacement A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- **`HOD_A ⊧ ZF`**: for any set `A` in ambient pure `ZF`, `HOD_A` satisfies full `ZF`. -/
theorem hodFrom_modelsZF (A : V) : (HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with hZ | hRepl
  · exact models_theory_iff.mp (hodFrom_modelsZermelo A) _ hZ
  · rcases hRepl with ⟨φ⟩
    exact hodFrom_modelsReplacement A φ

theorem hodFrom_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinableFrom A) ![] σ :=
  (hodFrom_modelsSentence_iff A σ).mp (models_theory_iff.mp (hodFrom_modelsZF A) _ hσ)

/-! ### Ordinal Injection inside `HOD_A` and `HOD_A ⊧ ZFC` -/

/-- Restriction of the canonical class injection `odFromOrdinalIndex A : OD_A ↪ Ord` to
`V_α ∩ HOD_A`. -/
noncomputable def hodFromOrderInjection (A α : V) : V :=
  classFunctionRestriction (odFromOrdinalIndex A) (odFromOrdinalIndex.definable A)
    (hodFromStage A α)

instance hodFromOrderInjection.definable (A : V) :
    ℒₛₑₜ-function₁[V] (hodFromOrderInjection A) := by
  unfold hodFromOrderInjection
  zdef

theorem mem_hodFromOrderInjection {A α p : V} :
    p ∈ hodFromOrderInjection A α ↔ ∃ x ∈ hodFromStage A α, p = ⟨x, odFromOrdinalIndex A x⟩ₖ :=
  mem_classFunctionRestriction

theorem kpair_mem_hodFromOrderInjection {A α x ξ : V} :
    ⟨x, ξ⟩ₖ ∈ hodFromOrderInjection A α ↔ x ∈ hodFromStage A α ∧ ξ = odFromOrdinalIndex A x :=
  kpair_mem_classFunctionRestriction

/-- Parameter-free ternary formula specifying membership in `hodFromOrderInjection A α`
at `(p, A, α)`. -/
def hodFromOrderInjectionMem.dfn : Semisentence ℒₛₑₜ 3 := f“p A α.
  ∃ x, ∃ ξ, !hodFromStageMem.dfn x A α ∧ !IsODFromOrdinalIndex.dfn ξ A x ∧ p = !kpair.dfn x ξ”

theorem eval_hodFromOrderInjectionMem (A : V) {α : V} (hα : IsOrdinal α) (p : V) :
    (V ⊧/![p, A, α] hodFromOrderInjectionMem.dfn) ↔ p ∈ hodFromOrderInjection A α := by
  have hRaw : (V ⊧/![p, A, α] hodFromOrderInjectionMem.dfn) ↔
      ∃ x ξ : V, (V ⊧/![x, A, α] hodFromStageMem.dfn) ∧
        IsODFromOrdinalIndex ξ A x ∧ p = ⟨x, ξ⟩ₖ := by
    simp [hodFromOrderInjectionMem.dfn]
  rw [hRaw, mem_hodFromOrderInjection]
  constructor
  · rintro ⟨x, ξ, hx, ⟨_, rfl⟩, rfl⟩
    exact ⟨x, (eval_hodFromStageMem A hα x).mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hxH : IsHereditarilyOrdinalDefinableFrom A x := (mem_hodFromStage.mp hx).2
    exact ⟨x, odFromOrdinalIndex A x, (eval_hodFromStageMem A hα x).mpr hx,
      ⟨hxH.ordinalDefinableFrom, rfl⟩, rfl⟩

/-- For every ordinal `α`, `hodFromOrderInjection A α ∈ OD_A`. -/
theorem hodFromOrderInjection_isOrdinalDefinableFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableFrom A (hodFromOrderInjection A α) :=
  isOrdinalDefinableFrom_of_defined_with_param_ordinal hα hodFromOrderInjectionMem.dfn
    (fun p ↦ (eval_hodFromOrderInjectionMem A hα p).symm)

/-- For every ordinal `α`, `hodFromOrderInjection A α ∈ HOD_A`. -/
theorem hodFromOrderInjection_mem_hodFrom (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableFrom A (hodFromOrderInjection A α) := by
  apply isHereditarilyOrdinalDefinableFrom_of_od_of_subset
    (hodFromOrderInjection_isOrdinalDefinableFrom A hα)
  intro p hp
  obtain ⟨x, hxStage, rfl⟩ := mem_hodFromOrderInjection.mp hp
  have hxH : IsHereditarilyOrdinalDefinableFrom A x := (mem_hodFromStage.mp hxStage).2
  exact hxH.kpair
    (isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
      (odFromOrdinalIndex_isOrdinal hxH.ordinalDefinableFrom))

end

private noncomputable def hodFromPullbackOrder {W : Type*} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X f : W) : W :=
  {p ∈ X ×ˢ X ; ∃ a ∈ X, ∃ b ∈ X, ∃ ξ η : W,
    p = ⟨a, b⟩ₖ ∧ ⟨a, ξ⟩ₖ ∈ f ∧ ⟨b, η⟩ₖ ∈ f ∧ ξ ∈ η}

section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section HODFromModel
attribute [local instance] hodFrom_modelsZermelo hodFrom_modelsZF
local instance (A : V) : Nonempty (hodFromClass A) := hodFromNonempty A
local instance (A : V) : (hodFromClass A)↓[ℒₛₑₜ] ⊧* 𝗭 := hodFrom_modelsZermelo A
local instance (A : V) : (hodFromClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodFrom_modelsZF A

/-- Inside `HOD_A`, every set `X` admits an injection into the ordinals
(`hodFromOrderInjection A (rank X)`) and is therefore well-orderable. -/
theorem hodFrom_hasWellOrdering (A : V) :
    HasWellOrdering (HereditarilyOrdinalDefinableFrom V A) := by
  intro X
  let M := HereditarilyOrdinalDefinableFrom V A
  let α : V := rank X.val
  have hα : IsOrdinal α := rank_isOrdinal X.val
  let fH : M := ⟨hodFromOrderInjection A α, hodFromOrderInjection_mem_hodFrom A hα⟩
  have hKPair (a b : M) : (⟨a, b⟩ₖ : M).val = ⟨a.val, b.val⟩ₖ :=
    kpair_subtype_eq (U := hodFromClass A) (hodFromClass_isTransitive A) a b
  let R : M := hodFromPullbackOrder X fH
  have hPairMem (a b : M) (ha : a ∈ X) (hb : b ∈ X) :
      ⟨a, b⟩ₖ ∈ R ↔ odFromOrdinalIndex A a.val ∈ odFromOrdinalIndex A b.val := by
    simp only [R, hodFromPullbackOrder, mem_sep_iff, kpair_mem_iff, ha, hb, true_and]
    constructor
    · rintro ⟨a', _, b', _, ξ, η, hEq, hfa, hfb, hξη⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      have h1 : ⟨a.val, ξ.val⟩ₖ ∈ hodFromOrderInjection A α := by
        rw [← hKPair]; exact hfa
      have h2 : ⟨b.val, η.val⟩ₖ ∈ hodFromOrderInjection A α := by
        rw [← hKPair]; exact hfb
      rw [← (kpair_mem_hodFromOrderInjection.mp h1).2, ← (kpair_mem_hodFromOrderInjection.mp h2).2]
      exact hξη
    · intro hLt
      have haStage : a.val ∈ hodFromStage A α :=
        mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X.val a.val ha, a.property⟩
      have hbStage : b.val ∈ hodFromStage A α :=
        mem_hodFromStage.mpr ⟨subset_cumulativeHierarchy_rank X.val b.val hb, b.property⟩
      let ξ : M := ⟨odFromOrdinalIndex A a.val,
        isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
          (odFromOrdinalIndex_isOrdinal a.property.ordinalDefinableFrom)⟩
      let η : M := ⟨odFromOrdinalIndex A b.val,
        isHereditarilyOrdinalDefinableFrom_of_isOrdinal A
          (odFromOrdinalIndex_isOrdinal b.property.ordinalDefinableFrom)⟩
      refine ⟨a, ha, b, hb, ξ, η, rfl, ?_, ?_, hLt⟩
      · change (⟨a, ξ⟩ₖ : M).val ∈ hodFromOrderInjection A α
        rw [hKPair]
        exact kpair_mem_hodFromOrderInjection.mpr ⟨haStage, rfl⟩
      · change (⟨b, η⟩ₖ : M).val ∈ hodFromOrderInjection A α
        rw [hKPair]
        exact kpair_mem_hodFromOrderInjection.mpr ⟨hbStage, rfl⟩
  refine ⟨R, ⟨sep_subset, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx hxx
    exact mem_irrefl _ ((hPairMem x x hx hx).mp hxx)
  · intro x hx y hy z hz hxy hyz
    exact (hPairMem x z hx hz).mpr
      ((odFromOrdinalIndex_isOrdinal z.property.ordinalDefinableFrom).transitive _
        ((hPairMem y z hy hz).mp hyz) _ ((hPairMem x y hx hy).mp hxy))
  · intro x hx y hy
    rcases odFromLess_trichotomy x.property.ordinalDefinableFrom y.property.ordinalDefinableFrom
      with
      hLt | hEq | hGt
    · exact Or.inl ((hPairMem x y hx hy).mpr
        ((odFromOrdinalIndex_mem_iff x.property.ordinalDefinableFrom
          y.property.ordinalDefinableFrom).mp hLt))
    · exact Or.inr (Or.inl (Subtype.ext hEq))
    · exact Or.inr (Or.inr ((hPairMem y x hy hx).mpr
        ((odFromOrdinalIndex_mem_iff y.property.ordinalDefinableFrom
          x.property.ordinalDefinableFrom).mp hGt)))
  · intro S hSX hSNe
    obtain ⟨a₀, ha₀⟩ := hSNe.nonempty
    have hSSubOD : ∀ u ∈ S.val, IsOrdinalDefinableFrom A u := fun u hu ↦
      (S.property.mem hu).ordinalDefinableFrom
    obtain ⟨m, hmS, hMin⟩ :=
      (odFromLess_isWellFoundedClassRelation A).minimal S.val hSSubOD ⟨a₀.val, ha₀⟩
    let mM : M := ⟨m, S.property.mem hmS⟩
    refine ⟨mM, hmS, fun a haS ↦ ?_⟩
    rcases odFromLess_trichotomy mM.property.ordinalDefinableFrom a.property.ordinalDefinableFrom
      with
      hLt | hEq | hGt
    · exact Or.inr ((hPairMem mM a (hSX mM hmS) (hSX a haS)).mpr
        ((odFromOrdinalIndex_mem_iff mM.property.ordinalDefinableFrom
          a.property.ordinalDefinableFrom).mp hLt))
    · exact Or.inl (Subtype.ext hEq.symm)
    · exact (hMin a.val haS hGt).elim

/-- Inside `HOD_A`, the Axiom of Choice holds. -/
theorem hodFrom_hasChoice (A : V) : HasChoice (HereditarilyOrdinalDefinableFrom V A) :=
  (hodFrom_hasWellOrdering A).hasChoice

/-- **`HOD_A ⊧ ZFC`**: for any set `A` in any model of pure `ZF`, the class `HOD_A`
satisfies full `ZFC`. -/
theorem hodFrom_modelsZFC (A : V) : (HereditarilyOrdinalDefinableFrom V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  Semantics.ModelsSet.union_iff.mpr ⟨hodFrom_modelsZF A, models_AC_iff.mpr (hodFrom_hasChoice A)⟩

end HODFromModel

end
end FFL.FirstOrder.SetTheory

/-! ### HereditarilyOrdinalDefinableOver -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Hereditarily Ordinal Definable Sets over a Set and Its Elements (`HOD(A)`)

We define the class `HOD(A)` as all sets `x` whose transitive closure `{x} ∪ TC(x) = TC({x})`
lies inside `OD(A)`, and establish in pure ambient `ZF`:
1. `HOD(A)` is a transitive class containing all ordinals and extending `HOD_A` and `HOD`
   (`hodOverClass_isTransitive`, `isHereditarilyOrdinalDefinableOver_of_isOrdinal`,
   `isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom`).
   Whenever `A` is transitive, `A ∈ HOD(A)` and `A ⊆ HOD(A)`
   (`isHereditarilyOrdinalDefinableOver_self_of_isTransitive`,
   `isHereditarilyOrdinalDefinableOver_of_mem_of_isTransitive`).
2. `HOD(A)` is closed under all ten Gödel operations (`hodOver_isClosedUnderGodelOperations`).
3. For every ordinal `α`, `hodOverStage A α = V_α ∩ HOD(A)` is specified by the parameter-free
   formula `hodOverStageMem.dfn` ("all elements of `V_α` whose transitive closure elements each
   belong to `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)` for some ordinal `γ`") at `(A, α)`, hence
   `hodOverStage A α ∈ OD(A)` and `hodOverStage A α ∈ HOD(A)` (`hodOverStage_mem_hodOver`),
   yielding almost-universality (`hodOver_almostUniversal`) and a continuous transitive chain
   covering `HOD(A)` (`hodOverStage_isContinuousTransitiveChain`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### The Class `HOD(A)` (`IsHereditarilyOrdinalDefinableOver A`) -/

/-- A set `x` is hereditarily ordinal-definable over `A` if every element of
`TC({x}) = {x} ∪ TC(x)` belongs to `OD(A)`. -/
def IsHereditarilyOrdinalDefinableOver (A x : V) : Prop :=
  ∀ y ∈ transitiveClosure (SetTheory.singleton x), IsOrdinalDefinableOver A y

theorem isHereditarilyOrdinalDefinableOver_iff_tc {A x : V} :
    IsHereditarilyOrdinalDefinableOver A x ↔
      IsOrdinalDefinableOver A x ∧ ∀ y ∈ transitiveClosure x, IsOrdinalDefinableOver A y := by
  simp only [IsHereditarilyOrdinalDefinableOver, transitiveClosure_singleton_eq_insert, mem_insert]
  constructor
  · intro h
    exact ⟨h x (Or.inl rfl), fun y hy ↦ h y (Or.inr hy)⟩
  · rintro ⟨hx, hTC⟩ y (rfl | hy)
    · exact hx
    · exact hTC y hy

def IsHereditarilyOrdinalDefinableOver.dfn : Semisentence ℒₛₑₜ 2 := f“A x.
  !IsOrdinalDefinableOver.dfn A x ∧
    ∀ T, !transitiveClosure.dfn T x → ∀ y ∈ T, !IsOrdinalDefinableOver.dfn A y”

instance IsHereditarilyOrdinalDefinableOver.defined :
    ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableOver via
      IsHereditarilyOrdinalDefinableOver.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hRaw : Semiformula.Evalb (M := V) v IsHereditarilyOrdinalDefinableOver.dfn ↔
      IsOrdinalDefinableOver (v 0) (v 1) ∧
        ∀ T : V, T = transitiveClosure (v 1) → ∀ y ∈ T, IsOrdinalDefinableOver (v 0) y := by
    simp [IsHereditarilyOrdinalDefinableOver.dfn]
  rw [hRaw, isHereditarilyOrdinalDefinableOver_iff_tc]
  exact and_congr Iff.rfl
    ⟨fun h y hy ↦ h (transitiveClosure (v 1)) rfl y hy,
     fun h T hT y hy ↦ h y (hT ▸ hy)⟩

instance IsHereditarilyOrdinalDefinableOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsHereditarilyOrdinalDefinableOver A) := by
  have hRel : ℒₛₑₜ-relation[V] IsHereditarilyOrdinalDefinableOver :=
    IsHereditarilyOrdinalDefinableOver.defined.to_definable
  exact Language.DefinableRel.comp (P := IsHereditarilyOrdinalDefinableOver)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

def hodOverClass (A : V) : Set V := {x | IsHereditarilyOrdinalDefinableOver A x}

/-- The induced membership structure on `HOD(A)`. -/
abbrev HereditarilyOrdinalDefinableOver (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (A : V) := {x : V // IsHereditarilyOrdinalDefinableOver A x}

instance hodOverSetStructure (A : V) : SetStructure (HereditarilyOrdinalDefinableOver V A) :=
  submodel (hodOverClass A)

@[simp] theorem hodOver_mem_iff {A : V} {x y : HereditarilyOrdinalDefinableOver V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem IsHereditarilyOrdinalDefinableOver.ordinalDefinableOver {A x : V}
    (hx : IsHereditarilyOrdinalDefinableOver A x) : IsOrdinalDefinableOver A x :=
  (isHereditarilyOrdinalDefinableOver_iff_tc.mp hx).1

/-- `HOD(A)` is a transitive class. -/
theorem hodOverClass_isTransitive (A : V) :
    IsTransitiveClass (IsHereditarilyOrdinalDefinableOver A) := by
  intro x hx y hy
  have hySub : transitiveClosure (SetTheory.singleton y) ⊆
      transitiveClosure (SetTheory.singleton x) := by
    apply transitiveClosure_minimal (transitiveClosure.isTransitive _)
    intro z hz
    rw [mem_singleton_iff.mp hz]
    exact subset_transitiveClosure_singleton x y hy
  exact fun z hz ↦ hx z (hySub z hz)

theorem IsHereditarilyOrdinalDefinableOver.mem {A x y : V}
    (hx : IsHereditarilyOrdinalDefinableOver A x) (hy : y ∈ x) :
    IsHereditarilyOrdinalDefinableOver A y :=
  hodOverClass_isTransitive A x hx y hy

/-- An `OD(A)` set all of whose members lie in `HOD(A)` itself lies in `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_of_od_of_subset {A X : V}
    (hOD : IsOrdinalDefinableOver A X)
    (hSub : ∀ y ∈ X, IsHereditarilyOrdinalDefinableOver A y) :
    IsHereditarilyOrdinalDefinableOver A X := by
  apply isHereditarilyOrdinalDefinableOver_iff_tc.mpr
  refine ⟨hOD, ?_⟩
  have hIter : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableOver A y := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate X n, IsHereditarilyOrdinalDefinableOver A y)
      (by zdef)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact hSub y hy
    · intro n hn ih y hy
      rw [unionIterate_succ X hn] at hy
      obtain ⟨w, hwn, hyw⟩ := mem_sUnion_iff.mp hy
      exact (ih w hwn).mem hyw
  intro y hy
  obtain ⟨n, hn, hyn⟩ := mem_transitiveClosure.mp hy
  exact (hIter n hn y hyn).ordinalDefinableOver

theorem isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom {A x : V}
    (hx : IsHereditarilyOrdinalDefinableFrom A x) : IsHereditarilyOrdinalDefinableOver A x :=
  fun y hy ↦ isOrdinalDefinableOver_of_isOrdinalDefinableFrom (hx y hy)

theorem isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable (A : V) {x : V}
    (hx : IsHereditarilyOrdinalDefinable x) : IsHereditarilyOrdinalDefinableOver A x :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinableFrom
    (isHereditarilyOrdinalDefinableFrom_of_isHereditarilyOrdinalDefinable A hx)

/-- Every ordinal belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableOver A α :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable A
    (isHereditarilyOrdinalDefinable_of_isOrdinal hα)

@[simp] theorem isHereditarilyOrdinalDefinableOver_empty (A : V) :
    IsHereditarilyOrdinalDefinableOver A (∅ : V) :=
  isHereditarilyOrdinalDefinableOver_of_isHereditarilyOrdinalDefinable A
    isHereditarilyOrdinalDefinable_empty

instance hodOverNonempty (A : V) : Nonempty (HereditarilyOrdinalDefinableOver V A) :=
  ⟨⟨∅, isHereditarilyOrdinalDefinableOver_empty A⟩⟩

theorem isHereditarilyOrdinalDefinableOver_omega (A : V) :
    IsHereditarilyOrdinalDefinableOver A (ω : V) :=
  isHereditarilyOrdinalDefinableOver_of_isOrdinal A inferInstance

/-- Whenever every element of `A` lies in `HOD(A)`, `A` itself belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_self_of_subset {A : V}
    (hSub : ∀ y ∈ A, IsHereditarilyOrdinalDefinableOver A y) :
    IsHereditarilyOrdinalDefinableOver A A :=
  isHereditarilyOrdinalDefinableOver_of_od_of_subset (isOrdinalDefinableOver_self A) hSub

/-- Whenever `A` is transitive, `A ∈ HOD(A)` and every element of `A` belongs to `HOD(A)`. -/
theorem isHereditarilyOrdinalDefinableOver_self_of_isTransitive {A : V} (hTrans : IsTransitive A) :
    IsHereditarilyOrdinalDefinableOver A A := by
  apply isHereditarilyOrdinalDefinableOver_iff_tc.mpr
  refine ⟨isOrdinalDefinableOver_self A, ?_⟩
  have hSub : transitiveClosure A ⊆ A := transitiveClosure_minimal hTrans (subset_refl A)
  intro y hy
  exact isOrdinalDefinableOver_of_mem (hSub y hy)

theorem isHereditarilyOrdinalDefinableOver_of_mem_of_isTransitive {A a : V}
    (hTrans : IsTransitive A) (ha : a ∈ A) :
    IsHereditarilyOrdinalDefinableOver A a :=
  (isHereditarilyOrdinalDefinableOver_self_of_isTransitive hTrans).mem ha

/-! ### Closure of `HOD(A)` under All Ten Gödel Operations -/

theorem IsHereditarilyOrdinalDefinableOver.doubleton {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a)
    (hb : IsHereditarilyOrdinalDefinableOver A b) :
    IsHereditarilyOrdinalDefinableOver A (SetTheory.doubleton a b) := by
  apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
    ((isOrdinalDefinableOver_isClosedUnderGodelOperations A).doubleton
      ha.ordinalDefinableOver hb.ordinalDefinableOver)
  intro z hz
  rcases mem_doubleton_iff.mp hz with rfl | rfl
  · exact ha
  · exact hb

theorem IsHereditarilyOrdinalDefinableOver.singleton {A a : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a) :
    IsHereditarilyOrdinalDefinableOver A ({a} : V) :=
  ha.doubleton ha

theorem IsHereditarilyOrdinalDefinableOver.kpair {A a b : V}
    (ha : IsHereditarilyOrdinalDefinableOver A a)
    (hb : IsHereditarilyOrdinalDefinableOver A b) :
    IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V) := by
  simpa only [SetTheory.kpair, pair_eq_doubleton] using ha.singleton.doubleton (ha.doubleton hb)

theorem IsHereditarilyOrdinalDefinableOver.of_kpair_left {A a b : V}
    (h : IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableOver A a :=
  (h.mem (show ({a} : V) ∈ (⟨a, b⟩ₖ : V) by simp [SetTheory.kpair])).mem (mem_singleton_iff.mpr rfl)

theorem IsHereditarilyOrdinalDefinableOver.of_kpair_right {A a b : V}
    (h : IsHereditarilyOrdinalDefinableOver A (⟨a, b⟩ₖ : V)) :
    IsHereditarilyOrdinalDefinableOver A b :=
  (h.mem (show SetTheory.doubleton a b ∈ (⟨a, b⟩ₖ : V) by
    simp [SetTheory.kpair, pair_eq_doubleton])).mem (mem_doubleton_iff.mpr (Or.inr rfl))

/-- `HOD(A)` is closed under all ten Gödel operations. -/
theorem hodOver_isClosedUnderGodelOperations (A : V) :
    IsClosedUnderGodelOperations (IsHereditarilyOrdinalDefinableOver A) := by
  have hOD := isOrdinalDefinableOver_isClosedUnderGodelOperations A
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact ha.doubleton hb
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.prod ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.membershipRestriction ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_membershipRestriction_iff.mp hp
    exact (ha.mem hx).kpair (hb.mem hy)
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.diff ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro z hz
    exact ha.mem (show z ∈ a ∧ z ∉ b by simpa using hz).1
  · intro a b ha hb
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.inter ha.ordinalDefinableOver hb.ordinalDefinableOver)
    intro z hz
    exact ha.mem (mem_inter_iff.mp hz).1
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.sUnion ha.ordinalDefinableOver)
    intro z hz
    obtain ⟨w, hwa, hzw⟩ := mem_sUnion_iff.mp hz
    exact (ha.mem hwa).mem hzw
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.domain ha.ordinalDefinableOver)
    intro x hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    exact (ha.mem hxy).of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (hOD.inverse ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, hxy, rfl⟩ := mem_inverse_iff.mp hp
    have hpH := ha.mem hxy
    exact hpH.of_kpair_right.kpair hpH.of_kpair_left
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.tripleCycle ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleCycle_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_right.kpair hpH.of_kpair_left.of_kpair_left).kpair
      hpH.of_kpair_left.of_kpair_right
  · intro a ha
    apply isHereditarilyOrdinalDefinableOver_of_od_of_subset
      (hOD.tripleSwap ha.ordinalDefinableOver)
    intro p hp
    obtain ⟨x, y, z, hxyz, rfl⟩ := mem_tripleSwap_iff.mp hp
    have hpH := ha.mem hxyz
    exact (hpH.of_kpair_left.of_kpair_left.kpair hpH.of_kpair_right).kpair
      hpH.of_kpair_left.of_kpair_right

/-! ### The Stages `V_α ∩ HOD(A)` and Almost-Universality -/

/-- The `α`-th stage `V_α ∩ HOD(A)`. -/
noncomputable def hodOverStage (A α : V) : V :=
  {x ∈ cumulativeHierarchy α ; IsHereditarilyOrdinalDefinableOver A x}

instance hodOverStage.definable (A : V) : ℒₛₑₜ-function₁[V] (hodOverStage A) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y α ↦ ∀ x : V, x ∈ Y ↔
      x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableOver A x) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = hodOverStage A (v 1) ↔ _
  simp only [mem_ext_iff, hodOverStage, mem_sep_iff]

@[simp] theorem mem_hodOverStage {A α x : V} :
    x ∈ hodOverStage A α ↔ x ∈ cumulativeHierarchy α ∧ IsHereditarilyOrdinalDefinableOver A x :=
  mem_sep_iff

/-- Parameter-free ternary formula expressing `x ∈ V_α ∩ HOD(A)` at `(x, A, α)`:
"`x ∈ V_α` and every element of `TC({x})` belongs to `godelClosure ({V_β | β ∈ γ} ∪ {A} ∪ A)`
for some ordinal `γ`". -/
def hodOverStageMem.dfn : Semisentence ℒₛₑₜ 3 := f“x A α.
  (∃ M, !IsCumulativeHierarchyValue.dfn M α ∧ x ∈ M) ∧
    !IsHereditarilyOrdinalDefinableOver.dfn A x”

theorem eval_hodOverStageMem (A : V) {α : V} (hα : IsOrdinal α) (x : V) :
    (V ⊧/![x, A, α] hodOverStageMem.dfn) ↔ x ∈ hodOverStage A α := by
  have hRaw : (V ⊧/![x, A, α] hodOverStageMem.dfn) ↔
      (∃ M : V, IsCumulativeHierarchyValue M α ∧ x ∈ M) ∧
        IsHereditarilyOrdinalDefinableOver A x := by
    simp [hodOverStageMem.dfn]
  rw [hRaw, mem_hodOverStage]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨M, ⟨_, rfl⟩, hxM⟩
    exact hxM
  · intro hxV
    exact ⟨cumulativeHierarchy α, ⟨hα, rfl⟩, hxV⟩

/-- For every ordinal `α`, `V_α ∩ HOD(A) ∈ OD(A)`. -/
theorem hodOverStage_isOrdinalDefinableOver (A : V) {α : V} (hα : IsOrdinal α) :
    IsOrdinalDefinableOver A (hodOverStage A α) :=
  isOrdinalDefinableOver_of_defined_with_param_ordinal hα hodOverStageMem.dfn
    (fun x ↦ (eval_hodOverStageMem A hα x).symm)

/-- For every ordinal `α`, `V_α ∩ HOD(A) ∈ HOD(A)`. -/
theorem hodOverStage_mem_hodOver (A : V) {α : V} (hα : IsOrdinal α) :
    IsHereditarilyOrdinalDefinableOver A (hodOverStage A α) :=
  isHereditarilyOrdinalDefinableOver_of_od_of_subset (hodOverStage_isOrdinalDefinableOver A hα)
    (fun _ hx ↦ (mem_hodOverStage.mp hx).2)

/-- **Almost-universality of `HOD(A)`**: every set `X ⊆ HOD(A)` is contained in a set in `HOD(A)`
(namely `V_{rank X} ∩ HOD(A)`). -/
theorem hodOver_almostUniversal (A : V) {X : V}
    (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableOver A x) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ X ⊆ Y :=
  ⟨hodOverStage A (rank X), hodOverStage_mem_hodOver A (rank_isOrdinal X),
    fun x hx ↦ mem_hodOverStage.mpr ⟨subset_cumulativeHierarchy_rank X x hx, hX x hx⟩⟩

theorem hodOverStage_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (hodOverStage A α) := by
  refine ⟨?_⟩
  intro x hx y hy
  obtain ⟨hxV, hxH⟩ := mem_hodOverStage.mp hx
  exact mem_hodOverStage.mpr
    ⟨(cumulativeHierarchy_isTransitive hα).transitive x hxV y hy, hxH.mem hy⟩

theorem hodOverStage_mono (A : V) {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    hodOverStage A α ⊆ hodOverStage A β := by
  intro x hx
  obtain ⟨hxV, hxH⟩ := mem_hodOverStage.mp hx
  exact mem_hodOverStage.mpr ⟨cumulativeHierarchy_mono hα hβ hαβ x hxV, hxH⟩

theorem mem_hodOverStage_limit (A : V) {δ x : V} (hδ : IsLimitOrdinal δ) :
    x ∈ hodOverStage A δ ↔ ∃ β ∈ δ, x ∈ hodOverStage A β := by
  simp only [mem_hodOverStage, mem_cumulativeHierarchy_limit hδ]
  exact ⟨fun ⟨⟨β, hβδ, hxβ⟩, hxH⟩ ↦ ⟨β, hβδ, hxβ, hxH⟩,
    fun ⟨β, hβδ, hxβ, hxH⟩ ↦ ⟨⟨β, hβδ, hxβ⟩, hxH⟩⟩

/-- The stages `V_α ∩ HOD(A)` form a continuous transitive chain whose union is `HOD(A)`. -/
theorem hodOverStage_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (hodOverStage A) :=
  ⟨fun _ hα ↦ hodOverStage_isTransitive A hα,
   fun _ _ hα hβ h ↦ hodOverStage_mono A hα hβ h,
   fun _ hδ _ ↦ mem_hodOverStage_limit A hδ⟩

theorem ordinalChainUnion_hodOverStage_eq (A : V) :
    ordinalChainUnion (hodOverStage A) = IsHereditarilyOrdinalDefinableOver A := by
  funext x
  apply propext
  constructor
  · rintro ⟨α, _, hx⟩
    exact (mem_hodOverStage.mp hx).2
  · intro hx
    exact ⟨succ (rank x), (rank_isOrdinal x).succ,
      mem_hodOverStage.mpr ⟨mem_cumulativeHierarchy_succ_rank x, hx⟩⟩

theorem exists_hodOverStage_reflecting_formula_limit (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ n) (X : V) (hX : ∀ x ∈ X, IsHereditarilyOrdinalDefinableOver A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ X ⊆ hodOverStage A δ ∧
      ReflectsFormulaInClass (IsHereditarilyOrdinalDefinableOver A) (hodOverStage A δ) φ := by
  let p : FormulaReflectionRequest := ⟨n, φ⟩
  obtain ⟨δ, hδ, _, hXδ, hReflect⟩ :=
    (hodOverStage_isContinuousTransitiveChain
      A).exists_reflecting_formula_family_limit_of_subset_union
      (hodOverStage.definable A) [p] X (IsOrdinal.zero (V := V))
      (by simpa only [ordinalChainUnion_hodOverStage_eq] using hX)
  have hRef := hReflect p List.mem_cons_self
  rw [ordinalChainUnion_hodOverStage_eq] at hRef
  exact ⟨δ, hδ, hXδ, hRef⟩

theorem hodOver_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → HereditarilyOrdinalDefinableOver V A) :
    ((HereditarilyOrdinalDefinableOver V A) ⊧/e φ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (hodOverClass A) φ e

theorem hodOver_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((HereditarilyOrdinalDefinableOver V A)↓[ℒₛₑₜ] ⊧ σ) ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hodOver_eval_iff A σ ![]

end
end FFL.FirstOrder.SetTheory

/-! ### HODOverZF -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### `HOD(A) ⊧ ZF`

For any set `A` in any model of pure `ZF`, the transitive class `HOD(A)` satisfies full `ZF`
(`hodOver_modelsZF`):
- Transitivity (`hodOverClass_isTransitive`),
- Closure under all ten Gödel operations (`hodOver_isClosedUnderGodelOperations`),
- `V_α ∩ HOD(A) ∈ HOD(A)` for every ordinal `α` (`hodOverStage_mem_hodOver`), yielding
  almost-universality and Lévy reflection along the continuous transitive chain
  `α ↦ V_α ∩ HOD(A)`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Relative Power Set, Separation, and Replacement in `HOD(A)` -/

/-- The relative power set `℘(X) ∩ HOD(A)`. -/
noncomputable def hodOverPower (A X : V) : V :=
  sep (℘ X) (IsHereditarilyOrdinalDefinableOver A) (IsHereditarilyOrdinalDefinableOver.definable A)

@[simp] theorem mem_hodOverPower {A X Y : V} :
    Y ∈ hodOverPower A X ↔ Y ⊆ X ∧ IsHereditarilyOrdinalDefinableOver A Y := by
  simp only [hodOverPower, mem_sep_iff, mem_power_iff]

theorem mem_hodOverPower_iff_of_hodOver {A X Y : V}
    (hY : IsHereditarilyOrdinalDefinableOver A Y) :
    Y ∈ hodOverPower A X ↔ Y ⊆ X := by
  simp only [mem_hodOverPower, hY, and_true]

theorem IsHereditarilyOrdinalDefinableOver.hodOverPower {A X : V}
    (hX : IsHereditarilyOrdinalDefinableOver A X) :
    IsHereditarilyOrdinalDefinableOver A (SetTheory.hodOverPower A X) := by
  have hSubStage : SetTheory.hodOverPower A X ⊆ hodOverStage A (succ (rank X)) := by
    intro Y hY
    obtain ⟨hYX, hYH⟩ := mem_hodOverPower.mp hY
    apply mem_hodOverStage.mpr
    refine ⟨?_, hYH⟩
    rw [cumulativeHierarchy_succ (rank_isOrdinal X)]
    exact mem_power_iff.mpr (subset_trans hYX (subset_cumulativeHierarchy_rank X))
  obtain ⟨P, hPH, hPSpec⟩ := (hodOver_isClosedUnderGodelOperations A).exists_bounded_separation
    isSubsetOf isSubsetOf_membershipBounded
    (hodOverStage_mem_hodOver A (rank_isOrdinal X).succ) ![X]
    (Fin.cases hX (fun i ↦ Fin.elim0 i))
  have hEq : P = SetTheory.hodOverPower A X := by
    apply mem_ext
    intro Y
    rw [hPSpec Y, mem_hodOverPower]
    have hSubEval : Semiformula.Evalb (M := V) (Y :> ![X]) isSubsetOf ↔ Y ⊆ X := by
      have hVec : (Y :> ![X]) = ![Y, X] := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.cases with
          | zero => rfl
          | succ k => exact Fin.elim0 k
      rw [hVec]
      exact Defined.eval_iff (M := V) (φ := isSubsetOf) ![Y, X]
    rw [hSubEval]
    exact ⟨fun ⟨hYStage, hYX⟩ ↦ ⟨hYX, (mem_hodOverStage.mp hYStage).2⟩,
      fun ⟨hYX, hYH⟩ ↦ ⟨hSubStage Y (mem_hodOverPower.mpr ⟨hYX, hYH⟩), hYX⟩⟩
  exact hEq ▸ hPH

private def hodOverSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def hodOverSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (hodOverSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_hodOverSepBoundMap {n m : ℕ} (M : V)
    (φ : Semisentence ℒₛₑₜ n) (b : Fin n → Fin m)
    (e : Fin m → V) (he : ∀ i, e i ∈ M) :
    evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
  let : SetStructure {x : V // x ∈ M} := submodel {x : V | x ∈ M}
  let eM : Fin m → {x : V // x ∈ M} := fun i ↦ ⟨e i, he i⟩
  have hLeft : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      evalInSet M e Empty.elim ((Rew.map b (id : Empty → Empty)) ▹ φ) := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M ((Rew.map b (id : Empty → Empty)) ▹ φ) eM Empty.elim
  have hRight : Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ ↔
      evalInSet M (e ∘ b) Empty.elim φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      evalInSet_iff_subtype M φ (eM ∘ b) Empty.elim
  have hMap : Semiformula.Evalb (M := {x : V // x ∈ M}) eM
      ((Rew.map b (id : Empty → Empty)) ▹ φ) ↔
      Semiformula.Evalb (M := {x : V // x ∈ M}) (eM ∘ b) φ := by
    simpa only [Function.comp_def, Empty.eq_elim] using
      Semiformula.eval_map (M := {x : V // x ∈ M})
        b (id : Empty → Empty) eM Empty.elim φ
  exact hLeft.symm.trans (hMap.trans hRight)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem hodOverSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (hodOverSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ hodOverSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (hodOverSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_hodOverSepBoundMap M φ (hodOverSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

private theorem exists_hodOverStage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ hodOverStage A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hα0 : IsOrdinal (succ (rank (e 0))) := (rank_isOrdinal (e 0)).succ
    have hMax : IsOrdinal (succ (rank (e 0)) ∪ β) := by
      let := hα0; let := hβ; exact IsOrdinal.union
    refine ⟨succ (rank (e 0)) ∪ β, hMax, fun i ↦ ?_⟩
    exact Fin.cases
      (hodOverStage_mono A hα0 hMax (subset_union_left _ _) _
        (mem_hodOverStage.mpr ⟨mem_cumulativeHierarchy_succ_rank (e 0), he 0⟩))
      (fun j ↦ hodOverStage_mono A hβ hMax (subset_union_right _ _) _ (hTail j)) i

theorem exists_hodOver_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableOver A X) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsHereditarilyOrdinalDefinableOver A) (z :> e) φ := by
  obtain ⟨α, hα, hParams⟩ := exists_hodOverStage_of_finite A (X :> e) (Fin.cases hX he)
  obtain ⟨δ, hδ, hStageSub, hReflect⟩ := exists_hodOverStage_reflecting_formula_limit A φ
    (hodOverStage A α) (fun x hx ↦ (mem_hodOverStage.mp hx).2)
  have hXδ : X ∈ hodOverStage A δ := hStageSub X (hParams 0)
  have heδ (i : Fin n) : e i ∈ hodOverStage A δ := hStageSub (e i) (hParams i.succ)
  obtain ⟨Y, hYH, hYSpec⟩ := (hodOver_isClosedUnderGodelOperations A).exists_setFormula_separation
    (hodOverSepFormula φ) (hodOverStage_mem_hodOver A hδ.1) (X :> e) (Fin.cases hX he)
  refine ⟨Y, hYH, fun z ↦ ?_⟩
  rw [hYSpec z]
  constructor
  · rintro ⟨hzδ, hzEval⟩
    obtain ⟨hzX, hφδ⟩ := (hodOverSepFormula_eval (hodOverStage A δ) X φ e hXδ heδ z hzδ).mp hzEval
    exact ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mp hφδ⟩
  · rintro ⟨hzX, hφ⟩
    have hzδ : z ∈ hodOverStage A δ := (hodOverStage_isTransitive A hδ.1).transitive X hXδ z hzX
    exact ⟨hzδ, (hodOverSepFormula_eval (hodOverStage A δ) X φ e hXδ heδ z hzδ).mpr
      ⟨hzX, (hReflect (z :> e) (Fin.cases hzδ heδ)).mpr hφ⟩⟩

theorem exists_hodOver_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsHereditarilyOrdinalDefinableOver A (e i))
    {X : V} (hX : IsHereditarilyOrdinalDefinableOver A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsHereditarilyOrdinalDefinableOver A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ) :
    ∃ Y : V, IsHereditarilyOrdinalDefinableOver A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsHereditarilyOrdinalDefinableOver A y ∧ ∃ x ∈ X,
        evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsHereditarilyOrdinalDefinableOver A y ∧
    evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsHereditarilyOrdinalDefinableOver A)
        (IsHereditarilyOrdinalDefinableOver.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsHereditarilyOrdinalDefinableOver A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨B, hB⟩ := collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsHereditarilyOrdinalDefinableOver A y ∧
      ∃ x ∈ X, evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> e) φ := by
    constructor
    · intro hy
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
      obtain ⟨hMem, hRxy⟩ := mem_sep_iff.mp hxy
      obtain ⟨hx, _⟩ := kpair_mem_iff.mp hMem
      simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hRxy
      exact ⟨hRxy.1, x, hx, hRxy.2⟩
    · rintro ⟨hy, x, hx, hφ⟩
      obtain ⟨y', hy'B, hRy'⟩ := hB x hx
      have hyEq : y = y' := (hUnique x hx).unique ⟨hy, hφ⟩ hRy'
      subst hyEq
      refine mem_range_iff.mpr ⟨x, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy'B⟩, ?_⟩⟩
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRy'
  obtain ⟨B, hBH, hBound⟩ := hodOver_almostUniversal A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYH, hY⟩ := exists_hodOver_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he) hBH
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyB, hyImage⟩ := (hY y).mp hy
      have hyH := hBH.mem hyB
      obtain ⟨x, _, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (hodOverClass A)
          φ X e hX he y hyH).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyH, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyH, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      exact (hY y).mpr ⟨hBound y hy,
        (evalInClass_relationalImageFormula (hodOverClass A)
          φ X e hX he y hyH).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYH, hRangeSpec⟩

/-! ### `HOD(A) ⊧ ZF` -/

theorem hodOver_modelsSeparation (A : V) (φ : Semiproposition ℒₛₑₜ 1) :
    (HereditarilyOrdinalDefinableOver V A)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := HereditarilyOrdinalDefinableOver V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := hodOver_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_hodOver_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

theorem hodOver_modelsZermelo (A : V) : (HereditarilyOrdinalDefinableOver V A)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := HereditarilyOrdinalDefinableOver V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := hodOverClass A)
      (fun a ha b hb ↦ hodOverClass_isTransitive A a ha b hb) x y
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, isHereditarilyOrdinalDefinableOver_empty A⟩, fun y hy ↦ not_mem_empty (x :=
        y.val) hy⟩
    | extensionality =>
      suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
        simpa [M, models_iff] using this
      intro x y
      constructor
      · rintro rfl; exact fun _ ↦ Iff.rfl
      · intro h
        apply Subtype.ext
        exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
          ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
    | pairing =>
      suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
        simpa [M, models_iff] using this
      intro x y
      refine ⟨⟨doubleton x.val y.val, x.property.doubleton y.property⟩, ?_⟩
      intro w
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
        simpa [M, models_iff] using this
      intro x
      refine ⟨⟨⋃ˢ x.val, (hodOver_isClosedUnderGodelOperations A).sUnion x.property⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def, closedSetTermIndex] using this
      intro x
      refine ⟨⟨hodOverPower A x.val, x.property.hodOverPower⟩, ?_⟩
      intro z
      exact (mem_hodOverPower_iff_of_hodOver z.property).trans (hSub z x).symm
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty, closedSetTermIndex] using this
      refine ⟨⟨ω, isHereditarilyOrdinalDefinableOver_omega A⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, e.property.mem hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            rcases (hSucc ⟨z, x'.property.mem hz⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, x.property.mem hz⟩).mpr (Or.inr hz)
        change x'.val ∈ (ω : V)
        rw [hSuccVal]
        exact ω_succ_closed hx
    | foundation =>
      suffices ∀ x : M, (∃ z : M, z ∈ x) →
          ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
        simpa [M, models_iff, isNonempty_def] using this
      intro x hx
      let : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
      obtain ⟨y, hyx, hMin⟩ := foundation x.val
      exact ⟨⟨y, x.property.mem hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · rcases hSep with ⟨φ⟩
    exact hodOver_modelsSeparation A φ

theorem hodOver_modelsReplacement (A : V) (φ : Semiproposition ℒₛₑₜ 2) :
    (HereditarilyOrdinalDefinableOver V A)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := HereditarilyOrdinalDefinableOver V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := hodOver_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsHereditarilyOrdinalDefinableOver A y ∧
      evalInClass (IsHereditarilyOrdinalDefinableOver A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_hodOver_replacement A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- **`HOD(A) ⊧ ZF`**: for any set `A` in ambient pure `ZF`, `HOD(A)` satisfies full `ZF`. -/
theorem hodOver_modelsZF (A : V) : (HereditarilyOrdinalDefinableOver V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with hZ | hRepl
  · exact models_theory_iff.mp (hodOver_modelsZermelo A) _ hZ
  · rcases hRepl with ⟨φ⟩
    exact hodOver_modelsReplacement A φ

theorem hodOver_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsHereditarilyOrdinalDefinableOver A) ![] σ :=
  (hodOver_modelsSentence_iff A σ).mp (models_theory_iff.mp (hodOver_modelsZF A) _ hσ)

end
end FFL.FirstOrder.SetTheory
