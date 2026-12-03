module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Model.Reflection
public import Foundation.FirstOrder.SetTheory.Model.Transitive
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski
public import Foundation.FirstOrder.SetTheory.TransitiveClosure

/-!
# Constructible Universe L(A) and Inner Model Equality

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ConstructibleOverHierarchy -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Constructible Hierarchy over a Transitive Closure `L(A)`

We first develop the general constructible hierarchy `constructibleFromHierarchy T α` starting
from an arbitrary seed set `T`:
- `L_0(T) = T`,
- `L_{α+1}(T) = Def(L_α(T))`,
- `L_δ(T) = ⋃_{β < δ} L_β(T)` for limit ordinals `δ`,

and prove that whenever `T` is transitive:
- every stage `L_α(T)` is transitive,
- the stages form a cumulative continuous transitive chain containing `T` as a subset of `L_0(T)`
  and as a member of `L_1(T)`,
- every ordinal `α` satisfies `α ⊆ L_α(T)` and `α ∈ L_{α+1}(T)`,
- the union class `IsConstructibleFrom T` is transitive and satisfies Lévy reflection.

We then define the standard constructible hierarchy over an arbitrary set `A`,
`constructibleOverHierarchy A α := constructibleFromHierarchy (transitiveClosure {A}) α`,
whose initial stage is the transitive closure of `{A}` (`insert A (transitiveClosure A)`, the
smallest transitive set containing `A` as a member). Thus for **every** set `A` (without
requiring `A` to be transitive):
- every stage `L_α(A)` is transitive and the class `L(A)` is transitive,
- `A ∈ L_0(A) ⊆ L(A)`, `A ⊆ L_0(A)`, and `transitiveClosure A ∈ L_1(A) ⊆ L(A)`.

In addition, specializing `constructibleFromHierarchy` to `T = transitiveClosure A` directly
gives transitivity and all stage properties for the hierarchy starting at `transitiveClosure A`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable abbrev transitiveClosure (x : V) : V := TransitiveClosure.transClosure x
noncomputable abbrev unionIterate (x n : V) : V := TransitiveClosure.itersUnion.result ![x] n

theorem subset_transitiveClosure (A : V) : A ⊆ transitiveClosure A :=
  TransitiveClosure.self_subset_transClosure

theorem transitiveClosure.isTransitive (A : V) : IsTransitive (transitiveClosure A) :=
  TransitiveClosure.isTransitive_transClosure

theorem transitiveClosure_minimal {A B : V} (hB : IsTransitive B) (hAB : A ⊆ B) :
    transitiveClosure A ⊆ B := fun z hz ↦
  let ⟨_, hn, hzn⟩ := TransitiveClosure.mem_transClosure_iff.mp hz
  TransitiveClosure.itersUnion_subset_of_isTransitive hAB hB hn z hzn

theorem mem_transitiveClosure {A y : V} :
    y ∈ transitiveClosure A ↔ ∃ n ∈ (ω : V), y ∈ unionIterate A n :=
  TransitiveClosure.mem_transClosure_iff

theorem transitiveClosure_eq_self {A : V} (hA : IsTransitive A) : transitiveClosure A = A :=
  TransitiveClosure.transClosure_eq_self_iff.mpr hA

theorem unionIterate_zero (A : V) : unionIterate A (0 : V) = A :=
  TransitiveClosure.itersUnion.result_zero ![A]

theorem unionIterate_succ (A : V) {n : V} (hn : n ∈ (ω : V)) :
    unionIterate A (succ n) = ⋃ˢ unionIterate A n :=
  TransitiveClosure.itersUnion.result_succ ![A] hn

instance unionIterate.definable_right (A : V) : ℒₛₑₜ-function₁[V] (unionIterate A) := by
  refine ⟨⟨TransitiveClosure.itersUnionBlueprint.resultDef.emb/[#0, #1, &A], ?_⟩⟩
  intro v
  have hEnv : Semiterm.val v id ∘ (![#0, #1, &A] : Fin 3 → Semiterm ℒₛₑₜ V 2) =
      v 0 :> v 1 :> ![A] := by
    funext i
    fin_cases i <;> rfl
  rw [Semiformula.eval_substs, Semiformula.eval_emb, hEnv]
  exact TransitiveClosure.itersUnion.result_defined (V := V).eval_iff (v 0 :> v 1 :> ![A])

/-! ### Transitive Closure of `{A}` -/

theorem transitiveClosure_singleton_eq_insert (A : V) :
    transitiveClosure (SetTheory.singleton A) = insert A (transitiveClosure A) := by
  have hInsTrans : IsTransitive (insert A (transitiveClosure A)) := by
    refine ⟨?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with hEq | hxTC
    · rw [hEq] at hy
      exact mem_insert.mpr (Or.inr (subset_transitiveClosure A y hy))
    · exact mem_insert.mpr (Or.inr ((transitiveClosure.isTransitive A).transitive x hxTC y hy))
  apply subset_antisymm
  · apply transitiveClosure_minimal hInsTrans
    intro x hx
    rw [mem_singleton_iff.mp hx]
    exact mem_insert.mpr (Or.inl rfl)
  · have hAMem : A ∈ transitiveClosure (SetTheory.singleton A) :=
      subset_transitiveClosure (SetTheory.singleton A) A (mem_singleton_iff.mpr rfl)
    have hASub : A ⊆ transitiveClosure (SetTheory.singleton A) :=
      (transitiveClosure.isTransitive (SetTheory.singleton A)).transitive A hAMem
    have hTCSub : transitiveClosure A ⊆ transitiveClosure (SetTheory.singleton A) :=
      transitiveClosure_minimal inferInstance hASub
    intro x hx
    rcases mem_insert.mp hx with rfl | hxTC
    · exact hAMem
    · exact hTCSub x hxTC

theorem mem_transitiveClosure_singleton_self (A : V) :
    A ∈ transitiveClosure (SetTheory.singleton A) :=
  subset_transitiveClosure (SetTheory.singleton A) A (mem_singleton_iff.mpr rfl)

theorem subset_transitiveClosure_singleton (A : V) :
    A ⊆ transitiveClosure (SetTheory.singleton A) :=
  (transitiveClosure.isTransitive (SetTheory.singleton A)).transitive A
    (mem_transitiveClosure_singleton_self A)

theorem transitiveClosure_subset_transitiveClosure_singleton (A : V) :
    transitiveClosure A ⊆ transitiveClosure (SetTheory.singleton A) :=
  transitiveClosure_minimal inferInstance (subset_transitiveClosure_singleton A)

theorem rank_mem_rank_of_mem_transitiveClosure {A x : V} (hx : x ∈ transitiveClosure A) :
    rank x ∈ rank A := by
  have hStep : ∀ n ∈ (ω : V), ∀ y ∈ unionIterate A n, rank y ∈ rank A := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ y ∈ unionIterate A n, rank y ∈ rank A) (by zdef)
    · intro y hy
      rw [unionIterate_zero] at hy
      exact rank_lt_of_mem hy
    · intro n hn ih y hy
      rw [unionIterate_succ A hn] at hy
      obtain ⟨z, hzn, hyz⟩ := mem_sUnion_iff.mp hy
      exact (rank_isOrdinal A).transitive (rank z) (ih z hzn) (rank y) (rank_lt_of_mem hyz)
  obtain ⟨n, hn, hxn⟩ := mem_transitiveClosure.mp hx
  exact hStep n hn x hxn

theorem not_mem_transitiveClosure_self (A : V) : A ∉ transitiveClosure A := fun h ↦
  mem_irrefl (rank A) (rank_mem_rank_of_mem_transitiveClosure h)

/-! ### Constructible Hierarchy Starting from a Seed Set `T` -/

/-- The constructible hierarchy starting from an arbitrary initial set `T`:
`L_0(T) = T`, `L_{α+1}(T) = Def(L_α(T))`, and `L_δ(T) = ⋃_{β < δ} L_β(T)` at limits. -/
noncomputable def constructibleFromHierarchy (T α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep T definablePowerSet) α

instance constructibleFromHierarchy.definable_two :
    ℒₛₑₜ-function₂[V] constructibleFromHierarchy :=
  IsOrdinal.transfiniteRecursionValueFnVar_definable
    (Φ := fun T ↦ IsOrdinal.SuccLimitRecursionStep T definablePowerSet)
    (IsOrdinal.succLimitRecursionStep_definable_varInit definablePowerSet
      definablePowerSet.definable)

instance constructibleFromHierarchy.definable (T : V) :
    ℒₛₑₜ-function₁[V] (constructibleFromHierarchy T) := by
  zdef

@[simp] theorem constructibleFromHierarchy_zero (T : V) :
    constructibleFromHierarchy T (0 : V) = T :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    T definablePowerSet definablePowerSet.definable

theorem constructibleFromHierarchy_succ (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T (succ α) = definablePowerSet (constructibleFromHierarchy T α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    T definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleFromHierarchy_limit (T : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleFromHierarchy T α ↔ ∃ β ∈ α, x ∈ constructibleFromHierarchy T β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    T definablePowerSet definablePowerSet.definable hα

theorem mem_constructibleFromHierarchy_succ (T : V) {α x : V} (hα : IsOrdinal α) :
    x ∈ constructibleFromHierarchy T (succ α) ↔
      IsSetDefinableSubset (constructibleFromHierarchy T α) x := by
  rw [constructibleFromHierarchy_succ T hα]
  exact mem_definablePowerSet

@[simp] theorem constructibleFromHierarchy_empty (α : V) :
    constructibleFromHierarchy (∅ : V) α = constructibleHierarchy α := rfl

/-- When the initial seed `T` is transitive, every stage `L_α(T)` is transitive. -/
theorem constructibleFromHierarchy_isTransitive {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsTransitive (constructibleFromHierarchy T α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (constructibleFromHierarchy T α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (constructibleFromHierarchy T α)) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, constructibleFromHierarchy_zero]
      exact hT
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, constructibleFromHierarchy_succ T ho]
      exact definablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_constructibleFromHierarchy_limit T hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_constructibleFromHierarchy_limit T hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem constructibleFromHierarchy_subset_succ {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T (succ α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact (constructibleFromHierarchy_isTransitive hT hα).subset_definablePowerSet

theorem constructibleFromHierarchy_succ_subset_power (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T (succ α) ⊆ ℘ (constructibleFromHierarchy T α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact definablePowerSet_subset_power _

theorem constructibleFromHierarchy_subset_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β, constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β)
      (by zdef)
    intro β ih α hα
    by_cases hz : β.val = 0
    · rw [hz] at hα
      exact (not_mem_empty hα).elim
    by_cases hs : ∃ γ, β.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ β.val := by rw [he]; simp
      have ho := β.ordinal.of_mem hg
      rw [he] at hα ⊢
      rcases mem_succ_iff.mp hα with rfl | hαγ
      · exact constructibleFromHierarchy_subset_succ hT ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (constructibleFromHierarchy_subset_succ hT ho)
    · have hl : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (β.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      exact fun x hx ↦ (mem_constructibleFromHierarchy_limit T hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem constructibleFromHierarchy_mono {T α β : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleFromHierarchy T α ⊆ constructibleFromHierarchy T β := by
  let := hα
  let := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact constructibleFromHierarchy_subset_of_mem hT hβ hm

theorem constructibleFromHierarchy_mem_succ (T : V) {α : V} (hα : IsOrdinal α) :
    constructibleFromHierarchy T α ∈ constructibleFromHierarchy T (succ α) := by
  rw [constructibleFromHierarchy_succ T hα]
  exact mem_definablePowerSet_self _

theorem constructibleFromHierarchy_mem_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ∈ constructibleFromHierarchy T β := by
  let := hβ
  let := hβ.of_mem hαβ
  exact constructibleFromHierarchy_mono hT (IsOrdinal.succ (α := α)) hβ
    (Ordinal.subset_succ_iff.mpr hαβ) _ (constructibleFromHierarchy_mem_succ T inferInstance)

theorem constructibleFromHierarchy_ssubset_of_mem {T α β : V}
    (hT : IsTransitive T) (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    constructibleFromHierarchy T α ⊊ constructibleFromHierarchy T β := by
  refine ⟨constructibleFromHierarchy_subset_of_mem hT hβ hαβ, ?_⟩
  intro he
  have hm := constructibleFromHierarchy_mem_of_mem hT hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

theorem subset_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    T ⊆ constructibleFromHierarchy T α := by
  simpa only [constructibleFromHierarchy_zero] using
    constructibleFromHierarchy_mono hT IsOrdinal.zero hα (by rw [zero_def]; exact empty_subset α)

theorem mem_constructibleFromHierarchy_succ_zero (T : V) :
    T ∈ constructibleFromHierarchy T (succ (0 : V)) := by
  simpa only [constructibleFromHierarchy_zero] using
    constructibleFromHierarchy_mem_succ T (IsOrdinal.zero (V := V))

/-- For any transitive set `M` and ordinal `β ⊆ M`, `β` already belongs to `Def(M)`:
either `β ∈ M ⊆ Def(M)`, or `β = ordinalPart M ∈ Def(M)`. -/
private theorem ordinal_mem_definablePowerSet_of_subset {M β : V}
    (hM : IsTransitive M) (hβ : IsOrdinal β) (hSub : β ⊆ M) :
    β ∈ definablePowerSet M := by
  by_cases hβM : β ∈ M
  · exact hM.subset_definablePowerSet β hβM
  · have hPart : ordinalPart M = β := by
      apply mem_ext
      intro γ
      rw [mem_ordinalPart]
      constructor
      · rintro ⟨hγM, hγ⟩
        let := hγ
        let := hβ
        rcases IsOrdinal.mem_trichotomy (α := γ) (β := β) with hLt | rfl | hGt
        · exact hLt
        · exact (hβM hγM).elim
        · exact (hβM (hM.transitive γ hγM β hGt)).elim
      · intro hγβ
        exact ⟨hSub γ hγβ, hβ.of_mem hγβ⟩
    simpa only [hPart] using hM.ordinalPart_mem_definablePowerSet

/-- Every ordinal `α` is a subset of `L_α(T)` for any transitive seed `T`. -/
theorem ordinal_subset_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    α ⊆ constructibleFromHierarchy T α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ constructibleFromHierarchy T α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ⊆ constructibleFromHierarchy T α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, zero_def]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hTrans := constructibleFromHierarchy_isTransitive hT hβ
      have hβNext : β ∈ definablePowerSet (constructibleFromHierarchy T β) :=
        ordinal_mem_definablePowerSet_of_subset hTrans hβ hPrev
      rw [he, constructibleFromHierarchy_succ T hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact hTrans.subset_definablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_constructibleFromHierarchy_limit T hLimit).mpr
        ⟨succ x, hsx, ih ⟨succ x, hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α, hα⟩

/-- Every ordinal `α` belongs to `L_{α+1}(T)` for any transitive seed `T`. -/
theorem ordinal_mem_constructibleFromHierarchy_succ {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    α ∈ constructibleFromHierarchy T (succ α) :=
  ordinal_subset_constructibleFromHierarchy hT hα.succ α (mem_succ_self α)

theorem constructibleFromHierarchy_isContinuousTransitiveChain {T : V} (hT : IsTransitive T) :
    IsContinuousTransitiveChain (constructibleFromHierarchy T) :=
  ⟨fun _ hα ↦ constructibleFromHierarchy_isTransitive hT hα,
    fun _ _ hα hβ h ↦ constructibleFromHierarchy_mono hT hα hβ h,
    fun _ hδ _ ↦ mem_constructibleFromHierarchy_limit T hδ⟩

/-! ### The Class `L(T)` Generated from a Seed `T` -/

/-- Membership in the class `L(T) = ⋃_{α ∈ Ord} L_α(T)`. -/
def IsConstructibleFrom (T x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ constructibleFromHierarchy T α

instance IsConstructibleFrom.definable (T : V) :
    ℒₛₑₜ-predicate[V] (IsConstructibleFrom T) :=
  ordinalChainUnion.definable (constructibleFromHierarchy T)

def constructibleFromClass (T : V) : Set V := {x | IsConstructibleFrom T x}

/-- The induced membership structure on `L(T)`. -/
abbrev ConstructibleFrom (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (T : V) := {x : V // IsConstructibleFrom T x}

instance constructibleFromSetStructure (T : V) :
    SetStructure (ConstructibleFrom V T) :=
  submodel (constructibleFromClass T)

@[simp] theorem constructibleFrom_mem_iff {T : V} {x y : ConstructibleFrom V T} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem isConstructibleFrom_of_mem_constructibleFromHierarchy {T α x : V}
    (hα : IsOrdinal α) (hx : x ∈ constructibleFromHierarchy T α) :
    IsConstructibleFrom T x := ⟨α, hα, hx⟩

/-- For any transitive seed `T`, the class `L(T)` is transitive. -/
theorem constructibleFromClass_isTransitive {T : V} (hT : IsTransitive T) :
    IsTransitiveClass (IsConstructibleFrom T) :=
  (constructibleFromHierarchy_isContinuousTransitiveChain hT).transitive_union

theorem IsConstructibleFrom.mem {T x y : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) (hy : y ∈ x) :
    IsConstructibleFrom T y := constructibleFromClass_isTransitive hT x hx y hy

theorem isConstructibleFrom_self (T : V) : IsConstructibleFrom T T :=
  ⟨succ (0 : V), (IsOrdinal.zero (V := V)).succ, mem_constructibleFromHierarchy_succ_zero T⟩

theorem subset_isConstructibleFrom (T : V) : ∀ x ∈ T, IsConstructibleFrom T x :=
  fun x hx ↦ ⟨(0 : V), IsOrdinal.zero, by simpa only [constructibleFromHierarchy_zero] using hx⟩

theorem isConstructibleFrom_of_isOrdinal {T α : V} (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsConstructibleFrom T α :=
  ⟨succ α, hα.succ, ordinal_mem_constructibleFromHierarchy_succ hT hα⟩

theorem isConstructibleFrom_empty {T : V} (hT : IsTransitive T) :
    IsConstructibleFrom T (∅ : V) :=
  isConstructibleFrom_of_isOrdinal hT (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance constructibleFromNonempty (T : V) : Nonempty (ConstructibleFrom V T) :=
  ⟨⟨T, isConstructibleFrom_self T⟩⟩

theorem isConstructibleFrom_omega {T : V} (hT : IsTransitive T) :
    IsConstructibleFrom T (ω : V) :=
  isConstructibleFrom_of_isOrdinal hT inferInstance

theorem isConstructibleFrom_constructibleFromHierarchy (T : V) {α : V} (hα : IsOrdinal α) :
    IsConstructibleFrom T (constructibleFromHierarchy T α) :=
  ⟨succ α, hα.succ, constructibleFromHierarchy_mem_succ T hα⟩

theorem exists_constructibleFromHierarchy_stage_of_subset {T X : V}
    (hT : IsTransitive T) (hX : ∀ x ∈ X, IsConstructibleFrom T x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ constructibleFromHierarchy T α :=
  (constructibleFromHierarchy_isContinuousTransitiveChain hT).exists_stage_of_subset_union
    (constructibleFromHierarchy.definable T) hX

theorem exists_constructibleFromHierarchy_stage_of_finite {T : V} (hT : IsTransitive T) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsConstructibleFrom T (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ constructibleFromHierarchy T α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, hα, hHead⟩ := he 0
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax : IsOrdinal (α ∪ β) := by let := hα; let := hβ; exact IsOrdinal.union
    refine ⟨α ∪ β, hMax, ?_⟩
    intro i
    exact Fin.cases
      (constructibleFromHierarchy_mono hT hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ constructibleFromHierarchy_mono hT hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_constructibleFromHierarchy_stage_for_params {T : V} (hT : IsTransitive T) {n : ℕ}
    (X : V) (hX : IsConstructibleFrom T X) (e : Fin n → V) (he : ∀ i, IsConstructibleFrom T (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ constructibleFromHierarchy T α ∧
      ∀ i, e i ∈ constructibleFromHierarchy T α := by
  obtain ⟨α, hα, h⟩ := exists_constructibleFromHierarchy_stage_of_finite hT (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α, hα, h 0, fun i ↦ h i.succ⟩

theorem exists_constructibleFromHierarchy_reflecting_formula_family_limit {T : V}
    (hT : IsTransitive T) (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsConstructibleFrom T x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ constructibleFromHierarchy T δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (IsConstructibleFrom T)
        (constructibleFromHierarchy T δ) p.formula :=
  (constructibleFromHierarchy_isContinuousTransitiveChain
    hT).exists_reflecting_formula_family_limit_of_subset_union
    (constructibleFromHierarchy.definable T) ps X hβ hX

theorem constructibleFrom_eval_iff (T : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → ConstructibleFrom V T) :
    ((ConstructibleFrom V T) ⊧/e φ) ↔
      evalInClass (IsConstructibleFrom T) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (constructibleFromClass T) φ e

theorem constructibleFrom_modelsSentence_iff (T : V) (σ : Sentence ℒₛₑₜ) :
    ((ConstructibleFrom V T)↓[ℒₛₑₜ] ⊧ σ) ↔ evalInClass (IsConstructibleFrom T) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using
    constructibleFrom_eval_iff T σ ![]

/-! ### The Standard Hierarchy `L(A)` Starting from `TC({A})` -/

/-- The constructible hierarchy `L_α(A)` starting from the transitive closure of `{A}`
(`insert A (transitiveClosure A)`), so that `A ∈ L_0(A)` for every set `A`. -/
noncomputable def constructibleOverHierarchy (A α : V) : V :=
  constructibleFromHierarchy (transitiveClosure (SetTheory.singleton A)) α

instance constructibleOverHierarchy.definable_two :
    ℒₛₑₜ-function₂[V] constructibleOverHierarchy := by
  unfold constructibleOverHierarchy
  zdef

instance constructibleOverHierarchy.definable (A : V) :
    ℒₛₑₜ-function₁[V] (constructibleOverHierarchy A) := by
  unfold constructibleOverHierarchy
  zdef

@[simp] theorem constructibleOverHierarchy_zero (A : V) :
    constructibleOverHierarchy A (0 : V) = transitiveClosure (SetTheory.singleton A) :=
  constructibleFromHierarchy_zero _

theorem constructibleOverHierarchy_zero_eq_insert (A : V) :
    constructibleOverHierarchy A (0 : V) = insert A (transitiveClosure A) := by
  rw [constructibleOverHierarchy_zero, transitiveClosure_singleton_eq_insert]

theorem constructibleOverHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    constructibleOverHierarchy A (succ α) = definablePowerSet (constructibleOverHierarchy A α) :=
  constructibleFromHierarchy_succ _ hα

theorem mem_constructibleOverHierarchy_limit (A : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ constructibleOverHierarchy A α ↔ ∃ β ∈ α, x ∈ constructibleOverHierarchy A β :=
  mem_constructibleFromHierarchy_limit _ hα

/-- Every stage `L_α(A)` is transitive. -/
theorem constructibleOverHierarchy_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleOverHierarchy A α) :=
  constructibleFromHierarchy_isTransitive (transitiveClosure.isTransitive _) hα

theorem constructibleOverHierarchy_mono (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    constructibleOverHierarchy A α ⊆ constructibleOverHierarchy A β :=
  constructibleFromHierarchy_mono (transitiveClosure.isTransitive _) hα hβ hαβ

theorem mem_constructibleOverHierarchy_zero_self (A : V) :
    A ∈ constructibleOverHierarchy A (0 : V) := by
  rw [constructibleOverHierarchy_zero]
  exact mem_transitiveClosure_singleton_self A

theorem mem_constructibleOverHierarchy_self (A : V) {α : V} (hα : IsOrdinal α) :
    A ∈ constructibleOverHierarchy A α :=
  subset_constructibleFromHierarchy (transitiveClosure.isTransitive _) hα A
    (mem_transitiveClosure_singleton_self A)

theorem transitiveClosure_mem_constructibleOverHierarchy_succ_zero (A : V) :
    transitiveClosure A ∈ constructibleOverHierarchy A (succ (0 : V)) := by
  rw [constructibleOverHierarchy_succ A IsOrdinal.zero, constructibleOverHierarchy_zero]
  let φ : Semisentence ℒₛₑₜ 2 := .nrel Language.Set.Rel.eq ![#0, #1]
  apply mem_definablePowerSet_of_evalInSet φ ![A]
    (Fin.cases (mem_transitiveClosure_singleton_self A) (fun i ↦ Fin.elim0 i))
    (transitiveClosure_subset_transitiveClosure_singleton A)
  intro x hx
  rw [transitiveClosure_singleton_eq_insert] at hx
  simp only [φ, evalInSet_nrel_iff]
  change x ∈ transitiveClosure A ↔ x ≠ A
  constructor
  · intro hxTC hEq
    exact not_mem_transitiveClosure_self A (hEq ▸ hxTC)
  · intro hNe
    rcases mem_insert.mp hx with hEq | hxTC
    · exact (hNe hEq).elim
    · exact hxTC

/-- Membership in `L(A) = ⋃_{α ∈ Ord} L_α(A)`. -/
def IsConstructibleOver (A x : V) : Prop :=
  IsConstructibleFrom (transitiveClosure (SetTheory.singleton A)) x

instance IsConstructibleOver.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsConstructibleOver A) :=
  IsConstructibleFrom.definable _

def constructibleOverClass (A : V) : Set V := {x | IsConstructibleOver A x}

/-- The induced membership structure on `L(A)`. -/
abbrev ConstructibleOver (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (A : V) := {x : V // IsConstructibleOver A x}

instance constructibleOverSetStructure (A : V) :
    SetStructure (ConstructibleOver V A) :=
  submodel (constructibleOverClass A)

/-- `L(A)` is a transitive class. -/
theorem constructibleOverClass_isTransitive (A : V) :
    IsTransitiveClass (IsConstructibleOver A) :=
  constructibleFromClass_isTransitive (transitiveClosure.isTransitive _)

theorem IsConstructibleOver.mem {A x y : V} (hx : IsConstructibleOver A x) (hy : y ∈ x) :
    IsConstructibleOver A y := constructibleOverClass_isTransitive A x hx y hy

/-- `L(A)` contains `A` as an element (`A ∈ L_0(A) ⊆ L(A)`). -/
theorem isConstructibleOver_self (A : V) : IsConstructibleOver A A :=
  ⟨(0 : V), IsOrdinal.zero, mem_constructibleOverHierarchy_zero_self A⟩

instance constructibleOverNonempty (A : V) : Nonempty (ConstructibleOver V A) :=
  ⟨⟨A, isConstructibleOver_self A⟩⟩

/-- Every element of `A` belongs to `L(A)`. -/
theorem subset_isConstructibleOver (A : V) : ∀ x ∈ A, IsConstructibleOver A x :=
  fun _ hx ↦ (isConstructibleOver_self A).mem hx

/-- `transitiveClosure A` belongs to `L(A)` (already at stage `1`). -/
theorem isConstructibleOver_transitiveClosure (A : V) :
    IsConstructibleOver A (transitiveClosure A) :=
  ⟨succ (0 : V), (IsOrdinal.zero (V := V)).succ,
    transitiveClosure_mem_constructibleOverHierarchy_succ_zero A⟩

/-- Every ordinal belongs to `L(A)`. -/
theorem isConstructibleOver_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsConstructibleOver A α :=
  isConstructibleFrom_of_isOrdinal (transitiveClosure.isTransitive _) hα

/-! ### Direct Specializations for Starting Literally at `transitiveClosure A` -/

theorem constructibleFrom_transitiveClosure_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (constructibleFromHierarchy (transitiveClosure A) α) :=
  constructibleFromHierarchy_isTransitive (transitiveClosure.isTransitive A) hα

theorem constructibleFromClass_transitiveClosure_isTransitive (A : V) :
    IsTransitiveClass (IsConstructibleFrom (transitiveClosure A)) :=
  constructibleFromClass_isTransitive (transitiveClosure.isTransitive A)

theorem subset_isConstructibleFrom_transitiveClosure (A : V) :
    ∀ x ∈ A, IsConstructibleFrom (transitiveClosure A) x :=
  fun x hx ↦ subset_isConstructibleFrom (transitiveClosure A) x (subset_transitiveClosure A x hx)

theorem isConstructibleFrom_transitiveClosure_self_of_isTransitive {A : V} (hA : IsTransitive A) :
    IsConstructibleFrom (transitiveClosure A) A := by
  rw [transitiveClosure_eq_self hA]
  exact isConstructibleFrom_self A

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOverZF -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Zermelo and ZF Satisfaction for `L(T)` and `L(A)`

For any transitive seed set `T`, the class `L(T) = ⋃_{α ∈ Ord} L_α(T)` satisfies full `ZF`
in ambient pure `ZF` (no ambient AC). Specializing to `T = transitiveClosure {A}` gives
`ConstructibleOver V A↓[ℒₛₑₜ] ⊧* 𝗭𝗙` unconditionally for every set `A`, alongside `A ∈ L(A)` and
transitivity of `L(A)`. Specializing to `T = transitiveClosure A` also gives
`ConstructibleFrom V (transitiveClosure A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Elementary Set Operations in `L(T)` -/

theorem IsConstructibleFrom.doubleton {T x y : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) (hy : IsConstructibleFrom T y) :
    IsConstructibleFrom T (SetTheory.doubleton x y) := by
  obtain ⟨α, hα, h⟩ := exists_constructibleFromHierarchy_stage_of_finite hT ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet
      ((.rel Language.Eq.eq ![#0, #1]) ⋎ (.rel Language.Eq.eq ![#0, #2]) :
        Semisentence ℒₛₑₜ 3) ![x, y] h
    · intro z hz
      rcases mem_doubleton_iff.mp hz with rfl | rfl
      · exact h 0
      · exact h 1
    · intro z _hz
      rw [evalInSet_or_iff, evalInSet_rel_iff, evalInSet_rel_iff]
      exact mem_doubleton_iff
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

theorem IsConstructibleFrom.singleton {T x : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) :
    IsConstructibleFrom T (SetTheory.singleton x) := hx.doubleton hT hx

theorem IsConstructibleFrom.sUnion {T x : V} (hT : IsTransitive T)
    (hx : IsConstructibleFrom T x) :
    IsConstructibleFrom T (⋃ˢ x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  have hTrans := constructibleFromHierarchy_isTransitive hT hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃¹ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
        (.rel Language.Set.Rel.mem ![#1, #0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ constructibleFromHierarchy T α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w, hTrans.transitive x hxα w hw, hw, hz⟩
      · rintro ⟨w, _hwα, hw, hz⟩
        exact mem_sUnion_iff.mpr ⟨w, hw, hz⟩
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

/-! ### Relative Power Set in `L(T)` -/

/-- The power set `℘(X) ∩ L(T)`. -/
noncomputable def constructibleFromPower (T X : V) : V :=
  sep (℘ X) (IsConstructibleFrom T) (IsConstructibleFrom.definable T)

@[simp] theorem mem_constructibleFromPower {T X Y : V} :
    Y ∈ constructibleFromPower T X ↔ Y ⊆ X ∧ IsConstructibleFrom T Y := by
  simp only [constructibleFromPower, mem_sep_iff, mem_power_iff]

theorem mem_constructibleFromPower_iff_of_constructibleFrom {T X Y : V}
    (hY : IsConstructibleFrom T Y) :
    Y ∈ constructibleFromPower T X ↔ Y ⊆ X := by
  simp only [mem_constructibleFromPower, hY, and_true]

theorem IsConstructibleFrom.constructibleFromPower {T X : V} (hT : IsTransitive T)
    (hX : IsConstructibleFrom T X) :
    IsConstructibleFrom T (SetTheory.constructibleFromPower T X) := by
  have hSeed : ∀ Y ∈ insert X (SetTheory.constructibleFromPower T X),
      IsConstructibleFrom T Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_constructibleFromPower.mp hY).2
  obtain ⟨α, hα, hBound⟩ := exists_constructibleFromHierarchy_stage_of_subset hT hSeed
  have hXα : X ∈ constructibleFromHierarchy T α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : SetTheory.constructibleFromPower T X ⊆ constructibleFromHierarchy T α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := constructibleFromHierarchy_isTransitive hT hα
  have hDef : SetTheory.constructibleFromPower T X ∈
      definablePowerSet (constructibleFromHierarchy T α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsConstructibleFrom T Y :=
      isConstructibleFrom_of_mem_constructibleFromHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y, X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (constructibleFromHierarchy T α) ![Y, X] Empty.elim isSubsetOf ↔
        Y ⊆ X := by
      simpa only [Defined.eval_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hAbs
    exact (mem_constructibleFromPower_iff_of_constructibleFrom hY).trans hSubset.symm
  refine ⟨succ α, hα.succ, ?_⟩
  rw [constructibleFromHierarchy_succ T hα]
  exact hDef

/-! ### Separation and Replacement in `L(T)` -/

private def seedSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def seedSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (seedSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_seedSepBoundMap {n m : ℕ} (M : V)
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
private theorem seedSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (seedSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ seedSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (seedSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_seedSepBoundMap M φ (seedSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

theorem exists_constructibleFrom_separation {T : V} (hT : IsTransitive T) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsConstructibleFrom T (e i)) {X : V} (hX : IsConstructibleFrom T X) :
    ∃ Y : V, IsConstructibleFrom T Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsConstructibleFrom T) (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass (IsConstructibleFrom T) (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsConstructibleFrom T) (IsConstructibleFrom.definable T) φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass (IsConstructibleFrom T) (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_constructibleFromHierarchy_stage_for_params hT X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_constructibleFromHierarchy_reflecting_formula_family_limit hT [p]
      (constructibleFromHierarchy T α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ constructibleFromHierarchy T δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ constructibleFromHierarchy T δ := hStage (e i) (heα i)
  have hRef := hReflect p List.mem_cons_self
  have hTrans := constructibleFromHierarchy_isTransitive hT hδ.1
  have hYδ : Y ⊆ constructibleFromHierarchy T δ := fun z hz ↦
    hTrans.transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (constructibleFromHierarchy T δ) := by
    apply mem_definablePowerSet_of_evalInSet (seedSepFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (seedSepFormula_eval (constructibleFromHierarchy T δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ⟨succ δ, hδ.1.succ, ?_⟩, hY⟩
  rw [constructibleFromHierarchy_succ T hδ.1]
  exact hDef

theorem exists_constructibleFrom_replacement {T : V} (hT : IsTransitive T) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsConstructibleFrom T (e i)) {X : V} (hX : IsConstructibleFrom T X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsConstructibleFrom T y ∧
      evalInClass (IsConstructibleFrom T) (x :> y :> e) φ) :
    ∃ Y : V, IsConstructibleFrom T Y ∧ ∀ y : V,
      y ∈ Y ↔ IsConstructibleFrom T y ∧ ∃ x ∈ X,
        evalInClass (IsConstructibleFrom T) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsConstructibleFrom T y ∧
    evalInClass (IsConstructibleFrom T) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsConstructibleFrom T) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsConstructibleFrom T) (IsConstructibleFrom.definable T) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsConstructibleFrom T)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨B, hB⟩ := collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsConstructibleFrom T y ∧
      ∃ x ∈ X, evalInClass (IsConstructibleFrom T) (x :> y :> e) φ := by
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
  obtain ⟨α, hα, hBound⟩ := exists_constructibleFromHierarchy_stage_of_subset hT
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYRel, hY⟩ := exists_constructibleFrom_separation hT
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isConstructibleFrom_constructibleFromHierarchy T hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage, hyImage⟩ := (hY y).mp hy
      have hyRel := isConstructibleFrom_of_mem_constructibleFromHierarchy hα hyStage
      obtain ⟨x, _hxRel, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (constructibleFromClass T)
          φ X e hX he y hyRel).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyRel, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyRel, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (constructibleFromClass T)
          φ X e hX he y hyRel).mpr ⟨x, hX.mem hT hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYRel, hRangeSpec⟩

/-! ### Zermelo and ZF Satisfaction in `L(T)` -/

theorem constructibleFrom_modelsSeparation {T : V} (hT : IsTransitive T)
    (φ : Semiproposition ℒₛₑₜ 1) :
    (ConstructibleFrom V T)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := ConstructibleFrom V T
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsConstructibleFrom T) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := constructibleFrom_eval_iff T (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_constructibleFrom_separation hT
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- For any transitive seed `T`, `L(T)` satisfies all Zermelo axioms. -/
theorem constructibleFrom_modelsZermelo {T : V} (hT : IsTransitive T) :
    (ConstructibleFrom V T)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := ConstructibleFrom V T
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := constructibleFromClass T)
      (fun a ha b hb ↦ constructibleFromClass_isTransitive hT a ha b hb) x y
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, isConstructibleFrom_empty hT⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
      refine ⟨⟨doubleton x.val y.val, x.property.doubleton hT y.property⟩, ?_⟩
      intro w
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
        simpa [M, models_iff] using this
      intro x
      refine ⟨⟨⋃ˢ x.val, x.property.sUnion hT⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hT hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def] using this
      intro x
      refine ⟨⟨constructibleFromPower T x.val, x.property.constructibleFromPower hT⟩, ?_⟩
      intro z
      exact (mem_constructibleFromPower_iff_of_constructibleFrom z.property).trans
        (hSub z x).symm
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty] using this
      refine ⟨⟨ω, isConstructibleFrom_omega hT⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, e.property.mem hT hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            rcases (hSucc ⟨z, x'.property.mem hT hz⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, x.property.mem hT hz⟩).mpr (Or.inr hz)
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
      exact ⟨⟨y, x.property.mem hT hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · rcases hSep with ⟨φ⟩
    exact constructibleFrom_modelsSeparation hT φ

theorem constructibleFrom_modelsReplacement {T : V} (hT : IsTransitive T)
    (φ : Semiproposition ℒₛₑₜ 2) :
    (ConstructibleFrom V T)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := ConstructibleFrom V T
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsConstructibleFrom T) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := constructibleFrom_eval_iff T (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsConstructibleFrom T y ∧
      evalInClass (IsConstructibleFrom T) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hT hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_constructibleFrom_replacement hT
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property)
    X.property hUniqueAmbient
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨_, x, hx, hφ⟩ := (hSpec y.val).mp hy
    let xM : M := ⟨x, X.property.mem hT hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr hφ⟩
  · rintro ⟨x, hx, hφ⟩
    exact (hSpec y.val).mpr ⟨y.property, x.val, hx, (hBridge x y).mp hφ⟩

/-- For any transitive seed `T`, the constructible class `L(T)` satisfies full `ZF`. -/
theorem constructibleFrom_modelsZF {T : V} (hT : IsTransitive T) :
    (ConstructibleFrom V T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with hZ | hRepl
  · exact models_theory_iff.mp (constructibleFrom_modelsZermelo hT) _ hZ
  · rcases hRepl with ⟨φ⟩
    exact constructibleFrom_modelsReplacement hT φ

theorem constructibleFrom_evalInClass_ZF {T : V} (hT : IsTransitive T)
    {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructibleFrom T) ![] σ :=
  (constructibleFrom_modelsSentence_iff T σ).mp
    (models_theory_iff.mp (constructibleFrom_modelsZF hT) _ hσ)

/-! ### Zermelo and ZF Satisfaction for `L(A)` -/

theorem constructibleOver_modelsZermelo (A : V) : (ConstructibleOver V A)↓[ℒₛₑₜ] ⊧* 𝗭 :=
  constructibleFrom_modelsZermelo (transitiveClosure.isTransitive _)

/-- **`L(A) ⊧ ZF`**: for any set `A` in any model of `ZF`, the transitive class `L(A)`
(starting from `TC({A})`) satisfies full `ZF` and contains `A` as a member. -/
theorem constructibleOver_modelsZF (A : V) : (ConstructibleOver V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  constructibleFrom_modelsZF (transitiveClosure.isTransitive _)

theorem constructibleOver_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsConstructibleOver A) ![] σ :=
  constructibleFrom_evalInClass_ZF (transitiveClosure.isTransitive _) hσ

/-- The hierarchy starting literally at `transitiveClosure A` also satisfies full `ZF`. -/
theorem constructibleFrom_transitiveClosure_modelsZF (A : V) :
    (ConstructibleFrom V (transitiveClosure A))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  constructibleFrom_modelsZF (transitiveClosure.isTransitive A)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleOverMinimality -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### `Δ₁` Absoluteness, Inner-Model Minimality, and Self-Model Property of `L(A)`

We prove that:
1. The ordinal-guarded graph of `constructibleFromHierarchy T α` (using the totalized
   `transitiveDefinablePowerSet` step) is uniformly `Δ₁` in `ZF`, hence absolute between any
   ZF universe and any transitive inner model `U ⊧ ZF` containing the transitive seed `T`.
2. `transitiveClosure` is absolute for transitive ZF inner models `U` (`(transitiveClosure X).val
   = transitiveClosure X.val`).
3. **Inner-model minimality**:
   - For any transitive `U ⊧ ZF` containing all ordinals and a transitive set `T ∈ U`,
     `L(T) ⊆ U` (`constructibleFrom_subset_innerModel`).
   - For any transitive `U ⊧ ZF` containing all ordinals and any set `A ∈ U`,
     `L(A) ⊆ U` (`constructibleOver_subset_innerModel`).
4. **Coincidence for transitive sets**: whenever `A` is transitive, `L(A)` (starting from
   `TC({A})`) coincides with the class starting literally from `TC(A) = A`
   (`isConstructibleOver_iff_isConstructibleFrom_of_isTransitive`).
5. **`L(∅) = L`** and **self-model property** (`L(A) ⊧ V = L(A)`). -/

universe v

/-- Parameterized successor/limit step formula for `constructibleFromHierarchy T α` with
the initial seed `T` stored in `&()`. -/
def constructibleFromSuccLimitFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levySuccLimitStepFormula
    (.rel Language.Set.Rel.eq ![#0, &()])
    (totalDefinablePowerSetFormula #0 #1)

/-- Parameterized ordinal-guarded graph formula for `Y = constructibleFromHierarchy T α`
with `T` in `&()`. -/
def constructibleFromHierarchyParamFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levyOrdinalRecursionFormula constructibleFromSuccLimitFormula

/-- Closed `Semisentence ℒₛₑₜ 3` for the ordinal-guarded graph of the totalized hierarchy
from `T`, with argument order `(Y, T, α) = (#0, #1, #2)`. -/
def constructibleFromHierarchyFormula : Semisentence ℒₛₑₜ 3 :=
  (Rew.bind ![#0, #2] (fun _ ↦ #1)) ▹ constructibleFromHierarchyParamFormula

theorem constructibleFromSuccLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromSuccLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺 (.rel Language.Set.Rel.eq ![#0, &()])).of_zero).succLimitStep
    (totalDefinablePowerSetFormula_sigmaOne #0 #1)

section LevySemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_constructibleFromSuccLimitFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Eval (M := V) e ε constructibleFromSuccLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Eval (M := V) w ε
        ((.rel Language.Set.Rel.eq ![#0, &()]) : Semiformula ℒₛₑₜ Unit 1) ↔ w 0 = ε () := by
    simp only [Semiformula.eval_rel₂, Semiterm.val_bvar, Semiterm.val_fvar]
    rfl
  have hStep (w : Fin 2 → V) :
      Semiformula.Eval (M := V) w ε (totalDefinablePowerSetFormula #0 #1) ↔
        w 0 = transitiveDefinablePowerSet (w 1) :=
    eval_totalDefinablePowerSetFormula #0 #1 w ε
  exact eval_levySuccLimitStepFormula _ _ (ε ()) transitiveDefinablePowerSet ε
    hInitial hStep e

theorem transitiveDefRecursion_eq_constructibleFromHierarchy {T α : V}
    (hT : IsTransitive T) (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep T transitiveDefinablePowerSet) α =
        constructibleFromHierarchy T α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees T
    definablePowerSet transitiveDefinablePowerSet
    definablePowerSet.definable transitiveDefinablePowerSet.definable ?_ hα
  intro β hβ
  exact transitiveDefinablePowerSet_of_transitive (constructibleFromHierarchy_isTransitive hT hβ)

theorem eval_constructibleFromHierarchyParamFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Eval (M := V) e ε constructibleFromHierarchyParamFormula ↔
      IsOrdinal (e 1) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
        (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet) (e 1) :=
  eval_levyOrdinalRecursionFormula constructibleFromSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet) ε
    (fun w ↦ eval_constructibleFromSuccLimitFormula w ε) e

theorem eval_constructibleFromHierarchyFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε constructibleFromHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = IsOrdinal.transfiniteRecursionValueFn
        (IsOrdinal.SuccLimitRecursionStep (e 1) transitiveDefinablePowerSet) (e 2) := by
  rw [constructibleFromHierarchyFormula, Semiformula.eval_rew]
  have hBound : (Semiterm.val (L := ℒₛₑₜ) e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.bvar) = ![e 0, e 2] := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ k => exact Fin.elim0 k
  have hFree : (Semiterm.val (L := ℒₛₑₜ) e ε ∘
      Rew.bind (L := ℒₛₑₜ) ![#0, #2] (fun _ : Unit ↦ #1) ∘ Semiterm.fvar) =
      (fun _ : Unit ↦ e 1) := by
    funext _; rfl
  rw [hBound, hFree]
  exact eval_constructibleFromHierarchyParamFormula ![e 0, e 2] (fun _ ↦ e 1)

theorem eval_constructibleFromHierarchyFormula_of_isTransitive (e : Fin 3 → V) (ε : Empty → V)
    (hT : IsTransitive (e 1)) :
    Semiformula.Eval (M := V) e ε constructibleFromHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = constructibleFromHierarchy (e 1) (e 2) := by
  rw [eval_constructibleFromHierarchyFormula]
  exact and_congr_right fun hα ↦ by
    rw [transitiveDefRecursion_eq_constructibleFromHierarchy hT hα]

end LevySemantics

theorem constructibleFromSuccLimitFormula_singleValued :
    ZFFormulaSingleValued.{0, v} constructibleFromSuccLimitFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_constructibleFromSuccLimitFormula (y :> e) ε).mp hy).trans
    ((eval_constructibleFromSuccLimitFormula (z :> e) ε).mp hz).symm

theorem constructibleFromSuccLimitFormula_total :
    ZFFormulaTotal.{0, v} constructibleFromSuccLimitFormula := by
  intro V _ _ _ e ε
  exact ⟨_, (eval_constructibleFromSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep (ε ()) transitiveDefinablePowerSet (e 0) :> e) ε).mpr rfl⟩

theorem constructibleFromHierarchyParamFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromHierarchyParamFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleFromHierarchyParamFormula :=
  constructibleFromSuccLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    constructibleFromSuccLimitFormula_singleValued
    constructibleFromSuccLimitFormula_total

theorem constructibleFromHierarchyFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 constructibleFromHierarchyFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 constructibleFromHierarchyFormula :=
  ⟨constructibleFromHierarchyParamFormula_deltaOne.1.rew _,
    constructibleFromHierarchyParamFormula_deltaOne.2.rew _⟩

/-! ### Absoluteness and Minimality in Transitive `ZF` Inner Models -/

private theorem mem_omega_zero_or_succ {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {n : W} (hn : n ∈ (ω : W)) : n = (0 : W) ∨ ∃ k : W, n = succ k := by
  apply naturalNumber_induction (P := fun m : W ↦ m = (0 : W) ∨ ∃ k : W, m = succ k)
    (by zdef)
  · exact Or.inl rfl
  · intro k _ _
    exact Or.inr ⟨k, rfl⟩
  · exact hn

section TransitiveZFModels
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem singleton_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (SetTheory.singleton x).val = SetTheory.singleton x.val := by
  apply mem_ext
  intro z
  change z ∈ (SetTheory.singleton x).val ↔ z ∈ ({x.val} : V)
  rw [mem_singleton_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (SetTheory.singleton x).property z hz
    exact congrArg Subtype.val (mem_singleton_iff.mp (show (⟨z, hzU⟩ : U) ∈ ({x} : U) from hz))
  · rintro rfl
    exact mem_singleton_iff.mpr (rfl : x = x)

theorem sUnion_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (⋃ˢ x).val = ⋃ˢ x.val := by
  apply mem_ext
  intro z
  rw [mem_sUnion_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (⋃ˢ x).property z hz
    obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp (show (⟨z, hzU⟩ : U) ∈ ⋃ˢ x from hz)
    exact ⟨w.val, hwx, hzw⟩
  · rintro ⟨w, hwx, hzw⟩
    have hwU : w ∈ U := hU x.val x.property w hwx
    have hzU : z ∈ U := hU w hwU z hzw
    exact mem_sUnion_iff.mpr (show ∃ y : U, y ∈ x ∧ (⟨z, hzU⟩ : U) ∈ y from ⟨⟨w, hwU⟩, hwx, hzw⟩)

theorem zero_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((0 : U)).val = (0 : V) := by
  apply mem_ext
  intro z
  rw [zero_def]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (0 : U).property z hz
    have h0 : (⟨z, hzU⟩ : U) ∈ (∅ : U) := by rw [← zero_def]; exact hz
    exact (not_mem_empty h0).elim
  · intro hz
    exact (not_mem_empty hz).elim

theorem succ_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (succ x).val = succ x.val := by
  apply mem_ext
  intro z
  rw [mem_succ_iff]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (succ x).property z hz
    rcases mem_succ_iff.mp (show (⟨z, hzU⟩ : U) ∈ succ x from hz) with hEq | hMem
    · exact Or.inl (congrArg Subtype.val hEq)
    · exact Or.inr hMem
  · rintro (rfl | hzx)
    · exact mem_succ_self x
    · have hzU : z ∈ U := hU x.val x.property z hzx
      exact mem_succ_iff.mpr (Or.inr (show (⟨z, hzU⟩ : U) ∈ x from hzx))

theorem omega_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((ω : U)).val = (ω : V) := by
  have hOrdU : IsOrdinal ((ω : U)).val := (isOrdinal_subtype_iff hU (ω : U)).mp IsOrdinal.ω
  have hSub : (ω : V) ⊆ ((ω : U)).val := by
    apply naturalNumber_induction (P := fun n ↦ n ∈ ((ω : U)).val) (by zdef)
    · rw [← zero_subtype_eq hU]
      exact zero_mem_ω (V := U)
    · intro n _ ih
      let nU : U := ⟨n, hU _ (ω : U).property n ih⟩
      rw [← succ_subtype_eq hU nU]
      exact ω_succ_closed (V := U) (show nU ∈ (ω : U) from ih)
  let := hOrdU
  rcases IsOrdinal.mem_trichotomy (α := ((ω : U)).val) (β := (ω : V)) with hLt | hEq | hGt
  · exact (mem_irrefl _ (hSub _ hLt)).elim
  · exact hEq
  · let wU : U := ⟨(ω : V), hU _ (ω : U).property (ω : V) hGt⟩
    rcases mem_omega_zero_or_succ (show wU ∈ (ω : U) from hGt) with h0 | ⟨k, hk⟩
    · have hEq0 : (ω : V) = (0 : V) := by
        simpa only [wU, zero_subtype_eq hU] using congrArg Subtype.val h0
      exact ((isLimitOrdinal_omega (V := V)).2.1 hEq0).elim
    · have hEqS : (ω : V) = succ k.val := by
        simpa only [wU, succ_subtype_eq hU] using congrArg Subtype.val hk
      have hkω : k.val ∈ (ω : V) := hEqS ▸ mem_succ_self k.val
      exact (mem_irrefl (ω : V) (hEqS ▸ ω_succ_closed hkω)).elim

theorem kpair_subtype_eq (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x y : U) :
    (⟨x, y⟩ₖ : U).val = ⟨x.val, y.val⟩ₖ := by
  have hDbl (a b : U) : (SetTheory.doubleton a b).val = SetTheory.doubleton a.val b.val := by
    apply mem_ext; intro z
    rw [mem_doubleton_iff]
    constructor
    · intro hz
      have hzU : z ∈ U := hU _ (SetTheory.doubleton a b).property z hz
      rcases mem_doubleton_iff.mp (show (⟨z, hzU⟩ : U) ∈ SetTheory.doubleton a b from hz) with
        h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    · rintro (rfl | rfl)
      · exact mem_doubleton_iff.mpr (Or.inl (rfl : a = a))
      · exact mem_doubleton_iff.mpr (Or.inr (rfl : b = b))
  simp only [SetTheory.kpair, pair_eq_doubleton]
  rw [hDbl, hDbl]
  congr 1
  exact singleton_subtype_eq hU x

/-- `transitiveClosure` is absolute for transitive inner models of `ZF`. -/
theorem transitiveClosure_values_agree (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (X : U) :
    (transitiveClosure X).val = transitiveClosure X.val := by
  let gU : U := classFunctionRestriction (unionIterate X) (unionIterate.definable_right X) (ω : U)
  have hgMem : gU.val ∈ range gU.val ^ (ω : V) := by
    apply mem_function.intro
    · intro p hp
      have hpU : p ∈ U := hU _ gU.property p hp
      obtain ⟨n, hn, hEq⟩ := mem_classFunctionRestriction.mp (show (⟨p, hpU⟩ : U) ∈ gU from hp)
      have hpEq : p = ⟨n.val, (unionIterate X n).val⟩ₖ := by
        rw [← kpair_subtype_eq hU]
        exact congrArg Subtype.val hEq
      have hnV : n.val ∈ (ω : V) := by rw [← omega_subtype_eq hU]; exact hn
      have hyR : (unionIterate X n).val ∈ range gU.val :=
        mem_range_of_kpair_mem (hpEq ▸ hp)
      rw [hpEq]
      exact mem_prod_iff.mpr ⟨n.val, hnV, (unionIterate X n).val, hyR, rfl⟩
    · intro x hx
      have hxωU : x ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
      let xU : U := ⟨x, hU _ (ω : U).property x hxωU⟩
      refine ExistsUnique.intro (unionIterate X xU).val ?_ ?_
      · change (⟨xU.val, (unionIterate X xU).val⟩ₖ : V) ∈ gU.val
        rw [← kpair_subtype_eq hU]
        change (⟨xU, unionIterate X xU⟩ₖ : U) ∈ gU
        exact kpair_mem_classFunctionRestriction.mpr ⟨hxωU, rfl⟩
      · intro y hy
        have h1U : (⟨x, y⟩ₖ : V) ∈ U := hU _ gU.property _ hy
        have hyU : y ∈ U :=
          hU _ (hU _ h1U (doubleton x y) (by simp [SetTheory.kpair, pair_eq_doubleton])) y
            (mem_doubleton_iff.mpr (Or.inr rfl))
        have h1' : (⟨xU, ⟨y, hyU⟩⟩ₖ : U) ∈ gU := by
          change (⟨xU, ⟨y, hyU⟩⟩ₖ : U).val ∈ gU.val
          rwa [kpair_subtype_eq hU]
        exact congrArg Subtype.val (kpair_mem_classFunctionRestriction.mp h1').2
  have hgVal (n : U) (hn : n ∈ (ω : U)) : value gU.val n.val = (unionIterate X n).val := by
    apply value_eq_of_kpair_mem hgMem
    show (⟨n.val, (unionIterate X n).val⟩ₖ : V) ∈ gU.val
    rw [← kpair_subtype_eq hU]
    exact kpair_mem_classFunctionRestriction.mpr ⟨hn, rfl⟩
  have hIterEq : ∀ n ∈ (ω : V), value gU.val n = unionIterate X.val n := by
    apply naturalNumber_induction
      (P := fun n ↦ value gU.val n = unionIterate X.val n) (by zdef)
    · calc value gU.val (0 : V)
        _ = value gU.val ((0 : U)).val := by rw [zero_subtype_eq hU]
        _ = (unionIterate X (0 : U)).val := hgVal (0 : U) zero_mem_ω
        _ = X.val := by rw [unionIterate_zero]
        _ = unionIterate X.val (0 : V) := (unionIterate_zero X.val).symm
    · intro n hn ih
      have hnωU : n ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
      let nU : U := ⟨n, hU _ (ω : U).property n hnωU⟩
      have hSuccMem : succ nU ∈ (ω : U) := ω_succ_closed hnωU
      calc value gU.val (succ n)
        _ = value gU.val (succ nU).val := by rw [succ_subtype_eq hU]
        _ = (unionIterate X (succ nU)).val := hgVal (succ nU) hSuccMem
        _ = (⋃ˢ unionIterate X nU).val := by rw [unionIterate_succ X hnωU]
        _ = ⋃ˢ (unionIterate X nU).val := sUnion_subtype_eq hU _
        _ = ⋃ˢ value gU.val n := by rw [← hgVal nU hnωU]
        _ = ⋃ˢ unionIterate X.val n := congrArg sUnion ih
        _ = unionIterate X.val (succ n) := (unionIterate_succ X.val hn).symm
  apply mem_ext
  intro z
  rw [mem_transitiveClosure]
  constructor
  · intro hz
    have hzU : z ∈ U := hU _ (transitiveClosure X).property z hz
    obtain ⟨nU, hnU, hznU⟩ := mem_transitiveClosure.mp (show (⟨z, hzU⟩ : U) ∈
      transitiveClosure X from hz)
    have hnV : nU.val ∈ (ω : V) := by rw [← omega_subtype_eq hU]; exact hnU
    refine ⟨nU.val, hnV, ?_⟩
    rw [← hIterEq nU.val hnV, hgVal nU hnU]
    exact hznU
  · rintro ⟨n, hn, hzn⟩
    have hnωU : n ∈ (ω : U).val := by rwa [omega_subtype_eq hU]
    let nU : U := ⟨n, hU _ (ω : U).property n hnωU⟩
    have hznU : z ∈ (unionIterate X nU).val := by
      rw [← hgVal nU hnωU, hIterEq n hn]
      exact hzn
    have hzU : z ∈ U := hU _ (unionIterate X nU).property z hznU
    exact mem_transitiveClosure.mpr
      (show ∃ m ∈ (ω : U), (⟨z, hzU⟩ : U) ∈ unionIterate X m from ⟨nU, hnωU, hznU⟩)

theorem transitiveClosure_mem_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X : V} (hXU : X ∈ U) :
    transitiveClosure X ∈ U := by
  have hEq := transitiveClosure_values_agree hU ⟨X, hXU⟩
  exact hEq ▸ (transitiveClosure (⟨X, hXU⟩ : U)).property

theorem transitiveClosure_singleton_mem_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {A : V} (hAU : A ∈ U) :
    transitiveClosure (SetTheory.singleton A) ∈ U := by
  have hSingU : SetTheory.singleton A ∈ U := by
    have hEq := singleton_subtype_eq hU ⟨A, hAU⟩
    exact hEq ▸ (SetTheory.singleton (⟨A, hAU⟩ : U)).property
  exact transitiveClosure_mem_innerModel hU hSingU

/-- At every transitive seed `T ∈ U` and ordinal `α ∈ U`, a transitive inner model `U ⊧ ZF`
computes the exact same stage `L_α(T)` as the ambient universe. -/
theorem constructibleFromHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (T α : U) (hT : IsTransitive T.val) (hα : IsOrdinal α.val) :
    (constructibleFromHierarchy T α).val = constructibleFromHierarchy T.val α.val := by
  have hTSmall : IsTransitive T := (isTransitive_subtype_iff hU T).mpr hT
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  have hAbs := constructibleFromHierarchyFormula_deltaOne.1.delta_one_absolute hU
    constructibleFromHierarchyFormula_deltaOne.2 ![constructibleFromHierarchy T α, T, α]
    (Empty.elim : Empty → U)
  have hSmall : Semiformula.Eval (M := U) ![constructibleFromHierarchy T α, T, α] Empty.elim
      constructibleFromHierarchyFormula :=
    (eval_constructibleFromHierarchyFormula_of_isTransitive
      ![constructibleFromHierarchy T α, T, α] Empty.elim hTSmall).mpr ⟨hαSmall, rfl⟩
  have hBig := hAbs.mp hSmall
  have hVec : (fun i : Fin 3 ↦ (![constructibleFromHierarchy T α, T, α] i).val) =
      ![(constructibleFromHierarchy T α).val, T.val, α.val] := by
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
  rw [hVec, eval_constructibleFromHierarchyFormula_of_isTransitive _ _ hT] at hBig
  exact hBig.2

/-- **Inner-model minimality of `L(T)`**: for any transitive inner model `U ⊧ ZF`
containing all ordinals and a transitive seed `T ∈ U`, every element of `L(T)` lies in `U`. -/
theorem constructibleFrom_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {T : V} (hT : IsTransitive T) (hTU : T ∈ U) :
    ∀ x : V, IsConstructibleFrom T x → x ∈ U := by
  rintro x ⟨α, hα, hx⟩
  let TU : U := ⟨T, hTU⟩
  let αU : U := ⟨α, hOrd α hα⟩
  have hEq := constructibleFromHierarchy_values_agree hU TU αU hT hα
  have hStageU : constructibleFromHierarchy T α ∈ U :=
    hEq ▸ (constructibleFromHierarchy TU αU).property
  exact hU _ hStageU x hx

/-- **Inner-model minimality of `L(A)`**: for any transitive inner model `U ⊧ ZF`
containing all ordinals and `A ∈ U`, every element of `L(A)` belongs to `U`. -/
theorem constructibleOver_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {A : V} (hAU : A ∈ U) :
    ∀ x : V, IsConstructibleOver A x → x ∈ U :=
  constructibleFrom_subset_innerModel hU hOrd (transitiveClosure.isTransitive _)
    (transitiveClosure_singleton_mem_innerModel hU hAU)

end TransitiveZFModels

/-! ### Coincidence for Transitive Sets, `L(∅) = L`, and Self-Model Property -/

section Consequences
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Whenever `A` is transitive, `L(A)` (starting from `TC({A})`) coincides with the class
starting literally from `A = TC(A)`. -/
theorem isConstructibleOver_iff_isConstructibleFrom_of_isTransitive {A : V}
    (hA : IsTransitive A) (x : V) :
    IsConstructibleOver A x ↔ IsConstructibleFrom A x := by
  constructor
  · let : Nonempty (constructibleFromClass A) := constructibleFromNonempty A
    let : (constructibleFromClass A)↓[ℒₛₑₜ] ⊧* 𝗭 := constructibleFrom_modelsZermelo hA
    let : (constructibleFromClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructibleFrom_modelsZF hA
    exact constructibleOver_subset_innerModel
      (U := constructibleFromClass A)
      (constructibleFromClass_isTransitive hA)
      (fun α hα ↦ isConstructibleFrom_of_isOrdinal hA hα)
      (isConstructibleFrom_self A) x
  · let : Nonempty (constructibleOverClass A) := constructibleFromNonempty _
    let : (constructibleOverClass A)↓[ℒₛₑₜ] ⊧* 𝗭 := constructibleOver_modelsZermelo A
    let : (constructibleOverClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructibleOver_modelsZF A
    exact constructibleFrom_subset_innerModel
      (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A)
      (fun α hα ↦ isConstructibleOver_of_isOrdinal A hα)
      hA (isConstructibleOver_self A) x

/-- `L(∅) = L`. -/
theorem isConstructibleOver_empty_iff_isConstructible (x : V) :
    IsConstructibleOver (∅ : V) x ↔ IsConstructible x := by
  rw [isConstructibleOver_iff_isConstructibleFrom_of_isTransitive inferInstance]
  simp only [IsConstructibleFrom, IsConstructible, constructibleFromHierarchy_empty]

section ConstructibleOverModel
attribute [local instance] constructibleOver_modelsZermelo constructibleOver_modelsZF
local instance (A : V) : Nonempty (constructibleOverClass A) := constructibleFromNonempty _
local instance (A : V) : (constructibleOverClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructibleOver_modelsZF A

/-- The set `A` viewed as an element of `L(A)`. -/
def constructibleOverSelfElem (A : V) : ConstructibleOver V A :=
  ⟨A, isConstructibleOver_self A⟩

/-- Inside `L(A)`, every set belongs to `L(A)`. -/
theorem constructibleOver_isInternallyConstructibleOver (A : V) (x : ConstructibleOver V A) :
    IsConstructibleOver (constructibleOverSelfElem A) x := by
  obtain ⟨α, hα, hx⟩ := x.property
  let αL : ConstructibleOver V A := ⟨α, isConstructibleOver_of_isOrdinal A hα⟩
  let TL : ConstructibleOver V A :=
    transitiveClosure (SetTheory.singleton (constructibleOverSelfElem A))
  have hTEq : TL.val = transitiveClosure (SetTheory.singleton A) :=
    (transitiveClosure_values_agree (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A) _).trans
      (congrArg transitiveClosure
        (singleton_subtype_eq (U := constructibleOverClass A)
          (constructibleOverClass_isTransitive A) (constructibleOverSelfElem A)))
  refine ⟨αL, (isOrdinal_subtype_iff (U := constructibleOverClass A)
    (fun a ha b hb ↦ constructibleOverClass_isTransitive A a ha b hb) αL).mpr hα, ?_⟩
  have hStage : (constructibleFromHierarchy TL αL).val =
      constructibleFromHierarchy TL.val αL.val :=
    constructibleFromHierarchy_values_agree (U := constructibleOverClass A)
      (constructibleOverClass_isTransitive A) TL αL
      (hTEq.symm ▸ transitiveClosure.isTransitive _) hα
  change x.val ∈ (constructibleFromHierarchy TL αL).val
  rw [hStage, hTEq]
  exact hx

end ConstructibleOverModel

end Consequences

end
end FFL.FirstOrder.SetTheory

/-! ### InnerModelAbsoluteness -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Downward Absoluteness for Transitive `ZF` Inner Models

For any transitive inner model `U ⊆ V` satisfying `ZF` (inheriting the ambient `∈` relation), we
establish in pure ambient `ZF`:
1. **Rank & Cumulative Hierarchy**: `rank` is absolute (`rank_subtype_val`), and for every ordinal
   `α ∈ U`, `V_α^U = V_α ∩ U` (`mem_cumulativeHierarchy_subtype_val`,
   `cumulativeHierarchy_subtype_val_eq_sep`).
2. **Cardinal Equivalence**: `X ≤# Y` and `X ≋ Y` in `U` imply `X.val ≤# Y.val` and `X.val ≋ Y.val`
   in `V` (`cardLE_of_subtype`, `cardEQ_of_subtype`).
3. **Cardinals**: every ambient cardinal belonging to `U` is a cardinal in `U`
   (`isCardinal_subtype_of_val`), and for every ordinal (or `U`-well-orderable set) `α ∈ U`,
   `card^V α.val ⊆ (card^U α).val` (`card_val_subset_card_subtype_of_isOrdinal`).
4. **Limit Cardinals**:
   - In pure `ZF` (without assuming `AC` in `U`), the standard aleph-limit cardinal property
     `IsAlephLimitCardinal κ` (an infinite cardinal not of the form `hartogs μ` for any cardinal
     `μ`, equivalently a limit of cardinals, equivalently `κ = ℵ_α` for `α = 0` or limit `α`) is
     downward absolute to `U` (`isAlephLimitCardinal_subtype_of_val`).
   - When `U` satisfies Choice (`HasChoice U` / `U↓[ℒₛₑₜ] ⊧* 𝗔𝗖`), the stronger repository predicate
     `IsLimitCardinal κ` (excluding `hartogs ξ` for arbitrary sets `ξ`) coincides with
     `IsAlephLimitCardinal κ` and is downward absolute to `U`
     (`isLimitCardinal_subtype_of_hasChoice`).
5. **Cofinality & Regularity**: for every limit ordinal `α ∈ U`, `cofinality^V α.val ⊆
  (cofinality^U α).val`
   (`cofinality_val_subset_cofinality_subtype`), and every ambient regular ordinal/cardinal in `U`
   is regular in `U` (`isRegular_subtype_of_val`).
6. **Weakly Inaccessible Cardinals**: downward absolute in pure `ZF` for
  `IsZFAlephWeaklyInaccessible`
   (`isZFAlephWeaklyInaccessible_subtype_of_val`) and for `IsWeaklyInaccessible` whenever
     `HasChoice U`
   (`isWeaklyInaccessible_subtype_of_hasChoice`).
7. **Strongly Inaccessible Cardinals under Choice in `U`**: when `HasChoice U` holds, every ambient
   inaccessible cardinal in `U` is inaccessible in `U`
     (`isStrongLimitCardinal_subtype_of_hasChoice`,
   `isInaccessible_subtype_of_hasChoice`), proved via `(2 : U)^μ ⊆ (2 : V)^μ <# κ` and cardinal
   comparability in `U`. -/

/-! ### Standard ZF Aleph-Limit Cardinals and Cardinal Comparability -/

section AmbientZF
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Standard `ZF` limit cardinal: an infinite cardinal that is not the cardinal successor
(`hartogs μ`) of any cardinal `μ`. In `ZFC` (`HasChoice V`), this is equivalent to
`IsLimitCardinal`. -/
def IsAlephLimitCardinal (κ : V) : Prop :=
  IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ¬ ∃ μ : V, IsCardinal μ ∧ κ = hartogs μ

instance IsAlephLimitCardinal.definable : ℒₛₑₜ-predicate[V] IsAlephLimitCardinal := by
  let : ℒₛₑₜ-function₁[V] hartogs := hartogs.definable
  unfold IsAlephLimitCardinal
  zdef

/-- Standard `ZF` weakly inaccessible cardinal: an uncountable regular aleph-limit cardinal.
In `ZFC`, this coincides with `IsWeaklyInaccessible`. -/
def IsZFAlephWeaklyInaccessible (κ : V) : Prop :=
  IsAlephLimitCardinal κ ∧ IsRegular κ ∧ κ ≠ ω

instance IsZFAlephWeaklyInaccessible.definable :
    ℒₛₑₜ-predicate[V] IsZFAlephWeaklyInaccessible := by
  unfold IsZFAlephWeaklyInaccessible
  zdef

theorem IsLimitCardinal.isAlephLimitCardinal {κ : V} (hκ : IsLimitCardinal κ) :
    IsAlephLimitCardinal κ :=
  ⟨hκ.1, hκ.2.1, fun ⟨μ, _, hEq⟩ ↦ hκ.2.2 ⟨μ, hEq⟩⟩

theorem IsWeaklyInaccessible.isZFAlephWeaklyInaccessible {κ : V}
    (hκ : IsWeaklyInaccessible κ) : IsZFAlephWeaklyInaccessible κ :=
  ⟨hκ.1.isAlephLimitCardinal, hκ.2.1, hκ.2.2⟩

theorem HasChoice.isAlephLimitCardinal_iff_isLimitCardinal (hAC : HasChoice V) {κ : V} :
    IsAlephLimitCardinal κ ↔ IsLimitCardinal κ := by
  constructor
  · intro hκ
    refine ⟨hκ.1, hκ.2.1, ?_⟩
    rintro ⟨X, hEq⟩
    have hSpec := hAC.card_spec X
    exact hκ.2.2 ⟨card X, hSpec.1, hEq.trans hSpec.2.hartogs_eq.symm⟩
  · exact IsLimitCardinal.isAlephLimitCardinal

theorem HasChoice.isZFAlephWeaklyInaccessible_iff_isWeaklyInaccessible (hAC : HasChoice V) {κ : V} :
    IsZFAlephWeaklyInaccessible κ ↔ IsWeaklyInaccessible κ :=
  and_congr (hAC.isAlephLimitCardinal_iff_isLimitCardinal) Iff.rfl

theorem IsAlephLimitCardinal.hartogs_mem {κ α : V} (hκ : IsAlephLimitCardinal κ) (hα : α ∈ κ) :
    hartogs α ∈ κ := by
  have hαOrd : IsOrdinal α := hκ.1.1.of_mem hα
  have hNo : ¬ κ ≤# α := by
    intro h
    exact hκ.1.2 α hα ⟨cardLE_of_subset (hκ.1.1.transitive _ hα), h⟩
  have hs : hartogs α ⊆ κ := hartogs_least α κ hκ.1.1 hNo
  let : IsOrdinal κ := hκ.1.1
  let : IsOrdinal (hartogs α) := hartogs_isOrdinal α
  rcases IsOrdinal.subset_iff.mp hs with hEq | hMem
  · exact (hκ.2.2 ⟨card α, card_isCardinal_of_isOrdinal hαOrd,
      hEq.symm.trans (card_cardEQ_of_isOrdinal hαOrd).hartogs_eq.symm⟩).elim
  · exact hMem

theorem isAlephLimitCardinal_iff_hartogs_mem {κ : V} :
    IsAlephLimitCardinal κ ↔ IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ α ∈ κ, hartogs α ∈ κ := by
  constructor
  · intro hκ
    exact ⟨hκ.1, hκ.2.1, fun α hα ↦ hκ.hartogs_mem hα⟩
  · rintro ⟨hCard, hω, hStep⟩
    refine ⟨hCard, hω, ?_⟩
    rintro ⟨μ, hμ, rfl⟩
    have hμMem : μ ∈ hartogs μ := self_mem_hartogs_of_isOrdinal hμ.1
    exact mem_irrefl (hartogs μ) (hStep μ hμMem)

theorem isAlephLimitCardinal_iff_unbounded_cardinals {κ : V} :
    IsAlephLimitCardinal κ ↔
      IsCardinal κ ∧ (ω : V) ⊆ κ ∧ ∀ μ ∈ κ, IsCardinal μ → ∃ ν ∈ κ, IsCardinal ν ∧ μ ∈ ν := by
  constructor
  · intro hκ
    refine ⟨hκ.1, hκ.2.1, fun μ hμ hμCard ↦ ?_⟩
    exact ⟨hartogs μ, hκ.hartogs_mem hμ, hartogs_isCardinal μ,
      self_mem_hartogs_of_isOrdinal hμCard.1⟩
  · rintro ⟨hCard, hω, hUnb⟩
    refine ⟨hCard, hω, ?_⟩
    rintro ⟨μ, hμ, rfl⟩
    have hμMem : μ ∈ hartogs μ := self_mem_hartogs_of_isOrdinal hμ.1
    obtain ⟨ν, hνMem, hνCard, hμν⟩ := hUnb μ hμMem hμ
    have hSub : hartogs μ ⊆ ν := hartogs_least_cardinal_above hμ hνCard hμν
    exact mem_irrefl ν (hSub ν hνMem)

/-- In pure `ZF`, an ordinal is an aleph-limit cardinal iff it equals `ℵ_α` for `α = 0` or a limit
ordinal `α`. -/
theorem isAlephLimitCardinal_iff_alephValue {κ : V} :
    IsAlephLimitCardinal κ ↔
      ∃ α : V, IsOrdinal α ∧ (α = (0 : V) ∨ IsLimitOrdinal α) ∧ κ = aleph α := by
  constructor
  · intro hκ
    obtain ⟨α, hαEq, _⟩ := existsUnique_aleph_eq_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
    refine ⟨α.val, α.ordinal, ?_, hαEq.symm⟩
    by_cases h0 : α.val = (0 : V)
    · exact Or.inl h0
    · right
      refine ⟨α.ordinal, zero_def (V := V) ▸ h0, fun β hβα ↦ ?_⟩
      have hβOrd : IsOrdinal β := α.ordinal.of_mem hβα
      let := hβOrd
      rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hβα) with hEq | hLt
      · have hSucc : κ = hartogs (aleph β) := by
          rw [← hαEq, ← hEq, aleph_succ β]
        exact (hκ.2.2 ⟨aleph β, aleph_isCardinal, hSucc⟩).elim
      · exact hLt
  · rintro ⟨α, hα, h0 | hLim, rfl⟩
    · subst h0
      rw [aleph_zero]
      refine ⟨isCardinal_ω, subset_refl _, ?_⟩
      rintro ⟨μ, hμ, hEq⟩
      let : IsOrdinal μ := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hFin | hEqω | hInf
      · have hNo : ¬ (succ μ) ≤# μ := by
          intro h
          have hCard := isCardinal_of_mem_ω (ω_succ_closed hFin)
          exact hCard.2 μ (mem_succ_self μ)
            ⟨cardLE_of_subset (fun t ht ↦ mem_succ_iff.mpr (Or.inr ht)), h⟩
        have hSub : hartogs μ ⊆ succ μ := hartogs_least μ (succ μ) hμ.1.succ hNo
        have hMem : succ μ ∈ (ω : V) := ω_succ_closed hFin
        rw [hEq] at hMem
        exact mem_irrefl (succ μ) (hSub (succ μ) hMem)
      · rw [hEqω] at hEq
        have hMem : (ω : V) ∈ hartogs (ω : V) := self_mem_hartogs_of_isOrdinal IsOrdinal.ω
        rw [← hEq] at hMem
        exact mem_irrefl (ω : V) hMem
      · have hωMem : (ω : V) ∈ hartogs μ :=
          (hartogs_isOrdinal μ).transitive μ (self_mem_hartogs_of_isOrdinal hμ.1) (ω : V) hInf
        rw [← hEq] at hωMem
        exact mem_irrefl (ω : V) hωMem
    · have h0α : (0 : V) ∈ α := by
        let : IsOrdinal α := hLim.1
        rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with h | h | h
        · exact h
        · exact (hLim.2.1 (zero_def (V := V) ▸ h.symm)).elim
        · exact (not_mem_empty h).elim
      let := hLim.1
      have hωMem : (ω : V) ∈ aleph α := by
        simpa only [aleph_zero] using aleph_strictMono h0α
      refine ⟨aleph_isCardinal, aleph_isOrdinal.transitive _ hωMem, ?_⟩
      rintro ⟨μ, hμ, hEq⟩
      let : IsOrdinal μ := hμ.1
      rcases IsOrdinal.mem_trichotomy (α := μ) (β := (ω : V)) with hFin | hEqω | hInf
      · have hNo : ¬ (ω : V) ≤# μ :=
          (IsFinite.of_mem_ω hFin).not_cardLE_of_omega_subset (subset_refl _)
        have hSub : hartogs μ ⊆ (ω : V) := hartogs_least μ (ω : V) IsOrdinal.ω hNo
        exact mem_irrefl (ω : V) (hSub (ω : V) (hEq ▸ hωMem))
      · have h1α : succ (0 : V) ∈ α := hLim.2.2 0 h0α
        have hStep := aleph_strictMono h1α
        rw [aleph_succ 0, aleph_zero, ← hEqω, ← hEq] at hStep
        exact mem_irrefl _ hStep
      · have hωμ : (ω : V) ⊆ μ := hμ.1.transitive _ hInf
        obtain ⟨β, hβEq, _⟩ := existsUnique_aleph_eq_of_isCardinal_of_ω_subset hμ hωμ
        have hβα : β.val ∈ α := by
          let : IsOrdinal β.val := β.ordinal
          have hμMem : aleph β.val ∈ aleph α := by
            rw [hβEq, hEq]
            exact self_mem_hartogs_of_isOrdinal hμ.1
          exact aleph_lt_iff.mp hμMem
        have hSuccα : succ β.val ∈ α := hLim.2.2 β.val hβα
        have hStep := aleph_strictMono hSuccα
        rw [aleph_succ β.val, hβEq, ← hEq] at hStep
        exact mem_irrefl _ hStep

/-- Under `AC`, cardinal comparability holds: if `¬ Y ≤# X`, then `X <# Y`. -/
theorem HasChoice.cardLT_of_not_cardLE (hAC : HasChoice V) {X Y : V} (hNot : ¬ Y ≤# X) :
    X <# Y := by
  have hX := hAC.card_spec X
  have hY := hAC.card_spec Y
  let : IsOrdinal (card X) := hX.1.1
  let : IsOrdinal (card Y) := hY.1.1
  rcases IsOrdinal.mem_trichotomy (α := card X) (β := card Y) with hLt | hEq | hGt
  · have hLE : X ≤# Y := hX.2.ge.trans ((cardLE_of_subset (hY.1.1.transitive _ hLt)).trans hY.2.le)
    exact ⟨hLE, hNot⟩
  · exfalso
    apply hNot
    exact hY.2.ge.trans (hEq ▸ hX.2.le)
  · exfalso
    apply hNot
    exact hY.2.ge.trans ((cardLE_of_subset (hX.1.1.transitive _ hGt)).trans hX.2.le)

/-- Pure `ZF` characterization of `rank y` as `⋃_{z ∈ y} succ (rank z)`. -/
theorem mem_rank_iff {y β : V} : β ∈ rank y ↔ ∃ z ∈ y, β ∈ succ (rank z) := by
  constructor
  · intro hβ
    by_contra hNot
    push Not at hNot
    have hβOrd : IsOrdinal β := (rank_isOrdinal y).of_mem hβ
    have hySub : y ⊆ cumulativeHierarchy β := by
      intro z hz
      apply (mem_cumulativeHierarchy_iff_rank_lt hβOrd).mpr
      let : IsOrdinal β := hβOrd
      let : IsOrdinal (rank z) := rank_isOrdinal z
      rcases IsOrdinal.mem_trichotomy (α := rank z) (β := β) with hLt | hEq | hGt
      · exact hLt
      · exact (hNot z hz (mem_succ_iff.mpr (Or.inl hEq.symm))).elim
      · exact (hNot z hz (mem_succ_iff.mpr (Or.inr hGt))).elim
    exact mem_irrefl β (rank_le_of_subset_cumulativeHierarchy hβOrd hySub β hβ)
  · rintro ⟨z, hzy, hβz⟩
    let : IsOrdinal (rank z) := rank_isOrdinal z
    let : IsOrdinal (rank y) := rank_isOrdinal y
    exact Ordinal.subset_succ_iff.mpr (rank_lt_of_mem hzy) β hβz

end AmbientZF

/-! ### Absoluteness in Transitive `ZF` Inner Models -/

section TransitiveInnerModel
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! #### 1. Rank and Cumulative Hierarchy `V_α^U = V_α ∩ U` -/

/-- `rank` is absolute for every transitive inner model `U ⊧ ZF` (without assuming `U` is
definable in `V`). -/
theorem rank_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (x : U) :
    (rank x).val = rank x.val := by
  let T : U := transitiveClosure (SetTheory.singleton x)
  have hTVal : T.val = transitiveClosure (SetTheory.singleton x.val) := by
    rw [transitiveClosure_values_agree hU, singleton_subtype_eq hU]
  let rU : U := classFunctionRestriction rank rank.definable T
  have hrDom : domain rU.val = T.val := by
    rw [← domain_subtype_val hU, domain_classFunctionRestriction]
  have hrFun : rU.val ∈ range rU.val ^ T.val := by
    let := classFunctionRestriction.isFunction rank rank.definable T
    have hMemU : rU ∈ range rU ^ T := by
      have := IsFunction.mem_function rU
      rwa [domain_classFunctionRestriction] at this
    simpa only [range_subtype_val hU] using (mem_function_subtype_iff hU rU T (range rU)).mp hMemU
  have hrVal (y : U) (hyT : y ∈ T) : rU.val ‘ y.val = (rank y).val := by
    apply value_eq_of_kpair_mem hrFun
    exact (kpair_mem_subtype_iff hU rU y (rank y)).mp
      (kpair_mem_classFunctionRestriction.mpr ⟨hyT, rfl⟩)
  let Bad : V := {y ∈ T.val ; rU.val ‘ y ≠ rank y}
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    let : IsNonempty Bad := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ := foundation Bad
    obtain ⟨hyTVal, hyNe⟩ := mem_sep_iff.mp hyBad
    let yU : U := ⟨y, hU T.val T.property y hyTVal⟩
    have hyTU : yU ∈ T := hyTVal
    apply hyNe
    rw [hrVal yU hyTU]
    apply mem_ext
    intro β
    rw [mem_rank_iff]
    constructor
    · intro hβ
      let βU : U := ⟨β, hU (rank yU).val (rank yU).property β hβ⟩
      obtain ⟨zU, hzyU, hβzU⟩ := mem_rank_iff.mp (show βU ∈ rank yU from hβ)
      have hzTVal : zU.val ∈ T.val :=
        (hTVal.symm ▸ transitiveClosure.isTransitive _).transitive y hyTVal zU.val hzyU
      have hzNotBad : zU.val ∉ Bad := fun hBad ↦ hMin zU.val hBad hzyU
      have hzAgree : rU.val ‘ zU.val = rank zU.val := by
        by_contra hNez
        exact hzNotBad (mem_sep_iff.mpr ⟨hzTVal, hNez⟩)
      have hzRank : (rank zU).val = rank zU.val := (hrVal zU hzTVal).symm.trans hzAgree
      refine ⟨zU.val, hzyU, ?_⟩
      have hSucc : (succ (rank zU)).val = succ (rank zU.val) := by
        rw [transitiveSubtype_succ_val hU, hzRank]
      exact hSucc ▸ hβzU
    · rintro ⟨z, hzy, hβz⟩
      let zU : U := ⟨z, hU yU.val yU.property z hzy⟩
      have hzTVal : zU.val ∈ T.val :=
        (hTVal.symm ▸ transitiveClosure.isTransitive _).transitive y hyTVal z hzy
      have hzNotBad : z ∉ Bad := fun hBad ↦ hMin z hBad hzy
      have hzAgree : rU.val ‘ z = rank z := by
        by_contra hNez
        exact hzNotBad (mem_sep_iff.mpr ⟨hzTVal, hNez⟩)
      have hzRank : (rank zU).val = rank z := (hrVal zU hzTVal).symm.trans hzAgree
      have hSucc : (succ (rank zU)).val = succ (rank z) := by
        rw [transitiveSubtype_succ_val hU, hzRank]
      have hβSucc : β ∈ (succ (rank zU)).val := hSucc.symm ▸ hβz
      let βU : U := ⟨β, hU _ (succ (rank zU)).property β hβSucc⟩
      exact (mem_rank_iff.mpr ⟨zU, hzy, hβSucc⟩ : βU ∈ rank yU)
  have hxT : x ∈ T := by
    change x.val ∈ T.val
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  by_contra hNe
  have hxBad : x.val ∈ Bad := mem_sep_iff.mpr ⟨hxT, by rw [hrVal x hxT]; exact hNe⟩
  rw [hBadEmpty] at hxBad
  exact not_mem_empty hxBad

/-- For every ordinal `α ∈ U`, the cumulative hierarchy stage `V_α^U` equals `V_α ∩ U`. -/
theorem mem_cumulativeHierarchy_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {α : U} (hα : IsOrdinal α) (x : V) :
    x ∈ (cumulativeHierarchy α).val ↔ x ∈ cumulativeHierarchy α.val ∧ x ∈ U := by
  have hαV : IsOrdinal α.val := (isOrdinal_subtype_iff hU α).mp hα
  constructor
  · intro hx
    have hxU : x ∈ U := hU _ (cumulativeHierarchy α).property x hx
    let xU : U := ⟨x, hxU⟩
    have hRankU : rank xU ∈ α := (mem_cumulativeHierarchy_iff_rank_lt hα).mp hx
    have hRankV : rank x ∈ α.val := by
      rw [← rank_subtype_val hU xU]
      exact hRankU
    exact ⟨(mem_cumulativeHierarchy_iff_rank_lt hαV).mpr hRankV, hxU⟩
  · rintro ⟨hxV, hxU⟩
    let xU : U := ⟨x, hxU⟩
    have hRankV : rank x ∈ α.val := (mem_cumulativeHierarchy_iff_rank_lt hαV).mp hxV
    have hRankU : rank xU ∈ α := by
      change (rank xU).val ∈ α.val
      rwa [rank_subtype_val hU xU]
    exact (mem_cumulativeHierarchy_iff_rank_lt hα).mpr hRankU

/-- When `U` is definable in `V`, `V_α^U` literally equals the separated set `{x ∈ V_α ; x ∈ U}`. -/
theorem cumulativeHierarchy_subtype_val_eq_sep (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hDef : ℒₛₑₜ-predicate[V] (fun x : V ↦ x ∈ U))
    {α : U} (hα : IsOrdinal α) :
    (cumulativeHierarchy α).val = sep (cumulativeHierarchy α.val) (fun x : V ↦ x ∈ U) hDef := by
  apply mem_ext
  intro x
  rw [mem_cumulativeHierarchy_subtype_val hU hα x, mem_sep_iff]

/-! #### 2. Cardinality, Cardinals, and Limit Cardinals -/

/-- Cardinal inequality `X ≤# Y` is upward absolute from a transitive model `U ⊧ Z`. -/
theorem cardLE_of_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X Y : U} (h : X ≤# Y) :
    X.val ≤# Y.val := by
  obtain ⟨f, hf, hInj⟩ := h
  exact ⟨f.val, (mem_function_subtype_iff hU f X Y).mp hf, (injective_subtype_iff hU f).mp hInj⟩

/-- Cardinal equivalence `X ≋ Y` is upward absolute from a transitive model `U ⊧ Z`. -/
theorem cardEQ_of_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X Y : U} (h : X ≋ Y) :
    X.val ≋ Y.val :=
  ⟨cardLE_of_subtype hU h.1, cardLE_of_subtype hU h.2⟩

/-- Every ambient cardinal belonging to `U` is a cardinal in `U`. -/
theorem isCardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsCardinal κ.val) : IsCardinal κ := by
  refine ⟨(isOrdinal_subtype_iff hU κ).mpr hκ.1, ?_⟩
  intro β hβ hEq
  exact hκ.2 β.val hβ (cardEQ_of_subtype hU hEq)

/-- For any set `X ∈ U` that is well-orderable in `U`, its cardinality in `U` is at least its
ambient cardinality: `card X.val ⊆ (card X).val`. -/
theorem card_val_subset_card_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {X : U}
    (hX : ∃ κ : U, IsCardinal κ ∧ κ ≋ X) :
    card X.val ⊆ (card X).val := by
  have hSpecU := card_spec hX
  have hCardOrdV : IsOrdinal (card X).val := (isOrdinal_subtype_iff hU (card X)).mp hSpecU.1.1
  have hEqV : (card X).val ≋ X.val := cardEQ_of_subtype hU hSpecU.2
  have hExistsV : ∃ κ : V, IsCardinal κ ∧ κ ≋ X.val :=
    ⟨card (card X).val, card_isCardinal_of_isOrdinal hCardOrdV,
      (card_cardEQ_of_isOrdinal hCardOrdV).trans hEqV⟩
  have hSpecV := card_spec hExistsV
  let : IsOrdinal (card X.val) := hSpecV.1.1
  let : IsOrdinal (card X).val := hCardOrdV
  rcases IsOrdinal.subset_or_supset (card X.val) (card X).val with hSub | hSup
  · exact hSub
  · rcases IsOrdinal.subset_iff.mp hSup with hEq | hLt
    · rw [hEq]
    · exact (hSpecV.1.2 (card X).val hLt (hEqV.trans hSpecV.2.symm)).elim

/-- For every ordinal `α ∈ U`, `card α.val ⊆ (card α).val`. -/
theorem card_val_subset_card_subtype_of_isOrdinal (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsOrdinal α) : card α.val ⊆ (card α).val :=
  card_val_subset_card_subtype hU (exists_isCardinal_cardEQ_of_isOrdinal hα)

/-- In pure `ZF`, every ambient aleph-limit cardinal belonging to `U` is an aleph-limit cardinal
in `U`. -/
theorem isAlephLimitCardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsAlephLimitCardinal κ.val) : IsAlephLimitCardinal κ := by
  have hωSub : (ω : U) ⊆ κ := by
    apply (subset_subtype_iff hU (ω : U) κ).mpr
    simpa only [omega_subtype_eq hU] using hκ.2.1
  refine ⟨isCardinal_subtype_of_val hU hκ.1, hωSub, ?_⟩
  rintro ⟨μ, hμCardU, hEq⟩
  have hμMem : μ.val ∈ κ.val := hEq.symm ▸ self_mem_hartogs_of_isOrdinal hμCardU.1
  have hνMem : hartogs μ.val ∈ κ.val := hκ.hartogs_mem hμMem
  let νU : U := ⟨hartogs μ.val, hU κ.val κ.property (hartogs μ.val) hνMem⟩
  have hνCardU : IsCardinal νU := isCardinal_subtype_of_val hU (hartogs_isCardinal μ.val)
  have hμνU : μ ∈ νU := self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hμMem)
  have hSub : hartogs μ ⊆ νU := hartogs_least_cardinal_above hμCardU hνCardU hμνU
  rw [← hEq] at hSub
  exact mem_irrefl νU (hSub νU hνMem)

theorem isAlephLimitCardinal_subtype_of_isLimitCardinal (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsLimitCardinal κ.val) : IsAlephLimitCardinal κ :=
  isAlephLimitCardinal_subtype_of_val hU hκ.isAlephLimitCardinal

/-! #### 3. Cofinality, Regularity, and Weak Inaccessibility -/

/-- For every limit ordinal `α ∈ U`, its cofinality in `U` is at least its ambient cofinality:
`cofinality α.val ⊆ (cofinality α).val`. -/
theorem cofinality_val_subset_cofinality_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsLimitOrdinal α) :
    cofinality α.val ⊆ (cofinality α).val := by
  have hαV : IsLimitOrdinal α.val := (isLimitOrdinal_subtype_iff hU α).mp hα
  have hHasU : HasCofinalFunction α := hasCofinalFunction_of_isLimitOrdinal hα
  have hHasV : HasCofinalFunction α.val := hasCofinalFunction_of_isLimitOrdinal hαV
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHasU
  have hfV : IsCofinalFunction f.val (cofinality α).val α.val :=
    (isCofinalFunction_subtype_iff hU f (cofinality α) α).mp hf
  exact cofinality_least hHasV ((isOrdinal_subtype_iff hU _).mp (cofinality_isOrdinal hHasU))
    ⟨f.val, hfV⟩

/-- Combined cardinality and cofinality lower bounds for limit ordinals in a transitive `ZF`
inner model. -/
theorem limitOrdinal_card_and_cofinality_le_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {α : U}
    (hα : IsLimitOrdinal α) :
    card α.val ⊆ (card α).val ∧ cofinality α.val ⊆ (cofinality α).val :=
  ⟨card_val_subset_card_subtype_of_isOrdinal hU hα.1,
   cofinality_val_subset_cofinality_subtype hU hα⟩

private theorem not_isRegular_succ {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {β : W} (hβ : IsOrdinal β) : ¬ IsRegular (succ β) := by
  intro hReg
  have hHas : HasCofinalFunction (succ β) := by
    by_contra hNo
    have hEq : cofinality (succ β) = ∅ := by simp [cofinality, hNo]
    rw [hReg] at hEq
    exact not_mem_empty (hEq ▸ mem_succ_self β)
  obtain ⟨f, hf⟩ := cofinality_hasFunction hHas
  have hβMem : β ∈ ⋃ˢ range f := hf.2.2.symm ▸ mem_succ_self β
  obtain ⟨y, hyRan, hβy⟩ := mem_sUnion_iff.mp hβMem
  have hySucc : y ∈ succ β := hf.2.1 y hyRan
  rcases mem_succ_iff.mp hySucc with hEq | hyβ
  · exact mem_irrefl β (hEq ▸ hβy)
  · exact mem_irrefl β (hβ.transitive y hyβ β hβy)

private theorem isRegular_zero {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    IsRegular (0 : W) := by
  by_cases hHas : HasCofinalFunction (0 : W)
  · have hId : IsCofinalFunction (∅ : W) (0 : W) (0 : W) := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · apply mem_function.intro (empty_subset _)
        intro x hx; exact (not_mem_empty hx).elim
      · intro β hβ; exact (not_mem_empty hβ).elim
      · intro y hy
        obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
        exact (not_mem_empty hxy).elim
      · apply mem_ext; intro z
        simp only [mem_sUnion_iff, mem_range_iff, not_mem_empty, false_and, exists_false,
          zero_def]
    exact subset_empty_iff_eq_empty.mp (cofinality_least hHas IsOrdinal.zero ⟨∅, hId⟩)
  · rw [zero_def] at hHas
    unfold IsRegular
    simp [cofinality, hHas, zero_def]

/-- Every ambient regular ordinal (in particular, every regular cardinal) belonging to `U` is
regular in `U`. -/
theorem isRegular_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκOrd : IsOrdinal κ.val) (hReg : IsRegular κ.val) : IsRegular κ := by
  by_cases h0 : κ.val = (0 : V)
  · have hκ0 : κ = (0 : U) := Subtype.ext (h0.trans (transitiveSubtype_zero_val hU).symm)
    rw [hκ0]
    exact isRegular_zero
  · have hNoSucc : ¬ ∃ β : V, κ.val = succ β := by
      rintro ⟨β, hβEq⟩
      have hβOrd : IsOrdinal β := hκOrd.of_mem (hβEq.symm ▸ mem_succ_self β)
      exact not_isRegular_succ hβOrd (hβEq ▸ hReg)
    have hLimV : IsLimitOrdinal κ.val :=
        ⟨hκOrd, zero_def (V := V) ▸ h0, fun x hx ↦ by
          let := (hκOrd).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hNoSucc ⟨x, h.symm⟩).elim
          · exact h⟩
    have hLimU : IsLimitOrdinal κ := (isLimitOrdinal_subtype_iff hU κ).mpr hLimV
    have hLower : κ.val ⊆ (cofinality κ).val :=
      hReg ▸ cofinality_val_subset_cofinality_subtype hU hLimU
    have hUpper : (cofinality κ).val ⊆ κ.val :=
      (subset_subtype_iff hU (cofinality κ) κ).mp
        (cofinality_least (hasCofinalFunction_of_isLimitOrdinal hLimU) hLimU.1
          ⟨identity κ, identity_isCofinalFunction hLimU⟩)
    exact Subtype.ext (subset_antisymm hUpper hLower)

theorem isRegular_cardinal_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsCardinal κ.val) (hReg : IsRegular κ.val) : IsRegular κ :=
  isRegular_subtype_of_val hU hκ.1 hReg

/-- In pure `ZF`, every ambient weakly inaccessible cardinal (`IsZFAlephWeaklyInaccessible`) in `U`
is weakly inaccessible in `U`. -/
theorem isZFAlephWeaklyInaccessible_subtype_of_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsZFAlephWeaklyInaccessible κ.val) : IsZFAlephWeaklyInaccessible κ :=
  ⟨isAlephLimitCardinal_subtype_of_val hU hκ.1,
   isRegular_subtype_of_val hU hκ.1.1.1 hκ.2.1,
   fun hEq ↦ hκ.2.2 ((congrArg Subtype.val hEq).trans (omega_subtype_eq hU))⟩

theorem isZFAlephWeaklyInaccessible_subtype_of_isWeaklyInaccessible
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {κ : U}
    (hκ : IsWeaklyInaccessible κ.val) : IsZFAlephWeaklyInaccessible κ :=
  isZFAlephWeaklyInaccessible_subtype_of_val hU hκ.isZFAlephWeaklyInaccessible

/-! #### 4. Inner Models Satisfying Choice: Limit and Inaccessible Cardinals -/

/-- When `U` satisfies Choice, every ambient limit cardinal belonging to `U` satisfies the
repository's `IsLimitCardinal` predicate in `U`. -/
theorem isLimitCardinal_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsAlephLimitCardinal κ.val) :
    IsLimitCardinal κ :=
  (hAC.isAlephLimitCardinal_iff_isLimitCardinal).mp (isAlephLimitCardinal_subtype_of_val hU hκ)

theorem isLimitCardinal_subtype_of_isLimitCardinal_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsLimitCardinal κ.val) :
    IsLimitCardinal κ :=
  isLimitCardinal_subtype_of_hasChoice hU hAC hκ.isAlephLimitCardinal

/-- When `U` satisfies Choice, every ambient weakly inaccessible cardinal belonging to `U`
satisfies `IsWeaklyInaccessible` in `U`. -/
theorem isWeaklyInaccessible_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsZFAlephWeaklyInaccessible κ.val) :
    IsWeaklyInaccessible κ :=
  (hAC.isZFAlephWeaklyInaccessible_iff_isWeaklyInaccessible).mp
    (isZFAlephWeaklyInaccessible_subtype_of_val hU hκ)

theorem isWeaklyInaccessible_subtype_of_isWeaklyInaccessible_of_hasChoice
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hAC : HasChoice U) {κ : U}
    (hκ : IsWeaklyInaccessible κ.val) : IsWeaklyInaccessible κ :=
  isWeaklyInaccessible_subtype_of_hasChoice hU hAC hκ.isZFAlephWeaklyInaccessible

theorem one_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((1 : U)).val = (1 : V) := by
  have h1U : (1 : U) = succ (0 : U) := by
    apply mem_ext; intro x
    simp only [one_def, mem_singleton_iff, mem_succ_iff, zero_def, not_mem_empty, or_false]
  have h1V : (1 : V) = succ (0 : V) := by
    apply mem_ext; intro x
    simp only [one_def, mem_singleton_iff, mem_succ_iff, zero_def, not_mem_empty, or_false]
  rw [h1U, transitiveSubtype_succ_val hU, transitiveSubtype_zero_val hU, ← h1V]

theorem two_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : ((2 : U)).val = (2 : V) := by
  have h2U : (2 : U) = succ (1 : U) := by
    apply mem_ext; intro x
    simp only [mem_two_iff, mem_succ_iff, one_def, mem_singleton_iff, or_comm]
  have h2V : (2 : V) = succ (1 : V) := by
    apply mem_ext; intro x
    simp only [mem_two_iff, mem_succ_iff, one_def, mem_singleton_iff, or_comm]
  rw [h2U, transitiveSubtype_succ_val hU, one_subtype_val hU, ← h2V]

/-- Binary functions inside `U` form a subset of the ambient binary function space:
`((2 : U) ^ μ).val ⊆ (2 : V) ^ μ.val`. -/
theorem two_pow_subtype_subset (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (μ : U) :
    ((2 : U) ^ μ).val ⊆ (2 : V) ^ μ.val := by
  intro f hf
  let fU : U := ⟨f, hU _ ((2 : U) ^ μ).property f hf⟩
  have hfV : f ∈ ((2 : U)).val ^ μ.val :=
    (mem_function_subtype_iff hU fU μ (2 : U)).mp hf
  rwa [two_subtype_val hU] at hfV

/-- When `U` satisfies Choice, every ambient strong limit cardinal belonging to `U` is a strong
limit cardinal in `U`: for any `U`-cardinal `μ < κ`, `((2 : U)^μ).val ⊆ (2 : V)^μ <# κ` rules out
`κ ≤# (2 : U)^μ` in `U`, and cardinal comparability under `HasChoice U` yields `(2 : U)^μ <# κ`. -/
theorem isStrongLimitCardinal_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsStrongLimitCardinal κ.val) :
    IsStrongLimitCardinal κ := by
  have hωSub : (ω : U) ⊆ κ := by
    apply (subset_subtype_iff hU (ω : U) κ).mpr
    simpa only [omega_subtype_eq hU] using hκ.2.1
  refine ⟨isCardinal_subtype_of_val hU hκ.1, hωSub, ?_⟩
  intro μ hμκ _hμCardU
  have hμOrdV : IsOrdinal μ.val := hκ.1.1.of_mem hμκ
  let ν : V := card μ.val
  have hνCard : IsCardinal ν := card_isCardinal_of_isOrdinal hμOrdV
  have hνEq : ν ≋ μ.val := card_cardEQ_of_isOrdinal hμOrdV
  have hνκ : ν ∈ κ.val := card_mem_of_mem_of_isCardinal hκ.1 hμOrdV hμκ
  have hPowLT : (2 : V) ^ ν <# κ.val := hκ.2.2 ν hνκ hνCard
  have hTwoPowLE : (2 : V) ^ μ.val ≤# (2 : V) ^ ν :=
    (two_pow_cardEQ_power μ.val).le.trans (hνEq.ge.power.trans (two_pow_cardEQ_power ν).ge)
  have hNotLE_V : ¬ κ.val ≤# ((2 : U) ^ μ).val := by
    intro hκLE
    exact hPowLT.2
      (hκLE.trans ((cardLE_of_subset (two_pow_subtype_subset hU μ)).trans hTwoPowLE))
  have hNotLE_U : ¬ κ ≤# (2 : U) ^ μ :=
    fun h ↦ hNotLE_V (cardLE_of_subtype hU h)
  exact hAC.cardLT_of_not_cardLE hNotLE_U

/-- When `U` satisfies Choice, every ambient inaccessible cardinal belonging to `U` is inaccessible
in `U`. -/
theorem isInaccessible_subtype_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hAC : HasChoice U) {κ : U} (hκ : IsInaccessible κ.val) :
    IsInaccessible κ :=
  ⟨isStrongLimitCardinal_subtype_of_hasChoice hU hAC hκ.1,
   isRegular_subtype_of_val hU hκ.1.1.1 hκ.2.1,
   fun hEq ↦ hκ.2.2 ((congrArg Subtype.val hEq).trans (omega_subtype_eq hU))⟩

theorem isLimitCardinal_subtype_of_AC [U↓[ℒₛₑₜ] ⊧* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsAlephLimitCardinal κ.val) : IsLimitCardinal κ :=
  isLimitCardinal_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

theorem isWeaklyInaccessible_subtype_of_AC [U↓[ℒₛₑₜ] ⊧* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsZFAlephWeaklyInaccessible κ.val) : IsWeaklyInaccessible κ :=
  isWeaklyInaccessible_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

theorem isInaccessible_subtype_of_AC [U↓[ℒₛₑₜ] ⊧* 𝗔𝗖] (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {κ : U} (hκ : IsInaccessible κ.val) : IsInaccessible κ :=
  isInaccessible_subtype_of_hasChoice hU (models_AC_iff.mp inferInstance) hκ

/-! #### 5. Convenience Wrappers for Inner Models Containing All Ordinals -/

theorem mem_cumulativeHierarchy_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsOrdinal α) (x : V) :
    x ∈ (cumulativeHierarchy (⟨α, hOrd α hα⟩ : U)).val ↔ x ∈ cumulativeHierarchy α ∧ x ∈ U :=
  mem_cumulativeHierarchy_subtype_val hU ((isOrdinal_subtype_iff hU ⟨α, hOrd α hα⟩).mpr hα) x

theorem isCardinal_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsCardinal κ) :
    IsCardinal (⟨κ, hOrd κ hκ.1⟩ : U) :=
  isCardinal_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1⟩) hκ

theorem isAlephLimitCardinal_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsAlephLimitCardinal κ) :
    IsAlephLimitCardinal (⟨κ, hOrd κ hκ.1.1⟩ : U) :=
  isAlephLimitCardinal_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1.1⟩) hκ

theorem card_le_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsOrdinal α) :
    card α ⊆ (card (⟨α, hOrd α hα⟩ : U)).val :=
  card_val_subset_card_subtype_of_isOrdinal hU (α := (⟨α, hOrd α hα⟩ : U))
    ((isOrdinal_subtype_iff hU ⟨α, hOrd α hα⟩).mpr hα)

theorem cofinality_le_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {α : V} (hα : IsLimitOrdinal α) :
    cofinality α ⊆ (cofinality (⟨α, hOrd α hα.1⟩ : U)).val :=
  cofinality_val_subset_cofinality_subtype hU (α := (⟨α, hOrd α hα.1⟩ : U))
    ((isLimitOrdinal_subtype_iff hU ⟨α, hOrd α hα.1⟩).mpr hα)

theorem isRegular_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκOrd : IsOrdinal κ) (hReg : IsRegular κ) :
    IsRegular (⟨κ, hOrd κ hκOrd⟩ : U) :=
  isRegular_subtype_of_val hU (κ := ⟨κ, hOrd κ hκOrd⟩) hκOrd hReg

theorem isZFAlephWeaklyInaccessible_innerModel (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) {κ : V} (hκ : IsZFAlephWeaklyInaccessible κ) :
    IsZFAlephWeaklyInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isZFAlephWeaklyInaccessible_subtype_of_val hU (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

theorem isLimitCardinal_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsAlephLimitCardinal κ) :
    IsLimitCardinal (⟨κ, hOrd κ hκ.1.1⟩ : U) :=
  isLimitCardinal_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1⟩) hκ

theorem isWeaklyInaccessible_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsZFAlephWeaklyInaccessible κ) :
    IsWeaklyInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isWeaklyInaccessible_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

theorem isInaccessible_innerModel_of_hasChoice (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U) (hAC : HasChoice U) {κ : V}
    (hκ : IsInaccessible κ) :
    IsInaccessible (⟨κ, hOrd κ hκ.1.1.1⟩ : U) :=
  isInaccessible_subtype_of_hasChoice hU hAC (κ := ⟨κ, hOrd κ hκ.1.1.1⟩) hκ

end TransitiveInnerModel

end
end FFL.FirstOrder.SetTheory

/-! ### InnerModelEquality -/

namespace FFL.FirstOrder.SetTheory
section

/-! ### Equality of Transitive `ZF` Inner Models with the Same Sets of Ordinals (Vopěnka–Hrbáček)

We prove in pure ambient `ZF` that if `M₁, M₂ ⊆ V` are two transitive inner models of `ZF`
(containing all ordinals and inheriting ambient `∈`), at least one of which satisfies the Axiom of
Choice, and `M₁` and `M₂` have the same sets of ordinals, then `M₁ = M₂`:
1. **Pairs of ordinals** (`ordinalPairs_mem_of_ordSets_subset`): the canonical lexicographic
   well-ordering on `θ ×ˢ θ` is absolute, so its unique order-isomorphism with an ordinal `τ`
   yields a single bijection `f : τ ≃ θ ×ˢ θ` belonging to both `M₁` and `M₂`. Pulling any
   `S ⊆ θ ×ˢ θ` back to a set of ordinals transfers `S ∈ M₁ → S ∈ M₂`.
2. **Inclusion `M₁ ⊆ M₂` (`innerModel_subset_of_ordSets_subset_of_hasChoice`)**: assuming
   `HasChoice M₁` and `OrdSets(M₁) ⊆ M₂`, for any `x ∈ M₁` we well-order `T = TC({x})` in `M₁`
   via `g : θ ≃ T`, pull membership back to `E ⊆ θ ×ˢ θ` (hence `E ∈ M₂`), collapse `(θ, E)` via
   Mostowski collapse inside `M₂` to a transitive set `D ∈ M₂`, and identify `D = T` in `V` by
   `classMembershipIso_unique`, giving `x ∈ T = D ∈ M₂`.
3. **Reverse inclusion `M₂ ⊆ M₁` (`innerModel_rev_subset_of_hasChoice_and_ordSets_subset`)**:
   assuming `HasChoice M₁`, `M₁ ⊆ M₂`, and `OrdSets(M₂) ⊆ M₁`:
   - *Induction step* (`mem_of_subset_of_hasChoice_and_ordSets_subset`): if `y ∈ M₂` and `y ⊆ M₁`,
     then `y ⊆ V_{rank y}^{M₁} ∈ M₁` (by `mem_cumulativeHierarchy_subtype_val`); well-ordering
     `V_{rank y}^{M₁}` via `g : θ ≃ V_{rank y}^{M₁}` in `M₁` (hence also in `M₂`), the index set
     `A = {ξ ∈ θ | g ‘ ξ ∈ y} ∈ M₂` is a set of ordinals, hence `A ∈ M₁`, recovering
     `y = g “ A ∈ M₁`.
   - *Closing the induction*: on `TC({x})`, membership in `M₁` coincides with membership in the
     single ambient set `W = (V_{succ (rank x)}^{M₁}).val ∈ V` (again by
     `mem_cumulativeHierarchy_subtype_val`), so ambient Foundation on `{y ∈ TC({x}) ; y ∉ W}`
     closes the induction without assuming `M₁` or `M₂` is definable in `V`.
4. **Main Theorem (`innerModel_eq_of_same_ordSets_of_hasChoice`)**: if `HasChoice M₁ ∨ HasChoice M₂`
   and `∀ S, (∀ α ∈ S, IsOrdinal α) → (S ∈ M₁ ↔ S ∈ M₂)`, then `M₁ = M₂`. -/

/-! ### Absoluteness of Images, Membership Relations, Products, and Order Isomorphisms -/

section SubtypeOrderAbsoluteness
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem image_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f A : U) :
    (f “ A).val = f.val “ A.val := by
  apply mem_ext
  intro y
  rw [mem_image_iff]
  constructor
  · intro hy
    let yU : U := ⟨y, hU _ (f “ A).property y hy⟩
    obtain ⟨xU, hxA, hxy⟩ := mem_image_iff.mp (show yU ∈ f “ A from hy)
    exact ⟨xU.val, hxA, (kpair_mem_subtype_iff hU f xU yU).mp hxy⟩
  · rintro ⟨x, hxA, hxy⟩
    have hxU : x ∈ U := hU _ A.property x hxA
    have hyU : y ∈ U := (kpair_components_mem_of_mem_transitive hU (hU _ f.property _ hxy)).2
    exact (mem_image_iff.mpr ⟨(⟨x, hxU⟩ : U), hxA,
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ : (⟨y, hyU⟩ : U) ∈ f “ A)

theorem memRelOn_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (α : U) :
    (memRelOn α).val = memRelOn α.val := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (memRelOn α).property p hp⟩
    obtain ⟨x, hx, y, hy, hpEq⟩ := mem_prod_iff.mp (sep_subset pU (show pU ∈
      memRelOn α from hp))
    have hxy : x ∈ y := (kpair_mem_memRelOn_iff.mp (hpEq ▸ (show pU ∈
      memRelOn α from hp))).2.2
    have hpVal : p = ⟨x.val, y.val⟩ₖ :=
      (congrArg Subtype.val hpEq).trans (transitiveSubtype_kpair_val hU x y)
    rw [hpVal]
    exact kpair_mem_memRelOn_iff.mpr ⟨hx, hy, hxy⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (sep_subset p hp)
    have hxy : x ∈ y := (kpair_mem_memRelOn_iff.mp hp).2.2
    let xU : U := ⟨x, hU _ α.property x hx⟩
    let yU : U := ⟨y, hU _ α.property y hy⟩
    have hMem : (⟨xU, yU⟩ₖ : U) ∈ memRelOn α :=
      kpair_mem_memRelOn_iff.mpr ⟨hx, hy, hxy⟩
    exact (transitiveSubtype_kpair_val hU xU yU) ▸ hMem

theorem orderProdRel_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (R X S Y : U) :
    (orderProdRel R X S Y).val = orderProdRel R.val X.val S.val Y.val := by
  apply mem_ext
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (orderProdRel R X S Y).property p hp⟩
    have hpMem : pU ∈ orderProdRel R X S Y := hp
    obtain ⟨q₁, hq₁, q₂, hq₂, hpEq⟩ := mem_prod_iff.mp (orderProdRel_subset_prod R X S Y pU hpMem)
    obtain ⟨x₁, hx₁, y₁, hy₁, hq₁Eq⟩ := mem_prod_iff.mp hq₁
    obtain ⟨x₂, hx₂, y₂, hy₂, hq₂Eq⟩ := mem_prod_iff.mp hq₂
    have hpKpair : pU = ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ := by rw [hpEq, hq₁Eq, hq₂Eq]
    have hLex := (kpair_mem_orderProdRel_iff.mp (hpKpair ▸ hpMem)).2.2.2.2
    have hpVal : p = ⟨⟨x₁.val, y₁.val⟩ₖ, ⟨x₂.val, y₂.val⟩ₖ⟩ₖ := by
      rw [show p = pU.val from rfl, hpKpair, transitiveSubtype_kpair_val hU,
        transitiveSubtype_kpair_val hU, transitiveSubtype_kpair_val hU]
    rw [hpVal]
    refine kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, ?_⟩
    rcases hLex with hS | ⟨hEq, hR⟩
    · exact Or.inl ((kpair_mem_subtype_iff hU S y₁ y₂).mp hS)
    · exact Or.inr ⟨congrArg Subtype.val hEq, (kpair_mem_subtype_iff hU R x₁ x₂).mp hR⟩
  · intro hp
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ :=
      mem_prod_iff.mp (orderProdRel_subset_prod R.val X.val S.val Y.val p hp)
    obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := mem_prod_iff.mp hq₁
    obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := mem_prod_iff.mp hq₂
    have hLex := (kpair_mem_orderProdRel_iff.mp hp).2.2.2.2
    let x₁U : U := ⟨x₁, hU _ X.property x₁ hx₁⟩
    let y₁U : U := ⟨y₁, hU _ Y.property y₁ hy₁⟩
    let x₂U : U := ⟨x₂, hU _ X.property x₂ hx₂⟩
    let y₂U : U := ⟨y₂, hU _ Y.property y₂ hy₂⟩
    have hMem : (⟨⟨x₁U, y₁U⟩ₖ, ⟨x₂U, y₂U⟩ₖ⟩ₖ : U) ∈ orderProdRel R X S Y := by
      refine kpair_mem_orderProdRel_iff.mpr ⟨hx₁, hy₁, hx₂, hy₂, ?_⟩
      rcases hLex with hS | ⟨hEq, hR⟩
      · exact Or.inl ((kpair_mem_subtype_iff hU S y₁U y₂U).mpr hS)
      · exact Or.inr ⟨Subtype.ext hEq, (kpair_mem_subtype_iff hU R x₁U x₂U).mpr hR⟩
    have hVal : (⟨⟨x₁U, y₁U⟩ₖ, ⟨x₂U, y₂U⟩ₖ⟩ₖ : U).val = ⟨⟨x₁, y₁⟩ₖ, ⟨x₂, y₂⟩ₖ⟩ₖ := by
      rw [transitiveSubtype_kpair_val hU, transitiveSubtype_kpair_val hU,
        transitiveSubtype_kpair_val hU]
    exact hVal ▸ hMem

theorem bijective_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    Bijective f X Y ↔ Bijective f.val X.val Y.val := by
  simp only [Bijective, mem_function_subtype_iff hU, injective_subtype_iff hU]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h; rw [← range_subtype_val hU, h]
  · intro h; exact Subtype.ext ((range_subtype_val hU f).trans h)

theorem isOrderIso_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (R X S Y f : U) :
    IsOrderIso R X S Y f ↔ IsOrderIso R.val X.val S.val Y.val f.val := by
  simp only [IsOrderIso, mem_function_subtype_iff hU, injective_subtype_iff hU]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · constructor
    · intro h; rw [← range_subtype_val hU, h]
    · intro h; exact Subtype.ext ((range_subtype_val hU f).trans h)
  · constructor
    · intro h x₁ hx₁ x₂ hx₂
      let x₁U : U := ⟨x₁, hU _ X.property x₁ hx₁⟩
      let x₂U : U := ⟨x₂, hU _ X.property x₂ hx₂⟩
      have hU' := h x₁U hx₁ x₂U hx₂
      rw [kpair_mem_subtype_iff hU R x₁U x₂U, kpair_mem_subtype_iff hU S (f ‘ x₁U) (f ‘ x₂U),
        value_subtype_val hU f x₁U, value_subtype_val hU f x₂U] at hU'
      exact hU'
    · intro h x₁ hx₁ x₂ hx₂
      rw [kpair_mem_subtype_iff hU R x₁ x₂, kpair_mem_subtype_iff hU S (f ‘ x₁) (f ‘ x₂),
        value_subtype_val hU f x₁, value_subtype_val hU f x₂]
      exact h x₁.val hx₁ x₂.val hx₂

end SubtypeOrderAbsoluteness

/-! ### Step 1: Transferring Sets of Pairs of Ordinals Between Inner Models -/

section TwoInnerModels
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M₁ M₂ : Set V}
variable [Nonempty M₁] [M₁↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [Nonempty M₂] [M₂↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- For any ordinal `θ` belonging to both transitive `ZF` models `M₁` and `M₂`, the canonical
lexicographic well-order on `θ ×ˢ θ` has the exact same order type `τ` and unique order
isomorphism `f : τ ≃ θ ×ˢ θ` in `M₁`, `M₂`, and `V`. -/
theorem exists_shared_ordinalProd_bijection
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    {θ : V} (hθ : IsOrdinal θ) (hθ₁ : θ ∈ M₁) (hθ₂ : θ ∈ M₂) :
    ∃ (τ f : V) (hτ₁ : τ ∈ M₁) (hτ₂ : τ ∈ M₂) (hf₁ : f ∈ M₁) (hf₂ : f ∈ M₂),
      IsOrdinal τ ∧
      Bijective (⟨f, hf₁⟩ : M₁) ⟨τ, hτ₁⟩ ((⟨θ, hθ₁⟩ : M₁) ×ˢ (⟨θ, hθ₁⟩ : M₁)) ∧
      Bijective (⟨f, hf₂⟩ : M₂) ⟨τ, hτ₂⟩ ((⟨θ, hθ₂⟩ : M₂) ×ˢ (⟨θ, hθ₂⟩ : M₂)) ∧
      Bijective f τ (θ ×ˢ θ) := by
  let θ₁ : M₁ := ⟨θ, hθ₁⟩
  let θ₂ : M₂ := ⟨θ, hθ₂⟩
  have hθOrd₁ : IsOrdinal θ₁ := (isOrdinal_subtype_iff hTrans₁ θ₁).mpr hθ
  have hθOrd₂ : IsOrdinal θ₂ := (isOrdinal_subtype_iff hTrans₂ θ₂).mpr hθ
  let : IsOrdinal θ := hθ
  let : IsOrdinal θ₁ := hθOrd₁
  let : IsOrdinal θ₂ := hθOrd₂
  let R₁ : M₁ := orderProdRel (memRelOn θ₁) θ₁ (memRelOn θ₁) θ₁
  let R₂ : M₂ := orderProdRel (memRelOn θ₂) θ₂ (memRelOn θ₂) θ₂
  let RV : V := orderProdRel (memRelOn θ) θ (memRelOn θ) θ
  have hR₁Val : R₁.val = RV := by
    simp only [R₁, RV]
    rw [orderProdRel_subtype_val hTrans₁, memRelOn_subtype_val hTrans₁]
  have hR₂Val : R₂.val = RV := by
    simp only [R₂, RV]
    rw [orderProdRel_subtype_val hTrans₂, memRelOn_subtype_val hTrans₂]
  have hWO₁ : IsWellOrderOn R₁ (θ₁ ×ˢ θ₁) :=
    orderProd_isWellOrderOn (wellOrderOn_memRelOn (α := θ₁))
      (wellOrderOn_memRelOn (α := θ₁))
  have hWO₂ : IsWellOrderOn R₂ (θ₂ ×ˢ θ₂) :=
    orderProd_isWellOrderOn (wellOrderOn_memRelOn (α := θ₂))
      (wellOrderOn_memRelOn (α := θ₂))
  have hWOV : IsWellOrderOn RV (θ ×ˢ θ) :=
    orderProd_isWellOrderOn (wellOrderOn_memRelOn (α := θ))
      (wellOrderOn_memRelOn (α := θ))
  obtain ⟨hτ₁Ord, f₁, hf₁Iso⟩ := wellOrderTypeVal_spec R₁ (θ₁ ×ˢ θ₁) hWO₁
  obtain ⟨hτ₂Ord, f₂, hf₂Iso⟩ := wellOrderTypeVal_spec R₂ (θ₂ ×ˢ θ₂) hWO₂
  let τ₁ : M₁ := wellOrderTypeVal R₁ (θ₁ ×ˢ θ₁) hWO₁
  let τ₂ : M₂ := wellOrderTypeVal R₂ (θ₂ ×ˢ θ₂) hWO₂
  have hf₁V : IsOrderIso (memRelOn τ₁.val) τ₁.val RV (θ ×ˢ θ) f₁.val := by
    have h := (isOrderIso_subtype_iff hTrans₁ (memRelOn τ₁) τ₁ R₁ (θ₁ ×ˢ θ₁) f₁).mp hf₁Iso
    rwa [memRelOn_subtype_val hTrans₁, hR₁Val, transitiveSubtype_prod_val hTrans₁] at h
  have hf₂V : IsOrderIso (memRelOn τ₂.val) τ₂.val RV (θ ×ˢ θ) f₂.val := by
    have h := (isOrderIso_subtype_iff hTrans₂ (memRelOn τ₂) τ₂ R₂ (θ₂ ×ˢ θ₂) f₂).mp hf₂Iso
    rwa [memRelOn_subtype_val hTrans₂, hR₂Val, transitiveSubtype_prod_val hTrans₂] at h
  have hτ₁V : IsOrdinal τ₁.val := (isOrdinal_subtype_iff hTrans₁ τ₁).mp hτ₁Ord
  have hτ₂V : IsOrdinal τ₂.val := (isOrdinal_subtype_iff hTrans₂ τ₂).mp hτ₂Ord
  have hτEq : τ₁.val = τ₂.val := by
    let : IsOrdinal τ₁.val := hτ₁V
    let : IsOrdinal τ₂.val := hτ₂V
    exact IsOrdinal.eq_of_isOrderIso (hf₁V.comp hf₂V.symm)
  have hf₂V' : IsOrderIso (memRelOn τ₁.val) τ₁.val RV (θ ×ˢ θ) f₂.val :=
    hτEq ▸ hf₂V
  have hfEq : f₁.val = f₂.val := by
    let : IsOrdinal τ₁.val := hτ₁V
    exact IsOrderIso.unique_of_wellOrder (wellOrderOn_memRelOn (α := τ₁.val)) hf₁V hf₂V'
  have hτ₁M₂ : τ₁.val ∈ M₂ := hτEq ▸ τ₂.property
  have hf₁M₂ : f₁.val ∈ M₂ := hfEq ▸ f₂.property
  have hBij₁ : Bijective f₁ τ₁ (θ₁ ×ˢ θ₁) := IsOrderIso.bijective hf₁Iso
  have hBij₂ : Bijective (⟨f₁.val, hf₁M₂⟩ : M₂) ⟨τ₁.val, hτ₁M₂⟩ (θ₂ ×ˢ θ₂) := by
    have hEqF : (⟨f₁.val, hf₁M₂⟩ : M₂) = f₂ := Subtype.ext hfEq
    have hEqT : (⟨τ₁.val, hτ₁M₂⟩ : M₂) = τ₂ := Subtype.ext hτEq
    rw [hEqF, hEqT]
    exact IsOrderIso.bijective hf₂Iso
  exact ⟨τ₁.val, f₁.val, τ₁.property, hτ₁M₂, f₁.property, hf₁M₂, hτ₁V, hBij₁, hBij₂,
    IsOrderIso.bijective hf₁V⟩

/-- If every set of ordinals in `M₁` belongs to `M₂`, then every subset of `θ ×ˢ θ` (for an
ordinal `θ`) in `M₁` also belongs to `M₂`. -/
theorem ordinalProd_subset_mem_of_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂)
    {θ S : V} (hθ : IsOrdinal θ) (hS : S ⊆ θ ×ˢ θ) (hSM₁ : S ∈ M₁) :
    S ∈ M₂ := by
  obtain ⟨τ, f, hτ₁, hτ₂, hf₁, hf₂, hτOrd, hBij₁, hBij₂, hBijV⟩ :=
    exists_shared_ordinalProd_bijection hTrans₁ hTrans₂ hθ (hOrd₁ θ hθ) (hOrd₂ θ hθ)
  let τ₁ : M₁ := ⟨τ, hτ₁⟩
  let f₁ : M₁ := ⟨f, hf₁⟩
  let S₁ : M₁ := ⟨S, hSM₁⟩
  let A₁ : M₁ := {ξ ∈ τ₁ ; f₁ ‘ ξ ∈ S₁}
  have hA₁Ord : ∀ α ∈ A₁.val, IsOrdinal α := fun α hα ↦
    hτOrd.of_mem ((mem_sep_iff.mp (show (⟨α, hTrans₁ _ A₁.property α hα⟩ : M₁) ∈ A₁ from hα)).1)
  have hA₁M₂ : A₁.val ∈ M₂ := hOrdSub A₁.val hA₁Ord A₁.property
  let A₂ : M₂ := ⟨A₁.val, hA₁M₂⟩
  let f₂ : M₂ := ⟨f, hf₂⟩
  let S₂ : M₂ := f₂ “ A₂
  have hS₂Eq : S₂.val = S := by
    rw [image_subtype_val hTrans₂ f₂ A₂]
    apply mem_ext
    intro p
    rw [mem_image_iff]
    constructor
    · rintro ⟨ξ, hξA, hξp⟩
      have hξM₁ : ξ ∈ M₁ := hTrans₁ _ A₁.property ξ hξA
      let ξ₁ : M₁ := ⟨ξ, hξM₁⟩
      have hSpec := mem_sep_iff.mp (show ξ₁ ∈ A₁ from hξA)
      have hfp : f ‘ ξ = p := value_eq_of_kpair_mem hBijV.mem_function hξp
      have hfVal : (f₁ ‘ ξ₁).val = p := (value_subtype_val hTrans₁ f₁ ξ₁).trans hfp
      exact hfVal ▸ hSpec.2
    · intro hpS
      have hpRan : p ∈ range f := hBijV.range_eq.symm ▸ hS p hpS
      obtain ⟨ξ, hξp⟩ := mem_range_iff.mp hpRan
      have hξτ : ξ ∈ τ := (mem_of_mem_functions hBijV.mem_function hξp).1
      have hξM₁ : ξ ∈ M₁ := hTrans₁ τ hτ₁ ξ hξτ
      let ξ₁ : M₁ := ⟨ξ, hξM₁⟩
      have hfp : f ‘ ξ = p := value_eq_of_kpair_mem hBijV.mem_function hξp
      have hξA : ξ₁ ∈ A₁ := by
        refine mem_sep_iff.mpr ⟨hξτ, ?_⟩
        change (f₁ ‘ ξ₁).val ∈ S
        rw [value_subtype_val hTrans₁ f₁ ξ₁, hfp]
        exact hpS
      exact ⟨ξ, hξA, hξp⟩
  exact hS₂Eq ▸ S₂.property

/-- If every set of ordinals in `M₁` belongs to `M₂`, then every set of pairs of ordinals in `M₁`
also belongs to `M₂`. -/
theorem ordinalPairs_mem_of_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂)
    {S : V} (hPairs : ∀ p ∈ S, ∃ α β : V, IsOrdinal α ∧ IsOrdinal β ∧ p = ⟨α, β⟩ₖ)
    (hSM₁ : S ∈ M₁) : S ∈ M₂ := by
  have hSub : S ⊆ rank S ×ˢ rank S := by
    intro p hp
    obtain ⟨α, β, hα, hβ, rfl⟩ := hPairs p hp
    have hDbl : SetTheory.doubleton α β ∈ (⟨α, β⟩ₖ : V) := by
      simp [SetTheory.kpair, pair_eq_doubleton]
    have hαLt : α ∈ rank S := by
      rw [← rank_ordinal hα]
      exact (rank_isOrdinal S).transitive _ (rank_lt_of_mem hp) _
        ((rank_isOrdinal _).transitive _ (rank_lt_of_mem hDbl) _
          (rank_lt_of_mem (mem_doubleton_iff.mpr (Or.inl rfl))))
    have hβLt : β ∈ rank S := by
      rw [← rank_ordinal hβ]
      exact (rank_isOrdinal S).transitive _ (rank_lt_of_mem hp) _
        ((rank_isOrdinal _).transitive _ (rank_lt_of_mem hDbl) _
          (rank_lt_of_mem (mem_doubleton_iff.mpr (Or.inr rfl))))
    exact kpair_mem_iff.mpr ⟨hαLt, hβLt⟩
  exact ordinalProd_subset_mem_of_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hOrd₂ hOrdSub
    (rank_isOrdinal S) hSub hSM₁

/-! ### Step 2: `M₁ ⊆ M₂` when `HasChoice M₁` and `OrdSets(M₁) ⊆ M₂` -/

end TwoInnerModels

section PullbackHelpers

private noncomputable def memPullbackRel {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (θ g : W) : W :=
  {p ∈ θ ×ˢ θ ; ∃ α ∈ θ, ∃ β ∈ θ, p = ⟨α, β⟩ₖ ∧ g ‘ α ∈ g ‘ β}

private theorem kpair_mem_memPullbackRel {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {θ g α β : W} (hα : α ∈ θ) (hβ : β ∈ θ) :
    ⟨α, β⟩ₖ ∈ memPullbackRel θ g ↔ g ‘ α ∈ g ‘ β := by
  simp only [memPullbackRel, mem_sep_iff, kpair_mem_iff, kpair_iff]
  constructor
  · rintro ⟨_, α', _, β', _, ⟨rfl, rfl⟩, h⟩; exact h
  · intro h; exact ⟨⟨hα, hβ⟩, α, hα, β, hβ, ⟨rfl, rfl⟩, h⟩

private theorem memPullbackRel_subset {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (θ g : W) : memPullbackRel θ g ⊆ θ ×ˢ θ := sep_subset

private noncomputable def setRelPreds {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (θ E y : W) : W :=
  {α ∈ θ ; ⟨α, y⟩ₖ ∈ E}

private theorem mem_setRelPreds {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {θ E y α : W} : α ∈ setRelPreds θ E y ↔ α ∈ θ ∧ ⟨α, y⟩ₖ ∈ E := mem_sep_iff

end PullbackHelpers

section TwoInnerModels
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M₁ M₂ : Set V}
variable [Nonempty M₁] [M₁↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [Nonempty M₂] [M₂↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem transitiveSet_eq_of_mem_iso
    (θ E T D g f : V) (hT : IsTransitive T) (hD : IsTransitive D)
    (hIsoG : IsClassMembershipIso (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
      (fun z : V ↦ z ∈ T) (fun α : V ↦ g ‘ α))
    (hIsoF : IsClassMembershipIso (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
      (fun z : V ↦ z ∈ D) (fun α : V ↦ f ‘ α)) :
    T = D := by
  have hEq := (classMembershipIso_unique
    (fun α : V ↦ α ∈ θ) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E)
    (fun z : V ↦ z ∈ T) (fun z : V ↦ z ∈ D)
    (fun α : V ↦ g ‘ α) (fun α : V ↦ f ‘ α)
    (by zdef) (by zdef) (by zdef) (by zdef)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun a ha b hb ↦ hD.transitive a ha b hb)
    hIsoG hIsoF).1
  apply mem_ext
  intro z
  exact (congrFun hEq z).to_iff

/-- If `M₁` satisfies Choice and every set of ordinals in `M₁` belongs to `M₂`, then `M₁ ⊆ M₂`.
Proof: well-order `TC({x})` in `M₁`, transport the induced membership relation on ordinals to
`M₂`, collapse it inside `M₂` via Mostowski collapse, and identify the collapsed transitive set
with `TC({x})` in `V` by rigidity (`classMembershipIso_unique`). -/
theorem innerModel_subset_of_ordSets_subset_of_hasChoice
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC₁ : HasChoice M₁)
    (hOrdSub : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₁ → A ∈ M₂) :
    ∀ x : V, x ∈ M₁ → x ∈ M₂ := by
  intro x hxM₁
  let x₁ : M₁ := ⟨x, hxM₁⟩
  let T₁ : M₁ := transitiveClosure (SetTheory.singleton x₁)
  have hTVal : T₁.val = transitiveClosure (SetTheory.singleton x) := by
    rw [transitiveClosure_values_agree hTrans₁, singleton_subtype_eq hTrans₁]
  have hTTransV : IsTransitive T₁.val := hTVal ▸ transitiveClosure.isTransitive _
  have hxT : x ∈ T₁.val := by
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  obtain ⟨R₁, hR₁WO⟩ := hAC₁.hasWellOrdering T₁
  obtain ⟨hθ₁Ord, g₁, hg₁Iso⟩ := wellOrderTypeVal_spec R₁ T₁ hR₁WO
  let θ₁ : M₁ := wellOrderTypeVal R₁ T₁ hR₁WO
  have hg₁Bij : Bijective g₁ θ₁ T₁ := IsOrderIso.bijective hg₁Iso
  have hg₁BijV : Bijective g₁.val θ₁.val T₁.val :=
    (bijective_subtype_iff hTrans₁ g₁ θ₁ T₁).mp hg₁Bij
  have hθV : IsOrdinal θ₁.val := (isOrdinal_subtype_iff hTrans₁ θ₁).mp hθ₁Ord
  let E₁ : M₁ := memPullbackRel θ₁ g₁
  have hE₁Pair (α β : V) (hα : α ∈ θ₁.val) (hβ : β ∈ θ₁.val) :
      ⟨α, β⟩ₖ ∈ E₁.val ↔ g₁.val ‘ α ∈ g₁.val ‘ β := by
    let α₁ : M₁ := ⟨α, hTrans₁ _ θ₁.property α hα⟩
    let β₁ : M₁ := ⟨β, hTrans₁ _ θ₁.property β hβ⟩
    rw [← kpair_mem_subtype_iff hTrans₁ E₁ α₁ β₁,
      kpair_mem_memPullbackRel (show α₁ ∈ θ₁ from hα) (show β₁ ∈ θ₁ from hβ)]
    change (g₁ ‘ α₁).val ∈ (g₁ ‘ β₁).val ↔ _
    rw [value_subtype_val hTrans₁ g₁ α₁, value_subtype_val hTrans₁ g₁ β₁]
  have hE₁Sub : E₁.val ⊆ θ₁.val ×ˢ θ₁.val := by
    have hs := (subset_subtype_iff hTrans₁ E₁ (θ₁ ×ˢ θ₁)).mp (memPullbackRel_subset θ₁ g₁)
    rwa [transitiveSubtype_prod_val hTrans₁] at hs
  have hE₁M₂ : E₁.val ∈ M₂ :=
    ordinalProd_subset_mem_of_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hOrd₂ hOrdSub
      hθV hE₁Sub E₁.property
  let θ₂ : M₂ := ⟨θ₁.val, hOrd₂ θ₁.val hθV⟩
  let E₂ : M₂ := ⟨E₁.val, hE₁M₂⟩
  -- Verify `E₂` is well-founded and extensional on `θ₂` inside `M₂`.
  let C₂ : M₂ → Prop := fun α ↦ α ∈ θ₂
  let rel₂ : M₂ → M₂ → Prop := fun α β ↦ ⟨α, β⟩ₖ ∈ E₂
  have hC₂Def : ℒₛₑₜ-predicate[M₂] C₂ := by unfold C₂; zdef
  have hRel₂Def : ℒₛₑₜ-relation[M₂] rel₂ := by unfold rel₂; zdef
  have hWF₂ : IsWellFoundedClassRelation C₂ rel₂ := by
    refine ⟨?_, ?_⟩
    · intro y _hy
      refine ⟨setRelPreds θ₂ E₂ y, fun α ↦ ?_⟩
      exact mem_setRelPreds
    · intro A hASub hANe
      let img : V := g₁.val “ A.val
      have hImgNe : IsNonempty img := by
        obtain ⟨α₂, hα₂A⟩ := hANe
        have hαθ : α₂.val ∈ θ₁.val := hASub α₂ hα₂A
        obtain ⟨y, _, hαy⟩ := exists_of_mem_function hg₁BijV.mem_function α₂.val hαθ
        exact ⟨y, mem_image_iff.mpr ⟨α₂.val, hα₂A, hαy⟩⟩
      let : IsNonempty img := hImgNe
      obtain ⟨y, hyImg, hMin⟩ := foundation img
      obtain ⟨α, hαA, hαy⟩ := mem_image_iff.mp hyImg
      have hαM₂ : α ∈ M₂ := hTrans₂ _ A.property α hαA
      let α₂ : M₂ := ⟨α, hαM₂⟩
      have hαθ : α ∈ θ₁.val := hASub α₂ hαA
      have hgα : g₁.val ‘ α = y := value_eq_of_kpair_mem hg₁BijV.mem_function hαy
      refine ⟨α₂, hαA, fun β₂ hβ₂A hRel ↦ ?_⟩
      have hβθ : β₂.val ∈ θ₁.val := hASub β₂ hβ₂A
      have hPairV : ⟨β₂.val, α⟩ₖ ∈ E₁.val := (kpair_mem_subtype_iff hTrans₂ E₂ β₂ α₂).mp hRel
      have hMemV : g₁.val ‘ β₂.val ∈ y := hgα ▸ (hE₁Pair β₂.val α hβθ hαθ).mp hPairV
      have hβImg : g₁.val ‘ β₂.val ∈ img := by
        obtain ⟨w, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β₂.val hβθ
        have hgw : g₁.val ‘ β₂.val = w := value_eq_of_kpair_mem hg₁BijV.mem_function hβw
        exact mem_image_iff.mpr ⟨β₂.val, hβ₂A, hgw.symm ▸ hβw⟩
      exact hMin (g₁.val ‘ β₂.val) hβImg hMemV
  have hExt₂ : IsExtensionalClassRelation C₂ rel₂ := by
    intro α₂ hα₂ β₂ hβ₂ hIff
    apply Subtype.ext
    have hEqVal : g₁.val ‘ α₂.val = g₁.val ‘ β₂.val := by
      have hαT : g₁.val ‘ α₂.val ∈ T₁.val :=
        hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hα₂
      have hβT : g₁.val ‘ β₂.val ∈ T₁.val :=
        hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hβ₂
      apply mem_ext
      intro z
      constructor
      · intro hz
        have hzT : z ∈ T₁.val := hTTransV.transitive _ hαT z hz
        obtain ⟨γ, hγz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzT)
        have hγθ : γ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hγz).1
        have hγVal : g₁.val ‘ γ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hγz
        let γ₂ : M₂ := ⟨γ, hTrans₂ _ θ₂.property γ hγθ⟩
        have h1 : rel₂ γ₂ α₂ :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ α₂).mpr
            ((hE₁Pair γ α₂.val hγθ hα₂).mpr (hγVal.symm ▸ hz))
        have h2 : ⟨γ, β₂.val⟩ₖ ∈ E₁.val :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ β₂).mp ((hIff γ₂ hγθ).mp h1)
        exact hγVal ▸ (hE₁Pair γ β₂.val hγθ hβ₂).mp h2
      · intro hz
        have hzT : z ∈ T₁.val := hTTransV.transitive _ hβT z hz
        obtain ⟨γ, hγz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzT)
        have hγθ : γ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hγz).1
        have hγVal : g₁.val ‘ γ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hγz
        let γ₂ : M₂ := ⟨γ, hTrans₂ _ θ₂.property γ hγθ⟩
        have h1 : rel₂ γ₂ β₂ :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ β₂).mpr
            ((hE₁Pair γ β₂.val hγθ hβ₂).mpr (hγVal.symm ▸ hz))
        have h2 : ⟨γ, α₂.val⟩ₖ ∈ E₁.val :=
          (kpair_mem_subtype_iff hTrans₂ E₂ γ₂ α₂).mp ((hIff γ₂ hγθ).mpr h1)
        exact hγVal ▸ (hE₁Pair γ α₂.val hγθ hα₂).mp h2
    obtain ⟨w₁, _, hαw⟩ := exists_of_mem_function hg₁BijV.mem_function α₂.val hα₂
    obtain ⟨w₂, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β₂.val hβ₂
    have hwEq : w₁ = w₂ :=
      (value_eq_of_kpair_mem hg₁BijV.mem_function hαw).symm.trans
        (hEqVal.trans (value_eq_of_kpair_mem hg₁BijV.mem_function hβw))
    exact hg₁BijV.injective α₂.val β₂.val w₁ hαw (hwEq ▸ hβw)
  -- Collapse `(θ₂, E₂)` inside `M₂` to a transitive set `D₂ ∈ M₂`.
  let π₂ : M₂ → M₂ := transitiveCollapse C₂ rel₂ hC₂Def hRel₂Def hWF₂
  have hπ₂Def : ℒₛₑₜ-function₁[M₂] π₂ := transitiveCollapse.definable C₂ rel₂ hC₂Def hRel₂Def hWF₂
  have hπ₂Iso := transitiveCollapse_isClassMembershipIso C₂ rel₂ hC₂Def hRel₂Def hWF₂ hExt₂
  let f₂ : M₂ := classFunctionRestriction π₂ hπ₂Def θ₂
  let D₂ : M₂ := range f₂
  have hf₂FunU : f₂ ∈ D₂ ^ θ₂ := by
    let := classFunctionRestriction.isFunction π₂ hπ₂Def θ₂
    have h := IsFunction.mem_function f₂
    rwa [domain_classFunctionRestriction] at h
  have hf₂FunV : f₂.val ∈ D₂.val ^ θ₁.val := by
    simpa only [θ₂] using (mem_function_subtype_iff hTrans₂ f₂ θ₂ D₂).mp hf₂FunU
  have hf₂Val (α : M₂) (hα : α ∈ θ₂) : f₂.val ‘ α.val = (π₂ α).val := by
    apply value_eq_of_kpair_mem hf₂FunV
    exact (kpair_mem_subtype_iff hTrans₂ f₂ α (π₂ α)).mp
      (kpair_mem_classFunctionRestriction.mpr ⟨hα, rfl⟩)
  have hD₂TransU : IsTransitive D₂ := by
    refine ⟨?_⟩
    intro z hz w hw
    obtain ⟨α₂, hαz⟩ := mem_range_iff.mp hz
    obtain ⟨hαθ, hπα⟩ := kpair_mem_classFunctionRestriction.mp hαz
    obtain ⟨β₂, hβθ, _, hπβ⟩ := (mem_transitiveCollapse C₂ rel₂ hC₂Def hRel₂Def hWF₂ hαθ).mp
      (hπα ▸ hw)
    exact mem_range_iff.mpr ⟨β₂, kpair_mem_classFunctionRestriction.mpr ⟨hβθ, hπβ⟩⟩
  have hD₂TransV : IsTransitive D₂.val := (isTransitive_subtype_iff hTrans₂ D₂).mp hD₂TransU
  -- Compare `g₁.val` and `f₂.val` as membership isomorphisms via `transitiveSet_eq_of_mem_iso`.
  have hIsoG : IsClassMembershipIso (fun α : V ↦ α ∈ θ₁.val) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E₁.val)
      (fun z : V ↦ z ∈ T₁.val) (fun α : V ↦ g₁.val ‘ α) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α hα
      exact hg₁BijV.range_eq ▸ value_mem_range hg₁BijV.mem_function hα
    · intro z hz
      obtain ⟨α, hαz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hz)
      exact ⟨α, (mem_of_mem_functions hg₁BijV.mem_function hαz).1,
        value_eq_of_kpair_mem hg₁BijV.mem_function hαz⟩
    · intro α hα β hβ hEq
      obtain ⟨w₁, _, hαw⟩ := exists_of_mem_function hg₁BijV.mem_function α hα
      obtain ⟨w₂, _, hβw⟩ := exists_of_mem_function hg₁BijV.mem_function β hβ
      have hw : w₁ = w₂ :=
        (value_eq_of_kpair_mem hg₁BijV.mem_function hαw).symm.trans
          (hEq.trans (value_eq_of_kpair_mem hg₁BijV.mem_function hβw))
      exact hg₁BijV.injective α β w₁ hαw (hw ▸ hβw)
    · intro α hα β hβ
      exact hE₁Pair α β hα hβ
  have hIsoF : IsClassMembershipIso (fun α : V ↦ α ∈ θ₁.val) (fun α β : V ↦ ⟨α, β⟩ₖ ∈ E₁.val)
      (fun z : V ↦ z ∈ D₂.val) (fun α : V ↦ f₂.val ‘ α) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro α hα
      exact range_subset_of_mem_function hf₂FunV _ (value_mem_range hf₂FunV hα)
    · intro z hz
      let z₂ : M₂ := ⟨z, hTrans₂ _ D₂.property z hz⟩
      obtain ⟨α₂, hαz⟩ := mem_range_iff.mp (show z₂ ∈ range f₂ from hz)
      obtain ⟨hαθ, hπα⟩ := kpair_mem_classFunctionRestriction.mp hαz
      exact ⟨α₂.val, hαθ, (hf₂Val α₂ hαθ).trans (congrArg Subtype.val hπα).symm⟩
    · intro α hα β hβ hEq
      let α₂ : M₂ := ⟨α, hTrans₂ _ θ₂.property α hα⟩
      let β₂ : M₂ := ⟨β, hTrans₂ _ θ₂.property β hβ⟩
      rw [hf₂Val α₂ hα, hf₂Val β₂ hβ] at hEq
      exact congrArg Subtype.val (hπ₂Iso.injective α₂ hα β₂ hβ (Subtype.ext hEq))
    · intro α hα β hβ
      let α₂ : M₂ := ⟨α, hTrans₂ _ θ₂.property α hα⟩
      let β₂ : M₂ := ⟨β, hTrans₂ _ θ₂.property β hβ⟩
      rw [hf₂Val α₂ hα, hf₂Val β₂ hβ, ← kpair_mem_subtype_iff hTrans₂ E₂ α₂ β₂]
      exact hπ₂Iso.mem_iff α₂ hα β₂ hβ
  have hSetEq : T₁.val = D₂.val :=
    transitiveSet_eq_of_mem_iso θ₁.val E₁.val T₁.val D₂.val g₁.val f₂.val
      hTTransV hD₂TransV hIsoG hIsoF
  have hxD₂ : x ∈ D₂.val := hSetEq ▸ hxT
  exact hTrans₂ D₂.val D₂.property x hxD₂

/-! ### Step 3: `M₂ ⊆ M₁` when `HasChoice M₁`, `M₁ ⊆ M₂`, and `OrdSets(M₂) ⊆ M₁` -/

/-- Induction step for `M₂ ⊆ M₁`: if `y ∈ M₂` has all its members in `M₁`, then
`y ⊆ V_{rank y}^{M₁}`, and pulling `y` back along a `M₁`-well-ordering of `V_{rank y}^{M₁}`
(which also lies in `M₂`) gives a set of ordinals in `M₂`, hence in `M₁`, recovering `y ∈ M₁`. -/
theorem mem_of_subset_of_hasChoice_and_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hAC₁ : HasChoice M₁)
    (hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂)
    (hOrdSub₂ : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₂ → A ∈ M₁)
    {y : V} (hyM₂ : y ∈ M₂) (hySubM₁ : ∀ z ∈ y, z ∈ M₁) :
    y ∈ M₁ := by
  let α₁ : M₁ := ⟨rank y, hOrd₁ (rank y) (rank_isOrdinal y)⟩
  have hα₁Ord : IsOrdinal α₁ := (isOrdinal_subtype_iff hTrans₁ α₁).mpr (rank_isOrdinal y)
  let W₁ : M₁ := cumulativeHierarchy α₁
  have hySubW₁ : y ⊆ W₁.val := fun z hz ↦
    (mem_cumulativeHierarchy_subtype_val hTrans₁ hα₁Ord z).mpr
      ⟨subset_cumulativeHierarchy_rank y z hz, hySubM₁ z hz⟩
  obtain ⟨R₁, hR₁WO⟩ := hAC₁.hasWellOrdering W₁
  obtain ⟨hθ₁Ord, g₁, hg₁Iso⟩ := wellOrderTypeVal_spec R₁ W₁ hR₁WO
  let θ₁ : M₁ := wellOrderTypeVal R₁ W₁ hR₁WO
  have hθV : IsOrdinal θ₁.val := (isOrdinal_subtype_iff hTrans₁ θ₁).mp hθ₁Ord
  have hg₁BijV : Bijective g₁.val θ₁.val W₁.val :=
    (bijective_subtype_iff hTrans₁ g₁ θ₁ W₁).mp (IsOrderIso.bijective hg₁Iso)
  let θ₂ : M₂ := ⟨θ₁.val, hSub θ₁.val θ₁.property⟩
  let g₂ : M₂ := ⟨g₁.val, hSub g₁.val g₁.property⟩
  let y₂ : M₂ := ⟨y, hyM₂⟩
  let A₂ : M₂ := {ξ ∈ θ₂ ; g₂ ‘ ξ ∈ y₂}
  have hA₂Ord : ∀ ξ ∈ A₂.val, IsOrdinal ξ := fun ξ hξ ↦
    hθV.of_mem ((mem_sep_iff.mp (show (⟨ξ, hTrans₂ _ A₂.property ξ hξ⟩ : M₂) ∈ A₂ from hξ)).1)
  have hA₂M₁ : A₂.val ∈ M₁ := hOrdSub₂ A₂.val hA₂Ord A₂.property
  let A₁ : M₁ := ⟨A₂.val, hA₂M₁⟩
  let y₁ : M₁ := g₁ “ A₁
  have hy₁Eq : y₁.val = y := by
    rw [image_subtype_val hTrans₁ g₁ A₁]
    apply mem_ext
    intro z
    rw [mem_image_iff]
    constructor
    · rintro ⟨ξ, hξA, hξz⟩
      let ξ₂ : M₂ := ⟨ξ, hTrans₂ _ A₂.property ξ hξA⟩
      have hSpec := mem_sep_iff.mp (show ξ₂ ∈ A₂ from hξA)
      have hgz : g₁.val ‘ ξ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hξz
      have hg₂Val : (g₂ ‘ ξ₂).val = z := (value_subtype_val hTrans₂ g₂ ξ₂).trans hgz
      exact hg₂Val ▸ hSpec.2
    · intro hzy
      have hzW : z ∈ W₁.val := hySubW₁ z hzy
      obtain ⟨ξ, hξz⟩ := mem_range_iff.mp (hg₁BijV.range_eq.symm ▸ hzW)
      have hξθ : ξ ∈ θ₁.val := (mem_of_mem_functions hg₁BijV.mem_function hξz).1
      let ξ₂ : M₂ := ⟨ξ, hTrans₂ _ θ₂.property ξ hξθ⟩
      have hgz : g₁.val ‘ ξ = z := value_eq_of_kpair_mem hg₁BijV.mem_function hξz
      have hξA : ξ₂ ∈ A₂ := by
        refine mem_sep_iff.mpr ⟨hξθ, ?_⟩
        change (g₂ ‘ ξ₂).val ∈ y
        rw [value_subtype_val hTrans₂ g₂ ξ₂, hgz]
        exact hzy
      exact ⟨ξ, hξA, hξz⟩
  exact hy₁Eq ▸ y₁.property

/-- Closing the membership induction internally via Foundation on
`TC({x}) \ V_{succ (rank x)}^{M₁}`, requiring no zdef assumption on `M₁` or `M₂`. -/
theorem innerModel_rev_subset_of_hasChoice_and_ordSets_subset
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hAC₁ : HasChoice M₁)
    (hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂)
    (hOrdSub₂ : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → A ∈ M₂ → A ∈ M₁) :
    ∀ x : V, x ∈ M₂ → x ∈ M₁ := by
  intro x hxM₂
  let x₂ : M₂ := ⟨x, hxM₂⟩
  let T₂ : M₂ := transitiveClosure (SetTheory.singleton x₂)
  have hTVal : T₂.val = transitiveClosure (SetTheory.singleton x) := by
    rw [transitiveClosure_values_agree hTrans₂, singleton_subtype_eq hTrans₂]
  have hTTrans : IsTransitive T₂.val := hTVal ▸ transitiveClosure.isTransitive _
  have hTSubV : T₂.val ⊆ cumulativeHierarchy (succ (rank x)) := by
    have hSub : transitiveClosure (SetTheory.singleton x) ⊆
      cumulativeHierarchy (succ (rank x)) := by
      apply transitiveClosure_minimal (cumulativeHierarchy_isTransitive (rank_isOrdinal x).succ)
      intro z hz
      rw [mem_singleton_iff.mp hz]
      exact mem_cumulativeHierarchy_succ_rank x
    exact hTVal ▸ hSub
  let α₁ : M₁ := ⟨succ (rank x), hOrd₁ _ (rank_isOrdinal x).succ⟩
  have hα₁Ord : IsOrdinal α₁ := (isOrdinal_subtype_iff hTrans₁ α₁).mpr (rank_isOrdinal x).succ
  let W : V := (cumulativeHierarchy α₁).val
  have hW_iff (y : V) (hyT : y ∈ T₂.val) : y ∈ W ↔ y ∈ M₁ := by
    rw [mem_cumulativeHierarchy_subtype_val hTrans₁ hα₁Ord y]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hTSubV y hyT, h⟩⟩
  let Bad : V := {y ∈ T₂.val ; y ∉ W}
  have hBadEmpty : Bad = ∅ := by
    by_contra hNe
    let : IsNonempty Bad := ne_empty_iff_isNonempty.mp hNe
    obtain ⟨y, hyBad, hMin⟩ := foundation Bad
    obtain ⟨hyT, hyNotW⟩ := mem_sep_iff.mp hyBad
    have hyM₂ : y ∈ M₂ := hTrans₂ T₂.val T₂.property y hyT
    have hySubM₁ : ∀ z ∈ y, z ∈ M₁ := by
      intro z hzy
      have hzT : z ∈ T₂.val := hTTrans.transitive y hyT z hzy
      have hzNotBad : z ∉ Bad := fun hBad ↦ hMin z hBad hzy
      have hzW : z ∈ W := by
        by_contra hzNotW
        exact hzNotBad (mem_sep_iff.mpr ⟨hzT, hzNotW⟩)
      exact (hW_iff z hzT).mp hzW
    have hyM₁ : y ∈ M₁ :=
      mem_of_subset_of_hasChoice_and_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hAC₁ hSub hOrdSub₂
        hyM₂ hySubM₁
    exact hyNotW ((hW_iff y hyT).mpr hyM₁)
  have hxT : x ∈ T₂.val := by
    rw [hTVal, transitiveClosure_singleton_eq_insert]
    exact mem_insert.mpr (Or.inl rfl)
  by_contra hxNotM₁
  have hxBad : x ∈ Bad := mem_sep_iff.mpr ⟨hxT, fun hxW ↦ hxNotM₁ ((hW_iff x hxT).mp hxW)⟩
  rw [hBadEmpty] at hxBad
  exact not_mem_empty hxBad

/-! ### Step 4: Vopěnka–Hrbáček / Balcar–Vopěnka Equality Theorem -/

/-- **Vopěnka–Hrbáček Theorem**: two transitive `ZF` inner models with the same sets of ordinals,
where the first satisfies the Axiom of Choice, contain the exact same sets. -/
theorem innerModel_eq_of_same_ordSets_of_hasChoice_left
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC₁ : HasChoice M₁)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ := by
  have hSub : ∀ x : V, x ∈ M₁ → x ∈ M₂ :=
    innerModel_subset_of_ordSets_subset_of_hasChoice hTrans₁ hTrans₂ hOrd₁ hOrd₂ hAC₁
      (fun A hA hAM₁ ↦ (hSameOrdSets A hA).mp hAM₁)
  have hRev : ∀ x : V, x ∈ M₂ → x ∈ M₁ :=
    innerModel_rev_subset_of_hasChoice_and_ordSets_subset hTrans₁ hTrans₂ hOrd₁ hAC₁ hSub
      (fun A hA hAM₂ ↦ (hSameOrdSets A hA).mpr hAM₂)
  exact Set.ext fun x ↦ ⟨hSub x, hRev x⟩

/-- **Symmetric Vopěnka–Hrbáček Theorem**: if `M₁, M₂` are two transitive `ZF` inner models
having the same sets of ordinals and at least one of them satisfies Choice, then `M₁ = M₂`. -/
theorem innerModel_eq_of_same_ordSets_of_hasChoice
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hAC : HasChoice M₁ ∨ HasChoice M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ := by
  rcases hAC with hAC₁ | hAC₂
  · exact innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₁ hTrans₂ hOrd₁ hOrd₂ hAC₁
      hSameOrdSets
  · exact (innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₂ hTrans₁ hOrd₂ hOrd₁ hAC₂
      (fun A hA ↦ (hSameOrdSets A hA).symm)).symm

theorem innerModel_eq_of_same_ordSets_of_AC_left [M₁↓[ℒₛₑₜ] ⊧* 𝗔𝗖]
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ :=
  innerModel_eq_of_same_ordSets_of_hasChoice_left hTrans₁ hTrans₂ hOrd₁ hOrd₂
    (models_AC_iff.mp inferInstance) hSameOrdSets

theorem innerModel_eq_of_same_ordSets_of_AC_right [M₂↓[ℒₛₑₜ] ⊧* 𝗔𝗖]
    (hTrans₁ : ∀ a ∈ M₁, ∀ b ∈ a, b ∈ M₁)
    (hTrans₂ : ∀ a ∈ M₂, ∀ b ∈ a, b ∈ M₂)
    (hOrd₁ : ∀ α : V, IsOrdinal α → α ∈ M₁)
    (hOrd₂ : ∀ α : V, IsOrdinal α → α ∈ M₂)
    (hSameOrdSets : ∀ A : V, (∀ α ∈ A, IsOrdinal α) → (A ∈ M₁ ↔ A ∈ M₂)) :
    M₁ = M₂ :=
  (innerModel_eq_of_same_ordSets_of_AC_left hTrans₂ hTrans₁ hOrd₂ hOrd₁
    (fun A hA ↦ (hSameOrdSets A hA).symm)).symm

end TwoInnerModels

end
end FFL.FirstOrder.SetTheory
