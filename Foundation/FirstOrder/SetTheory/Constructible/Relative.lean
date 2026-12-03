module

public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.ExpandedLanguage
public import Foundation.FirstOrder.SetTheory.Constructible.GodelWellOrder
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.InternalGodelClosure
public import Foundation.FirstOrder.SetTheory.Constructible.LevyRecursion
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet

/-!
# Relative Constructibility L[A] and Choice

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### RelativeDefinablePowerSet -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The relative definable power set `Def_A(M)`, defined as the collection of subsets
of `M` that are definable over the transitive adjunction `M ∪ {A ∩ M}`.
For transitive `M`, this coincides exactly with the subsets of `M` definable over
`(M, ∈, A ∩ M)` in the expanded language `ℒₛₑₜP` and with `godelClosure (M ∪ {M, A ∩ M}) ∩ ℘ M`. -/
noncomputable def relativeDefinablePowerSet (A M : V) : V :=
  { B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ; B ⊆ M }

instance relativeDefinablePowerSet.definable :
    ℒₛₑₜ-function₂[V] (relativeDefinablePowerSet (V := V)) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun D A M : V ↦ ∀ B : V,
      B ∈ D ↔ B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ∧ B ⊆ M) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = relativeDefinablePowerSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, relativeDefinablePowerSet, mem_sep_iff]

@[simp] theorem mem_relativeDefinablePowerSet {A M B : V} :
    B ∈ relativeDefinablePowerSet A M ↔
      B ∈ definablePowerSet (M ∪ ({A ∩ M} : V)) ∧ B ⊆ M :=
  mem_sep_iff

theorem relativeDefinablePowerSet_subset_power (A M : V) :
    relativeDefinablePowerSet A M ⊆ ℘ M := fun _ hB ↦
  mem_power_iff.mpr (mem_relativeDefinablePowerSet.mp hB).2

/-- `Def_A(M)` depends on the predicate set `A` only through its trace `A ∩ M`. -/
theorem relativeDefinablePowerSet_congr {A A' M : V} (h : A ∩ M = A' ∩ M) :
    relativeDefinablePowerSet A M = relativeDefinablePowerSet A' M := by
  simp only [relativeDefinablePowerSet, h]

/-- Adjoining `A ∩ M` to a transitive set `M` yields a transitive set `M ∪ {A ∩ M}`. -/
theorem adjoinInter_isTransitive {A M : V} (hM : IsTransitive M) :
    IsTransitive (M ∪ ({A ∩ M} : V)) := by
  refine ⟨?_⟩
  intro x hx y hy
  rcases mem_union_iff.mp hx with hxM | hxS
  · exact mem_union_iff.mpr (Or.inl (hM.transitive x hxM y hy))
  · rw [mem_singleton_iff.mp hxS] at hy
    exact mem_union_iff.mpr (Or.inl (mem_inter_iff.mp hy).2)

/-- The Gödel closure of `(M ∪ {A ∩ M}) ∪ {M ∪ {A ∩ M}}` coincides with the Gödel
closure of `M ∪ {M, A ∩ M}`. -/
theorem godelClosure_adjoinInter_eq (A M : V) :
    godelClosure ((M ∪ ({A ∩ M} : V)) ∪ ({M ∪ ({A ∩ M} : V)} : V)) =
      godelClosure (M ∪ doubleton M (A ∩ M)) := by
  let N := M ∪ ({A ∩ M} : V)
  let S₁ := N ∪ ({N} : V)
  let S₂ := M ∪ doubleton M (A ∩ M)
  apply subset_antisymm
  · apply godelClosure_minimal _ (godelClosure_closed S₂)
    have hM_mem : M ∈ godelClosure S₂ :=
      subset_godelClosure S₂ M (mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl))))
    have hI_mem : A ∩ M ∈ godelClosure S₂ :=
      subset_godelClosure S₂ (A ∩ M)
        (mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inr rfl))))
    have hSing : ({A ∩ M} : V) ∈ godelClosure S₂ := by
      have hEq : ({A ∩ M} : V) = doubleton (A ∩ M) (A ∩ M) := by
        apply mem_ext; intro x; simp [mem_doubleton_iff]
      rw [hEq]
      exact (godelClosure_closed S₂).doubleton hI_mem hI_mem
    have hN_mem : N ∈ godelClosure S₂ := by
      have hEq : N = ⋃ˢ doubleton M ({A ∩ M} : V) := by
        apply mem_ext; intro x
        simp only [N, mem_union_iff, mem_sUnion_iff, mem_doubleton_iff]
        constructor
        · rintro (hx | hx)
          · exact ⟨M, Or.inl rfl, hx⟩
          · exact ⟨{A ∩ M}, Or.inr rfl, hx⟩
        · rintro ⟨y, rfl | rfl, hx⟩
          · exact Or.inl hx
          · exact Or.inr hx
      rw [hEq]
      exact (godelClosure_closed S₂).sUnion ((godelClosure_closed S₂).doubleton hM_mem hSing)
    intro x hx
    rcases mem_union_iff.mp hx with hxN | hxEq
    · rcases mem_union_iff.mp hxN with hxM | hxI
      · exact subset_godelClosure S₂ x (mem_union_iff.mpr (Or.inl hxM))
      · exact (mem_singleton_iff.mp hxI) ▸ hI_mem
    · exact (mem_singleton_iff.mp hxEq) ▸ hN_mem
  · apply godelClosure_minimal _ (godelClosure_closed S₁)
    have hN_mem : N ∈ godelClosure S₁ :=
      subset_godelClosure S₁ N (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
    have hI_mem : A ∩ M ∈ godelClosure S₁ :=
      subset_godelClosure S₁ (A ∩ M)
        (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))))
    have hM_mem : M ∈ godelClosure S₁ := by
      by_cases hIM : A ∩ M ∈ M
      · have hEq : M = N := by
          apply mem_ext; intro x
          simp only [N, mem_union_iff, mem_singleton_iff]
          exact ⟨Or.inl, fun h ↦ h.elim id (fun hx ↦ hx ▸ hIM)⟩
        exact hEq ▸ hN_mem
      · have hSing : ({A ∩ M} : V) ∈ godelClosure S₁ := by
          have hEq : ({A ∩ M} : V) = doubleton (A ∩ M) (A ∩ M) := by
            apply mem_ext; intro x; simp [mem_doubleton_iff]
          rw [hEq]
          exact (godelClosure_closed S₁).doubleton hI_mem hI_mem
        have hEq : M = N \ ({A ∩ M} : V) := by
          apply mem_ext; intro x
          simp only [N, mem_sdiff_iff, mem_union_iff, mem_singleton_iff]
          exact ⟨fun hx ↦ ⟨Or.inl hx, fun hEq ↦ hIM (hEq ▸ hx)⟩,
            fun ⟨h, hne⟩ ↦ h.elim id (fun hEq ↦ False.elim (hne hEq))⟩
        rw [hEq]
        exact (godelClosure_closed S₁).diff hN_mem hSing
    intro x hx
    rcases mem_union_iff.mp hx with hxM | hxD
    · exact subset_godelClosure S₁ x (mem_union_iff.mpr (Or.inl (mem_union_iff.mpr (Or.inl hxM))))
    · rcases mem_doubleton_iff.mp hxD with rfl | rfl
      · exact hM_mem
      · exact hI_mem

/-- Gödel-closure characterization of `Def_A(M)` for transitive `M`. -/
theorem mem_relativeDefinablePowerSet_iff_godelClosure {A M B : V} (hM : IsTransitive M) :
    B ∈ relativeDefinablePowerSet A M ↔
      B ∈ godelClosure (M ∪ doubleton M (A ∩ M)) ∧ B ⊆ M := by
  have hN := adjoinInter_isTransitive (A := A) hM
  rw [mem_relativeDefinablePowerSet, mem_definablePowerSet_iff_godelClosure hN,
    godelClosure_adjoinInter_eq]
  constructor
  · rintro ⟨⟨hB, _⟩, hBM⟩; exact ⟨hB, hBM⟩
  · rintro ⟨hB, hBM⟩
    exact ⟨⟨hB, fun x hx ↦ mem_union_iff.mpr (Or.inl (hBM x hx))⟩, hBM⟩

/-- Every pure-`ℒₛₑₜ` definable subset of a transitive set `M` lies in `Def_A(M)`. -/
theorem definablePowerSet_subset_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    definablePowerSet M ⊆ relativeDefinablePowerSet A M := by
  intro B hB
  obtain ⟨hBG, hBM⟩ := (mem_definablePowerSet_iff_godelClosure hM).mp hB
  apply (mem_relativeDefinablePowerSet_iff_godelClosure hM).mpr
  refine ⟨godelClosure_mono ?_ B hBG, hBM⟩
  intro x hx
  rcases mem_union_iff.mp hx with hxM | hxEq
  · exact mem_union_iff.mpr (Or.inl hxM)
  · rw [mem_singleton_iff.mp hxEq]
    exact mem_union_iff.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl)))

/-- The trace `A ∩ M` always belongs to `Def_A(M)` when `M` is transitive. -/
theorem inter_mem_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    A ∩ M ∈ relativeDefinablePowerSet A M := by
  have hN := adjoinInter_isTransitive (A := A) hM
  apply mem_relativeDefinablePowerSet.mpr
  exact ⟨hN.subset_definablePowerSet (A ∩ M)
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))),
    fun _ hx ↦ (mem_inter_iff.mp hx).2⟩

theorem IsTransitive.subset_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    M ⊆ relativeDefinablePowerSet A M :=
  subset_trans hM.subset_definablePowerSet
    (definablePowerSet_subset_relativeDefinablePowerSet hM)

theorem mem_relativeDefinablePowerSet_self {A M : V} (hM : IsTransitive M) :
    M ∈ relativeDefinablePowerSet A M :=
  definablePowerSet_subset_relativeDefinablePowerSet hM M (mem_definablePowerSet_self M)

theorem empty_mem_relativeDefinablePowerSet {A M : V} (hM : IsTransitive M) :
    (∅ : V) ∈ relativeDefinablePowerSet A M :=
  definablePowerSet_subset_relativeDefinablePowerSet hM ∅ (empty_mem_definablePowerSet M)

theorem relativeDefinablePowerSet_isTransitive {A M : V} (hM : IsTransitive M) :
    IsTransitive (relativeDefinablePowerSet A M) := by
  refine ⟨?_⟩
  intro B hB x hx
  exact hM.subset_relativeDefinablePowerSet x ((mem_relativeDefinablePowerSet.mp hB).2 x hx)

/-- With empty predicate `A = ∅`, `Def_∅(M)` agrees with `Def(M)` on every transitive `M`. -/
theorem relativeDefinablePowerSet_empty {M : V} (hM : IsTransitive M) :
    relativeDefinablePowerSet (∅ : V) M = definablePowerSet M := by
  have hInter : (∅ : V) ∩ M = ∅ := by
    apply mem_ext; intro x; simp
  apply subset_antisymm
  · by_cases hEmpty : M = ∅
    · subst hEmpty
      intro B hB
      have hBSub : B ⊆ (∅ : V) := (mem_relativeDefinablePowerSet.mp hB).2
      have hBeq : B = ∅ := by
        apply mem_ext; intro x
        exact ⟨fun hx ↦ hBSub x hx, fun hx ↦ False.elim (not_mem_empty hx)⟩
      exact hBeq ▸ empty_mem_definablePowerSet (∅ : V)
    · have hEmptyMem : (∅ : V) ∈ M := by
        let : IsNonempty M := ne_empty_iff_isNonempty.mp hEmpty
        obtain ⟨x, hxM, hMin⟩ := foundation M
        have hxEmpty : x = ∅ := by
          apply mem_ext; intro y
          exact ⟨fun hy ↦ False.elim (hMin y (hM.transitive x hxM y hy) hy),
            fun hy ↦ False.elim (not_mem_empty hy)⟩
        exact hxEmpty ▸ hxM
      have hNM : M ∪ ({(∅ : V) ∩ M} : V) = M := by
        rw [hInter]
        apply mem_ext; intro x
        simp only [mem_union_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hEmptyMem), Or.inl⟩
      intro B hB
      have hBD := (mem_relativeDefinablePowerSet.mp hB).1
      rwa [hNM] at hBD
  · exact definablePowerSet_subset_relativeDefinablePowerSet hM

/-- On any internally finite transitive set `M`, `Def_A(M) = ℘ M`. -/
theorem IsTransitive.relativeDefinablePowerSet_eq_power_of_finite {A M : V}
    (hM : IsTransitive M) (hFin : IsFinite M) :
    relativeDefinablePowerSet A M = ℘ M := by
  apply subset_antisymm (relativeDefinablePowerSet_subset_power A M)
  rw [← hM.definablePowerSet_eq_power_of_finite hFin]
  exact definablePowerSet_subset_relativeDefinablePowerSet hM

/-- Every subset of `M` definable over `(M, ∈, A ∩ M)` by a fixed `ℒₛₑₜP`-formula with
parameters in `M` belongs to `relativeDefinablePowerSet A M`. -/
theorem mem_relativeDefinablePowerSet_of_evalInSetWithPred {A M B : V} {n : ℕ}
    (φ : Semisentence ℒₛₑₜP (n + 1)) (e : Fin n → V) (he : ∀ i, e i ∈ M)
    (hBM : B ⊆ M)
    (hDef : ∀ x ∈ M, x ∈ B ↔ evalInSetWithPred M A (x :> e) Empty.elim φ) :
    B ∈ relativeDefinablePowerSet A M := by
  let N := M ∪ ({A ∩ M} : V)
  have hBN : B ⊆ N := fun x hx ↦ mem_union_iff.mpr (Or.inl (hBM x hx))
  have hsSpec : ∀ x ∈ M, x ∈ A ∩ M ↔ x ∈ A := fun x hx ↦
    ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hx⟩⟩
  let f : Fin (n + 1) → Fin (n + 2) := Fin.cons 0 (fun i ↦ i.succ.succ)
  let e' : Fin (n + 1) → V := (A ∩ M) :> e
  have he'N : ∀ i, e' i ∈ N := fun i ↦ Fin.cases
    (mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl)))
    (fun j ↦ mem_union_iff.mpr (Or.inl (he j))) i
  have hComp (x : V) : ((x :> e') ∘ f) = (x :> e) := by
    funext i; cases i using Fin.cases <;> rfl
  apply mem_relativeDefinablePowerSet.mpr
  refine ⟨?_, hBM⟩
  by_cases hsM : A ∩ M ∈ M
  · have hNM : N = M := by
      apply mem_ext; intro x
      simp only [N, mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hsM), Or.inl⟩
    let ψ : Semisentence ℒₛₑₜ (n + 2) := translatePredToSetUnrestricted f #1 φ
    apply mem_definablePowerSet_of_evalInSet ψ e' he'N hBN
    intro x hxN
    have hxM : x ∈ M := hNM ▸ hxN
    have hEval : evalInSet N (x :> e') Empty.elim ψ ↔
        evalInSetWithPred M A (x :> e) Empty.elim φ := by
      rw [hNM]
      simpa only [hComp x] using evalInSet_translatePredToSetUnrestricted f #1 φ
        (x :> e') Empty.elim hsSpec
        (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
    exact (hDef x hxM).trans hEval.symm
  · let ψ : Semisentence ℒₛₑₜ (n + 2) :=
      (.nrel Language.Set.Rel.eq ![#0, #1]) ⋏ translatePredToSetGuarded f #1 φ
    have hMSpec : ∀ x, x ∈ M ↔ x ∈ N ∧ x ≠ A ∩ M := by
      intro x
      simp only [N, mem_union_iff, mem_singleton_iff]
      exact ⟨fun hxM ↦ ⟨Or.inl hxM, fun hEq ↦ hsM (hEq ▸ hxM)⟩,
        fun ⟨hx, hne⟩ ↦ hx.elim id (fun hEq ↦ False.elim (hne hEq))⟩
    apply mem_definablePowerSet_of_evalInSet ψ e' he'N hBN
    intro x hxN
    rw [evalInSet_and_iff, evalInSet_nrel_iff]
    change x ∈ B ↔ x ≠ A ∩ M ∧ evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ)
    constructor
    · intro hxB
      have hxM : x ∈ M := hBM x hxB
      have hxNe : x ≠ A ∩ M := ((hMSpec x).mp hxM).2
      refine ⟨hxNe, ?_⟩
      have hEval : evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ) ↔
          evalInSetWithPred M A (x :> e) Empty.elim φ := by
        simpa only [hComp x] using evalInSet_translatePredToSetGuarded f #1 φ
          (x :> e') Empty.elim hMSpec hsSpec
          (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
      exact hEval.mpr ((hDef x hxM).mp hxB)
    · rintro ⟨hxNe, hGuard⟩
      have hxM : x ∈ M := (hMSpec x).mpr ⟨hxN, hxNe⟩
      have hEval : evalInSet N (x :> e') Empty.elim (translatePredToSetGuarded f #1 φ) ↔
          evalInSetWithPred M A (x :> e) Empty.elim φ := by
        simpa only [hComp x] using evalInSet_translatePredToSetGuarded f #1 φ
          (x :> e') Empty.elim hMSpec hsSpec
          (fun i ↦ Fin.cases hxM he i) (fun a ↦ nomatch a)
      exact (hDef x hxM).mpr (hEval.mp hGuard)

/-- Conversely, for a transitive carrier `M`, every subset `B ⊆ M` that is externally
definable over `M ∪ {A ∩ M}` in `ℒₛₑₜ` is externally definable over `(M, ∈, A ∩ M)`
in `ℒₛₑₜP` using parameters strictly from `M`. -/
theorem exists_evalInSetWithPred_of_evalInSet_adjoin {A M B : V} {n : ℕ}
    (hM : IsTransitive M) (_hBM : B ⊆ M)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, e i ∈ M ∪ ({A ∩ M} : V))
    (hDef : ∀ x ∈ M ∪ ({A ∩ M} : V), x ∈ B ↔ evalInSet (M ∪ ({A ∩ M} : V)) (x :> e) Empty.elim φ) :
    ∃ (m : ℕ) (ψ : Semisentence ℒₛₑₜP (m + 1)) (eM : Fin m → V),
      (∀ i, eM i ∈ M) ∧
        ∀ x ∈ M, x ∈ B ↔ evalInSetWithPred M A (x :> eM) Empty.elim ψ := by
  classical
  by_cases hsM : A ∩ M ∈ M
  · have hNM : M ∪ ({A ∩ M} : V) = M := by
      apply mem_ext; intro x
      simp only [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hsM), Or.inl⟩
    refine ⟨n, Semiformula.lMap toSetPred φ, e, fun i ↦ hNM ▸ he i, ?_⟩
    intro x hxM
    rw [evalInSetWithPred_lMap]
    exact hNM ▸ hDef x (hNM.symm ▸ hxM)
  · by_cases hMEmpty : M = ∅
    · refine ⟨0, ⊥, ![], fun i ↦ Fin.elim0 i, ?_⟩
      intro x hxM
      rw [hMEmpty] at hxM
      exact False.elim (not_mem_empty hxM)
    · obtain ⟨m₀, hm₀⟩ := ne_empty_iff_isNonempty.mp hMEmpty
      let s := A ∩ M
      let eM : Fin n → V := fun i ↦ if e i = s then m₀ else e i
      have heM : ∀ i, eM i ∈ M := by
        intro i
        dsimp only [eM]
        split_ifs with hEq
        · exact hm₀
        · rcases mem_union_iff.mp (he i) with hiM | hiS
          · exact hiM
          · exact False.elim (hEq (mem_singleton_iff.mp hiS))
      let mapB : Fin (n + 1) → Option (Fin (n + 1)) :=
        Fin.cons (some 0) (fun i ↦ if e i = s then none else some i.succ)
      let ψ : Semisentence ℒₛₑₜP (n + 1) :=
        eliminateAdjoinedPoint mapB (fun a ↦ nomatch a) φ
      refine ⟨n, ψ, eM, heM, ?_⟩
      intro x hxM
      have hElim := evalInSet_eliminateAdjoinedPoint (N := M ∪ ({A ∩ M} : V))
        hM (mem_irrefl s) hsM
        (fun z ↦ by simp only [s, mem_union_iff, mem_singleton_iff])
        (fun z hz ↦ ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hz⟩⟩)
        mapB (fun a ↦ nomatch a) φ (x :> e) (x :> eM) Empty.elim Empty.elim
        (by
          intro i
          cases i using Fin.cases with
          | zero => exact ⟨hxM, rfl⟩
          | succ j =>
            simp only [mapB, Fin.cons_succ]
            split_ifs with hEq
            · exact hEq
            · refine ⟨?_, ?_⟩
              · rcases mem_union_iff.mp (he j) with hjM | hjS
                · exact hjM
                · exact False.elim (hEq (mem_singleton_iff.mp hjS))
              · simp [eM, hEq])
        (fun a ↦ nomatch a)
      exact (hDef x (mem_union_iff.mpr (Or.inl hxM))).trans hElim

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleHierarchy -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private instance relativeDefinablePowerSet_fixed_definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeDefinablePowerSet A) :=
  Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)

/-- The relative constructible hierarchy `L_α[A]`, iterating `Def_A` at successor
ordinals and taking unions at limit ordinals. -/
noncomputable def relativeConstructibleHierarchy (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn
    (IsOrdinal.SuccLimitRecursionStep ∅ (relativeDefinablePowerSet A)) α

instance relativeConstructibleHierarchy.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleHierarchy A) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (IsOrdinal.succLimitRecursionStep_definable ∅ (relativeDefinablePowerSet A)
      (relativeDefinablePowerSet_fixed_definable A))

@[simp] theorem relativeConstructibleHierarchy_zero (A : V) :
    relativeConstructibleHierarchy A (0 : V) = ∅ :=
  IsOrdinal.succLimitRecursionStep_zero_transfiniteRecursionValueFn
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A)

theorem relativeConstructibleHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A (succ α) =
      relativeDefinablePowerSet A (relativeConstructibleHierarchy A α) :=
  IsOrdinal.succLimitRecursionStep_successor_transfiniteRecursionValueFn
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A) hα

theorem mem_relativeConstructibleHierarchy_limit (A : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ relativeConstructibleHierarchy A α ↔
      ∃ β ∈ α, x ∈ relativeConstructibleHierarchy A β :=
  IsOrdinal.mem_succLimitRecursionValue_limit
    ∅ (relativeDefinablePowerSet A) (relativeDefinablePowerSet_fixed_definable A) hα

theorem relativeConstructibleHierarchy_isTransitive (A : V) {α : V} (hα : IsOrdinal α) :
    IsTransitive (relativeConstructibleHierarchy A α) := by
  have hall : ∀ α : Ordinal V, IsTransitive (relativeConstructibleHierarchy A α.val) := by
    apply transfinite_induction
      (P := fun α ↦ IsTransitive (relativeConstructibleHierarchy A α)) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      infer_instance
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      rw [he, relativeConstructibleHierarchy_succ A ho]
      exact relativeDefinablePowerSet_isTransitive (ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb))
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      refine ⟨?_⟩
      intro x hx y hy
      obtain ⟨β, hb, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
      have ht := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
      exact (mem_relativeConstructibleHierarchy_limit A hl).mpr ⟨β, hb, ht.transitive x hxβ y hy⟩
  exact hall ⟨α, hα⟩

theorem relativeConstructibleHierarchy_subset_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact (relativeConstructibleHierarchy_isTransitive A hα).subset_relativeDefinablePowerSet

theorem relativeConstructibleHierarchy_succ_subset_power (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A (succ α) ⊆ ℘ (relativeConstructibleHierarchy A α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact relativeDefinablePowerSet_subset_power A _

theorem relativeConstructibleHierarchy_subset_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β := by
  have hall : ∀ β : Ordinal V, ∀ α ∈ β.val,
      relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β.val := by
    apply transfinite_induction
      (P := fun β ↦ ∀ α ∈ β,
        relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β)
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
      · exact relativeConstructibleHierarchy_subset_succ A ho
      · exact subset_trans (ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg) α hαγ)
          (relativeConstructibleHierarchy_subset_succ A ho)
    · have hl : IsLimitOrdinal β.val :=
        ⟨β.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (β.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      exact fun x hx ↦ (mem_relativeConstructibleHierarchy_limit A hl).mpr ⟨α, hα, hx⟩
  exact hall ⟨β, hβ⟩ α hαβ

theorem relativeConstructibleHierarchy_mono (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαβ : α ⊆ β) :
    relativeConstructibleHierarchy A α ⊆ relativeConstructibleHierarchy A β := by
  let := hα
  let := hβ
  rcases IsOrdinal.subset_iff.mp hαβ with he | hm
  · rw [he]
  · exact relativeConstructibleHierarchy_subset_of_mem A hβ hm

theorem relativeConstructibleHierarchy_mem_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ∈ relativeConstructibleHierarchy A (succ α) := by
  rw [relativeConstructibleHierarchy_succ A hα]
  exact mem_relativeDefinablePowerSet_self (relativeConstructibleHierarchy_isTransitive A hα)

theorem relativeConstructibleHierarchy_mem_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ∈ relativeConstructibleHierarchy A β := by
  let := hβ
  let := hβ.of_mem hαβ
  exact relativeConstructibleHierarchy_mono A (IsOrdinal.succ (α := α)) hβ
    (Ordinal.subset_succ_iff.mpr hαβ) _ (relativeConstructibleHierarchy_mem_succ A inferInstance)

theorem relativeConstructibleHierarchy_ssubset_of_mem (A : V) {α β : V}
    (hβ : IsOrdinal β) (hαβ : α ∈ β) :
    relativeConstructibleHierarchy A α ⊊ relativeConstructibleHierarchy A β := by
  refine ⟨relativeConstructibleHierarchy_subset_of_mem A hβ hαβ, ?_⟩
  intro he
  have hm := relativeConstructibleHierarchy_mem_of_mem A hβ hαβ
  rw [he] at hm
  exact mem_irrefl _ hm

/-- Relative constructible stages never outrun the cumulative hierarchy. -/
theorem relativeConstructibleHierarchy_subset_cumulativeHierarchy (A : V) {α : V}
    (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α ⊆ cumulativeHierarchy α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val ⊆ cumulativeHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α ⊆ cumulativeHierarchy α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, cumulativeHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hPrev := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      rw [he, relativeConstructibleHierarchy_succ A ho, cumulativeHierarchy_succ ho]
      intro x hx
      exact mem_power_iff.mpr
        (subset_trans (mem_relativeDefinablePowerSet.mp hx).2 hPrev)
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      intro x hx
      obtain ⟨β, hb, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hl).mp hx
      exact (mem_cumulativeHierarchy_limit hl).mpr
        ⟨β, hb, ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb) x hxβ⟩
  exact hall ⟨α, hα⟩

/-- With empty predicate `A = ∅`, `L_α[∅] = L_α`. -/
theorem relativeConstructibleHierarchy_empty {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy (∅ : V) α = constructibleHierarchy α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy (∅ : V) α.val = constructibleHierarchy α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy (∅ : V) α = constructibleHierarchy α)
      (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, constructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ ∅ hβ, constructibleHierarchy_succ hβ, hPrev]
      exact relativeDefinablePowerSet_empty (constructibleHierarchy_isTransitive hβ)
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit ∅ hl, mem_constructibleHierarchy_limit hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  exact hall ⟨α, hα⟩

private theorem ordinal_mem_relativeConstructibleHierarchy_imp (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hβα : β ∈ relativeConstructibleHierarchy A α) :
    β ∈ α := by
  have hRank := rank_mem_of_mem_cumulativeHierarchy hα
    (relativeConstructibleHierarchy_subset_cumulativeHierarchy A hα β hβα)
  rwa [rank_ordinal hβ] at hRank

private theorem ordinalPart_relativeConstructibleHierarchy_of_subset (A : V) {α : V}
    (hα : IsOrdinal α) (hSub : α ⊆ relativeConstructibleHierarchy A α) :
    ordinalPart (relativeConstructibleHierarchy A α) = α := by
  apply mem_ext
  intro β
  rw [mem_ordinalPart]
  exact ⟨fun h ↦ ordinal_mem_relativeConstructibleHierarchy_imp A hα h.2 h.1,
    fun h ↦ ⟨hSub β h, hα.of_mem h⟩⟩

theorem ordinal_subset_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    α ⊆ relativeConstructibleHierarchy A α := by
  have hall : ∀ α : Ordinal V, α.val ⊆ relativeConstructibleHierarchy A α.val := by
    apply transfinite_induction
      (P := fun α ↦ α ⊆ relativeConstructibleHierarchy A α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero]
      exact empty_subset _
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      have hPart := ordinalPart_relativeConstructibleHierarchy_of_subset A hβ hPrev
      have hTrans := relativeConstructibleHierarchy_isTransitive A hβ
      have hβDef : β ∈ definablePowerSet (relativeConstructibleHierarchy A β) := by
        simpa only [hPart] using hTrans.ordinalPart_mem_definablePowerSet
      have hβNext : β ∈ relativeDefinablePowerSet A (relativeConstructibleHierarchy A β) :=
        definablePowerSet_subset_relativeDefinablePowerSet hTrans β hβDef
      rw [he, relativeConstructibleHierarchy_succ A hβ]
      intro x hx
      rcases mem_succ_iff.mp hx with rfl | hx
      · exact hβNext
      · exact hTrans.subset_relativeDefinablePowerSet x (hPrev x hx)
    · have hLimit : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      intro x hx
      have hxOrd := α.ordinal.of_mem hx
      have hsx := hLimit.succ_mem hx
      exact (mem_relativeConstructibleHierarchy_limit A hLimit).mpr
        ⟨succ x, hsx, ih ⟨succ x, hxOrd.succ⟩ (Ordinal.lt_def.mpr hsx) x (mem_succ_self x)⟩
  exact hall ⟨α, hα⟩

theorem ordinalPart_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    ordinalPart (relativeConstructibleHierarchy A α) = α :=
  ordinalPart_relativeConstructibleHierarchy_of_subset A hα
    (ordinal_subset_relativeConstructibleHierarchy A hα)

theorem ordinal_mem_relativeConstructibleHierarchy_iff (A : V) {α β : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ relativeConstructibleHierarchy A α ↔ β ∈ α :=
  ⟨ordinal_mem_relativeConstructibleHierarchy_imp A hα hβ,
    fun h ↦ ordinal_subset_relativeConstructibleHierarchy A hα β h⟩

theorem ordinal_mem_relativeConstructibleHierarchy_succ (A : V) {α : V} (hα : IsOrdinal α) :
    α ∈ relativeConstructibleHierarchy A (succ α) :=
  (ordinal_mem_relativeConstructibleHierarchy_iff A hα.succ hα).mpr (mem_succ_self α)

theorem rank_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    rank (relativeConstructibleHierarchy A α) = α := by
  apply subset_antisymm
  · exact rank_le_of_subset_cumulativeHierarchy hα
      (relativeConstructibleHierarchy_subset_cumulativeHierarchy A hα)
  · have hRank := rank_mono (ordinal_subset_relativeConstructibleHierarchy A hα)
    rwa [rank_ordinal hα] at hRank

/-- Every finite stage `L_n[A]` equals `V_n` for `n ∈ ω`. -/
theorem relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega (A : V) {n : V}
    (hn : n ∈ (ω : V)) : relativeConstructibleHierarchy A n = cumulativeHierarchy n := by
  have hP : ℒₛₑₜ-predicate[V]
      (fun n ↦ relativeConstructibleHierarchy A n = cumulativeHierarchy n) :=
    Language.DefinableRel.comp (P := Eq) (relativeConstructibleHierarchy.definable A)
      cumulativeHierarchy.definable
  apply naturalNumber_induction
    (P := fun n ↦ relativeConstructibleHierarchy A n = cumulativeHierarchy n) hP ?_ ?_ n hn
  · rw [relativeConstructibleHierarchy_zero, cumulativeHierarchy_zero]
  · intro i hi ih
    rw [relativeConstructibleHierarchy_succ A (IsOrdinal.nat hi), ih,
      (cumulativeHierarchy_isTransitive (IsOrdinal.nat
        hi)).relativeDefinablePowerSet_eq_power_of_finite
        (isFinite_cumulativeHierarchy_of_mem_omega hi),
      cumulativeHierarchy_succ (IsOrdinal.nat hi)]

/-- `L_ω[A] = V_ω`. -/
theorem relativeConstructibleHierarchy_omega_eq_cumulativeHierarchy (A : V) :
    relativeConstructibleHierarchy A (ω : V) = cumulativeHierarchy (ω : V) := by
  apply mem_ext
  intro x
  rw [mem_relativeConstructibleHierarchy_limit A isLimitOrdinal_omega,
    mem_cumulativeHierarchy_limit isLimitOrdinal_omega]
  constructor
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn, (relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hn) ▸ hx⟩
  · rintro ⟨n, hn, hx⟩
    exact ⟨n, hn,
      (relativeConstructibleHierarchy_eq_cumulativeHierarchy_of_mem_omega A hn).symm ▸ hx⟩

theorem relativeConstructibleHierarchy_isContinuousTransitiveChain (A : V) :
    IsContinuousTransitiveChain (relativeConstructibleHierarchy A) :=
  ⟨fun _ hα ↦ relativeConstructibleHierarchy_isTransitive A hα,
    fun _ _ hα hβ h ↦ relativeConstructibleHierarchy_mono A hα hβ h,
    fun _ hδ _ ↦ mem_relativeConstructibleHierarchy_limit A hδ⟩

/-- Membership in the class `L[A] = ⋃_{α ∈ Ord} L_α[A]`. -/
def IsRelativeConstructible (A x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ relativeConstructibleHierarchy A α

instance IsRelativeConstructible.definable (A : V) :
    ℒₛₑₜ-predicate[V] (IsRelativeConstructible A) :=
  ordinalChainUnion.definable (relativeConstructibleHierarchy A)

def relativeConstructibleClass (A : V) : Set V := {x | IsRelativeConstructible A x}

/-- The induced membership structure on `L[A]`. -/
abbrev RelativeConstructible (V : Type*) [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (A : V) := {x : V // IsRelativeConstructible A x}

instance relativeConstructibleSetStructure (A : V) :
    SetStructure (RelativeConstructible V A) :=
  submodel (relativeConstructibleClass A)

@[simp] theorem relativeConstructible_mem_iff {A : V} {x y : RelativeConstructible V A} :
    x ∈ y ↔ x.val ∈ y.val := Iff.rfl

theorem isRelativeConstructible_of_mem_relativeConstructibleHierarchy {A α x : V}
    (hα : IsOrdinal α) (hx : x ∈ relativeConstructibleHierarchy A α) :
    IsRelativeConstructible A x := ⟨α, hα, hx⟩

theorem relativeConstructibleClass_isTransitive (A : V) :
    IsTransitiveClass (IsRelativeConstructible A) :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain A).transitive_union

theorem IsRelativeConstructible.mem {A x y : V} (hx : IsRelativeConstructible A x) (hy : y ∈ x) :
    IsRelativeConstructible A y := relativeConstructibleClass_isTransitive A x hx y hy

theorem isRelativeConstructible_of_isOrdinal (A : V) {α : V} (hα : IsOrdinal α) :
    IsRelativeConstructible A α :=
  ⟨succ α, hα.succ, ordinal_mem_relativeConstructibleHierarchy_succ A hα⟩

@[simp] theorem isRelativeConstructible_empty (A : V) : IsRelativeConstructible A (∅ : V) :=
  isRelativeConstructible_of_isOrdinal A (by simpa only [zero_def] using (IsOrdinal.zero (V := V)))

instance relativeConstructibleNonempty (A : V) : Nonempty (RelativeConstructible V A) :=
  ⟨⟨∅, isRelativeConstructible_empty A⟩⟩

theorem isRelativeConstructible_omega (A : V) : IsRelativeConstructible A (ω : V) :=
  isRelativeConstructible_of_isOrdinal A inferInstance

theorem isRelativeConstructible_relativeConstructibleHierarchy (A : V) {α : V} (hα : IsOrdinal α) :
    IsRelativeConstructible A (relativeConstructibleHierarchy A α) :=
  ⟨succ α, hα.succ, relativeConstructibleHierarchy_mem_succ A hα⟩

theorem exists_relativeConstructibleHierarchy_stage_of_subset (A : V) {X : V}
    (hX : ∀ x ∈ X, IsRelativeConstructible A x) :
    ∃ α : V, IsOrdinal α ∧ X ⊆ relativeConstructibleHierarchy A α :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain A).exists_stage_of_subset_union
    (relativeConstructibleHierarchy.definable A) hX

theorem exists_relativeConstructibleHierarchy_stage_of_finite (A : V) {n : ℕ}
    (e : Fin n → V) (he : ∀ i, IsRelativeConstructible A (e i)) :
    ∃ α : V, IsOrdinal α ∧ ∀ i, e i ∈ relativeConstructibleHierarchy A α := by
  induction n with
  | zero => exact ⟨0, IsOrdinal.zero, fun i ↦ Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨α, hα, hHead⟩ := he 0
    obtain ⟨β, hβ, hTail⟩ := ih (fun i ↦ e i.succ) (fun i ↦ he i.succ)
    have hMax : IsOrdinal (α ∪ β) := by let := hα; let := hβ; exact IsOrdinal.union
    refine ⟨α ∪ β, hMax, ?_⟩
    intro i
    exact Fin.cases
      (relativeConstructibleHierarchy_mono A hα hMax (subset_union_left α β) _ hHead)
      (fun j ↦ relativeConstructibleHierarchy_mono A hβ hMax (subset_union_right α β) _ (hTail j)) i

theorem exists_relativeConstructibleHierarchy_stage_for_params (A : V) {n : ℕ} (X : V)
    (hX : IsRelativeConstructible A X) (e : Fin n → V) (he : ∀ i, IsRelativeConstructible A (e i)) :
    ∃ α : V, IsOrdinal α ∧ X ∈ relativeConstructibleHierarchy A α ∧
      ∀ i, e i ∈ relativeConstructibleHierarchy A α := by
  obtain ⟨α, hα, h⟩ := exists_relativeConstructibleHierarchy_stage_of_finite A (X :> e)
    (fun i ↦ Fin.cases hX he i)
  exact ⟨α, hα, h 0, fun i ↦ h i.succ⟩

theorem exists_relativeConstructibleHierarchy_reflecting_formula_family_limit (A : V)
    (ps : List FormulaReflectionRequest) (X : V) {β : V} (hβ : IsOrdinal β)
    (hX : ∀ x ∈ X, IsRelativeConstructible A x) :
    ∃ δ : V, IsLimitOrdinal δ ∧ β ∈ δ ∧ X ⊆ relativeConstructibleHierarchy A δ ∧
      ∀ p ∈ ps, ReflectsFormulaInClass (IsRelativeConstructible A)
        (relativeConstructibleHierarchy A δ) p.formula :=
  (relativeConstructibleHierarchy_isContinuousTransitiveChain
    A).exists_reflecting_formula_family_limit_of_subset_union
    (relativeConstructibleHierarchy.definable A) ps X hβ hX

theorem relativeConstructible_eval_iff (A : V) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → RelativeConstructible V A) :
    ((RelativeConstructible V A) ⊧/e φ) ↔
      evalInClass (IsRelativeConstructible A) (Subtype.val ∘ e) φ :=
  evalInClass_iff_submodel (relativeConstructibleClass A) φ e

theorem relativeConstructible_modelsSentence_iff (A : V) (σ : Sentence ℒₛₑₜ) :
    ((RelativeConstructible V A)↓[ℒₛₑₜ] ⊧ σ) ↔ evalInClass (IsRelativeConstructible A) ![] σ := by
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using
    relativeConstructible_eval_iff A σ ![]

/-! ### Trace Normalization and Absorption (`A ∩ L[A]`) -/

/-- The trace `A ∩ L[A]` of the predicate set `A` inside `L[A]`. -/
noncomputable def relativeConstructibleTrace (A : V) : V :=
  sep A (IsRelativeConstructible A) (IsRelativeConstructible.definable A)

@[simp] theorem mem_relativeConstructibleTrace {A x : V} :
    x ∈ relativeConstructibleTrace A ↔ x ∈ A ∧ IsRelativeConstructible A x :=
  mem_sep_iff

theorem relativeConstructibleTrace_subset (A : V) : relativeConstructibleTrace A ⊆ A := sep_subset

/-- At every ordinal stage `α`, `A ∩ L_α[A] = (A ∩ L[A]) ∩ L_α[A]`. -/
theorem inter_relativeConstructibleHierarchy_eq_trace (A : V) {α : V} (hα : IsOrdinal α) :
    A ∩ relativeConstructibleHierarchy A α =
      relativeConstructibleTrace A ∩ relativeConstructibleHierarchy A α := by
  apply mem_ext
  intro x
  simp only [mem_inter_iff, mem_relativeConstructibleTrace]
  exact ⟨fun ⟨hxA, hxL⟩ ↦ ⟨⟨hxA, ⟨α, hα, hxL⟩⟩, hxL⟩, fun ⟨⟨hxA, _⟩, hxL⟩ ↦ ⟨hxA, hxL⟩⟩

/-- Every stage `L_α[A]` coincides with `L_α[A ∩ L[A]]`. At successor stages the two sets
have the same intersection with `L_β[A]`, so `Def_A(L_β[A]) = Def_{A ∩ L[A]}(L_β[A])`. -/
theorem relativeConstructibleHierarchy_trace_eq (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleHierarchy A α =
      relativeConstructibleHierarchy (relativeConstructibleTrace A) α := by
  have hall : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val =
        relativeConstructibleHierarchy (relativeConstructibleTrace A) α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α =
        relativeConstructibleHierarchy (relativeConstructibleTrace A) α) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, relativeConstructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ A hβ,
        relativeConstructibleHierarchy_succ (relativeConstructibleTrace A) hβ, ← hPrev]
      exact relativeDefinablePowerSet_congr (inter_relativeConstructibleHierarchy_eq_trace A hβ)
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit A hl,
        mem_relativeConstructibleHierarchy_limit (relativeConstructibleTrace A) hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  exact hall ⟨α, hα⟩

/-- `L[A] = L[A ∩ L[A]]`. -/
theorem isRelativeConstructible_trace_iff (A x : V) :
    IsRelativeConstructible A x ↔ IsRelativeConstructible (relativeConstructibleTrace A) x := by
  constructor
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, hα, relativeConstructibleHierarchy_trace_eq A hα ▸ hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, hα, (relativeConstructibleHierarchy_trace_eq A hα).symm ▸ hx⟩

/-- There is a stage `α` where `A ∩ L[A] = A ∩ L_α[A]`. -/
theorem exists_stage_trace_eq (A : V) :
    ∃ α : V, IsOrdinal α ∧
      relativeConstructibleTrace A = A ∩ relativeConstructibleHierarchy A α := by
  obtain ⟨α, hα, hSub⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A
    (X := relativeConstructibleTrace A) (fun _ hx ↦ (mem_relativeConstructibleTrace.mp hx).2)
  refine ⟨α, hα, ?_⟩
  apply mem_ext
  intro x
  simp only [mem_relativeConstructibleTrace, mem_inter_iff]
  exact ⟨fun hx ↦ ⟨hx.1, hSub x (mem_relativeConstructibleTrace.mpr hx)⟩,
    fun ⟨hxA, hxL⟩ ↦ ⟨hxA, ⟨α, hα, hxL⟩⟩⟩

/-- The trace `A ∩ L[A]` belongs to the successor of a stage capturing it, hence belongs
to `L[A]` (and equally to `L[A ∩ L[A]]`). -/
theorem exists_stage_trace_mem (A : V) :
    ∃ α : V, IsOrdinal α ∧
      relativeConstructibleTrace A ∈ relativeConstructibleHierarchy A (succ α) := by
  obtain ⟨α, hα, hEq⟩ := exists_stage_trace_eq A
  refine ⟨α, hα, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα, hEq]
  exact inter_mem_relativeDefinablePowerSet (relativeConstructibleHierarchy_isTransitive A hα)

theorem isRelativeConstructible_trace (A : V) :
    IsRelativeConstructible A (relativeConstructibleTrace A) := by
  obtain ⟨α, hα, hMem⟩ := exists_stage_trace_mem A
  exact ⟨succ α, hα.succ, hMem⟩

theorem isRelativeConstructible_trace_self (A : V) :
    IsRelativeConstructible (relativeConstructibleTrace A) (relativeConstructibleTrace A) :=
  (isRelativeConstructible_trace_iff A _).mp (isRelativeConstructible_trace A)

/-! ### Stage-Closed Characterization of Limit Stages `L_δ[A]` -/

/-- Structural criterion for a transitive set `M` to be a limit stage `L_δ[A]`. -/
def IsRelativeConstructibleStageClosed (A M : V) : Prop :=
  (∀ α ∈ M, IsOrdinal α → relativeConstructibleHierarchy A α ∈ M) ∧
  (∀ x ∈ M, ∃ α ∈ M, IsOrdinal α ∧ x ∈ relativeConstructibleHierarchy A α)

theorem isRelativeConstructibleStageClosed_limit (A : V) {δ : V} (hδ : IsLimitOrdinal δ) :
    IsRelativeConstructibleStageClosed A (relativeConstructibleHierarchy A δ) := by
  constructor
  · intro β hβ hβOrd
    exact relativeConstructibleHierarchy_mem_of_mem A hδ.1
      ((ordinal_mem_relativeConstructibleHierarchy_iff A hδ.1 hβOrd).mp hβ)
  · intro x hx
    obtain ⟨β, hβδ, hxβ⟩ := (mem_relativeConstructibleHierarchy_limit A hδ).mp hx
    exact ⟨β, ordinal_subset_relativeConstructibleHierarchy A hδ.1 β hβδ,
      hδ.1.of_mem hβδ, hxβ⟩

theorem IsRelativeConstructibleStageClosed.height_zero_or_limit {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) :
    ordinalPart M = (0 : V) ∨ IsLimitOrdinal (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  by_cases hz : ordinalPart M = (0 : V)
  · exact Or.inl hz
  · refine Or.inr ⟨hβ, zero_def (V := V) ▸ hz, fun γ hγβ ↦ ?_⟩
    obtain ⟨hγM, hγ⟩ := mem_ordinalPart.mp hγβ
    have hLγ := h.1 γ hγM hγ
    obtain ⟨δ, hδM, hδ, hLγδ⟩ := h.2 _ hLγ
    have hγδ : γ ∈ δ := by
      have hr := rank_lt_of_mem hLγδ
      rwa [rank_relativeConstructibleHierarchy A hγ,
        rank_relativeConstructibleHierarchy A hδ] at hr
    let := hγ
    let := hδ
    have hδβ := mem_ordinalPart.mpr ⟨hδM, hδ⟩
    rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hγδ) with rfl | hLt
    · exact hδβ
    · exact hβ.transitive _ hδβ _ hLt

theorem IsRelativeConstructibleStageClosed.eq_relativeConstructibleHierarchy {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) :
    M = relativeConstructibleHierarchy A (ordinalPart M) := by
  have hβ := hM.ordinalPart_isOrdinal
  apply mem_ext
  intro x
  constructor
  · intro hx
    obtain ⟨α, hαM, hα, hxα⟩ := h.2 x hx
    exact relativeConstructibleHierarchy_subset_of_mem A hβ
      (mem_ordinalPart.mpr ⟨hαM, hα⟩) x hxα
  · intro hx
    rcases h.height_zero_or_limit hM with hz | hLimit
    · rw [hz, relativeConstructibleHierarchy_zero] at hx
      exact False.elim (not_mem_empty hx)
    · obtain ⟨α, hαβ, hxα⟩ := (mem_relativeConstructibleHierarchy_limit A hLimit).mp hx
      obtain ⟨hαM, hα⟩ := mem_ordinalPart.mp hαβ
      exact hM.transitive _ (h.1 α hαM hα) x hxα

theorem IsRelativeConstructibleStageClosed.exists_limit_of_nonempty {A M : V}
    (h : IsRelativeConstructibleStageClosed A M) (hM : IsTransitive M) (hNonempty : M ≠ ∅) :
    ∃ δ : V, IsLimitOrdinal δ ∧ M = relativeConstructibleHierarchy A δ := by
  refine ⟨ordinalPart M, ?_, h.eq_relativeConstructibleHierarchy hM⟩
  rcases h.height_zero_or_limit hM with hz | hLimit
  · exfalso
    have hEq := h.eq_relativeConstructibleHierarchy hM
    rw [hz, relativeConstructibleHierarchy_zero] at hEq
    exact hNonempty hEq
  · exact hLimit

end
end FFL.FirstOrder.SetTheory

/-! ### LevyRelativeConstructibleHierarchy -/

namespace FFL.FirstOrder.SetTheory
section

universe u v

/-- Bounded graph formula for binary intersection `z = x ∩ y`. -/
def boundedBinaryInterGraph {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z
    (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] ⋏
      Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift y]) ⋏
  membershipBall y
    (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] 🡒
      Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift z])

theorem boundedBinaryInterGraph_membershipBounded {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedBinaryInterGraph z x y) :=
  .and (.ball z (.and (.rel _ _) (.rel _ _)))
    (.ball y ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

section InterSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedBinaryInterGraph {ξ : Type u} {n : ℕ}
    (z x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedBinaryInterGraph z x y) ↔
      z.val e ε = x.val e ε ∩ y.val e ε := by
  have hRaw : Semiformula.Eval (M := V) e ε (boundedBinaryInterGraph z x y) ↔
      (∀ w ∈ z.val e ε, w ∈ x.val e ε ∧ w ∈ y.val e ε) ∧
      (∀ w ∈ y.val e ε, w ∈ x.val e ε → w ∈ z.val e ε) := by
    rw [boundedBinaryInterGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, eval_membershipBall]
    simp only [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      Semiformula.eval_rel₂, Semiterm.val_bShift, Semiterm.val_bvar]
    rfl
  rw [hRaw, mem_ext_iff]
  simp only [mem_inter_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ w
    exact ⟨h₁ w, fun ⟨hwx, hwy⟩ ↦ h₂ w hwy hwx⟩
  · intro h
    exact ⟨fun w hw ↦ (h w).mp hw, fun w hwy hwx ↦ (h w).mpr ⟨hwx, hwy⟩⟩

end InterSemantics

/-- Core `Σ₁` graph of `relativeDefinablePowerSet A M` on transitive carriers `M`,
with argument order `(D, A, M) = (#0, #1, #2)`. -/
def relativeDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDefCarrier #2 ⋏
    (∃¹ (∃¹ (∃¹ (boundedBinaryInterGraph #2 #4 #5 ⋏
      (boundedInsertGraph #1 #2 #5 ⋏
        (definablePowerSetFormula #0 #1 ⋏
          boundedDefSelectionGraph #3 #5 #0))))))

/-- Parameterized `Σ₁` graph of `relativeDefinablePowerSet A M` on transitive `M`. -/
def relativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ) ▹
    relativeDefinablePowerSetCoreFormula).subst ![D, A, M]

private theorem relativeDefinablePowerSetCoreFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeDefinablePowerSetCoreFormula := by
  have hCarrier : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefCarrier (#2 : Semiterm ℒₛₑₜ Empty 3)) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefCarrier_membershipBounded _)).of_zero
  have hInter : IsLevyFormula.{0, v} 𝚺 1
      (boundedBinaryInterGraph (#2 : Semiterm ℒₛₑₜ Empty 6) #4 #5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedBinaryInterGraph_membershipBounded _ _ _)).of_zero
  have hInsert : IsLevyFormula.{0, v} 𝚺 1
      (boundedInsertGraph (#1 : Semiterm ℒₛₑₜ Empty 6) #2 #5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedInsertGraph_membershipBounded _ _ _)).of_zero
  have hDef : IsLevyFormula.{0, v} 𝚺 1
      (definablePowerSetFormula (#0 : Semiterm ℒₛₑₜ Empty 6) #1) :=
    definablePowerSetFormula_sigmaOne #0 #1
  have hSel : IsLevyFormula.{0, v} 𝚺 1
      (boundedDefSelectionGraph (#3 : Semiterm ℒₛₑₜ Empty 6) #5 #0) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDefSelectionGraph_membershipBounded _ _ _)).of_zero
  exact hCarrier.and (hInter.and (hInsert.and (hDef.and hSel))).exs.exs.exs

section RelDefCoreSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_relativeDefinablePowerSetCoreFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε relativeDefinablePowerSetCoreFormula ↔
      IsTransitive (e 2) ∧ e 0 = relativeDefinablePowerSet (e 1) (e 2) := by
  have hInter (I N P : V) :
      Semiformula.Eval (M := V) (P :> N :> I :> e) ε (boundedBinaryInterGraph #2 #4 #5) ↔
        I = e 1 ∩ e 2 :=
    eval_boundedBinaryInterGraph #2 #4 #5 (P :> N :> I :> e) ε
  have hInsert (I N P : V) :
      Semiformula.Eval (M := V) (P :> N :> I :> e) ε (boundedInsertGraph #1 #2 #5) ↔
        N = insert I (e 2) :=
    eval_boundedInsertGraph_iff #1 #2 #5 (P :> N :> I :> e) ε
  have hDef (I N P : V) :
      Semiformula.Eval (M := V) (P :> N :> I :> e) ε (definablePowerSetFormula #0 #1) ↔
        IsTransitive N ∧ P = definablePowerSet N :=
    eval_definablePowerSetFormula #0 #1 (P :> N :> I :> e) ε
  have hSel (I N P : V) :
      Semiformula.Eval (M := V) (P :> N :> I :> e) ε (boundedDefSelectionGraph #3 #5 #0) ↔
        ∀ B : V, B ∈ e 0 ↔ B ∈ P ∧ B ⊆ e 2 :=
    eval_boundedDefSelectionGraph #3 #5 #0 (P :> N :> I :> e) ε
  have hRaw : Semiformula.Eval (M := V) e ε relativeDefinablePowerSetCoreFormula ↔
      IsTransitive (e 2) ∧ ∃ I N P : V,
        I = e 1 ∩ e 2 ∧ N = insert I (e 2) ∧
        (IsTransitive N ∧ P = definablePowerSet N) ∧
        ∀ B : V, B ∈ e 0 ↔ B ∈ P ∧ B ⊆ e 2 := by
    simp only [relativeDefinablePowerSetCoreFormula, LogicalConnective.HomClass.map_and,
      eval_boundedDefCarrier, Semiterm.val_bvar, Semiformula.eval_ex,
      hInter, hInsert, hDef, hSel]
    rfl
  have hInsUnion (I M : V) : insert I M = M ∪ ({I} : V) := by
    apply mem_ext; intro x
    simp only [mem_insert, mem_union_iff, mem_singleton_iff, or_comm]
  rw [hRaw]
  constructor
  · rintro ⟨hM, I, N, P, rfl, rfl, ⟨_, rfl⟩, hSelect⟩
    refine ⟨hM, mem_ext_iff.mpr fun B ↦ ?_⟩
    rw [hSelect B, mem_relativeDefinablePowerSet, ← hInsUnion]
  · rintro ⟨hM, hD⟩
    refine ⟨hM, e 1 ∩ e 2, insert (e 1 ∩ e 2) (e 2),
      definablePowerSet (insert (e 1 ∩ e 2) (e 2)), rfl, rfl,
      ⟨by rw [hInsUnion]; exact adjoinInter_isTransitive hM, rfl⟩, ?_⟩
    intro B
    rw [hD, mem_relativeDefinablePowerSet, ← hInsUnion]

/-- Totalized `Def_A(M)` returning `∅` on nontransitive inputs (used only off-domain
to form a total `Δ₁` recursion step). -/
noncomputable def transitiveRelativeDefinablePowerSet (A M : V) : V := by
  classical
  exact if IsTransitive M then relativeDefinablePowerSet A M else ∅

theorem transitiveRelativeDefinablePowerSet_of_transitive {A M : V} (hM : IsTransitive M) :
    transitiveRelativeDefinablePowerSet A M = relativeDefinablePowerSet A M := by
  simp [transitiveRelativeDefinablePowerSet, hM]

instance transitiveRelativeDefinablePowerSet_fixed_definable (A : V) :
    ℒₛₑₜ-function₁[V] (transitiveRelativeDefinablePowerSet A) := by
  have hd : ℒₛₑₜ-relation[V] (fun D M ↦
      (IsTransitive M ∧ D = relativeDefinablePowerSet A M) ∨
        (¬ IsTransitive M ∧ D = ∅)) := by
    have hRel : ℒₛₑₜ-function₁[V] (relativeDefinablePowerSet A) :=
      Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
        (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
    zdef
  apply hd.of_iff
  intro e
  change e 0 = transitiveRelativeDefinablePowerSet A (e 1) ↔ _
  unfold transitiveRelativeDefinablePowerSet
  split_ifs <;> simp_all

end RelDefCoreSemantics

/-- Totalized `Σ₁` graph of `transitiveRelativeDefinablePowerSet A M`, with argument
order `(D, A, M) = (#0, #1, #2)`. -/
def totalRelativeDefinablePowerSetCoreFormula : Semisentence ℒₛₑₜ 3 :=
  relativeDefinablePowerSetCoreFormula ⋎ (∼ boundedDefCarrier #2 ⋏ membershipBall #0 ⊥)

def totalRelativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ) ▹
    totalRelativeDefinablePowerSetCoreFormula).subst ![D, A, M]

private theorem totalRelativeDefinablePowerSetCoreFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 totalRelativeDefinablePowerSetCoreFormula := by
  have hDefault : IsMembershipBounded
      (∼ boundedDefCarrier (#2 : Semiterm ℒₛₑₜ Empty 3) ⋏ membershipBall #0 ⊥) :=
    .and (boundedDefCarrier_membershipBounded _).neg (.ball #0 .falsum)
  exact relativeDefinablePowerSetCoreFormula_sigmaOne.or
    ((IsLevyFormula.of_bounded 𝚺 hDefault).of_zero)

section TotalRelDefSemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_totalRelativeDefinablePowerSetCoreFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε totalRelativeDefinablePowerSetCoreFormula ↔
      e 0 = transitiveRelativeDefinablePowerSet (e 1) (e 2) := by
  have hEmpty : Semiformula.Eval (M := V) e ε (membershipBall #0 ⊥) ↔ e 0 = ∅ := by
    simp [mem_ext_iff]
  classical
  simp only [totalRelativeDefinablePowerSetCoreFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    eval_relativeDefinablePowerSetCoreFormula, eval_boundedDefCarrier, Semiterm.val_bvar, hEmpty]
  by_cases hM : IsTransitive (e 2) <;> simp [transitiveRelativeDefinablePowerSet, hM]

theorem eval_totalRelativeDefinablePowerSetFormula {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (totalRelativeDefinablePowerSetFormula D A M) ↔
      D.val e ε = transitiveRelativeDefinablePowerSet (A.val e ε) (M.val e ε) := by
  rw [totalRelativeDefinablePowerSetFormula, Semiformula.eval_substs, Semiformula.eval_map]
  exact eval_totalRelativeDefinablePowerSetCoreFormula _ _

end TotalRelDefSemantics

theorem totalRelativeDefinablePowerSetFormula_sigmaOne {ξ : Type u} {n : ℕ}
    (D A M : Semiterm ℒₛₑₜ ξ n) :
    IsLevyFormula.{u, v} 𝚺 1 (totalRelativeDefinablePowerSetFormula D A M) :=
  (totalRelativeDefinablePowerSetCoreFormula_sigmaOne.rew
    (Rew.map (id : Fin 3 → Fin 3) (Empty.elim : Empty → ξ))).rew (Rew.subst ![D, A, M])

/-- Parameterized successor/limit step formula for `L_α[A]` with `A` stored in `&()`. -/
def relativeConstructibleSuccLimitFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levySuccLimitStepFormula
    (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → Unit) ▹ boundedIsEmpty)
    (totalRelativeDefinablePowerSetFormula #0 &() #1)

/-- Parameterized ordinal-guarded graph formula for `Y = L_α[A]` with `A` in `&()`. -/
def relativeConstructibleHierarchyParamFormula : Semiformula ℒₛₑₜ Unit 2 :=
  levyOrdinalRecursionFormula relativeConstructibleSuccLimitFormula

/-- Closed `Semisentence ℒₛₑₜ 3` for the ordinal-guarded graph `IsOrdinal α ∧ Y = L_α[A]`
with argument order `(Y, A, α) = (#0, #1, #2)`. -/
def relativeConstructibleHierarchyFormula : Semisentence ℒₛₑₜ 3 :=
  (Rew.bind ![#0, #2] (fun _ ↦ #1)) ▹ relativeConstructibleHierarchyParamFormula

/-- `Semisentence ℒₛₑₜ 2` expressing `IsRelativeConstructible B x` with `(x, B) = (#0, #1)`. -/
def isRelativeConstructibleFormula : Semisentence ℒₛₑₜ 2 :=
  ∃¹ (∃¹ (relativeConstructibleHierarchyFormula.subst ![#0, #3, #1] ⋏
    .rel Language.Set.Rel.mem ![#2, #0]))

theorem relativeConstructibleSuccLimitFormula_sigmaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleSuccLimitFormula :=
  ((IsLevyFormula.of_bounded 𝚺
    (boundedIsEmpty_membershipBounded.rew (Rew.map id Empty.elim))).of_zero).succLimitStep
      (totalRelativeDefinablePowerSetFormula_sigmaOne #0 &() #1)

section HierarchySemantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_relativeConstructibleSuccLimitFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Eval (M := V) e ε relativeConstructibleSuccLimitFormula ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep ∅
        (transitiveRelativeDefinablePowerSet (ε ())) (e 1) := by
  have hInitial (w : Fin 1 → V) :
      Semiformula.Eval (M := V) w ε
        (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → Unit) ▹ boundedIsEmpty) ↔
          w 0 = ∅ := by
    rw [Semiformula.eval_map]
    simpa only [Function.comp_id, Empty.eq_elim] using
      (eval_boundedIsEmpty_iff w).trans isEmpty_iff_eq_empty
  have hStep (w : Fin 2 → V) :
      Semiformula.Eval (M := V) w ε (totalRelativeDefinablePowerSetFormula #0 &() #1) ↔
        w 0 = transitiveRelativeDefinablePowerSet (ε ()) (w 1) :=
    eval_totalRelativeDefinablePowerSetFormula #0 &() #1 w ε
  exact eval_levySuccLimitStepFormula _ _ ∅ (transitiveRelativeDefinablePowerSet (ε ())) ε
    hInitial hStep e

theorem transitiveRelDefRecursion_eq_relativeConstructibleHierarchy (A : V) {α : V}
    (hα : IsOrdinal α) :
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet A)) α =
        relativeConstructibleHierarchy A α := by
  apply IsOrdinal.succLimit_values_eq_of_step_agrees ∅
    (relativeDefinablePowerSet A) (transitiveRelativeDefinablePowerSet A)
    (Language.DefinableFunction₂.comp (F := relativeDefinablePowerSet)
      (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0))
    (transitiveRelativeDefinablePowerSet_fixed_definable A) ?_ hα
  intro β hβ
  exact transitiveRelativeDefinablePowerSet_of_transitive
    (relativeConstructibleHierarchy_isTransitive A hβ)

theorem eval_relativeConstructibleHierarchyParamFormula (e : Fin 2 → V) (ε : Unit → V) :
    Semiformula.Eval (M := V) e ε relativeConstructibleHierarchyParamFormula ↔
      IsOrdinal (e 1) ∧ e 0 = relativeConstructibleHierarchy (ε ()) (e 1) := by
  rw [relativeConstructibleHierarchyParamFormula,
    eval_levyOrdinalRecursionFormula relativeConstructibleSuccLimitFormula
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet (ε ()))) ε
      (fun w ↦ eval_relativeConstructibleSuccLimitFormula w ε) e]
  change (IsOrdinal (e 1) ∧ e 0 =
    IsOrdinal.transfiniteRecursionValueFn
      (IsOrdinal.SuccLimitRecursionStep ∅ (transitiveRelativeDefinablePowerSet (ε ()))) (e 1)) ↔ _
  exact and_congr_right fun hα ↦ by
    rw [transitiveRelDefRecursion_eq_relativeConstructibleHierarchy (ε ()) hα]

theorem eval_relativeConstructibleHierarchyFormula (e : Fin 3 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε relativeConstructibleHierarchyFormula ↔
      IsOrdinal (e 2) ∧ e 0 = relativeConstructibleHierarchy (e 1) (e 2) := by
  rw [relativeConstructibleHierarchyFormula, Semiformula.eval_rew]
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
  exact eval_relativeConstructibleHierarchyParamFormula ![e 0, e 2] (fun _ ↦ e 1)

theorem eval_isRelativeConstructibleFormula (e : Fin 2 → V) (ε : Empty → V) :
    Semiformula.Eval (M := V) e ε isRelativeConstructibleFormula ↔
      IsRelativeConstructible (e 1) (e 0) := by
  have hGraph (α Y : V) :
      Semiformula.Eval (M := V) (Y :> α :> e) ε
        (relativeConstructibleHierarchyFormula.subst ![#0, #3, #1]) ↔
          IsOrdinal α ∧ Y = relativeConstructibleHierarchy (e 1) α := by
    rw [Semiformula.eval_substs]
    exact eval_relativeConstructibleHierarchyFormula _ ε
  simp only [isRelativeConstructibleFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hGraph, Semiformula.eval_rel₂,
    Semiterm.val_bvar, Matrix.cons_val_zero]
  change (∃ α Y, (IsOrdinal α ∧ Y = relativeConstructibleHierarchy (e 1) α) ∧ e 0 ∈ Y) ↔ _
  constructor
  · rintro ⟨α, Y, ⟨hα, rfl⟩, hx⟩
    exact ⟨α, hα, hx⟩
  · rintro ⟨α, hα, hx⟩
    exact ⟨α, _, ⟨hα, rfl⟩, hx⟩

end HierarchySemantics

theorem relativeConstructibleSuccLimitFormula_singleValued :
    ZFFormulaSingleValued.{0, v} relativeConstructibleSuccLimitFormula := by
  intro V _ _ _ e ε y z hy hz
  exact ((eval_relativeConstructibleSuccLimitFormula (y :> e) ε).mp hy).trans
    ((eval_relativeConstructibleSuccLimitFormula (z :> e) ε).mp hz).symm

theorem relativeConstructibleSuccLimitFormula_total :
    ZFFormulaTotal.{0, v} relativeConstructibleSuccLimitFormula := by
  intro V _ _ _ e ε
  exact ⟨_, (eval_relativeConstructibleSuccLimitFormula
    (IsOrdinal.SuccLimitRecursionStep ∅
      (transitiveRelativeDefinablePowerSet (ε ())) (e 0) :> e) ε).mpr rfl⟩

/-- The graph of `L_α[A]` is uniformly `Δ₁` in `ZF`. -/
theorem relativeConstructibleHierarchyParamFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleHierarchyParamFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 relativeConstructibleHierarchyParamFormula :=
  relativeConstructibleSuccLimitFormula_sigmaOne.ordinalRecursionGraph_delta
    relativeConstructibleSuccLimitFormula_singleValued
    relativeConstructibleSuccLimitFormula_total

theorem relativeConstructibleHierarchyFormula_deltaOne :
    IsLevyFormula.{0, v} 𝚺 1 relativeConstructibleHierarchyFormula ∧
      IsLevyFormula.{0, v} 𝚷 1 relativeConstructibleHierarchyFormula :=
  ⟨relativeConstructibleHierarchyParamFormula_deltaOne.1.rew _,
    relativeConstructibleHierarchyParamFormula_deltaOne.2.rew _⟩

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleZF -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Elementary Set Operations in `L[A]` -/

theorem IsRelativeConstructible.doubleton {A x y : V}
    (hx : IsRelativeConstructible A x) (hy : IsRelativeConstructible A y) :
    IsRelativeConstructible A (SetTheory.doubleton x y) := by
  obtain ⟨α, hα, h⟩ := exists_relativeConstructibleHierarchy_stage_of_finite A ![x, y]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)
  have hDef : SetTheory.doubleton x y ∈ definablePowerSet (relativeConstructibleHierarchy A α) := by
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
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet
    (relativeConstructibleHierarchy_isTransitive A hα) _ hDef

theorem IsRelativeConstructible.singleton {A x : V} (hx : IsRelativeConstructible A x) :
    IsRelativeConstructible A (SetTheory.singleton x) := hx.doubleton hx

theorem IsRelativeConstructible.sUnion {A x : V} (hx : IsRelativeConstructible A x) :
    IsRelativeConstructible A (⋃ˢ x) := by
  obtain ⟨α, hα, hxα⟩ := hx
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hDef : ⋃ˢ x ∈ definablePowerSet (relativeConstructibleHierarchy A α) := by
    apply mem_definablePowerSet_of_evalInSet
      (∃¹ ((.rel Language.Set.Rel.mem ![#0, #2]) ⋏
        (.rel Language.Set.Rel.mem ![#1, #0])) : Semisentence ℒₛₑₜ 2)
      ![x] (fun i ↦ Fin.cases hxα (fun j ↦ Fin.elim0 j) i)
    · intro z hz
      obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
      exact hTrans.transitive w (hTrans.transitive x hxα w hw) z hz
    · intro z _hz
      simp only [evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
      change z ∈ ⋃ˢ x ↔ ∃ w ∈ relativeConstructibleHierarchy A α, w ∈ x ∧ z ∈ w
      constructor
      · intro hz
        obtain ⟨w, hw, hz⟩ := mem_sUnion_iff.mp hz
        exact ⟨w, hTrans.transitive x hxα w hw, hw, hz⟩
      · rintro ⟨w, _hwα, hw, hz⟩
        exact mem_sUnion_iff.mpr ⟨w, hw, hz⟩
  refine ⟨succ α, hα.succ, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

/-! ### Relative Power Set in `L[A]` -/

/-- The relative power set `℘(X) ∩ L[A]`. -/
noncomputable def relativeConstructiblePower (A X : V) : V :=
  sep (℘ X) (IsRelativeConstructible A) (IsRelativeConstructible.definable A)

@[simp] theorem mem_relativeConstructiblePower {A X Y : V} :
    Y ∈ relativeConstructiblePower A X ↔ Y ⊆ X ∧ IsRelativeConstructible A Y := by
  simp only [relativeConstructiblePower, mem_sep_iff, mem_power_iff]

theorem mem_relativeConstructiblePower_iff_of_relativeConstructible {A X Y : V}
    (hY : IsRelativeConstructible A Y) :
    Y ∈ relativeConstructiblePower A X ↔ Y ⊆ X := by
  simp only [mem_relativeConstructiblePower, hY, and_true]

theorem IsRelativeConstructible.relativeConstructiblePower {A X : V}
    (hX : IsRelativeConstructible A X) :
    IsRelativeConstructible A (SetTheory.relativeConstructiblePower A X) := by
  have hSeed : ∀ Y ∈ insert X (SetTheory.relativeConstructiblePower A X),
      IsRelativeConstructible A Y := by
    intro Y hY
    rcases mem_insert.mp hY with rfl | hY
    · exact hX
    · exact (mem_relativeConstructiblePower.mp hY).2
  obtain ⟨α, hα, hBound⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A hSeed
  have hXα : X ∈ relativeConstructibleHierarchy A α := hBound X (mem_insert.mpr (.inl rfl))
  have hPα : SetTheory.relativeConstructiblePower A X ⊆ relativeConstructibleHierarchy A α :=
    fun Y hY ↦ hBound Y (mem_insert.mpr (.inr hY))
  have hTrans := relativeConstructibleHierarchy_isTransitive A hα
  have hDef : SetTheory.relativeConstructiblePower A X ∈
      definablePowerSet (relativeConstructibleHierarchy A α) := by
    apply mem_definablePowerSet_of_evalInSet isSubsetOf ![X]
      (fun i ↦ Fin.cases hXα (fun j ↦ Fin.elim0 j) i) hPα
    intro Y hYα
    have hY : IsRelativeConstructible A Y :=
      isRelativeConstructible_of_mem_relativeConstructibleHierarchy hα hYα
    have hAbs := isSubsetOf_membershipBounded.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) ![Y, X] Empty.elim
      (fun i ↦ Fin.cases hYα (fun j ↦ Fin.cases hXα (fun k ↦ Fin.elim0 k) j) i)
      (fun i ↦ nomatch i)
    have hSubset : evalInSet (relativeConstructibleHierarchy A α) ![Y, X] Empty.elim isSubsetOf ↔
        Y ⊆ X := by
      simpa only [Defined.eval_iff, Matrix.cons_val_zero, Matrix.cons_val_one] using hAbs
    exact (mem_relativeConstructiblePower_iff_of_relativeConstructible hY).trans hSubset.symm
  refine ⟨succ α, hα.succ, ?_⟩
  rw [relativeConstructibleHierarchy_succ A hα]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

/-! ### Separation and Replacement in `L[A]` -/

private def relSepBoundEmbedding (n : ℕ) : Fin (n + 1) → Fin (n + 2) :=
  Fin.cases 0 (fun i ↦ i.succ.succ)

private def relSepFormula {n : ℕ} (φ : Semisentence ℒₛₑₜ (n + 1)) :
    Semisentence ℒₛₑₜ (n + 2) :=
  (.rel Language.Set.Rel.mem ![#0, #1]) ⋏
    ((Rew.map (relSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem evalInSet_relSepBoundMap {n m : ℕ} (M : V)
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
private theorem relSepFormula_eval {n : ℕ} (M X : V)
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (hX : X ∈ M) (he : ∀ i, e i ∈ M) (z : V) (hz : z ∈ M) :
    evalInSet M (z :> X :> e) Empty.elim (relSepFormula φ) ↔
      z ∈ X ∧ evalInSet M (z :> e) Empty.elim φ := by
  have hTuple : (z :> X :> e) ∘ relSepBoundEmbedding n = (z :> e) := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (evalInSet M (z :> X :> e) Empty.elim (.rel Language.Set.Rel.mem ![#0, #1]) ∧
    evalInSet M (z :> X :> e) Empty.elim
      ((Rew.map (relSepBoundEmbedding n) (id : Empty → Empty)) ▹ φ)) ↔ _
  rw [evalInSet_rel_iff, evalInSet_relSepBoundMap M φ (relSepBoundEmbedding n)
    (z :> X :> e) (Fin.cases hz (Fin.cases hX he)), hTuple]
  rfl

theorem exists_relativeConstructible_separation (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V)
    (he : ∀ i, IsRelativeConstructible A (e i)) {X : V} (hX : IsRelativeConstructible A X) :
    ∃ Y : V, IsRelativeConstructible A Y ∧ ∀ z : V,
      z ∈ Y ↔ z ∈ X ∧ evalInClass (IsRelativeConstructible A) (z :> e) φ := by
  have hPred : ℒₛₑₜ-predicate[V]
      (fun z ↦ evalInClass (IsRelativeConstructible A) (z :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsRelativeConstructible A) (IsRelativeConstructible.definable A) φ)
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e j)
  obtain ⟨Y, hY⟩ := separation_exists X
    (fun z ↦ evalInClass (IsRelativeConstructible A) (z :> e) φ) hPred
  obtain ⟨α, hα, hXα, heα⟩ := exists_relativeConstructibleHierarchy_stage_for_params A X hX e he
  let p : FormulaReflectionRequest := ⟨n + 1, φ⟩
  obtain ⟨δ, hδ, _hαδ, hStage, hReflect⟩ :=
    exists_relativeConstructibleHierarchy_reflecting_formula_family_limit A [p]
      (relativeConstructibleHierarchy A α) hα (fun x hx ↦ ⟨α, hα, hx⟩)
  have hXδ : X ∈ relativeConstructibleHierarchy A δ := hStage X hXα
  have heδ (i : Fin n) : e i ∈ relativeConstructibleHierarchy A δ := hStage (e i) (heα i)
  have hRef := hReflect p List.mem_cons_self
  have hTrans := relativeConstructibleHierarchy_isTransitive A hδ.1
  have hYδ : Y ⊆ relativeConstructibleHierarchy A δ := fun z hz ↦
    hTrans.transitive X hXδ z ((hY z).mp hz).1
  have hDef : Y ∈ definablePowerSet (relativeConstructibleHierarchy A δ) := by
    apply mem_definablePowerSet_of_evalInSet (relSepFormula φ) (X :> e)
      (Fin.cases hXδ heδ) hYδ
    intro z hz
    have hφ := hRef (z :> e) (Fin.cases hz heδ)
    exact (hY z).trans ((and_congr Iff.rfl hφ.symm).trans
      (relSepFormula_eval (relativeConstructibleHierarchy A δ) X φ e hXδ heδ z hz).symm)
  refine ⟨Y, ⟨succ δ, hδ.1.succ, ?_⟩, hY⟩
  rw [relativeConstructibleHierarchy_succ A hδ.1]
  exact definablePowerSet_subset_relativeDefinablePowerSet hTrans _ hDef

theorem exists_relativeConstructible_replacement (A : V) {n : ℕ}
    (φ : Semisentence ℒₛₑₜ (n + 2)) (e : Fin n → V)
    (he : ∀ i, IsRelativeConstructible A (e i)) {X : V} (hX : IsRelativeConstructible A X)
    (hUnique : ∀ x ∈ X, ∃! y : V, IsRelativeConstructible A y ∧
      evalInClass (IsRelativeConstructible A) (x :> y :> e) φ) :
    ∃ Y : V, IsRelativeConstructible A Y ∧ ∀ y : V,
      y ∈ Y ↔ IsRelativeConstructible A y ∧ ∃ x ∈ X,
        evalInClass (IsRelativeConstructible A) (x :> y :> e) φ := by
  let R (x y : V) : Prop := IsRelativeConstructible A y ∧
    evalInClass (IsRelativeConstructible A) (x :> y :> e) φ
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInClass (IsRelativeConstructible A) (x :> y :> e) φ) := by
    apply Language.Definable.substitution
      (evalInClass_definable (IsRelativeConstructible A) (IsRelativeConstructible.definable A) φ)
    intro i
    exact Fin.cases (Language.DefinableFunction.projection 0)
      (fun j ↦ Fin.cases (Language.DefinableFunction.projection 1)
        (fun k ↦ Language.DefinableFunction.const (e k)) j) i
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R
    exact (Language.DefinablePred.comp (P := IsRelativeConstructible A)
      (Language.DefinableFunction.projection 1)).and hEval
  obtain ⟨B, hB⟩ := collection_of_total R hR (fun x hx ↦ (hUnique x hx).exists)
  have hPairDef : ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) :=
    hR.comp (Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0))
  let f : V := sep (X ×ˢ B) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) hPairDef
  have hRangeSpec (y : V) : y ∈ range f ↔ IsRelativeConstructible A y ∧
      ∃ x ∈ X, evalInClass (IsRelativeConstructible A) (x :> y :> e) φ := by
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
  obtain ⟨α, hα, hBound⟩ := exists_relativeConstructibleHierarchy_stage_of_subset A
    (X := range f) (fun y hy ↦ ((hRangeSpec y).mp hy).1)
  obtain ⟨Y, hYRel, hY⟩ := exists_relativeConstructible_separation A
    (relationalImageFormula φ) (X :> e) (Fin.cases hX he)
    (isRelativeConstructible_relativeConstructibleHierarchy A hα)
  have hEq : Y = range f := by
    apply mem_ext
    intro y
    constructor
    · intro hy
      obtain ⟨hyStage, hyImage⟩ := (hY y).mp hy
      have hyRel := isRelativeConstructible_of_mem_relativeConstructibleHierarchy hα hyStage
      obtain ⟨x, _hxRel, hxX, hφ⟩ :=
        (evalInClass_relationalImageFormula (relativeConstructibleClass A)
          φ X e hX he y hyRel).mp hyImage
      exact (hRangeSpec y).mpr ⟨hyRel, x, hxX, hφ⟩
    · intro hy
      obtain ⟨hyRel, x, hxX, hφ⟩ := (hRangeSpec y).mp hy
      apply (hY y).mpr
      exact ⟨hBound y hy,
        (evalInClass_relationalImageFormula (relativeConstructibleClass A)
          φ X e hX he y hyRel).mpr ⟨x, hX.mem hxX, hxX, hφ⟩⟩
  exact ⟨range f, hEq ▸ hYRel, hRangeSpec⟩

/-! ### Zermelo and ZF Satisfaction in `L[A]` -/

theorem relativeConstructible_modelsSeparation (A : V) (φ : Semiproposition ℒₛₑₜ 1) :
    (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧ Axiom.separationSchema φ := by
  let M := RelativeConstructible V A
  let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval (M := M) ![x] ε φ
  suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
      ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
    simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
  intro ε X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (z : M) : P ε z ↔
      evalInClass (IsRelativeConstructible A) (z.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![z] ε
    have hClass := relativeConstructible_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![z] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  obtain ⟨Y, hY, hMem⟩ := exists_relativeConstructible_separation A
    (Semiformula.captureParameters φ) (Subtype.val ∘ p) (fun i ↦ (p i).property) X.property
  refine ⟨⟨Y, hY⟩, ?_⟩
  intro z
  exact (hMem z.val).trans (and_congr Iff.rfl (hBridge z).symm)

/-- The relative constructible class `L[A]` satisfies all Zermelo axioms. -/
theorem relativeConstructible_modelsZermelo (A : V) : (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧* 𝗭 := by
  let M := RelativeConstructible V A
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val :=
    subset_subtype_iff (U := relativeConstructibleClass A)
      (fun a ha b hb ↦ relativeConstructibleClass_isTransitive A a ha b hb) x y
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq _ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, isRelativeConstructible_empty A⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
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
      refine ⟨⟨⋃ˢ x.val, x.property.sUnion⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, x.property.mem hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def] using this
      intro x
      refine ⟨⟨relativeConstructiblePower A x.val, x.property.relativeConstructiblePower⟩, ?_⟩
      intro z
      exact (mem_relativeConstructiblePower_iff_of_relativeConstructible z.property).trans
        (hSub z x).symm
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty] using this
      refine ⟨⟨ω, isRelativeConstructible_omega A⟩, ?_, ?_⟩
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
    exact relativeConstructible_modelsSeparation A φ

theorem relativeConstructible_modelsReplacement (A : V) (φ : Semiproposition ℒₛₑₜ 2) :
    (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧ Axiom.replacementSchema φ := by
  let M := RelativeConstructible V A
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval (M := M) ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  let p : Fin φ.fvSup → M := fun i ↦ ε i.val
  have hBridge (x y : M) : P ε x y ↔
      evalInClass (IsRelativeConstructible A) (x.val :> y.val :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    have hCapture := Semiformula.eval_captureParameters (M := M) φ ![x, y] ε
    have hClass := relativeConstructible_eval_iff A (Semiformula.captureParameters φ)
      (Matrix.appendr ![x, y] p)
    simpa only [Matrix.appendr_cons, Matrix.appendr_nil, Matrix.comp_vecCons'', p, P] using
      hCapture.symm.trans hClass
  have hUniqueAmbient : ∀ x ∈ X.val, ∃! y : V, IsRelativeConstructible A y ∧
      evalInClass (IsRelativeConstructible A) (x :> y :> (Subtype.val ∘ p))
        (Semiformula.captureParameters φ) := by
    intro x hx
    let xM : M := ⟨x, X.property.mem hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hz, hφ⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hz⟩ ((hBridge xM ⟨z, hz⟩).mpr hφ))
  obtain ⟨Y, hY, hSpec⟩ := exists_relativeConstructible_replacement A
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

/-- The relative constructible class `L[A]` is a model of `ZF` (working in ambient `ZF`). -/
theorem relativeConstructible_modelsZF (A : V) : (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  refine ⟨fun σ hσ ↦ ?_⟩
  rcases hσ with hZ | hRepl
  · exact models_theory_iff.mp (relativeConstructible_modelsZermelo A) _ hZ
  · rcases hRepl with ⟨φ⟩
    exact relativeConstructible_modelsReplacement A φ

theorem relativeConstructible_evalInClass_ZF (A : V) {σ : Sentence ℒₛₑₜ} (hσ : σ ∈ 𝗭𝗙) :
    evalInClass (IsRelativeConstructible A) ![] σ :=
  (relativeConstructible_modelsSentence_iff A σ).mp
    (models_theory_iff.mp (relativeConstructible_modelsZF A) _ hσ)

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleWellOrder -/

namespace FFL.FirstOrder.SetTheory
section

section AdjoinTop

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Append one element `x` at the top of a well-order `(M, R)` when `x ∉ M`, leaving
`(M, R)` unchanged when `x ∈ M`. -/
noncomputable def wellOrderAdjoinTop (R M x : V) : V :=
  R ∪ (M ×ˢ (({x} : V) \ M))

instance wellOrderAdjoinTop.definable : ℒₛₑₜ-function₃[V] (wellOrderAdjoinTop (V := V)) := by
  unfold wellOrderAdjoinTop
  zdef

theorem kpair_mem_wellOrderAdjoinTop {R M x a b : V} :
    ⟨a, b⟩ₖ ∈ wellOrderAdjoinTop R M x ↔
      ⟨a, b⟩ₖ ∈ R ∨ (a ∈ M ∧ b = x ∧ x ∉ M) := by
  simp only [wellOrderAdjoinTop, mem_union_iff, kpair_mem_iff, mem_sdiff_iff, mem_singleton_iff]
  constructor
  · rintro (h | ⟨ha, rfl, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, rfl, hnot⟩
  · rintro (h | ⟨ha, rfl, hnot⟩)
    · exact Or.inl h
    · exact Or.inr ⟨ha, rfl, hnot⟩

theorem wellOrderAdjoinTop_isWellOrderOn {R M x : V} (hR : IsWellOrderOn R M) :
    IsWellOrderOn (wellOrderAdjoinTop R M x) (M ∪ ({x} : V)) := by
  by_cases hx : x ∈ M
  · have hEqM : M ∪ ({x} : V) = M := by
      apply mem_ext; intro z
      simp only [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hz ↦ hz ▸ hx), Or.inl⟩
    have hEqR : wellOrderAdjoinTop R M x = R := by
      apply mem_ext; intro p
      simp only [wellOrderAdjoinTop, mem_union_iff, mem_prod_iff, mem_sdiff_iff, mem_singleton_iff]
      constructor
      · rintro (hp | ⟨_, _, _, ⟨rfl, hnot⟩, _⟩)
        · exact hp
        · exact False.elim (hnot hx)
      · exact Or.inl
    rw [hEqM, hEqR]
    exact hR
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hp
      rcases mem_union_iff.mp hp with hpR | hpTop
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (hR.1.subset_prod p hpR)
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl ha), mem_union_iff.mpr (Or.inl hb)⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hpTop
        have hbx : b = x := mem_singleton_iff.mp (mem_sdiff_iff.mp hb).1
        exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl ha),
          mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr hbx))⟩
    · intro a ha haa
      rcases kpair_mem_wellOrderAdjoinTop.mp haa with hRaa | ⟨haM, rfl, hnot⟩
      · exact hR.1.irrefl (kpair_mem_iff.mp (hR.1.subset_prod _ hRaa)).1 hRaa
      · exact hnot haM
    · intro a _ b _ c _ hab hbc
      rcases kpair_mem_wellOrderAdjoinTop.mp hab with hRab | ⟨haM, rfl, _⟩
      · rcases kpair_mem_wellOrderAdjoinTop.mp hbc with hRbc | ⟨_, rfl, hnot⟩
        · have haM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).1
          have hbM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).2
          have hcM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRbc)).2
          exact kpair_mem_wellOrderAdjoinTop.mpr (Or.inl (hR.1.trans haM hbM hcM hRab hRbc))
        · have haM := (kpair_mem_iff.mp (hR.1.subset_prod _ hRab)).1
          exact kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨haM, rfl, hnot⟩)
      · rcases kpair_mem_wellOrderAdjoinTop.mp hbc with hRbc | ⟨hxM, _, _⟩
        · exact False.elim (hx (kpair_mem_iff.mp (hR.1.subset_prod _ hRbc)).1)
        · exact False.elim (hx hxM)
    · intro a ha b hb
      rcases mem_union_iff.mp ha with haM | haX <;>
        rcases mem_union_iff.mp hb with hbM | hbX
      · rcases hR.1.trichotomy haM hbM with h | rfl | h
        · exact Or.inl (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl h))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl h)))
      · rw [mem_singleton_iff.mp hbX]
        exact Or.inl (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨haM, rfl, hx⟩))
      · rw [mem_singleton_iff.mp haX]
        exact Or.inr (Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨hbM, rfl, hx⟩)))
      · rw [mem_singleton_iff.mp haX, mem_singleton_iff.mp hbX]
        exact Or.inr (Or.inl rfl)
    · intro S hSMx hSNe
      by_cases hInter : S ∩ M = ∅
      · refine ⟨x, ?_, ?_⟩
        · obtain ⟨s, hs⟩ := hSNe.nonempty
          rcases mem_union_iff.mp (hSMx s hs) with hsM | hsX
          · exact False.elim (not_mem_empty (hInter ▸ mem_inter_iff.mpr ⟨hs, hsM⟩))
          · exact mem_singleton_iff.mp hsX ▸ hs
        · intro a ha
          rcases mem_union_iff.mp (hSMx a ha) with haM | haX
          · exact False.elim (not_mem_empty (hInter ▸ mem_inter_iff.mpr ⟨ha, haM⟩))
          · exact Or.inl (mem_singleton_iff.mp haX)
      · obtain ⟨m, hm, hLeast⟩ := hR.2 (S ∩ M) (fun _ h ↦ (mem_inter_iff.mp h).2)
          (ne_empty_iff_isNonempty.mp hInter)
        obtain ⟨hmS, hmM⟩ := mem_inter_iff.mp hm
        refine ⟨m, hmS, fun a ha ↦ ?_⟩
        rcases mem_union_iff.mp (hSMx a ha) with haM | haX
        · rcases hLeast a (mem_inter_iff.mpr ⟨ha, haM⟩) with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inl hlt))
        · rw [mem_singleton_iff.mp haX]
          exact Or.inr (kpair_mem_wellOrderAdjoinTop.mpr (Or.inr ⟨hmM, rfl, hx⟩))

theorem wellOrderAdjoinTop_endExtension {R M x : V} (hSub : R ⊆ M ×ˢ M) :
    IsOrderEndExtension R M (wellOrderAdjoinTop R M x) (M ∪ ({x} : V)) := by
  refine ⟨subset_union_left M _, subset_union_left R _, ?_, ?_⟩
  · intro a ha b hb
    rw [kpair_mem_wellOrderAdjoinTop]
    constructor
    · rintro (h | ⟨_, rfl, hnot⟩)
      · exact h
      · exact False.elim (hnot hb)
    · exact Or.inl
  · intro a _ b _ hba
    rcases kpair_mem_wellOrderAdjoinTop.mp hba with hRba | ⟨hbM, _, _⟩
    · exact (kpair_mem_iff.mp (hSub _ hRba)).1
    · exact hbM

end AdjoinTop

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Canonical successor well-order on `Def_A(M)`, obtained by adjoining `A ∩ M` on top
of `(M, R)`, applying `godelDefinablePowerSetOrder` on `M ∪ {A ∩ M}`, and restricting
to `Def_A(M) ⊆ Def(M ∪ {A ∩ M})`. -/
noncomputable def relativeGodelDefOrder (A R M : V) : V :=
  godelDefinablePowerSetOrder (wellOrderAdjoinTop R M (A ∩ M)) (M ∪ ({A ∩ M} : V)) ∩
    (transitiveRelativeDefinablePowerSet A M ×ˢ transitiveRelativeDefinablePowerSet A M)

instance relativeGodelDefOrder_fixed_definable (A : V) :
    ℒₛₑₜ-function₂[V] (relativeGodelDefOrder A) := by
  unfold relativeGodelDefOrder
  zdef

theorem relativeGodelDefOrder_isWellOrderOn {A R M : V}
    (hM : IsTransitive M) (hR : IsWellOrderOn R M) :
    IsWellOrderOn (relativeGodelDefOrder A R M) (transitiveRelativeDefinablePowerSet A M) := by
  have hN := adjoinInter_isTransitive (A := A) hM
  have hWO := godelDefinablePowerSetOrder_isWellOrderOn hN (wellOrderAdjoinTop_isWellOrderOn hR)
  rw [transitiveDefinablePowerSet_of_transitive hN] at hWO
  unfold relativeGodelDefOrder
  rw [transitiveRelativeDefinablePowerSet_of_transitive hM]
  exact hWO.restrictTo (fun B hB ↦ (mem_relativeDefinablePowerSet.mp hB).1)

theorem relativeGodelDefOrder_endExtension {A R M : V}
    (hM : IsTransitive M) (hR : IsWellOrderOn R M) :
    IsOrderEndExtension R M (relativeGodelDefOrder A R M)
      (transitiveRelativeDefinablePowerSet A M) := by
  have hN := adjoinInter_isTransitive (A := A) hM
  have hTop := wellOrderAdjoinTop_isWellOrderOn (x := A ∩ M) hR
  have hEnd1 := wellOrderAdjoinTop_endExtension (x := A ∩ M) hR.1.subset_prod
  have hEnd2 := godelDefinablePowerSetOrder_endExtension hN hTop
  rw [transitiveDefinablePowerSet_of_transitive hN] at hEnd2
  have hEnd := hEnd1.trans hEnd2
  unfold relativeGodelDefOrder
  rw [transitiveRelativeDefinablePowerSet_of_transitive hM]
  exact hEnd.restrict_target hR.1.subset_prod hM.subset_relativeDefinablePowerSet
    (fun B hB ↦ (mem_relativeDefinablePowerSet.mp hB).1)

/-! ### Simultaneous Transfinite Recursion for Stage Well-Orders of `L[A]` -/

noncomputable def relativeConstructibleOrderingSuccessor (A p : V) : V :=
  ⟨transitiveRelativeDefinablePowerSet A (kpair.π₁ p),
    relativeGodelDefOrder A (kpair.π₂ p) (kpair.π₁ p)⟩ₖ

instance relativeConstructibleOrderingSuccessor.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingSuccessor A) := by
  unfold relativeConstructibleOrderingSuccessor
  zdef

noncomputable def relativeConstructibleOrderingLimit (F : V) : V :=
  ⟨wellOrderFamilyCarrier F, wellOrderFamilyRelation F⟩ₖ

instance relativeConstructibleOrderingLimit.definable :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingLimit (V := V)) := by
  unfold relativeConstructibleOrderingLimit
  zdef

noncomputable def relativeConstructibleOrderingStep (A r : V) : V :=
  generalSuccLimitStep ⟨∅, ∅⟩ₖ
    (relativeConstructibleOrderingSuccessor A) relativeConstructibleOrderingLimit r

instance relativeConstructibleOrderingStep.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingStep A) :=
  generalSuccLimitStep.definable _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable

noncomputable def relativeConstructibleOrderingState (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (relativeConstructibleOrderingStep A) α

instance relativeConstructibleOrderingState.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleOrderingState A) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (relativeConstructibleOrderingStep.definable A)

/-- The canonical well-order `<_{L[A]}` restricted to the stage `L_α[A]`. -/
noncomputable def relativeConstructibleWellOrder (A α : V) : V :=
  kpair.π₂ (relativeConstructibleOrderingState A α)

instance relativeConstructibleWellOrder.definable (A : V) :
    ℒₛₑₜ-function₁[V] (relativeConstructibleWellOrder A) := by
  unfold relativeConstructibleWellOrder
  zdef

noncomputable def relativeConstructibleOrderingHistory (A α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFnReplacementGraph
    (relativeConstructibleOrderingStep A)
    (relativeConstructibleOrderingStep.definable A) α

@[simp] theorem relativeConstructibleOrderingState_zero (A : V) :
    relativeConstructibleOrderingState A (0 : V) = ⟨∅, ∅⟩ₖ :=
  generalSuccLimitValue_zero _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable

theorem relativeConstructibleOrderingState_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleOrderingState A (succ α) =
      relativeConstructibleOrderingSuccessor A (relativeConstructibleOrderingState A α) :=
  generalSuccLimitValue_succ _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable hα

theorem relativeConstructibleOrderingState_limit (A : V) {α : V} (hα : IsLimitOrdinal α) :
    relativeConstructibleOrderingState A α =
      relativeConstructibleOrderingLimit (range (relativeConstructibleOrderingHistory A α)) :=
  generalSuccLimitValue_limit _ _ _
    (relativeConstructibleOrderingSuccessor.definable A)
    relativeConstructibleOrderingLimit.definable hα

theorem mem_range_relativeConstructibleOrderingHistory (A : V) {α p : V} :
    p ∈ range (relativeConstructibleOrderingHistory A α) ↔
      ∃ β ∈ α, p = relativeConstructibleOrderingState A β := by
  unfold relativeConstructibleOrderingHistory relativeConstructibleOrderingState
  exact mem_range_transfiniteRecursionValueFnReplacementGraph
    (relativeConstructibleOrderingStep A)
    (relativeConstructibleOrderingStep.definable A) α p

theorem relativeConstructibleOrderingState_eq_pair (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleOrderingState A α =
      ⟨relativeConstructibleHierarchy A α, relativeConstructibleWellOrder A α⟩ₖ := by
  have hAll : ∀ α : Ordinal V, relativeConstructibleOrderingState A α.val =
      ⟨relativeConstructibleHierarchy A α.val, relativeConstructibleWellOrder A α.val⟩ₖ := by
    apply transfinite_induction (P := fun α ↦ relativeConstructibleOrderingState A α =
      ⟨relativeConstructibleHierarchy A α, relativeConstructibleWellOrder A α⟩ₖ) (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · simp [hz, relativeConstructibleWellOrder]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hb
      have hp := ih ⟨β, ho⟩ (Ordinal.lt_def.mpr hb)
      have hv : relativeConstructibleOrderingState A (succ β) =
          ⟨relativeConstructibleHierarchy A (succ β),
            relativeGodelDefOrder A (relativeConstructibleWellOrder A β)
              (relativeConstructibleHierarchy A β)⟩ₖ := by
        rw [relativeConstructibleOrderingState_succ A ho, hp]
        simp only [relativeConstructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair,
          relativeConstructibleHierarchy_succ A ho,
          transitiveRelativeDefinablePowerSet_of_transitive
            (relativeConstructibleHierarchy_isTransitive A ho)]
      rw [he, hv]
      simp only [relativeConstructibleWellOrder, hv, kpair.π₂_kpair]
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      have hc : wellOrderFamilyCarrier (range (relativeConstructibleOrderingHistory A α.val)) =
          relativeConstructibleHierarchy A α.val := by
        apply mem_ext
        intro x
        rw [mem_wellOrderFamilyCarrier, mem_relativeConstructibleHierarchy_limit A hl]
        constructor
        · rintro ⟨X, R, hXR, hx⟩
          obtain ⟨β, hb, he⟩ := (mem_range_relativeConstructibleOrderingHistory A).mp hXR
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          have heX := (kpair_inj (he.trans hp)).1
          exact ⟨β, hb, heX ▸ hx⟩
        · rintro ⟨β, hb, hx⟩
          have hp := ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)
          exact ⟨_, _, (mem_range_relativeConstructibleOrderingHistory A).mpr ⟨β, hb, hp.symm⟩, hx⟩
      rw [relativeConstructibleOrderingState_limit A hl]
      simp only [relativeConstructibleOrderingLimit, relativeConstructibleWellOrder,
        relativeConstructibleOrderingState_limit A hl, kpair.π₂_kpair, hc]
  exact hAll ⟨α, hα⟩

theorem relativeConstructibleWellOrder_zero (A : V) :
    relativeConstructibleWellOrder A (0 : V) = ∅ := by
  simp [relativeConstructibleWellOrder]

theorem relativeConstructibleWellOrder_succ (A : V) {α : V} (hα : IsOrdinal α) :
    relativeConstructibleWellOrder A (succ α) =
      relativeGodelDefOrder A (relativeConstructibleWellOrder A α)
        (relativeConstructibleHierarchy A α) := by
  unfold relativeConstructibleWellOrder
  rw [relativeConstructibleOrderingState_succ A hα,
    relativeConstructibleOrderingState_eq_pair A hα]
  simp only [relativeConstructibleOrderingSuccessor, kpair.π₁_kpair, kpair.π₂_kpair]

theorem relativeConstructibleWellOrder_limit (A : V) {α : V} (hα : IsLimitOrdinal α) :
    relativeConstructibleWellOrder A α =
      wellOrderFamilyRelation (range (relativeConstructibleOrderingHistory A α)) := by
  unfold relativeConstructibleWellOrder
  rw [relativeConstructibleOrderingState_limit A hα]
  simp only [relativeConstructibleOrderingLimit, kpair.π₂_kpair]

theorem kpair_mem_range_relativeConstructibleOrderingHistory (A : V) {α X R : V}
    (hα : IsOrdinal α) :
    ⟨X, R⟩ₖ ∈ range (relativeConstructibleOrderingHistory A α) ↔
      ∃ β ∈ α, X = relativeConstructibleHierarchy A β ∧
        R = relativeConstructibleWellOrder A β := by
  rw [mem_range_relativeConstructibleOrderingHistory]
  constructor
  · rintro ⟨β, hb, he⟩
    exact ⟨β, hb,
      kpair_inj (he.trans (relativeConstructibleOrderingState_eq_pair A (hα.of_mem hb)))⟩
  · rintro ⟨β, hb, rfl, rfl⟩
    exact ⟨β, hb, (relativeConstructibleOrderingState_eq_pair A (hα.of_mem hb)).symm⟩

theorem relativeConstructibleOrderingHistory_limit_carrier (A : V) {α : V}
    (hα : IsLimitOrdinal α) :
    wellOrderFamilyCarrier (range (relativeConstructibleOrderingHistory A α)) =
      relativeConstructibleHierarchy A α := by
  have hp := relativeConstructibleOrderingState_eq_pair A hα.1
  rw [relativeConstructibleOrderingState_limit A hα] at hp
  exact (kpair_inj hp).1

/-- Every stage `L_α[A]` is canonically well-ordered by `relativeConstructibleWellOrder A α`,
with each earlier stage forming an initial segment (proved in pure `ZF`). -/
theorem relativeConstructibleWellOrder_spec (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) ∧
      ∀ β ∈ α, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) := by
  have hAll : ∀ α : Ordinal V,
      IsWellOrderOn (relativeConstructibleWellOrder A α.val)
        (relativeConstructibleHierarchy A α.val) ∧
      ∀ β ∈ α.val, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α.val) (relativeConstructibleHierarchy A α.val) := by
    apply transfinite_induction (P := fun α ↦
      IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) ∧
      ∀ β ∈ α, IsOrderEndExtension
        (relativeConstructibleWellOrder A β) (relativeConstructibleHierarchy A β)
        (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α))
      (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleWellOrder_zero, relativeConstructibleHierarchy_zero]
      exact ⟨empty_isWellOrderOn, fun _ h ↦ (not_mem_empty h).elim⟩
    by_cases hs : ∃ γ, α.val = succ γ
    · obtain ⟨γ, he⟩ := hs
      have hg : γ ∈ α.val := by rw [he]; simp
      have ho := α.ordinal.of_mem hg
      have hPrev := ih ⟨γ, ho⟩ (Ordinal.lt_def.mpr hg)
      have ht := relativeConstructibleHierarchy_isTransitive A ho
      have hWO := relativeGodelDefOrder_isWellOrderOn (A := A) ht hPrev.1
      have hEnd := relativeGodelDefOrder_endExtension (A := A) ht hPrev.1
      rw [transitiveRelativeDefinablePowerSet_of_transitive ht,
        ← relativeConstructibleWellOrder_succ A ho,
        ← relativeConstructibleHierarchy_succ A ho] at hWO hEnd
      rw [he]
      refine ⟨hWO, ?_⟩
      intro β hb
      rcases mem_succ_iff.mp hb with rfl | hb
      · exact hEnd
      · exact (hPrev.2 β hb).trans hEnd
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      let F := range (relativeConstructibleOrderingHistory A α.val)
      have hWO : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → IsWellOrderOn R X := by
        intro X R h
        obtain ⟨β, hb, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp h
        exact (ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).1
      have hDir : ∀ X R : V, ⟨X, R⟩ₖ ∈ F → ∀ Y S : V, ⟨Y, S⟩ₖ ∈ F →
          ∃ Z T : V, ⟨Z, T⟩ₖ ∈ F ∧ IsOrderEndExtension R X T Z ∧
            IsOrderEndExtension S Y T Z := by
        intro X R h Y S k
        obtain ⟨β, hb, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp h
        obtain ⟨γ, hg, rfl, rfl⟩ :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mp k
        let := α.ordinal.of_mem hb
        let := α.ordinal.of_mem hg
        rcases IsOrdinal.mem_trichotomy (α := β) (β := γ) with hbg | rfl | hgb
        · exact ⟨_, _, k, (ih ⟨γ, inferInstance⟩ (Ordinal.lt_def.mpr hg)).2 β hbg,
            IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _, IsOrderEndExtension.refl _ _⟩
        · exact ⟨_, _, h, IsOrderEndExtension.refl _ _,
            (ih ⟨β, inferInstance⟩ (Ordinal.lt_def.mpr hb)).2 γ hgb⟩
      have hC : wellOrderFamilyCarrier F = relativeConstructibleHierarchy A α.val :=
        relativeConstructibleOrderingHistory_limit_carrier A hl
      have hR : wellOrderFamilyRelation F = relativeConstructibleWellOrder A α.val :=
        (relativeConstructibleWellOrder_limit A hl).symm
      refine ⟨?_, ?_⟩
      · simpa only [hC, hR] using wellOrderFamily_isWellOrderOn hWO hDir
      · intro β hb
        have hm : ⟨relativeConstructibleHierarchy A β,
            relativeConstructibleWellOrder A β⟩ₖ ∈ F :=
          (kpair_mem_range_relativeConstructibleOrderingHistory A α.ordinal).mpr
            ⟨β, hb, rfl, rfl⟩
        simpa only [hC, hR] using wellOrderFamily_endExtension hWO hDir hm
  exact hAll ⟨α, hα⟩

theorem relativeConstructibleWellOrder_isWellOrderOn (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderOn (relativeConstructibleWellOrder A α) (relativeConstructibleHierarchy A α) :=
  (relativeConstructibleWellOrder_spec A hα).1

theorem relativeConstructibleHierarchy_isWellOrderable (A : V) {α : V} (hα : IsOrdinal α) :
    IsWellOrderable (relativeConstructibleHierarchy A α) :=
  ⟨relativeConstructibleWellOrder A α, relativeConstructibleWellOrder_isWellOrderOn A hα⟩

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleSelfModel -/

namespace FFL.FirstOrder.SetTheory
section

universe v
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section TransitiveZFModels
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ordinal-guarded relative constructible hierarchy graph `Y = L_α[B]` is absolute
between a ZF model and any transitive ZF submodel `U`. -/
theorem relativeConstructibleHierarchy_graph_absolute
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (e : Fin 3 → U) :
    (IsOrdinal (e 2) ∧ e 0 = relativeConstructibleHierarchy (e 1) (e 2)) ↔
      (IsOrdinal (e 2).val ∧ (e 0).val = relativeConstructibleHierarchy (e 1).val (e 2).val) := by
  have hAbs := relativeConstructibleHierarchyFormula_deltaOne.1.delta_one_absolute hU
    relativeConstructibleHierarchyFormula_deltaOne.2 e (Empty.elim : Empty → U)
  exact (eval_relativeConstructibleHierarchyFormula e Empty.elim).symm.trans
    (hAbs.trans (eval_relativeConstructibleHierarchyFormula _ _))

/-- At every parameter `B ∈ U` and ordinal `α ∈ U`, `U` computes the exact same stage
`L_α[B]` as the ambient universe. -/
theorem relativeConstructibleHierarchy_values_agree
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (B α : U) (hα : IsOrdinal α.val) :
    (relativeConstructibleHierarchy B α).val = relativeConstructibleHierarchy B.val α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  exact ((relativeConstructibleHierarchy_graph_absolute hU
    ![relativeConstructibleHierarchy B α, B, α]).mp ⟨hαSmall, rfl⟩).2

/-- **Inner-model minimality of `L[A]`**: for any transitive inner model `U` of `ZF`
containing all ordinals such that `A ∩ U ∈ U` (witnessed by `B ∈ U`), every element of
`L[A]` belongs to `U`. -/
theorem relativeConstructible_subset_innerModel
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hOrd : ∀ α : V, IsOrdinal α → α ∈ U)
    {A B : V} (hBU : B ∈ U) (hTrace : ∀ x : V, x ∈ B ↔ x ∈ A ∧ x ∈ U) :
    ∀ x : V, IsRelativeConstructible A x → x ∈ U := by
  have hStageMem (α : V) (hα : IsOrdinal α) :
      relativeConstructibleHierarchy B α ∈ U := by
    let BU : U := ⟨B, hBU⟩
    let αU : U := ⟨α, hOrd α hα⟩
    have hEq := relativeConstructibleHierarchy_values_agree hU BU αU hα
    exact hEq ▸ (relativeConstructibleHierarchy BU αU).property
  have hStageEq : ∀ α : Ordinal V,
      relativeConstructibleHierarchy A α.val = relativeConstructibleHierarchy B α.val := by
    apply transfinite_induction
      (P := fun α ↦ relativeConstructibleHierarchy A α = relativeConstructibleHierarchy B α)
      (by zdef)
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, relativeConstructibleHierarchy_zero, relativeConstructibleHierarchy_zero]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hβα : β ∈ α.val := by rw [he]; simp
      have hβ := α.ordinal.of_mem hβα
      have hPrev := ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hβα)
      rw [he, relativeConstructibleHierarchy_succ A hβ,
        relativeConstructibleHierarchy_succ B hβ, hPrev]
      apply relativeDefinablePowerSet_congr
      have hStageU : relativeConstructibleHierarchy B β ∈ U := hStageMem β hβ
      apply mem_ext
      intro x
      simp only [mem_inter_iff]
      exact ⟨fun ⟨hxA, hxL⟩ ↦ ⟨(hTrace x).mpr ⟨hxA, hU _ hStageU x hxL⟩, hxL⟩,
        fun ⟨hxB, hxL⟩ ↦ ⟨((hTrace x).mp hxB).1, hxL⟩⟩
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := (α.ordinal).of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      apply mem_ext
      intro x
      rw [mem_relativeConstructibleHierarchy_limit A hl,
        mem_relativeConstructibleHierarchy_limit B hl]
      constructor
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα) ▸ hxβ⟩
      · rintro ⟨β, hβα, hxβ⟩
        exact ⟨β, hβα, (ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)).symm ▸ hxβ⟩
  intro x ⟨α, hα, hx⟩
  rw [hStageEq ⟨α, hα⟩] at hx
  exact hU _ (hStageMem α hα) x hx

end TransitiveZFModels

/-- The first-order sentence asserting `∃ B, V = L[B]`. -/
def axiomOfRelativeConstructibility : Sentence ℒₛₑₜ :=
  ∃¹ ∀¹ isRelativeConstructibleFormula

theorem eval_axiomOfRelativeConstructibility :
    (V↓[ℒₛₑₜ] ⊧ axiomOfRelativeConstructibility) ↔ ∃ B : V, ∀ x : V,
      IsRelativeConstructible B x := by
  simp only [models_iff, axiomOfRelativeConstructibility, Semiformula.eval_ex,
    Semiformula.eval_all, eval_isRelativeConstructibleFormula,
    Matrix.cons_val_zero, Matrix.cons_val_one]

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF
local instance (A : V) : Nonempty (relativeConstructibleClass A) := relativeConstructibleNonempty A
local instance (A : V) : (relativeConstructibleClass A)↓[ℒₛₑₜ] ⊧* 𝗭 :=
  relativeConstructible_modelsZermelo A
local instance (A : V) : (relativeConstructibleClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  relativeConstructible_modelsZF A

/-- Every constructible set lies in `L[A]` (`L ⊆ L[A]`). -/
theorem isRelativeConstructible_of_isConstructible (A : V) {x : V} (hx : IsConstructible x) :
    IsRelativeConstructible A x := by
  obtain ⟨α, hα, hxα⟩ := hx
  let αL : RelativeConstructible V A := ⟨α, isRelativeConstructible_of_isOrdinal A hα⟩
  have hAgree := constructibleHierarchy_values_agree (U := relativeConstructibleClass A)
    (relativeConstructibleClass_isTransitive A) αL hα
  have hxIn : x ∈ (constructibleHierarchy αL).val := hAgree.symm ▸ hxα
  exact relativeConstructibleClass_isTransitive A _ (constructibleHierarchy αL).property x hxIn

/-- Global `L[A]` computes the same hierarchy `L_α[B]` for every parameter `B ∈ L[A]`
and every ordinal `α ∈ L[A]`. -/
theorem relativeConstructibleHierarchy_in_relativeConstructible (A : V)
    (B α : RelativeConstructible V A) (hα : IsOrdinal α.val) :
    (relativeConstructibleHierarchy B α).val = relativeConstructibleHierarchy B.val α.val :=
  relativeConstructibleHierarchy_values_agree (U := relativeConstructibleClass A)
    (relativeConstructibleClass_isTransitive A) B α hα

/-- The trace `A ∩ L[A]` as an element of the model `RelativeConstructible V A`. -/
noncomputable def relativeConstructibleTraceElem (A : V) : RelativeConstructible V A :=
  ⟨relativeConstructibleTrace A, isRelativeConstructible_trace A⟩

/-- Inside `L[A]`, every set belongs to `L[A ∩ L[A]]`. -/
theorem relativeConstructible_isInternallyRelativeConstructible (A : V)
    (x : RelativeConstructible V A) :
    IsRelativeConstructible (relativeConstructibleTraceElem A) x := by
  obtain ⟨α, hα, hx⟩ := x.property
  let αL : RelativeConstructible V A := ⟨α, isRelativeConstructible_of_isOrdinal A hα⟩
  refine ⟨αL, (isOrdinal_subtype_iff (U := relativeConstructibleClass A)
    (fun a ha b hb ↦ relativeConstructibleClass_isTransitive A a ha b hb) αL).mpr hα, ?_⟩
  change x.val ∈ (relativeConstructibleHierarchy (relativeConstructibleTraceElem A) αL).val
  rw [relativeConstructibleHierarchy_in_relativeConstructible A
    (relativeConstructibleTraceElem A) αL hα]
  change x.val ∈ relativeConstructibleHierarchy (relativeConstructibleTrace A) α
  rwa [← relativeConstructibleHierarchy_trace_eq A hα]

/-- `L[A]` satisfies the first-order sentence `∃ B, V = L[B]`. -/
theorem relativeConstructible_modelsAxiomOfRelativeConstructibility (A : V) :
    (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧ axiomOfRelativeConstructibility :=
  eval_axiomOfRelativeConstructibility.mpr
    ⟨relativeConstructibleTraceElem A, relativeConstructible_isInternallyRelativeConstructible A⟩

end RelativeConstructibleModel

end
end FFL.FirstOrder.SetTheory

/-! ### RelativeConstructibleChoice -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If every set in a `ZF` universe belongs to `L[A]`, then every set is well-orderable
(since every set is a subset of some stage `L_α[A]`, which carries a canonical well-order). -/
theorem hasWellOrdering_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : HasWellOrdering V := by
  intro X
  obtain ⟨α, hα, hX⟩ := hVLA X
  apply (relativeConstructibleHierarchy_isWellOrderable A hα).of_subset
  intro x hx
  exact (relativeConstructibleHierarchy_isTransitive A hα).transitive X hX x hx

/-- `V = L[A]` implies the Axiom of Choice in `ZF`. -/
theorem hasChoice_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : HasChoice V :=
  (hasWellOrdering_of_relativeConstructible hVLA).hasChoice

theorem modelsZFC_of_relativeConstructible {A : V}
    (hVLA : ∀ X : V, IsRelativeConstructible A X) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  Semantics.ModelsSet.union_iff.mpr ⟨inferInstance,
    models_AC_iff.mpr (hasChoice_of_relativeConstructible hVLA)⟩

section RelativeConstructibleModel
attribute [local instance] relativeConstructible_modelsZermelo relativeConstructible_modelsZF

/-- Inside `L[A]`, every set is well-orderable (witnessed by `V = L[A ∩ L[A]]` inside `L[A]`). -/
theorem relativeConstructible_hasWellOrdering (A : V) :
    HasWellOrdering (RelativeConstructible V A) :=
  hasWellOrdering_of_relativeConstructible
    (relativeConstructible_isInternallyRelativeConstructible A)

/-- Inside `L[A]`, the Axiom of Choice holds. -/
theorem relativeConstructible_hasChoice (A : V) :
    HasChoice (RelativeConstructible V A) :=
  (relativeConstructible_hasWellOrdering A).hasChoice

/-- **`L[A] ⊧ ZFC`**: for any set `A` in any model of `ZF`, the relative constructible
universe `L[A]` satisfies full `ZFC`. -/
theorem relativeConstructible_modelsZFC (A : V) :
    (RelativeConstructible V A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  Semantics.ModelsSet.union_iff.mpr
    ⟨relativeConstructible_modelsZF A, models_AC_iff.mpr (relativeConstructible_hasChoice A)⟩

end RelativeConstructibleModel

end
end FFL.FirstOrder.SetTheory
