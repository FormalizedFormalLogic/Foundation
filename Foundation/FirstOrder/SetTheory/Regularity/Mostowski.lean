module

public import Foundation.FirstOrder.SetTheory.Regularity.Recursion

/-!
# Well-founded class relations, class recursion, and the Mostowski collapse

This file develops internal well-founded class theory in `ZF` and proves the Mostowski collapse
theorem for definable classes:
- Set-like and well-founded class relations (`IsSetLikeClassRelation`,
  `IsWellFoundedClassRelation`), predecessor closures (`relationClosure`), and class induction
  (`classRelation_induction`),
- Well-founded class recursion (`classRecursion`, `classRecursion_eq`,
  `exists_classRecursion_on_class`) and relation rank (`classRank`),
- Extensional class relations (`IsExtensionalClassRelation`) and rigidity of transitive classes
  (`transitiveClass_rigidity`),
- The transitive collapse (`transitiveCollapse`) and the Mostowski collapse theorem
  (`mostowskiCollapse`, `classMembershipIso_unique`,
  `transitiveCollapse_eq_self_on_transitive_subclass`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 6]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Well-founded and extensional class relations -/

section ClassRelationBasic

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The predecessor class of `x` under `R`, restricted to `C`. -/
def relationExtension (C : V → Prop) (R : V → V → Prop) (x y : V) : Prop :=
  C y ∧ R y x

instance relationExtension.definable (C : V → Prop) (R : V → V → Prop)
    [hC : ℒₛₑₜ-predicate[V] C] [hR : ℒₛₑₜ-relation[V] R] (x : V) :
    ℒₛₑₜ-predicate[V] (relationExtension C R x) := by
  unfold relationExtension
  zdef

/-- A class relation `R` on `C` is set-like if every `x` in `C` has a set of `C`-predecessors. -/
def IsSetLikeClassRelation (C : V → Prop) (R : V → V → Prop) : Prop :=
  ∀ x : V, C x → ∃ E : V, ∀ y : V, y ∈ E ↔ relationExtension C R x y

/-- Internal well-foundedness of a class relation: set-like predecessors and minimality on every
nonempty internal subset of `C`. -/
structure IsWellFoundedClassRelation (C : V → Prop) (R : V → V → Prop) : Prop where
  setLike : IsSetLikeClassRelation C R
  minimal : ∀ A : V, (∀ x ∈ A, C x) → (∃ x : V, x ∈ A) →
    ∃ x ∈ A, ∀ y ∈ A, ¬ R y x

theorem isSetLikeClassRelation_of_set (A : V) (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R) :
    IsSetLikeClassRelation (fun x ↦ x ∈ A) R :=
  fun x _ ↦ ⟨{y ∈ A ; R y x}, fun _ ↦ mem_sep_iff⟩

/-- Separation supplies the predecessor set for `∈` on any definable class `C`. -/
theorem membership_isWellFoundedClassRelation (C : V → Prop) (hC : ℒₛₑₜ-predicate[V] C) :
    IsWellFoundedClassRelation C (fun y x ↦ y ∈ x) where
  setLike x _ := ⟨{y ∈ x ; C y}, fun y ↦ by simp only [mem_sep_iff, relationExtension, and_comm]⟩
  minimal A _ hA := by
    have : IsNonempty A := ⟨hA⟩
    exact foundation A

theorem IsWellFoundedClassRelation.irrefl {C : V → Prop} {R : V → V → Prop}
    (hWF : IsWellFoundedClassRelation C R) {x : V} (hx : C x) : ¬ R x x := by
  obtain ⟨y, hy, hMin⟩ := hWF.minimal ({x} : V)
    (fun y hy ↦ by
      have hyx : y = x := by simpa using hy
      exact hyx.symm ▸ hx) ⟨x, by simp⟩
  have hyx : y = x := by simpa using hy
  rw [hyx] at hMin
  exact hMin x (by simp)

theorem exists_relationExtensionSet (C : V → Prop) (R : V → V → Prop)
    (hSmall : IsSetLikeClassRelation C R) (x : V) :
    ∃ E : V, ∀ y : V, y ∈ E ↔ C x ∧ relationExtension C R x y := by
  classical
  by_cases hx : C x
  · obtain ⟨E, hE⟩ := hSmall x hx
    exact ⟨E, fun y ↦ by simpa [hx] using hE y⟩
  · exact ⟨∅, fun y ↦ by simp [hx]⟩

/-- The predecessor set of `x` in `(C, R)`, extended by `∅` off `C`. -/
noncomputable def relationExtensionSet (C : V → Prop) (R : V → V → Prop)
    (hSmall : IsSetLikeClassRelation C R) (x : V) : V :=
  Classical.choose (exists_relationExtensionSet C R hSmall x)

lemma mem_relationExtensionSet (C : V → Prop) (R : V → V → Prop)
    (hSmall : IsSetLikeClassRelation C R) (x y : V) :
    y ∈ relationExtensionSet C R hSmall x ↔ C x ∧ C y ∧ R y x :=
  Classical.choose_spec (exists_relationExtensionSet C R hSmall x) y

instance relationExtensionSet.definable (C : V → Prop) (R : V → V → Prop)
    [hC : ℒₛₑₜ-predicate[V] C] [hR : ℒₛₑₜ-relation[V] R]
    (hSmall : IsSetLikeClassRelation C R) :
    ℒₛₑₜ-function₁[V] (relationExtensionSet C R hSmall) := by
  have hd : ℒₛₑₜ-relation[V] (fun E x : V ↦ ∀ y : V, y ∈ E ↔ C x ∧ C y ∧ R y x) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = relationExtensionSet C R hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationExtensionSet]

/-- Points of `C` are determined by their `R`-predecessors in `C`. -/
def IsExtensionalClassRelation (C : V → Prop) (R : V → V → Prop) : Prop :=
  ∀ x : V, C x → ∀ y : V, C y → (∀ z : V, C z → (R z x ↔ R z y)) → x = y

/-- Extensionality of membership restricted to a class `C`. -/
def IsExtensionalClass (C : V → Prop) : Prop :=
  IsExtensionalClassRelation C (fun z x ↦ z ∈ x)

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem IsExtensionalClassRelation.eq_iff {C : V → Prop} {R : V → V → Prop}
    (hE : IsExtensionalClassRelation C R) {x y : V} (hx : C x) (hy : C y) :
    x = y ↔ ∀ z : V, C z → (R z x ↔ R z y) :=
  ⟨fun h ↦ by subst y; simp, hE x hx y hy⟩

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
theorem IsExtensionalClassRelation.extension_eq_iff {C : V → Prop} {R : V → V → Prop}
    (hE : IsExtensionalClassRelation C R) {x y : V} (hx : C x) (hy : C y) :
    relationExtension C R x = relationExtension C R y ↔ x = y := by
  refine ⟨fun he ↦ hE x hx y hy fun z hz ↦ ?_, fun h ↦ by subst y; rfl⟩
  have h := congrFun he z
  change (C z ∧ R z x) = (C z ∧ R z y) at h
  simpa only [hz, true_and] using Iff.of_eq h

theorem IsTransitiveClass.isExtensional {C : V → Prop} (hT : IsTransitiveClass C) :
    IsExtensionalClass C := by
  intro x hx y hy he
  ext z
  exact ⟨fun hz ↦ (he z (hT x hx z hz)).mp hz, fun hz ↦ (he z (hT y hy z hz)).mpr hz⟩

/-- A local class-recursion solution on a set-sized, predecessor-closed subset of `C`. -/
def IsClassRecursionGraph (C : V → Prop) (R : V → V → Prop)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ x ∈ domain f, C x ∧ relationExtensionSet C R hWF.setLike x ⊆ domain f) ∧
    ∀ x ∈ domain f, ⟨x, F x (f ↾ (relationExtensionSet C R hWF.setLike x))⟩ₖ ∈ f

theorem classRecursionGraph_insert (C : V → Prop) (R : V → V → Prop)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) {f x : V}
    (hf : IsClassRecursionGraph C R hWF F f) (hxC : C x)
    (hx : relationExtensionSet C R hWF.setLike x ⊆ domain f) (hn : x ∉ domain f) :
    IsClassRecursionGraph C R hWF F
      (insert ⟨x, F x (f ↾ (relationExtensionSet C R hWF.setLike x))⟩ₖ f) := by
  have : IsFunction f := hf.1
  have hnx : x ∉ relationExtensionSet C R hWF.setLike x := fun h ↦
    hWF.irrefl hxC ((mem_relationExtensionSet C R hWF.setLike x x).mp h).2.2
  refine ⟨IsFunction.insert f x _ hn, ?_, ?_⟩
  · rw [domain_insert]
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨hxC, fun z hz ↦ mem_insert.mpr (Or.inr (hx z hz))⟩
    · exact ⟨(hf.2.1 y hy).1, fun z hz ↦ mem_insert.mpr (Or.inr ((hf.2.1 y hy).2 z hz))⟩
  · intro y hy
    rw [domain_insert] at hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [restrict_insert_kpair_eq_restrict_of_not_mem hnx]
      simp
    · have hnxy : x ∉ relationExtensionSet C R hWF.setLike y := fun h ↦ hn ((hf.2.1 y hy).2 x h)
      rw [restrict_insert_kpair_eq_restrict_of_not_mem hnxy]
      exact mem_insert.mpr (Or.inr (hf.2.2 y hy))

end ClassRelationBasic

/-! ### Predecessor closure and well-founded class induction -/

section RelationClosure

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

section Closure

variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hSmall : IsSetLikeClassRelation C R)

/-- One step: union of the predecessor sets of all elements of `X`. -/
noncomputable def relationPredecessorUnion (X : V) : V :=
  ⋃ˢ repl (relationExtensionSet C R hSmall) (relationExtensionSet.definable C R hSmall) X

lemma mem_relationPredecessorUnion (X y : V) :
    y ∈ relationPredecessorUnion C R hC hR hSmall X ↔ ∃ x ∈ X, C x ∧ C y ∧ R y x := by
  simp only [relationPredecessorUnion, mem_sUnion_iff, repl_spec]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, (mem_relationExtensionSet C R hSmall x y).mp hy⟩,
    fun ⟨x, hx, hy⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, (mem_relationExtensionSet C R hSmall x y).mpr hy⟩⟩

instance relationPredecessorUnion.definable :
    ℒₛₑₜ-function₁[V] (relationPredecessorUnion C R hC hR hSmall) := by
  have hd : ℒₛₑₜ-relation[V] (fun U X : V ↦ ∀ y : V, y ∈ U ↔ ∃ x ∈ X, C x ∧ C y ∧ R y x) := by
    zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = relationPredecessorUnion C R hC hR hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationPredecessorUnion]

/-- A finite `ω`-sequence of length `n + 1` iterating `relationPredecessorUnion` from `X`. -/
def IsRelationClosureSeq (X n s : V) : Prop :=
  n ∈ (ω : V) ∧ IsFunction s ∧ domain s = succ n ∧ ⟨(0 : V), X⟩ₖ ∈ s ∧
    ∀ i ∈ n, ∀ z : V, ⟨i, z⟩ₖ ∈ s →
      ⟨succ i, relationPredecessorUnion C R hC hR hSmall z⟩ₖ ∈ s

instance IsRelationClosureSeq.definable :
    ℒₛₑₜ-relation₃[V] (IsRelationClosureSeq C R hC hR hSmall) := by
  have := relationPredecessorUnion.definable C R hC hR hSmall
  unfold IsRelationClosureSeq
  zdef

private lemma isRelationClosureSeq_zero (X : V) :
    IsRelationClosureSeq C R hC hR hSmall X 0 {⟨(0 : V), X⟩ₖ} :=
  ⟨zero_mem_ω, inferInstance,
    by ext x; simp [mem_domain_iff, zero_def, kpair_iff, succ],
    by simp, fun i hi ↦ by rw [zero_def] at hi; exact (not_mem_empty hi).elim⟩

private lemma isRelationClosureSeq_succ {X n s z : V}
    (hs : IsRelationClosureSeq C R hC hR hSmall X n s) (hz : ⟨n, z⟩ₖ ∈ s) :
    IsRelationClosureSeq C R hC hR hSmall X (succ n)
      (insert ⟨succ n, relationPredecessorUnion C R hC hR hSmall z⟩ₖ s) := by
  have : IsFunction s := hs.2.1
  refine ⟨ω_succ_closed hs.1, IsFunction.insert s _ _ (by simp [hs.2.2.1]),
    by simp [domain_insert, hs.2.2.1, succ], by simp [hs.2.2.2.1], ?_⟩
  intro i hi y hiy
  have hne : (⟨i, y⟩ₖ : V) ≠ ⟨succ n, relationPredecessorUnion C R hC hR hSmall z⟩ₖ :=
    fun h ↦ mem_irrefl (succ n) ((kpair_iff.mp h).1 ▸ hi)
  have hiys : ⟨i, y⟩ₖ ∈ s := (mem_insert.mp hiy).resolve_left hne
  rcases mem_succ_iff.mp hi with rfl | hin
  · rw [IsFunction.unique hiys hz]
    simp
  · exact mem_insert.mpr (Or.inr (hs.2.2.2.2 i hin y hiys))

private lemma exists_isRelationClosureSeq (X : V) {n : V} (hn : n ∈ (ω : V)) :
    ∃ s : V, IsRelationClosureSeq C R hC hR hSmall X n s := by
  have := IsRelationClosureSeq.definable C R hC hR hSmall
  revert n
  apply naturalNumber_induction (fun n ↦ ∃ s : V, IsRelationClosureSeq C R hC hR hSmall X n s)
    (by zdef)
  · exact ⟨_, isRelationClosureSeq_zero C R hC hR hSmall X⟩
  · intro n _ ⟨s, hs⟩
    obtain ⟨z, hz⟩ := mem_domain_iff.mp (hs.2.2.1.symm ▸ mem_succ_self n)
    exact ⟨_, isRelationClosureSeq_succ C R hC hR hSmall hs hz⟩

private lemma isRelationClosureSeq_unique {X n m s t i z w : V}
    (hs : IsRelationClosureSeq C R hC hR hSmall X n s)
    (ht : IsRelationClosureSeq C R hC hR hSmall X m t)
    (hi : i ∈ (ω : V)) (hz : ⟨i, z⟩ₖ ∈ s) (hw : ⟨i, w⟩ₖ ∈ t) : z = w := by
  have : IsFunction s := hs.2.1
  have : IsFunction t := ht.2.1
  have hmem {k u j v : V} (hu : IsRelationClosureSeq C R hC hR hSmall X k u)
      (hv : ⟨succ j, v⟩ₖ ∈ u) : j ∈ k := by
    have h₁ : succ j ∈ succ k := hu.2.2.1 ▸ mem_domain_of_kpair_mem hv
    rcases mem_succ_iff.mp h₁ with hEq | hlt
    · exact hEq ▸ mem_succ_self j
    · exact (IsTransitive.nat hu.1).transitive _ hlt _ (mem_succ_self j)
  suffices ∀ i ∈ (ω : V), ∀ z w : V, ⟨i, z⟩ₖ ∈ s → ⟨i, w⟩ₖ ∈ t → z = w from this i hi z w hz hw
  apply naturalNumber_induction (fun i ↦ ∀ z w : V, ⟨i, z⟩ₖ ∈ s → ⟨i, w⟩ₖ ∈ t → z = w) (by zdef)
  · intro z w hz hw
    exact (IsFunction.unique hz hs.2.2.2.1).trans (IsFunction.unique hw ht.2.2.2.1).symm
  · intro j _ ih z w hz hw
    have hjn := hmem hs hz
    have hjm := hmem ht hw
    obtain ⟨z', hz'⟩ := mem_domain_iff.mp (hs.2.2.1.symm ▸ mem_succ_iff.mpr (Or.inr hjn))
    obtain ⟨w', hw'⟩ := mem_domain_iff.mp (ht.2.2.1.symm ▸ mem_succ_iff.mpr (Or.inr hjm))
    have hEq := ih z' w' hz' hw'
    rw [IsFunction.unique hz (hs.2.2.2.2 j hjn z' hz'),
      IsFunction.unique hw (ht.2.2.2.2 j hjm w' hw'), hEq]

theorem existsUnique_relationClosureStage (X n : V) :
    ∃! z : V, (∃ s : V, IsRelationClosureSeq C R hC hR hSmall X n s ∧ ⟨n, z⟩ₖ ∈ s) ∨
      (n ∉ (ω : V) ∧ z = ∅) := by
  by_cases hn : n ∈ (ω : V)
  · obtain ⟨s, hs⟩ := exists_isRelationClosureSeq C R hC hR hSmall X hn
    obtain ⟨z, hz⟩ := mem_domain_iff.mp (hs.2.2.1.symm ▸ mem_succ_self n)
    refine ⟨z, Or.inl ⟨s, hs, hz⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨t, ht, hwt⟩ | ⟨hno, _⟩
    · exact isRelationClosureSeq_unique C R hC hR hSmall ht hs hn hwt hz
    · exact (hno hn).elim
  · refine ⟨∅, Or.inr ⟨hn, rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨s, hs, _⟩ | ⟨_, rfl⟩
    · exact (hn hs.1).elim
    · rfl

/-- The `n`-th predecessor-union iterate starting from `X` (or `∅` for `n ∉ ω`). -/
noncomputable def relationClosureStage (X n : V) : V :=
  Classical.choose! (existsUnique_relationClosureStage C R hC hR hSmall X n)

private lemma relationClosureStage_graph (X n z : V) :
    z = relationClosureStage C R hC hR hSmall X n ↔
      (∃ s : V, IsRelationClosureSeq C R hC hR hSmall X n s ∧ ⟨n, z⟩ₖ ∈ s) ∨
        (n ∉ (ω : V) ∧ z = ∅) :=
  Classical.choose!_eq_iff_right (existsUnique_relationClosureStage C R hC hR hSmall X n)

instance relationClosureStage.definable₂ :
    ℒₛₑₜ-function₂[V] (relationClosureStage C R hC hR hSmall) := by
  have := IsRelationClosureSeq.definable C R hC hR hSmall
  have hd : ℒₛₑₜ-relation₃[V] (fun z X n : V ↦
      (∃ s : V, IsRelationClosureSeq C R hC hR hSmall X n s ∧ ⟨n, z⟩ₖ ∈ s) ∨
        (n ∉ (ω : V) ∧ z = ∅)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  exact relationClosureStage_graph C R hC hR hSmall (v 1) (v 2) (v 0)

instance relationClosureStage.definable (X : V) :
    ℒₛₑₜ-function₁[V] (relationClosureStage C R hC hR hSmall X) := by
  have := relationClosureStage.definable₂ C R hC hR hSmall
  zdef

lemma relationClosureStage_zero (X : V) : relationClosureStage C R hC hR hSmall X 0 = X := by
  have h := (relationClosureStage_graph C R hC hR hSmall X 0 X).mpr
    (Or.inl ⟨_, isRelationClosureSeq_zero C R hC hR hSmall X, by simp⟩)
  exact h.symm

lemma relationClosureStage_succ (X : V) {n : V} (hn : n ∈ (ω : V)) :
    relationClosureStage C R hC hR hSmall X (succ n) =
      relationPredecessorUnion C R hC hR hSmall
        (relationClosureStage C R hC hR hSmall X n) := by
  have hspec := (relationClosureStage_graph C R hC hR hSmall X n _).mp rfl
  obtain ⟨s, hs, hz⟩ := hspec.resolve_right (fun h ↦ h.1 hn)
  exact ((relationClosureStage_graph C R hC hR hSmall X (succ n) _).mpr
    (Or.inl ⟨_, isRelationClosureSeq_succ C R hC hR hSmall hs hz, by simp⟩)).symm

/-- The internal `ω`-union of predecessor iterations, starting with `X` itself. -/
noncomputable def relationClosure (X : V) : V :=
  ⋃ˢ repl (relationClosureStage C R hC hR hSmall X)
    (relationClosureStage.definable C R hC hR hSmall X) ω

lemma mem_relationClosure (X y : V) :
    y ∈ relationClosure C R hC hR hSmall X ↔
      ∃ n ∈ (ω : V), y ∈ relationClosureStage C R hC hR hSmall X n := by
  simp only [relationClosure, mem_sUnion_iff, repl_spec]
  exact ⟨fun ⟨_, ⟨n, hn, rfl⟩, hy⟩ ↦ ⟨n, hn, hy⟩, fun ⟨n, hn, hy⟩ ↦ ⟨_, ⟨n, hn, rfl⟩, hy⟩⟩

instance relationClosure.definable :
    ℒₛₑₜ-function₁[V] (relationClosure C R hC hR hSmall) := by
  have := relationClosureStage.definable₂ C R hC hR hSmall
  have hd : ℒₛₑₜ-relation[V] (fun U X : V ↦
      ∀ y : V, y ∈ U ↔ ∃ n ∈ (ω : V), y ∈ relationClosureStage C R hC hR hSmall X n) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = relationClosure C R hC hR hSmall (v 1) ↔ _
  rw [mem_ext_iff]
  simp only [mem_relationClosure]

theorem subset_relationClosure (X : V) : X ⊆ relationClosure C R hC hR hSmall X :=
  fun y hy ↦ (mem_relationClosure C R hC hR hSmall X y).mpr
    ⟨0, zero_mem_ω, (relationClosureStage_zero C R hC hR hSmall X).symm ▸ hy⟩

theorem relationClosure_closed (X : V) {x y : V}
    (hx : x ∈ relationClosure C R hC hR hSmall X) (hxC : C x) (hyC : C y) (hyx : R y x) :
    y ∈ relationClosure C R hC hR hSmall X := by
  obtain ⟨n, hn, hxn⟩ := (mem_relationClosure C R hC hR hSmall X x).mp hx
  apply (mem_relationClosure C R hC hR hSmall X y).mpr
  refine ⟨succ n, ω_succ_closed hn, ?_⟩
  rw [relationClosureStage_succ C R hC hR hSmall X hn]
  exact (mem_relationPredecessorUnion C R hC hR hSmall _ y).mpr ⟨x, hxn, hxC, hyC, hyx⟩

theorem relationClosure_subset_class (X : V) (hX : ∀ x ∈ X, C x) :
    ∀ y ∈ relationClosure C R hC hR hSmall X, C y := by
  have := relationClosureStage.definable C R hC hR hSmall X
  have hStages : ∀ n ∈ (ω : V), ∀ y ∈ relationClosureStage C R hC hR hSmall X n, C y := by
    apply naturalNumber_induction
      (fun n ↦ ∀ y ∈ relationClosureStage C R hC hR hSmall X n, C y) (by zdef)
    · simpa only [relationClosureStage_zero] using hX
    · intro n hn _ y hy
      rw [relationClosureStage_succ C R hC hR hSmall X hn] at hy
      obtain ⟨_, _, _, hyC, _⟩ := (mem_relationPredecessorUnion C R hC hR hSmall _ y).mp hy
      exact hyC
  intro y hy
  obtain ⟨n, hn, hyn⟩ := (mem_relationClosure C R hC hR hSmall X y).mp hy
  exact hStages n hn y hyn

end Closure

/-- Every nonempty definable subclass of a well-founded class relation has a minimal element. -/
theorem IsWellFoundedClassRelation.exists_minimal_subclass
    {C : V → Prop} {R : V → V → Prop} (hWF : IsWellFoundedClassRelation C R)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hSub : ∀ x : V, P x → C x) (hNonempty : ∃ x : V, P x) :
    ∃ x : V, P x ∧ ∀ y : V, P y → ¬ R y x := by
  obtain ⟨a, ha⟩ := hNonempty
  let T := relationClosure C R hC hR hWF.setLike ({a} : V)
  let S : V := {x ∈ T ; P x}
  have haT : a ∈ T := subset_relationClosure C R hC hR hWF.setLike ({a} : V) a (by simp)
  obtain ⟨x, hxS, hMin⟩ := hWF.minimal S
    (fun y hy ↦ hSub y (mem_sep_iff.mp hy).2)
    ⟨a, mem_sep_iff.mpr ⟨haT, ha⟩⟩
  obtain ⟨hxT, hxP⟩ := mem_sep_iff.mp hxS
  refine ⟨x, hxP, fun y hyP hyx ↦ ?_⟩
  have hyT : y ∈ T := relationClosure_closed C R hC hR hWF.setLike ({a} : V)
    hxT (hSub x hxP) (hSub y hyP) hyx
  exact hMin y (mem_sep_iff.mpr ⟨hyT, hyP⟩) hyx

/-- Internal induction along a definable, set-like well-founded class relation. -/
theorem classRelation_induction (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hStep : ∀ x : V, C x → (∀ y : V, C y → R y x → P y) → P x) :
    ∀ x : V, C x → P x := by
  by_contra! hn
  obtain ⟨x, ⟨hx, hnx⟩, hMin⟩ := hWF.exists_minimal_subclass hC hR
    (fun x ↦ C x ∧ ¬ P x) (by zdef) (fun _ h ↦ h.1) hn
  exact hnx (hStep x hx fun y hy hyx ↦ by_contra fun hny ↦ hMin y ⟨hy, hny⟩ hyx)

end RelationClosure

/-! ### Well-founded class recursion -/

section ClassRecursion

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance IsClassRecursionGraph.definable (C : V → Prop) (R : V → V → Prop)
    [hC : ℒₛₑₜ-predicate[V] C] [hR : ℒₛₑₜ-relation[V] R]
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) [hF : ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-predicate[V] (IsClassRecursionGraph C R hWF F) := by
  unfold IsClassRecursionGraph
  zdef

/-- Graph relation for canonical class recursion (assigned `0` outside `C`). -/
def IsClassRecursionValue (C : V → Prop) (R : V → V → Prop)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) (x y : V) : Prop :=
  (C x ∧ ∃ f : V, IsClassRecursionGraph C R hWF F f ∧ ⟨x, y⟩ₖ ∈ f) ∨ (¬ C x ∧ y = 0)

instance IsClassRecursionValue.definable (C : V → Prop) (R : V → V → Prop)
    [hC : ℒₛₑₜ-predicate[V] C] [hR : ℒₛₑₜ-relation[V] R]
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V) [hF : ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-relation[V] (IsClassRecursionValue C R hWF F) := by
  unfold IsClassRecursionValue
  zdef

variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)

local notation "Pred" => relationExtensionSet C R hWF.setLike
local notation "Graph" => IsClassRecursionGraph C R hWF F

include hC hR hF in
theorem classRecursionGraph_coherent {f g x a b : V}
    (hf : Graph f) (hg : Graph g) (ha : ⟨x, a⟩ₖ ∈ f) (hb : ⟨x, b⟩ₖ ∈ g) : a = b := by
  suffices ∀ x : V, C x → ∀ f g a b : V,
      Graph f → Graph g → ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b from
    this x (hf.2.1 x (mem_domain_of_kpair_mem ha)).1 f g a b hf hg ha hb
  apply classRelation_induction C R hC hR hWF
    (fun x ↦ ∀ f g a b : V, Graph f → Graph g → ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b) (by zdef)
  intro x _ ih f g a b hf hg ha hb
  have hxf := mem_domain_of_kpair_mem ha
  have hxg := mem_domain_of_kpair_mem hb
  have hSub (u v : V) (hu : Graph u) (hv : Graph v) (hxv : x ∈ domain v) :
      u ↾ (Pred x) ⊆ v ↾ (Pred x) := by
    intro p hp
    obtain ⟨hpu, y, hy, z, rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨w, hw⟩ := mem_domain_iff.mp ((hv.2.1 x hxv).2 y hy)
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    have he := ih y hyR.2.1 hyR.2.2 u v z w hu hv hpu hw
    exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hw, hy⟩
  have he := subset_antisymm (hSub f g hf hg hxg) (hSub g f hg hf hxf)
  have ea := IsFunction.unique (hf := hf.1) ha (hf.2.2 x hxf)
  have eb := IsFunction.unique (hf := hg.1) hb (hg.2.2 x hxg)
  exact ea.trans ((congrArg (F x) he).trans eb.symm)

include hC hR hF in
theorem classRecursionGraph_sUnion {B : V} (hB : ∀ f ∈ B, Graph f) : Graph (⋃ˢ B) := by
  have hf : IsFunction (⋃ˢ B) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ (hB f hf).1)
    (fun f hf g hg _ _ _ ha hb ↦ classRecursionGraph_coherent C R hC hR hWF F hF
      (hB f hf) (hB g hg) ha hb)
  have hDom : ∀ x ∈ domain (⋃ˢ B), ∃ f ∈ B, x ∈ domain f := by
    intro x hx
    obtain ⟨_, hy⟩ := mem_domain_iff.mp hx
    obtain ⟨f, hfb, hxy⟩ := mem_sUnion_iff.mp hy
    exact ⟨f, hfb, mem_domain_of_kpair_mem hxy⟩
  refine ⟨hf, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨f, hfb, hxf⟩ := hDom x hx
    refine ⟨((hB f hfb).2.1 x hxf).1, fun y hy ↦ ?_⟩
    obtain ⟨_, hz⟩ := mem_domain_iff.mp (((hB f hfb).2.1 x hxf).2 y hy)
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hfb, hz⟩)
  · obtain ⟨f, hfb, hxf⟩ := hDom x hx
    have he := restrict_eq_of_function_subset hf (subset_sUnion_of_mem hfb)
      ((hB f hfb).2.1 x hxf).2
    rw [← he]
    exact mem_sUnion_iff.mpr ⟨f, hfb, (hB f hfb).2.2 x hxf⟩

include hC hR hF in
theorem exists_classRecursionGraph : ∀ x : V, C x → ∃ f : V, Graph f ∧ x ∈ domain f := by
  apply classRelation_induction C R hC hR hWF (fun x ↦ ∃ f : V, Graph f ∧ x ∈ domain f) (by zdef)
  intro x hxC ih
  have hi : ∀ y ∈ Pred x, ∃ f : V, Graph f ∧ y ∈ domain f := by
    intro y hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ih y hyR.2.1 hyR.2.2
  obtain ⟨B, hB⟩ := collection_of_total (fun y f ↦ Graph f ∧ y ∈ domain f) (by zdef) hi
  let A : V := {f ∈ B ; Graph f}
  have hA : ∀ f ∈ A, Graph f := fun _ h ↦ (mem_sep_iff.mp h).2
  have hu := classRecursionGraph_sUnion C R hC hR hWF F hF hA
  have hx : Pred x ⊆ domain (⋃ˢ A) := by
    intro y hy
    obtain ⟨f, hfB, hf, hyf⟩ := hB y hy
    obtain ⟨_, hz⟩ := mem_domain_iff.mp hyf
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, mem_sep_iff.mpr ⟨hfB, hf⟩, hz⟩)
  by_cases hn : x ∈ domain (⋃ˢ A)
  · exact ⟨_, hu, hn⟩
  · exact ⟨_, classRecursionGraph_insert C R hWF F hu hxC hx hn, by simp⟩

include hC hR hF in
theorem existsUnique_classRecursionValue (x : V) :
    ∃! y : V, IsClassRecursionValue C R hWF F x y := by
  classical
  by_cases hx : C x
  · obtain ⟨f, hf, hxf⟩ := exists_classRecursionGraph C R hC hR hWF F hF x hx
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hxf
    refine ⟨y, Or.inl ⟨hx, f, hf, hy⟩, fun z hz ↦ ?_⟩
    rcases hz with ⟨_, g, hg, hz⟩ | ⟨hn, _⟩
    · exact classRecursionGraph_coherent C R hC hR hWF F hF hg hf hz hy
    · exact (hn hx).elim
  · exact ⟨0, Or.inr ⟨hx, rfl⟩, fun _ h ↦ h.elim (fun h ↦ (hx h.1).elim) (fun h ↦ h.2)⟩

/-- Canonical solution of well-founded class recursion for `(C, R)` and step `F`. -/
noncomputable def classRecursion (x : V) : V :=
  Classical.choose! (existsUnique_classRecursionValue C R hC hR hWF F hF x)

theorem classRecursion_spec (x : V) :
    IsClassRecursionValue C R hWF F x (classRecursion C R hC hR hWF F hF x) :=
  Classical.choose!_spec (existsUnique_classRecursionValue C R hC hR hWF F hF x)

theorem classRecursion_eq_zero_of_not_mem {x : V} (hx : ¬ C x) :
    classRecursion C R hC hR hWF F hF x = 0 :=
  ((classRecursion_spec C R hC hR hWF F hF x).resolve_left (fun h ↦ hx h.1)).2

instance classRecursion.definable : ℒₛₑₜ-function₁[V] (classRecursion C R hC hR hWF F hF) := by
  have hg : ℒₛₑₜ-relation[V] (fun y x ↦ IsClassRecursionValue C R hWF F x y) := by zdef
  refine hg.of_iff fun v ↦ ?_
  change v 0 = classRecursion C R hC hR hWF F hF (v 1) ↔ _
  exact ⟨fun h ↦ h ▸ classRecursion_spec C R hC hR hWF F hF (v 1),
    fun h ↦ (existsUnique_classRecursionValue C R hC hR hWF F hF (v 1)).unique h
      (classRecursion_spec C R hC hR hWF F hF (v 1))⟩

theorem classRecursionGraph_pair_iff {f x y : V} (hf : Graph f) (hx : x ∈ domain f) :
    ⟨x, y⟩ₖ ∈ f ↔ y = classRecursion C R hC hR hWF F hF x := by
  have hVal : ∀ z : V, ⟨x, z⟩ₖ ∈ f → z = classRecursion C R hC hR hWF F hF x :=
    fun z hz ↦ (existsUnique_classRecursionValue C R hC hR hWF F hF x).unique
      (Or.inl ⟨(hf.2.1 x hx).1, f, hf, hz⟩) (classRecursion_spec C R hC hR hWF F hF x)
  refine ⟨hVal y, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := mem_domain_iff.mp hx
  exact hVal z hz ▸ hz

theorem classRecursion_eq {x : V} (hx : C x) :
    classRecursion C R hC hR hWF F hF x =
      F x (classFunctionRestriction (classRecursion C R hC hR hWF F hF)
        (classRecursion.definable C R hC hR hWF F hF) (Pred x)) := by
  obtain ⟨f, hf, hxf⟩ := exists_classRecursionGraph C R hC hR hWF F hF x hx
  have : IsFunction f := hf.1
  have hs := (hf.2.1 x hxf).2
  have he : f ↾ (Pred x) = classFunctionRestriction (classRecursion C R hC hR hWF F hF)
      (classRecursion.definable C R hC hR hWF F hF) (Pred x) := by
    apply classFunctionRestriction_eq_of_graph _ (IsFunction.restrict f (Pred x))
      (by rw [domain_restrict_eq, inter_eq_right_of_subset hs])
    intro y hy z
    simp only [kpair_mem_restrict_iff, hy, and_true]
    exact classRecursionGraph_pair_iff C R hC hR hWF F hF hf (hs y hy)
  have hv := (classRecursionGraph_pair_iff C R hC hR hWF F hF hf hxf).mp (hf.2.2 x hxf)
  rw [← hv, he]

/-- `G` satisfies the `(C, R)`-recursion equation for `F` on `C`. -/
def IsClassRecursionOn (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) : Prop :=
  ∀ x : V, C x → G x = F x (classFunctionRestriction G hG (Pred x))

include hC hR in
theorem classRecursion_unique_on_class (G H : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H)
    (heG : IsClassRecursionOn C R hWF F G hG) (heH : IsClassRecursionOn C R hWF F H hH) :
    ∀ x : V, C x → G x = H x := by
  apply classRelation_induction C R hC hR hWF (fun x ↦ G x = H x) (by zdef)
  intro x hx ih
  have he : classFunctionRestriction G hG (Pred x) = classFunctionRestriction H hH (Pred x) := by
    apply classFunctionRestriction_congr
    intro y hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ih y hyR.2.1 hyR.2.2
  exact (heG x hx).trans ((congrArg (F x) he).trans (heH x hx).symm)

include hC hR hF in
/-- Existence and uniqueness of well-founded class recursion on `C`. -/
theorem exists_classRecursion_on_class :
    ∃ G : V → V, ∃ hG : ℒₛₑₜ-function₁[V] G, IsClassRecursionOn C R hWF F G hG ∧
      ∀ H : V → V, ∀ hH : ℒₛₑₜ-function₁[V] H, IsClassRecursionOn C R hWF F H hH →
        ∀ x : V, C x → G x = H x :=
  ⟨classRecursion C R hC hR hWF F hF, classRecursion.definable C R hC hR hWF F hF,
    fun _ hx ↦ classRecursion_eq C R hC hR hWF F hF hx,
    fun H hH heH ↦ classRecursion_unique_on_class C R hC hR hWF F _ H _ hH
      (fun _ hx ↦ classRecursion_eq C R hC hR hWF F hF hx) heH⟩

end ClassRecursion

/-! ### Well-founded class rank -/

section ClassRank

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Successors of the values in a set-sized recursive history. -/
noncomputable def classRankSuccessors (f : V) : V :=
  repl succ (by zdef) (range f)

lemma mem_classRankSuccessors (f β : V) :
    β ∈ classRankSuccessors f ↔ ∃ α ∈ range f, β = succ α :=
  repl_spec _

instance classRankSuccessors.definable : ℒₛₑₜ-function₁[V] classRankSuccessors := by
  unfold classRankSuccessors
  zdef

/-- The supremum of successor ranks (or `0` when the predecessor family is empty). -/
noncomputable def classRankStep (_x f : V) : V := ⋃ˢ classRankSuccessors f

instance classRankStep.definable : ℒₛₑₜ-function₂[V] classRankStep := by
  unfold classRankStep
  zdef

lemma mem_classRankStep (x f β : V) :
    β ∈ classRankStep x f ↔ ∃ α ∈ range f, β ∈ succ α := by
  simp only [classRankStep, mem_sUnion_iff, mem_classRankSuccessors]
  exact ⟨fun ⟨_, ⟨α, hα, rfl⟩, hβ⟩ ↦ ⟨α, hα, hβ⟩, fun ⟨α, hα, hβ⟩ ↦ ⟨_, ⟨α, hα, rfl⟩, hβ⟩⟩

theorem classRankStep_isOrdinal (x f : V) (h : ∀ α ∈ range f, IsOrdinal α) :
    IsOrdinal (classRankStep x f) := by
  apply IsOrdinal.sUnion
  intro β hβ
  obtain ⟨α, hα, rfl⟩ := (mem_classRankSuccessors f β).mp hβ
  have : IsOrdinal α := h α hα
  exact IsOrdinal.succ

variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)

/-- The ordinal rank function of a definable well-founded class relation `(C, R)`. -/
noncomputable def classRank : V → V :=
  classRecursion C R hC hR hWF classRankStep classRankStep.definable

instance classRank.definable : ℒₛₑₜ-function₁[V] (classRank C R hC hR hWF) :=
  classRecursion.definable C R hC hR hWF classRankStep classRankStep.definable

theorem classRank_eq {x : V} (hx : C x) :
    classRank C R hC hR hWF x = classRankStep x
      (classFunctionRestriction (classRank C R hC hR hWF) (classRank.definable C R hC hR hWF)
        (relationExtensionSet C R hWF.setLike x)) :=
  classRecursion_eq C R hC hR hWF classRankStep classRankStep.definable hx

theorem mem_classRank {x β : V} (hx : C x) :
    β ∈ classRank C R hC hR hWF x ↔
      ∃ y : V, C y ∧ R y x ∧ β ∈ succ (classRank C R hC hR hWF y) := by
  rw [classRank_eq C R hC hR hWF hx, mem_classRankStep]
  constructor
  · rintro ⟨α, hα, hβ⟩
    obtain ⟨y, hy⟩ := mem_range_iff.mp hα
    obtain ⟨hyPred, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hyPred
    exact ⟨y, hyR.2.1, hyR.2.2, hβ⟩
  · rintro ⟨y, hyC, hyR, hβ⟩
    refine ⟨classRank C R hC hR hWF y, mem_range_iff.mpr ⟨y, ?_⟩, hβ⟩
    exact kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_relationExtensionSet C R hWF.setLike x y).mpr ⟨hx, hyC, hyR⟩, rfl⟩

theorem classRank_isOrdinal : ∀ x : V, C x → IsOrdinal (classRank C R hC hR hWF x) := by
  have := classRank.definable C R hC hR hWF
  apply classRelation_induction C R hC hR hWF
    (fun x ↦ IsOrdinal (classRank C R hC hR hWF x)) (by zdef)
  intro x hx ih
  rw [classRank_eq C R hC hR hWF hx]
  apply classRankStep_isOrdinal
  intro α hα
  obtain ⟨y, hy⟩ := mem_range_iff.mp hα
  obtain ⟨hyPred, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
  have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hyPred
  exact ih y hyR.2.1 hyR.2.2

theorem classRank_lt_of_rel {x y : V} (hx : C x) (hy : C y) (hxy : R x y) :
    classRank C R hC hR hWF x ∈ classRank C R hC hR hWF y :=
  (mem_classRank C R hC hR hWF hy).mpr ⟨x, hx, hxy, by simp⟩

theorem classRank_eq_zero_of_no_predecessors {x : V} (hx : C x)
    (hMin : ∀ y : V, C y → ¬ R y x) : classRank C R hC hR hWF x = 0 := by
  ext β
  rw [mem_classRank C R hC hR hWF hx]
  simp only [zero_def, not_mem_empty, iff_false]
  rintro ⟨y, hy, hyx, _⟩
  exact hMin y hy hyx

end ClassRank

/-! ### Transitive-class rigidity, transitive collapse, and Mostowski collapse -/

section Mostowski

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A surjective map between transitive classes preserving and reflecting membership is the
identity on its source. -/
theorem transitiveClass_map_eq_self (C D : V → Prop) (F : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hF : ℒₛₑₜ-function₁[V] F)
    (hTC : IsTransitiveClass C) (hTD : IsTransitiveClass D)
    (hMap : ∀ x : V, C x → D (F x))
    (hOnto : ∀ y : V, D y → ∃ x : V, C x ∧ F x = y)
    (hMem : ∀ x : V, C x → ∀ y : V, C y → (x ∈ y ↔ F x ∈ F y)) :
    ∀ x : V, C x → F x = x := by
  apply membership_induction_on_class C (fun x ↦ F x = x) hC (by zdef) hTC
  intro x hx ih
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, he⟩ := hOnto y (hTD (F x) (hMap x hx) y hy)
    have hzx : z ∈ x := (hMem z hz x hx).mpr (he.symm ▸ hy)
    have hzy : z = y := (ih z hzx).symm.trans he
    exact hzy ▸ hzx
  · intro hy
    have hFy : F y ∈ F x := (hMem y (hTC x hx y hy) x hx).mp hy
    exact ih y hy ▸ hFy

/-- Membership-isomorphic transitive classes coincide, and the isomorphism is the identity. -/
theorem transitiveClass_rigidity (C D : V → Prop) (F : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hF : ℒₛₑₜ-function₁[V] F)
    (hTC : IsTransitiveClass C) (hTD : IsTransitiveClass D)
    (hMap : ∀ x : V, C x → D (F x))
    (hOnto : ∀ y : V, D y → ∃ x : V, C x ∧ F x = y)
    (hMem : ∀ x : V, C x → ∀ y : V, C y → (x ∈ y ↔ F x ∈ F y)) :
    (∀ x : V, C x → F x = x) ∧ C = D := by
  have hId := transitiveClass_map_eq_self C D F hC hF hTC hTD hMap hOnto hMem
  refine ⟨hId, ?_⟩
  funext x
  refine propext ⟨fun hx ↦ hId x hx ▸ hMap x hx, fun hx ↦ ?_⟩
  obtain ⟨y, hy, he⟩ := hOnto x hx
  exact ((hId y hy).symm.trans he) ▸ hy

section TransitiveCollapse

variable (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R)

/-- The Mostowski collapse map `π(x) = {π(y) | y ∈ C ∧ R y x}`. -/
noncomputable def transitiveCollapse : V → V :=
  classRecursion C R hC hR hWF (fun _ f ↦ range f) (by zdef)

instance transitiveCollapse.definable : ℒₛₑₜ-function₁[V] (transitiveCollapse C R hC hR hWF) :=
  classRecursion.definable C R hC hR hWF (fun _ f ↦ range f) (by zdef)

theorem transitiveCollapse_eq {x : V} (hx : C x) :
    transitiveCollapse C R hC hR hWF x =
      range (classFunctionRestriction (transitiveCollapse C R hC hR hWF)
        (transitiveCollapse.definable C R hC hR hWF) (relationExtensionSet C R hWF.setLike x)) :=
  classRecursion_eq C R hC hR hWF (fun _ f ↦ range f) (by zdef) hx

theorem mem_transitiveCollapse {x z : V} (hx : C x) :
    z ∈ transitiveCollapse C R hC hR hWF x ↔
      ∃ y : V, C y ∧ R y x ∧ z = transitiveCollapse C R hC hR hWF y := by
  rw [transitiveCollapse_eq C R hC hR hWF hx, mem_range_iff]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨hy, he⟩ := kpair_mem_classFunctionRestriction.mp hy
    have hyR := (mem_relationExtensionSet C R hWF.setLike x y).mp hy
    exact ⟨y, hyR.2.1, hyR.2.2, he⟩
  · rintro ⟨y, hyC, hyR, he⟩
    exact ⟨y, kpair_mem_classFunctionRestriction.mpr
      ⟨(mem_relationExtensionSet C R hWF.setLike x y).mpr ⟨hx, hyC, hyR⟩, he⟩⟩

theorem transitiveCollapse_mem_of_rel {x y : V} (hx : C x) (hy : C y) (hxy : R x y) :
    transitiveCollapse C R hC hR hWF x ∈ transitiveCollapse C R hC hR hWF y :=
  (mem_transitiveCollapse C R hC hR hWF hy).mpr ⟨x, hx, hxy, rfl⟩

/-- The image class of `transitiveCollapse`. -/
def transitiveCollapseImage (z : V) : Prop :=
  ∃ x : V, C x ∧ transitiveCollapse C R hC hR hWF x = z

instance transitiveCollapseImage.definable :
    ℒₛₑₜ-predicate[V] (transitiveCollapseImage C R hC hR hWF) := by
  have := transitiveCollapse.definable C R hC hR hWF
  unfold transitiveCollapseImage
  zdef

theorem transitiveCollapseImage_isTransitive :
    IsTransitiveClass (transitiveCollapseImage C R hC hR hWF) := by
  rintro z ⟨x, hx, rfl⟩ w hw
  obtain ⟨y, hy, _, he⟩ := (mem_transitiveCollapse C R hC hR hWF hx).mp hw
  exact ⟨y, hy, he.symm⟩

theorem transitiveCollapse_eq_empty_of_no_predecessors {x : V} (hx : C x)
    (hMin : ∀ y : V, C y → ¬ R y x) : transitiveCollapse C R hC hR hWF x = ∅ := by
  ext z
  rw [mem_transitiveCollapse C R hC hR hWF hx]
  simp only [not_mem_empty, iff_false]
  rintro ⟨y, hy, hyx, _⟩
  exact hMin y hy hyx

end TransitiveCollapse

/-- A class bijection identifying a relation `R` on `C` with `∈` on `D`. -/
structure IsClassMembershipIso (C : V → Prop) (R : V → V → Prop)
    (D : V → Prop) (F : V → V) : Prop where
  mapsTo : ∀ x : V, C x → D (F x)
  onto : ∀ z : V, D z → ∃ x : V, C x ∧ F x = z
  injective : ∀ x : V, C x → ∀ y : V, C y → F x = F y → x = y
  mem_iff : ∀ x : V, C x → ∀ y : V, C y → (R x y ↔ F x ∈ F y)

/-- Injectivity of the Mostowski collapse for extensional well-founded class relations. -/
theorem transitiveCollapse_injective (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    ∀ x : V, C x → ∀ y : V, C y →
      transitiveCollapse C R hC hR hWF x = transitiveCollapse C R hC hR hWF y → x = y := by
  let p := transitiveCollapse C R hC hR hWF
  have hp : ℒₛₑₜ-function₁[V] p := transitiveCollapse.definable C R hC hR hWF
  by_contra! hn
  obtain ⟨x, hx, y, hy, he, hne⟩ := hn
  let Bad : V → Prop := fun α ↦ ∃ x y : V, C x ∧ C y ∧ x ≠ y ∧ p x = p y ∧ rank (p x) = α
  have hBad : ℒₛₑₜ-predicate[V] Bad := by zdef
  obtain ⟨α, ⟨x, y, hx, hy, hne, he, hr⟩, hLeast⟩ :=
    exists_minimal Bad hBad ⟨⟨rank (p x), rank_isOrdinal _⟩, x, y, hx, hy, hne, he, rfl⟩
  have hLow (u v : V) (hu : C u) (hv : C v) (huv : p u = p v)
      (hrank : rank (p u) ∈ α.val) : u = v := by
    by_contra hne
    have hs : α.val ⊆ rank (p u) :=
      hLeast ⟨rank (p u), rank_isOrdinal _⟩ ⟨u, v, hu, hv, hne, huv, rfl⟩
    exact mem_irrefl _ (hs _ hrank)
  have hInc (u v : V) (hu : C u) (hv : C v) (huv : p u = p v)
      (hrank : rank (p u) = α.val) : ∀ z : V, C z → R z u → R z v := by
    intro z hz hzu
    have hzpu : p z ∈ p u := transitiveCollapse_mem_of_rel C R hC hR hWF hz hu hzu
    obtain ⟨w, hw, hwv, hzw⟩ := (mem_transitiveCollapse C R hC hR hWF hv).mp (huv ▸ hzpu)
    have hzwEq := hLow z w hz hw hzw (hrank ▸ rank_lt_of_mem hzpu)
    exact hzwEq.symm ▸ hwv
  exact hne (hE x hx y hy fun z hz ↦
    ⟨hInc x y hx hy he hr z hz, hInc y x hy hx he.symm (by rw [← he]; exact hr) z hz⟩)

theorem transitiveCollapse_rel_iff_mem (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R)
    {x y : V} (hx : C x) (hy : C y) :
    R x y ↔ transitiveCollapse C R hC hR hWF x ∈ transitiveCollapse C R hC hR hWF y := by
  refine ⟨transitiveCollapse_mem_of_rel C R hC hR hWF hx hy, fun h ↦ ?_⟩
  obtain ⟨z, hz, hzy, he⟩ := (mem_transitiveCollapse C R hC hR hWF hy).mp h
  exact (transitiveCollapse_injective C R hC hR hWF hE x hx z hz he).symm ▸ hzy

theorem transitiveCollapse_isClassMembershipIso (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    IsClassMembershipIso C R (transitiveCollapseImage C R hC hR hWF)
      (transitiveCollapse C R hC hR hWF) :=
  ⟨fun x hx ↦ ⟨x, hx, rfl⟩, fun _ h ↦ h,
    transitiveCollapse_injective C R hC hR hWF hE,
    fun _ hx _ hy ↦ transitiveCollapse_rel_iff_mem C R hC hR hWF hE hx hy⟩

/-- Uniqueness of a transitive collapse isomorphism up to agreement on `C`. -/
theorem classMembershipIso_unique (C : V → Prop) (R : V → V → Prop)
    (D E : V → Prop) (F G : V → V)
    (hC : ℒₛₑₜ-predicate[V] C) (hD : ℒₛₑₜ-predicate[V] D)
    (hF : ℒₛₑₜ-function₁[V] F) (hG : ℒₛₑₜ-function₁[V] G)
    (hTD : IsTransitiveClass D) (hTE : IsTransitiveClass E)
    (hf : IsClassMembershipIso C R D F) (hg : IsClassMembershipIso C R E G) :
    D = E ∧ ∀ x : V, C x → F x = G x := by
  classical
  let T : V → V → Prop := fun z w ↦ (∃ x : V, C x ∧ F x = z ∧ G x = w) ∨ (¬ D z ∧ w = 0)
  have hT : ℒₛₑₜ-relation[V] T := by zdef
  have hu : ∀ z : V, ∃! w : V, T z w := by
    intro z
    by_cases hz : D z
    · obtain ⟨x, hx, hfx⟩ := hf.onto z hz
      refine ⟨G x, Or.inl ⟨x, hx, hfx, rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨y, hy, hfy, hgy⟩ | ⟨hn, _⟩
      · exact hgy.symm.trans (congrArg G (hf.injective y hy x hx (hfy.trans hfx.symm)))
      · exact (hn hz).elim
    · refine ⟨0, Or.inr ⟨hz, rfl⟩, fun w hw ↦ ?_⟩
      rcases hw with ⟨x, hx, hfx, _⟩ | ⟨_, he⟩
      · exact (hz (hfx ▸ hf.mapsTo x hx)).elim
      · exact he
  let H : V → V := fun z ↦ Classical.choose! (hu z)
  have hSpec (z : V) : T z (H z) := Classical.choose!_spec (hu z)
  have hH : ℒₛₑₜ-function₁[V] H := by
    have hd : ℒₛₑₜ-relation[V] (fun w z ↦ T z w) := by zdef
    refine hd.of_iff fun v ↦ ?_
    change v 0 = H (v 1) ↔ _
    exact ⟨fun he ↦ he ▸ hSpec (v 1), fun h ↦ (hu (v 1)).unique h (hSpec (v 1))⟩
  have hEval (x : V) (hx : C x) : H (F x) = G x :=
    (hu (F x)).unique (hSpec (F x)) (Or.inl ⟨x, hx, rfl, rfl⟩)
  have hMap : ∀ z : V, D z → E (H z) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hf.onto z hz
    rw [hEval x hx]
    exact hg.mapsTo x hx
  have hOnto : ∀ w : V, E w → ∃ z : V, D z ∧ H z = w := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := hg.onto w hw
    exact ⟨F x, hf.mapsTo x hx, hEval x hx⟩
  have hMem : ∀ z : V, D z → ∀ w : V, D w → (z ∈ w ↔ H z ∈ H w) := by
    intro z hz w hw
    obtain ⟨x, hx, rfl⟩ := hf.onto z hz
    obtain ⟨y, hy, rfl⟩ := hf.onto w hw
    rw [hEval x hx, hEval y hy]
    exact (hf.mem_iff x hx y hy).symm.trans (hg.mem_iff x hx y hy)
  obtain ⟨hId, hDE⟩ := transitiveClass_rigidity D E H hD hH hTD hTE hMap hOnto hMem
  exact ⟨hDE, fun x hx ↦ (hId (F x) (hf.mapsTo x hx)).symm.trans (hEval x hx)⟩

/-- **Mostowski collapse theorem** for definable well-founded extensional class relations
in `ZF`. -/
theorem mostowskiCollapse (C : V → Prop) (R : V → V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hR : ℒₛₑₜ-relation[V] R)
    (hWF : IsWellFoundedClassRelation C R) (hE : IsExtensionalClassRelation C R) :
    ∃ D : V → Prop, ∃ F : V → V,
      (ℒₛₑₜ-predicate[V] D) ∧ (ℒₛₑₜ-function₁[V] F) ∧ IsTransitiveClass D ∧
      IsClassMembershipIso C R D F ∧
      ∀ E : V → Prop, ∀ G : V → V,
        (ℒₛₑₜ-predicate[V] E) → (ℒₛₑₜ-function₁[V] G) → IsTransitiveClass E →
        IsClassMembershipIso C R E G → D = E ∧ ∀ x : V, C x → F x = G x :=
  ⟨transitiveCollapseImage C R hC hR hWF, transitiveCollapse C R hC hR hWF,
    transitiveCollapseImage.definable C R hC hR hWF, transitiveCollapse.definable C R hC hR hWF,
    transitiveCollapseImage_isTransitive C R hC hR hWF,
    transitiveCollapse_isClassMembershipIso C R hC hR hWF hE,
    fun E G _ hG hTE hg ↦ classMembershipIso_unique C R _ E _ G hC
      (transitiveCollapseImage.definable C R hC hR hWF)
      (transitiveCollapse.definable C R hC hR hWF) hG
      (transitiveCollapseImage_isTransitive C R hC hR hWF) hTE
      (transitiveCollapse_isClassMembershipIso C R hC hR hWF hE) hg⟩

/-- Membership collapse fixes every definable transitive subclass pointwise. -/
theorem transitiveCollapse_eq_self_on_transitive_subclass (C T : V → Prop)
    (hC : ℒₛₑₜ-predicate[V] C) (hT : ℒₛₑₜ-predicate[V] T)
    (hTrans : IsTransitiveClass T) (hSub : ∀ x : V, T x → C x) :
    ∀ x : V, T x → transitiveCollapse C (fun y x : V ↦ y ∈ x) hC (by zdef)
      (membership_isWellFoundedClassRelation C hC) x = x := by
  have hMem : ℒₛₑₜ-relation[V] (fun y x : V ↦ y ∈ x) := by zdef
  have := transitiveCollapse.definable C _ hC hMem (membership_isWellFoundedClassRelation C hC)
  apply membership_induction_on_class T
    (fun x ↦ transitiveCollapse C (fun y x : V ↦ y ∈ x) hC hMem
      (membership_isWellFoundedClassRelation C hC) x = x) hT (by zdef) hTrans
  intro x hx ih
  ext z
  rw [mem_transitiveCollapse C _ hC hMem (membership_isWellFoundedClassRelation C hC) (hSub x hx)]
  constructor
  · rintro ⟨y, _, hy, rfl⟩
    rwa [ih y hy]
  · intro hz
    exact ⟨z, hSub z (hTrans x hx z hz), hz, (ih z hz).symm⟩

end Mostowski

end FFL.FirstOrder.SetTheory
