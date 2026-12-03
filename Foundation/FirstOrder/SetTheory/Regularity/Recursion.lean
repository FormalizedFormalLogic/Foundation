module

public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Membership recursion and hereditary classes

This file develops internal `∈`-recursion on the universe `V` (and on definable transitive
classes) using class foundation and collection, and applies it to construct the hereditary
subclass of any definable class:
- `classFunctionRestriction`: restricting a definable class function `G : V → V` to a set `X`,
- `membershipRecursion`: transfinite recursion along `∈` with uniqueness on definable transitive
  classes (`membershipRecursion_unique_on_class`, `exists_membershipRecursion_on_class`),
- `hereditaryClass`: the greatest definable transitive subclass of any definable class `P`
  (`hereditaryClass_iff`, `existsUnique_hereditaryClass`, `hereditaryClass_greatest`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 6]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Restriction helpers and local membership-recursion graphs -/

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

lemma restrict_eq_of_function_subset {f g A : V} (hg : IsFunction g)
    (hfg : f ⊆ g) (hA : A ⊆ domain f) : f ↾ A = g ↾ A := by
  apply subset_antisymm
  · intro p hp
    obtain ⟨hp, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
    exact kpair_mem_restrict_iff.mpr ⟨hfg _ hp, hx⟩
  · intro p hp
    obtain ⟨hp, x, hx, y, rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨z, hz⟩ := mem_domain_iff.mp (hA x hx)
    have he := IsFunction.unique (hf := hg) hp (hfg _ hz)
    exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hz, hx⟩

/-- A set-sized membership-recursion solution on a transitive domain. -/
def IsMembershipRecursionGraph (F : V → V) (f : V) : Prop :=
  IsFunction f ∧ IsTransitive (domain f) ∧ ∀ x ∈ domain f, ⟨x, F (f ↾ x)⟩ₖ ∈ f

instance IsMembershipRecursionGraph.definable (F : V → V) [hF : ℒₛₑₜ-function₁[V] F] :
    ℒₛₑₜ-predicate[V] (IsMembershipRecursionGraph F) := by
  unfold IsMembershipRecursionGraph
  zdef

theorem membershipRecursionGraph_insert {F : V → V} {f x : V}
    (hf : IsMembershipRecursionGraph F f) (hx : x ⊆ domain f) (hn : x ∉ domain f) :
    IsMembershipRecursionGraph F (insert ⟨x, F (f ↾ x)⟩ₖ f) := by
  have : IsFunction f := hf.1
  refine ⟨IsFunction.insert f x _ hn, ?_, ?_⟩
  · rw [domain_insert]
    refine ⟨fun y hy z hz ↦ ?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_insert.mpr (Or.inr (hx z hz))
    · exact mem_insert.mpr (Or.inr (hf.2.1.transitive y hy z hz))
  · intro y hy
    rw [domain_insert] at hy
    rcases mem_insert.mp hy with rfl | hy
    · rw [restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl y)]
      simp
    · have hnxy : x ∉ y := fun h ↦ hn (hf.2.1.transitive y hy x h)
      rw [restrict_insert_kpair_eq_restrict_of_not_mem hnxy]
      exact mem_insert.mpr (Or.inr (hf.2.2 y hy))

theorem membershipRecursionGraph_restrict {F : V → V} {f T : V}
    (hf : IsMembershipRecursionGraph F f) (hT : IsTransitive T) (hs : T ⊆ domain f) :
    IsMembershipRecursionGraph F (f ↾ T) ∧ domain (f ↾ T) = T := by
  have : IsFunction f := hf.1
  have hd : domain (f ↾ T) = T := by rw [domain_restrict_eq, inter_eq_right_of_subset hs]
  refine ⟨⟨IsFunction.restrict f T, hd.symm ▸ hT, fun x hx ↦ ?_⟩, hd⟩
  rw [hd] at hx
  rw [restrict_restrict_of_subset (hT.transitive x hx)]
  exact kpair_mem_restrict_iff.mpr ⟨hf.2.2 x (hs x hx), hx⟩

end Z

/-! ### Restricting definable class functions to sets -/

section ClassFunctionRestriction

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Restrict a definable class function `G : V → V` to a set `X` via Replacement. -/
noncomputable def classFunctionRestriction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) : V :=
  repl (fun x ↦ ⟨x, G x⟩ₖ) (by zdef) X

lemma mem_classFunctionRestriction {G : V → V} {hG : ℒₛₑₜ-function₁[V] G} {X p : V} :
    p ∈ classFunctionRestriction G hG X ↔ ∃ x ∈ X, p = ⟨x, G x⟩ₖ :=
  repl_spec _

@[simp] lemma kpair_mem_classFunctionRestriction {G : V → V} {hG : ℒₛₑₜ-function₁[V] G}
    {X x y : V} : ⟨x, y⟩ₖ ∈ classFunctionRestriction G hG X ↔ x ∈ X ∧ y = G x := by
  simp [mem_classFunctionRestriction]

instance classFunctionRestriction.definable (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-function₁[V] (classFunctionRestriction G hG) := by
  have : ℒₛₑₜ-function₁[V] (fun x ↦ ⟨x, G x⟩ₖ) := by zdef
  unfold classFunctionRestriction
  exact repl_definable

instance classFunctionRestriction.isFunction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) :
    IsFunction (classFunctionRestriction G hG X) := by
  refine IsFunction.of_mem (X := X) (Y := range (classFunctionRestriction G hG X)) ?_
  refine mem_function.intro (fun p hp ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact kpair_mem_iff.mpr ⟨hx, mem_range_of_kpair_mem hp⟩
  · exact ⟨G x, kpair_mem_classFunctionRestriction.mpr ⟨hx, rfl⟩,
      fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩

@[simp] lemma domain_classFunctionRestriction (G : V → V) (hG : ℒₛₑₜ-function₁[V] G) (X : V) :
    domain (classFunctionRestriction G hG X) = X := by
  ext x
  simp [mem_domain_iff]

lemma classFunctionRestriction_eq_of_graph {G : V → V} (hG : ℒₛₑₜ-function₁[V] G)
    {X f : V} (hf : IsFunction f) (hd : domain f = X)
    (hv : ∀ x ∈ X, ∀ y : V, ⟨x, y⟩ₖ ∈ f ↔ y = G x) :
    f = classFunctionRestriction G hG X := by
  ext p
  constructor
  · intro hp
    obtain ⟨x, y, rfl⟩ := hf.mem_eq_kpair hp
    have hx : x ∈ X := hd ▸ mem_domain_of_kpair_mem hp
    exact kpair_mem_classFunctionRestriction.mpr ⟨hx, (hv x hx y).mp hp⟩
  · intro hp
    obtain ⟨x, hx, rfl⟩ := mem_classFunctionRestriction.mp hp
    exact (hv x hx (G x)).mpr rfl

theorem classFunctionRestriction_congr {G H : V → V}
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H) {X : V}
    (h : ∀ x ∈ X, G x = H x) :
    classFunctionRestriction G hG X = classFunctionRestriction H hH X := by
  ext p
  simp only [mem_classFunctionRestriction]
  constructor <;> (rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp [h x hx]⟩)

/-! ### Membership recursion -/

/-- Local membership-recursion graphs agree on overlaps. -/
theorem membershipRecursionGraph_coherent (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {f g x a b : V} (hf : IsMembershipRecursionGraph F f) (hg : IsMembershipRecursionGraph F g)
    (ha : ⟨x, a⟩ₖ ∈ f) (hb : ⟨x, b⟩ₖ ∈ g) : a = b := by
  suffices ∀ x f g a b : V,
      IsMembershipRecursionGraph F f → IsMembershipRecursionGraph F g →
      ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b from this x f g a b hf hg ha hb
  apply membership_induction (fun x ↦ ∀ f g a b : V,
    IsMembershipRecursionGraph F f → IsMembershipRecursionGraph F g →
    ⟨x, a⟩ₖ ∈ f → ⟨x, b⟩ₖ ∈ g → a = b) (by zdef)
  intro x ih f g a b hf hg ha hb
  have hxf := mem_domain_of_kpair_mem ha
  have hxg := mem_domain_of_kpair_mem hb
  have hSub (u v : V) (hu : IsMembershipRecursionGraph F u)
      (hv : IsMembershipRecursionGraph F v) (hxv : x ∈ domain v) : u ↾ x ⊆ v ↾ x := by
    intro p hp
    obtain ⟨hpu, y, hy, z, rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨w, hw⟩ := mem_domain_iff.mp (hv.2.1.transitive x hxv y hy)
    have he := ih y hy u v z w hu hv hpu hw
    exact kpair_mem_restrict_iff.mpr ⟨he.symm ▸ hw, hy⟩
  have he := subset_antisymm (hSub f g hf hg hxg) (hSub g f hg hf hxf)
  have ea := IsFunction.unique (hf := hf.1) ha (hf.2.2 x hxf)
  have eb := IsFunction.unique (hf := hg.1) hb (hg.2.2 x hxg)
  exact ea.trans ((congrArg F he).trans eb.symm)

theorem membershipRecursionGraph_sUnion (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {C : V} (hC : ∀ f ∈ C, IsMembershipRecursionGraph F f) :
    IsMembershipRecursionGraph F (⋃ˢ C) := by
  have hf : IsFunction (⋃ˢ C) := IsFunction.sUnion_of_coherent
    (fun f hf ↦ (hC f hf).1)
    (fun f hf g hg _ _ _ ha hb ↦ membershipRecursionGraph_coherent F hF (hC f hf) (hC g hg) ha hb)
  have hDom : ∀ x ∈ domain (⋃ˢ C), ∃ f ∈ C, x ∈ domain f := by
    intro x hx
    obtain ⟨_, hy⟩ := mem_domain_iff.mp hx
    obtain ⟨f, hfc, hxy⟩ := mem_sUnion_iff.mp hy
    exact ⟨f, hfc, mem_domain_of_kpair_mem hxy⟩
  refine ⟨hf, ⟨fun x hx y hy ↦ ?_⟩, fun x hx ↦ ?_⟩
  · obtain ⟨f, hfc, hxf⟩ := hDom x hx
    obtain ⟨_, hz⟩ := mem_domain_iff.mp ((hC f hfc).2.1.transitive x hxf y hy)
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, hfc, hz⟩)
  · obtain ⟨f, hfc, hxf⟩ := hDom x hx
    have he := restrict_eq_of_function_subset hf (subset_sUnion_of_mem hfc)
      ((hC f hfc).2.1.transitive x hxf)
    rw [← he]
    exact mem_sUnion_iff.mpr ⟨f, hfc, (hC f hfc).2.2 x hxf⟩

/-- Local solutions exist around every set via Collection and coherence. -/
theorem exists_membershipRecursionGraph (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ∀ x : V, ∃ f : V, IsMembershipRecursionGraph F f ∧ x ∈ domain f := by
  apply membership_induction (fun x ↦ ∃ f : V, IsMembershipRecursionGraph F f ∧ x ∈ domain f)
    (by zdef)
  intro x ih
  obtain ⟨B, hB⟩ := collection_of_total
    (fun y f ↦ IsMembershipRecursionGraph F f ∧ y ∈ domain f) (by zdef) ih
  let C : V := {f ∈ B ; IsMembershipRecursionGraph F f}
  have hC : ∀ f ∈ C, IsMembershipRecursionGraph F f := fun _ h ↦ (mem_sep_iff.mp h).2
  have hu := membershipRecursionGraph_sUnion F hF hC
  have hx : x ⊆ domain (⋃ˢ C) := by
    intro y hy
    obtain ⟨f, hfB, hf, hyf⟩ := hB y hy
    obtain ⟨_, hz⟩ := mem_domain_iff.mp hyf
    exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨f, mem_sep_iff.mpr ⟨hfB, hf⟩, hz⟩)
  by_cases hn : x ∈ domain (⋃ˢ C)
  · exact ⟨_, hu, hn⟩
  · exact ⟨_, membershipRecursionGraph_insert hu hx hn, by simp⟩

def IsMembershipRecursionValue (F : V → V) (x y : V) : Prop :=
  ∃ f : V, IsMembershipRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f

instance IsMembershipRecursionValue.definable (F : V → V) [hF : ℒₛₑₜ-function₁[V] F] :
    ℒₛₑₜ-relation[V] (IsMembershipRecursionValue F) := by
  unfold IsMembershipRecursionValue
  zdef

theorem existsUnique_membershipRecursionValue (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    ∃! y : V, IsMembershipRecursionValue F x y := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  obtain ⟨y, hy⟩ := mem_domain_iff.mp hx
  refine ⟨y, ⟨f, hf, hy⟩, ?_⟩
  rintro z ⟨g, hg, hz⟩
  exact membershipRecursionGraph_coherent F hF hg hf hz hy

/-- The unique class function defined by `∈`-recursion from step functional `F`. -/
noncomputable def membershipRecursion (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) : V :=
  Classical.choose! (existsUnique_membershipRecursionValue F hF x)

theorem membershipRecursion_spec (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    IsMembershipRecursionValue F x (membershipRecursion F hF x) :=
  Classical.choose!_spec (existsUnique_membershipRecursionValue F hF x)

instance membershipRecursion.definable (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ℒₛₑₜ-function₁[V] (membershipRecursion F hF) := by
  have he : (fun y x : V ↦ y = membershipRecursion F hF x) =
      (fun y x : V ↦ IsMembershipRecursionValue F x y) := by
    funext y x
    exact propext ⟨fun h ↦ h ▸ membershipRecursion_spec F hF x,
      fun h ↦ (existsUnique_membershipRecursionValue F hF x).unique h
        (membershipRecursion_spec F hF x)⟩
  change ℒₛₑₜ-relation[V] (fun y x : V ↦ y = membershipRecursion F hF x)
  rw [he]
  zdef

theorem membershipRecursionGraph_pair_iff (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    {f x y : V} (hf : IsMembershipRecursionGraph F f) (hx : x ∈ domain f) :
    ⟨x, y⟩ₖ ∈ f ↔ y = membershipRecursion F hF x := by
  have hVal : ∀ z : V, ⟨x, z⟩ₖ ∈ f → z = membershipRecursion F hF x :=
    fun z hz ↦ (existsUnique_membershipRecursionValue F hF x).unique ⟨f, hf, hz⟩
      (membershipRecursion_spec F hF x)
  refine ⟨hVal y, ?_⟩
  rintro rfl
  obtain ⟨z, hz⟩ := mem_domain_iff.mp hx
  exact hVal z hz ▸ hz

theorem membershipRecursion_eq (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    membershipRecursion F hF x =
      F (classFunctionRestriction (membershipRecursion F hF)
        (membershipRecursion.definable F hF) x) := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  have : IsFunction f := hf.1
  have hs := hf.2.1.transitive x hx
  have he : f ↾ x = classFunctionRestriction (membershipRecursion F hF)
      (membershipRecursion.definable F hF) x := by
    apply classFunctionRestriction_eq_of_graph _ (IsFunction.restrict f x)
      (by rw [domain_restrict_eq, inter_eq_right_of_subset hs])
    intro y hy z
    simp only [kpair_mem_restrict_iff, hy, and_true]
    exact membershipRecursionGraph_pair_iff F hF hf (hs y hy)
  have hv := (membershipRecursionGraph_pair_iff F hF hf hx).mp (hf.2.2 x hx)
  rw [← hv, he]

/-- `G` satisfies the `∈`-recursion equation for `F` on the class `C`. -/
def IsMembershipRecursionOn (C : V → Prop) (F G : V → V) (hG : ℒₛₑₜ-function₁[V] G) : Prop :=
  ∀ x : V, C x → G x = F (classFunctionRestriction G hG x)

theorem membershipRecursion_unique_on_class (C : V → Prop) (hC : ℒₛₑₜ-predicate[V] C)
    (hTrans : IsTransitiveClass C) (F G H : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) (hH : ℒₛₑₜ-function₁[V] H)
    (hEqG : IsMembershipRecursionOn C F G hG) (hEqH : IsMembershipRecursionOn C F H hH) :
    ∀ x : V, C x → G x = H x := by
  apply membership_induction_on_class C (fun x ↦ G x = H x) hC (by zdef) hTrans
  intro x hx ih
  exact (hEqG x hx).trans
    ((congrArg F (classFunctionRestriction_congr hG hH ih)).trans (hEqH x hx).symm)

theorem membershipRecursion_on_class (C : V → Prop) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    IsMembershipRecursionOn C F (membershipRecursion F hF) (membershipRecursion.definable F hF) :=
  fun x _ ↦ membershipRecursion_eq F hF x

theorem membershipRecursion_unique (F : V → V) (hF : ℒₛₑₜ-function₁[V] F)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    (hEq : ∀ x : V, G x = F (classFunctionRestriction G hG x)) :
    G = membershipRecursion F hF := by
  funext x
  exact membershipRecursion_unique_on_class (fun _ : V ↦ True) (by zdef)
    (fun _ _ _ _ ↦ trivial) F G _ hG (membershipRecursion.definable F hF)
    (fun x _ ↦ hEq x) (membershipRecursion_on_class _ F hF) x trivial

/-- Existence and uniqueness of `∈`-recursion on any definable transitive class `C`. -/
theorem exists_membershipRecursion_on_class (C : V → Prop) (hC : ℒₛₑₜ-predicate[V] C)
    (hTrans : IsTransitiveClass C) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) :
    ∃ G : V → V, ∃ hG : ℒₛₑₜ-function₁[V] G, IsMembershipRecursionOn C F G hG ∧
      ∀ H : V → V, ∀ hH : ℒₛₑₜ-function₁[V] H, IsMembershipRecursionOn C F H hH →
        ∀ x : V, C x → G x = H x :=
  ⟨membershipRecursion F hF, membershipRecursion.definable F hF,
    membershipRecursion_on_class C F hF,
    fun H hH he ↦ membershipRecursion_unique_on_class C hC hTrans F _ H _ hH
      (membershipRecursion_on_class C F hF) he⟩

theorem membershipRecursionGraph_unique (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) {f g : V}
    (hf : IsMembershipRecursionGraph F f) (hg : IsMembershipRecursionGraph F g)
    (hd : domain f = domain g) : f = g := by
  have ef := classFunctionRestriction_eq_of_graph (membershipRecursion.definable F hF) hf.1 rfl
    (fun _ hx _ ↦ membershipRecursionGraph_pair_iff F hF hf hx)
  have eg := classFunctionRestriction_eq_of_graph (membershipRecursion.definable F hF) hg.1 rfl
    (fun _ hx _ ↦ membershipRecursionGraph_pair_iff F hF hg hx)
  rw [ef, eg, hd]

theorem existsUnique_membershipRecursionGraph_on_closure (F : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (x : V) :
    ∃! f : V, IsMembershipRecursionGraph F f ∧
      domain f = TransitiveClosure.transClosure ({x} : V) := by
  obtain ⟨f, hf, hx⟩ := exists_membershipRecursionGraph F hF x
  have hs : TransitiveClosure.transClosure ({x} : V) ⊆ domain f :=
    TransitiveClosure.transClosure_minimal hf.2.1 (by simpa using hx)
  have hr := membershipRecursionGraph_restrict hf inferInstance hs
  refine ⟨_, hr, fun g hg ↦ membershipRecursionGraph_unique F hF hg.1 hr.1 (hg.2.trans hr.2.symm)⟩

end ClassFunctionRestriction

/-! ### Hereditary classes -/

section HereditaryClassZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

open Classical in
/-- Two-valued step function (`1` for acceptance, `0` for rejection) used to define the hereditary
part of a class `P` by `∈`-recursion. -/
noncomputable def hereditaryClassStep (P : V → Prop) (r : V) : V :=
  if P (domain r) ∧ (∀ y ∈ domain r, ⟨y, (1 : V)⟩ₖ ∈ r) then 1 else 0

instance hereditaryClassStep.definable (P : V → Prop) [hP : ℒₛₑₜ-predicate[V] P] :
    ℒₛₑₜ-function₁[V] (hereditaryClassStep P) := by
  have hd : ℒₛₑₜ-relation[V] (fun y r : V ↦
      ((P (domain r) ∧ ∀ z ∈ domain r, ⟨z, (1 : V)⟩ₖ ∈ r) ∧ y = 1) ∨
      (¬ (P (domain r) ∧ ∀ z ∈ domain r, ⟨z, (1 : V)⟩ₖ ∈ r) ∧ y = 0)) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = hereditaryClassStep P (v 1) ↔ _
  unfold hereditaryClassStep
  split_ifs <;> simp_all

lemma hereditaryClassStep_eq_one_iff (P : V → Prop) (r : V) :
    hereditaryClassStep P r = 1 ↔ P (domain r) ∧ ∀ y ∈ domain r, ⟨y, (1 : V)⟩ₖ ∈ r := by
  unfold hereditaryClassStep
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · refine ⟨fun h01 ↦ ?_, fun hh ↦ (h hh).elim⟩
    have h0 : (∅ : V) ∈ (1 : V) := by rw [one_def']; simp
    rw [← h01, zero_def] at h0
    exact (not_mem_empty h0).elim

end HereditaryClassZ

section HereditaryClassZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def hereditaryClassValue (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) : V → V :=
  membershipRecursion (hereditaryClassStep P) (hereditaryClassStep.definable P)

instance hereditaryClassValue.definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ℒₛₑₜ-function₁[V] (hereditaryClassValue P hP) :=
  membershipRecursion.definable _ _

theorem hereditaryClassValue_two_valued (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) :
    hereditaryClassValue P hP x = 0 ∨ hereditaryClassValue P hP x = 1 := by
  unfold hereditaryClassValue
  rw [membershipRecursion_eq]
  unfold hereditaryClassStep
  split_ifs <;> simp

/-- The hereditary part of a definable class `P`: sets in `P` whose transitive members are all in
`P`. -/
def hereditaryClass (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) : Prop :=
  hereditaryClassValue P hP x = 1

instance hereditaryClass.definable (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ℒₛₑₜ-predicate[V] (hereditaryClass P hP) := by
  unfold hereditaryClass
  zdef

theorem hereditaryClass_iff (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) (x : V) :
    hereditaryClass P hP x ↔ P x ∧ ∀ y ∈ x, hereditaryClass P hP y := by
  unfold hereditaryClass hereditaryClassValue
  rw [membershipRecursion_eq, hereditaryClassStep_eq_one_iff, domain_classFunctionRestriction]
  simp only [kpair_mem_classFunctionRestriction]
  exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hym ↦ (hy y hym).2.symm⟩,
    fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hym ↦ ⟨hym, (hy y hym).symm⟩⟩⟩

theorem hereditaryClass_subset (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ∀ x : V, hereditaryClass P hP x → P x :=
  fun x hx ↦ ((hereditaryClass_iff P hP x).mp hx).1

theorem hereditaryClass_isTransitive (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    IsTransitiveClass (hereditaryClass P hP) :=
  fun x hx ↦ ((hereditaryClass_iff P hP x).mp hx).2

theorem hereditaryClass_unique (P Q : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) (hQ : ℒₛₑₜ-predicate[V] Q)
    (hEq : ∀ x : V, Q x ↔ P x ∧ ∀ y ∈ x, Q y) : Q = hereditaryClass P hP := by
  have hDef : ℒₛₑₜ-predicate[V] (fun x ↦ Q x ↔ hereditaryClass P hP x) := by clear hEq; zdef
  have hall : ∀ x : V, Q x ↔ hereditaryClass P hP x := by
    apply membership_induction (fun x ↦ Q x ↔ hereditaryClass P hP x) hDef
    intro x ih
    rw [hEq x, hereditaryClass_iff]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hym ↦ (ih y hym).mp (hy y hym)⟩,
      fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hym ↦ (ih y hym).mpr (hy y hym)⟩⟩
  funext x
  exact propext (hall x)

theorem existsUnique_hereditaryClass (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    ∃! Q : V → Prop, (ℒₛₑₜ-predicate[V] Q) ∧ ∀ x : V, Q x ↔ P x ∧ ∀ y ∈ x, Q y :=
  ⟨hereditaryClass P hP, ⟨hereditaryClass.definable P hP, hereditaryClass_iff P hP⟩,
    fun Q hQ ↦ hereditaryClass_unique P Q hP hQ.1 hQ.2⟩

/-- `hereditaryClass P` is the greatest definable transitive subclass of `P`. -/
theorem hereditaryClass_greatest (P Q : V → Prop)
    (hP : ℒₛₑₜ-predicate[V] P) (hQ : ℒₛₑₜ-predicate[V] Q)
    (hT : IsTransitiveClass Q) (hSub : ∀ x : V, Q x → P x) :
    ∀ x : V, Q x → hereditaryClass P hP x := by
  apply membership_induction_on_class Q (hereditaryClass P hP) hQ
    (hereditaryClass.definable P hP) hT
  intro x hx ih
  exact (hereditaryClass_iff P hP x).mpr ⟨hSub x hx, ih⟩

theorem hereditaryClass_iff_of_isTransitive (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (hT : IsTransitiveClass P) (x : V) : hereditaryClass P hP x ↔ P x :=
  ⟨hereditaryClass_subset P hP x, hereditaryClass_greatest P P hP hP hT (fun _ h ↦ h) x⟩

@[simp] theorem hereditaryClass_empty_iff (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P) :
    hereditaryClass P hP ∅ ↔ P ∅ := by
  rw [hereditaryClass_iff]
  simp

end HereditaryClassZF

end FFL.FirstOrder.SetTheory
