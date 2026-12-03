module

public import Foundation.FirstOrder.SetTheory.Real.Integer

/-!
# General topology and countable product spaces

This file develops point-set topology inside `ZF`: topological spaces `Topology.mk X τ`, Hausdorff
spaces, closed sets, neighborhoods, sequences and limits, closures, derived sets, perfect sets,
dense sets and separability, discrete topologies, bases, subbases, second-countability, countable
pairing and finite-sequence coding on `ω`, product spaces, Cantor space `2 ^ ω`, and Baire space
`ω ^ ω`.

## References

- [Jec03, Chapter 4]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-- Fast definability tactic for set-theoretic goals that skips the global `@[simp]` set. -/
scoped macro "set_definability" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Replacement-built function graphs -/

/-- The graph `{⟨x, F x⟩ₖ | x ∈ X}` of a definable unary operation `F` on `X`, built by
Replacement. -/
noncomputable def funOfRepl (X : V) (F : V → V) (hF : ℒₛₑₜ-function₁[V] F) : V :=
  repl (fun x ↦ ⟨x, F x⟩ₖ) (by have := hF; set_definability) X

lemma mem_funOfRepl_iff {X p : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F} :
    p ∈ funOfRepl X F hF ↔ ∃ x ∈ X, p = ⟨x, F x⟩ₖ := by
  simp [funOfRepl]

@[simp] lemma kpair_mem_funOfRepl_iff {X x y : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F} :
    ⟨x, y⟩ₖ ∈ funOfRepl X F hF ↔ x ∈ X ∧ y = F x := by
  rw [mem_funOfRepl_iff]
  constructor
  · rintro ⟨x', hx', hEq⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩; exact ⟨x, hx, rfl⟩

lemma kpair_mem_of_mem_function {f X Y x : V} (hf : f ∈ Y ^ X) (hx : x ∈ X) :
    ⟨x, f ‘ x⟩ₖ ∈ f := by
  have : IsFunction f := IsFunction.of_mem hf
  exact (IsFunction.value_eq_iff_kpair_mem (domain_eq_of_mem_function hf ▸ hx)).mp rfl

lemma funOfRepl_mem_function {X Y : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F}
    (hmap : ∀ x ∈ X, F x ∈ Y) : funOfRepl X F hF ∈ Y ^ X := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_funOfRepl_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hx, hmap x hx⟩
  · intro x hx
    exact ExistsUnique.intro (F x) (kpair_mem_funOfRepl_iff.mpr ⟨hx, rfl⟩)
      fun _ hy ↦ (kpair_mem_funOfRepl_iff.mp hy).2

lemma isFunction_funOfRepl {X : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F} :
    IsFunction (funOfRepl X F hF) :=
  IsFunction.of_mem (funOfRepl_mem_function fun x hx ↦ (repl_spec hF).mpr ⟨x, hx, rfl⟩)

@[simp] lemma domain_funOfRepl {X : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F} :
    domain (funOfRepl X F hF) = X := by
  ext x
  simp only [mem_domain_iff, kpair_mem_funOfRepl_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨F x, hx, rfl⟩⟩

lemma value_funOfRepl {X x : V} {F : V → V} {hF : ℒₛₑₜ-function₁[V] F} (hx : x ∈ X) :
    (funOfRepl X F hF) ‘ x = F x := by
  have : IsFunction (funOfRepl X F hF) := isFunction_funOfRepl
  have hdom : domain (funOfRepl X F hF) = X := domain_funOfRepl
  exact (IsFunction.value_eq_iff_kpair_mem (hdom.symm ▸ hx)).mpr
    (kpair_mem_funOfRepl_iff.mpr ⟨hx, rfl⟩)

/-! ### Topological spaces, Hausdorff spaces, closed sets, and neighborhoods -/

namespace Topology

/-- A topological space is encoded as the Kuratowski pair `⟨space, topology⟩ₖ`. -/
noncomputable def mk (X τ : V) : V := ⟨X, τ⟩ₖ

/-- Underlying set of a topological space. -/
noncomputable def space (T : V) : V := kpair.π₁ T

/-- Family of open sets of a topological space. -/
noncomputable def topology (T : V) : V := kpair.π₂ T

instance mk.definable : ℒₛₑₜ-function₂[V] mk := by unfold mk; set_definability
instance space.definable : ℒₛₑₜ-function₁[V] space := by unfold space; set_definability
instance topology.definable : ℒₛₑₜ-function₁[V] topology := by unfold topology; set_definability

@[simp] lemma space_mk (X τ : V) : space (mk X τ) = X := by simp [mk, space]
@[simp] lemma topology_mk (X τ : V) : topology (mk X τ) = τ := by simp [mk, topology]

end Topology

/-- `τ` is a topology on `X`. -/
def IsTopologyOn (τ X : V) : Prop :=
  τ ⊆ ℘ X ∧ (∅ : V) ∈ τ ∧ X ∈ τ ∧
  (∀ 𝒰 ∈ ℘ τ, ⋃ˢ 𝒰 ∈ τ) ∧
  (∀ U ∈ τ, ∀ W ∈ τ, U ∩ W ∈ τ)

instance IsTopologyOn.definable : ℒₛₑₜ-relation[V] IsTopologyOn := by
  unfold IsTopologyOn; set_definability

namespace IsTopologyOn

lemma subset_power {τ X : V} (h : IsTopologyOn τ X) : τ ⊆ ℘ X := h.1
lemma empty_mem {τ X : V} (h : IsTopologyOn τ X) : (∅ : V) ∈ τ := h.2.1
lemma space_mem {τ X : V} (h : IsTopologyOn τ X) : X ∈ τ := h.2.2.1
lemma sUnion_mem {τ X 𝒰 : V} (h : IsTopologyOn τ X) (h𝒰 : 𝒰 ⊆ τ) : ⋃ˢ 𝒰 ∈ τ :=
  h.2.2.2.1 𝒰 (mem_power_iff.mpr h𝒰)
lemma inter_mem {τ X U W : V} (h : IsTopologyOn τ X) (hU : U ∈ τ) (hW : W ∈ τ) : U ∩ W ∈ τ :=
  h.2.2.2.2 U hU W hW
lemma member_subset_space {τ X U : V} (h : IsTopologyOn τ X) (hU : U ∈ τ) : U ⊆ X :=
  mem_power_iff.mp (h.subset_power U hU)

end IsTopologyOn

/-- `T` is a topological space `⟨X, τ⟩ₖ` where `τ` is a topology on `X`. -/
def IsTopologicalSpace (T : V) : Prop :=
  IsTopologyOn (Topology.topology T) (Topology.space T)

instance IsTopologicalSpace.definable : ℒₛₑₜ-predicate[V] IsTopologicalSpace := by
  unfold IsTopologicalSpace; set_definability

namespace IsTopologicalSpace

lemma isTopologyOn {T : V} (h : IsTopologicalSpace T) :
    IsTopologyOn (Topology.topology T) (Topology.space T) := h
lemma empty_mem_topology {T : V} (h : IsTopologicalSpace T) : (∅ : V) ∈ Topology.topology T :=
  h.empty_mem
lemma space_mem_topology {T : V} (h : IsTopologicalSpace T) :
    Topology.space T ∈ Topology.topology T := h.space_mem
lemma member_subset_space {T U : V} (h : IsTopologicalSpace T) (hU : U ∈ Topology.topology T) :
    U ⊆ Topology.space T := h.isTopologyOn.member_subset_space hU

lemma open_of_local {T U : V} (hT : IsTopologicalSpace T)
    (hloc : ∀ x ∈ U, ∃ O ∈ Topology.topology T, x ∈ O ∧ O ⊆ U) :
    U ∈ Topology.topology T := by
  let 𝒰 : V := {O ∈ Topology.topology T ; O ⊆ U}
  have hEq : U = ⋃ˢ 𝒰 := by
    ext x
    constructor
    · intro hx
      obtain ⟨O, hO, hxO, hOU⟩ := hloc x hx
      exact mem_sUnion_iff.mpr ⟨O, mem_sep_iff.mpr ⟨hO, hOU⟩, hxO⟩
    · intro hx
      obtain ⟨O, hO, hxO⟩ := mem_sUnion_iff.mp hx
      exact (mem_sep_iff.mp hO).2 x hxO
  rw [hEq]
  exact hT.sUnion_mem sep_subset

end IsTopologicalSpace

/-- `T` is Hausdorff: distinct points admit disjoint open neighborhoods. -/
def IsHausdorff (T : V) : Prop :=
  ∀ x ∈ Topology.space T, ∀ y ∈ Topology.space T, x ≠ y →
    ∃ U ∈ Topology.topology T, x ∈ U ∧ ∃ W ∈ Topology.topology T, y ∈ W ∧ U ∩ W = ∅

instance IsHausdorff.definable : ℒₛₑₜ-predicate[V] IsHausdorff := by
  unfold IsHausdorff; set_definability

/-- `A` is closed in `T`. -/
def IsClosed (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ Topology.space T \ A ∈ Topology.topology T

instance IsClosed.definable : ℒₛₑₜ-relation[V] IsClosed := by unfold IsClosed; set_definability

lemma IsTopologicalSpace.closed_space {T : V} (hT : IsTopologicalSpace T) :
    IsClosed T (Topology.space T) :=
  ⟨subset_refl _, by
    have : Topology.space T \ Topology.space T = ∅ := by ext x; simp
    rw [this]; exact hT.empty_mem_topology⟩

lemma IsTopologicalSpace.closed_empty {T : V} (hT : IsTopologicalSpace T) : IsClosed T ∅ :=
  ⟨empty_subset _, by
    have : Topology.space T \ ∅ = Topology.space T := by ext x; simp
    rw [this]; exact hT.space_mem_topology⟩

lemma IsTopologicalSpace.closed_inter {T A B : V} (hT : IsTopologicalSpace T)
    (hA : IsClosed T A) (hB : IsClosed T B) : IsClosed T (A ∩ B) := by
  refine ⟨fun x hx ↦ hA.1 x (mem_inter_iff.mp hx).1, ?_⟩
  have hEq : Topology.space T \ (A ∩ B) =
      (Topology.space T \ A) ∪ (Topology.space T \ B) := by
    ext x; simp only [mem_sdiff_iff, mem_inter_iff, mem_union_iff]; tauto
  rw [hEq]
  let 𝒰 : V := {Topology.space T \ A, Topology.space T \ B}
  have hU : (Topology.space T \ A) ∪ (Topology.space T \ B) = ⋃ˢ 𝒰 := by
    ext x; simp [𝒰]
  rw [hU]
  exact hT.sUnion_mem fun W hW ↦ by
    simp only [𝒰, mem_insert, mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact hA.2
    · exact hB.2

lemma IsTopologicalSpace.closed_sInter {T ℱ : V} (hT : IsTopologicalSpace T)
    (hne : IsNonempty ℱ) (hℱ : ∀ C ∈ ℱ, IsClosed T C) : IsClosed T (⋂ˢ ℱ) := by
  obtain ⟨C₀, hC₀⟩ := hne.nonempty
  refine ⟨fun x hx ↦ (hℱ C₀ hC₀).1 x ((mem_sInter_iff.mp hx).2 C₀ hC₀), ?_⟩
  let 𝒰 : V := {O ∈ Topology.topology T ; ∃ C ∈ ℱ, O = Topology.space T \ C}
  have hEq : Topology.space T \ ⋂ˢ ℱ = ⋃ˢ 𝒰 := by
    ext x
    simp only [mem_sdiff_iff, mem_sInter_iff, mem_sUnion_iff, 𝒰, mem_sep_iff]
    constructor
    · rintro ⟨hxX, hNot⟩
      have hNotAll : ¬ ∀ C ∈ ℱ, x ∈ C := fun hall ↦ hNot ⟨hne, hall⟩
      push Not at hNotAll
      obtain ⟨C, hC, hxC⟩ := hNotAll
      exact ⟨Topology.space T \ C, ⟨(hℱ C hC).2, C, hC, rfl⟩,
        mem_sdiff_iff.mpr ⟨hxX, hxC⟩⟩
    · rintro ⟨O, ⟨_, C, hC, rfl⟩, hxO⟩
      obtain ⟨hxX, hxC⟩ := mem_sdiff_iff.mp hxO
      exact ⟨hxX, fun hall ↦ hxC (hall.2 C hC)⟩
  rw [hEq]
  exact hT.sUnion_mem sep_subset

lemma IsHausdorff.closed_singleton {T x : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hx : x ∈ Topology.space T) : IsClosed T {x} := by
  refine ⟨fun y hy ↦ mem_singleton_iff.mp hy ▸ hx, hT.open_of_local fun y hy ↦ ?_⟩
  obtain ⟨hyX, hyx⟩ := mem_sdiff_iff.mp hy
  have hne : y ≠ x := fun h ↦ hyx (mem_singleton_iff.mpr h)
  obtain ⟨U, hU, hyU, W, _, hxW, hUW⟩ := hHaus y hyX x hx hne
  refine ⟨U, hU, hyU, fun z hz ↦ mem_sdiff_iff.mpr ⟨hT.member_subset_space hU z hz, fun hzx ↦ ?_⟩⟩
  have hEq : z = x := mem_singleton_iff.mp hzx
  have hmem : x ∈ U ∩ W := mem_inter_iff.mpr ⟨hEq ▸ hz, hxW⟩
  rw [hUW] at hmem; exact not_mem_empty hmem

/-- `U` is a neighborhood of `x` in `T`. -/
def IsNeighborhood (T x U : V) : Prop :=
  U ⊆ Topology.space T ∧ ∃ O ∈ Topology.topology T, x ∈ O ∧ O ⊆ U

instance IsNeighborhood.definable : ℒₛₑₜ-relation₃[V] IsNeighborhood := by
  unfold IsNeighborhood; set_definability

lemma IsNeighborhood.mem {T x U : V} (h : IsNeighborhood T x U) : x ∈ U := by
  obtain ⟨_, O, _, hxO, hOU⟩ := h; exact hOU x hxO

lemma IsNeighborhood.of_open {T x U : V} (hT : IsTopologicalSpace T)
    (hU : U ∈ Topology.topology T) (hx : x ∈ U) : IsNeighborhood T x U :=
  ⟨hT.member_subset_space hU, U, hU, hx, subset_refl _⟩

/-! ### Sequences and convergence -/

/-- `s` is an `ω`-sequence in `T`. -/
def IsSequenceIn (T s : V) : Prop := s ∈ Topology.space T ^ (ω : V)

instance IsSequenceIn.definable : ℒₛₑₜ-relation[V] IsSequenceIn := by
  unfold IsSequenceIn; set_definability

lemma IsSequenceIn.value_mem_space {T s n : V} (h : IsSequenceIn T s) (hn : n ∈ (ω : V)) :
    s ‘ n ∈ Topology.space T :=
  range_subset_of_mem_function h _ (value_mem_range h hn)

/-- The `i`-th coordinate sequence `n ↦ (s ‘ n) ‘ i`. -/
noncomputable def coordinateSequence (s i : V) : V :=
  funOfRepl (ω : V) (fun n ↦ (s ‘ n) ‘ i) (by set_definability)

instance coordinateSequence.definable : ℒₛₑₜ-function₂[V] coordinateSequence := by
  have h : (fun c s i : V ↦ c = coordinateSequence s i) =
      fun c s i ↦ ∀ p, p ∈ c ↔ ∃ n ∈ (ω : V), p = ⟨n, (s ‘ n) ‘ i⟩ₖ := by
    funext c s i
    exact propext (by simp only [mem_ext_iff, coordinateSequence, mem_funOfRepl_iff])
  change ℒₛₑₜ-relation₃[V] (fun c s i ↦ c = coordinateSequence s i)
  rw [h]; set_definability

lemma coordinateSequence_value (s i : V) {n : V} (hn : n ∈ (ω : V)) :
    (coordinateSequence s i) ‘ n = (s ‘ n) ‘ i :=
  value_funOfRepl hn

lemma coordinateSequence_mem_function {s i Y : V}
    (hmap : ∀ n ∈ (ω : V), (s ‘ n) ‘ i ∈ Y) : coordinateSequence s i ∈ Y ^ (ω : V) :=
  funOfRepl_mem_function hmap

/-- `s` converges to `x` in `T`. -/
def IsSequenceLimit (T s x : V) : Prop :=
  IsSequenceIn T s ∧ x ∈ Topology.space T ∧
  ∀ U ∈ Topology.topology T, x ∈ U →
    ∃ N ∈ (ω : V), ∀ n ∈ (ω : V), N ⊆ n → s ‘ n ∈ U

instance IsSequenceLimit.definable : ℒₛₑₜ-relation₃[V] IsSequenceLimit := by
  unfold IsSequenceLimit; set_definability

/-- `s` has a limit in `T`. -/
def HasSequenceLimit (T s : V) : Prop := ∃ x, IsSequenceLimit T s x

instance HasSequenceLimit.definable : ℒₛₑₜ-relation[V] HasSequenceLimit := by
  unfold HasSequenceLimit; set_definability

lemma IsHausdorff.sequenceLimit_unique {T s x y : V} (hT : IsHausdorff T)
    (hx : IsSequenceLimit T s x) (hy : IsSequenceLimit T s y) : x = y := by
  by_contra hne
  obtain ⟨U, hU, hxU, W, hW, hyW, hUW⟩ := hT x hx.2.1 y hy.2.1 hne
  obtain ⟨N, hNω, hNU⟩ := hx.2.2 U hU hxU
  obtain ⟨M, hMω, hMW⟩ := hy.2.2 W hW hyW
  have : IsOrdinal N := IsOrdinal.nat hNω
  have : IsOrdinal M := IsOrdinal.nat hMω
  rcases IsOrdinal.subset_or_supset (α := N) (β := M) with hNM | hMN
  · have hmem : s ‘ M ∈ U ∩ W := mem_inter_iff.mpr ⟨hNU M hMω hNM, hMW M hMω (subset_refl M)⟩
    rw [hUW] at hmem; exact not_mem_empty hmem
  · have hmem : s ‘ N ∈ U ∩ W := mem_inter_iff.mpr ⟨hNU N hNω (subset_refl N), hMW N hNω hMN⟩
    rw [hUW] at hmem; exact not_mem_empty hmem

lemma IsSequenceLimit.mem_closed_of_eventually_mem {T s x C : V}
    (hx : IsSequenceLimit T s x) (hC : IsClosed T C)
    (hTail : ∃ N ∈ (ω : V), ∀ n ∈ (ω : V), N ⊆ n → s ‘ n ∈ C) : x ∈ C := by
  by_contra hxC
  obtain ⟨N, hNω, hNTail⟩ := hTail
  have hxOpen : x ∈ Topology.space T \ C := mem_sdiff_iff.mpr ⟨hx.2.1, hxC⟩
  obtain ⟨M, hMω, hMOpen⟩ := hx.2.2 (Topology.space T \ C) hC.2 hxOpen
  have : IsOrdinal N := IsOrdinal.nat hNω
  have : IsOrdinal M := IsOrdinal.nat hMω
  rcases IsOrdinal.subset_or_supset (α := N) (β := M) with hNM | hMN
  · exact (mem_sdiff_iff.mp (hMOpen M hMω (subset_refl M))).2 (hNTail M hMω hNM)
  · exact (mem_sdiff_iff.mp (hMOpen N hNω hMN)).2 (hNTail N hNω (subset_refl N))

/-- The unique limit of `s` in a Hausdorff space `T` (or `∅` if `T` is not Hausdorff or `s` has no
limit). -/
noncomputable def sequenceLimit (T s : V) : V := by
  classical
  exact if h : IsHausdorff T ∧ HasSequenceLimit T s then Classical.choose h.2 else ∅

lemma sequenceLimit_spec {T s : V} (hT : IsHausdorff T) (hs : HasSequenceLimit T s) :
    IsSequenceLimit T s (sequenceLimit T s) := by
  classical
  have h : IsHausdorff T ∧ HasSequenceLimit T s := ⟨hT, hs⟩
  have hdef : sequenceLimit T s = Classical.choose h.2 := by simp [sequenceLimit, h]
  rw [hdef]
  exact Classical.choose_spec h.2

lemma sequenceLimit_eq_of_isSequenceLimit {T s x : V} (hT : IsHausdorff T)
    (hx : IsSequenceLimit T s x) : sequenceLimit T s = x :=
  hT.sequenceLimit_unique (sequenceLimit_spec hT ⟨x, hx⟩) hx

lemma sequenceLimit_eq_iff (T s x : V) :
    x = sequenceLimit T s ↔
      (IsHausdorff T ∧ IsSequenceLimit T s x) ∨
        (¬ (IsHausdorff T ∧ HasSequenceLimit T s) ∧ x = ∅) := by
  classical
  by_cases h : IsHausdorff T ∧ HasSequenceLimit T s
  · have hdef : sequenceLimit T s = Classical.choose h.2 := by simp [sequenceLimit, h]
    rw [hdef]
    constructor
    · rintro rfl; exact Or.inl ⟨h.1, Classical.choose_spec h.2⟩
    · rintro (⟨_, hx⟩ | ⟨hnot, _⟩)
      · exact h.1.sequenceLimit_unique hx (Classical.choose_spec h.2)
      · exact (hnot h).elim
  · have hdef : sequenceLimit T s = ∅ := by simp [sequenceLimit, h]
    rw [hdef]
    constructor
    · intro hx; exact Or.inr ⟨h, hx⟩
    · rintro (⟨hH, hx⟩ | ⟨_, hx⟩)
      · exact (h ⟨hH, x, hx⟩).elim
      · exact hx

instance sequenceLimit.definable : ℒₛₑₜ-function₂[V] sequenceLimit := by
  have h : (fun x T s : V ↦ x = sequenceLimit T s) =
      fun x T s ↦ (IsHausdorff T ∧ IsSequenceLimit T s x) ∨
        (¬ (IsHausdorff T ∧ HasSequenceLimit T s) ∧ x = ∅) := by
    funext x T s; exact propext (sequenceLimit_eq_iff T s x)
  change ℒₛₑₜ-relation₃[V] (fun x T s ↦ x = sequenceLimit T s)
  rw [h]; set_definability

/-! ### Closure, limit points, derived sets, perfect sets, and density -/

/-- Closed supersets of `A ∩ X` in `T`. -/
noncomputable def closedSupersets (T A : V) : V :=
  {C ∈ ℘ (Topology.space T) ; A ∩ Topology.space T ⊆ C ∧ IsClosed T C}

instance closedSupersets.definable : ℒₛₑₜ-function₂[V] closedSupersets := by
  have h : (fun S T A : V ↦ S = closedSupersets T A) =
      fun S T A ↦ ∀ C, C ∈ S ↔ C ∈ ℘ (Topology.space T) ∧
        A ∩ Topology.space T ⊆ C ∧ IsClosed T C := by
    funext S T A; exact propext (by simp only [mem_ext_iff, closedSupersets, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun S T A ↦ S = closedSupersets T A)
  rw [h]; set_definability

/-- Closure of `A` in `T`: the intersection of all closed supersets of `A ∩ X`. -/
noncomputable def closure (T A : V) : V := ⋂ˢ closedSupersets T A

instance closure.definable : ℒₛₑₜ-function₂[V] closure := by unfold closure; set_definability

lemma closedSupersets_nonempty {T A : V} (hT : IsTopologicalSpace T) :
    IsNonempty (closedSupersets T A) :=
  ⟨Topology.space T, mem_sep_iff.mpr
    ⟨mem_power_iff.mpr (subset_refl _), fun _ hx ↦ (mem_inter_iff.mp hx).2, hT.closed_space⟩⟩

lemma closure_isClosed {T A : V} (hT : IsTopologicalSpace T) : IsClosed T (closure T A) :=
  hT.closed_sInter (closedSupersets_nonempty hT) fun _ hC ↦ (mem_sep_iff.mp hC).2.2

lemma subset_closure {T A : V} (hT : IsTopologicalSpace T) (hA : A ⊆ Topology.space T) :
    A ⊆ closure T A := fun x hx ↦
  mem_sInter_iff.mpr ⟨closedSupersets_nonempty hT, fun _ hC ↦
    (mem_sep_iff.mp hC).2.1 x (mem_inter_iff.mpr ⟨hx, hA x hx⟩)⟩

lemma closure_minimal {T A C : V}
    (hAC : A ∩ Topology.space T ⊆ C) (hC : IsClosed T C) : closure T A ⊆ C := fun _ hx ↦
  (mem_sInter_iff.mp hx).2 C
    (mem_sep_iff.mpr ⟨mem_power_iff.mpr hC.1, hAC, hC⟩)

lemma closure_eq_self_of_isClosed {T A : V} (hT : IsTopologicalSpace T) (hA : IsClosed T A) :
    closure T A = A :=
  subset_antisymm (closure_minimal (fun _ hx ↦ (mem_inter_iff.mp hx).1) hA)
    (subset_closure hT hA.1)

lemma closure_mono {T A B : V} (hT : IsTopologicalSpace T) (hAB : A ⊆ B) :
    closure T A ⊆ closure T B :=
  closure_minimal (fun x hx ↦
    mem_sInter_iff.mpr ⟨closedSupersets_nonempty hT, fun _ hC ↦
      (mem_sep_iff.mp hC).2.1 x
        (mem_inter_iff.mpr ⟨hAB x (mem_inter_iff.mp hx).1, (mem_inter_iff.mp hx).2⟩)⟩)
    (closure_isClosed hT)

lemma mem_closure_iff {T A x : V} (hT : IsTopologicalSpace T) :
    x ∈ closure T A ↔
      x ∈ Topology.space T ∧ ∀ O ∈ Topology.topology T, x ∈ O → IsNonempty (O ∩ A) := by
  constructor
  · intro hx
    refine ⟨(closure_isClosed hT).1 x hx, fun O hO hxO ↦ ?_⟩
    by_contra hEmpty
    have hC : IsClosed T (Topology.space T \ O) :=
      ⟨fun _ hz ↦ (mem_sdiff_iff.mp hz).1, by
        have hEq : Topology.space T \ (Topology.space T \ O) = O := by
          ext z; simp only [mem_sdiff_iff]
          exact ⟨fun ⟨_, hn⟩ ↦ by by_contra h; exact hn ⟨‹_›, h⟩,
            fun hz ↦ ⟨hT.member_subset_space hO z hz, fun h ↦ h.2 hz⟩⟩
        rw [hEq]; exact hO⟩
    have hsub : A ∩ Topology.space T ⊆ Topology.space T \ O := fun z hz ↦
      mem_sdiff_iff.mpr ⟨(mem_inter_iff.mp hz).2, fun hzO ↦
        hEmpty ⟨z, mem_inter_iff.mpr ⟨hzO, (mem_inter_iff.mp hz).1⟩⟩⟩
    exact (mem_sdiff_iff.mp (closure_minimal hsub hC x hx)).2 hxO
  · rintro ⟨hxX, hmeet⟩
    refine mem_sInter_iff.mpr ⟨closedSupersets_nonempty hT, fun C hC ↦ ?_⟩
    obtain ⟨_, hAC, hCclosed⟩ := mem_sep_iff.mp hC
    by_contra hxC
    obtain ⟨z, hz⟩ := hmeet (Topology.space T \ C) hCclosed.2 (mem_sdiff_iff.mpr ⟨hxX, hxC⟩)
    obtain ⟨hzSC, hzA⟩ := mem_inter_iff.mp hz
    obtain ⟨hzX, hzNotC⟩ := mem_sdiff_iff.mp hzSC
    exact hzNotC (hAC z (mem_inter_iff.mpr ⟨hzA, hzX⟩))

/-- `x` is a limit point (accumulation point) of `A` in `T`. -/
def IsLimitPoint (T A x : V) : Prop :=
  x ∈ Topology.space T ∧ ∀ U, IsNeighborhood T x U → IsNonempty (U ∩ (A \ {x}))

instance IsLimitPoint.definable : ℒₛₑₜ-relation₃[V] IsLimitPoint := by
  unfold IsLimitPoint; set_definability

lemma exists_isolating_open_of_not_limitPoint {T A x : V}
    (hx : x ∈ Topology.space T) (hNot : ¬ IsLimitPoint T A x) :
    ∃ O ∈ Topology.topology T, x ∈ O ∧ ∀ y ∈ O, y ∈ A → y = x := by
  have h1 : ∃ U, IsNeighborhood T x U ∧ ¬ IsNonempty (U ∩ (A \ {x})) := by
    by_contra hall
    push Not at hall
    exact hNot ⟨hx, hall⟩
  obtain ⟨U, ⟨_, O, hO, hxO, hOU⟩, hEmpty⟩ := h1
  refine ⟨O, hO, hxO, fun y hyO hyA ↦ ?_⟩
  by_contra hyx
  exact hEmpty ⟨y, mem_inter_iff.mpr
    ⟨hOU y hyO, mem_sdiff_iff.mpr ⟨hyA, mem_singleton_iff.not.mpr hyx⟩⟩⟩

/-- The derived set `A'` of limit points of `A` in `T`. -/
noncomputable def derivedSet (T A : V) : V := {x ∈ Topology.space T ; IsLimitPoint T A x}

@[simp] lemma mem_derivedSet_iff {T A x : V} : x ∈ derivedSet T A ↔ IsLimitPoint T A x := by
  simp [derivedSet, IsLimitPoint]

instance derivedSet.definable : ℒₛₑₜ-function₂[V] derivedSet := by
  have h : (fun D T A : V ↦ D = derivedSet T A) =
      fun D T A ↦ ∀ x, x ∈ D ↔ IsLimitPoint T A x := by
    funext D T A; exact propext (by simp only [mem_ext_iff, mem_derivedSet_iff])
  change ℒₛₑₜ-relation₃[V] (fun D T A ↦ D = derivedSet T A)
  rw [h]; set_definability

lemma IsClosed.derivedSet_subset {T A : V} (hT : IsTopologicalSpace T) (hA : IsClosed T A) :
    derivedSet T A ⊆ A := fun x hx ↦ by
  have hlim := mem_derivedSet_iff.mp hx
  by_contra hxA
  have hN : IsNeighborhood T x (Topology.space T \ A) :=
    IsNeighborhood.of_open hT hA.2 (mem_sdiff_iff.mpr ⟨hlim.1, hxA⟩)
  obtain ⟨y, hy⟩ := hlim.2 _ hN
  exact (mem_sdiff_iff.mp (mem_inter_iff.mp hy).1).2 (mem_sdiff_iff.mp (mem_inter_iff.mp hy).2).1

lemma IsHausdorff.derivedSet_isClosed {T A : V} (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) : IsClosed T (derivedSet T A) := by
  refine ⟨sep_subset, hT.open_of_local fun x hx ↦ ?_⟩
  obtain ⟨hxX, hxNot⟩ := mem_sdiff_iff.mp hx
  obtain ⟨O, hO, hxO, hIso⟩ :=
    exists_isolating_open_of_not_limitPoint hxX (fun h ↦ hxNot (mem_derivedSet_iff.mpr h))
  refine ⟨O, hO, hxO, fun y hyO ↦ mem_sdiff_iff.mpr ⟨hT.member_subset_space hO y hyO, fun hyD ↦ ?_⟩⟩
  have hlim := mem_derivedSet_iff.mp hyD
  by_cases hyx : y = x
  · exact hxNot (hyx ▸ hyD)
  · obtain ⟨U, hU, hyU, W, _, hxW, hUW⟩ := hHaus y (hT.member_subset_space hO y hyO) x hxX hyx
    have hOU : O ∩ U ∈ Topology.topology T := hT.inter_mem hO hU
    obtain ⟨z, hz⟩ := hlim.2 (O ∩ U) (IsNeighborhood.of_open hT hOU (mem_inter_iff.mpr ⟨hyO, hyU⟩))
    obtain ⟨hzOU, hzAy⟩ := mem_inter_iff.mp hz
    obtain ⟨hzO, hzU⟩ := mem_inter_iff.mp hzOU
    have hzx : z = x := hIso z hzO (mem_sdiff_iff.mp hzAy).1
    have hmem : x ∈ U ∩ W := mem_inter_iff.mpr ⟨hzx ▸ hzU, hxW⟩
    rw [hUW] at hmem; exact not_mem_empty hmem

/-- `A` is perfect in `T`: closed and equal to its own derived set (no isolated points). -/
def IsPerfect (T A : V) : Prop := IsClosed T A ∧ ∀ x ∈ A, IsLimitPoint T A x

instance IsPerfect.definable : ℒₛₑₜ-relation[V] IsPerfect := by unfold IsPerfect; set_definability

lemma IsPerfect.derivedSet_eq {T A : V} (hT : IsTopologicalSpace T) (hA : IsPerfect T A) :
    derivedSet T A = A :=
  subset_antisymm (hA.1.derivedSet_subset hT) fun x hx ↦ mem_derivedSet_iff.mpr (hA.2 x hx)

/-- `A` is dense in `T`. -/
def IsDense (T A : V) : Prop :=
  A ⊆ Topology.space T ∧ ∀ x ∈ Topology.space T, ∀ U, IsNeighborhood T x U → IsNonempty (U ∩ A)

instance IsDense.definable : ℒₛₑₜ-relation[V] IsDense := by unfold IsDense; set_definability

lemma IsDense.closure_eq_space {T A : V} (hT : IsTopologicalSpace T) (h : IsDense T A) :
    closure T A = Topology.space T := by
  ext x
  rw [mem_closure_iff hT]
  exact ⟨And.left, fun hx ↦ ⟨hx, fun O hO hxO ↦ h.2 x hx O (IsNeighborhood.of_open hT hO hxO)⟩⟩

lemma IsDense.of_closure_eq_space {T A : V} (hT : IsTopologicalSpace T)
    (hA : A ⊆ Topology.space T) (hEq : closure T A = Topology.space T) : IsDense T A := by
  refine ⟨hA, fun x hx U hU ↦ ?_⟩
  obtain ⟨_, O, hO, hxO, hOU⟩ := hU
  have hxCl : x ∈ closure T A := hEq ▸ hx
  obtain ⟨z, hz⟩ := (mem_closure_iff hT).mp hxCl |>.2 O hO hxO
  exact ⟨z, mem_inter_iff.mpr ⟨hOU z (mem_inter_iff.mp hz).1, (mem_inter_iff.mp hz).2⟩⟩

/-- `T` is separable: it admits a countable dense subset. -/
def IsSeparable (T : V) : Prop := ∃ D, D ≤# (ω : V) ∧ IsDense T D

instance IsSeparable.definable : ℒₛₑₜ-predicate[V] IsSeparable := by
  unfold IsSeparable; set_definability

/-- `s` is a dense sequence in `T`. -/
def IsDenseSequenceIn (T s : V) : Prop :=
  IsSequenceIn T s ∧ closure T (range s) = Topology.space T

/-- `E` assigns a dense sequence in `F ‘ i` to every `i ∈ I`. -/
def IsDenseSequenceFamilyOn (F E I : V) : Prop :=
  IsFunction E ∧ domain E = I ∧ ∀ i ∈ I, IsDenseSequenceIn (F ‘ i) (E ‘ i)

/-! ### Discrete spaces, bases, subbases, and second countability -/

/-- Discrete topology `℘ X` on `X`. -/
noncomputable def discreteTopology (X : V) : V := ℘ X

/-- Discrete topological space `⟨X, ℘ X⟩ₖ`. -/
noncomputable def discreteSpace (X : V) : V := Topology.mk X (discreteTopology X)

instance discreteTopology.definable : ℒₛₑₜ-function₁[V] discreteTopology := by
  unfold discreteTopology; set_definability

instance discreteSpace.definable : ℒₛₑₜ-function₁[V] discreteSpace := by
  unfold discreteSpace; set_definability

lemma discreteTopology_isTopologyOn (X : V) : IsTopologyOn (discreteTopology X) X :=
  ⟨subset_refl _, mem_power_iff.mpr (empty_subset X), mem_power_iff.mpr (subset_refl X),
   fun _ h𝒰 ↦ mem_power_iff.mpr fun _ hz ↦ by
     obtain ⟨U, hU, hzU⟩ := mem_sUnion_iff.mp hz
     exact mem_power_iff.mp (mem_power_iff.mp h𝒰 U hU) _ hzU,
   fun _ hU _ _ ↦ mem_power_iff.mpr fun _ hz ↦ mem_power_iff.mp hU _ (mem_inter_iff.mp hz).1⟩

lemma discreteSpace_isTopologicalSpace (X : V) : IsTopologicalSpace (discreteSpace X) := by
  simpa [IsTopologicalSpace, discreteSpace] using discreteTopology_isTopologyOn X

lemma discreteSpace_isHausdorff (X : V) : IsHausdorff (discreteSpace X) := by
  intro x hx y hy hne
  simp only [discreteSpace, Topology.space_mk, Topology.topology_mk, discreteTopology] at hx hy ⊢
  refine ⟨{x}, mem_power_iff.mpr (fun z hz ↦ mem_singleton_iff.mp hz ▸ hx),
    mem_singleton_iff.mpr rfl, {y}, mem_power_iff.mpr (fun z hz ↦ mem_singleton_iff.mp hz ▸ hy),
    mem_singleton_iff.mpr rfl, ?_⟩
  ext z; simp only [mem_inter_iff, mem_singleton_iff, not_mem_empty, iff_false]
  rintro ⟨rfl, rfl⟩; exact hne rfl

/-- `S` is a subbasis on `X` (`⋃ˢ S = X`). -/
def IsSubbasisOn (S X : V) : Prop := ⋃ˢ S = X

/-- `B` is a basis for a topology on `X`. -/
def IsBasisOn (B X : V) : Prop :=
  B ⊆ ℘ X ∧ (∀ x ∈ X, ∃ U ∈ B, x ∈ U) ∧
  ∀ U ∈ B, ∀ W ∈ B, ∀ x ∈ U ∩ W, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U ∩ W

instance IsSubbasisOn.definable : ℒₛₑₜ-relation[V] IsSubbasisOn := by
  unfold IsSubbasisOn; set_definability

instance IsBasisOn.definable : ℒₛₑₜ-relation[V] IsBasisOn := by
  unfold IsBasisOn; set_definability

/-- Finite nonempty intersections of elements of `S`, inside `℘ X`. -/
noncomputable def finiteIntersections (S X : V) : V :=
  {U ∈ ℘ X ; ∃ F, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F}

instance finiteIntersections.definable : ℒₛₑₜ-function₂[V] finiteIntersections := by
  have h : (fun T S X : V ↦ T = finiteIntersections S X) =
      fun T S X ↦ ∀ U, U ∈ T ↔ U ∈ ℘ X ∧ ∃ F, F ⊆ S ∧ IsFinite F ∧ IsNonempty F ∧ U = ⋂ˢ F := by
    funext T S X
    exact propext (by simp only [mem_ext_iff, finiteIntersections, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun T S X ↦ T = finiteIntersections S X)
  rw [h]; set_definability

lemma finiteIntersections_isBasisOn {S X : V} (hS : IsSubbasisOn S X) :
    IsBasisOn (finiteIntersections S X) X := by
  refine ⟨sep_subset, fun x hx ↦ ?_, fun U hU W hW x hx ↦ ?_⟩
  · obtain ⟨U, hUS, hxU⟩ := mem_sUnion_iff.mp (hS.symm ▸ hx)
    have hUX : U ⊆ X := fun z hz ↦ hS ▸ mem_sUnion_iff.mpr ⟨U, hUS, hz⟩
    have hfin : IsFinite ({U} : V) := by
      have : ({U} : V) ≋ (1 : V) := by
        let f : V := {⟨U, (0 : V)⟩ₖ}
        have hf : Bijective f {U} 1 := by
          refine ⟨mem_function.intro ?_ ?_, ?_, ?_⟩
          · intro p hp; rw [mem_singleton_iff.mp hp]
            exact kpair_mem_iff.mpr ⟨mem_singleton_iff.mpr rfl, mem_succ_self 0⟩
          · intro a ha; rw [mem_singleton_iff.mp ha]
            exact ExistsUnique.intro 0 (mem_singleton_iff.mpr rfl) fun y hy ↦
              (kpair_iff.mp (mem_singleton_iff.mp hy)).2
          · intro a₁ a₂ b h₁ h₂
            exact (kpair_iff.mp (mem_singleton_iff.mp h₁)).1.trans
              (kpair_iff.mp (mem_singleton_iff.mp h₂)).1.symm
          · ext y
            simp only [f, mem_range_iff, mem_singleton_iff, kpair_iff, one_def, zero_def]
            exact ⟨fun ⟨_, _, h⟩ ↦ h, fun hy ↦ ⟨U, rfl, hy⟩⟩
        exact CardEQ.of_bijective hf
      exact ⟨1, one_mem_ω, this⟩
    refine ⟨U, mem_sep_iff.mpr ⟨mem_power_iff.mpr hUX, {U},
      fun _ hz ↦ mem_singleton_iff.mp hz ▸ hUS, hfin, ⟨U, mem_singleton_iff.mpr rfl⟩,
      by ext z; simp only [mem_sInter_iff, mem_singleton_iff]
         exact ⟨fun hz ↦ ⟨⟨U, mem_singleton_iff.mpr rfl⟩, fun _ hEq ↦ hEq ▸ hz⟩,
           fun ⟨_, h⟩ ↦ h U rfl⟩⟩,
      hxU⟩
  · obtain ⟨hUX, F, hFS, hFfin, hFne, rfl⟩ := mem_sep_iff.mp hU
    obtain ⟨_, G, hGS, hGfin, hGne, rfl⟩ := mem_sep_iff.mp hW
    have hFGne : IsNonempty (F ∪ G) := by
      obtain ⟨A, hA⟩ := hFne.nonempty; exact ⟨A, mem_union_iff.mpr (Or.inl hA)⟩
    have hEq : (⋂ˢ F) ∩ (⋂ˢ G) = ⋂ˢ (F ∪ G) := by
      ext z
      simp only [mem_inter_iff, mem_sInter_iff, mem_union_iff]
      exact ⟨fun ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨hFGne, fun A hA ↦ hA.elim (h1 A) (h2 A)⟩,
        fun ⟨_, h⟩ ↦ ⟨⟨hFne, fun A hA ↦ h A (Or.inl hA)⟩, ⟨hGne, fun A hA ↦ h A (Or.inr hA)⟩⟩⟩
    refine ⟨(⋂ˢ F) ∩ (⋂ˢ G), mem_sep_iff.mpr ⟨mem_power_iff.mpr fun z hz ↦
      mem_power_iff.mp hUX z (mem_inter_iff.mp hz).1, F ∪ G,
      fun A hA ↦ (mem_union_iff.mp hA).elim (hFS A) (hGS A),
      hFfin.union hGfin, hFGne, hEq⟩, hx, subset_refl _⟩

/-- Topology generated by a basis `B` on `X`. -/
noncomputable def basisTopology (B X : V) : V :=
  {U ∈ ℘ X ; ∀ x ∈ U, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U}

instance basisTopology.definable : ℒₛₑₜ-function₂[V] basisTopology := by
  have h : (fun T B X : V ↦ T = basisTopology B X) =
      fun T B X ↦ ∀ U, U ∈ T ↔ U ∈ ℘ X ∧ ∀ x ∈ U, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U := by
    funext T B X; exact propext (by simp only [mem_ext_iff, basisTopology, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun T B X ↦ T = basisTopology B X)
  rw [h]; set_definability

@[simp] lemma mem_basisTopology_iff {B X U : V} :
    U ∈ basisTopology B X ↔ U ⊆ X ∧ ∀ x ∈ U, ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U := by
  simp [basisTopology, mem_power_iff]

lemma IsBasisOn.basisTopology_isTopologyOn {B X : V} (hB : IsBasisOn B X) :
    IsTopologyOn (basisTopology B X) X := by
  refine ⟨sep_subset, mem_basisTopology_iff.mpr ⟨empty_subset X, fun _ h ↦ (not_mem_empty h).elim⟩,
    mem_basisTopology_iff.mpr ⟨subset_refl X, fun x hx ↦ ?_⟩, fun 𝒰 h𝒰 ↦ ?_, fun U hU W hW ↦ ?_⟩
  · obtain ⟨Z, hZB, hxZ⟩ := hB.2.1 x hx
    exact ⟨Z, hZB, hxZ, mem_power_iff.mp (hB.1 Z hZB)⟩
  · refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion_iff.mp hx
      exact (mem_basisTopology_iff.mp (mem_power_iff.mp h𝒰 U hU𝒰)).1 x hxU
    · obtain ⟨U, hU𝒰, hxU⟩ := mem_sUnion_iff.mp hx
      obtain ⟨Z, hZB, hxZ, hZU⟩ := (mem_basisTopology_iff.mp (mem_power_iff.mp h𝒰 U hU𝒰)).2 x hxU
      exact ⟨Z, hZB, hxZ, fun y hy ↦ mem_sUnion_iff.mpr ⟨U, hU𝒰, hZU y hy⟩⟩
  · obtain ⟨hUX, hUloc⟩ := mem_basisTopology_iff.mp hU
    obtain ⟨_, hWloc⟩ := mem_basisTopology_iff.mp hW
    refine mem_basisTopology_iff.mpr ⟨fun x hx ↦ hUX x (mem_inter_iff.mp hx).1, fun x hx ↦ ?_⟩
    obtain ⟨Z₁, hZ₁B, hxZ₁, hZ₁U⟩ := hUloc x (mem_inter_iff.mp hx).1
    obtain ⟨Z₂, hZ₂B, hxZ₂, hZ₂W⟩ := hWloc x (mem_inter_iff.mp hx).2
    obtain ⟨Z, hZB, hxZ, hZsub⟩ := hB.2.2 Z₁ hZ₁B Z₂ hZ₂B x (mem_inter_iff.mpr ⟨hxZ₁, hxZ₂⟩)
    exact ⟨Z, hZB, hxZ, fun y hy ↦
      mem_inter_iff.mpr ⟨hZ₁U y (mem_inter_iff.mp (hZsub y hy)).1,
        hZ₂W y (mem_inter_iff.mp (hZsub y hy)).2⟩⟩

lemma basisTopology_subset_of_refines {B₁ B₂ X : V}
    (href : ∀ U ∈ B₁, ∀ x ∈ U, ∃ Z ∈ B₂, x ∈ Z ∧ Z ⊆ U) :
    basisTopology B₁ X ⊆ basisTopology B₂ X := fun _ hU ↦ by
  obtain ⟨hUX, hloc⟩ := mem_basisTopology_iff.mp hU
  refine mem_basisTopology_iff.mpr ⟨hUX, fun x hx ↦ ?_⟩
  obtain ⟨W, hWB₁, hxW, hWU⟩ := hloc x hx
  obtain ⟨Z, hZB₂, hxZ, hZW⟩ := href W hWB₁ x hxW
  exact ⟨Z, hZB₂, hxZ, subset_trans hZW hWU⟩

/-- Topology generated by a subbasis `S` on `X`. -/
noncomputable def subbasisTopology (S X : V) : V := basisTopology (finiteIntersections S X) X

instance subbasisTopology.definable : ℒₛₑₜ-function₂[V] subbasisTopology := by
  unfold subbasisTopology; set_definability

lemma IsSubbasisOn.subbasisTopology_isTopologyOn {S X : V} (hS : IsSubbasisOn S X) :
    IsTopologyOn (subbasisTopology S X) X :=
  (finiteIntersections_isBasisOn hS).basisTopology_isTopologyOn

/-- `B` is a basis for the topological space `T`. -/
def IsBasisFor (T B : V) : Prop :=
  IsBasisOn B (Topology.space T) ∧ Topology.topology T = basisTopology B (Topology.space T)

instance IsBasisFor.definable : ℒₛₑₜ-relation[V] IsBasisFor := by
  unfold IsBasisFor; set_definability

lemma IsBasisFor.exists_subset_of_open {T B U x : V} (hB : IsBasisFor T B)
    (hU : U ∈ Topology.topology T) (hx : x ∈ U) : ∃ Z ∈ B, x ∈ Z ∧ Z ⊆ U :=
  (mem_basisTopology_iff.mp (hB.2 ▸ hU)).2 x hx

lemma IsBasisFor.mem_topology {T B Z : V} (hB : IsBasisFor T B) (hZ : Z ∈ B) :
    Z ∈ Topology.topology T :=
  hB.2.symm ▸ mem_basisTopology_iff.mpr
    ⟨mem_power_iff.mp (hB.1.1 Z hZ), fun _ hx ↦ ⟨Z, hZ, hx, subset_refl Z⟩⟩

/-- `T` is second-countable: it admits a countable basis. -/
def IsSecondCountable (T : V) : Prop := ∃ B, B ≤# (ω : V) ∧ IsBasisFor T B

instance IsSecondCountable.definable : ℒₛₑₜ-predicate[V] IsSecondCountable := by
  unfold IsSecondCountable; set_definability

/-- Set of basis elements containing `x`. -/
noncomputable def basisMembership (B x : V) : V := {U ∈ B ; x ∈ U}

instance basisMembership.definable : ℒₛₑₜ-function₂[V] basisMembership := by
  have h : (fun S B x : V ↦ S = basisMembership B x) =
      fun S B x ↦ ∀ U, U ∈ S ↔ U ∈ B ∧ x ∈ U := by
    funext S B x; exact propext (by simp only [mem_ext_iff, basisMembership, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun S B x ↦ S = basisMembership B x)
  rw [h]; set_definability

/-- Every Hausdorff space with basis `B` injects into `℘ B`. -/
theorem IsBasisFor.space_cardLE_power {T B : V} (hHaus : IsHausdorff T) (hB : IsBasisFor T B) :
    Topology.space T ≤# ℘ B := by
  let F : V → V := basisMembership B
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; set_definability
  have hmap : ∀ x ∈ Topology.space T, F x ∈ ℘ B := fun _ _ ↦ mem_power_iff.mpr sep_subset
  refine ⟨graphOfDefinable (Topology.space T) (℘ B) F hF,
    graphOfDefinable_mem_function hF hmap, fun x y S hx hy ↦ ?_⟩
  obtain ⟨hxX, _, hSx⟩ := kpair_mem_graphOfDefinable_iff.mp hx
  obtain ⟨hyX, _, hSy⟩ := kpair_mem_graphOfDefinable_iff.mp hy
  have hEq : basisMembership B x = basisMembership B y := hSx.symm.trans hSy
  by_contra hne
  obtain ⟨U, hU, hxU, W, _, hyW, hUW⟩ := hHaus x hxX y hyX hne
  obtain ⟨Z, hZB, hxZ, hZU⟩ := hB.exists_subset_of_open hU hxU
  have hzMem : Z ∈ basisMembership B y := hEq ▸ mem_sep_iff.mpr ⟨hZB, hxZ⟩
  have hyZ : y ∈ Z := (mem_sep_iff.mp hzMem).2
  have hmem : y ∈ U ∩ W := mem_inter_iff.mpr ⟨hZU y hyZ, hyW⟩
  rw [hUW] at hmem; exact not_mem_empty hmem

/-- Every second-countable Hausdorff space has cardinality `≤# 2 ^ ω`. -/
theorem IsSecondCountable.space_cardLE_cantor {T : V} (hHaus : IsHausdorff T)
    (hCount : IsSecondCountable T) : Topology.space T ≤# (2 : V) ^ (ω : V) := by
  obtain ⟨B, hBcount, hB⟩ := hCount
  exact (hB.space_cardLE_power hHaus).trans
    (hBcount.power.trans (two_pow_cardEQ_power (ω : V)).symm.le)

/-! ### Countable pairing, least-code selection, and finite-sequence coding -/

/-- Injection `ω ×ˢ ω → ω` defined by `(a, b) ↦ (a + b)² + a`. -/
noncomputable def omegaPairCode (a b : V) : V :=
  ordAdd (ordMul (ordAdd a b) (ordAdd a b)) a

instance omegaPairCode.definable : ℒₛₑₜ-function₂[V] omegaPairCode := by
  unfold omegaPairCode; set_definability

lemma omegaPairCode_mem_ω {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    omegaPairCode a b ∈ (ω : V) :=
  ordAdd_mem_ω (ordMul_mem_ω (ordAdd_mem_ω ha hb) (ordAdd_mem_ω ha hb)) ha

private lemma natSet_zero_le (a : NatSet V) : (0 : NatSet V) ≤ a :=
  NatSet.le_def.mpr (empty_subset a.val)

private lemma natSet_le_add_right (a b : NatSet V) : a ≤ a + b := by
  have h : a + 0 ≤ a + b := add_le_add le_rfl (natSet_zero_le b)
  simpa using h

private lemma natSet_succ_le_of_lt {a b : NatSet V} (h : a < b) : a + 1 ≤ b := by
  have hmem : a.val ∈ b.val := NatSet.lt_def.mp h
  have : IsOrdinal a.val := IsOrdinal.nat a.mem
  have hb : IsOrdinal b.val := IsOrdinal.nat b.mem
  have hsub : succ a.val ⊆ b.val := fun z hz ↦
    (mem_succ_iff.mp hz).elim (· ▸ hmem) (hb.toIsTransitive.transitive a.val hmem z)
  have hval : (a + 1 : NatSet V).val = succ a.val := by
    change ordAdd a.val 1 = succ a.val
    have h1 : (1 : V) = succ (0 : V) := rfl
    rw [h1, ordAdd_succ, ordAdd_zero]
  exact NatSet.le_def.mpr (hval ▸ hsub)

private lemma natSet_pair_lt_of_sum_lt {a₁ b₁ a₂ b₂ : NatSet V} (h : a₁ + b₁ < a₂ + b₂) :
    (a₁ + b₁) * (a₁ + b₁) + a₁ < (a₂ + b₂) * (a₂ + b₂) + a₂ := by
  have h1 : a₁ + b₁ + 1 ≤ a₂ + b₂ := natSet_succ_le_of_lt h
  have hA1 : a₁ ≤ a₁ + b₁ := natSet_le_add_right a₁ b₁
  have h01 : (0 : NatSet V) < 1 := NatSet.lt_def.mpr (mem_succ_self 0)
  have hlt1 : a₁ < a₁ + b₁ + (a₁ + b₁) + 1 := by
    have hle1 : a₁ ≤ a₁ + b₁ + (a₁ + b₁) := le_trans hA1 (natSet_le_add_right _ _)
    have hle2 : a₁ + b₁ + (a₁ + b₁) + 0 < a₁ + b₁ + (a₁ + b₁) + 1 :=
      add_lt_add_of_le_of_lt le_rfl h01
    rw [add_zero] at hle2
    exact lt_of_le_of_lt hle1 hle2
  have hexp : (a₁ + b₁ + 1) * (a₁ + b₁ + 1) =
      (a₁ + b₁) * (a₁ + b₁) + (a₁ + b₁ + (a₁ + b₁) + 1) := by ring
  have hsq : (a₁ + b₁) * (a₁ + b₁) + a₁ < (a₁ + b₁ + 1) * (a₁ + b₁ + 1) := by
    rw [hexp]; exact add_lt_add_of_le_of_lt le_rfl hlt1
  have hsq2 : (a₁ + b₁ + 1) * (a₁ + b₁ + 1) ≤ (a₂ + b₂) * (a₂ + b₂) :=
    le_trans (mul_le_mul_of_nonneg_right h1 (natSet_zero_le _))
      (mul_le_mul_of_nonneg_left h1 (natSet_zero_le _))
  exact lt_of_lt_of_le hsq (le_trans hsq2 (natSet_le_add_right _ _))

lemma omegaPairCode_inj {a₁ b₁ a₂ b₂ : V}
    (ha₁ : a₁ ∈ (ω : V)) (hb₁ : b₁ ∈ (ω : V)) (ha₂ : a₂ ∈ (ω : V)) (hb₂ : b₂ ∈ (ω : V))
    (h : omegaPairCode a₁ b₁ = omegaPairCode a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  let A₁ : NatSet V := ⟨a₁, ha₁⟩; let B₁ : NatSet V := ⟨b₁, hb₁⟩
  let A₂ : NatSet V := ⟨a₂, ha₂⟩; let B₂ : NatSet V := ⟨b₂, hb₂⟩
  have hEq : (A₁ + B₁) * (A₁ + B₁) + A₁ = (A₂ + B₂) * (A₂ + B₂) + A₂ := NatSet.ext h
  have hsum : A₁ + B₁ = A₂ + B₂ := by
    rcases lt_trichotomy (A₁ + B₁) (A₂ + B₂) with hlt | heq | hgt
    · exact (ne_of_lt (natSet_pair_lt_of_sum_lt hlt) hEq).elim
    · exact heq
    · exact (ne_of_lt (natSet_pair_lt_of_sum_lt hgt) hEq.symm).elim
  rw [hsum] at hEq
  have hA : A₁ = A₂ := add_left_cancel hEq
  rw [hA] at hsum
  exact ⟨congrArg NatSet.val hA, congrArg NatSet.val (add_left_cancel hsum)⟩

lemma prod_cardLE_omega {A B : V} (hA : A ≤# (ω : V)) (hB : B ≤# (ω : V)) :
    (A ×ˢ B) ≤# (ω : V) := by
  obtain ⟨eA, heA, heAinj⟩ := hA
  obtain ⟨eB, heB, heBinj⟩ := hB
  let F : V → V := fun p ↦ omegaPairCode (eA ‘ (kpair.π₁ p)) (eB ‘ (kpair.π₂ p))
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; set_definability
  have hmap : ∀ p ∈ A ×ˢ B, F p ∈ (ω : V) := fun p hp ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    simpa [F] using omegaPairCode_mem_ω
      (range_subset_of_mem_function heA _ (value_mem_range heA ha))
      (range_subset_of_mem_function heB _ (value_mem_range heB hb))
  refine ⟨graphOfDefinable (A ×ˢ B) (ω : V) F hF, graphOfDefinable_mem_function hF hmap, ?_⟩
  intro p₁ p₂ k h₁ h₂
  obtain ⟨hp₁, _, hk₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
  obtain ⟨hp₂, _, hk₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
  obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp₁
  obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hp₂
  have hEq : omegaPairCode (eA ‘ a₁) (eB ‘ b₁) = omegaPairCode (eA ‘ a₂) (eB ‘ b₂) := by
    simpa [F] using hk₁.symm.trans hk₂
  obtain ⟨hAeq, hBeq⟩ := omegaPairCode_inj
    (range_subset_of_mem_function heA _ (value_mem_range heA ha₁))
    (range_subset_of_mem_function heB _ (value_mem_range heB hb₁))
    (range_subset_of_mem_function heA _ (value_mem_range heA ha₂))
    (range_subset_of_mem_function heB _ (value_mem_range heB hb₂)) hEq
  have haEq : a₁ = a₂ :=
    heAinj a₁ a₂ (eA ‘ a₁) (kpair_mem_of_mem_function heA ha₁)
      (hAeq ▸ kpair_mem_of_mem_function heA ha₂)
  have hbEq : b₁ = b₂ :=
    heBinj b₁ b₂ (eB ‘ b₁) (kpair_mem_of_mem_function heB hb₁)
      (hBeq ▸ kpair_mem_of_mem_function heB hb₂)
  rw [haEq, hbEq]

/-- Given an injection `e : B ↪ ω`, any nonempty definable subset of `B` has a unique element of
minimal `e`-code. -/
lemma exists_unique_least_code_of_countable_pred {B e : V} {P : V → Prop}
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e) (hP : ℒₛₑₜ-predicate[V] P)
    (hex : ∃ U ∈ B, P U) :
    ∃! U, U ∈ B ∧ P U ∧ ∀ W ∈ B, P W → e ‘ U ⊆ e ‘ W := by
  have hQ : ℒₛₑₜ-predicate[V] (fun n ↦ n ∈ (ω : V) ∧ ∃ U ∈ B, P U ∧ e ‘ U = n) := by
    have := hP; set_definability
  obtain ⟨U₀, hU₀B, hPU₀⟩ := hex
  have hn₀ : e ‘ U₀ ∈ (ω : V) := range_subset_of_mem_function he _ (value_mem_range he hU₀B)
  obtain ⟨n, ⟨_, U, hUB, hPU, heU⟩, hmin⟩ :=
    exists_minimal _ hQ ⟨⟨e ‘ U₀, IsOrdinal.nat hn₀⟩, hn₀, U₀, hU₀B, hPU₀, rfl⟩
  refine ExistsUnique.intro U ⟨hUB, hPU, fun W hWB hPW ↦ ?_⟩ ?_
  · have hnW : e ‘ W ∈ (ω : V) := range_subset_of_mem_function he _ (value_mem_range he hWB)
    exact heU.symm ▸ Ordinal.le_def.mp (hmin ⟨e ‘ W, IsOrdinal.nat hnW⟩ ⟨hnW, W, hWB, hPW, rfl⟩)
  · rintro W ⟨hWB, hPW, hWmin⟩
    have hUW : e ‘ U ⊆ e ‘ W := by
      have hnW : e ‘ W ∈ (ω : V) := range_subset_of_mem_function he _ (value_mem_range he hWB)
      exact heU.symm ▸ Ordinal.le_def.mp (hmin ⟨e ‘ W, IsOrdinal.nat hnW⟩ ⟨hnW, W, hWB, hPW, rfl⟩)
    have hEq : e ‘ W = e ‘ U := subset_antisymm (hWmin U hUB hPU) hUW
    exact heInj W U (e ‘ U) (hEq ▸ kpair_mem_of_mem_function he hWB)
      (kpair_mem_of_mem_function he hUB)

private lemma definable_kpair_rel {R : V → V → Prop} [ℒₛₑₜ-relation[V] R] :
    ℒₛₑₜ-predicate[V] (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p)) := by set_definability

/-- **Least-code selector (without AC)**: given a countable codomain `B` (via `e : B ↪ ω`) and a
definable total relation `R` from `I` to `B`, there is a function `f ∈ B ^ I` picking the least-code
witness for every `x ∈ I`. -/
lemma exists_leastCodeSelector {I B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ x ∈ I, ∃ U ∈ B, R x U) :
    ∃ f ∈ B ^ I, ∀ x ∈ I, R x (f ‘ x) := by
  let Q : V → V → Prop := fun x U ↦ U ∈ B ∧ R x U ∧ ∀ W ∈ B, R x W → e ‘ U ⊆ e ‘ W
  have hQ : ℒₛₑₜ-relation[V] Q := by unfold Q; have := hR; set_definability
  let f : V := sep (I ×ˢ B) (fun p ↦ Q (kpair.π₁ p) (kpair.π₂ p))
    (@definable_kpair_rel V _ _ _ Q hQ)
  have hf : f ∈ B ^ I := by
    apply mem_function.intro sep_subset
    intro x hx
    have hPx : ℒₛₑₜ-predicate[V] (fun U ↦ R x U) := by have := hR; set_definability
    obtain ⟨U, hU, hUniq⟩ :=
      exists_unique_least_code_of_countable_pred he heInj hPx (hTotal x hx)
    refine ExistsUnique.intro U (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hU.1⟩, ?_⟩) ?_
    · simpa [Q] using hU
    · intro W hW
      exact hUniq W (by simpa [Q] using (mem_sep_iff.mp hW).2)
  refine ⟨f, hf, fun x hx ↦ ?_⟩
  have hpair : ⟨x, f ‘ x⟩ₖ ∈ f := kpair_mem_of_mem_function hf hx
  exact (by simpa [Q] using (mem_sep_iff.mp hpair).2 : Q x (f ‘ x)).2.1

/-- If a definable relation separates elements of `D` via elements of a countable set `B`, then
`D ≤# ω` (without AC). -/
lemma cardLE_countable_of_separating_relation {D B e : V} {R : V → V → Prop}
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e) (hR : ℒₛₑₜ-relation[V] R)
    (hTotal : ∀ x ∈ D, ∃ U ∈ B, R x U)
    (hSep : ∀ x ∈ D, ∀ y ∈ D, ∀ U ∈ B, R x U → R y U → x = y) :
    D ≤# (ω : V) := by
  obtain ⟨f, hf, hRf⟩ := exists_leastCodeSelector he heInj hR hTotal
  have hfInj : Injective f := fun x y U hx hy ↦ by
    have hxD : x ∈ D := (kpair_mem_iff.mp (subset_prod_of_mem_function hf _ hx)).1
    have hyD : y ∈ D := (kpair_mem_iff.mp (subset_prod_of_mem_function hf _ hy)).1
    have hUB : U ∈ B := (kpair_mem_iff.mp (subset_prod_of_mem_function hf _ hx)).2
    have hfx : f ‘ x = U := value_eq_of_kpair_mem hf hx
    have hfy : f ‘ y = U := value_eq_of_kpair_mem hf hy
    exact hSep x hxD y hyD U hUB (hfx ▸ hRf x hxD) (hfy ▸ hRf y hyD)
  exact (show D ≤# B from ⟨f, hf, hfInj⟩).trans ⟨e, he, heInj⟩

/-- Coding sequence for a finite tuple `c ∈ ω ^ N`. -/
def IsSeqCodeSeq (c N s : V) : Prop :=
  s ∈ (ω : V) ^ succ N ∧ s ‘ 0 = 0 ∧
  ∀ k ∈ N, s ‘ (succ k) = omegaPairCode (s ‘ k) (c ‘ k)

instance IsSeqCodeSeq.definable : ℒₛₑₜ-relation₃[V] IsSeqCodeSeq := by
  unfold IsSeqCodeSeq; set_definability

private lemma succ_mem_succ_of_mem {n k : V} (hn : n ∈ (ω : V)) (hk : k ∈ n) :
    succ k ∈ succ n := by
  have hOrd : IsOrdinal n := IsOrdinal.nat hn
  have hsub : succ k ⊆ n := fun z hz ↦
    (mem_succ_iff.mp hz).elim (· ▸ hk) (hOrd.toIsTransitive.transitive k hk z)
  have : IsOrdinal k := hOrd.of_mem hk
  have : IsOrdinal (succ k) := IsOrdinal.succ
  rcases IsOrdinal.mem_trichotomy (succ k) n with hmem | hEq | hgt
  · exact mem_succ_iff.mpr (Or.inr hmem)
  · exact hEq ▸ mem_succ_self n
  · exact (mem_irrefl n (hsub n hgt)).elim

private lemma zero_mem_succ_of_mem_ω {n : V} (hn : n ∈ (ω : V)) : (0 : V) ∈ succ n := by
  rcases mem_ω_eq_zero_or_eq_succ hn with rfl | ⟨m, hmω, rfl⟩
  · exact mem_succ_self 0
  · exact mem_succ_iff.mpr (Or.inr (zero_mem_of_ne_zero_mem_ω (ω_succ_closed hmω) fun h ↦
      not_mem_empty (zero_def (V := V) ▸ h ▸ mem_succ_self m)))

private noncomputable def restrictFun (f A : V) : V :=
  sep f (fun p ↦ kpair.π₁ p ∈ A) (by set_definability)

private lemma mem_restrictFun_iff {f A p : V} :
    p ∈ restrictFun f A ↔ p ∈ f ∧ kpair.π₁ p ∈ A := by
  simp [restrictFun]

private lemma restrict_mem_ω_pow {f n : V} (hf : f ∈ (ω : V) ^ succ n) :
    restrictFun f n ∈ (ω : V) ^ n := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨hpF, hpN⟩ := mem_restrictFun_iff.mp hp
    obtain ⟨k, y, rfl⟩ := (IsFunction.of_mem hf).mem_eq_kpair hpF
    exact kpair_mem_iff.mpr ⟨by simpa using hpN,
      range_subset_of_mem_function hf y (mem_range_of_kpair_mem hpF)⟩
  · intro k hk
    obtain ⟨y, hy, hu⟩ := exists_unique_of_mem_function hf k (mem_succ_iff.mpr (Or.inr hk))
    exact ExistsUnique.intro y (mem_restrictFun_iff.mpr ⟨hy, by simpa using hk⟩)
      fun z hz ↦ hu z (mem_restrictFun_iff.mp hz).1

private lemma restrict_value_ω_pow {f n k : V} (hf : f ∈ (ω : V) ^ succ n) (hk : k ∈ n) :
    (restrictFun f n) ‘ k = f ‘ k :=
  value_eq_of_kpair_mem (restrict_mem_ω_pow hf)
    (mem_restrictFun_iff.mpr ⟨kpair_mem_of_mem_function hf (mem_succ_iff.mpr (Or.inr hk)),
      by simpa using hk⟩)

lemma existsUnique_isSeqCodeSeq {N : V} (hN : N ∈ (ω : V)) :
    ∀ c ∈ (ω : V) ^ N, ∃! s, IsSeqCodeSeq c N s := by
  have hP : ℒₛₑₜ-predicate[V] (fun n ↦ ∀ c ∈ (ω : V) ^ n, ∃! s, IsSeqCodeSeq c n s) := by
    set_definability
  refine naturalNumber_induction _ hP ?_ ?_ N hN
  · intro c _
    let s₀ : V := {⟨(0 : V), (0 : V)⟩ₖ}
    have hs₀ : s₀ ∈ (ω : V) ^ succ (0 : V) := by
      apply mem_function.intro
      · intro p hp; rw [mem_singleton_iff.mp hp]
        exact kpair_mem_iff.mpr ⟨mem_succ_self 0, zero_mem_ω⟩
      · intro k hk
        have hk0 : k = 0 := by simpa [zero_def] using mem_succ_iff.mp hk
        subst hk0
        exact ExistsUnique.intro 0 (mem_singleton_iff.mpr rfl) fun y hy ↦
          (kpair_iff.mp (mem_singleton_iff.mp hy)).2
    have hs₀0 : s₀ ‘ 0 = 0 := value_eq_of_kpair_mem hs₀ (mem_singleton_iff.mpr rfl)
    refine ExistsUnique.intro s₀
      ⟨hs₀, hs₀0, fun k hk ↦ (not_mem_empty (zero_def (V := V) ▸ hk)).elim⟩ ?_
    rintro s ⟨hs, hs0, _⟩
    apply function_eq_of_subset hs hs₀
    intro p hp
    obtain ⟨k, y, rfl⟩ := (IsFunction.of_mem hs).mem_eq_kpair hp
    have hk : k ∈ succ (0 : V) := domain_eq_of_mem_function hs ▸ mem_domain_of_kpair_mem hp
    have hk0 : k = 0 := by simpa [zero_def] using mem_succ_iff.mp hk
    subst hk0
    have hy0 : y = 0 := (value_eq_of_kpair_mem hs hp).symm.trans hs0
    subst hy0; exact mem_singleton_iff.mpr rfl
  · intro n hn ih c hc
    let c' : V := restrictFun c n
    have hc' : c' ∈ (ω : V) ^ n := restrict_mem_ω_pow hc
    obtain ⟨s', ⟨hs'Fun, hs'0, hs'Step⟩, hs'Uniq⟩ := ih c' hc'
    have hsnω : s' ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hs'Fun _ (value_mem_range hs'Fun (mem_succ_self n))
    have hcnω : c ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hc _ (value_mem_range hc (mem_succ_self n))
    let v : V := omegaPairCode (s' ‘ n) (c ‘ n)
    have hvω : v ∈ (ω : V) := omegaPairCode_mem_ω hsnω hcnω
    let s : V := insert ⟨succ n, v⟩ₖ s'
    have hsnNot : succ n ∉ domain s' := by
      rw [domain_eq_of_mem_function hs'Fun]; exact mem_irrefl (succ n)
    have hsFun : s ∈ (ω : V) ^ succ (succ n) := by
      apply mem_function.intro
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp'
        · exact kpair_mem_iff.mpr ⟨mem_succ_self (succ n), hvω⟩
        · obtain ⟨k, y, rfl⟩ := (IsFunction.of_mem hs'Fun).mem_eq_kpair hp'
          have hk : k ∈ succ n := domain_eq_of_mem_function hs'Fun ▸ mem_domain_of_kpair_mem hp'
          have hy : y ∈ (ω : V) :=
            range_subset_of_mem_function hs'Fun y (mem_range_of_kpair_mem hp')
          exact kpair_mem_iff.mpr ⟨mem_succ_iff.mpr (Or.inr hk), hy⟩
      · intro k hk
        rcases mem_succ_iff.mp hk with rfl | hks
        · refine ExistsUnique.intro v (mem_insert.mpr (Or.inl rfl)) fun y hy ↦ ?_
          rcases mem_insert.mp hy with hEq | hy'
          · exact (kpair_iff.mp hEq).2
          · exact (hsnNot (mem_domain_of_kpair_mem hy')).elim
        · obtain ⟨y, hy, huniq⟩ := exists_unique_of_mem_function hs'Fun k hks
          refine ExistsUnique.intro y (mem_insert.mpr (Or.inr hy)) fun z hz ↦ ?_
          rcases mem_insert.mp hz with hEq | hz'
          · exact (mem_irrefl (succ n) ((kpair_iff.mp hEq).1 ▸ hks)).elim
          · exact huniq z hz'
    have hsValOld : ∀ k ∈ succ n, s ‘ k = s' ‘ k := fun k hk ↦
      value_eq_of_kpair_mem hsFun (mem_insert.mpr (Or.inr (kpair_mem_of_mem_function hs'Fun hk)))
    have hsValNew : s ‘ (succ n) = v :=
      value_eq_of_kpair_mem hsFun (mem_insert.mpr (Or.inl rfl))
    have h0sn : (0 : V) ∈ succ n := zero_mem_succ_of_mem_ω hn
    refine ExistsUnique.intro s ⟨hsFun, (hsValOld 0 h0sn).trans hs'0, fun k hk ↦ ?_⟩ ?_
    · rcases mem_succ_iff.mp hk with hknEq | hkn
      · rw [hknEq, hsValNew, hsValOld n (mem_succ_self n)]
      · have hks : k ∈ succ n := mem_succ_iff.mpr (Or.inr hkn)
        rw [hsValOld (succ k) (succ_mem_succ_of_mem hn hkn), hsValOld k hks, hs'Step k hkn,
          restrict_value_ω_pow hc hkn]
    · rintro t ⟨htFun, ht0, htStep⟩
      let t' : V := restrictFun t (succ n)
      have ht'Fun : t' ∈ (ω : V) ^ succ n := restrict_mem_ω_pow htFun
      have ht'Eq : t' = s' := hs'Uniq t' ⟨ht'Fun,
        (restrict_value_ω_pow htFun h0sn).trans ht0, fun k hk ↦ by
          have hks : k ∈ succ n := mem_succ_iff.mpr (Or.inr hk)
          rw [restrict_value_ω_pow htFun (succ_mem_succ_of_mem hn hk),
            restrict_value_ω_pow htFun hks, restrict_value_ω_pow hc hk]
          exact htStep k hks⟩
      apply function_eq_of_subset htFun hsFun
      intro p hp
      obtain ⟨k, y, rfl⟩ := (IsFunction.of_mem htFun).mem_eq_kpair hp
      have hk : k ∈ succ (succ n) := domain_eq_of_mem_function htFun ▸ mem_domain_of_kpair_mem hp
      have hy : y = t ‘ k := (value_eq_of_kpair_mem htFun hp).symm
      rcases mem_succ_iff.mp hk with hEq | hks
      · subst hEq
        have htn : t ‘ n = s' ‘ n :=
          (restrict_value_ω_pow htFun (mem_succ_self n)).symm.trans (congrArg (· ‘ n) ht'Eq)
        have hyv : y = v := hy.trans ((htStep n (mem_succ_self n)).trans (by simp [v, htn]))
        exact hyv ▸ mem_insert.mpr (Or.inl rfl)
      · have hpT' : ⟨k, y⟩ₖ ∈ t' := mem_restrictFun_iff.mpr ⟨hp, by simpa using hks⟩
        exact mem_insert.mpr (Or.inr (ht'Eq ▸ hpT'))

/-- Code in `ω` for a finite tuple `c ∈ ω ^ N` (`∅` outside its domain). -/
noncomputable def seqCode (c N : V) : V := by
  classical
  exact if h : N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N then
    (Classical.choose (existsUnique_isSeqCodeSeq h.1 c h.2).exists) ‘ N else ∅

lemma seqCode_eq_iff (y c N : V) :
    y = seqCode c N ↔
      (N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N ∧ ∃ s, IsSeqCodeSeq c N s ∧ y = s ‘ N) ∨
      (¬ (N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N) ∧ y = ∅) := by
  classical
  by_cases h : N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N
  · have hdef : seqCode c N =
        (Classical.choose (existsUnique_isSeqCodeSeq h.1 c h.2).exists) ‘ N := by
      simp [seqCode, h]
    rw [hdef]
    have hspec := Classical.choose_spec (existsUnique_isSeqCodeSeq h.1 c h.2).exists
    constructor
    · rintro rfl; exact Or.inl ⟨h.1, h.2, _, hspec, rfl⟩
    · rintro (⟨_, _, s, hs, rfl⟩ | ⟨hnot, _⟩)
      · have hEq : s = Classical.choose (existsUnique_isSeqCodeSeq h.1 c h.2).exists :=
          (existsUnique_isSeqCodeSeq h.1 c h.2).unique hs hspec
        rw [hEq]
      · exact (hnot h).elim
  · have hdef : seqCode c N = ∅ := by simp [seqCode, h]
    rw [hdef]
    constructor
    · intro hy; exact Or.inr ⟨h, hy⟩
    · rintro (⟨h1, h2, _⟩ | ⟨_, hy⟩)
      · exact (h ⟨h1, h2⟩).elim
      · exact hy

instance seqCode.definable : ℒₛₑₜ-function₂[V] seqCode := by
  have h : (fun y c N : V ↦ y = seqCode c N) =
      fun y c N ↦ (N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N ∧ ∃ s, IsSeqCodeSeq c N s ∧ y = s ‘ N) ∨
        (¬ (N ∈ (ω : V) ∧ c ∈ (ω : V) ^ N) ∧ y = ∅) := by
    funext y c N; exact propext (seqCode_eq_iff y c N)
  change ℒₛₑₜ-relation₃[V] (fun y c N ↦ y = seqCode c N)
  rw [h]; set_definability

lemma seqCode_eq_of_isSeqCodeSeq {c N s : V} (hN : N ∈ (ω : V)) (hc : c ∈ (ω : V) ^ N)
    (hs : IsSeqCodeSeq c N s) : seqCode c N = s ‘ N :=
  ((seqCode_eq_iff (s ‘ N) c N).mpr (Or.inl ⟨hN, hc, s, hs, rfl⟩)).symm

lemma seqCode_mem_ω {c N : V} (hN : N ∈ (ω : V)) (hc : c ∈ (ω : V) ^ N) :
    seqCode c N ∈ (ω : V) := by
  obtain ⟨s, hs, _⟩ := existsUnique_isSeqCodeSeq hN c hc
  rw [seqCode_eq_of_isSeqCodeSeq hN hc hs]
  exact range_subset_of_mem_function hs.1 _ (value_mem_range hs.1 (mem_succ_self N))

lemma seqCode_inj {N : V} (hN : N ∈ (ω : V)) :
    ∀ c₁ ∈ (ω : V) ^ N, ∀ c₂ ∈ (ω : V) ^ N, seqCode c₁ N = seqCode c₂ N → c₁ = c₂ := by
  have hP : ℒₛₑₜ-predicate[V] (fun n ↦
      ∀ c₁ ∈ (ω : V) ^ n, ∀ c₂ ∈ (ω : V) ^ n, seqCode c₁ n = seqCode c₂ n → c₁ = c₂) := by
    set_definability
  refine naturalNumber_induction _ hP ?_ ?_ N hN
  · intro c₁ hc₁ c₂ hc₂ _
    apply function_eq_of_subset hc₁ hc₂
    intro p hp
    obtain ⟨k, _, rfl⟩ := (IsFunction.of_mem hc₁).mem_eq_kpair hp
    have hk : k ∈ (0 : V) := domain_eq_of_mem_function hc₁ ▸ mem_domain_of_kpair_mem hp
    exact (not_mem_empty (zero_def (V := V) ▸ hk)).elim
  · intro n hn ih c₁ hc₁ c₂ hc₂ hEq
    obtain ⟨s₁, hs₁, _⟩ := existsUnique_isSeqCodeSeq (ω_succ_closed hn) c₁ hc₁
    obtain ⟨s₂, hs₂, _⟩ := existsUnique_isSeqCodeSeq (ω_succ_closed hn) c₂ hc₂
    rw [seqCode_eq_of_isSeqCodeSeq (ω_succ_closed hn) hc₁ hs₁,
      seqCode_eq_of_isSeqCodeSeq (ω_succ_closed hn) hc₂ hs₂,
      hs₁.2.2 n (mem_succ_self n), hs₂.2.2 n (mem_succ_self n)] at hEq
    have hnsn : n ∈ succ (succ n) := mem_succ_iff.mpr (Or.inr (mem_succ_self n))
    have hs₁n : s₁ ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hs₁.1 _ (value_mem_range hs₁.1 hnsn)
    have hs₂n : s₂ ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hs₂.1 _ (value_mem_range hs₂.1 hnsn)
    have hc₁n : c₁ ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hc₁ _ (value_mem_range hc₁ (mem_succ_self n))
    have hc₂n : c₂ ‘ n ∈ (ω : V) :=
      range_subset_of_mem_function hc₂ _ (value_mem_range hc₂ (mem_succ_self n))
    obtain ⟨hSnEq, hCnEq⟩ := omegaPairCode_inj hs₁n hc₁n hs₂n hc₂n hEq
    let r₁ : V := restrictFun c₁ n
    let r₂ : V := restrictFun c₂ n
    let t₁ : V := restrictFun s₁ (succ n)
    let t₂ : V := restrictFun s₂ (succ n)
    have hr₁ : r₁ ∈ (ω : V) ^ n := restrict_mem_ω_pow hc₁
    have hr₂ : r₂ ∈ (ω : V) ^ n := restrict_mem_ω_pow hc₂
    have restrict_s : ∀ {c s : V}, c ∈ (ω : V) ^ succ n → IsSeqCodeSeq c (succ n) s →
        IsSeqCodeSeq (restrictFun c n) n (restrictFun s (succ n)) := fun {c s} hc hs ↦
      ⟨restrict_mem_ω_pow hs.1,
        (restrict_value_ω_pow hs.1 (zero_mem_succ_of_mem_ω hn)).trans hs.2.1, fun k hk ↦ by
          have hks : k ∈ succ n := mem_succ_iff.mpr (Or.inr hk)
          rw [restrict_value_ω_pow hs.1 (succ_mem_succ_of_mem hn hk),
            restrict_value_ω_pow hs.1 hks, restrict_value_ω_pow hc hk]
          exact hs.2.2 k hks⟩
    have ht₁ := restrict_s hc₁ hs₁
    have ht₂ := restrict_s hc₂ hs₂
    have hrEq : r₁ = r₂ := ih r₁ hr₁ r₂ hr₂ (by
      rw [seqCode_eq_of_isSeqCodeSeq hn hr₁ ht₁, seqCode_eq_of_isSeqCodeSeq hn hr₂ ht₂,
        restrict_value_ω_pow hs₁.1 (mem_succ_self n),
        restrict_value_ω_pow hs₂.1 (mem_succ_self n), hSnEq])
    apply function_eq_of_subset hc₁ hc₂
    intro p hp
    obtain ⟨k, y, rfl⟩ := (IsFunction.of_mem hc₁).mem_eq_kpair hp
    have hk : k ∈ succ n := domain_eq_of_mem_function hc₁ ▸ mem_domain_of_kpair_mem hp
    rcases mem_succ_iff.mp hk with hEq | hkn
    · rw [hEq] at hp ⊢
      have hy : y = c₂ ‘ n := (value_eq_of_kpair_mem hc₁ hp).symm.trans hCnEq
      exact hy ▸ kpair_mem_of_mem_function hc₂ (mem_succ_self n)
    · have hpr : ⟨k, y⟩ₖ ∈ r₁ := mem_restrictFun_iff.mpr ⟨hp, by simpa using hkn⟩
      exact (mem_restrictFun_iff.mp (hrEq ▸ hpr)).1

/-- The countable set `⋃_{N ∈ ω} ({N} ×ˢ ω ^ N)` of finite tuples in `ω`. -/
noncomputable def finiteOmegaSeqs : V :=
  ⋃ˢ repl (fun N ↦ {N} ×ˢ ((ω : V) ^ N)) (by set_definability) (ω : V)

lemma mem_finiteOmegaSeqs_iff {p : V} :
    p ∈ (finiteOmegaSeqs : V) ↔ ∃ N ∈ (ω : V), ∃ c ∈ (ω : V) ^ N, p = ⟨N, c⟩ₖ := by
  simp only [finiteOmegaSeqs, mem_sUnion_iff, repl_spec]
  constructor
  · rintro ⟨S, ⟨N, hN, rfl⟩, hpS⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := mem_prod_iff.mp hpS
    exact ⟨N, hN, c, hc, by rw [mem_singleton_iff.mp ha]⟩
  · rintro ⟨N, hN, c, hc, rfl⟩
    exact ⟨{N} ×ˢ ((ω : V) ^ N), ⟨N, hN, rfl⟩, kpair_mem_iff.mpr ⟨mem_singleton_iff.mpr rfl, hc⟩⟩

theorem finiteOmegaSeqs_cardLE_omega : (finiteOmegaSeqs : V) ≤# (ω : V) := by
  let F : V → V := fun p ↦ omegaPairCode (kpair.π₁ p) (seqCode (kpair.π₂ p) (kpair.π₁ p))
  have hF : ℒₛₑₜ-function₁[V] F := by unfold F; set_definability
  have hmap : ∀ p ∈ (finiteOmegaSeqs : V), F p ∈ (ω : V) := fun p hp ↦ by
    obtain ⟨N, hN, c, hc, rfl⟩ := mem_finiteOmegaSeqs_iff.mp hp
    simpa [F] using omegaPairCode_mem_ω hN (seqCode_mem_ω hN hc)
  refine ⟨graphOfDefinable finiteOmegaSeqs (ω : V) F hF, graphOfDefinable_mem_function hF hmap, ?_⟩
  intro p₁ p₂ k h₁ h₂
  obtain ⟨hp₁, _, hk₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
  obtain ⟨hp₂, _, hk₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
  obtain ⟨N₁, hN₁, c₁, hc₁, rfl⟩ := mem_finiteOmegaSeqs_iff.mp hp₁
  obtain ⟨N₂, hN₂, c₂, hc₂, rfl⟩ := mem_finiteOmegaSeqs_iff.mp hp₂
  have hEq : omegaPairCode N₁ (seqCode c₁ N₁) = omegaPairCode N₂ (seqCode c₂ N₂) := by
    simpa [F] using hk₁.symm.trans hk₂
  obtain ⟨rfl, hCode⟩ :=
    omegaPairCode_inj hN₁ (seqCode_mem_ω hN₁ hc₁) hN₂ (seqCode_mem_ω hN₂ hc₂) hEq
  rw [seqCode_inj hN₁ c₁ hc₁ c₂ hc₂ hCode]

/-! ### Product spaces, Cantor space, and Baire space -/

/-- `F` is an `I`-indexed family of topological spaces. -/
def IsTopologicalFamilyOn (F I : V) : Prop :=
  IsFunction F ∧ domain F = I ∧
  ∀ i ∈ I, F ‘ i = Topology.mk (Topology.space (F ‘ i)) (Topology.topology (F ‘ i)) ∧
    IsTopologicalSpace (F ‘ i)

instance IsTopologicalFamilyOn.definable : ℒₛₑₜ-relation[V] IsTopologicalFamilyOn := by
  unfold IsTopologicalFamilyOn; set_definability

/-- Union of the underlying spaces of a family `F` over `I`. -/
noncomputable def indexedSpaceUnion (F I : V) : V :=
  {x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ; ∃ i ∈ I, x ∈ Topology.space (F ‘ i)}

/-- Cartesian product `∏_{i ∈ I} space (F ‘ i)`. -/
noncomputable def productSpace (F I : V) : V :=
  {f ∈ indexedSpaceUnion F I ^ I ; ∀ i ∈ I, f ‘ i ∈ Topology.space (F ‘ i)}

/-- Subbasic cylinder `{f ∈ ∏ F | f ‘ i ∈ U}`. -/
noncomputable def productCylinder (F I i U : V) : V :=
  {f ∈ productSpace F I ; f ‘ i ∈ U}

instance indexedSpaceUnion.definable : ℒₛₑₜ-function₂[V] indexedSpaceUnion := by
  have h : (fun S F I : V ↦ S = indexedSpaceUnion F I) =
      fun S F I ↦ ∀ x, x ∈ S ↔ x ∈ ⋃ˢ ⋃ˢ ⋃ˢ range F ∧ ∃ i ∈ I, x ∈ Topology.space (F ‘ i) := by
    funext S F I; exact propext (by simp only [mem_ext_iff, indexedSpaceUnion, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun S F I ↦ S = indexedSpaceUnion F I)
  rw [h]; set_definability

instance productSpace.definable : ℒₛₑₜ-function₂[V] productSpace := by
  have h : (fun P F I : V ↦ P = productSpace F I) =
      fun P F I ↦ ∀ f, f ∈ P ↔ f ∈ indexedSpaceUnion F I ^ I ∧
        ∀ i ∈ I, f ‘ i ∈ Topology.space (F ‘ i) := by
    funext P F I; exact propext (by simp only [mem_ext_iff, productSpace, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun P F I ↦ P = productSpace F I)
  rw [h]; set_definability

/-- Subbasis of open cylinders (together with the whole carrier as unit, essential for empty
index sets) for the product topology on `productSpace F I`. -/
noncomputable def productSubbasis (F I : V) : V :=
  sep (℘ (productSpace F I))
    (fun W ↦ W = productSpace F I ∨
      ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i), W = productCylinder F I i U)
    (by
      have h : (fun W : V ↦ W = productSpace F I ∨
            ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i), W = productCylinder F I i U) =
          fun W ↦ W = productSpace F I ∨
            ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i),
              ∀ f, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U := by
        funext W; apply propext
        simp only [mem_ext_iff, productCylinder, mem_sep_iff]
      rw [h]; set_definability)

instance productSubbasis.definable : ℒₛₑₜ-function₂[V] productSubbasis := by
  have h : (fun S F I : V ↦ S = productSubbasis F I) =
      fun S F I ↦ ∀ W, W ∈ S ↔ W ∈ ℘ (productSpace F I) ∧
        (W = productSpace F I ∨ ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i),
          ∀ f, f ∈ W ↔ f ∈ productSpace F I ∧ f ‘ i ∈ U) := by
    funext S F I; apply propext
    simp only [mem_ext_iff, productSubbasis, productCylinder, mem_sep_iff]
  change ℒₛₑₜ-relation₃[V] (fun S F I ↦ S = productSubbasis F I)
  rw [h]; set_definability

@[simp] lemma mem_productSubbasis_or_carrier_iff {F I W : V} :
    W ∈ productSubbasis F I ↔ W ⊆ productSpace F I ∧
      (W = productSpace F I ∨
        ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i), W = productCylinder F I i U) := by
  simp only [productSubbasis, mem_sep_iff, mem_power_iff]

lemma mem_productSubbasis_iff {F I W : V} (hF : IsTopologicalFamilyOn F I) [IsNonempty I] :
    W ∈ productSubbasis F I ↔ W ⊆ productSpace F I ∧
      ∃ i ∈ I, ∃ U ∈ Topology.topology (F ‘ i), W = productCylinder F I i U := by
  constructor
  · intro hW
    obtain ⟨hWsub, hSide⟩ := mem_productSubbasis_or_carrier_iff.mp hW
    refine ⟨hWsub, ?_⟩
    rcases hSide with rfl | hCyl
    · obtain ⟨i, hi⟩ := (inferInstance : IsNonempty I).nonempty
      refine ⟨i, hi, Topology.space (F ‘ i), (hF.2.2 i hi).2.space_mem_topology, ?_⟩
      ext f
      simp only [productCylinder, mem_sep_iff]
      exact ⟨fun hf ↦ ⟨hf, (mem_sep_iff.mp hf).2 i hi⟩, And.left⟩
    · exact hCyl
  · intro hW
    exact mem_productSubbasis_or_carrier_iff.mpr ⟨hW.1, Or.inr hW.2⟩

lemma productSpace_mem_productSubbasis (F I : V) :
    productSpace F I ∈ productSubbasis F I :=
  mem_productSubbasis_or_carrier_iff.mpr ⟨subset_refl _, Or.inl rfl⟩

/-- Product topology on `productSpace F I`. -/
noncomputable def productTopology (F I : V) : V :=
  subbasisTopology (productSubbasis F I) (productSpace F I)

/-- Product topological space of a family `F` over `I`. -/
noncomputable def productTopologicalSpace (F I : V) : V :=
  Topology.mk (productSpace F I) (productTopology F I)

instance productTopology.definable : ℒₛₑₜ-function₂[V] productTopology := by
  unfold productTopology; set_definability

instance productTopologicalSpace.definable : ℒₛₑₜ-function₂[V] productTopologicalSpace := by
  unfold productTopologicalSpace; set_definability

@[simp] lemma space_productTopologicalSpace (F I : V) :
    Topology.space (productTopologicalSpace F I) = productSpace F I := by
  simp [productTopologicalSpace]

@[simp] lemma topology_productTopologicalSpace (F I : V) :
    Topology.topology (productTopologicalSpace F I) = productTopology F I := by
  simp [productTopologicalSpace]

lemma mem_indexedSpaceUnion_of_mem_space {F I i x : V} (hF : IsTopologicalFamilyOn F I)
    (hi : i ∈ I) (hx : x ∈ Topology.space (F ‘ i)) : x ∈ indexedSpaceUnion F I := by
  have : IsFunction F := hF.1
  have hFiRan : F ‘ i ∈ range F :=
    mem_range_of_kpair_mem ((IsFunction.value_eq_iff_kpair_mem (hF.2.1.symm ▸ hi)).mp rfl)
  have hFiEq : F ‘ i = ⟨Topology.space (F ‘ i), Topology.topology (F ‘ i)⟩ₖ := (hF.2.2 i hi).1
  have hpair : {Topology.space (F ‘ i)} ∈ F ‘ i := by
    have h : ({Topology.space (F ‘ i)} : V) ∈
        ⟨Topology.space (F ‘ i), Topology.topology (F ‘ i)⟩ₖ := by
      rw [kpair]; exact mem_insert.mpr (Or.inl rfl)
    exact Eq.mp (congrArg (({Topology.space (F ‘ i)} : V) ∈ ·) hFiEq.symm) h
  have hXmem : Topology.space (F ‘ i) ∈ ⋃ˢ ⋃ˢ range F :=
    mem_sUnion_iff.mpr ⟨{Topology.space (F ‘ i)}, mem_sUnion_iff.mpr ⟨F ‘ i, hFiRan, hpair⟩,
      mem_singleton_iff.mpr rfl⟩
  exact mem_sep_iff.mpr ⟨mem_sUnion_iff.mpr ⟨Topology.space (F ‘ i), hXmem, hx⟩, i, hi, hx⟩

lemma productSubbasis_isSubbasis_unconditional (F I : V) :
    IsSubbasisOn (productSubbasis F I) (productSpace F I) := by
  ext f
  constructor
  · intro hf
    obtain ⟨W, hW, hfW⟩ := mem_sUnion_iff.mp hf
    exact (mem_productSubbasis_or_carrier_iff.mp hW).1 f hfW
  · intro hf
    exact mem_sUnion_iff.mpr ⟨productSpace F I, productSpace_mem_productSubbasis F I, hf⟩

lemma productSubbasis_isSubbasis {F I : V} (_hF : IsTopologicalFamilyOn F I) (_hI : IsNonempty I) :
    IsSubbasisOn (productSubbasis F I) (productSpace F I) :=
  productSubbasis_isSubbasis_unconditional F I

lemma productTopology_isTopologyOn_unconditional (F I : V) :
    IsTopologyOn (productTopology F I) (productSpace F I) :=
  (productSubbasis_isSubbasis_unconditional F I).subbasisTopology_isTopologyOn

lemma productTopology_isTopologyOn {F I : V} (_hF : IsTopologicalFamilyOn F I)
    (_hI : IsNonempty I) : IsTopologyOn (productTopology F I) (productSpace F I) :=
  productTopology_isTopologyOn_unconditional F I

lemma productTopologicalSpace_isTopologicalSpace_unconditional (F I : V) :
    IsTopologicalSpace (productTopologicalSpace F I) := by
  simpa [IsTopologicalSpace, productTopologicalSpace] using
    productTopology_isTopologyOn_unconditional (V := V) F I

lemma productTopologicalSpace_isTopologicalSpace {F I : V} (hF : IsTopologicalFamilyOn F I)
    (hI : IsNonempty I) : IsTopologicalSpace (productTopologicalSpace F I) := by
  simpa [IsTopologicalSpace, productTopologicalSpace] using productTopology_isTopologyOn hF hI

/-- Constant family assigning `discreteSpace X` to every `i ∈ I`. -/
noncomputable def constantDiscreteFamily (X I : V) : V := I ×ˢ ({discreteSpace X} : V)

instance constantDiscreteFamily.definable : ℒₛₑₜ-function₂[V] constantDiscreteFamily := by
  unfold constantDiscreteFamily; set_definability

lemma constantDiscreteFamily_mem_function (X I : V) :
    constantDiscreteFamily X I ∈ ({discreteSpace X} : V) ^ I :=
  mem_function.intro (subset_refl _) fun _ hi ↦
    ExistsUnique.intro (discreteSpace X)
      (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)
      fun _ hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

lemma constantDiscreteFamily_value (X : V) {I i : V} (hi : i ∈ I) :
    (constantDiscreteFamily X I) ‘ i = discreteSpace X :=
  value_eq_of_kpair_mem (constantDiscreteFamily_mem_function X I)
    (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)

lemma constantDiscreteFamily_isTopologicalFamilyOn (X I : V) :
    IsTopologicalFamilyOn (constantDiscreteFamily X I) I := by
  have hf := constantDiscreteFamily_mem_function X I
  refine ⟨IsFunction.of_mem hf, domain_eq_of_mem_function hf, fun i hi ↦ ?_⟩
  rw [constantDiscreteFamily_value X hi]
  exact ⟨by simp [discreteSpace], discreteSpace_isTopologicalSpace X⟩

lemma productSpace_constantDiscreteFamily (X I : V) (hI : IsNonempty I) :
    productSpace (constantDiscreteFamily X I) I = X ^ I := by
  have hF := constantDiscreteFamily_isTopologicalFamilyOn X I
  ext f
  simp only [productSpace, mem_sep_iff]
  constructor
  · rintro ⟨hfFun, hcoord⟩
    refine mem_function.intro ?_ fun i hi ↦ ?_
    · intro p hp
      obtain ⟨i, y, rfl⟩ := (IsFunction.of_mem hfFun).mem_eq_kpair hp
      have hiI : i ∈ I := domain_eq_of_mem_function hfFun ▸ mem_domain_of_kpair_mem hp
      have hy : y = f ‘ i := (value_eq_of_kpair_mem hfFun hp).symm
      have hyX : f ‘ i ∈ X := by
        simpa [constantDiscreteFamily_value X hiI, discreteSpace] using hcoord i hiI
      exact kpair_mem_iff.mpr ⟨hiI, hy ▸ hyX⟩
    · exact exists_unique_of_mem_function hfFun i hi
  · intro hf
    have hXsub : X ⊆ indexedSpaceUnion (constantDiscreteFamily X I) I := fun x hx ↦ by
      obtain ⟨i₀, hi₀⟩ := hI.nonempty
      exact mem_indexedSpaceUnion_of_mem_space hF hi₀
        (by simpa [constantDiscreteFamily_value X hi₀, discreteSpace] using hx)
    exact ⟨mem_function_of_mem_function_of_subset hf hXsub, fun i hi ↦ by
      simpa [constantDiscreteFamily_value X hi, discreteSpace] using
        range_subset_of_mem_function hf _ (value_mem_range hf hi)⟩

/-- Cantor family: `ω`-indexed constant family of the discrete two-point space. -/
noncomputable def cantorFamily : V := constantDiscreteFamily (2 : V) (ω : V)

/-- Cantor space `2 ^ ω` with the product topology. -/
noncomputable def cantorSpace : V := productTopologicalSpace cantorFamily (ω : V)

/-- Baire family: `ω`-indexed constant family of the discrete space `ω`. -/
noncomputable def baireFamily : V := constantDiscreteFamily (ω : V) (ω : V)

/-- Baire space `ω ^ ω` with the product topology. -/
noncomputable def baireSpace : V := productTopologicalSpace baireFamily (ω : V)

lemma cantorFamily_isTopologicalFamilyOn : IsTopologicalFamilyOn (cantorFamily : V) (ω : V) :=
  constantDiscreteFamily_isTopologicalFamilyOn 2 ω

lemma cantorSpace_isTopologicalSpace : IsTopologicalSpace (cantorSpace : V) :=
  productTopologicalSpace_isTopologicalSpace cantorFamily_isTopologicalFamilyOn ⟨0, zero_mem_ω⟩

lemma space_cantorSpace : Topology.space (cantorSpace : V) = (2 : V) ^ (ω : V) := by
  simpa [cantorSpace, cantorFamily] using
    productSpace_constantDiscreteFamily (V := V) 2 ω ⟨0, zero_mem_ω⟩

lemma baireFamily_isTopologicalFamilyOn : IsTopologicalFamilyOn (baireFamily : V) (ω : V) :=
  constantDiscreteFamily_isTopologicalFamilyOn ω ω

lemma baireSpace_isTopologicalSpace : IsTopologicalSpace (baireSpace : V) :=
  productTopologicalSpace_isTopologicalSpace baireFamily_isTopologicalFamilyOn ⟨0, zero_mem_ω⟩

lemma space_baireSpace : Topology.space (baireSpace : V) = (ω : V) ^ (ω : V) := by
  simpa [baireSpace, baireFamily] using
    productSpace_constantDiscreteFamily (V := V) ω ω ⟨0, zero_mem_ω⟩

/-! ### Separability of countable products -/

private noncomputable def densePrefixVal (E N c i : V) : V := by
  classical exact if i ∈ N then (E ‘ i) ‘ (c ‘ i) else (E ‘ i) ‘ 0

private lemma densePrefixVal_definable (E N c : V) : ℒₛₑₜ-function₁[V] (densePrefixVal E N c) := by
  have h : (fun y i : V ↦ y = densePrefixVal E N c i) =
      fun y i ↦ (i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨ (i ∉ N ∧ y = (E ‘ i) ‘ 0) := by
    funext y i; apply propext; by_cases hi : i ∈ N <;> simp [densePrefixVal, hi]
  change ℒₛₑₜ-relation[V] (fun y i ↦ y = densePrefixVal E N c i)
  rw [h]; set_definability

private def IsDensePrefixPair (E N c p : V) : Prop :=
  ∃ i ∈ (ω : V), ∃ y,
    ((i ∈ N ∧ y = (E ‘ i) ‘ (c ‘ i)) ∨ (i ∉ N ∧ y = (E ‘ i) ‘ 0)) ∧ p = ⟨i, y⟩ₖ

private instance IsDensePrefixPair.definable : ℒₛₑₜ-relation₄[V] IsDensePrefixPair := by
  unfold IsDensePrefixPair; set_definability

private noncomputable def densePrefixPoint (E N c : V) : V :=
  funOfRepl (ω : V) (densePrefixVal E N c) (densePrefixVal_definable E N c)

private instance densePrefixPoint.definable : ℒₛₑₜ-function₃[V] densePrefixPoint := by
  have h : (fun f E N c : V ↦ f = densePrefixPoint E N c) =
      fun f E N c ↦ ∀ p, p ∈ f ↔ IsDensePrefixPair E N c p := by
    funext f E N c; apply propext
    rw [mem_ext_iff]
    refine forall_congr' fun p ↦ iff_congr Iff.rfl ?_
    rw [densePrefixPoint, mem_funOfRepl_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨i, hi, densePrefixVal E N c i, ?_, rfl⟩
      by_cases hiN : i ∈ N <;> simp [densePrefixVal, hiN]
    · rintro ⟨i, hi, y, hy, rfl⟩
      refine ⟨i, hi, ?_⟩
      rcases hy with ⟨hiN, rfl⟩ | ⟨hiN, rfl⟩ <;> simp [densePrefixVal, hiN]
  change ℒₛₑₜ-relation₄[V] (fun f E N c ↦ f = densePrefixPoint E N c)
  rw [h]; set_definability

private lemma densePrefixPoint_value (E N c : V) {i : V} (hi : i ∈ (ω : V)) :
    (densePrefixPoint E N c) ‘ i = densePrefixVal E N c i :=
  value_funOfRepl hi

private lemma densePrefixPoint_mem_productSpace {F E N c : V}
    (hF : IsTopologicalFamilyOn F (ω : V)) (hE : IsDenseSequenceFamilyOn F E (ω : V))
    (hc : c ∈ (ω : V) ^ N) :
    densePrefixPoint E N c ∈ productSpace F (ω : V) := by
  have hcoord : ∀ i ∈ (ω : V), densePrefixVal E N c i ∈ Topology.space (F ‘ i) := by
    intro i hi
    have hEi := (hE.2.2 i hi).1
    by_cases hiN : i ∈ N
    · simp only [densePrefixVal, hiN, ite_true]
      exact hEi.value_mem_space (range_subset_of_mem_function hc _ (value_mem_range hc hiN))
    · simp only [densePrefixVal, hiN, ite_false]
      exact hEi.value_mem_space zero_mem_ω
  refine mem_sep_iff.mpr ⟨funOfRepl_mem_function fun i hi ↦
    mem_indexedSpaceUnion_of_mem_space hF hi (hcoord i hi), fun i hi ↦ ?_⟩
  rw [densePrefixPoint_value E N c hi]; exact hcoord i hi

private lemma exists_bound_ω_of_mem_fun {n f : V} (hn : n ∈ (ω : V)) (hf : f ∈ (ω : V) ^ n) :
    ∃ N ∈ (ω : V), range f ⊆ N := by
  have hP : ℒₛₑₜ-predicate[V] (fun k ↦ ∀ g ∈ (ω : V) ^ k, ∃ N ∈ (ω : V), range g ⊆ N) := by
    set_definability
  have hAll : ∀ k ∈ (ω : V), ∀ g ∈ (ω : V) ^ k, ∃ N ∈ (ω : V), range g ⊆ N := by
    refine naturalNumber_induction _ hP
      (fun g hg ↦ ⟨0, zero_mem_ω, fun y hy ↦ by
        obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
        have hx : x ∈ (0 : V) := domain_eq_of_mem_function hg ▸ mem_domain_of_kpair_mem hxy
        exact (not_mem_empty (zero_def (V := V) ▸ hx)).elim⟩)
      fun k _ ih g hg ↦ ?_
    let g' : V := restrictFun g k
    have hg' : g' ∈ (ω : V) ^ k := restrict_mem_ω_pow hg
    obtain ⟨N₁, hN₁ω, hN₁⟩ := ih g' hg'
    have hgkω : g ‘ k ∈ (ω : V) :=
      range_subset_of_mem_function hg _ (value_mem_range hg (mem_succ_self k))
    have : IsOrdinal N₁ := IsOrdinal.nat hN₁ω
    have : IsOrdinal (g ‘ k) := IsOrdinal.nat hgkω
    rcases IsOrdinal.subset_or_supset (α := N₁) (β := g ‘ k) with hle | hge
    · refine ⟨succ (g ‘ k), ω_succ_closed hgkω, fun y hy ↦ ?_⟩
      obtain ⟨a, hay⟩ := mem_range_iff.mp hy
      have ha : a ∈ succ k := domain_eq_of_mem_function hg ▸ mem_domain_of_kpair_mem hay
      rcases mem_succ_iff.mp ha with hEq | hak
      · subst hEq; rw [← value_eq_of_kpair_mem hg hay]; exact mem_succ_self _
      · have hy' : y ∈ range g' :=
          mem_range_iff.mpr ⟨a, mem_restrictFun_iff.mpr ⟨hay, by simpa using hak⟩⟩
        exact mem_succ_iff.mpr (Or.inr (hle y (hN₁ y hy')))
    · refine ⟨succ N₁, ω_succ_closed hN₁ω, fun y hy ↦ ?_⟩
      obtain ⟨a, hay⟩ := mem_range_iff.mp hy
      have ha : a ∈ succ k := domain_eq_of_mem_function hg ▸ mem_domain_of_kpair_mem hay
      rcases mem_succ_iff.mp ha with hEq | hak
      · rw [hEq] at hay; rw [← value_eq_of_kpair_mem hg hay]
        rcases IsOrdinal.mem_trichotomy (g ‘ k) N₁ with hm | he | hg'
        · exact mem_succ_iff.mpr (Or.inr hm)
        · exact mem_succ_iff.mpr (Or.inl he)
        · exact (mem_irrefl N₁ (hge N₁ hg')).elim
      · have hy' : y ∈ range g' :=
          mem_range_iff.mpr ⟨a, mem_restrictFun_iff.mpr ⟨hay, by simpa using hak⟩⟩
        exact mem_succ_iff.mpr (Or.inr (hN₁ y hy'))
  exact hAll n hn f hf

private def IsProdCoord (F W i : V) : Prop :=
  i ∈ (ω : V) ∧ ∃ Vopen ∈ Topology.topology (F ‘ i), W = productCylinder F (ω : V) i Vopen

private instance IsProdCoord.definable : ℒₛₑₜ-relation₃[V] IsProdCoord := by
  have h : (fun F W i : V ↦ IsProdCoord F W i) =
      fun F W i ↦ i ∈ (ω : V) ∧ ∃ Vopen ∈ Topology.topology (F ‘ i),
        ∀ f, f ∈ W ↔ f ∈ productSpace F (ω : V) ∧ f ‘ i ∈ Vopen := by
    funext F W i; apply propext
    simp only [IsProdCoord, mem_ext_iff, productCylinder, mem_sep_iff]
  change ℒₛₑₜ-relation₃[V] (fun F W i ↦ IsProdCoord F W i)
  rw [h]; set_definability

private noncomputable def prodCoordOf (F W : V) : V := by
  classical
  exact if h : ∃ i : Ordinal V, IsProdCoord F W i.val then
    (Classical.choose (exists_minimal _ (by set_definability) h)).val else ∅

private instance prodCoordOf.definable : ℒₛₑₜ-function₂[V] prodCoordOf := by
  have hEq : (fun y F W : V ↦ y = prodCoordOf F W) = fun y F W ↦
      (IsProdCoord F W y ∧ ∀ j ∈ y, ¬ IsProdCoord F W j) ∨
      ((∀ i ∈ (ω : V), ¬ IsProdCoord F W i) ∧ y = ∅) := by
    classical
    funext y F W; apply propext
    by_cases hex : ∃ i : Ordinal V, IsProdCoord F W i.val
    · have hdef : prodCoordOf F W =
          (Classical.choose (exists_minimal _ (by set_definability) hex)).val := by
        simp [prodCoordOf, hex]
      rw [hdef]
      obtain ⟨h1, hmin⟩ := Classical.choose_spec (exists_minimal _ (by set_definability) hex)
      constructor
      · rintro rfl
        refine Or.inl ⟨h1, fun j hj hcj ↦ ?_⟩
        exact not_lt_of_ge (hmin ⟨j, IsOrdinal.nat hcj.1⟩ hcj) (Ordinal.lt_def.mpr hj)
      · rintro (⟨hy, hymin⟩ | ⟨hnone, _⟩)
        · have hle1 := hmin ⟨y, IsOrdinal.nat hy.1⟩ hy
          have : IsOrdinal y := IsOrdinal.nat hy.1
          rcases IsOrdinal.mem_trichotomy
              (Classical.choose (exists_minimal _ (by set_definability) hex)).val y with
                hlt | heq | hgt
          · exact (hymin _ hlt h1).elim
          · exact heq.symm
          · exact (not_lt_of_ge hle1 (Ordinal.lt_def.mpr hgt)).elim
        · obtain ⟨i, hi⟩ := hex; exact (hnone i.val hi.1 hi).elim
    · have hdef : prodCoordOf F W = ∅ := by simp [prodCoordOf, hex]
      rw [hdef]
      have hnone : ∀ i ∈ (ω : V), ¬ IsProdCoord F W i := fun i hi hc ↦
        hex ⟨⟨i, IsOrdinal.nat hi⟩, hc⟩
      constructor
      · intro hy; exact Or.inr ⟨hnone, hy⟩
      · rintro (⟨hy, _⟩ | ⟨_, hy⟩)
        · exact (hnone y hy.1 hy).elim
        · exact hy
  change ℒₛₑₜ-relation₃[V] (fun y F W ↦ y = prodCoordOf F W)
  rw [hEq]; set_definability

private noncomputable def prodUpdVal (x i y j : V) : V := by
  classical exact if j = i then y else x ‘ j

private lemma prodUpdVal_definable (x i y : V) : ℒₛₑₜ-function₁[V] (prodUpdVal x i y) := by
  have h : (fun z j : V ↦ z = prodUpdVal x i y j) =
      fun z j ↦ (j = i ∧ z = y) ∨ (j ≠ i ∧ z = x ‘ j) := by
    funext z j; apply propext; by_cases hji : j = i <;> simp [prodUpdVal, hji]
  change ℒₛₑₜ-relation[V] (fun z j ↦ z = prodUpdVal x i y j)
  rw [h]; set_definability

private def IsProdUpdPair (x i y p : V) : Prop :=
  ∃ j ∈ (ω : V), ∃ z, ((j = i ∧ z = y) ∨ (j ≠ i ∧ z = x ‘ j)) ∧ p = ⟨j, z⟩ₖ

private instance IsProdUpdPair.definable : ℒₛₑₜ-relation₄[V] IsProdUpdPair := by
  unfold IsProdUpdPair; set_definability

private noncomputable def prodUpdateAt (x i y : V) : V :=
  funOfRepl (ω : V) (prodUpdVal x i y) (prodUpdVal_definable x i y)

private instance prodUpdateAt.definable : ℒₛₑₜ-function₃[V] prodUpdateAt := by
  have h : (fun f x i y : V ↦ f = prodUpdateAt x i y) =
      fun f x i y ↦ ∀ p, p ∈ f ↔ IsProdUpdPair x i y p := by
    funext f x i y; apply propext; rw [mem_ext_iff]
    refine forall_congr' fun p ↦ iff_congr Iff.rfl ?_
    rw [prodUpdateAt, mem_funOfRepl_iff]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨j, hj, prodUpdVal x i y j, ?_, rfl⟩
      by_cases hji : j = i <;> simp [prodUpdVal, hji]
    · rintro ⟨j, hj, z, hz, rfl⟩
      refine ⟨j, hj, ?_⟩
      rcases hz with ⟨hji, rfl⟩ | ⟨hji, rfl⟩ <;> simp [prodUpdVal, hji]
  change ℒₛₑₜ-relation₄[V] (fun f x i y ↦ f = prodUpdateAt x i y)
  rw [h]; set_definability

private lemma prodCoordOf_spec {F W : V} (hF : IsTopologicalFamilyOn F (ω : V))
    (hW : W ∈ productSubbasis F (ω : V)) : IsProdCoord F W (prodCoordOf F W) := by
  classical
  have : IsNonempty (ω : V) := ⟨0, zero_mem_ω⟩
  obtain ⟨_, i, hiω, Vopen, hVopen, hWeq⟩ := (mem_productSubbasis_iff hF).mp hW
  have hex : ∃ i : Ordinal V, IsProdCoord F W i.val :=
    ⟨⟨i, IsOrdinal.nat hiω⟩, hiω, Vopen, hVopen, hWeq⟩
  have hdef : prodCoordOf F W =
      (Classical.choose (exists_minimal _ (by set_definability) hex)).val := by
    simp [prodCoordOf, hex]
  rw [hdef]
  exact (Classical.choose_spec (exists_minimal _ (by set_definability) hex)).1

private lemma prodUpdateAt_mem {F x i y : V} (hF : IsTopologicalFamilyOn F (ω : V))
    (hxP : x ∈ productSpace F (ω : V)) (hy : y ∈ Topology.space (F ‘ i)) :
    prodUpdateAt x i y ∈ productSpace F (ω : V) := by
  have hValMem : ∀ j ∈ (ω : V), prodUpdVal x i y j ∈ Topology.space (F ‘ j) := fun j hj ↦ by
    by_cases hji : j = i
    · simp only [prodUpdVal, hji, ite_true]; exact hji ▸ hy
    · simp only [prodUpdVal, hji, ite_false]; exact (mem_sep_iff.mp hxP).2 j hj
  refine mem_sep_iff.mpr ⟨funOfRepl_mem_function fun j hj ↦
    mem_indexedSpaceUnion_of_mem_space hF hj (hValMem j hj), fun j hj ↦ ?_⟩
  rw [prodUpdateAt, value_funOfRepl hj]; exact hValMem j hj

private lemma prodUpdateAt_value {x i y : V} (hi : i ∈ (ω : V)) :
    (prodUpdateAt x i y) ‘ i = y := by
  rw [prodUpdateAt, value_funOfRepl hi]; simp [prodUpdVal]

private lemma prodUpdateAt_self {F x i : V} (hF : IsTopologicalFamilyOn F (ω : V))
    (hxP : x ∈ productSpace F (ω : V)) (hi : i ∈ (ω : V)) :
    prodUpdateAt x i (x ‘ i) = x := by
  have hxFun : x ∈ indexedSpaceUnion F (ω : V) ^ (ω : V) := (mem_sep_iff.mp hxP).1
  have hUpdFun : prodUpdateAt x i (x ‘ i) ∈ indexedSpaceUnion F (ω : V) ^ (ω : V) :=
    (mem_sep_iff.mp (prodUpdateAt_mem hF hxP ((mem_sep_iff.mp hxP).2 i hi))).1
  apply function_eq_of_subset hUpdFun hxFun
  intro p hp
  obtain ⟨j, hjω, rfl⟩ := mem_funOfRepl_iff.mp hp
  by_cases hji : j = i
  · simp only [prodUpdVal, hji, ite_true]; exact kpair_mem_of_mem_function hxFun hi
  · simp only [prodUpdVal, hji, ite_false]; exact kpair_mem_of_mem_function hxFun hjω

private noncomputable def prodSlice (F x ℱ i : V) : V :=
  sep (Topology.space (F ‘ i))
    (fun y ↦ ∀ W ∈ ℱ, prodCoordOf F W = i → prodUpdateAt x i y ∈ W) (by set_definability)

private lemma product_openSlice {F x ℱ n enum i : V}
    (hF : IsTopologicalFamilyOn F (ω : V)) (hxP : x ∈ productSpace F (ω : V))
    (hnω : n ∈ (ω : V)) (hEnum : Bijective enum n ℱ)
    (hℱsub : ℱ ⊆ productSubbasis F (ω : V)) (hiω : i ∈ (ω : V)) :
    prodSlice F x ℱ i ∈ Topology.topology (F ‘ i) := by
  have hTi : IsTopologicalSpace (F ‘ i) := (hF.2.2 i hiω).2
  let P (k : V) : Prop := k ⊆ n →
      ∃ U ∈ Topology.topology (F ‘ i),
        ∀ y, y ∈ U ↔ y ∈ Topology.space (F ‘ i) ∧
          ∀ j ∈ k, prodCoordOf F (enum ‘ j) = i → prodUpdateAt x i y ∈ enum ‘ j
  have hPk : ℒₛₑₜ-predicate[V] P := by unfold P; set_definability
  have hInd : ∀ k ∈ (ω : V), P k := by
    refine naturalNumber_induction P hPk
      (fun _ ↦ ⟨Topology.space (F ‘ i), hTi.space_mem_topology, fun y ↦ by simp [zero_def]⟩)
      fun k _ ih hksub ↦ ?_
    have hkPrev : k ⊆ n := fun j hj ↦ hksub j (mem_succ_iff.mpr (Or.inr hj))
    obtain ⟨Uprev, hUprevOpen, hUprevSpec⟩ := ih hkPrev
    have hkn : k ∈ n := hksub k (mem_succ_self k)
    have hWℱ : enum ‘ k ∈ ℱ := hEnum.2.2 ▸ value_mem_range hEnum.1 hkn
    by_cases hci : prodCoordOf F (enum ‘ k) = i
    · obtain ⟨_, Vopen, hVopen, hWeq⟩ := prodCoordOf_spec hF (hℱsub _ hWℱ)
      rw [hci] at hVopen hWeq
      refine ⟨Uprev ∩ Vopen, hTi.inter_mem hUprevOpen hVopen, fun y ↦ ?_⟩
      simp only [mem_inter_iff, hUprevSpec, mem_succ_iff]
      constructor
      · rintro ⟨⟨hyX, hprev⟩, hyV⟩
        refine ⟨hyX, fun j hj hcj ↦ ?_⟩
        rcases hj with rfl | hjk
        · rw [hWeq, productCylinder, mem_sep_iff, prodUpdateAt_value hiω]
          exact ⟨prodUpdateAt_mem hF hxP hyX, hyV⟩
        · exact hprev j hjk hcj
      · rintro ⟨hyX, hall⟩
        refine ⟨⟨hyX, fun j hj ↦ hall j (Or.inr hj)⟩, ?_⟩
        have hmem : prodUpdateAt x i y ∈ enum ‘ k := hall k (Or.inl rfl) hci
        rw [hWeq, productCylinder, mem_sep_iff, prodUpdateAt_value hiω] at hmem
        exact hmem.2
    · refine ⟨Uprev, hUprevOpen, fun y ↦ ?_⟩
      simp only [hUprevSpec, mem_succ_iff]
      exact ⟨fun ⟨hy, h⟩ ↦ ⟨hy, fun j hj hc ↦
          hj.elim (fun hEq ↦ (hci (hEq ▸ hc)).elim) (fun hjk ↦ h j hjk hc)⟩,
        fun ⟨hy, h⟩ ↦ ⟨hy, fun j hj ↦ h j (Or.inr hj)⟩⟩
  obtain ⟨U, hUopen, hUspec⟩ := hInd n hnω (subset_refl n)
  have hEqU : prodSlice F x ℱ i = U := by
    ext y
    rw [hUspec]
    simp only [prodSlice, mem_sep_iff]
    refine and_congr_right fun _ ↦
      ⟨fun h j hj ↦ h (enum ‘ j) (hEnum.2.2 ▸ value_mem_range hEnum.1 hj), fun h W hW ↦ ?_⟩
    obtain ⟨j, hjW⟩ := mem_range_iff.mp (hEnum.2.2.symm ▸ hW)
    have hjn : j ∈ n := domain_eq_of_mem_function hEnum.1 ▸ mem_domain_of_kpair_mem hjW
    rw [← value_eq_of_kpair_mem hEnum.1 hjW]; exact h j hjn
  rw [hEqU]; exact hUopen

private noncomputable def densePrefixGraph (F E : V) : V :=
  graphOfDefinable finiteOmegaSeqs (productSpace F (ω : V))
    (fun p ↦ densePrefixPoint E (kpair.π₁ p) (kpair.π₂ p)) (by set_definability)

private lemma densePrefixGraph_mem_function {F E : V}
    (hF : IsTopologicalFamilyOn F (ω : V)) (hE : IsDenseSequenceFamilyOn F E (ω : V)) :
    densePrefixGraph F E ∈ productSpace F (ω : V) ^ (finiteOmegaSeqs : V) := by
  unfold densePrefixGraph
  exact graphOfDefinable_mem_function _ fun p hp ↦ by
    obtain ⟨N, _, c, hc, rfl⟩ := mem_finiteOmegaSeqs_iff.mp hp
    simpa using densePrefixPoint_mem_productSpace hF hE hc

private lemma densePrefixPoint_mem_range_graph {F E N c : V}
    (hF : IsTopologicalFamilyOn F (ω : V)) (hE : IsDenseSequenceFamilyOn F E (ω : V))
    (hN : N ∈ (ω : V)) (hc : c ∈ (ω : V) ^ N) :
    densePrefixPoint E N c ∈ range (densePrefixGraph F E) :=
  mem_range_iff.mpr ⟨⟨N, c⟩ₖ, kpair_mem_graphOfDefinable_iff.mpr
    ⟨mem_finiteOmegaSeqs_iff.mpr ⟨N, hN, c, hc, rfl⟩,
      densePrefixPoint_mem_productSpace hF hE hc, by simp⟩⟩

private def ProdChoiceRel (F E x ℱ i m : V) : Prop :=
  m ∈ (ω : V) ∧ (E ‘ i) ‘ m ∈ Topology.space (F ‘ i) ∧
    ∀ W ∈ ℱ, prodCoordOf F W = i → prodUpdateAt x i ((E ‘ i) ‘ m) ∈ W

private lemma prodChoiceRel_definable (F E x ℱ : V) :
    ℒₛₑₜ-relation[V] (ProdChoiceRel F E x ℱ) := by
  unfold ProdChoiceRel; set_definability

private noncomputable def prodCoordSeq (F n enum : V) : V :=
  funOfRepl n (fun k ↦ prodCoordOf F (enum ‘ k)) (by set_definability)

/-- Any countable product of topological spaces equipped with a family of dense sequences is
separable (without AC). -/
theorem productTopologicalSpace_separable_of_dense_sequences {F E : V}
    (hF : IsTopologicalFamilyOn F (ω : V)) (hE : IsDenseSequenceFamilyOn F E (ω : V)) :
    IsSeparable (productTopologicalSpace F (ω : V)) := by
  have hg := densePrefixGraph_mem_function hF hE
  refine ⟨range (densePrefixGraph F E),
    range_cardLE_omega_of_mem_function_of_cardLE_omega hg finiteOmegaSeqs_cardLE_omega,
    by rw [space_productTopologicalSpace]; exact range_subset_of_mem_function hg,
    fun x hx U hU ↦ ?_⟩
  have hxP : x ∈ productSpace F (ω : V) := by simpa using hx
  obtain ⟨_, O, hOopen, hxO, hOU⟩ := hU
  have hOmem : O ∈ basisTopology (finiteIntersections (productSubbasis F (ω : V))
      (productSpace F (ω : V))) (productSpace F (ω : V)) := by
    simpa [productTopologicalSpace, productTopology, subbasisTopology] using hOopen
  obtain ⟨B, hBmem, hxB, hBO⟩ := (mem_basisTopology_iff.mp hOmem).2 x hxO
  obtain ⟨_, ℱ, hℱsub, ⟨n, hnω, hℱeq⟩, hℱne, rfl⟩ := mem_sep_iff.mp hBmem
  obtain ⟨enum, hEnum⟩ := hℱeq.symm.exists_bijective
  have hCoordSeq : prodCoordSeq F n enum ∈ (ω : V) ^ n := funOfRepl_mem_function fun k hk ↦
    (prodCoordOf_spec hF (hℱsub _ (hEnum.2.2 ▸ value_mem_range hEnum.1 hk))).1
  obtain ⟨N, hNω, hNbound⟩ := exists_bound_ω_of_mem_fun hnω hCoordSeq
  have hMeet : ∀ i ∈ (ω : V), ∃ m ∈ (ω : V), (E ‘ i) ‘ m ∈ prodSlice F x ℱ i := by
    intro i hiω
    have hTi : IsTopologicalSpace (F ‘ i) := (hF.2.2 i hiω).2
    have hDense : IsDense (F ‘ i) (range (E ‘ i)) :=
      IsDense.of_closure_eq_space hTi
        (range_subset_of_mem_function (hE.2.2 i hiω).1) (hE.2.2 i hiω).2
    have hSliceMem : x ‘ i ∈ prodSlice F x ℱ i :=
      mem_sep_iff.mpr ⟨(mem_sep_iff.mp hxP).2 i hiω, fun W hW _ ↦
        (prodUpdateAt_self hF hxP hiω).symm ▸ (mem_sInter_iff.mp hxB).2 W hW⟩
    obtain ⟨z, hz⟩ := hDense.2 (x ‘ i) ((mem_sep_iff.mp hxP).2 i hiω) (prodSlice F x ℱ i)
      (IsNeighborhood.of_open hTi (product_openSlice hF hxP hnω hEnum hℱsub hiω) hSliceMem)
    obtain ⟨hzU, hzRan⟩ := mem_inter_iff.mp hz
    obtain ⟨m, hmz⟩ := mem_range_iff.mp hzRan
    have hmω : m ∈ (ω : V) :=
      domain_eq_of_mem_function (hE.2.2 i hiω).1 ▸ mem_domain_of_kpair_mem hmz
    exact ⟨m, hmω, (value_eq_of_kpair_mem (hE.2.2 i hiω).1 hmz).symm ▸ hzU⟩
  obtain ⟨c, hcFun, hcSpec⟩ :=
    exists_leastCodeSelector (identity_mem_function (ω : V)) (identity_injective (ω : V))
      (prodChoiceRel_definable F E x ℱ) fun i hiN ↦ by
        have hiω : i ∈ (ω : V) := IsTransitive.ω.transitive N hNω i hiN
        obtain ⟨m, hmω, hmU⟩ := hMeet i hiω
        obtain ⟨h1, h2⟩ := mem_sep_iff.mp hmU
        exact ⟨m, hmω, hmω, h1, h2⟩
  let p : V := densePrefixPoint E N c
  have hpB : p ∈ ⋂ˢ ℱ := mem_sInter_iff.mpr ⟨hℱne, fun W hW ↦ by
    obtain ⟨hiω, Vopen, _, hWeq⟩ := prodCoordOf_spec hF (hℱsub W hW)
    let i := prodCoordOf F W
    have hiN : i ∈ N := by
      obtain ⟨k, hkW⟩ := mem_range_iff.mp (hEnum.2.2.symm ▸ hW)
      have hkn : k ∈ n := domain_eq_of_mem_function hEnum.1 ▸ mem_domain_of_kpair_mem hkW
      have hiRan : i ∈ range (prodCoordSeq F n enum) := mem_range_iff.mpr ⟨k,
        kpair_mem_funOfRepl_iff.mpr ⟨hkn, by rw [value_eq_of_kpair_mem hEnum.1 hkW]⟩⟩
      exact hNbound i hiRan
    have hpi : p ‘ i = (E ‘ i) ‘ (c ‘ i) := by
      have hiN' : prodCoordOf F W ∈ N := hiN
      rw [densePrefixPoint_value E N c hiω]; simp [densePrefixVal, i, hiN']
    have hUpdW : prodUpdateAt x i (p ‘ i) ∈ W := hpi.symm ▸ (hcSpec i hiN).2.2 W hW rfl
    rw [hWeq, productCylinder, mem_sep_iff] at hUpdW ⊢
    rw [prodUpdateAt_value hiω] at hUpdW
    exact ⟨densePrefixPoint_mem_productSpace hF hE hcFun, hUpdW.2⟩⟩
  exact ⟨p, mem_inter_iff.mpr ⟨hOU p (hBO p hpB),
    densePrefixPoint_mem_range_graph hF hE hNω hcFun⟩⟩

/-- Cantor space `2 ^ ω` is separable. -/
theorem cantorSpace_isSeparable : IsSeparable (cantorSpace : V) := by
  let s : V := ({(0 : V)} ×ˢ {(0 : V)}) ∪ (((ω : V) \ {(0 : V)}) ×ˢ {(1 : V)})
  have h12 : (1 : V) ∈ (2 : V) := mem_succ_self (1 : V)
  have h02 : (0 : V) ∈ (2 : V) := mem_succ_iff.mpr (Or.inr (mem_succ_self (0 : V)))
  have hsFun : s ∈ (2 : V) ^ (ω : V) := by
    apply mem_function.intro
    · intro p hp
      rcases mem_union_iff.mp hp with hp0 | hp1
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp0
        exact kpair_mem_iff.mpr
          ⟨mem_singleton_iff.mp ha ▸ zero_mem_ω, mem_singleton_iff.mp hb ▸ h02⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp1
        exact kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp ha).1, mem_singleton_iff.mp hb ▸ h12⟩
    · intro n hn
      by_cases hn0 : n = 0
      · subst hn0
        refine ExistsUnique.intro (0 : V)
          (mem_union_iff.mpr (Or.inl (kpair_mem_iff.mpr
            ⟨mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩))) fun y hy ↦ ?_
        rcases mem_union_iff.mp hy with h0 | h1
        · exact mem_singleton_iff.mp (kpair_mem_iff.mp h0).2
        · exact ((mem_sdiff_iff.mp (kpair_mem_iff.mp h1).1).2 (mem_singleton_iff.mpr rfl)).elim
      · refine ExistsUnique.intro (1 : V)
          (mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
            ⟨mem_sdiff_iff.mpr ⟨hn, mem_singleton_iff.not.mpr hn0⟩,
             mem_singleton_iff.mpr rfl⟩))) fun y hy ↦ ?_
        rcases mem_union_iff.mp hy with h0 | h1
        · exact (hn0 (mem_singleton_iff.mp (kpair_mem_iff.mp h0).1)).elim
        · exact mem_singleton_iff.mp (kpair_mem_iff.mp h1).2
  have hsRan : range s = (2 : V) := by
    ext y
    constructor
    · intro hy; exact range_subset_of_mem_function hsFun y hy
    · intro hy
      rcases mem_succ_iff.mp hy with rfl | hy1
      · exact mem_range_iff.mpr ⟨(1 : V), mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
          ⟨mem_sdiff_iff.mpr ⟨one_mem_ω, mem_singleton_iff.not.mpr one_ne_zero⟩,
           mem_singleton_iff.mpr rfl⟩))⟩
      · have hy0 : y = (0 : V) := by
          have : y ∈ succ (0 : V) := hy1
          simpa [zero_def] using mem_succ_iff.mp this
        subst hy0
        exact mem_range_iff.mpr ⟨(0 : V), mem_union_iff.mpr (Or.inl (kpair_mem_iff.mpr
          ⟨mem_singleton_iff.mpr rfl, mem_singleton_iff.mpr rfl⟩))⟩
  have hsDense : IsDenseSequenceIn (discreteSpace (2 : V)) s :=
    ⟨by simpa [IsSequenceIn, discreteSpace] using hsFun, by
      rw [hsRan]
      simpa [discreteSpace] using closure_eq_self_of_isClosed
        (discreteSpace_isTopologicalSpace (2 : V))
        (discreteSpace_isTopologicalSpace (2 : V)).closed_space⟩
  let E : V := (ω : V) ×ˢ {s}
  have hEfun : E ∈ ({s} : V) ^ (ω : V) := mem_function.intro (subset_refl _) fun _ hi ↦
    ExistsUnique.intro s (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)
      fun _ hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  have hE : IsDenseSequenceFamilyOn (cantorFamily : V) E (ω : V) := by
    refine ⟨IsFunction.of_mem hEfun, domain_eq_of_mem_function hEfun, fun i hi ↦ ?_⟩
    rw [cantorFamily, constantDiscreteFamily_value (2 : V) hi,
      value_eq_of_kpair_mem hEfun (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)]
    exact hsDense
  exact productTopologicalSpace_separable_of_dense_sequences cantorFamily_isTopologicalFamilyOn hE

/-- Baire space `ω ^ ω` is separable. -/
theorem baireSpace_isSeparable : IsSeparable (baireSpace : V) := by
  let s : V := identity (ω : V)
  have hsDense : IsDenseSequenceIn (discreteSpace (ω : V)) s :=
    ⟨by simp [IsSequenceIn, discreteSpace, s], by
      have hr : range s = (ω : V) := by
        ext x; simp [s, mem_range_iff, identity]
      rw [hr]
      simpa [discreteSpace] using closure_eq_self_of_isClosed
        (discreteSpace_isTopologicalSpace (ω : V))
        (discreteSpace_isTopologicalSpace (ω : V)).closed_space⟩
  let E : V := (ω : V) ×ˢ {s}
  have hEfun : E ∈ ({s} : V) ^ (ω : V) := mem_function.intro (subset_refl _) fun _ hi ↦
    ExistsUnique.intro s (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)
      fun _ hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  have hE : IsDenseSequenceFamilyOn (baireFamily : V) E (ω : V) := by
    refine ⟨IsFunction.of_mem hEfun, domain_eq_of_mem_function hEfun, fun i hi ↦ ?_⟩
    rw [baireFamily, constantDiscreteFamily_value (ω : V) hi,
      value_eq_of_kpair_mem hEfun (kpair_mem_iff.mpr ⟨hi, mem_singleton_iff.mpr rfl⟩)]
    exact hsDense
  exact productTopologicalSpace_separable_of_dense_sequences baireFamily_isTopologicalFamilyOn hE

end FFL.FirstOrder.SetTheory
