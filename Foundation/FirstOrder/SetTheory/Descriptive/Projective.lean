module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Descriptive.Continuous
public import Foundation.FirstOrder.SetTheory.Descriptive.Universal
public import Foundation.FirstOrder.SetTheory.Descriptive.Polish
public import Foundation.FirstOrder.SetTheory.Descriptive.Analytic
public import Foundation.FirstOrder.SetTheory.Topology.Compact

/-!
# The Projective Hierarchy and Universal Projective Sets

This file develops both the external (`ℕ`-indexed) and internal (`ω`-indexed) projective
hierarchies in `ZF` (without countable choice), constructs universal `Σ¹ₙ` and `Π¹ₙ` sets
at every level on every second-countable space, and proves strictness of the projective
hierarchy on Baire space:

- first-coordinate maps (`binaryFirstMap`, `IsContinuousMap.binaryFirstMap`,
  `firstProjection_binaryFirstMap_preimage`);
- abstract projection and universality families (`projectionFamily`, `IsUniversalFamily`,
  `analyticFamily`, `projectiveSuccessorFamily`);
- external projective levels (`projectiveSigma`, `projectivePi`, continuous preimages,
  `exists_universal_projectiveSigma`, `IsSecondCountable.exists_universal_projectiveSigma`);
- internal iterated witness products (`internalBaireProductTower`) and internal projective
  levels (`IsProjectiveWitnessChain`, `internalProjectiveSigma`, `internalProjectivePi`,
  agreement with external levels at standard numerals, continuous preimages, internal
  universal relations `IsSecondCountable.exists_internalUniversalProjectiveSigma`);
- **projective hierarchy strictness** on Baire space
  (`baireSpace_exists_internalProjectiveSigma_not_pi`,
  `baireSpace_exists_projectiveSigma_not_pi`,
  `baireSpace_exists_projectivePi_not_sigma`).

## References

- [Jec03] Thomas Jech, *Set Theory*, Chapter 11 (Borel and Analytic Sets) and Chapter 25
  (Descriptive Set Theory).
-/

@[expose] public section
namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

attribute [local aesop 5 (rule_sets := [Definability]) safe] Language.DefinableFunction₄.comp
attribute [local aesop 6 (rule_sets := [Definability]) safe] Language.DefinableRel₅.comp

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### First-coordinate product maps -/

/-- Apply a map to the first coordinate, retaining the witness coordinate. -/
noncomputable def binaryFirstMap (X Y Z f : V) : V :=
  sep ((X ×ˢ Z) ×ˢ (Y ×ˢ Z))
    (fun q ↦ kpair.π₂ q = ⟨f ‘ (kpair.π₁ (kpair.π₁ q)), kpair.π₂ (kpair.π₁ q)⟩ₖ) (by zdef)

theorem binaryFirstMap_mem {X Y Z f : V} (hf : f ∈ Y ^ X) :
    binaryFirstMap X Y Z f ∈ (Y ×ˢ Z) ^ (X ×ˢ Z) := by
  apply mem_function.intro sep_subset
  intro p hp
  obtain ⟨x, hx, z, hz, rfl⟩ := mem_prod_iff.mp hp
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  refine ⟨⟨f ‘ x, z⟩ₖ, ?_, fun q hq ↦ ?_⟩
  · simp only [mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    exact ⟨⟨⟨hx, hz⟩, hfx, hz⟩, trivial⟩
  · simpa only [binaryFirstMap, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hq).2

theorem binaryFirstMap_value {X Y Z f x z : V} (hf : f ∈ Y ^ X)
    (hx : x ∈ X) (hz : z ∈ Z) :
    (binaryFirstMap X Y Z f) ‘ ⟨x, z⟩ₖ = ⟨f ‘ x, z⟩ₖ := by
  apply value_eq_of_kpair_mem (binaryFirstMap_mem hf)
  have hfx := range_subset_of_mem_function hf _ (value_mem_range hf hx)
  simp only [binaryFirstMap, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  exact ⟨⟨⟨hx, hz⟩, hfx, hz⟩, trivial⟩

theorem IsContinuousMap.binaryFirstMap {S T W f : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hW : IsTopologicalSpace W) :
    IsContinuousMap (binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space W) f) (binaryProductSpace S W) (binaryProductSpace T W) := by
  refine ⟨by simpa only [space_binaryProductSpace] using
    binaryFirstMap_mem (Z := Topology.space W) hf.1, fun A hA ↦ ?_⟩
  rw [topology_binaryProductSpace] at hA
  obtain ⟨_, hLocal⟩ := mem_basisTopology_iff.mp hA
  apply mem_binaryProductSpace_of_local_rectangles hS hW
  · intro p hp
    simpa only [space_binaryProductSpace] using (mem_filterPreimage.mp hp).1
  · intro x hx w hw hxw
    have hfxw := (mem_filterPreimage.mp hxw).2
    rw [binaryFirstMap_value hf.1 hx hw] at hfxw
    obtain ⟨Q, hQ, hfxwQ, hQA⟩ := hLocal _ hfxw
    obtain ⟨_, U, hU, O, hO, rfl⟩ := mem_sep_iff.mp hQ
    obtain ⟨hfxU, hwO⟩ := kpair_mem_iff.mp hfxwQ
    refine ⟨filterPreimage f (Topology.space S) U, hf.2 U hU, O, hO,
      mem_filterPreimage.mpr ⟨hx, hfxU⟩, hwO, fun p hp ↦ ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨haS, hfaU⟩ := mem_filterPreimage.mp ha
    have hbW := hW.member_subset_space hO b hb
    refine mem_filterPreimage.mpr ⟨(by
      rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨haS, hbW⟩), ?_⟩
    rw [binaryFirstMap_value hf.1 haS hbW]
    exact hQA _ (kpair_mem_iff.mpr ⟨hfaU, hb⟩)

/-- Pullback commutes with existential projection along a retained coordinate. -/
theorem firstProjection_binaryFirstMap_preimage {X Y Z f R : V} (hf : f ∈ Y ^ X) :
    firstProjection (filterPreimage (binaryFirstMap X Y Z f) (X ×ˢ Z) R) X Z =
      filterPreimage f X (firstProjection R Y Z) := by
  ext x
  constructor
  · intro hx
    obtain ⟨hxX, z, hz, hpair⟩ := mem_firstProjection.mp hx
    have hp := (mem_filterPreimage.mp hpair).2
    rw [binaryFirstMap_value hf hxX hz] at hp
    exact mem_filterPreimage.mpr ⟨hxX, mem_firstProjection.mpr
      ⟨range_subset_of_mem_function hf _ (value_mem_range hf hxX), z, hz, hp⟩⟩
  · intro hx
    obtain ⟨hxX, hfx⟩ := mem_filterPreimage.mp hx
    obtain ⟨_, z, hz, hp⟩ := mem_firstProjection.mp hfx
    refine mem_firstProjection.mpr ⟨hxX, z, hz, mem_filterPreimage.mpr
      ⟨kpair_mem_iff.mpr ⟨hxX, hz⟩, ?_⟩⟩
    rwa [binaryFirstMap_value hf hxX hz]

/-! ### Projection pointclasses and abstract universal families -/

/-- Projection of a pointclass, with explicit carriers. -/
noncomputable def projectionFamily (X Y H : V) : V :=
  sep (℘ X) (fun A ↦ ∃ R ∈ H, firstProjection R X Y = A) (by zdef)

@[simp] theorem mem_projectionFamily {X Y H A : V} :
    A ∈ projectionFamily X Y H ↔ A ⊆ X ∧ ∃ R ∈ H, firstProjection R X Y = A := by
  simp only [projectionFamily, mem_sep_iff, mem_power_iff]

instance projectionFamily.definable : ℒₛₑₜ-function₃[V] projectionFamily := by
  have hd : ℒₛₑₜ-relation₄[V] (fun P X Y H ↦ ∀ A,
      A ∈ P ↔ A ⊆ X ∧ ∃ R ∈ H, firstProjection R X Y = A) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = projectionFamily (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_projectionFamily]

theorem projectionFamily_mono {X Y H K : V} (h : H ⊆ K) :
    projectionFamily X Y H ⊆ projectionFamily X Y K := fun _ hA ↦ by
  obtain ⟨hAX, R, hR, he⟩ := mem_projectionFamily.mp hA
  exact mem_projectionFamily.mpr ⟨hAX, R, h R hR, he⟩

/-- Universality of sections, independently of a particular pointclass. -/
def IsUniversalFamily (R X Y H : V) : Prop :=
  R ⊆ X ×ˢ Y ∧ ∀ A ∈ H, ∃ y ∈ Y, relationSection R X y = A

instance IsUniversalFamily.definable : ℒₛₑₜ-relation₄[V] IsUniversalFamily := by
  unfold IsUniversalFamily; zdef

theorem IsUniversalFamily.complement {R X Y H : V}
    (hR : IsUniversalFamily R X Y H) :
    IsUniversalFamily ((X ×ˢ Y) \ R) X Y (complementFamily X H) := by
  refine ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, fun A hA ↦ ?_⟩
  obtain ⟨hAX, hAc⟩ := mem_complementFamily.mp hA
  obtain ⟨y, hy, he⟩ := hR.2 _ hAc
  exact ⟨y, hy, by rw [relationSection_complement hy, he, relativeComplement_involutive hAX]⟩

/-- The analytic pointclass `Σ¹₁(T)`, including the empty set. -/
noncomputable def analyticFamily (T : V) : V :=
  projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
    (borelPi (binaryProductSpace T (baireSpace : V)) ∅)

@[simp] theorem mem_analyticFamily {T A : V} :
    A ∈ analyticFamily T ↔ IsClosedBaireProjection T A := by
  simp only [analyticFamily, mem_projectionFamily, mem_borelPi_zero]
  constructor
  · rintro ⟨_, R, hR, he⟩; exact ⟨R, hR, he⟩
  · rintro ⟨R, hR, rfl⟩; exact ⟨fun _ hx ↦ (mem_firstProjection.mp hx).1, R, hR, rfl⟩

/-- One projective step: project the relative complements of the preceding pointclass. -/
noncomputable def projectiveSuccessorFamily (X Y H : V) : V :=
  projectionFamily X Y (complementFamily (X ×ˢ Y) H)

@[simp] theorem mem_projectiveSuccessorFamily {X Y H A : V} :
    A ∈ projectiveSuccessorFamily X Y H ↔ A ⊆ X ∧
      ∃ R, R ⊆ X ×ˢ Y ∧ (X ×ˢ Y) \ R ∈ H ∧ firstProjection R X Y = A := by
  simp only [projectiveSuccessorFamily, mem_projectionFamily, mem_complementFamily]
  tauto

/-! ### External (`ℕ`-indexed) projective hierarchy -/

/-- Finite projective levels, indexed externally by natural numbers (`0` corresponds to `Σ¹₁`). -/
noncomputable def projectiveSigma : ℕ → V → V
  | 0, T => analyticFamily T
  | n + 1, T => projectiveSuccessorFamily (Topology.space T)
      (Topology.space (baireSpace : V))
      (projectiveSigma n (binaryProductSpace T (baireSpace : V)))

/-- The complementary projective pointclass (`0` corresponds to `Π¹₁`). -/
noncomputable def projectivePi (n : ℕ) (T : V) : V :=
  complementFamily (Topology.space T) (projectiveSigma n T)

@[simp] theorem projectiveSigma_zero (T : V) :
    projectiveSigma 0 T = analyticFamily T := rfl

@[simp] theorem mem_projectiveSigma_zero {T A : V} :
    A ∈ projectiveSigma 0 T ↔ IsClosedBaireProjection T A := mem_analyticFamily

@[simp] theorem mem_projectivePi {n : ℕ} {T A : V} :
    A ∈ projectivePi n T ↔ A ⊆ Topology.space T ∧
      Topology.space T \ A ∈ projectiveSigma n T := mem_complementFamily

theorem projectiveSigma_subset_power (n : ℕ) (T : V) :
    projectiveSigma n T ⊆ ℘ (Topology.space T) := by
  cases n with
  | zero => exact fun _ hA ↦ mem_power_iff.mpr (mem_projectionFamily.mp hA).1
  | succ n => exact fun _ hA ↦ mem_power_iff.mpr (mem_projectiveSuccessorFamily.mp hA).1

theorem projectiveSigma_succ (n : ℕ) (T : V) :
    projectiveSigma (n + 1) T =
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (projectivePi n (binaryProductSpace T (baireSpace : V))) := by
  simp only [projectiveSigma, projectiveSuccessorFamily, projectivePi, space_binaryProductSpace]

theorem mem_projectiveSigma_succ {n : ℕ} {T A : V} :
    A ∈ projectiveSigma (n + 1) T ↔
      ∃ R ∈ projectivePi n (binaryProductSpace T (baireSpace : V)),
        firstProjection R (Topology.space T) (Topology.space (baireSpace : V)) = A := by
  rw [projectiveSigma_succ, mem_projectionFamily]
  exact ⟨fun h ↦ h.2, fun ⟨R, hR, hEq⟩ ↦ ⟨hEq ▸ fun _ hx ↦ (mem_firstProjection.mp hx).1, R, hR,
    hEq⟩⟩

theorem projectivePi_complement {n : ℕ} {T A : V} (hA : A ∈ projectivePi n T) :
    Topology.space T \ A ∈ projectiveSigma n T := (mem_projectivePi.mp hA).2

theorem projectiveSigma_complement {n : ℕ} {T A : V} (hA : A ∈ projectiveSigma n T) :
    Topology.space T \ A ∈ projectivePi n T := by
  refine mem_projectivePi.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
  rw [relativeComplement_involutive (mem_power_iff.mp (projectiveSigma_subset_power n T _ hA))]
  exact hA

theorem IsContinuousMap.projectiveSigma_preimage (n : ℕ) {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hA : A ∈ projectiveSigma n T) :
    filterPreimage f (Topology.space S) A ∈ projectiveSigma n S := by
  induction n generalizing f S T A with
  | zero =>
    obtain ⟨C, hC, rfl⟩ := mem_projectiveSigma_zero.mp hA
    refine mem_projectiveSigma_zero.mpr
      ⟨_, (hf.binaryFirstMap hS baireSpace_isTopologicalSpace).closed_preimage hC, ?_⟩
    simpa only [space_binaryProductSpace] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V)) (R := C) hf.1
  | succ n ih =>
    obtain ⟨C, hC, rfl⟩ := mem_projectiveSigma_succ.mp hA
    let g := FFL.FirstOrder.SetTheory.binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space (baireSpace : V)) f
    have hg : IsContinuousMap g (binaryProductSpace S (baireSpace : V))
        (binaryProductSpace T (baireSpace : V)) :=
      hf.binaryFirstMap hS baireSpace_isTopologicalSpace
    have hComp := ih hg
      (binaryProductSpace_isTopologicalSpace hS baireSpace_isTopologicalSpace)
      (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (projectivePi_complement hC)
    have hPull : filterPreimage g
        (Topology.space (binaryProductSpace S (baireSpace : V))) C ∈
        projectivePi n (binaryProductSpace S (baireSpace : V)) := by
      refine mem_projectivePi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
      rw [← filterPreimage_complement hg.1]
      exact hComp
    refine mem_projectiveSigma_succ.mpr ⟨_, hPull, ?_⟩
    simpa only [space_binaryProductSpace, g] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V)) (R := C) hf.1

theorem IsContinuousMap.projectivePi_preimage {n : ℕ} {f S T A : V}
    (hf : IsContinuousMap f S T) (hS : IsTopologicalSpace S)
    (hT : IsTopologicalSpace T) (hA : A ∈ projectivePi n T) :
    filterPreimage f (Topology.space S) A ∈ projectivePi n S := by
  refine mem_projectivePi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.projectiveSigma_preimage n hS hT (projectivePi_complement hA)

/-! ### Universal projective sets -/

/-- Project a witness coordinate while retaining the parameter coordinate. -/
noncomputable def universalProjection (R X Y P : V) : V :=
  sep (X ×ˢ P) (fun q ↦ ∃ y ∈ Y, ⟨⟨kpair.π₁ q, y⟩ₖ, kpair.π₂ q⟩ₖ ∈ R) (by zdef)

@[simp] theorem pair_mem_universalProjection {R X Y P x p : V} :
    ⟨x, p⟩ₖ ∈ universalProjection R X Y P ↔
      x ∈ X ∧ p ∈ P ∧ ∃ y ∈ Y, ⟨⟨x, y⟩ₖ, p⟩ₖ ∈ R := by
  simp only [universalProjection, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
  tauto

instance universalProjection.definable : ℒₛₑₜ-function₄[V] universalProjection := by
  have hd : ℒₛₑₜ-relation₅[V] (fun U R X Y P ↦ ∀ q,
      q ∈ U ↔ q ∈ X ×ˢ P ∧ ∃ y ∈ Y, ⟨⟨kpair.π₁ q, y⟩ₖ, kpair.π₂ q⟩ₖ ∈ R) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = universalProjection (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [universalProjection, mem_ext_iff, mem_sep_iff]

theorem relationSection_universalProjection {R X Y P p : V} (hp : p ∈ P) :
    relationSection (universalProjection R X Y P) X p =
      firstProjection (relationSection R (X ×ˢ Y) p) X Y := by
  ext x
  simp only [mem_relationSection, pair_mem_universalProjection, mem_firstProjection, kpair_mem_iff]
  constructor
  · rintro ⟨hx, _, _, y, hy, hxy⟩; exact ⟨hx, y, hy, ⟨⟨hx, hy⟩, hxy⟩⟩
  · rintro ⟨hx, y, hy, _, hxy⟩; exact ⟨hx, hx, hp, y, hy, hxy⟩

/-- Universality passes through projection without choice. -/
theorem IsUniversalFamily.projection {R X Y P H : V}
    (hR : IsUniversalFamily R (X ×ˢ Y) P H) :
    IsUniversalFamily (universalProjection R X Y P) X P (projectionFamily X Y H) := by
  refine ⟨sep_subset, fun A hA ↦ ?_⟩
  obtain ⟨_, C, hC, he⟩ := mem_projectionFamily.mp hA
  obtain ⟨p, hp, hSection⟩ := hR.2 C hC
  exact ⟨p, hp, by rw [relationSection_universalProjection hp, hSection, he]⟩

def IsUniversalProjectiveSigma (R T : V) (n : ℕ) : Prop :=
  R ∈ projectiveSigma n (binaryProductSpace T (baireSpace : V)) ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (projectiveSigma n T)

def IsUniversalProjectivePi (R T : V) (n : ℕ) : Prop :=
  R ∈ projectivePi n (binaryProductSpace T (baireSpace : V)) ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (projectivePi n T)

theorem IsUniversalProjectiveSigma.complement {R T : V} {n : ℕ}
    (hR : IsUniversalProjectiveSigma R T n) :
    IsUniversalProjectivePi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T n :=
  ⟨by simpa only [space_binaryProductSpace] using projectiveSigma_complement hR.1, hR.2.complement⟩

/-- Exchange witness and parameter coordinates continuously. -/
theorem exists_continuous_witnessParameterSwap {S P Y : V}
    (hS : IsTopologicalSpace S) (hP : IsTopologicalSpace P) (hY : IsTopologicalSpace Y) :
    ∃ g, IsContinuousMap g (binaryProductSpace (binaryProductSpace S P) Y)
        (binaryProductSpace (binaryProductSpace S Y) P) ∧
      ∀ x ∈ Topology.space S, ∀ p ∈ Topology.space P, ∀ y ∈ Topology.space Y,
        g ‘ ⟨⟨x, p⟩ₖ, y⟩ₖ = ⟨⟨x, y⟩ₖ, p⟩ₖ := by
  let X := Topology.space S
  let Q := Topology.space P
  let Z := Topology.space Y
  let a := binaryCoordinateMap true (X ×ˢ Q) Z
  let b := binaryCoordinateMap false (X ×ˢ Q) Z
  let c := binaryCoordinateMap true X Q
  let d := binaryCoordinateMap false X Q
  have ha : IsContinuousMap a (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace S P) := by
    simpa only [a, X, Q, Z, ite_true, space_binaryProductSpace] using
      binaryCoordinateMap_continuous true (binaryProductSpace_isTopologicalSpace hS hP) hY
  have hb : IsContinuousMap b (binaryProductSpace (binaryProductSpace S P) Y) Y := by
    simpa only [b, X, Q, Z, Bool.false_eq_true, ite_false, space_binaryProductSpace] using
      binaryCoordinateMap_continuous false (binaryProductSpace_isTopologicalSpace hS hP) hY
  have hc : IsContinuousMap c (binaryProductSpace S P) S := by
    simpa only [c, X, Q, ite_true] using binaryCoordinateMap_continuous true hS hP
  have hd : IsContinuousMap d (binaryProductSpace S P) P := by
    simpa only [d, X, Q, Bool.false_eq_true, ite_false] using
      binaryCoordinateMap_continuous false hS hP
  let D := Topology.space (binaryProductSpace (binaryProductSpace S P) Y)
  have hD := binaryProductSpace_isTopologicalSpace (binaryProductSpace_isTopologicalSpace hS hP) hY
  let e := binaryPairMap D X Z (compose a c) b
  have he : IsContinuousMap e (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace S Y) := (ha.comp hc).pair_continuous hb hD
  let g := binaryPairMap D (Topology.space (binaryProductSpace S Y)) Q e (compose a d)
  have hg : IsContinuousMap g (binaryProductSpace (binaryProductSpace S P) Y)
      (binaryProductSpace (binaryProductSpace S Y) P) := by
    simpa only [g, D, Q] using he.pair_continuous (ha.comp hd) hD
  refine ⟨g, hg, fun x hx p hp y hy ↦ ?_⟩
  have hxp : ⟨x, p⟩ₖ ∈ X ×ˢ Q := kpair_mem_iff.mpr ⟨hx, hp⟩
  have ht : ⟨⟨x, p⟩ₖ, y⟩ₖ ∈ D := by
    simp only [D, space_binaryProductSpace, kpair_mem_iff]
    exact ⟨⟨hx, hp⟩, hy⟩
  dsimp only [g]
  rw [binaryPairMap_value he.1 (ha.comp hd).1 ht]
  dsimp only [e]
  rw [binaryPairMap_value (ha.comp hc).1 hb.1 ht,
    value_compose_eq ha.1 hc.1 ht, value_compose_eq ha.1 hd.1 ht]
  dsimp only [a, b, c, d]
  rw [binaryCoordinateMap_value true hxp hy, binaryCoordinateMap_value false hxp hy]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  rw [binaryCoordinateMap_value true hx hp, binaryCoordinateMap_value false hx hp]
  rfl

theorem IsUniversalProjectivePi.project {R T : V} {n : ℕ}
    (hT : IsTopologicalSpace T)
    (hR : IsUniversalProjectivePi R (binaryProductSpace T (baireSpace : V)) n) :
    IsUniversalProjectiveSigma
      (universalProjection R (Topology.space T) (Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))) T (n + 1) := by
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  have hPull := hg.projectivePi_preimage
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace)
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace) hR.1
  constructor
  · refine mem_projectiveSigma_succ.mpr ⟨_, hPull, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqX, y, hy, hqy⟩ := mem_firstProjection.mp hq
      rw [space_binaryProductSpace] at hqX
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqX
      have hr := (mem_filterPreimage.mp hqy).2
      rw [hv x hx p hp y hy] at hr
      exact pair_mem_universalProjection.mpr ⟨hx, hp, y, hy, hr⟩
    · intro hq
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hq).1
      obtain ⟨_, _, y, hy, hr⟩ := pair_mem_universalProjection.mp hq
      have hxp : ⟨x, p⟩ₖ ∈ Topology.space (binaryProductSpace T (baireSpace : V)) := by
        rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hx, hp⟩
      refine mem_firstProjection.mpr ⟨hxp, y, hy, mem_filterPreimage.mpr
        ⟨by rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hxp, hy⟩, ?_⟩⟩
      rwa [hv x hx p hp y hy]
  · have hUniv : IsUniversalFamily R
        (Topology.space T ×ˢ Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))
        (projectivePi n (binaryProductSpace T (baireSpace : V))) := by
      simpa only [space_binaryProductSpace] using hR.2
    have hu := hUniv.projection
    rw [projectiveSigma_succ]
    simpa only [space_binaryProductSpace] using hu

/-- A universal closed relation on the witness product yields a universal analytic relation. -/
theorem exists_universal_projectiveSigma_zero {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : IsSecondCountable (binaryProductSpace T (baireSpace : V))) :
    ∃ U, IsUniversalProjectiveSigma U T 0 := by
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  obtain ⟨R, hClosed, hSections⟩ := hSecond.exists_universal_borelPi_zero hProd
  have hRClosed : IsClosed
      (binaryProductSpace (binaryProductSpace T (baireSpace : V)) (baireSpace : V)) R :=
    mem_borelPi_zero.mp hClosed
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  let U := universalProjection R (Topology.space T)
    (Topology.space (baireSpace : V)) (Topology.space (baireSpace : V))
  refine ⟨U, ?_, ?_⟩
  · refine mem_projectiveSigma_zero.mpr ⟨_, hg.closed_preimage hRClosed, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqX, y, hy, hqy⟩ := mem_firstProjection.mp hq
      rw [space_binaryProductSpace] at hqX
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqX
      have hr := (mem_filterPreimage.mp hqy).2
      rw [hv x hx p hp y hy] at hr
      exact pair_mem_universalProjection.mpr ⟨hx, hp, y, hy, hr⟩
    · intro hq
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hq).1
      obtain ⟨_, _, y, hy, hr⟩ := pair_mem_universalProjection.mp hq
      have hxp : ⟨x, p⟩ₖ ∈ Topology.space (binaryProductSpace T (baireSpace : V)) := by
        rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hx, hp⟩
      refine mem_firstProjection.mpr ⟨hxp, y, hy, mem_filterPreimage.mpr
        ⟨by rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hxp, hy⟩, ?_⟩⟩
      rwa [hv x hx p hp y hy]
  · refine ⟨sep_subset, fun A hA ↦ ?_⟩
    obtain ⟨C, hC, he⟩ := mem_projectiveSigma_zero.mp hA
    obtain ⟨p, hp, hCp⟩ := hSections C (mem_borelPi_zero.mpr hC)
    refine ⟨p, hp, ?_⟩
    rw [relationSection_universalProjection hp]
    simpa only [space_binaryProductSpace] using congrArg
      (fun D ↦ firstProjection D (Topology.space T) (Topology.space (baireSpace : V))) hCp |>.trans
      he

/-- Iterated witness products. -/
noncomputable def baireProductTower : ℕ → V → V
  | 0, T => T
  | n + 1, T => baireProductTower n (binaryProductSpace T (baireSpace : V))

theorem exists_universal_projectiveSigma (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : ∀ m : ℕ, IsSecondCountable (baireProductTower (m + 1) T)) :
    ∃ U, IsUniversalProjectiveSigma U T n := by
  induction n generalizing T with
  | zero => exact exists_universal_projectiveSigma_zero hT (hSecond 0)
  | succ n ih =>
    have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
    obtain ⟨R, hR⟩ := ih hProd (fun m ↦ hSecond (m + 1))
    exact ⟨_, hR.complement.project hT⟩

theorem exists_universal_projectivePi (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T)
    (hSecond : ∀ m : ℕ, IsSecondCountable (baireProductTower (m + 1) T)) :
    ∃ U, IsUniversalProjectivePi U T n := by
  obtain ⟨R, hR⟩ := exists_universal_projectiveSigma n hT hSecond
  exact ⟨_, hR.complement⟩

theorem baireSpace_secondCountable : IsSecondCountable (baireSpace : V) := by
  simpa only [baireMetricSpace_topologicalSpace_eq] using
    (baireMetricSpace_isPolishMetricSpace (V := V)).secondCountable

theorem IsSecondCountable.baireProductTower (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    IsSecondCountable (baireProductTower n T) := by
  induction n generalizing T with
  | zero => exact hSecond
  | succ n ih =>
    exact ih (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (hSecond.binaryProduct hT baireSpace_isTopologicalSpace baireSpace_secondCountable)

theorem IsSecondCountable.exists_universal_projectiveSigma (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ U, IsUniversalProjectiveSigma U T n :=
  FFL.FirstOrder.SetTheory.exists_universal_projectiveSigma n hT
    (fun m ↦ hSecond.baireProductTower (m + 1) hT)

theorem IsSecondCountable.exists_universal_projectivePi (n : ℕ) {T : V}
    (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ U, IsUniversalProjectivePi U T n :=
  FFL.FirstOrder.SetTheory.exists_universal_projectivePi n hT
    (fun m ↦ hSecond.baireProductTower (m + 1) hT)

theorem baireSpace_exists_universal_projectiveSigma (n : ℕ) :
    ∃ U : V, IsUniversalProjectiveSigma U baireSpace n :=
  baireSpace_secondCountable.exists_universal_projectiveSigma n baireSpace_isTopologicalSpace

theorem baireSpace_exists_universal_projectivePi (n : ℕ) :
    ∃ U : V, IsUniversalProjectivePi U baireSpace n :=
  baireSpace_secondCountable.exists_universal_projectivePi n baireSpace_isTopologicalSpace

/-! ### Internal (`ω`-indexed) projective hierarchy -/

theorem productWithBaire_definable :
    ℒₛₑₜ-function₁[V] (fun S : V ↦ binaryProductSpace S (baireSpace : V)) := by zdef

/-- Internal iterated witness products defined by recursion inside the model. -/
noncomputable def internalBaireProductTower (T n : V) : V :=
  succLimitRec T (fun S ↦ binaryProductSpace S (baireSpace : V)) productWithBaire_definable
    (fun _ ↦ ∅) emptyConst_definable n

theorem internalBaireProductTower_fixed_definable (T : V) :
    ℒₛₑₜ-function₁[V] (internalBaireProductTower T) :=
  succLimitRec_definable T productWithBaire_definable emptyConst_definable

@[simp] theorem internalBaireProductTower_zero (T : V) :
    internalBaireProductTower T 0 = T :=
  succLimitRec_zero T productWithBaire_definable emptyConst_definable

theorem internalBaireProductTower_succ {T n : V} (hn : IsOrdinal n) :
    internalBaireProductTower T (succ n) =
      binaryProductSpace (internalBaireProductTower T n) (baireSpace : V) :=
  succLimitRec_succ T productWithBaire_definable emptyConst_definable

/-- Replacement packages all internal finite stages in a single set graph. -/
theorem exists_internalBaireProductTower_sequence (T : V) :
    ∃ f, IsFunction f ∧ domain f = (ω : V) ∧
      ∀ n ∈ (ω : V), ∀ S, ⟨n, S⟩ₖ ∈ f ↔ S = internalBaireProductTower T n := by
  let f := funOfRepl (ω : V) (internalBaireProductTower T)
    (internalBaireProductTower_fixed_definable T)
  exact ⟨f, isFunction_funOfRepl, domain_funOfRepl, fun n hn S ↦ by
    simp only [f, kpair_mem_funOfRepl_iff, hn, true_and]⟩

/-- A finite internal witness chain growing toward a terminal analytic relation. -/
def IsProjectiveWitnessChain (T n A spaces relations : V) : Prop :=
  n ∈ (ω : V) ∧ IsFunction spaces ∧ domain spaces = succ n ∧
  IsFunction relations ∧ domain relations = succ n ∧
  spaces ‘ (∅ : V) = T ∧ relations ‘ (∅ : V) = A ∧
  IsClosedBaireProjection (spaces ‘ n) (relations ‘ n) ∧
  (∀ i ∈ succ n, relations ‘ i ⊆ Topology.space (spaces ‘ i)) ∧
  ∀ i ∈ n,
    spaces ‘ (succ i) = binaryProductSpace (spaces ‘ i) (baireSpace : V) ∧
    relations ‘ i = firstProjection
      (Topology.space (spaces ‘ (succ i)) \ relations ‘ (succ i))
      (Topology.space (spaces ‘ i)) (Topology.space (baireSpace : V))

instance IsProjectiveWitnessChain.definable :
    ℒₛₑₜ-relation₅[V] IsProjectiveWitnessChain := by
  unfold IsProjectiveWitnessChain; zdef

/-- Internal `Σ¹` levels, zero-indexed (`∅` corresponds to `Σ¹₁`). -/
noncomputable def internalProjectiveSigma (T n : V) : V :=
  sep (℘ (Topology.space T))
    (fun A ↦ ∃ spaces relations, IsProjectiveWitnessChain T n A spaces relations) (by zdef)

@[simp] theorem mem_internalProjectiveSigma {T n A : V} :
    A ∈ internalProjectiveSigma T n ↔ A ⊆ Topology.space T ∧
      ∃ spaces relations, IsProjectiveWitnessChain T n A spaces relations := by
  simp only [internalProjectiveSigma, mem_sep_iff, mem_power_iff]

instance internalProjectiveSigma.definable :
    ℒₛₑₜ-function₂[V] internalProjectiveSigma := by
  have hd : ℒₛₑₜ-relation₃[V] (fun H T n ↦ ∀ A,
      A ∈ H ↔ A ⊆ Topology.space T ∧
        ∃ spaces relations, IsProjectiveWitnessChain T n A spaces relations) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = internalProjectiveSigma (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_internalProjectiveSigma]

/-- Internal `Π¹` levels (`∅` corresponds to `Π¹₁`). -/
noncomputable def internalProjectivePi (T n : V) : V :=
  complementFamily (Topology.space T) (internalProjectiveSigma T n)

instance internalProjectivePi.definable : ℒₛₑₜ-function₂[V] internalProjectivePi := by
  unfold internalProjectivePi; zdef

@[simp] theorem mem_internalProjectivePi {T n A : V} :
    A ∈ internalProjectivePi T n ↔ A ⊆ Topology.space T ∧
      Topology.space T \ A ∈ internalProjectiveSigma T n := mem_complementFamily

/-- Both internal pointclass families can be packaged over the whole `ω`. -/
theorem exists_internalProjectiveHierarchy_sequences (T : V) :
    ∃ sigma pi, IsFunction sigma ∧ domain sigma = (ω : V) ∧
      IsFunction pi ∧ domain pi = (ω : V) ∧
      (∀ n ∈ (ω : V), ∀ H, ⟨n, H⟩ₖ ∈ sigma ↔ H = internalProjectiveSigma T n) ∧
      (∀ n ∈ (ω : V), ∀ H, ⟨n, H⟩ₖ ∈ pi ↔ H = internalProjectivePi T n) :=
  ⟨funOfRepl (ω : V) (internalProjectiveSigma T) (by zdef),
    funOfRepl (ω : V) (internalProjectivePi T) (by zdef),
    isFunction_funOfRepl, domain_funOfRepl, isFunction_funOfRepl, domain_funOfRepl,
    fun n hn H ↦ by simp only [kpair_mem_funOfRepl_iff, hn, true_and],
    fun n hn H ↦ by simp only [kpair_mem_funOfRepl_iff, hn, true_and]⟩

private theorem exists_constant_graph (D a : V) :
    ∃ f, IsFunction f ∧ domain f = D ∧ ∀ i ∈ D, f ‘ i = a :=
  ⟨funOfRepl D (fun _ ↦ a) (by zdef), isFunction_funOfRepl, domain_funOfRepl,
    fun _ hi ↦ value_funOfRepl hi⟩

/-- A chain of depth zero consists solely of its analytic terminal set. -/
@[simp] theorem mem_internalProjectiveSigma_zero {T A : V} :
    A ∈ internalProjectiveSigma T ∅ ↔ IsClosedBaireProjection T A := by
  constructor
  · intro hA
    obtain ⟨_, s, r, _, _, _, _, _, hs0, hr0, hTerminal, _, _⟩ := mem_internalProjectiveSigma.mp hA
    simpa only [hs0, hr0] using hTerminal
  · intro hA
    have hAX : A ⊆ Topology.space T := by
      obtain ⟨_, _, rfl⟩ := hA
      exact fun _ hx ↦ (mem_firstProjection.mp hx).1
    obtain ⟨s, hs, hsd, hsv⟩ := exists_constant_graph (succ (∅ : V)) T
    obtain ⟨r, hr, hrd, hrv⟩ := exists_constant_graph (succ (∅ : V)) A
    refine mem_internalProjectiveSigma.mpr ⟨hAX, s, r, zero_def (V := V) ▸ zero_mem_ω,
      hs, hsd, hr, hrd, hsv ∅ (mem_succ_self ∅), hrv ∅ (mem_succ_self ∅), ?_, ?_,
      fun _ hi ↦ (not_mem_empty hi).elim⟩
    · simpa only [hsv ∅ (mem_succ_self ∅), hrv ∅ (mem_succ_self ∅)] using hA
    · intro i hi
      simpa only [hsv i hi, hrv i hi] using hAX

@[simp] theorem internalProjectiveSigma_zero (T : V) :
    internalProjectiveSigma T ∅ = analyticFamily T := by
  ext A; rw [mem_internalProjectiveSigma_zero, mem_analyticFamily]

theorem internalProjectivePi_zero (T : V) :
    internalProjectivePi T ∅ = complementFamily (Topology.space T) (analyticFamily T) := by
  rw [internalProjectivePi, internalProjectiveSigma_zero]

theorem internalProjectiveSigma_zero_eq_external (T : V) :
    internalProjectiveSigma T ∅ = projectiveSigma 0 T := internalProjectiveSigma_zero T

theorem internalProjectivePi_zero_eq_external (T : V) :
    internalProjectivePi T ∅ = projectivePi 0 T := internalProjectivePi_zero T

private theorem exists_shifted_graph (D f : V) :
    ∃ g, IsFunction g ∧ domain g = D ∧ ∀ i ∈ D, g ‘ i = f ‘ (succ i) :=
  ⟨funOfRepl D (fun i ↦ f ‘ (succ i)) (by zdef), isFunction_funOfRepl, domain_funOfRepl,
    fun _ hi ↦ value_funOfRepl hi⟩

private theorem successor_mem_successor {i n : V}
    (hi : IsOrdinal i) (hn : IsOrdinal n) (h : i ∈ n) : succ i ∈ succ n := by
  have : IsOrdinal i := hi
  have : IsOrdinal n := hn
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr h))

/-- Dropping the first stage of a witness chain lowers its depth by one. -/
theorem IsProjectiveWitnessChain.tail {T n A s r : V}
    (hn : n ∈ (ω : V)) (h : IsProjectiveWitnessChain T (succ n) A s r) :
    ∃ s' r', IsProjectiveWitnessChain (binaryProductSpace T (baireSpace : V))
      n (r ‘ (succ ∅)) s' r' := by
  have hnOrd : IsOrdinal n := IsOrdinal.nat hn
  have : IsOrdinal n := hnOrd
  have hz : (∅ : V) ∈ succ n :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  rcases h with ⟨_, hs, hsd, hr, hrd, hs0, hr0, hTerminal, hSub, hStep⟩
  obtain ⟨s', hs', hsd', hsv⟩ := exists_shifted_graph (succ n) s
  obtain ⟨r', hr', hrd', hrv⟩ := exists_shifted_graph (succ n) r
  have hFirst : s ‘ (succ ∅) = binaryProductSpace T (baireSpace : V) := by
    simpa only [hs0] using (hStep ∅ hz).1
  refine ⟨s', r', hn, hs', hsd', hr', hrd', ?_, hrv ∅ hz, ?_, ?_, ?_⟩
  · rw [hsv ∅ hz, hFirst]
  · simpa only [hsv n (mem_succ_self n), hrv n (mem_succ_self n)] using hTerminal
  · intro i hi
    have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
    rw [hsv i hi, hrv i hi]
    exact hSub (succ i) (successor_mem_successor hiOrd IsOrdinal.succ hi)
  · intro i hi
    have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
    have hiS : i ∈ succ n := mem_succ_iff.mpr (Or.inr hi)
    have hsi : succ i ∈ succ n := successor_mem_successor hiOrd hnOrd hi
    simpa only [hsv i hiS, hrv i hiS, hsv (succ i) hsi, hrv (succ i) hsi] using hStep (succ i) hsi

theorem internalProjectiveSigma_succ_subset {T n : V} (hn : n ∈ (ω : V)) :
    internalProjectiveSigma T (succ n) ⊆
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) := by
  intro A hA
  obtain ⟨hAX, s, r, hChain⟩ := mem_internalProjectiveSigma.mp hA
  obtain ⟨s', r', hTail⟩ := hChain.tail hn
  have : IsOrdinal n := IsOrdinal.nat hn
  have hz : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  rcases hChain with ⟨_, _, _, _, _, hs0, hr0, _, hSub, hStep⟩
  have hSpace : s ‘ (succ ∅) = binaryProductSpace T (baireSpace : V) := by
    simpa only [hs0] using (hStep ∅ hz).1
  have hRSub : r ‘ (succ ∅) ⊆ Topology.space (binaryProductSpace T (baireSpace : V)) := by
    rw [← hSpace]
    exact hSub _ (successor_mem_successor IsOrdinal.empty IsOrdinal.succ hz)
  have hRLevel : r ‘ (succ ∅) ∈
      internalProjectiveSigma (binaryProductSpace T (baireSpace : V)) n :=
    mem_internalProjectiveSigma.mpr ⟨hRSub, s', r', hTail⟩
  let X := Topology.space (binaryProductSpace T (baireSpace : V))
  refine mem_projectionFamily.mpr ⟨hAX, X \ r ‘ (succ ∅), ?_, ?_⟩
  · refine mem_internalProjectivePi.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, ?_⟩
    rw [relativeComplement_involutive hRSub]
    exact hRLevel
  · simpa only [X, hs0, hr0, hSpace] using (hStep ∅ hz).2.symm

/-- Every index in `succ (succ n)` is either `∅` or `succ j` for some `j ∈ succ n`. -/
theorem internalFiniteIndex_cases {n i : V} (hn : n ∈ (ω : V))
    (hi : i ∈ succ (succ n)) :
    i = (∅ : V) ∨ ∃ j ∈ succ n, i = succ j := by
  have : IsOrdinal n := IsOrdinal.nat hn
  have hiω : i ∈ (ω : V) := IsOrdinal.ω.transitive _ (ω_succ_closed (ω_succ_closed hn)) _ hi
  rcases mem_ω_eq_zero_or_eq_succ hiω with hz | ⟨j, hjω, rfl⟩
  · exact Or.inl (zero_def (V := V) ▸ hz)
  · right
    have : IsOrdinal j := IsOrdinal.nat hjω
    refine ⟨j, ?_, rfl⟩
    rcases mem_succ_iff.mp hi with he | hmem
    · exact succ_inj.mp he ▸ mem_succ_self n
    · exact (show IsOrdinal (succ n) from IsOrdinal.succ).transitive _ hmem _ (mem_succ_self j)

private noncomputable def prependValue (a f i : V) : V := by
  classical exact if i = ∅ then a else f ‘ (⋃ˢ i)

private instance prependValue.definable : ℒₛₑₜ-function₃[V] prependValue := by
  have hd : ℒₛₑₜ-relation₄[V] (fun y a f i ↦
      (i = ∅ ∧ y = a) ∨ (i ≠ ∅ ∧ y = f ‘ (⋃ˢ i))) := by zdef
  apply hd.of_iff
  intro v
  change v 0 = prependValue (v 1) (v 2) (v 3) ↔ _
  classical
  by_cases hi : v 3 = ∅ <;> simp [prependValue, hi]

private theorem sUnion_succ_eq_self {j : V} (hj : IsOrdinal j) : ⋃ˢ (succ j) = j := by
  ext x
  simp only [mem_sUnion_iff, mem_succ_iff]
  constructor
  · rintro ⟨y, rfl | hy, hxy⟩
    · exact hxy
    · exact hj.transitive y hy x hxy
  · intro hx
    exact ⟨j, Or.inl rfl, hx⟩

/-- Prepending a value to any internal finite sequence via replacement. -/
theorem exists_internalSequence_prepend {n : V} (hn : n ∈ (ω : V)) (a f : V) :
    ∃ g, IsFunction g ∧ domain g = succ (succ n) ∧ g ‘ (∅ : V) = a ∧
      ∀ i ∈ succ n, g ‘ (succ i) = f ‘ i := by
  have : IsOrdinal n := IsOrdinal.nat hn
  have hz : (∅ : V) ∈ succ (succ n) :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨succ n, mem_succ_self (succ n)⟩
  let g := funOfRepl (succ (succ n)) (prependValue a f) (by zdef)
  refine ⟨g, isFunction_funOfRepl, domain_funOfRepl, ?_, fun i hi ↦ ?_⟩
  · rw [value_funOfRepl hz]
    simp only [prependValue, ite_true]
  · have hiOrd : IsOrdinal i := IsOrdinal.of_mem hi
    have hsi : succ i ∈ succ (succ n) := successor_mem_successor hiOrd IsOrdinal.succ hi
    have hne : succ i ≠ (∅ : V) := fun he ↦ not_mem_empty (he ▸ mem_succ_self i)
    rw [value_funOfRepl hsi]
    simp only [prependValue, hne, ite_false, sUnion_succ_eq_self hiOrd]

/-- Prepend the projection-complement stage to a witness chain. -/
theorem IsProjectiveWitnessChain.prepend {T n B s r : V}
    (hn : n ∈ (ω : V))
    (h : IsProjectiveWitnessChain (binaryProductSpace T (baireSpace : V)) n B s r) :
    ∃ s' r', IsProjectiveWitnessChain T (succ n)
      (firstProjection (Topology.space (binaryProductSpace T (baireSpace : V)) \ B)
        (Topology.space T) (Topology.space (baireSpace : V))) s' r' := by
  let A := firstProjection (Topology.space (binaryProductSpace T (baireSpace : V)) \ B)
    (Topology.space T) (Topology.space (baireSpace : V))
  obtain ⟨s', hs', hsd', hs0', hsv⟩ := exists_internalSequence_prepend hn T s
  obtain ⟨r', hr', hrd', hr0', hrv⟩ := exists_internalSequence_prepend hn A r
  rcases h with ⟨_, _, _, _, _, hs0, hr0, hTerminal, hSub, hStep⟩
  have hnOrd : IsOrdinal n := IsOrdinal.nat hn
  have : IsOrdinal n := hnOrd
  have hz : (∅ : V) ∈ succ n := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n, mem_succ_self n⟩
  refine ⟨s', r', ω_succ_closed hn, hs', hsd', hr', hrd', hs0', hr0', ?_, ?_, ?_⟩
  · simpa only [hsv n (mem_succ_self n), hrv n (mem_succ_self n)] using hTerminal
  · intro i hi
    rcases internalFiniteIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
    · rw [hs0', hr0']; exact fun _ hx ↦ (mem_firstProjection.mp hx).1
    · rw [hsv j hj, hrv j hj]; exact hSub j hj
  · intro i hi
    have hi' : i ∈ succ (succ n) := mem_succ_iff.mpr (Or.inr hi)
    rcases internalFiniteIndex_cases hn hi' with rfl | ⟨j, hj, rfl⟩
    · rw [hsv ∅ hz, hrv ∅ hz, hs0', hr0', hs0, hr0]; exact ⟨rfl, rfl⟩
    · have hjn : j ∈ n := by
        rcases mem_succ_iff.mp hi with he | hmem
        · exact he ▸ mem_succ_self j
        · exact hnOrd.transitive _ hmem _ (mem_succ_self j)
      rw [hsv j hj, hrv j hj, hsv (succ j) hi, hrv (succ j) hi]
      exact hStep j hjn

theorem projectionFamily_subset_internalProjectiveSigma_succ {T n : V} (hn : n ∈ (ω : V)) :
    projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) ⊆
        internalProjectiveSigma T (succ n) := fun A hA ↦ by
  obtain ⟨hAX, C, hC, hProjection⟩ := mem_projectionFamily.mp hA
  obtain ⟨hCSub, hComplement⟩ := mem_internalProjectivePi.mp hC
  obtain ⟨_, s, r, hChain⟩ := mem_internalProjectiveSigma.mp hComplement
  obtain ⟨s', r', hPrepend⟩ := hChain.prepend hn
  have he : firstProjection
      (Topology.space (binaryProductSpace T (baireSpace : V)) \
        (Topology.space (binaryProductSpace T (baireSpace : V)) \ C))
      (Topology.space T) (Topology.space (baireSpace : V)) = A := by
    rw [relativeComplement_involutive hCSub, hProjection]
  rw [he] at hPrepend
  exact mem_internalProjectiveSigma.mpr ⟨hAX, s', r', hPrepend⟩

/-- The internal successor equation holds at every natural number of the model. -/
theorem internalProjectiveSigma_succ {T n : V} (hn : n ∈ (ω : V)) :
    internalProjectiveSigma T (succ n) =
      projectionFamily (Topology.space T) (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) :=
  subset_antisymm (internalProjectiveSigma_succ_subset hn)
    (projectionFamily_subset_internalProjectiveSigma_succ hn)

/-- Standard numerals inside the set-theoretic model. -/
noncomputable def projectiveStandardIndex : ℕ → V
  | 0 => ∅
  | n + 1 => succ (projectiveStandardIndex n)

theorem projectiveStandardIndex_mem_omega (n : ℕ) :
    projectiveStandardIndex n ∈ (ω : V) := by
  induction n with
  | zero =>
    change (∅ : V) ∈ (ω : V)
    exact zero_def (V := V) ▸ zero_mem_ω
  | succ _ ih => exact ω_succ_closed ih

/-- Internal and external projective levels agree on every standard numeral. -/
theorem internalProjectiveSigma_standard (n : ℕ) (T : V) :
    internalProjectiveSigma T (projectiveStandardIndex n) = projectiveSigma n T := by
  induction n generalizing T with
  | zero => exact internalProjectiveSigma_zero_eq_external T
  | succ n ih =>
    rw [projectiveStandardIndex, internalProjectiveSigma_succ (projectiveStandardIndex_mem_omega n),
      projectiveSigma_succ]
    unfold internalProjectivePi projectivePi
    rw [ih]

theorem internalProjectivePi_standard (n : ℕ) (T : V) :
    internalProjectivePi T (projectiveStandardIndex n) = projectivePi n T := by
  unfold internalProjectivePi projectivePi
  rw [internalProjectiveSigma_standard]

/-- Continuous-preimage preservation proved by internal natural-number induction. -/
theorem internalProjectiveSigma_preimage_all :
    ∀ n ∈ (ω : V), ∀ f S T A,
      IsContinuousMap f S T → IsTopologicalSpace S → IsTopologicalSpace T →
      A ∈ internalProjectiveSigma T n →
      filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n := by
  let P := fun n : V ↦ ∀ f S T A,
    IsContinuousMap f S T → IsTopologicalSpace S → IsTopologicalSpace T →
    A ∈ internalProjectiveSigma T n →
    filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP
  · intro f S T A hf hS _ hA
    have hAnalytic : IsClosedBaireProjection T A := by
      simpa only [zero_def, mem_internalProjectiveSigma_zero] using hA
    obtain ⟨C, hC, rfl⟩ := hAnalytic
    rw [zero_def, mem_internalProjectiveSigma_zero]
    refine ⟨_, (hf.binaryFirstMap hS baireSpace_isTopologicalSpace).closed_preimage hC, ?_⟩
    simpa only [space_binaryProductSpace] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V)) (R := C) hf.1
  · intro n hn ih f S T A hf hS hT hA
    rw [internalProjectiveSigma_succ hn, mem_projectionFamily] at hA
    obtain ⟨_, C, hC, rfl⟩ := hA
    let g := FFL.FirstOrder.SetTheory.binaryFirstMap (Topology.space S) (Topology.space T)
      (Topology.space (baireSpace : V)) f
    have hg : IsContinuousMap g (binaryProductSpace S (baireSpace : V))
        (binaryProductSpace T (baireSpace : V)) :=
      hf.binaryFirstMap hS baireSpace_isTopologicalSpace
    have hComp := ih g _ _ _ hg
      (binaryProductSpace_isTopologicalSpace hS baireSpace_isTopologicalSpace)
      (binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace)
      (mem_internalProjectivePi.mp hC).2
    have hPull : filterPreimage g
        (Topology.space (binaryProductSpace S (baireSpace : V))) C ∈
        internalProjectivePi (binaryProductSpace S (baireSpace : V)) n := by
      refine mem_internalProjectivePi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
      rw [← filterPreimage_complement hg.1]
      exact hComp
    rw [internalProjectiveSigma_succ hn, mem_projectionFamily]
    refine ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, _, hPull, ?_⟩
    simpa only [space_binaryProductSpace, g] using
      firstProjection_binaryFirstMap_preimage (Z := Topology.space (baireSpace : V)) (R := C) hf.1

theorem IsContinuousMap.internalProjectiveSigma_preimage {n f S T A : V}
    (hn : n ∈ (ω : V)) (hf : IsContinuousMap f S T)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ internalProjectiveSigma T n) :
    filterPreimage f (Topology.space S) A ∈ internalProjectiveSigma S n :=
  internalProjectiveSigma_preimage_all n hn f S T A hf hS hT hA

theorem IsContinuousMap.internalProjectivePi_preimage {n f S T A : V}
    (hn : n ∈ (ω : V)) (hf : IsContinuousMap f S T)
    (hS : IsTopologicalSpace S) (hT : IsTopologicalSpace T)
    (hA : A ∈ internalProjectivePi T n) :
    filterPreimage f (Topology.space S) A ∈ internalProjectivePi S n := by
  refine mem_internalProjectivePi.mpr ⟨fun _ hx ↦ (mem_filterPreimage.mp hx).1, ?_⟩
  rw [← filterPreimage_complement hf.1]
  exact hf.internalProjectiveSigma_preimage hn hS hT (mem_internalProjectivePi.mp hA).2

/-! ### Internal universal projective sets and hierarchy strictness -/

def IsInternalUniversalProjectiveSigma (R T n : V) : Prop :=
  R ∈ internalProjectiveSigma (binaryProductSpace T (baireSpace : V)) n ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectiveSigma T n)

def IsInternalUniversalProjectivePi (R T n : V) : Prop :=
  R ∈ internalProjectivePi (binaryProductSpace T (baireSpace : V)) n ∧
    IsUniversalFamily R (Topology.space T) (Topology.space (baireSpace : V))
      (internalProjectivePi T n)

instance IsInternalUniversalProjectiveSigma.definable :
    ℒₛₑₜ-relation₃[V] IsInternalUniversalProjectiveSigma := by
  unfold IsInternalUniversalProjectiveSigma; zdef

theorem IsInternalUniversalProjectiveSigma.complement {R T n : V}
    (hR : IsInternalUniversalProjectiveSigma R T n) :
    IsInternalUniversalProjectivePi
      ((Topology.space T ×ˢ Topology.space (baireSpace : V)) \ R) T n := by
  refine ⟨mem_internalProjectivePi.mpr ⟨?_, ?_⟩, hR.2.complement⟩
  · rw [space_binaryProductSpace]; exact fun _ hx ↦ (mem_sdiff_iff.mp hx).1
  · have hSub := (mem_internalProjectiveSigma.mp hR.1).1
    rw [space_binaryProductSpace] at hSub ⊢
    rw [relativeComplement_involutive hSub]
    exact hR.1

theorem IsInternalUniversalProjectivePi.project {R T n : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T)
    (hR : IsInternalUniversalProjectivePi R (binaryProductSpace T (baireSpace : V)) n) :
    IsInternalUniversalProjectiveSigma
      (universalProjection R (Topology.space T) (Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))) T (succ n) := by
  obtain ⟨g, hg, hv⟩ := exists_continuous_witnessParameterSwap hT
    baireSpace_isTopologicalSpace baireSpace_isTopologicalSpace
  have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
  have hPull := hg.internalProjectivePi_preimage hn
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace)
    (binaryProductSpace_isTopologicalSpace hProd baireSpace_isTopologicalSpace) hR.1
  constructor
  · rw [internalProjectiveSigma_succ hn, mem_projectionFamily]
    refine ⟨by rw [space_binaryProductSpace]; exact sep_subset, _, hPull, ?_⟩
    ext q
    constructor
    · intro hq
      obtain ⟨hqX, y, hy, hqy⟩ := mem_firstProjection.mp hq
      rw [space_binaryProductSpace] at hqX
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp hqX
      have hr := (mem_filterPreimage.mp hqy).2
      rw [hv x hx p hp y hy] at hr
      exact pair_mem_universalProjection.mpr ⟨hx, hp, y, hy, hr⟩
    · intro hq
      obtain ⟨x, hx, p, hp, rfl⟩ := mem_prod_iff.mp (mem_sep_iff.mp hq).1
      obtain ⟨_, _, y, hy, hr⟩ := pair_mem_universalProjection.mp hq
      have hxp : ⟨x, p⟩ₖ ∈ Topology.space (binaryProductSpace T (baireSpace : V)) := by
        rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hx, hp⟩
      refine mem_firstProjection.mpr ⟨hxp, y, hy, mem_filterPreimage.mpr
        ⟨by rw [space_binaryProductSpace]; exact kpair_mem_iff.mpr ⟨hxp, hy⟩, ?_⟩⟩
      rwa [hv x hx p hp y hy]
  · have hUniv : IsUniversalFamily R
        (Topology.space T ×ˢ Topology.space (baireSpace : V))
        (Topology.space (baireSpace : V))
        (internalProjectivePi (binaryProductSpace T (baireSpace : V)) n) := by
      simpa only [space_binaryProductSpace] using hR.2
    rw [internalProjectiveSigma_succ hn]
    exact hUniv.projection

/-- Universal projective relations exist at every internal natural-number level of every
second-countable space, in `ZF`. -/
theorem internalUniversalProjectiveSigma_exists_all :
    ∀ n ∈ (ω : V), ∀ T, IsTopologicalSpace T → IsSecondCountable T →
      ∃ R, IsInternalUniversalProjectiveSigma R T n := by
  let Q := fun n T : V ↦ ∃ R, IsInternalUniversalProjectiveSigma R T n
  have : ℒₛₑₜ-relation[V] Q := by unfold Q; zdef
  let P := fun n : V ↦ ∀ T, IsTopologicalSpace T → IsSecondCountable T → Q n T
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; zdef
  apply naturalNumber_induction (P := P) hP
  · intro T hT hSecond
    obtain ⟨R, hR⟩ := hSecond.exists_universal_projectiveSigma 0 hT
    exact ⟨R, by simpa only [IsInternalUniversalProjectiveSigma, IsUniversalProjectiveSigma,
      zero_def, internalProjectiveSigma_zero_eq_external] using hR⟩
  · intro n hn ih T hT hSecond
    have hProd := binaryProductSpace_isTopologicalSpace hT baireSpace_isTopologicalSpace
    have hCount := hSecond.binaryProduct hT baireSpace_isTopologicalSpace baireSpace_secondCountable
    obtain ⟨R, hR⟩ := ih _ hProd hCount
    exact ⟨_, hR.complement.project hn hT⟩

theorem IsSecondCountable.exists_internalUniversalProjectiveSigma {n T : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsInternalUniversalProjectiveSigma R T n :=
  internalUniversalProjectiveSigma_exists_all n hn T hT hSecond

theorem IsSecondCountable.exists_internalUniversalProjectivePi {n T : V}
    (hn : n ∈ (ω : V)) (hT : IsTopologicalSpace T) (hSecond : IsSecondCountable T) :
    ∃ R, IsInternalUniversalProjectivePi R T n := by
  obtain ⟨R, hR⟩ := hSecond.exists_internalUniversalProjectiveSigma hn hT
  exact ⟨_, hR.complement⟩

theorem baireSpace_exists_internalUniversalProjectiveSigma {n : V} (hn : n ∈ (ω : V)) :
    ∃ R : V, IsInternalUniversalProjectiveSigma R baireSpace n :=
  baireSpace_secondCountable.exists_internalUniversalProjectiveSigma hn
    baireSpace_isTopologicalSpace

theorem baireSpace_exists_internalUniversalProjectivePi {n : V} (hn : n ∈ (ω : V)) :
    ∃ R : V, IsInternalUniversalProjectivePi R baireSpace n :=
  baireSpace_secondCountable.exists_internalUniversalProjectivePi hn
    baireSpace_isTopologicalSpace

/-- No section of a universal `Σ¹` relation can be its antidiagonal. -/
theorem IsInternalUniversalProjectiveSigma.antiDiagonal_not_mem {R n : V}
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    antiDiagonal R (Topology.space (baireSpace : V)) ∉
      internalProjectiveSigma (baireSpace : V) n := fun hA ↦ by
  obtain ⟨_, hy, he⟩ := hR.2.2 _ hA
  exact antiDiagonal_ne_relationSection hy he.symm

theorem IsInternalUniversalProjectiveSigma.exists_sigma_not_pi {R n : V}
    (hn : n ∈ (ω : V))
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    ∃ A, A ∈ internalProjectiveSigma (baireSpace : V) n ∧
      A ∉ internalProjectivePi (baireSpace : V) n := by
  let X := Topology.space (baireSpace : V)
  let A := filterPreimage (binaryDiagonalMap X) X R
  have hA : A ∈ internalProjectiveSigma (baireSpace : V) n :=
    baireSpace_isTopologicalSpace.binaryDiagonalMap_continuous.internalProjectiveSigma_preimage
      hn baireSpace_isTopologicalSpace
      (binaryProductSpace_isTopologicalSpace baireSpace_isTopologicalSpace
        baireSpace_isTopologicalSpace) hR.1
  refine ⟨A, hA, fun hPi ↦ ?_⟩
  have hc := (mem_internalProjectivePi.mp hPi).2
  rw [← antiDiagonal_eq_complement_preimage R X] at hc
  exact hR.antiDiagonal_not_mem hc

theorem IsInternalUniversalProjectiveSigma.exists_pi_not_sigma {R n : V}
    (hn : n ∈ (ω : V))
    (hR : IsInternalUniversalProjectiveSigma R (baireSpace : V) n) :
    ∃ A, A ∈ internalProjectivePi (baireSpace : V) n ∧
      A ∉ internalProjectiveSigma (baireSpace : V) n := by
  obtain ⟨A, hA, hNot⟩ := hR.exists_sigma_not_pi hn
  have hSub := (mem_internalProjectiveSigma.mp hA).1
  refine ⟨Topology.space (baireSpace : V) \ A,
    mem_internalProjectivePi.mpr ⟨fun _ hx ↦ (mem_sdiff_iff.mp hx).1, by
      rwa [relativeComplement_involutive hSub]⟩,
    fun hc ↦ hNot (mem_internalProjectivePi.mpr ⟨hSub, hc⟩)⟩

/-- **Projective hierarchy strictness** (in `ZF`): every internal projective level on
Baire space separates `Σ¹` from `Π¹`. -/
theorem baireSpace_exists_internalProjectiveSigma_not_pi {n : V} (hn : n ∈ (ω : V)) :
    ∃ A : V, A ∈ internalProjectiveSigma (baireSpace : V) n ∧
      A ∉ internalProjectivePi (baireSpace : V) n := by
  obtain ⟨R, hR⟩ := baireSpace_exists_internalUniversalProjectiveSigma hn
  exact hR.exists_sigma_not_pi hn

theorem baireSpace_exists_internalProjectivePi_not_sigma {n : V} (hn : n ∈ (ω : V)) :
    ∃ A : V, A ∈ internalProjectivePi (baireSpace : V) n ∧
      A ∉ internalProjectiveSigma (baireSpace : V) n := by
  obtain ⟨R, hR⟩ := baireSpace_exists_internalUniversalProjectiveSigma hn
  exact hR.exists_pi_not_sigma hn

theorem baireSpace_exists_projectiveSigma_not_pi (n : ℕ) :
    ∃ A : V, A ∈ projectiveSigma n (baireSpace : V) ∧ A ∉ projectivePi n (baireSpace : V) := by
  simpa only [internalProjectiveSigma_standard, internalProjectivePi_standard] using
    baireSpace_exists_internalProjectiveSigma_not_pi (V := V) (projectiveStandardIndex_mem_omega n)

theorem baireSpace_exists_projectivePi_not_sigma (n : ℕ) :
    ∃ A : V, A ∈ projectivePi n (baireSpace : V) ∧ A ∉ projectiveSigma n (baireSpace : V) := by
  simpa only [internalProjectiveSigma_standard, internalProjectivePi_standard] using
    baireSpace_exists_internalProjectivePi_not_sigma (V := V) (projectiveStandardIndex_mem_omega n)

end FFL.FirstOrder.SetTheory
