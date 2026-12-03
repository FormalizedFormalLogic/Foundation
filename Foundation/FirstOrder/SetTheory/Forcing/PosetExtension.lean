module

public import Foundation.FirstOrder.SetTheory.Forcing.ForcingRelation
public import Foundation.FirstOrder.SetTheory.Forcing.GenericExtension

/-!
# Generic Extensions for Arbitrary Forcing Partial Orders

Poset generic filters, generated Boolean generic filters, generic extensions `M[G]`
for arbitrary posets, poset truth lemma, and minimality.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Poset Forcing Generic Extensions `M[G]` and the Fundamental Theorem of Forcing

Given a transitive model `M ⊆ V` of `ZF` inside an ambient `V ⊧ ZF`, a partial order `(P, R)` in
`M` with a complete Boolean completion `IsPosetBooleanCompletion e P R B j m c z o` in `M` (whose
existence for every nonempty partial order in `M` is provided by
`IsPartialOrderOn.exists_posetBooleanCompletion`), and an `M`-generic filter `G ⊆ P` in `V`
(`IsGenericPosetFilterOn G P R`), we establish in pure ambient `ZF`:

1. **Poset filters, dense subsets, and generated Boolean filter**:
   - `IsDensePosetSubset D P R`, `IsPosetFilterOn F P R`, `IsGenericPosetFilterOn G P R`.
   - `posetGeneratedBooleanFilter e B m c z G = {b ∈ B | ∃ p ∈ G, e ‘ p ≤_B b}`.
   - `IsGenericPosetFilterOn.generatedFilter_isFilter`, `generatedFilter_isGeneric`,
     `generatedFilter_isUltrafilter`, and `mem_iff_map_mem_generatedFilter`
     (`∀ p ∈ P, p ∈ G ↔ e ‘ p ∈ U`, valid for arbitrary non-separative partial orders).
2. **Poset valuation map `vbPosetVal e B m c z G`** and identification with `vbVal U`:
   - `vbPosetVal_empty`: `vbPosetVal e B m c z G ∅ = ∅`.
   - `mem_vbPosetVal_iff_of_isFunction`:
     `y ∈ vbPosetVal ... G x ↔ ∃ t ∈ dom x, (∃ p ∈ G, e ‘ p ≤_B x ‘ t) ∧ y = vbPosetVal ... G t`.
   - `vbPosetVal_eq_vbVal`:
     `vbPosetVal e B m c z G x = vbVal (posetGeneratedBooleanFilter e B m c z G) x`
     for all `x`, hence `PosetGenericExtension M e B m c z G = GenericExtension M B U`.
3. **Fundamental Theorem of Forcing for `PosetGenericExtension M e B m c z G`**:
   - **Forcing Truth Lemma** (`eval_posetGenericExtension_iff`, `models_posetGenericExtension_iff`):
     `M[G] ⊨ φ(eᵥ^G, ε^G) ↔ ∃ p ∈ G, p ⊩ φ(eᵥ, ε)`.
   - **Models `ZF` and `ZFC`**: `posetGenericExtension_models_Z`, `posetGenericExtension_models_ZF`,
     and under `HasChoice M`, `posetGenericExtension_models_AC`, `posetGenericExtension_models_ZFC`,
     and `posetGenericExtension_hasChoice`.
   - **Ground model & same ordinals**: `subset_posetGenericExtension`,
     `posetGenericExtension_ordinal_iff`.
   - **`G ∈ M[G]`**: via the canonical poset generic name
     `vbPosetGenericName e P o = { ⟨p̌, e ‘ p⟩ₖ | p ∈ P } ∈ M^B`
     (`vbPosetVal_vbPosetGenericName`, `filter_mem_posetGenericExtension`).
   - **Minimality**: `posetGenericExtension_minimal`: every transitive model `N ⊧ ZF` containing
     `M` and `G` contains `PosetGenericExtension M e B m c z G`. -/

/-! ### Part 1: Poset Filters, Dense Subsets, Generated Filter, and `vbPosetVal` (Bare `V`) -/

section BareVPosetDefs
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A dense subset `D` of a partial order `(P, R)`: `D ⊆ P` and every `p ∈ P` has some `d ∈ D`
with `d ≤_P p`. -/
def IsDensePosetSubset (D P R : V) : Prop :=
  D ⊆ P ∧ ∀ p ∈ P, ∃ d ∈ D, ⟨d, p⟩ₖ ∈ R

/-- A filter `F` on a partial order `(P, R)`: a nonempty upward-closed, downward-directed subset
of `P`. -/
def IsPosetFilterOn (F P R : V) : Prop :=
  F ⊆ P ∧ IsNonempty F ∧
    (∀ p ∈ F, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R → q ∈ F) ∧
    (∀ p ∈ F, ∀ q ∈ F, ∃ r ∈ F, ⟨r, p⟩ₖ ∈ R ∧ ⟨r, q⟩ₖ ∈ R)

/-- Helper keeping `O = booleanOrder B m c z` abstract for `definability`. -/
noncomputable def posetGeneratedBooleanFilterAux (e B O G : V) : V :=
  {b ∈ B ; ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ O}

/-- The upward closure in `B` of `{e ‘ p | p ∈ G}`:
`{b ∈ B | ∃ p ∈ G, e ‘ p ≤_B b}`. -/
noncomputable def posetGeneratedBooleanFilter (e B m c z G : V) : V :=
  posetGeneratedBooleanFilterAux e B (booleanOrder B m c z) G

@[simp] theorem mem_posetGeneratedBooleanFilter_iff {e B m c z G b : V} :
    b ∈ posetGeneratedBooleanFilter e B m c z G ↔
      b ∈ B ∧ ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B m c z := by
  unfold posetGeneratedBooleanFilter posetGeneratedBooleanFilterAux
  exact mem_sep_iff

/-- Helper keeping `O = booleanOrder B m c z` abstract for `definability`. -/
noncomputable def posetPullbackDenseAux (e P O D : V) : V :=
  {p ∈ P ; ∃ d ∈ D, ⟨e ‘ p, d⟩ₖ ∈ O}

/-- Pullback of a Boolean dense set `D ⊆ B` along `e : P → B \ {z}`:
`{p ∈ P | ∃ d ∈ D, e ‘ p ≤_B d}`. -/
noncomputable def posetPullbackDense (e P B m c z D : V) : V :=
  posetPullbackDenseAux e P (booleanOrder B m c z) D

@[simp] theorem mem_posetPullbackDense_iff {e P B m c z D p : V} :
    p ∈ posetPullbackDense e P B m c z D ↔
      p ∈ P ∧ ∃ d ∈ D, ⟨e ‘ p, d⟩ₖ ∈ booleanOrder B m c z := by
  unfold posetPullbackDense posetPullbackDenseAux
  exact mem_sep_iff

/-- Dense subset of `(P, R)` deciding compatibility with `p`:
`{r ∈ P | r ≤_P p ∨ ¬ IsCompatibleIn P R r p}`. -/
noncomputable def posetDecideCompatDense (P R p : V) : V :=
  {r ∈ P ; ⟨r, p⟩ₖ ∈ R ∨ ¬ ∃ t ∈ P, ⟨t, r⟩ₖ ∈ R ∧ ⟨t, p⟩ₖ ∈ R}

@[simp] theorem mem_posetDecideCompatDense_iff {P R p r : V} :
    r ∈ posetDecideCompatDense P R p ↔
      r ∈ P ∧ (⟨r, p⟩ₖ ∈ R ∨ ¬ IsCompatibleIn P R r p) := by
  unfold posetDecideCompatDense IsCompatibleIn
  exact mem_sep_iff

/-- The pullback of a dense subset `D` of `B` along a poset Boolean completion `e : P → B \ {z}`
is dense in `(P, R)`. -/
theorem IsPosetBooleanCompletion.posetPullbackDense_isDense
    {e P R B J M C z o D : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hDense : IsDenseBooleanSubset D B M C z) :
    IsDensePosetSubset (posetPullbackDense e P B M C z D) P R := by
  have hB := hc.1.1
  refine ⟨fun p hp ↦ (mem_posetPullbackDense_iff.mp hp).1, fun p hp ↦ ?_⟩
  have hpB := hc.mem_carrier hp
  obtain ⟨d, hdD, hdp⟩ := hDense.2.2 (e ‘ p) hpB (hc.ne_zero hp)
  have hdB := hDense.1 d hdD
  have hdz : d ≠ z := fun hEq ↦ hDense.2.1 (hEq ▸ hdD)
  have hMeetEq : M ‘ ⟨e ‘ p, d⟩ₖ = d := by
    rw [hB.meet_comm hpB hdB]
    exact (hB.order_iff_meet_eq hdB hpB).mp hdp
  have hMeetNe : M ‘ ⟨e ‘ p, d⟩ₖ ≠ z := hMeetEq.symm ▸ hdz
  obtain ⟨q, hqP, hqp, hqd⟩ := hc.exists_le_of_meet_ne_zero hp hdB hMeetNe
  exact ⟨q, mem_posetPullbackDense_iff.mpr ⟨hqP, d, hdD, hqd⟩, hqp⟩

/-- For any partial order `(P, R)` and any `p ∈ P`, `posetDecideCompatDense P R p` is dense in
`(P, R)`. -/
theorem IsPartialOrderOn.posetDecideCompatDense_isDense
    {R P p : V} (hPO : IsPartialOrderOn R P) :
    IsDensePosetSubset (posetDecideCompatDense P R p) P R := by
  refine ⟨fun r hr ↦ (mem_posetDecideCompatDense_iff.mp hr).1, fun s hs ↦ ?_⟩
  by_cases hComp : IsCompatibleIn P R s p
  · obtain ⟨r, hrP, hrs, hrp⟩ := hComp
    exact ⟨r, mem_posetDecideCompatDense_iff.mpr ⟨hrP, Or.inl hrp⟩, hrs⟩
  · exact ⟨s, mem_posetDecideCompatDense_iff.mpr ⟨hs, Or.inr hComp⟩, hPO.2.1 s hs⟩

/-- Step function for `vbPosetVal` keeping `O = booleanOrder B m c z` abstract for
`definability`. -/
noncomputable def vbPosetValStepAux (e O G x g : V) : V :=
  {y ∈ range g ; ∃ t ∈ domain x, (∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ O) ∧ ⟨t, y⟩ₖ ∈ g}

@[simp] theorem mem_vbPosetValStepAux_iff {e O G x g y : V} :
    y ∈ vbPosetValStepAux e O G x g ↔
      ∃ t ∈ domain x, (∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ O) ∧ ⟨t, y⟩ₖ ∈ g := by
  simp only [vbPosetValStepAux, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨t, ht, hb, hty⟩
    exact ⟨mem_range_of_kpair_mem hty, t, ht, hb, hty⟩

instance vbPosetValStepAux.definable (e O G : V) :
    ℒₛₑₜ-function₂[V] (vbPosetValStepAux e O G) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S x g : V ↦
      ∀ y : V, y ∈ S ↔
        ∃ t ∈ domain x, (∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ O) ∧ ⟨t, y⟩ₖ ∈ g) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbPosetValStepAux e O G (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_vbPosetValStepAux_iff]

/-- The poset-driven valuation map `vbPosetVal e B m c z G : V → V`:
- `vbPosetVal e B m c z G ∅ = ∅`,
- for a `B`-name `x`, `y ∈ vbPosetVal ... G x` iff there is `t ∈ dom x` and `p ∈ G` with
  `e ‘ p ≤_B x ‘ t` and `y = vbPosetVal ... G t`. -/
noncomputable def vbPosetVal (e B m c z G : V) : V → V :=
  classRecursion (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbPosetValStepAux e (booleanOrder B m c z) G)
    (vbPosetValStepAux.definable e (booleanOrder B m c z) G)

instance vbPosetVal.definable (e B m c z G : V) :
    ℒₛₑₜ-function₁[V] (vbPosetVal e B m c z G) :=
  classRecursion.definable (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbPosetValStepAux e (booleanOrder B m c z) G)
    (vbPosetValStepAux.definable e (booleanOrder B m c z) G)

theorem mem_vbPosetVal_iff (e B m c z G x y : V) :
    y ∈ vbPosetVal e B m c z G x ↔
      ∃ t ∈ domain x, (∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ p ∈ G, ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B m c z) ∧
        y = vbPosetVal e B m c z G t := by
  have hEq := classRecursion_eq (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbPosetValStepAux e (booleanOrder B m c z) G)
    (vbPosetValStepAux.definable e (booleanOrder B m c z) G) (x := x) trivial
  change vbPosetVal e B m c z G x =
      vbPosetValStepAux e (booleanOrder B m c z) G x
        (classFunctionRestriction (vbPosetVal e B m c z G)
          (vbPosetVal.definable e B m c z G) _) at hEq
  rw [hEq, mem_vbPosetValStepAux_iff]
  constructor
  · rintro ⟨t, ht, hb, hty⟩
    obtain ⟨_, hEqy⟩ := kpair_mem_classFunctionRestriction.mp hty
    exact ⟨t, ht, hb, hEqy⟩
  · rintro ⟨t, ht, hb, rfl⟩
    refine ⟨t, ht, hb, kpair_mem_classFunctionRestriction.mpr ⟨?_, rfl⟩⟩
    exact (mem_relationExtensionSet _ _ _ _ _).mpr ⟨trivial, trivial, ht⟩

/-- For any function `x` (in particular every `B`-name `x ∈ M^B`),
`y ∈ vbPosetVal e B m c z G x` iff there exist `t ∈ dom x` and `p ∈ G` with `e ‘ p ≤_B x ‘ t`
and `y = vbPosetVal e B m c z G t`. -/
theorem mem_vbPosetVal_iff_of_isFunction {e B m c z G x y : V} (hx : IsFunction x) :
    y ∈ vbPosetVal e B m c z G x ↔
      ∃ t ∈ domain x, (∃ p ∈ G, ⟨e ‘ p, x ‘ t⟩ₖ ∈ booleanOrder B m c z) ∧
        y = vbPosetVal e B m c z G t := by
  rw [mem_vbPosetVal_iff]
  constructor
  · rintro ⟨t, ht, ⟨b, htb, hp⟩, hEq⟩
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hx.mem_function htb
    exact ⟨t, ht, hVal.symm ▸ hp, hEq⟩
  · rintro ⟨t, ht, hp, hEq⟩
    obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hx.mem_function htb
    exact ⟨t, ht, ⟨b, htb, hVal ▸ hp⟩, hEq⟩

@[simp] theorem vbPosetVal_empty (e B m c z G : V) :
    vbPosetVal e B m c z G (∅ : V) = ∅ := by
  ext y
  rw [mem_vbPosetVal_iff]
  simp only [not_mem_empty, iff_false, not_exists, not_and]
  intro t ht
  obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
  exact False.elim (not_mem_empty htb)

/-- **Equality of poset valuation and generated-filter valuation**: for every `x : V`,
`vbPosetVal e B m c z G x = vbVal (posetGeneratedBooleanFilter e B m c z G) x`. -/
theorem vbPosetVal_eq_vbVal (e B m c z G x : V) :
    vbPosetVal e B m c z G x = vbVal (posetGeneratedBooleanFilter e B m c z G) x := by
  let U : V := posetGeneratedBooleanFilter e B m c z G
  have hStepEq : ∀ u g : V,
      vbPosetValStepAux e (booleanOrder B m c z) G u g = vbValStep U u g := by
    intro u g
    ext y
    rw [mem_vbPosetValStepAux_iff, mem_vbValStep_iff]
    constructor
    · rintro ⟨t, ht, ⟨b, htb, p, hpG, hpb⟩, hty⟩
      have hbB : b ∈ B := (mem_booleanOrder.mp hpb).2.1
      exact ⟨t, ht, ⟨b, mem_posetGeneratedBooleanFilter_iff.mpr ⟨hbB, p, hpG, hpb⟩, htb⟩, hty⟩
    · rintro ⟨t, ht, ⟨b, hbU, htb⟩, hty⟩
      obtain ⟨_, p, hpG, hpb⟩ := mem_posetGeneratedBooleanFilter_iff.mp hbU
      exact ⟨t, ht, ⟨b, htb, p, hpG, hpb⟩, hty⟩
  apply classRecursion_unique_on_class
    (fun _ : V ↦ True) (fun t u : V ↦ t ∈ domain u)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbValStep U)
    (vbPosetVal e B m c z G) (vbVal U)
    (vbPosetVal.definable e B m c z G) (vbVal.definable U)
    (fun u hu ↦ by
      have hRec := classRecursion_eq (fun _ : V ↦ True) (fun t u : V ↦ t ∈ domain u)
        vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
        (vbPosetValStepAux e (booleanOrder B m c z) G)
        (vbPosetValStepAux.definable e (booleanOrder B m c z) G) (x := u) hu
      change vbPosetVal e B m c z G u = vbPosetValStepAux e (booleanOrder B m c z) G u _ at hRec
      rw [hRec, hStepEq]
      rfl)
    (fun u hu ↦ classRecursion_eq (fun _ : V ↦ True) (fun t u : V ↦ t ∈ domain u)
      vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
      (vbValStep U) (vbValStep.definable U) hu)
    x trivial

/-- Canonical `B`-name `Ġ_P = { ⟨p̌, e ‘ p⟩ₖ | p ∈ P }` for a generic filter `G ⊆ P`. -/
noncomputable def vbPosetGenericName (e P o : V) : V :=
  repl (fun p ↦ ⟨vbCheck o p, e ‘ p⟩ₖ) (by let := vbCheck.definable o; definability) P

theorem mem_vbPosetGenericName_iff {e P o q : V} :
    q ∈ vbPosetGenericName e P o ↔ ∃ p ∈ P, q = ⟨vbCheck o p, e ‘ p⟩ₖ :=
  repl_spec (by let := vbCheck.definable o; definability)

@[simp] theorem kpair_mem_vbPosetGenericName_iff {e P o t b : V} :
    ⟨t, b⟩ₖ ∈ vbPosetGenericName e P o ↔ ∃ p ∈ P, t = vbCheck o p ∧ b = e ‘ p := by
  rw [mem_vbPosetGenericName_iff]
  constructor
  · rintro ⟨p, hpP, hEq⟩
    obtain ⟨rfl, rfl⟩ := kpair_inj hEq
    exact ⟨p, hpP, rfl, rfl⟩
  · rintro ⟨p, hpP, rfl, rfl⟩
    exact ⟨p, hpP, rfl⟩

@[simp] theorem mem_domain_vbPosetGenericName_iff {e P o t : V} :
    t ∈ domain (vbPosetGenericName e P o) ↔ ∃ p ∈ P, t = vbCheck o p := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨p, hpP, rfl, _⟩ := kpair_mem_vbPosetGenericName_iff.mp hb
    exact ⟨p, hpP, rfl⟩
  · rintro ⟨p, hpP, rfl⟩
    exact ⟨e ‘ p, kpair_mem_vbPosetGenericName_iff.mpr ⟨p, hpP, rfl, rfl⟩⟩

theorem vbPosetGenericName_mem_function {e P R B J M C z o : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o) :
    vbPosetGenericName e P o ∈ B ^ domain (vbPosetGenericName e P o) := by
  apply mem_function.intro
  · intro q hq
    obtain ⟨p, hpP, rfl⟩ := mem_vbPosetGenericName_iff.mp hq
    exact kpair_mem_iff.mpr
      ⟨mem_domain_vbPosetGenericName_iff.mpr ⟨p, hpP, rfl⟩, hc.mem_carrier hpP⟩
  · intro t ht
    obtain ⟨p, hpP, rfl⟩ := mem_domain_vbPosetGenericName_iff.mp ht
    refine ExistsUnique.intro (e ‘ p)
      (kpair_mem_vbPosetGenericName_iff.mpr ⟨p, hpP, rfl, rfl⟩) ?_
    intro b hb
    obtain ⟨p', _, hEq, rfl⟩ := kpair_mem_vbPosetGenericName_iff.mp hb
    rw [vbCheck_injective o hEq]

theorem vbPosetGenericName_isFunction {e P R B J M C z o : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o) :
    IsFunction (vbPosetGenericName e P o) :=
  ⟨domain (vbPosetGenericName e P o), B, vbPosetGenericName_mem_function hc⟩

theorem vbPosetGenericName_apply {e P R B J M C z o p : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o) (hp : p ∈ P) :
    (vbPosetGenericName e P o) ‘ (vbCheck o p) = e ‘ p :=
  value_eq_of_kpair_mem (vbPosetGenericName_mem_function hc)
    (kpair_mem_vbPosetGenericName_iff.mpr ⟨p, hp, rfl, rfl⟩)

theorem vbPosetGenericName_inBooleanUniverse {e P R B J M C z o : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o) :
    InBooleanUniverse B (vbPosetGenericName e P o) := by
  apply inBooleanUniverse_of_function_to_carrier (vbPosetGenericName_mem_function hc)
  intro t ht
  obtain ⟨p, _, rfl⟩ := mem_domain_vbPosetGenericName_iff.mp ht
  exact vbCheck_inBooleanUniverse hc.1.1 p

end BareVPosetDefs

/-! ### Part 2: Poset Generic Filters & Generated Boolean Ultrafilter (Pure `Z`) -/

section PosetGenericFilter
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- `IsCompatibleIn` is absolute for transitive models `M ⊧ Z`. -/
theorem isCompatibleIn_subtype_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (P R p q : M) :
    IsCompatibleIn P R p q ↔ IsCompatibleIn P.val R.val p.val q.val := by
  unfold IsCompatibleIn
  constructor
  · rintro ⟨r, hrP, hrp, hrq⟩
    exact ⟨r.val, hrP, (kpair_mem_subtype_iff hM R r p).mp hrp,
      (kpair_mem_subtype_iff hM R r q).mp hrq⟩
  · rintro ⟨r, hrP, hrp, hrq⟩
    let rM : M := ⟨r, hM P.val P.property r hrP⟩
    exact ⟨rM, hrP, (kpair_mem_subtype_iff hM R rM p).mpr hrp,
      (kpair_mem_subtype_iff hM R rM q).mpr hrq⟩

/-- `posetGeneratedBooleanFilter` is absolute for transitive models `N ⊧ Z`. -/
theorem posetGeneratedBooleanFilter_subtype_val
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (e B m c z G : M) :
    (posetGeneratedBooleanFilter e B m c z G).val =
      posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G.val := by
  apply mem_ext_iff.mpr
  intro b
  rw [mem_posetGeneratedBooleanFilter_iff]
  constructor
  · intro hb
    let bM : M := ⟨b, hM _ (posetGeneratedBooleanFilter e B m c z G).property b hb⟩
    obtain ⟨hbB, pM, hpG, hpb⟩ := mem_posetGeneratedBooleanFilter_iff.mp
      (show bM ∈ posetGeneratedBooleanFilter e B m c z G from hb)
    refine ⟨hbB, pM.val, hpG, ?_⟩
    simpa only [value_subtype_val hM e pM] using
      (mem_booleanOrder_subtype_iff hM B m c z (e ‘ pM) bM).mp hpb
  · rintro ⟨hbB, p, hpG, hpb⟩
    let bM : M := ⟨b, hM B.val B.property b hbB⟩
    let pM : M := ⟨p, hM G.val G.property p hpG⟩
    have hpbM : ⟨e ‘ pM, bM⟩ₖ ∈ booleanOrder B m c z := by
      apply (mem_booleanOrder_subtype_iff hM B m c z (e ‘ pM) bM).mpr
      simpa only [value_subtype_val hM e pM] using hpb
    exact (mem_posetGeneratedBooleanFilter_iff.mpr ⟨hbB, pM, hpG, hpbM⟩ :
      bM ∈ posetGeneratedBooleanFilter e B m c z G)

/-- `G` (a set in `V`, not necessarily in `M`) is an `M`-generic filter on the partial order
`(P, R)` of `M`: it is a poset filter on `(P.val, R.val)` intersecting every dense subset `D ∈ M`
of `(P, R)`. -/
def IsGenericPosetFilterOn (G : V) (P R : M) : Prop :=
  IsPosetFilterOn G P.val R.val ∧
    ∀ D : M, IsDensePosetSubset D P R → ∃ d : V, d ∈ G ∧ d ∈ D.val

namespace IsGenericPosetFilterOn

/-- The upward closure `U = posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G` is a
proper Boolean filter on `B.val`. -/
theorem generatedFilter_isFilter (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    IsBooleanFilterOn (posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G)
      B.val j.val m.val c.val z.val o.val := by
  have hB := hc.1.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  refine ⟨fun b hb ↦ (mem_posetGeneratedBooleanFilter_iff.mp hb).1, ?_, ?_, ?_, ?_⟩
  · obtain ⟨p, hpG⟩ := hGen.1.2.1
    have hpP : p ∈ P.val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM P.val P.property p hpP⟩
    have hepB : e.val ‘ p ∈ B.val := by
      rw [← value_subtype_val hM e pM]
      exact hc.mem_carrier hpP
    exact mem_posetGeneratedBooleanFilter_iff.mpr ⟨hBV.one_mem, p, hpG, hBV.le_one hepB⟩
  · intro hzU
    obtain ⟨_, p, hpG, hpz⟩ := mem_posetGeneratedBooleanFilter_iff.mp hzU
    have hpP : p ∈ P.val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM P.val P.property p hpP⟩
    have hepB : e.val ‘ p ∈ B.val := by
      rw [← value_subtype_val hM e pM]
      exact hc.mem_carrier hpP
    have hEq : e.val ‘ p = z.val :=
      hBV.order_antisymm hepB hBV.zero_mem hpz (hBV.zero_le hepB)
    have hEqM : e ‘ pM = z := Subtype.ext ((value_subtype_val hM e pM).trans hEq)
    exact hc.ne_zero hpP hEqM
  · intro a haU b hbU
    obtain ⟨haB, p, hpG, hpa⟩ := mem_posetGeneratedBooleanFilter_iff.mp haU
    obtain ⟨hbB, q, hqG, hqb⟩ := mem_posetGeneratedBooleanFilter_iff.mp hbU
    obtain ⟨r, hrG, hrp, hrq⟩ := hGen.1.2.2.2 p hpG q hqG
    have hpP : p ∈ P.val := hGen.1.1 p hpG
    have hqP : q ∈ P.val := hGen.1.1 q hqG
    have hrP : r ∈ P.val := hGen.1.1 r hrG
    let pM : M := ⟨p, hM P.val P.property p hpP⟩
    let qM : M := ⟨q, hM P.val P.property q hqP⟩
    let rM : M := ⟨r, hM P.val P.property r hrP⟩
    have herB : e.val ‘ r ∈ B.val := by
      rw [← value_subtype_val hM e rM]; exact hc.mem_carrier hrP
    have hepB : e.val ‘ p ∈ B.val := by
      rw [← value_subtype_val hM e pM]; exact hc.mem_carrier hpP
    have heqB : e.val ‘ q ∈ B.val := by
      rw [← value_subtype_val hM e qM]; exact hc.mem_carrier hqP
    have hrpB : ⟨e.val ‘ r, e.val ‘ p⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
      rw [← value_subtype_val hM e rM, ← value_subtype_val hM e pM]
      exact (mem_booleanOrder_subtype_iff hM B m c z (e ‘ rM) (e ‘ pM)).mp
        (hc.2.2.1 rM hrP pM hpP ((kpair_mem_subtype_iff hM R rM pM).mpr hrp))
    have hrqB : ⟨e.val ‘ r, e.val ‘ q⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
      rw [← value_subtype_val hM e rM, ← value_subtype_val hM e qM]
      exact (mem_booleanOrder_subtype_iff hM B m c z (e ‘ rM) (e ‘ qM)).mp
        (hc.2.2.1 rM hrP qM hqP ((kpair_mem_subtype_iff hM R rM qM).mpr hrq))
    exact mem_posetGeneratedBooleanFilter_iff.mpr ⟨hBV.meet_mem haB hbB, r, hrG,
      hBV.le_meet haB hbB herB (hBV.order_trans herB hepB haB hrpB hpa)
        (hBV.order_trans herB heqB hbB hrqB hqb)⟩
  · intro a haU b hbB hab
    obtain ⟨haB, p, hpG, hpa⟩ := mem_posetGeneratedBooleanFilter_iff.mp haU
    have hpP : p ∈ P.val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM P.val P.property p hpP⟩
    have hepB : e.val ‘ p ∈ B.val := by
      rw [← value_subtype_val hM e pM]; exact hc.mem_carrier hpP
    exact mem_posetGeneratedBooleanFilter_iff.mpr ⟨hbB, p, hpG,
      hBV.order_trans hepB haB hbB hpa hab⟩

/-- The generated Boolean filter `U` is `M`-generic on `(B, j, m, c, z, o)`. -/
theorem generatedFilter_isGeneric (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    IsGenericBooleanFilterOn (posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G)
      B j m c z o := by
  refine ⟨hGen.generatedFilter_isFilter hM hc, fun D hDense ↦ ?_⟩
  let E : M := posetPullbackDense e P B m c z D
  obtain ⟨q, hqG, hqE⟩ := hGen.2 E (hc.posetPullbackDense_isDense hDense)
  let qM : M := ⟨q, hM E.val E.property q hqE⟩
  obtain ⟨_, dM, hdD, hqd⟩ := mem_posetPullbackDense_iff.mp (show qM ∈ E from hqE)
  have hqdV : ⟨e.val ‘ q, dM.val⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
    simpa only [value_subtype_val hM e qM] using
      (mem_booleanOrder_subtype_iff hM B m c z (e ‘ qM) dM).mp hqd
  exact ⟨dM.val, mem_posetGeneratedBooleanFilter_iff.mpr ⟨hDense.1 dM hdD, q, hqG, hqdV⟩, hdD⟩

/-- The generated Boolean filter `U` is an ultrafilter on `B.val`. -/
theorem generatedFilter_isUltrafilter (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    IsBooleanUltrafilterOn (posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G)
      B.val j.val m.val c.val z.val o.val :=
  (hGen.generatedFilter_isGeneric hM hc).isUltrafilter hM hc.1.1

/-- Pullback recovery of `G` from `U` (works for arbitrary non-separative partial orders `(P, R)`):
for every `p ∈ P`, `p ∈ G ↔ e ‘ p ∈ U`. -/
theorem mem_iff_map_mem_generatedFilter (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    {p : V} (hp : p ∈ P.val) :
    p ∈ G ↔ e.val ‘ p ∈ posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G := by
  have hB := hc.1.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  let pM : M := ⟨p, hM P.val P.property p hp⟩
  have hepB : e.val ‘ p ∈ B.val := by
    rw [← value_subtype_val hM e pM]; exact hc.mem_carrier hp
  constructor
  · intro hpG
    exact mem_posetGeneratedBooleanFilter_iff.mpr ⟨hepB, p, hpG, hBV.order_refl hepB⟩
  · intro hepU
    obtain ⟨_, q, hqG, hqpB⟩ := mem_posetGeneratedBooleanFilter_iff.mp hepU
    have hqP : q ∈ P.val := hGen.1.1 q hqG
    let qM : M := ⟨q, hM P.val P.property q hqP⟩
    let D : M := posetDecideCompatDense P R pM
    obtain ⟨r, hrG, hrD⟩ := hGen.2 D hPO.posetDecideCompatDense_isDense
    let rM : M := ⟨r, hM D.val D.property r hrD⟩
    obtain ⟨hrP, hrp | hNotComp⟩ := mem_posetDecideCompatDense_iff.mp (show rM ∈ D from hrD)
    · exact hGen.1.2.2.1 r hrG p hp ((kpair_mem_subtype_iff hM R rM pM).mp hrp)
    · exfalso
      obtain ⟨t, htG, htr, htq⟩ := hGen.1.2.2.2 r hrG q hqG
      have htP : t ∈ P.val := hGen.1.1 t htG
      let tM : M := ⟨t, hM P.val P.property t htP⟩
      have hetB : e.val ‘ t ∈ B.val := by
        rw [← value_subtype_val hM e tM]; exact hc.mem_carrier htP
      have herB : e.val ‘ r ∈ B.val := by
        rw [← value_subtype_val hM e rM]; exact hc.mem_carrier hrP
      have heqB : e.val ‘ q ∈ B.val := by
        rw [← value_subtype_val hM e qM]; exact hc.mem_carrier hqP
      have htrB : ⟨e.val ‘ t, e.val ‘ r⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
        rw [← value_subtype_val hM e tM, ← value_subtype_val hM e rM]
        exact (mem_booleanOrder_subtype_iff hM B m c z (e ‘ tM) (e ‘ rM)).mp
          (hc.2.2.1 tM htP rM hrP ((kpair_mem_subtype_iff hM R tM rM).mpr htr))
      have htqB : ⟨e.val ‘ t, e.val ‘ q⟩ₖ ∈ booleanOrder B.val m.val c.val z.val := by
        rw [← value_subtype_val hM e tM, ← value_subtype_val hM e qM]
        exact (mem_booleanOrder_subtype_iff hM B m c z (e ‘ tM) (e ‘ qM)).mp
          (hc.2.2.1 tM htP qM hqP ((kpair_mem_subtype_iff hM R tM qM).mpr htq))
      have htpB : ⟨e.val ‘ t, e.val ‘ p⟩ₖ ∈ booleanOrder B.val m.val c.val z.val :=
        hBV.order_trans hetB heqB hepB htqB hqpB
      have htMeet : ⟨e.val ‘ t, m.val ‘ ⟨e.val ‘ r, e.val ‘ p⟩ₖ⟩ₖ ∈
          booleanOrder B.val m.val c.val z.val :=
        hBV.le_meet herB hepB hetB htrB htpB
      have hMeetNeV : m.val ‘ ⟨e.val ‘ r, e.val ‘ p⟩ₖ ≠ z.val := by
        intro hZero
        rw [hZero] at htMeet
        have hEqZ : e.val ‘ t = z.val :=
          hBV.order_antisymm hetB hBV.zero_mem htMeet (hBV.zero_le hetB)
        exact hc.ne_zero htP (Subtype.ext ((value_subtype_val hM e tM).trans hEqZ))
      have hMeetNeM : m ‘ ⟨e ‘ rM, e ‘ pM⟩ₖ ≠ z := by
        intro hEqM
        apply hMeetNeV
        have hv := congrArg Subtype.val hEqM
        rw [value_subtype_val hM, transitiveSubtype_kpair_val hM,
          value_subtype_val hM e rM, value_subtype_val hM e pM] at hv
        exact hv
      exact hNotComp ((hc.2.2.2.1 rM hrP pM hp).mpr hMeetNeM)

end IsGenericPosetFilterOn
end PosetGenericFilter

/-! ### Part 3: Poset Generic Extension `PosetGenericExtension` & Fundamental Theorem of Forcing -/

section PosetGenericExtensionSection
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The poset generic extension `M[G] = { vbPosetVal e B m c z G x | x ∈ M^B }` as a subclass
of `V`. -/
def PosetGenericExtension (M : Set V) [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (e B m c z : M) (G : V) : Set V :=
  { y : V | ∃ x : M, InBooleanUniverse B x ∧ y = vbPosetVal e.val B.val m.val c.val z.val G x.val }

theorem vbPosetVal_mem_posetGenericExtension {e B m c z : M} {G : V} {x : M}
    (hx : InBooleanUniverse B x) :
    vbPosetVal e.val B.val m.val c.val z.val G x.val ∈ PosetGenericExtension M e B m c z G :=
  ⟨x, hx, rfl⟩

/-- The poset generic extension equals the Boolean generic extension for the generated ultrafilter
`U = posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G`. -/
theorem posetGenericExtension_eq_genericExtension (e B m c z : M) (G : V) :
    PosetGenericExtension M e B m c z G =
      GenericExtension M B (posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G) := by
  ext y
  simp only [PosetGenericExtension, GenericExtension, Set.mem_ofPred_eq, vbPosetVal_eq_vbVal]

instance posetGenericExtension_nonempty (e B m c z : M) (G : V) :
    Nonempty (PosetGenericExtension M e B m c z G) := by
  rw [posetGenericExtension_eq_genericExtension]
  exact genericExtension_nonempty B _

theorem posetGenericExtension_transitive (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    (e B m c z : M) (G : V) :
    ∀ a ∈ PosetGenericExtension M e B m c z G,
      ∀ b ∈ a, b ∈ PosetGenericExtension M e B m c z G := by
  rw [posetGenericExtension_eq_genericExtension]
  exact genericExtension_transitive hM B _

/-- **Fundamental Forcing Truth Lemma (Poset version, pure `ZF`)**:
a formula holds in `M[G]` at the `G`-valuations of `B`-names `eᵥ, ε` if and only if there is a
condition `p ∈ G` such that `p ⊩ φ(eᵥ, ε)`. -/
theorem eval_posetGenericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    {ξ : Type*} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n)
    (eᵥ : Fin n → M) (ε : ξ → M)
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    Semiformula.Eval (M := (PosetGenericExtension M e B m c z G))
      (fun i ↦ ⟨vbPosetVal e.val B.val m.val c.val z.val G (eᵥ i).val,
        vbPosetVal_mem_posetGenericExtension (heᵥ i)⟩)
      (fun a ↦ ⟨vbPosetVal e.val B.val m.val c.val z.val G (ε a).val,
        vbPosetVal_mem_posetGenericExtension (hε a)⟩) φ ↔
      ∃ p : M, p.val ∈ G ∧ Forces e P B j m c z o p eᵥ ε φ := by
  let U : V := posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G
  have hUGen : IsGenericBooleanFilterOn U B j m c z o := hGen.generatedFilter_isGeneric hM hc
  have hCongr := evalm_subtype_congr (posetGenericExtension_eq_genericExtension e B m c z G)
    (fun i ↦ ⟨vbPosetVal e.val B.val m.val c.val z.val G (eᵥ i).val,
      vbPosetVal_mem_posetGenericExtension (heᵥ i)⟩)
    (fun a ↦ ⟨vbPosetVal e.val B.val m.val c.val z.val G (ε a).val,
      vbPosetVal_mem_posetGenericExtension (hε a)⟩)
    (fun i ↦ ⟨vbVal U (eᵥ i).val, vbVal_mem_genericExtension (heᵥ i)⟩)
    (fun a ↦ ⟨vbVal U (ε a).val, vbVal_mem_genericExtension (hε a)⟩)
    (fun i ↦ vbPosetVal_eq_vbVal e.val B.val m.val c.val z.val G (eᵥ i).val)
    (fun a ↦ vbPosetVal_eq_vbVal e.val B.val m.val c.val z.val G (ε a).val) φ
  rw [hCongr, eval_genericExtension_iff hM hc.1 hUGen φ eᵥ ε heᵥ hε]
  dsimp only [U]
  rw [mem_posetGeneratedBooleanFilter_iff]
  constructor
  · rintro ⟨_, p, hpG, hpb⟩
    have hpP : p ∈ P.val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM P.val P.property p hpP⟩
    refine ⟨pM, hpG, hpP, ?_⟩
    apply (mem_booleanOrder_subtype_iff hM B m c z (e ‘ pM) _).mpr
    simpa only [value_subtype_val hM e pM] using hpb
  · rintro ⟨pM, hpG, _, hpbM⟩
    refine ⟨vbFormulaVal_mem hc.1 heᵥ hε φ, pM.val, hpG, ?_⟩
    simpa only [value_subtype_val hM e pM] using
      (mem_booleanOrder_subtype_iff hM B m c z (e ‘ pM) _).mp hpbM

/-- Sentence Forcing Truth Lemma: `M[G] ⊧ σ ↔ ∃ p ∈ G, p ⊩ σ`. -/
theorem models_posetGenericExtension_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    (σ : Sentence ℒₛₑₜ) :
    (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧ σ ↔
      ∃ p : M, p.val ∈ G ∧ ForcesSentence e P B j m c z o p σ := by
  let e0 : Fin 0 → M := ![]
  let ε0 : Empty → M := Empty.elim
  have he0 : ∀ i : Fin 0, InBooleanUniverse B (e0 i) := fun i ↦ Fin.elim0 i
  have hε0 : ∀ a : Empty, InBooleanUniverse B (ε0 a) := fun a ↦ Empty.elim a
  have hTruth := eval_posetGenericExtension_iff hM hc hGen σ e0 ε0 he0 hε0
  have heEq :
      (fun i : Fin 0 ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (e0 i).val,
        vbPosetVal_mem_posetGenericExtension (he0 i)⟩ :
          PosetGenericExtension M e B m c z G)) = ![] :=
    funext fun i ↦ Fin.elim0 i
  have hεEq :
      (fun a : Empty ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (ε0 a).val,
        vbPosetVal_mem_posetGenericExtension (hε0 a)⟩ :
          PosetGenericExtension M e B m c z G)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  rw [heEq, hεEq] at hTruth
  rw [models_iff]
  exact hTruth

/-- `M ⊆ PosetGenericExtension M e B m c z G`. -/
theorem subset_posetGenericExtension (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    M ⊆ PosetGenericExtension M e B m c z G := by
  rw [posetGenericExtension_eq_genericExtension]
  exact subset_genericExtension hM hc.1.1 (hGen.generatedFilter_isFilter hM hc).one_mem

/-- `PosetGenericExtension M e B m c z G` satisfies `Z` (pure `ZF`). -/
theorem posetGenericExtension_models_Z (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
  (modelsTheory_subtype_congr (posetGenericExtension_eq_genericExtension e B m c z G)).mpr
    (genericExtension_models_Z hM hc.1 (hGen.generatedFilter_isGeneric hM hc))

/-- `PosetGenericExtension M e B m c z G` satisfies `ZF` (pure `ZF`). -/
theorem posetGenericExtension_models_ZF (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  (modelsTheory_subtype_congr (posetGenericExtension_eq_genericExtension e B m c z G)).mpr
    (genericExtension_models_ZF hM hc.1 (hGen.generatedFilter_isGeneric hM hc))

/-- Under `HasChoice M`, `PosetGenericExtension M e B m c z G` satisfies `AC`. -/
theorem posetGenericExtension_models_AC (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) (hAC : HasChoice M) :
    (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 :=
  (modelsTheory_subtype_congr (posetGenericExtension_eq_genericExtension e B m c z G)).mpr
    (genericExtension_models_AC hM hc.1 (hGen.generatedFilter_isGeneric hM hc) hAC)

/-- Under `HasChoice M`, `PosetGenericExtension M e B m c z G` satisfies `ZFC`. -/
theorem posetGenericExtension_models_ZFC (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) (hAC : HasChoice M) :
    (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  (modelsTheory_subtype_congr (posetGenericExtension_eq_genericExtension e B m c z G)).mpr
    (genericExtension_models_ZFC hM hc.1 (hGen.generatedFilter_isGeneric hM hc) hAC)

/-- Under `HasChoice M`, `HasChoice (PosetGenericExtension M e B m c z G)`. -/
theorem posetGenericExtension_hasChoice (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) (hAC : HasChoice M)
    [(PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭] :
    HasChoice (PosetGenericExtension M e B m c z G) := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 :=
    posetGenericExtension_models_AC hM hc hGen hAC
  exact models_AC_iff.mp inferInstance

/-- `M` and `PosetGenericExtension M e B m c z G` have the exact same ordinals. -/
theorem posetGenericExtension_ordinal_iff (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) (α : V) :
    (α ∈ PosetGenericExtension M e B m c z G ∧ IsOrdinal α) ↔ (α ∈ M ∧ IsOrdinal α) := by
  rw [posetGenericExtension_eq_genericExtension]
  exact genericExtension_ordinal_iff hM hc.1 (hGen.generatedFilter_isGeneric hM hc) α

/-- The canonical poset generic name `vbPosetGenericName e P o` evaluates under `G` to `G`. -/
theorem vbPosetVal_vbPosetGenericName (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    vbPosetVal e.val B.val m.val c.val z.val G (vbPosetGenericName e P o).val = G := by
  let U : V := posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G
  have hoU : o.val ∈ U := (hGen.generatedFilter_isFilter hM hc).one_mem
  rw [vbPosetVal_eq_vbVal]
  have hFunV : IsFunction (vbPosetGenericName e P o).val :=
    (isFunction_subtype_iff hM (vbPosetGenericName e P o)).mp (vbPosetGenericName_isFunction hc)
  ext y
  rw [mem_vbVal_iff_of_isFunction hFunV]
  constructor
  · rintro ⟨t, htDomV, hAppU, rfl⟩
    have htDom : t ∈ (domain (vbPosetGenericName e P o)).val :=
      (domain_subtype_val hM (vbPosetGenericName e P o)).symm ▸ htDomV
    let tM : M := ⟨t, hM _ (domain (vbPosetGenericName e P o)).property t htDom⟩
    obtain ⟨pM, hpP, htEq⟩ :=
      mem_domain_vbPosetGenericName_iff.mp (show tM ∈ domain (vbPosetGenericName e P o) from htDom)
    have htVal : t = (vbCheck o pM).val := congrArg Subtype.val htEq
    rw [htVal, vbVal_check hM hoU pM]
    have hApp : (vbPosetGenericName e P o).val ‘ (vbCheck o pM).val = e.val ‘ pM.val := by
      rw [← value_subtype_val hM (vbPosetGenericName e P o) (vbCheck o pM)]
      have hAppM : (vbPosetGenericName e P o) ‘ (vbCheck o pM) = e ‘ pM :=
        vbPosetGenericName_apply hc hpP
      rw [hAppM, value_subtype_val hM e pM]
    rw [htVal, hApp] at hAppU
    exact (hGen.mem_iff_map_mem_generatedFilter hM hPO hc hpP).mpr hAppU
  · intro hyG
    have hyP : y ∈ P.val := hGen.1.1 y hyG
    let yM : M := ⟨y, hM P.val P.property y hyP⟩
    have hDomM : vbCheck o yM ∈ domain (vbPosetGenericName e P o) :=
      mem_domain_vbPosetGenericName_iff.mpr ⟨yM, hyP, rfl⟩
    refine ⟨(vbCheck o yM).val, (domain_subtype_val hM (vbPosetGenericName e P o)) ▸ hDomM, ?_,
      (vbVal_check hM hoU yM).symm⟩
    rw [← value_subtype_val hM (vbPosetGenericName e P o) (vbCheck o yM)]
    have hAppM : (vbPosetGenericName e P o) ‘ (vbCheck o yM) = e ‘ yM :=
      vbPosetGenericName_apply hc hyP
    rw [hAppM, value_subtype_val hM e yM]
    exact (hGen.mem_iff_map_mem_generatedFilter hM hPO hc hyP).mp hyG

/-- The generic filter `G` belongs to `PosetGenericExtension M e B m c z G`. -/
theorem filter_mem_posetGenericExtension (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R) :
    G ∈ PosetGenericExtension M e B m c z G :=
  ⟨vbPosetGenericName e P o, vbPosetGenericName_inBooleanUniverse hc,
    (vbPosetVal_vbPosetGenericName hM hPO hc hGen).symm⟩

/-- **Minimality of `PosetGenericExtension M e B m c z G`** (pure `ZF`):
every transitive model `N ⊧ ZF` containing `M` and `G` contains
`PosetGenericExtension M e B m c z G`. -/
theorem posetGenericExtension_minimal
    {G : V} {e B m c z : M}
    {N : Set V} [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hN : ∀ a ∈ N, ∀ b ∈ a, b ∈ N)
    (hMN : M ⊆ N) (hGN : G ∈ N) :
    PosetGenericExtension M e B m c z G ⊆ N := by
  rw [posetGenericExtension_eq_genericExtension]
  let eN : N := ⟨e.val, hMN e.property⟩
  let BN : N := ⟨B.val, hMN B.property⟩
  let mN : N := ⟨m.val, hMN m.property⟩
  let cN : N := ⟨c.val, hMN c.property⟩
  let zN : N := ⟨z.val, hMN z.property⟩
  let GN : N := ⟨G, hGN⟩
  have hUN : posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G ∈ N := by
    rw [← posetGeneratedBooleanFilter_subtype_val hN eN BN mN cN zN GN]
    exact (posetGeneratedBooleanFilter eN BN mN cN zN GN).property
  exact genericExtension_minimal hN hMN hUN

end PosetGenericExtensionSection

end FFL.FirstOrder.SetTheory
