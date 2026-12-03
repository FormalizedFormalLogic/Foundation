module

public import Foundation.FirstOrder.SetTheory.Cardinal.Hypotheses
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Forcing.CCC
public import Foundation.FirstOrder.SetTheory.Forcing.CCCPreservation
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseQuotient
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Mathlib.Tactic.FinCases

/-!
# Cohen Forcing for the Continuum and Independence of CH/GCH

Adding `κ`-many Cohen reals via `Fn(κ × ω, 2)`, showing `2^ω ≥ κ`, failure of `CH`
and `GCH`, and relative consistency / independence of `CH` and `GCH` over `ZFC`.

## References

- [Jec03, Chapter 15]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Cohen Forcing `Add(ω, κ)`, Cardinal Preservation, and `2^ω ≥ κ` / `¬CH`

We formalize Cohen forcing with finite partial functions `p : κ × ω ⇀ 2` ordered by reverse
inclusion, and deduce both the generic-extension theorems (when an `M`-generic filter exists) and
the unconditional first-order model / relative consistency theorems (via the ultrafilter quotient
`VBQuotient` of `V^B`, requiring no generic filter in the ground model):

1. **The Cohen Poset `Add(ω, κ)` (`cohenPoset κ`, `cohenOrder κ`)**:
   - `cohenOrder_isPartialOrderOn`, `cohenPoset_isNonempty`, `cohenPoset_isPosetCCC` (via
     `finitePartialFunctions_isPosetCCC`).
   - Dense domain sets `cohenDomDense κ α n` (`cohenDomDense_isDense`) and dense separating sets
     `cohenDiffDense κ α β` (`cohenDiffDense_isDense`, via `IsFinite.bounded_in_omega`).
2. **Pure `Z` Extraction of `κ ≤# 2 ^ ω`**:
   - From any filter witness `G` satisfying `cohenFilterWitnessForm` on `(G, κ, ω, 2)`, taking
     `F = ⋃ˢ G ∈ 2 ^ (κ × ω)` and currying `α ↦ (n ↦ F(α, n))` injects `κ` into `2 ^ ω`
     (`cardLE_two_pow_omega_of_eval_cohenFilterWitness`).
3. **Boolean-Valued Evaluation in `V^B` (pure `ZF`)**:
   - For any complete Boolean completion `e : cohenPoset κ → B \ {z}`, the canonical generic name
     `Ġ = vbPosetGenericName e (cohenPoset κ) o` satisfies `cohenFilterWitnessForm` with Boolean
     value `o` (`vb_cohenFilterWitness_eq_one`), yielding
     `⟦κ̌ ≤# 2 ^ ω⟧^{V^B} = o` (`vb_cohen_cardLE_two_pow_omega`) and
     `⟦κ̌ ≤# ℘ ω⟧^{V^B} = o` (`vb_cohen_cardLE_power_omega`).
4. **Poset Generic Extension `M[G]` and Ultrafilter Quotient `V^B / U`**:
   - In `PosetGenericExtension M e B m c z G`: `M[G] ⊧ ZFC`, `κ ≤# (2 ^ ω)^{M[G]}`, and all
     cardinals, regular cardinals, cofinalities, and `ℵ_α` values are preserved.
   - In `VBQuotient` (`exists_cohenModel_continuum_ge`): for every `V ⊧ ZFC` and every cardinal
     `κ : V`, there is an ultrafilter quotient `W ⊧ ZFC` with `vbQuotCheck κ ≤# (2 : W) ^ (ω : W)`
     preserving all cardinals, regular cardinals, cofinalities, and `ℵ_α`.
5. **Closed Sentences, Relative Consistency from `Con(ZF)`, and Independence of `CH` & `GCH`**:
   - `Axiom.continuumHypothesis`, `Axiom.continuumGeAleph n`, `Axiom.continuumGeAlephOmega`.
   - From `Entailment.Consistent 𝗭𝗙`: `consistent_zfc_continuumGeAleph_of_consistent_zf`,
     `consistent_zfc_continuumGeAlephOmega_of_consistent_zf`,
     `consistent_zfc_neg_ch_of_consistent_zf`, `consistent_zfc_neg_gch_of_consistent_zf`,
     and `independent_ch_of_consistent_zf`, `independent_gch_of_consistent_zf`. -/

/-! ### Part 1: The Cohen Poset `Add(ω, κ)` and Its Dense Sets -/

section CohenPoset
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The Cohen poset `Add(ω, κ)`: all finite partial functions from `κ × ω` to `2`. -/
noncomputable def cohenPoset (κ : V) : V :=
  finitePartialFunctions (κ ×ˢ (ω : V)) (2 : V)

/-- Reverse inclusion order on `cohenPoset κ`: `q ≤_P p ↔ p ⊆ q`. -/
noncomputable def cohenOrder (κ : V) : V :=
  reverseInclusionOrder (cohenPoset κ)

theorem mem_cohenPoset_iff {κ p : V} :
    p ∈ cohenPoset κ ↔
      IsFunction p ∧ IsFinite (domain p) ∧ domain p ⊆ κ ×ˢ (ω : V) ∧ range p ⊆ (2 : V) :=
  mem_finitePartialFunctions_iff

theorem kpair_mem_cohenOrder_iff {κ q p : V} :
    ⟨q, p⟩ₖ ∈ cohenOrder κ ↔ q ∈ cohenPoset κ ∧ p ∈ cohenPoset κ ∧ p ⊆ q :=
  kpair_mem_reverseInclusionOrder_iff

theorem cohenOrder_isPartialOrderOn (κ : V) :
    IsPartialOrderOn (cohenOrder κ) (cohenPoset κ) :=
  reverseInclusionOrder_isPartialOrderOn (cohenPoset κ)

theorem empty_mem_cohenPoset (κ : V) : (∅ : V) ∈ cohenPoset κ :=
  empty_mem_finitePartialFunctions (κ ×ˢ (ω : V)) (2 : V)

theorem cohenPoset_isNonempty (κ : V) : IsNonempty (cohenPoset κ) :=
  ⟨∅, empty_mem_cohenPoset κ⟩

/-- Helper: `0 ∈ (2 : V)`. -/
theorem zero_mem_two : (0 : V) ∈ (2 : V) := by
  have h01 : (0 : V) ∈ (1 : V) := by
    rw [show (1 : V) = succ (0 : V) from rfl]
    exact mem_succ_self (0 : V)
  rw [show (2 : V) = succ (1 : V) from rfl]
  exact mem_succ_iff.mpr (Or.inr h01)

/-- Helper: `1 ∈ (2 : V)`. -/
theorem one_mem_two : (1 : V) ∈ (2 : V) := by
  rw [show (2 : V) = succ (1 : V) from rfl]
  exact mem_succ_self (1 : V)

/-- Dense set of Cohen conditions whose domain contains `⟨α, n⟩ₖ`. -/
noncomputable def cohenDomDense (κ α n : V) : V :=
  {p ∈ cohenPoset κ ; ⟨α, n⟩ₖ ∈ domain p}

@[simp] theorem mem_cohenDomDense_iff {κ α n p : V} :
    p ∈ cohenDomDense κ α n ↔ p ∈ cohenPoset κ ∧ ⟨α, n⟩ₖ ∈ domain p :=
  mem_sep_iff

/-- Dense set of Cohen conditions distinguishing coordinates `α` and `β` at some `n ∈ ω`. -/
noncomputable def cohenDiffDense (κ α β : V) : V :=
  {p ∈ cohenPoset κ ; ∃ n ∈ (ω : V),
    ⟨α, n⟩ₖ ∈ domain p ∧ ⟨β, n⟩ₖ ∈ domain p ∧ p ‘ ⟨α, n⟩ₖ ≠ p ‘ ⟨β, n⟩ₖ}

@[simp] theorem mem_cohenDiffDense_iff {κ α β p : V} :
    p ∈ cohenDiffDense κ α β ↔
      p ∈ cohenPoset κ ∧ ∃ n ∈ (ω : V),
        ⟨α, n⟩ₖ ∈ domain p ∧ ⟨β, n⟩ₖ ∈ domain p ∧ p ‘ ⟨α, n⟩ₖ ≠ p ‘ ⟨β, n⟩ₖ :=
  mem_sep_iff

/-- Under `HasChoice V`, `Add(ω, κ)` satisfies the countable chain condition (`IsPosetCCC`). -/
theorem cohenPoset_isPosetCCC (hAC : HasChoice V) (κ : V) :
    IsPosetCCC (cohenPoset κ) (cohenOrder κ) :=
  finitePartialFunctions_isPosetCCC hAC
    (cardLE_of_subset ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω))

/-- Extending a finite partial function `p ∈ cohenPoset κ` at a fresh domain point
`t ∉ domain p`. -/
theorem insert_mem_cohenPoset {κ p t v : V}
    (hp : p ∈ cohenPoset κ) (ht : t ∈ κ ×ˢ (ω : V)) (htNot : t ∉ domain p) (hv : v ∈ (2 : V)) :
    insert ⟨t, v⟩ₖ p ∈ cohenPoset κ := by
  obtain ⟨hFunP, hFinP, hDomP, hRanP⟩ := mem_cohenPoset_iff.mp hp
  have hDomEq : domain (insert ⟨t, v⟩ₖ p) = insert t (domain p) := by
    ext x
    simp only [mem_domain_iff, mem_insert]
    constructor
    · rintro ⟨y, hEq | hIn⟩
      · exact Or.inl (kpair_inj hEq).1
      · exact Or.inr ⟨y, hIn⟩
    · rintro (rfl | ⟨y, hIn⟩)
      · exact ⟨v, Or.inl rfl⟩
      · exact ⟨y, Or.inr hIn⟩
  have hRanEq : range (insert ⟨t, v⟩ₖ p) = insert v (range p) := by
    ext y
    simp only [mem_range_iff, mem_insert]
    constructor
    · rintro ⟨x, hEq | hIn⟩
      · exact Or.inl (kpair_inj hEq).2
      · exact Or.inr ⟨x, hIn⟩
    · rintro (rfl | ⟨x, hIn⟩)
      · exact ⟨t, Or.inl rfl⟩
      · exact ⟨x, Or.inr hIn⟩
  have hFunQ : IsFunction (insert ⟨t, v⟩ₖ p) := by
    refine ⟨insert t (domain p), insert v (range p), ?_⟩
    apply mem_function.intro
    · intro w hw
      rcases mem_insert.mp hw with rfl | hwp
      · exact kpair_mem_iff.mpr ⟨mem_insert.mpr (Or.inl rfl), mem_insert.mpr (Or.inl rfl)⟩
      · obtain ⟨x, hx, y, hy, rfl⟩ :=
          mem_prod_iff.mp ((mem_function_iff.mp hFunP.mem_function).1 w hwp)
        exact kpair_mem_iff.mpr ⟨mem_insert.mpr (Or.inr hx), mem_insert.mpr (Or.inr hy)⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxp
      · refine ExistsUnique.intro v (mem_insert.mpr (Or.inl rfl)) ?_
        intro y hy
        rcases mem_insert.mp hy with hEq | hIn
        · exact (kpair_inj hEq).2
        · exact False.elim (htNot (mem_domain_of_kpair_mem hIn))
      · obtain ⟨y, _, hxy⟩ := exists_of_mem_function hFunP.mem_function x hxp
        refine ExistsUnique.intro y (mem_insert.mpr (Or.inr hxy)) ?_
        intro y' hy'
        rcases mem_insert.mp hy' with hEq | hIn
        · exact False.elim (htNot ((kpair_inj hEq).1 ▸ hxp))
        · exact IsFunction.unique (hf := hFunP) hIn hxy
  have hFinQ : IsFinite (domain (insert ⟨t, v⟩ₖ p)) := by
    have hUnionEq : insert t (domain p) = ({t} : V) ∪ domain p := by
      ext x; simp [mem_insert]
    rw [hDomEq, hUnionEq]
    exact (IsFinite.singleton t).union hFinP
  have hDomSub : domain (insert ⟨t, v⟩ₖ p) ⊆ κ ×ˢ (ω : V) := by
    rw [hDomEq]
    intro x hx
    rcases mem_insert.mp hx with rfl | hxp
    · exact ht
    · exact hDomP x hxp
  have hRanSub : range (insert ⟨t, v⟩ₖ p) ⊆ (2 : V) := by
    rw [hRanEq]
    intro y hy
    rcases mem_insert.mp hy with rfl | hyp
    · exact hv
    · exact hRanP y hyp
  exact mem_cohenPoset_iff.mpr ⟨hFunQ, hFinQ, hDomSub, hRanSub⟩

/-- Compatible conditions in `cohenPoset κ` have their union in `cohenPoset κ`. -/
theorem union_mem_cohenPoset_of_compatible {κ p q : V}
    (hComp : IsCompatibleIn (cohenPoset κ) (cohenOrder κ) p q) :
    p ∪ q ∈ cohenPoset κ := by
  obtain ⟨r, hrP, hrp, hrq⟩ := hComp
  have hpP : p ∈ cohenPoset κ := (kpair_mem_cohenOrder_iff.mp hrp).2.1
  have hqP : q ∈ cohenPoset κ := (kpair_mem_cohenOrder_iff.mp hrq).2.1
  have hpr : p ⊆ r := (kpair_mem_cohenOrder_iff.mp hrp).2.2
  have hqr : q ⊆ r := (kpair_mem_cohenOrder_iff.mp hrq).2.2
  have hrFun : IsFunction r := (mem_cohenPoset_iff.mp hrP).1
  have hpqSub : p ∪ q ⊆ r := fun w hw ↦ (mem_union_iff.mp hw).elim (hpr w) (hqr w)
  have hUnionFun : IsFunction (p ∪ q) := by
    refine ⟨domain (p ∪ q), range (p ∪ q), ?_⟩
    apply mem_function.intro
    · intro w hw
      have hwr := hpqSub w hw
      obtain ⟨x, _, y, _, rfl⟩ :=
        mem_prod_iff.mp ((mem_function_iff.mp hrFun.mem_function).1 w hwr)
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hw, mem_range_of_kpair_mem hw⟩
    · intro x hx
      obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
      refine ExistsUnique.intro y hxy ?_
      intro y' hxy'
      exact IsFunction.unique (hf := hrFun) (hpqSub _ hxy') (hpqSub _ hxy)
  exact union_mem_finitePartialFunctions hpP hqP hUnionFun

/-- For every `α ∈ κ` and `n ∈ ω`, `cohenDomDense κ α n` is dense in
`(cohenPoset κ, cohenOrder κ)`. -/
theorem cohenDomDense_isDense {κ α n : V} (hα : α ∈ κ) (hn : n ∈ (ω : V)) :
    IsDensePosetSubset (cohenDomDense κ α n) (cohenPoset κ) (cohenOrder κ) := by
  refine ⟨sep_subset, fun p hp ↦ ?_⟩
  by_cases hIn : ⟨α, n⟩ₖ ∈ domain p
  · exact ⟨p, mem_cohenDomDense_iff.mpr ⟨hp, hIn⟩,
      kpair_mem_cohenOrder_iff.mpr ⟨hp, hp, subset_refl p⟩⟩
  · let q := insert ⟨⟨α, n⟩ₖ, (0 : V)⟩ₖ p
    have hqP : q ∈ cohenPoset κ :=
      insert_mem_cohenPoset hp (kpair_mem_iff.mpr ⟨hα, hn⟩) hIn zero_mem_two
    have hqDom : ⟨α, n⟩ₖ ∈ domain q :=
      mem_domain_of_kpair_mem (y := (0 : V)) (mem_insert.mpr (Or.inl rfl))
    have hpq : p ⊆ q := fun w hw ↦ mem_insert.mpr (Or.inr hw)
    exact ⟨q, mem_cohenDomDense_iff.mpr ⟨hqP, hqDom⟩,
      kpair_mem_cohenOrder_iff.mpr ⟨hqP, hp, hpq⟩⟩

/-- For distinct `α, β ∈ κ`, `cohenDiffDense κ α β` is dense in `(cohenPoset κ, cohenOrder κ)`. -/
theorem cohenDiffDense_isDense {κ α β : V} (hα : α ∈ κ) (hβ : β ∈ κ) (hNe : α ≠ β) :
    IsDensePosetSubset (cohenDiffDense κ α β) (cohenPoset κ) (cohenOrder κ) := by
  refine ⟨sep_subset, fun p hp ↦ ?_⟩
  obtain ⟨_, hFinP, hDomP, _⟩ := mem_cohenPoset_iff.mp hp
  obtain ⟨proj, hProjFun, hProjGraph⟩ := graph_exists_mem_function_of_definableFunction
    (domain p) (ω : V) kpair.π₂ (by definability) (fun w hw ↦ by
      obtain ⟨_, _, m, hm, rfl⟩ := mem_prod_iff.mp (hDomP w hw)
      simpa using hm)
  let S := image proj (domain p)
  have hSFin : IsFinite S := IsFinite.image_of_mem_function hFinP hProjFun (subset_refl _)
  have hSω : S ⊆ (ω : V) := by
    intro y hy
    exact range_subset_of_mem_function hProjFun y ((mem_image_iff.mp hy).elim fun x hx ↦
      mem_range_of_kpair_mem hx.2)
  obtain ⟨n, hnω, hSn⟩ := IsFinite.bounded_in_omega hSFin hSω
  have hnNotS : n ∉ S := fun hnS ↦ mem_irrefl n (hSn n hnS)
  have hαNot : ⟨α, n⟩ₖ ∉ domain p := by
    intro hIn
    apply hnNotS
    refine mem_image_iff.mpr ⟨⟨α, n⟩ₖ, hIn, (hProjGraph _ hIn n).mpr (by simp)⟩
  have hβNot : ⟨β, n⟩ₖ ∉ domain p := by
    intro hIn
    apply hnNotS
    refine mem_image_iff.mpr ⟨⟨β, n⟩ₖ, hIn, (hProjGraph _ hIn n).mpr (by simp)⟩
  let p₁ := insert ⟨⟨α, n⟩ₖ, (0 : V)⟩ₖ p
  have hp₁P : p₁ ∈ cohenPoset κ :=
    insert_mem_cohenPoset hp (kpair_mem_iff.mpr ⟨hα, hnω⟩) hαNot zero_mem_two
  have hβNot₁ : ⟨β, n⟩ₖ ∉ domain p₁ := by
    intro hIn
    obtain ⟨y, hy⟩ := mem_domain_iff.mp hIn
    rcases mem_insert.mp hy with hEq | hInP
    · exact hNe (kpair_inj (kpair_inj hEq).1).1.symm
    · exact hβNot (mem_domain_of_kpair_mem hInP)
  let p₂ := insert ⟨⟨β, n⟩ₖ, (1 : V)⟩ₖ p₁
  have hp₂P : p₂ ∈ cohenPoset κ :=
    insert_mem_cohenPoset hp₁P (kpair_mem_iff.mpr ⟨hβ, hnω⟩) hβNot₁ one_mem_two
  have hp₂Fun : IsFunction p₂ := (mem_cohenPoset_iff.mp hp₂P).1
  have hαPair : ⟨⟨α, n⟩ₖ, (0 : V)⟩ₖ ∈ p₂ := mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl)))
  have hβPair : ⟨⟨β, n⟩ₖ, (1 : V)⟩ₖ ∈ p₂ := mem_insert.mpr (Or.inl rfl)
  have hValα : p₂ ‘ ⟨α, n⟩ₖ = (0 : V) := value_eq_of_kpair_mem hp₂Fun.mem_function hαPair
  have hValβ : p₂ ‘ ⟨β, n⟩ₖ = (1 : V) := value_eq_of_kpair_mem hp₂Fun.mem_function hβPair
  have hDiff : p₂ ‘ ⟨α, n⟩ₖ ≠ p₂ ‘ ⟨β, n⟩ₖ := by
    rw [hValα, hValβ]
    exact zero_ne_one
  have hpSub : p ⊆ p₂ := fun w hw ↦ mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hw)))
  exact ⟨p₂, mem_cohenDiffDense_iff.mpr ⟨hp₂P, n, hnω,
      mem_domain_of_kpair_mem hαPair, mem_domain_of_kpair_mem hβPair, hDiff⟩,
    kpair_mem_cohenOrder_iff.mpr ⟨hp₂P, hp, hpSub⟩⟩

end CohenPoset

/-! ### Part 2: First-Order Cohen Filter Formula and Pure `Z` Extraction of `κ ≤# 2 ^ ω` -/

section CohenFilterFormulas

/-- `Δ₀` predicate expressing `⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p`, using `{⟨α, k⟩ₖ} ∈ ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p`. -/
def boundedTripleMemGraph {ξ : Type*} {n : ℕ} (p α k v : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0 (membershipBex #0
    (boundedKPairGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift α)))
        (Rew.bShift (Rew.bShift (Rew.bShift k))) ⋏
     boundedKPairGraph #2 #0 (Rew.bShift (Rew.bShift (Rew.bShift v))))))

theorem boundedTripleMemGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (p α k v : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedTripleMemGraph p α k v) :=
  .bex _ (.bex _ (.bex _ (.and (boundedKPairGraph_membershipBounded _ _ _)
    (boundedKPairGraph_membershipBounded _ _ _))))

/-- `Δ₀` formula on `![p, κ, ω_v, two_v]` asserting
`IsFunction p ∧ domain p ⊆ κ ×ˢ ω_v ∧ range p ⊆ two_v`. -/
def cohenPartialFunForm : Semisentence ℒₛₑₜ 4 :=
  membershipBall #0
    (membershipBex #2
      (membershipBex #4
        (membershipBex #6
          (membershipBex #3
            (membershipBex #0
              (boundedKPairGraph #0 #4 #3 ⋏ boundedKPairGraph #5 #0 #2)))))) ⋏
  membershipBall #1
    (membershipBall #3
      (membershipBall #5
        (membershipBall #6
          ((boundedTripleMemGraph #4 #3 #2 #1 ⋏ boundedTripleMemGraph #4 #3 #2 #0) 🡒
            Semiformula.rel Language.Eq.eq ![#1, #0]))))

theorem cohenPartialFunForm_membershipBounded : IsMembershipBounded cohenPartialFunForm :=
  .and
    (.ball _ (.bex _ (.bex _ (.bex _ (.bex _ (.bex _
      (.and (boundedKPairGraph_membershipBounded _ _ _)
        (boundedKPairGraph_membershipBounded _ _ _))))))))
    (.ball _ (.ball _ (.ball _ (.ball _
      ((IsMembershipBounded.and (boundedTripleMemGraph_membershipBounded _ _ _ _)
        (boundedTripleMemGraph_membershipBounded _ _ _ _)).imp
        (.rel Language.Eq.eq ![#1, #0]))))))

/-- `Δ₀` formula on `![r, q, p]` asserting `p ⊆ r ∧ q ⊆ r`. -/
def cohenSubBothForm : Semisentence ℒₛₑₜ 3 :=
  membershipBall #2 (Semiformula.rel Language.Set.Rel.mem ![#0, #1]) ⋏
  membershipBall #1 (Semiformula.rel Language.Set.Rel.mem ![#0, #1])

theorem cohenSubBothForm_membershipBounded : IsMembershipBounded cohenSubBothForm :=
  .and (.ball _ (.rel Language.Set.Rel.mem ![#0, #1]))
    (.ball _ (.rel Language.Set.Rel.mem ![#0, #1]))

/-- `Δ₀` formula on `![p, α, k, two_v]` asserting `∃ v ∈ two_v, ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p`. -/
def cohenHasDomForm : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (boundedTripleMemGraph #1 #2 #3 #0)

theorem cohenHasDomForm_membershipBounded : IsMembershipBounded cohenHasDomForm :=
  .bex _ (boundedTripleMemGraph_membershipBounded _ _ _ _)

/-- `Δ₀` formula on `![p, α, β, ω_v, two_v]` asserting `p` gives distinct values in `two_v` at
`⟨α, k⟩ₖ` and `⟨β, k⟩ₖ` for some `k ∈ ω_v`. -/
def cohenSplitsPairForm : Semisentence ℒₛₑₜ 5 :=
  membershipBex #3
    (membershipBex #5
      (membershipBex #6
        (Semiformula.nrel Language.Eq.eq ![#1, #0] ⋏
          boundedTripleMemGraph #3 #4 #2 #1 ⋏
          boundedTripleMemGraph #3 #5 #2 #0)))

theorem cohenSplitsPairForm_membershipBounded : IsMembershipBounded cohenSplitsPairForm :=
  .bex _ (.bex _ (.bex _
    (.and (.nrel Language.Eq.eq ![#1, #0])
      (.and (boundedTripleMemGraph_membershipBounded _ _ _ _)
        (boundedTripleMemGraph_membershipBounded _ _ _ _)))))

/-- Clause 1 of `cohenFilterWitnessForm` on `![G, κ, ω_v, two_v]`: every `p ∈ G` is a partial
function `κ × ω_v ⇀ two_v`. -/
def cohenCl1Form : Semisentence ℒₛₑₜ 4 :=
  membershipBall #0 (Rew.bind ![#0, #2, #3, #4] Empty.elim ▹ cohenPartialFunForm)

/-- Clause 2 of `cohenFilterWitnessForm` on `![G, κ, ω_v, two_v]`: `G` is upward-directed
under `⊆`. -/
def cohenCl2Form : Semisentence ℒₛₑₜ 4 :=
  membershipBall #0
    (membershipBall #1
      (membershipBex #2 (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm)))

/-- Clause 3 of `cohenFilterWitnessForm` on `![G, κ, ω_v, two_v]`: every `⟨α, k⟩ₖ ∈ κ × ω_v` lies
in the domain of some `p ∈ G`. -/
def cohenCl3Form : Semisentence ℒₛₑₜ 4 :=
  membershipBall #1
    (membershipBall #3
      (membershipBex #2 (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm)))

/-- Clause 4 of `cohenFilterWitnessForm` on `![G, κ, ω_v, two_v]`: distinct `α, β ∈ κ` are
separated by some `p ∈ G` at some `k ∈ ω_v`. -/
def cohenCl4Form : Semisentence ℒₛₑₜ 4 :=
  membershipBall #1
    (membershipBall #2
      (Semiformula.rel Language.Eq.eq ![#1, #0] ⋎
        membershipBex #2 (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm)))

/-- Full Cohen filter witness formula on `![G, κ, ω_v, two_v]`. -/
def cohenFilterWitnessForm : Semisentence ℒₛₑₜ 4 :=
  cohenCl1Form ⋏ cohenCl2Form ⋏ cohenCl3Form ⋏ cohenCl4Form

/-- Shorthand for `boundedNumeral 2` for formula splicing. -/
def boundedNumeralTwo : Semisentence ℒₛₑₜ 1 := boundedNumeral 2

/-- Canonical 1-variable formula asserting `κ ≤# 2 ^ ω`. -/
def cardLETwoPowOmegaForm : Semisentence ℒₛₑₜ 1 :=
  “κ. ∃ w t F, !boundedIsOmega w ∧ !boundedNumeralTwo t ∧
    (∀ g, g ∈ F ↔ !boundedFunction g w t) ∧ !CardLE.dfn κ F”

/-- Canonical 1-variable formula asserting `κ ≤# ℘ ω`. -/
def cardLEPowerOmegaForm : Semisentence ℒₛₑₜ 1 :=
  “κ. ∃ w P, !boundedIsOmega w ∧ (∀ s, s ∈ P ↔ s ⊆ w) ∧ !CardLE.dfn κ P”

section EvalCohenFormulas
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedTripleMemGraph_iff {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) (p α k v : Semiterm ℒₛₑₜ ξ n) :
    Semiformula.Eval (M := V) e ε (boundedTripleMemGraph p α k v) ↔
      ⟨⟨α.val (M := V) e ε, k.val (M := V) e ε⟩ₖ, v.val (M := V) e ε⟩ₖ ∈ p.val (M := V) e ε := by
  simp only [boundedTripleMemGraph, eval_membershipBex, LogicalConnective.HomClass.map_and,
    eval_boundedKPairGraph_iff, Semiterm.val_bvar, Semiterm.val_bShift,
    Matrix.cons_val_zero]
  constructor
  · rintro ⟨w, hwp, _, _, t, _, rfl, rfl⟩
    exact hwp
  · intro hMem
    refine ⟨⟨⟨α.val (M := V) e ε, k.val (M := V) e ε⟩ₖ, v.val (M := V) e ε⟩ₖ, hMem,
      {⟨α.val (M := V) e ε, k.val (M := V) e ε⟩ₖ}, by simp [kpair],
      ⟨α.val (M := V) e ε, k.val (M := V) e ε⟩ₖ,
      mem_singleton_iff.mpr rfl, rfl, rfl⟩

theorem eval_cohenPartialFunForm_iff (p κ ω_v two_v : V) :
    V ⊧/![p, κ, ω_v, two_v] cohenPartialFunForm ↔
      IsFunction p ∧ domain p ⊆ κ ×ˢ ω_v ∧ range p ⊆ two_v := by
  have hUnfold : V ⊧/![p, κ, ω_v, two_v] cohenPartialFunForm ↔
      (∀ w ∈ p, ∃ α ∈ κ, ∃ k ∈ ω_v, ∃ v ∈ two_v, ∃ s ∈ w, ∃ t ∈ s,
        t = ⟨α, k⟩ₖ ∧ w = ⟨t, v⟩ₖ) ∧
      (∀ α ∈ κ, ∀ k ∈ ω_v, ∀ v₁ ∈ two_v, ∀ v₂ ∈ two_v,
        ⟨⟨α, k⟩ₖ, v₁⟩ₖ ∈ p → ⟨⟨α, k⟩ₖ, v₂⟩ₖ ∈ p → v₁ = v₂) := by
    simp [cohenPartialFunForm, Semiformula.Evalb, eval_boundedKPairGraph_iff,
      eval_boundedTripleMemGraph_iff]
  rw [hUnfold]
  constructor
  · rintro ⟨hRows, hUniq⟩
    have hSubProd : p ⊆ (κ ×ˢ ω_v) ×ˢ two_v := by
      intro w hw
      obtain ⟨α, hα, k, hk, v, hv, _, _, t, _, rfl, rfl⟩ := hRows w hw
      exact kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hα, hk⟩, hv⟩
    have hDomSub : domain p ⊆ κ ×ˢ ω_v := domain_subset_of_subset_prod hSubProd
    have hRanSub : range p ⊆ two_v := range_subset_of_subset_prod hSubProd
    refine ⟨⟨domain p, two_v, ?_⟩, hDomSub, hRanSub⟩
    apply mem_function.intro
    · intro w hw
      obtain ⟨α, hα, k, hk, v, hv, _, _, t, _, rfl, rfl⟩ := hRows w hw
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hw, hv⟩
    · intro t ht
      obtain ⟨v, htv⟩ := mem_domain_iff.mp ht
      obtain ⟨α, hα, k, hk, rfl⟩ := mem_prod_iff.mp (hDomSub t ht)
      have hvTwo : v ∈ two_v := hRanSub v (mem_range_of_kpair_mem htv)
      refine ExistsUnique.intro v htv ?_
      intro v' htv'
      have hv'Two : v' ∈ two_v := hRanSub v' (mem_range_of_kpair_mem htv')
      exact (hUniq α hα k hk v hvTwo v' hv'Two htv htv').symm
  · rintro ⟨hFun, hDomSub, hRanSub⟩
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨t, ht, v, hv, rfl⟩ :=
        mem_prod_iff.mp ((mem_function_iff.mp hFun.mem_function).1 w hw)
      obtain ⟨α, hα, k, hk, rfl⟩ := mem_prod_iff.mp (hDomSub t ht)
      exact ⟨α, hα, k, hk, v, hRanSub v hv, {⟨α, k⟩ₖ}, by simp [kpair],
        ⟨α, k⟩ₖ, mem_singleton_iff.mpr rfl, rfl, rfl⟩
    · intro α _ k _ v₁ _ v₂ _ h1 h2
      exact IsFunction.unique (hf := hFun) h1 h2

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_cohenSubBothForm_iff (r q p : V) :
    V ⊧/![r, q, p] cohenSubBothForm ↔ p ⊆ r ∧ q ⊆ r := by
  simp only [cohenSubBothForm, LogicalConnective.HomClass.map_and, eval_membershipBall,
    Semiformula.eval_rel, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

theorem eval_cohenHasDomForm_iff (p α k two_v : V) :
    V ⊧/![p, α, k, two_v] cohenHasDomForm ↔ ∃ v ∈ two_v, ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p := by
  simp [cohenHasDomForm, Semiformula.Evalb, eval_boundedTripleMemGraph_iff]

theorem eval_cohenSplitsPairForm_iff (p α β ω_v two_v : V) :
    V ⊧/![p, α, β, ω_v, two_v] cohenSplitsPairForm ↔
      ∃ k ∈ ω_v, ∃ v₁ ∈ two_v, ∃ v₂ ∈ two_v,
        v₁ ≠ v₂ ∧ ⟨⟨α, k⟩ₖ, v₁⟩ₖ ∈ p ∧ ⟨⟨β, k⟩ₖ, v₂⟩ₖ ∈ p := by
  simp [cohenSplitsPairForm, eval_boundedTripleMemGraph_iff]

theorem eval_cohenFilterWitnessForm_iff (G κ ω_v two_v : V) :
    V ⊧/![G, κ, ω_v, two_v] cohenFilterWitnessForm ↔
      (∀ p ∈ G, IsFunction p ∧ domain p ⊆ κ ×ˢ ω_v ∧ range p ⊆ two_v) ∧
      (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p ⊆ r ∧ q ⊆ r) ∧
      (∀ α ∈ κ, ∀ k ∈ ω_v, ∃ p ∈ G, ∃ v ∈ two_v, ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p) ∧
      (∀ α ∈ κ, ∀ β ∈ κ, α = β ∨ ∃ p ∈ G, ∃ k ∈ ω_v, ∃ v₁ ∈ two_v, ∃ v₂ ∈ two_v,
        v₁ ≠ v₂ ∧ ⟨⟨α, k⟩ₖ, v₁⟩ₖ ∈ p ∧ ⟨⟨β, k⟩ₖ, v₂⟩ₖ ∈ p) := by
  have h1 : V ⊧/![G, κ, ω_v, two_v] cohenCl1Form ↔
      ∀ p ∈ G, IsFunction p ∧ domain p ⊆ κ ×ˢ ω_v ∧ range p ⊆ two_v := by
    simp only [cohenCl1Form, eval_membershipBall, eval_rew_bind,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    refine forall₂_congr fun p _ ↦ ?_
    have hVec : (fun i : Fin 4 ↦ (![#0, #2, #3, #4] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (p :> ![G, κ, ω_v, two_v]) Empty.elim) = ![p, κ, ω_v, two_v] := by
      funext i; fin_cases i <;> rfl
    rw [hVec, eval_cohenPartialFunForm_iff]
  have h2 : V ⊧/![G, κ, ω_v, two_v] cohenCl2Form ↔
      ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p ⊆ r ∧ q ⊆ r := by
    simp only [cohenCl2Form, eval_membershipBall, eval_membershipBex, eval_rew_bind,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine forall₂_congr fun p _ ↦ forall₂_congr fun q _ ↦ exists_congr fun r ↦
      and_congr_right fun _ ↦ ?_
    have hVec : (fun i : Fin 3 ↦ (![#0, #1, #2] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
        (r :> q :> p :> ![G, κ, ω_v, two_v]) Empty.elim) = ![r, q, p] := by
      funext i; fin_cases i <;> rfl
    rw [hVec, eval_cohenSubBothForm_iff]
  have h3 : V ⊧/![G, κ, ω_v, two_v] cohenCl3Form ↔
      ∀ α ∈ κ, ∀ k ∈ ω_v, ∃ p ∈ G, ∃ v ∈ two_v, ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p := by
    simp only [cohenCl3Form, eval_membershipBall, eval_membershipBex, eval_rew_bind,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine forall₂_congr fun α _ ↦ forall₂_congr fun k _ ↦ exists_congr fun p ↦
      and_congr_right fun _ ↦ ?_
    have hVec : (fun i : Fin 4 ↦ (![#0, #2, #1, #6] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
        (p :> k :> α :> ![G, κ, ω_v, two_v]) Empty.elim) = ![p, α, k, two_v] := by
      funext i; fin_cases i <;> rfl
    rw [hVec, eval_cohenHasDomForm_iff]
  have h4 : V ⊧/![G, κ, ω_v, two_v] cohenCl4Form ↔
      ∀ α ∈ κ, ∀ β ∈ κ, α = β ∨ ∃ p ∈ G, ∃ k ∈ ω_v, ∃ v₁ ∈ two_v, ∃ v₂ ∈ two_v,
        v₁ ≠ v₂ ∧ ⟨⟨α, k⟩ₖ, v₁⟩ₖ ∈ p ∧ ⟨⟨β, k⟩ₖ, v₂⟩ₖ ∈ p := by
    simp only [cohenCl4Form, eval_membershipBall, LogicalConnective.HomClass.map_or,
      Semiformula.eval_rel, eval_membershipBex, eval_rew_bind,
      Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine forall₂_congr fun α _ ↦ forall₂_congr fun β _ ↦ or_congr Iff.rfl <|
      exists_congr fun p ↦ and_congr_right fun _ ↦ ?_
    have hVec : (fun i : Fin 5 ↦ (![#0, #2, #1, #5, #6] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
        (p :> β :> α :> ![G, κ, ω_v, two_v]) Empty.elim) = ![p, α, β, ω_v, two_v] := by
      funext i; fin_cases i <;> rfl
    rw [hVec, eval_cohenSplitsPairForm_iff]
  change (V ⊧/![G, κ, ω_v, two_v] cohenCl1Form ∧
    V ⊧/![G, κ, ω_v, two_v] cohenCl2Form ∧
    V ⊧/![G, κ, ω_v, two_v] cohenCl3Form ∧
    V ⊧/![G, κ, ω_v, two_v] cohenCl4Form) ↔ _
  rw [h1, h2, h3, h4]

private theorem natCast_two_eq : ((2 : ℕ) : V) = (2 : V) := by
  have h1 : ((1 : ℕ) : V) = (1 : V) := by
    rw [num_succ_def, show ((0 : ℕ) : V) = (0 : V) from rfl]; rfl
  rw [num_succ_def, h1]; rfl

@[simp] theorem eval_cardLETwoPowOmegaForm_iff (κ : V) :
    V ⊧/![κ] cardLETwoPowOmegaForm ↔ κ ≤# (2 : V) ^ (ω : V) := by
  have hUnfold : V ⊧/![κ] cardLETwoPowOmegaForm ↔
      ∃ w t F : V, w = (ω : V) ∧ t = (2 : V) ∧ (∀ g : V, g ∈ F ↔ g ∈ t ^ w) ∧ κ ≤# F := by
    simp [cardLETwoPowOmegaForm, boundedNumeralTwo, closedSetTermIndex, eval_boundedIsOmega_iff,
      CardLE.defined.eval_iff]
  rw [hUnfold]
  constructor
  · rintro ⟨w, t, F, rfl, rfl, hF, hLe⟩
    have hEq : F = (2 : V) ^ (ω : V) := mem_ext_iff.mpr hF
    exact hEq ▸ hLe
  · intro hLe
    exact ⟨(ω : V), (2 : V), (2 : V) ^ (ω : V), rfl, rfl, fun _ ↦ Iff.rfl, hLe⟩

@[simp] theorem eval_cardLEPowerOmegaForm_iff (κ : V) :
    V ⊧/![κ] cardLEPowerOmegaForm ↔ κ ≤# ℘ (ω : V) := by
  have hUnfold : V ⊧/![κ] cardLEPowerOmegaForm ↔
      ∃ w P : V, w = (ω : V) ∧ (∀ s : V, s ∈ P ↔ s ⊆ w) ∧ κ ≤# P := by
    simp [cardLEPowerOmegaForm, closedSetTermIndex, eval_boundedIsOmega_iff,
      CardLE.defined.eval_iff]
  rw [hUnfold]
  constructor
  · rintro ⟨w, P, rfl, hP, hLe⟩
    have hEq : P = ℘ (ω : V) := by
      ext s; rw [hP, mem_power_iff]
    exact hEq ▸ hLe
  · intro hLe
    exact ⟨(ω : V), ℘ (ω : V), rfl, fun _ ↦ mem_power_iff, hLe⟩

/-- Curried slice of a binary function `F : (κ × ω) → 2` at coordinate `α`:
`{⟨k, v⟩ₖ ∈ ω × 2 | ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ F}`. -/
noncomputable def cohenSlice (F α : V) : V :=
  {q ∈ (ω : V) ×ˢ (2 : V) ; ⟨⟨α, kpair.π₁ q⟩ₖ, kpair.π₂ q⟩ₖ ∈ F}

@[simp] theorem mem_cohenSlice_iff {F α q : V} :
    q ∈ cohenSlice F α ↔ q ∈ (ω : V) ×ˢ (2 : V) ∧ ⟨⟨α, kpair.π₁ q⟩ₖ, kpair.π₂ q⟩ₖ ∈ F :=
  mem_sep_iff

instance cohenSlice.definable : ℒₛₑₜ-function₂[V] cohenSlice := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S F α : V ↦
      ∀ q : V, q ∈ S ↔ q ∈ (ω : V) ×ˢ (2 : V) ∧ ⟨⟨α, kpair.π₁ q⟩ₖ, kpair.π₂ q⟩ₖ ∈ F) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cohenSlice (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_cohenSlice_iff]

/-- **Cohen injection theorem**: if `G` satisfies `cohenFilterWitnessForm` on `(G, κ, ω, 2)`,
then `F = ⋃ˢ G ∈ 2 ^ (κ × ω)` curries to an injection `κ ↪ 2 ^ ω`, so `κ ≤# 2 ^ ω` and
`κ ≤# ℘ ω`. -/
theorem cardLE_two_pow_omega_of_eval_cohenFilterWitness {G κ : V}
    (hG : V ⊧/![G, κ, (ω : V), (2 : V)] cohenFilterWitnessForm) :
    κ ≤# (2 : V) ^ (ω : V) := by
  obtain ⟨hEach, hDir, hTotal, hSplit⟩ :=
    (eval_cohenFilterWitnessForm_iff G κ (ω : V) (2 : V)).mp hG
  let F : V := ⋃ˢ G
  have hFFun : F ∈ (2 : V) ^ (κ ×ˢ (ω : V)) := by
    apply mem_function.intro
    · intro w hw
      obtain ⟨p, hpG, hwp⟩ := mem_sUnion_iff.mp hw
      obtain ⟨hpFun, hpDom, hpRan⟩ := hEach p hpG
      obtain ⟨t, ht, v, hv, rfl⟩ :=
        mem_prod_iff.mp ((mem_function_iff.mp hpFun.mem_function).1 w hwp)
      exact kpair_mem_iff.mpr ⟨hpDom t ht, hpRan v hv⟩
    · intro t ht
      obtain ⟨α, hα, k, hk, rfl⟩ := mem_prod_iff.mp ht
      obtain ⟨p, hpG, v, _, hpMem⟩ := hTotal α hα k hk
      refine ExistsUnique.intro v (mem_sUnion_iff.mpr ⟨p, hpG, hpMem⟩) ?_
      intro v' hv'
      obtain ⟨q, hqG, hqMem⟩ := mem_sUnion_iff.mp hv'
      obtain ⟨r, hrG, hpr, hqr⟩ := hDir p hpG q hqG
      exact IsFunction.unique (hf := (hEach r hrG).1) (hqr _ hqMem) (hpr _ hpMem)
  have hSliceMem : ∀ α ∈ κ, cohenSlice F α ∈ (2 : V) ^ (ω : V) := by
    intro α hα
    apply mem_function.intro sep_subset
    intro k hk
    obtain ⟨v, hv, hMem⟩ := exists_of_mem_function hFFun ⟨α, k⟩ₖ (kpair_mem_iff.mpr ⟨hα, hk⟩)
    refine ExistsUnique.intro v
      (mem_cohenSlice_iff.mpr ⟨kpair_mem_iff.mpr ⟨hk, hv⟩, by simpa using hMem⟩) ?_
    intro v' hv'
    have hMem' : ⟨⟨α, k⟩ₖ, v'⟩ₖ ∈ F := by simpa using (mem_cohenSlice_iff.mp hv').2
    exact (exists_unique_of_mem_function hFFun ⟨α, k⟩ₖ
      (kpair_mem_iff.mpr ⟨hα, hk⟩)).unique hMem' hMem
  obtain ⟨Φ, hΦFun, hΦGraph⟩ := graph_exists_mem_function_of_definableFunction
    κ ((2 : V) ^ (ω : V)) (cohenSlice F) (by definability) hSliceMem
  refine ⟨Φ, hΦFun, ?_⟩
  intro α β f hαf hβf
  have hα : α ∈ κ := (mem_of_mem_functions hΦFun hαf).1
  have hβ : β ∈ κ := (mem_of_mem_functions hΦFun hβf).1
  have hEqSlice : cohenSlice F α = cohenSlice F β :=
    ((hΦGraph α hα f).mp hαf).symm.trans ((hΦGraph β hβ f).mp hβf)
  rcases hSplit α hα β hβ with hEq | ⟨p, hpG, k, hk, v₁, hv₁, v₂, hv₂, hNe, h1, h2⟩
  · exact hEq
  · exfalso
    have hF1 : ⟨⟨α, k⟩ₖ, v₁⟩ₖ ∈ F := mem_sUnion_iff.mpr ⟨p, hpG, h1⟩
    have hF2 : ⟨⟨β, k⟩ₖ, v₂⟩ₖ ∈ F := mem_sUnion_iff.mpr ⟨p, hpG, h2⟩
    have hS1 : ⟨k, v₁⟩ₖ ∈ cohenSlice F α :=
      mem_cohenSlice_iff.mpr ⟨kpair_mem_iff.mpr ⟨hk, hv₁⟩, by simpa using hF1⟩
    have hS2 : ⟨k, v₂⟩ₖ ∈ cohenSlice F β :=
      mem_cohenSlice_iff.mpr ⟨kpair_mem_iff.mpr ⟨hk, hv₂⟩, by simpa using hF2⟩
    rw [hEqSlice] at hS1
    exact hNe ((exists_unique_of_mem_function (hSliceMem β hβ) k hk).unique hS1 hS2)

theorem cardLE_power_omega_of_eval_cohenFilterWitness {G κ : V}
    (hG : V ⊧/![G, κ, (ω : V), (2 : V)] cohenFilterWitnessForm) :
    κ ≤# ℘ (ω : V) :=
  (cardLE_two_pow_omega_of_eval_cohenFilterWitness hG).trans (two_pow_cardEQ_power (ω : V)).le

end EvalCohenFormulas
end CohenFilterFormulas

/-! ### Part 3: Boolean-Valued Evaluation in `V^B` (Pure `ZF`) -/

section VBCohen
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem models_allClosure_imp_iff_eval {M : Type*} [SetStructure M] [Nonempty M]
    {k : ℕ} (φ ψ : Semisentence ℒₛₑₜ k) :
    M↓[ℒₛₑₜ] ⊧ ∀¹* (φ 🡒 ψ) ↔ ∀ v : Fin k → M, M ⊧/v φ → M ⊧/v ψ := by
  rw [models_iff, Semiformula.eval_allClosure]
  simp only [LogicalConnective.HomClass.map_imply]
  rfl

/-- Extracting a condition `q ∈ P` with `e ‘ q ≤_B d` from any nonzero `d ∈ B`. -/
theorem IsPosetBooleanCompletion.exists_poset_le
    {e P R B J M C z o d : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hd : d ∈ B) (hdz : d ≠ z) :
    ∃ q ∈ P, ⟨e ‘ q, d⟩ₖ ∈ booleanOrder B M C z := by
  obtain ⟨b, hbRan, hbd⟩ := hc.2.2.2.2.2.2 d hd hdz
  obtain ⟨q, hqb⟩ := mem_range_iff.mp hbRan
  have hqP : q ∈ P := (mem_of_mem_functions hc.2.1 hqb).1
  have hEq : e ‘ q = b := value_eq_of_kpair_mem hc.2.1 hqb
  exact ⟨q, hqP, hEq.symm ▸ hbd⟩

/-- Density criterion for `b = o` in a poset Boolean completion: if every `q ∈ P` can be extended
to `p ≤_P q` with `e ‘ p ≤_B b`, then `b = o`. -/
theorem IsPosetBooleanCompletion.eq_one_of_dense_le
    {e P R B J M C z o b : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hb : b ∈ B)
    (hDense : ∀ q ∈ P, ∃ p ∈ P, ⟨p, q⟩ₖ ∈ R ∧ ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B M C z) :
    b = o := by
  have hB := hc.1.1
  by_contra hNe
  have hcb : C ‘ b ∈ B := hB.compl_mem hb
  have hcbNe : C ‘ b ≠ z := by
    intro hZero
    apply hNe
    have hInv := congrArg (value C) hZero
    rw [hB.compl_involutive hb, hB.compl_zero] at hInv
    exact hInv
  obtain ⟨q, hqP, hqLe⟩ := hc.exists_poset_le hcb hcbNe
  obtain ⟨p, hpP, hpq, hpb⟩ := hDense q hqP
  have hpqB := hc.2.2.1 p hpP q hqP hpq
  have hpCb := hB.order_trans (hc.mem_carrier hpP) (hc.mem_carrier hqP) hcb hpqB hqLe
  have hpMeet := hB.le_meet hb hcb (hc.mem_carrier hpP) hpb hpCb
  rw [hB.meet_compl hb] at hpMeet
  exact hc.ne_zero hpP
    (hB.order_antisymm (hc.mem_carrier hpP) hB.zero_mem hpMeet (hB.zero_le (hc.mem_carrier hpP)))

/-- In any Boolean completion of `(cohenPoset κ, cohenOrder κ)`, if `p, q` have nonzero meet
`M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z`, then `p ∪ q ∈ cohenPoset κ` and `M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≤_B e ‘ (p ∪ q)`. -/
theorem IsPosetBooleanCompletion.cohen_meet_le_union
    {κ e B J M C z o p q : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B J M C z o)
    (hp : p ∈ cohenPoset κ) (hq : q ∈ cohenPoset κ)
    (hNe : M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z) :
    p ∪ q ∈ cohenPoset κ ∧
      ⟨M ‘ ⟨e ‘ p, e ‘ q⟩ₖ, e ‘ (p ∪ q)⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hComp : IsCompatibleIn (cohenPoset κ) (cohenOrder κ) p q :=
    (hc.2.2.2.1 p hp q hq).mpr hNe
  have hpqP : p ∪ q ∈ cohenPoset κ := union_mem_cohenPoset_of_compatible hComp
  refine ⟨hpqP, ?_⟩
  have hepB := hc.mem_carrier hp
  have heqB := hc.mem_carrier hq
  have hMeetB : M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ∈ B := hB.meet_mem hepB heqB
  have hpqB := hc.mem_carrier hpqP
  refine mem_booleanOrder.mpr ⟨hMeetB, hpqB, ?_⟩
  by_contra hDiffNe
  set d := booleanDifference M C (M ‘ ⟨e ‘ p, e ‘ q⟩ₖ) (e ‘ (p ∪ q))
  have hdB : d ∈ B := hB.meet_mem hMeetB (hB.compl_mem hpqB)
  obtain ⟨s, hsP, hsd⟩ := hc.exists_poset_le hdB hDiffNe
  have hesB := hc.mem_carrier hsP
  have hsMeet : ⟨e ‘ s, M ‘ ⟨e ‘ p, e ‘ q⟩ₖ⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hesB hdB hMeetB hsd (hB.meet_le_left hMeetB (hB.compl_mem hpqB))
  have hsCompl : ⟨e ‘ s, C ‘ (e ‘ (p ∪ q))⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hesB hdB (hB.compl_mem hpqB) hsd (hB.meet_le_right hMeetB (hB.compl_mem hpqB))
  have hspB : ⟨e ‘ s, e ‘ p⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hesB hMeetB hepB hsMeet (hB.meet_le_left hepB heqB)
  have hsqB : ⟨e ‘ s, e ‘ q⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hesB hMeetB heqB hsMeet (hB.meet_le_right hepB heqB)
  have hspNe : M ‘ ⟨e ‘ s, e ‘ p⟩ₖ ≠ z := by
    rw [(hB.order_iff_meet_eq hesB hepB).mp hspB]; exact hc.ne_zero hsP
  have hsqNe : M ‘ ⟨e ‘ s, e ‘ q⟩ₖ ≠ z := by
    rw [(hB.order_iff_meet_eq hesB heqB).mp hsqB]; exact hc.ne_zero hsP
  have hspU : s ∪ p ∈ cohenPoset κ :=
    union_mem_cohenPoset_of_compatible ((hc.2.2.2.1 s hsP p hp).mpr hspNe)
  have hsqU : s ∪ q ∈ cohenPoset κ :=
    union_mem_cohenPoset_of_compatible ((hc.2.2.2.1 s hsP q hq).mpr hsqNe)
  -- `s ∪ (p ∪ q)` is a function because `s ∪ p`, `s ∪ q`, and `p ∪ q` are functions!
  have hsFun : IsFunction s := (mem_cohenPoset_iff.mp hsP).1
  have hpqFun : IsFunction (p ∪ q) := (mem_cohenPoset_iff.mp hpqP).1
  have hspFun : IsFunction (s ∪ p) := (mem_cohenPoset_iff.mp hspU).1
  have hsqFun : IsFunction (s ∪ q) := (mem_cohenPoset_iff.mp hsqU).1
  have hAgree : s ↾ (domain s ∩ domain (p ∪ q)) = (p ∪ q) ↾ (domain s ∩ domain (p ∪ q)) := by
    ext w
    simp only [mem_restrict_iff]
    constructor
    · rintro ⟨hws, x, hxI, y, rfl⟩
      have hxpq : x ∈ domain (p ∪ q) := (mem_inter_iff.mp hxI).2
      refine ⟨?_, x, hxI, y, rfl⟩
      obtain ⟨y', hy'⟩ := mem_domain_iff.mp hxpq
      rcases mem_union_iff.mp hy' with hy'p | hy'q
      · have hEq : y = y' := IsFunction.unique (hf := hspFun)
          (mem_union_iff.mpr (Or.inl hws)) (mem_union_iff.mpr (Or.inr hy'p))
        exact mem_union_iff.mpr (Or.inl (hEq ▸ hy'p))
      · have hEq : y = y' := IsFunction.unique (hf := hsqFun)
          (mem_union_iff.mpr (Or.inl hws)) (mem_union_iff.mpr (Or.inr hy'q))
        exact mem_union_iff.mpr (Or.inr (hEq ▸ hy'q))
    · rintro ⟨hwpq, x, hxI, y, rfl⟩
      have hxs : x ∈ domain s := (mem_inter_iff.mp hxI).1
      refine ⟨?_, x, hxI, y, rfl⟩
      obtain ⟨y', hy'⟩ := mem_domain_iff.mp hxs
      rcases mem_union_iff.mp hwpq with hwp | hwq
      · have hEq : y = y' := IsFunction.unique (hf := hspFun)
          (mem_union_iff.mpr (Or.inr hwp)) (mem_union_iff.mpr (Or.inl hy'))
        exact hEq ▸ hy'
      · have hEq : y = y' := IsFunction.unique (hf := hsqFun)
          (mem_union_iff.mpr (Or.inr hwq)) (mem_union_iff.mpr (Or.inl hy'))
        exact hEq ▸ hy'
  have hAllFun : IsFunction (s ∪ (p ∪ q)) := isFunction_union_of_restrict_eq hsFun hpqFun hAgree
  have hAllP : s ∪ (p ∪ q) ∈ cohenPoset κ := union_mem_finitePartialFunctions hsP hpqP hAllFun
  have hCompAll : IsCompatibleIn (cohenPoset κ) (cohenOrder κ) s (p ∪ q) :=
    ⟨s ∪ (p ∪ q), hAllP,
      kpair_mem_cohenOrder_iff.mpr ⟨hAllP, hsP, subset_union_left s (p ∪ q)⟩,
      kpair_mem_cohenOrder_iff.mpr ⟨hAllP, hpqP, subset_union_right s (p ∪ q)⟩⟩
  have hMeetNe : M ‘ ⟨e ‘ s, e ‘ (p ∪ q)⟩ₖ ≠ z := (hc.2.2.2.1 s hsP (p ∪ q) hpqP).mp hCompAll
  have hMeetLe : ⟨M ‘ ⟨e ‘ s, e ‘ (p ∪ q)⟩ₖ, z⟩ₖ ∈ booleanOrder B M C z := by
    have h1 := hB.meet_mono hesB (hB.compl_mem hpqB) hpqB hpqB hsCompl (hB.order_refl hpqB)
    rwa [hB.meet_comm (hB.compl_mem hpqB) hpqB, hB.meet_compl hpqB] at h1
  exact hMeetNe (hB.order_antisymm (hB.meet_mem hesB hpqB) hB.zero_mem hMeetLe
    (hB.zero_le (hB.meet_mem hesB hpqB)))

/-- In `V^B` for any Boolean completion of `cohenPoset κ`, the canonical generic name
`Ġ = vbPosetGenericName e (cohenPoset κ) o` satisfies `cohenFilterWitnessForm` on
`![Ġ, κ̌, ω̌, 2̌]` with Boolean value `o` (pure `ZF`, choice-free). -/
theorem vb_cohenFilterWitness_eq_one
    {κ e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B J M C z o) :
    vbFormulaVal B J M C z o
        ![vbPosetGenericName e (cohenPoset κ) o, vbCheck o κ, vbCheck o (ω : V), vbCheck o (2 : V)]
        Empty.elim cohenFilterWitnessForm = o := by
  have hB := hc.1.1
  let P := cohenPoset κ
  let G := vbPosetGenericName e P o
  have hGV : InBooleanUniverse B G := vbPosetGenericName_inBooleanUniverse hc
  let e4 : Fin 4 → V := ![G, vbCheck o κ, vbCheck o (ω : V), vbCheck o (2 : V)]
  have he4 : ∀ i : Fin 4, InBooleanUniverse B (e4 i) := fun i ↦ by
    fin_cases i
    · exact hGV
    · exact vbCheck_inBooleanUniverse hB κ
    · exact vbCheck_inBooleanUniverse hB (ω : V)
    · exact vbCheck_inBooleanUniverse hB (2 : V)
  have hEmptyVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hEmptyCheck : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim :=
    funext fun a ↦ Empty.elim a
  -- Clause 1: `∀ p ∈ G, cohenPartialFunForm(p, κ, ω, 2)`
  have hC1 : vbFormulaVal B J M C z o e4 Empty.elim cohenCl1Form = o := by
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he4 hEmptyVB
      #0 (Rew.bind ![#0, #2, #3, #4] Empty.elim ▹ cohenPartialFunForm)
    have hValG : (#0 : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim = G := rfl
    rw [hValG] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t htDom
    obtain ⟨p, hpP, rfl⟩ := mem_domain_vbPosetGenericName_iff.mp htDom
    dsimp only
    rw [vbFormulaVal_rew_bind]
    have hVec : (fun i : Fin 4 ↦ (![#0, #2, #3, #4] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (vbCheck o p :> e4) Empty.elim) =
        (vbCheck o ∘ ![p, κ, (ω : V), (2 : V)]) := by
      funext i; fin_cases i <;> rfl
    rw [hVec, ← hEmptyCheck]
    have hpSat : V ⊧/![p, κ, (ω : V), (2 : V)] cohenPartialFunForm := by
      obtain ⟨hFun, _, hDom, hRan⟩ := mem_cohenPoset_iff.mp hpP
      exact (eval_cohenPartialFunForm_iff p κ (ω : V) (2 : V)).mpr ⟨hFun, hDom, hRan⟩
    have hOne := (cohenPartialFunForm_membershipBounded.eval_iff_vbFormulaVal_check_eq_one
      hc.1 ![p, κ, (ω : V), (2 : V)] Empty.elim).mp hpSat
    rw [hOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hGV htDom))]
    exact hB.order_refl hB.one_mem
  -- Clause 2: `∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, p ⊆ r ∧ q ⊆ r`
  have hC2 : vbFormulaVal B J M C z o e4 Empty.elim cohenCl2Form = o := by
    have hMeet1 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he4 hEmptyVB
      #0 (membershipBall #1
        (membershipBex #2 (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm)))
    have hValG : (#0 : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim = G := rfl
    rw [hValG] at hMeet1
    apply hB.eq_one_of_one_le hMeet1.1
    apply hMeet1.2.2 o hB.one_mem
    intro t₁ ht₁Dom
    obtain ⟨p, hpP, rfl⟩ := mem_domain_vbPosetGenericName_iff.mp ht₁Dom
    have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o p :> e4) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB p) he4 i
    have hMeet2 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he5 hEmptyVB
      #1 (membershipBex #2 (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm))
    have hValG5 :
        (#1 : Semiterm ℒₛₑₜ Empty 5).val (M := V) (vbCheck o p :> e4) Empty.elim = G := rfl
    rw [hValG5] at hMeet2
    dsimp only
    rw [vbPosetGenericName_apply hc hpP]
    -- Prove `e ‘ p ≤_B ⋀_{q ∈ dom G} (c(e ‘ q) ∨ ⟦∃ r ∈ G, p ⊆ r ∧ q ⊆ r⟧)`
    have hLe : ⟨e ‘ p, vbFormulaVal B J M C z o (vbCheck o p :> e4) Empty.elim
        (membershipBall #1 (membershipBex #2
          (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm)))⟩ₖ ∈ booleanOrder B M C z := by
      apply hMeet2.2.2 (e ‘ p) (hc.mem_carrier hpP)
      intro t₂ ht₂Dom
      obtain ⟨q, hqP, rfl⟩ := mem_domain_vbPosetGenericName_iff.mp ht₂Dom
      have he6 : ∀ i : Fin 6, InBooleanUniverse B ((vbCheck o q :> vbCheck o p :> e4) i) :=
        fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB q) he5 i
      have hJoinR := vbFormulaVal_membershipBex_isFamilyJoin hc.1 (ε := Empty.elim) he6 hEmptyVB
        #2 (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm)
      have hValG6 : (#2 : Semiterm ℒₛₑₜ Empty 6).val (M := V)
          (vbCheck o q :> vbCheck o p :> e4) Empty.elim = G := rfl
      rw [hValG6] at hJoinR
      dsimp only
      rw [vbPosetGenericName_apply hc hqP]
      apply (hB.meet_le_iff_le_compl_join_right (hc.mem_carrier hpP) (hc.mem_carrier hqP)
        hJoinR.1).mp
      by_cases hMeetZ : M ‘ ⟨e ‘ p, e ‘ q⟩ₖ = z
      · rw [hMeetZ]
        exact hB.zero_le hJoinR.1
      · obtain ⟨hpqP, hMeetLe⟩ := hc.cohen_meet_le_union hpP hqP hMeetZ
        have hrDom : vbCheck o (p ∪ q) ∈ domain G :=
          mem_domain_vbPosetGenericName_iff.mpr ⟨p ∪ q, hpqP, rfl⟩
        have hStep := hJoinR.2.1 (vbCheck o (p ∪ q)) hrDom
        dsimp only at hStep
        rw [vbPosetGenericName_apply hc hpqP, vbFormulaVal_rew_bind] at hStep
        have hVec : (fun i : Fin 3 ↦ (![#0, #1, #2] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
            (vbCheck o (p ∪ q) :> vbCheck o q :> vbCheck o p :> e4) Empty.elim) =
            (vbCheck o ∘ ![p ∪ q, q, p]) := by
          funext i; fin_cases i <;> rfl
        rw [hVec, ← hEmptyCheck] at hStep
        have hSubSat : V ⊧/![p ∪ q, q, p] cohenSubBothForm :=
          (eval_cohenSubBothForm_iff (p ∪ q) q p).mpr
            ⟨subset_union_left p q, subset_union_right p q⟩
        have hSubOne := (cohenSubBothForm_membershipBounded.eval_iff_vbFormulaVal_check_eq_one
          hc.1 ![p ∪ q, q, p] Empty.elim).mp hSubSat
        rw [hSubOne, hB.meet_one (hc.mem_carrier hpqP)] at hStep
        exact hB.order_trans (hB.meet_mem (hc.mem_carrier hpP) (hc.mem_carrier hqP))
          (hc.mem_carrier hpqP) hJoinR.1 hMeetLe hStep
    have hOneEq : J ‘ ⟨C ‘ (e ‘ p), vbFormulaVal B J M C z o (vbCheck o p :> e4) Empty.elim
        (membershipBall #1 (membershipBex #2
          (Rew.bind ![#0, #1, #2] Empty.elim ▹ cohenSubBothForm)))⟩ₖ = o := by
      have hM := hB.join_mono (hB.compl_mem (hc.mem_carrier hpP))
        (hB.compl_mem (hc.mem_carrier hpP)) (hc.mem_carrier hpP) hMeet2.1
        (hB.order_refl (hB.compl_mem (hc.mem_carrier hpP))) hLe
      rw [hB.join_comm (hB.compl_mem (hc.mem_carrier hpP)) (hc.mem_carrier hpP),
        hB.join_compl (hc.mem_carrier hpP)] at hM
      exact hB.eq_one_of_one_le (hB.join_mem (hB.compl_mem (hc.mem_carrier hpP)) hMeet2.1) hM
    rw [hOneEq]
    exact hB.order_refl hB.one_mem
  -- Clause 3: `∀ α ∈ κ, ∀ k ∈ ω, ∃ p ∈ G, ∃ v ∈ 2, ⟨⟨α, k⟩ₖ, v⟩ₖ ∈ p`
  have hC3 : vbFormulaVal B J M C z o e4 Empty.elim cohenCl3Form = o := by
    have hMeet1 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he4 hEmptyVB
      #1 (membershipBall #3
        (membershipBex #2 (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm)))
    have hValκ : (#1 : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim = vbCheck o κ := rfl
    rw [hValκ] at hMeet1
    apply hB.eq_one_of_one_le hMeet1.1
    apply hMeet1.2.2 o hB.one_mem
    intro tα htαDom
    obtain ⟨α, hα, rfl⟩ := mem_domain_vbCheck_iff.mp htαDom
    have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o α :> e4) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB α) he4 i
    have hMeet2 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he5 hEmptyVB
      #3 (membershipBex #2 (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm))
    have hValω : (#3 : Semiterm ℒₛₑₜ Empty 5).val (M := V) (vbCheck o α :> e4) Empty.elim =
        vbCheck o (ω : V) := rfl
    rw [hValω] at hMeet2
    have hInner1 : vbFormulaVal B J M C z o (vbCheck o α :> e4) Empty.elim
        (membershipBall #3 (membershipBex #2
          (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm))) = o := by
      apply hB.eq_one_of_one_le hMeet2.1
      apply hMeet2.2.2 o hB.one_mem
      intro tk htkDom
      obtain ⟨k, hk, rfl⟩ := mem_domain_vbCheck_iff.mp htkDom
      have he6 : ∀ i : Fin 6, InBooleanUniverse B ((vbCheck o k :> vbCheck o α :> e4) i) :=
        fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB k) he5 i
      have hJoinP := vbFormulaVal_membershipBex_isFamilyJoin hc.1 (ε := Empty.elim) he6 hEmptyVB
        #2 (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm)
      have hValG6 : (#2 : Semiterm ℒₛₑₜ Empty 6).val (M := V)
          (vbCheck o k :> vbCheck o α :> e4) Empty.elim = G := rfl
      rw [hValG6] at hJoinP
      have hExsOne : vbFormulaVal B J M C z o (vbCheck o k :> vbCheck o α :> e4) Empty.elim
          (membershipBex #2 (Rew.bind ![#0, #2, #1, #6] Empty.elim ▹ cohenHasDomForm)) = o := by
        apply hc.eq_one_of_dense_le hJoinP.1
        intro q hqP
        obtain ⟨p, hpDense, hpq⟩ := (cohenDomDense_isDense hα hk).2 q hqP
        obtain ⟨hpP, hαkDom⟩ := mem_cohenDomDense_iff.mp hpDense
        refine ⟨p, hpP, hpq, ?_⟩
        have hpDomG : vbCheck o p ∈ domain G :=
          mem_domain_vbPosetGenericName_iff.mpr ⟨p, hpP, rfl⟩
        have hStep := hJoinP.2.1 (vbCheck o p) hpDomG
        dsimp only at hStep
        rw [vbPosetGenericName_apply hc hpP, vbFormulaVal_rew_bind] at hStep
        have hVec : (fun i : Fin 4 ↦ (![#0, #2, #1, #6] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
            (vbCheck o p :> vbCheck o k :> vbCheck o α :> e4) Empty.elim) =
            (vbCheck o ∘ ![p, α, k, (2 : V)]) := by
          funext i; fin_cases i <;> rfl
        rw [hVec, ← hEmptyCheck] at hStep
        obtain ⟨_, _, _, hRanP⟩ := mem_cohenPoset_iff.mp hpP
        obtain ⟨v, hvMem⟩ := mem_domain_iff.mp hαkDom
        have hHasDomV : V ⊧/![p, α, k, (2 : V)] cohenHasDomForm :=
          (eval_cohenHasDomForm_iff p α k (2 : V)).mpr
            ⟨v, hRanP v (mem_range_of_kpair_mem hvMem), hvMem⟩
        have hOne := (cohenHasDomForm_membershipBounded.eval_iff_vbFormulaVal_check_eq_one
          hc.1 ![p, α, k, (2 : V)] Empty.elim).mp hHasDomV
        rw [hOne, hB.meet_one (hc.mem_carrier hpP)] at hStep
        exact hStep
      dsimp only
      rw [hExsOne,
        hB.join_one (hB.compl_mem (vbVal_mem_carrier (vbCheck_inBooleanUniverse hB _) htkDom))]
      exact hB.order_refl hB.one_mem
    dsimp only
    rw [hInner1,
      hB.join_one (hB.compl_mem (vbVal_mem_carrier (vbCheck_inBooleanUniverse hB _) htαDom))]
    exact hB.order_refl hB.one_mem
  -- Clause 4: `∀ α ∈ κ, ∀ β ∈ κ, α = β ∨ ∃ p ∈ G, cohenSplitsPairForm(p, α, β, ω, 2)`
  have hC4 : vbFormulaVal B J M C z o e4 Empty.elim cohenCl4Form = o := by
    have hMeet1 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he4 hEmptyVB
      #1 (membershipBall #2 (Semiformula.rel Language.Eq.eq ![#1, #0] ⋎
        membershipBex #2 (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm)))
    have hValκ : (#1 : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim = vbCheck o κ := rfl
    rw [hValκ] at hMeet1
    apply hB.eq_one_of_one_le hMeet1.1
    apply hMeet1.2.2 o hB.one_mem
    intro tα htαDom
    obtain ⟨α, hα, rfl⟩ := mem_domain_vbCheck_iff.mp htαDom
    have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o α :> e4) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB α) he4 i
    have hMeet2 := vbFormulaVal_membershipBall_isFamilyMeet hc.1 (ε := Empty.elim) he5 hEmptyVB
      #2 (Semiformula.rel Language.Eq.eq ![#1, #0] ⋎
        membershipBex #2 (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm))
    have hValκ5 : (#2 : Semiterm ℒₛₑₜ Empty 5).val (M := V) (vbCheck o α :> e4) Empty.elim =
        vbCheck o κ := rfl
    rw [hValκ5] at hMeet2
    have hInner1 : vbFormulaVal B J M C z o (vbCheck o α :> e4) Empty.elim
        (membershipBall #2 (Semiformula.rel Language.Eq.eq ![#1, #0] ⋎
          membershipBex #2
            (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm))) = o := by
      apply hB.eq_one_of_one_le hMeet2.1
      apply hMeet2.2.2 o hB.one_mem
      intro tβ htβDom
      obtain ⟨β, hβ, rfl⟩ := mem_domain_vbCheck_iff.mp htβDom
      have he6 : ∀ i : Fin 6, InBooleanUniverse B ((vbCheck o β :> vbCheck o α :> e4) i) :=
        fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB β) he5 i
      have hDisjOne : vbFormulaVal B J M C z o (vbCheck o β :> vbCheck o α :> e4) Empty.elim
          (Semiformula.rel Language.Eq.eq ![#1, #0] ⋎
            membershipBex #2
              (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm)) = o := by
        rw [vbFormulaVal_or]
        have hEqVal : vbFormulaVal B J M C z o (vbCheck o β :> vbCheck o α :> e4) Empty.elim
            (Semiformula.rel Language.Eq.eq ![#1, #0]) =
              vbEqVal B J M C z (vbCheck o α) (vbCheck o β) :=
          rfl
        have hJoinP := vbFormulaVal_membershipBex_isFamilyJoin hc.1 (ε := Empty.elim) he6 hEmptyVB
          #2 (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm)
        have hValG6 : (#2 : Semiterm ℒₛₑₜ Empty 6).val (M := V)
            (vbCheck o β :> vbCheck o α :> e4) Empty.elim = G := rfl
        rw [hValG6] at hJoinP
        by_cases hαβ : α = β
        · rw [hEqVal, vbEqVal_vbCheck_of_eq hc.1 hαβ,
            hB.join_comm hB.one_mem hJoinP.1, hB.join_one hJoinP.1]
        · have hExsOne : vbFormulaVal B J M C z o (vbCheck o β :> vbCheck o α :> e4) Empty.elim
              (membershipBex #2
                (Rew.bind ![#0, #2, #1, #5, #6] Empty.elim ▹ cohenSplitsPairForm)) = o := by
            apply hc.eq_one_of_dense_le hJoinP.1
            intro q hqP
            obtain ⟨p, hpDense, hpq⟩ := (cohenDiffDense_isDense hα hβ hαβ).2 q hqP
            obtain ⟨hpP, k, hkω, hαkDom, hβkDom, hNeVal⟩ := mem_cohenDiffDense_iff.mp hpDense
            refine ⟨p, hpP, hpq, ?_⟩
            have hpDomG : vbCheck o p ∈ domain G :=
              mem_domain_vbPosetGenericName_iff.mpr ⟨p, hpP, rfl⟩
            have hStep := hJoinP.2.1 (vbCheck o p) hpDomG
            dsimp only at hStep
            rw [vbPosetGenericName_apply hc hpP, vbFormulaVal_rew_bind] at hStep
            have hVec :
                (fun i : Fin 5 ↦
                  (![#0, #2, #1, #5, #6] i : Semiterm ℒₛₑₜ Empty 7).val (M := V)
                (vbCheck o p :> vbCheck o β :> vbCheck o α :> e4) Empty.elim) =
                (vbCheck o ∘ ![p, α, β, (ω : V), (2 : V)]) := by
              funext i; fin_cases i <;> rfl
            rw [hVec, ← hEmptyCheck] at hStep
            obtain ⟨hpFun, _, _, hRanP⟩ := mem_cohenPoset_iff.mp hpP
            obtain ⟨v₁, hv₁Mem⟩ := mem_domain_iff.mp hαkDom
            obtain ⟨v₂, hv₂Mem⟩ := mem_domain_iff.mp hβkDom
            have hv₁Eq : p ‘ ⟨α, k⟩ₖ = v₁ := value_eq_of_kpair_mem hpFun.mem_function hv₁Mem
            have hv₂Eq : p ‘ ⟨β, k⟩ₖ = v₂ := value_eq_of_kpair_mem hpFun.mem_function hv₂Mem
            have hSplitV : V ⊧/![p, α, β, (ω : V), (2 : V)] cohenSplitsPairForm :=
              (eval_cohenSplitsPairForm_iff p α β (ω : V) (2 : V)).mpr
                ⟨k, hkω, v₁, hRanP v₁ (mem_range_of_kpair_mem hv₁Mem),
                  v₂, hRanP v₂ (mem_range_of_kpair_mem hv₂Mem),
                  hv₁Eq ▸ hv₂Eq ▸ hNeVal, hv₁Mem, hv₂Mem⟩
            have hOne := (cohenSplitsPairForm_membershipBounded.eval_iff_vbFormulaVal_check_eq_one
              hc.1 ![p, α, β, (ω : V), (2 : V)] Empty.elim).mp hSplitV
            rw [hOne, hB.meet_one (hc.mem_carrier hpP)] at hStep
            exact hStep
          rw [hExsOne, hB.join_one (vbFormulaVal_mem hc.1 (ε := Empty.elim) he6 hEmptyVB _)]
      dsimp only
      rw [hDisjOne,
        hB.join_one (hB.compl_mem (vbVal_mem_carrier (vbCheck_inBooleanUniverse hB _) htβDom))]
      exact hB.order_refl hB.one_mem
    dsimp only
    rw [hInner1,
      hB.join_one (hB.compl_mem (vbVal_mem_carrier (vbCheck_inBooleanUniverse hB _) htαDom))]
    exact hB.order_refl hB.one_mem
  change M ‘ ⟨vbFormulaVal B J M C z o e4 Empty.elim cohenCl1Form,
    M ‘ ⟨vbFormulaVal B J M C z o e4 Empty.elim cohenCl2Form,
      M ‘ ⟨vbFormulaVal B J M C z o e4 Empty.elim cohenCl3Form,
        vbFormulaVal B J M C z o e4 Empty.elim cohenCl4Form⟩ₖ⟩ₖ⟩ₖ = o
  rw [hC1, hC2, hC3, hC4, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

/-- **Main Cohen forcing theorem in `V^B` (pure `ZF`)**:
for any set `κ` and any complete Boolean completion of `cohenPoset κ`,
`⟦κ̌ ≤# 2 ^ ω⟧^{V^B} = o`. -/
theorem vb_cohen_cardLE_two_pow_omega
    {κ e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B J M C z o) :
    vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim cardLETwoPowOmegaForm = o := by
  have hB := hc.1.1
  let G := vbPosetGenericName e (cohenPoset κ) o
  let e4 : Fin 4 → V := ![G, vbCheck o κ, vbCheck o (ω : V), vbCheck o (2 : V)]
  have he4 : ∀ i : Fin 4, InBooleanUniverse B (e4 i) := fun i ↦ by
    fin_cases i
    · exact vbPosetGenericName_inBooleanUniverse hc
    · exact vbCheck_inBooleanUniverse hB κ
    · exact vbCheck_inBooleanUniverse hB (ω : V)
    · exact vbCheck_inBooleanUniverse hB (2 : V)
  let φ : Semisentence ℒₛₑₜ 4 :=
    cohenFilterWitnessForm ⋏
    (Rew.bind ![#2] Empty.elim ▹ boundedIsOmega) ⋏
    (Rew.bind ![#3] Empty.elim ▹ boundedNumeral 2)
  let ψ : Semisentence ℒₛₑₜ 4 := Rew.bind ![#1] Empty.elim ▹ cardLETwoPowOmegaForm
  have hLe := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1) (φ := φ) (ψ := ψ)
    (fun N _ _ _ ↦ by
      rw [models_allClosure_imp_iff_eval]
      intro v hAnt
      have hvEq : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
      rw [hvEq] at hAnt ⊢
      generalize v 0 = GN, v 1 = κN, v 2 = wN, v 3 = tN at hAnt ⊢
      simp only [φ, ψ, LogicalConnective.HomClass.map_and, eval_rew_bind₁,
        Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one,
        eval_boundedIsOmega_iff, eval_boundedNumeral_iff, natCast_two_eq,
        eval_cardLETwoPowOmegaForm_iff] at hAnt ⊢
      rcases hAnt with ⟨hWit, rfl, rfl⟩
      exact cardLE_two_pow_omega_of_eval_cohenFilterWitness hWit) he4
  have hφOne : vbFormulaVal B J M C z o e4 Empty.elim φ = o := by
    have h2 : vbFormulaVal B J M C z o ![vbCheck o (2 : V)] Empty.elim (boundedNumeral 2) = o := by
      have hTwo := (boundedNumeral_membershipBounded 2).eval_iff_vbFormulaVal_check_eq_one
        hc.1 ![(2 : V)] Empty.elim
      have h1 : (vbCheck o ∘ ![(2 : V)]) = ![vbCheck o (2 : V)] := by funext i; fin_cases i; rfl
      have hE : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := funext fun a ↦ Empty.elim a
      rw [h1, hE] at hTwo
      exact hTwo.mp ((eval_boundedNumeral_iff 2 ![(2 : V)]).mpr rfl)
    have hω : vbFormulaVal B J M C z o e4 Empty.elim
        (Rew.bind ![#2] Empty.elim ▹ boundedIsOmega) = o := by
      rw [vbFormulaVal_rew_bind]
      have hVec : (fun i : Fin 1 ↦ (![#2] i : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim) =
          ![vbCheck o (ω : V)] := by funext i; fin_cases i; rfl
      rw [hVec]
      exact vb_boundedIsOmega_check hc.1
    have hTwoB : vbFormulaVal B J M C z o e4 Empty.elim
        (Rew.bind ![#3] Empty.elim ▹ boundedNumeral 2) = o := by
      rw [vbFormulaVal_rew_bind]
      have hVec : (fun i : Fin 1 ↦ (![#3] i : Semiterm ℒₛₑₜ Empty 4).val (M := V) e4 Empty.elim) =
          ![vbCheck o (2 : V)] := by funext i; fin_cases i; rfl
      rw [hVec]
      exact h2
    change M ‘ ⟨vbFormulaVal B J M C z o e4 Empty.elim cohenFilterWitnessForm,
      M ‘ ⟨vbFormulaVal B J M C z o e4 Empty.elim (Rew.bind ![#2] Empty.elim ▹ boundedIsOmega),
        vbFormulaVal B J M C z o e4 Empty.elim
          (Rew.bind ![#3] Empty.elim ▹ boundedNumeral 2)⟩ₖ⟩ₖ = o
    rw [vb_cohenFilterWitness_eq_one hc, hω, hTwoB,
      hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]
  have hψEq : vbFormulaVal B J M C z o e4 Empty.elim ψ =
      vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim cardLETwoPowOmegaForm := by
    rw [vbFormulaVal_rew_bind]
    congr 1; funext i; fin_cases i; rfl
  rw [hφOne, hψEq] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o κ])
      (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB κ) (fun a ↦ Empty.elim a) _) hLe

/-- Power-set variant in `V^B` (pure `ZF`): `⟦κ̌ ≤# ℘ ω⟧^{V^B} = o`. -/
theorem vb_cohen_cardLE_power_omega
    {κ e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B J M C z o) :
    vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim cardLEPowerOmegaForm = o := by
  have hB := hc.1.1
  have hLe := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := cardLETwoPowOmegaForm) (ψ := cardLEPowerOmegaForm)
    (fun N _ _ _ ↦ by
      rw [models_allClosure_imp_iff_eval]
      intro v hAnt
      have hvEq : v = ![v 0] := by funext i; fin_cases i; rfl
      rw [hvEq] at hAnt ⊢
      exact (eval_cardLEPowerOmegaForm_iff (v 0)).mpr
        (((eval_cardLETwoPowOmegaForm_iff (v 0)).mp hAnt).trans (two_pow_cardEQ_power (ω : N)).le))
    (e := ![vbCheck o κ]) (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB κ)
  rw [vb_cohen_cardLE_two_pow_omega hc] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o κ])
      (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB κ) (fun a ↦ Empty.elim a) _) hLe

end VBCohen

/-! ### Part 4: Cohen Generic Extension `M[G]` Theorems -/

section CohenGenericExtension
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem genericExtension_eval_check_of_vb_eq_one
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (a : Fin n → M)
    (hOne : vbFormulaVal B j m c z o (fun i ↦ vbCheck o (a i)) Empty.elim φ = o) :
    (PosetGenericExtension M e B m c z G) ⊧/(fun i ↦
      ⟨(a i).val, subset_posetGenericExtension hM hc hGen (a i).property⟩) φ := by
  have hB := hc.1.1
  let eᵥ : Fin n → M := fun i ↦ vbCheck o (a i)
  let ε0 : Empty → M := Empty.elim
  have heᵥ : ∀ i, InBooleanUniverse B (eᵥ i) := fun i ↦ vbCheck_inBooleanUniverse hB (a i)
  have hε0 : ∀ x, InBooleanUniverse B (ε0 x) := fun x ↦ Empty.elim x
  have hTruth := eval_posetGenericExtension_iff hM hc hGen φ eᵥ ε0 heᵥ hε0
  have hValEq : (fun i ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (eᵥ i).val,
      vbPosetVal_mem_posetGenericExtension (heᵥ i)⟩ : PosetGenericExtension M e B m c z G)) =
      (fun i ↦ ⟨(a i).val, subset_posetGenericExtension hM hc hGen (a i).property⟩) := by
    funext i
    apply Subtype.ext
    change vbPosetVal e.val B.val m.val c.val z.val G (vbCheck o (a i)).val = (a i).val
    rw [vbPosetVal_eq_vbVal]
    exact vbVal_check hM (hGen.generatedFilter_isFilter hM hc).one_mem (a i)
  have hEmptyEq : (fun x : Empty ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (ε0 x).val,
      vbPosetVal_mem_posetGenericExtension (hε0 x)⟩ : PosetGenericExtension M e B m c z G)) =
      Empty.elim := funext fun x ↦ Empty.elim x
  rw [hValEq, hEmptyEq] at hTruth
  apply hTruth.mpr
  obtain ⟨p, hpG⟩ := hGen.1.2.1
  have hpP : p ∈ P.val := hGen.1.1 p hpG
  let pM : M := ⟨p, hM P.val P.property p hpP⟩
  refine ⟨pM, hpG, hpP, ?_⟩
  rw [hOne]
  exact hB.le_one (hc.mem_carrier hpP)

/-- In any Cohen generic extension `M[G]` of a transitive model `M ⊧ ZF` by `cohenPoset κ`,
`κ ≤# (2 ^ ω)^{M[G]}` (choice-free). -/
theorem cohenGenericExtension_cardLE_two_pow_omega
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {κ e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset κ) (cohenOrder κ)) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
      posetGenericExtension_models_ZF hM hc hGen
    (⟨κ.val, subset_posetGenericExtension hM hc hGen κ.property⟩ :
        PosetGenericExtension M e B m c z G) ≤#
      (2 : PosetGenericExtension M e B m c z G) ^ (ω : PosetGenericExtension M e B m c z G) := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    posetGenericExtension_models_ZF hM hc hGen
  have hEv := genericExtension_eval_check_of_vb_eq_one hM hc hGen cardLETwoPowOmegaForm ![κ]
    (by
      have h1 : (fun i : Fin 1 ↦ vbCheck o (![κ] i)) = ![vbCheck o κ] := by
        funext i; fin_cases i; rfl
      rw [h1]
      exact vb_cohen_cardLE_two_pow_omega hc)
  have h1 : (fun i : Fin 1 ↦ (⟨(![κ] i).val,
      subset_posetGenericExtension hM hc hGen (![κ] i).property⟩ :
      PosetGenericExtension M e B m c z G)) =
      ![⟨κ.val, subset_posetGenericExtension hM hc hGen κ.property⟩] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_cardLETwoPowOmegaForm_iff _).mp hEv

/-- In any Cohen generic extension `M[G]` of `M ⊧ ZFC`, all cardinals of `M` are preserved. -/
theorem cohenGenericExtension_isCardinal
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {κ μ e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset κ) (cohenOrder κ))
    (hμ : IsCardinal μ) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
      posetGenericExtension_models_Z hM hc hGen
    IsCardinal (⟨μ.val, subset_posetGenericExtension hM hc hGen μ.property⟩ :
      PosetGenericExtension M e B m c z G) :=
  posetGenericExtension_isCardinal_of_ccc hM hAC (cohenOrder_isPartialOrderOn κ)
    (cohenPoset_isPosetCCC hAC κ) hc hGen hμ

/-- In any Cohen generic extension `M[G]` of `M ⊧ ZFC`, all `ℵ_α` values are preserved. -/
theorem cohenGenericExtension_aleph
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {κ α e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset κ) (cohenOrder κ))
    (hα : IsOrdinal α) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
      posetGenericExtension_models_ZF hM hc hGen
    aleph (⟨α.val, subset_posetGenericExtension hM hc hGen α.property⟩ :
        PosetGenericExtension M e B m c z G) =
      ⟨(aleph α).val, subset_posetGenericExtension hM hc hGen (aleph α).property⟩ :=
  posetGenericExtension_aleph_of_ccc hM hAC (cohenOrder_isPartialOrderOn κ)
    (cohenPoset_isPosetCCC hAC κ) hc hGen hα

end CohenGenericExtension

/-! ### Part 5: `VBQuotient` (`V^B / U`) Transfer & Ground-Model-to-ZFC-Model Theorem -/

section VBQuotientCohen
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In `V^B / U`, the check image of `ω` is the quotient's `ω`. -/
theorem vbQuotient_omega_eq {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    have : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hComp hAC hU
    vbQuotCheck hComp hU.1 (ω : V) = (ω : VBQuotient hComp hU.1) := by
  have : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hComp hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hComp hAC hU (a := ![(ω : V)])
    (φ := boundedIsOmega) (by
      have h1 : (fun i : Fin 1 ↦ vbCheck o (![(ω : V)] i)) = ![vbCheck o (ω : V)] := by
        funext i; fin_cases i; rfl
      rw [h1]
      exact vb_boundedIsOmega_check hComp)
  have h1 : (fun i : Fin 1 ↦ vbQuotCheck hComp hU.1 (![(ω : V)] i)) =
      ![vbQuotCheck hComp hU.1 (ω : V)] := by funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_boundedIsOmega_iff _).mp hEv

/-- In `V^B / U`, the check image of every finite numeral `(k : V)` is
`(k : VBQuotient hComp hU.1)`. -/
theorem vbQuotient_numeral_eq {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) (k : ℕ) :
    have : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hComp hAC hU
    vbQuotCheck hComp hU.1 (k : V) = (k : VBQuotient hComp hU.1) := by
  have : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hComp hAC hU
  have hEv := (eval_vbQuotient_membershipBounded_check_iff hComp hAC hU
    (boundedNumeral_membershipBounded k) ![(k : V)]).mpr
    ((eval_boundedNumeral_iff k ![(k : V)]).mpr rfl)
  have h1 : (fun i : Fin 1 ↦ vbQuotCheck hComp hU.1 (![(k : V)] i)) =
      ![vbQuotCheck hComp hU.1 (k : V)] := by funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_boundedNumeral_iff k _).mp hEv

/-- In `V^B / U` for a c.c.c. poset, every cardinal of `V` remains a cardinal. -/
theorem vbQuotient_isCardinal_of_ccc (hAC : HasChoice V)
    {e P R B j m c z o U κ : V}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o) (hκ : IsCardinal κ) :
    have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
    IsCardinal (vbQuotCheck hc.1 hU.1 κ) := by
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hc.1 hAC hU (a := ![κ]) (φ := isCardinalForm) (by
    have h1 : (fun i : Fin 1 ↦ vbCheck o (![κ] i)) = ![vbCheck o κ] := by funext i; fin_cases i; rfl
    rw [h1]
    exact vb_isCardinal_check_of_ccc hAC hPO hCCC hc hκ)
  have h1 : (fun i : Fin 1 ↦ vbQuotCheck hc.1 hU.1 (![κ] i)) = ![vbQuotCheck hc.1 hU.1 κ] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_isCardinalForm_iff _).mp hEv

/-- In `V^B / U` for a c.c.c. poset, every uncountable regular cardinal of `V` remains regular. -/
theorem vbQuotient_isRegular_of_ccc (hAC : HasChoice V)
    {e P R B j m c z o U lam : V}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    (hCard : IsCardinal lam) (hωLam : (ω : V) ∈ lam) (hReg : IsRegular lam) :
    have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
    IsRegular (vbQuotCheck hc.1 hU.1 lam) := by
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hc.1 hAC hU (a := ![lam]) (φ := isRegularForm) (by
    have h1 : (fun i : Fin 1 ↦ vbCheck o (![lam] i)) = ![vbCheck o lam] := by
      funext i; fin_cases i; rfl
    rw [h1]
    exact vb_isRegular_check_of_ccc hAC hPO hCCC hc hCard hωLam hReg)
  have h1 : (fun i : Fin 1 ↦ vbQuotCheck hc.1 hU.1 (![lam] i)) = ![vbQuotCheck hc.1 hU.1 lam] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_isRegularForm_iff _).mp hEv

/-- In `V^B / U` for a c.c.c. poset, cofinalities of all limit ordinals of `V` are preserved. -/
theorem vbQuotient_cofinality_of_ccc (hAC : HasChoice V)
    {e P R B j m c z o U α : V}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o) (hα : IsLimitOrdinal α) :
    have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
    cofinality (vbQuotCheck hc.1 hU.1 α) = vbQuotCheck hc.1 hU.1 (cofinality α) := by
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 := vbQuotient_models_Z hc.1 hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hc.1 hAC hU (a := ![cofinality α, α])
    (φ := cofinalityEqForm) (by
      have h1 : (fun i : Fin 2 ↦ vbCheck o (![cofinality α, α] i)) =
          ![vbCheck o (cofinality α), vbCheck o α] := by funext i; fin_cases i <;> rfl
      rw [h1]
      exact vb_cofinality_check_of_ccc hAC hPO hCCC hc hα)
  have h1 : (fun i : Fin 2 ↦ vbQuotCheck hc.1 hU.1 (![cofinality α, α] i)) =
      ![vbQuotCheck hc.1 hU.1 (cofinality α), vbQuotCheck hc.1 hU.1 α] := by
    funext i; fin_cases i <;> rfl
  rw [h1] at hEv
  exact ((eval_cofinalityEqForm_iff _ _).mp hEv).symm

/-- In `V^B / U` for a c.c.c. poset, all `ℵ_α` values are preserved. -/
theorem vbQuotient_aleph_of_ccc (hAC : HasChoice V)
    {e P R B j m c z o U α : V}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o) (hα : IsOrdinal α) :
    have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
    aleph (vbQuotCheck hc.1 hU.1 α) = vbQuotCheck hc.1 hU.1 (aleph α) := by
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hc.1 hAC hU (a := ![α, aleph α])
    (φ := alephEqForm) (by
      have h1 : (fun i : Fin 2 ↦ vbCheck o (![α, aleph α] i)) =
          ![vbCheck o α, vbCheck o (aleph α)] := by funext i; fin_cases i <;> rfl
      rw [h1]
      exact vb_aleph_check_of_ccc hAC hPO hCCC hc hα)
  have h1 : (fun i : Fin 2 ↦ vbQuotCheck hc.1 hU.1 (![α, aleph α] i)) =
      ![vbQuotCheck hc.1 hU.1 α, vbQuotCheck hc.1 hU.1 (aleph α)] := by
    funext i; fin_cases i <;> rfl
  rw [h1] at hEv
  exact ((eval_alephEqForm_iff _ _).mp hEv).2.symm

/-- In `V^B / U` for Cohen forcing `cohenPoset κ`, `vbQuotCheck κ ≤# 2 ^ ω`. -/
theorem vbQuotient_cohen_cardLE_two_pow_omega (hAC : HasChoice V)
    {κ e B j m c z o U : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
    vbQuotCheck hc.1 hU.1 κ ≤# (2 : VBQuotient hc.1 hU.1) ^ (ω : VBQuotient hc.1 hU.1) := by
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
  have hEv := vbQuotient_eval_check_of_vb_eq_one hc.1 hAC hU (a := ![κ])
    (φ := cardLETwoPowOmegaForm) (by
      have h1 : (fun i : Fin 1 ↦ vbCheck o (![κ] i)) = ![vbCheck o κ] := by
        funext i; fin_cases i; rfl
      rw [h1]
      exact vb_cohen_cardLE_two_pow_omega hc)
  have h1 : (fun i : Fin 1 ↦ vbQuotCheck hc.1 hU.1 (![κ] i)) = ![vbQuotCheck hc.1 hU.1 κ] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_cardLETwoPowOmegaForm_iff _).mp hEv

/-- **Unconditional Ground-Model-to-Model Cohen Forcing Theorem**:
given ANY model `V` of `ZFC` and ANY set `κ : V`, without assuming the existence of any generic
filter, there exist a complete Boolean completion `(e, B, j, m, c, z, o)` of `cohenPoset κ` and an
ultrafilter `U` on `B` such that the first-order structure `W := VBQuotient hc.1 hU.1` satisfies
`ZFC`, `vbQuotCheck κ ≤# 2 ^ ω`, and preserves all cardinals, regular cardinals, cofinalities,
and `ℵ_α` values from `V`. -/
theorem exists_cohenModel_continuum_ge (hAC : HasChoice V) (κ : V) :
    ∃ (B j m c z o e : V)
      (hc : IsPosetBooleanCompletion e (cohenPoset κ) (cohenOrder κ) B j m c z o)
      (U : V) (hU : IsBooleanUltrafilterOn U B j m c z o),
      let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
      (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧
      vbQuotCheck hc.1 hU.1 κ ≤# (2 : VBQuotient hc.1 hU.1) ^ (ω : VBQuotient hc.1 hU.1) ∧
      (∀ μ : V, IsCardinal μ → IsCardinal (vbQuotCheck hc.1 hU.1 μ)) ∧
      (∀ α : V, IsLimitOrdinal α →
        cofinality (vbQuotCheck hc.1 hU.1 α) = vbQuotCheck hc.1 hU.1 (cofinality α)) ∧
      (∀ α : V, IsOrdinal α →
        aleph (vbQuotCheck hc.1 hU.1 α) = vbQuotCheck hc.1 hU.1 (aleph α)) := by
  obtain ⟨B, j, m, c, z, o, e, hc⟩ :=
    (cohenOrder_isPartialOrderOn κ).exists_posetBooleanCompletion (cohenPoset_isNonempty κ)
  obtain ⟨U, hU⟩ := exists_vbUltrafilter hc.1.1 hAC
  have hPO := cohenOrder_isPartialOrderOn κ
  have hCCC := cohenPoset_isPosetCCC hAC κ
  exact ⟨B, j, m, c, z, o, e, hc, U, hU,
    vbQuotient_models_ZFC hc.1 hAC hU,
    vbQuotient_cohen_cardLE_two_pow_omega hAC hc hU,
    fun μ hμ ↦ vbQuotient_isCardinal_of_ccc hAC hPO hCCC hc hU hμ,
    fun α hα ↦ vbQuotient_cofinality_of_ccc hAC hPO hCCC hc hU hα,
    fun α hα ↦ vbQuotient_aleph_of_ccc hAC hPO hCCC hc hU hα⟩

end VBQuotientCohen

/-! ### Part 6: Closed Sentences (`CH`, `2^ω ≥ ℵ_n`, `2^ω ≥ ℵ_ω`), Consistency, and Independence -/

namespace Axiom

/-- First-order Continuum Hypothesis (`CH`): `℘ ω ≋ hartogs ω` (equivalently `2 ^ ω ≋ ℵ₁`). -/
def continuumHypothesis : Sentence ℒₛₑₜ :=
  “∃ w θ P, !boundedIsOmega w ∧ !hartogsEqForm θ w ∧
    (∀ s, s ∈ P ↔ s ⊆ w) ∧ !CardEQ.dfn P θ”

/-- First-order sentence asserting `ℵ_n ≤# 2 ^ ω` for an external natural number `n : ℕ`. -/
def continuumGeAleph (n : ℕ) : Sentence ℒₛₑₜ :=
  let numN := boundedNumeral n
  “∃ α κ, !numN α ∧ !alephEqForm α κ ∧ !cardLETwoPowOmegaForm κ”

/-- First-order sentence asserting `ℵ_ω ≤# 2 ^ ω`. -/
def continuumGeAlephOmega : Sentence ℒₛₑₜ :=
  “∃ α κ, !boundedIsOmega α ∧ !alephEqForm α κ ∧ !cardLETwoPowOmegaForm κ”

end Axiom

private theorem nat_mem_ω_generic
    {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] (n : ℕ) :
    (n : V) ∈ (ω : V) := by
  induction n with
  | zero => exact zero_mem_ω
  | succ k ih =>
    rw [num_succ_def]
    exact ω_succ_closed ih

section ContinuumSentences
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem models_continuumHypothesis_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.continuumHypothesis ↔ ℘ (ω : V) ≋ hartogs (ω : V) := by
  have hUnfold : V↓[ℒₛₑₜ] ⊧ Axiom.continuumHypothesis ↔
      ∃ P : V, (∀ s : V, s ∈ P ↔ s ⊆ (ω : V)) ∧ P ≋ hartogs (ω : V) := by
    simp [models_iff, Axiom.continuumHypothesis, -eval_closedSetTermIndex, eval_boundedIsOmega_iff,
      eval_hartogsEqForm_iff, CardEQ.defined.eval_iff]
  rw [hUnfold]
  constructor
  · rintro ⟨P, hP, hEq⟩
    have hPEq : P = ℘ (ω : V) := by ext s; rw [hP, mem_power_iff]
    exact hPEq ▸ hEq
  · intro hEq
    exact ⟨℘ (ω : V), fun _ ↦ mem_power_iff, hEq⟩

theorem models_continuumHypothesis_iff_two_pow :
    V↓[ℒₛₑₜ] ⊧ Axiom.continuumHypothesis ↔ (2 : V) ^ (ω : V) ≋ hartogs (ω : V) :=
  models_continuumHypothesis_iff.trans
    ⟨fun h ↦ (two_pow_cardEQ_power (ω : V)).trans h,
     fun h ↦ (two_pow_cardEQ_power (ω : V)).symm.trans h⟩

theorem HasGCH.models_continuumHypothesis (hGCH : HasGCH V) :
    V↓[ℒₛₑₜ] ⊧ Axiom.continuumHypothesis :=
  models_continuumHypothesis_iff.mpr (hGCH (ω : V) isCardinal_ω (subset_refl _))

theorem models_continuumGeAleph_iff (n : ℕ) :
    V↓[ℒₛₑₜ] ⊧ Axiom.continuumGeAleph n ↔ aleph (n : V) ≤# (2 : V) ^ (ω : V) := by
  have hUnfold : V↓[ℒₛₑₜ] ⊧ Axiom.continuumGeAleph n ↔
      IsOrdinal (n : V) ∧ aleph (n : V) ≤# (2 : V) ^ (ω : V) := by
    simp [models_iff, Axiom.continuumGeAleph, -eval_closedSetTermIndex, eval_alephEqForm_iff,
      eval_cardLETwoPowOmegaForm_iff]
  rw [hUnfold]
  exact ⟨And.right, fun h ↦ ⟨IsOrdinal.nat (nat_mem_ω_generic n), h⟩⟩

theorem models_continuumGeAlephOmega_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.continuumGeAlephOmega ↔ aleph (ω : V) ≤# (2 : V) ^ (ω : V) := by
  simp [models_iff, Axiom.continuumGeAlephOmega, -eval_closedSetTermIndex, eval_boundedIsOmega_iff,
    eval_alephEqForm_iff, eval_cardLETwoPowOmegaForm_iff]

/-- `ℵ₂ = hartogs (hartogs ω)`. -/
theorem aleph_two_eq : aleph (2 : V) = hartogs (hartogs (ω : V)) := by
  have h1 : aleph (1 : V) = hartogs (ω : V) := by
    rw [show (1 : V) = succ (0 : V) from rfl, aleph_succ (0 : V), aleph_zero]
  let : IsOrdinal (1 : V) := IsOrdinal.nat one_mem_ω
  rw [show (2 : V) = succ (1 : V) from rfl, aleph_succ (1 : V), h1]

/-- If `ℵ₂ ≤# 2 ^ ω`, then `CH` fails (`V↓[ℒₛₑₜ] ⊧ ∼Axiom.continuumHypothesis`). -/
theorem models_neg_ch_of_alephTwo_le_two_pow
    (hGe : aleph (2 : V) ≤# (2 : V) ^ (ω : V)) :
    V↓[ℒₛₑₜ] ⊧ ∼Axiom.continuumHypothesis := by
  rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff]
  intro hCH
  have hPow := models_continuumHypothesis_iff_two_pow.mp hCH
  rw [aleph_two_eq] at hGe
  exact hartogs_not_cardLE (hartogs (ω : V)) (hGe.trans hPow.le)

/-- If `ℵ_ω ≤# 2 ^ ω`, then `CH` fails. -/
theorem models_neg_ch_of_alephOmega_le_two_pow
    (hGe : aleph (ω : V) ≤# (2 : V) ^ (ω : V)) :
    V↓[ℒₛₑₜ] ⊧ ∼Axiom.continuumHypothesis := by
  apply models_neg_ch_of_alephTwo_le_two_pow
  let : IsOrdinal (2 : V) := IsOrdinal.nat two_mem_ω
  have hMem : aleph (2 : V) ∈ aleph (ω : V) := aleph_strictMono two_mem_ω
  have hSub : aleph (2 : V) ⊆ aleph (ω : V) :=
    (aleph_isOrdinal (α := (ω : V))).transitive _ hMem
  exact (cardLE_of_subset hSub).trans hGe

/-- If `CH` fails, then `GCH` also fails. -/
theorem models_neg_gch_of_models_neg_ch
    (hNegCH : V↓[ℒₛₑₜ] ⊧ ∼Axiom.continuumHypothesis) :
    V↓[ℒₛₑₜ] ⊧ ∼Axiom.generalizedContinuumHypothesis := by
  rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNegCH ⊢
  intro hGCH
  exact hNegCH (models_generalizedContinuumHypothesis_iff.mp hGCH).models_continuumHypothesis

end ContinuumSentences

/-! ### Relative Consistency from `Con(ZF)` and Independence of `CH` & `GCH` -/

private theorem modelsTheory_add_singleton {W : Type*} [SetStructure W] [Nonempty W]
    {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ} (hT : W↓[ℒₛₑₜ] ⊧* T) (hσ : W↓[ℒₛₑₜ] ⊧ σ) :
    W↓[ℒₛₑₜ] ⊧* (T ∪ {σ}) := by
  rw [Semantics.modelsSet_iff]
  intro τ hτ
  rcases hτ with hτT | hτS
  · exact Semantics.modelsSet_iff.mp hT hτT
  · rw [Set.mem_singleton_iff.mp hτS]
    exact hσ

/-- **Relative consistency of `ZFC + (2^ω ≥ ℵ_n)`** for every `n : ℕ` from `Con(ZF)`. -/
theorem consistent_zfc_continuumGeAleph_of_consistent_zf (n : ℕ)
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAleph n}) := by
  have hZFC : Entailment.Consistent 𝗭𝗙𝗖 := consistent_zfc_of_consistent_zf hZF
  apply consistent_of_native_set_model_transfer hZFC
  intro V _ _ _
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  have hnOrd : IsOrdinal (n : V) := IsOrdinal.nat (nat_mem_ω_generic n)
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZFC, hGe, _, _, hAleph⟩ :=
    exists_cohenModel_continuum_ge hAC (aleph (n : V))
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := hModZFC
  have hEq : aleph (n : VBQuotient hc.1 hU.1) = vbQuotCheck hc.1 hU.1 (aleph (n : V)) := by
    rw [← vbQuotient_numeral_eq hc.1 hAC hU n, hAleph (n : V) hnOrd]
  have hSent : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧ Axiom.continuumGeAleph n := by
    rw [models_continuumGeAleph_iff, hEq]
    exact hGe
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAleph n}) :=
    modelsTheory_add_singleton hModZFC hSent
  exact consistent_of_model (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAleph n}) (VBQuotient hc.1 hU.1)

/-- **Relative consistency of `ZF + (2^ω ≥ ℵ_n)`** for every `n : ℕ` from `Con(ZF)`. -/
theorem consistent_zf_continuumGeAleph_of_consistent_zf (n : ℕ)
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {Axiom.continuumGeAleph n}) :=
  (consistent_zfc_continuumGeAleph_of_consistent_zf n hZF).of_le
    (Entailment.WeakerThan.ofSubset (Set.union_subset_union_left _ Set.subset_union_left))

/-- **Relative consistency of `ZFC + (2^ω ≥ ℵ_ω)`** from `Con(ZF)`. -/
theorem consistent_zfc_continuumGeAlephOmega_of_consistent_zf
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAlephOmega}) := by
  have hZFC : Entailment.Consistent 𝗭𝗙𝗖 := consistent_zfc_of_consistent_zf hZF
  apply consistent_of_native_set_model_transfer hZFC
  intro V _ _ _
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZFC, hGe, _, _, hAleph⟩ :=
    exists_cohenModel_continuum_ge hAC (aleph (ω : V))
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := hModZFC
  have hEq : aleph (ω : VBQuotient hc.1 hU.1) = vbQuotCheck hc.1 hU.1 (aleph (ω : V)) := by
    rw [← vbQuotient_omega_eq hc.1 hAC hU, hAleph (ω : V) inferInstance]
  have hSent : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧ Axiom.continuumGeAlephOmega := by
    rw [models_continuumGeAlephOmega_iff, hEq]
    exact hGe
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAlephOmega}) :=
    modelsTheory_add_singleton hModZFC hSent
  exact consistent_of_model (𝗭𝗙𝗖 ∪ {Axiom.continuumGeAlephOmega}) (VBQuotient hc.1 hU.1)

/-- **Relative consistency of `ZF + (2^ω ≥ ℵ_ω)`** from `Con(ZF)`. -/
theorem consistent_zf_continuumGeAlephOmega_of_consistent_zf
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {Axiom.continuumGeAlephOmega}) :=
  (consistent_zfc_continuumGeAlephOmega_of_consistent_zf hZF).of_le
    (Entailment.WeakerThan.ofSubset (Set.union_subset_union_left _ Set.subset_union_left))

/-- **Cohen's Theorem — Relative consistency of `ZFC + ¬CH`** from `Con(ZF)`. -/
theorem consistent_zfc_neg_ch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙𝗖 ∪ {∼Axiom.continuumHypothesis}) := by
  have hZFC : Entailment.Consistent 𝗭𝗙𝗖 := consistent_zfc_of_consistent_zf hZF
  apply consistent_of_native_set_model_transfer hZFC
  intro V _ _ _
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZFC, hGe, _, _, hAleph⟩ :=
    exists_cohenModel_continuum_ge hAC (aleph (2 : V))
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := hModZFC
  have hTwoCheck : vbQuotCheck hc.1 hU.1 (2 : V) = (2 : VBQuotient hc.1 hU.1) := by
    have h2 : vbQuotCheck hc.1 hU.1 ((2 : ℕ) : V) = ((2 : ℕ) : VBQuotient hc.1 hU.1) :=
      vbQuotient_numeral_eq hc.1 hAC hU 2
    rwa [natCast_two_eq, natCast_two_eq] at h2
  have hEq : aleph (2 : VBQuotient hc.1 hU.1) = vbQuotCheck hc.1 hU.1 (aleph (2 : V)) := by
    rw [← hTwoCheck, hAleph (2 : V) (IsOrdinal.nat two_mem_ω)]
  have hGe2 : aleph (2 : VBQuotient hc.1 hU.1) ≤#
      (2 : VBQuotient hc.1 hU.1) ^ (ω : VBQuotient hc.1 hU.1) := by
    rw [hEq]
    exact hGe
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* (𝗭𝗙𝗖 ∪ {∼Axiom.continuumHypothesis}) :=
    modelsTheory_add_singleton hModZFC (models_neg_ch_of_alephTwo_le_two_pow hGe2)
  exact consistent_of_model (𝗭𝗙𝗖 ∪ {∼Axiom.continuumHypothesis}) (VBQuotient hc.1 hU.1)

/-- **Relative consistency of `ZF + ¬CH`** from `Con(ZF)`. -/
theorem consistent_zf_neg_ch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {∼Axiom.continuumHypothesis}) :=
  (consistent_zfc_neg_ch_of_consistent_zf hZF).of_le
    (Entailment.WeakerThan.ofSubset (Set.union_subset_union_left _ Set.subset_union_left))

/-- **Relative consistency of `ZFC + ¬GCH`** from `Con(ZF)`. -/
theorem consistent_zfc_neg_gch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙𝗖 ∪ {∼Axiom.generalizedContinuumHypothesis}) := by
  have hZFC : Entailment.Consistent 𝗭𝗙𝗖 := consistent_zfc_of_consistent_zf hZF
  apply consistent_of_native_set_model_transfer hZFC
  intro V _ _ _
  have hAC : HasChoice V := models_AC_iff.mp inferInstance
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZFC, hGe, _, _, hAleph⟩ :=
    exists_cohenModel_continuum_ge hAC (aleph (2 : V))
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 := hModZFC
  have hTwoCheck : vbQuotCheck hc.1 hU.1 (2 : V) = (2 : VBQuotient hc.1 hU.1) := by
    have h2 : vbQuotCheck hc.1 hU.1 ((2 : ℕ) : V) = ((2 : ℕ) : VBQuotient hc.1 hU.1) :=
      vbQuotient_numeral_eq hc.1 hAC hU 2
    rwa [natCast_two_eq, natCast_two_eq] at h2
  have hEq : aleph (2 : VBQuotient hc.1 hU.1) = vbQuotCheck hc.1 hU.1 (aleph (2 : V)) := by
    rw [← hTwoCheck, hAleph (2 : V) (IsOrdinal.nat two_mem_ω)]
  have hGe2 : aleph (2 : VBQuotient hc.1 hU.1) ≤#
      (2 : VBQuotient hc.1 hU.1) ^ (ω : VBQuotient hc.1 hU.1) := by
    rw [hEq]
    exact hGe
  let : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* (𝗭𝗙𝗖 ∪ {∼Axiom.generalizedContinuumHypothesis}) :=
    modelsTheory_add_singleton hModZFC
      (models_neg_gch_of_models_neg_ch (models_neg_ch_of_alephTwo_le_two_pow hGe2))
  exact consistent_of_model (𝗭𝗙𝗖 ∪ {∼Axiom.generalizedContinuumHypothesis}) (VBQuotient hc.1 hU.1)

/-- **Relative consistency of `ZF + ¬GCH`** from `Con(ZF)`. -/
theorem consistent_zf_neg_gch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {∼Axiom.generalizedContinuumHypothesis}) :=
  (consistent_zfc_neg_gch_of_consistent_zf hZF).of_le
    (Entailment.WeakerThan.ofSubset (Set.union_subset_union_left _ Set.subset_union_left))

private theorem unprovable_of_consistent_add_neg {T : Theory ℒₛₑₜ} [𝗘𝗤 ℒₛₑₜ ⪯ T] {σ : Sentence ℒₛₑₜ}
    (hCon : Entailment.Consistent (T ∪ {∼σ})) : T ⊬ σ := by
  intro hPrf
  have : 𝗘𝗤 ℒₛₑₜ ⪯ (T ∪ {∼σ}) :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ T) inferInstance
  have hBot : (T ∪ {∼σ}) ⊢ ⊥ := by
    apply provable_of_models.{0} (T ∪ {∼σ})
    intro M _ _ hM
    have hMT : M↓[ℒₛₑₜ] ⊧* T :=
      Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
    have hNeg : M↓[ℒₛₑₜ] ⊧ ∼σ :=
      Semantics.modelsSet_iff.mp hM (show ∼σ ∈ (T ∪ {∼σ}) from Or.inr (Set.mem_singleton _))
    have hPos : M↓[ℒₛₑₜ] ⊧ σ := models_of_provable hMT hPrf
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
    exact hNeg hPos
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Unprovability of `CH` from `ZFC`** (assuming `Con(ZF)`). -/
theorem not_provable_ch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ Axiom.continuumHypothesis :=
  unprovable_of_consistent_add_neg (consistent_zfc_neg_ch_of_consistent_zf hZF)

/-- **Unprovability of `GCH` from `ZFC`** (assuming `Con(ZF)`). -/
theorem not_provable_gch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ Axiom.generalizedContinuumHypothesis :=
  unprovable_of_consistent_add_neg (consistent_zfc_neg_gch_of_consistent_zf hZF)

/-- **Irrefutability of `GCH` from `ZFC`** (via Gödel's constructible universe `L`,
assuming `Con(ZF)`). -/
theorem not_refutable_gch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ ∼Axiom.generalizedContinuumHypothesis := by
  intro hRef
  have hCon := consistent_zfcgch_of_consistent_zf hZF
  have : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙)
      (Entailment.WeakerThan.trans (inferInstance : 𝗭𝗙 ⪯ 𝗭𝗙𝗖)
        (inferInstance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛))
  have hBot : 𝗭𝗙𝗖𝗚𝗖𝗛 ⊢ ⊥ := by
    apply provable_of_models.{0} 𝗭𝗙𝗖𝗚𝗖𝗛
    intro M _ _ hM
    have hMZFC : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
      Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
    have hPos : M↓[ℒₛₑₜ] ⊧ Axiom.generalizedContinuumHypothesis :=
      Semantics.modelsSet_iff.mp hM (show Axiom.generalizedContinuumHypothesis ∈ 𝗭𝗙𝗖𝗚𝗖𝗛 from
        Or.inr (Set.mem_singleton _))
    have hNeg : M↓[ℒₛₑₜ] ⊧ ∼Axiom.generalizedContinuumHypothesis :=
      models_of_provable hMZFC hRef
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
    exact hNeg hPos
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Irrefutability of `CH` from `ZFC`** (via Gödel's constructible universe `L`,
assuming `Con(ZF)`). -/
theorem not_refutable_ch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙𝗖 ⊬ ∼Axiom.continuumHypothesis := by
  intro hRef
  have hCon := consistent_zfcgch_of_consistent_zf hZF
  have : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛 :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙)
      (Entailment.WeakerThan.trans (inferInstance : 𝗭𝗙 ⪯ 𝗭𝗙𝗖)
        (inferInstance : 𝗭𝗙𝗖 ⪯ 𝗭𝗙𝗖𝗚𝗖𝗛))
  have hBot : 𝗭𝗙𝗖𝗚𝗖𝗛 ⊢ ⊥ := by
    apply provable_of_models.{0} 𝗭𝗙𝗖𝗚𝗖𝗛
    intro M _ _ hM
    have : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
      Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
    have : M↓[ℒₛₑₜ] ⊧* 𝗚𝗖𝗛 :=
      Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inr h)
    have hCH : M↓[ℒₛₑₜ] ⊧ Axiom.continuumHypothesis :=
      (models_GCH_iff.mp inferInstance).models_continuumHypothesis
    have hNegCH : M↓[ℒₛₑₜ] ⊧ ∼Axiom.continuumHypothesis :=
      models_of_provable (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖) hRef
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNegCH
    exact hNegCH hCH
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Gödel–Cohen Independence of the Continuum Hypothesis (`CH`) from `ZFC`** (from `Con(ZF)`). -/
theorem independent_ch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Independent 𝗭𝗙𝗖 Axiom.continuumHypothesis :=
  ⟨not_provable_ch_of_consistent_zf hZF, not_refutable_ch_of_consistent_zf hZF⟩

/-- **Gödel–Cohen Independence of the Generalized Continuum Hypothesis (`GCH`) from `ZFC`**
(from `Con(ZF)`). -/
theorem independent_gch_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Independent 𝗭𝗙𝗖 Axiom.generalizedContinuumHypothesis :=
  ⟨not_provable_gch_of_consistent_zf hZF, not_refutable_gch_of_consistent_zf hZF⟩

end FFL.FirstOrder.SetTheory
