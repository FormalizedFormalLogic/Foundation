module

public import Foundation.FirstOrder.SetTheory.Topology.Metric
public import Foundation.FirstOrder.SetTheory.Recursion.SuccLimit

/-!
# The Baire category theorem in `ZF`

This file develops choice-free transfinite recursion by zero, successor, and limit clauses
(`succLimitRec`), nested shrinking-closure sequences and dense-point selectors in separable metric
spaces, and the Baire category theorem for Polish metric spaces in `ZF` without dependent choice.

## References

- [Jec03, Chapter 4]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Case-split transfinite recursion from definable operations -/

/-- Step operator for zero/successor/limit transfinite recursion. -/
noncomputable def succLimitStep (z : V) (s l : V → V) (r : V) : V := by
  classical
  exact if lh r = ∅ then z
    else if h : ∃ β, lh r = succ β then s (znth r h.choose)
    else l r

lemma succLimitStep_definable (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) :
    ℒₛₑₜ-function₁[V] (succLimitStep z s l) := by
  have h : (fun y r : V ↦ y = succLimitStep z s l r) = fun y r ↦
      (lh r = ∅ ∧ y = z) ∨
      (∃ β, lh r = succ β ∧ y = s (znth r β)) ∨
      (lh r ≠ ∅ ∧ (∀ β, lh r ≠ succ β) ∧ y = l r) := by
    classical
    funext y r; apply propext
    by_cases h0 : lh r = ∅
    · have hdef : succLimitStep z s l r = z := by simp [succLimitStep, h0]
      rw [hdef]
      constructor
      · intro hy; exact Or.inl ⟨h0, hy⟩
      · rintro (⟨_, hy⟩ | ⟨β, hβ, _⟩ | ⟨hne, _⟩)
        · exact hy
        · exact (not_mem_empty (h0 ▸ hβ ▸ mem_succ_self β)).elim
        · exact (hne h0).elim
    · by_cases hs' : ∃ β, lh r = succ β
      · have hdef : succLimitStep z s l r = s (znth r hs'.choose) := by
          simp [succLimitStep, h0, hs']
        rw [hdef]
        constructor
        · intro hy; exact Or.inr (Or.inl ⟨hs'.choose, hs'.choose_spec, hy⟩)
        · rintro (⟨hEq, _⟩ | ⟨β, hβ, hy⟩ | ⟨_, hns, _⟩)
          · exact (h0 hEq).elim
          · have hβEq : hs'.choose = β := succ_inj.mp (hs'.choose_spec.symm.trans hβ)
            exact hβEq.symm ▸ hy
          · exact (hns hs'.choose hs'.choose_spec).elim
      · have hdef : succLimitStep z s l r = l r := by simp [succLimitStep, h0, hs']
        rw [hdef]
        have hns : ∀ β, lh r ≠ succ β := fun β hβ ↦ hs' ⟨β, hβ⟩
        constructor
        · intro hy; exact Or.inr (Or.inr ⟨h0, hns, hy⟩)
        · rintro (⟨hEq, _⟩ | ⟨β, hβ, _⟩ | ⟨_, _, hy⟩)
          · exact (h0 hEq).elim
          · exact (hs' ⟨β, hβ⟩).elim
          · exact hy
  change ℒₛₑₜ-relation[V] (fun y r ↦ y = succLimitStep z s l r)
  rw [h]; set_definability

/-- Transfinite recursion on ordinals with zero value `z`, successor operation `s`, and limit
operation `l` (acting on the attempt sequence `replGraph`). -/
noncomputable def succLimitRec (z : V) (s : V → V) (hs : ℒₛₑₜ-function₁[V] s)
    (l : V → V) (hl : ℒₛₑₜ-function₁[V] l) (α : V) : V :=
  Replacement.transfiniteRec (succLimitStep z s l) (succLimitStep_definable z hs hl) α

lemma succLimitRec_definable (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) :
    ℒₛₑₜ-function₁[V] (succLimitRec z s hs l hl) :=
  Replacement.transfiniteRec_definable (succLimitStep_definable z hs hl)

private lemma succLimitRec_eq_step_replGraph (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) {α : V} [hα : IsOrdinal α] :
    succLimitRec z s hs l hl α =
      succLimitStep z s l (replGraph (succLimitRec z s hs l hl)
        (succLimitRec_definable z hs hl) α) := by
  have hspec := Replacement.transfiniteRec_spec (succLimitStep z s l)
    (succLimitStep_definable z hs hl) ⟨α, hα⟩
  exact hspec.trans (congrArg (succLimitStep z s l) (by ext p; simp [replGraph, succLimitRec]))

lemma succLimitRec_empty (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) :
    succLimitRec z s hs l hl ∅ = z := by
  classical
  rw [succLimitRec_eq_step_replGraph z hs hl (α := ∅), succLimitStep]
  have hlh : lh (replGraph (succLimitRec z s hs l hl) (succLimitRec_definable z hs hl) ∅) = ∅ :=
    lh_replGraph _
  simp [hlh]

lemma succLimitRec_zero (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) :
    succLimitRec z s hs l hl 0 = z :=
  zero_def (V := V) ▸ succLimitRec_empty z hs hl

lemma succLimitRec_succ (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) {β : V} [hβ : IsOrdinal β] :
    succLimitRec z s hs l hl (succ β) = s (succLimitRec z s hs l hl β) := by
  classical
  have : IsOrdinal (succ β) := IsOrdinal.succ
  rw [succLimitRec_eq_step_replGraph z hs hl (α := succ β), succLimitStep]
  have hlh : lh (replGraph (succLimitRec z s hs l hl) (succLimitRec_definable z hs hl) (succ β)) =
      succ β := lh_replGraph _
  have hne : succ β ≠ ∅ := IsLimitOrdinal.succ_ne_empty β
  simp only [hlh, hne, ite_false, show ∃ γ, succ β = succ γ from ⟨β, rfl⟩, dite_true]
  have hch' : (Exists.choose (show ∃ γ, succ β = succ γ from ⟨β, rfl⟩)) = β :=
    succ_inj.mp (Exists.choose_spec (show ∃ γ, succ β = succ γ from ⟨β, rfl⟩)).symm
  rw [hch', znth_replGraph _ (mem_succ_self β)]

lemma succLimitRec_limit (z : V) {s l : V → V}
    (hs : ℒₛₑₜ-function₁[V] s) (hl : ℒₛₑₜ-function₁[V] l) {α : V} (hα : IsLimitOrdinal α) :
    succLimitRec z s hs l hl α =
      l (replGraph (succLimitRec z s hs l hl) (succLimitRec_definable z hs hl) α) := by
  classical
  have : IsOrdinal α := hα.isOrdinal
  rw [succLimitRec_eq_step_replGraph z hs hl (α := α), succLimitStep]
  have hlh : lh (replGraph (succLimitRec z s hs l hl) (succLimitRec_definable z hs hl) α) = α :=
    lh_replGraph _
  have hns : ¬ ∃ β, α = succ β := fun ⟨β, hβ⟩ ↦ IsLimitOrdinal.not_succ β (hβ ▸ hα)
  simp [hlh, hα.ne_empty, hns]

/-- Choice-free `ω`-iteration of an internal step function `f` on `ω ×ˢ H` starting from `U ∈ H`. -/
lemma exists_indexedIteration {f U H : V} (hU : U ∈ H)
    (hf : ∀ n ∈ (ω : V), ∀ W ∈ H, f ‘ ⟨n, W⟩ₖ ∈ H) :
    ∃ b ∈ H ^ (ω : V), b ‘ 0 = U ∧ ∀ n ∈ (ω : V), b ‘ (succ n) = f ‘ ⟨n, b ‘ n⟩ₖ := by
  let step : V → V := fun st ↦ ⟨succ (kpair.π₁ st), f ‘ ⟨kpair.π₁ st, kpair.π₂ st⟩ₖ⟩ₖ
  have hstep : ℒₛₑₜ-function₁[V] step := by unfold step; set_definability
  have hlim : ℒₛₑₜ-function₁[V] (fun _ : V ↦ (∅ : V)) := by set_definability
  let state : V → V := succLimitRec ⟨(0 : V), U⟩ₖ step hstep (fun _ ↦ ∅) hlim
  have hstate : ℒₛₑₜ-function₁[V] state := succLimitRec_definable _ hstep hlim
  have h0 : state 0 = ⟨(0 : V), U⟩ₖ := succLimitRec_zero _ hstep hlim
  have hsucc : ∀ n ∈ (ω : V), state (succ n) = step (state n) := fun n hn ↦ by
    have : IsOrdinal n := IsOrdinal.nat hn
    exact succLimitRec_succ _ hstep hlim
  have hInv : ∀ n ∈ (ω : V), kpair.π₁ (state n) = n ∧ kpair.π₂ (state n) ∈ H := by
    let P (n : V) : Prop := kpair.π₁ (state n) = n ∧ kpair.π₂ (state n) ∈ H
    have hP : ℒₛₑₜ-predicate[V] P := by unfold P; have := hstate; set_definability
    refine naturalNumber_induction P hP (by simpa [P, h0] using hU) fun n hn ih ↦ ?_
    simpa [P, hsucc n hn, step, ih.1] using hf n hn _ ih.2
  have hF : ℒₛₑₜ-function₁[V] (fun n ↦ kpair.π₂ (state n)) := by have := hstate; set_definability
  let b : V := funOfRepl (ω : V) (fun n ↦ kpair.π₂ (state n)) hF
  refine ⟨b, funOfRepl_mem_function fun n hn ↦ (hInv n hn).2, ?_, fun n hn ↦ ?_⟩
  · rw [value_funOfRepl zero_mem_ω, h0]; simp
  · rw [value_funOfRepl (ω_succ_closed hn), value_funOfRepl hn, hsucc n hn]
    simp [step, (hInv n hn).1]

/-! ### Nested shrinking sequences and dense-point selectors -/

/-- Choice-free selection of a point from a countable dense set `D` inside every open set in `H`. -/
lemma exists_densePointSelector {T D k H : V} (hT : IsTopologicalSpace T)
    (hDense : IsDense T D) (hk : k ∈ (ω : V) ^ D) (hkInj : Injective k)
    (hH : ∀ U ∈ H, U ∈ Topology.topology T ∧ IsNonempty U) :
    ∃ g ∈ D ^ H, ∀ U ∈ H, g ‘ U ∈ U := by
  let R (U x : V) : Prop := x ∈ U
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; set_definability
  refine exists_leastCodeSelector hk hkInj hR fun U hU ↦ ?_
  obtain ⟨hUopen, x, hxU⟩ := hH U hU
  obtain ⟨y, hy⟩ := hDense.2 x (hT.member_subset_space hUopen x hxU) U
    (IsNeighborhood.of_open hT hUopen hxU)
  exact ⟨y, (mem_inter_iff.mp hy).2, (mem_inter_iff.mp hy).1⟩

/-- Stepwise inclusion `b (n + 1) ⊆ b n` iterates to `m ⊆ n → b n ⊆ b m`. -/
lemma nestedSequence_antitone {b : V} (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n) :
    ∀ m ∈ (ω : V), ∀ n ∈ (ω : V), m ⊆ n → b ‘ n ⊆ b ‘ m := by
  intro m hm
  let P (n : V) : Prop := m ⊆ n → b ‘ n ⊆ b ‘ m
  have hP : ℒₛₑₜ-predicate[V] P := by unfold P; set_definability
  refine naturalNumber_induction P hP
    (fun hsub ↦ by
      have hm0 : m = 0 := by
        ext z; exact ⟨fun hz ↦ hsub z hz, fun hz ↦ (not_mem_empty (zero_def (V := V) ▸ hz)).elim⟩
      rw [hm0])
    fun n hn ih hsub ↦ ?_
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal (succ n) := IsOrdinal.nat (ω_succ_closed hn)
  rcases IsOrdinal.subset_iff.mp hsub with hEq | hmSn
  · rw [hEq]
  · rcases mem_succ_iff.mp hmSn with hEq | hmn
    · rw [hEq]; exact hStep n hn
    · exact subset_trans (hStep n hn)
        (ih ((IsTransitive.nat hn).transitive m hmn))

/-- Composing a dense-point selector `g ∈ D ^ H` with a sequence `b ∈ H ^ ω` produces a sequence
in `T` with `s ‘ n ∈ b ‘ n`. -/
lemma exists_points_in_neighborhoodSequence {T D H g b : V}
    (hDsub : D ⊆ Topology.space T) (hg : g ∈ D ^ H) (hSel : ∀ U ∈ H, g ‘ U ∈ U)
    (hb : b ∈ H ^ (ω : V)) :
    ∃ s, IsSequenceIn T s ∧ ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n := by
  let s : V := funOfRepl (ω : V) (fun n ↦ g ‘ (b ‘ n)) (by set_definability)
  refine ⟨s, funOfRepl_mem_function fun n hn ↦
    hDsub _ (range_subset_of_mem_function hg _
      (value_mem_range hg (range_subset_of_mem_function hb _ (value_mem_range hb hn)))),
    fun n hn ↦ ?_⟩
  rw [value_funOfRepl hn]
  exact hSel _ (range_subset_of_mem_function hb _ (value_mem_range hb hn))

/-- Any sequence choosing points inside a nested sequence of sets whose closures have vanishing
metric diameter is Cauchy. -/
lemma points_in_nestedSequence_isCauchy {d X b s : V} (hd : IsMetricOn d X)
    (hs : IsSequenceIn (metricTopologicalSpace d X) s) (hPts : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n)
    (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n)
    (hSmall : ∀ δ, realLT realZero δ →
      ∃ n ∈ (ω : V), HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n))) :
    IsCauchySequence d X s := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  have hAnti := nestedSequence_antitone hStep
  refine ⟨hs, fun ε hε ↦ ?_⟩
  obtain ⟨N, hNω, hNsmall⟩ := hSmall ε hε
  refine ⟨N, hNω, fun m hmω hNm n hnω hNn ↦ ?_⟩
  have hsmX : s ‘ m ∈ Topology.space (metricTopologicalSpace d X) := hs.value_mem_space hmω
  have hsnX : s ‘ n ∈ Topology.space (metricTopologicalSpace d X) := hs.value_mem_space hnω
  have hsmCl : s ‘ m ∈ closure (metricTopologicalSpace d X) (b ‘ N) :=
    (mem_closure_iff hT).mpr ⟨hsmX, fun U _ hsU ↦
      ⟨s ‘ m, mem_inter_iff.mpr ⟨hsU, hAnti N hNω m hmω hNm _ (hPts m hmω)⟩⟩⟩
  have hsnCl : s ‘ n ∈ closure (metricTopologicalSpace d X) (b ‘ N) :=
    (mem_closure_iff hT).mpr ⟨hsnX, fun U _ hsU ↦
      ⟨s ‘ n, mem_inter_iff.mpr ⟨hsU, hAnti N hNω n hnω hNn _ (hPts n hnω)⟩⟩⟩
  exact hNsmall _ hsmCl _ hsnCl

/-- The limit of a sequence choosing points inside a nested sequence `b` lies in every closure
`closure T (b ‘ n)`. -/
lemma IsSequenceLimit.mem_closures_of_nestedSequence {T b s x : V}
    (hlim : IsSequenceLimit T s x) (hT : IsTopologicalSpace T)
    (hPts : ∀ n ∈ (ω : V), s ‘ n ∈ b ‘ n) (hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n) :
    ∀ n ∈ (ω : V), x ∈ closure T (b ‘ n) := by
  intro n hnω
  have hAnti := nestedSequence_antitone hStep
  refine hlim.mem_closed_of_eventually_mem (closure_isClosed hT) ⟨n, hnω, fun k hkω hnk ↦ ?_⟩
  exact (mem_closure_iff hT).mpr ⟨hlim.1.value_mem_space hkω, fun U _ hskU ↦
    ⟨s ‘ k, mem_inter_iff.mpr ⟨hskU, hAnti n hnω k hkω hnk _ (hPts k hkω)⟩⟩⟩

/-- Two points lying in every closure of a vanishing-diameter sequence coincide. -/
lemma eq_of_mem_shrinking_closures {d X b x y : V} (hd : IsMetricOn d X)
    (hx : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hy : ∀ n ∈ (ω : V), y ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hSmall : ∀ δ, realLT realZero δ →
      ∃ n ∈ (ω : V), HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n))) :
    x = y := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  have hxX : x ∈ X := by
    have := (closure_isClosed hT (A := b ‘ 0)).1 x (hx 0 zero_mem_ω)
    simpa using this
  have hyX : y ∈ X := by
    have := (closure_isClosed hT (A := b ‘ 0)).1 y (hy 0 zero_mem_ω)
    simpa using this
  by_contra hne
  have hdPos : 0 < hd.dist hxX hyX := lt_of_le_of_ne (hd.dist_nonneg hxX hyX) fun h0 ↦
    hne (hd.eq_of_dist_zero hxX hyX h0.symm)
  obtain ⟨n, hnω, hsmall⟩ := hSmall (hd.dist hxX hyX).val hdPos
  have hlt : hd.dist hxX hyX < hd.dist hxX hyX := hsmall x (hx n hnω) y (hy n hnω)
  exact lt_irrefl _ hlt

/-- The shrinking scale `n ↦ (n + 1)⁻¹` as a set-coded sequence in `reals ^ ω`. -/
lemma exists_positive_shrinking_scale :
    ∃ ε : V, (∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) ∧
      ∀ δ, realLT realZero δ → ∃ n ∈ (ω : V), realLT (ε ‘ n) δ := by
  let ε : V := funOfRepl (ω : V) (fun n ↦ realInv (realOfNat (succ n))) (by set_definability)
  refine ⟨ε, fun n hn ↦ ?_, fun δ hδ ↦ ?_⟩
  · rw [value_funOfRepl hn]
    change (0 : RealSet V) <
      (⟨realOfNat (succ n), realOfNat_mem_reals (ω_succ_closed hn)⟩ : RealSet V)⁻¹
    exact inv_pos.mpr (realOfNat_succ_pos hn)
  · obtain ⟨n, hnω, hlt⟩ := exists_inv_succ_lt (ε := ⟨δ, hδ.2.1⟩) hδ
    exact ⟨n, hnω, by rw [value_funOfRepl hnω]; exact hlt⟩

/-- Inside any open neighborhood `O` of `y`, any basis `B` of a metric space contains a basis
element `W ∋ y` whose closure lies inside `O` and has metric diameter `< ε`. -/
lemma IsMetricOn.exists_basis_refinement_closure_small {d X B O y ε : V} (hd : IsMetricOn d X)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hO : O ∈ Topology.topology (metricTopologicalSpace d X)) (hyO : y ∈ O)
    (hε : realLT realZero ε) :
    ∃ W ∈ B, y ∈ W ∧ closure (metricTopologicalSpace d X) W ⊆ O ∧
      HasSmallMetricDiameter d ε (closure (metricTopologicalSpace d X) W) := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  have hOopen : O ∈ metricTopology d X := by simpa using hO
  obtain ⟨B₀, hB₀, hyB₀, hB₀O⟩ := (mem_basisTopology_iff.mp hOopen).2 y hyO
  obtain ⟨_, a, ha, r₀, hr₀, rfl⟩ := mem_sep_iff.mp hB₀
  obtain ⟨hyX, hay⟩ := mem_metricBall_iff.mp hyB₀
  let R₀ : RealSet V := ⟨r₀, hr₀.2.1⟩
  let E : RealSet V := ⟨ε, hε.2.1⟩
  have h2 : (0 : RealSet V) < 2 := by linarith [zero_lt_one (α := RealSet V)]
  have h4 : (0 : RealSet V) < 4 := by linarith [zero_lt_one (α := RealSet V)]
  let ρ : RealSet V := min ((R₀ - hd.dist ha hyX) / 2) (E / 4)
  have hρPos : 0 < ρ := lt_min (div_pos (sub_pos.mpr hay) h2) (div_pos hε h4)
  have hBallOpen : metricBall d X y ρ.val ∈ Topology.topology (metricTopologicalSpace d X) := by
    simpa using hd.metricBall_open hyX hρPos
  obtain ⟨W, hWB, hyW, hWsub⟩ :=
    hB.exists_subset_of_open hBallOpen (hd.mem_metricBall_self hyX hρPos)
  have hClSub : closure (metricTopologicalSpace d X) W ⊆
      closure (metricTopologicalSpace d X) (metricBall d X y ρ.val) :=
    closure_mono hT hWsub
  refine ⟨W, hWB, hyW, fun z hz ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨hzX, hyz⟩ := hd.closure_metricBall_subset_closed hyX hρPos (hClSub z hz)
    have hρ1 : ρ ≤ (R₀ - hd.dist ha hyX) / 2 := min_le_left _ _
    have hyz' : hd.dist hyX hzX ≤ ρ := hyz
    have htri := hd.dist_triangle ha hyX hzX
    have hlt : hd.dist ha hzX < R₀ := by linarith
    exact hB₀O z (mem_metricBall_iff.mpr ⟨hzX, hlt⟩)
  · obtain ⟨huX, hyu⟩ := hd.closure_metricBall_subset_closed hyX hρPos (hClSub u hu)
    obtain ⟨hvX, hyv⟩ := hd.closure_metricBall_subset_closed hyX hρPos (hClSub v hv)
    have hρ2 : ρ ≤ E / 4 := min_le_right _ _
    have h1 : hd.dist huX hyX ≤ ρ := by rw [hd.dist_comm huX hyX]; exact hyu
    have h2' : hd.dist hyX hvX ≤ ρ := hyv
    have htri := hd.dist_triangle huX hyX hvX
    change hd.dist huX hvX < E
    linarith

/-! ### Baire category theorem in `ZF` -/

/-- Countable intersection `⋂_{n ∈ ω} G ‘ n` relative to `Topology.space T`. -/
noncomputable def countableIntersection (T G : V) : V :=
  sep (Topology.space T) (fun x ↦ ∀ n ∈ (ω : V), x ∈ G ‘ n) (by set_definability)

@[simp] lemma mem_countableIntersection {T G x : V} :
    x ∈ countableIntersection T G ↔ x ∈ Topology.space T ∧ ∀ n ∈ (ω : V), x ∈ G ‘ n := by
  simp [countableIntersection]

instance countableIntersection.definable : ℒₛₑₜ-function₂[V] countableIntersection := by
  have h : (fun S T G : V ↦ S = countableIntersection T G) =
      fun S T G ↦ ∀ x, x ∈ S ↔ x ∈ Topology.space T ∧ ∀ n ∈ (ω : V), x ∈ G ‘ n := by
    funext S T G; exact propext (by simp only [mem_ext_iff, mem_countableIntersection])
  change ℒₛₑₜ-relation₃[V] (fun S T G ↦ S = countableIntersection T G)
  rw [h]; set_definability

/-- `G` is an `ω`-sequence of dense open subsets of `T`. -/
def IsDenseOpenSequence (T G : V) : Prop :=
  G ∈ Topology.topology T ^ (ω : V) ∧ ∀ n ∈ (ω : V), IsDense T (G ‘ n)

instance IsDenseOpenSequence.definable : ℒₛₑₜ-relation[V] IsDenseOpenSequence := by
  unfold IsDenseOpenSequence; set_definability

/-- `T` is a Baire space: every countable intersection of dense open sets is dense. -/
def IsBaireSpace (T : V) : Prop :=
  ∀ G, IsDenseOpenSequence T G → IsDense T (countableIntersection T G)

instance IsBaireSpace.definable : ℒₛₑₜ-predicate[V] IsBaireSpace := by
  unfold IsBaireSpace; set_definability

/-- The nonempty members of a basis `B`. -/
noncomputable def nonemptyBasis (B : V) : V := sep B IsNonempty (by set_definability)

@[simp] lemma mem_nonemptyBasis {B U : V} : U ∈ nonemptyBasis B ↔ U ∈ B ∧ IsNonempty U := by
  simp [nonemptyBasis]

/-- Choice-free selector sending `(n, U)` to a nonempty basis element `W` with `cl W ⊆ U ∩ G n`
and `diam(cl W) < ε n`. -/
lemma exists_baireRefinementSelector {d X B e G ε : V}
    (hd : IsMetricOn d X) (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hG : IsDenseOpenSequence (metricTopologicalSpace d X) G)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f ∈ B ^ ((ω : V) ×ˢ nonemptyBasis B), ∀ n ∈ (ω : V), ∀ U ∈ nonemptyBasis B,
      f ‘ ⟨n, U⟩ₖ ∈ nonemptyBasis B ∧
      closure (metricTopologicalSpace d X) (f ‘ ⟨n, U⟩ₖ) ⊆ U ∩ (G ‘ n) ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (f ‘ ⟨n, U⟩ₖ)) := by
  let R (p W : V) : Prop := IsNonempty W ∧
    closure (metricTopologicalSpace d X) W ⊆ kpair.π₂ p ∩ (G ‘ (kpair.π₁ p)) ∧
    HasSmallMetricDiameter d (ε ‘ (kpair.π₁ p)) (closure (metricTopologicalSpace d X) W)
  have hR : ℒₛₑₜ-relation[V] R := by unfold R; set_definability
  have hTotal : ∀ p ∈ (ω : V) ×ˢ nonemptyBasis B, ∃ W ∈ B, R p W := by
    intro p hp
    obtain ⟨n, hn, U, hU, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨hUB, x, hxU⟩ := mem_nonemptyBasis.mp hU
    have hT := hd.metricTopologicalSpace_isTopologicalSpace
    have hUopen := hB.mem_topology hUB
    obtain ⟨y, hy⟩ := (hG.2 n hn).2 x (hT.member_subset_space hUopen x hxU) U
      (IsNeighborhood.of_open hT hUopen hxU)
    have hGopen := range_subset_of_mem_function hG.1 _ (value_mem_range hG.1 hn)
    obtain ⟨W, hWB, hyW, hSub, hSmall⟩ :=
      hd.exists_basis_refinement_closure_small hB (hT.inter_mem hUopen hGopen) hy (hε n hn)
    exact ⟨W, hWB, ⟨y, hyW⟩, by simpa using hSub, by simpa using hSmall⟩
  obtain ⟨f, hf, hSelect⟩ := exists_leastCodeSelector he heInj hR hTotal
  refine ⟨f, hf, fun n hn U hU ↦ ?_⟩
  have hp : ⟨n, U⟩ₖ ∈ (ω : V) ×ˢ nonemptyBasis B := kpair_mem_iff.mpr ⟨hn, hU⟩
  have h := hSelect _ hp
  have hWB := range_subset_of_mem_function hf _ (value_mem_range hf hp)
  exact ⟨mem_nonemptyBasis.mpr ⟨hWB, h.1⟩, by simpa [R] using h.2⟩

/-- **Baire category theorem** (in `ZF`): every Polish metric space is a Baire space.

- [Jec03, Theorem 4.2]
-/
theorem IsPolishMetricOn.isBaireSpace {d X : V} (hd : IsPolishMetricOn d X) :
    IsBaireSpace (metricTopologicalSpace d X) := by
  intro G hG
  have hT := hd.1.1.metricTopologicalSpace_isTopologicalSpace
  obtain ⟨B, ⟨e, he, heInj⟩, hB⟩ := hd.secondCountable
  obtain ⟨D, ⟨k, hk, hkInj⟩, hDense⟩ := hd.2
  have hH : ∀ U ∈ nonemptyBasis B,
      U ∈ Topology.topology (metricTopologicalSpace d X) ∧ IsNonempty U := fun U hU ↦
    ⟨hB.mem_topology (mem_nonemptyBasis.mp hU).1, (mem_nonemptyBasis.mp hU).2⟩
  obtain ⟨g, hg, hSelect⟩ := exists_densePointSelector hT hDense hk hkInj hH
  obtain ⟨ε, hPos, hScale⟩ := exists_positive_shrinking_scale (V := V)
  obtain ⟨f, _, hRefine⟩ := exists_baireRefinementSelector hd.1.1 hB he heInj hG hPos
  refine ⟨fun x hx ↦ (mem_countableIntersection.mp hx).1, fun x _ N hN ↦ ?_⟩
  obtain ⟨_, O, hO, hxO, hON⟩ := hN
  obtain ⟨U, hUB, hxU, hUO⟩ := hB.exists_subset_of_open hO hxO
  have hU : U ∈ nonemptyBasis B := mem_nonemptyBasis.mpr ⟨hUB, ⟨x, hxU⟩⟩
  obtain ⟨b, hb, hbZero, hbStep⟩ :=
    exists_indexedIteration hU fun n hn W hW ↦ (hRefine n hn W hW).1
  have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ nonemptyBasis B := fun n hn ↦
    range_subset_of_mem_function hb _ (value_mem_range hb hn)
  have hControl : ∀ n ∈ (ω : V),
      closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ (b ‘ n) ∩ (G ‘ n) ∧
      HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) :=
    fun n hn ↦ by rw [hbStep n hn]; exact (hRefine n hn _ (hbMem n hn)).2
  have hStep : ∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n := fun n hn y hy ↦ by
    have hySub := hT.member_subset_space (hB.mem_topology (mem_nonemptyBasis.mp (hbMem (succ n)
      (ω_succ_closed hn))).1)
    have hyCl := subset_closure hT hySub y hy
    exact (mem_inter_iff.mp ((hControl n hn).1 y hyCl)).1
  have hSmall : ∀ δ, realLT realZero δ → ∃ n ∈ (ω : V),
      HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n)) := fun δ hδ ↦ by
    obtain ⟨n, hn, hεδ⟩ := hScale δ hδ
    refine ⟨succ n, ω_succ_closed hn, fun y hy z hz ↦ ?_⟩
    have h1 := (hControl n hn).2 y hy z hz
    exact lt_trans (α := RealSet V) (a := ⟨_, h1.1⟩) (b := ⟨_, h1.2.1⟩) (c := ⟨_, hδ.2.1⟩) h1 hεδ
  obtain ⟨s, hs, hPts⟩ := exists_points_in_neighborhoodSequence hDense.1 hg hSelect hb
  obtain ⟨z, hzLim⟩ := hd.1.2 s (points_in_nestedSequence_isCauchy hd.1.1 hs hPts hStep hSmall)
  have hzC := hzLim.mem_closures_of_nestedSequence hT hPts hStep
  have hzU : z ∈ U := by
    rw [← hbZero]
    exact (mem_inter_iff.mp
      ((hControl 0 zero_mem_ω).1 z (hzC (succ 0) (ω_succ_closed zero_mem_ω)))).1
  refine ⟨z, mem_inter_iff.mpr ⟨hON z (hUO z hzU),
    mem_countableIntersection.mpr ⟨hzLim.2.1, fun n hn ↦
      (mem_inter_iff.mp ((hControl n hn).1 z (hzC (succ n) (ω_succ_closed hn)))).2⟩⟩⟩

/-- Every countable intersection of dense open sets in a Polish metric space is dense. -/
lemma IsPolishMetricOn.dense_countableIntersection {d X G : V}
    (hd : IsPolishMetricOn d X) (hG : IsDenseOpenSequence (metricTopologicalSpace d X) G) :
    IsDense (metricTopologicalSpace d X) (countableIntersection (metricTopologicalSpace d X) G) :=
  hd.isBaireSpace G hG

/-- Every Polish metric space is a Baire space, in `ZF`. -/
theorem IsPolishMetricSpace.isBaireSpace {M : V} (hM : IsPolishMetricSpace M) :
    IsBaireSpace (Metric.topologicalSpace M) :=
  IsPolishMetricOn.isBaireSpace hM

/-- A countable intersection of dense open subsets of a nonempty Polish metric space is nonempty. -/
lemma IsPolishMetricSpace.nonempty_countableIntersection {M G : V}
    (hM : IsPolishMetricSpace M) (hG : IsDenseOpenSequence (Metric.topologicalSpace M) G)
    (hNonempty : IsNonempty (Metric.space M)) :
    IsNonempty (countableIntersection (Metric.topologicalSpace M) G) := by
  have hT := Metric.topologicalSpace_isTopologicalSpace hM.1.1
  obtain ⟨x, hx⟩ := hNonempty.nonempty
  have hxSpace : x ∈ Topology.space (Metric.topologicalSpace M) := by
    simpa [Metric.topologicalSpace] using hx
  obtain ⟨y, hy⟩ := (hM.isBaireSpace G hG).2 x hxSpace (Topology.space (Metric.topologicalSpace M))
    (IsNeighborhood.of_open hT hT.space_mem_topology hxSpace)
  exact ⟨y, (mem_inter_iff.mp hy).2⟩

end FFL.FirstOrder.SetTheory
