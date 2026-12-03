module

public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseSemantics
public import Foundation.FirstOrder.SetTheory.Regularity.Recursion

/-!
# Check-Names and Δ₀/Σ₁ Absoluteness in V^B

Canonical check-name embedding `x ↦ x̌` into `V^B`, bounded quantifier evaluation,
and Δ₀/Σ₁ absoluteness between `V` and `V^B`.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Bounded Quantifier Laws, Canonical Check Names (`x̌`), and `Δ₀` / `Σ₁` Absoluteness in `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free):
1. **Bounded quantifier formulas in `V^B`** (`vbFormulaVal_membershipBex_isFamilyJoin`,
   `vbFormulaVal_membershipBall_isFamilyMeet`): for any `u ∈ V^B` (`u = t.val (M := V) e ε`) and any
   formula `φ`:
   - `⟦∃ w ∈ u, φ(w)⟧^{V^B} = ⋁_{x ∈ dom u} (u(x) ∧ ⟦φ(x)⟧^{V^B})`,
   - `⟦∀ w ∈ u, φ(w)⟧^{V^B} = ⋀_{x ∈ dom u} (c(u(x)) ∨ ⟦φ(x)⟧^{V^B})`.
2. **Canonical check-name embedding `vbCheck o : V → V`** (`x ↦ x̌`) by membership recursion:
   - `vbCheck_empty`: `∅̌ = ∅`,
   - `mem_domain_vbCheck_iff`: `dom(x̌) = {y̌ | y ∈ x}`,
   - `vbCheck_apply`: `∀ t ∈ dom(x̌), x̌ ‘ t = o`,
   - `vbCheck_inBooleanUniverse`: `∀ x, InBooleanUniverse B (vbCheck o x)`.
3. **Atomic and membership-bounded (`Δ₀`) absoluteness**:
   - Atomic two-valuedness (`vbMemVal_vbCheck_of_mem`, `vbMemVal_vbCheck_of_not_mem`,
     `vbEqVal_vbCheck_of_eq`, `vbEqVal_vbCheck_of_ne`): `‖x̌ ∈ y̌‖ = o` if `x ∈ y` else `z`, and
     `‖x̌ = y̌‖ = o` if `x = y` else `z`.
   - `IsMembershipBounded.vbFormulaVal_check_twoValued` and
     `IsMembershipBounded.eval_iff_vbFormulaVal_check_eq_one`: every membership-bounded (`Δ₀`)
     formula evaluates on check names to `o` if true in `V` and to `z` if false in `V`; hence
     `V ⊨ φ(e, ε) ↔ ⟦φ(ě, ε̌)⟧^{V^B} = o`.
4. **`Σ₁` upward absoluteness (and `Π₁` downward absoluteness)**:
   - `IsSigmaOneSyntactic.vbFormulaVal_check_upward`: every syntactic `Σ₁` formula (built from
     `IsMembershipBounded` using `⋏`, `⋎`, `membershipBex`, `membershipBall`, and `∃¹`) that holds
     in `V` evaluates on check names to `o` in `V^B`.
   - `IsLevyNormal.vbFormulaVal_check_sigma_one_upward`: specialization to the repository's strict
     `IsLevyNormal 𝚺 1` normal forms.
   - `IsLevyNormal.vbFormulaVal_check_pi_one_downward`: dual downward absoluteness for
     `IsLevyNormal 𝚷 1`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Bounded Quantifier Join and Meet Laws in `V^B` -/

private theorem vb_semiterm_val_inVB {ξ : Type*} {n : ℕ} {B : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    InBooleanUniverse B (t.val (M := V) e ε) := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

/-- Existential bounded quantification in `V^B`: for `u = t.val (M := V) e ε ∈ V^B`,
`⟦∃ w ∈ u, φ(w, e)⟧^{V^B}` is the least upper bound over `x ∈ domain u` of
`m ‘ ⟨u ‘ x, ⟦φ(x, e)⟧^{V^B}⟩ₖ`. -/
theorem vbFormulaVal_membershipBex_isFamilyJoin {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    let u := t.val (M := V) e ε
    IsBooleanFamilyJoin B m c z (domain u)
      (fun x ↦ m ‘ ⟨u ‘ x, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ)
      (vbFormulaVal B j m c z o e ε (membershipBex t φ)) := by
  have hB := hComp.1
  let u := t.val (M := V) e ε
  have hu : InBooleanUniverse B u := vb_semiterm_val_inVB t he hε
  let body : Semiformula ℒₛₑₜ ξ (n + 1) :=
    Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift t] ⋏ φ
  have hJoin := vbFormulaVal_exs_isClassJoin hComp he hε body
  have hBodyEq (w : V) :
      vbFormulaVal B j m c z o (w :> e) ε body =
        m ‘ ⟨vbMemVal B j m c z w u, vbFormulaVal B j m c z o (w :> e) ε φ⟩ₖ := by
    change m ‘ ⟨vbMemVal B j m c z ((#0 : Semiterm ℒₛₑₜ ξ (n + 1)).val (M := V) (w :> e) ε)
                                   ((Rew.bShift t).val (M := V) (w :> e) ε),
                vbFormulaVal B j m c z o (w :> e) ε φ⟩ₖ = _
    simp [u, Semiterm.val_bShift]
  refine ⟨hJoin.1, ?_, ?_⟩
  · -- Upper bound over `domain u`:
    intro x hx
    have hxV := inBooleanUniverse_of_mem_domain hu hx
    have huxB := vbVal_mem_carrier hu hx
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hxV he i) hε φ
    have hM := vbMemVal_mem hComp hxV hu
    have hStep1 : ⟨m ‘ ⟨u ‘ x, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ,
        m ‘ ⟨vbMemVal B j m c z x u, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ⟩ₖ ∈
        booleanOrder B m c z :=
      hB.meet_mono huxB hM hφxB hφxB (vbMemVal_ge_val hComp hu hx) (hB.order_refl hφxB)
    have hInst := hJoin.2.1 x hxV
    dsimp only at hInst
    rw [hBodyEq x] at hInst
    exact hB.order_trans (hB.meet_mem huxB hφxB) (hB.meet_mem hM hφxB) hJoin.1 hStep1 hInst
  · -- Least upper bound:
    intro d hd hUb
    apply hJoin.2.2 d hd
    intro w hw
    dsimp only
    rw [hBodyEq w]
    have hφwB := vbFormulaVal_mem hComp (e := w :> e) (fun i ↦ Fin.cases hw he i) hε φ
    apply meet_vbMemVal_le_of_domain hComp hw hu hφwB hd
    intro x hx
    have hxV := inBooleanUniverse_of_mem_domain hu hx
    have hEqB := vbEqVal_mem hComp hw hxV
    have huxB := vbVal_mem_carrier hu hx
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hxV he i) hε φ
    have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w x, u ‘ x⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε φ⟩ₖ =
        m ‘ ⟨u ‘ x, m ‘ ⟨vbEqVal B j m c z w x, vbFormulaVal B j m c z o (w :> e) ε φ⟩ₖ⟩ₖ := by
      rw [hB.meet_comm hEqB huxB, hB.meet_assoc huxB hEqB hφwB]
    rw [hRearr]
    have hStep1 := hB.meet_mono huxB huxB (hB.meet_mem hEqB hφwB) hφxB
      (hB.order_refl huxB) (vbFormulaVal_congr_head hComp he hε hw hxV φ)
    exact hB.order_trans (hB.meet_mem huxB (hB.meet_mem hEqB hφwB))
      (hB.meet_mem huxB hφxB) hd hStep1 (hUb x hx)

/-- Universal bounded quantification in `V^B`: for `u = t.val (M := V) e ε ∈ V^B`,
`⟦∀ w ∈ u, φ(w, e)⟧^{V^B}` is the greatest lower bound over `x ∈ domain u` of
`j ‘ ⟨c ‘ (u ‘ x), ⟦φ(x, e)⟧^{V^B}⟩ₖ`. -/
theorem vbFormulaVal_membershipBall_isFamilyMeet {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    let u := t.val (M := V) e ε
    IsBooleanFamilyMeet B m c z (domain u)
      (fun x ↦ j ‘ ⟨c ‘ (u ‘ x), vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ)
      (vbFormulaVal B j m c z o e ε (membershipBall t φ)) := by
  have hB := hComp.1
  let u := t.val (M := V) e ε
  have hu : InBooleanUniverse B u := vb_semiterm_val_inVB t he hε
  have hBex := vbFormulaVal_membershipBex_isFamilyJoin hComp he hε t (∼φ)
  have hNegBall : vbFormulaVal B j m c z o e ε (membershipBex t (∼φ)) =
      c ‘ (vbFormulaVal B j m c z o e ε (membershipBall t φ)) := by
    simpa [membershipBall, membershipBex] using
      vbFormulaVal_neg hComp he hε (membershipBall t φ)
  have hBallB := vbFormulaVal_mem hComp he hε (membershipBall t φ)
  have hTermB : ∀ x ∈ domain u,
      m ‘ ⟨u ‘ x, vbFormulaVal B j m c z o (x :> e) ε (∼φ)⟩ₖ ∈ B := by
    intro x hx
    have hxV := inBooleanUniverse_of_mem_domain hu hx
    exact hB.meet_mem (vbVal_mem_carrier hu hx)
      (vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hxV he i) hε (∼φ))
  have hMeetC := (hB.isBooleanFamilyJoin_compl_iff hTermB hBex.1).mp hBex
  rw [hNegBall, hB.compl_involutive hBallB] at hMeetC
  have hTermEq (x : V) (hx : x ∈ domain u) :
      c ‘ (m ‘ ⟨u ‘ x, vbFormulaVal B j m c z o (x :> e) ε (∼φ)⟩ₖ) =
        j ‘ ⟨c ‘ (u ‘ x), vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ := by
    have hxV := inBooleanUniverse_of_mem_domain hu hx
    have huxB := vbVal_mem_carrier hu hx
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hxV he i) hε φ
    rw [vbFormulaVal_neg hComp (e := x :> e) (fun i ↦ Fin.cases hxV he i) hε φ,
      hB.deMorgan_meet huxB (hB.compl_mem hφxB), hB.compl_involutive hφxB]
  refine ⟨hMeetC.1, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [← hTermEq x hx]
    exact hMeetC.2.1 x hx
  · intro d hd hLow
    apply hMeetC.2.2 d hd
    intro x hx
    dsimp only
    rw [hTermEq x hx]
    exact hLow x hx

/-! ### Part 2: Canonical Check-Name Embedding `x ↦ x̌` (`vbCheck`) -/

/-- The recursion step `g ↦ range g ×ˢ {o}` for building canonical check names `x ↦ x̌`. -/
noncomputable def vbCheckStep (o g : V) : V := range g ×ˢ {o}

instance vbCheckStep.definable (o : V) : ℒₛₑₜ-function₁[V] (vbCheckStep o) := by
  unfold vbCheckStep
  definability

/-- Canonical check-name embedding `vbCheck o : V → V` (`x ↦ x̌`) defined by membership recursion:
`∅̌ = ∅` and `x̌ = { ⟨y̌, o⟩ₖ | y ∈ x }`. -/
noncomputable def vbCheck (o : V) : V → V :=
  membershipRecursion (vbCheckStep o) (vbCheckStep.definable o)

instance vbCheck.definable (o : V) : ℒₛₑₜ-function₁[V] (vbCheck o) :=
  membershipRecursion.definable (vbCheckStep o) (vbCheckStep.definable o)

theorem vbCheck_eq (o x : V) :
    vbCheck o x = range (classFunctionRestriction (vbCheck o) (vbCheck.definable o) x) ×ˢ {o} :=
  membershipRecursion_eq (vbCheckStep o) (vbCheckStep.definable o) x

@[simp] theorem kpair_mem_vbCheck_iff {o x t b : V} :
    ⟨t, b⟩ₖ ∈ vbCheck o x ↔ (∃ y ∈ x, t = vbCheck o y) ∧ b = o := by
  rw [vbCheck_eq, kpair_mem_iff, mem_range_iff]
  simp only [mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨hyx, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
    exact ⟨⟨y, hyx, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hyx, rfl⟩, rfl⟩
    exact ⟨⟨y, kpair_mem_classFunctionRestriction.mpr ⟨hyx, rfl⟩⟩, rfl⟩

/-- The empty set maps to the empty set: `vbCheck o ∅ = ∅`. -/
@[simp] theorem vbCheck_empty (o : V) : vbCheck o (∅ : V) = ∅ := by
  ext p
  simp only [not_mem_empty, iff_false]
  intro hp
  rw [vbCheck_eq] at hp
  obtain ⟨t, ht, b, _, rfl⟩ := mem_prod_iff.mp hp
  obtain ⟨y, hy⟩ := mem_range_iff.mp ht
  exact not_mem_empty (kpair_mem_classFunctionRestriction.mp hy).1

/-- The domain of `x̌` consists exactly of `{y̌ | y ∈ x}`. -/
@[simp] theorem mem_domain_vbCheck_iff {o x t : V} :
    t ∈ domain (vbCheck o x) ↔ ∃ y ∈ x, t = vbCheck o y := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨b, hb⟩
    exact (kpair_mem_vbCheck_iff.mp hb).1
  · rintro ⟨y, hy, rfl⟩
    exact ⟨o, kpair_mem_vbCheck_iff.mpr ⟨⟨y, hy, rfl⟩, rfl⟩⟩

/-- For any `B` containing `o`, `vbCheck o x` is a function from `domain (vbCheck o x)` into `B`. -/
theorem vbCheck_mem_function {B o : V} (ho : o ∈ B) (x : V) :
    vbCheck o x ∈ B ^ (domain (vbCheck o x)) := by
  apply mem_function.intro
  · intro p hp
    rw [vbCheck_eq] at hp
    obtain ⟨t, ht, b, hb, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨y, hy⟩ := mem_range_iff.mp ht
    obtain ⟨hyx, rfl⟩ := kpair_mem_classFunctionRestriction.mp hy
    have hbo : b = o := by simpa using hb
    subst hbo
    exact kpair_mem_iff.mpr ⟨mem_domain_vbCheck_iff.mpr ⟨y, hyx, rfl⟩, ho⟩
  · intro t ht
    refine ExistsUnique.intro o ?_ ?_
    · exact kpair_mem_vbCheck_iff.mpr ⟨mem_domain_vbCheck_iff.mp ht, rfl⟩
    · intro b hb
      exact (kpair_mem_vbCheck_iff.mp hb).2

/-- Every element in the domain of `x̌` evaluates to `o`: `(vbCheck o x) ‘ t = o`. -/
theorem vbCheck_apply {o x t : V} (ht : t ∈ domain (vbCheck o x)) :
    (vbCheck o x) ‘ t = o :=
  value_eq_of_kpair_mem (vbCheck_mem_function (B := {o}) (by simp) x)
    (kpair_mem_vbCheck_iff.mpr ⟨mem_domain_vbCheck_iff.mp ht, rfl⟩)

/-- Every canonical check name `vbCheck o x` lies in `V^B` (`InBooleanUniverse B`). -/
theorem vbCheck_inBooleanUniverse {B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o) :
    ∀ x : V, InBooleanUniverse B (vbCheck o x) := by
  let := InBooleanUniverse.definable B
  let := vbCheck.definable o
  apply membership_induction (P := fun x ↦ InBooleanUniverse B (vbCheck o x)) (by definability)
  intro x ih
  let := vbRank.definable B
  let R : V := repl (fun y ↦ vbRank B (vbCheck o y)) (by definability) x
  have hR : ∀ γ, γ ∈ R ↔ ∃ y ∈ x, γ = vbRank B (vbCheck o y) :=
    fun _ ↦ repl_spec (by definability)
  have hRord : ∀ γ ∈ R, IsOrdinal γ := by
    intro γ hγ
    obtain ⟨y, _, rfl⟩ := (hR γ).mp hγ
    exact vbRank_isOrdinal B (vbCheck o y)
  have hα : IsOrdinal (⋃ˢ R) := IsOrdinal.sUnion hRord
  have hDomSub : domain (vbCheck o x) ⊆ vbStage B (succ (⋃ˢ R)) := by
    intro t ht
    obtain ⟨y, hyx, rfl⟩ := mem_domain_vbCheck_iff.mp ht
    have hRankOrd : IsOrdinal (vbRank B (vbCheck o y)) := vbRank_isOrdinal B (vbCheck o y)
    have hRankMem : vbRank B (vbCheck o y) ∈ R := (hR _).mpr ⟨y, hyx, rfl⟩
    have hRankSub : vbRank B (vbCheck o y) ⊆ ⋃ˢ R := subset_sUnion_of_mem hRankMem
    have hSuccSub : succ (vbRank B (vbCheck o y)) ⊆ succ (⋃ˢ R) := by
      intro γ hγ
      rcases mem_succ_iff.mp hγ with rfl | hlt
      · rcases (IsOrdinal.subset_iff (α := vbRank B (vbCheck o y)) (β := ⋃ˢ R)).mp hRankSub with
          hEq | hMem
        · rw [hEq]; exact mem_succ_self _
        · exact mem_succ_iff.mpr (Or.inr hMem)
      · exact mem_succ_iff.mpr (Or.inr (hRankSub γ hlt))
    exact vbStage_mono B (IsOrdinal.succ (α := vbRank B (vbCheck o y)))
      (IsOrdinal.succ (α := ⋃ˢ R)) hSuccSub _ (mem_vbStage_succ_vbRank (ih y hyx))
  have hSuccOrd : IsOrdinal (succ (⋃ˢ R)) := IsOrdinal.succ (α := ⋃ˢ R)
  refine ⟨succ (succ (⋃ˢ R)), IsOrdinal.succ (α := succ (⋃ˢ R)), ?_⟩
  rw [vbStage_succ B hSuccOrd]
  exact mem_vbSuccStep_iff_exists_function.mpr
    ⟨domain (vbCheck o x), hDomSub, vbCheck_mem_function hB.one_mem x⟩

/-! ### Part 3: Atomic and Membership-Bounded (`Δ₀`) Absoluteness -/

/-- If `x = y`, then `‖x̌ = y̌‖ = o`. -/
theorem vbEqVal_vbCheck_of_eq {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hEq : x = y) :
    vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = o := by
  subst hEq
  exact vbEqVal_refl hComp (vbCheck_inBooleanUniverse hComp.1 x)

/-- If `x ∈ y`, then `‖x̌ ∈ y̌‖ = o`. -/
theorem vbMemVal_vbCheck_of_mem {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hMem : x ∈ y) :
    vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = o := by
  have hB := hComp.1
  have hxV := vbCheck_inBooleanUniverse hB x
  have hyV := vbCheck_inBooleanUniverse hB y
  have hDom : vbCheck o x ∈ domain (vbCheck o y) := mem_domain_vbCheck_iff.mpr ⟨x, hMem, rfl⟩
  have hGe := vbMemVal_ge_val hComp hyV hDom
  rw [vbCheck_apply hDom] at hGe
  exact hB.eq_one_of_one_le (vbMemVal_mem hComp hxV hyV) hGe

private theorem vbCheck_atomic_neg {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x y : V,
      (x ∉ y → vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = z) ∧
      (x ≠ y → vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = z) := by
  have hB := hComp.1
  let := vbCheck.definable o
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  apply membership_induction
    (P := fun x ↦ ∀ y : V,
      (x ∉ y → vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = z) ∧
      (x ≠ y → vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = z))
    (by definability)
  intro x ihx
  apply membership_induction
    (P := fun y ↦
      (x ∉ y → vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = z) ∧
      (x ≠ y → vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = z))
    (by definability)
  intro y ihy
  have hxV := vbCheck_inBooleanUniverse hB x
  have hyV := vbCheck_inBooleanUniverse hB y
  refine ⟨?_, ?_⟩
  · -- `x ∉ y → ‖x̌ ∈ y̌‖ = z`
    intro hNotMem
    have hJoin := vbMemVal_isFamilyJoin hComp hxV hyV
    apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
    apply hJoin.2.2 z hB.zero_mem
    intro t ht
    obtain ⟨w, hwy, rfl⟩ := mem_domain_vbCheck_iff.mp ht
    have hxwNe : x ≠ w := fun hEq ↦ hNotMem (hEq ▸ hwy)
    have hEqZero := (ihy w hwy).2 hxwNe
    dsimp only
    rw [hEqZero, vbCheck_apply ht, hB.meet_one hB.zero_mem]
    exact hB.order_refl hB.zero_mem
  · -- `x ≠ y → ‖x̌ = y̌‖ = z`
    intro hNe
    have hExyB := vbEqVal_mem hComp hxV hyV
    apply hB.order_antisymm hExyB hB.zero_mem _ (hB.zero_le hExyB)
    have hNotExt : ¬ (∀ u : V, u ∈ x ↔ u ∈ y) := fun hAll ↦ hNe (mem_ext_iff.mpr hAll)
    push Not at hNotExt
    obtain ⟨w, hw⟩ := hNotExt
    rcases hw with ⟨hwx, hwny⟩ | ⟨hwnx, hwy⟩
    · -- Witness `w ∈ x`, `w ∉ y` -> `‖x̌ = y̌‖ ≤_B ‖x̌ ⊆ y̌‖ ≤_B c(o) ∨ ‖w̌ ∈ y̌‖ = z`.
      have hwDom : vbCheck o w ∈ domain (vbCheck o x) := mem_domain_vbCheck_iff.mpr ⟨w, hwx, rfl⟩
      have hMemZero : vbMemVal B j m c z (vbCheck o w) (vbCheck o y) = z := (ihx w hwx y).1 hwny
      have hSubXY := vbSubVal_mem hComp hxV hyV
      have hSubYX := vbSubVal_mem hComp hyV hxV
      have hEqLeSub : ⟨vbEqVal B j m c z (vbCheck o x) (vbCheck o y),
          vbSubVal B j m c z (vbCheck o x) (vbCheck o y)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_eq_meet_sub hComp hxV hyV]
        exact hB.meet_le_left hSubXY hSubYX
      have hSubLe := (vbSubVal_isFamilyMeet hComp hxV hyV).2.1 (vbCheck o w) hwDom
      dsimp only at hSubLe
      rw [vbCheck_apply hwDom, hMemZero, hB.compl_one, hB.join_self hB.zero_mem] at hSubLe
      exact hB.order_trans hExyB hSubXY hB.zero_mem hEqLeSub hSubLe
    · -- Witness `w ∈ y`, `w ∉ x`: first prove `‖w̌ ∈ x̌‖ = z` using `ihx`, then bound `‖x̌ = y̌‖`.
      have hwV := vbCheck_inBooleanUniverse hB w
      have hMemZero : vbMemVal B j m c z (vbCheck o w) (vbCheck o x) = z := by
        have hJoin := vbMemVal_isFamilyJoin hComp hwV hxV
        apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
        apply hJoin.2.2 z hB.zero_mem
        intro t ht
        obtain ⟨u, hux, rfl⟩ := mem_domain_vbCheck_iff.mp ht
        have huV := vbCheck_inBooleanUniverse hB u
        have huwNe : u ≠ w := fun hEq ↦ hwnx (hEq ▸ hux)
        have hEqZero : vbEqVal B j m c z (vbCheck o w) (vbCheck o u) = z := by
          rw [vbEqVal_symm hComp hwV huV]
          exact (ihx u hux w).2 huwNe
        dsimp only
        rw [hEqZero, vbCheck_apply ht, hB.meet_one hB.zero_mem]
        exact hB.order_refl hB.zero_mem
      have hwDom : vbCheck o w ∈ domain (vbCheck o y) := mem_domain_vbCheck_iff.mpr ⟨w, hwy, rfl⟩
      have hSubXY := vbSubVal_mem hComp hxV hyV
      have hSubYX := vbSubVal_mem hComp hyV hxV
      have hEqLeSub : ⟨vbEqVal B j m c z (vbCheck o x) (vbCheck o y),
          vbSubVal B j m c z (vbCheck o y) (vbCheck o x)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_eq_meet_sub hComp hxV hyV]
        exact hB.meet_le_right hSubXY hSubYX
      have hSubLe := (vbSubVal_isFamilyMeet hComp hyV hxV).2.1 (vbCheck o w) hwDom
      dsimp only at hSubLe
      rw [vbCheck_apply hwDom, hMemZero, hB.compl_one, hB.join_self hB.zero_mem] at hSubLe
      exact hB.order_trans hExyB hSubYX hB.zero_mem hEqLeSub hSubLe

/-- If `x ∉ y`, then `‖x̌ ∈ y̌‖ = z`. -/
theorem vbMemVal_vbCheck_of_not_mem {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hNotMem : x ∉ y) :
    vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = z :=
  (vbCheck_atomic_neg hComp x y).1 hNotMem

/-- If `x ≠ y`, then `‖x̌ = y̌‖ = z`. -/
theorem vbEqVal_vbCheck_of_ne {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hNe : x ≠ y) :
    vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = z :=
  (vbCheck_atomic_neg hComp x y).2 hNe

/-- Exact atomic membership absoluteness: `x ∈ y ↔ ‖x̌ ∈ y̌‖ = o`. -/
theorem mem_iff_vbMemVal_vbCheck_eq_one {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    x ∈ y ↔ vbMemVal B j m c z (vbCheck o x) (vbCheck o y) = o := by
  constructor
  · exact vbMemVal_vbCheck_of_mem hComp
  · intro hOne
    by_contra hNotMem
    exact hComp.1.zero_ne_one ((vbMemVal_vbCheck_of_not_mem hComp hNotMem).symm.trans hOne)

/-- Exact atomic equality absoluteness: `x = y ↔ ‖x̌ = y̌‖ = o`. -/
theorem eq_iff_vbEqVal_vbCheck_eq_one {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    x = y ↔ vbEqVal B j m c z (vbCheck o x) (vbCheck o y) = o := by
  constructor
  · exact vbEqVal_vbCheck_of_eq hComp
  · intro hOne
    by_contra hNe
    exact hComp.1.zero_ne_one ((vbEqVal_vbCheck_of_ne hComp hNe).symm.trans hOne)

private theorem vbCheck_term_val {ξ : Type*} {n : ℕ} (o : V)
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    t.val (M := V) (vbCheck o ∘ e) (vbCheck o ∘ ε) = vbCheck o (t.val (M := V) e ε) := by
  cases t with
  | bvar i => rfl
  | fvar a => rfl
  | func f _ => exact Empty.elim f

private theorem vbCheck_comp_cons {n : ℕ} (o y : V) (e : Fin n → V) :
    (vbCheck o y :> (vbCheck o ∘ e)) = vbCheck o ∘ (y :> e) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- **Two-valued `Δ₀` absoluteness** (pure `ZF`): every membership-bounded formula `φ` evaluates
on canonical check names to `o` when true in `V`, and to `z` when false in `V`. -/
theorem IsMembershipBounded.vbFormulaVal_check_twoValued {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V) :
    (Semiformula.Eval (M := V) e ε φ →
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = o) ∧
    (¬ Semiformula.Eval (M := V) e ε φ →
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = z) := by
  have hB := hComp.1
  induction hφ with
  | verum =>
    exact ⟨fun _ ↦ rfl, fun h ↦ False.elim (h trivial)⟩
  | falsum =>
    exact ⟨fun h ↦ False.elim h, fun _ ↦ rfl⟩
  | rel r v =>
    cases r with
    | eq =>
      change ((v 0).val (M := V) e ε = (v 1).val (M := V) e ε → _) ∧
        (¬ ((v 0).val (M := V) e ε = (v 1).val (M := V) e ε) → _)
      simp only [vbFormulaVal_rel_eq, vbCheck_term_val]
      exact ⟨vbEqVal_vbCheck_of_eq hComp, vbEqVal_vbCheck_of_ne hComp⟩
    | mem =>
      change ((v 0).val (M := V) e ε ∈ (v 1).val (M := V) e ε → _) ∧
        (¬ ((v 0).val (M := V) e ε ∈ (v 1).val (M := V) e ε) → _)
      simp only [vbFormulaVal_rel_mem, vbCheck_term_val]
      exact ⟨vbMemVal_vbCheck_of_mem hComp, vbMemVal_vbCheck_of_not_mem hComp⟩
  | nrel r v =>
    cases r with
    | eq =>
      change ((v 0).val (M := V) e ε ≠ (v 1).val (M := V) e ε → _) ∧
        (¬ ((v 0).val (M := V) e ε ≠ (v 1).val (M := V) e ε) → _)
      simp only [vbFormulaVal_nrel_eq, vbCheck_term_val]
      refine ⟨fun hNe ↦ ?_, fun hNotNe ↦ ?_⟩
      · rw [vbEqVal_vbCheck_of_ne hComp hNe, hB.compl_zero]
      · push Not at hNotNe
        rw [vbEqVal_vbCheck_of_eq hComp hNotNe, hB.compl_one]
    | mem =>
      change ((v 0).val (M := V) e ε ∉ (v 1).val (M := V) e ε → _) ∧
        (¬ ((v 0).val (M := V) e ε ∉ (v 1).val (M := V) e ε) → _)
      simp only [vbFormulaVal_nrel_mem, vbCheck_term_val]
      refine ⟨fun hNotMem ↦ ?_, fun hNotNotMem ↦ ?_⟩
      · rw [vbMemVal_vbCheck_of_not_mem hComp hNotMem, hB.compl_zero]
      · push Not at hNotNotMem
        rw [vbMemVal_vbCheck_of_mem hComp hNotNotMem, hB.compl_one]
  | @and n' φ ψ _ _ ihφ ihψ =>
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) φ
    have hψB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) ψ
    simp only [vbFormulaVal_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨h1, h2⟩
      rw [(ihφ e).1 h1, (ihψ e).1 h2, hB.meet_self hB.one_mem]
    · intro hNot
      by_cases h1 : Semiformula.Eval (M := V) e ε φ
      · have h2 : ¬ Semiformula.Eval (M := V) e ε ψ := fun h2 ↦ hNot ⟨h1, h2⟩
        rw [(ihψ e).2 h2, hB.meet_zero hφB]
      · rw [(ihφ e).2 h1, hB.meet_comm hB.zero_mem hψB, hB.meet_zero hψB]
  | @or n' φ ψ _ _ ihφ ihψ =>
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) φ
    have hψB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) ψ
    simp only [vbFormulaVal_or]
    refine ⟨?_, ?_⟩
    · rintro (h1 | h2)
      · rw [(ihφ e).1 h1, hB.join_comm hB.one_mem hψB, hB.join_one hψB]
      · rw [(ihψ e).1 h2, hB.join_one hφB]
    · intro hNot
      have h1 : ¬ Semiformula.Eval (M := V) e ε φ := fun h1 ↦ hNot (Or.inl h1)
      have h2 : ¬ Semiformula.Eval (M := V) e ε ψ := fun h2 ↦ hNot (Or.inr h2)
      rw [(ihφ e).2 h1, (ihψ e).2 h2, hB.join_self hB.zero_mem]
  | @bex n' t φ _ ih =>
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hJoin := vbFormulaVal_membershipBex_isFamilyJoin hComp heVB hεVB t φ
    rw [vbCheck_term_val] at hJoin
    simp only [eval_membershipBex]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hyt, hφy⟩
      have hyDom : vbCheck o y ∈ domain (vbCheck o (t.val (M := V) e ε)) :=
        mem_domain_vbCheck_iff.mpr ⟨y, hyt, rfl⟩
      have hInst := hJoin.2.1 (vbCheck o y) hyDom
      dsimp only at hInst
      rw [vbCheck_apply hyDom, vbCheck_comp_cons, (ih (y :> e)).1 hφy,
        hB.meet_self hB.one_mem] at hInst
      exact hB.eq_one_of_one_le hJoin.1 hInst
    · intro hNot
      push Not at hNot
      apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
      apply hJoin.2.2 z hB.zero_mem
      intro x hx
      obtain ⟨y, hyt, rfl⟩ := mem_domain_vbCheck_iff.mp hx
      dsimp only
      rw [vbCheck_apply hx, vbCheck_comp_cons, (ih (y :> e)).2 (hNot y hyt),
        hB.meet_zero hB.one_mem]
      exact hB.order_refl hB.zero_mem
  | @ball n' t φ _ ih =>
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp heVB hεVB t φ
    rw [vbCheck_term_val] at hMeet
    simp only [eval_membershipBall]
    refine ⟨?_, ?_⟩
    · intro hAll
      apply hB.eq_one_of_one_le hMeet.1
      apply hMeet.2.2 o hB.one_mem
      intro x hx
      obtain ⟨y, hyt, rfl⟩ := mem_domain_vbCheck_iff.mp hx
      dsimp only
      rw [vbCheck_apply hx, vbCheck_comp_cons, (ih (y :> e)).1 (hAll y hyt),
        hB.compl_one, hB.join_one hB.zero_mem]
      exact hB.order_refl hB.one_mem
    · intro hNot
      push Not at hNot
      obtain ⟨y, hyt, hNotφ⟩ := hNot
      have hyDom : vbCheck o y ∈ domain (vbCheck o (t.val (M := V) e ε)) :=
        mem_domain_vbCheck_iff.mpr ⟨y, hyt, rfl⟩
      have hInst := hMeet.2.1 (vbCheck o y) hyDom
      dsimp only at hInst
      rw [vbCheck_apply hyDom, vbCheck_comp_cons, (ih (y :> e)).2 hNotφ,
        hB.compl_one, hB.join_self hB.zero_mem] at hInst
      exact hB.order_antisymm hMeet.1 hB.zero_mem hInst (hB.zero_le hMeet.1)

/-- **`Δ₀` absoluteness between `V` and `V^B`** (pure `ZF`): a membership-bounded formula `φ`
holds in `V` for parameters `(e, ε)` if and only if its Boolean valuation in `V^B` at the
canonical check names `(ě, ε̌)` equals `o`. -/
theorem IsMembershipBounded.eval_iff_vbFormulaVal_check_eq_one {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε φ ↔
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = o := by
  have hTwo := hφ.vbFormulaVal_check_twoValued hComp e ε
  constructor
  · exact hTwo.1
  · intro hOne
    by_contra hNot
    exact hComp.1.zero_ne_one ((hTwo.2 hNot).symm.trans hOne)

/-- Negative form of `Δ₀` absoluteness: `¬ (V ⊨ φ(e, ε)) ↔ ⟦φ(ě, ε̌)⟧^{V^B} = z`. -/
theorem IsMembershipBounded.not_eval_iff_vbFormulaVal_check_eq_zero {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V) :
    ¬ Semiformula.Eval (M := V) e ε φ ↔
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = z := by
  have hTwo := hφ.vbFormulaVal_check_twoValued hComp e ε
  constructor
  · exact hTwo.2
  · intro hZero hTrue
    exact hComp.1.zero_ne_one (hZero.symm.trans (hTwo.1 hTrue))

/-! ### Part 4: `Σ₁` Upward Absoluteness (and `Π₁` Downward Absoluteness) -/

/-- General syntactic `Σ₁` fragment closed under `IsMembershipBounded`, conjunction, disjunction,
bounded quantifiers (`membershipBex`, `membershipBall`), and unbounded existential quantifiers
(`∃¹`). -/
inductive IsSigmaOneSyntactic {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | bounded {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsSigmaOneSyntactic φ
  | and {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSigmaOneSyntactic φ → IsSigmaOneSyntactic ψ → IsSigmaOneSyntactic (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ n} :
      IsSigmaOneSyntactic φ → IsSigmaOneSyntactic ψ → IsSigmaOneSyntactic (φ ⋎ ψ)
  | bex {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsSigmaOneSyntactic φ → IsSigmaOneSyntactic (membershipBex t φ)
  | ball {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsSigmaOneSyntactic φ → IsSigmaOneSyntactic (membershipBall t φ)
  | exs {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsSigmaOneSyntactic φ → IsSigmaOneSyntactic (∃¹ φ)

/-- **`Σ₁` upward absoluteness** for all syntactic `Σ₁` formulas (pure `ZF`): if `φ` holds in `V`
for parameters `(e, ε)`, then its Boolean valuation in `V^B` at `(ě, ε̌)` equals `o`. -/
theorem IsSigmaOneSyntactic.vbFormulaVal_check_upward {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsSigmaOneSyntactic φ)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε φ →
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = o := by
  have hB := hComp.1
  induction hφ with
  | bounded hBdd =>
    exact (hBdd.eval_iff_vbFormulaVal_check_eq_one hComp e ε).mp
  | and _ _ ihφ ihψ =>
    rintro ⟨h1, h2⟩
    simp only [vbFormulaVal_and, ihφ e h1, ihψ e h2, hB.meet_self hB.one_mem]
  | @or n' φ ψ _ _ ihφ ihψ =>
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) φ
    have hψB := vbFormulaVal_mem hComp (e := vbCheck o ∘ e) (ε := vbCheck o ∘ ε)
      (fun i ↦ vbCheck_inBooleanUniverse hB (e i))
      (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)) ψ
    rintro (h1 | h2)
    · rw [vbFormulaVal_or, ihφ e h1, hB.join_comm hB.one_mem hψB, hB.join_one hψB]
    · rw [vbFormulaVal_or, ihψ e h2, hB.join_one hφB]
  | @bex n' t φ _ ih =>
    intro hEx
    obtain ⟨y, hyt, hφy⟩ := (eval_membershipBex e ε t φ).mp hEx
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hJoin := vbFormulaVal_membershipBex_isFamilyJoin hComp heVB hεVB t φ
    rw [vbCheck_term_val] at hJoin
    have hyDom : vbCheck o y ∈ domain (vbCheck o (t.val (M := V) e ε)) :=
      mem_domain_vbCheck_iff.mpr ⟨y, hyt, rfl⟩
    have hInst := hJoin.2.1 (vbCheck o y) hyDom
    dsimp only at hInst
    rw [vbCheck_apply hyDom, vbCheck_comp_cons, ih (y :> e) hφy,
      hB.meet_self hB.one_mem] at hInst
    exact hB.eq_one_of_one_le hJoin.1 hInst
  | @ball n' t φ _ ih =>
    intro hAll
    have hAll' := (eval_membershipBall e ε t φ).mp hAll
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp heVB hεVB t φ
    rw [vbCheck_term_val] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro x hx
    obtain ⟨y, hyt, rfl⟩ := mem_domain_vbCheck_iff.mp hx
    dsimp only
    rw [vbCheck_apply hx, vbCheck_comp_cons, ih (y :> e) (hAll' y hyt),
      hB.compl_one, hB.join_one hB.zero_mem]
    exact hB.order_refl hB.one_mem
  | @exs n' φ _ ih =>
    intro hEx
    obtain ⟨y, hφy⟩ := Semiformula.eval_ex.mp hEx
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hInst := vbFormulaVal_inst_le_exs hComp heVB hεVB φ (vbCheck_inBooleanUniverse hB y)
    rw [vbCheck_comp_cons, ih (y :> e) hφy] at hInst
    exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp heVB hεVB (∃¹ φ)) hInst

/-- **`Σ₁` upward absoluteness for Levy normal forms** (`IsLevyNormal 𝚺 1`, pure `ZF`):
if `φ` is a `Σ₁` formula and holds in `V` for `(e, ε)`, then `⟦φ(ě, ε̌)⟧^{V^B} = o`. -/
theorem IsLevyNormal.vbFormulaVal_check_sigma_one_upward {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsLevyNormal 𝚺 1 φ)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε φ →
      vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = o := by
  cases hφ with
  | sigma hψ =>
    exact (IsSigmaOneSyntactic.exs
      (.bounded (IsLevyNormal.zero_iff.mp hψ))).vbFormulaVal_check_upward hComp e ε

/-- Dual **`Π₁` downward absoluteness** (`IsLevyNormal 𝚷 1`, pure `ZF`):
if `φ` is a `Π₁` formula and `⟦φ(ě, ε̌)⟧^{V^B} = o`, then `φ` holds in `V` for `(e, ε)`. -/
theorem IsLevyNormal.vbFormulaVal_check_pi_one_downward {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} (hφ : IsLevyNormal 𝚷 1 φ)
    (e : Fin n → V) (ε : ξ → V) :
    vbFormulaVal B j m c z o (vbCheck o ∘ e) (vbCheck o ∘ ε) φ = o →
      Semiformula.Eval (M := V) e ε φ := by
  have hB := hComp.1
  cases hφ with
  | pi hψ =>
    intro hOne
    apply Semiformula.eval_all.mpr
    intro y
    have heVB : ∀ i, InBooleanUniverse B ((vbCheck o ∘ e) i) :=
      fun i ↦ vbCheck_inBooleanUniverse hB (e i)
    have hεVB : ∀ a, InBooleanUniverse B ((vbCheck o ∘ ε) a) :=
      fun a ↦ vbCheck_inBooleanUniverse hB (ε a)
    have hInst := (vbFormulaVal_all_eq_one_iff hComp heVB hεVB _).mp hOne (vbCheck o y)
      (vbCheck_inBooleanUniverse hB y)
    rw [vbCheck_comp_cons] at hInst
    exact ((IsLevyNormal.zero_iff.mp hψ).eval_iff_vbFormulaVal_check_eq_one hComp (y :> e) ε).mpr
      hInst

end FFL.FirstOrder.SetTheory
