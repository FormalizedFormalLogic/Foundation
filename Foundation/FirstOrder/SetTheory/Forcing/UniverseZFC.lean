module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Forcing.CheckName
public import Foundation.FirstOrder.SetTheory.Forcing.Fullness
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Mathlib.Tactic.FinCases

/-!
# Verification of Z, ZF, and ZFC in V^B

Verification of every axiom of `Z`, Replacement/Collection (`ZF`), and the Axiom of
Choice (`ZFC`, when the ground model satisfies AC) in `V^B`.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## BooleanUniverseZ -/

namespace FFL.FirstOrder.SetTheory

/-! ### Zermelo Set Theory (`𝗭`) in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free), we prove that every axiom of Zermelo set theory `𝗭` evaluates to `o` in `V^B`:
1. **Empty set** (`vbModels_empty`): witnessed by `∅ ∈ V^B`.
2. **Extensionality** (`vbModels_extentionality`, already proved in `BooleanUniverseFullness`).
3. **Separation** (`vbSep`, `vbMemVal_vbSep`, `vbModels_separationSchema`): for `x ∈ V^B` and a
   formula `ψ`, the function with domain `domain x` and value `t ↦ x(t) ∧ ⟦ψ(t)⟧^{V^B}` satisfies
   `‖w ∈ y‖ = ‖w ∈ x‖ ∧ ⟦ψ(w)⟧^{V^B}`.
4. **Pairing** (`vbPair`, `vbSingleton`, `vbKPair`, `vbMemVal_vbPair`, `vbModels_pairing`): the
   constant-`o` function on `{x, y}` satisfies `‖w ∈ vbPair o x y‖ = ‖w = x‖ ∨ ‖w = y‖`.
5. **Union** (`vbUnionCover`, `vbFormulaVal_bex_mem_le_unionCover`, `vbModels_union`): the
   constant-`o` function on `⋃_{w ∈ dom x} dom w` covers `∃ w ∈ x, z ∈ w`, and Separation cuts it
   down to the exact union.
6. **Power set** (`vbPowerDomain`, `vbPower`, `vbPowerWitness`, `vbMemVal_vbPower`,
   `vbModels_power`): the constant-`o` function on `{f ∈ B ^ dom x | ∀ t ∈ dom x, f(t) ≤_B x(t)}`
   satisfies `‖z ∈ vbPower‖ = ⟦z ⊆ x⟧^{V^B}`, using the witness `f_z(t) = x(t) ∧ ‖t ∈ z‖` with
   `⟦z ⊆ x⟧^{V^B} ≤_B ‖z = f_z‖`.
7. **Infinity** (`boundedInductive`, `vbFormulaVal_boundedInductive_check_omega`,
   `vbModels_infinity`): `boundedInductive` is membership-bounded so `⟦boundedInductive(ω̌)⟧ = o`,
   yielding `Axiom.infinity` via Extensionality.
8. **Foundation / Regularity** (`vbModels_foundation`): by choosing a minimum-`vbRank` element
   `y ∈ V^B` with `c(⟦φ(x)⟧) ∧ ‖y ∈ x‖ ≠ z` and descending to `t ∈ domain y`.
9. **Combined Zermelo validity** (`vbModels_Z`): `VBModelsTheory B j m c z o 𝗭`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Empty Set in `V^B` -/

theorem vbMemVal_empty {B j m c z o y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z y (∅ : V) = z := by
  have hB := hComp.1
  have hJoin := vbMemVal_isFamilyJoin hComp hy (empty_inBooleanUniverse B)
  apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
  apply hJoin.2.2 z hB.zero_mem
  intro t ht
  obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
  exact False.elim (not_mem_empty hv)

/-- **Axiom of Empty Set in `V^B`** (pure `ZF`). -/
theorem vbModels_empty {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∃ e, !isEmpty e” := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence
  have hInst := vbFormulaVal_inst_le_exs hComp (e := ![]) (ε := Empty.elim)
    (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) (“e. !isEmpty e” : Semisentence ℒₛₑₜ 1)
    (empty_inBooleanUniverse B)
  have hBody : vbFormulaVal B j m c z o (∅ :> ![]) Empty.elim
      (“e. !isEmpty e” : Semisentence ℒₛₑₜ 1) = o := by
    have h1 : ∀ i : Fin 1, InBooleanUniverse B (((∅ : V) :> ![]) i) := fun i ↦ by
      fin_cases i; exact empty_inBooleanUniverse B
    change vbFormulaVal B j m c z o (∅ :> ![]) Empty.elim
      (“e. ∀ y, y ∉ e” : Semisentence ℒₛₑₜ 1) = o
    rw [vbFormulaVal_all_eq_one_iff hComp h1 (fun a ↦ Empty.elim a)]
    intro y hy
    change c ‘ (vbMemVal B j m c z y (∅ : V)) = o
    rw [vbMemVal_empty hComp hy, hB.compl_zero]
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) _)
    hInst

/-! ### Part 2: Separation in `V^B` -/

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vb_definable_unary_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun t v : V ↦ R (v :> t :> e)) := by
  let g : Fin (n + 2) → (Fin 2 → V) → V :=
    (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection (1 : Fin 2)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (0 : Fin 2)
      | succ j => exact Language.DefinableFunction.const (e j)
  have hs := Language.Definable.substitution hR hg
  apply hs.of_iff
  intro w
  dsimp only
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases <;> rfl

private theorem vbSepPred_definable (R2 : V → V → Prop) (hR2 : ℒₛₑₜ-relation[V] R2) (m x : V) :
    ℒₛₑₜ-predicate[V] (fun p : V ↦
      ∃ v : V, R2 (kpair.π₁ p) v ∧ kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), v⟩ₖ) := by
  let := hR2
  definability

/-- Given `x ∈ V^B` and a formula `ψ` with parameters `(e, ε)` in `V^B`, there exists `y ∈ V^B`
with `domain y = domain x` and `y ‘ t = m ‘ ⟨x ‘ t, ⟦ψ(t, e)⟧^{V^B}⟩ₖ` on `domain x`, satisfying
`‖w ∈ y‖ = ‖w ∈ x‖ ∧ ⟦ψ(w, e)⟧^{V^B}` for all `w ∈ V^B`. -/
theorem vbSep_exists {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ y : V, InBooleanUniverse B y ∧ domain y = domain x ∧
      (∀ t ∈ domain x,
        y ‘ t = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ) ∧
      (∀ w : V, InBooleanUniverse B w →
        vbMemVal B j m c z w y =
          m ‘ ⟨vbMemVal B j m c z w x, vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ) := by
  have hB := hComp.1
  obtain ⟨R, hR, hRSpec⟩ := (vbFormulaVal_mem_and_definable hComp ε hε ψ).2
  let R2 : V → V → Prop := fun t v ↦ R (v :> t :> e)
  have hR2 : ℒₛₑₜ-relation[V] R2 := vb_definable_unary_rel e hR
  let y : V := sep (domain x ×ˢ B)
    (fun p : V ↦ ∃ v : V, R2 (kpair.π₁ p) v ∧ kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), v⟩ₖ)
    (vbSepPred_definable R2 hR2 m x)
  have hyPair (t b : V) :
      ⟨t, b⟩ₖ ∈ y ↔
        t ∈ domain x ∧ b ∈ B ∧
          b = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ := by
    simp only [y, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    constructor
    · rintro ⟨⟨ht, hb⟩, v, hRtv, hbEq⟩
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hvEq : v = vbFormulaVal B j m c z o (t :> e) ε ψ :=
        (hRSpec (t :> e) (fun i ↦ Fin.cases htV he i) v).mp hRtv
      exact ⟨ht, hb, by rw [hbEq, hvEq]⟩
    · rintro ⟨ht, hb, hbEq⟩
      have htV := inBooleanUniverse_of_mem_domain hx ht
      refine ⟨⟨ht, hb⟩, vbFormulaVal B j m c z o (t :> e) ε ψ, ?_, hbEq⟩
      exact (hRSpec (t :> e) (fun i ↦ Fin.cases htV he i) _).mpr rfl
  have hyFun : y ∈ B ^ (domain x) := by
    apply mem_function.intro sep_subset
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    refine ⟨m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ,
      (hyPair t _).mpr ⟨ht, hB.meet_mem hxtB hψtB, rfl⟩, ?_⟩
    intro b hb
    exact ((hyPair t b).mp hb).2.2
  have hyDom : domain y = domain x := domain_eq_of_mem_function hyFun
  have hyVal (t : V) (ht : t ∈ domain x) :
      y ‘ t = m ‘ ⟨x ‘ t, vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ := by
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    exact value_eq_of_kpair_mem hyFun ((hyPair t _).mpr ⟨ht, hB.meet_mem hxtB hψtB, rfl⟩)
  have hyVB : InBooleanUniverse B y :=
    inBooleanUniverse_of_function_to_carrier hyFun
      (fun t ht ↦ inBooleanUniverse_of_mem_domain hx ht)
  refine ⟨y, hyVB, hyDom, hyVal, ?_⟩
  intro w hw
  have hMwy := vbMemVal_mem hComp hw hyVB
  have hMwx := vbMemVal_mem hComp hw hx
  have hψwB := vbFormulaVal_mem hComp (e := w :> e) (fun i ↦ Fin.cases hw he i) hε ψ
  apply hB.order_antisymm hMwy (hB.meet_mem hMwx hψwB)
  · -- `‖w ∈ y‖ ≤_B ‖w ∈ x‖ ∧ ⟦ψ(w)⟧`:
    have hJoinY := vbMemVal_isFamilyJoin hComp hw hyVB
    rw [hyDom] at hJoinY
    apply hJoinY.2.2 _ (hB.meet_mem hMwx hψwB)
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hEwt := vbEqVal_mem hComp hw htV
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    dsimp only
    rw [hyVal t ht]
    apply hB.le_meet hMwx hψwB (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
    · have h1 := hB.meet_mono hEwt hEwt (hB.meet_mem hxtB hψtB) hxtB
        (hB.order_refl hEwt) (hB.meet_le_left hxtB hψtB)
      exact hB.order_trans (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
        (hB.meet_mem hEwt hxtB) hMwx h1 ((vbMemVal_isFamilyJoin hComp hw hx).2.1 t ht)
    · have h1 := hB.meet_mono hEwt hEwt (hB.meet_mem hxtB hψtB) hψtB
        (hB.order_refl hEwt) (hB.meet_le_right hxtB hψtB)
      have hCongr := vbFormulaVal_congr_head hComp he hε htV hw ψ
      rw [vbEqVal_symm hComp htV hw] at hCongr
      exact hB.order_trans (hB.meet_mem hEwt (hB.meet_mem hxtB hψtB))
        (hB.meet_mem hEwt hψtB) hψwB h1 hCongr
  · -- `‖w ∈ x‖ ∧ ⟦ψ(w)⟧ ≤_B ‖w ∈ y‖`:
    apply meet_vbMemVal_le_of_domain hComp hw hx hψwB hMwy
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hEwt := vbEqVal_mem hComp hw htV
    have hxtB := vbVal_mem_carrier hx ht
    have hψtB := vbFormulaVal_mem hComp (e := t :> e) (fun i ↦ Fin.cases htV he i) hε ψ
    have hProd := hB.meet_mem (hB.meet_mem hEwt hxtB) hψwB
    have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ, vbEqVal B j m c z w t⟩ₖ ∈
        booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hxtB) hEwt
        (hB.meet_le_left (hB.meet_mem hEwt hxtB) hψwB) (hB.meet_le_left hEwt hxtB)
    have hLeX : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ, x ‘ t⟩ₖ ∈
        booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hxtB) hxtB
        (hB.meet_le_left (hB.meet_mem hEwt hxtB) hψwB) (hB.meet_le_right hEwt hxtB)
    have hLeΨt : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ,
          vbFormulaVal B j m c z o (t :> e) ε ψ⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hProd (hB.meet_mem hEwt hψwB) hψtB
        (hB.le_meet hEwt hψwB hProd hLeE (hB.meet_le_right (hB.meet_mem hEwt hxtB) hψwB))
        (vbFormulaVal_congr_head hComp he hε hw htV ψ)
    have hToTerm : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          vbFormulaVal B j m c z o (w :> e) ε ψ⟩ₖ,
          m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      rw [hyVal t ht]
      exact hB.le_meet hEwt (hB.meet_mem hxtB hψtB) hProd hLeE
        (hB.le_meet hxtB hψtB hProd hLeX hLeΨt)
    have hJoinY := vbMemVal_isFamilyJoin hComp hw hyVB
    have htY : t ∈ domain y := hyDom.symm ▸ ht
    exact hB.order_trans hProd (hB.meet_mem hEwt (vbVal_mem_carrier hyVB htY)) hMwy
      hToTerm (hJoinY.2.1 t htY)

/-- **Axiom Schema of Separation in `V^B`** (pure `ZF`). -/
theorem vbModels_separationSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : Semiproposition ℒₛₑₜ 1) :
    VBModelsSentence B j m c z o (Axiom.separationSchema φ) := by
  have hB := hComp.1
  unfold VBModelsSentence Axiom.separationSchema
  rw [vbFormulaVal_univCl_eq_one_iff hComp]
  intro ε hε
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hε]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  obtain ⟨y, hy, _, _, hMemY⟩ := vbSep_exists hComp hx (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hInst := vbFormulaVal_inst_le_exs hComp hx1 hε
    (“y x. ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : Semiproposition ℒₛₑₜ 2) hy
  have hBody : vbFormulaVal B j m c z o (y :> x :> ![]) ε
      (“y x. ∀ z, z ∈ y ↔ z ∈ x ∧ !φ z” : Semiproposition ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦
      Fin.cases hy hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 hε]
    intro w hw
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hw h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 hε]
    have hRhs : vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε
        (“z y x. z ∈ x ∧ !φ z” : Semiproposition ℒₛₑₜ 3) =
        m ‘ ⟨vbMemVal B j m c z w x, vbFormulaVal B j m c z o (w :> ![]) ε φ⟩ₖ := by
      rw [vbFormulaVal_and]
      congr 2
      change vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε (φ ⇜ ![#0]) = _
      rw [vbFormulaVal_substs]
      congr 1
      funext i
      fin_cases i
      simp
    change vbMemVal B j m c z w y =
      vbFormulaVal B j m c z o (w :> y :> x :> ![]) ε
        (“z y x. z ∈ x ∧ !φ z” : Semiproposition ℒₛₑₜ 3)
    rw [hRhs]
    exact hMemY w hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp hx1 hε _) hInst

/-! ### Part 3: Pairing and Internal Ordered Pairs in `V^B` -/

/-- The `V^B`-name for the unordered pair `{x, y}`: the constant-`o` function on `doubleton x y`. -/
noncomputable def vbPair (o x y : V) : V := vbConstOne o (doubleton x y)

/-- The `V^B`-name for the singleton `{x}`. -/
noncomputable def vbSingleton (o x : V) : V := vbPair o x x

/-- The `V^B`-name for the Kuratowski ordered pair `⟨x, y⟩ₖ = {{x}, {x, y}}`. -/
noncomputable def vbKPair (o x y : V) : V := vbPair o (vbSingleton o x) (vbPair o x y)

instance vbPair.definable : ℒₛₑₜ-function₃[V] vbPair := by
  unfold vbPair; definability

instance vbSingleton.definable : ℒₛₑₜ-function₂[V] vbSingleton := by
  unfold vbSingleton; definability

instance vbKPair.definable : ℒₛₑₜ-function₃[V] vbKPair := by
  unfold vbKPair; definability

theorem vbPair_inBooleanUniverse {B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    InBooleanUniverse B (vbPair o x y) :=
  vbConstOne_inBooleanUniverse hB (fun t ht ↦ by
    rcases mem_doubleton_iff.mp ht with rfl | rfl <;> assumption)

theorem vbSingleton_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbSingleton o x) :=
  vbPair_inBooleanUniverse hB hx hx

theorem vbKPair_inBooleanUniverse {B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    InBooleanUniverse B (vbKPair o x y) :=
  vbPair_inBooleanUniverse hB (vbSingleton_inBooleanUniverse hB hx)
    (vbPair_inBooleanUniverse hB hx hy)

/-- Exact membership in `vbPair o x y`: `‖w ∈ vbPair o x y‖ = ‖w = x‖ ∨ ‖w = y‖`. -/
theorem vbMemVal_vbPair {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbPair o x y) =
      j ‘ ⟨vbEqVal B j m c z w x, vbEqVal B j m c z w y⟩ₖ := by
  have hB := hComp.1
  have hD : ∀ t ∈ doubleton x y, InBooleanUniverse B t := fun t ht ↦ by
    rcases mem_doubleton_iff.mp ht with rfl | rfl <;> assumption
  have hJoin := vbMemVal_vbConstOne_isFamilyJoin hComp hD hw
  have hEx := vbEqVal_mem hComp hw hx
  have hEy := vbEqVal_mem hComp hw hy
  apply hB.order_antisymm hJoin.1 (hB.join_mem hEx hEy)
  · apply hJoin.2.2 _ (hB.join_mem hEx hEy)
    intro t ht
    rcases mem_doubleton_iff.mp ht with rfl | rfl
    · exact hB.le_join_left hEx hEy
    · exact hB.le_join_right hEx hEy
  · exact hB.join_le hEx hEy hJoin.1
      (hJoin.2.1 x (mem_doubleton_iff.mpr (Or.inl rfl)))
      (hJoin.2.1 y (mem_doubleton_iff.mpr (Or.inr rfl)))

theorem vbMemVal_vbSingleton {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbSingleton o x) = vbEqVal B j m c z w x := by
  rw [vbSingleton, vbMemVal_vbPair hComp hx hx hw, hComp.1.join_self (vbEqVal_mem hComp hw hx)]

/-- **Axiom of Pairing in `V^B`** (pure `ZF`). -/
theorem vbModels_pairing {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∀ x y, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y” := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  rw [vbFormulaVal_all_eq_one_iff hComp hx1 (fun a ↦ Empty.elim a)]
  intro y hy
  have hxy : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
  have hpV := vbPair_inBooleanUniverse hB hx hy
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hxy (fun a ↦ Empty.elim a)
    (“z y x. ∀ w, w ∈ z ↔ w = x ∨ w = y” : Semisentence ℒₛₑₜ 3) hpV
  have hBody : vbFormulaVal B j m c z o (vbPair o x y :> y :> x :> ![]) Empty.elim
      (“z y x. ∀ w, w ∈ z ↔ w = x ∨ w = y” : Semisentence ℒₛₑₜ 3) = o := by
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((vbPair o x y :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hpV hxy i
    rw [vbFormulaVal_all_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    intro w hw
    have h4 : ∀ i : Fin 4, InBooleanUniverse B ((w :> vbPair o x y :> y :> x :> ![]) i) :=
      fun i ↦ Fin.cases hw h3 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h4 (fun a ↦ Empty.elim a)]
    exact vbMemVal_vbPair hComp hx hy hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hxy (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 4: Union in `V^B` -/

/-- The union of the domains of all elements in `domain x`. -/
noncomputable def vbUnionDomain (x : V) : V :=
  {t ∈ ⋃ˢ (⋃ˢ (⋃ˢ (domain x))) ; ∃ w ∈ domain x, t ∈ domain w}

theorem mem_vbUnionDomain_iff {x t : V} :
    t ∈ vbUnionDomain x ↔ ∃ w ∈ domain x, t ∈ domain w := by
  simp only [vbUnionDomain, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨w, hwx, htw⟩
    refine ⟨?_, w, hwx, htw⟩
    obtain ⟨b, htb⟩ := mem_domain_iff.mp htw
    have h1 : ⟨t, b⟩ₖ ∈ ⋃ˢ (domain x) := mem_sUnion_iff.mpr ⟨w, hwx, htb⟩
    have h2 : ({t} : V) ∈ ⋃ˢ (⋃ˢ (domain x)) :=
      mem_sUnion_iff.mpr ⟨⟨t, b⟩ₖ, h1, by simp [kpair, pair_eq_doubleton]⟩
    exact mem_sUnion_iff.mpr ⟨{t}, h2, mem_singleton_iff.mpr rfl⟩

/-- The constant-`o` covering name on `⋃_{w ∈ dom x} dom w`. -/
noncomputable def vbUnionCover (o x : V) : V := vbConstOne o (vbUnionDomain x)

theorem vbUnionCover_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbUnionCover o x) :=
  vbConstOne_inBooleanUniverse hB (fun t ht ↦ by
    obtain ⟨w, hwx, htw⟩ := mem_vbUnionDomain_iff.mp ht
    exact inBooleanUniverse_of_mem_domain (inBooleanUniverse_of_mem_domain hx hwx) htw)

/-- For every `x, z ∈ V^B`, `⟦∃ w ∈ x, z ∈ w⟧^{V^B} ≤_B ‖z ∈ vbUnionCover o x‖`. -/
theorem vbFormulaVal_bex_mem_le_unionCover {B j m c z o x u : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hu : InBooleanUniverse B u) :
    ⟨vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (membershipBex #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])),
     vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hD : ∀ t ∈ vbUnionDomain x, InBooleanUniverse B t := fun t ht ↦ by
    obtain ⟨w, hwx, htw⟩ := mem_vbUnionDomain_iff.mp ht
    exact inBooleanUniverse_of_mem_domain (inBooleanUniverse_of_mem_domain hx hwx) htw
  have hCovVB := vbUnionCover_inBooleanUniverse hB hx
  have hMuCov := vbMemVal_mem hComp hu hCovVB
  have hux : ∀ i : Fin 2, InBooleanUniverse B ((u :> ![x]) i) := fun i ↦ by
    fin_cases i
    · exact hu
    · exact hx
  have hJoin := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) hux
    (fun a ↦ Empty.elim a) #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  dsimp only [Semiterm.val_bvar, Matrix.cons_val_succ, Matrix.cons_val_zero] at hJoin
  apply hJoin.2.2 _ hMuCov
  intro w hwx
  have hwV := inBooleanUniverse_of_mem_domain hx hwx
  have hxwB := vbVal_mem_carrier hx hwx
  change ⟨m ‘ ⟨x ‘ w, vbMemVal B j m c z u w⟩ₖ,
    vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z
  rw [hB.meet_comm hxwB (vbMemVal_mem hComp hu hwV)]
  apply meet_vbMemVal_le_of_domain hComp hu hwV hxwB hMuCov
  intro t htw
  have htV := inBooleanUniverse_of_mem_domain hwV htw
  have hEut := vbEqVal_mem hComp hu htV
  have hwtB := vbVal_mem_carrier hwV htw
  have htDom : t ∈ vbUnionDomain x := mem_vbUnionDomain_iff.mpr ⟨w, hwx, htw⟩
  have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z u t, w ‘ t⟩ₖ, x ‘ w⟩ₖ,
      vbEqVal B j m c z u t⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans (hB.meet_mem (hB.meet_mem hEut hwtB) hxwB) (hB.meet_mem hEut hwtB) hEut
      (hB.meet_le_left (hB.meet_mem hEut hwtB) hxwB) (hB.meet_le_left hEut hwtB)
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hEut hwtB) hxwB) hEut hMuCov hLeE
    (vbEqVal_le_vbMemVal_vbConstOne hComp hD hu htDom)

/-- **Axiom of Union in `V^B`** (pure `ZF`): obtained by Separation on `vbUnionCover o x`. -/
theorem vbModels_union {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∀ x, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  have hCovVB := vbUnionCover_inBooleanUniverse hB hx
  let ψ : Semisentence ℒₛₑₜ 2 :=
    membershipBex #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0])
  obtain ⟨y, hy, _, _, hMemY⟩ :=
    vbSep_exists hComp hCovVB (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) ψ
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“y x. ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 2) hy
  have hBody : vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim
      (“y x. ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 (fun a ↦ Empty.elim a)]
    intro u hu
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((u :> y :> x :> ![]) i) := fun i ↦
      Fin.cases hu h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    have hRhsEq : vbFormulaVal B j m c z o (u :> y :> x :> ![]) Empty.elim
        (“z y x. ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 3) =
        vbFormulaVal B j m c z o (u :> x :> ![]) Empty.elim ψ := by
      simp only [ψ, membershipBex, Semiformula.bexsMem, vbFormulaVal_exs]
      congr 1
    change vbMemVal B j m c z u y =
      vbFormulaVal B j m c z o (u :> y :> x :> ![]) Empty.elim
        (“z y x. ∃ w ∈ x, z ∈ w” : Semisentence ℒₛₑₜ 3)
    rw [hRhsEq, hMemY u hu]
    have hux : ∀ i : Fin 2, InBooleanUniverse B ((u :> x :> ![]) i) := fun i ↦ Fin.cases hu hx1 i
    have hψB := vbFormulaVal_mem hComp (ε := Empty.elim) hux (fun a ↦ Empty.elim a) ψ
    have hMuCov := vbMemVal_mem hComp hu hCovVB
    have hLe : ⟨vbFormulaVal B j m c z o (u :> x :> ![]) Empty.elim ψ,
        vbMemVal B j m c z u (vbUnionCover o x)⟩ₖ ∈ booleanOrder B m c z := by
      have hArr : (u :> x :> (![] : Fin 0 → V)) = (u :> ![x]) := by
        funext i; fin_cases i <;> rfl
      rw [hArr]
      exact vbFormulaVal_bex_mem_le_unionCover hComp hx hu
    rw [hB.meet_comm hMuCov hψB]
    exact hB.order_antisymm (hB.meet_mem hψB hMuCov) hψB
      (hB.meet_le_left hψB hMuCov)
      (hB.le_meet hψB hMuCov hψB (hB.order_refl hψB) hLe)
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 5: Power Set in `V^B` -/

noncomputable def vbPowerDomainAux (B O x : V) : V :=
  {f ∈ B ^ (domain x) ; ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ O}

/-- The domain of the power-set name for `x ∈ V^B`: all functions `f ∈ B ^ (domain x)` with
`f(t) ≤_B x(t)` on `domain x`. -/
noncomputable def vbPowerDomain (B m c z x : V) : V :=
  vbPowerDomainAux B (booleanOrder B m c z) x

theorem mem_vbPowerDomain_iff {B m c z x f : V} :
    f ∈ vbPowerDomain B m c z x ↔
      f ∈ B ^ (domain x) ∧ ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ booleanOrder B m c z := by
  simp [vbPowerDomain, vbPowerDomainAux]

/-- The `V^B`-name for the power set of `x ∈ V^B`: constant-`o` on `vbPowerDomain B m c z x`. -/
noncomputable def vbPower (B m c z o x : V) : V :=
  vbConstOne o (vbPowerDomain B m c z x)

theorem vbPowerDomain_inBooleanUniverse {B m c z x f : V}
    (hx : InBooleanUniverse B x) (hf : f ∈ vbPowerDomain B m c z x) :
    InBooleanUniverse B f :=
  inBooleanUniverse_of_function_to_carrier (mem_vbPowerDomain_iff.mp hf).1
    (fun _ ht ↦ inBooleanUniverse_of_mem_domain hx ht)

theorem vbPower_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbPower B m c z o x) :=
  vbConstOne_inBooleanUniverse hB (fun _ hf ↦ vbPowerDomain_inBooleanUniverse hx hf)

/-- Every `f ∈ vbPowerDomain B m c z x` satisfies `⟦f ⊆ x⟧^{V^B} = o`. -/
theorem vbFormulaVal_subset_of_mem_vbPowerDomain {B j m c z o x f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hf : f ∈ vbPowerDomain B m c z x) :
    vbFormulaVal B j m c z o ![f, x] Empty.elim isSubsetOf = o := by
  have hB := hComp.1
  have hfV := vbPowerDomain_inBooleanUniverse hx hf
  have hfx : ∀ i : Fin 2, InBooleanUniverse B ((![f, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hfV
    · exact hx
  have hfFun : f ∈ B ^ (domain x) := (mem_vbPowerDomain_iff.mp hf).1
  have hfLe : ∀ t ∈ domain x, ⟨f ‘ t, x ‘ t⟩ₖ ∈ booleanOrder B m c z :=
    (mem_vbPowerDomain_iff.mp hf).2
  have hfDom : domain f = domain x := domain_eq_of_mem_function hfFun
  have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hfx
    (fun a ↦ Empty.elim a) #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])
  dsimp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
  change vbFormulaVal B j m c z o ![f, x] Empty.elim
    (membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])) = o
  apply hB.eq_one_of_one_le hMeet.1
  apply hMeet.2.2 o hB.one_mem
  intro t ht
  have htX : t ∈ domain x := hfDom ▸ ht
  have htV := inBooleanUniverse_of_mem_domain hx htX
  have hftB := vbVal_mem_carrier hfV ht
  have hxtB := vbVal_mem_carrier hx htX
  have hMtx := vbMemVal_mem hComp htV hx
  change ⟨o, j ‘ ⟨c ‘ (f ‘ t), vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z
  have hLeM : ⟨f ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hftB hxtB hMtx (hfLe t htX) (vbMemVal_ge_val hComp hx htX)
  rw [(hB.join_compl_eq_one_iff hftB hMtx).mpr hLeM]
  exact hB.order_refl hB.one_mem

/-- For any `w ∈ V^B`, the canonical witness `f_w ∈ vbPowerDomain B m c z x` defined on
`domain x` by `f_w(t) = x(t) ∧ ‖t ∈ w‖`. -/
noncomputable def vbPowerWitness (B j m c z x w : V) : V :=
  sep (domain x ×ˢ B)
    (fun p ↦ kpair.π₂ p = m ‘ ⟨x ‘ (kpair.π₁ p), vbMemVal B j m c z (kpair.π₁ p) w⟩ₖ)
    (by let := vbMemVal.definable B j m c z; definability)

theorem vbPowerWitness_mem_powerDomain {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbPowerWitness B j m c z x w ∈ vbPowerDomain B m c z x ∧
      ∀ t ∈ domain x,
        (vbPowerWitness B j m c z x w) ‘ t = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
  have hB := hComp.1
  let f := vbPowerWitness B j m c z x w
  have hfPair (t b : V) :
      ⟨t, b⟩ₖ ∈ f ↔ t ∈ domain x ∧ b ∈ B ∧ b = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
    let := vbMemVal.definable B j m c z
    simp only [f, vbPowerWitness, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair]
    tauto
  have hfFun : f ∈ B ^ (domain x) := by
    apply mem_function.intro sep_subset
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    refine ⟨m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ,
      (hfPair t _).mpr ⟨ht, hB.meet_mem hxtB hMtw, rfl⟩, ?_⟩
    intro b hb
    exact ((hfPair t b).mp hb).2.2
  have hfVal (t : V) (ht : t ∈ domain x) :
      f ‘ t = m ‘ ⟨x ‘ t, vbMemVal B j m c z t w⟩ₖ := by
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    exact value_eq_of_kpair_mem hfFun ((hfPair t _).mpr ⟨ht, hB.meet_mem hxtB hMtw, rfl⟩)
  refine ⟨mem_vbPowerDomain_iff.mpr ⟨hfFun, ?_⟩, hfVal⟩
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  rw [hfVal t ht]
  exact hB.meet_le_left (vbVal_mem_carrier hx ht) (vbMemVal_mem hComp htV hw)

/-- Key inequality for the Power Set axiom: for every `x, w ∈ V^B`,
`⟦w ⊆ x⟧^{V^B} ≤_B ‖w = vbPowerWitness B j m c z x w‖`. -/
theorem vbSubset_le_eqVal_powerWitness {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
     vbEqVal B j m c z w (vbPowerWitness B j m c z x w)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let f := vbPowerWitness B j m c z x w
  obtain ⟨hfDomMem, hfVal⟩ := vbPowerWitness_mem_powerDomain hComp hx hw
  have hfFun : f ∈ B ^ (domain x) := (mem_vbPowerDomain_iff.mp hfDomMem).1
  have hfDom : domain f = domain x := domain_eq_of_mem_function hfFun
  have hfV : InBooleanUniverse B f := vbPowerDomain_inBooleanUniverse hx hfDomMem
  have hwx : ∀ i : Fin 2, InBooleanUniverse B ((![w, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hw
    · exact hx
  have hSubB := vbFormulaVal_mem hComp (ε := Empty.elim) hwx (fun a ↦ Empty.elim a) isSubsetOf
  -- First half: `vbSubVal f w = o`
  have hSubFW : vbSubVal B j m c z f w = o := by
    have hMeet := vbSubVal_isFamilyMeet hComp hfV hw
    rw [hfDom] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hxtB := vbVal_mem_carrier hx ht
    have hMtw := vbMemVal_mem hComp htV hw
    dsimp only
    rw [hfVal t ht, (hB.join_compl_eq_one_iff (hB.meet_mem hxtB hMtw) hMtw).mpr
      (hB.meet_le_right hxtB hMtw)]
    exact hB.order_refl hB.one_mem
  -- Second half: `⟦w ⊆ x⟧ ≤_B vbSubVal w f`
  have hLeWF : ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
      vbSubVal B j m c z w f⟩ₖ ∈ booleanOrder B m c z := by
    have hMeetSub := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hwx
      (fun a ↦ Empty.elim a) #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #2])
    dsimp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeetSub
    apply (vbSubVal_isFamilyMeet hComp hw hfV).2.2 _ hSubB
    intro s hs
    have hsV := inBooleanUniverse_of_mem_domain hw hs
    have hwsB := vbVal_mem_carrier hw hs
    have hMsx := vbMemVal_mem hComp hsV hx
    have hMsf := vbMemVal_mem hComp hsV hfV
    have hInst : ⟨vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf,
        j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hMeetSub.2.1 s hs
    have hStep : ⟨j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s x⟩ₖ,
        j ‘ ⟨c ‘ (w ‘ s), vbMemVal B j m c z s f⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      apply hB.join_le (hB.compl_mem hwsB) hMsx (hB.join_mem (hB.compl_mem hwsB) hMsf)
        (hB.le_join_left (hB.compl_mem hwsB) hMsf)
      apply (hB.meet_le_iff_le_compl_join hwsB hMsx hMsf).mp
      rw [hB.meet_comm hwsB hMsx]
      apply meet_vbMemVal_le_of_domain hComp hsV hx hwsB hMsf
      intro t ht
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hEst := vbEqVal_mem hComp hsV htV
      have hxtB := vbVal_mem_carrier hx ht
      have hMsw := vbMemVal_mem hComp hsV hw
      have hMtw := vbMemVal_mem hComp htV hw
      have hProd := hB.meet_mem (hB.meet_mem hEst hxtB) hwsB
      have hLeE : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbEqVal B j m c z s t⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hEst hxtB) hEst
          (hB.meet_le_left (hB.meet_mem hEst hxtB) hwsB) (hB.meet_le_left hEst hxtB)
      have hLeX : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ, x ‘ t⟩ₖ ∈
          booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hEst hxtB) hxtB
          (hB.meet_le_left (hB.meet_mem hEst hxtB) hwsB) (hB.meet_le_right hEst hxtB)
      have hLeMsw : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbMemVal B j m c z s w⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd hwsB hMsw
          (hB.meet_le_right (hB.meet_mem hEst hxtB) hwsB) (vbMemVal_ge_val hComp hw hs)
      have hLeMtw : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          vbMemVal B j m c z t w⟩ₖ ∈ booleanOrder B m c z :=
        hB.order_trans hProd (hB.meet_mem hMsw hEst) hMtw
          (hB.le_meet hMsw hEst hProd hLeMsw hLeE)
          (vbMemVal_congr_left hComp hsV hw htV)
      have hToTerm : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z s t, x ‘ t⟩ₖ, w ‘ s⟩ₖ,
          m ‘ ⟨vbEqVal B j m c z s t, f ‘ t⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
        rw [hfVal t ht]
        exact hB.le_meet hEst (hB.meet_mem hxtB hMtw) hProd hLeE
          (hB.le_meet hxtB hMtw hProd hLeX hLeMtw)
      have htF : t ∈ domain f := hfDom.symm ▸ ht
      exact hB.order_trans hProd (hB.meet_mem hEst (vbVal_mem_carrier hfV htF)) hMsf
        hToTerm ((vbMemVal_isFamilyJoin hComp hsV hfV).2.1 t htF)
    exact hB.order_trans hSubB (hB.join_mem (hB.compl_mem hwsB) hMsx)
      (hB.join_mem (hB.compl_mem hwsB) hMsf) hInst hStep
  rw [vbEqVal_eq_meet_sub hComp hw hfV, hSubFW,
    hB.meet_one (vbSubVal_mem hComp hw hfV)]
  exact hLeWF

/-- Exact membership in `vbPower B m c z o x`: `‖w ∈ vbPower‖ = ⟦w ⊆ x⟧^{V^B}`. -/
theorem vbMemVal_vbPower {B j m c z o x w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hw : InBooleanUniverse B w) :
    vbMemVal B j m c z w (vbPower B m c z o x) =
      vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf := by
  have hB := hComp.1
  have hD : ∀ f ∈ vbPowerDomain B m c z x, InBooleanUniverse B f :=
    fun _ hf ↦ vbPowerDomain_inBooleanUniverse hx hf
  have hPowV := vbPower_inBooleanUniverse hB hx
  have hMwPow := vbMemVal_mem hComp hw hPowV
  have hwx : ∀ i : Fin 2, InBooleanUniverse B ((![w, x] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hw
    · exact hx
  have hSubB := vbFormulaVal_mem hComp (ε := Empty.elim) hwx (fun a ↦ Empty.elim a) isSubsetOf
  apply hB.order_antisymm hMwPow hSubB
  · -- `‖w ∈ vbPower‖ ≤_B ⟦w ⊆ x⟧`
    have hJoin := vbMemVal_vbConstOne_isFamilyJoin hComp hD hw
    apply hJoin.2.2 _ hSubB
    intro f hf
    have hfV := hD f hf
    have hEwf := vbEqVal_mem hComp hw hfV
    have hCongr := vbFormulaVal_congr_head hComp (e := ![x]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i; exact hx) (fun a ↦ Empty.elim a) hfV hw isSubsetOf
    have hConsF : (f :> ![x]) = ![f, x] := by funext i; fin_cases i <;> rfl
    have hConsW : (w :> ![x]) = ![w, x] := by funext i; fin_cases i <;> rfl
    rw [hConsF, hConsW, vbFormulaVal_subset_of_mem_vbPowerDomain hComp hx hf,
      vbEqVal_symm hComp hfV hw, hB.meet_one hEwf] at hCongr
    exact hCongr
  · -- `⟦w ⊆ x⟧ ≤_B ‖w ∈ vbPower‖`
    let f := vbPowerWitness B j m c z x w
    have hfMem : f ∈ vbPowerDomain B m c z x :=
      (vbPowerWitness_mem_powerDomain hComp hx hw).1
    have hfV := hD f hfMem
    exact hB.order_trans hSubB (vbEqVal_mem hComp hw hfV) hMwPow
      (vbSubset_le_eqVal_powerWitness hComp hx hw)
      (vbEqVal_le_vbMemVal_vbConstOne hComp hD hw hfMem)

/-- **Axiom of Power Set in `V^B`** (pure `ZF`). -/
theorem vbModels_power {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∀ x, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x” := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  have hPowV := vbPower_inBooleanUniverse hB hx
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“y x. ∀ z, z ∈ y ↔ z ⊆ x” : Semisentence ℒₛₑₜ 2) hPowV
  have hBody : vbFormulaVal B j m c z o (vbPower B m c z o x :> x :> ![]) Empty.elim
      (“y x. ∀ z, z ∈ y ↔ z ⊆ x” : Semisentence ℒₛₑₜ 2) = o := by
    have h2 : ∀ i : Fin 2, InBooleanUniverse B ((vbPower B m c z o x :> x :> ![]) i) :=
      fun i ↦ Fin.cases hPowV hx1 i
    rw [vbFormulaVal_all_eq_one_iff hComp h2 (fun a ↦ Empty.elim a)]
    intro w hw
    have h3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> vbPower B m c z o x :> x :> ![]) i) :=
      fun i ↦ Fin.cases hw h2 i
    rw [vbFormulaVal_iff_eq_one_iff hComp h3 (fun a ↦ Empty.elim a)]
    have hRhs : vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (“z y x. z ⊆ x” : Semisentence ℒₛₑₜ 3) =
        vbFormulaVal B j m c z o ![w, x] Empty.elim isSubsetOf := by
      change vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (isSubsetOf ⇜ ![#0, #2]) = _
      rw [vbFormulaVal_substs]
      congr 1
      funext i
      fin_cases i <;> rfl
    change vbMemVal B j m c z w (vbPower B m c z o x) =
      vbFormulaVal B j m c z o (w :> vbPower B m c z o x :> x :> ![]) Empty.elim
        (“z y x. z ⊆ x” : Semisentence ℒₛₑₜ 3)
    rw [hRhs]
    exact vbMemVal_vbPower hComp hx hw
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 6: Axiom of Infinity in `V^B` -/

/-- Membership-bounded inductive-set predicate:
`(∃ e ∈ I, ∀ y ∈ e, ⊥) ∧ (∀ x ∈ I, ∃ x' ∈ I, x' = insert x x)`. -/
def boundedInductive : Semisentence ℒₛₑₜ 1 :=
  membershipBex #0 (membershipBall #0 ⊥) ⋏
  membershipBall #0 (membershipBex #1 (boundedInsertGraph #0 #1 #1))

theorem boundedInductive_membershipBounded : IsMembershipBounded boundedInductive :=
  .and (.bex #0 (.ball #0 .falsum))
    (.ball #0 (.bex #1 (boundedInsertGraph_membershipBounded #0 #1 #1)))

/-- The check name `ω̌` satisfies the membership-bounded inductive-set formula with value `o`. -/
theorem vbFormulaVal_boundedInductive_check_omega {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    vbFormulaVal B j m c z o ![vbCheck o (ω : V)] Empty.elim boundedInductive = o := by
  have hEval : Semiformula.Eval (M := V) ![((ω : V))] Empty.elim boundedInductive := by
    have hIff : Semiformula.Eval (M := V) ![((ω : V))] Empty.elim boundedInductive ↔
        (∃ e ∈ (ω : V), ∀ y ∈ e, False) ∧ ∀ x ∈ (ω : V), ∃ x' ∈ (ω : V), x' = insert x x := by
      simp [boundedInductive, eval_boundedInsertGraph_iff]
    exact hIff.mpr ⟨⟨∅, empty_mem_ω, fun y hy ↦ not_mem_empty hy⟩,
      fun x hx ↦ ⟨succ x, ω_succ_closed hx, rfl⟩⟩
  have hAbs := (boundedInductive_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
    ![((ω : V))] Empty.elim).mp hEval
  have hComp1 : (vbCheck o ∘ ![((ω : V))]) = ![vbCheck o (ω : V)] := by
    funext i; fin_cases i; rfl
  have hCompE : (vbCheck o ∘ Empty.elim) = Empty.elim := by
    funext a; exact Empty.elim a
  rwa [hComp1, hCompE] at hAbs

/-- **Axiom of Infinity in `V^B`** (pure `ZF`): from `⟦boundedInductive(ω̌)⟧ = o` and
Extensionality. -/
theorem vbModels_infinity {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o
      “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)” := by
  have hB := hComp.1
  have hExInd : VBModelsSentence B j m c z o (∃¹ boundedInductive) := by
    unfold VBModelsSentence vbFormulaValSentence
    have hInst := vbFormulaVal_inst_le_exs hComp (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) boundedInductive
      (vbCheck_inBooleanUniverse hB (ω : V))
    have hCons : (vbCheck o (ω : V) :> (![] : Fin 0 → V)) = ![vbCheck o (ω : V)] := by
      funext i; fin_cases i; rfl
    rw [hCons, vbFormulaVal_boundedInductive_check_omega hComp] at hInst
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hComp (e := ![]) (ε := Empty.elim)
        (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) _) hInst
  let extAx : SetTheorySentence := “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y”
  let T : SetTheory := (𝗘𝗤 ℒₛₑₜ ∪ {extAx}) ∪ {∃¹ boundedInductive}
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T :=
    Entailment.WeakerThan.trans
      (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗘𝗤 ℒₛₑₜ ∪ {extAx})
      (inferInstance : (𝗘𝗤 ℒₛₑₜ ∪ {extAx}) ⪯ T)
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add
      (vbModelsTheory_add (vbModels_eqAxiom hComp)
        (vbModelsTheory_singleton (vbModels_extentionality hComp)))
      (vbModelsTheory_singleton hExInd)
  apply vb_models_of_models hComp T hT
    “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”
  intro M _ _ hM
  have hExt : ∀ a b : M, a = b ↔ ∀ z : M, z ∈ a ↔ z ∈ b := by
    have h : M↓[ℒₛₑₜ] ⊧ extAx :=
      Semantics.modelsSet_iff.mp hM (Or.inl (Or.inr (Set.mem_singleton _)))
    simpa [models_iff, extAx] using h
  have hInd' : ∃ I : M, (∃ e₀ ∈ I, ∀ y ∈ e₀, False) ∧
      (∀ x ∈ I, ∃ x₀ ∈ I, x ∈ x₀ ∧ (∀ w ∈ x, w ∈ x₀) ∧ ∀ w ∈ x₀, w = x ∨ w ∈ x) := by
    have h : M↓[ℒₛₑₜ] ⊧ ∃¹ boundedInductive :=
      Semantics.modelsSet_iff.mp hM (Or.inr (Set.mem_singleton _))
    simpa [models_iff, boundedInductive, boundedInsertGraph, Tarski.Structure.rel] using h
  obtain ⟨I, ⟨e₀, he₀I, he₀Empty⟩, hSuccI⟩ := hInd'
  suffices H : ∃ I : M, (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
      (∀ x ∈ I, ∀ x' : M, (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I) by
    have hEval : M↓[ℒₛₑₜ] ⊧
        “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)” ↔
        ∃ I : M, (∀ e : M, M ⊧/![e] isEmpty → e ∈ I) ∧
          ∀ x ∈ I, ∀ x' : M, M ⊧/![x', x] isSucc → x' ∈ I := by
      simp [models_iff]
    rw [hEval]
    simpa [isEmpty, isSucc] using H
  refine ⟨I, ?_, ?_⟩
  · intro e he
    have heEq : e = e₀ := (hExt e e₀).mpr fun y ↦
      ⟨fun hye ↦ (he y hye).elim, fun hye₀ ↦ (he₀Empty y hye₀).elim⟩
    rwa [heEq]
  · intro x hxI x' hx'
    obtain ⟨x₀, hx₀I, hxx₀, hxSub, hx₀Bound⟩ := hSuccI x hxI
    have hx'Eq : x' = x₀ := (hExt x' x₀).mpr fun z ↦ by
      rw [hx' z]
      constructor
      · rintro (rfl | hzx)
        · exact hxx₀
        · exact hxSub z hzx
      · exact hx₀Bound z
    rwa [hx'Eq]

/-! ### Part 7: Axiom of Foundation (Regularity) in `V^B` -/

private theorem vbFoundation_min_definable (B j m c z b x : V) :
    ℒₛₑₜ-predicate[V] (fun α ↦ ∃ w : V, InBooleanUniverse B w ∧ vbRank B w = α ∧
      m ‘ ⟨b, vbMemVal B j m c z w x⟩ₖ ≠ z) := by
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbMemVal.definable B j m c z
  definability

/-- **Axiom of Foundation (Regularity) in `V^B`** (pure `ZF`). -/
theorem vbModels_foundation {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∀ x, !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y” := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  let ψ : Semisentence ℒₛₑₜ 1 := “x. !isNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y”
  change vbFormulaVal B j m c z o (x :> ![]) Empty.elim ψ = o
  by_contra hNeOne
  have hψB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) ψ
  let b := c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim ψ)
  have hbB : b ∈ B := hB.compl_mem hψB
  have hbNeZ : b ≠ z := by
    intro hbZ
    apply hNeOne
    have hcc := congrArg (fun u ↦ c ‘ u) hbZ
    dsimp only [b] at hcc
    rw [hB.compl_involutive hψB, hB.compl_zero] at hcc
    exact hcc
  -- Unfold `ψ = !isNonempty x 🡒 E`
  let φN : Semisentence ℒₛₑₜ 1 := “x. !isNonempty x”
  let φE : Semisentence ℒₛₑₜ 1 := “x. ∃ y ∈ x, ∀ z ∈ x, z ∉ y”
  have hψSyn : ψ = (φN 🡒 φE) := rfl
  have hNB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) φN
  have hEB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) φE
  have hbEq : b = m ‘ ⟨vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN,
      c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE)⟩ₖ := by
    dsimp only [b]
    rw [hψSyn, vbFormulaVal_imp hComp hx1 (fun a ↦ Empty.elim a) φN φE,
      hB.deMorgan_join (hB.compl_mem hNB) hEB, hB.compl_involutive hNB]
  have hbLeN : ⟨b, vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN⟩ₖ ∈ booleanOrder B m c z := by
    rw [hbEq]; exact hB.meet_le_left hNB (hB.compl_mem hEB)
  have hbLeCE : ⟨b, c ‘ (vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE)⟩ₖ ∈
      booleanOrder B m c z := by
    rw [hbEq]; exact hB.meet_le_right hNB (hB.compl_mem hEB)
  have hMeetBE : m ‘ ⟨b, vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE⟩ₖ = z := by
    apply hB.order_antisymm (hB.meet_mem hbB hEB) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hbB hEB))
    have h1 := hB.meet_mono hbB (hB.compl_mem hEB) hEB hEB hbLeCE (hB.order_refl hEB)
    rw [hB.meet_comm (hB.compl_mem hEB) hEB, hB.meet_compl hEB] at h1
    exact h1
  -- There exists `w ∈ V^B` with `b ∧ ‖w ∈ x‖ ≠ z`.
  have hExWitness : ∃ w : V, InBooleanUniverse B w ∧ m ‘ ⟨b, vbMemVal B j m c z w x⟩ₖ ≠ z := by
    by_contra hNone
    push Not at hNone
    have hNLeCb : ⟨vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN, c ‘ b⟩ₖ ∈
        booleanOrder B m c z := by
      have hJoinN := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) hx1
        (fun a ↦ Empty.elim a) (Semiformula.rel Language.Set.Rel.mem ![#0, #1])
      have hφNEq : vbFormulaVal B j m c z o (x :> ![]) Empty.elim φN =
          vbFormulaVal B j m c z o (x :> ![]) Empty.elim
            (∃¹ (Semiformula.rel Language.Set.Rel.mem ![#0, #1])) := by
        have hNSyn : φN = isNonempty ⇜ ![#0] := rfl
        rw [hNSyn, vbFormulaVal_substs]
        have hSub : (fun i ↦ Semiterm.val (M := V) (x :> ![]) Empty.elim
            ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 1) i)) = (x :> ![]) := by
          funext i; fin_cases i; simp
        rw [hSub]
        rfl
      rw [hφNEq]
      apply hJoinN.2.2 (c ‘ b) (hB.compl_mem hbB)
      intro w hw
      have hMwx := vbMemVal_mem hComp hw hx
      have hZero := hNone w hw
      simp only [vbFormulaVal_rel_mem, Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hB.join_zero (hB.compl_mem hbB)]
      exact (hB.meet_le_iff_le_compl_join hbB hMwx hB.zero_mem).mp
        (by rw [hZero]; exact hB.order_refl hB.zero_mem)
    have hbLeCb := hB.order_trans hbB hNB (hB.compl_mem hbB) hbLeN hNLeCb
    have hbZero : b = z := by
      have h1 := hB.le_meet hbB (hB.compl_mem hbB) hbB (hB.order_refl hbB) hbLeCb
      rw [hB.meet_compl hbB] at h1
      exact hB.order_antisymm hbB hB.zero_mem h1 (hB.zero_le hbB)
    exact hbNeZ hbZero
  -- Pick `y ∈ V^B` of least `vbRank B y` such that `b ∧ ‖y ∈ x‖ ≠ z`.
  let P : V → Prop := fun α ↦
    ∃ w : V, InBooleanUniverse B w ∧ vbRank B w = α ∧ m ‘ ⟨b, vbMemVal B j m c z w x⟩ₖ ≠ z
  have hP : ℒₛₑₜ-predicate[V] P := vbFoundation_min_definable B j m c z b x
  obtain ⟨w₀, hw₀, hw₀Ne⟩ := hExWitness
  obtain ⟨α, hα, ⟨y, hy, hRankY, hdNeZ⟩, hLeast⟩ :=
    exists_least_ordinal_of_exists P hP ⟨vbRank B w₀, vbRank_isOrdinal B w₀, w₀, hw₀, rfl, hw₀Ne⟩
  let d := m ‘ ⟨b, vbMemVal B j m c z y x⟩ₖ
  have hMyx := vbMemVal_mem hComp hy hx
  have hdB : d ∈ B := hB.meet_mem hbB hMyx
  -- Show `m ‘ ⟨d, A_y⟩ₖ = z`, where `A_y = ⟦∀ z ∈ x, z ∉ y⟧`.
  let φA : Semisentence ℒₛₑₜ 2 := “y x. ∀ z ∈ x, z ∉ y”
  have hyx : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> ![]) i) := fun i ↦ Fin.cases hy hx1 i
  have hAyB := vbFormulaVal_mem hComp (ε := Empty.elim) hyx (fun a ↦ Empty.elim a) φA
  have hInstE : ⟨m ‘ ⟨vbMemVal B j m c z y x,
      vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ,
      vbFormulaVal B j m c z o (x :> ![]) Empty.elim φE⟩ₖ ∈ booleanOrder B m c z := by
    have hESyn : φE = ∃¹ (“y x. y ∈ x” ⋏ φA) := rfl
    rw [hESyn]
    have h := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
      ((“y x. y ∈ x” : Semisentence ℒₛₑₜ 2) ⋏ φA) hy
    rw [vbFormulaVal_and] at h
    exact h
  have hMeetDA : m ‘ ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ = z := by
    apply hB.order_antisymm (hB.meet_mem hdB hAyB) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hdB hAyB))
    have hAssoc : m ‘ ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ =
        m ‘ ⟨b, m ‘ ⟨vbMemVal B j m c z y x,
          vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ⟩ₖ :=
      hB.meet_assoc hbB hMyx hAyB
    rw [hAssoc]
    have hMono := hB.meet_mono hbB hbB (hB.meet_mem hMyx hAyB) hEB
      (hB.order_refl hbB) hInstE
    rwa [hMeetBE] at hMono
  -- Show some `t ∈ domain y` has `d ∧ (y ‘ t ∧ ‖t ∈ x‖) ≠ z`, contradicting minimality of `α`.
  have hExDom : ∃ t ∈ domain y,
      m ‘ ⟨d, m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ ≠ z := by
    by_contra hAllZ
    push Not at hAllZ
    have hdLeA : ⟨d, vbFormulaVal B j m c z o (y :> x :> ![]) Empty.elim φA⟩ₖ ∈
        booleanOrder B m c z := by
      have hASyn : φA = ∀¹ ((“z y x. z ∈ x” : Semisentence ℒₛₑₜ 3) 🡒
          (“z y x. z ∉ y” : Semisentence ℒₛₑₜ 3)) := rfl
      rw [hASyn]
      have hMeetA := vbFormulaVal_all_isClassMeet hComp (ε := Empty.elim) hyx
        (fun a ↦ Empty.elim a)
        ((“z y x. z ∈ x” : Semisentence ℒₛₑₜ 3) 🡒 (“z y x. z ∉ y” : Semisentence ℒₛₑₜ 3))
      apply hMeetA.2.2 d hdB
      intro w hw
      have hMwx := vbMemVal_mem hComp hw hx
      have hMwy := vbMemVal_mem hComp hw hy
      have hwyx : ∀ i : Fin 3, InBooleanUniverse B ((w :> y :> x :> ![]) i) :=
        fun i ↦ Fin.cases hw hyx i
      dsimp only
      rw [vbFormulaVal_imp hComp hwyx (fun a ↦ Empty.elim a)]
      change ⟨d, j ‘ ⟨c ‘ (vbMemVal B j m c z w x), c ‘ (vbMemVal B j m c z w y)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      rw [← hB.deMorgan_meet hMwx hMwy]
      have hMeetLe : ⟨m ‘ ⟨vbMemVal B j m c z w x, vbMemVal B j m c z w y⟩ₖ, c ‘ d⟩ₖ ∈
          booleanOrder B m c z := by
        rw [hB.meet_comm hMwx hMwy]
        apply meet_vbMemVal_le_of_domain hComp hw hy hMwx (hB.compl_mem hdB)
        intro t ht
        have htV := inBooleanUniverse_of_mem_domain hy ht
        have hEwt := vbEqVal_mem hComp hw htV
        have hytB := vbVal_mem_carrier hy ht
        have hMtx := vbMemVal_mem hComp htV hx
        have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ, vbMemVal B j m c z w x⟩ₖ,
            m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, y ‘ t⟩ₖ, vbMemVal B j m c z w x⟩ₖ =
              m ‘ ⟨y ‘ t, m ‘ ⟨vbMemVal B j m c z w x, vbEqVal B j m c z w t⟩ₖ⟩ₖ := by
            rw [hB.meet_comm hEwt hytB, hB.meet_assoc hytB hEwt hMwx, hB.meet_comm hEwt hMwx]
          rw [hRearr]
          exact hB.meet_mono hytB hytB (hB.meet_mem hMwx hEwt) hMtx
            (hB.order_refl hytB) (vbMemVal_congr_left hComp hw hx htV)
        have hStep2 : ⟨m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ, c ‘ d⟩ₖ ∈
            booleanOrder B m c z := by
          rw [← hB.join_zero (hB.compl_mem hdB)]
          exact (hB.meet_le_iff_le_compl_join hdB (hB.meet_mem hytB hMtx) hB.zero_mem).mp
            (by rw [hAllZ t ht]; exact hB.order_refl hB.zero_mem)
        exact hB.order_trans (hB.meet_mem (hB.meet_mem hEwt hytB) hMwx)
          (hB.meet_mem hytB hMtx) (hB.compl_mem hdB) hStep1 hStep2
      have hCompLe := (hB.compl_le_compl_iff (hB.meet_mem hMwx hMwy) (hB.compl_mem hdB)).mpr hMeetLe
      rwa [hB.compl_involutive hdB] at hCompLe
    have hdZero : d = z := by
      have h1 := hB.le_meet hdB hAyB hdB (hB.order_refl hdB) hdLeA
      rw [hMeetDA] at h1
      exact hB.order_antisymm hdB hB.zero_mem h1 (hB.zero_le hdB)
    exact hdNeZ hdZero
  obtain ⟨t, ht, htNeZ⟩ := hExDom
  have htV := inBooleanUniverse_of_mem_domain hy ht
  have hytB := vbVal_mem_carrier hy ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hbtNeZ : m ‘ ⟨b, vbMemVal B j m c z t x⟩ₖ ≠ z := by
    intro hbtZ
    apply htNeZ
    apply hB.order_antisymm (hB.meet_mem hdB (hB.meet_mem hytB hMtx)) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hdB (hB.meet_mem hytB hMtx)))
    have hLe : ⟨m ‘ ⟨d, m ‘ ⟨y ‘ t, vbMemVal B j m c z t x⟩ₖ⟩ₖ,
        m ‘ ⟨b, vbMemVal B j m c z t x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hB.meet_mono hdB hbB (hB.meet_mem hytB hMtx) hMtx
        (hB.meet_le_left hbB hMyx) (hB.meet_le_right hytB hMtx)
    rwa [hbtZ] at hLe
  have hlt : vbRank B t ∈ α := hRankY ▸ vbRank_lt_of_mem_domain hy ht
  have hSub := hLeast (vbRank B t) (vbRank_isOrdinal B t) ⟨t, htV, rfl, hbtNeZ⟩
  exact mem_irrefl (vbRank B t) (hSub (vbRank B t) hlt)

/-! ### Part 8: Zermelo Set Theory (`𝗭`) in `V^B` -/

/-- **Zermelo set theory (`𝗭`) holds in `V^B`** (pure `ZF`, choice-free). -/
theorem vbModels_Z {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭 := by
  intro σ hσ
  rcases hσ with hBST | hSep
  · cases hBST with
    | equality _ hφ => exact vbModels_eqAxiom hComp _ hφ
    | empty_set => exact vbModels_empty hComp
    | extensionality => exact vbModels_extentionality hComp
    | pairing => exact vbModels_pairing hComp
    | union => exact vbModels_union hComp
    | power_set => exact vbModels_power hComp
    | infinity => exact vbModels_infinity hComp
    | foundation => exact vbModels_foundation hComp
  · cases hSep with
    | separation φ => exact vbModels_separationSchema hComp φ

end FFL.FirstOrder.SetTheory

/-! ## BooleanUniverseZF -/

namespace FFL.FirstOrder.SetTheory

/-! ### Collection, Replacement, and Full `ZF` in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free), we prove:
1. **Stage-bounding Collection in `V^B`** (`vbCollection_stage_exists`): for any `A ∈ V^B` and
   formula `ψ(y, x, e, ε)`, Replacement over `domain A ×ˢ B` collects the least stage ordinal
   realizing each attainable Boolean value `b = ⟦ψ(y, u, e, ε)⟧^{V^B}` (`u ∈ domain A`), yielding
   an ordinal `γ` such that `vbStage B γ` attains every Boolean value `⟦ψ(y, u, e, ε)⟧^{V^B}`
   for every `u ∈ domain A`.
2. **Collection Schema in `V^B`** (`vbModels_collectionSchema`,
   `vbModels_collectionSchemaSyntactic`): taking `C = vbConstOne o (vbStage B γ)`
   witnesses Collection with Boolean value `o`.
3. **Replacement Schema and Full `ZF` in `V^B`** (`vbModels_replacementSchema`, `vbModels_ZF`,
   `vb_sound_ZF`, `vb_models_of_models_ZF`): every axiom of `𝗭𝗙` — and hence every theorem of `ZF` —
   evaluates to `o` in `V^B`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Definability Helpers and Stage-Bounding Collection in `V^B` -/

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vb_definable_binary_rel {n : ℕ} {R : (Fin (n + 3) → V) → Prop}
    (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation₃[V] (fun u y b : V ↦ R (b :> y :> u :> e)) := by
  let g : Fin (n + 3) → (Fin 3 → V) → V :=
    (fun w ↦ w 2) :> (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact Language.DefinableFunction.projection (2 : Fin 3)
    | succ i =>
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (1 : Fin 3)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
        | succ j => exact Language.DefinableFunction.const (e j)
  have hs := Language.Definable.substitution hR hg
  apply hs.of_iff
  intro w
  dsimp only
  apply iff_of_eq
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases <;> rfl

private theorem vbCollection_leastStage_definable (B : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-relation[V] (fun p α : V ↦
      IsOrdinal α ∧
      (∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p)) ∧
      ∀ β : V, IsOrdinal β → (∃ y ∈ vbStage B β, R3 (kpair.π₁ p) y (kpair.π₂ p)) → α ⊆ β) := by
  let := hR3
  let := vbStage.definable B
  definability

private theorem vbCollection_dom_definable (B : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-predicate[V] (fun p : V ↦
      ∃ y : V, InBooleanUniverse B y ∧ R3 (kpair.π₁ p) y (kpair.π₂ p)) := by
  let := hR3
  let := InBooleanUniverse.definable B
  definability

private theorem vbCollection_stageWitness_definable (B u b : V) (R3 : V → V → V → Prop)
    (hR3 : ℒₛₑₜ-relation₃[V] R3) :
    ℒₛₑₜ-predicate[V] (fun α : V ↦ ∃ y ∈ vbStage B α, R3 u y b) := by
  let := hR3
  let := vbStage.definable B
  definability

/-- **Stage-bounding Collection in `V^B`** (pure `ZF`): for every `A ∈ V^B` and every formula
`ψ(y, u, e, ε)`, there exists an ordinal `γ` such that for every `u ∈ domain A` and every `y ∈ V^B`,
some `y' ∈ vbStage B γ` attains the exact same Boolean truth value
`⟦ψ(y', u, e, ε)⟧^{V^B} = ⟦ψ(y, u, e, ε)⟧^{V^B}`. -/
theorem vbCollection_stage_exists {B j m c z o A : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hA : InBooleanUniverse B A)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) :
    ∃ γ : V, IsOrdinal γ ∧
      ∀ u ∈ domain A, ∀ y : V, InBooleanUniverse B y →
        ∃ y' ∈ vbStage B γ,
          vbFormulaVal B j m c z o (y' :> u :> e) ε ψ =
            vbFormulaVal B j m c z o (y :> u :> e) ε ψ := by
  obtain ⟨R, hR, hRSpec⟩ := (vbFormulaVal_mem_and_definable hComp ε hε ψ).2
  let R3 : V → V → V → Prop := fun u y b ↦ R (b :> y :> u :> e)
  have hR3 : ℒₛₑₜ-relation₃[V] R3 := vb_definable_binary_rel e hR
  let D : V := sep (domain A ×ˢ B)
    (fun p : V ↦ ∃ y : V, InBooleanUniverse B y ∧ R3 (kpair.π₁ p) y (kpair.π₂ p))
    (vbCollection_dom_definable B R3 hR3)
  let L : V → V → Prop := fun p α ↦
    IsOrdinal α ∧
    (∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p)) ∧
    ∀ β : V, IsOrdinal β → (∃ y ∈ vbStage B β, R3 (kpair.π₁ p) y (kpair.π₂ p)) → α ⊆ β
  have hL : ℒₛₑₜ-relation[V] L := vbCollection_leastStage_definable B R3 hR3
  have hUnique : ∀ p ∈ D, ∃! α : V, L p α := by
    intro p hp
    obtain ⟨_, y, hyVB, hyR⟩ := mem_sep_iff.mp hp
    obtain ⟨β₀, hβ₀, hyβ₀⟩ := hyVB
    obtain ⟨α, hα, hWit, hLeast⟩ := exists_least_ordinal_of_exists
      (fun α ↦ ∃ y ∈ vbStage B α, R3 (kpair.π₁ p) y (kpair.π₂ p))
      (vbCollection_stageWitness_definable B (kpair.π₁ p) (kpair.π₂ p) R3 hR3)
      ⟨β₀, hβ₀, y, hyβ₀, hyR⟩
    refine ⟨α, ⟨hα, hWit, hLeast⟩, ?_⟩
    intro α' hα'
    exact subset_antisymm (hα'.2.2 α hα hWit) (hLeast α' hα'.1 hα'.2.1)
  obtain ⟨Ω, hΩ⟩ := replacement_rel_exists_of_mem_existsUnique D L hUnique hL
  have hγ : IsOrdinal (⋃ˢ Ω) := IsOrdinal.sUnion (fun α hα ↦ by
    obtain ⟨p, _, hpα⟩ := (hΩ α).mp hα
    exact hpα.1)
  refine ⟨⋃ˢ Ω, hγ, ?_⟩
  intro u hu y hy
  have huV := inBooleanUniverse_of_mem_domain hA hu
  let b := vbFormulaVal B j m c z o (y :> u :> e) ε ψ
  have hbB : b ∈ B := vbFormulaVal_mem hComp (e := y :> u :> e)
    (fun i ↦ Fin.cases hy (fun j ↦ Fin.cases huV he j) i) hε ψ
  have hRyb : R3 u y b :=
    (hRSpec (y :> u :> e) (fun i ↦ Fin.cases hy (fun j ↦ Fin.cases huV he j) i) b).mpr rfl
  have hpD : ⟨u, b⟩ₖ ∈ D := by
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hu, hbB⟩, y, hy, ?_⟩
    simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hRyb
  obtain ⟨α, hαL, _⟩ := hUnique ⟨u, b⟩ₖ hpD
  have hαΩ : α ∈ Ω := (hΩ α).mpr ⟨⟨u, b⟩ₖ, hpD, hαL⟩
  obtain ⟨y', hy'α, hy'R⟩ := hαL.2.1
  simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hy'R
  have hy'γ : y' ∈ vbStage B (⋃ˢ Ω) :=
    vbStage_mono B hαL.1 hγ (subset_sUnion_of_mem hαΩ) y' hy'α
  have hy'V : InBooleanUniverse B y' := mem_vbStage_inBooleanUniverse hγ hy'γ
  have hEq : b = vbFormulaVal B j m c z o (y' :> u :> e) ε ψ :=
    (hRSpec (y' :> u :> e) (fun i ↦ Fin.cases hy'V (fun j ↦ Fin.cases huV he j) i) b).mp hy'R
  exact ⟨y', hy'γ, hEq.symm⟩

/-! ### Part 2: Collection Schemata in `V^B` -/

/-- Multi-parameter syntactic Collection schema matching `Axiom.replacementSchema`. -/
def Axiom.collectionSchemaSyntactic (φ : Semiproposition ℒₛₑₜ 2) : Sentence ℒₛₑₜ :=
  .univCl “∀ A, ∃ C, ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y”

/-- **Syntactic Collection Schema in `V^B`** (pure `ZF`). -/
theorem vbModels_collectionSchemaSyntactic {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : Semiproposition ℒₛₑₜ 2) :
    VBModelsSentence B j m c z o (Axiom.collectionSchemaSyntactic φ) := by
  have hB := hComp.1
  unfold VBModelsSentence Axiom.collectionSchemaSyntactic
  rw [vbFormulaVal_univCl_eq_one_iff hComp]
  intro ε hε
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hε]
  intro A hA
  have hA1 : ∀ i : Fin 1, InBooleanUniverse B ((A :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hA
  let ψ : Semiproposition ℒₛₑₜ 2 := φ ⇜ ![#1, #0]
  obtain ⟨γ, hγ, hStage⟩ := vbCollection_stage_exists hComp hA (e := ![])
    (fun i ↦ Fin.elim0 i) hε ψ
  let C : V := vbConstOne o (vbStage B γ)
  have hD : ∀ w ∈ vbStage B γ, InBooleanUniverse B w :=
    fun _ hw ↦ mem_vbStage_inBooleanUniverse hγ hw
  have hCV : InBooleanUniverse B C := vbConstOne_inBooleanUniverse hB hD
  have hInst := vbFormulaVal_inst_le_exs hComp hA1 hε
    (“C A. ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y” : Semiproposition ℒₛₑₜ 2) hCV
  have hBody : vbFormulaVal B j m c z o (C :> A :> ![]) ε
      (“C A. ∀ x ∈ A, (∃ y, !φ x y) → ∃ y ∈ C, !φ x y” : Semiproposition ℒₛₑₜ 2) = o := by
    have hCA : ∀ i : Fin 2, InBooleanUniverse B ((C :> A :> ![]) i) := fun i ↦ Fin.cases hCV hA1 i
    let inner : Semiproposition ℒₛₑₜ 3 :=
      “x C A. (∃ y, !φ x y) → ∃ y ∈ C, !φ x y”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp hCA hε #1 inner
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o (C :> A :> ![]) ε (membershipBall #1 inner) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    have huV := inBooleanUniverse_of_mem_domain hA hu
    have huCA : ∀ i : Fin 3, InBooleanUniverse B ((u :> C :> A :> ![]) i) :=
      fun i ↦ Fin.cases huV hCA i
    have hInnerOne : vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε inner = o := by
      rw [vbFormulaVal_imp_eq_one_iff hComp huCA hε]
      let φEx : Semiproposition ℒₛₑₜ 4 := “y x C A. !φ x y”
      have hJoinAll := vbFormulaVal_exs_isClassJoin hComp huCA hε φEx
      have hJoinC := vbFormulaVal_membershipBex_isFamilyJoin hComp huCA hε #1 φEx
      simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hJoinC
      change ⟨vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε (∃¹ φEx),
        vbFormulaVal B j m c z o (u :> C :> A :> ![]) ε (membershipBex #1 φEx)⟩ₖ ∈
        booleanOrder B m c z
      apply hJoinAll.2.2 _ hJoinC.1
      intro y hy
      obtain ⟨y', hy'γ, hEqψ⟩ := hStage u hu y hy
      have hEvalEq (w : V) :
          vbFormulaVal B j m c z o (w :> u :> C :> A :> ![]) ε φEx =
            vbFormulaVal B j m c z o (w :> u :> ![]) ε ψ := by
        change vbFormulaVal B j m c z o (w :> u :> C :> A :> ![]) ε (φ ⇜ ![#1, #0]) =
          vbFormulaVal B j m c z o (w :> u :> ![]) ε (φ ⇜ ![#1, #0])
        rw [vbFormulaVal_substs, vbFormulaVal_substs]
        congr 1
        funext i; fin_cases i <;> simp
      have hy'Dom : y' ∈ domain C := by
        simpa only [C, domain_vbConstOne] using hy'γ
      have hInstC := hJoinC.2.1 y' hy'Dom
      dsimp only at hInstC
      have hCy' : C ‘ y' = o := vbConstOne_apply hy'γ
      have hValB : vbFormulaVal B j m c z o (y' :> u :> C :> A :> ![]) ε φEx ∈ B :=
        vbFormulaVal_mem hComp (e := y' :> u :> C :> A :> ![])
          (fun i ↦ Fin.cases (hD y' hy'γ) huCA i) hε φEx
      rw [hCy', hB.meet_comm hB.one_mem hValB, hB.meet_one hValB] at hInstC
      dsimp only
      rw [hEvalEq y, ← hEqψ, ← hEvalEq y']
      exact hInstC
    dsimp only
    rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hA hu))]
    exact hB.order_refl hB.one_mem
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp hA1 hε _) hInst

/-- **Single-parameter Collection Schema (`Axiom.collectionSchema`) in `V^B`** (pure `ZF`). -/
theorem vbModels_collectionSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : Semisentence ℒₛₑₜ 3) :
    VBModelsSentence B j m c z o (Axiom.collectionSchema φ) := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.collectionSchema
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro p hp
  have hp1 : ∀ i : Fin 1, InBooleanUniverse B ((p :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hp
  rw [vbFormulaVal_all_eq_one_iff hComp hp1 (fun a ↦ Empty.elim a)]
  intro A hA
  have hAp : ∀ i : Fin 2, InBooleanUniverse B ((A :> p :> ![]) i) := fun i ↦ Fin.cases hA hp1 i
  let ψ : Semisentence ℒₛₑₜ 3 := φ ⇜ ![#1, #0, #2]
  obtain ⟨γ, hγ, hStage⟩ := vbCollection_stage_exists hComp hA (e := ![p]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i; exact hp) (fun a ↦ Empty.elim a) ψ
  let C : V := vbConstOne o (vbStage B γ)
  have hD : ∀ w ∈ vbStage B γ, InBooleanUniverse B w :=
    fun _ hw ↦ mem_vbStage_inBooleanUniverse hγ hw
  have hCV : InBooleanUniverse B C := vbConstOne_inBooleanUniverse hB hD
  have hInst := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hAp (fun a ↦ Empty.elim a)
    (“C A p. ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p” : Semisentence ℒₛₑₜ 3) hCV
  have hBody : vbFormulaVal B j m c z o (C :> A :> p :> ![]) Empty.elim
      (“C A p. ∀ x ∈ A, (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p” : Semisentence ℒₛₑₜ 3) = o := by
    have hCAp : ∀ i : Fin 3, InBooleanUniverse B ((C :> A :> p :> ![]) i) :=
      fun i ↦ Fin.cases hCV hAp i
    let inner : Semisentence ℒₛₑₜ 4 :=
      “x C A p. (∃ y, !φ x y p) → ∃ y ∈ C, !φ x y p”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) hCAp
      (fun a ↦ Empty.elim a) #1 inner
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o (C :> A :> p :> ![]) Empty.elim (membershipBall #1 inner) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    have huV := inBooleanUniverse_of_mem_domain hA hu
    have huCAp : ∀ i : Fin 4, InBooleanUniverse B ((u :> C :> A :> p :> ![]) i) :=
      fun i ↦ Fin.cases huV hCAp i
    have hInnerOne : vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim inner = o := by
      rw [vbFormulaVal_imp_eq_one_iff hComp huCAp (fun a ↦ Empty.elim a)]
      let φEx : Semisentence ℒₛₑₜ 5 := “y x C A p. !φ x y p”
      have hJoinAll := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) huCAp
        (fun a ↦ Empty.elim a) φEx
      have hJoinC := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) huCAp
        (fun a ↦ Empty.elim a) #1 φEx
      simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hJoinC
      change ⟨vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim (∃¹ φEx),
        vbFormulaVal B j m c z o (u :> C :> A :> p :> ![]) Empty.elim (membershipBex #1 φEx)⟩ₖ ∈
        booleanOrder B m c z
      apply hJoinAll.2.2 _ hJoinC.1
      intro y hy
      obtain ⟨y', hy'γ, hEqψ⟩ := hStage u hu y hy
      have hEvalEq (w : V) :
          vbFormulaVal B j m c z o (w :> u :> C :> A :> p :> ![]) Empty.elim φEx =
            vbFormulaVal B j m c z o (w :> u :> ![p]) Empty.elim ψ := by
        change vbFormulaVal B j m c z o (w :> u :> C :> A :> p :> ![]) Empty.elim
            (φ ⇜ ![#1, #0, #4]) =
          vbFormulaVal B j m c z o (w :> u :> ![p]) Empty.elim (φ ⇜ ![#1, #0, #2])
        rw [vbFormulaVal_substs, vbFormulaVal_substs]
        congr 1
        funext i; fin_cases i <;> simp
      have hy'Dom : y' ∈ domain C := by
        simpa only [C, domain_vbConstOne] using hy'γ
      have hInstC := hJoinC.2.1 y' hy'Dom
      dsimp only at hInstC
      have hCy' : C ‘ y' = o := vbConstOne_apply hy'γ
      have hValB : vbFormulaVal B j m c z o (y' :> u :> C :> A :> p :> ![]) Empty.elim φEx ∈ B :=
        vbFormulaVal_mem hComp (ε := Empty.elim) (e := y' :> u :> C :> A :> p :> ![])
          (fun i ↦ Fin.cases (hD y' hy'γ) huCAp i) (fun a ↦ Empty.elim a) φEx
      rw [hCy', hB.meet_comm hB.one_mem hValB, hB.meet_one hValB] at hInstC
      dsimp only
      rw [hEvalEq y, ← hEqψ, ← hEvalEq y']
      exact hInstC
    dsimp only
    rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hA hu))]
    exact hB.order_refl hB.one_mem
  rw [hBody] at hInst
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hAp (fun a ↦ Empty.elim a) _) hInst

/-! ### Part 3: Replacement Schema and Full `ZF` in `V^B` -/

/-- **Axiom Schema of Replacement in `V^B`** (pure `ZF`): deduced from `𝗭` + Collection via
first-order transfer (`vb_models_of_models`). -/
theorem vbModels_replacementSchema {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (φ : Semiproposition ℒₛₑₜ 2) :
    VBModelsSentence B j m c z o (Axiom.replacementSchema φ) := by
  let T : SetTheory := 𝗭 ∪ {Axiom.collectionSchemaSyntactic φ}
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭) (inferInstance : 𝗭 ⪯ T)
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_Z hComp)
      (vbModelsTheory_singleton (vbModels_collectionSchemaSyntactic hComp φ))
  apply vb_models_of_models hComp T hT (Axiom.replacementSchema φ)
  intro M _ _ hM
  have : M↓[ℒₛₑₜ] ⊧* 𝗭 :=
    Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
  have hCollM : M↓[ℒₛₑₜ] ⊧ Axiom.collectionSchemaSyntactic φ :=
    Semantics.modelsSet_iff.mp hM (Or.inr (Set.mem_singleton _))
  have hColl : ∀ f : ℕ → M, ∀ X : M, ∃ C : M,
      ∀ x ∈ X, (∃ y : M, Semiformula.Eval (M := M) ![x, y] f φ) →
        ∃ y ∈ C, Semiformula.Eval (M := M) ![x, y] f φ := by
    have hRaw : ∀ f : ℕ → M, ∀ X : M, ∃ C : M,
        ∀ x ∈ X, ∀ y : M, Semiformula.Eval (M := M) ![x, y] f φ →
          ∃ y' ∈ C, Semiformula.Eval (M := M) ![x, y'] f φ := by
      simpa [models_iff, Axiom.collectionSchemaSyntactic, Semiformula.eval_univCl,
        Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using hCollM
    intro f X
    obtain ⟨C, hC⟩ := hRaw f X
    exact ⟨C, fun x hx ⟨y, hy⟩ ↦ hC x hx y hy⟩
  suffices H : ∀ f : ℕ → M,
      (∀ x : M, ∃! y : M, Semiformula.Eval (M := M) ![x, y] f φ) →
        ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x ∈ X, Semiformula.Eval (M := M) ![x, y] f φ by
    simpa [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using H
  intro f hFun X
  obtain ⟨C, hC⟩ := hColl f X
  let R : M → M → Prop := fun x y ↦ Semiformula.Eval (M := M) ![x, y] f φ
  have hR : ℒₛₑₜ-relation[M] R := by
    refine ⟨Rew.rewriteMap f ▹ φ, fun v ↦ ?_⟩
    have hv : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
    change Semiformula.Eval (M := M) v id (Rew.rewriteMap f ▹ φ) ↔
      Semiformula.Eval (M := M) ![v 0, v 1] f φ
    rw [Semiformula.eval_rewriteMap, hv]
    rfl
  let := hR
  let Y : M := {y ∈ C ; ∃ x ∈ X, R x y}
  refine ⟨Y, fun y ↦ ?_⟩
  simp only [Y, mem_sep_iff]
  constructor
  · exact And.right
  · rintro ⟨x, hxX, hRxy⟩
    refine ⟨?_, x, hxX, hRxy⟩
    obtain ⟨y', hy'C, hRxy'⟩ := hC x hxX ⟨y, hRxy⟩
    have hyEq : y = y' := (hFun x).unique hRxy hRxy'
    rwa [hyEq]

/-- **Zermelo-Fraenkel Set Theory (`𝗭𝗙`) holds in `V^B`** (pure `ZF`, choice-free). -/
theorem vbModels_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭𝗙 := by
  intro σ hσ
  rcases hσ with hZ | hRepl
  · exact vbModels_Z hComp σ hZ
  · cases hRepl with
    | replacement φ => exact vbModels_replacementSchema hComp φ

/-- Every sentence provable in `ZF` evaluates to `o` in `V^B`. -/
theorem vb_sound_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙 ⊢ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp (vbModels_ZF hComp) hd

/-- Every sentence holding in all `SetStructure` models of `ZF` evaluates to `o` in `V^B`. -/
theorem vb_models_of_models_ZF {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (σ : Sentence ℒₛₑₜ)
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙], M↓[ℒₛₑₜ] ⊧ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_models_of_models hComp 𝗭𝗙 (vbModels_ZF hComp) σ H

end FFL.FirstOrder.SetTheory

/-! ## BooleanUniverseZFC -/

namespace FFL.FirstOrder.SetTheory

/-! ### Axiom of Choice, Well-Ordering, and `ZFC` in the Boolean-Valued Universe `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)`:
1. **`Σ₁` well-orderability of check names** (`sigmaOneWellOrderable`,
   `sigmaOneWellOrderable_isSigmaOneSyntactic`, `vbFormulaVal_sigmaOneWellOrderable_check`,
   `vbFormulaVal_isWellOrderable_check`): under `HasChoice V`, every set `X` admits a surjection
   (in fact bijection) from an ordinal `α`, which is a syntactic `Σ₁` property; by `Σ₁` upward
   absoluteness, every check name `X̌` satisfies both `sigmaOneWellOrderable` and
   `IsWellOrderable.dfn` with Boolean value `o`.
2. **Internal Kuratowski pairs and covering functions** (`vbKPair_satisfies_boundedKPair`,
   `vbSurjCover`, `vbSurjCover_satisfies_formula`, `vbSurjCover_isFunctionCovering`): in pure `ZF`,
   for every `x ∈ V^B`, the constant-`o` name `g = vbSurjCover o x` on
   `{vbKPair o (vbCheck o t) t | t ∈ domain x}` satisfies with Boolean value `o` that `g` is a
   function with domain `(domain x)̌` whose range contains `x`.
3. **Well-Ordering, Axiom of Choice, and `ZFC` in `V^B`** (`vbModels_wellOrdering`,
   `vbModels_choice`, `vbModels_AC`, `vbModels_ZFC`, `vb_sound_ZFC`): combining (1) and (2) under
   `HasChoice V`, every `x ∈ V^B` is covered by a function on a well-orderable set, hence `V^B`
   satisfies `Axiom.wellOrdering`, `Axiom.choice`, and full `𝗭𝗙𝗖`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: `Σ₁` Characterization of Well-Orderability and Check-Name Absoluteness -/

/-- A syntactic `Σ₁` formula characterizing well-orderability (surjection from an ordinal):
`∃ α, ∃ f, IsOrdinal α ∧ f ∈ X ^ α ∧ ∀ x ∈ X, ∃ β ∈ α, ⟨β, x⟩ₖ ∈ f`. -/
def sigmaOneWellOrderable : Semisentence ℒₛₑₜ 1 :=
  ∃¹ (∃¹ (
    (Rew.bind ![#1] Empty.elim ▹ IsOrdinal.dfn) ⋏
    boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #2 (membershipBex #2 (boundedPairMemGraph #2 #0 #1))))

theorem sigmaOneWellOrderable_isSigmaOneSyntactic :
    IsSigmaOneSyntactic sigmaOneWellOrderable :=
  .exs (.exs (.bounded
    (.and (isOrdinal_membershipBounded.rew _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.ball _ (.bex _ (boundedPairMemGraph_membershipBounded _ _ _)))))))

theorem eval_sigmaOneWellOrderable_iff (X : V) :
    V ⊧/![X] sigmaOneWellOrderable ↔
      ∃ α : V, IsOrdinal α ∧ ∃ f : V, f ∈ X ^ α ∧ ∀ x ∈ X, ∃ β ∈ α, ⟨β, x⟩ₖ ∈ f := by
  simp [sigmaOneWellOrderable, Semiformula.eval_rew, Function.comp_def, Empty.eq_elim,
    Matrix.constant_eq_singleton]

/-- In any model of `ZF`, `sigmaOneWellOrderable X` implies `IsWellOrderable X`. -/
theorem isWellOrderable_of_sigmaOneWellOrderable {X : V}
    (h : V ⊧/![X] sigmaOneWellOrderable) : IsWellOrderable X := by
  obtain ⟨α, hα, f, hf, hSurj⟩ := (eval_sigmaOneWellOrderable_iff X).mp h
  let L : V → V → Prop := fun x β ↦
    IsOrdinal β ∧ (β ∈ α ∧ ⟨β, x⟩ₖ ∈ f) ∧
    ∀ γ : V, IsOrdinal γ → (γ ∈ α ∧ ⟨γ, x⟩ₖ ∈ f) → β ⊆ γ
  have hL : ℒₛₑₜ-relation[V] L := by unfold L; definability
  let := hL
  let h : V := {p ∈ X ×ˢ α ; L (kpair.π₁ p) (kpair.π₂ p)}
  have hhFun : h ∈ α ^ X := by
    apply mem_function.intro sep_subset
    intro x hx
    obtain ⟨β₀, hβ₀α, hβ₀f⟩ := hSurj x hx
    obtain ⟨β, hβOrd, ⟨hβα, hβf⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun γ ↦ γ ∈ α ∧ ⟨γ, x⟩ₖ ∈ f) (by definability) ⟨β₀, hα.of_mem hβ₀α, hβ₀α, hβ₀f⟩
    refine ⟨β, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hβα⟩, ?_⟩, ?_⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hβOrd, ⟨hβα, hβf⟩, hLeast⟩
    · intro β' hβ'
      have hL' : L x β' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hβ').2
      exact subset_antisymm (hL'.2.2 β hβOrd ⟨hβα, hβf⟩) (hLeast β' hL'.1 hL'.2.1)
  have hhInj : Injective h := by
    intro x₁ x₂ β h₁ h₂
    have hL₁ : L x₁ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₁).2
    have hL₂ : L x₂ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₂).2
    exact (exists_unique_of_mem_function hf β hL₁.2.1.1).unique hL₁.2.1.2 hL₂.2.1.2
  exact isWellOrderable_of_cardLE_ordinal hα ⟨h, hhFun, hhInj⟩

/-- Under `HasChoice V`, every ground-model set `X` satisfies `sigmaOneWellOrderable`. -/
theorem eval_sigmaOneWellOrderable_of_hasChoice (hAC : HasChoice V) (X : V) :
    V ⊧/![X] sigmaOneWellOrderable := by
  obtain ⟨c, _, hc⟩ := hAC.exists_power_choiceFunction X
  obtain ⟨α, hα, f, hfFun, _, hfRan⟩ := exists_ordinal_bijection_of_power_choiceFunction hc
  refine (eval_sigmaOneWellOrderable_iff X).mpr ⟨α, hα, f, hfFun, ?_⟩
  intro x hx
  have hxRan : x ∈ range f := hfRan.symm ▸ hx
  obtain ⟨β, hβx⟩ := mem_range_iff.mp hxRan
  exact ⟨β, (mem_of_mem_functions hfFun hβx).1, hβx⟩

/-- Under `HasChoice V`, every check name `X̌` satisfies `sigmaOneWellOrderable` with Boolean value
`o` in `V^B` (by `Σ₁` upward absoluteness). -/
theorem vbFormulaVal_sigmaOneWellOrderable_check {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (X : V) :
    vbFormulaVal B j m c z o ![vbCheck o X] Empty.elim sigmaOneWellOrderable = o := by
  have hUp := sigmaOneWellOrderable_isSigmaOneSyntactic.vbFormulaVal_check_upward hComp
    ![X] Empty.elim (eval_sigmaOneWellOrderable_of_hasChoice hAC X)
  have h1 : (vbCheck o ∘ ![X]) = ![vbCheck o X] := by funext i; fin_cases i; rfl
  have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
  rwa [h1, hE] at hUp

/-- Under `HasChoice V`, every check name `X̌` satisfies `IsWellOrderable.dfn` with Boolean value
`o` in `V^B`. -/
theorem vbFormulaVal_isWellOrderable_check {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAC : HasChoice V) (X : V) :
    vbFormulaVal B j m c z o ![vbCheck o X] Empty.elim IsWellOrderable.dfn = o := by
  have hB := hComp.1
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := sigmaOneWellOrderable) (ψ := IsWellOrderable.dfn)
    (fun M _ _ _ ↦ by
      suffices H : ∀ Y : M, M ⊧/![Y] sigmaOneWellOrderable → IsWellOrderable Y by
        simpa [models_iff, allClosure_succ, Semiformula.eval_all,
          IsWellOrderable.defined.eval_iff] using H
      intro Y hY
      exact isWellOrderable_of_sigmaOneWellOrderable hY)
    (e := ![vbCheck o X]) (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB X)
  rw [vbFormulaVal_sigmaOneWellOrderable_check hComp hAC X] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) (e := ![vbCheck o X])
      (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB X)
      (fun a ↦ Empty.elim a) IsWellOrderable.dfn) hLe

/-! ### Part 2: Internal Ordered Pairs (`vbKPair`) in `V^B` -/

/-- `vbPair o u v` satisfies `boundedDoubleton` with Boolean value `o`. -/
theorem vbPair_satisfies_boundedDoubleton {B j m c z o u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    vbFormulaVal B j m c z o ![vbPair o u v, u, v] Empty.elim boundedDoubleton = o := by
  have hB := hComp.1
  have hpV := vbPair_inBooleanUniverse hB hu hv
  have he : ∀ i : Fin 3, InBooleanUniverse B ((![vbPair o u v, u, v] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact hu
    · exact hv
  have hMemU : vbMemVal B j m c z u (vbPair o u v) = o := by
    rw [vbMemVal_vbPair hComp hu hv hu, vbEqVal_refl hComp hu,
      hB.join_comm hB.one_mem (vbEqVal_mem hComp hu hv), hB.join_one (vbEqVal_mem hComp hu hv)]
  have hMemV : vbMemVal B j m c z v (vbPair o u v) = o := by
    rw [vbMemVal_vbPair hComp hu hv hv, vbEqVal_refl hComp hv,
      hB.join_one (vbEqVal_mem hComp hv hu)]
  have hAll : vbFormulaVal B j m c z o ![vbPair o u v, u, v] Empty.elim
      (membershipBall #0
        (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #1] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #2])) = o := by
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he
      (fun a ↦ Empty.elim a) #0
      (Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #1] ⋎
        Semiformula.rel Language.Set.Rel.eq ![#0, Rew.bShift #2])
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htPair : t ∈ doubleton u v := by
      simpa only [vbPair, domain_vbConstOne] using ht
    change ⟨o, j ‘ ⟨c ‘ ((vbPair o u v) ‘ t),
      j ‘ ⟨vbEqVal B j m c z t u, vbEqVal B j m c z t v⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rcases mem_doubleton_iff.mp htPair with rfl | rfl
    · rw [vbEqVal_refl hComp hu, hB.join_comm hB.one_mem (vbEqVal_mem hComp hu hv),
        hB.join_one (vbEqVal_mem hComp hu hv),
        hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV ht))]
      exact hB.order_refl hB.one_mem
    · rw [vbEqVal_refl hComp hv, hB.join_one (vbEqVal_mem hComp hv hu),
        hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV ht))]
      exact hB.order_refl hB.one_mem
  simp only [boundedDoubleton, boundedDoubletonGraph, vbFormulaVal_and, vbFormulaVal_rel_mem,
    Semiterm.val_bvar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  have hTail : Matrix.vecHead (Matrix.vecTail ![u, v]) = v := rfl
  rw [hTail, hMemU, hMemV, hAll, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

private theorem vbFormulaVal_boundedDoubletonGraph {B j m c z o : V} {n : ℕ}
    (e : Fin n → V) (u x y : Semiterm ℒₛₑₜ Empty n) :
    vbFormulaVal B j m c z o e Empty.elim (boundedDoubletonGraph u x y) =
      vbFormulaVal B j m c z o
        ![u.val (M := V) e Empty.elim, x.val (M := V) e Empty.elim, y.val (M := V) e Empty.elim]
        Empty.elim boundedDoubleton := by
  simp only [boundedDoubleton, boundedDoubletonGraph, membershipBall,
    vbFormulaVal_and, vbFormulaVal_rel_mem, vbFormulaVal_all, vbFormulaVal_or,
    vbFormulaVal_nrel_mem, vbFormulaVal_rel_eq, Semiterm.val_bvar, Semiterm.val_bShift,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- `vbKPair o a b` satisfies `boundedKPair` with Boolean value `o`. -/
theorem vbKPair_satisfies_boundedKPair {B j m c z o a b : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (ha : InBooleanUniverse B a) (hb : InBooleanUniverse B b) :
    vbFormulaVal B j m c z o ![vbKPair o a b, a, b] Empty.elim boundedKPair = o := by
  have hB := hComp.1
  let s := vbSingleton o a
  let t := vbPair o a b
  let p := vbKPair o a b
  have hsV : InBooleanUniverse B s := vbSingleton_inBooleanUniverse hB ha
  have htV : InBooleanUniverse B t := vbPair_inBooleanUniverse hB ha hb
  have hpV : InBooleanUniverse B p := vbKPair_inBooleanUniverse hB ha hb
  have he3 : ∀ i : Fin 3, InBooleanUniverse B ((![p, a, b] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact ha
    · exact hb
  have hJoin1 := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he3
    (fun a ↦ Empty.elim a) #0
    (membershipBex (Rew.bShift #0)
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
        (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
          boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0)))
  simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hJoin1
  change vbFormulaVal B j m c z o ![p, a, b] Empty.elim (boundedKPairGraph #0 #1 #2) = o
  have hsDom : s ∈ domain p := by
    change s ∈ domain (vbConstOne o (doubleton s t))
    rw [domain_vbConstOne]
    exact mem_doubleton_iff.mpr (Or.inl rfl)
  have htDom : t ∈ domain p := by
    change t ∈ domain (vbConstOne o (doubleton s t))
    rw [domain_vbConstOne]
    exact mem_doubleton_iff.mpr (Or.inr rfl)
  have hps : p ‘ s = o := vbConstOne_apply (mem_doubleton_iff.mpr (Or.inl rfl))
  have hpt : p ‘ t = o := vbConstOne_apply (mem_doubleton_iff.mpr (Or.inr rfl))
  have hStep1 := hJoin1.2.1 s hsDom
  dsimp only at hStep1
  rw [hps] at hStep1
  have he4 : ∀ i : Fin 4, InBooleanUniverse B ((s :> ![p, a, b]) i) := fun i ↦ Fin.cases hsV he3 i
  have hJoin2 := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
    (fun a ↦ Empty.elim a) (Rew.bShift #0)
    (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
        boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0))
  have hShift0 :
      (Rew.bShift (#0 : Semiterm ℒₛₑₜ Empty 3)).val (M := V) (s :> ![p, a, b]) Empty.elim = p := by
    simp
  rw [hShift0] at hJoin2
  have hStep2 := hJoin2.2.1 t htDom
  dsimp only at hStep2
  rw [hpt] at hStep2
  -- Evaluate the three conjuncts at `(t :> s :> ![p, a, b])`:
  have hC1 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1))) = o := by
    rw [boundedSingletonGraph, vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp ha ha
  have hC2 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2))) = o := by
    rw [vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp ha hb
  have hC3 : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0) = o := by
    rw [vbFormulaVal_boundedDoubletonGraph]
    exact vbPair_satisfies_boundedDoubleton hComp hsV htV
  have hBodyOne : vbFormulaVal B j m c z o (t :> s :> ![p, a, b]) Empty.elim
      (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
        (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
          boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0)) = o := by
    rw [vbFormulaVal_and, vbFormulaVal_and, hC1, hC2, hC3,
      hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]
  rw [hBodyOne, hB.meet_self hB.one_mem] at hStep2
  have hInnerOne : vbFormulaVal B j m c z o (s :> ![p, a, b]) Empty.elim
      (membershipBex (Rew.bShift #0)
        (boundedSingletonGraph #1 (Rew.bShift (Rew.bShift #1)) ⋏
          (boundedDoubletonGraph #0 (Rew.bShift (Rew.bShift #1)) (Rew.bShift (Rew.bShift #2)) ⋏
            boundedDoubletonGraph (Rew.bShift (Rew.bShift #0)) #1 #0))) = o :=
    hB.eq_one_of_one_le hJoin2.1 hStep2
  rw [hInnerOne, hB.meet_self hB.one_mem] at hStep1
  exact hB.eq_one_of_one_le hJoin1.1 hStep1

/-- Injectivity of `boundedKPair` in `V^B`: for any `a, b, u, v ∈ V^B`,
`⟦boundedKPair (vbKPair o a b) u v⟧^{V^B} ≤_B ‖a = u‖ ∧ ‖b = v‖`. -/
theorem vbBoundedKPair_vbKPair_le {B j m c z o a b u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (ha : InBooleanUniverse B a) (hb : InBooleanUniverse B b)
    (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    ⟨vbFormulaVal B j m c z o ![vbKPair o a b, u, v] Empty.elim boundedKPair,
     m ‘ ⟨vbEqVal B j m c z a u, vbEqVal B j m c z b v⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let p := vbKPair o a b
  have hpV : InBooleanUniverse B p := vbKPair_inBooleanUniverse hB ha hb
  let φL : Semisentence ℒₛₑₜ 5 := “p a b u v. !boundedKPair p a b ∧ !boundedKPair p u v”
  let φR : Semisentence ℒₛₑₜ 5 := “p a b u v. a = u ∧ b = v”
  have he5 : ∀ i : Fin 5, InBooleanUniverse B ((![p, a, b, u, v] : Fin 5 → V) i) := fun i ↦ by
    fin_cases i
    · exact hpV
    · exact ha
    · exact hb
    · exact hu
    · exact hv
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := φL) (ψ := φR)
    (fun M _ _ _ ↦ by
      suffices H : ∀ p a b u v : M,
          (M ⊧/![p, a, b] boundedKPair ∧ M ⊧/![p, u, v] boundedKPair) → a = u ∧ b = v by
        simp [models_iff, φL, φR, allClosure_succ, Semiformula.eval_all]
      intro p a b u v ⟨h1, h2⟩
      have h1' : p = ⟨a, b⟩ₖ := (eval_boundedKPairGraph_iff #0 #1 #2 ![p, a, b] Empty.elim).mp h1
      have h2' : p = ⟨u, v⟩ₖ := (eval_boundedKPairGraph_iff #0 #1 #2 ![p, u, v] Empty.elim).mp h2
      exact kpair_inj (h1'.symm.trans h2'))
    he5
  have hLhsEq : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim φL =
      vbFormulaVal B j m c z o ![p, u, v] Empty.elim boundedKPair := by
    have h1 : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim
        (boundedKPair ⇜ ![#0, #1, #2]) = o := by
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 5) i).val (M := V)
          ![p, a, b, u, v] Empty.elim) = ![p, a, b] := by
        funext i; fin_cases i <;> rfl
      rw [hVec]
      exact vbKPair_satisfies_boundedKPair hComp ha hb
    have h2 : vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim
        (boundedKPair ⇜ ![#0, #3, #4]) =
        vbFormulaVal B j m c z o ![p, u, v] Empty.elim boundedKPair := by
      rw [vbFormulaVal_substs]
      congr 1
      funext i; fin_cases i <;> rfl
    change m ‘ ⟨vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim (boundedKPair ⇜ ![#0, #1, #2]),
      vbFormulaVal B j m c z o ![p, a, b, u, v] Empty.elim (boundedKPair ⇜ ![#0, #3, #4])⟩ₖ = _
    rw [h1, h2]
    have hValB := vbFormulaVal_mem hComp (ε := Empty.elim) (e := ![p, u, v])
      (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
    rw [hB.meet_comm hB.one_mem hValB, hB.meet_one hValB]
  rw [hLhsEq] at hLe
  exact hLe

/-! ### Part 3: The Covering Function `vbSurjCover o x` on `(domain x)̌` -/

/-- The domain `{vbKPair o (vbCheck o t) t | t ∈ domain x}` of the canonical covering function
for `x ∈ V^B`. -/
noncomputable def vbSurjCoverDomain (o x : V) : V :=
  repl (fun t ↦ vbKPair o (vbCheck o t) t) (by let := vbCheck.definable o; definability) (domain x)

theorem mem_vbSurjCoverDomain_iff {o x p : V} :
    p ∈ vbSurjCoverDomain o x ↔ ∃ t ∈ domain x, p = vbKPair o (vbCheck o t) t :=
  repl_spec (by let := vbCheck.definable o; definability)

/-- The canonical covering function `g ∈ V^B`: constant-`o` on
`{vbKPair o (vbCheck o t) t | t ∈ domain x}`. -/
noncomputable def vbSurjCover (o x : V) : V :=
  vbConstOne o (vbSurjCoverDomain o x)

theorem vbSurjCover_inBooleanUniverse {B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbSurjCover o x) :=
  vbConstOne_inBooleanUniverse hB (fun p hp ↦ by
    obtain ⟨t, ht, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp
    exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB t)
      (inBooleanUniverse_of_mem_domain hx ht))

/-- First-order formula asserting that `g` is a function on `W` whose range contains `x`. -/
def vbIsSurjCoverFormula : Semisentence ℒₛₑₜ 3 :=
  “g W x.
    (∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v) ∧
    (∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v) ∧
    (∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂) ∧
    (∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y)”

/-- Standard set-theoretic phrasing using `IsFunction.dfn`, `domain.dfn`, and `range.dfn`:
`IsFunction g ∧ domain g = W ∧ x ⊆ range g`. -/
def vbIsFunctionCovering : Semisentence ℒₛₑₜ 3 :=
  f“g W x. !IsFunction.dfn g ∧ !domain.dfn g = W ∧ x ⊆ !range.dfn g”

/-- For every `x ∈ V^B`, `vbSurjCover o x` satisfies `vbIsSurjCoverFormula` on
`((domain x)̌, x)` with Boolean value `o` (pure `ZF`). -/
theorem vbSurjCover_satisfies_formula {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbFormulaVal B j m c z o ![vbSurjCover o x, vbCheck o (domain x), x] Empty.elim
      vbIsSurjCoverFormula = o := by
  have hB := hComp.1
  let g := vbSurjCover o x
  let W := vbCheck o (domain x)
  have hgV : InBooleanUniverse B g := vbSurjCover_inBooleanUniverse hB hx
  have hWV : InBooleanUniverse B W := vbCheck_inBooleanUniverse hB (domain x)
  have he3 : ∀ i : Fin 3, InBooleanUniverse B ((![g, W, x] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i
    · exact hgV
    · exact hWV
    · exact hx
  -- Conjunct 1: `∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v`
  have hC1 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3) = o := by
    let body1 : Semisentence ℒₛₑₜ 4 := “p g W x. ∃ u ∈ W, ∃ v, !boundedKPair p u v”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #0 body1
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #0 body1) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro p hp
    have hpG : p ∈ vbSurjCoverDomain o x := by
      simpa only [g, vbSurjCover, domain_vbConstOne] using hp
    obtain ⟨t, ht, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hpG
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have hpV := vbKPair_inBooleanUniverse hB htCV htV
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbKPair o (vbCheck o t) t :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases hpV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
        body1 = o := by
      let body1a : Semisentence ℒₛₑₜ 5 := “u p g W x. ∃ v, !boundedKPair p u v”
      have hJoinW := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #2 body1a
      have hValW : (#2 : Semiterm ℒₛₑₜ Empty 4).val (M := V)
          (vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim = W := rfl
      rw [hValW] at hJoinW
      have huDom : vbCheck o t ∈ domain W := mem_domain_vbCheck_iff.mpr ⟨t, ht, rfl⟩
      have hInstW := hJoinW.2.1 (vbCheck o t) huDom
      dsimp only at hInstW
      rw [vbCheck_apply huDom] at hInstW
      have he5 : ∀ i : Fin 5, InBooleanUniverse B
          ((vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htCV he4 i
      have hInstV := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) he5 (fun a ↦ Empty.elim a)
        (“v u p g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) htV
      have hPairOne : vbFormulaVal B j m c z o
          (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
          (“v u p g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#2, #1, #0]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦
            ((![#2, #1, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).val (M := V)
            (t :> vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne] at hInstV
      have hExVOne : vbFormulaVal B j m c z o
          (vbCheck o t :> vbKPair o (vbCheck o t) t :> ![g, W, x]) Empty.elim body1a = o :=
        hB.eq_one_of_one_le
          (vbFormulaVal_mem hComp (ε := Empty.elim) he5 (fun a ↦ Empty.elim a) body1a) hInstV
      rw [hExVOne, hB.meet_self hB.one_mem] at hInstW
      exact hB.eq_one_of_one_le hJoinW.1 hInstW
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 2: `∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v`
  have hC2 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3) = o := by
    let body2 : Semisentence ℒₛₑₜ 4 := “u g W x. ∃ v, ∃ p ∈ g, !boundedKPair p u v”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #1 body2
    simp only [Semiterm.val_bvar, Matrix.cons_val_one, Matrix.cons_val_zero] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #1 body2) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro u hu
    obtain ⟨t, ht, rfl⟩ := mem_domain_vbCheck_iff.mp hu
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbCheck o t :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases htCV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (vbCheck o t :> ![g, W, x]) Empty.elim body2 = o := by
      let body2a : Semisentence ℒₛₑₜ 5 := “v u g W x. ∃ p ∈ g, !boundedKPair p u v”
      have hInstV := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) he4 (fun a ↦ Empty.elim a)
        body2a htV
      have he5 : ∀ i : Fin 5, InBooleanUniverse B ((t :> vbCheck o t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htV he4 i
      have hJoinG := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he5
        (fun a ↦ Empty.elim a) #2 (“p v u g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6)
      have hValG : (#2 : Semiterm ℒₛₑₜ Empty 5).val (M := V)
          (t :> vbCheck o t :> ![g, W, x]) Empty.elim = g := rfl
      rw [hValG] at hJoinG
      have hpMem : vbKPair o (vbCheck o t) t ∈ vbSurjCoverDomain o x :=
        mem_vbSurjCoverDomain_iff.mpr ⟨t, ht, rfl⟩
      have hpDom : vbKPair o (vbCheck o t) t ∈ domain g := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hpMem
      have hInstG := hJoinG.2.1 (vbKPair o (vbCheck o t) t) hpDom
      dsimp only at hInstG
      have hgApply : g ‘ (vbKPair o (vbCheck o t) t) = o := vbConstOne_apply hpMem
      rw [hgApply] at hInstG
      have hPairOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim
          (“p v u g W x. !boundedKPair p u v” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#0, #2, #1]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦
            ((![#0, #2, #1] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).val (M := V)
            (vbKPair o (vbCheck o t) t :> t :> vbCheck o t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne, hB.meet_self hB.one_mem] at hInstG
      have hInnerOne : vbFormulaVal B j m c z o (t :> vbCheck o t :> ![g, W, x]) Empty.elim
          body2a = o := hB.eq_one_of_one_le hJoinG.1 hInstG
      rw [hInnerOne] at hInstV
      exact hB.eq_one_of_one_le
        (vbFormulaVal_mem hComp (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) body2) hInstV
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hWV hu))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 3: `∀ p₁, p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂`
  have hC3 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂,
        !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂” : Semisentence ℒₛₑₜ 3) = o := by
    let body3a : Semisentence ℒₛₑₜ 4 :=
      “p₁ g W x. ∀ p₂ ∈ g, ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂”
    have hMeet1 := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #0 body3a
    simp only [Semiterm.val_bvar, Matrix.cons_val_zero] at hMeet1
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #0 body3a) = o
    apply hB.eq_one_of_one_le hMeet1.1
    apply hMeet1.2.2 o hB.one_mem
    intro p₁ hp₁
    have hp₁G : p₁ ∈ vbSurjCoverDomain o x := by
      simpa only [g, vbSurjCover, domain_vbConstOne] using hp₁
    obtain ⟨t₁, ht₁, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp₁G
    have ht₁V := inBooleanUniverse_of_mem_domain hx ht₁
    have ht₁CV := vbCheck_inBooleanUniverse hB t₁
    have hp₁V := vbKPair_inBooleanUniverse hB ht₁CV ht₁V
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
      fun i ↦ Fin.cases hp₁V he3 i
    have hMidOne : vbFormulaVal B j m c z o (vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
        body3a = o := by
      let body3b : Semisentence ℒₛₑₜ 5 :=
        “p₂ p₁ g W x. ∀ u v₁ v₂, !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂”
      have hMeet2 := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #1 body3b
      have hValG : (#1 : Semiterm ℒₛₑₜ Empty 4).val (M := V)
          (vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim = g := rfl
      rw [hValG] at hMeet2
      apply hB.eq_one_of_one_le hMeet2.1
      apply hMeet2.2.2 o hB.one_mem
      intro p₂ hp₂
      have hp₂G : p₂ ∈ vbSurjCoverDomain o x := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hp₂
      obtain ⟨t₂, ht₂, rfl⟩ := mem_vbSurjCoverDomain_iff.mp hp₂G
      have ht₂V := inBooleanUniverse_of_mem_domain hx ht₂
      have ht₂CV := vbCheck_inBooleanUniverse hB t₂
      have hp₂V := vbKPair_inBooleanUniverse hB ht₂CV ht₂V
      have he5 : ∀ i : Fin 5, InBooleanUniverse B
          ((vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases hp₂V he4 i
      have hInnerOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
          body3b = o := by
        rw [vbFormulaVal_all_eq_one_iff hComp he5 (fun a ↦ Empty.elim a)]
        intro u hu
        have he6 : ∀ i : Fin 6, InBooleanUniverse B
            ((u :> vbKPair o (vbCheck o t₂) t₂ :> vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hu he5 i
        rw [vbFormulaVal_all_eq_one_iff hComp he6 (fun a ↦ Empty.elim a)]
        intro v₁ hv₁
        have he7 : ∀ i : Fin 7, InBooleanUniverse B
            ((v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hv₁ he6 i
        rw [vbFormulaVal_all_eq_one_iff hComp he7 (fun a ↦ Empty.elim a)]
        intro v₂ hv₂
        have he8 : ∀ i : Fin 8, InBooleanUniverse B
            ((v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) i) :=
          fun i ↦ Fin.cases hv₂ he7 i
        rw [vbFormulaVal_imp_eq_one_iff hComp he8 (fun a ↦ Empty.elim a)]
        have hK1 : vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#4, #2, #1]) =
            vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁] Empty.elim
              boundedKPair := by
          rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
        have hK2 : vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#3, #2, #0]) =
            vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂] Empty.elim
              boundedKPair := by
          rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
        change ⟨m ‘ ⟨vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#4, #2, #1]),
          vbFormulaVal B j m c z o
            (v₂ :> v₁ :> u :> vbKPair o (vbCheck o t₂) t₂ :>
              vbKPair o (vbCheck o t₁) t₁ :> ![g, W, x]) Empty.elim
            (boundedKPair ⇜ ![#3, #2, #0])⟩ₖ,
          vbEqVal B j m c z v₁ v₂⟩ₖ ∈ booleanOrder B m c z
        rw [hK1, hK2]
        have hLe1 := vbBoundedKPair_vbKPair_le hComp ht₁CV ht₁V hu hv₁
        have hLe2 := vbBoundedKPair_vbKPair_le hComp ht₂CV ht₂V hu hv₂
        have hKB1 := vbFormulaVal_mem hComp (ε := Empty.elim)
          (e := ![vbKPair o (vbCheck o t₁) t₁, u, v₁])
          (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
        have hKB2 := vbFormulaVal_mem hComp (ε := Empty.elim)
          (e := ![vbKPair o (vbCheck o t₂) t₂, u, v₂])
          (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
        have hE1u := vbEqVal_mem hComp ht₁CV hu
        have hE2u := vbEqVal_mem hComp ht₂CV hu
        have hEt1v1 := vbEqVal_mem hComp ht₁V hv₁
        have hEt2v2 := vbEqVal_mem hComp ht₂V hv₂
        have hEv1v2 := vbEqVal_mem hComp hv₁ hv₂
        by_cases htEq : t₁ = t₂
        · subst htEq
          have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₂]
                Empty.elim boundedKPair⟩ₖ,
              m ‘ ⟨vbEqVal B j m c z v₁ t₁, vbEqVal B j m c z t₁ v₂⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
            rw [vbEqVal_symm hComp hv₁ ht₁V]
            exact hB.meet_mono hKB1 hEt1v1 hKB2 hEt2v2
              (hB.order_trans hKB1 (hB.meet_mem hE1u hEt1v1) hEt1v1 hLe1
                (hB.meet_le_right hE1u hEt1v1))
              (hB.order_trans hKB2 (hB.meet_mem hE2u hEt2v2) hEt2v2 hLe2
                (hB.meet_le_right hE2u hEt2v2))
          exact hB.order_trans (hB.meet_mem hKB1 hKB2)
            (hB.meet_mem (vbEqVal_mem hComp hv₁ ht₁V) hEt2v2) hEv1v2 hStep1
            (vbEqVal_trans hComp hv₁ ht₁V hv₂)
        · have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂]
                Empty.elim boundedKPair⟩ₖ,
              m ‘ ⟨vbEqVal B j m c z (vbCheck o t₁) u,
                   vbEqVal B j m c z u (vbCheck o t₂)⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
            rw [vbEqVal_symm hComp hu ht₂CV]
            exact hB.meet_mono hKB1 hE1u hKB2 hE2u
              (hB.order_trans hKB1 (hB.meet_mem hE1u hEt1v1) hE1u hLe1
                (hB.meet_le_left hE1u hEt1v1))
              (hB.order_trans hKB2 (hB.meet_mem hE2u hEt2v2) hE2u hLe2
                (hB.meet_le_left hE2u hEt2v2))
          have hToZ : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₁) t₁, u, v₁]
                Empty.elim boundedKPair,
              vbFormulaVal B j m c z o ![vbKPair o (vbCheck o t₂) t₂, u, v₂]
                Empty.elim boundedKPair⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z := by
            have hTr := vbEqVal_trans hComp ht₁CV hu ht₂CV
            rw [vbEqVal_vbCheck_of_ne hComp htEq] at hTr
            exact hB.order_trans (hB.meet_mem hKB1 hKB2)
              (hB.meet_mem hE1u (vbEqVal_mem hComp hu ht₂CV)) hB.zero_mem hStep1 hTr
          exact hB.order_trans (hB.meet_mem hKB1 hKB2) hB.zero_mem hEv1v2 hToZ (hB.zero_le hEv1v2)
      dsimp only
      rw [hInnerOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp₂))]
      exact hB.order_refl hB.one_mem
    dsimp only
    rw [hMidOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hgV hp₁))]
    exact hB.order_refl hB.one_mem
  -- Conjunct 4: `∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y`
  have hC4 : vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y” : Semisentence ℒₛₑₜ 3) = o := by
    let body4 : Semisentence ℒₛₑₜ 4 := “y g W x. ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y”
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) he3
      (fun a ↦ Empty.elim a) #2 body4
    have hValX : (#2 : Semiterm ℒₛₑₜ Empty 3).val (M := V) ![g, W, x] Empty.elim = x := rfl
    rw [hValX] at hMeet
    change vbFormulaVal B j m c z o ![g, W, x] Empty.elim (membershipBall #2 body4) = o
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have htCV := vbCheck_inBooleanUniverse hB t
    have he4 : ∀ i : Fin 4, InBooleanUniverse B ((t :> ![g, W, x]) i) := fun i ↦ Fin.cases htV he3 i
    have hBodyOne : vbFormulaVal B j m c z o (t :> ![g, W, x]) Empty.elim body4 = o := by
      let body4a : Semisentence ℒₛₑₜ 5 := “u y g W x. ∃ p ∈ g, !boundedKPair p u y”
      have hJoinW := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he4
        (fun a ↦ Empty.elim a) #2 body4a
      have hValW : (#2 : Semiterm ℒₛₑₜ Empty 4).val (M := V) (t :> ![g, W, x]) Empty.elim = W := rfl
      rw [hValW] at hJoinW
      have huDom : vbCheck o t ∈ domain W := mem_domain_vbCheck_iff.mpr ⟨t, ht, rfl⟩
      have hInstW := hJoinW.2.1 (vbCheck o t) huDom
      dsimp only at hInstW
      rw [vbCheck_apply huDom] at hInstW
      have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o t :> t :> ![g, W, x]) i) :=
        fun i ↦ Fin.cases htCV he4 i
      have hJoinG := vbFormulaVal_membershipBex_isFamilyJoin hComp (ε := Empty.elim) he5
        (fun a ↦ Empty.elim a) #2 (“p u y g W x. !boundedKPair p u y” : Semisentence ℒₛₑₜ 6)
      have hValG :
          (#2 : Semiterm ℒₛₑₜ Empty 5).val (M := V) (vbCheck o t :> t :> ![g, W, x]) Empty.elim =
          g := rfl
      rw [hValG] at hJoinG
      have hpMem : vbKPair o (vbCheck o t) t ∈ vbSurjCoverDomain o x :=
        mem_vbSurjCoverDomain_iff.mpr ⟨t, ht, rfl⟩
      have hpDom : vbKPair o (vbCheck o t) t ∈ domain g := by
        simpa only [g, vbSurjCover, domain_vbConstOne] using hpMem
      have hInstG := hJoinG.2.1 (vbKPair o (vbCheck o t) t) hpDom
      dsimp only at hInstG
      have hgApply : g ‘ (vbKPair o (vbCheck o t) t) = o := vbConstOne_apply hpMem
      rw [hgApply] at hInstG
      have hPairOne : vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim
          (“p u y g W x. !boundedKPair p u y” : Semisentence ℒₛₑₜ 6) = o := by
        change vbFormulaVal B j m c z o
          (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim
          (boundedKPair ⇜ ![#0, #1, #2]) = o
        rw [vbFormulaVal_substs]
        have hVec : (fun i : Fin 3 ↦
            ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).val (M := V)
            (vbKPair o (vbCheck o t) t :> vbCheck o t :> t :> ![g, W, x]) Empty.elim) =
            ![vbKPair o (vbCheck o t) t, vbCheck o t, t] := by
          funext i; fin_cases i <;> rfl
        rw [hVec]
        exact vbKPair_satisfies_boundedKPair hComp htCV htV
      rw [hPairOne, hB.meet_self hB.one_mem] at hInstG
      have hInnerOne : vbFormulaVal B j m c z o (vbCheck o t :> t :> ![g, W, x]) Empty.elim
          body4a = o := hB.eq_one_of_one_le hJoinG.1 hInstG
      rw [hInnerOne, hB.meet_self hB.one_mem] at hInstW
      exact hB.eq_one_of_one_le hJoinW.1 hInstW
    dsimp only
    rw [hBodyOne, hB.join_one (hB.compl_mem (vbVal_mem_carrier hx ht))]
    exact hB.order_refl hB.one_mem
  change m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
      (“g W x. ∀ p ∈ g, ∃ u ∈ W, ∃ v, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3),
    m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
        (“g W x. ∀ u ∈ W, ∃ v, ∃ p ∈ g, !boundedKPair p u v” : Semisentence ℒₛₑₜ 3),
      m ‘ ⟨vbFormulaVal B j m c z o ![g, W, x] Empty.elim
          (“g W x. ∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂,
            !boundedKPair p₁ u v₁ ∧ !boundedKPair p₂ u v₂ → v₁ = v₂” : Semisentence ℒₛₑₜ 3),
        vbFormulaVal B j m c z o ![g, W, x] Empty.elim
          (“g W x. ∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, !boundedKPair p u y” : Semisentence ℒₛₑₜ 3)⟩ₖ⟩ₖ⟩ₖ = o
  rw [hC1, hC2, hC3, hC4, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

/-- In any model of `Z`, `vbIsSurjCoverFormula g W x` implies
`IsFunction g ∧ domain g = W ∧ x ⊆ range g`. -/
theorem isFunctionCovering_of_surjCoverFormula {g W x : V}
    (h : V ⊧/![g, W, x] vbIsSurjCoverFormula) :
    IsFunction g ∧ domain g = W ∧ x ⊆ range g := by
  have hUnfold :
      (∀ p ∈ g, ∃ u ∈ W, ∃ v : V, p = ⟨u, v⟩ₖ) ∧
      (∀ u ∈ W, ∃ v : V, ∃ p ∈ g, p = ⟨u, v⟩ₖ) ∧
      (∀ p₁ ∈ g, ∀ p₂ ∈ g, ∀ u v₁ v₂ : V, p₁ = ⟨u, v₁⟩ₖ ∧ p₂ = ⟨u, v₂⟩ₖ → v₁ = v₂) ∧
      (∀ y ∈ x, ∃ u ∈ W, ∃ p ∈ g, p = ⟨u, y⟩ₖ) := by
    simpa [vbIsSurjCoverFormula, eval_boundedKPairGraph_iff, boundedKPair,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using h
  obtain ⟨hRows, hTot, hUniq, hCov⟩ := hUnfold
  have hSub : g ⊆ W ×ˢ range g := by
    intro p hp
    obtain ⟨u, huW, v, rfl⟩ := hRows p hp
    exact kpair_mem_iff.mpr ⟨huW, mem_range_of_kpair_mem hp⟩
  have hgMem : g ∈ (range g) ^ W := by
    apply mem_function.intro hSub
    intro u huW
    obtain ⟨v, p, hpG, rfl⟩ := hTot u huW
    refine ⟨v, hpG, ?_⟩
    intro v' hv'
    exact hUniq ⟨u, v'⟩ₖ hv' ⟨u, v⟩ₖ hpG u v' v ⟨rfl, rfl⟩
  refine ⟨⟨W, range g, hgMem⟩, domain_eq_of_mem_function hgMem, ?_⟩
  intro y hy
  obtain ⟨u, _, p, hpG, rfl⟩ := hCov y hy
  exact mem_range_of_kpair_mem hpG

/-- For every `x ∈ V^B`, the Boolean truth value of
`IsFunction g ∧ domain g = (domain x)̌ ∧ x ⊆ range g` at `g = vbSurjCover o x` equals `o`
(pure `ZF`). -/
theorem vbSurjCover_isFunctionCovering {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbFormulaVal B j m c z o ![vbSurjCover o x, vbCheck o (domain x), x] Empty.elim
      vbIsFunctionCovering = o := by
  have hB := hComp.1
  have he3 : ∀ i : Fin 3,
      InBooleanUniverse B ((![vbSurjCover o x, vbCheck o (domain x), x] : Fin 3 → V) i) := by
    intro i
    fin_cases i
    · exact vbSurjCover_inBooleanUniverse hB hx
    · exact vbCheck_inBooleanUniverse hB (domain x)
    · exact hx
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := vbIsSurjCoverFormula) (ψ := vbIsFunctionCovering)
    (fun M _ _ _ ↦ by
      suffices H : ∀ x W g : M, M ⊧/![g, W, x] vbIsSurjCoverFormula →
          IsFunction g ∧ domain g = W ∧ x ⊆ range g by
        simpa [models_iff, vbIsFunctionCovering, allClosure_succ, Semiformula.eval_all,
          Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using H
      intro x W g hCov
      exact isFunctionCovering_of_surjCoverFormula hCov)
    he3
  rw [vbSurjCover_satisfies_formula hComp hx] at hLe
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) he3 (fun a ↦ Empty.elim a) vbIsFunctionCovering) hLe

/-! ### Part 4: Well-Ordering, Axiom of Choice, and `ZFC` in `V^B` -/

/-- Auxiliary sentence asserting that every set `x` is covered by a function on a
`sigmaOneWellOrderable` set `W`. -/
def Axiom.coveredBySigmaOneWellOrderable : Sentence ℒₛₑₜ :=
  “∀ x, ∃ W, !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x”

theorem vbModels_coveredBySigmaOneWellOrderable {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.coveredBySigmaOneWellOrderable := by
  have hB := hComp.1
  unfold VBModelsSentence vbFormulaValSentence Axiom.coveredBySigmaOneWellOrderable
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦ by
    fin_cases i; exact hx
  let W := vbCheck o (domain x)
  let g := vbSurjCover o x
  have hWV : InBooleanUniverse B W := vbCheck_inBooleanUniverse hB (domain x)
  have hgV : InBooleanUniverse B g := vbSurjCover_inBooleanUniverse hB hx
  have hInstW := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a)
    (“W x. !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) hWV
  have hWx : ∀ i : Fin 2, InBooleanUniverse B ((W :> x :> ![]) i) := fun i ↦ Fin.cases hWV hx1 i
  have hLeft : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. !sigmaOneWellOrderable W” : Semisentence ℒₛₑₜ 2) = o := by
    change vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (sigmaOneWellOrderable ⇜ ![#0]) = o
    rw [vbFormulaVal_substs]
    have hVec : (fun i : Fin 1 ↦ ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 2) i).val (M := V)
        (W :> x :> ![]) Empty.elim) = ![W] := by
      funext i; fin_cases i; rfl
    rw [hVec]
    exact vbFormulaVal_sigmaOneWellOrderable_check hComp hAC (domain x)
  have hRight : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) = o := by
    have hInstG := vbFormulaVal_inst_le_exs hComp (ε := Empty.elim) hWx (fun a ↦ Empty.elim a)
      (“g W x. !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 3) hgV
    have hCovOne : vbFormulaVal B j m c z o (g :> W :> x :> ![]) Empty.elim
        (“g W x. !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 3) = o := by
      change vbFormulaVal B j m c z o (g :> W :> x :> ![]) Empty.elim
        (vbIsSurjCoverFormula ⇜ ![#0, #1, #2]) = o
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V)
          (g :> W :> x :> ![]) Empty.elim) = ![g, W, x] := by
        funext i; fin_cases i <;> rfl
      rw [hVec]
      exact vbSurjCover_satisfies_formula hComp hx
    rw [hCovOne] at hInstG
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hComp (ε := Empty.elim) hWx (fun a ↦ Empty.elim a) _) hInstG
  have hConj : vbFormulaVal B j m c z o (W :> x :> ![]) Empty.elim
      (“W x. !sigmaOneWellOrderable W ∧ ∃ g, !vbIsSurjCoverFormula g W x” : Semisentence ℒₛₑₜ 2) =
      o := by
    rw [vbFormulaVal_and, hLeft, hRight, hB.meet_self hB.one_mem]
  rw [hConj] at hInstW
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) _) hInstW

/-- In any model of `ZF` satisfying `Axiom.coveredBySigmaOneWellOrderable`, every set is
well-orderable. -/
private theorem hasWellOrdering_of_covered {M : Type} [SetStructure M] [Nonempty M]
    [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hCov : M↓[ℒₛₑₜ] ⊧ Axiom.coveredBySigmaOneWellOrderable) : HasWellOrdering M := by
  have hUnfold : ∀ x : M, ∃ W : M, M ⊧/![W] sigmaOneWellOrderable ∧
      ∃ g : M, M ⊧/![g, W, x] vbIsSurjCoverFormula := by
    simpa [models_iff, Axiom.coveredBySigmaOneWellOrderable,
      Matrix.constant_eq_singleton, Matrix.comp_vecCons'] using hCov
  intro x
  obtain ⟨W, hW, g, hg⟩ := hUnfold x
  obtain ⟨α, hα, e, he, hSurj⟩ := (eval_sigmaOneWellOrderable_iff W).mp hW
  obtain ⟨hgFun, hgDom, hxSub⟩ := isFunctionCovering_of_surjCoverFormula hg
  have hgMem : g ∈ (range g) ^ W := hgDom ▸ IsFunction.mem_function g
  -- Compose `e : α ↠ W` with `g : W → range g` to get a surjection from `α` covering `x`.
  have hExPre : ∀ y ∈ x, ∃ β ∈ α, ⟨e ‘ β, y⟩ₖ ∈ g := by
    intro y hy
    obtain ⟨u, huy⟩ := mem_range_iff.mp (hxSub y hy)
    have huW : u ∈ W := hgDom ▸ mem_domain_of_kpair_mem huy
    obtain ⟨β, hβα, hβu⟩ := hSurj u huW
    rw [← value_eq_of_kpair_mem he hβu] at huy
    exact ⟨β, hβα, huy⟩
  let L : M → M → Prop := fun y β ↦
    IsOrdinal β ∧ (β ∈ α ∧ ⟨e ‘ β, y⟩ₖ ∈ g) ∧
    ∀ γ : M, IsOrdinal γ → (γ ∈ α ∧ ⟨e ‘ γ, y⟩ₖ ∈ g) → β ⊆ γ
  have hL : ℒₛₑₜ-relation[M] L := by unfold L; definability
  let := hL
  let h : M := {p ∈ x ×ˢ α ; L (kpair.π₁ p) (kpair.π₂ p)}
  have hhFun : h ∈ α ^ x := by
    apply mem_function.intro sep_subset
    intro y hy
    obtain ⟨β₀, hβ₀α, hβ₀g⟩ := hExPre y hy
    obtain ⟨β, hβOrd, ⟨hβα, hβg⟩, hLeast⟩ := exists_least_ordinal_of_exists
      (fun γ ↦ γ ∈ α ∧ ⟨e ‘ γ, y⟩ₖ ∈ g) (by definability) ⟨β₀, hα.of_mem hβ₀α, hβ₀α, hβ₀g⟩
    refine ⟨β, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hy, hβα⟩, ?_⟩, ?_⟩
    · simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨hβOrd, ⟨hβα, hβg⟩, hLeast⟩
    · intro β' hβ'
      have hL' : L y β' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hβ').2
      exact subset_antisymm (hL'.2.2 β hβOrd ⟨hβα, hβg⟩) (hLeast β' hL'.1 hL'.2.1)
  have hhInj : Injective h := by
    intro y₁ y₂ β h₁ h₂
    have hL₁ : L y₁ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₁).2
    have hL₂ : L y₂ β := by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₂).2
    have heβW : e ‘ β ∈ W := range_subset_of_mem_function he _ (value_mem_range he hL₁.2.1.1)
    exact (exists_unique_of_mem_function hgMem (e ‘ β) heβW).unique hL₁.2.1.2 hL₂.2.1.2
  exact isWellOrderable_of_cardLE_ordinal hα ⟨h, hhFun, hhInj⟩

/-- **Well-Ordering Principle in `V^B`**: if `V` satisfies `HasChoice V`, then `Axiom.wellOrdering`
evaluates to `o` in `V^B`. -/
theorem vbModels_wellOrdering {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.wellOrdering := by
  let T : SetTheory := 𝗭𝗙 ∪ {Axiom.coveredBySigmaOneWellOrderable}
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) (inferInstance : 𝗭𝗙 ⪯ T)
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_ZF hComp)
      (vbModelsTheory_singleton (vbModels_coveredBySigmaOneWellOrderable hComp hAC))
  apply vb_models_of_models hComp T hT Axiom.wellOrdering
  intro M _ _ hM
  have : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
  have hCov : M↓[ℒₛₑₜ] ⊧ Axiom.coveredBySigmaOneWellOrderable :=
    Semantics.modelsSet_iff.mp hM (Or.inr (Set.mem_singleton _))
  exact models_wellOrdering_iff.mpr (hasWellOrdering_of_covered hCov)

/-- **Axiom of Choice in `V^B`**: if `V` satisfies `HasChoice V`, then `Axiom.choice` evaluates to
`o` in `V^B`. -/
theorem vbModels_choice {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsSentence B j m c z o Axiom.choice := by
  let T : SetTheory := 𝗭𝗙 ∪ {Axiom.wellOrdering}
  have : 𝗘𝗤 ℒₛₑₜ ⪯ T :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) (inferInstance : 𝗭𝗙 ⪯ T)
  have hT : VBModelsTheory B j m c z o T :=
    vbModelsTheory_add (vbModels_ZF hComp)
      (vbModelsTheory_singleton (vbModels_wellOrdering hComp hAC))
  apply vb_models_of_models hComp T hT Axiom.choice
  intro M _ _ hM
  have : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
  have hWO : M↓[ℒₛₑₜ] ⊧ Axiom.wellOrdering :=
    Semantics.modelsSet_iff.mp hM (Or.inr (Set.mem_singleton _))
  exact models_choice_iff_wellOrdering.mpr hWO

theorem vbModels_AC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsTheory B j m c z o 𝗔𝗖 :=
  vbModelsTheory_singleton (vbModels_choice hComp hAC)

/-- **Full `ZFC` holds in `V^B`**: if `V` satisfies `ZF` and `HasChoice V`, then every axiom of
`𝗭𝗙𝗖` evaluates to `o` in `V^B`. -/
theorem vbModels_ZFC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    VBModelsTheory B j m c z o 𝗭𝗙𝗖 :=
  vbModelsTheory_add (vbModels_ZF hComp) (vbModels_AC hComp hAC)

/-- Typeclass variant: if `[V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]`, then `V^B` satisfies `𝗭𝗙𝗖`. -/
theorem vbModels_ZFC_of_models_AC [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o 𝗭𝗙𝗖 :=
  vbModels_ZFC hComp (models_AC_iff.mp inferInstance)

/-- Every sentence provable in `ZFC` evaluates to `o` in `V^B` whenever `HasChoice V`. -/
theorem vb_sound_ZFC {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙𝗖 ⊢ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp (vbModels_ZFC hComp hAC) hd

end FFL.FirstOrder.SetTheory
