module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Stone
public import Foundation.FirstOrder.SetTheory.Forcing.GenericExtension
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseZFC

/-!
# Ultrafilter Quotients of V^B and Choice-Free Consistency Transfer

Ultrafilter quotient `VBQuotient` of `V^B`, Łoś-style truth lemma, models of `ZF`/`ZFC`,
and choice-free relative consistency transfer from Boolean-valued models.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Ultrafilter Quotients `V^B / U` and Łoś's Theorem for the Boolean-Valued Universe `V^B`

For any model `V` of `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`) and any complete Boolean algebra
`(B, j, m, c, z, o)` in `V`:
1. **Filter Quotient `VBQuotient hComp hF`** (pure `ZF`, choice-free):
   - Given any proper filter `F` on `B`, the relation `‖x = y‖^{V^B} ∈ F` is an equivalence relation
     on `VBElement B = {x : V // InBooleanUniverse B x}` (`vbQuotSetoid`), and `‖x ∈ y‖^{V^B} ∈ F`
     descends to a well-defined `SetStructure` on
     `VBQuotient hComp hF := Quotient (vbQuotSetoid hComp hF)`.
   - The canonical map `vbQuotCheck hComp hF : V → VBQuotient hComp hF` (`x ↦ [x̌]_F`) is an
     injective `∈`-embedding (`vbQuotCheck_eq_iff`, `vbQuotCheck_mem_iff`).
2. **Łoś's Theorem for `V^B / U`** (`ZF` + `HasChoice V`):
   - Using fullness of `V^B` (`vb_fullness`, `vb_fullness_all`) and the ultrafilter connective laws
     of `BooleanGenericValuation`, for every ultrafilter `U` on `B` and every first-order formula
     `φ : Semiformula ℒₛₑₜ ξ n`,
     `VBQuotient hComp hU.1 ⊨ φ([e]_U, [ε]_U) ↔ ⟦φ⟧^{V^B}(e, ε) ∈ U` (`eval_vbQuotient_iff`).
   - Every sentence and theory evaluating to `o` in `V^B` (in particular `𝗭`, `𝗭𝗙`, `𝗔𝗖`, `𝗭𝗙𝗖`)
     holds in `VBQuotient hComp hU.1` (`vbQuotient_models_of_vbModelsTheory`,
     `vbQuotient_models_ZFC`).
   - By `exists_booleanUltrafilter_extension`, every nonzero `a ∈ B` lies in an ultrafilter `U` on
     `B` (`exists_vbUltrafilter_of_ne_zero`, `exists_vbUltrafilter`), producing an honest
     first-order `SetStructure` model without needing a generic filter in `V`.
3. **Consistency Transfer from `V^B`**:
   - Pure `ZF` (choice-free): `consistent_of_vbModelsTheory` deduces `Entailment.Consistent T`
     directly from `VBModelsTheory B j m c z o T` via `vb_sound!` and `z ≠ o`.
   - Under `HasChoice V`: `exists_model_of_vbModelsTheory` and `exists_model_of_vb_ne_zero`
     produce first-order models of `T` (and `T ∪ {σ}` whenever `⟦σ⟧^{V^B} ≠ z`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Filter Quotient Structure `VBQuotient` (Pure `ZF`) -/

/-- Elements of the Boolean-valued universe `V^B` as a Lean subtype of `V`. -/
abbrev VBElement (B : V) : Type _ := {x : V // InBooleanUniverse B x}

/-- Congruence of `vbMemVal · · ∈ F` with respect to `vbEqVal · · ∈ F` for any proper filter `F`. -/
theorem vbFilterMem_congr {B j m c z o F x y x' y' : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hx' : InBooleanUniverse B x') (hy' : InBooleanUniverse B y')
    (hxx' : vbEqVal B j m c z x x' ∈ F) (hyy' : vbEqVal B j m c z y y' ∈ F)
    (hMem : vbMemVal B j m c z x y ∈ F) :
    vbMemVal B j m c z x' y' ∈ F := by
  have hx'x : vbEqVal B j m c z x' x ∈ F := by
    rw [vbEqVal_symm hComp hx' hx]; exact hxx'
  have hy'y : vbEqVal B j m c z y' y ∈ F := by
    rw [vbEqVal_symm hComp hy' hy]; exact hyy'
  exact hF.upward (hF.meet_mem (hF.meet_mem hMem hx'x) hy'y)
    (vbMemVal_mem hComp hx' hy') (vbMemVal_congr hComp hx hy hx' hy')

/-- Setoid on `VBElement B` identifying `x, y ∈ V^B` whenever `‖x = y‖^{V^B} ∈ F`. -/
def vbQuotSetoid {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) : Setoid (VBElement B) where
  r x y := vbEqVal B j m c z x.val y.val ∈ F
  iseqv := {
    refl := fun x ↦ by
      rw [vbEqVal_refl hComp x.property]
      exact hF.one_mem
    symm := fun {x y} hxy ↦ by
      rw [vbEqVal_symm hComp y.property x.property]
      exact hxy
    trans := fun {x y w} hxy hyw ↦
      hF.upward (hF.meet_mem hxy hyw) (vbEqVal_mem hComp x.property w.property)
        (vbEqVal_trans hComp x.property y.property w.property)
  }

/-- The quotient `V^B / F` of the Boolean-valued universe by a proper filter `F` on `B`. -/
def VBQuotient {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) : Type _ :=
  Quotient (vbQuotSetoid hComp hF)

/-- Canonical projection `x ↦ [x]_F` from `V^B` into `VBQuotient hComp hF`. -/
def vbQuotMk {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    (x : V) (hx : InBooleanUniverse B x) : VBQuotient hComp hF :=
  Quotient.mk (vbQuotSetoid hComp hF) ⟨x, hx⟩

/-- Canonical embedding `x ↦ [x̌]_F` from the ground model `V` into `VBQuotient hComp hF`. -/
noncomputable def vbQuotCheck {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    (x : V) : VBQuotient hComp hF :=
  vbQuotMk hComp hF (vbCheck o x) (vbCheck_inBooleanUniverse hComp.1 x)

instance vbQuotient_nonempty {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) :
    Nonempty (VBQuotient hComp hF) :=
  ⟨vbQuotMk hComp hF ∅ (empty_inBooleanUniverse B)⟩

/-- Well-defined membership relation on `VBQuotient hComp hF`
(`vbQuotMem x y ↔ ‖x ∈ y‖^{V^B} ∈ F`). -/
def vbQuotMem {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) :
    VBQuotient hComp hF → VBQuotient hComp hF → Prop :=
  Quotient.lift₂ (fun x y : VBElement B ↦ vbMemVal B j m c z x.val y.val ∈ F) (by
    intro x₁ y₁ x₂ y₂ hx hy
    apply propext
    constructor
    · exact vbFilterMem_congr hComp hF x₁.property y₁.property x₂.property y₂.property hx hy
    · intro hMem
      have hx' : vbEqVal B j m c z x₂.val x₁.val ∈ F := by
        rw [vbEqVal_symm hComp x₂.property x₁.property]; exact hx
      have hy' : vbEqVal B j m c z y₂.val y₁.val ∈ F := by
        rw [vbEqVal_symm hComp y₂.property y₁.property]; exact hy
      exact vbFilterMem_congr hComp hF x₂.property y₂.property x₁.property y₁.property hx' hy' hMem)

instance vbQuotient_setStructure {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) :
    SetStructure (VBQuotient hComp hF) where
  mem y x := vbQuotMem hComp hF x y

theorem vbQuotMk_surjective {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    (q : VBQuotient hComp hF) :
    ∃ x : V, ∃ hx : InBooleanUniverse B x, vbQuotMk hComp hF x hx = q := by
  rcases Quotient.exists_rep q with ⟨⟨x, hx⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

@[simp] theorem vbQuotMk_eq_iff {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    {x y : V} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbQuotMk hComp hF x hx = vbQuotMk hComp hF y hy ↔ vbEqVal B j m c z x y ∈ F :=
  Quotient.eq (r := vbQuotSetoid hComp hF)

@[simp] theorem vbQuotMk_mem_iff {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    {x y : V} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbQuotMk hComp hF x hx ∈ vbQuotMk hComp hF y hy ↔ vbMemVal B j m c z x y ∈ F :=
  Iff.rfl

theorem vbQuotCheck_eq_iff {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) (x y : V) :
    vbQuotCheck hComp hF x = vbQuotCheck hComp hF y ↔ x = y := by
  unfold vbQuotCheck
  rw [vbQuotMk_eq_iff]
  by_cases hxy : x = y
  · rw [vbEqVal_vbCheck_of_eq hComp hxy]
    exact iff_of_true hF.one_mem hxy
  · rw [vbEqVal_vbCheck_of_ne hComp hxy]
    exact iff_of_false hF.zero_not_mem hxy

theorem vbQuotCheck_injective {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) :
    Function.Injective (vbQuotCheck hComp hF) :=
  fun x y h ↦ (vbQuotCheck_eq_iff hComp hF x y).mp h

theorem vbQuotCheck_mem_iff {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o) (x y : V) :
    vbQuotCheck hComp hF x ∈ vbQuotCheck hComp hF y ↔ x ∈ y := by
  unfold vbQuotCheck
  rw [vbQuotMk_mem_iff]
  by_cases hxy : x ∈ y
  · rw [vbMemVal_vbCheck_of_mem hComp hxy]
    exact iff_of_true hF.one_mem hxy
  · rw [vbMemVal_vbCheck_of_not_mem hComp hxy]
    exact iff_of_false hF.zero_not_mem hxy

private theorem vbQuotTerm_val {B j m c z o F : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hF : IsBooleanFilterOn F B j m c z o)
    {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    t.val (M := (VBQuotient hComp hF))
        (fun i ↦ vbQuotMk hComp hF (e i) (he i))
        (fun a ↦ vbQuotMk hComp hF (ε a) (hε a)) =
      vbQuotMk hComp hF (t.val (M := V) e ε) (by
        cases t with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f) := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

/-! ### Part 2: Ultrafilter Existence and Łoś's Theorem for `V^B / U` (`ZF` + `HasChoice V`) -/

/-- Under `HasChoice V`, every nonzero element `a ∈ B` belongs to some ultrafilter `U` on `B`. -/
theorem exists_vbUltrafilter_of_ne_zero {B j m c z o a : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (ha : a ∈ B) (haz : a ≠ z) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ a ∈ U := by
  have : V↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := models_AC_iff.mpr hAC
  obtain ⟨U, hU, hSub⟩ :=
    hB.exists_booleanUltrafilter_extension (hB.principalBooleanFilter_isFilter ha haz)
  exact ⟨U, hU, hSub a (mem_principalBooleanFilter.mpr ⟨ha, hB.order_refl ha⟩)⟩

/-- Under `HasChoice V`, every nontrivial Boolean algebra `(B, j, m, c, z, o)` admits an
ultrafilter `U`. -/
theorem exists_vbUltrafilter {B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hAC : HasChoice V) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o := by
  obtain ⟨U, hU, _⟩ := exists_vbUltrafilter_of_ne_zero hB hAC hB.one_mem hB.zero_ne_one.symm
  exact ⟨U, hU⟩

/-- **Łoś's Theorem for `V^B / U`**: under `HasChoice V`, for any complete Boolean algebra
`(B, j, m, c, z, o)`, any ultrafilter `U` on `B`, and any formula `φ : Semiformula ℒₛₑₜ ξ n`
evaluated at `V^B`-assignments `e, ε`, `φ` holds in the quotient structure `VBQuotient hComp hU.1`
at `[e]_U, [ε]_U` if and only if its Boolean truth value `⟦φ⟧^{V^B}(e, ε)` belongs to `U`. -/
theorem eval_vbQuotient_iff {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (M := (VBQuotient hComp hU.1))
        (fun i ↦ vbQuotMk hComp hU.1 (e i) (he i))
        (fun a ↦ vbQuotMk hComp hU.1 (ε a) (hε a)) φ ↔
      vbFormulaVal B j m c z o e ε φ ∈ U := by
  have hB := hComp.1
  have hF := hU.1
  induction φ with
  | verum =>
    change True ↔ o ∈ U
    exact iff_of_true trivial hF.one_mem
  | falsum =>
    change False ↔ z ∈ U
    exact iff_of_false not_false hF.zero_not_mem
  | rel r v =>
    cases r with
    | eq =>
      have ht0 : InBooleanUniverse B ((v 0).val (M := V) e ε) := by
        cases v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : InBooleanUniverse B ((v 1).val (M := V) e ε) := by
        cases v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change (v 0).val (M := (VBQuotient hComp hF)) _ _ =
          (v 1).val (M := (VBQuotient hComp hF)) _ _ ↔ _
      rw [vbQuotTerm_val hComp hF (v 0) he hε, vbQuotTerm_val hComp hF (v 1) he hε]
      exact vbQuotMk_eq_iff hComp hF ht0 ht1
    | mem =>
      have ht0 : InBooleanUniverse B ((v 0).val (M := V) e ε) := by
        cases v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : InBooleanUniverse B ((v 1).val (M := V) e ε) := by
        cases v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change (v 0).val (M := (VBQuotient hComp hF)) _ _ ∈
          (v 1).val (M := (VBQuotient hComp hF)) _ _ ↔ _
      rw [vbQuotTerm_val hComp hF (v 0) he hε, vbQuotTerm_val hComp hF (v 1) he hε]
      exact vbQuotMk_mem_iff hComp hF ht0 ht1
  | nrel r v =>
    cases r with
    | eq =>
      have ht0 : InBooleanUniverse B ((v 0).val (M := V) e ε) := by
        cases v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : InBooleanUniverse B ((v 1).val (M := V) e ε) := by
        cases v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change ¬ ((v 0).val (M := (VBQuotient hComp hF)) _ _ =
          (v 1).val (M := (VBQuotient hComp hF)) _ _) ↔ _
      rw [vbQuotTerm_val hComp hF (v 0) he hε, vbQuotTerm_val hComp hF (v 1) he hε,
        vbQuotMk_eq_iff hComp hF ht0 ht1,
        ← hB.ultrafilter_compl_mem_iff hU (vbEqVal_mem hComp ht0 ht1)]
      rfl
    | mem =>
      have ht0 : InBooleanUniverse B ((v 0).val (M := V) e ε) := by
        cases v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : InBooleanUniverse B ((v 1).val (M := V) e ε) := by
        cases v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change ¬ ((v 0).val (M := (VBQuotient hComp hF)) _ _ ∈
          (v 1).val (M := (VBQuotient hComp hF)) _ _) ↔ _
      rw [vbQuotTerm_val hComp hF (v 0) he hε, vbQuotTerm_val hComp hF (v 1) he hε,
        vbQuotMk_mem_iff hComp hF ht0 ht1,
        ← hB.ultrafilter_compl_mem_iff hU (vbMemVal_mem hComp ht0 ht1)]
      rfl
  | and φ ψ ihφ ihψ =>
    change (Semiformula.Eval (M := (VBQuotient hComp hF)) _ _ φ ∧
        Semiformula.Eval (M := (VBQuotient hComp hF)) _ _ ψ) ↔
      m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ ∈ U
    have hφB := vbFormulaVal_mem hComp he hε φ
    have hψB := vbFormulaVal_mem hComp he hε ψ
    have hMeetIff : m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ ∈ U ↔
        vbFormulaVal B j m c z o e ε φ ∈ U ∧ vbFormulaVal B j m c z o e ε ψ ∈ U :=
      ⟨fun hM ↦ ⟨hF.upward hM hφB (hB.meet_le_left hφB hψB),
        hF.upward hM hψB (hB.meet_le_right hφB hψB)⟩,
       fun ⟨h1, h2⟩ ↦ hF.meet_mem h1 h2⟩
    rw [hMeetIff]
    exact and_congr (ihφ he) (ihψ he)
  | or φ ψ ihφ ihψ =>
    change (Semiformula.Eval (M := (VBQuotient hComp hF)) _ _ φ ∨
        Semiformula.Eval (M := (VBQuotient hComp hF)) _ _ ψ) ↔
      j ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ ∈ U
    rw [hB.ultrafilter_join_mem_iff hU
      (vbFormulaVal_mem hComp he hε φ) (vbFormulaVal_mem hComp he hε ψ)]
    exact or_congr (ihφ he) (ihψ he)
  | all φ ih =>
    change (∀ q : VBQuotient hComp hF,
        Semiformula.Eval (M := (VBQuotient hComp hF))
          (q :> fun i ↦ vbQuotMk hComp hF (e i) (he i))
          (fun a ↦ vbQuotMk hComp hF (ε a) (hε a)) φ) ↔ _
    constructor
    · intro hAll
      obtain ⟨u, hu, hWit⟩ := vb_fullness_all hComp hAC he hε φ
      change vbFormulaVal B j m c z o e ε (∀¹ φ) ∈ U
      rw [hWit]
      have hEvalU := hAll (vbQuotMk hComp hF u hu)
      have hCons :
          (vbQuotMk hComp hF u hu :> fun i ↦ vbQuotMk hComp hF (e i) (he i)) =
          (fun i ↦ vbQuotMk hComp hF ((u :> e) i) (Fin.cases hu he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hEvalU
      exact (ih (e := u :> e) (fun i ↦ Fin.cases hu he i)).mp hEvalU
    · intro hAllU q
      obtain ⟨x, hx, rfl⟩ := vbQuotMk_surjective hComp hF q
      have hInstU : vbFormulaVal B j m c z o (x :> e) ε φ ∈ U :=
        hF.upward hAllU (vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ)
          (vbFormulaVal_all_le_inst hComp he hε φ hx)
      have hCons :
          (vbQuotMk hComp hF x hx :> fun i ↦ vbQuotMk hComp hF (e i) (he i)) =
          (fun i ↦ vbQuotMk hComp hF ((x :> e) i) (Fin.cases hx he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons]
      exact (ih (e := x :> e) (fun i ↦ Fin.cases hx he i)).mpr hInstU
  | exs φ ih =>
    change (∃ q : VBQuotient hComp hF,
        Semiformula.Eval (M := (VBQuotient hComp hF))
          (q :> fun i ↦ vbQuotMk hComp hF (e i) (he i))
          (fun a ↦ vbQuotMk hComp hF (ε a) (hε a)) φ) ↔ _
    constructor
    · rintro ⟨q, hEvalQ⟩
      obtain ⟨x, hx, rfl⟩ := vbQuotMk_surjective hComp hF q
      have hCons :
          (vbQuotMk hComp hF x hx :> fun i ↦ vbQuotMk hComp hF (e i) (he i)) =
          (fun i ↦ vbQuotMk hComp hF ((x :> e) i) (Fin.cases hx he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hEvalQ
      have hInstU := (ih (e := x :> e) (fun i ↦ Fin.cases hx he i)).mp hEvalQ
      exact hF.upward hInstU (vbFormulaVal_mem hComp he hε (∃¹ φ))
        (vbFormulaVal_inst_le_exs hComp he hε φ hx)
    · intro hExsU
      change vbFormulaVal B j m c z o e ε (∃¹ φ) ∈ U at hExsU
      obtain ⟨u, hu, hWit⟩ := vb_fullness hComp hAC he hε φ
      rw [hWit] at hExsU
      refine ⟨vbQuotMk hComp hF u hu, ?_⟩
      have hCons :
          (vbQuotMk hComp hF u hu :> fun i ↦ vbQuotMk hComp hF (e i) (he i)) =
          (fun i ↦ vbQuotMk hComp hF ((u :> e) i) (Fin.cases hu he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons]
      exact (ih (e := u :> e) (fun i ↦ Fin.cases hu he i)).mpr hExsU

/-- Sentence form of Łoś's Theorem for `V^B / U`:
`(VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧ σ ↔ ⟦σ⟧^{V^B} ∈ U`. -/
theorem models_vbQuotient_iff {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) (σ : Sentence ℒₛₑₜ) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧ σ ↔ vbFormulaValSentence B j m c z o σ ∈ U := by
  have hEval := eval_vbQuotient_iff hComp hAC hU
    (e := ![]) (ε := Empty.elim) (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) σ
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hEval

/-- Any formula evaluating to `o` in `V^B` holds at the quotient classes `[e]_U` in `V^B / U`. -/
theorem vbQuotient_eval_of_vb_eq_one {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    {n : ℕ} {e : Fin n → V} (he : ∀ i, InBooleanUniverse B (e i))
    {φ : Semisentence ℒₛₑₜ n}
    (hOne : vbFormulaVal B j m c z o e Empty.elim φ = o) :
    (VBQuotient hComp hU.1) ⊧/(fun i ↦ vbQuotMk hComp hU.1 (e i) (he i)) φ := by
  have hEval := (eval_vbQuotient_iff hComp hAC hU he (fun a ↦ Empty.elim a) φ).mpr
    (hOne.symm ▸ hU.1.one_mem)
  simpa only [Empty.eq_elim] using hEval

/-- Any formula evaluating to `o` in `V^B` on check names `ǎ` holds at `vbQuotCheck ∘ a` in
`V^B / U`. -/
theorem vbQuotient_eval_check_of_vb_eq_one {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    {n : ℕ} {a : Fin n → V} {φ : Semisentence ℒₛₑₜ n}
    (hOne : vbFormulaVal B j m c z o (fun i ↦ vbCheck o (a i)) Empty.elim φ = o) :
    (VBQuotient hComp hU.1) ⊧/(fun i ↦ vbQuotCheck hComp hU.1 (a i)) φ :=
  vbQuotient_eval_of_vb_eq_one hComp hAC hU (fun i ↦ vbCheck_inBooleanUniverse hComp.1 (a i)) hOne

/-- Membership-bounded (`Δ₀`) formulas are absolute along `vbQuotCheck : V → V^B / U`. -/
theorem eval_vbQuotient_membershipBounded_check_iff {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (hBdd : IsMembershipBounded φ) (a : Fin n → V) :
    (VBQuotient hComp hU.1) ⊧/(fun i ↦ vbQuotCheck hComp hU.1 (a i)) φ ↔ V ⊧/a φ := by
  have hEval := eval_vbQuotient_iff hComp hAC hU
    (e := fun i ↦ vbCheck o (a i)) (ε := Empty.elim)
    (fun i ↦ vbCheck_inBooleanUniverse hComp.1 (a i)) (fun x ↦ Empty.elim x) φ
  have hEmpty : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := funext fun x ↦ Empty.elim x
  have hCompEq : (vbCheck o ∘ a) = (fun i ↦ vbCheck o (a i)) := rfl
  have hTwo := hBdd.eval_iff_vbFormulaVal_check_eq_one hComp a Empty.elim
  have hZero := hBdd.not_eval_iff_vbFormulaVal_check_eq_zero hComp a Empty.elim
  rw [hEmpty, hCompEq] at hTwo hZero
  have hEval' : (VBQuotient hComp hU.1) ⊧/(fun i ↦ vbQuotCheck hComp hU.1 (a i)) φ ↔
      vbFormulaVal B j m c z o (fun i ↦ vbCheck o (a i)) Empty.elim φ ∈ U := by
    simpa only [vbQuotCheck, Empty.eq_elim] using hEval
  rw [hEval']
  by_cases hV : V ⊧/a φ
  · rw [hTwo.mp hV]
    exact iff_of_true hU.1.one_mem hV
  · rw [hZero.mp hV]
    exact iff_of_false hU.1.zero_not_mem hV

/-- Every sentence with Boolean value `o` in `V^B` holds in `VBQuotient hComp hU.1`. -/
theorem vbQuotient_models_of_vbModelsSentence {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) {σ : Sentence ℒₛₑₜ}
    (hσ : VBModelsSentence B j m c z o σ) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧ σ :=
  (models_vbQuotient_iff hComp hAC hU σ).mpr (hσ.symm ▸ hU.1.one_mem)

/-- Every theory holding with Boolean value `o` in `V^B` holds in `VBQuotient hComp hU.1`. -/
theorem vbQuotient_models_of_vbModelsTheory {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) {T : Theory ℒₛₑₜ}
    (hT : VBModelsTheory B j m c z o T) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* T := by
  rw [Semantics.modelsSet_iff]
  intro σ hσ
  exact vbQuotient_models_of_vbModelsSentence hComp hAC hU (hT σ hσ)

/-- `VBQuotient hComp hU.1` satisfies `Z`. -/
theorem vbQuotient_models_Z {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭 :=
  vbQuotient_models_of_vbModelsTheory hComp hAC hU (vbModels_Z hComp)

/-- `VBQuotient hComp hU.1` satisfies `ZF`. -/
theorem vbQuotient_models_ZF {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  vbQuotient_models_of_vbModelsTheory hComp hAC hU (vbModels_ZF hComp)

/-- `VBQuotient hComp hU.1` satisfies `AC`. -/
theorem vbQuotient_models_AC {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 :=
  vbQuotient_models_of_vbModelsTheory hComp hAC hU (vbModels_AC hComp hAC)

/-- `VBQuotient hComp hU.1` satisfies `ZFC`. -/
theorem vbQuotient_models_ZFC {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 :=
  vbQuotient_models_of_vbModelsTheory hComp hAC hU (vbModels_ZFC hComp hAC)

/-- `VBQuotient hComp hU.1` satisfies `HasChoice`. -/
theorem vbQuotient_hasChoice {B j m c z o U : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    (hU : IsBooleanUltrafilterOn U B j m c z o)
    [(VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗭] :
    HasChoice (VBQuotient hComp hU.1) := by
  have : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* 𝗔𝗖 := vbQuotient_models_AC hComp hAC hU
  exact models_AC_iff.mp inferInstance

/-! ### Part 3: Consistency and First-Order Model Existence from `V^B` -/

/-- **Choice-free consistency transfer from `V^B`**: if a theory `T` evaluates to `o` in `V^B`
over any nontrivial complete Boolean algebra `(B, j, m, c, z, o)`, then `T` is syntactically
consistent. -/
theorem consistent_of_vbModelsTheory {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) {T : Theory ℒₛₑₜ}
    (hT : VBModelsTheory B j m c z o T) :
    Entailment.Consistent T :=
  Entailment.Consistent.of_unprovable (φ := ⊥) fun hBot ↦
    hComp.1.zero_ne_one (vb_sound! hComp hT hBot)

/-- **First-order model existence from `V^B`**: under `HasChoice V`, if `T` evaluates to `o` in
`V^B` and `σ` has nonzero Boolean value `⟦σ⟧^{V^B} ≠ z`, then some ultrafilter quotient `V^B / U`
is a first-order `SetStructure` model of `T ∪ {σ}`. -/
theorem exists_model_of_vb_ne_zero {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hσ : vbFormulaValSentence B j m c z o σ ≠ z) :
    ∃ (U : V) (hU : IsBooleanUltrafilterOn U B j m c z o),
      (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* (T ∪ {σ}) := by
  have hσB : vbFormulaValSentence B j m c z o σ ∈ B :=
    vbFormulaVal_mem hComp (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) σ
  obtain ⟨U, hU, hσU⟩ := exists_vbUltrafilter_of_ne_zero hComp.1 hAC hσB hσ
  refine ⟨U, hU, ?_⟩
  rw [Semantics.modelsSet_iff]
  intro τ hτ
  rcases hτ with hτT | hτS
  · exact vbQuotient_models_of_vbModelsSentence hComp hAC hU (hT τ hτT)
  · rw [Set.mem_singleton_iff.mp hτS]
    exact (models_vbQuotient_iff hComp hAC hU σ).mpr hσU

/-- **Consistency of `T ∪ {σ}` from `⟦σ⟧^{V^B} ≠ z`**: under `HasChoice V`, if `T` evaluates to
`o` in `V^B` and `⟦σ⟧^{V^B} ≠ z`, then `T ∪ {σ}` is syntactically consistent. -/
theorem consistent_add_singleton_of_vb_ne_zero {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hσ : vbFormulaValSentence B j m c z o σ ≠ z) :
    Entailment.Consistent (T ∪ {σ}) := by
  obtain ⟨U, hU, hMod⟩ := exists_model_of_vb_ne_zero hComp hAC hT hσ
  let : (VBQuotient hComp hU.1)↓[ℒₛₑₜ] ⊧* (T ∪ {σ}) := hMod
  exact consistent_of_model (T ∪ {σ}) (VBQuotient hComp hU.1)

end FFL.FirstOrder.SetTheory
