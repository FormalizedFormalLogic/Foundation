module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Distributivity
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Saturation
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseSemantics
public import Foundation.FirstOrder.SetTheory.Provability.ZFProvability

/-!
# Fullness (Maximum Principle) and Logical Soundness of V^B

Mixing lemma, fullness (Maximum Principle) for `V^B`, and syntactic soundness of
first-order logic and equality axioms in `V^B`.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## BooleanUniverseFullness -/

namespace FFL.FirstOrder.SetTheory

/-! ### Extensionality, Mixing Lemma, and Fullness (Maximum Principle) of `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)`:
1. **Extensionality in `V^B` (pure `ZF`)**:
   - `vbExt_mem_imp_le_val_imp`: for `x, y ∈ V^B` and `t ∈ dom x`,
     `c(‖t ∈ x‖) ∨ ‖t ∈ y‖ ≤_B c(x(t)) ∨ ‖t ∈ y‖`.
   - `vbExt_all_iff_le_eqVal`: taking greatest lower bounds and meet `m` with `x` and `y` switched,
     `⟦∀ w, w ∈ x ↔ w ∈ y⟧ ≤_B ⟦x = y⟧`.
   - `vbExt_all_iff_eq_eqVal` and `vbModels_extentionality`: equality holds and
     `Axiom.extentionality` evaluates to `o` in `V^B`.
2. **The Mixing Lemma (pure `ZF`)**:
   - Given a pairwise-disjoint set `A ⊆ B` (`∀ a, a' ∈ A, a ≠ a' → m(a, a') = z`) and an internal
     function `f` with `domain f = A` and `∀ a ∈ A, f ‘ a ∈ V^B`, we form the domain union
     `vbMixDomain f = ⋃_{a ∈ A} dom(f ‘ a)` and define `u = vbMix B m c z f` on `vbMixDomain f` by
     `u(t) = ⋁_{a ∈ A} (a ∧ vbEvalZero z (f ‘ a) t)`.
   - By infinite distributivity of `m` over least upper bounds (`isBooleanFamilyJoin_meet_left`)
     and pairwise disjointness, `a ∧ u(t) = a ∧ vbEvalZero z (f ‘ a) t` (`vbMix_meet_apply_eq`),
     yielding `u ∈ V^B` (`vbMix_inBooleanUniverse`) and `∀ a ∈ A, a ≤_B ‖u = f ‘ a‖` (`vb_mixing`).
3. **Fullness / Maximum Principle of `V^B` (`ZF` + `HasChoice V`)**:
   - For any existential formula `∃¹ φ` with `b₀ = ⟦∃¹ φ⟧^{V^B}(e, ε) ≠ z`, the set `D` of nonzero
     `b ∈ B` admitting some `x ∈ V^B` with `b ≤_B ⟦φ(x, e)⟧^{V^B}` is open and dense in the
     principal interval Boolean algebra `B ↾ b₀` (`vbWitnessDenseSet_isOpenDense`).
   - Using `HasChoice V` (Zorn's Lemma via `exists_partition_subset_dense` on `B ↾ b₀` for a
     maximal antichain `A ⊆ D` with join `b₀`, plus Scott's trick and
     `HasChoice.exists_function_of_definableRelation` for a witness map `f : A → V^B`), the Mixing
     Lemma produces `u ∈ V^B` with `∀ a ∈ A, a ≤_B ‖u = f ‘ a‖`.
   - By Boolean substitutivity of equality (`vbFormulaVal_congr_head`), `⟦φ(u, e)⟧^{V^B}` is an
     upper bound of `A`, hence `b₀ ≤_B ⟦φ(u, e)⟧^{V^B}`, giving `⟦∃¹ φ⟧ = ⟦φ(u)⟧` (`vb_fullness`)
     and its dual `⟦∀¹ φ⟧ = ⟦φ(u)⟧` (`vb_fullness_all`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Helper: The Empty Function Belongs to `V^B` -/

theorem empty_inBooleanUniverse (B : V) : InBooleanUniverse B (∅ : V) := by
  refine ⟨succ (0 : V), IsOrdinal.succ (α := (0 : V)), ?_⟩
  rw [vbStage_succ B (inferInstance : IsOrdinal (0 : V))]
  refine (mem_vbSuccStep_iff_domain_range).mpr ⟨?_, ?_, ?_⟩
  · refine ⟨∅, B, mem_function.intro (empty_subset _) (fun x hx ↦ False.elim (not_mem_empty hx))⟩
  · intro t ht
    obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
    exact False.elim (not_mem_empty hv)
  · intro y hy
    obtain ⟨t, ht⟩ := mem_range_iff.mp hy
    exact False.elim (not_mem_empty ht)

/-! ### Part 1: Extensionality in `V^B` (Pure ZF) -/

/-- The formula `∀ z, z ∈ x ↔ z ∈ y` with two free variables `x, y`. -/
def vbExtEquivFormula : Semisentence ℒₛₑₜ 2 := “x y. ∀ z, z ∈ x ↔ z ∈ y”

/-- The formula `x = y` with two free variables `x, y`. -/
def vbExtEqFormula : Semisentence ℒₛₑₜ 2 := “x y. x = y”

/-- Pointwise comparison for `t ∈ dom x`:
`c(‖t ∈ x‖) ∨ ‖t ∈ y‖ ≤_B c(x(t)) ∨ ‖t ∈ y‖`. -/
theorem vbExt_mem_imp_le_val_imp {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain x) :
    ⟨j ‘ ⟨c ‘ (vbMemVal B j m c z t x), vbMemVal B j m c z t y⟩ₖ,
     j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hxtB := vbVal_mem_carrier hx ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hMty := vbMemVal_mem hComp htV hy
  have hComplLe : ⟨c ‘ (vbMemVal B j m c z t x), c ‘ (x ‘ t)⟩ₖ ∈ booleanOrder B m c z :=
    (hB.compl_le_compl_iff hxtB hMtx).mpr (vbMemVal_ge_val hComp hx ht)
  exact hB.join_mono (hB.compl_mem hMtx) (hB.compl_mem hxtB) hMty hMty hComplLe (hB.order_refl hMty)

/-- Any lower bound `d ∈ B` of `{c(‖w ∈ x‖) ∨ ‖w ∈ y‖ | w ∈ V^B}` lies below `‖x ⊆ y‖`. -/
theorem vbExt_lowerBound_le_subVal {B j m c z o x y d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hd : d ∈ B)
    (hLow : ∀ w, InBooleanUniverse B w →
      ⟨d, j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ⟩ₖ ∈
        booleanOrder B m c z) :
    ⟨d, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (vbSubVal_isFamilyMeet hComp hx hy).2.2 d hd
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hxtB := vbVal_mem_carrier hx ht
  have hMtx := vbMemVal_mem hComp htV hx
  have hMty := vbMemVal_mem hComp htV hy
  dsimp only
  exact hB.order_trans hd (hB.join_mem (hB.compl_mem hMtx) hMty)
    (hB.join_mem (hB.compl_mem hxtB) hMty)
    (hLow t htV) (vbExt_mem_imp_le_val_imp hComp hx hy ht)

/-- **Extensionality inequality in `V^B`**:
`⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B} ≤_B ⟦x = y⟧^{V^B}`. -/
theorem vbExt_all_iff_le_eqVal {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    ⟨vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula,
     vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  set E := vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula
  have hEB : E ∈ B := vbFormulaVal_mem hComp heVB hεVB vbExtEquivFormula
  have hBody (w : V) (hw : InBooleanUniverse B w) :
      ⟨E, m ‘ ⟨j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ,
               j ‘ ⟨c ‘ (vbMemVal B j m c z w y), vbMemVal B j m c z w x⟩ₖ⟩ₖ⟩ₖ ∈
        booleanOrder B m c z := by
    have hInst := vbFormulaVal_all_le_inst hComp heVB hεVB
      (“#0 ∈ #1 ↔ #0 ∈ #2” : Semisentence ℒₛₑₜ 3) hw
    have hwVB : ∀ i : Fin 3, InBooleanUniverse B ((w :> ![x, y]) i) := fun i ↦ Fin.cases hw heVB i
    rw [vbFormulaVal_iff hComp hwVB hεVB “#0 ∈ #1” “#0 ∈ #2”] at hInst
    exact hInst
  have hLeXY : ⟨E, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
    apply vbExt_lowerBound_le_subVal hComp hx hy hEB
    intro w hw
    have hMwx := vbMemVal_mem hComp hw hx
    have hMwy := vbMemVal_mem hComp hw hy
    have hL := hB.join_mem (hB.compl_mem hMwx) hMwy
    have hR := hB.join_mem (hB.compl_mem hMwy) hMwx
    exact hB.order_trans hEB (hB.meet_mem hL hR) hL (hBody w hw) (hB.meet_le_left hL hR)
  have hLeYX : ⟨E, vbSubVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z := by
    apply vbExt_lowerBound_le_subVal hComp hy hx hEB
    intro w hw
    have hMwx := vbMemVal_mem hComp hw hx
    have hMwy := vbMemVal_mem hComp hw hy
    have hL := hB.join_mem (hB.compl_mem hMwx) hMwy
    have hR := hB.join_mem (hB.compl_mem hMwy) hMwx
    exact hB.order_trans hEB (hB.meet_mem hL hR) hR (hBody w hw) (hB.meet_le_right hL hR)
  change ⟨E, vbEqVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z
  rw [vbEqVal_eq_meet_sub hComp hx hy]
  exact hB.le_meet (vbSubVal_mem hComp hx hy) (vbSubVal_mem hComp hy hx) hEB hLeXY hLeYX

/-- Converse inequality: `⟦x = y⟧^{V^B} ≤_B ⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B}`. -/
theorem vbEqVal_le_ext_all_iff {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    ⟨vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula,
     vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hMeet := vbFormulaVal_all_isClassMeet hComp heVB hεVB
    (“#0 ∈ #1 ↔ #0 ∈ #2” : Semisentence ℒₛₑₜ 3)
  have hExy := vbEqVal_mem hComp hx hy
  apply hMeet.2.2 (vbEqVal B j m c z x y) hExy
  intro w hw
  have hwVB : ∀ i : Fin 3, InBooleanUniverse B ((w :> ![x, y]) i) := fun i ↦ Fin.cases hw heVB i
  dsimp only
  rw [vbFormulaVal_iff hComp hwVB hεVB “#0 ∈ #1” “#0 ∈ #2”]
  have hMwx := vbMemVal_mem hComp hw hx
  have hMwy := vbMemVal_mem hComp hw hy
  have hL : ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbMemVal B j m c z w x), vbMemVal B j m c z w y⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hExy hMwx hMwy).mp
    rw [hB.meet_comm hExy hMwx]
    exact vbMemVal_congr_right hComp hx hw hy
  have hR : ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbMemVal B j m c z w y), vbMemVal B j m c z w x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hExy hMwy hMwx).mp
    rw [hB.meet_comm hExy hMwy, vbEqVal_symm hComp hx hy]
    exact vbMemVal_congr_right hComp hy hw hx
  exact hB.le_meet (hB.join_mem (hB.compl_mem hMwx) hMwy) (hB.join_mem (hB.compl_mem hMwy) hMwx)
    hExy hL hR

/-- Exact equality: `⟦∀ z, z ∈ x ↔ z ∈ y⟧^{V^B} = ⟦x = y⟧^{V^B}`. -/
theorem vbExt_all_iff_eq_eqVal {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula =
      vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEqFormula := by
  have heVB : ∀ i : Fin 2, InBooleanUniverse B ((![x, y] : Fin 2 → V) i) := by
    intro i; fin_cases i <;> assumption
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  exact hComp.1.order_antisymm
    (vbFormulaVal_mem hComp heVB hεVB vbExtEquivFormula)
    (vbFormulaVal_mem hComp heVB hεVB vbExtEqFormula)
    (vbExt_all_iff_le_eqVal hComp hx hy)
    (vbEqVal_le_ext_all_iff hComp hx hy)

/-- The Axiom of Extensionality holds with value `o` in `V^B`. -/
theorem vbModels_extentionality {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsSentence B j m c z o “∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y” := by
  have hεVB : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  unfold VBModelsSentence vbFormulaValSentence
  rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) hεVB]
  intro x hx
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((x :> (![] : Fin 0 → V)) i) := fun i ↦
    Fin.cases hx (fun j ↦ Fin.elim0 j) i
  rw [vbFormulaVal_all_eq_one_iff hComp hx1 hεVB]
  intro y hy
  have hxy : ∀ i : Fin 2, InBooleanUniverse B ((y :> x :> (![] : Fin 0 → V)) i) := fun i ↦
    Fin.cases hy hx1 i
  rw [vbFormulaVal_iff_eq_one_iff hComp hxy hεVB]
  have hSwap : (y :> x :> (![] : Fin 0 → V)) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [hSwap]
  -- In `Axiom.extentionality` (`∀ x y, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y`), `#1` is `x` and `#0` is `y`.
  have hSymmL : vbFormulaVal B j m c z o ![y, x] Empty.elim “#1 = #0” =
      vbEqVal B j m c z x y := rfl
  have hSymmR : vbFormulaVal B j m c z o ![y, x] Empty.elim “∀ z, z ∈ #2 ↔ z ∈ #1” =
      vbFormulaVal B j m c z o ![x, y] Empty.elim vbExtEquivFormula := by
    simp only [vbFormulaVal_all, vbExtEquivFormula]
    congr 1
  change vbFormulaVal B j m c z o ![y, x] Empty.elim “#1 = #0” =
    vbFormulaVal B j m c z o ![y, x] Empty.elim “∀ z, z ∈ #2 ↔ z ∈ #1”
  rw [hSymmL, hSymmR, vbExt_all_iff_eq_eqVal hComp hx hy]
  rfl

/-! ### Part 2: The Mixing Lemma (Pure ZF) -/

/-- Zero-extended evaluation of `x ∈ V^B`: returns `x ‘ t` if `t ∈ domain x`, and `z` otherwise. -/
noncomputable def vbEvalZero (z x t : V) : V := by
  classical
  exact if t ∈ domain x then x ‘ t else z

instance vbEvalZero.definable : ℒₛₑₜ-function₃[V] vbEvalZero := by
  have hd : ℒₛₑₜ-relation₄[V] (fun y z x t : V ↦
      (t ∈ domain x ∧ y = x ‘ t) ∨ (t ∉ domain x ∧ y = z)) := by definability
  apply hd.of_iff
  intro v
  change v 0 = vbEvalZero (v 1) (v 2) (v 3) ↔ _
  by_cases h : v 3 ∈ domain (v 2)
  · simp [vbEvalZero, h]
  · simp [vbEvalZero, h]

theorem vbEvalZero_mem {B j m c z o x : V} (t : V)
    (hB : IsBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbEvalZero z x t ∈ B := by
  by_cases ht : t ∈ domain x
  · simp only [vbEvalZero, ht, ite_true]
    exact vbVal_mem_carrier hx ht
  · simp only [vbEvalZero, ht, ite_false]
    exact hB.zero_mem

/-- The union of the domains of all values `f ‘ a` (`a ∈ domain f`). -/
noncomputable def vbMixDomain (f : V) : V :=
  {t ∈ ⋃ˢ (⋃ˢ (⋃ˢ (range f))) ; ∃ a ∈ domain f, t ∈ domain (f ‘ a)}

theorem mem_vbMixDomain_iff {f t : V} (hf : IsFunction f) :
    t ∈ vbMixDomain f ↔ ∃ a ∈ domain f, t ∈ domain (f ‘ a) := by
  simp only [vbMixDomain, mem_sep_iff]
  refine ⟨And.right, fun ⟨a, ha, ht⟩ ↦ ⟨?_, a, ha, ht⟩⟩
  have hfaRan : f ‘ a ∈ range f := value_mem_range (IsFunction.mem_function f) ha
  obtain ⟨v, hv⟩ := mem_domain_iff.mp ht
  have hPair : ⟨t, v⟩ₖ ∈ ⋃ˢ (range f) := mem_sUnion_iff.mpr ⟨f ‘ a, hfaRan, hv⟩
  have hSing : ({t} : V) ∈ ⋃ˢ (⋃ˢ (range f)) :=
    mem_sUnion_iff.mpr ⟨⟨t, v⟩ₖ, hPair, by simp [kpair]⟩
  exact mem_sUnion_iff.mpr ⟨{t}, hSing, by simp⟩

/-- The set of meet terms `{ a ∧ vbEvalZero z (f ‘ a) t | a ∈ domain f } ⊆ B`. -/
noncomputable def vbMixTerms (B m z f t : V) : V :=
  {b ∈ B ; ∃ a ∈ domain f, b = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ}

instance vbMixTerms.definable : Language.DefinableFunction₅ ℒₛₑₜ (vbMixTerms (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun S B m z f t : V ↦
      ∀ b, b ∈ S ↔ b ∈ B ∧ ∃ a ∈ domain f, b = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbMixTerms (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, vbMixTerms, mem_sep_iff]

theorem vbMix_graph_definable (B m c z f : V) :
    ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B m c z (vbMixTerms B m z f (kpair.π₁ w)) (kpair.π₂ w)) := by
  let g : Fin 6 → (Fin 1 → V) → V :=
    ![fun _ ↦ B, fun _ ↦ m, fun _ ↦ c, fun _ ↦ z,
      fun v ↦ vbMixTerms B m z f (kpair.π₁ (v 0)),
      fun v ↦ kpair.π₂ (v 0)]
  have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
    intro i
    fin_cases i
    · exact Language.DefinableFunction.const B
    · exact Language.DefinableFunction.const m
    · exact Language.DefinableFunction.const c
    · exact Language.DefinableFunction.const z
    · exact Language.DefinableFunction₅.comp (F := vbMixTerms)
        (Language.DefinableFunction.const B) (Language.DefinableFunction.const m)
        (Language.DefinableFunction.const z) (Language.DefinableFunction.const f)
        (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
    · exact Language.DefinableFunction₁.comp (F := kpair.π₂)
        (Language.DefinableFunction.projection 0)
  have hs := Language.Definable.substitution (IsBooleanJoin.definable (V := V)) hg
  apply hs.of_iff
  intro v
  rfl

/-- The mixed element `u ∈ V^B` associated to a family `f : A → V^B` indexed by pairwise disjoint
elements `A ⊆ B`: `dom u = ⋃_{a ∈ A} dom(f ‘ a)` and
`u(t) = ⋁_{a ∈ A} (a ∧ vbEvalZero z (f ‘ a) t)`. -/
noncomputable def vbMix (B m c z f : V) : V :=
  sep (vbMixDomain f ×ˢ B)
    (fun w ↦ IsBooleanJoin B m c z (vbMixTerms B m z f (kpair.π₁ w)) (kpair.π₂ w))
    (vbMix_graph_definable B m c z f)

theorem vbMix_mem_function {B j m c z o f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    vbMix B m c z f ∈ B ^ (vbMixDomain f) := by
  have hB := hComp.1
  apply mem_function.intro sep_subset
  intro t ht
  obtain ⟨b, hb⟩ := (hComp.2 (vbMixTerms B m z f t) sep_subset).1
  refine ExistsUnique.intro b ?_ ?_
  · exact mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨ht, hb.1.1⟩, by simpa using hb⟩
  · intro b' hb'
    have hb'Join : IsBooleanJoin B m c z (vbMixTerms B m z f t) b' := by
      simpa only [vbMix, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb').2
    exact hB.booleanJoin_unique hb'Join hb

theorem vbMix_domain {B j m c z o f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    domain (vbMix B m c z f) = vbMixDomain f :=
  domain_eq_of_mem_function (vbMix_mem_function hComp)

theorem vbMix_apply_isFamilyJoin {B j m c z o A f t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) (ht : t ∈ vbMixDomain f) :
    IsBooleanFamilyJoin B m c z A (fun a ↦ m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ)
      ((vbMix B m c z f) ‘ t) := by
  have hB := hComp.1
  have hFun := vbMix_mem_function hComp (f := f)
  obtain ⟨b₀, hb₀⟩ := (hComp.2 (vbMixTerms B m z f t) sep_subset).1
  have hb₀Mem : ⟨t, b₀⟩ₖ ∈ vbMix B m c z f :=
    mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨ht, hb₀.1.1⟩, by simpa using hb₀⟩
  have hValEq : (vbMix B m c z f) ‘ t = b₀ := value_eq_of_kpair_mem hFun hb₀Mem
  have hJoin : IsBooleanJoin B m c z (vbMixTerms B m z f t) ((vbMix B m c z f) ‘ t) := by
    rwa [hValEq]
  apply isBooleanFamilyJoin_of_isBooleanJoin (H := vbMixTerms B m z f t) _ hJoin
  intro b
  simp only [vbMixTerms, mem_sep_iff, hfDom]
  constructor
  · exact And.right
  · rintro ⟨a, ha, rfl⟩
    exact ⟨hB.meet_mem (hAB a ha) (vbEvalZero_mem t hB (hfVB a ha)), a, ha, rfl⟩

/-- The mixed function `vbMix B m c z f` belongs to `V^B`. -/
theorem vbMix_inBooleanUniverse {B j m c z o A f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hfFun : IsFunction f) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) :
    InBooleanUniverse B (vbMix B m c z f) := by
  let := vbRank.definable B
  let R : V := repl (fun a ↦ vbRank B (f ‘ a)) (by definability) A
  have hR : ∀ γ, γ ∈ R ↔ ∃ a ∈ A, γ = vbRank B (f ‘ a) :=
    fun _ ↦ repl_spec (by definability)
  have hRord : ∀ γ ∈ R, IsOrdinal γ := by
    intro γ hγ
    obtain ⟨a, _, rfl⟩ := (hR γ).mp hγ
    exact vbRank_isOrdinal B (f ‘ a)
  have hα : IsOrdinal (⋃ˢ R) := IsOrdinal.sUnion hRord
  have hDomSub : vbMixDomain f ⊆ vbStage B (⋃ˢ R) := by
    intro t ht
    obtain ⟨a, haDom, hta⟩ := (mem_vbMixDomain_iff hfFun).mp ht
    have haA : a ∈ A := hfDom ▸ haDom
    have hRankMem : vbRank B (f ‘ a) ∈ R := (hR _).mpr ⟨a, haA, rfl⟩
    have hRankSub : vbRank B (f ‘ a) ⊆ ⋃ˢ R := subset_sUnion_of_mem hRankMem
    have htStage := domain_subset_vbStage_vbRank (hfVB a haA) t hta
    exact vbStage_mono B (vbRank_isOrdinal B (f ‘ a)) hα hRankSub t htStage
  refine ⟨succ (⋃ˢ R), IsOrdinal.succ (α := ⋃ˢ R), ?_⟩
  rw [vbStage_succ B hα]
  exact mem_vbSuccStep_iff_exists_function.mpr ⟨vbMixDomain f, hDomSub, vbMix_mem_function hComp⟩

/-- By infinite distributivity of `m` over least upper bounds and pairwise disjointness,
`a ∧ (vbMix B m c z f) ‘ t = a ∧ vbEvalZero z (f ‘ a) t` for every `a ∈ A` and `t ∈ dom u`. -/
theorem vbMix_meet_apply_eq {B j m c z o A f a t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hDisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → m ‘ ⟨a₁, a₂⟩ₖ = z)
    (hfDom : domain f = A) (hfVB : ∀ a' ∈ A, InBooleanUniverse B (f ‘ a'))
    (ha : a ∈ A) (ht : t ∈ vbMixDomain f) :
    m ‘ ⟨a, (vbMix B m c z f) ‘ t⟩ₖ = m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ := by
  have hB := hComp.1
  have hJoin := vbMix_apply_isFamilyJoin hComp hAB hfDom hfVB ht
  have hDist := hB.isBooleanFamilyJoin_meet_left (hAB a ha)
    (fun a' ha' ↦ hB.meet_mem (hAB a' ha') (vbEvalZero_mem t hB (hfVB a' ha'))) hJoin
  have hTarget : IsBooleanFamilyJoin B m c z A
      (fun a' ↦ m ‘ ⟨a, m ‘ ⟨a', vbEvalZero z (f ‘ a') t⟩ₖ⟩ₖ)
      (m ‘ ⟨a, vbEvalZero z (f ‘ a) t⟩ₖ) := by
    have haB := hAB a ha
    have hvaB := vbEvalZero_mem t hB (hfVB a ha)
    refine ⟨hB.meet_mem haB hvaB, ?_, ?_⟩
    · intro a' ha'
      have ha'B := hAB a' ha'
      have hva'B := vbEvalZero_mem t hB (hfVB a' ha')
      dsimp only
      by_cases hEq : a = a'
      · subst hEq
        rw [← hB.meet_assoc haB haB hvaB, hB.meet_self haB]
        exact hB.order_refl (hB.meet_mem haB hvaB)
      · rw [← hB.meet_assoc haB ha'B hva'B, hDisj a ha a' ha' hEq,
          hB.meet_comm hB.zero_mem hva'B, hB.meet_zero hva'B]
        exact hB.zero_le (hB.meet_mem haB hvaB)
    · intro d hd hUb
      have hInst := hUb a ha
      dsimp only at hInst
      rw [← hB.meet_assoc haB haB hvaB, hB.meet_self haB] at hInst
      exact hInst
  exact hB.isBooleanFamilyJoin_unique hDist hTarget

/-- **The Mixing Lemma** (pure `ZF`): for any set `A ⊆ B` of pairwise-disjoint elements and any
function `f` with `domain f = A` mapping each `a ∈ A` into `V^B`, there exists `u ∈ V^B` such that
`a ≤_B ‖u = f ‘ a‖` for every `a ∈ A`. -/
theorem vb_mixing {B j m c z o A f : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hAB : A ⊆ B) (hDisj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → m ‘ ⟨a₁, a₂⟩ₖ = z)
    (hfFun : IsFunction f) (hfDom : domain f = A)
    (hfVB : ∀ a ∈ A, InBooleanUniverse B (f ‘ a)) :
    ∃ u : V, InBooleanUniverse B u ∧
      ∀ a ∈ A, ⟨a, vbEqVal B j m c z u (f ‘ a)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  let u := vbMix B m c z f
  have huV : InBooleanUniverse B u := vbMix_inBooleanUniverse hComp hfFun hfDom hfVB
  refine ⟨u, huV, fun a ha ↦ ?_⟩
  have haB := hAB a ha
  have hfaV := hfVB a ha
  rw [vbEqVal_eq_meet_sub hComp huV hfaV]
  apply hB.le_meet (vbSubVal_mem hComp huV hfaV) (vbSubVal_mem hComp hfaV huV) haB
  · -- First half: `a ≤_B ‖u ⊆ f ‘ a‖`
    apply le_vbSubVal_of_meet_val_le hComp huV hfaV haB
    intro t htDom
    have htMix : t ∈ vbMixDomain f := (vbMix_domain hComp) ▸ htDom
    have htV := inBooleanUniverse_of_mem_domain huV htDom
    have hMeetEq := vbMix_meet_apply_eq hComp hAB hDisj hfDom hfVB ha htMix
    change ⟨m ‘ ⟨a, u ‘ t⟩ₖ, vbMemVal B j m c z t (f ‘ a)⟩ₖ ∈ booleanOrder B m c z
    rw [hMeetEq]
    by_cases hta : t ∈ domain (f ‘ a)
    · simp only [vbEvalZero, hta, ite_true]
      have hValB := vbVal_mem_carrier hfaV hta
      exact hB.order_trans (hB.meet_mem haB hValB) hValB (vbMemVal_mem hComp htV hfaV)
        (hB.meet_le_right haB hValB) (vbMemVal_ge_val hComp hfaV hta)
    · simp only [vbEvalZero, hta, ite_false, hB.meet_zero haB]
      exact hB.zero_le (vbMemVal_mem hComp htV hfaV)
  · -- Second half: `a ≤_B ‖f ‘ a ⊆ u‖`
    apply le_vbSubVal_of_meet_val_le hComp hfaV huV haB
    intro t hta
    have htMix : t ∈ vbMixDomain f := (mem_vbMixDomain_iff hfFun).mpr ⟨a, hfDom.symm ▸ ha, hta⟩
    have htDomU : t ∈ domain u := (vbMix_domain hComp).symm ▸ htMix
    have htV := inBooleanUniverse_of_mem_domain hfaV hta
    have hMeetEq := vbMix_meet_apply_eq hComp hAB hDisj hfDom hfVB ha htMix
    simp only [vbEvalZero, hta, ite_true] at hMeetEq
    have huValB := vbVal_mem_carrier huV htDomU
    rw [← hMeetEq]
    exact hB.order_trans (hB.meet_mem haB huValB) huValB (vbMemVal_mem hComp htV huV)
      (hB.meet_le_right haB huValB) (vbMemVal_ge_val hComp huV htDomU)

/-! ### Part 3: Principal Interval Partitions, Open-Dense Witness Sets, and Fullness of `V^B` -/

/-- A Boolean partition of `p` inside the principal interval algebra `B ↾ p` is a Boolean partition
of `p` in the ambient algebra `B` (pairwise disjoint in `B` with least upper bound `p` in `B`). -/
theorem IsBooleanAlgebraOn.interval_partition_isBooleanPartitionOf {B j m c z o p A : V}
    (h : IsBooleanAlgebraOn B j m c z o) (hp : p ∈ B) (hpz : p ≠ z)
    (hPart : let I := booleanInterval B m p
      IsBooleanPartitionOf A I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z p) :
    IsBooleanPartitionOf A B m c z p := by
  let I := booleanInterval B m p
  have hI := h.interval_isBooleanAlgebra hp hpz
  have hSub : I ⊆ B := fun _ ha ↦ (mem_booleanInterval.mp ha).1
  have hmRes : m ↾ (I ×ˢ I) ∈ I ^ (I ×ˢ I) := hI.meet_function
  have hAI : A ⊆ I := hPart.1.1
  have hAB : A ⊆ B := subset_trans hAI hSub
  refine ⟨⟨hAB, hPart.1.2.1, ?_⟩, ⟨hp, ?_⟩, ?_⟩
  · intro a ha b hb hab
    have hVal := restrict_value_eq_on_domain h.meet_function hmRes
      (kpair_mem_iff.mpr ⟨hAI a ha, hAI b hb⟩)
    exact hVal.symm.trans (hPart.1.2.2 a ha b hb hab)
  · intro a ha
    exact ((h.mem_interval_iff_le hp).mp (hAI a ha)).2
  · intro d hd
    have hdpI : m ‘ ⟨d, p⟩ₖ ∈ I :=
      (h.mem_interval_iff_le hp).mpr ⟨h.meet_mem hd.1 hp, h.meet_le_right hd.1 hp⟩
    have hUbI : BooleanUpperBound I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c p) z A
        (m ‘ ⟨d, p⟩ₖ) := by
      refine ⟨hdpI, fun a ha ↦ ?_⟩
      exact (h.interval_order_iff hp hpz (hAI a ha) hdpI).mpr
        (h.le_meet hd.1 hp (hAB a ha) (hd.2 a ha) (((h.mem_interval_iff_le hp).mp (hAI a ha)).2))
    have hpLeI := hPart.2.2 (m ‘ ⟨d, p⟩ₖ) hUbI
    have hpLeB : ⟨p, m ‘ ⟨d, p⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      (h.interval_order_iff hp hpz (h.interval_top_mem hp) hdpI).mp hpLeI
    exact h.order_trans hp (h.meet_mem hd.1 hp) hd.1 hpLeB (h.meet_le_left hd.1 hp)

private theorem vb_definable_witness_pred {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B z O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-predicate[V] (fun b : V ↦
      b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧ ∃ y : V, R (y :> x :> e) ∧ ⟨b, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · change ℒₛₑₜ-predicate[V] (fun b : V ↦ b ≠ z)
    definability
  · apply Language.Definable.exs
    apply Language.Definable.and
    · exact (InBooleanUniverse.definable B).retraction (fun _ : Fin 1 ↦ (0 : Fin 2))
    · apply Language.Definable.exs
      apply Language.Definable.and
      · let g : Fin (n + 2) → (Fin 3 → V) → V :=
          (fun w ↦ w 0) :> (fun w ↦ w 1) :> fun i _ ↦ e i
        have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
          intro i
          cases i using Fin.cases with
          | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
          | succ i =>
            cases i using Fin.cases with
            | zero => exact Language.DefinableFunction.projection (1 : Fin 3)
            | succ j => exact Language.DefinableFunction.const (e j)
        have hs := Language.Definable.substitution hR hg
        apply hs.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin 3))
            (Language.DefinableFunction.projection (0 : Fin 3)))

private theorem vb_definable_stageWitness_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun a α : V ↦
      IsOrdinal α ∧ ∃ x ∈ vbStage B α, ∃ y : V, R (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact (IsOrdinal.definable (V := V)).retraction (fun _ : Fin 1 ↦ (1 : Fin 2))
  · apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction₁.comp (F := vbStage B)
          (Language.DefinableFunction.projection (2 : Fin 3)))
        (Language.DefinableFunction.projection (0 : Fin 3))
    · apply Language.Definable.exs
      apply Language.Definable.and
      · let g : Fin (n + 2) → (Fin 4 → V) → V :=
          (fun w ↦ w 0) :> (fun w ↦ w 1) :> fun i _ ↦ e i
        have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
          intro i
          cases i using Fin.cases with
          | zero => exact Language.DefinableFunction.projection (0 : Fin 4)
          | succ i =>
            cases i using Fin.cases with
            | zero => exact Language.DefinableFunction.projection (1 : Fin 4)
            | succ j => exact Language.DefinableFunction.const (e j)
        have hs := Language.Definable.substitution hR hg
        apply hs.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin 4))
            (Language.DefinableFunction.projection (0 : Fin 4)))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vb_definable_least_of_rel {P : V → V → Prop} (hP : ℒₛₑₜ-relation[V] P) :
    ℒₛₑₜ-relation[V] (fun a α : V ↦ P a α ∧ ∀ β ∈ α, ¬ P a β) := by
  let := hP
  definability

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vb_definable_rel_section {P : V → V → Prop} (hP : ℒₛₑₜ-relation[V] P) (a : V) :
    ℒₛₑₜ-predicate[V] (fun α : V ↦ P a α) := by
  let := hP
  definability

private theorem vb_definable_witnessMap_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (O : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-relation[V] (fun a x : V ↦ ∃ y : V, R (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ O) := by
  apply Language.Definable.exs
  apply Language.Definable.and
  · let g : Fin (n + 2) → (Fin 3 → V) → V :=
      (fun w ↦ w 0) :> (fun w ↦ w 2) :> fun i _ ↦ e i
    have hg : ∀ i, Language.DefinableFunction ℒₛₑₜ (g i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (0 : Fin 3)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (2 : Fin 3)
        | succ j => exact Language.DefinableFunction.const (e j)
    have hs := Language.Definable.substitution hR hg
    apply hs.of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (1 : Fin 3))
        (Language.DefinableFunction.projection (0 : Fin 3)))

/-- For an existential formula `∃¹ φ` with nonzero Boolean value `b₀ = ⟦∃¹ φ⟧^{V^B}(e, ε) ≠ z`,
there exists an internal set `D ⊆ B ↾ b₀` consisting of all nonzero `b ∈ B` admitting a witness
`x ∈ V^B` with `b ≤_B ⟦φ(x, e)⟧^{V^B}`, and `D` is open and dense in the principal interval
Boolean algebra `B ↾ b₀` (pure `ZF`). -/
theorem vbWitnessDenseSet_exists_openDense {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hb₀z : vbFormulaVal B j m c z o e ε (∃¹ φ) ≠ z) :
    let b₀ := vbFormulaVal B j m c z o e ε (∃¹ φ)
    let I := booleanInterval B m b₀
    ∃ D : V,
      (∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
        ⟨b, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) ∧
      IsOpenDenseBooleanSubset D I (m ↾ (I ×ˢ I)) (booleanIntervalComplement B m c b₀) z := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃¹ φ)
  let I := booleanInterval B m b₀
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃¹ φ)
  have hJoin := vbFormulaVal_exs_isClassJoin hComp he hε φ
  obtain ⟨_, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  let D : V := sep B
    (fun b ↦ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
      ∃ y : V, Rφ (y :> x :> e) ∧ ⟨b, y⟩ₖ ∈ booleanOrder B m c z)
    (vb_definable_witness_pred B z (booleanOrder B m c z) e hDefφ)
  have hD : ∀ b, b ∈ D ↔ b ∈ B ∧ b ≠ z ∧ ∃ x : V, InBooleanUniverse B x ∧
      ⟨b, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z := by
    intro b
    simp only [D, mem_sep_iff]
    constructor
    · rintro ⟨hbB, hbz, x, hx, y, hRy, hby⟩
      rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRy] at hby
      exact ⟨hbB, hbz, x, hx, hby⟩
    · rintro ⟨hbB, hbz, x, hx, hbx⟩
      exact ⟨hbB, hbz, x, hx, _, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl, hbx⟩
  have hDI : D ⊆ I := by
    intro b hb
    obtain ⟨hbB, _, x, hx, hbx⟩ := (hD b).mp hb
    have hxb₀ := vbFormulaVal_inst_le_exs hComp he hε φ hx
    exact (hB.mem_interval_iff_le hb₀).mpr
      ⟨hbB, hB.order_trans hbB
        (vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ) hb₀ hbx hxb₀⟩
  have hzD : z ∉ D := fun hz ↦ ((hD z).mp hz).2.1 rfl
  refine ⟨D, hD, ⟨hDI, hzD, ?_⟩, ?_⟩
  · -- Density in `B ↾ b₀`:
    intro p hpI hpz
    obtain ⟨hpB, hpb₀⟩ := (hB.mem_interval_iff_le hb₀).mp hpI
    have hEx : ∃ x : V, InBooleanUniverse B x ∧
        m ‘ ⟨p, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ≠ z := by
      by_contra hAllZero
      push Not at hAllZero
      have hb₀Le : ⟨b₀, c ‘ p⟩ₖ ∈ booleanOrder B m c z := by
        apply hJoin.2.2 (c ‘ p) (hB.compl_mem hpB)
        intro x hx
        have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
        refine mem_booleanOrder.mpr ⟨hφxB, hB.compl_mem hpB, ?_⟩
        unfold booleanDifference
        rw [hB.compl_involutive hpB, hB.meet_comm hφxB hpB]
        exact hAllZero x hx
      have hpLeCp := hB.order_trans hpB hb₀ (hB.compl_mem hpB) hpb₀ hb₀Le
      have hpEqZ : p = z :=
        ((hB.order_iff_meet_eq hpB (hB.compl_mem hpB)).mp hpLeCp).symm.trans (hB.meet_compl hpB)
      exact hpz hpEqZ
    obtain ⟨x, hx, hqz⟩ := hEx
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
    let q := m ‘ ⟨p, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ
    have hqB : q ∈ B := hB.meet_mem hpB hφxB
    have hqD : q ∈ D := (hD q).mpr ⟨hqB, hqz, x, hx, hB.meet_le_right hpB hφxB⟩
    have hqp : ⟨q, p⟩ₖ ∈ booleanOrder B m c z := hB.meet_le_left hpB hφxB
    exact ⟨q, hqD, (hB.interval_order_iff hb₀ hb₀z (hDI q hqD) hpI).mpr hqp⟩
  · -- Openness (downward closure among nonzero elements of `B ↾ b₀`):
    intro d hdD b hbI hbz hbdI
    have hbdB := (hB.interval_order_iff hb₀ hb₀z hbI (hDI d hdD)).mp hbdI
    obtain ⟨hdB, _, x, hx, hdx⟩ := (hD d).mp hdD
    have hbB := (mem_booleanInterval.mp hbI).1
    have hφxB := vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ
    exact (hD b).mpr ⟨hbB, hbz, x, hx, hB.order_trans hbB hdB hφxB hbdB hdx⟩

/-- Using `HasChoice V` (for both Zorn's Lemma on `B ↾ b₀` and choosing witnesses via Scott's
trick), for any existential formula with `b₀ = ⟦∃¹ φ⟧^{V^B}(e, ε) ≠ z`, there exist a maximal
antichain `A` below `b₀` (with `IsBooleanPartitionOf A B m c z b₀`, so `⋁ A = b₀`) and an
internal function `f` with `domain f = A` mapping each `a ∈ A` to a witness `f ‘ a ∈ V^B`
satisfying `a ≤_B ⟦φ(f ‘ a, e)⟧^{V^B}`. -/
theorem vb_exists_maximalAntichain_witnessMap {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hb₀z : vbFormulaVal B j m c z o e ε (∃¹ φ) ≠ z) :
    let b₀ := vbFormulaVal B j m c z o e ε (∃¹ φ)
    ∃ A f : V,
      IsBooleanPartitionOf A B m c z b₀ ∧
      IsFunction f ∧ domain f = A ∧
      (∀ a ∈ A, InBooleanUniverse B (f ‘ a) ∧
        ⟨a, vbFormulaVal B j m c z o ((f ‘ a) :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃¹ φ)
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃¹ φ)
  obtain ⟨D, hD, hOpen⟩ := vbWitnessDenseSet_exists_openDense hComp he hε φ hb₀z
  have hI := hB.interval_isBooleanAlgebra hb₀ hb₀z
  obtain ⟨A, hPartI, hAD⟩ := hI.exists_partition_subset_dense hAC hOpen.1.1 hOpen.1.2.1 hOpen.1.2.2
  have hPart := hB.interval_partition_isBooleanPartitionOf hb₀ hb₀z hPartI
  obtain ⟨_, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  -- Scott's trick: bound minimal witness stages across all `a ∈ A` by a single ordinal `β`.
  let P_stage (a α : V) : Prop :=
    IsOrdinal α ∧ ∃ x ∈ vbStage B α, ∃ y : V, Rφ (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ booleanOrder B m c z
  have hPdef : ℒₛₑₜ-relation[V] P_stage :=
    vb_definable_stageWitness_rel B (booleanOrder B m c z) e hDefφ
  let LeastStage (a α : V) : Prop := P_stage a α ∧ ∀ β ∈ α, ¬ P_stage a β
  have hLeastDef : ℒₛₑₜ-relation[V] LeastStage := vb_definable_least_of_rel hPdef
  have hLeastExUniq : ∀ a ∈ A, ∃! α : V, LeastStage a α := by
    intro a haA
    obtain ⟨_, _, x, ⟨α₀, hα₀, hxα₀⟩, hax⟩ := (hD a).mp (hAD a haA)
    have hEx : ∃ α : V, IsOrdinal α ∧ P_stage a α :=
      ⟨α₀, hα₀, hα₀, x, hxα₀, _,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases ⟨α₀, hα₀, hxα₀⟩ he i) _).mpr rfl, hax⟩
    have hPaDef : ℒₛₑₜ-predicate[V] (fun α ↦ P_stage a α) := vb_definable_rel_section hPdef a
    obtain ⟨α, hα, hPα, hMin⟩ :=
      exists_least_ordinal_of_exists (P := fun α ↦ P_stage a α) hPaDef hEx
    refine ExistsUnique.intro α ⟨hPα, ?_⟩ ?_
    · intro γ hγα hPγ
      have hSub : α ⊆ γ := hMin γ hPγ.1 hPγ
      exact mem_irrefl γ (hSub γ hγα)
    · intro α' ⟨hPα', hMin'⟩
      have hα'Ord : IsOrdinal α' := hPα'.1
      rcases IsOrdinal.mem_trichotomy (α := α) (β := α') with hlt | hEq | hgt
      · exact False.elim (hMin' α hlt hPα)
      · exact hEq.symm
      · exact False.elim (mem_irrefl α' (hMin α' hPα'.1 hPα' α' hgt))
  obtain ⟨S, hS⟩ := replacement_rel_exists_of_mem_existsUnique A LeastStage hLeastExUniq hLeastDef
  have hSord : ∀ α ∈ S, IsOrdinal α := by
    intro α hαS
    obtain ⟨a, _, hLeast⟩ := (hS α).mp hαS
    exact hLeast.1.1
  let β := ⋃ˢ S
  have hβ : IsOrdinal β := IsOrdinal.sUnion hSord
  let W (a x : V) : Prop := ∃ y : V, Rφ (y :> x :> e) ∧ ⟨a, y⟩ₖ ∈ booleanOrder B m c z
  have hWdef : ℒₛₑₜ-relation[V] W := vb_definable_witnessMap_rel (booleanOrder B m c z) e hDefφ
  have hWex : ∀ a ∈ A, ∃ x ∈ vbStage B β, W a x := by
    intro a haA
    obtain ⟨α, hLeast, _⟩ := hLeastExUniq a haA
    have hαS : α ∈ S := (hS α).mpr ⟨a, haA, hLeast⟩
    obtain ⟨hαOrd, x, hxα, hWx⟩ := hLeast.1
    exact ⟨x, vbStage_mono B hαOrd hβ (subset_sUnion_of_mem hαS) x hxα, hWx⟩
  obtain ⟨f, hfFun, hfSpec⟩ := hAC.exists_function_of_definableRelation A (vbStage B β) W hWdef hWex
  refine ⟨A, f, hPart, ⟨A, vbStage B β, hfFun⟩, domain_eq_of_mem_function hfFun, ?_⟩
  intro a haA
  have hfaStage : f ‘ a ∈ vbStage B β :=
    range_subset_of_mem_function hfFun _ (value_mem_range hfFun haA)
  have hfaVB : InBooleanUniverse B (f ‘ a) := mem_vbStage_inBooleanUniverse hβ hfaStage
  obtain ⟨y, hRy, hay⟩ := hfSpec a haA
  rw [(hSpecφ ((f ‘ a) :> e) (fun i ↦ Fin.cases hfaVB he i) y).mp hRy] at hay
  exact ⟨hfaVB, hay⟩

/-- **Fullness of `V^B` (Maximum Principle)** (`ZF` + `HasChoice V`): for every formula
`φ : Semiformula ℒₛₑₜ ξ (n + 1)` and `V^B`-assignments `e, ε`, there exists a witness `u ∈ V^B`
such that `⟦∃¹ φ⟧^{V^B}(e, ε) = ⟦φ⟧^{V^B}(u :> e, ε)`. -/
theorem vb_fullness {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u : V, InBooleanUniverse B u ∧
      vbFormulaVal B j m c z o e ε (∃¹ φ) = vbFormulaVal B j m c z o (u :> e) ε φ := by
  have hB := hComp.1
  let b₀ := vbFormulaVal B j m c z o e ε (∃¹ φ)
  have hb₀ : b₀ ∈ B := vbFormulaVal_mem hComp he hε (∃¹ φ)
  by_cases hb₀z : b₀ = z
  · refine ⟨∅, empty_inBooleanUniverse B, ?_⟩
    have hEmptyVB := empty_inBooleanUniverse B
    have hφ0B := vbFormulaVal_mem hComp (e := ∅ :> e) (fun i ↦ Fin.cases hEmptyVB he i) hε φ
    have hLe : ⟨vbFormulaVal B j m c z o (∅ :> e) ε φ, b₀⟩ₖ ∈ booleanOrder B m c z :=
      vbFormulaVal_inst_le_exs hComp he hε φ hEmptyVB
    change b₀ = vbFormulaVal B j m c z o (∅ :> e) ε φ
    rw [hb₀z] at hLe ⊢
    exact (hB.order_antisymm hφ0B hB.zero_mem hLe (hB.zero_le hφ0B)).symm
  · obtain ⟨A, f, hPart, hfFun, hfDom, hfSpec⟩ :=
      vb_exists_maximalAntichain_witnessMap hComp hAC he hε φ hb₀z
    obtain ⟨u, huV, huMix⟩ := vb_mixing hComp hPart.1.1 hPart.1.2.2 hfFun hfDom
      (fun a ha ↦ (hfSpec a ha).1)
    have hφuB := vbFormulaVal_mem hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ
    -- Show `⟦φ(u, e)⟧^{V^B}` is an upper bound of `A`.
    have hUb : BooleanUpperBound B m c z A (vbFormulaVal B j m c z o (u :> e) ε φ) := by
      refine ⟨hφuB, fun a ha ↦ ?_⟩
      have haB := hPart.1.1 a ha
      have hfaV := (hfSpec a ha).1
      have hfaLe := (hfSpec a ha).2
      have hEqLe : ⟨a, vbEqVal B j m c z (f ‘ a) u⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp hfaV huV]
        exact huMix a ha
      have hEfaB := vbEqVal_mem hComp hfaV huV
      have hφfaB := vbFormulaVal_mem hComp (e := (f ‘ a) :> e)
        (fun i ↦ Fin.cases hfaV he i) hε φ
      have hStep1 : ⟨a, m ‘ ⟨vbEqVal B j m c z (f ‘ a) u,
          vbFormulaVal B j m c z o ((f ‘ a) :> e) ε φ⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
        hB.le_meet hEfaB hφfaB haB hEqLe hfaLe
      exact hB.order_trans haB (hB.meet_mem hEfaB hφfaB) hφuB hStep1
        (vbFormulaVal_congr_head hComp he hε hfaV huV φ)
    have hb₀Le : ⟨b₀, vbFormulaVal B j m c z o (u :> e) ε φ⟩ₖ ∈ booleanOrder B m c z :=
      hPart.2.2 (vbFormulaVal B j m c z o (u :> e) ε φ) hUb
    have huLeb₀ : ⟨vbFormulaVal B j m c z o (u :> e) ε φ, b₀⟩ₖ ∈ booleanOrder B m c z :=
      vbFormulaVal_inst_le_exs hComp he hε φ huV
    exact ⟨u, huV, hB.order_antisymm hb₀ hφuB hb₀Le huLeb₀⟩

/-- Dual form of fullness for universal quantifiers: there exists `u ∈ V^B` with
`⟦∀¹ φ⟧^{V^B}(e, ε) = ⟦φ⟧^{V^B}(u :> e, ε)`. -/
theorem vb_fullness_all {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hAC : HasChoice V)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u : V, InBooleanUniverse B u ∧
      vbFormulaVal B j m c z o e ε (∀¹ φ) = vbFormulaVal B j m c z o (u :> e) ε φ := by
  have hB := hComp.1
  obtain ⟨u, huV, hExs⟩ := vb_fullness hComp hAC he hε (∼φ)
  have hNegAll : vbFormulaVal B j m c z o e ε (∃¹ ∼φ) =
      c ‘ (vbFormulaVal B j m c z o e ε (∀¹ φ)) :=
    vbFormulaVal_neg hComp he hε (∀¹ φ)
  have hNegInst : vbFormulaVal B j m c z o (u :> e) ε (∼φ) =
      c ‘ (vbFormulaVal B j m c z o (u :> e) ε φ) :=
    vbFormulaVal_neg hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ
  rw [hNegAll, hNegInst] at hExs
  have hC := congrArg (value c) hExs
  rw [hB.compl_involutive (vbFormulaVal_mem hComp he hε (∀¹ φ)),
    hB.compl_involutive
      (vbFormulaVal_mem hComp (e := u :> e) (fun i ↦ Fin.cases huV he i) hε φ)] at hC
  exact ⟨u, huV, hC⟩

end FFL.FirstOrder.SetTheory

/-! ## BooleanUniverseLogic -/

namespace FFL.FirstOrder.SetTheory

/-! ### First-Order Soundness, Equality Axioms, Transfer, and Name Builders for `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free), we lift the set-domain Boolean-valued logic soundness of `BooleanValuedLogic` to the
proper class `V^B` (`InBooleanUniverse B`):
1. **Rewriting, free-variable congruence, and universal closure** (`vbFormulaVal_shift`,
   `vbFormulaVal_free_zero`, `vbFormulaVal_congr_fvars`, `vbFormulaVal_allClosure_eq_one_iff`,
   `vbFormulaVal_univCl_eq_one_iff`).
2. **Sequent soundness and equality axioms on `V^B`** (`vb_derivation_sound`, `vb_sound`,
   `vb_sound!`, `vbModels_eqAxiom`).
3. **First-order semantic transfer to `V^B`** (`vb_models_of_models`,
   `vb_le_of_models_allClosure_imp`, `vb_eq_of_models_allClosure_iff`): if `T` is a set theory
   extending `𝗘𝗤` that evaluates to `o` in `V^B`, then every sentence (or universally closed
   implication/biconditional) valid in all `SetStructure` models of `T` evaluates to `o` in `V^B`.
4. **General `V^B` name constructors** (`inBooleanUniverse_of_function_to_carrier`,
   `vbConstOne o D := D ×ˢ {o}`) with exact membership join and bounded quantifier laws. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Rewriting, Free-Variable Congruence, and Universal Closure in `V^B` -/

section RewritingAndClosure
variable {B j m c z o : V}

theorem vbFormulaVal_shift {n : ℕ} (e : Fin n → V) (ε : ℕ → V) (a : V)
    (φ : Semiproposition ℒₛₑₜ n) :
    vbFormulaVal B j m c z o e (a :>ₙ ε) (Rewriting.shift φ) =
    vbFormulaVal B j m c z o e ε φ := by
  rw [vbFormulaVal_rew]
  congr 1

theorem vbFormulaVal_free_zero (ε : ℕ → V) (a : V) (φ : Semiproposition ℒₛₑₜ 1) :
    vbFormulaVal B j m c z o ![] (a :>ₙ ε) (Rewriting.free φ) =
    vbFormulaVal B j m c z o ![a] ε φ := by
  rw [vbFormulaVal_rew]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => simp [Function.comp_def]
  | succ j => exact Fin.elim0 j

theorem vbFormulaVal_congr_fvars {ξ : Type*} [DecidableEq ξ] {n : ℕ}
    {e : Fin n → V} {ε₁ ε₂ : ξ → V}
    (φ : Semiformula ℒₛₑₜ ξ n) (hEq : ∀ a, φ.FVar? a → ε₁ a = ε₂ a) :
    vbFormulaVal B j m c z o e ε₁ φ = vbFormulaVal B j m c z o e ε₂ φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r with
    | eq =>
      have hv (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_rel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_rel_eq, hv 0, hv 1]
    | mem =>
      have hv (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_rel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_rel_mem, hv 0, hv 1]
  | .nrel r v =>
    cases r with
    | eq =>
      have hv (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_nrel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_nrel_eq, hv 0, hv 1]
    | mem =>
      have hv (i : Fin 2) : (v i).val (M := V) e ε₁ = (v i).val (M := V) e ε₂ := by
        cases hti : v i with
        | bvar _ => rfl
        | fvar a =>
          simp only [Semiterm.val_fvar]
          apply hEq a
          rw [Semiformula.fvar?_nrel]
          exact ⟨i, by simp [hti]⟩
        | func f _ => exact Empty.elim f
      simp only [vbFormulaVal_nrel_mem, hv 0, hv 1]
  | φ ⋏ ψ =>
    simp only [vbFormulaVal_and,
      vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simp [ha])),
      vbFormulaVal_congr_fvars ψ (fun a ha ↦ hEq a (by simp [ha]))]
  | φ ⋎ ψ =>
    simp only [vbFormulaVal_or,
      vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simp [ha])),
      vbFormulaVal_congr_fvars ψ (fun a ha ↦ hEq a (by simp [ha]))]
  | ∀¹ φ =>
    simp only [vbFormulaVal_all]
    congr 1
    funext x
    exact vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simpa using ha))
  | ∃¹ φ =>
    simp only [vbFormulaVal_exs]
    congr 1
    funext x
    exact vbFormulaVal_congr_fvars φ (fun a ha ↦ hEq a (by simpa using ha))

/-- Universal closure `∀¹* φ` evaluates to `o` in `V^B` iff every `V^B`-tuple makes `φ` evaluate
to `o`. -/
theorem vbFormulaVal_allClosure_eq_one_iff
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {k : ℕ} {e : Fin 0 → V} {ε : ξ → V}
    (hε : ∀ a, InBooleanUniverse B (ε a)) (φ : Semiformula ℒₛₑₜ ξ k) :
    vbFormulaVal B j m c z o e ε (∀¹* φ) = o ↔
      ∀ e' : Fin k → V, (∀ i, InBooleanUniverse B (e' i)) →
        vbFormulaVal B j m c z o e' ε φ = o := by
  induction k with
  | zero =>
    have he : e = ![] := Matrix.empty_eq e
    subst he
    constructor
    · intro h0 e' _
      have he' : e' = ![] := Matrix.empty_eq e'
      rwa [he']
    · intro hAll
      exact hAll ![] (fun i ↦ Fin.elim0 i)
  | succ k ih =>
    rw [allClosure_succ, ih (∀¹ φ)]
    constructor
    · intro hAll e' he'
      have hStep := (vbFormulaVal_all_eq_one_iff hComp (fun i ↦ he' i.succ) hε φ).mp
        (hAll (fun i ↦ e' i.succ) (fun i ↦ he' i.succ)) (e' 0) (he' 0)
      have hCons : (e' 0 :> fun i ↦ e' i.succ) = e' := by
        funext i
        cases i using Fin.cases <;> rfl
      rwa [hCons] at hStep
    · intro hAll e' he'
      refine (vbFormulaVal_all_eq_one_iff hComp he' hε φ).mpr fun x hx ↦ ?_
      exact hAll (x :> e') (fun i ↦ Fin.cases hx he' i)

/-- Universal closure `φ.univCl` of a syntactic formula evaluates to `o` in `V^B` iff every
`V^B`-assignment to its free variables makes `φ` evaluate to `o`. -/
theorem vbFormulaVal_univCl_eq_one_iff
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (φ : Proposition ℒₛₑₜ) :
    vbFormulaValSentence B j m c z o φ.univCl = o ↔
      ∀ ε : ℕ → V, (∀ k, InBooleanUniverse B (ε k)) →
        vbFormulaVal B j m c z o ![] ε φ = o := by
  have hEmpty : ∀ _ : ℕ, InBooleanUniverse B (∅ : V) := fun _ ↦ empty_inBooleanUniverse B
  have hEmb : vbFormulaValSentence B j m c z o φ.univCl =
      vbFormulaVal B j m c z o ![] (fun _ ↦ ∅) φ.univCl' := by
    unfold vbFormulaValSentence
    rw [← vbFormulaVal_emb (ξ' := ℕ) ![] (fun _ ↦ ∅) φ.univCl]
    simp only [Semiformula.coe_univCl_eq_univCl']
  rw [hEmb, Semiformula.univCl', vbFormulaVal_allClosure_eq_one_iff hComp hEmpty]
  constructor
  · intro hAll ε hε
    have hInst := hAll (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun i ↦ hε i.val)
    rw [vbFormulaVal_rew] at hInst
    have hEmpty0 : (Semiterm.val (M := V) (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.bvar) = ![] := Matrix.empty_eq _
    rw [hEmpty0] at hInst
    rw [← vbFormulaVal_congr_fvars φ (e := ![])
      (ε₁ := Semiterm.val (M := V) (fun i : Fin (0 + φ.fvSup) ↦ ε i.val) (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.fvar) (ε₂ := ε)]
    · exact hInst
    · intro k hk
      have hlt : k < φ.fvSup := Semiformula.lt_fvSup_of_fvar? hk
      simp [Function.comp_def, Rew.fixitr_fvar, hlt]
  · intro hAll e' he'
    rw [vbFormulaVal_rew]
    have hEmpty0 : (Semiterm.val (M := V) e' (fun _ ↦ ∅) ∘
        ⇑(@Rew.fixitr ℒₛₑₜ 0 φ.fvSup) ∘ Semiterm.bvar) = ![] := Matrix.empty_eq _
    rw [hEmpty0]
    let ε : ℕ → V := fun k ↦ if hk : k < φ.fvSup then e' ⟨k, by omega⟩ else ∅
    have hε : ∀ k, InBooleanUniverse B (ε k) := fun k ↦ by
      dsimp only [ε]
      split_ifs with hk
      · exact he' ⟨k, by omega⟩
      · exact empty_inBooleanUniverse B
    rw [vbFormulaVal_congr_fvars φ (e := ![]) (ε₂ := ε)]
    · exact hAll ε hε
    · intro k hk
      have hlt : k < φ.fvSup := Semiformula.lt_fvSup_of_fvar? hk
      simp [ε, Function.comp_def, Rew.fixitr_fvar, hlt]

end RewritingAndClosure

/-! ### Part 2: Sequent Soundness and Equality Axioms on `V^B` -/

private theorem vb_mem_multisetImageSet {α : Type*} {f : α → V} {Γ : Multiset α} {x : V} :
    x ∈ multisetImageSet f Γ ↔ ∃ a ∈ Γ, x = f a := by
  induction Γ using Multiset.induction_on with
  | empty =>
    change x ∈ (∅ : V) ↔ ∃ a ∈ (0 : Multiset α), x = f a
    simp
  | cons a Γ ih =>
    have hCons : multisetImageSet f (a ::ₘ Γ) = insert (f a) (multisetImageSet f Γ) :=
      Quot.inductionOn Γ fun _ ↦ rfl
    simp only [hCons, mem_insert, Multiset.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr hb, rfl⟩
    · rintro ⟨b, rfl | hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩

private theorem vb_multisetImageSet_add {α : Type*} (f : α → V) (Γ Δ : Multiset α) :
    multisetImageSet f (Γ + Δ) = multisetImageSet f Γ ∪ multisetImageSet f Δ := by
  apply mem_ext_iff.mpr; intro x
  simp only [vb_mem_multisetImageSet, mem_union_iff, Multiset.mem_add]
  constructor
  · rintro ⟨a, ha | ha, rfl⟩
    · exact Or.inl ⟨a, ha, rfl⟩
    · exact Or.inr ⟨a, ha, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨a, Or.inl ha, rfl⟩
    · exact ⟨a, Or.inr ha, rfl⟩

private theorem vb_multisetImageSet_singleton {α : Type*} (f : α → V) (a : α) :
    multisetImageSet f ⦃a⦄ = {f a} := by
  have hCons : multisetImageSet f (a ::ₘ (0 : Multiset α)) = insert (f a) (∅ : V) := rfl
  change multisetImageSet f (a ::ₘ (0 : Multiset α)) = {f a}
  rw [hCons]
  apply mem_ext_iff.mpr; intro x
  simp only [mem_insert, mem_singleton_iff, not_mem_empty, or_false]

private theorem vb_multisetImageSet_map {α β : Type*} (g : α → β) (f : β → V) (Γ : Multiset α) :
    multisetImageSet f (Γ.map g) = multisetImageSet (f ∘ g) Γ := by
  apply mem_ext_iff.mpr; intro x
  simp only [vb_mem_multisetImageSet, Multiset.mem_map, Function.comp_apply]
  constructor
  · rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨g a, ⟨a, ha, rfl⟩, rfl⟩

/-- Boolean truth value of a one-sided `LK` sequent `Γ` in `V^B` (join of its formulas). -/
noncomputable def vbFormulaValSequent (B j m c z o : V)
    (ε : ℕ → V) (Γ : LK.Sequent ℒₛₑₜ) : V :=
  Classical.epsilon (IsBooleanJoin B m c z
    (multisetImageSet (fun φ ↦ vbFormulaVal B j m c z o ![] ε φ) Γ))

theorem vbFormulaValSequent_shifts {B j m c z o : V}
    (ε : ℕ → V) (a : V) (Γ : LK.Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o (a :>ₙ ε) (Γ⁺) =
      vbFormulaValSequent B j m c z o ε Γ := by
  unfold vbFormulaValSequent
  change Classical.epsilon (IsBooleanJoin B m c z
    (multisetImageSet _ (Γ.map Rewriting.shift))) = _
  rw [vb_multisetImageSet_map]
  have hFun :
      (fun φ ↦ vbFormulaVal B j m c z o ![] (a :>ₙ ε) φ) ∘ Rewriting.shift =
      fun φ ↦ vbFormulaVal B j m c z o ![] ε φ := by
    funext φ
    exact vbFormulaVal_shift ![] ε a φ
  rw [hFun]

private theorem vbFormulaValSequent_set_subset {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (Γ : LK.Sequent ℒₛₑₜ) :
    multisetImageSet (fun φ ↦ vbFormulaVal B j m c z o ![] ε φ) Γ ⊆ B := by
  intro b hb
  obtain ⟨φ, _, rfl⟩ := vb_mem_multisetImageSet.mp hb
  exact vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ

theorem vbFormulaValSequent_isJoin {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (Γ : LK.Sequent ℒₛₑₜ) :
    IsBooleanJoin B m c z
      (multisetImageSet (fun φ ↦ vbFormulaVal B j m c z o ![] ε φ) Γ)
      (vbFormulaValSequent B j m c z o ε Γ) :=
  Classical.epsilon_spec (hComp.2 _ (vbFormulaValSequent_set_subset hComp hε Γ)).1

theorem vbFormulaValSequent_mem {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (Γ : LK.Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε Γ ∈ B :=
  (vbFormulaValSequent_isJoin hComp hε Γ).1.1

theorem vbFormulaValSequent_singleton {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k)) (φ : Proposition ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε ⦃φ⦄ =
      vbFormulaVal B j m c z o ![] ε φ := by
  have hB := hComp.1
  have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hJ := vbFormulaValSequent_isJoin hComp hε ⦃φ⦄
  rw [vb_multisetImageSet_singleton] at hJ
  exact hB.order_antisymm hJ.1.1 hφB
    (hJ.2 _ ⟨hφB, fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact hB.order_refl hφB⟩)
    (hJ.1.2 _ (mem_singleton_iff.mpr rfl))

theorem vbFormulaValSequent_add {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k))
    (Γ Δ : LK.Sequent ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε (Γ + Δ) =
      j ‘ ⟨vbFormulaValSequent B j m c z o ε Γ,
           vbFormulaValSequent B j m c z o ε Δ⟩ₖ := by
  have hB := hComp.1
  have hJΓ := vbFormulaValSequent_isJoin hComp hε Γ
  have hJΔ := vbFormulaValSequent_isJoin hComp hε Δ
  have hJ := vbFormulaValSequent_isJoin hComp hε (Γ + Δ)
  rw [vb_multisetImageSet_add] at hJ
  have hJMem := hB.join_mem hJΓ.1.1 hJΔ.1.1
  apply hB.order_antisymm hJ.1.1 hJMem
  · apply hJ.2 _ ⟨hJMem, fun y hy ↦ ?_⟩
    rcases mem_union_iff.mp hy with h1 | h2
    · exact hB.order_trans (vbFormulaValSequent_set_subset hComp hε Γ y h1) hJΓ.1.1 hJMem
        (hJΓ.1.2 y h1) (hB.le_join_left hJΓ.1.1 hJΔ.1.1)
    · exact hB.order_trans (vbFormulaValSequent_set_subset hComp hε Δ y h2) hJΔ.1.1 hJMem
        (hJΔ.1.2 y h2) (hB.le_join_right hJΓ.1.1 hJΔ.1.1)
  · exact hB.join_le hJΓ.1.1 hJΔ.1.1 hJ.1.1
      (hJΓ.2 _ ⟨hJ.1.1, fun y hy ↦ hJ.1.2 y (mem_union_iff.mpr (Or.inl hy))⟩)
      (hJΔ.2 _ ⟨hJ.1.1, fun y hy ↦ hJ.1.2 y (mem_union_iff.mpr (Or.inr hy))⟩)

theorem vbFormulaValSequent_contraction {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ε : ℕ → V} (hε : ∀ k, InBooleanUniverse B (ε k))
    (Γ : LK.Sequent ℒₛₑₜ) (φ : Proposition ℒₛₑₜ) :
    vbFormulaValSequent B j m c z o ε (Γ + ⦃φ, φ⦄) =
      vbFormulaValSequent B j m c z o ε (Γ + ⦃φ⦄) := by
  have hB := hComp.1
  have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
  have hPair : (⦃φ, φ⦄ : LK.Sequent ℒₛₑₜ) = ⦃φ⦄ + ⦃φ⦄ := rfl
  rw [hPair, vbFormulaValSequent_add hComp hε Γ (⦃φ⦄ + ⦃φ⦄),
    vbFormulaValSequent_add hComp hε ⦃φ⦄ ⦃φ⦄, vbFormulaValSequent_add hComp hε Γ ⦃φ⦄,
    vbFormulaValSequent_singleton hComp hε φ, hB.join_self hφB]

/-- **First-Order LK Soundness in `V^B`** (pure `ZF`): every sequent derivable in `LK` evaluates
to `o` under every `V^B`-assignment `ε : ℕ → V^B`. -/
theorem vb_derivation_sound {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {Γ : LK.Sequent ℒₛₑₜ} :
    (⊢ᴸᴷ¹ Γ) →
      ∀ (ε : ℕ → V), (∀ k, InBooleanUniverse B (ε k)) →
        vbFormulaValSequent B j m c z o ε Γ = o
  | .identity r v => fun ε hε ↦ by
    have hB := hComp.1
    have hRelB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    have hPair : (⦃.rel r v, .nrel r v⦄ : LK.Sequent ℒₛₑₜ) = ⦃.rel r v⦄ + ⦃.nrel r v⦄ := rfl
    rw [hPair, vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε,
      vbFormulaValSequent_singleton hComp hε]
    have hNeg : vbFormulaVal B j m c z o ![] ε (.nrel r v) =
        c ‘ (vbFormulaVal B j m c z o ![] ε (.rel r v)) :=
      vbFormulaVal_neg hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (.rel r v)
    rw [hNeg, hB.join_compl hRelB]
  | .verum => fun ε hε ↦ by
    rw [vbFormulaValSequent_singleton hComp hε, vbFormulaVal_verum]
  | .contraction (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    rw [← vbFormulaValSequent_contraction hComp hε Γ φ]
    exact vb_derivation_sound hComp d ε hε
  | .weakening (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε,
      vb_derivation_sound hComp d ε hε, hB.join_comm hB.one_mem hφB, hB.join_one hφB]
  | .or (Γ := Γ) (φ := φ) (ψ := ψ) d => fun ε hε ↦ by
    have hd := vb_derivation_sound hComp d ε hε
    have hPair : (⦃φ, ψ⦄ : LK.Sequent ℒₛₑₜ) = ⦃φ⦄ + ⦃ψ⦄ := rfl
    rw [hPair, vbFormulaValSequent_add hComp hε Γ (⦃φ⦄ + ⦃ψ⦄),
      vbFormulaValSequent_add hComp hε ⦃φ⦄ ⦃ψ⦄, vbFormulaValSequent_singleton hComp hε φ,
      vbFormulaValSequent_singleton hComp hε ψ] at hd
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε, vbFormulaVal_or]
    exact hd
  | .and (Γ := Γ) (φ := φ) (ψ := ψ) dp dq => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hψB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε ψ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hdp := vb_derivation_sound hComp dp ε hε
    have hdq := vb_derivation_sound hComp dq ε hε
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε] at hdp hdq ⊢
    rw [vbFormulaVal_and, hB.join_distrib hΓB hφB hψB, hdp, hdq, hB.meet_self hB.one_mem]
  | .all (Γ := Γ) (φ := φ) d => fun ε hε ↦ by
    have hB := hComp.1
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hMeet := vbFormulaVal_all_isClassMeet hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hLow : ∀ a, InBooleanUniverse B a →
        ⟨c ‘ (vbFormulaValSequent B j m c z o ε Γ),
         vbFormulaVal B j m c z o ![a] ε φ⟩ₖ ∈ booleanOrder B m c z := by
      intro a ha
      have hε' : ∀ k : ℕ, InBooleanUniverse B (((a :>ₙ ε) : ℕ → V) k) :=
        fun k ↦ match k with | 0 => ha | k + 1 => hε k
      have hInst := vb_derivation_sound hComp d (a :>ₙ ε) hε'
      rw [vbFormulaValSequent_add hComp hε', vbFormulaValSequent_singleton hComp hε',
        vbFormulaVal_free_zero, vbFormulaValSequent_shifts] at hInst
      have hφaB := vbFormulaVal_mem hComp (e := ![a]) (fun i ↦ by
        have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact ha) hε φ
      exact (hB.compl_le_iff_join_eq_one hΓB hφaB).mpr hInst
    have hLe : ⟨c ‘ (vbFormulaValSequent B j m c z o ε Γ),
        vbFormulaVal B j m c z o ![] ε (∀¹ φ)⟩ₖ ∈ booleanOrder B m c z := by
      apply hMeet.2.2 _ (hB.compl_mem hΓB)
      intro a ha
      have hCons : (a :> (![] : Fin 0 → V)) = ![a] := by
        funext i; have hi : i = 0 := Subsingleton.elim _ _; subst hi; rfl
      dsimp only
      rw [hCons]
      exact hLow a ha
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε]
    exact (hB.compl_le_iff_join_eq_one hΓB hMeet.1).mp hLe
  | .exs (Γ := Γ) (φ := φ) (t := t) d => fun ε hε ↦ by
    have hB := hComp.1
    have htVB : InBooleanUniverse B (t.val (M := V) ![] ε) := by
      cases t with
      | bvar i => exact Fin.elim0 i
      | fvar k => exact hε k
      | func f _ => exact Empty.elim f
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hJoin := vbFormulaVal_exs_isClassJoin hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have htLe : ⟨vbFormulaVal B j m c z o ![] ε (φ/[t]),
        vbFormulaVal B j m c z o ![] ε (∃¹ φ)⟩ₖ ∈ booleanOrder B m c z := by
      rw [vbFormulaVal_subst_single]
      have hCons : (t.val (M := V) ![] ε :> (![] : Fin 0 → V)) = ![t.val (M := V) ![] ε] := by
        funext i; have hi : i = 0 := Subsingleton.elim _ _; subst hi; rfl
      rw [← hCons]
      exact hJoin.2.1 _ htVB
    have hInst := vb_derivation_sound hComp d ε hε
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε] at hInst ⊢
    have hLe := hB.join_mono hΓB hΓB
      (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (φ/[t])) hJoin.1
      (hB.order_refl hΓB) htLe
    rw [hInst] at hLe
    exact hB.eq_one_of_one_le (hB.join_mem hΓB hJoin.1) hLe
  | .cut (Γ := Γ) (Δ := Δ) (φ := φ) dp dn => fun ε hε ↦ by
    have hB := hComp.1
    have hφB := vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ
    have hΓB := vbFormulaValSequent_mem hComp hε Γ
    have hΔB := vbFormulaValSequent_mem hComp hε Δ
    have hp := vb_derivation_sound hComp dp ε hε
    have hn := vb_derivation_sound hComp dn ε hε
    rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε] at hp hn
    rw [vbFormulaVal_neg hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε φ] at hn
    have h1 : ⟨c ‘ (vbFormulaValSequent B j m c z o ε Γ),
        vbFormulaVal B j m c z o ![] ε φ⟩ₖ ∈ booleanOrder B m c z :=
      (hB.compl_le_iff_join_eq_one hΓB hφB).mpr hp
    rw [hB.join_comm hΔB (hB.compl_mem hφB)] at hn
    have h2 : ⟨vbFormulaVal B j m c z o ![] ε φ,
        vbFormulaValSequent B j m c z o ε Δ⟩ₖ ∈ booleanOrder B m c z := by
      have h2' := (hB.compl_le_iff_join_eq_one (hB.compl_mem hφB) hΔB).mpr hn
      rwa [hB.compl_involutive hφB] at h2'
    rw [vbFormulaValSequent_add hComp hε]
    exact (hB.compl_le_iff_join_eq_one hΓB hΔB).mp
      (hB.order_trans (hB.compl_mem hΓB) hφB hΔB h1 h2)

/-- **Sentence soundness in `V^B`**: if `T` holds in `V^B`, then every sentence provable from `T`
evaluates to `o` in `V^B`. -/
theorem vb_sound {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    VBModelsSentence B j m c z o σ := by
  have hB := hComp.1
  rcases Theory.Proof.provable_iff.mp hd with ⟨Γ, hΓ, ⟨d⟩⟩
  let ε : ℕ → V := fun _ ↦ ∅
  have hε : ∀ k, InBooleanUniverse B (ε k) := fun _ ↦ empty_inBooleanUniverse B
  have hSeq := vb_derivation_sound hComp d ε hε
  rw [vbFormulaValSequent_add hComp hε, vbFormulaValSequent_singleton hComp hε,
    vbFormulaVal_emb] at hSeq
  have hΓZero : vbFormulaValSequent B j m c z o ε (∼LK.Sequent.embed Γ) = z := by
    have hJ := vbFormulaValSequent_isJoin hComp hε (∼LK.Sequent.embed Γ)
    apply hB.order_antisymm hJ.1.1 hB.zero_mem
    · apply hJ.2 z ⟨hB.zero_mem, fun y hy ↦ ?_⟩
      obtain ⟨ψ, hψ, rfl⟩ := vb_mem_multisetImageSet.mp hy
      have hψ' : ψ ∈ (Γ.map (fun τ : Sentence ℒₛₑₜ ↦ ∼Rewriting.emb τ)) := by
        simpa [LK.Sequent.embed, Multiset.tilde_def] using hψ
      obtain ⟨τ, hτ, rfl⟩ := Multiset.mem_map.mp hψ'
      have hτOne : vbFormulaVal B j m c z o ![] Empty.elim τ = o := hT τ (hΓ τ hτ)
      rw [vbFormulaVal_neg hComp (e := ![]) (fun i ↦ Fin.elim0 i) hε (Rewriting.emb τ),
        vbFormulaVal_emb, hτOne, hB.compl_one]
      exact hB.order_refl hB.zero_mem
    · exact hB.zero_le hJ.1.1
  rw [hΓZero, hB.join_zero (vbFormulaVal_mem hComp (e := ![]) (fun i ↦ Fin.elim0 i)
    (fun a ↦ Empty.elim a) σ)] at hSeq
  exact hSeq

theorem vb_sound! {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {σ : Sentence ℒₛₑₜ} (hd : T ⊢ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound hComp hT hd

theorem vb_le_of_provable_allClosure_imp {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀¹* (φ 🡒 ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    ⟨vbFormulaVal B j m c z o e Empty.elim φ,
     vbFormulaVal B j m c z o e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z := by
  have hOne := vb_sound! hComp hT hd
  have hInst := (vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim)
    (fun a ↦ Empty.elim a) (φ 🡒 ψ)).mp hOne e he
  exact (vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a) φ ψ).mp hInst

theorem vb_eq_of_provable_allClosure_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {T : Theory ℒₛₑₜ} (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k} (hd : T ⊢ ∀¹* (φ 🡘 ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    vbFormulaVal B j m c z o e Empty.elim φ =
      vbFormulaVal B j m c z o e Empty.elim ψ := by
  have hOne := vb_sound! hComp hT hd
  have hInst := (vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim)
    (fun a ↦ Empty.elim a) (φ 🡘 ψ)).mp hOne e he
  exact (vbFormulaVal_iff_eq_one_iff hComp he (fun a ↦ Empty.elim a) φ ψ).mp hInst

/-- All first-order equality axioms (`𝗘𝗤`) evaluate to `o` in `V^B`. -/
theorem vbModels_eqAxiom {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    VBModelsTheory B j m c z o (𝗘𝗤 ℒₛₑₜ) := by
  have hB := hComp.1
  intro σ hσ
  cases hσ with
  | refl =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.refl
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    exact vbEqVal_refl hComp hx
  | symm =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.symm
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he : ∀ i : Fin 2, InBooleanUniverse B ((y :> ![x]) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
    change ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z
    rw [vbEqVal_symm hComp hx hy]
    exact hB.order_refl (vbEqVal_mem hComp hy hx)
  | trans =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.trans
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a)]
    intro x hx
    rw [vbFormulaVal_all_eq_one_iff hComp (fun i ↦ by
      have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx) (fun a ↦ Empty.elim a)]
    intro y hy
    have he2 : ∀ i : Fin 2, InBooleanUniverse B ((y :> ![x]) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => exact hy
      | succ i => have hi : i = 0 := Subsingleton.elim _ _; subst hi; exact hx
    rw [vbFormulaVal_all_eq_one_iff hComp he2 (fun a ↦ Empty.elim a)]
    intro w hw
    have he3 : ∀ i : Fin 3, InBooleanUniverse B ((w :> y :> ![x]) i) := fun i ↦ Fin.cases hw he2 i
    rw [vbFormulaVal_imp_eq_one_iff hComp he3 (fun a ↦ Empty.elim a)]
    rw [vbFormulaVal_imp hComp he3 (fun a ↦ Empty.elim a)]
    change ⟨vbEqVal B j m c z x y,
      j ‘ ⟨c ‘ (vbEqVal B j m c z y w), vbEqVal B j m c z x w⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy)
      (vbEqVal_mem hComp hy hw) (vbEqVal_mem hComp hx hw)).mp (vbEqVal_trans hComp hx hy hw)
  | funcExt f => exact Empty.elim f
  | relExt r =>
    unfold VBModelsSentence vbFormulaValSentence Theory.Eq.relExt
    rw [vbFormulaVal_allClosure_eq_one_iff hComp (ε := Empty.elim) (fun a ↦ Empty.elim a)]
    intro e he
    cases r with
    | eq =>
      have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
      rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
      rw [vbFormulaVal_imp hComp he (fun a ↦ Empty.elim a)]
      have hConj : vbFormulaVal B j m c z o e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ := by
        change m ‘ ⟨vbEqVal B j m c z (e 0) (e 2),
          m ‘ ⟨vbEqVal B j m c z (e 1) (e 3), o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (vbEqVal_mem hComp h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
        j ‘ ⟨c ‘ (vbEqVal B j m c z (e 0) (e 1)), vbEqVal B j m c z (e 2) (e 3)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
        (vbEqVal_mem hComp h0 h1) (vbEqVal_mem hComp h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
            vbEqVal B j m c z (e 0) (e 1)⟩ₖ =
          m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 1), vbEqVal B j m c z (e 2) (e 0)⟩ₖ,
            vbEqVal B j m c z (e 3) (e 1)⟩ₖ := by
        rw [vbEqVal_symm hComp h2 h0, vbEqVal_symm hComp h3 h1,
          hB.meet_comm (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
            (vbEqVal_mem hComp h0 h1),
          ← hB.meet_assoc (vbEqVal_mem hComp h0 h1) (vbEqVal_mem hComp h0 h2)
            (vbEqVal_mem hComp h1 h3)]
      rw [hRearr]
      exact vbEqVal_congr hComp h0 h1 h2 h3
    | mem =>
      have h0 := he 0; have h1 := he 1; have h2 := he 2; have h3 := he 3
      rw [vbFormulaVal_imp_eq_one_iff hComp he (fun a ↦ Empty.elim a)]
      rw [vbFormulaVal_imp hComp he (fun a ↦ Empty.elim a)]
      have hConj : vbFormulaVal B j m c z o e Empty.elim
          (Matrix.conj fun i : Fin 2 ↦ “#(i.addCast 2) = #(i.addNat 2)”) =
          m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ := by
        change m ‘ ⟨vbEqVal B j m c z (e 0) (e 2),
          m ‘ ⟨vbEqVal B j m c z (e 1) (e 3), o⟩ₖ⟩ₖ = _
        rw [hB.meet_one (vbEqVal_mem hComp h1 h3)]
      rw [hConj]
      change ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
        j ‘ ⟨c ‘ (vbMemVal B j m c z (e 0) (e 1)), vbMemVal B j m c z (e 2) (e 3)⟩ₖ⟩ₖ ∈
        booleanOrder B m c z
      apply (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
        (vbMemVal_mem hComp h0 h1) (vbMemVal_mem hComp h2 h3)).mp
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z (e 0) (e 2), vbEqVal B j m c z (e 1) (e 3)⟩ₖ,
            vbMemVal B j m c z (e 0) (e 1)⟩ₖ =
          m ‘ ⟨m ‘ ⟨vbMemVal B j m c z (e 0) (e 1), vbEqVal B j m c z (e 2) (e 0)⟩ₖ,
            vbEqVal B j m c z (e 3) (e 1)⟩ₖ := by
        rw [vbEqVal_symm hComp h2 h0, vbEqVal_symm hComp h3 h1,
          hB.meet_comm (hB.meet_mem (vbEqVal_mem hComp h0 h2) (vbEqVal_mem hComp h1 h3))
            (vbMemVal_mem hComp h0 h1),
          ← hB.meet_assoc (vbMemVal_mem hComp h0 h1) (vbEqVal_mem hComp h0 h2)
            (vbEqVal_mem hComp h1 h3)]
      rw [hRearr]
      exact vbMemVal_congr hComp h0 h1 h2 h3

/-! ### Part 3: First-Order Semantic Transfer to `V^B` -/

theorem vbModelsTheory_add {B j m c z o : V} {T U : Theory ℒₛₑₜ}
    (hT : VBModelsTheory B j m c z o T) (hU : VBModelsTheory B j m c z o U) :
    VBModelsTheory B j m c z o (T ∪ U) := by
  intro σ hσ
  rcases hσ with hσT | hσU
  · exact hT σ hσT
  · exact hU σ hσU

theorem vbModelsTheory_singleton {B j m c z o : V} {σ : Sentence ℒₛₑₜ}
    (hσ : VBModelsSentence B j m c z o σ) :
    VBModelsTheory B j m c z o ({σ} : Theory ℒₛₑₜ) := by
  intro τ hτ
  rw [Set.mem_singleton_iff.mp hτ]
  exact hσ

/-- **Boolean-Valued Transfer Principle**: if `T` extends `𝗘𝗤` and evaluates to `o` in `V^B`, then
any sentence holding in every `SetStructure` model of `T` evaluates to `o` in `V^B`. -/
theorem vb_models_of_models {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ T] (hT : VBModelsTheory B j m c z o T)
    (σ : Sentence ℒₛₑₜ)
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ σ) :
    VBModelsSentence B j m c z o σ :=
  vb_sound! hComp hT (provable_of_models.{0} T H)

/-- Semantic transfer for universally closed implications `∀¹* (φ 🡒 ψ)` on `V^B`. -/
theorem vb_le_of_models_allClosure_imp {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ T] (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ ∀¹* (φ 🡒 ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    ⟨vbFormulaVal B j m c z o e Empty.elim φ,
     vbFormulaVal B j m c z o e Empty.elim ψ⟩ₖ ∈ booleanOrder B m c z :=
  vb_le_of_provable_allClosure_imp hComp hT (provable_of_models.{0} T H) he

/-- Semantic transfer for universally closed biconditionals `∀¹* (φ 🡘 ψ)` on `V^B`. -/
theorem vb_eq_of_models_allClosure_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ T] (hT : VBModelsTheory B j m c z o T)
    {k : ℕ} {φ ψ : Semisentence ℒₛₑₜ k}
    (H : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ ∀¹* (φ 🡘 ψ))
    {e : Fin k → V} (he : ∀ i, InBooleanUniverse B (e i)) :
    vbFormulaVal B j m c z o e Empty.elim φ =
      vbFormulaVal B j m c z o e Empty.elim ψ :=
  vb_eq_of_provable_allClosure_iff hComp hT (provable_of_models.{0} T H) he

/-! ### Part 4: General `V^B` Name Builders and Constant-`o` Names -/

/-- Any internal function `f ∈ B ^ D` whose domain `D` consists of elements of `V^B` belongs to
`V^B` (pure `ZF` via Replacement on `vbRank`). -/
theorem inBooleanUniverse_of_function_to_carrier {B D f : V}
    (hf : f ∈ B ^ D) (hD : ∀ t ∈ D, InBooleanUniverse B t) :
    InBooleanUniverse B f := by
  let := vbRank.definable B
  let R : V := repl (fun t ↦ succ (vbRank B t)) (by definability) D
  have hR : ∀ γ, γ ∈ R ↔ ∃ t ∈ D, γ = succ (vbRank B t) :=
    fun _ ↦ repl_spec (by definability)
  have hRord : ∀ γ ∈ R, IsOrdinal γ := by
    intro γ hγ
    obtain ⟨t, _, rfl⟩ := (hR γ).mp hγ
    have hOrd := vbRank_isOrdinal B t
    exact IsOrdinal.succ (α := vbRank B t)
  have hα : IsOrdinal (⋃ˢ R) := IsOrdinal.sUnion hRord
  have hDSub : D ⊆ vbStage B (⋃ˢ R) := by
    intro t ht
    have htStage := mem_vbStage_succ_vbRank (hD t ht)
    have hRankOrd := vbRank_isOrdinal B t
    have hMemR : succ (vbRank B t) ∈ R := (hR _).mpr ⟨t, ht, rfl⟩
    exact vbStage_mono B (IsOrdinal.succ (α := vbRank B t)) hα
      (subset_sUnion_of_mem hMemR) t htStage
  refine ⟨succ (⋃ˢ R), IsOrdinal.succ (α := ⋃ˢ R), ?_⟩
  rw [vbStage_succ B hα]
  exact mem_vbSuccStep_iff_exists_function.mpr ⟨D, hDSub, hf⟩

/-- The constant-`o` `V^B`-name with domain `D`: `D ×ˢ {o}`. -/
noncomputable def vbConstOne (o D : V) : V := D ×ˢ ({o} : V)

instance vbConstOne.definable : ℒₛₑₜ-function₂[V] vbConstOne := by
  unfold vbConstOne
  definability

theorem vbConstOne_mem_function {B o D : V} (ho : o ∈ B) :
    vbConstOne o D ∈ B ^ D := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_prod_iff.mp hp
    rw [mem_singleton_iff.mp hy]
    exact kpair_mem_iff.mpr ⟨ht, ho⟩
  · intro t ht
    refine ⟨o, kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩, ?_⟩
    intro y hy
    exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2

theorem domain_vbConstOne {o D : V} : domain (vbConstOne o D) = D := by
  ext t
  rw [mem_domain_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact (kpair_mem_iff.mp hy).1
  · intro ht
    exact ⟨o, kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩⟩

theorem vbConstOne_apply {o D t : V} (ht : t ∈ D) : (vbConstOne o D) ‘ t = o := by
  have hf : vbConstOne o D ∈ ({o} : V) ^ D := vbConstOne_mem_function (mem_singleton_iff.mpr rfl)
  exact value_eq_of_kpair_mem hf (kpair_mem_iff.mpr ⟨ht, mem_singleton_iff.mpr rfl⟩)

theorem vbConstOne_inBooleanUniverse {B j m c z o D : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t) :
    InBooleanUniverse B (vbConstOne o D) :=
  inBooleanUniverse_of_function_to_carrier (vbConstOne_mem_function hB.one_mem) hD

/-- Membership in a constant-`o` name `vbConstOne o D` is the family join `⋁_{t ∈ D} ‖w = t‖`. -/
theorem vbMemVal_vbConstOne_isFamilyJoin {B j m c z o D w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t) (hw : InBooleanUniverse B w) :
    IsBooleanFamilyJoin B m c z D (fun t ↦ vbEqVal B j m c z w t)
      (vbMemVal B j m c z w (vbConstOne o D)) := by
  have hB := hComp.1
  have hJoin := vbMemVal_isFamilyJoin hComp hw (vbConstOne_inBooleanUniverse hB hD)
  rw [domain_vbConstOne] at hJoin
  refine ⟨hJoin.1, ?_, ?_⟩
  · intro t ht
    have hInst := hJoin.2.1 t ht
    dsimp only at hInst
    rw [vbConstOne_apply ht, hB.meet_one (vbEqVal_mem hComp hw (hD t ht))] at hInst
    exact hInst
  · intro d hd hUb
    apply hJoin.2.2 d hd
    intro t ht
    dsimp only
    rw [vbConstOne_apply ht, hB.meet_one (vbEqVal_mem hComp hw (hD t ht))]
    exact hUb t ht

theorem vbEqVal_le_vbMemVal_vbConstOne {B j m c z o D w t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ s ∈ D, InBooleanUniverse B s) (hw : InBooleanUniverse B w) (ht : t ∈ D) :
    ⟨vbEqVal B j m c z w t, vbMemVal B j m c z w (vbConstOne o D)⟩ₖ ∈ booleanOrder B m c z :=
  (vbMemVal_vbConstOne_isFamilyJoin hComp hD hw).2.1 t ht

theorem vbMemVal_vbConstOne_eq_one_of_mem {B j m c z o D t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hD : ∀ s ∈ D, InBooleanUniverse B s) (ht : t ∈ D) :
    vbMemVal B j m c z t (vbConstOne o D) = o := by
  have hLe := vbEqVal_le_vbMemVal_vbConstOne hComp hD (hD t ht) ht
  rw [vbEqVal_refl hComp (hD t ht)] at hLe
  exact hComp.1.eq_one_of_one_le
    (vbMemVal_mem hComp (hD t ht) (vbConstOne_inBooleanUniverse hComp.1 hD)) hLe

end FFL.FirstOrder.SetTheory
