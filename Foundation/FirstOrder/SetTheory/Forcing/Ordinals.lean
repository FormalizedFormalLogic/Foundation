module

public import Foundation.FirstOrder.SetTheory.Forcing.CheckName
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Mathlib.Tactic.FinCases

/-!
# Ordinals in the Boolean-Valued Universe V^B

Characterization of the Boolean truth value `‖x is an ordinal‖` as the supremum
`⋁_{α ∈ Ord} ‖x = α̌‖` over ground-model ordinals.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Ordinals in `V^B` as Joins of Check-Name Equalities (Pure ZF)

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free), we show that for every `x ∈ V^B`, the Boolean value of "`x` is an ordinal"
(`IsOrdinal.dfn`) equals the least upper bound over all ground-model ordinals `α` of `‖x = α̌‖`:
  `⟦IsOrdinal.dfn(x)⟧^{V^B} = ⋁_{α ∈ Ord} ‖x = α̌‖`.

Outline of the proof:
1. **Acyclicity and Foundation helpers in `V^B`**: by transfinite induction on `vbRank B x`,
   `‖x ∈ x‖ = z` (`vbMemVal_self_eq_zero`), `‖x ∈ y‖ ∧ ‖y ∈ x‖ = z` (`vbMemVal_asymm`), and
   `‖x ∈ y‖ ∧ ‖y ∈ w‖ ∧ ‖w ∈ x‖ = z` (`vbMemVal_asymm₃`), yielding hereditariness of
   `IsOrdinal.dfn` (`vbOrdinal_of_mem`: `⟦IsOrdinal.dfn(x)⟧ ∧ ‖t ∈ x‖ ≤_B ⟦IsOrdinal.dfn(t)⟧`).
2. **Membership in check-names and lower bound**:
   - `vbMemVal_check_isFamilyJoin`: for any `x ∈ V^B` and any set `α`,
     `‖x ∈ α̌‖ = ⋁_{β ∈ α} ‖x = β̌‖` (for ordinals `α`,
     `⟦IsOrdinal(x) ∧ x ∈ α̌⟧ ≤_B ⋁_{β ∈ α} ‖x = β̌‖`).
   - `vbEqVal_check_le_vbOrdinal`: since `IsOrdinal.dfn` is membership-bounded (`Δ₀`), for every
     ordinal `α`, `‖x = α̌‖ ≤_B ⟦IsOrdinal.dfn(x)⟧`.
3. **Ordinal trichotomy against check-names** (`vbOrdinal_le_trichotomy_check`):
   by double transfinite induction on `(vbRank B x, γ)`, for every `x ∈ V^B` and every ordinal `γ`,
   `⟦IsOrdinal.dfn(x)⟧ ≤_B ‖x ∈ γ̌‖ ∨ ‖x = γ̌‖ ∨ ‖γ̌ ∈ x‖`.
4. **Support set bound and main characterization**:
   - `vbCheck_mem_nonzero_ordinals_set`: using the join formula for `‖α̌ ∈ x‖` and Replacement on
     `dom(x) ×ˢ B` (uniqueness of `α` with `‖α̌ = t‖ = b ≠ z`), the class of ordinals `α` with
     `‖α̌ ∈ x‖ ≠ z` forms a set `A_x`; taking `γ = succ (⋃ˢ A_x)` gives `‖γ̌ ∈ x‖ = z`
     (`exists_ordinal_vbMemVal_check_eq_zero`).
   - Consequently `⟦IsOrdinal.dfn(x)⟧ ≤_B ⟦∀ y, y ∈ x → y ∈ γ̌⟧` and
     `⟦IsOrdinal.dfn(x)⟧ ≤_B ‖x ∈ (succ γ)̌‖ = ⋁_{β ∈ succ γ} ‖x = β̌‖`, establishing
     `vbOrdinal_isClassJoin_check` and `vbOrdinal_isBooleanJoin_set`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Membership Acyclicity and `IsOrdinal.dfn` Evaluation Helpers in `V^B` -/

private def VBMemSelfZeroLevel (B j m c z α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α → vbMemVal B j m c z x x = z

private instance VBMemSelfZeroLevel.definable (B j m c z : V) :
    ℒₛₑₜ-predicate[V] (VBMemSelfZeroLevel B j m c z) := by
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbMemVal.definable B j m c z
  unfold VBMemSelfZeroLevel
  definability

/-- Irreflexivity of Boolean membership in `V^B`: `‖x ∈ x‖ = z`. -/
theorem vbMemVal_self_eq_zero {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) : vbMemVal B j m c z x x = z := by
  have hB := hComp.1
  have hOrd : ∀ α : Ordinal V, VBMemSelfZeroLevel B j m c z α.val := by
    apply transfinite_induction (P := VBMemSelfZeroLevel B j m c z)
      (VBMemSelfZeroLevel.definable B j m c z)
    intro α ih x hx hRank
    have hJoin := vbMemVal_isFamilyJoin hComp hx hx
    apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
    apply hJoin.2.2 z hB.zero_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
    have hlt : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
    have hZeroT : vbMemVal B j m c z t t = z :=
      ih (IsOrdinal.toOrdinal (vbRank B t)) (Ordinal.lt_def.mpr (by simpa using hlt)) t htV rfl
    have hExt := vbEqVal_mem hComp hx htV
    have hxtB := vbVal_mem_carrier hx ht
    have hMtx := vbMemVal_mem hComp htV hx
    have hStep1 : ⟨m ‘ ⟨vbEqVal B j m c z x t, x ‘ t⟩ₖ,
        m ‘ ⟨vbMemVal B j m c z t x, vbEqVal B j m c z x t⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      rw [hB.meet_comm hMtx hExt]
      exact hB.meet_mono hExt hExt hxtB hMtx (hB.order_refl hExt) (vbMemVal_ge_val hComp hx ht)
    have hStep2 := vbMemVal_congr_right hComp hx htV htV
    rw [hZeroT] at hStep2
    dsimp only
    exact hB.order_trans (hB.meet_mem hExt hxtB) (hB.meet_mem hMtx hExt) hB.zero_mem hStep1 hStep2
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOrd (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl

private def VBMemAsymmLevel (B j m c z α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α →
    ∀ y : V, InBooleanUniverse B y →
      m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y x⟩ₖ = z

private instance VBMemAsymmLevel.definable (B j m c z : V) :
    ℒₛₑₜ-predicate[V] (VBMemAsymmLevel B j m c z) := by
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbMemVal.definable B j m c z
  unfold VBMemAsymmLevel
  definability

/-- Asymmetry of Boolean membership in `V^B` (no 2-cycles): `‖x ∈ y‖ ∧ ‖y ∈ x‖ = z`. -/
theorem vbMemVal_asymm {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y x⟩ₖ = z := by
  have hB := hComp.1
  have hOrd : ∀ α : Ordinal V, VBMemAsymmLevel B j m c z α.val := by
    apply transfinite_induction (P := VBMemAsymmLevel B j m c z)
      (VBMemAsymmLevel.definable B j m c z)
    intro α ih x hx hRank y hy
    have hMxy := vbMemVal_mem hComp hx hy
    have hMyx := vbMemVal_mem hComp hy hx
    apply hB.order_antisymm (hB.meet_mem hMxy hMyx) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hMxy hMyx))
    rw [hB.meet_comm hMxy hMyx]
    apply meet_vbMemVal_le_of_domain hComp hy hx hMxy hB.zero_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
    have hlt : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
    have hZeroT : m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x t⟩ₖ = z :=
      ih (IsOrdinal.toOrdinal (vbRank B t)) (Ordinal.lt_def.mpr (by simpa using hlt)) t htV rfl x hx
    have hEyt := vbEqVal_mem hComp hy htV
    have hxtB := vbVal_mem_carrier hx ht
    have hMtx := vbMemVal_mem hComp htV hx
    have hMxt := vbMemVal_mem hComp hx htV
    have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y t, x ‘ t⟩ₖ, vbMemVal B j m c z x y⟩ₖ,
        m ‘ ⟨vbMemVal B j m c z t x, m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z y t⟩ₖ⟩ₖ⟩ₖ ∈
        booleanOrder B m c z := by
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y t, x ‘ t⟩ₖ, vbMemVal B j m c z x y⟩ₖ =
          m ‘ ⟨x ‘ t, m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z y t⟩ₖ⟩ₖ := by
        rw [hB.meet_comm hEyt hxtB, hB.meet_assoc hxtB hEyt hMxy, hB.meet_comm hEyt hMxy]
      rw [hRearr]
      exact hB.meet_mono hxtB hMtx (hB.meet_mem hMxy hEyt) (hB.meet_mem hMxy hEyt)
        (vbMemVal_ge_val hComp hx ht) (hB.order_refl (hB.meet_mem hMxy hEyt))
    have hStep2 : ⟨m ‘ ⟨vbMemVal B j m c z t x,
          m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z y t⟩ₖ⟩ₖ,
        m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x t⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hB.meet_mono hMtx hMtx (hB.meet_mem hMxy hEyt) hMxt (hB.order_refl hMtx)
        (vbMemVal_congr_right hComp hy hx htV)
    rw [hZeroT] at hStep2
    exact hB.order_trans (hB.meet_mem (hB.meet_mem hEyt hxtB) hMxy)
      (hB.meet_mem hMtx (hB.meet_mem hMxy hEyt)) hB.zero_mem hStep1 hStep2
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOrd (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl y hy

private def VBMemAsymm3Level (B j m c z α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α →
    ∀ y w : V, InBooleanUniverse B y → InBooleanUniverse B w →
      m ‘ ⟨m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y w⟩ₖ,
           vbMemVal B j m c z w x⟩ₖ = z

private instance VBMemAsymm3Level.definable (B j m c z : V) :
    ℒₛₑₜ-predicate[V] (VBMemAsymm3Level B j m c z) := by
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbMemVal.definable B j m c z
  unfold VBMemAsymm3Level
  definability

/-- No 3-cycles for Boolean membership in `V^B`: `‖x ∈ y‖ ∧ ‖y ∈ w‖ ∧ ‖w ∈ x‖ = z`. -/
theorem vbMemVal_asymm₃ {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    m ‘ ⟨m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y w⟩ₖ,
         vbMemVal B j m c z w x⟩ₖ = z := by
  have hB := hComp.1
  have hOrd : ∀ α : Ordinal V, VBMemAsymm3Level B j m c z α.val := by
    apply transfinite_induction (P := VBMemAsymm3Level B j m c z)
      (VBMemAsymm3Level.definable B j m c z)
    intro α ih x hx hRank y w hy hw
    have hMxy := vbMemVal_mem hComp hx hy
    have hMyw := vbMemVal_mem hComp hy hw
    have hMwx := vbMemVal_mem hComp hw hx
    have hProdB := hB.meet_mem hMxy hMyw
    apply hB.order_antisymm (hB.meet_mem hProdB hMwx) hB.zero_mem _
      (hB.zero_le (hB.meet_mem hProdB hMwx))
    rw [hB.meet_comm hProdB hMwx]
    apply meet_vbMemVal_le_of_domain hComp hw hx hProdB hB.zero_mem
    intro t ht
    have htV := inBooleanUniverse_of_mem_domain hx ht
    have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
    have hlt : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
    have hZeroT : m ‘ ⟨m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x y⟩ₖ,
        vbMemVal B j m c z y t⟩ₖ = z :=
      ih (IsOrdinal.toOrdinal (vbRank B t)) (Ordinal.lt_def.mpr (by simpa using hlt))
        t htV rfl x y hx hy
    have hEwt := vbEqVal_mem hComp hw htV
    have hxtB := vbVal_mem_carrier hx ht
    have hMtx := vbMemVal_mem hComp htV hx
    have hMyt := vbMemVal_mem hComp hy htV
    have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
          m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y w⟩ₖ⟩ₖ,
        m ‘ ⟨m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x y⟩ₖ,
             m ‘ ⟨vbMemVal B j m c z y w, vbEqVal B j m c z w t⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w t, x ‘ t⟩ₖ,
            m ‘ ⟨vbMemVal B j m c z x y, vbMemVal B j m c z y w⟩ₖ⟩ₖ =
          m ‘ ⟨m ‘ ⟨x ‘ t, vbMemVal B j m c z x y⟩ₖ,
               m ‘ ⟨vbMemVal B j m c z y w, vbEqVal B j m c z w t⟩ₖ⟩ₖ := by
        rw [hB.meet_comm hEwt hxtB, hB.meet_assoc hxtB hEwt hProdB,
          hB.meet_comm hEwt hProdB, hB.meet_assoc hMxy hMyw hEwt,
          ← hB.meet_assoc hxtB hMxy (hB.meet_mem hMyw hEwt)]
      rw [hRearr]
      exact hB.meet_mono (hB.meet_mem hxtB hMxy) (hB.meet_mem hMtx hMxy)
        (hB.meet_mem hMyw hEwt) (hB.meet_mem hMyw hEwt)
        (hB.meet_mono hxtB hMtx hMxy hMxy (vbMemVal_ge_val hComp hx ht) (hB.order_refl hMxy))
        (hB.order_refl (hB.meet_mem hMyw hEwt))
    have hStep2 : ⟨m ‘ ⟨m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x y⟩ₖ,
          m ‘ ⟨vbMemVal B j m c z y w, vbEqVal B j m c z w t⟩ₖ⟩ₖ,
        m ‘ ⟨m ‘ ⟨vbMemVal B j m c z t x, vbMemVal B j m c z x y⟩ₖ,
          vbMemVal B j m c z y t⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
      hB.meet_mono (hB.meet_mem hMtx hMxy) (hB.meet_mem hMtx hMxy) (hB.meet_mem hMyw hEwt) hMyt
        (hB.order_refl (hB.meet_mem hMtx hMxy)) (vbMemVal_congr_right hComp hw hy htV)
    rw [hZeroT] at hStep2
    exact hB.order_trans (hB.meet_mem (hB.meet_mem hEwt hxtB) hProdB)
      (hB.meet_mem (hB.meet_mem hMtx hMxy) (hB.meet_mem hMyw hEwt)) hB.zero_mem hStep1 hStep2
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOrd (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl y w hy hw

/-! ### Syntactic Unfolding Helpers for `IsTransitive.dfn` and `IsOrdinal.dfn` in `V^B` -/

private theorem vbTransitive_le_mem {B j m c z o x u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    ⟨m ‘ ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn,
               vbMemVal B j m c z u x⟩ₖ,
          vbMemVal B j m c z v u⟩ₖ,
     vbMemVal B j m c z v x⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hTransB := vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn
  have hMux := vbMemVal_mem hComp hu hx
  have hMvu := vbMemVal_mem hComp hv hu
  have hMvx := vbMemVal_mem hComp hv hx
  have hInst1 := vbFormulaVal_all_le_inst hComp hx1 hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
        Semiformula.rel Language.Set.Rel.mem ![#0, #2]))) hu
  have hSubValB := vbFormulaVal_mem hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      Semiformula.rel Language.Set.Rel.mem ![#0, #2]))
  have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn,
      vbMemVal B j m c z u x⟩ₖ,
      vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, #2]))⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hTransB hMux hSubValB).mpr
    exact hInst1
  have hInst2 := vbFormulaVal_all_le_inst hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      Semiformula.rel Language.Set.Rel.mem ![#0, #2]) hv
  have hStep2 : ⟨m ‘ ⟨vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, #2])),
      vbMemVal B j m c z v u⟩ₖ, vbMemVal B j m c z v x⟩ₖ ∈ booleanOrder B m c z :=
    (hB.meet_le_iff_le_compl_join_right hSubValB hMvu hMvx).mpr hInst2
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hTransB hMux) hMvu)
    (hB.meet_mem hSubValB hMvu) hMvx
    (hB.meet_mono (hB.meet_mem hTransB hMux) hSubValB hMvu hMvu hStep1 (hB.order_refl hMvu)) hStep2

private theorem le_vbTransitive {B j m c z o x d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hd : d ∈ B)
    (hAll : ∀ u, InBooleanUniverse B u → ∀ v, InBooleanUniverse B v →
      ⟨m ‘ ⟨m ‘ ⟨d, vbMemVal B j m c z u x⟩ₖ, vbMemVal B j m c z v u⟩ₖ,
       vbMemVal B j m c z v x⟩ₖ ∈ booleanOrder B m c z) :
    ⟨d, vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hMeet1 := vbFormulaVal_all_isClassMeet hComp hx1 hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
        Semiformula.rel Language.Set.Rel.mem ![#0, #2])))
  apply hMeet1.2.2 d hd
  intro u hu
  have hMux := vbMemVal_mem hComp hu hx
  have hMeet2 := vbFormulaVal_all_isClassMeet hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      Semiformula.rel Language.Set.Rel.mem ![#0, #2])
  dsimp only
  apply (hB.meet_le_iff_le_compl_join_right hd hMux hMeet2.1).mp
  apply hMeet2.2.2 _ (hB.meet_mem hd hMux)
  intro v hv
  have hMvu := vbMemVal_mem hComp hv hu
  have hMvx := vbMemVal_mem hComp hv hx
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right (hB.meet_mem hd hMux) hMvu hMvx).mp (hAll u hu v hv)

private theorem vbOrdinal_le_transitive {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
     vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn⟩ₖ ∈ booleanOrder B m c z := by
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  exact hComp.1.meet_le_left
    (vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn)
    (vbFormulaVal_mem hComp hx1 hε
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
        (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
          (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
            (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
              Semiformula.rel Language.Set.Rel.mem ![#0, #1])))))))

private theorem vbOrdinal_le_trichotomy {B j m c z o x u v : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hu : InBooleanUniverse B u) (hv : InBooleanUniverse B v) :
    ⟨m ‘ ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
               vbMemVal B j m c z u x⟩ₖ,
          vbMemVal B j m c z v x⟩ₖ,
     j ‘ ⟨vbMemVal B j m c z u v,
          j ‘ ⟨vbEqVal B j m c z u v, vbMemVal B j m c z v u⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  let triPart : Semisentence ℒₛₑₜ 1 :=
    ∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
        (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
          (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
            Semiformula.rel Language.Set.Rel.mem ![#0, #1])))))
  have hOrdB := vbFormulaVal_mem hComp hx1 hε IsOrdinal.dfn
  have hTriB := vbFormulaVal_mem hComp hx1 hε triPart
  have hMux := vbMemVal_mem hComp hu hx
  have hMvx := vbMemVal_mem hComp hv hx
  have hMuv := vbMemVal_mem hComp hu hv
  have hEuv := vbEqVal_mem hComp hu hv
  have hMvu := vbMemVal_mem hComp hv hu
  have hOrdLeTri : ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
      vbFormulaVal B j m c z o ![x] Empty.elim triPart⟩ₖ ∈ booleanOrder B m c z :=
    hB.meet_le_right (vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn) hTriB
  have hInst1 := vbFormulaVal_all_le_inst hComp hx1 hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
        (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
          (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
            Semiformula.rel Language.Set.Rel.mem ![#0, #1]))))) hu
  have hInnerB := vbFormulaVal_mem hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, #1]))))
  have hStep1 : ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
        vbMemVal B j m c z u x⟩ₖ,
      vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
          (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
            (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
              Semiformula.rel Language.Set.Rel.mem ![#0, #1]))))⟩ₖ ∈ booleanOrder B m c z := by
    apply (hB.meet_le_iff_le_compl_join_right hOrdB hMux hInnerB).mpr
    exact hB.order_trans hOrdB hTriB (hB.join_mem (hB.compl_mem hMux) hInnerB) hOrdLeTri hInst1
  have hInst2 := vbFormulaVal_all_le_inst hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, #1]))) hv
  have hStep2 : ⟨m ‘ ⟨vbFormulaVal B j m c z o (u :> ![x]) Empty.elim
        (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
          (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
            (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
              Semiformula.rel Language.Set.Rel.mem ![#0, #1])))),
        vbMemVal B j m c z v x⟩ₖ,
      j ‘ ⟨vbMemVal B j m c z u v,
           j ‘ ⟨vbEqVal B j m c z u v, vbMemVal B j m c z v u⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
    (hB.meet_le_iff_le_compl_join_right hInnerB hMvx
      (hB.join_mem hMuv (hB.join_mem hEuv hMvu))).mpr hInst2
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hOrdB hMux) hMvx)
    (hB.meet_mem hInnerB hMvx) (hB.join_mem hMuv (hB.join_mem hEuv hMvu))
    (hB.meet_mono (hB.meet_mem hOrdB hMux) hInnerB hMvx hMvx hStep1 (hB.order_refl hMvx)) hStep2

private theorem le_vbOrdinal {B j m c z o x d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hd : d ∈ B)
    (hTrans : ⟨d, vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn⟩ₖ ∈
      booleanOrder B m c z)
    (hTri : ∀ u, InBooleanUniverse B u → ∀ v, InBooleanUniverse B v →
      ⟨m ‘ ⟨m ‘ ⟨d, vbMemVal B j m c z u x⟩ₖ, vbMemVal B j m c z v x⟩ₖ,
       j ‘ ⟨vbMemVal B j m c z u v,
            j ‘ ⟨vbEqVal B j m c z u v, vbMemVal B j m c z v u⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z) :
    ⟨d, vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hMeet1 := vbFormulaVal_all_isClassMeet hComp hx1 hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      (∀¹ (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
        (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
          (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
            Semiformula.rel Language.Set.Rel.mem ![#0, #1])))))
  apply hB.le_meet (vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn) hMeet1.1 hd hTrans
  apply hMeet1.2.2 d hd
  intro u hu
  have hMux := vbMemVal_mem hComp hu hx
  have hMeet2 := vbFormulaVal_all_isClassMeet hComp (e := u :> ![x]) (fun i ↦ Fin.cases hu hx1 i) hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #2] ⋎
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋎
        (Semiformula.rel Language.Set.Rel.eq ![#1, #0] ⋎
          Semiformula.rel Language.Set.Rel.mem ![#0, #1])))
  dsimp only
  apply (hB.meet_le_iff_le_compl_join_right hd hMux hMeet2.1).mp
  apply hMeet2.2.2 _ (hB.meet_mem hd hMux)
  intro v hv
  have hMvx := vbMemVal_mem hComp hv hx
  have hMuv := vbMemVal_mem hComp hu hv
  have hEuv := vbEqVal_mem hComp hu hv
  have hMvu := vbMemVal_mem hComp hv hu
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right (hB.meet_mem hd hMux) hMvx
    (hB.join_mem hMuv (hB.join_mem hEuv hMvu))).mp (hTri u hu v hv)

private theorem meet_le_right_of_join_zero {B j m c z o d a b : V}
    (hB : IsBooleanAlgebraOn B j m c z o) (hd : d ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (hLe : ⟨d, j ‘ ⟨a, b⟩ₖ⟩ₖ ∈ booleanOrder B m c z)
    (hDisj : m ‘ ⟨d, a⟩ₖ = z) :
    ⟨d, b⟩ₖ ∈ booleanOrder B m c z := by
  have h1 := hB.meet_mono hd hd hd (hB.join_mem ha hb) (hB.order_refl hd) hLe
  rw [hB.meet_self hd, hB.meet_distrib hd ha hb, hDisj,
    hB.join_comm hB.zero_mem (hB.meet_mem hd hb), hB.join_zero (hB.meet_mem hd hb)] at h1
  exact hB.order_trans hd (hB.meet_mem hd hb) hb h1 (hB.meet_le_right hd hb)

/-- Hereditariness of `IsOrdinal.dfn` in `V^B`:
`⟦IsOrdinal.dfn(x)⟧^{V^B} ∧ ‖t ∈ x‖ ≤_B ⟦IsOrdinal.dfn(t)⟧^{V^B}`. -/
theorem vbOrdinal_of_mem {B j m c z o x t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (ht : InBooleanUniverse B t) :
    ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn, vbMemVal B j m c z t x⟩ₖ,
     vbFormulaVal B j m c z o ![t] Empty.elim IsOrdinal.dfn⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hOrdB := vbFormulaVal_mem hComp hx1 hε IsOrdinal.dfn
  have hTransB := vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn
  have hMtx := vbMemVal_mem hComp ht hx
  let a := m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn, vbMemVal B j m c z t x⟩ₖ
  have haB : a ∈ B := hB.meet_mem hOrdB hMtx
  have haLeOrd : ⟨a, vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn⟩ₖ ∈
      booleanOrder B m c z := hB.meet_le_left hOrdB hMtx
  have haLeMtx : ⟨a, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z := hB.meet_le_right hOrdB hMtx
  have haLeTrans : ⟨a, vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn⟩ₖ ∈
      booleanOrder B m c z :=
    hB.order_trans haB hOrdB hTransB haLeOrd (vbOrdinal_le_transitive hComp hx)
  -- Helper: `a ∧ ‖w ∈ t‖ ≤_B ‖w ∈ x‖` for any `w ∈ V^B`.
  have hMemInX {w : V} (hw : InBooleanUniverse B w) :
      ⟨m ‘ ⟨a, vbMemVal B j m c z w t⟩ₖ, vbMemVal B j m c z w x⟩ₖ ∈ booleanOrder B m c z := by
    have hMwt := vbMemVal_mem hComp hw ht
    have h1 := hB.le_meet hTransB hMtx haB haLeTrans haLeMtx
    have h2 := hB.meet_mono haB (hB.meet_mem hTransB hMtx) hMwt hMwt h1 (hB.order_refl hMwt)
    exact hB.order_trans (hB.meet_mem haB hMwt) (hB.meet_mem (hB.meet_mem hTransB hMtx) hMwt)
      (vbMemVal_mem hComp hw hx) h2 (vbTransitive_le_mem hComp hx ht hw)
  apply le_vbOrdinal hComp ht haB
  · -- Transitivity of `t`:
    apply le_vbTransitive hComp ht haB
    intro u hu v hv
    have hMut := vbMemVal_mem hComp hu ht
    have hMvu := vbMemVal_mem hComp hv hu
    have hMux := vbMemVal_mem hComp hu hx
    have hMvx := vbMemVal_mem hComp hv hx
    have hMtv := vbMemVal_mem hComp ht hv
    have hEtv := vbEqVal_mem hComp ht hv
    have hMvt := vbMemVal_mem hComp hv ht
    have hMtu := vbMemVal_mem hComp ht hu
    let d := m ‘ ⟨m ‘ ⟨a, vbMemVal B j m c z u t⟩ₖ, vbMemVal B j m c z v u⟩ₖ
    have hdB : d ∈ B := hB.meet_mem (hB.meet_mem haB hMut) hMvu
    have hdLeA : ⟨d, a⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.meet_mem haB hMut) haB
        (hB.meet_le_left (hB.meet_mem haB hMut) hMvu) (hB.meet_le_left haB hMut)
    have hdLeMut : ⟨d, vbMemVal B j m c z u t⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.meet_mem haB hMut) hMut
        (hB.meet_le_left (hB.meet_mem haB hMut) hMvu) (hB.meet_le_right haB hMut)
    have hdLeMvu : ⟨d, vbMemVal B j m c z v u⟩ₖ ∈ booleanOrder B m c z :=
      hB.meet_le_right (hB.meet_mem haB hMut) hMvu
    have hdLeMux : ⟨d, vbMemVal B j m c z u x⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.meet_mem haB hMut) hMux
        (hB.meet_le_left (hB.meet_mem haB hMut) hMvu) (hMemInX hu)
    have hdLeMvx : ⟨d, vbMemVal B j m c z v x⟩ₖ ∈ booleanOrder B m c z := by
      have h1 := hB.le_meet hTransB hMux hdB
        (hB.order_trans hdB haB hTransB hdLeA haLeTrans) hdLeMux
      have h2 := hB.le_meet (hB.meet_mem hTransB hMux) hMvu hdB h1 hdLeMvu
      exact hB.order_trans hdB (hB.meet_mem (hB.meet_mem hTransB hMux) hMvu) hMvx h2
        (vbTransitive_le_mem hComp hx hu hv)
    have hdLeTri : ⟨d, j ‘ ⟨vbMemVal B j m c z t v,
        j ‘ ⟨vbEqVal B j m c z t v, vbMemVal B j m c z v t⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
      have h1 := hB.le_meet hOrdB hMtx hdB
        (hB.order_trans hdB haB hOrdB hdLeA haLeOrd)
        (hB.order_trans hdB haB hMtx hdLeA haLeMtx)
      have h2 := hB.le_meet (hB.meet_mem hOrdB hMtx) hMvx hdB h1 hdLeMvx
      exact hB.order_trans hdB (hB.meet_mem (hB.meet_mem hOrdB hMtx) hMvx)
        (hB.join_mem hMtv (hB.join_mem hEtv hMvt)) h2 (vbOrdinal_le_trichotomy hComp hx ht hv)
    -- Eliminate `‖t ∈ v‖` via `vbMemVal_asymm₃`.
    have hDisj1 : m ‘ ⟨d, vbMemVal B j m c z t v⟩ₖ = z := by
      apply hB.order_antisymm (hB.meet_mem hdB hMtv) hB.zero_mem _
        (hB.zero_le (hB.meet_mem hdB hMtv))
      have h1 := hB.le_meet hMtv hMvu (hB.meet_mem hdB hMtv) (hB.meet_le_right hdB hMtv)
        (hB.order_trans (hB.meet_mem hdB hMtv) hdB hMvu (hB.meet_le_left hdB hMtv) hdLeMvu)
      have h2 := hB.le_meet (hB.meet_mem hMtv hMvu) hMut (hB.meet_mem hdB hMtv) h1
        (hB.order_trans (hB.meet_mem hdB hMtv) hdB hMut (hB.meet_le_left hdB hMtv) hdLeMut)
      rw [vbMemVal_asymm₃ hComp ht hv hu] at h2
      exact h2
    have hdLe23 := meet_le_right_of_join_zero hB hdB hMtv (hB.join_mem hEtv hMvt) hdLeTri hDisj1
    -- Eliminate `‖t = v‖` via `vbMemVal_congr_left` + `vbMemVal_asymm`.
    have hDisj2 : m ‘ ⟨d, vbEqVal B j m c z t v⟩ₖ = z := by
      apply hB.order_antisymm (hB.meet_mem hdB hEtv) hB.zero_mem _
        (hB.zero_le (hB.meet_mem hdB hEtv))
      have hToMtu : ⟨m ‘ ⟨d, vbEqVal B j m c z t v⟩ₖ, vbMemVal B j m c z t u⟩ₖ ∈
          booleanOrder B m c z := by
        have h1 := hB.le_meet hMvu (vbEqVal_mem hComp hv ht) (hB.meet_mem hdB hEtv)
          (hB.order_trans (hB.meet_mem hdB hEtv) hdB hMvu (hB.meet_le_left hdB hEtv) hdLeMvu)
          (by rw [vbEqVal_symm hComp hv ht]; exact hB.meet_le_right hdB hEtv)
        exact hB.order_trans (hB.meet_mem hdB hEtv)
          (hB.meet_mem hMvu (vbEqVal_mem hComp hv ht)) hMtu h1
          (vbMemVal_congr_left hComp hv hu ht)
      have hPair := hB.le_meet hMtu hMut (hB.meet_mem hdB hEtv) hToMtu
        (hB.order_trans (hB.meet_mem hdB hEtv) hdB hMut (hB.meet_le_left hdB hEtv) hdLeMut)
      rw [vbMemVal_asymm hComp ht hu] at hPair
      exact hPair
    exact meet_le_right_of_join_zero hB hdB hEtv hMvt hdLe23 hDisj2
  · -- Trichotomy on `t`:
    intro u hu v hv
    have hMut := vbMemVal_mem hComp hu ht
    have hMvt := vbMemVal_mem hComp hv ht
    have hMux := vbMemVal_mem hComp hu hx
    have hMvx := vbMemVal_mem hComp hv hx
    have hMuv := vbMemVal_mem hComp hu hv
    have hEuv := vbEqVal_mem hComp hu hv
    have hMvu := vbMemVal_mem hComp hv hu
    let d := m ‘ ⟨m ‘ ⟨a, vbMemVal B j m c z u t⟩ₖ, vbMemVal B j m c z v t⟩ₖ
    have hdB : d ∈ B := hB.meet_mem (hB.meet_mem haB hMut) hMvt
    have hdLeA : ⟨d, a⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.meet_mem haB hMut) haB
        (hB.meet_le_left (hB.meet_mem haB hMut) hMvt) (hB.meet_le_left haB hMut)
    have hdLeMux : ⟨d, vbMemVal B j m c z u x⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.meet_mem haB hMut) hMux
        (hB.meet_le_left (hB.meet_mem haB hMut) hMvt) (hMemInX hu)
    have hdLeMvx : ⟨d, vbMemVal B j m c z v x⟩ₖ ∈ booleanOrder B m c z := by
      have h1 := hB.le_meet haB hMvt hdB hdLeA (hB.meet_le_right (hB.meet_mem haB hMut) hMvt)
      exact hB.order_trans hdB (hB.meet_mem haB hMvt) hMvx h1 (hMemInX hv)
    have h1 := hB.le_meet hOrdB hMux hdB
      (hB.order_trans hdB haB hOrdB hdLeA haLeOrd) hdLeMux
    have h2 := hB.le_meet (hB.meet_mem hOrdB hMux) hMvx hdB h1 hdLeMvx
    exact hB.order_trans hdB (hB.meet_mem (hB.meet_mem hOrdB hMux) hMvx)
      (hB.join_mem hMuv (hB.join_mem hEuv hMvu)) h2 (vbOrdinal_le_trichotomy hComp hx hu hv)

/-! ### Part 2: Membership in Check Names and Lower Bound for `IsOrdinal.dfn` -/

/-- For any `x ∈ V^B` and any ground-model set `α`, `‖x ∈ α̌‖` is the least upper bound over
`β ∈ α` of `‖x = β̌‖`. -/
theorem vbMemVal_check_isFamilyJoin {B j m c z o x α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    IsBooleanFamilyJoin B m c z α (fun β ↦ vbEqVal B j m c z x (vbCheck o β))
      (vbMemVal B j m c z x (vbCheck o α)) := by
  have hB := hComp.1
  have hαV := vbCheck_inBooleanUniverse hB α
  have hJoin := vbMemVal_isFamilyJoin hComp hx hαV
  refine ⟨hJoin.1, ?_, ?_⟩
  · intro β hβα
    have hDom : vbCheck o β ∈ domain (vbCheck o α) := mem_domain_vbCheck_iff.mpr ⟨β, hβα, rfl⟩
    have hInst := hJoin.2.1 (vbCheck o β) hDom
    dsimp only at hInst
    rw [vbCheck_apply hDom, hB.meet_one (vbEqVal_mem hComp hx (vbCheck_inBooleanUniverse hB β))]
      at hInst
    exact hInst
  · intro d hd hUb
    apply hJoin.2.2 d hd
    intro t ht
    obtain ⟨β, hβα, rfl⟩ := mem_domain_vbCheck_iff.mp ht
    dsimp only
    rw [vbCheck_apply ht, hB.meet_one (vbEqVal_mem hComp hx (vbCheck_inBooleanUniverse hB β))]
    exact hUb β hβα

/-- For any `x ∈ V^B` and any ordinal `α`, `‖x = α̌‖ ≤_B ⟦IsOrdinal.dfn(x)⟧^{V^B}`. -/
theorem vbEqVal_check_le_vbOrdinal {B j m c z o x α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hα : IsOrdinal α) :
    ⟨vbEqVal B j m c z x (vbCheck o α),
     vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hαV := vbCheck_inBooleanUniverse hB α
  have hEvalα : Semiformula.Eval (M := V) ![α] Empty.elim IsOrdinal.dfn :=
    (IsOrdinal.defined.eval_iff (M := V) ![α]).mpr hα
  have hCheckOne : vbFormulaVal B j m c z o ![vbCheck o α] Empty.elim IsOrdinal.dfn = o := by
    have h1 := (isOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
      ![α] Empty.elim).mp hEvalα
    have hCompEq : (vbCheck o ∘ ![α]) = ![vbCheck o α] := by
      funext i; fin_cases i; rfl
    have hEmpEq : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := by
      funext a; exact Empty.elim a
    rwa [hCompEq, hEmpEq] at h1
  have hCongr := vbFormulaVal_congr_head hComp (e := ![]) (ε := Empty.elim)
    (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) hαV hx IsOrdinal.dfn
  have hCons1 : (vbCheck o α :> (![] : Fin 0 → V)) = ![vbCheck o α] := by
    funext i; fin_cases i; rfl
  have hCons2 : (x :> (![] : Fin 0 → V)) = ![x] := by
    funext i; fin_cases i; rfl
  rw [hCons1, hCons2, hCheckOne, hB.meet_one (vbEqVal_mem hComp hαV hx),
    vbEqVal_symm hComp hαV hx] at hCongr
  exact hCongr

/-- For any ordinal `α` and `x ∈ V^B`, `⟦IsOrdinal.dfn(x)⟧ ∧ ‖x ∈ α̌‖ ≤_B ⋁_{β ∈ α} ‖x = β̌‖`
(here realized by `‖x ∈ α̌‖`, which is itself the family join of `{‖x = β̌‖ | β ∈ α}`). -/
theorem vbOrdinal_and_mem_check_le_familyJoin {B j m c z o x α d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hd : d ∈ B)
    (hUb : ∀ β ∈ α, ⟨vbEqVal B j m c z x (vbCheck o β), d⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
          vbMemVal B j m c z x (vbCheck o α)⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hOrdB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) IsOrdinal.dfn
  have hMxα := vbMemVal_mem hComp hx (vbCheck_inBooleanUniverse hB α)
  have hLe : ⟨vbMemVal B j m c z x (vbCheck o α), d⟩ₖ ∈ booleanOrder B m c z :=
    (vbMemVal_check_isFamilyJoin hComp hx).2.2 d hd hUb
  exact hB.order_trans (hB.meet_mem hOrdB hMxα) hMxα hd (hB.meet_le_right hOrdB hMxα) hLe

/-! ### Part 3: Ordinal Trichotomy Against Check Names by Double Transfinite Induction -/

private def VBOrdTriInner (B j m c z o O : V) (R : V → V → Prop) (x γ : V) : Prop :=
  ∀ a : V, R a x →
    ⟨a, j ‘ ⟨vbMemVal B j m c z x (vbCheck o γ),
             j ‘ ⟨vbEqVal B j m c z x (vbCheck o γ),
                  vbMemVal B j m c z (vbCheck o γ) x⟩ₖ⟩ₖ⟩ₖ ∈ O

private theorem VBOrdTriInner.definable (B j m c z o O : V) {R : V → V → Prop}
    (hR : ℒₛₑₜ-relation[V] R) (x : V) :
    ℒₛₑₜ-predicate[V] (VBOrdTriInner B j m c z o O R x) := by
  let := hR
  let := vbCheck.definable o
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  unfold VBOrdTriInner
  definability

private def VBOrdTriOuter (B j m c z o O : V) (R : V → V → Prop) (α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α →
    ∀ γ : V, IsOrdinal γ → VBOrdTriInner B j m c z o O R x γ

private theorem VBOrdTriOuter.definable (B j m c z o O : V) {R : V → V → Prop}
    (hR : ℒₛₑₜ-relation[V] R) :
    ℒₛₑₜ-predicate[V] (VBOrdTriOuter B j m c z o O R) := by
  let := hR
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbCheck.definable o
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  unfold VBOrdTriOuter VBOrdTriInner
  definability

/-- **Ordinal trichotomy against ground-model ordinals in `V^B`** (pure `ZF`):
for every `x ∈ V^B` and every ordinal `γ`,
`⟦IsOrdinal.dfn(x)⟧^{V^B} ≤_B ‖x ∈ γ̌‖ ∨ ‖x = γ̌‖ ∨ ‖γ̌ ∈ x‖`. -/
theorem vbOrdinal_le_trichotomy_check {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x : V, InBooleanUniverse B x → ∀ γ : V, IsOrdinal γ →
      ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
       j ‘ ⟨vbMemVal B j m c z x (vbCheck o γ),
            j ‘ ⟨vbEqVal B j m c z x (vbCheck o γ),
                 vbMemVal B j m c z (vbCheck o γ) x⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  obtain ⟨_, Rord, hDefOrd, hSpecOrd⟩ :=
    vbFormulaVal_mem_and_definable hComp Empty.elim hε IsOrdinal.dfn
  let R : V → V → Prop := fun a x ↦ Rord ![a, x]
  have hRdef : ℒₛₑₜ-relation[V] R := by
    apply hDefOrd.of_iff
    intro v
    change Rord ![v 0, v 1] ↔ Rord v
    apply iff_of_eq
    congr 1
    funext i
    fin_cases i <;> rfl
  have hRspec (x : V) (hx : InBooleanUniverse B x) (a : V) :
      R a x ↔ a = vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn := by
    have hCons : (a :> ![x]) = ![a, x] := by funext i; fin_cases i <;> rfl
    have h1 := hSpecOrd ![x] (fun i ↦ by fin_cases i; exact hx) a
    rwa [hCons] at h1
  have hOuter : ∀ α : Ordinal V, VBOrdTriOuter B j m c z o (booleanOrder B m c z) R α.val := by
    apply transfinite_induction (P := VBOrdTriOuter B j m c z o (booleanOrder B m c z) R)
      (VBOrdTriOuter.definable B j m c z o (booleanOrder B m c z) hRdef)
    intro α ihX x hx hRank
    have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
      fin_cases i; exact hx
    have hOrdX := vbFormulaVal_mem hComp hx1 hε IsOrdinal.dfn
    have hTransX := vbFormulaVal_mem hComp hx1 hε IsTransitive.dfn
    have hInner : ∀ γ : Ordinal V, VBOrdTriInner B j m c z o (booleanOrder B m c z) R x γ.val := by
      apply transfinite_induction (P := VBOrdTriInner B j m c z o (booleanOrder B m c z) R x)
        (VBOrdTriInner.definable B j m c z o (booleanOrder B m c z) hRdef x)
      intro γ ihγ a hRax
      rw [(hRspec x hx a).mp hRax]
      have hγV := vbCheck_inBooleanUniverse hB γ.val
      have hMxγ := vbMemVal_mem hComp hx hγV
      have hExγ := vbEqVal_mem hComp hx hγV
      have hMγx := vbMemVal_mem hComp hγV hx
      -- Reduce to `d := ⟦IsOrdinal(x)⟧ ∧ c(‖x ∈ γ̌‖) ∧ c(‖γ̌ ∈ x‖) ≤_B ‖x = γ̌‖`.
      let d := m ‘ ⟨m ‘ ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
                         c ‘ (vbMemVal B j m c z x (vbCheck o γ.val))⟩ₖ,
                    c ‘ (vbMemVal B j m c z (vbCheck o γ.val) x)⟩ₖ
      have hdB : d ∈ B :=
        hB.meet_mem (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMγx)
      have hdLeOrd : ⟨d, vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn⟩ₖ ∈
          booleanOrder B m c z :=
        hB.order_trans hdB (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) hOrdX
          (hB.meet_le_left (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMγx))
          (hB.meet_le_left hOrdX (hB.compl_mem hMxγ))
      have hdLeCMxγ : ⟨d, c ‘ (vbMemVal B j m c z x (vbCheck o γ.val))⟩ₖ ∈
          booleanOrder B m c z :=
        hB.order_trans hdB (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMxγ)
          (hB.meet_le_left (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMγx))
          (hB.meet_le_right hOrdX (hB.compl_mem hMxγ))
      have hdLeCMγx : ⟨d, c ‘ (vbMemVal B j m c z (vbCheck o γ.val) x)⟩ₖ ∈
          booleanOrder B m c z :=
        hB.meet_le_right (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMγx)
      have hdLeEq : ⟨d, vbEqVal B j m c z x (vbCheck o γ.val)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_eq_meet_sub hComp hx hγV]
        apply hB.le_meet (vbSubVal_mem hComp hx hγV) (vbSubVal_mem hComp hγV hx) hdB
        · -- Half 2: `d ≤_B ‖x ⊆ γ̌‖` using `vbOrdinal_of_mem` and `ihX`.
          apply le_vbSubVal_of_meet_val_le hComp hx hγV hdB
          intro t ht
          have htV := inBooleanUniverse_of_mem_domain hx ht
          have hxtB := vbVal_mem_carrier hx ht
          have hMtx := vbMemVal_mem hComp htV hx
          have hMtγ := vbMemVal_mem hComp htV hγV
          have hEtγ := vbEqVal_mem hComp htV hγV
          have hMγt := vbMemVal_mem hComp hγV htV
          have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
          have hltT : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
          have hOrdT := vbFormulaVal_mem hComp (e := ![t]) (fun i ↦ by fin_cases i; exact htV) hε
            IsOrdinal.dfn
          have hTriT := ihX (IsOrdinal.toOrdinal (vbRank B t))
            (Ordinal.lt_def.mpr (by simpa using hltT)) t htV rfl γ.val γ.ordinal
            (vbFormulaVal B j m c z o ![t] Empty.elim IsOrdinal.dfn)
            ((hRspec t htV _).mpr rfl)
          let dt := m ‘ ⟨d, x ‘ t⟩ₖ
          have hdtB : dt ∈ B := hB.meet_mem hdB hxtB
          have hdtLeOrdT : ⟨dt, vbFormulaVal B j m c z o ![t] Empty.elim IsOrdinal.dfn⟩ₖ ∈
              booleanOrder B m c z :=
            hB.order_trans hdtB (hB.meet_mem hOrdX hMtx) hOrdT
              (hB.meet_mono hdB hOrdX hxtB hMtx hdLeOrd (vbMemVal_ge_val hComp hx ht))
              (vbOrdinal_of_mem hComp hx htV)
          have hdtLeTri : ⟨dt, j ‘ ⟨vbMemVal B j m c z t (vbCheck o γ.val),
              j ‘ ⟨vbEqVal B j m c z t (vbCheck o γ.val),
                   vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
            hB.order_trans hdtB hOrdT (hB.join_mem hMtγ (hB.join_mem hEtγ hMγt)) hdtLeOrdT hTriT
          -- Rearrange `‖t ∈ γ̌‖ ∨ (‖t = γ̌‖ ∨ ‖γ̌ ∈ t‖)` to eliminate `‖t = γ̌‖` and `‖γ̌ ∈ t‖`.
          have hdtLeSwap : ⟨dt, j ‘ ⟨j ‘ ⟨vbEqVal B j m c z t (vbCheck o γ.val),
                vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ,
              vbMemVal B j m c z t (vbCheck o γ.val)⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
            rw [hB.join_comm (hB.join_mem hEtγ hMγt) hMtγ]
            exact hdtLeTri
          have hDisjEq : m ‘ ⟨dt, vbEqVal B j m c z t (vbCheck o γ.val)⟩ₖ = z := by
            apply hB.order_antisymm (hB.meet_mem hdtB hEtγ) hB.zero_mem _
              (hB.zero_le (hB.meet_mem hdtB hEtγ))
            have hToMγx : ⟨m ‘ ⟨dt, vbEqVal B j m c z t (vbCheck o γ.val)⟩ₖ,
                vbMemVal B j m c z (vbCheck o γ.val) x⟩ₖ ∈ booleanOrder B m c z := by
              have h1 := hB.le_meet hMtx hEtγ (hB.meet_mem hdtB hEtγ)
                (hB.order_trans (hB.meet_mem hdtB hEtγ) hxtB hMtx
                  (hB.order_trans (hB.meet_mem hdtB hEtγ) hdtB hxtB
                    (hB.meet_le_left hdtB hEtγ) (hB.meet_le_right hdB hxtB))
                  (vbMemVal_ge_val hComp hx ht))
                (hB.meet_le_right hdtB hEtγ)
              exact hB.order_trans (hB.meet_mem hdtB hEtγ) (hB.meet_mem hMtx hEtγ) hMγx h1
                (vbMemVal_congr_left hComp htV hx hγV)
            have hToCMγx : ⟨m ‘ ⟨dt, vbEqVal B j m c z t (vbCheck o γ.val)⟩ₖ,
                c ‘ (vbMemVal B j m c z (vbCheck o γ.val) x)⟩ₖ ∈ booleanOrder B m c z :=
              hB.order_trans (hB.meet_mem hdtB hEtγ) hdB (hB.compl_mem hMγx)
                (hB.order_trans (hB.meet_mem hdtB hEtγ) hdtB hdB
                  (hB.meet_le_left hdtB hEtγ) (hB.meet_le_left hdB hxtB)) hdLeCMγx
            have hPair := hB.le_meet hMγx (hB.compl_mem hMγx) (hB.meet_mem hdtB hEtγ) hToMγx hToCMγx
            rw [hB.meet_compl hMγx] at hPair
            exact hPair
          have hDisjMem : m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ = z := by
            apply hB.order_antisymm (hB.meet_mem hdtB hMγt) hB.zero_mem _
              (hB.zero_le (hB.meet_mem hdtB hMγt))
            have hToMγx : ⟨m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ,
                vbMemVal B j m c z (vbCheck o γ.val) x⟩ₖ ∈ booleanOrder B m c z := by
              have hToD : ⟨m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ, d⟩ₖ ∈
                  booleanOrder B m c z :=
                hB.order_trans (hB.meet_mem hdtB hMγt) hdtB hdB
                  (hB.meet_le_left hdtB hMγt) (hB.meet_le_left hdB hxtB)
              have hToTrans : ⟨m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ,
                  vbFormulaVal B j m c z o ![x] Empty.elim IsTransitive.dfn⟩ₖ ∈
                  booleanOrder B m c z :=
                hB.order_trans (hB.meet_mem hdtB hMγt) hdB hTransX hToD
                  (hB.order_trans hdB hOrdX hTransX hdLeOrd (vbOrdinal_le_transitive hComp hx))
              have hToMtx : ⟨m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ,
                  vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z :=
                hB.order_trans (hB.meet_mem hdtB hMγt) hxtB hMtx
                  (hB.order_trans (hB.meet_mem hdtB hMγt) hdtB hxtB
                    (hB.meet_le_left hdtB hMγt) (hB.meet_le_right hdB hxtB))
                  (vbMemVal_ge_val hComp hx ht)
              have h1 := hB.le_meet hTransX hMtx (hB.meet_mem hdtB hMγt) hToTrans hToMtx
              have h2 := hB.le_meet (hB.meet_mem hTransX hMtx) hMγt (hB.meet_mem hdtB hMγt)
                h1 (hB.meet_le_right hdtB hMγt)
              exact hB.order_trans (hB.meet_mem hdtB hMγt)
                (hB.meet_mem (hB.meet_mem hTransX hMtx) hMγt) hMγx h2
                (vbTransitive_le_mem hComp hx htV hγV)
            have hToCMγx : ⟨m ‘ ⟨dt, vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ,
                c ‘ (vbMemVal B j m c z (vbCheck o γ.val) x)⟩ₖ ∈ booleanOrder B m c z :=
              hB.order_trans (hB.meet_mem hdtB hMγt) hdB (hB.compl_mem hMγx)
                (hB.order_trans (hB.meet_mem hdtB hMγt) hdtB hdB
                  (hB.meet_le_left hdtB hMγt) (hB.meet_le_left hdB hxtB)) hdLeCMγx
            have hPair := hB.le_meet hMγx (hB.compl_mem hMγx) (hB.meet_mem hdtB hMγt) hToMγx hToCMγx
            rw [hB.meet_compl hMγx] at hPair
            exact hPair
          have hDisjBoth : m ‘ ⟨dt, j ‘ ⟨vbEqVal B j m c z t (vbCheck o γ.val),
              vbMemVal B j m c z (vbCheck o γ.val) t⟩ₖ⟩ₖ = z := by
            rw [hB.meet_distrib hdtB hEtγ hMγt, hDisjEq, hDisjMem, hB.join_self hB.zero_mem]
          exact meet_le_right_of_join_zero hB hdtB (hB.join_mem hEtγ hMγt) hMtγ hdtLeSwap hDisjBoth
        · -- Half 1: `d ≤_B ‖γ̌ ⊆ x‖` using `ihγ`.
          apply le_vbSubVal_of_meet_val_le hComp hγV hx hdB
          intro t ht
          obtain ⟨β, hβγ, rfl⟩ := mem_domain_vbCheck_iff.mp ht
          rw [vbCheck_apply ht, hB.meet_one hdB]
          have hβOrd : IsOrdinal β := γ.ordinal.of_mem hβγ
          have hβV := vbCheck_inBooleanUniverse hB β
          have hMxβ := vbMemVal_mem hComp hx hβV
          have hExβ := vbEqVal_mem hComp hx hβV
          have hMβx := vbMemVal_mem hComp hβV hx
          have hTriβ := ihγ (IsOrdinal.toOrdinal β) (Ordinal.lt_def.mpr (by simpa using hβγ))
            (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) ((hRspec x hx _).mpr rfl)
          have hdLeTri : ⟨d, j ‘ ⟨vbMemVal B j m c z x (vbCheck o β),
              j ‘ ⟨vbEqVal B j m c z x (vbCheck o β),
                   vbMemVal B j m c z (vbCheck o β) x⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
            hB.order_trans hdB hOrdX (hB.join_mem hMxβ (hB.join_mem hExβ hMβx)) hdLeOrd hTriβ
          -- Eliminate `‖x ∈ β̌‖` since `β ⊆ γ` implies `‖x ∈ β̌‖ ≤_B ‖x ∈ γ̌‖`.
          have hMxβLe : ⟨vbMemVal B j m c z x (vbCheck o β),
              vbMemVal B j m c z x (vbCheck o γ.val)⟩ₖ ∈ booleanOrder B m c z := by
            apply (vbMemVal_check_isFamilyJoin hComp hx).2.2 _ hMxγ
            intro δ hδβ
            have hδγ : δ ∈ γ.val := γ.ordinal.toIsTransitive.transitive β hβγ δ hδβ
            exact (vbMemVal_check_isFamilyJoin hComp hx).2.1 δ hδγ
          have hDisj1 : m ‘ ⟨d, vbMemVal B j m c z x (vbCheck o β)⟩ₖ = z := by
            apply hB.order_antisymm (hB.meet_mem hdB hMxβ) hB.zero_mem _
              (hB.zero_le (hB.meet_mem hdB hMxβ))
            have hToMxγ := hB.order_trans (hB.meet_mem hdB hMxβ) hMxβ hMxγ
              (hB.meet_le_right hdB hMxβ) hMxβLe
            have hToCMxγ := hB.order_trans (hB.meet_mem hdB hMxβ) hdB (hB.compl_mem hMxγ)
              (hB.meet_le_left hdB hMxβ) hdLeCMxγ
            have hPair := hB.le_meet hMxγ (hB.compl_mem hMxγ) (hB.meet_mem hdB hMxβ) hToMxγ hToCMxγ
            rw [hB.meet_compl hMxγ] at hPair
            exact hPair
          have hdLe23 :=
            meet_le_right_of_join_zero hB hdB hMxβ (hB.join_mem hExβ hMβx) hdLeTri hDisj1
          -- Eliminate `‖x = β̌‖` since `β ∈ γ` implies `‖x = β̌‖ ≤_B ‖x ∈ γ̌‖`.
          have hExβLe : ⟨vbEqVal B j m c z x (vbCheck o β),
              vbMemVal B j m c z x (vbCheck o γ.val)⟩ₖ ∈ booleanOrder B m c z :=
            (vbMemVal_check_isFamilyJoin hComp hx).2.1 β hβγ
          have hDisj2 : m ‘ ⟨d, vbEqVal B j m c z x (vbCheck o β)⟩ₖ = z := by
            apply hB.order_antisymm (hB.meet_mem hdB hExβ) hB.zero_mem _
              (hB.zero_le (hB.meet_mem hdB hExβ))
            have hToMxγ := hB.order_trans (hB.meet_mem hdB hExβ) hExβ hMxγ
              (hB.meet_le_right hdB hExβ) hExβLe
            have hToCMxγ := hB.order_trans (hB.meet_mem hdB hExβ) hdB (hB.compl_mem hMxγ)
              (hB.meet_le_left hdB hExβ) hdLeCMxγ
            have hPair := hB.le_meet hMxγ (hB.compl_mem hMxγ) (hB.meet_mem hdB hExβ) hToMxγ hToCMxγ
            rw [hB.meet_compl hMxγ] at hPair
            exact hPair
          exact meet_le_right_of_join_zero hB hdB hExβ hMβx hdLe23 hDisj2
      -- Uncurry `d ≤_B ‖x = γ̌‖` back to `⟦IsOrdinal(x)⟧ ≤_B ‖x ∈ γ̌‖ ∨ (‖x = γ̌‖ ∨ ‖γ̌ ∈ x‖)`.
      have hStep1 := (hB.meet_le_iff_le_compl_join_right
        (hB.meet_mem hOrdX (hB.compl_mem hMxγ)) (hB.compl_mem hMγx) hExγ).mp hdLeEq
      rw [hB.compl_involutive hMγx, hB.join_comm hMγx hExγ] at hStep1
      have hStep2 := (hB.meet_le_iff_le_compl_join_right hOrdX (hB.compl_mem hMxγ)
        (hB.join_mem hExγ hMγx)).mp hStep1
      rw [hB.compl_involutive hMxγ] at hStep2
      exact hStep2
    intro γ hγ
    exact hInner (IsOrdinal.toOrdinal γ)
  intro x hx γ hγ
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOuter (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl γ hγ
    (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) ((hRspec x hx _).mpr rfl)

/-! ### Part 4: Support Set of Nonzero Check-Name Members and Main Characterization -/

/-- For any `x ∈ V^B`, the class of ordinals `α` such that `‖α̌ ∈ x‖ ≠ z` forms a set in `V`
(pure `ZF`, by Replacement on `domain x ×ˢ B`). -/
theorem vbCheck_mem_nonzero_ordinals_set {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    ∃ A : V, ∀ α : V, α ∈ A ↔
      IsOrdinal α ∧ vbMemVal B j m c z (vbCheck o α) x ≠ z := by
  have hB := hComp.1
  let := vbCheck.definable o
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  let Sdom : V := {p ∈ domain x ×ˢ B ; kpair.π₂ p ≠ z ∧
    ∃ α : V, IsOrdinal α ∧ vbEqVal B j m c z (vbCheck o α) (kpair.π₁ p) = kpair.π₂ p}
  let Rmap (p α : V) : Prop :=
    IsOrdinal α ∧ vbEqVal B j m c z (vbCheck o α) (kpair.π₁ p) = kpair.π₂ p
  have hRdef : ℒₛₑₜ-relation[V] Rmap := by
    unfold Rmap
    definability
  have hUniq : ∀ p ∈ Sdom, ∃! α : V, Rmap p α := by
    intro p hp
    obtain ⟨hpProd, hpNeZ, α, hαOrd, hαEq⟩ := mem_sep_iff.mp hp
    obtain ⟨t, htDom, b, hbB, rfl⟩ := mem_prod_iff.mp hpProd
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hpNeZ hαEq
    have htV := inBooleanUniverse_of_mem_domain hx htDom
    refine ExistsUnique.intro α ⟨hαOrd, by simpa using hαEq⟩ ?_
    intro α' ⟨hα'Ord, hα'Eq⟩
    simp only [kpair.π₁_kpair, kpair.π₂_kpair] at hα'Eq
    by_contra hNe
    have hαV := vbCheck_inBooleanUniverse hB α
    have hα'V := vbCheck_inBooleanUniverse hB α'
    have hTrans := vbEqVal_trans hComp hα'V htV hαV
    rw [vbEqVal_symm hComp htV hαV, hα'Eq, hαEq, hB.meet_self hbB,
      vbEqVal_vbCheck_of_ne hComp hNe] at hTrans
    exact hpNeZ (hB.order_antisymm hbB hB.zero_mem hTrans (hB.zero_le hbB))
  obtain ⟨Y, hY⟩ := replacement_rel_exists_of_mem_existsUnique Sdom Rmap hUniq hRdef
  let A : V := {α ∈ Y ; IsOrdinal α ∧ vbMemVal B j m c z (vbCheck o α) x ≠ z}
  refine ⟨A, fun α ↦ ?_⟩
  simp only [A, mem_sep_iff]
  refine ⟨And.right, fun ⟨hαOrd, hNeZ⟩ ↦ ⟨?_, hαOrd, hNeZ⟩⟩
  have hαV := vbCheck_inBooleanUniverse hB α
  have hJoin := vbMemVal_isFamilyJoin hComp hαV hx
  have hEx : ∃ t ∈ domain x, m ‘ ⟨vbEqVal B j m c z (vbCheck o α) t, x ‘ t⟩ₖ ≠ z := by
    by_contra hAll
    push Not at hAll
    have hLeZ : ⟨vbMemVal B j m c z (vbCheck o α) x, z⟩ₖ ∈ booleanOrder B m c z := by
      apply hJoin.2.2 z hB.zero_mem
      intro t ht
      dsimp only
      rw [hAll t ht]
      exact hB.order_refl hB.zero_mem
    exact hNeZ (hB.order_antisymm hJoin.1 hB.zero_mem hLeZ (hB.zero_le hJoin.1))
  obtain ⟨t, htDom, hMeetNe⟩ := hEx
  have htV := inBooleanUniverse_of_mem_domain hx htDom
  have hEqB := vbEqVal_mem hComp hαV htV
  have hEqNeZ : vbEqVal B j m c z (vbCheck o α) t ≠ z := by
    intro hZero
    apply hMeetNe
    rw [hZero, hB.meet_comm hB.zero_mem (vbVal_mem_carrier hx htDom),
      hB.meet_zero (vbVal_mem_carrier hx htDom)]
  have hpMem : ⟨t, vbEqVal B j m c z (vbCheck o α) t⟩ₖ ∈ Sdom := by
    refine mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨htDom, hEqB⟩, ?_, α, hαOrd, by simp⟩
    simpa using hEqNeZ
  exact (hY α).mpr ⟨⟨t, vbEqVal B j m c z (vbCheck o α) t⟩ₖ, hpMem, hαOrd, by simp⟩

/-- For every `x ∈ V^B`, there exists a ground-model ordinal `γ` such that `‖γ̌ ∈ x‖ = z`. -/
theorem exists_ordinal_vbMemVal_check_eq_zero {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    ∃ γ : V, IsOrdinal γ ∧ vbMemVal B j m c z (vbCheck o γ) x = z := by
  obtain ⟨A, hA⟩ := vbCheck_mem_nonzero_ordinals_set hComp hx
  have hAord : ∀ α ∈ A, IsOrdinal α := fun α hα ↦ ((hA α).mp hα).1
  have hSupOrd : IsOrdinal (⋃ˢ A) := IsOrdinal.sUnion hAord
  refine ⟨succ (⋃ˢ A), IsOrdinal.succ (α := ⋃ˢ A), ?_⟩
  by_contra hNeZ
  have hInA : succ (⋃ˢ A) ∈ A := (hA _).mpr ⟨IsOrdinal.succ (α := ⋃ˢ A), hNeZ⟩
  have hSub : succ (⋃ˢ A) ⊆ ⋃ˢ A := subset_sUnion_of_mem hInA
  exact mem_irrefl (⋃ˢ A) (hSub (⋃ˢ A) (mem_succ_self (⋃ˢ A)))

/-- If `γ` is an ordinal with `‖γ̌ ∈ x‖ = z`, then
`⟦IsOrdinal.dfn(x)⟧^{V^B} ≤_B ‖x ∈ (succ γ)̌‖`. -/
theorem vbOrdinal_le_mem_check_succ_of_eq_zero {B j m c z o x γ : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hγ : IsOrdinal γ)
    (hZero : vbMemVal B j m c z (vbCheck o γ) x = z) :
    ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
     vbMemVal B j m c z x (vbCheck o (succ γ))⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hOrdB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) IsOrdinal.dfn
  have hγV := vbCheck_inBooleanUniverse hB γ
  have hSuccV := vbCheck_inBooleanUniverse hB (succ γ)
  have hMxγ := vbMemVal_mem hComp hx hγV
  have hExγ := vbEqVal_mem hComp hx hγV
  have hMxSucc := vbMemVal_mem hComp hx hSuccV
  have hTri := vbOrdinal_le_trichotomy_check hComp x hx γ hγ
  rw [hZero, hB.join_zero hExγ] at hTri
  have hMxγLe : ⟨vbMemVal B j m c z x (vbCheck o γ),
      vbMemVal B j m c z x (vbCheck o (succ γ))⟩ₖ ∈ booleanOrder B m c z := by
    apply (vbMemVal_check_isFamilyJoin hComp hx).2.2 _ hMxSucc
    intro β hβγ
    exact (vbMemVal_check_isFamilyJoin hComp hx).2.1 β (mem_succ_iff.mpr (Or.inr hβγ))
  have hExγLe : ⟨vbEqVal B j m c z x (vbCheck o γ),
      vbMemVal B j m c z x (vbCheck o (succ γ))⟩ₖ ∈ booleanOrder B m c z :=
    (vbMemVal_check_isFamilyJoin hComp hx).2.1 γ (mem_succ_self γ)
  exact hB.order_trans hOrdB (hB.join_mem hMxγ hExγ) hMxSucc hTri
    (hB.join_le hMxγ hExγ hMxSucc hMxγLe hExγLe)

/-- If `γ` is an ordinal with `‖γ̌ ∈ x‖ = z`, then
`⟦IsOrdinal.dfn(x)⟧^{V^B} ≤_B ⟦∀ y, y ∈ x → y ∈ γ̌⟧^{V^B}`. -/
theorem vbOrdinal_le_subset_check_of_eq_zero {B j m c z o x γ : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hγ : IsOrdinal γ)
    (hZero : vbMemVal B j m c z (vbCheck o γ) x = z) :
    ⟨vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn,
     vbFormulaVal B j m c z o ![x, vbCheck o γ] Empty.elim isSubsetOf⟩ₖ ∈
      booleanOrder B m c z := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hγV := vbCheck_inBooleanUniverse hB γ
  have hxy : ∀ i : Fin 2, InBooleanUniverse B ((![x, vbCheck o γ] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hx
    · exact hγV
  have hε : ∀ a : Empty, InBooleanUniverse B (Empty.elim a) := fun a ↦ Empty.elim a
  have hOrdB := vbFormulaVal_mem hComp hx1 hε IsOrdinal.dfn
  have hMxγ := vbMemVal_mem hComp hx hγV
  have hExγ := vbEqVal_mem hComp hx hγV
  have hTri := vbOrdinal_le_trichotomy_check hComp x hx γ hγ
  rw [hZero, hB.join_zero hExγ] at hTri
  have hMeet := vbFormulaVal_all_isClassMeet hComp hxy hε
    (Semiformula.nrel Language.Set.Rel.mem ![#0, #1] ⋎
      Semiformula.rel Language.Set.Rel.mem ![#0, #2])
  apply hMeet.2.2 _ hOrdB
  intro y hy
  have hMyx := vbMemVal_mem hComp hy hx
  have hMyγ := vbMemVal_mem hComp hy hγV
  dsimp only
  apply (hB.meet_le_iff_le_compl_join_right hOrdB hMyx hMyγ).mp
  have hStep1 := hB.meet_mono hOrdB (hB.join_mem hMxγ hExγ) hMyx hMyx hTri (hB.order_refl hMyx)
  rw [hB.meet_comm (hB.join_mem hMxγ hExγ) hMyx, hB.meet_distrib hMyx hMxγ hExγ] at hStep1
  have hCase1 : ⟨m ‘ ⟨vbMemVal B j m c z y x, vbMemVal B j m c z x (vbCheck o γ)⟩ₖ,
      vbMemVal B j m c z y (vbCheck o γ)⟩ₖ ∈ booleanOrder B m c z := by
    -- `‖y ∈ x‖ ∧ ‖x ∈ γ̌‖ ≤_B ‖y ∈ γ̌‖` since `IsTransitive γ` (`Δ₀`!).
    have hTransγ : vbFormulaVal B j m c z o ![vbCheck o γ] Empty.elim IsTransitive.dfn = o := by
      have hEval : Semiformula.Eval (M := V) ![γ] Empty.elim IsTransitive.dfn :=
        (IsTransitive.defined.eval_iff (M := V) ![γ]).mpr hγ.toIsTransitive
      have h1 := (isTransitive_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
        ![γ] Empty.elim).mp hEval
      have hC1 : (vbCheck o ∘ ![γ]) = ![vbCheck o γ] := by funext i; fin_cases i; rfl
      have hC2 : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := by
        funext a; exact Empty.elim a
      rwa [hC1, hC2] at h1
    have hT := vbTransitive_le_mem hComp hγV hx hy
    rw [hTransγ, hB.meet_comm hB.one_mem hMxγ, hB.meet_one hMxγ, hB.meet_comm hMxγ hMyx] at hT
    exact hT
  have hCase2 : ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x (vbCheck o γ)⟩ₖ,
      vbMemVal B j m c z y (vbCheck o γ)⟩ₖ ∈ booleanOrder B m c z :=
    vbMemVal_congr_right hComp hx hy hγV
  exact hB.order_trans (hB.meet_mem hOrdB hMyx)
    (hB.join_mem (hB.meet_mem hMyx hMxγ) (hB.meet_mem hMyx hExγ)) hMyγ hStep1
    (hB.join_le (hB.meet_mem hMyx hMxγ) (hB.meet_mem hMyx hExγ) hMyγ hCase1 hCase2)

/-- **Main Characterization of Ordinals in `V^B`** (pure `ZF`):
for every `x ∈ V^B`, the Boolean truth value `⟦IsOrdinal.dfn(x)⟧^{V^B}` is the least upper bound
over all ground-model ordinals `α` of `‖x = α̌‖`. -/
theorem vbOrdinal_isClassJoin_check {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    IsBooleanClassJoin B m c z IsOrdinal
      (fun α ↦ vbEqVal B j m c z x (vbCheck o α))
      (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) := by
  have hB := hComp.1
  have hx1 : ∀ i : Fin 1, InBooleanUniverse B ((![x] : Fin 1 → V) i) := fun i ↦ by
    fin_cases i; exact hx
  have hOrdB := vbFormulaVal_mem hComp (ε := Empty.elim) hx1 (fun a ↦ Empty.elim a) IsOrdinal.dfn
  refine ⟨hOrdB, fun α hα ↦ vbEqVal_check_le_vbOrdinal hComp hx hα, ?_⟩
  intro d hd hUb
  obtain ⟨γ, hγ, hZero⟩ := exists_ordinal_vbMemVal_check_eq_zero hComp hx
  have hOrdLeSucc := vbOrdinal_le_mem_check_succ_of_eq_zero hComp hx hγ hZero
  have hSuccLeD : ⟨vbMemVal B j m c z x (vbCheck o (succ γ)), d⟩ₖ ∈ booleanOrder B m c z := by
    apply (vbMemVal_check_isFamilyJoin hComp hx).2.2 d hd
    intro β hβ
    exact hUb β ((IsOrdinal.succ (α := γ)).of_mem hβ)
  exact hB.order_trans hOrdB (vbMemVal_mem hComp hx (vbCheck_inBooleanUniverse hB (succ γ))) hd
    hOrdLeSucc hSuccLeD

/-- Explicit equation form: `⟦IsOrdinal.dfn(x)⟧^{V^B} = ⋁_{α ∈ Ord} ‖x = α̌‖`. -/
theorem vbOrdinal_eq_classJoin_check {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn =
      booleanClassJoin B m c z IsOrdinal (fun α ↦ vbEqVal B j m c z x (vbCheck o α)) :=
  (hComp.1.booleanClassJoin_eq_of (vbOrdinal_isClassJoin_check hComp hx)).symm

/-- Internal-set join form: `⟦IsOrdinal.dfn(x)⟧^{V^B}` is the Boolean join of the set
`{‖x = α̌‖ | IsOrdinal α} ⊆ B`. -/
theorem vbOrdinal_isBooleanJoin_set {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    let := vbCheck.definable o
    let := vbEqVal.definable B j m c z
    IsBooleanJoin B m c z
      {b ∈ B ; ∃ α : V, IsOrdinal α ∧ b = vbEqVal B j m c z x (vbCheck o α)}
      (vbFormulaVal B j m c z o ![x] Empty.elim IsOrdinal.dfn) := by
  have hCls := vbOrdinal_isClassJoin_check hComp hx
  refine ⟨⟨hCls.1, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨_, α, hα, rfl⟩ := mem_sep_iff.mp hb
    exact hCls.2.1 α hα
  · intro d hd
    apply hCls.2.2 d hd.1
    intro α hα
    exact hd.2 _ (mem_sep_iff.mpr
      ⟨vbEqVal_mem hComp hx (vbCheck_inBooleanUniverse hComp.1 α), α, hα, rfl⟩)

end FFL.FirstOrder.SetTheory
