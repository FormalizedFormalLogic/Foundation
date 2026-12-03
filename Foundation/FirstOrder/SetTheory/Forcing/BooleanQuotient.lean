module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Stone
public import Foundation.FirstOrder.SetTheory.Forcing.BooleanValued

/-!
# Ultrafilter Quotients of Abstract Boolean-Valued Models

Ultrafilter quotient construction `BValQuotient` and Łoś-style truth lemma for
abstract Boolean-valued models.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Fullness, Ultrafilter Quotients, and Łoś's Theorem for Boolean-Valued Models

In pure `Z` (`[V↓[ℒₛₑₜ] ⊧* 𝗭]`, choice-free), we formalize:
1. **Ultrafilter connective laws** (`IsBooleanAlgebraOn.ultrafilter_compl_mem_iff`,
   `ultrafilter_meet_mem_iff`, `ultrafilter_join_mem_iff`).
2. **Fullness / Maximum Principle** (`IsFullBooleanValuedModel`): for every formula `∃¹ φ` with
   finitely many parameters in `M`, some witness `u ∈ M` attains `⟦∃¹ φ⟧ = ⟦φ(u)⟧`. We lift this
   from `Semisentence` (finite parameter tuples) to arbitrary `Semiformula ℒₛₑₜ ξ (n + 1)` and
   derive the dual universal witness (`exists_all_witness`).
3. **Filter equivalence classes and quotient membership** (`BValFilterEquiv`, `bValEquivClass`,
   `bValQuotient`, `bValQuotientMem`): for any proper filter `F` on `B`, `eqV(x, y) ∈ F` is an
   equivalence relation on `M`, and `memV(x, y) ∈ F` induces a well-defined membership relation
   on the equivalence classes `bValQuotient M eqV F ⊆ ℘ M`.
4. **Łoś's Theorem for Full Boolean-Valued Models**
   (`IsFullBooleanValuedModel.eval_quotient_iff_mem_ultrafilter`,
   `models_sentence_iff_mem_ultrafilter`, `models_theory_of_booleanModels`): for any ultrafilter
   `F` on `B` and any formula `φ`, `φ` holds on the quotient structure `BValQuotient M eqV memV F`
   if and only if its Boolean truth value belongs to `F`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Ultrafilter Connective Laws -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem ultrafilter_compl_mem_iff {F a : V} (hU : IsBooleanUltrafilterOn F B j m c z o)
    (ha : a ∈ B) : c ‘ a ∈ F ↔ a ∉ F := by
  constructor
  · intro hcF haF
    exact h.filter_complement_not_mem hU.1 haF hcF
  · intro haNot
    exact (hU.2 a ha).resolve_left haNot

theorem ultrafilter_meet_mem_iff {F a b : V} (hU : IsBooleanUltrafilterOn F B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : m ‘ ⟨a, b⟩ₖ ∈ F ↔ a ∈ F ∧ b ∈ F := by
  constructor
  · intro hMeet
    exact ⟨hU.1.upward hMeet ha (h.meet_le_left ha hb),
      hU.1.upward hMeet hb (h.meet_le_right ha hb)⟩
  · rintro ⟨haF, hbF⟩
    exact hU.1.meet_mem haF hbF

theorem ultrafilter_join_mem_iff {F a b : V} (hU : IsBooleanUltrafilterOn F B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : j ‘ ⟨a, b⟩ₖ ∈ F ↔ a ∈ F ∨ b ∈ F := by
  constructor
  · intro hJoin
    by_contra hNeither
    have haNot : a ∉ F := fun haF ↦ hNeither (Or.inl haF)
    have hbNot : b ∉ F := fun hbF ↦ hNeither (Or.inr hbF)
    have hca : c ‘ a ∈ F := (h.ultrafilter_compl_mem_iff hU ha).mpr haNot
    have hcb : c ‘ b ∈ F := (h.ultrafilter_compl_mem_iff hU hb).mpr hbNot
    have hMeetC : m ‘ ⟨c ‘ a, c ‘ b⟩ₖ ∈ F := hU.1.meet_mem hca hcb
    rw [← h.deMorgan_join ha hb] at hMeetC
    exact h.filter_complement_not_mem hU.1 hJoin hMeetC
  · rintro (haF | hbF)
    · exact hU.1.upward haF (h.join_mem ha hb) (h.le_join_left ha hb)
    · exact hU.1.upward hbF (h.join_mem ha hb) (h.le_join_right ha hb)

end IsBooleanAlgebraOn

/-! ### Fullness (Maximum Principle) -/

/-- A Boolean-valued structure is *full* (satisfies the Maximum Principle) if for every formula
`∃¹ φ` with finitely many parameters `e : Fin n → M`, there exists `u ∈ M` such that
`⟦∃¹ φ(e)⟧ = ⟦φ(u, e)⟧`. -/
def IsFullBooleanValuedModel (B j m c z o M eqV memV : V) : Prop :=
  ∀ (n : ℕ) (φ : Semisentence ℒₛₑₜ (n + 1)) (e : Fin n → V),
    (∀ i, e i ∈ M) →
    ∃ u ∈ M,
      booleanVal B j m c z o M eqV memV e Empty.elim (∃¹ φ) =
        booleanVal B j m c z o M eqV memV (u :> e) Empty.elim φ

private def semitermFVars {ξ : Type*} {n : ℕ} : Semiterm ℒₛₑₜ ξ n → List ξ
  | #_ => []
  | &a => [a]
  | .func f _ => Empty.elim f

private def semiformulaFVars {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜ ξ n → List ξ
  | _, ⊤ => []
  | _, ⊥ => []
  | _, .rel _ v => (List.ofFn fun i ↦ semitermFVars (v i)).flatten
  | _, .nrel _ v => (List.ofFn fun i ↦ semitermFVars (v i)).flatten
  | _, φ ⋏ ψ => semiformulaFVars φ ++ semiformulaFVars ψ
  | _, φ ⋎ ψ => semiformulaFVars φ ++ semiformulaFVars ψ
  | _, ∀¹ φ => semiformulaFVars φ
  | _, ∃¹ φ => semiformulaFVars φ

private theorem mem_semitermFVars_of_fvar? {ξ : Type*} [DecidableEq ξ] {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) {a : ξ} (ha : t.FVar? a) : a ∈ semitermFVars t := by
  cases t with
  | bvar _ => simp at ha
  | fvar b =>
    have hEq : a = b := by simpa [Semiterm.FVar?] using ha
    subst hEq
    simp [semitermFVars]
  | func f _ => exact Empty.elim f

private theorem mem_semiformulaFVars_of_fvar? {ξ : Type*} [DecidableEq ξ] {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) {a : ξ} (ha : φ.FVar? a) : a ∈ semiformulaFVars φ := by
  match φ with
  | ⊤ => simp at ha
  | ⊥ => simp at ha
  | .rel r v =>
    rw [Semiformula.fvar?_rel] at ha
    obtain ⟨i, hi⟩ := ha
    exact List.mem_flatten.mpr
      ⟨semitermFVars (v i), List.mem_ofFn.mpr ⟨i, rfl⟩, mem_semitermFVars_of_fvar? (v i) hi⟩
  | .nrel r v =>
    rw [Semiformula.fvar?_nrel] at ha
    obtain ⟨i, hi⟩ := ha
    exact List.mem_flatten.mpr
      ⟨semitermFVars (v i), List.mem_ofFn.mpr ⟨i, rfl⟩, mem_semitermFVars_of_fvar? (v i) hi⟩
  | φ ⋏ ψ =>
    simp only [Semiformula.fvar?_and] at ha
    rcases ha with hφ | hψ
    · exact List.mem_append_left _ (mem_semiformulaFVars_of_fvar? φ hφ)
    · exact List.mem_append_right _ (mem_semiformulaFVars_of_fvar? ψ hψ)
  | φ ⋎ ψ =>
    simp only [Semiformula.fvar?_or] at ha
    rcases ha with hφ | hψ
    · exact List.mem_append_left _ (mem_semiformulaFVars_of_fvar? φ hφ)
    · exact List.mem_append_right _ (mem_semiformulaFVars_of_fvar? ψ hψ)
  | ∀¹ φ =>
    exact mem_semiformulaFVars_of_fvar? φ (by simpa using ha)
  | ∃¹ φ =>
    exact mem_semiformulaFVars_of_fvar? φ (by simpa using ha)

namespace IsFullBooleanValuedModel
variable {B j m c z o M eqV memV : V}

/-- Fullness lifts from finite tuples (`Semisentence`) to arbitrary formulas
`φ : Semiformula ℒₛₑₜ ξ (n + 1)` with any parameter type `ξ`. -/
theorem exists_exs_witness
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u ∈ M,
      booleanVal B j m c z o M eqV memV e ε (∃¹ φ) =
        booleanVal B j m c z o M eqV memV (u :> e) ε φ := by
  classical
  let xs : List ξ := semiformulaFVars φ
  let k : ℕ := xs.length
  let bMap : Fin (n + 1) → Semiterm ℒₛₑₜ Empty ((n + k) + 1) :=
    fun i ↦ Fin.cases #0 (fun j : Fin n ↦ #(j.castAdd k).succ) i
  let fMap : ξ → Semiterm ℒₛₑₜ Empty ((n + k) + 1) :=
    fun a ↦ if ha : a ∈ xs then
      #((⟨xs.idxOf a, List.idxOf_lt_length_of_mem ha⟩ : Fin k).natAdd n).succ
    else #0
  let ω : Rew ℒₛₑₜ ξ (n + 1) Empty ((n + k) + 1) := Rew.bind bMap fMap
  let φ' : Semisentence ℒₛₑₜ ((n + k) + 1) := ω ▹ φ
  let e' : Fin (n + k) → V := fun i ↦
    if hi : i.val < n then e ⟨i.val, hi⟩
    else ε (xs[i.val - n]'(by omega))
  have he' : ∀ i : Fin (n + k), e' i ∈ M := by
    intro i
    dsimp only [e']
    split_ifs with hi
    · exact he ⟨i.val, hi⟩
    · exact hε _
  have hInstEq (u : V) :
      booleanVal B j m c z o M eqV memV (u :> e') Empty.elim φ' =
        booleanVal B j m c z o M eqV memV (u :> e) ε φ := by
    rw [show φ' = ω ▹ φ from rfl, booleanVal_rew]
    have hBVar : (Semiterm.val (M := V) (u :> e') Empty.elim ∘ ⇑ω ∘ Semiterm.bvar) = (u :> e) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [ω, bMap, Function.comp_def]
      | succ j =>
        simp only [ω, bMap, Function.comp_def, Rew.bind_bvar, Fin.cases_succ, Semiterm.val_bvar,
          Matrix.cons_val_succ]
        dsimp only [e']
        simp [j.isLt]
    rw [hBVar]
    apply booleanVal_congr_fvars
    intro a ha
    have haMem : a ∈ xs := mem_semiformulaFVars_of_fvar? φ ha
    simp only [ω, fMap, Function.comp_def, Rew.bind_fvar, haMem, ↓reduceDIte, Semiterm.val_bvar,
      Matrix.cons_val_succ]
    dsimp only [e']
    have hNotLt : ¬ (n + xs.idxOf a < n) := by omega
    simp only [Fin.natAdd_mk, hNotLt, ↓reduceDIte, Nat.add_sub_cancel_left]
    simp [List.getElem_idxOf]
  have hExsEq :
      booleanVal B j m c z o M eqV memV e' Empty.elim (∃¹ φ') =
        booleanVal B j m c z o M eqV memV e ε (∃¹ φ) := by
    simp only [booleanVal_exs]
    congr 1
    funext u
    exact hInstEq u
  obtain ⟨u, hu, hWit⟩ := hFull (n + k) φ' e' he'
  refine ⟨u, hu, ?_⟩
  rw [← hExsEq, hWit, hInstEq u]

/-- Dual universal witness property: in a full Boolean-valued structure, every universal formula
`∀¹ φ` attains its exact Boolean truth value at some element `u ∈ M`. -/
theorem exists_all_witness
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ u ∈ M,
      booleanVal B j m c z o M eqV memV e ε (∀¹ φ) =
        booleanVal B j m c z o M eqV memV (u :> e) ε φ := by
  have hB := h.isBoolean
  obtain ⟨u, hu, hWit⟩ := hFull.exists_exs_witness he hε (∼φ)
  have hNegAll : booleanVal B j m c z o M eqV memV e ε (∃¹ (∼φ)) =
      c ‘ (booleanVal B j m c z o M eqV memV e ε (∀¹ φ)) :=
    h.booleanVal_neg he hε (∀¹ φ)
  have hNegInst : booleanVal B j m c z o M eqV memV (u :> e) ε (∼φ) =
      c ‘ (booleanVal B j m c z o M eqV memV (u :> e) ε φ) :=
    h.booleanVal_neg (fun i ↦ Fin.cases hu he i) hε φ
  rw [hNegAll, hNegInst] at hWit
  have hEq := congrArg (value c) hWit
  rw [hB.compl_involutive (h.booleanVal_mem he hε (∀¹ φ)),
    hB.compl_involutive (h.booleanVal_mem (fun i ↦ Fin.cases hu he i) hε φ)] at hEq
  exact ⟨u, hu, hEq⟩

end IsFullBooleanValuedModel

/-! ### Filter Equivalence Relation and Quotient Membership Relation -/

/-- The relation `eqV ‘ ⟨x, y⟩ₖ ∈ F` on `M` induced by a Boolean filter `F`. -/
def BValFilterEquiv (M eqV F x y : V) : Prop :=
  x ∈ M ∧ y ∈ M ∧ eqV ‘ ⟨x, y⟩ₖ ∈ F

instance BValFilterEquiv.definable : ℒₛₑₜ-relation₅[V] BValFilterEquiv := by
  unfold BValFilterEquiv
  definability

/-- The equivalence class `{y ∈ M ; eqV ‘ ⟨x, y⟩ₖ ∈ F}` of `x ∈ M` modulo a filter `F`. -/
noncomputable def bValEquivClass (M eqV F x : V) : V :=
  {y ∈ M ; BValFilterEquiv M eqV F x y}

@[simp] theorem mem_bValEquivClass {M eqV F x y : V} :
    y ∈ bValEquivClass M eqV F x ↔ y ∈ M ∧ BValFilterEquiv M eqV F x y :=
  mem_sep_iff

instance bValEquivClass.definable : ℒₛₑₜ-function₄[V] bValEquivClass := by
  have hd : ℒₛₑₜ-relation₅[V] (fun C M eqV F x : V ↦
      ∀ y, y ∈ C ↔ y ∈ M ∧ BValFilterEquiv M eqV F x y) := by definability
  apply hd.of_iff
  intro v
  change v 0 = bValEquivClass (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, mem_bValEquivClass]

/-- The quotient set `M / F = {bValEquivClass M eqV F x | x ∈ M} ⊆ ℘ M`. -/
noncomputable def bValQuotient (M eqV F : V) : V :=
  sep (℘ M) (fun C ↦ ∃ x ∈ M, C = bValEquivClass M eqV F x) (by
    apply Language.Definable.exs
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const M)
        (Language.DefinableFunction.projection (0 : Fin 2))
    · exact Language.DefinableRel.comp (P := Eq)
        (Language.DefinableFunction.projection (1 : Fin 2))
        (Language.DefinableFunction₄.comp (F := bValEquivClass)
          (Language.DefinableFunction.const M)
          (Language.DefinableFunction.const eqV)
          (Language.DefinableFunction.const F)
          (Language.DefinableFunction.projection (0 : Fin 2))))

theorem mem_bValQuotient {M eqV F C : V} :
    C ∈ bValQuotient M eqV F ↔ ∃ x ∈ M, C = bValEquivClass M eqV F x := by
  simp only [bValQuotient, mem_sep_iff, mem_power_iff]
  constructor
  · exact And.right
  · rintro ⟨x, hx, rfl⟩
    exact ⟨sep_subset, x, hx, rfl⟩

/-- The membership relation on equivalence classes `M / F` induced by `memV ‘ ⟨x, y⟩ₖ ∈ F`. -/
noncomputable def bValQuotientMem (M eqV memV F : V) : V :=
  sep (bValQuotient M eqV F ×ˢ bValQuotient M eqV F)
    (fun w ↦ ∃ x ∈ M, ∃ y ∈ M,
      w = ⟨bValEquivClass M eqV F x, bValEquivClass M eqV F y⟩ₖ ∧ memV ‘ ⟨x, y⟩ₖ ∈ F)
    (by
      apply Language.Definable.exs
      apply Language.Definable.and
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const M)
          (Language.DefinableFunction.projection (0 : Fin 2))
      · apply Language.Definable.exs
        apply Language.Definable.and
        · exact Language.DefinableRel.comp (P := Membership.mem)
            (Language.DefinableFunction.const M)
            (Language.DefinableFunction.projection (0 : Fin 3))
        · apply Language.Definable.and
          · exact Language.DefinableRel.comp (P := Eq)
              (Language.DefinableFunction.projection (2 : Fin 3))
              (Language.DefinableFunction₂.comp (F := kpair)
                (Language.DefinableFunction₄.comp (F := bValEquivClass)
                  (Language.DefinableFunction.const M)
                  (Language.DefinableFunction.const eqV)
                  (Language.DefinableFunction.const F)
                  (Language.DefinableFunction.projection (1 : Fin 3)))
                (Language.DefinableFunction₄.comp (F := bValEquivClass)
                  (Language.DefinableFunction.const M)
                  (Language.DefinableFunction.const eqV)
                  (Language.DefinableFunction.const F)
                  (Language.DefinableFunction.projection (0 : Fin 3))))
          · exact Language.DefinableRel.comp (P := Membership.mem)
              (Language.DefinableFunction.const F)
              (Language.DefinableFunction₂.comp (F := value)
                (Language.DefinableFunction.const memV)
                (Language.DefinableFunction₂.comp (F := kpair)
                  (Language.DefinableFunction.projection (1 : Fin 3))
                  (Language.DefinableFunction.projection (0 : Fin 3)))))

theorem bValEquivClass_mem_quotient {M eqV F x : V} (hx : x ∈ M) :
    bValEquivClass M eqV F x ∈ bValQuotient M eqV F :=
  mem_bValQuotient.mpr ⟨x, hx, rfl⟩

namespace IsBooleanValuedStructureOn
variable {B j m c z o M eqV memV : V} (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
include h

/-- For any Boolean filter `F`, `eqV ‘ ⟨x, y⟩ₖ ∈ F` is reflexive on `M`. -/
theorem bValFilterEquiv_refl {F x : V} (hF : IsBooleanFilterOn F B j m c z o) (hx : x ∈ M) :
    BValFilterEquiv M eqV F x x := by
  refine ⟨hx, hx, ?_⟩
  rw [h.eqVal_refl hx]
  exact hF.one_mem

/-- For any Boolean filter `F`, `eqV ‘ ⟨x, y⟩ₖ ∈ F` is symmetric on `M`. -/
theorem bValFilterEquiv_symm {F x y : V} (hxy : BValFilterEquiv M eqV F x y) :
    BValFilterEquiv M eqV F y x := by
  refine ⟨hxy.2.1, hxy.1, ?_⟩
  rw [h.eqVal_symm hxy.2.1 hxy.1]
  exact hxy.2.2

/-- For any Boolean filter `F`, `eqV ‘ ⟨x, y⟩ₖ ∈ F` is transitive on `M`. -/
theorem bValFilterEquiv_trans {F x y w : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hxy : BValFilterEquiv M eqV F x y) (hyw : BValFilterEquiv M eqV F y w) :
    BValFilterEquiv M eqV F x w :=
  ⟨hxy.1, hyw.2.1,
    hF.upward (hF.meet_mem hxy.2.2 hyw.2.2) (h.eqVal_mem hxy.1 hyw.2.1)
      (h.eqVal_trans hxy.1 hxy.2.1 hyw.2.1)⟩

theorem mem_bValEquivClass_self {F x : V} (hF : IsBooleanFilterOn F B j m c z o) (hx : x ∈ M) :
    x ∈ bValEquivClass M eqV F x :=
  mem_bValEquivClass.mpr ⟨hx, h.bValFilterEquiv_refl hF hx⟩

/-- Two elements `x, y ∈ M` have the same equivalence class modulo a filter `F` iff
`eqV ‘ ⟨x, y⟩ₖ ∈ F`. -/
theorem bValEquivClass_eq_iff {F x y : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hx : x ∈ M) (hy : y ∈ M) :
    bValEquivClass M eqV F x = bValEquivClass M eqV F y ↔ eqV ‘ ⟨x, y⟩ₖ ∈ F := by
  constructor
  · intro hEq
    have hyMem : y ∈ bValEquivClass M eqV F x := hEq ▸ h.mem_bValEquivClass_self hF hy
    exact (mem_bValEquivClass.mp hyMem).2.2.2
  · intro hxy
    have hEquiv : BValFilterEquiv M eqV F x y := ⟨hx, hy, hxy⟩
    apply mem_ext
    intro w
    simp only [mem_bValEquivClass]
    exact and_congr_right fun _ ↦
      ⟨fun hxw ↦ h.bValFilterEquiv_trans hF (h.bValFilterEquiv_symm hEquiv) hxw,
       fun hyw ↦ h.bValFilterEquiv_trans hF hEquiv hyw⟩

/-- `memV ‘ ⟨x, y⟩ₖ ∈ F` is invariant under `BValFilterEquiv` for any Boolean filter `F`. -/
theorem bValFilterMem_congr {F x y x' y' : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hx : x ∈ M) (hy : y ∈ M) (hx' : x' ∈ M) (hy' : y' ∈ M)
    (hxx' : eqV ‘ ⟨x, x'⟩ₖ ∈ F) (hyy' : eqV ‘ ⟨y, y'⟩ₖ ∈ F)
    (hMem : memV ‘ ⟨x, y⟩ₖ ∈ F) :
    memV ‘ ⟨x', y'⟩ₖ ∈ F := by
  have hx'x : eqV ‘ ⟨x', x⟩ₖ ∈ F := by rw [h.eqVal_symm hx' hx]; exact hxx'
  have hy'y : eqV ‘ ⟨y', y⟩ₖ ∈ F := by rw [h.eqVal_symm hy' hy]; exact hyy'
  exact hF.upward (hF.meet_mem (hF.meet_mem hMem hx'x) hy'y) (h.memVal_mem hx' hy')
    (h.memVal_congr hx hy hx' hy')

/-- The induced quotient membership relation on equivalence classes is well-defined and agrees
with `memV ‘ ⟨x, y⟩ₖ ∈ F` on representatives. -/
theorem kpair_mem_bValQuotientMem {F x y : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hx : x ∈ M) (hy : y ∈ M) :
    ⟨bValEquivClass M eqV F x, bValEquivClass M eqV F y⟩ₖ ∈ bValQuotientMem M eqV memV F ↔
      memV ‘ ⟨x, y⟩ₖ ∈ F := by
  simp only [bValQuotientMem, mem_sep_iff, kpair_mem_iff, kpair_iff]
  constructor
  · rintro ⟨_, x', hx', y', hy', ⟨hEqX, hEqY⟩, hMem'⟩
    have hxx' : eqV ‘ ⟨x', x⟩ₖ ∈ F := (h.bValEquivClass_eq_iff hF hx' hx).mp hEqX.symm
    have hyy' : eqV ‘ ⟨y', y⟩ₖ ∈ F := (h.bValEquivClass_eq_iff hF hy' hy).mp hEqY.symm
    exact h.bValFilterMem_congr hF hx' hy' hx hy hxx' hyy' hMem'
  · intro hMem
    exact ⟨⟨bValEquivClass_mem_quotient hx, bValEquivClass_mem_quotient hy⟩,
      x, hx, y, hy, ⟨rfl, rfl⟩, hMem⟩

end IsBooleanValuedStructureOn

/-! ### Quotient Set-Structure and Łoś's Theorem -/

/-- The quotient structure `M / F` whose elements are equivalence classes in `bValQuotient M eqV F`,
equipped with the induced membership relation `bValQuotientMem M eqV memV F`. -/
@[ext]
structure BValQuotient (M eqV memV F : V) where
  val : V
  mem : val ∈ bValQuotient M eqV F

instance (M eqV memV F : V) : SetStructure (BValQuotient M eqV memV F) where
  mem y x := ⟨x.val, y.val⟩ₖ ∈ bValQuotientMem M eqV memV F

/-- Canonical projection `x ↦ [x]_F` from elements of `M` into `BValQuotient M eqV memV F`. -/
noncomputable def bValProj {M eqV memV F : V} (x : V) (hx : x ∈ M) :
    BValQuotient M eqV memV F :=
  ⟨bValEquivClass M eqV F x, bValEquivClass_mem_quotient hx⟩

theorem bValProj_surjective {M eqV memV F : V} (C : BValQuotient M eqV memV F) :
    ∃ x : V, ∃ hx : x ∈ M, bValProj x hx = C := by
  obtain ⟨x, hx, hEq⟩ := mem_bValQuotient.mp C.mem
  exact ⟨x, hx, BValQuotient.ext hEq.symm⟩

theorem bValQuotient_nonempty {M eqV memV F : V} (hNe : IsNonempty M) :
    Nonempty (BValQuotient M eqV memV F) := by
  obtain ⟨x, hx⟩ := hNe
  exact ⟨bValProj x hx⟩

theorem IsBooleanValuedStructureOn.bValProj_eq_iff {B j m c z o M eqV memV F x y : V}
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hF : IsBooleanFilterOn F B j m c z o) (hx : x ∈ M) (hy : y ∈ M) :
    (bValProj (eqV := eqV) (memV := memV) (F := F) x hx = bValProj y hy) ↔
      eqV ‘ ⟨x, y⟩ₖ ∈ F := by
  rw [BValQuotient.ext_iff]
  exact h.bValEquivClass_eq_iff hF hx hy

theorem IsBooleanValuedStructureOn.bValProj_mem_iff {B j m c z o M eqV memV F x y : V}
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hF : IsBooleanFilterOn F B j m c z o) (hx : x ∈ M) (hy : y ∈ M) :
    (bValProj (eqV := eqV) (memV := memV) (F := F) x hx ∈ bValProj y hy) ↔
      memV ‘ ⟨x, y⟩ₖ ∈ F :=
  h.kpair_mem_bValQuotientMem hF hx hy

private theorem bValTerm_val {ξ : Type*} {n : ℕ} {M eqV memV F : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    t.val (M := (BValQuotient M eqV memV F))
        (fun i ↦ bValProj (e i) (he i)) (fun a ↦ bValProj (ε a) (hε a)) =
      bValProj (t.val (M := V) e ε) (by
        cases t with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f) := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

namespace IsFullBooleanValuedModel
variable {B j m c z o M eqV memV F : V}

/-- **Łoś's Theorem for Full Boolean-Valued Models**: for any full Boolean-valued structure
`(M, eqV, memV)` over a complete Boolean algebra `(B, j, m, c, z, o)` and any ultrafilter `F`
on `B`, a first-order formula `φ` holds on the equivalence classes `M / F` (with the induced
membership relation) if and only if its Boolean truth value `⟦φ⟧` belongs to `F`. -/
theorem eval_quotient_iff_mem_ultrafilter
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    (hU : IsBooleanUltrafilterOn F B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    Semiformula.Eval (M := (BValQuotient M eqV memV F))
        (fun i ↦ bValProj (e i) (he i))
        (fun a ↦ bValProj (ε a) (hε a)) φ ↔
      booleanVal B j m c z o M eqV memV e ε φ ∈ F := by
  have hB := h.isBoolean
  have hF := hU.1
  induction φ with
  | verum =>
    change True ↔ o ∈ F
    exact iff_of_true trivial hF.one_mem
  | falsum =>
    change False ↔ z ∈ F
    exact iff_of_false not_false hF.zero_not_mem
  | rel r v =>
    cases r with
    | eq =>
      have ht0 : (v 0).val (M := V) e ε ∈ M := by
        cases hv : v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : (v 1).val (M := V) e ε ∈ M := by
        cases hv : v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change (v 0).val (M := (BValQuotient M eqV memV F)) _ _ =
          (v 1).val (M := (BValQuotient M eqV memV F)) _ _ ↔ _
      rw [bValTerm_val (v 0) he hε, bValTerm_val (v 1) he hε]
      exact h.bValProj_eq_iff hF ht0 ht1
    | mem =>
      have ht0 : (v 0).val (M := V) e ε ∈ M := by
        cases hv : v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : (v 1).val (M := V) e ε ∈ M := by
        cases hv : v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change (v 0).val (M := (BValQuotient M eqV memV F)) _ _ ∈
          (v 1).val (M := (BValQuotient M eqV memV F)) _ _ ↔ _
      rw [bValTerm_val (v 0) he hε, bValTerm_val (v 1) he hε]
      exact h.bValProj_mem_iff hF ht0 ht1
  | nrel r v =>
    cases r with
    | eq =>
      have ht0 : (v 0).val (M := V) e ε ∈ M := by
        cases hv : v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : (v 1).val (M := V) e ε ∈ M := by
        cases hv : v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change ¬ ((v 0).val (M := (BValQuotient M eqV memV F)) _ _ =
          (v 1).val (M := (BValQuotient M eqV memV F)) _ _) ↔ _
      rw [bValTerm_val (v 0) he hε, bValTerm_val (v 1) he hε,
        h.bValProj_eq_iff hF ht0 ht1,
        ← hB.ultrafilter_compl_mem_iff hU (h.eqVal_mem ht0 ht1)]
      rfl
    | mem =>
      have ht0 : (v 0).val (M := V) e ε ∈ M := by
        cases hv : v 0 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      have ht1 : (v 1).val (M := V) e ε ∈ M := by
        cases hv : v 1 with
        | bvar i => exact he i
        | fvar a => exact hε a
        | func f _ => exact Empty.elim f
      change ¬ ((v 0).val (M := (BValQuotient M eqV memV F)) _ _ ∈
          (v 1).val (M := (BValQuotient M eqV memV F)) _ _) ↔ _
      rw [bValTerm_val (v 0) he hε, bValTerm_val (v 1) he hε,
        h.bValProj_mem_iff hF ht0 ht1,
        ← hB.ultrafilter_compl_mem_iff hU (h.memVal_mem ht0 ht1)]
      rfl
  | and φ ψ ihφ ihψ =>
    change (Semiformula.Eval (M := (BValQuotient M eqV memV F)) _ _ φ ∧
        Semiformula.Eval (M := (BValQuotient M eqV memV F)) _ _ ψ) ↔
      m ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ ∈ F
    rw [hB.ultrafilter_meet_mem_iff hU (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)]
    exact and_congr (ihφ he) (ihψ he)
  | or φ ψ ihφ ihψ =>
    change (Semiformula.Eval (M := (BValQuotient M eqV memV F)) _ _ φ ∨
        Semiformula.Eval (M := (BValQuotient M eqV memV F)) _ _ ψ) ↔
      j ‘ ⟨booleanVal B j m c z o M eqV memV e ε φ,
           booleanVal B j m c z o M eqV memV e ε ψ⟩ₖ ∈ F
    rw [hB.ultrafilter_join_mem_iff hU (h.booleanVal_mem he hε φ) (h.booleanVal_mem he hε ψ)]
    exact or_congr (ihφ he) (ihψ he)
  | all φ ih =>
    change (∀ C : BValQuotient M eqV memV F,
        Semiformula.Eval (M := (BValQuotient M eqV memV F))
          (C :> fun i ↦ bValProj (e i) (he i)) (fun a ↦ bValProj (ε a) (hε a)) φ) ↔ _
    constructor
    · intro hAll
      obtain ⟨u, hu, hWit⟩ := hFull.exists_all_witness h he hε φ
      change booleanVal B j m c z o M eqV memV e ε (∀¹ φ) ∈ F
      rw [hWit]
      have hEvalU := hAll (bValProj u hu)
      have hCons :
          (bValProj (eqV := eqV) (memV := memV) (F := F) u hu :> fun i ↦ bValProj (e i) (he i)) =
          (fun i ↦ bValProj ((u :> e) i) (Fin.cases hu he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hEvalU
      exact (ih (e := u :> e) (fun i ↦ Fin.cases hu he i)).mp hEvalU
    · intro hAllF C
      obtain ⟨x, hx, rfl⟩ := bValProj_surjective C
      have hInstF : booleanVal B j m c z o M eqV memV (x :> e) ε φ ∈ F :=
        hF.upward hAllF (h.booleanVal_mem (fun i ↦ Fin.cases hx he i) hε φ)
          (h.booleanVal_all_le_inst he hε φ hx)
      have hCons :
          (bValProj (eqV := eqV) (memV := memV) (F := F) x hx :> fun i ↦ bValProj (e i) (he i)) =
          (fun i ↦ bValProj ((x :> e) i) (Fin.cases hx he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons]
      exact (ih (e := x :> e) (fun i ↦ Fin.cases hx he i)).mpr hInstF
  | exs φ ih =>
    change (∃ C : BValQuotient M eqV memV F,
        Semiformula.Eval (M := (BValQuotient M eqV memV F))
          (C :> fun i ↦ bValProj (e i) (he i)) (fun a ↦ bValProj (ε a) (hε a)) φ) ↔ _
    constructor
    · rintro ⟨C, hEvalC⟩
      obtain ⟨x, hx, rfl⟩ := bValProj_surjective C
      have hCons :
          (bValProj (eqV := eqV) (memV := memV) (F := F) x hx :> fun i ↦ bValProj (e i) (he i)) =
          (fun i ↦ bValProj ((x :> e) i) (Fin.cases hx he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons] at hEvalC
      have hInstF := (ih (e := x :> e) (fun i ↦ Fin.cases hx he i)).mp hEvalC
      exact hF.upward hInstF (h.booleanVal_mem he hε (∃¹ φ))
        (h.booleanVal_inst_le_exs he hε φ hx)
    · intro hExsF
      change booleanVal B j m c z o M eqV memV e ε (∃¹ φ) ∈ F at hExsF
      obtain ⟨u, hu, hWit⟩ := hFull.exists_exs_witness he hε φ
      rw [hWit] at hExsF
      refine ⟨bValProj u hu, ?_⟩
      have hCons :
          (bValProj (eqV := eqV) (memV := memV) (F := F) u hu :> fun i ↦ bValProj (e i) (he i)) =
          (fun i ↦ bValProj ((u :> e) i) (Fin.cases hu he i)) := by
        funext i; cases i using Fin.cases <;> rfl
      rw [hCons]
      exact (ih (e := u :> e) (fun i ↦ Fin.cases hu he i)).mpr hExsF

/-- Sentence form of Łoś's Theorem: for any nonempty full Boolean-valued model and ultrafilter `F`,
a closed sentence `σ` holds in `BValQuotient M eqV memV F` iff `⟦σ⟧ ∈ F`. -/
theorem models_sentence_iff_mem_ultrafilter
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    (hU : IsBooleanUltrafilterOn F B j m c z o)
    (hNe : IsNonempty M) (σ : Sentence ℒₛₑₜ) :
    have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
    (BValQuotient M eqV memV F)↓[ℒₛₑₜ] ⊧ σ ↔ booleanValSentence B j m c z o M eqV memV σ ∈ F := by
  have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
  have hEval := hFull.eval_quotient_iff_mem_ultrafilter h hU
    (e := ![]) (ε := Empty.elim) (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) σ
  simpa only [models_iff, Matrix.empty_eq, Empty.eq_elim] using hEval

/-- Every sentence with Boolean value `o` holds in every ultrafilter quotient of a nonempty full
Boolean-valued model. -/
theorem models_sentence_of_eq_one
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    (hU : IsBooleanUltrafilterOn F B j m c z o)
    (hNe : IsNonempty M) {σ : Sentence ℒₛₑₜ}
    (hMod : BooleanModelsSentence B j m c z o M eqV memV σ) :
    have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
    (BValQuotient M eqV memV F)↓[ℒₛₑₜ] ⊧ σ := by
  have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
  apply (hFull.models_sentence_iff_mem_ultrafilter h hU hNe σ).mpr
  rw [hMod]
  exact hU.1.one_mem

/-- Every theory holding with Boolean value `o` in a nonempty full Boolean-valued model holds in
every ultrafilter quotient `BValQuotient M eqV memV F`. -/
theorem models_theory_of_booleanModels
    (h : IsBooleanValuedStructureOn B j m c z o M eqV memV)
    (hFull : IsFullBooleanValuedModel B j m c z o M eqV memV)
    (hU : IsBooleanUltrafilterOn F B j m c z o)
    (hNe : IsNonempty M) {T : Theory ℒₛₑₜ}
    (hT : BooleanModelsTheory B j m c z o M eqV memV T) :
    have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
    (BValQuotient M eqV memV F)↓[ℒₛₑₜ] ⊧* T := by
  have : Nonempty (BValQuotient M eqV memV F) := bValQuotient_nonempty hNe
  rw [Semantics.modelsSet_iff]
  intro σ hσ
  exact hFull.models_sentence_of_eq_one h hU hNe (hT σ hσ)

end IsFullBooleanValuedModel

end FFL.FirstOrder.SetTheory
