module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Sequent

/-!
# Arithmetic coding of LK derivations

The fixed point recognizes derivation trees in the multiset calculus of
`Foundation.FirstOrder.LK.Basic` using Foundation’s rule codes.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### LK inference rules -/

open FFL.FirstOrder.Arithmetic.IsMultiset (lt_union_singleton singleton_le_union_singleton)

noncomputable def idRule (k r v : V) : V :=
  ⟪⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ, 0, k, r, v⟫ + 1

noncomputable def cutRule (Γ Δ p d₁ d₂ : V) : V :=
  ⟪Γ +ₘ Δ, 1, ⟪Γ, Δ⟫, p, d₁, d₂⟫ + 1

noncomputable def contractionRule (Γ p d : V) : V :=
  ⟪Γ +ₘ ⦃p⦄ₘ, 2, Γ, p, d⟫ + 1

noncomputable def wkRule (Γ p d : V) : V :=
  ⟪Γ +ₘ ⦃p⦄ₘ, 3, Γ, p, d⟫ + 1

noncomputable def verumRule : V :=
  ⟪⦃^⊤⦄ₘ, 4, 0⟫ + 1

noncomputable def orRule (Γ p q d : V) : V :=
  ⟪Γ +ₘ ⦃p ^⋎ q⦄ₘ, 5, Γ, p, q, d⟫ + 1

noncomputable def andRule (Γ p q dp dq : V) : V :=
  ⟪Γ +ₘ ⦃p ^⋏ q⦄ₘ, 6, Γ, ⟪p, q⟫, dp, dq⟫ + 1

noncomputable def allRule (Γ p d : V) : V :=
  ⟪Γ +ₘ ⦃^∀ p⦄ₘ, 7, Γ, p, d⟫ + 1

noncomputable def exsRule (Γ p t d : V) : V :=
  ⟪Γ +ₘ ⦃^∃ p⦄ₘ, 8, Γ, p, t, d⟫ + 1

section bounds

variable {s i x y z w : V}

private lemma first_lt_rule : x < ⟪s, i, x, y⟫ + 1 :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)

private lemma tail_lt_rule : y < ⟪s, i, x, y⟫ + 1 :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _)) (le_pair_right _ _)

private lemma second_lt_rule : y < ⟪s, i, x, y, z⟫ + 1 :=
  lt_of_le_of_lt (le_pair_left _ _) tail_lt_rule

private lemma third_lt_rule : z < ⟪s, i, x, y, z⟫ + 1 :=
  lt_of_le_of_lt (le_pair_right _ _) tail_lt_rule

private lemma third_lt_rule₄ : z < ⟪s, i, x, y, z, w⟫ + 1 :=
  lt_of_le_of_lt (le_pair_left _ _) third_lt_rule

private lemma fourth_lt_rule : w < ⟪s, i, x, y, z, w⟫ + 1 :=
  lt_of_le_of_lt (le_pair_right _ _) third_lt_rule

end bounds

section graphs

def idRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y k r v. ∃ y' < y, ∃ s < y, ∃ p < s, !qqRelDef p k r v ∧ ∃ q < s, !qqNRelDef q k r v ∧
    ∃ sp <⁺ s, !multisetSingletonDef sp p ∧ !multisetAddSingletonDef s sp q ∧
    !pair₅Def y' s 0 k r v ∧ y = y' + 1”

instance idRule.defined : 𝚺ᴬ₀-Function₃ (idRule : V → V → V → V) via idRuleGraph := .mk fun v ↦ by
  let s : V := ⦃^rel (v 1) (v 2) (v 3)⦄ₘ +ₘ ⦃^nrel (v 1) (v 2) (v 3)⦄ₘ
  have hcomm : s = ⦃^nrel (v 1) (v 2) (v 3)⦄ₘ +ₘ ⦃^rel (v 1) (v 2) (v 3)⦄ₘ :=
    IsMultiset.union_comm
      (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)
  have hs : s < idRule (v 1) (v 2) (v 3) := le_iff_lt_succ.mp (le_pair_left _ _)
  have hp : ^rel (v 1) (v 2) (v 3) < s := by
    simpa [← hcomm] using lt_union_singleton ⦃^nrel (v 1) (v 2) (v 3)⦄ₘ (^rel (v 1) (v 2) (v 3))
  have hq : ^nrel (v 1) (v 2) (v 3) < s := lt_union_singleton _ _
  have hsp : (⦃^rel (v 1) (v 2) (v 3)⦄ₘ : V) ≤ s := by
    simpa [← hcomm] using
      singleton_le_union_singleton ⦃^nrel (v 1) (v 2) (v 3)⦄ₘ (^rel (v 1) (v 2) (v 3))
  suffices (⟪s, 0, v 1, v 2, v 3⟫ < v 0 ∧ s < v 0 ∧ ^rel (v 1) (v 2) (v 3) < s ∧
      ^nrel (v 1) (v 2) (v 3) < s ∧ ⦃^rel (v 1) (v 2) (v 3)⦄ₘ ≤ s ∧
      v 0 = idRule (v 1) (v 2) (v 3)) ↔ v 0 = idRule (v 1) (v 2) (v 3) by
    simpa [idRuleGraph, idRule, s] using this
  exact ⟨fun ⟨_, _, _, _, _, h⟩ ↦ h,
    fun h ↦ by rw [h]; exact ⟨by simp [idRule, s], hs, hp, hq, hsp, rfl⟩⟩

def cutRuleGraph : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “y Γ Δ p d₁ d₂. ∃ y' < y, ∃ s < y, !multisetUnionDef s Γ Δ ∧ ∃ gd < y, !pairDef gd Γ Δ ∧
    !pair₆Def y' s 1 gd p d₁ d₂ ∧ y = y' + 1”

instance cutRule.defined : 𝚺ᴬ₀-Function₅ (cutRule : V → V → V → V → V → V) via cutRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ v 2 < cutRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    have hgd : ⟪v 1, v 2⟫ < cutRule (v 1) (v 2) (v 3) (v 4) (v 5) := first_lt_rule
    suffices (⟪v 1 +ₘ v 2, 1, ⟪v 1, v 2⟫, v 3, v 4, v 5⟫ < v 0 ∧ v 1 +ₘ v 2 < v 0 ∧
        ⟪v 1, v 2⟫ < v 0 ∧ v 0 = cutRule (v 1) (v 2) (v 3) (v 4) (v 5)) ↔
        v 0 = cutRule (v 1) (v 2) (v 3) (v 4) (v 5) by
      simpa [cutRuleGraph, cutRule] using this
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ by rw [h]; exact ⟨by simp [cutRule], hs, hgd, rfl⟩⟩

def contractionRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y Γ p d. ∃ y' < y, ∃ s < y, !multisetAddSingletonDef s Γ p ∧ !pair₅Def y' s 2 Γ p d ∧ y = y' + 1”

instance contractionRule.defined :
    𝚺ᴬ₀-Function₃ (contractionRule : V → V → V → V) via contractionRuleGraph := .mk fun v ↦ by
  have hs : v 1 +ₘ ⦃v 2⦄ₘ < contractionRule (v 1) (v 2) (v 3) :=
    le_iff_lt_succ.mp (le_pair_left _ _)
  suffices (⟪v 1 +ₘ ⦃v 2⦄ₘ, 2, v 1, v 2, v 3⟫ < v 0 ∧ v 1 +ₘ ⦃v 2⦄ₘ < v 0 ∧
      v 0 = contractionRule (v 1) (v 2) (v 3)) ↔ v 0 = contractionRule (v 1) (v 2) (v 3) by
    simpa [contractionRuleGraph, contractionRule] using this
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ by rw [h]; exact ⟨by simp [contractionRule], hs, rfl⟩⟩

def wkRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y Γ p d. ∃ y' < y, ∃ s < y, !multisetAddSingletonDef s Γ p ∧ !pair₅Def y' s 3 Γ p d ∧ y = y' + 1”

instance wkRule.defined : 𝚺ᴬ₀-Function₃ (wkRule : V → V → V → V) via wkRuleGraph := .mk fun v ↦ by
  have hs : v 1 +ₘ ⦃v 2⦄ₘ < wkRule (v 1) (v 2) (v 3) := le_iff_lt_succ.mp (le_pair_left _ _)
  suffices (⟪v 1 +ₘ ⦃v 2⦄ₘ, 3, v 1, v 2, v 3⟫ < v 0 ∧ v 1 +ₘ ⦃v 2⦄ₘ < v 0 ∧
      v 0 = wkRule (v 1) (v 2) (v 3)) ↔ v 0 = wkRule (v 1) (v 2) (v 3) by
    simpa [wkRuleGraph, wkRule] using this
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ by rw [h]; exact ⟨by simp [wkRule], hs, rfl⟩⟩

def verumRuleGraph : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “y. ∃ y' < y, ∃ s < y, ∃ vrm < s, !qqVerumDef vrm ∧ !multisetSingletonDef s vrm ∧
    !pair₃Def y' s 4 0 ∧ y = y' + 1”

instance verumRule.defined : 𝚺ᴬ₀-Function₀ (verumRule : V) via verumRuleGraph := .mk fun v ↦ by
  have hs : (⦃^⊤⦄ₘ : V) < verumRule := le_iff_lt_succ.mp (le_pair_left _ _)
  have hv : (^⊤ : V) < ⦃^⊤⦄ₘ :=
    lt_of_le_of_lt (le_pair_left _ 1) (lt_of_mem (IsMultiset.mem_singleton_iff.mpr rfl))
  suffices (⟪⦃^⊤⦄ₘ, 4, 0⟫ < v 0 ∧ ⦃^⊤⦄ₘ < v 0 ∧ ^⊤ < ⦃^⊤⦄ₘ ∧ v 0 = verumRule) ↔ v 0 = verumRule by
    simpa [verumRuleGraph, verumRule] using this
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ by rw [h]; exact ⟨by simp [verumRule], hs, hv, rfl⟩⟩

def orRuleGraph : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “y Γ p q d. ∃ y' < y, ∃ s < y, ∃ pq < s, !qqOrDef pq p q ∧ !multisetAddSingletonDef s Γ pq ∧
    !pair₆Def y' s 5 Γ p q d ∧ y = y' + 1”

instance orRule.defined : 𝚺ᴬ₀-Function₄ (orRule : V → V → V → V → V) via orRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ ⦃v 2 ^⋎ v 3⦄ₘ < orRule (v 1) (v 2) (v 3) (v 4) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    suffices (⟪v 1 +ₘ ⦃v 2 ^⋎ v 3⦄ₘ, 5, v 1, v 2, v 3, v 4⟫ < v 0 ∧ v 1 +ₘ ⦃v 2 ^⋎ v 3⦄ₘ < v 0 ∧
        v 2 ^⋎ v 3 < v 1 +ₘ ⦃v 2 ^⋎ v 3⦄ₘ ∧ v 0 = orRule (v 1) (v 2) (v 3) (v 4)) ↔
        v 0 = orRule (v 1) (v 2) (v 3) (v 4) by
      simpa [orRuleGraph, orRule, numeral_eq_natCast] using this
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
      fun h ↦ by rw [h]; exact ⟨by simp [orRule], hs, lt_union_singleton _ _, rfl⟩⟩

def andRuleGraph : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “y Γ p q dp dq. ∃ y' < y, ∃ s < y, ∃ pq < s, !qqAndDef pq p q ∧ !multisetAddSingletonDef s Γ pq ∧
    ∃ pq' < y, !pairDef pq' p q ∧ !pair₆Def y' s 6 Γ pq' dp dq ∧ y = y' + 1”

instance andRule.defined : 𝚺ᴬ₀-Function₅ (andRule : V → V → V → V → V → V) via andRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ < andRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    have hpq : ⟪v 2, v 3⟫ < andRule (v 1) (v 2) (v 3) (v 4) (v 5) := second_lt_rule
    suffices (⟪v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ, 6, v 1, ⟪v 2, v 3⟫, v 4, v 5⟫ < v 0 ∧
        v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ < v 0 ∧ v 2 ^⋏ v 3 < v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ ∧ ⟪v 2, v 3⟫ < v 0 ∧
        v 0 = andRule (v 1) (v 2) (v 3) (v 4) (v 5)) ↔
        v 0 = andRule (v 1) (v 2) (v 3) (v 4) (v 5) by
      simpa [andRuleGraph, andRule, numeral_eq_natCast] using this
    exact ⟨fun ⟨_, _, _, _, h⟩ ↦ h,
      fun h ↦ by rw [h]; exact ⟨by simp [andRule], hs, lt_union_singleton _ _, hpq, rfl⟩⟩

def allRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y Γ p d. ∃ y' < y, ∃ s < y, ∃ ap < s, !qqAllDef ap p ∧ !multisetAddSingletonDef s Γ ap ∧
    !pair₅Def y' s 7 Γ p d ∧ y = y' + 1”

instance allRule.defined : 𝚺ᴬ₀-Function₃ (allRule : V → V → V → V) via allRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ ⦃^∀ v 2⦄ₘ < allRule (v 1) (v 2) (v 3) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    suffices (⟪v 1 +ₘ ⦃^∀ v 2⦄ₘ, 7, v 1, v 2, v 3⟫ < v 0 ∧ v 1 +ₘ ⦃^∀ v 2⦄ₘ < v 0 ∧
        ^∀ v 2 < v 1 +ₘ ⦃^∀ v 2⦄ₘ ∧ v 0 = allRule (v 1) (v 2) (v 3)) ↔
        v 0 = allRule (v 1) (v 2) (v 3) by
      simpa [allRuleGraph, allRule, numeral_eq_natCast] using this
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
      fun h ↦ by rw [h]; exact ⟨by simp [allRule], hs, lt_union_singleton _ _, rfl⟩⟩

def exsRuleGraph : 𝚺ᴬ₀.Semisentence 5 := .mkSigma
  “y Γ p t d. ∃ y' < y, ∃ s < y, ∃ ep < s, !qqExsDef ep p ∧ !multisetAddSingletonDef s Γ ep ∧
    !pair₆Def y' s 8 Γ p t d ∧ y = y' + 1”

instance exsRule.defined : 𝚺ᴬ₀-Function₄ (exsRule : V → V → V → V → V) via exsRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ ⦃^∃ v 2⦄ₘ < exsRule (v 1) (v 2) (v 3) (v 4) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    suffices (⟪v 1 +ₘ ⦃^∃ v 2⦄ₘ, 8, v 1, v 2, v 3, v 4⟫ < v 0 ∧ v 1 +ₘ ⦃^∃ v 2⦄ₘ < v 0 ∧
        ^∃ v 2 < v 1 +ₘ ⦃^∃ v 2⦄ₘ ∧ v 0 = exsRule (v 1) (v 2) (v 3) (v 4)) ↔
        v 0 = exsRule (v 1) (v 2) (v 3) (v 4) by
      simpa [exsRuleGraph, exsRule, numeral_eq_natCast] using this
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h,
      fun h ↦ by rw [h]; exact ⟨by simp [exsRule], hs, lt_union_singleton _ _, rfl⟩⟩

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (wkRule : V → V → V → V) := .of_zero wkRule.defined.to_definable

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₄ (orRule : V → V → V → V → V) := .of_zero orRule.defined.to_definable

@[simp] lemma k_lt_idRule (k r v : V) : k < idRule k r v := first_lt_rule
@[simp] lemma r_lt_idRule (k r v : V) : r < idRule k r v := second_lt_rule
@[simp] lemma v_lt_idRule (k r v : V) : v < idRule k r v := third_lt_rule

@[simp] lemma Γ_lt_cutRule (Γ Δ p d₁ d₂ : V) : Γ < cutRule Γ Δ p d₁ d₂ :=
  lt_of_le_of_lt (le_pair_left _ _) first_lt_rule
@[simp] lemma Δ_lt_cutRule (Γ Δ p d₁ d₂ : V) : Δ < cutRule Γ Δ p d₁ d₂ :=
  lt_of_le_of_lt (le_pair_right _ _) first_lt_rule
@[simp] lemma p_lt_cutRule (Γ Δ p d₁ d₂ : V) : p < cutRule Γ Δ p d₁ d₂ := second_lt_rule
@[simp] lemma d₁_lt_cutRule (Γ Δ p d₁ d₂ : V) : d₁ < cutRule Γ Δ p d₁ d₂ := third_lt_rule₄
@[simp] lemma d₂_lt_cutRule (Γ Δ p d₁ d₂ : V) : d₂ < cutRule Γ Δ p d₁ d₂ := fourth_lt_rule

@[simp] lemma Γ_lt_contractionRule (Γ p d : V) : Γ < contractionRule Γ p d := first_lt_rule
@[simp] lemma p_lt_contractionRule (Γ p d : V) : p < contractionRule Γ p d := second_lt_rule
@[simp] lemma d_lt_contractionRule (Γ p d : V) : d < contractionRule Γ p d := third_lt_rule

@[simp] lemma Γ_lt_wkRule (Γ p d : V) : Γ < wkRule Γ p d := first_lt_rule
@[simp] lemma p_lt_wkRule (Γ p d : V) : p < wkRule Γ p d := second_lt_rule
@[simp] lemma d_lt_wkRule (Γ p d : V) : d < wkRule Γ p d := third_lt_rule

@[simp] lemma Γ_lt_orRule (Γ p q d : V) : Γ < orRule Γ p q d := first_lt_rule
@[simp] lemma p_lt_orRule (Γ p q d : V) : p < orRule Γ p q d := second_lt_rule
@[simp] lemma q_lt_orRule (Γ p q d : V) : q < orRule Γ p q d := third_lt_rule₄
@[simp] lemma d_lt_orRule (Γ p q d : V) : d < orRule Γ p q d := fourth_lt_rule

@[simp] lemma Γ_lt_andRule (Γ p q dp dq : V) : Γ < andRule Γ p q dp dq := first_lt_rule
@[simp] lemma p_lt_andRule (Γ p q dp dq : V) : p < andRule Γ p q dp dq :=
  lt_of_le_of_lt (le_pair_left _ _) second_lt_rule
@[simp] lemma q_lt_andRule (Γ p q dp dq : V) : q < andRule Γ p q dp dq :=
  lt_of_le_of_lt (le_pair_right _ _) second_lt_rule
@[simp] lemma dp_lt_andRule (Γ p q dp dq : V) : dp < andRule Γ p q dp dq := third_lt_rule₄
@[simp] lemma dq_lt_andRule (Γ p q dp dq : V) : dq < andRule Γ p q dp dq := fourth_lt_rule

@[simp] lemma Γ_lt_allRule (Γ p d : V) : Γ < allRule Γ p d := first_lt_rule
@[simp] lemma p_lt_allRule (Γ p d : V) : p < allRule Γ p d := second_lt_rule
@[simp] lemma d_lt_allRule (Γ p d : V) : d < allRule Γ p d := third_lt_rule

@[simp] lemma Γ_lt_exsRule (Γ p t d : V) : Γ < exsRule Γ p t d := first_lt_rule
@[simp] lemma p_lt_exsRule (Γ p t d : V) : p < exsRule Γ p t d := second_lt_rule
@[simp] lemma t_lt_exsRule (Γ p t d : V) : t < exsRule Γ p t d := third_lt_rule₄
@[simp] lemma d_lt_exsRule (Γ p t d : V) : d < exsRule Γ p t d := fourth_lt_rule

@[simp] lemma fstIdx_idRule (k r v : V) :
    fstIdx (idRule k r v) = ⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ := by simp [fstIdx, idRule]
@[simp] lemma fstIdx_cutRule (Γ Δ p d₁ d₂ : V) :
    fstIdx (cutRule Γ Δ p d₁ d₂) = Γ +ₘ Δ := by simp [fstIdx, cutRule]
@[simp] lemma fstIdx_contractionRule (Γ p d : V) :
    fstIdx (contractionRule Γ p d) = Γ +ₘ ⦃p⦄ₘ := by simp [fstIdx, contractionRule]
@[simp] lemma fstIdx_wkRule (Γ p d : V) :
    fstIdx (wkRule Γ p d) = Γ +ₘ ⦃p⦄ₘ := by simp [fstIdx, wkRule]
@[simp] lemma fstIdx_verumRule :
    fstIdx (verumRule : V) = ⦃^⊤⦄ₘ := by simp [fstIdx, verumRule]
@[simp] lemma fstIdx_orRule (Γ p q d : V) :
    fstIdx (orRule Γ p q d) = Γ +ₘ ⦃p ^⋎ q⦄ₘ := by simp [fstIdx, orRule]
@[simp] lemma fstIdx_andRule (Γ p q dp dq : V) :
    fstIdx (andRule Γ p q dp dq) = Γ +ₘ ⦃p ^⋏ q⦄ₘ := by simp [fstIdx, andRule]
@[simp] lemma fstIdx_allRule (Γ p d : V) :
    fstIdx (allRule Γ p d) = Γ +ₘ ⦃^∀ p⦄ₘ := by simp [fstIdx, allRule]
@[simp] lemma fstIdx_exsRule (Γ p t d : V) :
    fstIdx (exsRule Γ p t d) = Γ +ₘ ⦃^∃ p⦄ₘ := by simp [fstIdx, exsRule]

end graphs

/-! ### Fixed point for LK derivations -/

namespace Derivation

variable (L)

def Phi (C : Set V) (d : V) : Prop :=
  IsFormulaMultiset L (fstIdx d) ∧
  ( (∃ k < d, ∃ r < d, ∃ v < d, d = idRule k r v) ∨
    (∃ Γ < d, ∃ Δ < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
      d = cutRule Γ Δ p d₁ d₂ ∧ IsMultiset Γ ∧ IsMultiset Δ ∧
        (fstIdx d₁ = Γ +ₘ ⦃p⦄ₘ ∧ d₁ ∈ C) ∧ (fstIdx d₂ = Δ +ₘ ⦃neg L p⦄ₘ ∧ d₂ ∈ C)) ∨
    (∃ Γ < d, ∃ p < d, ∃ d' < d,
      d = contractionRule Γ p d' ∧ IsMultiset Γ ∧
        fstIdx d' = (Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ < d, ∃ p < d, ∃ d' < d,
      d = wkRule Γ p d' ∧ IsMultiset Γ ∧ fstIdx d' = Γ ∧ d' ∈ C) ∨
    (d = verumRule) ∨
    (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ d' < d,
      d = orRule Γ p q d' ∧ IsMultiset Γ ∧
        fstIdx d' = (Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
      d = andRule Γ p q dp dq ∧ IsMultiset Γ ∧
        (fstIdx dp = Γ +ₘ ⦃p⦄ₘ ∧ dp ∈ C) ∧ (fstIdx dq = Γ +ₘ ⦃q⦄ₘ ∧ dq ∈ C)) ∨
    (∃ Γ < d, ∃ p < d, ∃ d' < d,
      d = allRule Γ p d' ∧ IsMultiset Γ ∧
        fstIdx d' = multisetShift L Γ +ₘ ⦃free L p⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ < d, ∃ p < d, ∃ t < d, ∃ d' < d,
      d = exsRule Γ p t d' ∧ IsMultiset Γ ∧ IsTerm L t ∧
        fstIdx d' = Γ +ₘ ⦃substs1 L t p⦄ₘ ∧ d' ∈ C) )

noncomputable def blueprint : Fixpoint.Blueprint 0 := ⟨.mkDelta
  (.mkSigma “d C.
    (∃ fst <⁺ d, !fstIdxDef fst d ∧ !(isFormulaMultiset L).sigma fst) ∧
    ( (∃ k < d, ∃ r < d, ∃ v < d, !idRuleGraph d k r v) ∨
      (∃ Γ < d, ∃ Δ < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        !cutRuleGraph d Γ Δ p d₁ d₂ ∧ !isMultisetDef Γ ∧ !isMultisetDef Δ ∧
        (∃ c <⁺ d₁, !fstIdxDef c d₁ ∧ !multisetAddSingletonDef c Γ p ∧ d₁ ∈ C) ∧
        (∃ c <⁺ d₂, !fstIdxDef c d₂ ∧ ∃ np, !(negGraph L) np p ∧
          !multisetAddSingletonDef c Δ np ∧ d₂ ∈ C)) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !contractionRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧
        ∃ c <⁺ d', !fstIdxDef c d' ∧ ∃ c', !multisetAddSingletonDef c' Γ p ∧
          !multisetAddSingletonDef c c' p ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !wkRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧ !fstIdxDef Γ d' ∧ d' ∈ C) ∨
      (!verumRuleGraph d) ∨
      (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ d' < d,
        !orRuleGraph d Γ p q d' ∧ !isMultisetDef Γ ∧
        ∃ c <⁺ d', !fstIdxDef c d' ∧ ∃ c', !multisetAddSingletonDef c' Γ p ∧
          !multisetAddSingletonDef c c' q ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andRuleGraph d Γ p q dp dq ∧ !isMultisetDef Γ ∧
        (∃ c <⁺ dp, !fstIdxDef c dp ∧ !multisetAddSingletonDef c Γ p ∧ dp ∈ C) ∧
        (∃ c <⁺ dq, !fstIdxDef c dq ∧ !multisetAddSingletonDef c Γ q ∧ dq ∈ C)) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !allRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧
        ∃ c <⁺ d', !fstIdxDef c d' ∧ ∃ sg, !(multisetShiftGraph L) sg Γ ∧
          ∃ fp, !(freeGraph L) fp p ∧ !multisetAddSingletonDef c sg fp ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ t < d, ∃ d' < d,
        !exsRuleGraph d Γ p t d' ∧ !isMultisetDef Γ ∧ !(isSemiterm L).sigma 0 t ∧
        ∃ c <⁺ d', !fstIdxDef c d' ∧ ∃ pt, !(substs1Graph L) pt t p ∧
          !multisetAddSingletonDef c Γ pt ∧ d' ∈ C) )”)
  (.mkPi “d C.
    (∀ fst <⁺ d, !fstIdxDef fst d → !(isFormulaMultiset L).pi fst) ∧
    ( (∃ k < d, ∃ r < d, ∃ v < d, !idRuleGraph d k r v) ∨
      (∃ Γ < d, ∃ Δ < d, ∃ p < d, ∃ d₁ < d, ∃ d₂ < d,
        !cutRuleGraph d Γ Δ p d₁ d₂ ∧ !isMultisetDef Γ ∧ !isMultisetDef Δ ∧
        (∀ c <⁺ d₁, !fstIdxDef c d₁ → !multisetAddSingletonDef c Γ p ∧ d₁ ∈ C) ∧
        (∀ c <⁺ d₂, !fstIdxDef c d₂ → ∀ np, !(negGraph L) np p →
          !multisetAddSingletonDef c Δ np ∧ d₂ ∈ C)) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !contractionRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧
        ∀ c <⁺ d', !fstIdxDef c d' → ∀ c', !multisetAddSingletonDef c' Γ p →
          !multisetAddSingletonDef c c' p ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !wkRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧ !fstIdxDef Γ d' ∧ d' ∈ C) ∨
      (!verumRuleGraph d) ∨
      (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ d' < d,
        !orRuleGraph d Γ p q d' ∧ !isMultisetDef Γ ∧
        ∀ c <⁺ d', !fstIdxDef c d' → ∀ c', !multisetAddSingletonDef c' Γ p →
          !multisetAddSingletonDef c c' q ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ q < d, ∃ dp < d, ∃ dq < d,
        !andRuleGraph d Γ p q dp dq ∧ !isMultisetDef Γ ∧
        (∀ c <⁺ dp, !fstIdxDef c dp → !multisetAddSingletonDef c Γ p ∧ dp ∈ C) ∧
        (∀ c <⁺ dq, !fstIdxDef c dq → !multisetAddSingletonDef c Γ q ∧ dq ∈ C)) ∨
      (∃ Γ < d, ∃ p < d, ∃ d' < d,
        !allRuleGraph d Γ p d' ∧ !isMultisetDef Γ ∧
        ∀ c <⁺ d', !fstIdxDef c d' → ∀ sg, !(multisetShiftGraph L) sg Γ →
          ∀ fp, !(freeGraph L) fp p → !multisetAddSingletonDef c sg fp ∧ d' ∈ C) ∨
      (∃ Γ < d, ∃ p < d, ∃ t < d, ∃ d' < d,
        !exsRuleGraph d Γ p t d' ∧ !isMultisetDef Γ ∧ !(isSemiterm L).pi 0 t ∧
        ∀ c <⁺ d', !fstIdxDef c d' → ∀ pt, !(substs1Graph L) pt t p →
          !multisetAddSingletonDef c Γ pt ∧ d' ∈ C) )”)⟩

lemma Phi_definable :
    𝚫ᴬ₁.Defined (fun v : Fin 2 → V ↦ Phi L {x | x ∈ v 1} (v 0)) (blueprint L).core := .mk <| by
  constructor
  · intro v
    simp [blueprint, forall_le_eq_iff]
  · intro v; simp [blueprint, Phi, eq_comm (b := fstIdx _)]

variable {C C' : Set V} {d : V}

lemma Phi.mono (hC : ∀ ⦃e⦄, e ∈ C → e < d → e ∈ C') (h : Phi L C d) :
    Phi L C' d := by
  apply And.imp_right _ h
  repeat' first | exact id | apply Or.imp | (apply Exists.imp; intro)
  all_goals
    simp only [and_imp]
    grind

def construction : Fixpoint.Construction V (blueprint L) where
  Φ := fun _ ↦ Phi L
  defined := Phi_definable L
  monotone h := Phi.mono L fun _ he _ ↦ h he

instance : (construction L).StrongFinite V where
  strong_finite := Phi.mono L fun _ he hlt ↦ ⟨he, hlt⟩

end Derivation

variable (L)

def Derivation : V → Prop := (Derivation.construction L).Fixpoint ![]

def DerivationOf (d s : V) : Prop := fstIdx d = s ∧ Derivation L d

def Derivable (s : V) : Prop := ∃ d, DerivationOf L d s

noncomputable def derivation : 𝚫ᴬ₁.Semisentence 1 := (Derivation.blueprint L).fixpointDefΔ₁

noncomputable def derivationOf : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “d s. !fstIdxDef s d ∧ !(derivation L).sigma d”)
  (.mkPi “d s. !fstIdxDef s d ∧ !(derivation L).pi d”)

noncomputable def derivable : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “Γ. ∃ d, !(derivationOf L).sigma d Γ”

variable {L}

section definability

instance Derivation.defined : 𝚫ᴬ₁-Predicate[V] Derivation L via derivation L :=
  (Derivation.construction L).fixpoint_definedΔ₁

instance Derivation.definable : 𝚫ᴬ₁-Predicate[V] Derivation L := Derivation.defined.to_definable

instance Derivation.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] Derivation L :=
  Derivation.definable.of_deltaOne

instance DerivationOf.defined : 𝚫ᴬ₁-Relation[V] DerivationOf L via derivationOf L := .mk
  ⟨fun v ↦ by simp [derivationOf],
   fun v ↦ by simp [derivationOf, DerivationOf, eq_comm (b := fstIdx (v 0))]⟩

instance DerivationOf.definable : 𝚫ᴬ₁-Relation[V] DerivationOf L :=
  DerivationOf.defined.to_definable

instance DerivationOf.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Relation[V] DerivationOf L :=
  DerivationOf.definable.of_deltaOne

instance Derivable.defined : 𝚺ᴬ₁-Predicate[V] Derivable L via derivable L :=
  .mk fun v ↦ by simp [derivable, Derivable]

instance Derivable.definable : 𝚺ᴬ₁-Predicate[V] Derivable L := Derivable.defined.to_definable

instance Derivable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Derivable L := Derivable.definable

end definability

namespace Derivation

variable {d s : V}

lemma case_iff :
    Derivation L d ↔
    IsFormulaMultiset L (fstIdx d) ∧
    ( (∃ k r v, d = idRule k r v) ∨
      (∃ Γ Δ p d₁ d₂, d = cutRule Γ Δ p d₁ d₂ ∧ IsMultiset Γ ∧ IsMultiset Δ ∧
        DerivationOf L d₁ (Γ +ₘ ⦃p⦄ₘ) ∧ DerivationOf L d₂ (Δ +ₘ ⦃neg L p⦄ₘ)) ∨
      (∃ Γ p d', d = contractionRule Γ p d' ∧ IsMultiset Γ ∧
        DerivationOf L d' ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ)) ∨
      (∃ Γ p d', d = wkRule Γ p d' ∧ IsMultiset Γ ∧ DerivationOf L d' Γ) ∨
      (d = verumRule) ∨
      (∃ Γ p q d', d = orRule Γ p q d' ∧ IsMultiset Γ ∧
        DerivationOf L d' ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ)) ∨
      (∃ Γ p q dp dq, d = andRule Γ p q dp dq ∧ IsMultiset Γ ∧
        DerivationOf L dp (Γ +ₘ ⦃p⦄ₘ) ∧ DerivationOf L dq (Γ +ₘ ⦃q⦄ₘ)) ∨
      (∃ Γ p d', d = allRule Γ p d' ∧ IsMultiset Γ ∧
        DerivationOf L d' (multisetShift L Γ +ₘ ⦃free L p⦄ₘ)) ∨
      (∃ Γ p t d', d = exsRule Γ p t d' ∧ IsMultiset Γ ∧ IsTerm L t ∧
        DerivationOf L d' (Γ +ₘ ⦃substs1 L t p⦄ₘ)) ) := by
  rw [(show Derivation L d ↔ Phi L {z | Derivation L z} d from (construction L).case)]
  apply and_congr_right'
  simp only [← exists_and_left, Set.mem_ofPred_eq, DerivationOf]
  repeat' first | rfl | apply or_congr
  all_goals
    repeat' apply exists_congr; intro
    constructor
    · tauto
    · intro h
      first | rw [h.1] at * | rw [h] at *
      simp_all

alias ⟨case, _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation.mk⟩ := case_iff

lemma isFormulaMultiset (h : Derivation L d) : IsFormulaMultiset L (fstIdx d) :=
  h.case.1

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.DerivationOf.isFormulaMultiset
    (h : DerivationOf L d s) : IsFormulaMultiset L s := by
  simpa [h.1] using h.2.isFormulaMultiset

section

variable {P Q : V → V → Prop}

/-- An induction step on a derivation code and its end sequent. Each premise satisfies
`Q`, and the conclusion satisfies `P`. -/
lemma inductionStep (hd : Derivation L d)
    (ih : ∀ e < d, Derivation L e → Q e (fstIdx e))
    (hid : ∀ k r v, L.IsRel k r → IsTermVec L k v →
      P (idRule k r v) (⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ))
    (hcut : ∀ Γ Δ p a b, IsFormulaMultiset L Γ → IsFormulaMultiset L Δ → IsFormula L p →
      Q a (Γ +ₘ ⦃p⦄ₘ) → Q b (Δ +ₘ ⦃neg L p⦄ₘ) → P (cutRule Γ Δ p a b) (Γ +ₘ Δ))
    (hcontr : ∀ Γ p e, IsFormulaMultiset L Γ → IsFormula L p →
      Q e ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ) → P (contractionRule Γ p e) (Γ +ₘ ⦃p⦄ₘ))
    (hwk : ∀ Γ p e, IsFormulaMultiset L Γ → IsFormula L p → Q e Γ →
      P (wkRule Γ p e) (Γ +ₘ ⦃p⦄ₘ))
    (htrue : P verumRule ⦃^⊤⦄ₘ)
    (hor : ∀ Γ p q e, IsFormulaMultiset L Γ → IsFormula L p → IsFormula L q →
      Q e ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ) → P (orRule Γ p q e) (Γ +ₘ ⦃p ^⋎ q⦄ₘ))
    (hand : ∀ Γ p q a b, IsFormulaMultiset L Γ → IsFormula L p → IsFormula L q →
      Q a (Γ +ₘ ⦃p⦄ₘ) → Q b (Γ +ₘ ⦃q⦄ₘ) → P (andRule Γ p q a b) (Γ +ₘ ⦃p ^⋏ q⦄ₘ))
    (hall : ∀ Γ p e, IsFormulaMultiset L Γ → IsSemiformula L 1 p →
      Q e (multisetShift L Γ +ₘ ⦃free L p⦄ₘ) → P (allRule Γ p e) (Γ +ₘ ⦃^∀ p⦄ₘ))
    (hexs : ∀ Γ p t e, IsFormulaMultiset L Γ → IsSemiformula L 1 p → IsTerm L t →
      Q e (Γ +ₘ ⦃substs1 L t p⦄ₘ) → P (exsRule Γ p t e) (Γ +ₘ ⦃^∃ p⦄ₘ)) :
    P d (fstIdx d) := by
  have step {e s : V} (he : DerivationOf L e s) (hlt : e < d) : Q e s :=
    he.1 ▸ ih e hlt he.2
  obtain ⟨hs, h⟩ := hd.case
  rcases h with ⟨k, r, v, rfl⟩ | ⟨Γ, Δ, p, a, b, rfl, hΓ, hΔ, ha, hb⟩ |
    ⟨Γ, p, e, rfl, hΓ, he⟩ | ⟨Γ, p, e, rfl, hΓ, he⟩ | rfl |
    ⟨Γ, p, q, e, rfl, hΓ, he⟩ | ⟨Γ, p, q, a, b, rfl, hΓ, ha, hb⟩ |
    ⟨Γ, p, e, rfl, hΓ, he⟩ | ⟨Γ, p, t, e, rfl, hΓ, ht, he⟩
  · obtain ⟨hr, hv⟩ := IsSemiformula.rel.mp (hs.2 (^rel k r v) (by simp))
    simpa using hid k r v hr hv
  · simpa using hcut Γ Δ p a b (ha.isFormulaMultiset.of_union_left hΓ)
      (hb.isFormulaMultiset.of_union_left hΔ) ha.isFormulaMultiset.of_union_singleton_right
      (step ha (by simp)) (step hb (by simp))
  · rw [fstIdx_contractionRule] at hs ⊢
    exact hcontr Γ p e (hs.of_union_left hΓ) hs.of_union_singleton_right (step he (by simp))
  · rw [fstIdx_wkRule] at hs ⊢
    exact hwk Γ p e (hs.of_union_left hΓ) hs.of_union_singleton_right (step he (by simp))
  · simpa using htrue
  · rw [fstIdx_orRule] at hs ⊢
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hs.of_union_singleton_right
    exact hor Γ p q e (hs.of_union_left hΓ) hp hq (step he (by simp))
  · rw [fstIdx_andRule] at hs ⊢
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hs.of_union_singleton_right
    exact hand Γ p q a b (hs.of_union_left hΓ) hp hq (step ha (by simp)) (step hb (by simp))
  · rw [fstIdx_allRule] at hs ⊢
    exact hall Γ p e (hs.of_union_left hΓ) (by simpa using hs.of_union_singleton_right)
      (step he (by simp))
  · rw [fstIdx_exsRule] at hs ⊢
    exact hexs Γ p t e (hs.of_union_left hΓ) (by simpa using hs.of_union_singleton_right)
      ht (step he (by simp))

end

variable {k r v Γ Δ p q t d₁ d₂ dp dq : V}

lemma idRule (hr : L.IsRel k r) (hv : IsTermVec L k v) :
    Derivation L (idRule k r v) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_idRule]
      exact (IsFormulaMultiset.singleton (IsSemiformula.rel.mpr ⟨hr, hv⟩)).union
        (IsFormulaMultiset.singleton (IsSemiformula.nrel.mpr ⟨hr, hv⟩)),
     by disj 1; exact ⟨k, r, v, rfl⟩⟩

lemma cutRule (hΓ : IsMultiset Γ) (hΔ : IsMultiset Δ)
    (hd₁ : DerivationOf L d₁ (Γ +ₘ ⦃p⦄ₘ)) (hd₂ : DerivationOf L d₂ (Δ +ₘ ⦃neg L p⦄ₘ)) :
    Derivation L (cutRule Γ Δ p d₁ d₂) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_cutRule]
      exact (hd₁.isFormulaMultiset.of_union_left hΓ).union (hd₂.isFormulaMultiset.of_union_left hΔ),
     by disj 2; exact ⟨Γ, Δ, p, d₁, d₂, rfl, hΓ, hΔ, hd₁, hd₂⟩⟩

lemma contractionRule (hΓ : IsMultiset Γ)
    (hd : DerivationOf L d ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ)) :
    Derivation L (contractionRule Γ p d) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_contractionRule]
      exact hd.isFormulaMultiset.of_union_left
        (IsMultiset.union_isMultiset hΓ (IsMultiset.singleton_isMultiset p)),
     by disj 3; exact ⟨Γ, p, d, rfl, hΓ, hd⟩⟩

lemma wkRule (hp : IsFormula L p) (hd : DerivationOf L d Γ) :
    Derivation L (wkRule Γ p d) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_wkRule]
      exact hd.isFormulaMultiset.union (IsFormulaMultiset.singleton hp),
     by disj 4; exact ⟨Γ, p, d, rfl, hd.isFormulaMultiset.1, hd⟩⟩

lemma verumRule : Derivation L (verumRule : V) :=
  Bootstrapping.Derivation.mk
    ⟨by rw [fstIdx_verumRule]; exact IsFormulaMultiset.singleton (by simp),
     by disj 5; rfl⟩

lemma orRule (hΓ : IsMultiset Γ)
    (hd : DerivationOf L d ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ)) :
    Derivation L (orRule Γ p q d) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_orRule]
      have h1 := hd.isFormulaMultiset.of_union_left
        (IsMultiset.union_isMultiset hΓ (IsMultiset.singleton_isMultiset p))
      have hq : IsFormula L q :=
        hd.isFormulaMultiset.of_union_singleton_right
      have hp : IsFormula L p :=
        h1.of_union_singleton_right
      exact (h1.of_union_left hΓ).union (IsFormulaMultiset.singleton (by simp [hp, hq])),
     by disj 6; exact ⟨Γ, p, q, d, rfl, hΓ, hd⟩⟩

lemma andRule (hΓ : IsMultiset Γ)
    (hdp : DerivationOf L dp (Γ +ₘ ⦃p⦄ₘ)) (hdq : DerivationOf L dq (Γ +ₘ ⦃q⦄ₘ)) :
    Derivation L (andRule Γ p q dp dq) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_andRule]
      have hp : IsFormula L p :=
        hdp.isFormulaMultiset.of_union_singleton_right
      have hq : IsFormula L q :=
        hdq.isFormulaMultiset.of_union_singleton_right
      exact (hdp.isFormulaMultiset.of_union_left hΓ).union
        (IsFormulaMultiset.singleton (by simp [hp, hq])),
     by disj 7; exact ⟨Γ, p, q, dp, dq, rfl, hΓ, hdp, hdq⟩⟩

lemma allRule (hΓ : IsFormulaMultiset L Γ) (hp : IsSemiformula L 1 p)
    (hd : DerivationOf L d (multisetShift L Γ +ₘ ⦃free L p⦄ₘ)) :
    Derivation L (allRule Γ p d) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_allRule]
      exact hΓ.union (IsFormulaMultiset.singleton (by simp [hp])),
     by disj 8; exact ⟨Γ, p, d, rfl, hΓ.1, hd⟩⟩

lemma exsRule (hΓ : IsMultiset Γ) (hp : IsSemiformula L 1 p) (ht : IsTerm L t)
    (hd : DerivationOf L d (Γ +ₘ ⦃substs1 L t p⦄ₘ)) :
    Derivation L (exsRule Γ p t d) :=
  Bootstrapping.Derivation.mk
    ⟨by
      rw [fstIdx_exsRule]
      exact (hd.isFormulaMultiset.of_union_left hΓ).union
        (IsFormulaMultiset.singleton (by simp [hp])),
     by disj 9; exact ⟨Γ, p, t, d, rfl, hΓ, ht, hd⟩⟩

end Derivation

end FFL.FirstOrder.Arithmetic.Bootstrapping
