module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Shift
public import Foundation.FirstOrder.Arithmetic.HFS.Multiset

/-!
# Arithmetic coding of LK derivations

This module gives the project-specific arithmetization of the multiset one-sided calculus in
`Foundation.FirstOrder.LK.Basic`. The coding and its bounded definability arguments are original
to this formalization.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FirstOrder.Arithmetic.Bootstrapping

/-! ### Formula multisets and multiset operations -/

section formulaMultiset

variable (L)

def IsFormulaMultiset (s : V) : Prop := IsMultiset s ∧ ∀ p ∈ domain s, IsFormula L p

noncomputable def isFormulaMultiset : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “s. !isMultisetDef s ∧ ∃ d <⁺ 2 * s, !domainDef d s ∧
    ∀ p ∈' d, !(isSemiformula L).sigma 0 p”)
  (.mkPi “s. !isMultisetDef s ∧ ∀ d <⁺ 2 * s, !domainDef d s →
    ∀ p ∈' d, !(isSemiformula L).pi 0 p”)

def IsSentenceMultiset (s : V) : Prop := IsMultiset s ∧ ∀ p ∈ domain s, IsSentence L p

noncomputable def isSentenceMultiset : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “s. !isMultisetDef s ∧ ∃ d <⁺ 2 * s, !domainDef d s ∧
    ∀ p ∈' d, !(isSentence L).sigma p”)
  (.mkPi “s. !isMultisetDef s ∧ ∀ d <⁺ 2 * s, !domainDef d s →
    ∀ p ∈' d, !(isSentence L).pi p”)

variable {L}

variable {s : V} {P : V → Prop} in
lemma forall_le_domain_iff :
    (∀ d ≤ 2 * s, d = domain s → P d) ↔ P (domain s) :=
  ⟨fun H ↦ H (domain s) (by simp) rfl, fun h _ _ hd ↦ hd ▸ h⟩

namespace IsFormulaMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsFormulaMultiset L via isFormulaMultiset L := .mk
  ⟨fun v ↦ by simp [isFormulaMultiset, forall_le_domain_iff],
   fun v ↦ by simp [isFormulaMultiset, IsFormulaMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsFormulaMultiset L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsFormulaMultiset L :=
  .of_deltaOne definable

variable {s t p : V}

lemma isMultiset (h : IsFormulaMultiset L s) : IsMultiset s := h.1

lemma mem (h : IsFormulaMultiset L s) (hp : p ∈ domain s) : IsFormula L p := h.2 p hp

@[simp] lemma empty : IsFormulaMultiset L (∅ : V) := ⟨IsMultiset.emptyset, fun _ hp ↦ by simp at hp⟩

@[simp] lemma singleton_iff : IsFormulaMultiset L (⦃p⦄ₘ : V) ↔ IsFormula L p := by
  constructor
  · intro h; exact h.2 p (by simp)
  · intro h
    exact ⟨IsMultiset.singleton_isMultiset p, fun q hq ↦ by
      simpa [show q = p by simpa using hq] using h⟩

lemma singleton (hp : IsFormula L p) : IsFormulaMultiset L (⦃p⦄ₘ : V) :=
  singleton_iff.mpr hp

lemma union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    IsFormulaMultiset L (s +ₘ t) :=
  ⟨IsMultiset.union_isMultiset hs.1 ht.1, fun p hp ↦ by
    rcases (by simpa using hp : p ∈ domain s ∨ p ∈ domain t) with h | h
    · exact hs.2 p h
    · exact ht.2 p h⟩

lemma of_union_left (hs : IsMultiset s) (h : IsFormulaMultiset L (s +ₘ t)) :
    IsFormulaMultiset L s :=
  ⟨hs, fun p hp ↦ h.2 p (by simp [hp])⟩

lemma of_union_right (ht : IsMultiset t) (h : IsFormulaMultiset L (s +ₘ t)) :
    IsFormulaMultiset L t :=
  ⟨ht, fun p hp ↦ h.2 p (by simp [hp])⟩

lemma of_union_singleton_right (h : IsFormulaMultiset L (s +ₘ ⦃p⦄ₘ)) :
    IsFormula L p :=
  singleton_iff.mp (h.of_union_right (IsMultiset.singleton_isMultiset p))

lemma union_iff (hs : IsMultiset s) (ht : IsMultiset t) :
    IsFormulaMultiset L (s +ₘ t) ↔ IsFormulaMultiset L s ∧ IsFormulaMultiset L t :=
  ⟨fun h ↦ ⟨h.of_union_left hs, h.of_union_right ht⟩, fun ⟨h₁, h₂⟩ ↦ h₁.union h₂⟩

lemma dedup (hs : IsFormulaMultiset L s) : IsFormulaMultiset L (IsMultiset.dedup s) :=
  ⟨IsMultiset.dedup_isMultiset s, fun p hp ↦ hs.2 p (by simpa using hp)⟩

lemma sub (hs : IsFormulaMultiset L s) : IsFormulaMultiset L (s -ₘ t) :=
  ⟨IsMultiset.sub_isMultiset s t, fun p hp ↦ hs.2 p (IsMultiset.domain_sub_subset s t hp)⟩

end IsFormulaMultiset

namespace IsSentenceMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsSentenceMultiset L via isSentenceMultiset L := .mk
  ⟨fun v ↦ by simp [isSentenceMultiset, forall_le_domain_iff],
   fun v ↦ by simp [isSentenceMultiset, IsSentenceMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsSentenceMultiset L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsSentenceMultiset L :=
  .of_deltaOne definable

variable {s t p : V}

lemma isFormulaMultiset (h : IsSentenceMultiset L s) : IsFormulaMultiset L s :=
  ⟨h.1, fun p hp ↦ (h.2 p hp).isFormula⟩

@[simp] lemma empty : IsSentenceMultiset L (∅ : V) :=
  ⟨IsMultiset.emptyset, fun _ hp ↦ by simp at hp⟩

@[simp] lemma singleton_iff : IsSentenceMultiset L (⦃p⦄ₘ : V) ↔ IsSentence L p := by
  constructor
  · intro h; exact h.2 p (by simp)
  · intro h
    exact ⟨IsMultiset.singleton_isMultiset p, fun q hq ↦ by
      simpa [show q = p by simpa using hq] using h⟩

lemma union (hs : IsSentenceMultiset L s) (ht : IsSentenceMultiset L t) :
    IsSentenceMultiset L (s +ₘ t) :=
  ⟨IsMultiset.union_isMultiset hs.1 ht.1, fun p hp ↦ by
    rcases (by simpa using hp : p ∈ domain s ∨ p ∈ domain t) with h | h
    · exact hs.2 p h
    · exact ht.2 p h⟩

end IsSentenceMultiset

instance shiftAt_apply.definable (m : V) : 𝚺ᴬ₁-Function₁ (shiftAt L m) := by definability

variable (L)

noncomputable def multisetShift (s : V) : V := IsMultiset.injMap (shift L) s

noncomputable def multisetShiftGraph : 𝚺ᴬ₁.Semisentence 2 :=
  IsMultiset.injMap.graph (shiftGraph L)

noncomputable def multisetShiftAt (m s : V) : V := IsMultiset.injMap (shiftAt L m) s

noncomputable def multisetShiftAtGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u m s. (∀ q ∈' u, ∃ p ∈' s, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ c <⁺ p, !pi₂Def c p ∧
      ∃ y, !(shiftAtGraph L) y m x ∧ !pairDef q y c) ∧
    (∀ p ∈' s, ∃ x <⁺ p, !pi₁Def x p ∧ ∃ c <⁺ p, !pi₂Def c p ∧
      ∃ y, !(shiftAtGraph L) y m x ∧ ∃ q ∈' u, !pairDef q y c)”

noncomputable def multisetNeg (s : V) : V := IsMultiset.injMap (neg L) s

noncomputable def multisetNegGraph : 𝚺ᴬ₁.Semisentence 2 :=
  IsMultiset.injMap.graph (negGraph L)

variable {L}

section multisetMaps

instance multisetShift.defined :
    𝚺ᴬ₁-Function₁[V] multisetShift L via multisetShiftGraph L :=
  IsMultiset.injMap.defined (shift L) (shiftGraph L)

instance multisetShift.definable : 𝚺ᴬ₁-Function₁[V] multisetShift L :=
  multisetShift.defined.to_definable

instance multisetShift.definable' (Γ k) : Γᴬ_[k + 1]-Function₁[V] multisetShift L :=
  multisetShift.definable.of_sigmaOne

private lemma multisetShiftAt_graph (u m s : V) :
    u = multisetShiftAt L m s ↔
      (∀ q ∈ u, ∃ p ∈ s, q = ⟪shiftAt L m (π₁ p), π₂ p⟫) ∧
      (∀ p ∈ s, ⟪shiftAt L m (π₁ p), π₂ p⟫ ∈ u) := by
  constructor
  · rintro rfl
    exact ⟨fun q hq ↦ IsMultiset.mem_injMap_iff.mp hq,
      fun p hp ↦ IsMultiset.mem_injMap_iff.mpr ⟨p, hp, rfl⟩⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro q
    constructor
    · intro hq; exact IsMultiset.mem_injMap_iff.mpr (h₁ q hq)
    · intro hq
      obtain ⟨p, hp, rfl⟩ := IsMultiset.mem_injMap_iff.mp hq
      exact h₂ p hp

instance multisetShiftAt.defined :
    𝚺ᴬ₁-Function₂[V] multisetShiftAt L via multisetShiftAtGraph L :=
  .mk fun v ↦ by simp [multisetShiftAtGraph, multisetShiftAt_graph]

instance multisetShiftAt.definable : 𝚺ᴬ₁-Function₂[V] multisetShiftAt L :=
  multisetShiftAt.defined.to_definable

instance multisetShiftAt.definable' (Γ k) : Γᴬ_[k + 1]-Function₂[V] multisetShiftAt L :=
  multisetShiftAt.definable.of_sigmaOne

instance multisetNeg.defined :
    𝚺ᴬ₁-Function₁[V] multisetNeg L via multisetNegGraph L :=
  IsMultiset.injMap.defined (neg L) (negGraph L)

instance multisetNeg.definable : 𝚺ᴬ₁-Function₁[V] multisetNeg L :=
  multisetNeg.defined.to_definable

instance multisetNeg.definable' (Γ k) : Γᴬ_[k + 1]-Function₁[V] multisetNeg L :=
  multisetNeg.definable.of_sigmaOne

@[simp] lemma multisetShift_empty : multisetShift L (∅ : V) = ∅ := IsMultiset.injMap_empty

@[simp] lemma multisetShift_singleton (p : V) :
    multisetShift L (⦃p⦄ₘ : V) = ⦃shift L p⦄ₘ := IsMultiset.injMap_singleton p

variable {m s t p : V}

lemma multisetShift_union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    multisetShift L (s +ₘ t) = multisetShift L s +ₘ multisetShift L t :=
  IsMultiset.injMap_union hs.1 ht.1 fun x hx y hy hxy ↦ by
    have hfx : IsFormula L x := by
      rcases mem_cup_iff.mp hx with h | h <;> [exact hs.2 x h; exact ht.2 x h]
    have hfy : IsFormula L y := by
      rcases mem_cup_iff.mp hy with h | h <;> [exact hs.2 y h; exact ht.2 y h]
    exact shift_inj hfx.isUFormula hfy.isUFormula hxy

lemma IsFormulaMultiset.multisetShift (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetShift L s) := by
  constructor
  · exact IsMultiset.injMap_isMultiset hs.1 fun x hx y hy ↦
      shift_inj (hs.2 x hx).isUFormula (hs.2 y hy).isUFormula
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_hfsImage_iff.mp (by simpa [Bootstrapping.multisetShift] using hq)
    exact (hs.2 p hp).shift

@[simp] lemma multisetShiftAt_empty (m : V) : multisetShiftAt L m (∅ : V) = ∅ :=
  IsMultiset.injMap_empty

@[simp] lemma multisetShiftAt_singleton (m p : V) :
    multisetShiftAt L m (⦃p⦄ₘ : V) = ⦃shiftAt L m p⦄ₘ :=
  IsMultiset.injMap_singleton p

lemma multisetShiftAt_union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    multisetShiftAt L m (s +ₘ t) = multisetShiftAt L m s +ₘ multisetShiftAt L m t :=
  IsMultiset.injMap_union hs.1 ht.1 fun x hx y hy hxy ↦ by
    have hfx : IsFormula L x := by
      rcases mem_cup_iff.mp hx with h | h <;> [exact hs.2 x h; exact ht.2 x h]
    have hfy : IsFormula L y := by
      rcases mem_cup_iff.mp hy with h | h <;> [exact hs.2 y h; exact ht.2 y h]
    exact shiftAt_inj hfx.isUFormula hfy.isUFormula hxy

lemma multisetShiftAt_union_singleton (hs : IsFormulaMultiset L s)
    (hp : IsFormula L p) :
    multisetShiftAt L m (s +ₘ ⦃p⦄ₘ) = multisetShiftAt L m s +ₘ ⦃shiftAt L m p⦄ₘ := by
  simpa using multisetShiftAt_union hs (IsFormulaMultiset.singleton hp)

lemma IsFormulaMultiset.multisetShiftAt (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetShiftAt L m s) := by
  constructor
  · exact IsMultiset.injMap_isMultiset hs.1 fun x hx y hy ↦
      shiftAt_inj (hs.2 x hx).isUFormula (hs.2 y hy).isUFormula
  · intro q hq
    obtain ⟨p, hp, rfl⟩ :=
      mem_hfsImage_iff.mp (by simpa [Bootstrapping.multisetShiftAt] using hq)
    exact (hs.2 p hp).shiftAt

lemma multisetShiftAt_zero (hs : IsFormulaMultiset L s) :
    multisetShiftAt L 0 s = multisetShift L s :=
  IsMultiset.injMap_congr fun x hx ↦ shiftAt_zero (hs.2 x hx).isUFormula

lemma multisetShiftAt_succ_multisetShift (hs : IsFormulaMultiset L s) :
    multisetShiftAt L (m + 1) (multisetShift L s) = multisetShift L (multisetShiftAt L m s) := by
  have : 𝚺ᴬ₁-Function₁ (fun x ↦ shiftAt L (m + 1) (shift L x)) := by definability
  have : 𝚺ᴬ₁-Function₁ (fun x ↦ shift L (shiftAt L m x)) := by definability
  simp only [multisetShiftAt, multisetShift]
  rw [IsMultiset.injMap_comp, IsMultiset.injMap_comp]
  exact IsMultiset.injMap_congr fun x hx ↦ shiftAt_succ_shift (hs.2 x hx).isUFormula

@[simp] lemma multisetNeg_empty : multisetNeg L (∅ : V) = ∅ := IsMultiset.injMap_empty

@[simp] lemma multisetNeg_singleton (p : V) :
    multisetNeg L (⦃p⦄ₘ : V) = ⦃neg L p⦄ₘ := IsMultiset.injMap_singleton p

lemma multisetNeg_union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    multisetNeg L (s +ₘ t) = multisetNeg L s +ₘ multisetNeg L t :=
  IsMultiset.injMap_union hs.1 ht.1 fun x hx y hy hxy ↦ by
    have hfx : IsFormula L x := by
      rcases mem_cup_iff.mp hx with h | h <;> [exact hs.2 x h; exact ht.2 x h]
    have hfy : IsFormula L y := by
      rcases mem_cup_iff.mp hy with h | h <;> [exact hs.2 y h; exact ht.2 y h]
    exact (neg_inj_iff hfx.isUFormula hfy.isUFormula).mp hxy

lemma IsFormulaMultiset.multisetNeg (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetNeg L s) := by
  constructor
  · exact IsMultiset.injMap_isMultiset hs.1 fun x hx y hy h ↦
      (neg_inj_iff (hs.2 x hx).isUFormula (hs.2 y hy).isUFormula).mp h
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_hfsImage_iff.mp (by simpa [Bootstrapping.multisetNeg] using hq)
    exact (hs.2 p hp).neg

lemma IsSentenceMultiset.multisetNeg (hs : IsSentenceMultiset L s) :
    IsSentenceMultiset L (Bootstrapping.multisetNeg L s) := by
  constructor
  · exact hs.isFormulaMultiset.multisetNeg.1
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_hfsImage_iff.mp (by simpa [Bootstrapping.multisetNeg] using hq)
    exact IsSentence.neg_iff.mpr (hs.2 p hp)

lemma IsSentenceMultiset.multisetShift_eq (hs : IsSentenceMultiset L s) :
    multisetShift L s = s :=
  IsMultiset.injMap_id_of_eqOn fun x hx ↦ (hs.2 x hx).shift_eq

lemma IsSentenceMultiset.multisetShift_multisetNeg (hs : IsSentenceMultiset L s) :
    multisetShift L (Bootstrapping.multisetNeg L s) = Bootstrapping.multisetNeg L s :=
  hs.multisetNeg.multisetShift_eq

end multisetMaps

end formulaMultiset

/-! ### $\mathbf{LK}$ derivation constructors -/

section constructors

private lemma singleton_le_union_singleton (s x : V) : (⦃x⦄ₘ : V) ≤ s +ₘ ⦃x⦄ₘ := by
  have hmem : ⟪x, IsMultiset.count s x + 1⟫ ∈ s +ₘ ⦃x⦄ₘ :=
    IsMultiset.pair_mem_union_iff.mpr
      ⟨mem_cup_iff.mpr (Or.inr (by simp)), by simp [IsMultiset.count_singleton_self]⟩
  have hle : (⟪x, 1⟫ : V) ≤ ⟪x, IsMultiset.count s x + 1⟫ :=
    pair_le_pair_right x (by simp)
  exact le_trans (by simpa [IsMultiset.singleton, singleton_def] using exp_monotone_le.mpr hle)
    (exp_le_of_mem hmem)

private lemma lt_union_singleton (s x : V) : x < s +ₘ ⦃x⦄ₘ :=
  lt_of_lt_of_le
    (lt_of_le_of_lt (le_pair_left x 1) (lt_of_mem (IsMultiset.mem_singleton_iff.mpr rfl)))
    (singleton_le_union_singleton s x)

def _root_.FFL.FirstOrder.Arithmetic.multisetAddSingletonDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “u s x. ∃ sx <⁺ u, !multisetSingletonDef sx x ∧ !multisetUnionDef u s sx”

variable {u s x : V} in
private lemma addSingleton_graph :
    (∃ sx ≤ u, sx = ⦃x⦄ₘ ∧ u = s +ₘ sx) ↔ u = s +ₘ ⦃x⦄ₘ :=
  ⟨by rintro ⟨_, _, rfl, rfl⟩; rfl,
   by rintro rfl; exact ⟨⦃x⦄ₘ, singleton_le_union_singleton s x, rfl, rfl⟩⟩

instance multisetAddSingleton_defined :
    𝚺ᴬ₀-Function₂ (fun s x : V ↦ s +ₘ ⦃x⦄ₘ) via multisetAddSingletonDef :=
  .mk fun v ↦ by simpa [multisetAddSingletonDef] using addSingleton_graph (V := V) (u := v 0)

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
  exact ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ by rw [h]; exact ⟨by simp [idRule, s], hs, hp, hq, hsp, rfl⟩⟩

def cutRuleGraph : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “y Γ Δ p d₁ d₂. ∃ y' < y, ∃ s < y, !multisetUnionDef s Γ Δ ∧ ∃ gd < y, !pairDef gd Γ Δ ∧
    !pair₆Def y' s 1 gd p d₁ d₂ ∧ y = y' + 1”

instance cutRule.defined : 𝚺ᴬ₀-Function₅ (cutRule : V → V → V → V → V → V) via cutRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ v 2 < cutRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    have hgd : ⟪v 1, v 2⟫ < cutRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp
        (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
    suffices (⟪v 1 +ₘ v 2, 1, ⟪v 1, v 2⟫, v 3, v 4, v 5⟫ < v 0 ∧ v 1 +ₘ v 2 < v 0 ∧
        ⟪v 1, v 2⟫ < v 0 ∧ v 0 = cutRule (v 1) (v 2) (v 3) (v 4) (v 5)) ↔
        v 0 = cutRule (v 1) (v 2) (v 3) (v 4) (v 5) by
      simpa [cutRuleGraph, cutRule] using this
    exact ⟨fun h ↦ h.2.2.2, fun h ↦ by rw [h]; exact ⟨by simp [cutRule], hs, hgd, rfl⟩⟩

def contractionRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y Γ p d. ∃ y' < y, ∃ s < y, !multisetAddSingletonDef s Γ p ∧ !pair₅Def y' s 2 Γ p d ∧ y = y' + 1”

instance contractionRule.defined :
    𝚺ᴬ₀-Function₃ (contractionRule : V → V → V → V) via contractionRuleGraph := .mk fun v ↦ by
  have hs : v 1 +ₘ ⦃v 2⦄ₘ < contractionRule (v 1) (v 2) (v 3) :=
    le_iff_lt_succ.mp (le_pair_left _ _)
  suffices (⟪v 1 +ₘ ⦃v 2⦄ₘ, 2, v 1, v 2, v 3⟫ < v 0 ∧ v 1 +ₘ ⦃v 2⦄ₘ < v 0 ∧
      v 0 = contractionRule (v 1) (v 2) (v 3)) ↔ v 0 = contractionRule (v 1) (v 2) (v 3) by
    simpa [contractionRuleGraph, contractionRule] using this
  exact ⟨fun h ↦ h.2.2, fun h ↦ by rw [h]; exact ⟨by simp [contractionRule], hs, rfl⟩⟩

def wkRuleGraph : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “y Γ p d. ∃ y' < y, ∃ s < y, !multisetAddSingletonDef s Γ p ∧ !pair₅Def y' s 3 Γ p d ∧ y = y' + 1”

instance wkRule.defined : 𝚺ᴬ₀-Function₃ (wkRule : V → V → V → V) via wkRuleGraph := .mk fun v ↦ by
  have hs : v 1 +ₘ ⦃v 2⦄ₘ < wkRule (v 1) (v 2) (v 3) := le_iff_lt_succ.mp (le_pair_left _ _)
  suffices (⟪v 1 +ₘ ⦃v 2⦄ₘ, 3, v 1, v 2, v 3⟫ < v 0 ∧ v 1 +ₘ ⦃v 2⦄ₘ < v 0 ∧
      v 0 = wkRule (v 1) (v 2) (v 3)) ↔ v 0 = wkRule (v 1) (v 2) (v 3) by
    simpa [wkRuleGraph, wkRule] using this
  exact ⟨fun h ↦ h.2.2, fun h ↦ by rw [h]; exact ⟨by simp [wkRule], hs, rfl⟩⟩

def verumRuleGraph : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “y. ∃ y' < y, ∃ s < y, ∃ vrm < s, !qqVerumDef vrm ∧ !multisetSingletonDef s vrm ∧
    !pair₃Def y' s 4 0 ∧ y = y' + 1”

instance verumRule.defined : 𝚺ᴬ₀-Function₀ (verumRule : V) via verumRuleGraph := .mk fun v ↦ by
  have hs : (⦃^⊤⦄ₘ : V) < verumRule := le_iff_lt_succ.mp (le_pair_left _ _)
  have hv : (^⊤ : V) < ⦃^⊤⦄ₘ :=
    lt_of_le_of_lt (le_pair_left _ 1) (lt_of_mem (IsMultiset.mem_singleton_iff.mpr rfl))
  suffices (⟪⦃^⊤⦄ₘ, 4, 0⟫ < v 0 ∧ ⦃^⊤⦄ₘ < v 0 ∧ ^⊤ < ⦃^⊤⦄ₘ ∧ v 0 = verumRule) ↔ v 0 = verumRule by
    simpa [verumRuleGraph, verumRule] using this
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ by rw [h]; exact ⟨by simp [verumRule], hs, hv, rfl⟩⟩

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
    exact ⟨fun h ↦ h.2.2.2,
      fun h ↦ by rw [h]; exact ⟨by simp [orRule], hs, lt_union_singleton _ _, rfl⟩⟩

def andRuleGraph : 𝚺ᴬ₀.Semisentence 6 := .mkSigma
  “y Γ p q dp dq. ∃ y' < y, ∃ s < y, ∃ pq < s, !qqAndDef pq p q ∧ !multisetAddSingletonDef s Γ pq ∧
    ∃ pq' < y, !pairDef pq' p q ∧ !pair₆Def y' s 6 Γ pq' dp dq ∧ y = y' + 1”

instance andRule.defined : 𝚺ᴬ₀-Function₅ (andRule : V → V → V → V → V → V) via andRuleGraph :=
  .mk fun v ↦ by
    have hs : v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ < andRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp (le_pair_left _ _)
    have hpq : ⟪v 2, v 3⟫ < andRule (v 1) (v 2) (v 3) (v 4) (v 5) :=
      le_iff_lt_succ.mp
        (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
          (le_pair_right _ _))
    suffices (⟪v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ, 6, v 1, ⟪v 2, v 3⟫, v 4, v 5⟫ < v 0 ∧
        v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ < v 0 ∧ v 2 ^⋏ v 3 < v 1 +ₘ ⦃v 2 ^⋏ v 3⦄ₘ ∧ ⟪v 2, v 3⟫ < v 0 ∧
        v 0 = andRule (v 1) (v 2) (v 3) (v 4) (v 5)) ↔
        v 0 = andRule (v 1) (v 2) (v 3) (v 4) (v 5) by
      simpa [andRuleGraph, andRule, numeral_eq_natCast] using this
    exact ⟨fun h ↦ h.2.2.2.2,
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
    exact ⟨fun h ↦ h.2.2.2,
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
    exact ⟨fun h ↦ h.2.2.2,
      fun h ↦ by rw [h]; exact ⟨by simp [exsRule], hs, lt_union_singleton _ _, rfl⟩⟩

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₃ (wkRule : V → V → V → V) := .of_zero wkRule.defined.to_definable

instance (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Function₄ (orRule : V → V → V → V → V) := .of_zero orRule.defined.to_definable

@[simp] lemma k_lt_idRule (k r v : V) : k < idRule k r v :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma r_lt_idRule (k r v : V) : r < idRule k r v :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma v_lt_idRule (k r v : V) : v < idRule k r v :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)

@[simp] lemma Γ_lt_cutRule (Γ Δ p d₁ d₂ : V) : Γ < cutRule Γ Δ p d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_left _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma Δ_lt_cutRule (Γ Δ p d₁ d₂ : V) : Δ < cutRule Γ Δ p d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_left _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma p_lt_cutRule (Γ Δ p d₁ d₂ : V) : p < cutRule Γ Δ p d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma d₁_lt_cutRule (Γ Δ p d₁ d₂ : V) : d₁ < cutRule Γ Δ p d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma d₂_lt_cutRule (Γ Δ p d₁ d₂ : V) : d₂ < cutRule Γ Δ p d₁ d₂ :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)

@[simp] lemma Γ_lt_contractionRule (Γ p d : V) : Γ < contractionRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_contractionRule (Γ p d : V) : p < contractionRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma d_lt_contractionRule (Γ p d : V) : d < contractionRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)

@[simp] lemma Γ_lt_wkRule (Γ p d : V) : Γ < wkRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_wkRule (Γ p d : V) : p < wkRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma d_lt_wkRule (Γ p d : V) : d < wkRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)

@[simp] lemma Γ_lt_orRule (Γ p q d : V) : Γ < orRule Γ p q d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_orRule (Γ p q d : V) : p < orRule Γ p q d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma q_lt_orRule (Γ p q d : V) : q < orRule Γ p q d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma d_lt_orRule (Γ p q d : V) : d < orRule Γ p q d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)

@[simp] lemma Γ_lt_andRule (Γ p q dp dq : V) : Γ < andRule Γ p q dp dq :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_andRule (Γ p q dp dq : V) : p < andRule Γ p q dp dq :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_left _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma q_lt_andRule (Γ p q dp dq : V) : q < andRule Γ p q dp dq :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_left _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma dp_lt_andRule (Γ p q dp dq : V) : dp < andRule Γ p q dp dq :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma dq_lt_andRule (Γ p q dp dq : V) : dq < andRule Γ p q dp dq :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)

@[simp] lemma Γ_lt_allRule (Γ p d : V) : Γ < allRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_allRule (Γ p d : V) : p < allRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma d_lt_allRule (Γ p d : V) : d < allRule Γ p d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)

@[simp] lemma Γ_lt_exsRule (Γ p t d : V) : Γ < exsRule Γ p t d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma p_lt_exsRule (Γ p t d : V) : p < exsRule Γ p t d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _)) (le_pair_right _ _))
      (le_pair_right _ _)
@[simp] lemma t_lt_exsRule (Γ p t d : V) : t < exsRule Γ p t d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_left _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)
@[simp] lemma d_lt_exsRule (Γ p t d : V) : d < exsRule Γ p t d :=
  le_iff_lt_succ.mp <|
    le_trans (le_trans (le_trans (le_trans (le_pair_right _ _) (le_pair_right _ _))
      (le_pair_right _ _)) (le_pair_right _ _)) (le_pair_right _ _)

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

end constructors

/-! ### Fixpoint definition of $\mathbf{LK}$ derivations -/

namespace Derivation

variable (L)

def Phi (C : Set V) (d : V) : Prop :=
  IsFormulaMultiset L (fstIdx d) ∧
  ( (∃ k r v, d = idRule k r v) ∨
    (∃ Γ Δ p d₁ d₂, d = cutRule Γ Δ p d₁ d₂ ∧ IsMultiset Γ ∧ IsMultiset Δ ∧
      (fstIdx d₁ = Γ +ₘ ⦃p⦄ₘ ∧ d₁ ∈ C) ∧ (fstIdx d₂ = Δ +ₘ ⦃neg L p⦄ₘ ∧ d₂ ∈ C)) ∨
    (∃ Γ p d', d = contractionRule Γ p d' ∧ IsMultiset Γ ∧
      fstIdx d' = (Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ p d', d = wkRule Γ p d' ∧ IsMultiset Γ ∧ fstIdx d' = Γ ∧ d' ∈ C) ∨
    (d = verumRule) ∨
    (∃ Γ p q d', d = orRule Γ p q d' ∧ IsMultiset Γ ∧
      fstIdx d' = (Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ p q dp dq, d = andRule Γ p q dp dq ∧ IsMultiset Γ ∧
      (fstIdx dp = Γ +ₘ ⦃p⦄ₘ ∧ dp ∈ C) ∧ (fstIdx dq = Γ +ₘ ⦃q⦄ₘ ∧ dq ∈ C)) ∨
    (∃ Γ p d', d = allRule Γ p d' ∧ IsMultiset Γ ∧
      fstIdx d' = multisetShift L Γ +ₘ ⦃free L p⦄ₘ ∧ d' ∈ C) ∨
    (∃ Γ p t d', d = exsRule Γ p t d' ∧ IsMultiset Γ ∧ IsTerm L t ∧
      fstIdx d' = Γ +ₘ ⦃substs1 L t p⦄ₘ ∧ d' ∈ C) )

private lemma phi_iff (C d : V) :
    Phi L {x | x ∈ C} d ↔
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
          fstIdx d' = Γ +ₘ ⦃substs1 L t p⦄ₘ ∧ d' ∈ C) ) := by
  constructor
  · rintro ⟨hs, H⟩
    constructor
    · exact hs
    rcases H with ⟨k, r, v, rfl⟩ | ⟨Γ, Δ, p, d₁, d₂, rfl, h⟩ | ⟨Γ, p, d', rfl, h⟩ |
      ⟨Γ, p, d', rfl, h⟩ | rfl | ⟨Γ, p, q, d', rfl, h⟩ | ⟨Γ, p, q, dp, dq, rfl, h⟩ |
      ⟨Γ, p, d', rfl, h⟩ | ⟨Γ, p, t, d', rfl, h⟩
    · disj 1; exact ⟨k, by simp, r, by simp, v, by simp, rfl⟩
    · disj 2; exact ⟨Γ, by simp, Δ, by simp, p, by simp, d₁, by simp, d₂, by simp, rfl, h⟩
    · disj 3; exact ⟨Γ, by simp, p, by simp, d', by simp, rfl, h⟩
    · disj 4; exact ⟨Γ, by simp, p, by simp, d', by simp, rfl, h⟩
    · disj 5; rfl
    · disj 6; exact ⟨Γ, by simp, p, by simp, q, by simp, d', by simp, rfl, h⟩
    · disj 7; exact ⟨Γ, by simp, p, by simp, q, by simp, dp, by simp, dq, by simp, rfl, h⟩
    · disj 8; exact ⟨Γ, by simp, p, by simp, d', by simp, rfl, h⟩
    · disj 9; exact ⟨Γ, by simp, p, by simp, t, by simp, d', by simp, rfl, h⟩
  · rintro ⟨hs, H⟩
    constructor
    · exact hs
    rcases H with ⟨k, _, r, _, v, _, rfl⟩ | ⟨Γ, _, Δ, _, p, _, d₁, _, d₂, _, rfl, h⟩ |
      ⟨Γ, _, p, _, d', _, rfl, h⟩ | ⟨Γ, _, p, _, d', _, rfl, h⟩ | rfl |
      ⟨Γ, _, p, _, q, _, d', _, rfl, h⟩ | ⟨Γ, _, p, _, q, _, dp, _, dq, _, rfl, h⟩ |
      ⟨Γ, _, p, _, d', _, rfl, h⟩ | ⟨Γ, _, p, _, t, _, d', _, rfl, h⟩
    · disj 1; exact ⟨k, r, v, rfl⟩
    · disj 2; exact ⟨Γ, Δ, p, d₁, d₂, rfl, h⟩
    · disj 3; exact ⟨Γ, p, d', rfl, h⟩
    · disj 4; exact ⟨Γ, p, d', rfl, h⟩
    · disj 5; rfl
    · disj 6; exact ⟨Γ, p, q, d', rfl, h⟩
    · disj 7; exact ⟨Γ, p, q, dp, dq, rfl, h⟩
    · disj 8; exact ⟨Γ, p, d', rfl, h⟩
    · disj 9; exact ⟨Γ, p, t, d', rfl, h⟩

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

variable {d : V} {P : V → Prop} in
private lemma forall_le_fstIdx_iff :
    (∀ x ≤ d, x = fstIdx d → P x) ↔ P (fstIdx d) :=
  ⟨fun H ↦ H (fstIdx d) (fstIdx_le_self d) rfl, fun h _ _ hx ↦ hx ▸ h⟩

lemma Phi_definable :
    𝚫ᴬ₁.Defined (fun v : Fin 2 → V ↦ Phi L {x | x ∈ v 1} (v 0)) (blueprint L).core := .mk <| by
  constructor
  · intro v; simp [blueprint, forall_le_fstIdx_iff]
  · intro v; simp [phi_iff, blueprint, eq_comm (b := fstIdx _)]

variable {C C' : Set V} {d : V}

lemma Phi.mono (hC : ∀ ⦃e⦄, e ∈ C → e < d → e ∈ C') (h : Phi L C d) :
    Phi L C' d := by
  obtain ⟨hs, H⟩ := h
  constructor
  · exact hs
  rcases H with h | ⟨Γ, Δ, p, d₁, d₂, rfl, hΓ, hΔ, ⟨h₁, hd₁⟩, ⟨h₂, hd₂⟩⟩ |
    ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ | ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ | rfl |
    ⟨Γ, p, q, d', rfl, hΓ, h', hd'⟩ |
    ⟨Γ, p, q, dp, dq, rfl, hΓ, ⟨hp, hdp⟩, ⟨hq, hdq⟩⟩ |
    ⟨Γ, p, d', rfl, hΓ, h', hd'⟩ | ⟨Γ, p, t, d', rfl, hΓ, ht, h', hd'⟩
  · disj 1; exact h
  · disj 2; exact ⟨Γ, Δ, p, d₁, d₂, rfl, hΓ, hΔ, ⟨h₁, hC hd₁ (by simp)⟩, ⟨h₂, hC hd₂ (by simp)⟩⟩
  · disj 3; exact ⟨Γ, p, d', rfl, hΓ, h', hC hd' (by simp)⟩
  · disj 4; exact ⟨Γ, p, d', rfl, hΓ, h', hC hd' (by simp)⟩
  · disj 5; rfl
  · disj 6; exact ⟨Γ, p, q, d', rfl, hΓ, h', hC hd' (by simp)⟩
  · disj 7; exact ⟨Γ, p, q, dp, dq, rfl, hΓ, ⟨hp, hC hdp (by simp)⟩, ⟨hq, hC hdq (by simp)⟩⟩
  · disj 8; exact ⟨Γ, p, d', rfl, hΓ, h', hC hd' (by simp)⟩
  · disj 9; exact ⟨Γ, p, t, d', rfl, hΓ, ht, h', hC hd' (by simp)⟩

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
        DerivationOf L d' (Γ +ₘ ⦃substs1 L t p⦄ₘ)) ) :=
  (construction L).case

alias ⟨case, _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivation.mk⟩ := case_iff

lemma isFormulaMultiset (h : Derivation L d) : IsFormulaMultiset L (fstIdx d) :=
  h.case.1

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.DerivationOf.isFormulaMultiset
    (h : DerivationOf L d s) : IsFormulaMultiset L s := by
  simpa [h.1] using h.2.isFormulaMultiset

section

variable {P Q : V → Prop}

/-- An induction step on a proof code. Each premise satisfies `Q`, and the conclusion
satisfies `P`. Distinct predicates allow the variable threshold to change under a binder. -/
lemma inductionStep (hd : Derivation L d)
    (ih : ∀ e < d, Derivation L e → Q (fstIdx e))
    (hid : ∀ k r v, L.IsRel k r → IsTermVec L k v → P (⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ))
    (hcut : ∀ Γ Δ p, IsFormulaMultiset L Γ → IsFormulaMultiset L Δ → IsFormula L p →
      Q (Γ +ₘ ⦃p⦄ₘ) → Q (Δ +ₘ ⦃neg L p⦄ₘ) → P (Γ +ₘ Δ))
    (hcontr : ∀ Γ p, IsFormulaMultiset L Γ → IsFormula L p →
      Q ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ) → P (Γ +ₘ ⦃p⦄ₘ))
    (hwk : ∀ Γ p, IsFormulaMultiset L Γ → IsFormula L p → Q Γ → P (Γ +ₘ ⦃p⦄ₘ))
    (htrue : P ⦃^⊤⦄ₘ)
    (hor : ∀ Γ p q, IsFormulaMultiset L Γ → IsFormula L p → IsFormula L q →
      Q ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ) → P (Γ +ₘ ⦃p ^⋎ q⦄ₘ))
    (hand : ∀ Γ p q, IsFormulaMultiset L Γ → IsFormula L p → IsFormula L q →
      Q (Γ +ₘ ⦃p⦄ₘ) → Q (Γ +ₘ ⦃q⦄ₘ) → P (Γ +ₘ ⦃p ^⋏ q⦄ₘ))
    (hall : ∀ Γ p, IsFormulaMultiset L Γ → IsSemiformula L 1 p →
      Q (multisetShift L Γ +ₘ ⦃free L p⦄ₘ) → P (Γ +ₘ ⦃^∀ p⦄ₘ))
    (hexs : ∀ Γ p t, IsFormulaMultiset L Γ → IsSemiformula L 1 p → IsTerm L t →
      Q (Γ +ₘ ⦃substs1 L t p⦄ₘ) → P (Γ +ₘ ⦃^∃ p⦄ₘ)) : P (fstIdx d) := by
  have step {e s : V} (he : DerivationOf L e s) (hlt : e < d) : Q s :=
    he.1 ▸ ih e hlt he.2
  obtain ⟨hs, h⟩ := hd.case
  rcases h with ⟨k, r, v, rfl⟩ | ⟨Γ, Δ, p, a, b, rfl, hΓ, hΔ, ha, hb⟩ |
    ⟨Γ, p, e, rfl, hΓ, he⟩ | ⟨Γ, p, e, rfl, hΓ, he⟩ | rfl |
    ⟨Γ, p, q, e, rfl, hΓ, he⟩ | ⟨Γ, p, q, a, b, rfl, hΓ, ha, hb⟩ |
    ⟨Γ, p, e, rfl, hΓ, he⟩ | ⟨Γ, p, t, e, rfl, hΓ, ht, he⟩
  · obtain ⟨hr, hv⟩ := IsSemiformula.rel.mp (hs.2 (^rel k r v) (by simp))
    simpa using hid k r v hr hv
  · simpa using hcut Γ Δ p (ha.isFormulaMultiset.of_union_left hΓ)
      (hb.isFormulaMultiset.of_union_left hΔ) ha.isFormulaMultiset.of_union_singleton_right
      (step ha (by simp)) (step hb (by simp))
  · rw [fstIdx_contractionRule] at hs ⊢
    exact hcontr Γ p (hs.of_union_left hΓ) hs.of_union_singleton_right (step he (by simp))
  · rw [fstIdx_wkRule] at hs ⊢
    exact hwk Γ p (hs.of_union_left hΓ) hs.of_union_singleton_right (step he (by simp))
  · simpa using htrue
  · rw [fstIdx_orRule] at hs ⊢
    obtain ⟨hp, hq⟩ := IsSemiformula.or.mp hs.of_union_singleton_right
    exact hor Γ p q (hs.of_union_left hΓ) hp hq (step he (by simp))
  · rw [fstIdx_andRule] at hs ⊢
    obtain ⟨hp, hq⟩ := IsSemiformula.and.mp hs.of_union_singleton_right
    exact hand Γ p q (hs.of_union_left hΓ) hp hq (step ha (by simp)) (step hb (by simp))
  · rw [fstIdx_allRule] at hs ⊢
    exact hall Γ p (hs.of_union_left hΓ) (by simpa using hs.of_union_singleton_right)
      (step he (by simp))
  · rw [fstIdx_exsRule] at hs ⊢
    exact hexs Γ p t (hs.of_union_left hΓ) (by simpa using hs.of_union_singleton_right)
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

/-! ### Derivable sequents and derived structural rules in $\mathsf{I}\Sigma_1$ -/

namespace Derivable

variable {s k r v Γ Δ p q t : V}

lemma isFormulaMultiset (h : Derivable L s) : IsFormulaMultiset L s := by
  obtain ⟨_, hd⟩ := h; exact hd.isFormulaMultiset

lemma identity (hr : L.IsRel k r) (hv : IsTermVec L k v) :
    Derivable L (⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ) :=
  ⟨idRule k r v, by simp, Derivation.idRule hr hv⟩

lemma cut (hΓ : IsMultiset Γ) (hΔ : IsMultiset Δ)
    (h₁ : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (h₂ : Derivable L (Δ +ₘ ⦃neg L p⦄ₘ)) :
    Derivable L (Γ +ₘ Δ) := by
  obtain ⟨d₁, hd₁⟩ := h₁; obtain ⟨d₂, hd₂⟩ := h₂
  exact ⟨cutRule Γ Δ p d₁ d₂, by simp, Derivation.cutRule hΓ hΔ hd₁ hd₂⟩

lemma contraction (hΓ : IsMultiset Γ)
    (h : Derivable L ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨contractionRule Γ p d, by simp, Derivation.contractionRule hΓ hd⟩

lemma wk (hp : IsFormula L p) (h : Derivable L Γ) :
    Derivable L (Γ +ₘ ⦃p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨wkRule Γ p d, by simp, Derivation.wkRule hp hd⟩

lemma verum : Derivable L (⦃^⊤⦄ₘ : V) :=
  ⟨verumRule, by simp, Derivation.verumRule⟩

lemma or (hΓ : IsMultiset Γ) (h : Derivable L ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p ^⋎ q⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨orRule Γ p q d, by simp, Derivation.orRule hΓ hd⟩

lemma and (hΓ : IsMultiset Γ)
    (hp : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (hq : Derivable L (Γ +ₘ ⦃q⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p ^⋏ q⦄ₘ) := by
  obtain ⟨dp, hdp⟩ := hp; obtain ⟨dq, hdq⟩ := hq
  exact ⟨andRule Γ p q dp dq, by simp, Derivation.andRule hΓ hdp hdq⟩

lemma all (hΓ : IsFormulaMultiset L Γ) (hp : IsSemiformula L 1 p)
    (h : Derivable L (multisetShift L Γ +ₘ ⦃free L p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃^∀ p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨allRule Γ p d, by simp, Derivation.allRule hΓ hp hd⟩

lemma exs (hΓ : IsMultiset Γ) (hp : IsSemiformula L 1 p) (ht : IsTerm L t)
    (h : Derivable L (Γ +ₘ ⦃substs1 L t p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃^∃ p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨exsRule Γ p t d, by simp, Derivation.exsRule hΓ hp ht hd⟩

lemma wkMany (hΔ : IsFormulaMultiset L Δ) (h : Derivable L Γ) :
    Derivable L (Γ +ₘ Δ) := by
  have hΓ : IsMultiset Γ := h.isFormulaMultiset.1
  have hmain : ∀ Δ, IsMultiset Δ → IsFormulaMultiset L Δ → Derivable L (Γ +ₘ Δ) := by
    apply IsMultiset.induction_sigmaOne
    · definability
    · intro _; simpa [IsMultiset.union_empty hΓ] using h
    · intro x s hs ih hxs
      have hxs' := (IsFormulaMultiset.union_iff hs (IsMultiset.singleton_isMultiset x)).mp hxs
      have hx : IsFormula L x := IsFormulaMultiset.singleton_iff.mp hxs'.2
      have hstep := wk hx (ih hxs'.1)
      rwa [IsMultiset.union_assoc hΓ hs (IsMultiset.singleton_isMultiset x)] at hstep
  exact hmain Δ hΔ.1 hΔ

lemma tensor (hΓ : IsFormulaMultiset L Γ) (hΔ : IsFormulaMultiset L Δ)
    (hp : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (hq : Derivable L (Δ +ₘ ⦃q⦄ₘ)) :
    Derivable L ((Γ +ₘ Δ) +ₘ ⦃p ^⋏ q⦄ₘ) := by
  have hp' : Derivable L ((Γ +ₘ Δ) +ₘ ⦃p⦄ₘ) := by
    have := wkMany hΔ hp
    rwa [IsMultiset.union_right_comm hΓ.1 (IsMultiset.singleton_isMultiset p) hΔ.1] at this
  have hq' : Derivable L ((Γ +ₘ Δ) +ₘ ⦃q⦄ₘ) := by
    have := wkMany hΓ hq
    rw [IsMultiset.union_right_comm hΔ.1 (IsMultiset.singleton_isMultiset q) hΓ.1,
      IsMultiset.union_comm hΔ.1 hΓ.1] at this
    exact this
  exact and (IsMultiset.union_isMultiset hΓ.1 hΔ.1) hp' hq'

private lemma swap (h : Derivable L (⦃p⦄ₘ +ₘ ⦃q⦄ₘ)) : Derivable L (⦃q⦄ₘ +ₘ ⦃p⦄ₘ) := by
  rwa [IsMultiset.union_comm (IsMultiset.singleton_isMultiset _)
    (IsMultiset.singleton_isMultiset _)]

variable {a b : V} in
private lemma and_or (hp : IsFormula L p) (hq : IsFormula L q)
    (h₁ : Derivable L (⦃p⦄ₘ +ₘ ⦃a⦄ₘ)) (h₂ : Derivable L (⦃q⦄ₘ +ₘ ⦃b⦄ₘ)) :
    Derivable L (⦃a ^⋏ b⦄ₘ +ₘ ⦃p ^⋎ q⦄ₘ) := by
  have h := tensor (IsFormulaMultiset.singleton hp) (IsFormulaMultiset.singleton hq) h₁ h₂
  apply or (IsMultiset.singleton_isMultiset _)
  rwa [IsMultiset.union_comm (IsMultiset.union_isMultiset (IsMultiset.singleton_isMultiset _)
    (IsMultiset.singleton_isMultiset _)) (IsMultiset.singleton_isMultiset _),
    ← IsMultiset.union_assoc (IsMultiset.singleton_isMultiset _)
      (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)] at h

private lemma exs_all (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Derivable L (⦃free L p⦄ₘ +ₘ ⦃free L q⦄ₘ)) :
    Derivable L (⦃^∃ q⦄ₘ +ₘ ⦃^∀ p⦄ₘ) := by
  apply all (IsFormulaMultiset.singleton (by simp [hq])) hp
  rw [multisetShift_singleton, shift_exs hq.isUFormula]
  exact swap (exs (t := ^&0) (IsMultiset.singleton_isMultiset _) hq.shift (by simp) h)

private lemma neg_free (hp : IsSemiformula L 1 p) : neg L (free L p) = free L (neg L p) := by
  simp only [free, substs1]
  rw [← substs_neg (m := 0) hp.shift (by simp), shift_neg hp]

lemma eta (hp : IsFormula L p) : Derivable L (⦃p⦄ₘ +ₘ ⦃neg L p⦄ₘ) := by
  apply IsFormula.sigma1_structural_induction (P := fun p ↦ Derivable L (⦃p⦄ₘ +ₘ ⦃neg L p⦄ₘ))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · definability
  · intro k r v hr hv
    simpa [neg_rel hr hv.isUTerm] using identity hr hv
  · intro k r v hr hv
    simpa [neg_nrel hr hv.isUTerm] using swap (identity hr hv)
  · simpa using wk (L := L) (p := ^⊥) (V := V) (by simp) verum
  · simpa using swap (wk (L := L) (p := ^⊥) (V := V) (by simp) verum)
  · intro p q hp hq ihp ihq
    simpa [neg_and hp.isUFormula hq.isUFormula] using and_or hp.neg hq.neg (swap ihp) (swap ihq)
  · intro p q hp hq ihp ihq
    simpa [neg_or hp.isUFormula hq.isUFormula] using swap (and_or hp hq ihp ihq)
  · intro p hp ih
    rw [neg_free hp] at ih
    simpa [neg_all hp.isUFormula] using swap (exs_all hp hp.neg ih)
  · intro p hp ih
    rw [neg_free hp] at ih
    simpa [neg_ex hp.isUFormula] using exs_all hp.neg hp (swap ih)

private noncomputable def multisetRepeat (x c : V) : V :=
  if c = 0 then ∅ else {⟪x, c⟫}

private lemma multisetRepeat_isMultiset (x c : V) : IsMultiset (multisetRepeat x c) := by
  by_cases hc : c = 0
  · simp [multisetRepeat, hc]
  · constructor
    · simp [multisetRepeat, hc]
    · intro hz
      obtain ⟨y, hy⟩ := mem_range_iff.mp hz
      simp only [multisetRepeat, hc, ↓reduceIte, mem_singleton_iff, pair_ext_iff] at hy
      exact hc hy.2.symm

private lemma count_multisetRepeat (x c y : V) :
    IsMultiset.count (multisetRepeat x c) y = if y = x then c else 0 := by
  by_cases hc : c = 0
  · simp [multisetRepeat, hc]
  · by_cases hy : y = x
    · subst hy
      have hmem : ⟪y, c⟫ ∈ multisetRepeat y c := by simp [multisetRepeat, hc]
      simpa using (multisetRepeat_isMultiset y c).1.zget_eq_of_mem hmem
    · have hndom : y ∉ domain (multisetRepeat x c) := by simp [multisetRepeat, hc, hy]
      simp [hy, IsMultiset.count, IsMapping.zget_prop_not (Or.inr hndom)]

private lemma multisetRepeat_succ (x c : V) :
    multisetRepeat x (c + 1) = multisetRepeat x c +ₘ ⦃x⦄ₘ :=
  IsMultiset.ext (multisetRepeat_isMultiset x (c + 1))
    (IsMultiset.union_isMultiset (multisetRepeat_isMultiset x c)
      (IsMultiset.singleton_isMultiset x))
    fun y ↦ by by_cases hy : y = x <;> simp [count_multisetRepeat, IsMultiset.count_singleton, hy]

private lemma multisetRepeat_one (x : V) : multisetRepeat x 1 = ⦃x⦄ₘ := by
  simp [multisetRepeat, IsMultiset.singleton]

private def multisetRepeatDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “u x c. (c = 0 ∧ u = 0) ∨ (c ≠ 0 ∧ ∃ p < u, !pairDef p x c ∧ !insertDef u p 0)”

private lemma multisetRepeat_defined :
    𝚺ᴬ₀-Function₂ (multisetRepeat : V → V → V) via multisetRepeatDef := .mk fun v ↦ by
  by_cases hc : v 2 = 0
  · simp [multisetRepeatDef, multisetRepeat, hc, emptyset_def]
  · suffices (⟪v 1, v 2⟫ < v 0 ∧ v 0 = {⟪v 1, v 2⟫}) ↔ v 0 = {⟪v 1, v 2⟫} by
      simpa [multisetRepeatDef, multisetRepeat, hc, singleton_eq_insert, emptyset_def] using this
    exact ⟨fun h ↦ h.2, fun h ↦ by rw [h]; exact ⟨lt_of_mem (mem_singleton_iff.mpr rfl), rfl⟩⟩

private instance : 𝚺ᴬ₁-Function₂ (multisetRepeat : V → V → V) :=
  multisetRepeat_defined.to_definable.of_zero

variable {x y c u : V}

private lemma contract_repeat (hΓ : IsMultiset Γ) (hc : 0 < c)
    (hd : Derivable L (Γ +ₘ multisetRepeat x c)) :
    Derivable L (Γ +ₘ ⦃x⦄ₘ) := by
  have hmain : ∀ i, i < c → Derivable L (Γ +ₘ multisetRepeat x (c - i)) := by
    intro i
    induction i using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro _; simpa using hd
    case succ i ih =>
      intro hi
      have hi' : i < c := lt_trans (by simp) hi
      have hsub : c - i = (c - (i + 1)) + 1 := by
        have hpos : 1 ≤ c - i := by simpa using succ_le_iff_lt.mpr (pos_sub_iff_lt.mpr hi')
        simpa [Arithmetic.sub_sub] using (sub_add_self_of_le hpos).symm
      have hpos2 : 1 ≤ c - (i + 1) := by simpa using succ_le_iff_lt.mpr (pos_sub_iff_lt.mpr hi)
      have hsub2 : c - (i + 1) = (c - (i + 1) - 1) + 1 := (sub_add_self_of_le hpos2).symm
      have hprev : Derivable L (Γ +ₘ multisetRepeat x ((c - (i + 1) - 1) + 1 + 1)) := by
        have h0 := ih hi'
        rw [hsub, hsub2] at h0
        exact h0
      have hprev' : Derivable L
          (((Γ +ₘ multisetRepeat x (c - (i + 1) - 1)) +ₘ ⦃x⦄ₘ) +ₘ ⦃x⦄ₘ) := by
        rw [multisetRepeat_succ, multisetRepeat_succ,
          ← IsMultiset.union_assoc hΓ
            (IsMultiset.union_isMultiset (multisetRepeat_isMultiset _ _)
              (IsMultiset.singleton_isMultiset _))
            (IsMultiset.singleton_isMultiset _),
          ← IsMultiset.union_assoc hΓ (multisetRepeat_isMultiset _ _)
            (IsMultiset.singleton_isMultiset _)] at hprev
        exact hprev
      have hcon := contraction
        (IsMultiset.union_isMultiset hΓ (multisetRepeat_isMultiset _ _)) hprev'
      rw [IsMultiset.union_assoc hΓ (multisetRepeat_isMultiset _ _)
        (IsMultiset.singleton_isMultiset _), ← multisetRepeat_succ, ← hsub2] at hcon
      exact hcon
  have h1le : 1 ≤ c := by simpa using succ_le_iff_lt.mpr hc
  have hcm : c - 1 < c := by
    have hadd : c - 1 + 1 = c := sub_add_self_of_le h1le
    calc c - 1 < c - 1 + 1 := by simp
      _ = c := hadd
  have h1 : c - (c - 1) = 1 := by
    have hadd : c = 1 + (c - 1) := (add_tsub_self_of_le h1le).symm
    exact sub_remove_left hadd
  simpa [h1, multisetRepeat_one] using hmain (c - 1) hcm

open Classical in
private noncomputable def contractEntry (s u x : V) : V :=
  ⟪x, if x ∈ u then 1 else IsMultiset.count s x⟫

private def contractEntryDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “p s u x. (x ∈ u ∧ !pairDef p x 1) ∨ (x ∉ u ∧ ∃ c <⁺ s, !zgetDef c s x ∧ !pairDef p x c)”

private instance contractEntry_defined :
    𝚺ᴬ₀-Function₃ (contractEntry : V → V → V → V) via contractEntryDef := .mk fun v ↦ by
  by_cases hx : v 3 ∈ v 2
  · simp [contractEntryDef, contractEntry, hx]
  · simp [contractEntryDef, contractEntry, hx, IsMultiset.count_le]

private instance : 𝚺ᴬ₁-Function₃ (contractEntry : V → V → V → V) :=
  contractEntry_defined.to_definable.of_zero

private noncomputable def contractOn (s u : V) : V :=
  have : 𝚺ᴬ₁-Function₁ (contractEntry s u) := by definability
  hfsImage (contractEntry s u) (domain s)

open Classical in
private lemma mem_contractOn_iff :
    p ∈ contractOn s u ↔ ∃ x ∈ domain s, p = ⟪x, if x ∈ u then 1 else IsMultiset.count s x⟫ := by
  have : 𝚺ᴬ₁-Function₁ (contractEntry s u) := by definability
  simpa [contractOn, contractEntry] using
    mem_hfsImage_iff (f := contractEntry s u) (s := domain s) (y := p)

open Classical in
private lemma pair_mem_contractOn_iff :
    ⟪x, y⟫ ∈ contractOn s u ↔ x ∈ domain s ∧ y = if x ∈ u then 1 else IsMultiset.count s x := by
  constructor
  · intro h
    obtain ⟨z, hz, hp⟩ := mem_contractOn_iff.mp h
    obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hp
    exact ⟨hz, rfl⟩
  · rintro ⟨hx, rfl⟩
    exact mem_contractOn_iff.mpr ⟨x, hx, rfl⟩

private lemma domain_contractOn (s u : V) : domain (contractOn s u) = domain s :=
  mem_ext fun x ↦ by
    classical
    simp only [mem_domain_iff, pair_mem_contractOn_iff]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨_, hx, rfl⟩⟩

private lemma contractOn_isMultiset (hs : IsMultiset s) :
    IsMultiset (contractOn s u) := by
  classical
  constructor
  · intro x hx
    have hdom : x ∈ domain s := by simpa [domain_contractOn] using hx
    exact ExistsUnique.intro (if x ∈ u then 1 else IsMultiset.count s x)
      (pair_mem_contractOn_iff.mpr ⟨hdom, rfl⟩) fun y hy ↦ (pair_mem_contractOn_iff.mp hy).2
  · intro hz
    obtain ⟨x, hx⟩ := mem_range_iff.mp hz
    obtain ⟨hdom, hzero⟩ := pair_mem_contractOn_iff.mp hx
    by_cases hxu : x ∈ u
    · simp only [hxu, ↓reduceIte] at hzero; exact zero_ne_one hzero
    · simp only [hxu, ↓reduceIte] at hzero
      exact IsMultiset.count_ne_zero_of_mem_domain hs hdom hzero.symm

open Classical in
private lemma count_contractOn (hs : IsMultiset s) :
    IsMultiset.count (contractOn s u) x =
      if x ∈ domain s then (if x ∈ u then 1 else IsMultiset.count s x) else 0 := by
  by_cases hx : x ∈ domain s
  · simpa [hx] using (contractOn_isMultiset hs).1.zget_eq_of_mem
      (pair_mem_contractOn_iff.mpr ⟨hx, rfl⟩)
  · have hndom : x ∉ domain (contractOn s u) := by simpa [domain_contractOn] using hx
    simp [hx, IsMultiset.count, IsMapping.zget_prop_not (Or.inr hndom)]

private lemma contractOn_empty (hs : IsMultiset s) : contractOn s ∅ = s :=
  IsMultiset.ext (contractOn_isMultiset hs) hs fun x ↦ by
    by_cases hx : x ∈ domain s
    · simp [count_contractOn hs, hx]
    · simp [count_contractOn hs, hx, IsMultiset.count, IsMapping.zget_prop_not (Or.inr hx)]

private lemma contractOn_domain (hs : IsMultiset s) :
    contractOn s (domain s) = IsMultiset.dedup s :=
  IsMultiset.ext (contractOn_isMultiset hs) (IsMultiset.dedup_isMultiset s) fun x ↦ by
    by_cases hx : x ∈ domain s <;> simp [count_contractOn hs, IsMultiset.count_dedup, hx]

private def contractOnDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “w s u. ∃ d <⁺ 2 * s, !domainDef d s ∧
    (∀ p ∈' w, ∃ x ∈' d, !contractEntryDef p s u x) ∧
    (∀ x ∈' d, ∃ p ∈' w, !contractEntryDef p s u x)”

private lemma contractOn_defined :
    𝚺ᴬ₀-Function₂ (contractOn : V → V → V) via contractOnDef := .mk fun v ↦ by
  classical
  suffices ((∀ p ∈ v 0, ∃ x ∈ domain (v 1), p = contractEntry (v 1) (v 2) x) ∧
      ∀ x ∈ domain (v 1), contractEntry (v 1) (v 2) x ∈ v 0) ↔
      v 0 = contractOn (v 1) (v 2) by
    simpa [contractOnDef] using this
  constructor
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro p
    constructor
    · intro hp
      obtain ⟨x, hx, rfl⟩ := h₁ p hp
      exact mem_contractOn_iff.mpr ⟨x, hx, rfl⟩
    · intro hp
      obtain ⟨x, hx, rfl⟩ := mem_contractOn_iff.mp hp
      exact h₂ x hx
  · intro h; rw [h]
    constructor
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := mem_contractOn_iff.mp hp
      exact ⟨x, hx, rfl⟩
    · intro x hx
      exact mem_contractOn_iff.mpr ⟨x, hx, rfl⟩

private instance : 𝚺ᴬ₁-Function₂ (contractOn : V → V → V) :=
  contractOn_defined.to_definable.of_zero

lemma dedup (hd : Derivable L s) : Derivable L (IsMultiset.dedup s) := by
  have hs : IsMultiset s := hd.isFormulaMultiset.1
  have hmain : ∀ u, u ⊆ domain s → Derivable L (contractOn s u) := by
    intro u
    induction u using insert_induction_sigmaOne
    · definability
    case hempty => intro _; simpa [contractOn_empty hs] using hd
    case hinsert a u ha ih =>
      intro hsub
      have hsub_u : u ⊆ domain s := subset_trans (susbset_insert a u) hsub
      have ha_dom : a ∈ domain s := hsub (by simp)
      have hdu : Derivable L (contractOn s u) := ih hsub_u
      let r : V := bitRemove ⟪a, IsMultiset.count s a⟫ (contractOn s u)
      have hr : IsMultiset r := by
        constructor
        · exact (contractOn_isMultiset hs).1.of_subset fun _ hp ↦ (mem_bitRemove_iff.mp hp).2
        · intro hz
          obtain ⟨y, hy⟩ := mem_range_iff.mp hz
          exact (contractOn_isMultiset hs).2
            (mem_range_iff.mpr ⟨y, (mem_bitRemove_iff.mp hy).2⟩)
      have hcount_r : ∀ y, IsMultiset.count r y =
          if y = a then 0 else IsMultiset.count (contractOn s u) y := by
        intro y
        by_cases hy : y = a
        · subst hy
          have hndom : y ∉ domain r := by
            intro hdom
            obtain ⟨c, hc⟩ := mem_domain_iff.mp hdom
            obtain ⟨hne, hmem⟩ := mem_bitRemove_iff.mp hc
            have hce := (pair_mem_contractOn_iff.mp hmem).2
            simp only [ha, ↓reduceIte] at hce
            exact hne (by rw [hce])
          simp [IsMultiset.count, IsMapping.zget_prop_not (Or.inr hndom)]
        · by_cases hdom : y ∈ domain (contractOn s u)
          · have hmem : ⟪y, IsMultiset.count (contractOn s u) y⟫ ∈ r :=
              mem_bitRemove_iff.mpr ⟨fun h ↦ hy (pair_ext_iff.mp h).1,
                (contractOn_isMultiset hs).1.zget_mem hdom⟩
            simpa [hy] using hr.1.zget_eq_of_mem hmem
          · have hndom : y ∉ domain r := fun h ↦
              hdom (by obtain ⟨c, hc⟩ := mem_domain_iff.mp h
                       exact mem_domain_of_pair_mem (mem_bitRemove_iff.mp hc).2)
            simp [hy, IsMultiset.count, IsMapping.zget_prop_not (Or.inr hdom),
              IsMapping.zget_prop_not (Or.inr hndom)]
      have hsplit_u : contractOn s u = r +ₘ multisetRepeat a (IsMultiset.count s a) :=
        IsMultiset.ext (contractOn_isMultiset hs)
          (IsMultiset.union_isMultiset hr (multisetRepeat_isMultiset _ _)) fun y ↦ by
            by_cases hy : y = a
            · subst hy; simp [hcount_r, count_multisetRepeat, count_contractOn hs, ha_dom, ha]
            · simp [hcount_r, count_multisetRepeat, hy]
      have hsplit_au : contractOn s (insert a u) = r +ₘ ⦃a⦄ₘ :=
        IsMultiset.ext (contractOn_isMultiset hs)
          (IsMultiset.union_isMultiset hr (IsMultiset.singleton_isMultiset a)) fun y ↦ by
            by_cases hy : y = a
            · subst hy; simp [hcount_r, count_contractOn hs, ha_dom]
            · have hmem : y ∈ insert a u ↔ y ∈ u := by simp [hy]
              by_cases hdom : y ∈ domain s
              · by_cases hyu : y ∈ u <;>
                  simp [hcount_r, IsMultiset.count_singleton, count_contractOn hs,
                    hy, hdom, hyu, hmem]
              · simp [hcount_r, IsMultiset.count_singleton, count_contractOn hs, hy, hdom]
      rw [hsplit_au]
      exact contract_repeat hr (IsMultiset.count_pos_of_mem_domain hs ha_dom) (hsplit_u ▸ hdu)
  simpa [contractOn_domain hs] using hmain (domain s) (fun _ h ↦ h)

lemma contra (hΔ : IsFormulaMultiset L Δ) (hsub : domain Γ ⊆ domain Δ)
    (h : Derivable L Γ) : Derivable L Δ := by
  have hd : Derivable L (IsMultiset.dedup Γ) := dedup h
  have hle : ∀ x, IsMultiset.count (IsMultiset.dedup Γ) x ≤ IsMultiset.count Δ x := fun x ↦ by
    by_cases hx : x ∈ domain Γ
    · have h1 : 1 ≤ IsMultiset.count Δ x := by
        simpa using succ_le_iff_lt.mpr (IsMultiset.count_pos_of_mem_domain hΔ.1 (hsub hx))
      simp [IsMultiset.count_dedup, hx, h1]
    · simp [IsMultiset.count_dedup, hx]
  have heq : IsMultiset.dedup Γ +ₘ (Δ -ₘ IsMultiset.dedup Γ) = Δ :=
    IsMultiset.union_sub_of_count_le hΔ.1 (IsMultiset.dedup_isMultiset Γ) hle
  simpa [heq] using wkMany (hΔ.sub (t := IsMultiset.dedup Γ)) hd

section

variable {m d : V}

private lemma shiftAt_step (hd : Derivation L d)
    (ih : ∀ e < d, Derivation L e → ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k (fstIdx e))) :
    Derivable L (multisetShiftAt L m (fstIdx d)) := by
  apply hd.inductionStep (P := fun s ↦ Derivable L (multisetShiftAt L m s))
    (Q := fun s ↦ ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k s)) ih
  · intro k r v hr hv
    rw [multisetShiftAt_union_singleton (IsFormulaMultiset.singleton
      (IsSemiformula.rel.mpr ⟨hr, hv⟩)) (IsSemiformula.nrel.mpr ⟨hr, hv⟩)]
    simpa [hr, hv.isUTerm] using identity hr (hv.termShiftAtVec (m := m))
  · intro Γ Δ p hΓ hΔ hp h₁ h₂
    rw [multisetShiftAt_union hΓ hΔ]
    apply cut (p := Bootstrapping.shiftAt L m p) hΓ.multisetShiftAt.1 hΔ.multisetShiftAt.1
    · simpa [multisetShiftAt_union_singleton hΓ hp] using h₁ m (by simp)
    · simpa [multisetShiftAt_union_singleton hΔ hp.neg, shiftAt_neg hp.isUFormula]
        using h₂ m (by simp)
  · intro Γ p hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ hp]
    apply contraction hΓ.multisetShiftAt.1
    simpa [multisetShiftAt_union_singleton (hΓ.union (IsFormulaMultiset.singleton hp)) hp,
      multisetShiftAt_union_singleton hΓ hp] using h m (by simp)
  · intro Γ p hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ hp]
    exact wk hp.shiftAt (h m (by simp))
  · simpa using (verum (L := L) (V := V))
  · intro Γ p q hΓ hp hq h
    rw [multisetShiftAt_union_singleton hΓ (IsSemiformula.or.mpr ⟨hp, hq⟩),
      shiftAt_or hp.isUFormula hq.isUFormula]
    apply or hΓ.multisetShiftAt.1
    simpa [multisetShiftAt_union_singleton (hΓ.union (IsFormulaMultiset.singleton hp)) hq,
      multisetShiftAt_union_singleton hΓ hp] using h m (by simp)
  · intro Γ p q hΓ hp hq h₁ h₂
    rw [multisetShiftAt_union_singleton hΓ (IsSemiformula.and.mpr ⟨hp, hq⟩),
      shiftAt_and hp.isUFormula hq.isUFormula]
    exact and hΓ.multisetShiftAt.1
      (by simpa [multisetShiftAt_union_singleton hΓ hp] using h₁ m (by simp))
      (by simpa [multisetShiftAt_union_singleton hΓ hq] using h₂ m (by simp))
  · intro Γ p hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ (by simp [hp]), shiftAt_all hp.isUFormula]
    apply all hΓ.multisetShiftAt hp.shiftAt
    simpa [multisetShiftAt_union_singleton hΓ.multisetShift hp.free,
      multisetShiftAt_succ_multisetShift hΓ, shiftAt_succ_free hp] using h (m + 1) le_rfl
  · intro Γ p t hΓ hp ht h
    rw [multisetShiftAt_union_singleton hΓ (by simp [hp]), shiftAt_exs hp.isUFormula]
    apply exs hΓ.multisetShiftAt.1 hp.shiftAt ht.termShiftAt
    simpa [multisetShiftAt_union_singleton hΓ (hp.substs1 ht), shiftAt_substs1 hp ht]
      using h m (by simp)

lemma shiftAt (h : Derivable L s) (m₀ : V) :
    Derivable L (multisetShiftAt L m₀ s) := by
  obtain ⟨d₀, rfl, hd₀⟩ := h
  let M := m₀ + d₀
  have hmain : ∀ d, ∀ m ≤ M, m + d ≤ M → Derivation L d →
      Derivable L (multisetShiftAt L m (fstIdx d)) := by
    intro d
    apply InductionOnHierarchy.order_induction_sigma 𝚺 1
      (P := fun e ↦ ∀ m ≤ M, m + e ≤ M → Derivation L e →
        Derivable L (multisetShiftAt L m (fstIdx e))) ?_ ?_ d
    · apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by definability)
      apply Bounding.HierarchySymbol.Definable.imp (by definability)
      apply Bounding.HierarchySymbol.Definable.imp (by definability)
      definability
    intro d ih m _ hmd hd
    apply shiftAt_step (m := m) hd
    intro e he hd' k hk
    have hke : k + e ≤ M := calc
      k + e ≤ (m + 1) + e := add_le_add hk le_rfl
      _ = m + (e + 1) := by rw [add_assoc, add_comm 1 e]
      _ ≤ m + d := add_le_add le_rfl (succ_le_iff_lt.mpr he)
      _ ≤ M := hmd
    exact ih e he k (le_trans (by simp) hke) hke hd'
  exact hmain d₀ m₀ (by simp [M]) le_rfl hd₀

end

lemma shift (h : Derivable L s) : Derivable L (multisetShift L s) := by
  simpa [multisetShiftAt_zero h.isFormulaMultiset] using Derivable.shiftAt h 0

end Derivable

end FirstOrder.Arithmetic.Bootstrapping

end FFL
