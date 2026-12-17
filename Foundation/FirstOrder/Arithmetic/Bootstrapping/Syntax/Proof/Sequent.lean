module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Shift
public import Foundation.FirstOrder.Arithmetic.HFS.Multiset

/-!
# Arithmetic coding of LK sequents

Foundation represents sequents by finite graphs of formula multiplicities.
The shift and negation operations preserve multiplicities on these codes.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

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

variable {α : Type*} [LE α] {a b : α} {P : α → Prop} in
lemma forall_le_eq_iff (h : a ≤ b) : (∀ x ≤ b, x = a → P x) ↔ P a :=
  ⟨fun H ↦ H a h rfl, fun ha _ _ hx ↦ hx ▸ ha⟩

namespace IsFormulaMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsFormulaMultiset L via isFormulaMultiset L := .mk
  ⟨fun v ↦ by simp [isFormulaMultiset, forall_le_eq_iff],
   fun v ↦ by simp [isFormulaMultiset, IsFormulaMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsFormulaMultiset L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsFormulaMultiset L :=
  .of_deltaOne definable

variable {s t p : V}

lemma isMultiset (h : IsFormulaMultiset L s) : IsMultiset s := h.1

lemma mem (h : IsFormulaMultiset L s) (hp : p ∈ domain s) : IsFormula L p := h.2 p hp

@[simp] lemma empty : IsFormulaMultiset L (∅ : V) := ⟨IsMultiset.emptyset, fun _ hp ↦ by simp at hp⟩

@[simp] lemma singleton_iff : IsFormulaMultiset L (⦃p⦄ₘ : V) ↔ IsFormula L p :=
  ⟨fun h ↦ h.2 p (by simp), fun h ↦
    ⟨IsMultiset.singleton_isMultiset p, IsMultiset.forall_mem_domain_singleton h⟩⟩

lemma singleton (hp : IsFormula L p) : IsFormulaMultiset L (⦃p⦄ₘ : V) :=
  singleton_iff.mpr hp

lemma union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    IsFormulaMultiset L (s +ₘ t) :=
  ⟨IsMultiset.union_isMultiset hs.1 ht.1, IsMultiset.forall_mem_domain_union hs.2 ht.2⟩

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

end IsFormulaMultiset

namespace IsSentenceMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsSentenceMultiset L via isSentenceMultiset L := .mk
  ⟨fun v ↦ by simp [isSentenceMultiset, forall_le_eq_iff],
   fun v ↦ by simp [isSentenceMultiset, IsSentenceMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsSentenceMultiset L := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsSentenceMultiset L :=
  .of_deltaOne definable

variable {s t p : V}

lemma isFormulaMultiset (h : IsSentenceMultiset L s) : IsFormulaMultiset L s :=
  ⟨h.1, fun p hp ↦ (h.2 p hp).isFormula⟩

@[simp] lemma empty : IsSentenceMultiset L (∅ : V) :=
  ⟨IsMultiset.emptyset, fun _ hp ↦ by simp at hp⟩

@[simp] lemma singleton_iff : IsSentenceMultiset L (⦃p⦄ₘ : V) ↔ IsSentence L p :=
  ⟨fun h ↦ h.2 p (by simp), fun h ↦
    ⟨IsMultiset.singleton_isMultiset p, IsMultiset.forall_mem_domain_singleton h⟩⟩

lemma union (hs : IsSentenceMultiset L s) (ht : IsSentenceMultiset L t) :
    IsSentenceMultiset L (s +ₘ t) :=
  ⟨IsMultiset.union_isMultiset hs.1 ht.1, IsMultiset.forall_mem_domain_union hs.2 ht.2⟩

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

instance multisetShiftAt.defined :
    𝚺ᴬ₁-Function₂[V] multisetShiftAt L via multisetShiftAtGraph L :=
  .mk fun v ↦ by simp [multisetShiftAtGraph, multisetShiftAt, IsMultiset.injMap_iff]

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

variable {f : V → V} in
private lemma IsFormulaMultiset.injOn (hs : IsFormulaMultiset L s)
    (hf : ∀ ⦃x y⦄, IsFormula L x → IsFormula L y → f x = f y → x = y) :
    ∀ x ∈ domain s, ∀ y ∈ domain s, f x = f y → x = y :=
  fun _ hx _ hy hxy ↦ hf (hs.mem hx) (hs.mem hy) hxy

variable {f : V → V} [𝚺ᴬ₁-Function₁ f] in
private lemma IsFormulaMultiset.injMap (hs : IsFormulaMultiset L s)
    (hmap : ∀ ⦃x⦄, IsFormula L x → IsFormula L (f x))
    (hinj : ∀ ⦃x y⦄, IsFormula L x → IsFormula L y → f x = f y → x = y) :
    IsFormulaMultiset L (IsMultiset.injMap f s) := by
  constructor
  · exact IsMultiset.injMap_isMultiset hs.1 (hs.injOn hinj)
  intro q hq
  rw [IsMultiset.domain_injMap] at hq
  obtain ⟨p, hp, rfl⟩ := mem_hfsImage_iff.mp hq
  exact hmap (hs.mem hp)

lemma multisetShift_union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    multisetShift L (s +ₘ t) = multisetShift L s +ₘ multisetShift L t :=
  IsMultiset.injMap_union hs.1 ht.1 <|
    by simpa using (hs.union ht).injOn fun _ _ hx hy hxy ↦
      shift_inj hx.isUFormula hy.isUFormula hxy

lemma IsFormulaMultiset.multisetShift (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetShift L s) :=
  hs.injMap (f := shift L) (fun _ h ↦ h.shift)
    (fun _ _ hx hy hxy ↦ shift_inj hx.isUFormula hy.isUFormula hxy)

@[simp] lemma multisetShiftAt_empty (m : V) : multisetShiftAt L m (∅ : V) = ∅ :=
  IsMultiset.injMap_empty

@[simp] lemma multisetShiftAt_singleton (m p : V) :
    multisetShiftAt L m (⦃p⦄ₘ : V) = ⦃shiftAt L m p⦄ₘ :=
  IsMultiset.injMap_singleton p

lemma multisetShiftAt_union (hs : IsFormulaMultiset L s) (ht : IsFormulaMultiset L t) :
    multisetShiftAt L m (s +ₘ t) = multisetShiftAt L m s +ₘ multisetShiftAt L m t :=
  IsMultiset.injMap_union hs.1 ht.1 <|
    by simpa using (hs.union ht).injOn fun _ _ hx hy hxy ↦
      shiftAt_inj hx.isUFormula hy.isUFormula hxy

lemma multisetShiftAt_union_singleton (hs : IsFormulaMultiset L s)
    (hp : IsFormula L p) :
    multisetShiftAt L m (s +ₘ ⦃p⦄ₘ) = multisetShiftAt L m s +ₘ ⦃shiftAt L m p⦄ₘ := by
  simpa using multisetShiftAt_union hs (IsFormulaMultiset.singleton hp)

lemma IsFormulaMultiset.multisetShiftAt (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetShiftAt L m s) :=
  hs.injMap (f := shiftAt L m) (fun _ h ↦ h.shiftAt)
    (fun _ _ hx hy hxy ↦ shiftAt_inj hx.isUFormula hy.isUFormula hxy)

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
  IsMultiset.injMap_union hs.1 ht.1 <|
    by simpa using (hs.union ht).injOn fun _ _ hx hy hxy ↦
      (neg_inj_iff hx.isUFormula hy.isUFormula).mp hxy

lemma IsFormulaMultiset.multisetNeg (hs : IsFormulaMultiset L s) :
    IsFormulaMultiset L (Bootstrapping.multisetNeg L s) :=
  hs.injMap (f := neg L) (fun _ h ↦ h.neg)
    (fun _ _ hx hy hxy ↦ (neg_inj_iff hx.isUFormula hy.isUFormula).mp hxy)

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

end FFL.FirstOrder.Arithmetic.Bootstrapping
