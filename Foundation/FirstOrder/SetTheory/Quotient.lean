module

public import Foundation.FirstOrder.SetTheory.FunctionSet

/-!
# Equivalence relations and quotients

This file defines equivalence relations (`IsEquivalenceOn`), equivalence classes (`eqClass`),
quotient sets (`quotientSet`), and definable lifts of unary/binary operations and predicates
(`quotientLift`, `quotientLift₂`, `quotientLiftPredicate`) in Zermelo set theory `Z`.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Relations and equivalence relations -/

/-- `R` is a binary relation on `X` (`R ⊆ X ×ˢ X`). -/
def RelOn (R X : V) : Prop := R ⊆ X ×ˢ X

def RelOn.dfn : SetTheorySemisentence 2 := f“R X. R ⊆ !prod.dfn X X”

instance RelOn.defined : ℒₛₑₜ-relation[V] RelOn via RelOn.dfn :=
  ⟨fun v ↦ by simp [RelOn, RelOn.dfn]⟩

instance RelOn.definable : ℒₛₑₜ-relation[V] RelOn := RelOn.defined.to_definable

/-- `R` is reflexive on `X`. -/
def ReflexiveOn (R X : V) : Prop := ∀ x ∈ X, ⟨x, x⟩ₖ ∈ R

def ReflexiveOn.dfn : SetTheorySemisentence 2 := f“R X. ∀ x ∈ X, !kpair.dfn x x ∈ R”

instance ReflexiveOn.defined : ℒₛₑₜ-relation[V] ReflexiveOn via ReflexiveOn.dfn :=
  ⟨fun v ↦ by simp [ReflexiveOn, ReflexiveOn.dfn]⟩

instance ReflexiveOn.definable : ℒₛₑₜ-relation[V] ReflexiveOn :=
  ReflexiveOn.defined.to_definable

/-- `R` is symmetric on `X`. -/
def SymmetricOn (R X : V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, x⟩ₖ ∈ R

def SymmetricOn.dfn : SetTheorySemisentence 2 :=
  f“R X. ∀ x ∈ X, ∀ y ∈ X, !kpair.dfn x y ∈ R → !kpair.dfn y x ∈ R”

instance SymmetricOn.defined : ℒₛₑₜ-relation[V] SymmetricOn via SymmetricOn.dfn :=
  ⟨fun v ↦ by simp [SymmetricOn, SymmetricOn.dfn]⟩

instance SymmetricOn.definable : ℒₛₑₜ-relation[V] SymmetricOn :=
  SymmetricOn.defined.to_definable

/-- `R` is transitive on `X`. -/
def TransitiveOn (R X : V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, ⟨x, y⟩ₖ ∈ R → ⟨y, z⟩ₖ ∈ R → ⟨x, z⟩ₖ ∈ R

def TransitiveOn.dfn : SetTheorySemisentence 2 :=
  f“R X. ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X,
      !kpair.dfn x y ∈ R → !kpair.dfn y z ∈ R → !kpair.dfn x z ∈ R”

instance TransitiveOn.defined : ℒₛₑₜ-relation[V] TransitiveOn via TransitiveOn.dfn :=
  ⟨fun v ↦ by simp [TransitiveOn, TransitiveOn.dfn]⟩

instance TransitiveOn.definable : ℒₛₑₜ-relation[V] TransitiveOn :=
  TransitiveOn.defined.to_definable

/-- `R` is an equivalence relation on `X`. -/
def IsEquivalenceOn (R X : V) : Prop :=
  RelOn R X ∧ ReflexiveOn R X ∧ SymmetricOn R X ∧ TransitiveOn R X

def IsEquivalenceOn.dfn : SetTheorySemisentence 2 :=
  f“R X. !RelOn.dfn R X ∧ !ReflexiveOn.dfn R X ∧ !SymmetricOn.dfn R X ∧ !TransitiveOn.dfn R X”

instance IsEquivalenceOn.defined : ℒₛₑₜ-relation[V] IsEquivalenceOn via IsEquivalenceOn.dfn :=
  ⟨fun v ↦ by simp [IsEquivalenceOn, IsEquivalenceOn.dfn]⟩

instance IsEquivalenceOn.definable : ℒₛₑₜ-relation[V] IsEquivalenceOn :=
  IsEquivalenceOn.defined.to_definable

/-! ### Equivalence classes and quotient sets -/

/-- The `R`-equivalence class `{y ∈ X | ⟨x, y⟩ₖ ∈ R}` of `x` in `X`. -/
noncomputable def eqClass (R X x : V) : V := {y ∈ X ; ⟨x, y⟩ₖ ∈ R}

def eqClass.dfn : SetTheorySemisentence 4 :=
  f“C R X x. ∀ y, y ∈ C ↔ y ∈ X ∧ !kpair.dfn x y ∈ R”

instance eqClass.defined : ℒₛₑₜ-function₃[V] eqClass via eqClass.dfn :=
  ⟨fun v ↦ by simp [eqClass.dfn, eqClass]; simp only [mem_ext_iff, mem_sep_iff]⟩

instance eqClass.definable : ℒₛₑₜ-function₃[V] eqClass := eqClass.defined.to_definable

@[simp] lemma mem_eqClass_iff {R X x y : V} : y ∈ eqClass R X x ↔ y ∈ X ∧ ⟨x, y⟩ₖ ∈ R := by
  simp [eqClass]

lemma eqClass_subset (R X x : V) : eqClass R X x ⊆ X := sep_subset

/-- The quotient set `X / R` of all `R`-equivalence classes. -/
noncomputable def quotientSet (R X : V) : V :=
  {A ∈ ℘ X ; ∃ x ∈ X, A = eqClass R X x}

def quotientSet.dfn : SetTheorySemisentence 3 :=
  f“Q R X. ∀ A, A ∈ Q ↔ A ∈ !power.dfn X ∧ ∃ x ∈ X, A = !eqClass.dfn R X x”

instance quotientSet.defined : ℒₛₑₜ-function₂[V] quotientSet via quotientSet.dfn :=
  ⟨fun v ↦ by simp [quotientSet.dfn, quotientSet]; simp only [mem_ext_iff, mem_sep_iff,
    mem_power_iff]⟩

instance quotientSet.definable : ℒₛₑₜ-function₂[V] quotientSet :=
  quotientSet.defined.to_definable

@[simp] lemma mem_quotientSet_iff {R X A : V} :
    A ∈ quotientSet R X ↔ A ⊆ X ∧ ∃ x ∈ X, A = eqClass R X x := by
  simp [quotientSet, mem_power_iff]

lemma subset_of_mem_quotientSet {R X A : V} (hA : A ∈ quotientSet R X) : A ⊆ X :=
  (mem_quotientSet_iff.mp hA).1

lemma exists_eqClass_of_mem_quotientSet {R X A : V} (hA : A ∈ quotientSet R X) :
    ∃ x ∈ X, A = eqClass R X x := (mem_quotientSet_iff.mp hA).2

lemma eqClass_mem_quotientSet {R X x : V} (hx : x ∈ X) : eqClass R X x ∈ quotientSet R X :=
  mem_quotientSet_iff.mpr ⟨eqClass_subset R X x, x, hx, rfl⟩

/-! ### Definable lifts to quotients -/

/-- Lift a unary definable function `f` to equivalence classes. -/
noncomputable def quotientLift (S Y : V) (f : V → V) [ℒₛₑₜ-function₁[V] f] (A : V) : V :=
  {z ∈ Y ; ∃ x ∈ A, ⟨f x, z⟩ₖ ∈ S}

@[simp] lemma mem_quotientLift_iff {S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {A z : V} :
    z ∈ quotientLift S Y f A ↔ z ∈ Y ∧ ∃ x ∈ A, ⟨f x, z⟩ₖ ∈ S := by
  simp [quotientLift]

instance quotientLift.definable (S Y : V) (f : V → V) [ℒₛₑₜ-function₁[V] f] :
    ℒₛₑₜ-function₁[V] (quotientLift S Y f) := by
  have h : (fun B A : V ↦ B = quotientLift S Y f A) =
      fun B A ↦ ∀ z, z ∈ B ↔ z ∈ Y ∧ ∃ x ∈ A, ⟨f x, z⟩ₖ ∈ S := by
    funext B A; exact propext (by simp only [mem_ext_iff, mem_quotientLift_iff])
  change ℒₛₑₜ-relation[V] (fun B A ↦ B = quotientLift S Y f A)
  rw [h]; definability

/-- Lift a binary definable function `f` to equivalence classes. -/
noncomputable def quotientLift₂ (T Z : V) (f : V → V → V) [ℒₛₑₜ-function₂[V] f] (A B : V) : V :=
  {z ∈ Z ; ∃ x ∈ A, ∃ y ∈ B, ⟨f x y, z⟩ₖ ∈ T}

@[simp] lemma mem_quotientLift₂_iff {T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f] {A B z : V} :
    z ∈ quotientLift₂ T Z f A B ↔ z ∈ Z ∧ ∃ x ∈ A, ∃ y ∈ B, ⟨f x y, z⟩ₖ ∈ T := by
  simp [quotientLift₂]

instance quotientLift₂.definable (T Z : V) (f : V → V → V) [ℒₛₑₜ-function₂[V] f] :
    ℒₛₑₜ-function₂[V] (quotientLift₂ T Z f) := by
  have h : (fun C A B : V ↦ C = quotientLift₂ T Z f A B) =
      fun C A B ↦ ∀ z, z ∈ C ↔ z ∈ Z ∧ ∃ x ∈ A, ∃ y ∈ B, ⟨f x y, z⟩ₖ ∈ T := by
    funext C A B; exact propext (by simp only [mem_ext_iff, mem_quotientLift₂_iff])
  change ℒₛₑₜ-relation₃[V] (fun C A B ↦ C = quotientLift₂ T Z f A B)
  rw [h]; definability

/-- Lift a unary predicate `P` to equivalence classes. -/
def quotientLiftPredicate (P : V → Prop) (A : V) : Prop := ∃ x ∈ A, P x

instance quotientLiftPredicate.definable {P : V → Prop} [ℒₛₑₜ-predicate[V] P] :
    ℒₛₑₜ-predicate[V] (quotientLiftPredicate P) := by
  unfold quotientLiftPredicate; definability

namespace IsEquivalenceOn

lemma relOn {R X : V} (h : IsEquivalenceOn R X) : RelOn R X := h.1

lemma reflexive {R X : V} (h : IsEquivalenceOn R X) : ReflexiveOn R X := h.2.1

lemma symmetric {R X : V} (h : IsEquivalenceOn R X) : SymmetricOn R X := h.2.2.1

lemma transitive {R X : V} (h : IsEquivalenceOn R X) : TransitiveOn R X := h.2.2.2

lemma mem_eqClass_self {R X x : V} (h : IsEquivalenceOn R X) (hx : x ∈ X) :
    x ∈ eqClass R X x :=
  mem_eqClass_iff.mpr ⟨hx, h.reflexive x hx⟩

lemma eqClass_eq_of_mem {R X x y : V} (h : IsEquivalenceOn R X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : ⟨x, y⟩ₖ ∈ R) :
    eqClass R X x = eqClass R X y := by
  ext z
  simp only [mem_eqClass_iff]
  exact ⟨fun ⟨hzX, hxz⟩ ↦ ⟨hzX, h.transitive y hy x hx z hzX (h.symmetric x hx y hy hxy) hxz⟩,
    fun ⟨hzX, hyz⟩ ↦ ⟨hzX, h.transitive x hx y hy z hzX hxy hyz⟩⟩

lemma eqClass_eq_iff {R X x y : V} (h : IsEquivalenceOn R X)
    (hx : x ∈ X) (hy : y ∈ X) :
    eqClass R X x = eqClass R X y ↔ ⟨x, y⟩ₖ ∈ R := by
  refine ⟨fun hEq ↦ ?_, h.eqClass_eq_of_mem hx hy⟩
  have hmem : x ∈ eqClass R X y := hEq ▸ h.mem_eqClass_self hx
  exact h.symmetric y hy x hx (mem_eqClass_iff.mp hmem).2

lemma quotientLift_eq_eqClass {R X S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {x : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y)
    (hfY : ∀ u ∈ X, f u ∈ Y)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → ⟨f u₁, f u₂⟩ₖ ∈ S)
    (hx : x ∈ X) :
    quotientLift S Y f (eqClass R X x) = eqClass S Y (f x) := by
  ext z
  simp only [mem_quotientLift_iff, mem_eqClass_iff]
  constructor
  · rintro ⟨hzY, u, ⟨huX, hxu⟩, huz⟩
    exact ⟨hzY, hS.transitive (f x) (hfY x hx) (f u) (hfY u huX) z hzY
      (hfCompat x hx u huX hxu) huz⟩
  · rintro ⟨hzY, hfxz⟩
    exact ⟨hzY, x, ⟨hx, hR.reflexive x hx⟩, hfxz⟩

lemma quotientLift_mem_quotientSet {R X S Y : V} {f : V → V} [ℒₛₑₜ-function₁[V] f] {A : V}
    (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y)
    (hfY : ∀ u ∈ X, f u ∈ Y)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → ⟨f u₁, f u₂⟩ₖ ∈ S)
    (hA : A ∈ quotientSet R X) :
    quotientLift S Y f A ∈ quotientSet S Y := by
  obtain ⟨x, hx, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
  rw [quotientLift_eq_eqClass hR hS hfY hfCompat hx]
  exact eqClass_mem_quotientSet (hfY x hx)

lemma quotientLift₂_eq_eqClass {R X S Y T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f]
    {x y : V} (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y) (hT : IsEquivalenceOn T Z)
    (hfZ : ∀ u ∈ X, ∀ v ∈ Y, f u v ∈ Z)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ∀ v₁ ∈ Y, ∀ v₂ ∈ Y,
      ⟨u₁, u₂⟩ₖ ∈ R → ⟨v₁, v₂⟩ₖ ∈ S → ⟨f u₁ v₁, f u₂ v₂⟩ₖ ∈ T)
    (hx : x ∈ X) (hy : y ∈ Y) :
    quotientLift₂ T Z f (eqClass R X x) (eqClass S Y y) = eqClass T Z (f x y) := by
  ext z
  simp only [mem_quotientLift₂_iff, mem_eqClass_iff]
  constructor
  · rintro ⟨hzZ, u, ⟨huX, hxu⟩, v, ⟨hvY, hyv⟩, huvz⟩
    exact ⟨hzZ, hT.transitive (f x y) (hfZ x hx y hy) (f u v) (hfZ u huX v hvY) z hzZ
      (hfCompat x hx u huX y hy v hvY hxu hyv) huvz⟩
  · rintro ⟨hzZ, hfxyz⟩
    exact ⟨hzZ, x, ⟨hx, hR.reflexive x hx⟩, y, ⟨hy, hS.reflexive y hy⟩, hfxyz⟩

lemma quotientLift₂_mem_quotientSet {R X S Y T Z : V} {f : V → V → V} [ℒₛₑₜ-function₂[V] f]
    {A B : V} (hR : IsEquivalenceOn R X) (hS : IsEquivalenceOn S Y) (hT : IsEquivalenceOn T Z)
    (hfZ : ∀ u ∈ X, ∀ v ∈ Y, f u v ∈ Z)
    (hfCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ∀ v₁ ∈ Y, ∀ v₂ ∈ Y,
      ⟨u₁, u₂⟩ₖ ∈ R → ⟨v₁, v₂⟩ₖ ∈ S → ⟨f u₁ v₁, f u₂ v₂⟩ₖ ∈ T)
    (hA : A ∈ quotientSet R X) (hB : B ∈ quotientSet S Y) :
    quotientLift₂ T Z f A B ∈ quotientSet T Z := by
  obtain ⟨x, hx, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
  obtain ⟨y, hy, rfl⟩ := exists_eqClass_of_mem_quotientSet hB
  rw [quotientLift₂_eq_eqClass hR hS hT hfZ hfCompat hx hy]
  exact eqClass_mem_quotientSet (hfZ x hx y hy)

lemma quotientLiftPredicate_eqClass_iff {R X : V} {P : V → Prop} {x : V}
    (hR : IsEquivalenceOn R X)
    (hCompat : ∀ u₁ ∈ X, ∀ u₂ ∈ X, ⟨u₁, u₂⟩ₖ ∈ R → (P u₁ ↔ P u₂))
    (hx : x ∈ X) :
    quotientLiftPredicate P (eqClass R X x) ↔ P x := by
  constructor
  · rintro ⟨y, hy, hPy⟩
    obtain ⟨hyX, hxy⟩ := mem_eqClass_iff.mp hy
    exact (hCompat x hx y hyX hxy).mpr hPy
  · intro hPx
    exact ⟨x, hR.mem_eqClass_self hx, hPx⟩

end IsEquivalenceOn

end FFL.FirstOrder.SetTheory
