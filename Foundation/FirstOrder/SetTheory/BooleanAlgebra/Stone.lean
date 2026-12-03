module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.Quotient
public import Mathlib.Order.SymmDiff

/-!
# Boolean filters, ideals, quotients, ultrafilters, and Stone representation

This file develops filters, ideals, quotients, ultrafilters, and the Stone representation theorem
for internal Boolean algebras over `Z` / `ZF` / `ZFC`:
- Boolean filters (`IsBooleanFilterOn`), ideals (`IsBooleanIdealOn`), principal filters/ideals,
  intersections, and directed/chain unions,
- Finite meets (`finite_meet_exists`), the Boolean finite intersection property (`HasBooleanFIP`),
  and generated Boolean filters (`generatedBooleanFilter`),
- Ultrafilters (`IsBooleanUltrafilterOn`), prime ideals (`IsPrimeBooleanIdealOn`), duality with
  maximal filters/ideals (`booleanUltrafilter_iff_maximal`, `primeBooleanIdeal_iff_maximal`), and
  the Boolean ultrafilter/prime-ideal extension theorems (`exists_booleanUltrafilter_extension`,
  `exists_primeBooleanIdeal_extension`),
- Kernels (`booleanKernel`), symmetric-difference congruence (`booleanIdealRelation`), and
  quotient Boolean algebras (`booleanQuotient`, `quotient_exists`),
- Stone sets (`stoneSet`, `stoneAlgebra`) and the Stone representation theorem
  (`stone_representation`).

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 7]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop
    (config := { maxRuleApplications := 1000, terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Boolean filters, ideals, and principal filters/ideals -/

section FiltersZ

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- A proper filter on the Boolean algebra `(B, j, m, c, z, o)`. -/
def IsBooleanFilterOn (F B _j m c z o : V) : Prop :=
  F ⊆ B ∧ o ∈ F ∧ z ∉ F ∧
  (∀ a ∈ F, ∀ b ∈ F, m ‘ ⟨a, b⟩ₖ ∈ F) ∧
  (∀ a ∈ F, ∀ b ∈ B, ⟨a, b⟩ₖ ∈ booleanOrder B m c z → b ∈ F)

/-- A proper ideal on the Boolean algebra `(B, j, m, c, z, o)`. -/
def IsBooleanIdealOn (I B j m c z o : V) : Prop :=
  I ⊆ B ∧ z ∈ I ∧ o ∉ I ∧
  (∀ a ∈ I, ∀ b ∈ I, j ‘ ⟨a, b⟩ₖ ∈ I) ∧
  (∀ a ∈ I, ∀ b ∈ B, ⟨b, a⟩ₖ ∈ booleanOrder B m c z → b ∈ I)

instance IsBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      v 0 ⊆ v 1 ∧ v 6 ∈ v 0 ∧ v 5 ∉ v 0 ∧
      (∀ a ∈ v 0, ∀ b ∈ v 0, (v 3) ‘ ⟨a, b⟩ₖ ∈ v 0) ∧
      (∀ a ∈ v 0, ∀ b ∈ v 1, (a ∈ v 1 ∧ b ∈ v 1 ∧ (v 3) ‘ ⟨a, (v 4) ‘ b⟩ₖ = v 5) → b ∈ v 0)) := by
    zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsBooleanFilterOn, mem_booleanOrder, booleanDifference]

instance IsBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      v 0 ⊆ v 1 ∧ v 5 ∈ v 0 ∧ v 6 ∉ v 0 ∧
      (∀ a ∈ v 0, ∀ b ∈ v 0, (v 2) ‘ ⟨a, b⟩ₖ ∈ v 0) ∧
      (∀ a ∈ v 0, ∀ b ∈ v 1, (b ∈ v 1 ∧ a ∈ v 1 ∧ (v 3) ‘ ⟨b, (v 4) ‘ a⟩ₖ = v 5) → b ∈ v 0)) := by
    zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsBooleanIdealOn, mem_booleanOrder, booleanDifference]

noncomputable def principalBooleanFilter (B m c z a : V) : V :=
  sep B (fun b ↦ ⟨a, b⟩ₖ ∈ booleanOrder B m c z)
    (by
      have hd : ℒₛₑₜ-predicate[V] (fun b ↦ a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) := by zdef
      exact hd.of_iff fun v ↦ by simp only [mem_booleanOrder, booleanDifference])

noncomputable def principalBooleanIdeal (B m c z a : V) : V :=
  sep B (fun b ↦ ⟨b, a⟩ₖ ∈ booleanOrder B m c z)
    (by
      have hd : ℒₛₑₜ-predicate[V] (fun b ↦ b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
      exact hd.of_iff fun v ↦ by simp only [mem_booleanOrder, booleanDifference])

@[simp] theorem mem_principalBooleanFilter {B m c z a b : V} :
    b ∈ principalBooleanFilter B m c z a ↔ b ∈ B ∧ ⟨a, b⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

@[simp] theorem mem_principalBooleanIdeal {B m c z a b : V} :
    b ∈ principalBooleanIdeal B m c z a ↔ b ∈ B ∧ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

def IsPrincipalBooleanFilterOn (F B _j m c z _o : V) : Prop :=
  ∃ a ∈ B, a ≠ z ∧ F = principalBooleanFilter B m c z a

def IsPrincipalBooleanIdealOn (I B _j m c z o : V) : Prop :=
  ∃ a ∈ B, a ≠ o ∧ I = principalBooleanIdeal B m c z a

instance principalBooleanFilter.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (principalBooleanFilter (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun F B m c z a : V ↦
      ∀ b, b ∈ F ↔ b ∈ B ∧ a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = principalBooleanFilter (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_principalBooleanFilter, mem_booleanOrder, booleanDifference]

instance principalBooleanIdeal.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (principalBooleanIdeal (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun I B m c z a : V ↦
      ∀ b, b ∈ I ↔ b ∈ B ∧ b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = principalBooleanIdeal (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_principalBooleanIdeal, mem_booleanOrder, booleanDifference]

instance IsPrincipalBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrincipalBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦ ∃ a ∈ v 1, a ≠ v 5 ∧
      ∀ b, b ∈ v 0 ↔ b ∈ v 1 ∧ a ∈ v 1 ∧ b ∈ v 1 ∧ (v 3) ‘ ⟨a, (v 4) ‘ b⟩ₖ = v 5) := by zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsPrincipalBooleanFilterOn, mem_ext_iff, mem_principalBooleanFilter,
    mem_booleanOrder, booleanDifference]

instance IsPrincipalBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrincipalBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦ ∃ a ∈ v 1, a ≠ v 6 ∧
      ∀ b, b ∈ v 0 ↔ b ∈ v 1 ∧ b ∈ v 1 ∧ a ∈ v 1 ∧ (v 3) ‘ ⟨b, (v 4) ‘ a⟩ₖ = v 5) := by zdef
  refine hd.of_iff fun v ↦ ?_
  simp only [IsPrincipalBooleanIdealOn, mem_ext_iff, mem_principalBooleanIdeal,
    mem_booleanOrder, booleanDifference]

namespace IsBooleanFilterOn

variable {F B j m c z o : V} (hF : IsBooleanFilterOn F B j m c z o)
include hF

theorem subset_carrier : F ⊆ B := hF.1
theorem one_mem : o ∈ F := hF.2.1
theorem zero_not_mem : z ∉ F := hF.2.2.1
theorem meet_mem {a b : V} (ha : a ∈ F) (hb : b ∈ F) : m ‘ ⟨a, b⟩ₖ ∈ F := hF.2.2.2.1 a ha b hb
theorem upward {a b : V} (ha : a ∈ F) (hb : b ∈ B) (hab : ⟨a, b⟩ₖ ∈ booleanOrder B m c z) : b ∈ F :=
  hF.2.2.2.2 a ha b hb hab

end IsBooleanFilterOn

theorem IsBooleanFilterOn.sInter {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o) :
    IsBooleanFilterOn (⋂ˢ K) B j m c z o := by
  have ⟨F, hF⟩ := hK
  exact ⟨fun a ha ↦ (h F hF).1 a (mem_sInter_iff_of_nonempty.mp ha F hF),
    mem_sInter_iff_of_nonempty.mpr fun A hA ↦ (h A hA).one_mem,
    fun hz ↦ (h F hF).zero_not_mem (mem_sInter_iff_of_nonempty.mp hz F hF),
    fun _ ha _ hb ↦ mem_sInter_iff_of_nonempty.mpr fun A hA ↦
      (h A hA).meet_mem (mem_sInter_iff_of_nonempty.mp ha A hA)
        (mem_sInter_iff_of_nonempty.mp hb A hA),
    fun _ ha _ hb hab ↦ mem_sInter_iff_of_nonempty.mpr fun A hA ↦
      (h A hA).upward (mem_sInter_iff_of_nonempty.mp ha A hA) hb hab⟩

theorem IsBooleanFilterOn.sUnion_of_directed {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o)
    (hDir : ∀ F ∈ K, ∀ G ∈ K, ∃ H ∈ K, F ⊆ H ∧ G ⊆ H) :
    IsBooleanFilterOn (⋃ˢ K) B j m c z o := by
  obtain ⟨F, hF⟩ := hK
  refine ⟨fun a ha ↦ ?_, mem_sUnion_iff.mpr ⟨F, hF, (h F hF).one_mem⟩, fun hz ↦ ?_,
    fun a ha b hb ↦ ?_, fun a ha b hb hab ↦ ?_⟩
  · obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha; exact (h A hA).1 a haA
  · obtain ⟨A, hA, hzA⟩ := mem_sUnion_iff.mp hz; exact (h A hA).zero_not_mem hzA
  · obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    obtain ⟨C, hC, hbC⟩ := mem_sUnion_iff.mp hb
    obtain ⟨H, hH, hAH, hCH⟩ := hDir A hA C hC
    exact mem_sUnion_iff.mpr ⟨H, hH, (h H hH).meet_mem (hAH a haA) (hCH b hbC)⟩
  · obtain ⟨A, hA, haA⟩ := mem_sUnion_iff.mp ha
    exact mem_sUnion_iff.mpr ⟨A, hA, (h A hA).upward haA hb hab⟩

theorem IsBooleanFilterOn.sUnion_of_chain {K B j m c z o : V} (hK : IsNonempty K)
    (h : ∀ F ∈ K, IsBooleanFilterOn F B j m c z o)
    (hChain : ∀ F ∈ K, ∀ G ∈ K, F ⊆ G ∨ G ⊆ F) :
    IsBooleanFilterOn (⋃ˢ K) B j m c z o :=
  IsBooleanFilterOn.sUnion_of_directed hK h fun F hF G hG ↦
    (hChain F hF G hG).elim (fun hFG ↦ ⟨G, hG, hFG, subset_refl G⟩)
      (fun hGF ↦ ⟨F, hF, subset_refl F, hGF⟩)

/-- `b` is a lower bound of `H` in `B`. -/
def BooleanLowerBound (B m c z H b : V) : Prop :=
  b ∈ B ∧ ∀ a ∈ H, ⟨b, a⟩ₖ ∈ booleanOrder B m c z

/-- `b` is the greatest lower bound (meet) of `H` in `B`. -/
def IsBooleanMeet (B m c z H b : V) : Prop :=
  BooleanLowerBound B m c z H b ∧
    ∀ d : V, BooleanLowerBound B m c z H d → ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- Boolean finite intersection property: every finite subfamily of `S` has a nonzero lower
bound. -/
def HasBooleanFIP (S B m c z : V) : Prop :=
  S ⊆ B ∧ ∀ H : V, H ⊆ S → IsFinite H → ∃ b : V, BooleanLowerBound B m c z H b ∧ b ≠ z

instance BooleanLowerBound.definable :
    Language.DefinableRel₆ ℒₛₑₜ (BooleanLowerBound (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun B m c z H b : V ↦
      b ∈ B ∧ ∀ a ∈ H, b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
  exact hd.of_iff fun v ↦ by simp only [BooleanLowerBound, mem_booleanOrder, booleanDifference]

instance IsBooleanMeet.definable : Language.DefinableRel₆ ℒₛₑₜ (IsBooleanMeet (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun B m c z H b : V ↦
      (b ∈ B ∧ ∀ a ∈ H, b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) ∧
      ∀ d : V, (d ∈ B ∧ ∀ a ∈ H, d ∈ B ∧ a ∈ B ∧ m ‘ ⟨d, c ‘ a⟩ₖ = z) →
        d ∈ B ∧ b ∈ B ∧ m ‘ ⟨d, c ‘ b⟩ₖ = z) := by zdef
  exact hd.of_iff fun v ↦ by
    simp only [IsBooleanMeet, BooleanLowerBound, mem_booleanOrder, booleanDifference]

instance HasBooleanFIP.definable : ℒₛₑₜ-relation₅[V] HasBooleanFIP := by
  have hd : ℒₛₑₜ-relation₅[V] (fun S B m c z : V ↦ S ⊆ B ∧ ∀ H : V, H ⊆ S → IsFinite H →
      ∃ b : V, (b ∈ B ∧ ∀ a ∈ H, b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) ∧ b ≠ z) := by zdef
  exact hd.of_iff fun v ↦ by
    simp only [HasBooleanFIP, BooleanLowerBound, mem_booleanOrder, booleanDifference]

noncomputable def generatedBooleanFilter (S B m c z : V) : V :=
  sep B (fun a ↦ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
    ∀ b : V, BooleanLowerBound B m c z H b → ⟨b, a⟩ₖ ∈ booleanOrder B m c z)
    (by
      have hd : ℒₛₑₜ-predicate[V] (fun a ↦ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
          ∀ b : V, (b ∈ B ∧ ∀ x ∈ H, b ∈ B ∧ x ∈ B ∧ m ‘ ⟨b, c ‘ x⟩ₖ = z) →
            b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
      exact hd.of_iff fun v ↦ by
        simp only [BooleanLowerBound, mem_booleanOrder, booleanDifference])

@[simp] theorem mem_generatedBooleanFilter {S B m c z a : V} :
    a ∈ generatedBooleanFilter S B m c z ↔ a ∈ B ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
      ∀ b : V, BooleanLowerBound B m c z H b → ⟨b, a⟩ₖ ∈ booleanOrder B m c z := mem_sep_iff

instance generatedBooleanFilter.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (generatedBooleanFilter (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun F S B m c z : V ↦ ∀ a,
      a ∈ F ↔ a ∈ B ∧ ∃ H : V, H ⊆ S ∧ IsFinite H ∧
        ∀ b : V, (b ∈ B ∧ ∀ x ∈ H, b ∈ B ∧ x ∈ B ∧ m ‘ ⟨b, c ‘ x⟩ₖ = z) →
          b ∈ B ∧ a ∈ B ∧ m ‘ ⟨b, c ‘ a⟩ₖ = z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = generatedBooleanFilter (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, mem_generatedBooleanFilter, BooleanLowerBound,
    mem_booleanOrder, booleanDifference]

def IsBooleanUltrafilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧ ∀ a ∈ B, a ∈ F ∨ c ‘ a ∈ F

def IsPrimeBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧ ∀ a ∈ B, a ∈ I ∨ c ‘ a ∈ I

def IsMaximalBooleanFilterOn (F B j m c z o : V) : Prop :=
  IsBooleanFilterOn F B j m c z o ∧
    ∀ G : V, IsBooleanFilterOn G B j m c z o → F ⊆ G → G = F

def IsMaximalBooleanIdealOn (I B j m c z o : V) : Prop :=
  IsBooleanIdealOn I B j m c z o ∧
    ∀ K : V, IsBooleanIdealOn K B j m c z o → I ⊆ K → K = I

instance IsBooleanUltrafilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsBooleanUltrafilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanUltrafilterOn
  exact Language.Definable.and IsBooleanFilterOn.definable (by zdef)

instance IsPrimeBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsPrimeBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsPrimeBooleanIdealOn
  exact Language.Definable.and IsBooleanIdealOn.definable (by zdef)

instance IsMaximalBooleanFilterOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsMaximalBooleanFilterOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsMaximalBooleanFilterOn
  refine Language.Definable.and IsBooleanFilterOn.definable
    (Language.Definable.all (Language.Definable.imp ?_ (by zdef)))
  exact IsBooleanFilterOn.definable.retraction ![0, 2, 3, 4, 5, 6, 7]

instance IsMaximalBooleanIdealOn.definable : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
    IsMaximalBooleanIdealOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsMaximalBooleanIdealOn
  refine Language.Definable.and IsBooleanIdealOn.definable
    (Language.Definable.all (Language.Definable.imp ?_ (by zdef)))
  exact IsBooleanIdealOn.definable.retraction ![0, 2, 3, 4, 5, 6, 7]

noncomputable def booleanFilterExtensions (F B j m c z o : V) : V :=
  sep (℘ B) (fun G ↦ IsBooleanFilterOn G B j m c z o ∧ F ⊆ G)
    (by
      have hd : ℒₛₑₜ-predicate[V] (fun G ↦
          (G ⊆ B ∧ o ∈ G ∧ z ∉ G ∧ (∀ a ∈ G, ∀ b ∈ G, m ‘ ⟨a, b⟩ₖ ∈ G) ∧
            ∀ a ∈ G, ∀ b ∈ B, (a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) → b ∈ G) ∧ F ⊆ G) := by zdef
      exact hd.of_iff fun v ↦ by
        simp only [IsBooleanFilterOn, mem_booleanOrder, booleanDifference])

@[simp] theorem mem_booleanFilterExtensions {F B j m c z o G : V} :
    G ∈ booleanFilterExtensions F B j m c z o ↔ IsBooleanFilterOn G B j m c z o ∧ F ⊆ G := by
  simp only [booleanFilterExtensions, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

instance booleanFilterExtensions.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 7 → V ↦ booleanFilterExtensions (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 8 → V ↦ ∀ G,
      G ∈ v 0 ↔ IsBooleanFilterOn G (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ∧ v 1 ⊆ G) := by
    refine Language.Definable.all (Language.Definable.biconditional (by zdef)
      (Language.Definable.and ?_ (by zdef)))
    exact IsBooleanFilterOn.definable.retraction ![0, 3, 4, 5, 6, 7, 8]
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanFilterExtensions (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) ↔ _
  simp only [mem_ext_iff, mem_booleanFilterExtensions]

/-! ### Kernels, ideal congruences, and quotient Boolean algebras -/

noncomputable def booleanKernel (f B Z : V) : V := {a ∈ B ; f ‘ a = Z}

@[simp] theorem mem_booleanKernel {f B Z a : V} :
    a ∈ booleanKernel f B Z ↔ a ∈ B ∧ f ‘ a = Z := mem_sep_iff

instance booleanKernel.definable : ℒₛₑₜ-function₃[V] booleanKernel := by
  have hd : ℒₛₑₜ-relation₄[V] (fun K f B Z : V ↦ ∀ a, a ∈ K ↔ a ∈ B ∧ f ‘ a = Z) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanKernel (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_booleanKernel]

theorem IsBooleanHomomorphism.kernel_isIdeal {f B D j m c z o J M C Z O : V}
    (hf : IsBooleanHomomorphism f B D j m c z o J M C Z O)
    (hB : IsBooleanAlgebraOn B j m c z o) (hD : IsBooleanAlgebraOn D J M C Z O) :
    IsBooleanIdealOn (booleanKernel f B Z) B j m c z o := by
  refine ⟨sep_subset, mem_booleanKernel.mpr ⟨hB.zero_mem, hf.map_zero⟩,
    fun ho ↦ hD.zero_ne_one ((mem_booleanKernel.mp ho).2.symm.trans hf.map_one),
    fun _ ha _ hb ↦ ?_, fun _ ha _ hb hba ↦ ?_⟩
  · obtain ⟨haB, ha⟩ := mem_booleanKernel.mp ha
    obtain ⟨hbB, hb⟩ := mem_booleanKernel.mp hb
    refine mem_booleanKernel.mpr ⟨hB.join_mem haB hbB, ?_⟩
    rw [hf.map_join haB hbB, ha, hb, hD.join_self hD.zero_mem]
  · obtain ⟨haB, ha⟩ := mem_booleanKernel.mp ha
    have he := hf.preserves_order hB hD hb haB hba
    rw [ha] at he
    exact mem_booleanKernel.mpr ⟨hb,
      hD.order_antisymm (hf.value_mem hb) hD.zero_mem he (hD.zero_le (hf.value_mem hb))⟩

noncomputable def booleanSymmDiff (j m c a b : V) : V :=
  j ‘ ⟨booleanDifference m c a b, booleanDifference m c b a⟩ₖ

instance booleanSymmDiff.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (booleanSymmDiff (V := V)) := by
  unfold booleanSymmDiff booleanDifference; zdef

noncomputable def booleanIdealRelation (I B j m c : V) : V :=
  sep (B ×ˢ B) (fun p ↦ booleanSymmDiff j m c (kpair.π₁ p) (kpair.π₂ p) ∈ I)
    (by unfold booleanSymmDiff booleanDifference; zdef)

@[simp] theorem mem_booleanIdealRelation {I B j m c a b : V} :
    ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c ↔ a ∈ B ∧ b ∈ B ∧ booleanSymmDiff j m c a b ∈ I := by
  simp [booleanIdealRelation, and_assoc]

/-- Lean `BooleanAlgebra` structure on the subtype `{a : V // a ∈ B}` for equational proofs. -/
@[instance_reducible]
noncomputable def IsBooleanAlgebraOn.carrierAlgebra {B j m c z o : V}
    (h : IsBooleanAlgebraOn B j m c z o) : BooleanAlgebra {a : V // a ∈ B} where
  le a b := ⟨a.val, b.val⟩ₖ ∈ booleanOrder B m c z
  le_refl a := h.order_refl a.property
  le_trans a b d := h.order_trans a.property b.property d.property
  le_antisymm a b hab hba := Subtype.ext (h.order_antisymm a.property b.property hab hba)
  sup a b := ⟨j ‘ ⟨a.val, b.val⟩ₖ, h.join_mem a.property b.property⟩
  inf a b := ⟨m ‘ ⟨a.val, b.val⟩ₖ, h.meet_mem a.property b.property⟩
  le_sup_left a b := h.le_join_left a.property b.property
  le_sup_right a b := h.le_join_right a.property b.property
  sup_le a b d := h.join_le a.property b.property d.property
  inf_le_left a b := h.meet_le_left a.property b.property
  inf_le_right a b := h.meet_le_right a.property b.property
  le_inf a b d := h.le_meet b.property d.property a.property
  le_sup_inf a b d := by
    change ⟨m ‘ ⟨j ‘ ⟨a.val, b.val⟩ₖ, j ‘ ⟨a.val, d.val⟩ₖ⟩ₖ,
      j ‘ ⟨a.val, m ‘ ⟨b.val, d.val⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [← h.join_distrib a.property b.property d.property]
    exact h.order_refl (h.join_mem a.property (h.meet_mem b.property d.property))
  compl a := ⟨c ‘ a.val, h.compl_mem a.property⟩
  top := ⟨o, h.one_mem⟩
  bot := ⟨z, h.zero_mem⟩
  le_top a := h.le_one a.property
  bot_le a := h.zero_le a.property
  inf_compl_le_bot a := by
    change ⟨m ‘ ⟨a.val, c ‘ a.val⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z
    rw [h.meet_compl a.property]
    exact h.order_refl h.zero_mem
  top_le_sup_compl a := by
    change ⟨o, j ‘ ⟨a.val, c ‘ a.val⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [h.join_compl a.property]
    exact h.order_refl h.one_mem

instance binaryOperation_value_definable (op : V) :
    ℒₛₑₜ-function₂[V] (fun a b ↦ op ‘ ⟨a, b⟩ₖ) := by zdef

instance unaryOperation_value_definable (op : V) :
    ℒₛₑₜ-function₁[V] (fun a ↦ op ‘ a) := by zdef

noncomputable def booleanQuotient (I B j m c : V) : V :=
  quotientSet (booleanIdealRelation I B j m c) B

noncomputable def booleanQuotientBinary (R B op A D : V) : V :=
  quotientLift₂ R B (fun a b ↦ op ‘ ⟨a, b⟩ₖ) A D

noncomputable def booleanQuotientUnary (R B op A : V) : V :=
  quotientLift R B (fun a ↦ op ‘ a) A

instance booleanQuotientBinary.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (booleanQuotientBinary (V := V)) := by
  have hd : Language.DefinableRel₆ ℒₛₑₜ (fun Y R B op A D : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ∃ b ∈ D, ⟨op ‘ ⟨a, b⟩ₖ, z⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanQuotientBinary (v 1) (v 2) (v 3) (v 4) (v 5) ↔ _
  simp only [mem_ext_iff, booleanQuotientBinary, mem_quotientLift₂_iff]

instance booleanQuotientUnary.definable : ℒₛₑₜ-function₄[V] booleanQuotientUnary := by
  have hd : ℒₛₑₜ-relation₅[V] (fun Y R B op A : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ⟨op ‘ a, z⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanQuotientUnary (v 1) (v 2) (v 3) (v 4) ↔ _
  simp only [mem_ext_iff, booleanQuotientUnary, mem_quotientLift_iff]

theorem quotientBinary_definable (R B op : V) :
    ℒₛₑₜ-function₂[V] (booleanQuotientBinary R B op) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun Y A D : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ∃ b ∈ D, ⟨op ‘ ⟨a, b⟩ₖ, z⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanQuotientBinary R B op (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, booleanQuotientBinary, mem_quotientLift₂_iff]

theorem quotientUnary_definable (R B op : V) :
    ℒₛₑₜ-function₁[V] (booleanQuotientUnary R B op) := by
  have hd : ℒₛₑₜ-relation[V] (fun Y A : V ↦
      ∀ z, z ∈ Y ↔ z ∈ B ∧ ∃ a ∈ A, ⟨op ‘ a, z⟩ₖ ∈ R) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanQuotientUnary R B op (v 1) ↔ _
  simp only [mem_ext_iff, booleanQuotientUnary, mem_quotientLift_iff]

/-! ### Stone sets and Stone algebra -/

/-- The set of all ultrafilters of `(B, j, m, c, z, o)`. -/
noncomputable def booleanUltrafilters (B j m c z o : V) : V :=
  sep (℘ B) (fun U ↦ IsBooleanUltrafilterOn U B j m c z o)
    (by
      have hd : ℒₛₑₜ-predicate[V] (fun U ↦
          (U ⊆ B ∧ o ∈ U ∧ z ∉ U ∧ (∀ a ∈ U, ∀ b ∈ U, m ‘ ⟨a, b⟩ₖ ∈ U) ∧
            ∀ a ∈ U, ∀ b ∈ B, (a ∈ B ∧ b ∈ B ∧ m ‘ ⟨a, c ‘ b⟩ₖ = z) → b ∈ U) ∧
          ∀ a ∈ B, a ∈ U ∨ c ‘ a ∈ U) := by zdef
      exact hd.of_iff fun v ↦ by
        simp only [IsBooleanUltrafilterOn, IsBooleanFilterOn, mem_booleanOrder, booleanDifference])

@[simp] theorem mem_booleanUltrafilters {B j m c z o U : V} :
    U ∈ booleanUltrafilters B j m c z o ↔ IsBooleanUltrafilterOn U B j m c z o := by
  simp only [booleanUltrafilters, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun h ↦ ⟨h.1.1, h⟩⟩

instance booleanUltrafilters.definable : Language.DefinableFunction ℒₛₑₜ
    (fun v : Fin 6 → V ↦ booleanUltrafilters (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) := by
  have hd : Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦ ∀ U,
      U ∈ v 0 ↔ IsBooleanUltrafilterOn U (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
    refine Language.Definable.all (Language.Definable.biconditional (by zdef) ?_)
    exact IsBooleanUltrafilterOn.definable.retraction ![0, 2, 3, 4, 5, 6, 7]
  refine hd.of_iff fun v ↦ ?_
  change v 0 = booleanUltrafilters (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) ↔ _
  simp only [mem_ext_iff, mem_booleanUltrafilters]

/-- The Stone clopen set `{U ∈ X | a ∈ U}` of `a`. -/
noncomputable def stoneSet (X a : V) : V := {U ∈ X ; a ∈ U}

@[simp] theorem mem_stoneSet {X a U : V} : U ∈ stoneSet X a ↔ U ∈ X ∧ a ∈ U := mem_sep_iff

instance stoneSet.definable : ℒₛₑₜ-function₂[V] stoneSet := by
  have hd : ℒₛₑₜ-relation₃[V] (fun A X a : V ↦ ∀ U, U ∈ A ↔ U ∈ X ∧ a ∈ U) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = stoneSet (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_stoneSet]

/-- The image algebra of Stone sets `{stoneSet X a | a ∈ B}`. -/
noncomputable def stoneAlgebra (B X : V) : V := {A ∈ ℘ X ; ∃ a ∈ B, A = stoneSet X a}

@[simp] theorem mem_stoneAlgebra {B X A : V} :
    A ∈ stoneAlgebra B X ↔ ∃ a ∈ B, A = stoneSet X a := by
  simp only [stoneAlgebra, mem_sep_iff, mem_power_iff]
  exact ⟨And.right, fun ⟨a, ha, heq⟩ ↦ ⟨heq ▸ sep_subset, a, ha, heq⟩⟩

instance stoneAlgebra.definable : ℒₛₑₜ-function₂[V] stoneAlgebra := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S B X : V ↦ ∀ A, A ∈ S ↔ ∃ a ∈ B, A = stoneSet X a) := by zdef
  refine hd.of_iff fun v ↦ ?_
  change v 0 = stoneAlgebra (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_stoneAlgebra]

end FiltersZ

/-! ### Theorems on Boolean filters, ideals, quotients, ultrafilters, and Stone duality -/

namespace IsBooleanAlgebraOn

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem principalBooleanFilter_isFilter {a : V} (ha : a ∈ B) (haz : a ≠ z) :
    IsBooleanFilterOn (principalBooleanFilter B m c z a) B j m c z o :=
  ⟨sep_subset, mem_principalBooleanFilter.mpr ⟨h.one_mem, h.le_one ha⟩,
   fun hz ↦
     haz (h.order_antisymm ha h.zero_mem (mem_principalBooleanFilter.mp hz).2 (h.zero_le ha)),
   fun _ hx _ hy ↦ mem_principalBooleanFilter.mpr
     ⟨h.meet_mem (mem_principalBooleanFilter.mp hx).1 (mem_principalBooleanFilter.mp hy).1,
      h.le_meet (mem_principalBooleanFilter.mp hx).1 (mem_principalBooleanFilter.mp hy).1 ha
        (mem_principalBooleanFilter.mp hx).2 (mem_principalBooleanFilter.mp hy).2⟩,
   fun _ hx _ hy hxy ↦ mem_principalBooleanFilter.mpr
     ⟨hy, h.order_trans ha (mem_principalBooleanFilter.mp hx).1 hy
       (mem_principalBooleanFilter.mp hx).2 hxy⟩⟩

theorem principalBooleanIdeal_isIdeal {a : V} (ha : a ∈ B) (hao : a ≠ o) :
    IsBooleanIdealOn (principalBooleanIdeal B m c z a) B j m c z o :=
  ⟨sep_subset, mem_principalBooleanIdeal.mpr ⟨h.zero_mem, h.zero_le ha⟩,
   fun ho ↦ hao (h.order_antisymm ha h.one_mem (h.le_one ha) (mem_principalBooleanIdeal.mp ho).2),
   fun _ hx _ hy ↦ mem_principalBooleanIdeal.mpr
     ⟨h.join_mem (mem_principalBooleanIdeal.mp hx).1 (mem_principalBooleanIdeal.mp hy).1,
      h.join_le (mem_principalBooleanIdeal.mp hx).1 (mem_principalBooleanIdeal.mp hy).1 ha
        (mem_principalBooleanIdeal.mp hx).2 (mem_principalBooleanIdeal.mp hy).2⟩,
   fun _ hx _ hy hyx ↦ mem_principalBooleanIdeal.mpr
     ⟨hy, h.order_trans hy (mem_principalBooleanIdeal.mp hx).1 ha hyx
       (mem_principalBooleanIdeal.mp hx).2⟩⟩

theorem dual_order_iff {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    ⟨a, b⟩ₖ ∈ booleanOrder B j c o ↔ ⟨b, a⟩ₖ ∈ booleanOrder B m c z := by
  rw [h.dual.order_iff_meet_eq ha hb, h.order_iff_join_eq hb ha, h.join_comm ha hb]

theorem ideal_iff_dual_filter {I : V} :
    IsBooleanIdealOn I B j m c z o ↔ IsBooleanFilterOn I B m j c o z :=
  ⟨fun hI ↦ ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1,
      fun a ha b hb hab ↦ hI.2.2.2.2 a ha b hb ((h.dual_order_iff (hI.1 a ha) hb).mp hab)⟩,
   fun hI ↦ ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2.1,
      fun a ha _ hb hba ↦ hI.upward ha hb ((h.dual_order_iff (hI.1 a ha) hb).mpr hba)⟩⟩

theorem primeIdeal_iff_dual_ultrafilter {I : V} :
    IsPrimeBooleanIdealOn I B j m c z o ↔ IsBooleanUltrafilterOn I B m j c o z := by
  simp only [IsPrimeBooleanIdealOn, IsBooleanUltrafilterOn, h.ideal_iff_dual_filter]

theorem maximalIdeal_iff_dual_maximalFilter {I : V} :
    IsMaximalBooleanIdealOn I B j m c z o ↔ IsMaximalBooleanFilterOn I B m j c o z := by
  simp only [IsMaximalBooleanIdealOn, IsMaximalBooleanFilterOn, h.ideal_iff_dual_filter]

theorem filter_complement_not_mem {F a : V} (hF : IsBooleanFilterOn F B j m c z o)
    (ha : a ∈ F) : c ‘ a ∉ F := by
  intro hc
  have he := hF.meet_mem ha hc
  rw [h.meet_compl (hF.1 a ha)] at he
  exact hF.zero_not_mem he

theorem booleanUltrafilter_isMaximal {F : V} (hF : IsBooleanUltrafilterOn F B j m c z o) :
    IsMaximalBooleanFilterOn F B j m c z o := by
  refine ⟨hF.1, fun G hG hFG ↦ subset_antisymm (fun a ha ↦ ?_) hFG⟩
  by_contra haF
  exact h.filter_complement_not_mem hG ha (hFG _ ((hF.2 a (hG.1 a ha)).resolve_left haF))

theorem primeBooleanIdeal_isMaximal {I : V} (hI : IsPrimeBooleanIdealOn I B j m c z o) :
    IsMaximalBooleanIdealOn I B j m c z o :=
  h.maximalIdeal_iff_dual_maximalFilter.mpr
    (h.dual.booleanUltrafilter_isMaximal (h.primeIdeal_iff_dual_ultrafilter.mp hI))

theorem filter_meet_ne_zero_of_complement_absent {F a b : V}
    (hF : IsBooleanFilterOn F B j m c z o) (ha : a ∈ B) (hb : b ∈ F)
    (hc : c ‘ a ∉ F) : m ‘ ⟨b, a⟩ₖ ≠ z := by
  intro he
  refine hc (hF.upward hb (h.compl_mem ha) (mem_booleanOrder.mpr ⟨hF.1 b hb, h.compl_mem ha, ?_⟩))
  unfold booleanDifference
  rwa [h.compl_involutive ha]

theorem idealRelation_isEquivalence {I : V} (hI : IsBooleanIdealOn I B j m c z o) :
    IsEquivalenceOn (booleanIdealRelation I B j m c) B := by
  let _ := h.carrierAlgebra
  have hDown : ∀ a b : {a : V // a ∈ B}, b.val ∈ I → a ≤ b → a.val ∈ I :=
    fun a b hb hab ↦ hI.2.2.2.2 b.val hb a.val a.property hab
  have hSup : ∀ a b : {a : V // a ∈ B}, a.val ∈ I → b.val ∈ I → (a ⊔ b).val ∈ I :=
    fun a b ha hb ↦ hI.2.2.2.1 a.val ha b.val hb
  refine ⟨sep_subset, fun a ha ↦ mem_booleanIdealRelation.mpr ⟨ha, ha, ?_⟩,
    fun a ha b hb hab ↦ mem_booleanIdealRelation.mpr ⟨hb, ha, ?_⟩,
    fun a ha b hb d hd hab hbd ↦ mem_booleanIdealRelation.mpr ⟨ha, hd, ?_⟩⟩
  · have he := congrArg Subtype.val (symmDiff_self (⟨a, ha⟩ : {a : V // a ∈ B}))
    change booleanSymmDiff j m c a a = z at he
    exact he.symm ▸ hI.2.1
  · have he := congrArg Subtype.val (symmDiff_comm (⟨b, hb⟩ : {a : V // a ∈ B}) ⟨a, ha⟩)
    change booleanSymmDiff j m c b a = booleanSymmDiff j m c a b at he
    exact he.symm ▸ (mem_booleanIdealRelation.mp hab).2.2
  · exact hDown _ _
      (hSup _ _ (mem_booleanIdealRelation.mp hab).2.2 (mem_booleanIdealRelation.mp hbd).2.2)
      (symmDiff_triangle (⟨a, ha⟩ : {a : V // a ∈ B}) ⟨b, hb⟩ ⟨d, hd⟩)

theorem idealRelation_compl {I a b : V} (_hI : IsBooleanIdealOn I B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨c ‘ a, c ‘ b⟩ₖ ∈ booleanIdealRelation I B j m c := by
  let _ := h.carrierAlgebra
  refine mem_booleanIdealRelation.mpr ⟨h.compl_mem ha, h.compl_mem hb, ?_⟩
  have he := congrArg Subtype.val
    (compl_symmDiff_compl (a := (⟨a, ha⟩ : {a : V // a ∈ B})) (b := ⟨b, hb⟩))
  change booleanSymmDiff j m c (c ‘ a) (c ‘ b) = booleanSymmDiff j m c a b at he
  exact he.symm ▸ (mem_booleanIdealRelation.mp hab).2.2

theorem idealRelation_meet {I a b d e : V} (hI : IsBooleanIdealOn I B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c)
    (hde : ⟨d, e⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨m ‘ ⟨a, d⟩ₖ, m ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
  let _ := h.carrierAlgebra
  have hDown : ∀ x y : {a : V // a ∈ B}, y.val ∈ I → x ≤ y → x.val ∈ I :=
    fun x y hy hxy ↦ hI.2.2.2.2 y.val hy x.val x.property hxy
  have hLeft : ⟨m ‘ ⟨a, d⟩ₖ, m ‘ ⟨b, d⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c :=
    mem_booleanIdealRelation.mpr ⟨h.meet_mem ha hd, h.meet_mem hb hd,
      hDown _ _ (mem_booleanIdealRelation.mp hab).2.2 (by
        have hle : symmDiff ((⟨a, ha⟩ : {a : V // a ∈ B}) ⊓ ⟨d, hd⟩) (⟨b, hb⟩ ⊓ ⟨d, hd⟩) ≤
            symmDiff ⟨a, ha⟩ ⟨b, hb⟩ := by rw [← inf_symmDiff_distrib_right]; exact inf_le_left
        exact hle)⟩
  have hRight : ⟨m ‘ ⟨b, d⟩ₖ, m ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c :=
    mem_booleanIdealRelation.mpr ⟨h.meet_mem hb hd, h.meet_mem hb he,
      hDown _ _ (mem_booleanIdealRelation.mp hde).2.2 (by
        have hle : symmDiff ((⟨b, hb⟩ : {a : V // a ∈ B}) ⊓ ⟨d, hd⟩) (⟨b, hb⟩ ⊓ ⟨e, he⟩) ≤
            symmDiff ⟨d, hd⟩ ⟨e, he⟩ := by rw [← inf_symmDiff_distrib_left]; exact inf_le_right
        exact hle)⟩
  exact (h.idealRelation_isEquivalence hI).transitive _ (h.meet_mem ha hd) _ (h.meet_mem hb hd)
    _ (h.meet_mem hb he) hLeft hRight

theorem idealRelation_join {I a b d e : V} (hI : IsBooleanIdealOn I B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) (hd : d ∈ B) (he : e ∈ B)
    (hab : ⟨a, b⟩ₖ ∈ booleanIdealRelation I B j m c)
    (hde : ⟨d, e⟩ₖ ∈ booleanIdealRelation I B j m c) :
    ⟨j ‘ ⟨a, d⟩ₖ, j ‘ ⟨b, e⟩ₖ⟩ₖ ∈ booleanIdealRelation I B j m c := by
  have hMeet := h.idealRelation_meet hI (h.compl_mem ha) (h.compl_mem hb)
    (h.compl_mem hd) (h.compl_mem he)
    (h.idealRelation_compl hI ha hb hab) (h.idealRelation_compl hI hd he hde)
  have hComp := h.idealRelation_compl hI (h.meet_mem (h.compl_mem ha) (h.compl_mem hd))
    (h.meet_mem (h.compl_mem hb) (h.compl_mem he)) hMeet
  rwa [← h.deMorgan_join ha hd, ← h.deMorgan_join hb he,
    h.compl_involutive (h.join_mem ha hd), h.compl_involutive (h.join_mem hb he)] at hComp

theorem idealRelation_zero_iff {I a : V} (_hI : IsBooleanIdealOn I B j m c z o) (ha : a ∈ B) :
    ⟨a, z⟩ₖ ∈ booleanIdealRelation I B j m c ↔ a ∈ I := by
  let _ := h.carrierAlgebra
  have he := congrArg Subtype.val (symmDiff_bot (a := (⟨a, ha⟩ : {a : V // a ∈ B})))
  change booleanSymmDiff j m c a z = a at he
  simp only [mem_booleanIdealRelation, ha, h.zero_mem, he, true_and]

/-- The quotient `B / I` is an internal Boolean algebra with canonical surjection `π` of kernel
`I`. -/
theorem quotient_exists {I : V} (hI : IsBooleanIdealOn I B j m c z o) :
    let R := booleanIdealRelation I B j m c
    let Q := booleanQuotient I B j m c
    ∃ J M C π : V,
      IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) ∧
      IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) ∧
      range π = Q ∧ (∀ a ∈ B, π ‘ a = eqClass R B a) ∧
      booleanKernel π B (eqClass R B z) = I := by
  let R := booleanIdealRelation I B j m c
  let Q := quotientSet R B
  have hR : IsEquivalenceOn R B := h.idealRelation_isEquivalence hI
  have hjClosed : ∀ A ∈ Q, ∀ D ∈ Q, booleanQuotientBinary R B j A D ∈ Q :=
    fun _ hA _ hD ↦ hR.quotientLift₂_mem_quotientSet hR hR
      (fun _ ha _ hb ↦ h.join_mem ha hb)
      (fun _ ha _ hb _ hd _ he ↦ h.idealRelation_join hI ha hb hd he) hA hD
  have hmClosed : ∀ A ∈ Q, ∀ D ∈ Q, booleanQuotientBinary R B m A D ∈ Q :=
    fun _ hA _ hD ↦ hR.quotientLift₂_mem_quotientSet hR hR
      (fun _ ha _ hb ↦ h.meet_mem ha hb)
      (fun _ ha _ hb _ hd _ he ↦ h.idealRelation_meet hI ha hb hd he) hA hD
  have hcClosed : ∀ A ∈ Q, booleanQuotientUnary R B c A ∈ Q :=
    fun _ hA ↦ hR.quotientLift_mem_quotientSet hR (fun _ ha ↦ h.compl_mem ha)
      (fun _ ha _ hb ↦ h.idealRelation_compl hI ha hb) hA
  obtain ⟨J, hJ, hJv⟩ := exists_binaryOperation_on Q (booleanQuotientBinary R B j)
    (quotientBinary_definable R B j) hjClosed
  obtain ⟨M, hM, hMv⟩ := exists_binaryOperation_on Q (booleanQuotientBinary R B m)
    (quotientBinary_definable R B m) hmClosed
  have hcDef := quotientUnary_definable R B c
  let C := graphOfDefinable Q Q (booleanQuotientUnary R B c) hcDef
  have hC : C ∈ Q ^ Q := graphOfDefinable_mem_function hcDef hcClosed
  have hCv : ∀ A ∈ Q, C ‘ A = booleanQuotientUnary R B c A := fun A hA ↦
    value_eq_of_kpair_mem hC (kpair_mem_graphOfDefinable_iff.mpr ⟨hA, hcClosed A hA, rfl⟩)
  have hj : ∀ a ∈ B, ∀ b ∈ B, J ‘ ⟨eqClass R B a, eqClass R B b⟩ₖ = eqClass R B (j ‘ ⟨a, b⟩ₖ) := by
    intro a ha b hb
    rw [hJv _ (eqClass_mem_quotientSet ha) _ (eqClass_mem_quotientSet hb)]
    exact hR.quotientLift₂_eq_eqClass hR hR (fun _ hx _ hy ↦ h.join_mem hx hy)
      (fun _ hx _ hy _ hu _ hv ↦ h.idealRelation_join hI hx hy hu hv) ha hb
  have hm : ∀ a ∈ B, ∀ b ∈ B, M ‘ ⟨eqClass R B a, eqClass R B b⟩ₖ = eqClass R B (m ‘ ⟨a, b⟩ₖ) := by
    intro a ha b hb
    rw [hMv _ (eqClass_mem_quotientSet ha) _ (eqClass_mem_quotientSet hb)]
    exact hR.quotientLift₂_eq_eqClass hR hR (fun _ hx _ hy ↦ h.meet_mem hx hy)
      (fun _ hx _ hy _ hu _ hv ↦ h.idealRelation_meet hI hx hy hu hv) ha hb
  have hc : ∀ a ∈ B, C ‘ (eqClass R B a) = eqClass R B (c ‘ a) := by
    intro a ha
    rw [hCv _ (eqClass_mem_quotientSet ha)]
    exact hR.quotientLift_eq_eqClass hR (fun _ hx ↦ h.compl_mem hx)
      (fun _ hx _ hy ↦ h.idealRelation_compl hI hx hy) ha
  have hBA : IsBooleanAlgebraOn Q J M C (eqClass R B z) (eqClass R B o) := by
    refine ⟨hJ, hM, hC, eqClass_mem_quotientSet h.zero_mem, eqClass_mem_quotientSet h.one_mem,
      fun he ↦ hI.2.2.1 ((h.idealRelation_zero_iff hI h.one_mem).mp
        ((hR.eqClass_eq_iff h.one_mem h.zero_mem).mp he.symm)), ?_, ?_, ?_⟩
    · intro A hA D hD
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      obtain ⟨b, hb, rfl⟩ := exists_eqClass_of_mem_quotientSet hD
      simp only [hj, hm, ha, hb, h.join_mem, h.meet_mem]
      exact ⟨congrArg (eqClass R B) (h.join_comm ha hb), congrArg (eqClass R B) (h.meet_comm ha hb),
        congrArg (eqClass R B) (h.join_absorb ha hb), congrArg (eqClass R B) (h.meet_absorb ha hb)⟩
    · intro A hA D hD E hE
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      obtain ⟨b, hb, rfl⟩ := exists_eqClass_of_mem_quotientSet hD
      obtain ⟨d, hd, rfl⟩ := exists_eqClass_of_mem_quotientSet hE
      simp only [hj, hm, ha, hb, hd, h.join_mem, h.meet_mem]
      exact ⟨congrArg (eqClass R B) (h.join_assoc ha hb hd),
        congrArg (eqClass R B) (h.meet_assoc ha hb hd),
        congrArg (eqClass R B) (h.join_distrib ha hb hd),
        congrArg (eqClass R B) (h.meet_distrib ha hb hd)⟩
    · intro A hA
      obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
      rw [hc a ha, hj a ha _ (h.compl_mem ha), hm a ha _ (h.compl_mem ha),
        h.join_compl ha, h.meet_compl ha]
      exact ⟨rfl, rfl⟩
  have hπDef : ℒₛₑₜ-function₁[V] (eqClass R B) := by zdef
  let π := graphOfDefinable B Q (eqClass R B) hπDef
  have hπ : π ∈ Q ^ B := graphOfDefinable_mem_function hπDef fun _ ha ↦ eqClass_mem_quotientSet ha
  have hπv : ∀ a ∈ B, π ‘ a = eqClass R B a := fun a ha ↦
    value_eq_of_kpair_mem hπ
      (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, eqClass_mem_quotientSet ha, rfl⟩)
  have hHom : IsBooleanHomomorphism π B Q j m c z o J M C (eqClass R B z) (eqClass R B o) :=
    ⟨hπ, hπv z h.zero_mem, hπv o h.one_mem,
     fun a ha b hb ↦ by rw [hπv _ (h.join_mem ha hb), hπv a ha, hπv b hb, hj a ha b hb],
     fun a ha b hb ↦ by rw [hπv _ (h.meet_mem ha hb), hπv a ha, hπv b hb, hm a ha b hb],
     fun a ha ↦ by rw [hπv _ (h.compl_mem ha), hπv a ha, hc a ha]⟩
  have hOnto : range π = Q := subset_antisymm (range_subset_of_mem_function hπ) fun A hA ↦ by
    obtain ⟨a, ha, rfl⟩ := exists_eqClass_of_mem_quotientSet hA
    rw [← hπv a ha]; exact value_mem_range hπ ha
  have hKer : booleanKernel π B (eqClass R B z) = I := by
    ext a
    rw [mem_booleanKernel]
    refine ⟨fun ha ↦ ?_, fun ha ↦ ⟨hI.1 a ha, ?_⟩⟩
    · rw [hπv a ha.1] at ha
      exact (h.idealRelation_zero_iff hI ha.1).mp ((hR.eqClass_eq_iff ha.1 h.zero_mem).mp ha.2)
    · rw [hπv a (hI.1 a ha)]
      exact (hR.eqClass_eq_iff (hI.1 a ha) h.zero_mem).mpr
        ((h.idealRelation_zero_iff hI (hI.1 a ha)).mpr ha)
  exact ⟨J, M, C, π, hBA, hHom, hOnto, hπv, hKer⟩

theorem ultrafilter_compl_iff {U a : V} (hU : IsBooleanUltrafilterOn U B j m c z o) (ha : a ∈ B) :
    c ‘ a ∈ U ↔ a ∉ U :=
  ⟨fun hc haU ↦ h.filter_complement_not_mem hU.1 haU hc, fun hn ↦ (hU.2 a ha).resolve_left hn⟩

theorem ultrafilter_meet_iff {U a b : V} (hU : IsBooleanUltrafilterOn U B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : m ‘ ⟨a, b⟩ₖ ∈ U ↔ a ∈ U ∧ b ∈ U :=
  ⟨fun hm ↦ ⟨hU.1.upward hm ha (h.meet_le_left ha hb), hU.1.upward hm hb (h.meet_le_right ha hb)⟩,
   fun hab ↦ hU.1.meet_mem hab.1 hab.2⟩

theorem ultrafilter_join_iff {U a b : V} (hU : IsBooleanUltrafilterOn U B j m c z o)
    (ha : a ∈ B) (hb : b ∈ B) : j ‘ ⟨a, b⟩ₖ ∈ U ↔ a ∈ U ∨ b ∈ U := by
  constructor
  · intro hj
    by_cases haU : a ∈ U
    · exact Or.inl haU
    by_cases hbU : b ∈ U
    · exact Or.inr hbU
    have hc := hU.1.meet_mem ((hU.2 a ha).resolve_left haU) ((hU.2 b hb).resolve_left hbU)
    rw [← h.deMorgan_join ha hb] at hc
    exact (h.filter_complement_not_mem hU.1 hj hc).elim
  · rintro (haU | hbU)
    · exact hU.1.upward haU (h.join_mem ha hb) (h.le_join_left ha hb)
    · exact hU.1.upward hbU (h.join_mem ha hb) (h.le_join_right ha hb)

omit h in
theorem stone_zero : stoneSet (booleanUltrafilters B j m c z o) z = ∅ := by
  ext U
  simp only [mem_stoneSet, mem_booleanUltrafilters, not_mem_empty, iff_false]
  exact fun hU ↦ hU.1.1.zero_not_mem hU.2

omit h in
theorem stone_one :
    stoneSet (booleanUltrafilters B j m c z o) o = booleanUltrafilters B j m c z o := by
  ext U
  simp only [mem_stoneSet, mem_booleanUltrafilters]
  exact ⟨And.left, fun hU ↦ ⟨hU, hU.1.one_mem⟩⟩

theorem stone_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (m ‘ ⟨a, b⟩ₖ) =
      stoneSet (booleanUltrafilters B j m c z o) a ∩
        stoneSet (booleanUltrafilters B j m c z o) b := by
  ext U
  simp only [mem_stoneSet, mem_inter_iff, mem_booleanUltrafilters]
  exact ⟨fun hu ↦ ⟨⟨hu.1, ((h.ultrafilter_meet_iff hu.1 ha hb).mp hu.2).1⟩, hu.1,
      ((h.ultrafilter_meet_iff hu.1 ha hb).mp hu.2).2⟩,
    fun hu ↦ ⟨hu.1.1, (h.ultrafilter_meet_iff hu.1.1 ha hb).mpr ⟨hu.1.2, hu.2.2⟩⟩⟩

theorem stone_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (j ‘ ⟨a, b⟩ₖ) =
      stoneSet (booleanUltrafilters B j m c z o) a ∪
        stoneSet (booleanUltrafilters B j m c z o) b := by
  ext U
  simp only [mem_stoneSet, mem_union_iff, mem_booleanUltrafilters]
  exact ⟨fun hu ↦ ((h.ultrafilter_join_iff hu.1 ha hb).mp hu.2).elim
      (fun haU ↦ Or.inl ⟨hu.1, haU⟩) (fun hbU ↦ Or.inr ⟨hu.1, hbU⟩),
    fun hu ↦ hu.elim (fun h1 ↦ ⟨h1.1, (h.ultrafilter_join_iff h1.1 ha hb).mpr (Or.inl h1.2)⟩)
      (fun h2 ↦ ⟨h2.1, (h.ultrafilter_join_iff h2.1 ha hb).mpr (Or.inr h2.2)⟩)⟩

theorem stone_compl {a : V} (ha : a ∈ B) :
    stoneSet (booleanUltrafilters B j m c z o) (c ‘ a) =
      booleanUltrafilters B j m c z o \ stoneSet (booleanUltrafilters B j m c z o) a := by
  ext U
  simp only [mem_stoneSet, mem_sdiff_iff, mem_booleanUltrafilters]
  exact ⟨fun hu ↦ ⟨hu.1, fun hv ↦ (h.ultrafilter_compl_iff hu.1 ha).mp hu.2 hv.2⟩,
    fun hu ↦ ⟨hu.1, (h.ultrafilter_compl_iff hu.1 ha).mpr fun haU ↦ hu.2 ⟨hu.1, haU⟩⟩⟩

theorem stone_isAlgebraOfSubsets :
    IsAlgebraOfSubsetsOn (stoneAlgebra B (booleanUltrafilters B j m c z o))
      (booleanUltrafilters B j m c z o) where
  subset_space _ hA := by obtain ⟨_, _, rfl⟩ := mem_stoneAlgebra.mp hA; exact sep_subset
  empty_mem := mem_stoneAlgebra.mpr ⟨z, h.zero_mem, stone_zero.symm⟩
  space_mem := mem_stoneAlgebra.mpr ⟨o, h.one_mem, stone_one.symm⟩
  union_mem _ hA _ hD := by
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_stoneAlgebra.mp hD
    exact mem_stoneAlgebra.mpr ⟨j ‘ ⟨a, b⟩ₖ, h.join_mem ha hb, (h.stone_join ha hb).symm⟩
  inter_mem _ hA _ hD := by
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    obtain ⟨b, hb, rfl⟩ := mem_stoneAlgebra.mp hD
    exact mem_stoneAlgebra.mpr ⟨m ‘ ⟨a, b⟩ₖ, h.meet_mem ha hb, (h.stone_meet ha hb).symm⟩
  compl_mem _ hA := by
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hA
    exact mem_stoneAlgebra.mpr ⟨c ‘ a, h.compl_mem ha, (h.stone_compl ha).symm⟩

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem finite_meet_exists {H : V} (hFin : IsFinite H) (hHB : H ⊆ B) :
    ∃ b : V, IsBooleanMeet B m c z H b := by
  have hAll := finiteSet_induction (P := fun H : V ↦ H ⊆ B → ∃ b : V, IsBooleanMeet B m c z H b)
    (by unfold IsBooleanMeet BooleanLowerBound booleanOrder booleanDifference; zdef)
    (fun _ ↦ ⟨o, ⟨h.one_mem, by simp⟩, fun _ hd ↦ h.le_one hd.1⟩)
    (fun x H ih hIns ↦ by
      have hx : x ∈ B := hIns x (by simp)
      have hHB : H ⊆ B := fun a ha ↦ hIns a (mem_insert.mpr (Or.inr ha))
      obtain ⟨b, hb⟩ := ih hHB
      refine ⟨m ‘ ⟨x, b⟩ₖ, ⟨h.meet_mem hx hb.1.1, fun a ha ↦ ?_⟩, fun d hd ↦ ?_⟩
      · rcases mem_insert.mp ha with rfl | ha
        · exact h.meet_le_left hx hb.1.1
        · exact h.order_trans (h.meet_mem hx hb.1.1) hb.1.1 (hHB a ha)
            (h.meet_le_right hx hb.1.1) (hb.1.2 a ha)
      · exact h.le_meet hx hb.1.1 hd.1 (hd.2 x (by simp))
          (hb.2 d ⟨hd.1, fun a ha ↦ hd.2 a (mem_insert.mpr (Or.inr ha))⟩)) hFin
  exact hAll hHB

theorem booleanFIP_iff_finite_meets_nonzero {S : V} : HasBooleanFIP S B m c z ↔
    S ⊆ B ∧ ∀ H : V, H ⊆ S → IsFinite H → ∀ b : V, IsBooleanMeet B m c z H b → b ≠ z :=
  ⟨fun hF ↦ ⟨hF.1, fun H hHS hFin b hb he ↦ by
      obtain ⟨d, hd, hdz⟩ := hF.2 H hHS hFin
      have hdb := hb.2 d hd; rw [he] at hdb
      exact hdz (h.order_antisymm hd.1 h.zero_mem hdb (h.zero_le hd.1))⟩,
   fun hF ↦ ⟨hF.1, fun H hHS hFin ↦ by
      obtain ⟨b, hb⟩ := h.finite_meet_exists hFin (subset_trans hHS hF.1)
      exact ⟨b, hb.1, hF.2 H hHS hFin b hb⟩⟩⟩

theorem filter_finite_lower_bound {F H : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hFin : IsFinite H) (hHF : H ⊆ F) : ∃ b ∈ F, BooleanLowerBound B m c z H b := by
  have hAll := finiteSet_induction
    (P := fun H : V ↦ H ⊆ F → ∃ b ∈ F, BooleanLowerBound B m c z H b)
    (by unfold BooleanLowerBound booleanOrder booleanDifference; zdef)
    (fun _ ↦ ⟨o, hF.one_mem, h.one_mem, by simp⟩)
    (fun x H ih hIns ↦ by
      have hx : x ∈ F := hIns x (by simp)
      obtain ⟨b, hbF, hb⟩ := ih fun a ha ↦ hIns a (mem_insert.mpr (Or.inr ha))
      refine ⟨m ‘ ⟨x, b⟩ₖ, hF.meet_mem hx hbF, h.meet_mem (hF.1 x hx) hb.1, fun a ha ↦ ?_⟩
      rcases mem_insert.mp ha with rfl | ha
      · exact h.meet_le_left (hF.1 _ hx) hb.1
      · exact h.order_trans (h.meet_mem (hF.1 x hx) hb.1) hb.1
          (hF.1 a (hIns a (mem_insert.mpr (Or.inr ha))))
          (h.meet_le_right (hF.1 x hx) hb.1) (hb.2 a ha)) hFin
  exact hAll hHF

theorem filter_hasBooleanFIP {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    HasBooleanFIP F B m c z :=
  ⟨hF.1, fun _ hHF hFin ↦ by
    obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin hHF
    exact ⟨b, hb, fun he ↦ hF.zero_not_mem (he ▸ hbF)⟩⟩

theorem generatedBooleanFilter_isFilter {S : V} (hS : HasBooleanFIP S B m c z) :
    IsBooleanFilterOn (generatedBooleanFilter S B m c z) B j m c z o :=
  ⟨sep_subset,
   mem_generatedBooleanFilter.mpr ⟨h.one_mem, ∅, by simp, IsFinite.empty, fun _ hb ↦ h.le_one hb.1⟩,
   fun hz ↦ by
     obtain ⟨_, H, hHS, hFin, hBound⟩ := mem_generatedBooleanFilter.mp hz
     obtain ⟨b, hb, hbz⟩ := hS.2 H hHS hFin
     exact hbz (h.order_antisymm hb.1 h.zero_mem (hBound b hb) (h.zero_le hb.1)),
   fun _ ha _ hd ↦ by
     obtain ⟨haB, H, hHS, hHFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
     obtain ⟨hdB, K, hKS, hKFin, hKd⟩ := mem_generatedBooleanFilter.mp hd
     exact mem_generatedBooleanFilter.mpr ⟨h.meet_mem haB hdB, H ∪ K,
       fun x hx ↦ (mem_union_iff.mp hx).elim (hHS x) (hKS x), hHFin.union hKFin, fun b hb ↦
         h.le_meet haB hdB hb.1
           (hHa b ⟨hb.1, fun x hx ↦ hb.2 x (mem_union_iff.mpr (Or.inl hx))⟩)
           (hKd b ⟨hb.1, fun x hx ↦ hb.2 x (mem_union_iff.mpr (Or.inr hx))⟩)⟩,
   fun _ ha _ hd had ↦ by
     obtain ⟨haB, H, hHS, hFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
     exact mem_generatedBooleanFilter.mpr
       ⟨hd, H, hHS, hFin, fun b hb ↦ h.order_trans hb.1 haB hd (hHa b hb) had⟩⟩

omit h in
theorem subset_generatedBooleanFilter {S : V} (hSB : S ⊆ B) :
    S ⊆ generatedBooleanFilter S B m c z := fun a ha ↦
  mem_generatedBooleanFilter.mpr ⟨hSB a ha, {a}, fun x hx ↦ (mem_singleton_iff.mp hx).symm ▸ ha,
    IsFinite.singleton a, fun _ hb ↦ hb.2 a (by simp)⟩

theorem generatedBooleanFilter_least {S F : V} (hF : IsBooleanFilterOn F B j m c z o)
    (hSF : S ⊆ F) : generatedBooleanFilter S B m c z ⊆ F := fun _ ha ↦ by
  obtain ⟨haB, H, hHS, hFin, hHa⟩ := mem_generatedBooleanFilter.mp ha
  obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin (subset_trans hHS hSF)
  exact hF.upward hbF haB (hHa b hb)

theorem generatedBooleanFilter_eq_of_filter {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    generatedBooleanFilter F B m c z = F :=
  subset_antisymm (h.generatedBooleanFilter_least hF (subset_refl F))
    (subset_generatedBooleanFilter hF.1)

theorem booleanFIP_zero_not_mem {S : V} (hS : HasBooleanFIP S B m c z) : z ∉ S := fun hz ↦
  (h.generatedBooleanFilter_isFilter hS).zero_not_mem (subset_generatedBooleanFilter hS.1 z hz)

theorem generatedBooleanFilter_unique {S F : V} (hS : HasBooleanFIP S B m c z)
    (hF : IsBooleanFilterOn F B j m c z o) (hSF : S ⊆ F)
    (hLeast : ∀ G : V, IsBooleanFilterOn G B j m c z o → S ⊆ G → F ⊆ G) :
    F = generatedBooleanFilter S B m c z :=
  subset_antisymm
    (hLeast _ (h.generatedBooleanFilter_isFilter hS) (subset_generatedBooleanFilter hS.1))
    (h.generatedBooleanFilter_least hF hSF)

theorem filter_insert_hasBooleanFIP {F a : V} (hF : IsBooleanFilterOn F B j m c z o)
    (ha : a ∈ B) (hc : c ‘ a ∉ F) : HasBooleanFIP (insert a F) B m c z := by
  refine ⟨fun b hb ↦ (mem_insert.mp hb).elim (fun he ↦ he ▸ ha) (hF.1 b), fun H hH hFin ↦ ?_⟩
  have hRest : H \ {a} ⊆ F := fun b hb ↦ by
    obtain ⟨hbH, hba⟩ := mem_sdiff_iff.mp hb
    rcases mem_insert.mp (hH b hbH) with he | hbF
    · exact (hba (by simp [he])).elim
    · exact hbF
  obtain ⟨b, hbF, hb⟩ := h.filter_finite_lower_bound hF hFin.sdiff hRest
  refine ⟨m ‘ ⟨b, a⟩ₖ, ⟨h.meet_mem hb.1 ha, fun d hd ↦ ?_⟩,
    h.filter_meet_ne_zero_of_complement_absent hF ha hbF hc⟩
  by_cases he : d = a
  · subst d; exact h.meet_le_right hb.1 ha
  · have hdRest : d ∈ H \ {a} := mem_sdiff_iff.mpr ⟨hd, by simpa using he⟩
    exact h.order_trans (h.meet_mem hb.1 ha) hb.1 (hF.1 d (hRest d hdRest))
      (h.meet_le_left hb.1 ha) (hb.2 d hdRest)

theorem maximalBooleanFilter_isUltrafilter {F : V} (hF : IsMaximalBooleanFilterOn F B j m c z o) :
    IsBooleanUltrafilterOn F B j m c z o := by
  refine ⟨hF.1, fun a ha ↦ ?_⟩
  by_cases hc : c ‘ a ∈ F
  · exact Or.inr hc
  · have hFIP := h.filter_insert_hasBooleanFIP hF.1 ha hc
    have hGen := h.generatedBooleanFilter_isFilter hFIP
    have hSub : insert a F ⊆ generatedBooleanFilter (insert a F) B m c z :=
      subset_generatedBooleanFilter hFIP.1
    exact Or.inl (hF.2 _ hGen (fun b hb ↦ hSub b (mem_insert.mpr (Or.inr hb))) ▸ hSub a (by simp))

theorem maximalBooleanIdeal_isPrime {I : V} (hI : IsMaximalBooleanIdealOn I B j m c z o) :
    IsPrimeBooleanIdealOn I B j m c z o :=
  h.primeIdeal_iff_dual_ultrafilter.mpr
    (h.dual.maximalBooleanFilter_isUltrafilter (h.maximalIdeal_iff_dual_maximalFilter.mp hI))

theorem booleanUltrafilter_iff_maximal {F : V} :
    IsBooleanUltrafilterOn F B j m c z o ↔ IsMaximalBooleanFilterOn F B j m c z o :=
  ⟨h.booleanUltrafilter_isMaximal, h.maximalBooleanFilter_isUltrafilter⟩

theorem primeBooleanIdeal_iff_maximal {I : V} :
    IsPrimeBooleanIdealOn I B j m c z o ↔ IsMaximalBooleanIdealOn I B j m c z o :=
  ⟨h.primeBooleanIdeal_isMaximal, h.maximalBooleanIdeal_isPrime⟩

end ZF

section ZFC

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Every proper Boolean filter extends to an ultrafilter (under Choice). -/
theorem exists_booleanUltrafilter_extension {F : V} (hF : IsBooleanFilterOn F B j m c z o) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ F ⊆ U := by
  let P := booleanFilterExtensions F B j m c z o
  have hFP : F ∈ P := mem_booleanFilterExtensions.mpr ⟨hF, subset_refl F⟩
  obtain ⟨U, hUP, hMax⟩ := zorn_of_choice (inclusionOrder_isPartialOrderOn P) fun K hK ↦ by
    rcases eq_empty_or_isNonempty K with rfl | hNe
    · exact ⟨F, hFP, by simp⟩
    · have hEach : ∀ G ∈ K, IsBooleanFilterOn G B j m c z o :=
        fun G hG ↦ (mem_booleanFilterExtensions.mp (hK.1 G hG)).1
      have hChain : ∀ G ∈ K, ∀ H ∈ K, G ⊆ H ∨ H ⊆ G := fun G hG H hH ↦
        (hK.2 G hG H hH).imp (fun h ↦ (mem_inclusionOrder.mp h).2.2)
          (fun h ↦ (mem_inclusionOrder.mp h).2.2)
      have hUnion := IsBooleanFilterOn.sUnion_of_chain hNe hEach hChain
      obtain ⟨G, hG⟩ := hNe
      have hBound : ⋃ˢ K ∈ P := mem_booleanFilterExtensions.mpr
        ⟨hUnion, subset_trans (mem_booleanFilterExtensions.mp (hK.1 G hG)).2
          (subset_sUnion_of_mem hG)⟩
      exact ⟨⋃ˢ K, hBound, fun H hH ↦ mem_inclusionOrder.mpr
        ⟨hK.1 H hH, hBound, subset_sUnion_of_mem hH⟩⟩
  have hU := mem_booleanFilterExtensions.mp hUP
  refine ⟨U, h.maximalBooleanFilter_isUltrafilter ⟨hU.1, fun G hG hUG ↦ ?_⟩, hU.2⟩
  have hGP : G ∈ P := mem_booleanFilterExtensions.mpr ⟨hG, subset_trans hU.2 hUG⟩
  exact hMax G hGP (mem_inclusionOrder.mpr ⟨hUP, hGP, hUG⟩)

theorem exists_primeBooleanIdeal_extension {I : V} (hI : IsBooleanIdealOn I B j m c z o) :
    ∃ P : V, IsPrimeBooleanIdealOn P B j m c z o ∧ I ⊆ P := by
  obtain ⟨P, hP, hIP⟩ := h.dual.exists_booleanUltrafilter_extension (h.ideal_iff_dual_filter.mp hI)
  exact ⟨P, h.primeIdeal_iff_dual_ultrafilter.mpr hP, hIP⟩

theorem exists_booleanUltrafilter_of_fip {S : V} (hS : HasBooleanFIP S B m c z) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ S ⊆ U := by
  obtain ⟨U, hU, hSub⟩ :=
    h.exists_booleanUltrafilter_extension (h.generatedBooleanFilter_isFilter hS)
  exact ⟨U, hU, subset_trans (subset_generatedBooleanFilter hS.1) hSub⟩

theorem ultrafilter_separates_difference {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (hne : booleanDifference m c a b ≠ z) :
    ∃ U : V, IsBooleanUltrafilterOn U B j m c z o ∧ a ∈ U ∧ b ∉ U := by
  obtain ⟨U, hU, hSub⟩ := h.exists_booleanUltrafilter_extension
    (h.principalBooleanFilter_isFilter (h.difference_mem ha hb) hne)
  exact ⟨U, hU, hSub a (mem_principalBooleanFilter.mpr ⟨ha, h.meet_le_left ha (h.compl_mem hb)⟩),
    (h.ultrafilter_compl_iff hU hb).mp (hSub _ (mem_principalBooleanFilter.mpr
      ⟨h.compl_mem hb, h.meet_le_right ha (h.compl_mem hb)⟩))⟩

theorem stoneSet_injective {a b : V} (ha : a ∈ B) (hb : b ∈ B)
    (he : stoneSet (booleanUltrafilters B j m c z o) a =
      stoneSet (booleanUltrafilters B j m c z o) b) : a = b := by
  have hZero : ∀ x ∈ B, ∀ y ∈ B,
      stoneSet (booleanUltrafilters B j m c z o) x =
        stoneSet (booleanUltrafilters B j m c z o) y → booleanDifference m c x y = z := by
    intro x hx y hy heq
    by_contra hn
    obtain ⟨U, hU, hxU, hyU⟩ := h.ultrafilter_separates_difference hx hy hn
    have hmem := mem_stoneSet.mpr ⟨mem_booleanUltrafilters.mpr hU, hxU⟩
    rw [heq] at hmem
    exact hyU (mem_stoneSet.mp hmem).2
  exact h.order_antisymm ha hb (mem_booleanOrder.mpr ⟨ha, hb, hZero a ha b hb he⟩)
    (mem_booleanOrder.mpr ⟨hb, ha, hZero b hb a ha he.symm⟩)

theorem booleanUltrafilters_nonempty : IsNonempty (booleanUltrafilters B j m c z o) := by
  obtain ⟨U, hU, _⟩ := h.exists_booleanUltrafilter_extension
    (h.principalBooleanFilter_isFilter h.one_mem h.zero_ne_one.symm)
  exact ⟨U, mem_booleanUltrafilters.mpr hU⟩

/-- **Stone representation theorem**: every internal Boolean algebra is isomorphic to an algebra
of subsets of its ultrafilter space under union, intersection, and relative complement. -/
theorem stone_representation :
    let X := booleanUltrafilters B j m c z o
    let A := stoneAlgebra B X
    IsAlgebraOfSubsetsOn A X ∧ ∃ J M C f : V,
      IsBooleanAlgebraOn A J M C ∅ X ∧ IsBooleanIsomorphism f B A j m c z o J M C ∅ X ∧
      (∀ a ∈ B, f ‘ a = stoneSet X a) ∧
      (∀ s ∈ A, ∀ t ∈ A, J ‘ ⟨s, t⟩ₖ = s ∪ t) ∧
      (∀ s ∈ A, ∀ t ∈ A, M ‘ ⟨s, t⟩ₖ = s ∩ t) ∧
      (∀ s ∈ A, C ‘ s = X \ s) := by
  let X := booleanUltrafilters B j m c z o
  let A := stoneAlgebra B X
  have hA : IsAlgebraOfSubsetsOn A X := h.stone_isAlgebraOfSubsets
  obtain ⟨J, M, C, hBA, hJ, hM, hC⟩ := hA.exists_booleanAlgebra h.booleanUltrafilters_nonempty
  have hSdef : ℒₛₑₜ-function₁[V] (stoneSet X) := by zdef
  let f := graphOfDefinable B A (stoneSet X) hSdef
  have hMem : ∀ a ∈ B, stoneSet X a ∈ A := fun a ha ↦ mem_stoneAlgebra.mpr ⟨a, ha, rfl⟩
  have hf : f ∈ A ^ B := graphOfDefinable_mem_function hSdef hMem
  have hv : ∀ a ∈ B, f ‘ a = stoneSet X a := fun a ha ↦
    value_eq_of_kpair_mem hf (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hMem a ha, rfl⟩)
  have hHom : IsBooleanHomomorphism f B A j m c z o J M C ∅ X :=
    ⟨hf, (hv z h.zero_mem).trans stone_zero, (hv o h.one_mem).trans stone_one,
     fun a ha b hb ↦ by
       rw [hv _ (h.join_mem ha hb), hv a ha, hv b hb, hJ _ (hMem a ha) _ (hMem b hb)]
       exact h.stone_join ha hb,
     fun a ha b hb ↦ by
       rw [hv _ (h.meet_mem ha hb), hv a ha, hv b hb, hM _ (hMem a ha) _ (hMem b hb)]
       exact h.stone_meet ha hb,
     fun a ha ↦ by
       rw [hv _ (h.compl_mem ha), hv a ha, hC _ (hMem a ha)]
       exact h.stone_compl ha⟩
  have hInj : Injective f := fun a b t hat hbt ↦ by
    have ha := (mem_of_mem_functions hf hat).1
    have hb := (mem_of_mem_functions hf hbt).1
    exact h.stoneSet_injective ha hb <| (hv a ha).symm.trans <|
      (value_eq_of_kpair_mem hf hat).trans <| (value_eq_of_kpair_mem hf hbt).symm.trans (hv b hb)
  have hOnto : range f = A := subset_antisymm (range_subset_of_mem_function hf) fun s hs ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_stoneAlgebra.mp hs
    rw [← hv a ha]; exact value_mem_range hf ha
  exact ⟨hA, J, M, C, f, hBA, ⟨⟨hHom, hInj⟩, hOnto⟩, hv, hJ, hM, hC⟩

end ZFC

end IsBooleanAlgebraOn

end FFL.FirstOrder.SetTheory
