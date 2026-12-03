module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Completion
public import Foundation.FirstOrder.SetTheory.Forcing.ForcingRelation
public import Foundation.FirstOrder.SetTheory.Forcing.GenericExtension
public import Mathlib.Tactic.FinCases

/-!
# Automorphisms of Complete Boolean Algebras, V^B, and Forcing Symmetry

Lifting complete Boolean automorphisms to `V^B`, invariance of check-names and truth
values, and symmetry of the forcing relation under poset automorphisms.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Automorphisms of Complete Boolean Algebras, Lifted Automorphisms of `V^B`, and Symmetry

For any complete Boolean algebra `(B, j, m, c, z, o)` in pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`,
choice-free), we formalize:
1. **Boolean algebra automorphisms** (`IsBooleanAutomorphism`):
   - Inversion (`IsBooleanAutomorphism.inverse_isAutomorphism`, `inverse_apply_apply`,
     `apply_inverse_apply`, `inverse_inverse`).
   - Preservation of set-indexed family joins/meets and class-indexed joins/meets
     (`preserves_familyJoin`, `preserves_familyMeet`, `preserves_classJoin`,
     `preserves_classMeet`).
2. **Lifted automorphism `vbAuto π : V → V` on `V^B`**:
   - Defined by well-founded class recursion over `t ∈ domain x`
     (`domainMem_isWellFoundedClassRelation`) so that `vbAuto π ∅ = ∅`,
     `domain (vbAuto π x) = {vbAuto π t | t ∈ domain x}`, and
     `(vbAuto π x) ‘ (vbAuto π t) = π ‘ (x ‘ t)`.
   - Simultaneous well-founded induction establishing both `InBooleanUniverse B (vbAuto π x)` and
     `vbAuto (inverse π) (vbAuto π x) = x` (`vbAuto_inBooleanUniverse_and_inv_left`), hence
     `vbAuto π` is a bijection on `V^B` with inverse `vbAuto (inverse π)` (`vbAuto_inv_left`,
     `vbAuto_inv_right`, `vbAuto_injective`, `vbAuto_surjective`).
   - Action on canonical names: `vbAuto_empty`, `vbAuto_vbConstOne`, `vbAuto_vbPair`,
     `vbAuto_vbSingleton`, `vbAuto_vbKPair`, and check-name fixation **`vbAuto_check`**
     (`vbAuto π (vbCheck o x) = vbCheck o x`).
3. **Symmetry Lemma for `V^B`**:
   - Atomic invariance (`vbAuto_memVal_and_eqVal`, `vbAuto_memVal`, `vbAuto_eqVal`) by
     `OrdinalPairLT` induction on `(vbRank B x, vbRank B y)`.
   - Full first-order formula invariance (**`vbFormulaVal_vbAuto`**):
     `⟦φ(vbAuto π ∘ e, vbAuto π ∘ ε)⟧^{V^B} = π ‘ ⟦φ(e, ε)⟧^{V^B}`.
4. **Poset automorphisms and Forcing Symmetry Lemma**:
   - Any automorphism `σ` of a partial order `(P, R)` (`IsPosetAutomorphism σ P R`) extends
     uniquely to a Boolean automorphism `π` of its complete Boolean completion `(B, e)` with
     `∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p)`
     (`IsPosetBooleanCompletion.existsUnique_automorphism_of_posetAutomorphism`), together with
     the literal dense-subset specialization for separative posets
     (`IsSeparativePartialOrderOn.existsUnique_automorphism_of_posetAutomorphism`).
   - **Forcing Symmetry Lemma (`forces_vbAuto_iff`)**:
     `p ⊩ φ(eᵥ, ε) ↔ σ ‘ p ⊩ φ(vbAuto π ∘ eᵥ, vbAuto π ∘ ε)`, and `forcesCheck_vbAuto_iff` for
     check-name parameters. -/

/-! ### Part 1: Boolean Algebra Automorphisms (Pure `Z`) -/

section BooleanAutomorphism
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A set-coded Boolean algebra automorphism of `(B, j, m, c, z, o)`. -/
def IsBooleanAutomorphism (π B j m c z o : V) : Prop :=
  IsBooleanIsomorphism π B B j m c z o j m c z o

instance IsBooleanAutomorphism.definable : Language.Definable ℒₛₑₜ
    (fun v : Fin 7 → V ↦ IsBooleanAutomorphism (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold IsBooleanAutomorphism
  exact IsBooleanIsomorphism.definable.retraction ![0, 1, 1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6]

namespace IsBooleanAutomorphism
variable {π B j m c z o : V}
variable (hπ : IsBooleanAutomorphism π B j m c z o)
include hπ

theorem toHom : IsBooleanHomomorphism π B B j m c z o j m c z o := hπ.1.1
theorem mem_function : π ∈ B ^ B := hπ.1.1.1
theorem injective : Injective π := hπ.1.2
theorem range_eq : range π = B := hπ.2
theorem map_zero : π ‘ z = z := hπ.toHom.map_zero
theorem map_one : π ‘ o = o := hπ.toHom.map_one
theorem map_join {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    π ‘ (j ‘ ⟨a, b⟩ₖ) = j ‘ ⟨π ‘ a, π ‘ b⟩ₖ := hπ.toHom.map_join ha hb
theorem map_meet {a b : V} (ha : a ∈ B) (hb : b ∈ B) :
    π ‘ (m ‘ ⟨a, b⟩ₖ) = m ‘ ⟨π ‘ a, π ‘ b⟩ₖ := hπ.toHom.map_meet ha hb
theorem map_compl {a : V} (ha : a ∈ B) : π ‘ (c ‘ a) = c ‘ (π ‘ a) := hπ.toHom.map_compl ha
theorem value_mem {a : V} (ha : a ∈ B) : π ‘ a ∈ B := hπ.toHom.value_mem ha

theorem preserves_order (hB : IsBooleanAlgebraOn B j m c z o) {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) (hab : ⟨a, b⟩ₖ ∈ booleanOrder B m c z) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder B m c z :=
  hπ.toHom.preserves_order hB hB ha hb hab

theorem order_iff (hB : IsBooleanAlgebraOn B j m c z o) {a b : V}
    (ha : a ∈ B) (hb : b ∈ B) :
    ⟨π ‘ a, π ‘ b⟩ₖ ∈ booleanOrder B m c z ↔ ⟨a, b⟩ₖ ∈ booleanOrder B m c z :=
  hπ.toHom.order_iff_of_injective hB hB hπ.injective ha hb

theorem inverse_mem_function : inverse π ∈ B ^ B := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨a, b, hba, rfl⟩ := mem_inverse_iff.mp hp
    obtain ⟨hbB, haB⟩ := kpair_mem_iff.mp ((mem_function_iff.mp hπ.mem_function).1 _ hba)
    exact kpair_mem_iff.mpr ⟨haB, hbB⟩
  · intro a haB
    obtain ⟨b, hbB, hba⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ haB)
    obtain ⟨a', hba', _⟩ := exists_unique_of_mem_function hπ.mem_function b hbB
    have hMem : ⟨b, a⟩ₖ ∈ π := by
      rwa [← hba, value_eq_of_kpair_mem hπ.mem_function hba']
    refine ExistsUnique.intro b (kpair_mem_inverse_iff.mpr hMem) ?_
    intro b' hb'
    exact hπ.injective b' b a (kpair_mem_inverse_iff.mp hb') hMem

theorem inverse_apply_apply {a : V} (ha : a ∈ B) : (inverse π) ‘ (π ‘ a) = a := by
  obtain ⟨b, hab, _⟩ := exists_unique_of_mem_function hπ.mem_function a ha
  have hEq : π ‘ a = b := value_eq_of_kpair_mem hπ.mem_function hab
  rw [hEq]
  exact value_eq_of_kpair_mem hπ.inverse_mem_function (kpair_mem_inverse_iff.mpr hab)

theorem apply_inverse_apply {b : V} (hb : b ∈ B) : π ‘ ((inverse π) ‘ b) = b := by
  obtain ⟨a, haB, rfl⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ hb)
  rw [hπ.inverse_apply_apply haB]

theorem inverse_value_mem {b : V} (hb : b ∈ B) : (inverse π) ‘ b ∈ B :=
  range_subset_of_mem_function hπ.inverse_mem_function _
    (value_mem_range hπ.inverse_mem_function hb)

theorem inverse_inverse : inverse (inverse π) = π := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, b, hba, rfl⟩ := mem_inverse_iff.mp hp
    exact kpair_mem_inverse_iff.mp hba
  · intro hp
    have hProd := (mem_function_iff.mp hπ.mem_function).1 p hp
    obtain ⟨a, _, b, _, rfl⟩ := mem_prod_iff.mp hProd
    exact kpair_mem_inverse_iff.mpr (kpair_mem_inverse_iff.mpr hp)

theorem inverse_isAutomorphism (hB : IsBooleanAlgebraOn B j m c z o) :
    IsBooleanAutomorphism (inverse π) B j m c z o := by
  have hInvFun := hπ.inverse_mem_function
  have hInjInv : Injective (inverse π) := by
    intro y₁ y₂ x h₁ h₂
    have hf : IsFunction π := IsFunction.of_mem hπ.mem_function
    exact hf.unique (kpair_mem_inverse_iff.mp h₁) (kpair_mem_inverse_iff.mp h₂)
  have hRanInv : range (inverse π) = B := by
    rw [range_inverse, domain_eq_of_mem_function hπ.mem_function]
  refine ⟨⟨⟨hInvFun, ?_, ?_, ?_, ?_, ?_⟩, hInjInv⟩, hRanInv⟩
  · conv_lhs => rw [← hπ.map_zero]
    exact hπ.inverse_apply_apply hB.zero_mem
  · conv_lhs => rw [← hπ.map_one]
    exact hπ.inverse_apply_apply hB.one_mem
  · intro a ha b hb
    apply function_injective_value hπ.mem_function hπ.injective
      (hπ.inverse_value_mem (hB.join_mem ha hb))
      (hB.join_mem (hπ.inverse_value_mem ha) (hπ.inverse_value_mem hb))
    rw [hπ.apply_inverse_apply (hB.join_mem ha hb),
      hπ.map_join (hπ.inverse_value_mem ha) (hπ.inverse_value_mem hb),
      hπ.apply_inverse_apply ha, hπ.apply_inverse_apply hb]
  · intro a ha b hb
    apply function_injective_value hπ.mem_function hπ.injective
      (hπ.inverse_value_mem (hB.meet_mem ha hb))
      (hB.meet_mem (hπ.inverse_value_mem ha) (hπ.inverse_value_mem hb))
    rw [hπ.apply_inverse_apply (hB.meet_mem ha hb),
      hπ.map_meet (hπ.inverse_value_mem ha) (hπ.inverse_value_mem hb),
      hπ.apply_inverse_apply ha, hπ.apply_inverse_apply hb]
  · intro a ha
    apply function_injective_value hπ.mem_function hπ.injective
      (hπ.inverse_value_mem (hB.compl_mem ha))
      (hB.compl_mem (hπ.inverse_value_mem ha))
    rw [hπ.apply_inverse_apply (hB.compl_mem ha),
      hπ.map_compl (hπ.inverse_value_mem ha), hπ.apply_inverse_apply ha]

theorem preserves_familyJoin (hB : IsBooleanAlgebraOn B j m c z o)
    {I s : V} {f : V → V}
    (hf : ∀ i ∈ I, f i ∈ B) (hs : IsBooleanFamilyJoin B m c z I f s) :
    IsBooleanFamilyJoin B m c z I (fun i ↦ π ‘ (f i)) (π ‘ s) := by
  refine ⟨hπ.value_mem hs.1, ?_, ?_⟩
  · intro i hi
    exact hπ.preserves_order hB (hf i hi) hs.1 (hs.2.1 i hi)
  · intro d hd hUb
    obtain ⟨a, haB, rfl⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ hd)
    apply hπ.preserves_order hB hs.1 haB
    apply hs.2.2 a haB
    intro i hi
    exact (hπ.order_iff hB (hf i hi) haB).mp (hUb i hi)

theorem preserves_familyMeet (hB : IsBooleanAlgebraOn B j m c z o)
    {I s : V} {f : V → V}
    (hf : ∀ i ∈ I, f i ∈ B) (hs : IsBooleanFamilyMeet B m c z I f s) :
    IsBooleanFamilyMeet B m c z I (fun i ↦ π ‘ (f i)) (π ‘ s) := by
  refine ⟨hπ.value_mem hs.1, ?_, ?_⟩
  · intro i hi
    exact hπ.preserves_order hB hs.1 (hf i hi) (hs.2.1 i hi)
  · intro d hd hLow
    obtain ⟨a, haB, rfl⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ hd)
    apply hπ.preserves_order hB haB hs.1
    apply hs.2.2 a haB
    intro i hi
    exact (hπ.order_iff hB haB (hf i hi)).mp (hLow i hi)

theorem preserves_classJoin (hB : IsBooleanAlgebraOn B j m c z o)
    {P : V → Prop} {f : V → V} {s : V}
    (hf : ∀ x, P x → f x ∈ B) (hs : IsBooleanClassJoin B m c z P f s) :
    IsBooleanClassJoin B m c z P (fun x ↦ π ‘ (f x)) (π ‘ s) := by
  refine ⟨hπ.value_mem hs.1, ?_, ?_⟩
  · intro x hx
    exact hπ.preserves_order hB (hf x hx) hs.1 (hs.2.1 x hx)
  · intro d hd hUb
    obtain ⟨a, haB, rfl⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ hd)
    apply hπ.preserves_order hB hs.1 haB
    apply hs.2.2 a haB
    intro x hx
    exact (hπ.order_iff hB (hf x hx) haB).mp (hUb x hx)

theorem preserves_classMeet (hB : IsBooleanAlgebraOn B j m c z o)
    {P : V → Prop} {f : V → V} {s : V}
    (hf : ∀ x, P x → f x ∈ B) (hs : IsBooleanClassMeet B m c z P f s) :
    IsBooleanClassMeet B m c z P (fun x ↦ π ‘ (f x)) (π ‘ s) := by
  refine ⟨hπ.value_mem hs.1, ?_, ?_⟩
  · intro x hx
    exact hπ.preserves_order hB hs.1 (hf x hx) (hs.2.1 x hx)
  · intro d hd hLow
    obtain ⟨a, haB, rfl⟩ := function_range_preimage hπ.mem_function (hπ.range_eq.symm ▸ hd)
    apply hπ.preserves_order hB haB hs.1
    apply hs.2.2 a haB
    intro x hx
    exact (hπ.order_iff hB haB (hf x hx)).mp (hLow x hx)

end IsBooleanAutomorphism

end BooleanAutomorphism

/-! ### Part 2: Lifted Automorphism `vbAuto π` on `V^B` (Pure `ZF`) -/

section VBAutomorphism
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Recursion step for lifting a Boolean automorphism `π` to `V^B`: given `x` and the recursive
graph `g` on `domain x`, returns `{⟨g ‘ t, π ‘ b⟩ₖ | t ∈ domain x ∧ ⟨t, b⟩ₖ ∈ x}` intersected
with `range g ×ˢ range π`. -/
noncomputable def vbAutoStep (π x g : V) : V :=
  {p ∈ range g ×ˢ range π ;
    ∃ t ∈ domain x, ∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ u : V, ⟨t, u⟩ₖ ∈ g ∧ p = ⟨u, π ‘ b⟩ₖ}

@[simp] theorem mem_vbAutoStep_iff {π x g p : V} :
    p ∈ vbAutoStep π x g ↔
      p ∈ range g ×ˢ range π ∧
      ∃ t ∈ domain x, ∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ u : V, ⟨t, u⟩ₖ ∈ g ∧ p = ⟨u, π ‘ b⟩ₖ :=
  mem_sep_iff

instance vbAutoStep.definable (π : V) : ℒₛₑₜ-function₂[V] (vbAutoStep π) := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S x g : V ↦
      ∀ p : V, p ∈ S ↔
        p ∈ range g ×ˢ range π ∧
        ∃ t ∈ domain x, ∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ ∃ u : V, ⟨t, u⟩ₖ ∈ g ∧ p = ⟨u, π ‘ b⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbAutoStep π (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_vbAutoStep_iff]

/-- The lifted automorphism `vbAuto π : V → V` on `V^B`, defined by well-founded class recursion
over `t ∈ domain x`. -/
noncomputable def vbAuto (π : V) : V → V :=
  classRecursion (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbAutoStep π) (vbAutoStep.definable π)

instance vbAuto.definable (π : V) : ℒₛₑₜ-function₁[V] (vbAuto π) :=
  classRecursion.definable (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbAutoStep π) (vbAutoStep.definable π)

/-- Raw membership characterization of `vbAuto π x`. -/
theorem mem_vbAuto_iff (π x p : V) :
    p ∈ vbAuto π x ↔
      kpair.π₂ p ∈ range π ∧
      ∃ t ∈ domain x, ∃ b : V, ⟨t, b⟩ₖ ∈ x ∧ p = ⟨vbAuto π t, π ‘ b⟩ₖ := by
  set Pred := relationExtensionSet (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    domainMem_isWellFoundedClassRelation.setLike x
  have hEq := classRecursion_eq (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
    vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
    (vbAutoStep π) (vbAutoStep.definable π) (x := x) trivial
  change vbAuto π x = vbAutoStep π x (classFunctionRestriction (vbAuto π) (vbAuto.definable π) Pred)
    at hEq
  rw [hEq, mem_vbAutoStep_iff]
  constructor
  · rintro ⟨hpProd, t, ht, b, htb, u, htu, rfl⟩
    obtain ⟨_, rfl⟩ := kpair_mem_classFunctionRestriction.mp htu
    exact ⟨by simpa only [kpair.π₂_kpair] using (kpair_mem_iff.mp hpProd).2, t, ht, b, htb, rfl⟩
  · rintro ⟨hp2, t, ht, b, htb, rfl⟩
    have htu : ⟨t, vbAuto π t⟩ₖ ∈
        classFunctionRestriction (vbAuto π) (vbAuto.definable π) Pred :=
      kpair_mem_classFunctionRestriction.mpr
        ⟨(mem_relationExtensionSet _ _ _ _ _).mpr ⟨trivial, trivial, ht⟩, rfl⟩
    refine ⟨kpair_mem_iff.mpr ⟨mem_range_of_kpair_mem htu, ?_⟩, t, ht, b, htb, vbAuto π t, htu, rfl⟩
    simpa only [kpair.π₂_kpair] using hp2

/-- The empty name maps to the empty name: `vbAuto π ∅ = ∅`. -/
@[simp] theorem vbAuto_empty (π : V) : vbAuto π (∅ : V) = ∅ := by
  ext p
  rw [mem_vbAuto_iff]
  simp only [not_mem_empty, iff_false, not_and, not_exists]
  intro _ t ht
  obtain ⟨b, htb⟩ := mem_domain_iff.mp ht
  exact False.elim (not_mem_empty htb)

/-- Membership in `vbAuto π x` for `x ∈ V^B` and a Boolean automorphism `π`. -/
theorem mem_vbAuto_iff_of_inVB {π B j m c z o x p : V}
    (hπ : IsBooleanAutomorphism π B j m c z o) (hx : InBooleanUniverse B x) :
    p ∈ vbAuto π x ↔ ∃ t ∈ domain x, p = ⟨vbAuto π t, π ‘ (x ‘ t)⟩ₖ := by
  rw [mem_vbAuto_iff]
  have hxFun := mem_function_of_inBooleanUniverse hx
  constructor
  · rintro ⟨_, t, ht, b, htb, rfl⟩
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hxFun htb
    exact ⟨t, ht, by rw [hVal]⟩
  · rintro ⟨t, ht, rfl⟩
    have hxtB := vbVal_mem_carrier hx ht
    obtain ⟨b, htb, _⟩ := exists_unique_of_mem_function hxFun t ht
    have hVal : x ‘ t = b := value_eq_of_kpair_mem hxFun htb
    refine ⟨?_, t, ht, b, htb, by rw [hVal]⟩
    rw [kpair.π₂_kpair, hπ.range_eq]
    exact hπ.value_mem hxtB

/-- Simultaneous well-founded induction on `t ∈ domain x` establishing both that `vbAuto π`
preserves `V^B` and that `vbAuto (inverse π)` is a left inverse to `vbAuto π` on `V^B`. -/
theorem vbAuto_inBooleanUniverse_and_inv_left {π B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) :
    ∀ x : V, InBooleanUniverse B x →
      InBooleanUniverse B (vbAuto π x) ∧ vbAuto (inverse π) (vbAuto π x) = x := by
  have hπInv := hπ.inverse_isAutomorphism hB
  let := InBooleanUniverse.definable B
  let := vbAuto.definable π
  let := vbAuto.definable (inverse π)
  have hAll : ∀ x : V, True →
      (InBooleanUniverse B x →
        InBooleanUniverse B (vbAuto π x) ∧ vbAuto (inverse π) (vbAuto π x) = x) := by
    apply classRelation_induction (fun _ : V ↦ True) (fun t x : V ↦ t ∈ domain x)
      vbValTrue_definable vbValDomainMem_definable domainMem_isWellFoundedClassRelation
      (fun x ↦ InBooleanUniverse B x →
        InBooleanUniverse B (vbAuto π x) ∧ vbAuto (inverse π) (vbAuto π x) = x)
      (by definability)
    intro x _ ih hx
    let D : V := range (classFunctionRestriction (vbAuto π) (vbAuto.definable π) (domain x))
    have hMemD (u : V) : u ∈ D ↔ ∃ t ∈ domain x, u = vbAuto π t := by
      simp only [D, mem_range_iff]
      constructor
      · rintro ⟨t, htu⟩
        obtain ⟨ht, rfl⟩ := kpair_mem_classFunctionRestriction.mp htu
        exact ⟨t, ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, kpair_mem_classFunctionRestriction.mpr ⟨ht, rfl⟩⟩
    have hDFun : vbAuto π x ∈ B ^ D := by
      apply mem_function.intro
      · intro p hp
        obtain ⟨t, ht, rfl⟩ := (mem_vbAuto_iff_of_inVB hπ hx).mp hp
        exact kpair_mem_iff.mpr
          ⟨(hMemD _).mpr ⟨t, ht, rfl⟩, hπ.value_mem (vbVal_mem_carrier hx ht)⟩
      · intro u hu
        obtain ⟨t, ht, rfl⟩ := (hMemD u).mp hu
        refine ExistsUnique.intro (π ‘ (x ‘ t))
          ((mem_vbAuto_iff_of_inVB hπ hx).mpr ⟨t, ht, rfl⟩) ?_
        intro c hc
        obtain ⟨t', ht', hEqPair⟩ := (mem_vbAuto_iff_of_inVB hπ hx).mp hc
        obtain ⟨hEqT, hEqC⟩ := kpair_inj hEqPair
        have htEq : t = t' := by
          have h1 := (ih t trivial ht (inBooleanUniverse_of_mem_domain hx ht)).2
          have h2 := (ih t' trivial ht' (inBooleanUniverse_of_mem_domain hx ht')).2
          rw [← h1, hEqT, h2]
        rw [hEqC, htEq]
    have hAxVB : InBooleanUniverse B (vbAuto π x) :=
      inBooleanUniverse_of_function_to_carrier hDFun (fun u hu ↦ by
        obtain ⟨t, ht, rfl⟩ := (hMemD u).mp hu
        exact (ih t trivial ht (inBooleanUniverse_of_mem_domain hx ht)).1)
    have hDomAx : domain (vbAuto π x) = D := domain_eq_of_mem_function hDFun
    have hValAx (t : V) (ht : t ∈ domain x) : (vbAuto π x) ‘ (vbAuto π t) = π ‘ (x ‘ t) :=
      value_eq_of_kpair_mem hDFun ((mem_vbAuto_iff_of_inVB hπ hx).mpr ⟨t, ht, rfl⟩)
    refine ⟨hAxVB, ?_⟩
    have hxFun := mem_function_of_inBooleanUniverse hx
    ext p
    rw [mem_vbAuto_iff_of_inVB hπInv hAxVB, hDomAx]
    constructor
    · rintro ⟨u, huD, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (hMemD u).mp huD
      rw [(ih t trivial ht (inBooleanUniverse_of_mem_domain hx ht)).2,
        hValAx t ht, hπ.inverse_apply_apply (vbVal_mem_carrier hx ht)]
      obtain ⟨b, htb, _⟩ := exists_unique_of_mem_function hxFun t ht
      rwa [value_eq_of_kpair_mem hxFun htb]
    · intro hp
      have hpProd := (mem_function_iff.mp hxFun).1 p hp
      obtain ⟨t, ht, b, _, rfl⟩ := mem_prod_iff.mp hpProd
      have hVal : x ‘ t = b := value_eq_of_kpair_mem hxFun hp
      refine ⟨vbAuto π t, (hMemD _).mpr ⟨t, ht, rfl⟩, ?_⟩
      rw [(ih t trivial ht (inBooleanUniverse_of_mem_domain hx ht)).2,
        hValAx t ht, hπ.inverse_apply_apply (vbVal_mem_carrier hx ht), hVal]
  exact fun x hx ↦ hAll x trivial hx

/-- `vbAuto π` preserves `V^B`. -/
theorem vbAuto_inBooleanUniverse {π B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) (hx : InBooleanUniverse B x) :
    InBooleanUniverse B (vbAuto π x) :=
  (vbAuto_inBooleanUniverse_and_inv_left hB hπ x hx).1

/-- Left inverse law on `V^B`: `vbAuto (inverse π) (vbAuto π x) = x`. -/
theorem vbAuto_inv_left {π B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) (hx : InBooleanUniverse B x) :
    vbAuto (inverse π) (vbAuto π x) = x :=
  (vbAuto_inBooleanUniverse_and_inv_left hB hπ x hx).2

/-- Right inverse law on `V^B`: `vbAuto π (vbAuto (inverse π) x) = x`. -/
theorem vbAuto_inv_right {π B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) (hx : InBooleanUniverse B x) :
    vbAuto π (vbAuto (inverse π) x) = x := by
  have h := vbAuto_inv_left hB (hπ.inverse_isAutomorphism hB) hx
  rwa [hπ.inverse_inverse] at h

/-- `vbAuto π` is injective on `V^B`. -/
theorem vbAuto_injective {π B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hEq : vbAuto π x = vbAuto π y) : x = y := by
  rw [← vbAuto_inv_left hB hπ hx, hEq, vbAuto_inv_left hB hπ hy]

/-- `vbAuto π` is surjective onto `V^B`. -/
theorem vbAuto_surjective {π B j m c z o y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) (hy : InBooleanUniverse B y) :
    ∃ x : V, InBooleanUniverse B x ∧ vbAuto π x = y :=
  ⟨vbAuto (inverse π) y,
    vbAuto_inBooleanUniverse hB (hπ.inverse_isAutomorphism hB) hy,
    vbAuto_inv_right hB hπ hy⟩

/-- Domain of `vbAuto π x` for `x ∈ V^B`: `{vbAuto π t | t ∈ domain x}`. -/
theorem mem_domain_vbAuto_iff {π B j m c z o x u : V}
    (hπ : IsBooleanAutomorphism π B j m c z o) (hx : InBooleanUniverse B x) :
    u ∈ domain (vbAuto π x) ↔ ∃ t ∈ domain x, u = vbAuto π t := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht, hEq⟩ := (mem_vbAuto_iff_of_inVB hπ hx).mp hc
    exact ⟨t, ht, (kpair_inj hEq).1⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨π ‘ (x ‘ t), (mem_vbAuto_iff_of_inVB hπ hx).mpr ⟨t, ht, rfl⟩⟩

/-- Evaluation of `vbAuto π x` on `vbAuto π t`: `(vbAuto π x) ‘ (vbAuto π t) = π ‘ (x ‘ t)`. -/
theorem vbAuto_apply {π B j m c z o x t : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    (vbAuto π x) ‘ (vbAuto π t) = π ‘ (x ‘ t) :=
  value_eq_of_kpair_mem
    (mem_function_of_inBooleanUniverse (vbAuto_inBooleanUniverse hB hπ hx))
    ((mem_vbAuto_iff_of_inVB hπ hx).mpr ⟨t, ht, rfl⟩)

/-- Action of `vbAuto π` on constant-`o` names `vbConstOne o D`. -/
theorem vbAuto_vbConstOne {π B j m c z o D D' : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t)
    (hD' : ∀ u, u ∈ D' ↔ ∃ t ∈ D, u = vbAuto π t) :
    vbAuto π (vbConstOne o D) = vbConstOne o D' := by
  have hCVB := vbConstOne_inBooleanUniverse hB hD
  ext p
  rw [mem_vbAuto_iff_of_inVB hπ hCVB, domain_vbConstOne]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [vbConstOne_apply ht, hπ.map_one]
    exact kpair_mem_iff.mpr ⟨(hD' _).mpr ⟨t, ht, rfl⟩, mem_singleton_iff.mpr rfl⟩
  · intro hp
    obtain ⟨u, huD', b, hb, rfl⟩ := mem_prod_iff.mp hp
    rw [mem_singleton_iff.mp hb]
    obtain ⟨t, ht, rfl⟩ := (hD' u).mp huD'
    exact ⟨t, ht, by rw [vbConstOne_apply ht, hπ.map_one]⟩

/-- Action of `vbAuto π` on unordered pairs `vbPair o x y`. -/
theorem vbAuto_vbPair {π B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbAuto π (vbPair o x y) = vbPair o (vbAuto π x) (vbAuto π y) := by
  apply vbAuto_vbConstOne hB hπ (fun t ht ↦ by
    rcases mem_doubleton_iff.mp ht with rfl | rfl <;> assumption)
  intro u
  simp only [mem_doubleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, rfl⟩
  · rintro ⟨t, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Action of `vbAuto π` on singletons `vbSingleton o x`. -/
theorem vbAuto_vbSingleton {π B j m c z o x : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) :
    vbAuto π (vbSingleton o x) = vbSingleton o (vbAuto π x) :=
  vbAuto_vbPair hB hπ hx hx

/-- Action of `vbAuto π` on Kuratowski ordered pairs `vbKPair o x y`. -/
theorem vbAuto_vbKPair {π B j m c z o x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbAuto π (vbKPair o x y) = vbKPair o (vbAuto π x) (vbAuto π y) := by
  unfold vbKPair
  rw [vbAuto_vbPair hB hπ (vbSingleton_inBooleanUniverse hB hx) (vbPair_inBooleanUniverse hB hx hy),
    vbAuto_vbSingleton hB hπ hx, vbAuto_vbPair hB hπ hx hy]

/-- Every Boolean automorphism fixes all canonical check names:
`vbAuto π (vbCheck o x) = vbCheck o x`. -/
theorem vbAuto_check {π B j m c z o : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) :
    ∀ x : V, vbAuto π (vbCheck o x) = vbCheck o x := by
  let := vbAuto.definable π
  let := vbCheck.definable o
  apply membership_induction (P := fun x ↦ vbAuto π (vbCheck o x) = vbCheck o x) (by definability)
  intro x ih
  have hxVB := vbCheck_inBooleanUniverse hB x
  ext p
  rw [mem_vbAuto_iff_of_inVB hπ hxVB]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [vbCheck_apply ht, hπ.map_one]
    obtain ⟨y, hyx, rfl⟩ := mem_domain_vbCheck_iff.mp ht
    rw [ih y hyx]
    exact kpair_mem_vbCheck_iff.mpr ⟨⟨y, hyx, rfl⟩, rfl⟩
  · intro hp
    have hpProd := (mem_function_iff.mp (vbCheck_mem_function hB.one_mem x)).1 p hp
    obtain ⟨t, _, b, _, rfl⟩ := mem_prod_iff.mp hpProd
    obtain ⟨⟨y, hyx, rfl⟩, hbo⟩ := kpair_mem_vbCheck_iff.mp hp
    rw [hbo]
    have ht : vbCheck o y ∈ domain (vbCheck o x) :=
      mem_domain_vbCheck_iff.mpr ⟨y, hyx, rfl⟩
    refine ⟨vbCheck o y, ht, ?_⟩
    rw [ih y hyx, vbCheck_apply ht, hπ.map_one]

/-! ### Part 3: Atomic and First-Order Formula Symmetry Lemma in `V^B` -/

/-- Atomic invariance of `vbMemVal` and `vbEqVal` under `vbAuto π`, proved simultaneously by
well-founded induction on `(vbRank B x, vbRank B y)` over `OrdinalPairLT`. -/
theorem vbAuto_memVal_and_eqVal {π B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o) :
    ∀ x y : V, InBooleanUniverse B x → InBooleanUniverse B y →
      vbMemVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbMemVal B j m c z x y) ∧
      vbEqVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbEqVal B j m c z x y) := by
  have hB := hComp.1
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbAuto.definable π
  let := vbMemVal.definable B j m c z
  let := vbEqVal.definable B j m c z
  have hAll : ∀ w : V, IsOrdinalPair w →
      ∀ x y : V, InBooleanUniverse B x → InBooleanUniverse B y →
        ⟨vbRank B x, vbRank B y⟩ₖ = w →
        vbMemVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbMemVal B j m c z x y) ∧
        vbEqVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbEqVal B j m c z x y) := by
    apply classRelation_induction (IsOrdinalPair (V := V)) OrdinalPairLT
      IsOrdinalPair.definable OrdinalPairLT.definable ordinalPairLT_isWellFoundedClassRelation
      (fun w ↦ ∀ x y : V, InBooleanUniverse B x → InBooleanUniverse B y →
        ⟨vbRank B x, vbRank B y⟩ₖ = w →
        vbMemVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbMemVal B j m c z x y) ∧
        vbEqVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbEqVal B j m c z x y))
      (by definability)
    intro w _ ih x y hx hy hRankEq
    subst hRankEq
    have hα := vbRank_isOrdinal B x
    have hβ := vbRank_isOrdinal B y
    have hAx := vbAuto_inBooleanUniverse hB hπ hx
    have hAy := vbAuto_inBooleanUniverse hB hπ hy
    -- Step 1: Membership invariance `‖vbAuto π x ∈ vbAuto π y‖ = π ‘ ‖x ∈ y‖`.
    have hMemEq : vbMemVal B j m c z (vbAuto π x) (vbAuto π y) =
        π ‘ (vbMemVal B j m c z x y) := by
      have hJOrig := hπ.preserves_familyJoin hB
        (fun t ht ↦ hB.meet_mem
          (vbEqVal_mem hComp hx (inBooleanUniverse_of_mem_domain hy ht))
          (vbVal_mem_carrier hy ht))
        (vbMemVal_isFamilyJoin hComp hx hy)
      have hJAuto := vbMemVal_isFamilyJoin hComp hAx hAy
      have hTermEq (t : V) (ht : t ∈ domain y) :
          π ‘ (m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) =
            m ‘ ⟨vbEqVal B j m c z (vbAuto π x) (vbAuto π t),
                 (vbAuto π y) ‘ (vbAuto π t)⟩ₖ := by
        have htV := inBooleanUniverse_of_mem_domain hy ht
        have hlt : OrdinalPairLT ⟨vbRank B x, vbRank B t⟩ₖ ⟨vbRank B x, vbRank B y⟩ₖ :=
          ordinalPairLT_of_snd_lt hα hβ (vbRank_lt_of_mem_domain hy ht)
        have hIH := (ih ⟨vbRank B x, vbRank B t⟩ₖ
          (IsOrdinalPair.mk hα (vbRank_isOrdinal B t)) hlt x t hx htV rfl).2
        rw [hπ.map_meet (vbEqVal_mem hComp hx htV) (vbVal_mem_carrier hy ht),
          ← hIH, vbAuto_apply hB hπ hy ht]
      apply hB.order_antisymm hJAuto.1 hJOrig.1
      · apply hJAuto.2.2 _ hJOrig.1
        intro u hu
        obtain ⟨t, ht, rfl⟩ := (mem_domain_vbAuto_iff hπ hy).mp hu
        dsimp only
        rw [← hTermEq t ht]
        exact hJOrig.2.1 t ht
      · apply hJOrig.2.2 _ hJAuto.1
        intro t ht
        dsimp only
        rw [hTermEq t ht]
        exact hJAuto.2.1 (vbAuto π t) ((mem_domain_vbAuto_iff hπ hy).mpr ⟨t, ht, rfl⟩)
    -- Step 2: Left inclusion invariance `vbSubVal (vbAuto π x) (vbAuto π y) = π ‘ (vbSubVal x y)`.
    have hSubLeft : vbSubVal B j m c z (vbAuto π x) (vbAuto π y) =
        π ‘ (vbSubVal B j m c z x y) := by
      have hMOrig := hπ.preserves_familyMeet hB
        (fun t ht ↦ hB.join_mem (hB.compl_mem (vbVal_mem_carrier hx ht))
          (vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hx ht) hy))
        (vbSubVal_isFamilyMeet hComp hx hy)
      have hMAuto := vbSubVal_isFamilyMeet hComp hAx hAy
      have hTermEq (t : V) (ht : t ∈ domain x) :
          π ‘ (j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) =
            j ‘ ⟨c ‘ ((vbAuto π x) ‘ (vbAuto π t)),
                 vbMemVal B j m c z (vbAuto π t) (vbAuto π y)⟩ₖ := by
        have htV := inBooleanUniverse_of_mem_domain hx ht
        have hlt : OrdinalPairLT ⟨vbRank B t, vbRank B y⟩ₖ ⟨vbRank B x, vbRank B y⟩ₖ :=
          ordinalPairLT_of_fst_lt hα hβ (vbRank_lt_of_mem_domain hx ht)
        have hIH := (ih ⟨vbRank B t, vbRank B y⟩ₖ
          (IsOrdinalPair.mk (vbRank_isOrdinal B t) hβ) hlt t y htV hy rfl).1
        rw [hπ.map_join (hB.compl_mem (vbVal_mem_carrier hx ht)) (vbMemVal_mem hComp htV hy),
          hπ.map_compl (vbVal_mem_carrier hx ht), ← hIH, vbAuto_apply hB hπ hx ht]
      apply hB.order_antisymm hMAuto.1 hMOrig.1
      · apply hMOrig.2.2 _ hMAuto.1
        intro t ht
        dsimp only
        rw [hTermEq t ht]
        exact hMAuto.2.1 (vbAuto π t) ((mem_domain_vbAuto_iff hπ hx).mpr ⟨t, ht, rfl⟩)
      · apply hMAuto.2.2 _ hMOrig.1
        intro u hu
        obtain ⟨t, ht, rfl⟩ := (mem_domain_vbAuto_iff hπ hx).mp hu
        dsimp only
        rw [← hTermEq t ht]
        exact hMOrig.2.1 t ht
    -- Step 3: Right inclusion invariance `vbSubVal (vbAuto π y) (vbAuto π x) = π ‘ (vbSubVal y x)`.
    have hSubRight : vbSubVal B j m c z (vbAuto π y) (vbAuto π x) =
        π ‘ (vbSubVal B j m c z y x) := by
      have hMOrig := hπ.preserves_familyMeet hB
        (fun s hs ↦ hB.join_mem (hB.compl_mem (vbVal_mem_carrier hy hs))
          (vbMemVal_mem hComp (inBooleanUniverse_of_mem_domain hy hs) hx))
        (vbSubVal_isFamilyMeet hComp hy hx)
      have hMAuto := vbSubVal_isFamilyMeet hComp hAy hAx
      have hTermEq (s : V) (hs : s ∈ domain y) :
          π ‘ (j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ) =
            j ‘ ⟨c ‘ ((vbAuto π y) ‘ (vbAuto π s)),
                 vbMemVal B j m c z (vbAuto π s) (vbAuto π x)⟩ₖ := by
        have hsV := inBooleanUniverse_of_mem_domain hy hs
        have hlt : OrdinalPairLT ⟨vbRank B s, vbRank B x⟩ₖ ⟨vbRank B x, vbRank B y⟩ₖ :=
          ordinalPairLT_swap_of_snd_lt hα hβ (vbRank_lt_of_mem_domain hy hs)
        have hIH := (ih ⟨vbRank B s, vbRank B x⟩ₖ
          (IsOrdinalPair.mk (vbRank_isOrdinal B s) hα) hlt s x hsV hx rfl).1
        rw [hπ.map_join (hB.compl_mem (vbVal_mem_carrier hy hs)) (vbMemVal_mem hComp hsV hx),
          hπ.map_compl (vbVal_mem_carrier hy hs), ← hIH, vbAuto_apply hB hπ hy hs]
      apply hB.order_antisymm hMAuto.1 hMOrig.1
      · apply hMOrig.2.2 _ hMAuto.1
        intro s hs
        dsimp only
        rw [hTermEq s hs]
        exact hMAuto.2.1 (vbAuto π s) ((mem_domain_vbAuto_iff hπ hy).mpr ⟨s, hs, rfl⟩)
      · apply hMAuto.2.2 _ hMOrig.1
        intro u hu
        obtain ⟨s, hs, rfl⟩ := (mem_domain_vbAuto_iff hπ hy).mp hu
        dsimp only
        rw [← hTermEq s hs]
        exact hMOrig.2.1 s hs
    -- Step 4: Combine into equality invariance.
    refine ⟨hMemEq, ?_⟩
    rw [vbEqVal_eq_meet_sub hComp hAx hAy, hSubLeft, hSubRight,
      ← hπ.map_meet (vbSubVal_mem hComp hx hy) (vbSubVal_mem hComp hy hx),
      ← vbEqVal_eq_meet_sub hComp hx hy]
  intro x y hx hy
  exact hAll ⟨vbRank B x, vbRank B y⟩ₖ
    (IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)) x y hx hy rfl

/-- Membership invariance under `vbAuto π`: `‖vbAuto π x ∈ vbAuto π y‖ = π ‘ ‖x ∈ y‖`. -/
theorem vbAuto_memVal {π B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbMemVal B j m c z x y) :=
  (vbAuto_memVal_and_eqVal hComp hπ x y hx hy).1

/-- Equality invariance under `vbAuto π`: `‖vbAuto π x = vbAuto π y‖ = π ‘ ‖x = y‖`. -/
theorem vbAuto_eqVal {π B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z (vbAuto π x) (vbAuto π y) = π ‘ (vbEqVal B j m c z x y) :=
  (vbAuto_memVal_and_eqVal hComp hπ x y hx hy).2

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem semiterm_val_comp {ξ : Type*} {n : ℕ} (F : V → V)
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    t.val (M := V) (F ∘ e) (F ∘ ε) = F (t.val (M := V) e ε) := by
  cases t with
  | bvar i => rfl
  | fvar a => rfl
  | func f _ => exact Empty.elim f

private theorem semiterm_val_inVB_aux {ξ : Type*} {n : ℕ} {B : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    InBooleanUniverse B (t.val (M := V) e ε) := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

/-- **Symmetry Lemma for `V^B`**: for every first-order formula `φ` and parameters `e, ε` in `V^B`,
`⟦φ(vbAuto π ∘ e, vbAuto π ∘ ε)⟧^{V^B} = π ‘ ⟦φ(e, ε)⟧^{V^B}`. -/
theorem vbFormulaVal_vbAuto {π B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hπ : IsBooleanAutomorphism π B j m c z o)
    {ξ : Type*} {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n) :
    ∀ {e : Fin n → V} {ε : ξ → V},
      (∀ i, InBooleanUniverse B (e i)) → (∀ a, InBooleanUniverse B (ε a)) →
      vbFormulaVal B j m c z o (vbAuto π ∘ e) (vbAuto π ∘ ε) φ =
        π ‘ (vbFormulaVal B j m c z o e ε φ) := by
  have hB := hComp.1
  match φ with
  | ⊤ =>
    intro e ε _ _
    exact hπ.map_one.symm
  | ⊥ =>
    intro e ε _ _
    exact hπ.map_zero.symm
  | .rel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have h0 := semiterm_val_inVB_aux (v 0) he hε
      have h1 := semiterm_val_inVB_aux (v 1) he hε
      simp only [vbFormulaVal_rel_eq, semiterm_val_comp]
      exact vbAuto_eqVal hComp hπ h0 h1
    | mem =>
      have h0 := semiterm_val_inVB_aux (v 0) he hε
      have h1 := semiterm_val_inVB_aux (v 1) he hε
      simp only [vbFormulaVal_rel_mem, semiterm_val_comp]
      exact vbAuto_memVal hComp hπ h0 h1
  | .nrel r v =>
    intro e ε he hε
    cases r with
    | eq =>
      have h0 := semiterm_val_inVB_aux (v 0) he hε
      have h1 := semiterm_val_inVB_aux (v 1) he hε
      simp only [vbFormulaVal_nrel_eq, semiterm_val_comp]
      rw [vbAuto_eqVal hComp hπ h0 h1, ← hπ.map_compl (vbEqVal_mem hComp h0 h1)]
    | mem =>
      have h0 := semiterm_val_inVB_aux (v 0) he hε
      have h1 := semiterm_val_inVB_aux (v 1) he hε
      simp only [vbFormulaVal_nrel_mem, semiterm_val_comp]
      rw [vbAuto_memVal hComp hπ h0 h1, ← hπ.map_compl (vbMemVal_mem hComp h0 h1)]
  | φ ⋏ ψ =>
    intro e ε he hε
    simp only [vbFormulaVal_and]
    rw [vbFormulaVal_vbAuto hComp hπ φ he hε, vbFormulaVal_vbAuto hComp hπ ψ he hε,
      ← hπ.map_meet (vbFormulaVal_mem hComp he hε φ) (vbFormulaVal_mem hComp he hε ψ)]
  | φ ⋎ ψ =>
    intro e ε he hε
    simp only [vbFormulaVal_or]
    rw [vbFormulaVal_vbAuto hComp hπ φ he hε, vbFormulaVal_vbAuto hComp hπ ψ he hε,
      ← hπ.map_join (vbFormulaVal_mem hComp he hε φ) (vbFormulaVal_mem hComp he hε ψ)]
  | ∀¹ φ =>
    intro e ε he hε
    have heA : ∀ i, InBooleanUniverse B ((vbAuto π ∘ e) i) := fun i ↦
      vbAuto_inBooleanUniverse hB hπ (he i)
    have hεA : ∀ a, InBooleanUniverse B ((vbAuto π ∘ ε) a) := fun a ↦
      vbAuto_inBooleanUniverse hB hπ (hε a)
    have hMOrig := hπ.preserves_classMeet hB
      (fun x hx ↦ vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ)
      (vbFormulaVal_all_isClassMeet hComp he hε φ)
    have hMAuto := vbFormulaVal_all_isClassMeet hComp heA hεA φ
    have hCons (x : V) : (vbAuto π x :> vbAuto π ∘ e) = vbAuto π ∘ (x :> e) := by
      funext i; cases i using Fin.cases <;> rfl
    have hInst (x : V) (hx : InBooleanUniverse B x) :
        π ‘ (vbFormulaVal B j m c z o (x :> e) ε φ) =
          vbFormulaVal B j m c z o (vbAuto π x :> vbAuto π ∘ e) (vbAuto π ∘ ε) φ := by
      rw [hCons x]
      exact (vbFormulaVal_vbAuto hComp hπ φ (fun i ↦ Fin.cases hx he i) hε).symm
    apply hB.order_antisymm hMAuto.1 hMOrig.1
    · apply hMOrig.2.2 _ hMAuto.1
      intro x hx
      dsimp only
      rw [hInst x hx]
      exact hMAuto.2.1 (vbAuto π x) (vbAuto_inBooleanUniverse hB hπ hx)
    · apply hMAuto.2.2 _ hMOrig.1
      intro y hy
      obtain ⟨x, hx, rfl⟩ := vbAuto_surjective hB hπ hy
      dsimp only
      rw [← hInst x hx]
      exact hMOrig.2.1 x hx
  | ∃¹ φ =>
    intro e ε he hε
    have heA : ∀ i, InBooleanUniverse B ((vbAuto π ∘ e) i) := fun i ↦
      vbAuto_inBooleanUniverse hB hπ (he i)
    have hεA : ∀ a, InBooleanUniverse B ((vbAuto π ∘ ε) a) := fun a ↦
      vbAuto_inBooleanUniverse hB hπ (hε a)
    have hJOrig := hπ.preserves_classJoin hB
      (fun x hx ↦ vbFormulaVal_mem hComp (e := x :> e) (fun i ↦ Fin.cases hx he i) hε φ)
      (vbFormulaVal_exs_isClassJoin hComp he hε φ)
    have hJAuto := vbFormulaVal_exs_isClassJoin hComp heA hεA φ
    have hCons (x : V) : (vbAuto π x :> vbAuto π ∘ e) = vbAuto π ∘ (x :> e) := by
      funext i; cases i using Fin.cases <;> rfl
    have hInst (x : V) (hx : InBooleanUniverse B x) :
        π ‘ (vbFormulaVal B j m c z o (x :> e) ε φ) =
          vbFormulaVal B j m c z o (vbAuto π x :> vbAuto π ∘ e) (vbAuto π ∘ ε) φ := by
      rw [hCons x]
      exact (vbFormulaVal_vbAuto hComp hπ φ (fun i ↦ Fin.cases hx he i) hε).symm
    apply hB.order_antisymm hJAuto.1 hJOrig.1
    · apply hJAuto.2.2 _ hJOrig.1
      intro y hy
      obtain ⟨x, hx, rfl⟩ := vbAuto_surjective hB hπ hy
      dsimp only
      rw [← hInst x hx]
      exact hJOrig.2.1 x hx
    · apply hJOrig.2.2 _ hJAuto.1
      intro x hx
      dsimp only
      rw [hInst x hx]
      exact hJAuto.2.1 (vbAuto π x) (vbAuto_inBooleanUniverse hB hπ hx)

end VBAutomorphism

/-! ### Part 4: Poset Automorphisms, Extension to Complete Boolean Algebras, and Forcing Symmetry -/

section PosetAutomorphism
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An order-automorphism `σ` of a partially ordered set `(P, R)`. -/
def IsPosetAutomorphism (σ P R : V) : Prop :=
  σ ∈ P ^ P ∧ Injective σ ∧ range σ = P ∧
    ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨σ ‘ p, σ ‘ q⟩ₖ ∈ R

instance IsPosetAutomorphism.definable : ℒₛₑₜ-relation₃[V] IsPosetAutomorphism := by
  unfold IsPosetAutomorphism
  definability

namespace IsPosetAutomorphism
variable {σ P R : V} (hσ : IsPosetAutomorphism σ P R)
include hσ

theorem mem_function : σ ∈ P ^ P := hσ.1
theorem injective : Injective σ := hσ.2.1
theorem range_eq : range σ = P := hσ.2.2.1
theorem value_mem {p : V} (hp : p ∈ P) : σ ‘ p ∈ P :=
  range_subset_of_mem_function hσ.mem_function _ (value_mem_range hσ.mem_function hp)

theorem order_iff {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    ⟨p, q⟩ₖ ∈ R ↔ ⟨σ ‘ p, σ ‘ q⟩ₖ ∈ R := hσ.2.2.2 p hp q hq

theorem compatible_iff {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    IsCompatibleIn P R p q ↔ IsCompatibleIn P R (σ ‘ p) (σ ‘ q) := by
  constructor
  · rintro ⟨s, hs, hsp, hsq⟩
    exact ⟨σ ‘ s, hσ.value_mem hs, (hσ.order_iff hs hp).mp hsp, (hσ.order_iff hs hq).mp hsq⟩
  · rintro ⟨t, ht, htp, htq⟩
    obtain ⟨s, hs, rfl⟩ := function_range_preimage hσ.mem_function (hσ.range_eq.symm ▸ ht)
    exact ⟨s, hs, (hσ.order_iff hs hp).mpr htp, (hσ.order_iff hs hq).mpr htq⟩

end IsPosetAutomorphism

/-- Internal composition `p ↦ e ‘ (σ ‘ p)` on `P` into `Y`. -/
noncomputable def posetAutoComp (e σ P Y : V) : V :=
  {w ∈ P ×ˢ Y ; ∃ p ∈ P, w = ⟨p, e ‘ (σ ‘ p)⟩ₖ}

@[simp] theorem mem_posetAutoComp_iff {e σ P Y w : V} :
    w ∈ posetAutoComp e σ P Y ↔ w ∈ P ×ˢ Y ∧ ∃ p ∈ P, w = ⟨p, e ‘ (σ ‘ p)⟩ₖ :=
  mem_sep_iff

theorem posetAutoComp_mem_function {e σ P Y : V}
    (he : e ∈ Y ^ P) (hσ : σ ∈ P ^ P) :
    posetAutoComp e σ P Y ∈ Y ^ P := by
  apply mem_function.intro sep_subset
  intro p hp
  have hσp : σ ‘ p ∈ P := range_subset_of_mem_function hσ _ (value_mem_range hσ hp)
  have heσp : e ‘ (σ ‘ p) ∈ Y := range_subset_of_mem_function he _ (value_mem_range he hσp)
  refine ExistsUnique.intro (e ‘ (σ ‘ p))
    (mem_posetAutoComp_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, heσp⟩, p, hp, rfl⟩) ?_
  intro y hy
  obtain ⟨_, p', _, hEq⟩ := mem_posetAutoComp_iff.mp hy
  obtain ⟨rfl, rfl⟩ := kpair_inj hEq
  rfl

theorem posetAutoComp_apply {e σ P Y p : V}
    (he : e ∈ Y ^ P) (hσ : σ ∈ P ^ P) (hp : p ∈ P) :
    (posetAutoComp e σ P Y) ‘ p = e ‘ (σ ‘ p) := by
  have hFun := posetAutoComp_mem_function he hσ
  have hσp : σ ‘ p ∈ P := range_subset_of_mem_function hσ _ (value_mem_range hσ hp)
  have heσp : e ‘ (σ ‘ p) ∈ Y := range_subset_of_mem_function he _ (value_mem_range he hσp)
  exact value_eq_of_kpair_mem hFun
    (mem_posetAutoComp_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, heσp⟩, p, hp, rfl⟩)

theorem range_posetAutoComp {e σ P Y : V}
    (he : e ∈ Y ^ P) (hσ : σ ∈ P ^ P) (hRan : range σ = P) :
    range (posetAutoComp e σ P Y) = range e := by
  have hFun := posetAutoComp_mem_function he hσ
  ext y
  constructor
  · intro hy
    obtain ⟨p, hp, rfl⟩ := function_range_preimage hFun hy
    rw [posetAutoComp_apply he hσ hp]
    exact value_mem_range he (range_subset_of_mem_function hσ _ (value_mem_range hσ hp))
  · intro hy
    obtain ⟨q, hq, rfl⟩ := function_range_preimage he hy
    obtain ⟨p, hp, rfl⟩ := function_range_preimage hσ (hRan.symm ▸ hq)
    rw [← posetAutoComp_apply he hσ hp]
    exact value_mem_range hFun hp

/-- Composing a poset Boolean completion `(e, B)` with a poset automorphism `σ` yields another
poset Boolean completion of `(P, R)` into the same complete Boolean algebra `B`. -/
theorem IsPosetBooleanCompletion.comp_posetAutomorphism
    {e P R B J M C z o σ : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hσ : IsPosetAutomorphism σ P R) :
    IsPosetBooleanCompletion (posetAutoComp e σ P (booleanPositive B z)) P R B J M C z o := by
  have hCompFun := posetAutoComp_mem_function hc.2.1 hσ.mem_function
  refine ⟨hc.1, hCompFun, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    rw [posetAutoComp_apply hc.2.1 hσ.mem_function hp,
      posetAutoComp_apply hc.2.1 hσ.mem_function hq]
    exact hc.2.2.1 (σ ‘ p) (hσ.value_mem hp) (σ ‘ q) (hσ.value_mem hq)
      ((hσ.order_iff hp hq).mp hpq)
  · intro p hp q hq
    rw [posetAutoComp_apply hc.2.1 hσ.mem_function hp,
      posetAutoComp_apply hc.2.1 hσ.mem_function hq]
    exact (hσ.compatible_iff hp hq).trans
      (hc.2.2.2.1 (σ ‘ p) (hσ.value_mem hp) (σ ‘ q) (hσ.value_mem hq))
  · rw [range_posetAutoComp hc.2.1 hσ.mem_function hσ.range_eq]
    exact hc.2.2.2.2

/-- **Extension of a poset automorphism to its complete Boolean completion**: for any partial order
`(P, R)` with Boolean completion `(e, B)`, every poset automorphism `σ` of `(P, R)` extends
uniquely to an automorphism `π` of `B` satisfying `∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p)`. -/
theorem IsPosetBooleanCompletion.existsUnique_automorphism_of_posetAutomorphism
    {e P R B J M C z o σ : V}
    (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hσ : IsPosetAutomorphism σ P R) :
    ∃! π : V, IsBooleanAutomorphism π B J M C z o ∧ ∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p) := by
  have hc' := hc.comp_posetAutomorphism hσ
  obtain ⟨π, ⟨hIso, hComm⟩, hUniq⟩ := IsPosetBooleanCompletion.existsUnique_isomorphism hPO hc hc'
  refine ⟨π, ⟨hIso, fun p hp ↦ ?_⟩, fun π' ⟨hIso', hComm'⟩ ↦ ?_⟩
  · rw [hComm p hp, posetAutoComp_apply hc.2.1 hσ.mem_function hp]
  · apply hUniq π'
    refine ⟨hIso', fun p hp ↦ ?_⟩
    rw [hComm' p hp, posetAutoComp_apply hc.2.1 hσ.mem_function hp]

/-- Identity function `id` on a set `P`, used to treat a literal dense subset `P ⊆ B` of a complete
Boolean algebra as a `IsPosetBooleanCompletion`. -/
noncomputable def posetIdFun (P : V) : V := {w ∈ P ×ˢ P ; ∃ p ∈ P, w = ⟨p, p⟩ₖ}

@[simp] theorem mem_posetIdFun_iff {P w : V} :
    w ∈ posetIdFun P ↔ w ∈ P ×ˢ P ∧ ∃ p ∈ P, w = ⟨p, p⟩ₖ := mem_sep_iff

theorem posetIdFun_isPosetBooleanCompletion
    {P R B J M C z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hDense : IsDenseBooleanSubset P B M C z)
    (hOrd : booleanOrder B M C z ∩ (P ×ˢ P) = R) :
    IsPosetBooleanCompletion (posetIdFun P) P R B J M C z o := by
  have hB := hComp.1
  have hSubPos : P ⊆ booleanPositive B z := fun p hp ↦
    mem_booleanPositive.mpr ⟨hDense.1 p hp, fun hEq ↦ hDense.2.1 (hEq ▸ hp)⟩
  have hFun : posetIdFun P ∈ (booleanPositive B z) ^ P := by
    apply mem_function.intro
    · intro w hw
      obtain ⟨_, p, hp, rfl⟩ := mem_posetIdFun_iff.mp hw
      exact kpair_mem_iff.mpr ⟨hp, hSubPos p hp⟩
    · intro p hp
      refine ExistsUnique.intro p
        (mem_posetIdFun_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, hp⟩, p, hp, rfl⟩) ?_
      intro y hy
      obtain ⟨_, p', _, hEq⟩ := mem_posetIdFun_iff.mp hy
      obtain ⟨rfl, rfl⟩ := kpair_inj hEq
      rfl
  have hVal (p : V) (hp : p ∈ P) : (posetIdFun P) ‘ p = p :=
    value_eq_of_kpair_mem hFun (mem_posetIdFun_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, hp⟩, p, hp, rfl⟩)
  have hRan : range (posetIdFun P) = P := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := function_range_preimage hFun hx
      rwa [hVal p hp]
    · intro hx
      rw [← hVal x hx]
      exact value_mem_range hFun hx
  refine ⟨hComp, hFun, ?_, ?_, hRan.symm ▸ hDense⟩
  · intro p hp q hq hpq
    rw [hVal p hp, hVal q hq]
    exact (mem_inter_iff.mp (hOrd.symm ▸ hpq)).1
  · intro p hp q hq
    rw [hVal p hp, hVal q hq]
    have hpB := hDense.1 p hp
    have hqB := hDense.1 q hq
    constructor
    · rintro ⟨s, hs, hsp, hsq⟩
      have hsB := hDense.1 s hs
      have hspB := (mem_inter_iff.mp (hOrd.symm ▸ hsp)).1
      have hsqB := (mem_inter_iff.mp (hOrd.symm ▸ hsq)).1
      have hsM := hB.le_meet hpB hqB hsB hspB hsqB
      intro hZero
      rw [hZero] at hsM
      exact hDense.2.1 ((hB.order_antisymm hsB hB.zero_mem hsM (hB.zero_le hsB)) ▸ hs)
    · intro hNe
      obtain ⟨s, hs, hsM⟩ := hDense.2.2 _ (hB.meet_mem hpB hqB) hNe
      have hsB := hDense.1 s hs
      have hspB := hB.order_trans hsB (hB.meet_mem hpB hqB) hpB hsM (hB.meet_le_left hpB hqB)
      have hsqB := hB.order_trans hsB (hB.meet_mem hpB hqB) hqB hsM (hB.meet_le_right hpB hqB)
      exact ⟨s, hs, hOrd ▸ mem_inter_iff.mpr ⟨hspB, kpair_mem_iff.mpr ⟨hs, hp⟩⟩,
        hOrd ▸ mem_inter_iff.mpr ⟨hsqB, kpair_mem_iff.mpr ⟨hs, hq⟩⟩⟩

/-- **Separative poset automorphism extension**: if `(P, R)` is a separative partial order embedded
as a literal dense subset of a complete Boolean algebra `B` (`booleanOrder B M C z ∩ (P ×ˢ P) = R`,
`IsDenseBooleanSubset P B M C z`), then every poset automorphism `σ` of `(P, R)` extends uniquely
to a Boolean automorphism `π` of `B` satisfying `∀ p ∈ P, π ‘ p = σ ‘ p`. -/
theorem IsSeparativePartialOrderOn.existsUnique_automorphism_of_posetAutomorphism
    {P R B J M C z o σ : V}
    (hSep : IsSeparativePartialOrderOn R P)
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hDense : IsDenseBooleanSubset P B M C z)
    (hOrd : booleanOrder B M C z ∩ (P ×ˢ P) = R)
    (hσ : IsPosetAutomorphism σ P R) :
    ∃! π : V, IsBooleanAutomorphism π B J M C z o ∧ ∀ p ∈ P, π ‘ p = σ ‘ p := by
  have hc := posetIdFun_isPosetBooleanCompletion hComp hDense hOrd
  have hVal (p : V) (hp : p ∈ P) : (posetIdFun P) ‘ p = p :=
    value_eq_of_kpair_mem hc.2.1
      (mem_posetIdFun_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, hp⟩, p, hp, rfl⟩)
  obtain ⟨π, ⟨hAuto, hComm⟩, hUniq⟩ :=
    hc.existsUnique_automorphism_of_posetAutomorphism hSep.1 hσ
  refine ⟨π, ⟨hAuto, fun p hp ↦ ?_⟩, fun π' ⟨hAuto', hComm'⟩ ↦ ?_⟩
  · simpa only [hVal p hp, hVal (σ ‘ p) (hσ.value_mem hp)] using hComm p hp
  · apply hUniq π'
    refine ⟨hAuto', fun p hp ↦ ?_⟩
    simpa only [hVal p hp, hVal (σ ‘ p) (hσ.value_mem hp)] using hComm' p hp

/-! ### Forcing Symmetry Lemma (Pure `ZF`) -/

/-- **Forcing Symmetry Lemma**: if `σ` is a poset automorphism of `(P, R)` extending to a Boolean
automorphism `π` of `(B, e)` (`∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p)`), then for every condition
`p ∈ P`, every formula `φ`, and all `V^B`-name parameters `eᵥ, ε`:
`p ⊩ φ(eᵥ, ε) ↔ σ ‘ p ⊩ φ(vbAuto π ∘ eᵥ, vbAuto π ∘ ε)`. -/
theorem forces_vbAuto_iff
    {e P R B J M C z o σ π : V} {ξ : Type*} {n : ℕ}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hσ : IsPosetAutomorphism σ P R)
    (hπ : IsBooleanAutomorphism π B J M C z o)
    (hComm : ∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p))
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (hp : p ∈ P)
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    Forces e P B J M C z o p eᵥ ε φ ↔
      Forces e P B J M C z o (σ ‘ p) (vbAuto π ∘ eᵥ) (vbAuto π ∘ ε) φ := by
  have hB := hc.1.1
  have hσp : σ ‘ p ∈ P := hσ.value_mem hp
  simp only [Forces, hp, hσp, true_and]
  rw [vbFormulaVal_vbAuto hc.1 hπ φ heᵥ hε, ← hComm p hp]
  exact (hπ.order_iff hB (hc.mem_carrier hp) (vbFormulaVal_mem hc.1 heᵥ hε φ)).symm

/-- **Forcing Symmetry Lemma for Check-Name Parameters**: because `vbAuto π` fixes every canonical
check name `x̌`, for any ground-model parameters `eᵥ, ε` we have
`p ⊩ φ(eᵥ̌, ε̌) ↔ σ ‘ p ⊩ φ(eᵥ̌, ε̌)`. -/
theorem forcesCheck_vbAuto_iff
    {e P R B J M C z o σ π : V} {ξ : Type*} {n : ℕ}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hσ : IsPosetAutomorphism σ P R)
    (hπ : IsBooleanAutomorphism π B J M C z o)
    (hComm : ∀ p ∈ P, π ‘ (e ‘ p) = e ‘ (σ ‘ p))
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (hp : p ∈ P) :
    ForcesCheck e P B J M C z o p eᵥ ε φ ↔
      ForcesCheck e P B J M C z o (σ ‘ p) eᵥ ε φ := by
  have hB := hc.1.1
  have h1 : vbAuto π ∘ (vbCheck o ∘ eᵥ) = vbCheck o ∘ eᵥ := by
    funext i; exact vbAuto_check hB hπ (eᵥ i)
  have h2 : vbAuto π ∘ (vbCheck o ∘ ε) = vbCheck o ∘ ε := by
    funext a; exact vbAuto_check hB hπ (ε a)
  unfold ForcesCheck
  rw [forces_vbAuto_iff hc hσ hπ hComm hp (eᵥ := vbCheck o ∘ eᵥ) (ε := vbCheck o ∘ ε)
    (fun i ↦ vbCheck_inBooleanUniverse hB (eᵥ i))
    (fun a ↦ vbCheck_inBooleanUniverse hB (ε a)), h1, h2]

end PosetAutomorphism

end FFL.FirstOrder.SetTheory
