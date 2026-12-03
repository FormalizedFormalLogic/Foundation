module

public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Constructible.ConstructibleOver
public import Foundation.FirstOrder.SetTheory.Constructible.HOD
public import Foundation.FirstOrder.SetTheory.Forcing.CohenSymmetric
public import Mathlib.Tactic.FinCases

/-!
# Independence of the Axiom of Choice from ZF

Models of `ZF + ¬AC` and `ZF + ¬WO` via Cohen's symmetric model `HOD(A)`, establishing
relative consistency of `ZF + ¬AC` and independence of Choice from `ZF`.

## References

- [Jec03, Chapter 15]
- [Sch14, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Cohen's First Model `HOD(A)` and the Independence of the Axiom of Choice

Building on `BooleanUniverseAutomorphism.lean` and `CohenSymmetricModel.lean`, we formalize
Cohen's symmetric model `HOD(A)` and deduce the relative consistency of `ZF + ¬AC` (with a set
`A ⊆ ℘ ω` that is neither well-orderable nor admits a choice function on `℘ A \ {∅}`) and the
Gödel–Cohen independence of the Axiom of Choice (`Axiom.choice`) and the Well-Ordering Principle
(`Axiom.wellOrdering`) from `ZF`:

1. **Pure `ZF` Inner-Model Theorem on `HOD(A)`**:
   For any model `W` of `ZF` containing a set `A : W` satisfying `cohenSymmetricSetForm`:
   - `A ∈ HOD(A)` (`cohenSymmetricSet_mem_hodOver`), and `N := HereditarilyOrdinalDefinableOver W A`
     satisfies `ZF` (`hodOver_modelsZF A`);
   - Inside `N`, `A_N := ⟨A, _⟩` satisfies `∀ a ∈ A_N, a ⊆ ω`
     (`hodOver_cohenSet_subset_power_omega`),
     `¬ IsWellOrderable A_N` (`hodOver_cohenSet_not_isWellOrderable`), and has no choice function
     on its nonempty subsets (`hodOver_cohenSet_no_power_choiceFunction`);
   - Consequently `N↓[ℒₛₑₜ] ⊧ Axiom.existsNonWellOrderableSetOfReals`,
     `N↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering`, and
     `N↓[ℒₛₑₜ] ⊧ ∼Axiom.choice`.
2. **Poset Generic Extension `M[G]` and Concrete Cohen Reals**:
   For a transitive model `M ⊧ ZF` with a complete Boolean completion of `Add(ω, ω)` and an
   `M`-generic filter `G`:
   - Each canonical name `ȧ_n` evaluates in `M[G]` to
     `{k ∈ ω^M | ∃ p ∈ G, ⟨⟨n, k⟩ₖ, 1⟩ₖ ∈ p}` (`vbPosetVal_cohenRealName_eq`);
   - `Ȧ` evaluates to `{ȧ_n^G | n ∈ ω^M}` (`mem_vbPosetVal_cohenRealsSetName_iff`);
   - `M[G] ⊨ cohenSymmetricSetForm(A_G)` (`posetGenericExtension_eval_cohenSymmetricSetForm`), so
     `HOD(A_G)^{M[G]} ⊧ ZF + ¬AC + ¬WO` (`posetGenericExtension_hodOver_fails_AC`).
3. **Unconditional First-Order Model via `V = L` and `V^B / U`**:
   Starting from ANY model `V ⊧ ZF` (no ambient AC, no generic filter), passing to
   `L = Constructible V`,
   taking `W = VBQuotient` of `L^B` over an ultrafilter `U` on `B`, and then taking
   `N = HereditarilyOrdinalDefinableOver W A_W` produces an honest first-order `SetStructure`
   model of `ZF + Axiom.existsNonWellOrderableSetOfReals + ∼Axiom.choice + ∼Axiom.wellOrdering`
   (`exists_hodOver_cohenModel_neg_choice`, `exists_cohenModel_neg_choice_of_zf`).
4. **Relative Consistency from `Con(ZF)` and Gödel–Cohen Independence**:
   - `consistent_zf_existsNonWellOrderableSetOfReals_of_consistent_zf`,
   - `consistent_zf_neg_wellOrdering_of_consistent_zf`,
   - `consistent_zf_neg_choice_of_consistent_zf`,
   - `independent_choice_of_consistent_zf`, `independent_wellOrdering_of_consistent_zf`. -/

/-! ### Part 1: Closed Sentence for a Non-Well-Orderable Set of Reals -/

namespace Axiom

/-- First-order sentence asserting that there exists a set `A ⊆ ℘ ω` which cannot be well-ordered
and whose nonempty subsets admit no choice function. -/
def existsNonWellOrderableSetOfReals : Sentence ℒₛₑₜ :=
  f“∃ A, !cohenRealsSubsetPowerOmegaForm A ∧
    ¬ !IsWellOrderable.dfn A ∧
    ¬ ∃ c, ∀ S, S ⊆ A → !isNonempty S → !value.dfn c S ∈ S”

end Axiom

section SentenceCharacterization
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem models_existsNonWellOrderableSetOfReals_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.existsNonWellOrderableSetOfReals ↔
      ∃ A : V, (∀ a ∈ A, a ⊆ (ω : V)) ∧
        ¬ IsWellOrderable A ∧
        ¬ ∃ c : V, ∀ S : V, S ⊆ A → IsNonempty S → c ‘ S ∈ S := by
  have hRaw : V↓[ℒₛₑₜ] ⊧ Axiom.existsNonWellOrderableSetOfReals ↔
      ∃ A : V, V ⊧/![A] cohenRealsSubsetPowerOmegaForm ∧
        ¬ IsWellOrderable A ∧
        ¬ ∃ c : V, ∀ S : V, S ⊆ A → IsNonempty S → c ‘ S ∈ S := by
    simp [models_iff, Axiom.existsNonWellOrderableSetOfReals, isNonempty_def]
  rw [hRaw]
  refine exists_congr fun A ↦ ?_
  rw [eval_cohenRealsSubsetPowerOmegaForm_iff]

end SentenceCharacterization

/-! ### Part 2: Pure `ZF` Inner-Model Theorem on `HOD(A)` -/

section HODOverFailureOfAC
variable {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In any model `W ⊧ ZF`, if `A ⊆ ℘ ω` (in particular, if `W ⊨ cohenSymmetricSetForm(A)`),
then every `a ∈ A` lies in `HOD(A)` and hence `A ∈ HOD(A)`. -/
theorem mem_hodOver_of_subset_power_omega {A : W} (hSubω : ∀ a ∈ A, a ⊆ (ω : W)) :
    ∀ a ∈ A, IsHereditarilyOrdinalDefinableOver A a := by
  intro a ha
  apply isHereditarilyOrdinalDefinableOver_of_od_of_subset (isOrdinalDefinableOver_of_mem ha)
  intro k hk
  exact (isHereditarilyOrdinalDefinableOver_omega A).mem (hSubω a ha k hk)

/-- If `W ⊨ cohenSymmetricSetForm(A)`, then `A ∈ HOD(A)`. -/
theorem cohenSymmetricSet_mem_hodOver {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    IsHereditarilyOrdinalDefinableOver A A := by
  have hSubω :=
    (eval_cohenRealsSubsetPowerOmegaForm_iff A).mp ((eval_cohenSymmetricSetForm_iff A).mp hSym).1
  exact isHereditarilyOrdinalDefinableOver_self_of_subset (mem_hodOver_of_subset_power_omega hSubω)

/-- Absoluteness of `ω` in `HOD(A)`. -/
theorem hodOver_omega_val (A : W) :
    let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
    ((ω : HereditarilyOrdinalDefinableOver W A)).val = (ω : W) := by
  let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  have hTrans : ∀ a ∈ hodOverClass A, ∀ b ∈ a, b ∈ hodOverClass A := hodOverClass_isTransitive A
  have hEvalN :
      (HereditarilyOrdinalDefinableOver W A) ⊧/![(ω : HereditarilyOrdinalDefinableOver W A)]
        boundedIsOmega := (eval_boundedIsOmega_iff _).mpr rfl
  have hEvalW : W ⊧/(Subtype.val ∘ ![(ω : HereditarilyOrdinalDefinableOver W A)])
      boundedIsOmega := by
    have hAbs := boundedIsOmega_membershipBounded.eval_subtype_iff (U := hodOverClass A) hTrans
      ![(ω : HereditarilyOrdinalDefinableOver W A)] Empty.elim
    exact hAbs.mp hEvalN
  have hVec : (Subtype.val ∘ ![(ω : HereditarilyOrdinalDefinableOver W A)]) =
      ![((ω : HereditarilyOrdinalDefinableOver W A)).val] := by
    funext i; fin_cases i; rfl
  rw [hVec] at hEvalW
  exact (eval_boundedIsOmega_iff _).mp hEvalW

/-- Inside `N := HOD(A)`, the set `A_N := ⟨A, _⟩` is a set of subsets of `ω^N`. -/
theorem hodOver_cohenSet_subset_power_omega {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
    ∀ a ∈ (⟨A, cohenSymmetricSet_mem_hodOver hSym⟩ : HereditarilyOrdinalDefinableOver W A),
      a ⊆ (ω : HereditarilyOrdinalDefinableOver W A) := by
  let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  have hSubω :=
    (eval_cohenRealsSubsetPowerOmegaForm_iff A).mp ((eval_cohenSymmetricSetForm_iff A).mp hSym).1
  dsimp only
  intro a ha k hk
  change k.val ∈ ((ω : HereditarilyOrdinalDefinableOver W A)).val
  rw [hodOver_omega_val A]
  exact hSubω a.val ha k.val hk

/-- **Core Symmetric-Model Theorem (pure `ZF`)**: if `W ⊧ ZF` and `W ⊨ cohenSymmetricSetForm(A)`,
then inside the inner model `N := HOD(A) ⊧ ZF`, the set `A_N` is NOT well-orderable. -/
theorem hodOver_cohenSet_not_isWellOrderable {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
    ¬ IsWellOrderable (⟨A, cohenSymmetricSet_mem_hodOver hSym⟩ :
      HereditarilyOrdinalDefinableOver W A) := by
  let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  let N := HereditarilyOrdinalDefinableOver W A
  let A_N : N := ⟨A, cohenSymmetricSet_mem_hodOver hSym⟩
  have hTrans : ∀ a ∈ hodOverClass A, ∀ b ∈ a, b ∈ hodOverClass A := hodOverClass_isTransitive A
  have : Nonempty (hodOverClass A) := hodOverNonempty A
  obtain ⟨_, hInf, hNoUniq⟩ := (eval_cohenSymmetricSetForm_iff A).mp hSym
  dsimp only
  intro hWO
  obtain ⟨R, hRWO⟩ := hWO
  obtain ⟨hαOrdN, f, hfIso⟩ := wellOrderTypeVal_spec R A_N hRWO
  set α : N := wellOrderTypeVal R A_N hRWO
  have hfBij : Bijective f α A_N := IsOrderIso.bijective hfIso
  let g : N := inverse f
  have hgBijN : Bijective g A_N α := hfBij.symm
  have hαOrdW : IsOrdinal α.val := (isOrdinal_subtype_iff (U := hodOverClass A) hTrans α).mp hαOrdN
  have hgBijW : Bijective g.val A α.val := by
    have : (hodOverClass A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
    exact (bijective_subtype_iff (U := hodOverClass A) hTrans g A_N α).mp hgBijN
  have hgMemFun : g.val ∈ α.val ^ A := hgBijW.1
  have hgIsFun : IsFunction g.val := ⟨A, α.val, hgMemFun⟩
  have hgDom : domain g.val = A := domain_eq_of_mem_function hgMemFun
  have hgOrd : ∀ a ∈ A, IsOrdinal (g.val ‘ a) := fun a ha ↦
    hαOrdW.of_mem (range_subset_of_mem_function hgMemFun _ (value_mem_range hgMemFun ha))
  have hgInj : Injective g.val := hgBijW.2.1
  have hgOD : IsOrdinalDefinableOver A g.val := g.property.ordinalDefinableOver
  exact not_exists_odOver_injection_to_ordinal hInf hNoUniq
    ⟨g.val, hgIsFun, hgDom, hgOrd, hgInj, hgOD⟩

/-- Inside `N := HOD(A) ⊧ ZF`, the nonempty subsets of `A_N` admit no choice function. -/
theorem hodOver_cohenSet_no_power_choiceFunction {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
    ¬ ∃ c : HereditarilyOrdinalDefinableOver W A,
      ∀ S : HereditarilyOrdinalDefinableOver W A,
        S ⊆ (⟨A, cohenSymmetricSet_mem_hodOver hSym⟩ : HereditarilyOrdinalDefinableOver W A) →
        IsNonempty S → c ‘ S ∈ S := by
  let : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  dsimp only
  rintro ⟨c, hc⟩
  obtain ⟨α, hα, f, hf⟩ := exists_ordinal_bijection_of_power_choiceFunction hc
  exact hodOver_cohenSet_not_isWellOrderable hSym
    (isWellOrderable_of_cardLE_ordinal hα ⟨inverse f, hf.symm.mem_function, hf.symm.injective⟩)

/-- Inside `N := HOD(A) ⊧ ZF`, the closed sentence `Axiom.existsNonWellOrderableSetOfReals`
holds. -/
theorem hodOver_models_existsNonWellOrderableSetOfReals {A : W}
    (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧ Axiom.existsNonWellOrderableSetOfReals := by
  have : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  rw [models_existsNonWellOrderableSetOfReals_iff]
  exact ⟨⟨A, cohenSymmetricSet_mem_hodOver hSym⟩,
    hodOver_cohenSet_subset_power_omega hSym,
    hodOver_cohenSet_not_isWellOrderable hSym,
    hodOver_cohenSet_no_power_choiceFunction hSym⟩

/-- Inside `N := HOD(A) ⊧ ZF`, the Well-Ordering Principle fails
(`N↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering`). -/
theorem hodOver_models_neg_wellOrdering {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering := by
  have : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭 := hodOver_modelsZermelo A
  rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff, models_wellOrdering_iff]
  intro hWO
  exact hodOver_cohenSet_not_isWellOrderable hSym (hWO ⟨A, cohenSymmetricSet_mem_hodOver hSym⟩)

/-- Inside `N := HOD(A) ⊧ ZF`, the Axiom of Choice fails (`N↓[ℒₛₑₜ] ⊧ ∼Axiom.choice`). -/
theorem hodOver_models_neg_choice {A : W} (hSym : W ⊧/![A] cohenSymmetricSetForm) :
    (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧ ∼Axiom.choice := by
  have : (HereditarilyOrdinalDefinableOver W A)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := hodOver_modelsZF A
  rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff, models_choice_iff_wellOrdering]
  intro hWO
  have hNeg := hodOver_models_neg_wellOrdering hSym
  rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
  exact hNeg hWO

end HODOverFailureOfAC

/-! ### Part 3: Poset Generic Extension `M[G]` and Concrete Cohen Reals -/

section GenericExtensionCohenHOD
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Concrete valuation of the `n`-th Cohen real name `ȧ_n` in the generic extension `M[G]`:
`k ∈ ȧ_n^G ↔ k ∈ ω^M ∧ ∃ p ∈ G, ⟨⟨n, k⟩ₖ, 1⟩ₖ ∈ p`. -/
theorem mem_vbPosetVal_cohenRealName_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e B j m c z o n : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : M)) (cohenOrder (ω : M)) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset (ω : M)) (cohenOrder (ω : M)))
    (hn : n ∈ (ω : M)) (y : V) :
    y ∈ vbPosetVal e.val B.val m.val c.val z.val G (cohenRealName e o n).val ↔
      y ∈ (ω : M).val ∧ ∃ p ∈ G, ⟨⟨n.val, y⟩ₖ, (1 : V)⟩ₖ ∈ p := by
  have hPO := cohenOrder_isPartialOrderOn (ω : M)
  have hUF := hGen.generatedFilter_isFilter hM hc
  have haVB : InBooleanUniverse B (cohenRealName e o n) := cohenRealName_inBooleanUniverse hc hn
  have haFunV : IsFunction (cohenRealName e o n).val :=
    (isFunction_subtype_iff hM (cohenRealName e o n)).mp (isFunction_of_inBooleanUniverse haVB)
  rw [mem_vbPosetVal_iff_of_isFunction haFunV]
  constructor
  · rintro ⟨t, htDomV, ⟨p, hpG, hpe⟩, rfl⟩
    have htDomM : t ∈ (domain (cohenRealName e o n)).val :=
      (domain_subtype_val hM (cohenRealName e o n)).symm ▸ htDomV
    let tM : M := ⟨t, hM _ (domain (cohenRealName e o n)).property t htDomM⟩
    obtain ⟨k, hkω, htEq⟩ :=
      mem_domain_cohenRealName_iff.mp (show tM ∈ domain (cohenRealName e o n) from htDomM)
    have htValEq : t = (vbCheck o k).val := congrArg Subtype.val htEq
    have hValT : vbPosetVal e.val B.val m.val c.val z.val G t = k.val := by
      rw [htValEq, vbPosetVal_eq_vbVal]
      exact vbVal_check hM hUF.one_mem k
    rw [hValT]
    refine ⟨hkω, ?_⟩
    have hApply : (cohenRealName e o n).val ‘ t = e.val ‘ (cohenBitCond n k).val := by
      rw [htValEq, ← value_subtype_val hM (cohenRealName e o n) (vbCheck o k),
        cohenRealName_apply hc hn hkω, value_subtype_val hM e (cohenBitCond n k)]
    rw [hApply] at hpe
    have hBitP : cohenBitCond n k ∈ cohenPoset (ω : M) := cohenBitCond_mem_cohenPoset hn hkω
    have hBitB : e.val ‘ (cohenBitCond n k).val ∈ B.val := by
      rw [← value_subtype_val hM e (cohenBitCond n k)]
      exact hc.mem_carrier hBitP
    have hBitU : e.val ‘ (cohenBitCond n k).val ∈
        posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G :=
      mem_posetGeneratedBooleanFilter_iff.mpr ⟨hBitB, p, hpG, hpe⟩
    have hBitG : (cohenBitCond n k).val ∈ G :=
      (hGen.mem_iff_map_mem_generatedFilter hM hPO hc hBitP).mpr hBitU
    refine ⟨(cohenBitCond n k).val, hBitG, ?_⟩
    have hInM : (⟨⟨n, k⟩ₖ, (1 : M)⟩ₖ : M) ∈ cohenBitCond n k := mem_singleton_iff.mpr rfl
    have hPairVal : (⟨⟨n, k⟩ₖ, (1 : M)⟩ₖ : M).val = ⟨⟨n.val, k.val⟩ₖ, (1 : V)⟩ₖ := by
      rw [transitiveSubtype_kpair_val hM, transitiveSubtype_kpair_val hM, one_subtype_val hM]
    exact hPairVal ▸ hInM
  · rintro ⟨hyω, p, hpG, hPairIn⟩
    let k : M := ⟨y, hM (ω : M).val (ω : M).property y hyω⟩
    have hkω : k ∈ (ω : M) := hyω
    have hpP : p ∈ (cohenPoset (ω : M)).val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM (cohenPoset (ω : M)).val (cohenPoset (ω : M)).property p hpP⟩
    have hPairInM : (⟨⟨n, k⟩ₖ, (1 : M)⟩ₖ : M) ∈ pM := by
      have hPairVal : (⟨⟨n, k⟩ₖ, (1 : M)⟩ₖ : M).val = ⟨⟨n.val, k.val⟩ₖ, (1 : V)⟩ₖ := by
        rw [transitiveSubtype_kpair_val hM, transitiveSubtype_kpair_val hM, one_subtype_val hM]
      change (⟨⟨n, k⟩ₖ, (1 : M)⟩ₖ : M).val ∈ p
      rw [hPairVal]
      exact hPairIn
    have hBitP : cohenBitCond n k ∈ cohenPoset (ω : M) := cohenBitCond_mem_cohenPoset hn hkω
    have hOrdM : ⟨pM, cohenBitCond n k⟩ₖ ∈ cohenOrder (ω : M) :=
      kpair_mem_cohenOrder_iff.mpr ⟨hpP, hBitP, cohenBitCond_subset_iff.mpr hPairInM⟩
    have hOrdV : ⟨p, (cohenBitCond n k).val⟩ₖ ∈ (cohenOrder (ω : M)).val :=
      (kpair_mem_subtype_iff hM (cohenOrder (ω : M)) pM (cohenBitCond n k)).mp hOrdM
    have hBitG : (cohenBitCond n k).val ∈ G := hGen.1.2.2.1 p hpG (cohenBitCond n k).val hBitP hOrdV
    have hBitU : e.val ‘ (cohenBitCond n k).val ∈
        posetGeneratedBooleanFilter e.val B.val m.val c.val z.val G :=
      (hGen.mem_iff_map_mem_generatedFilter hM hPO hc hBitP).mp hBitG
    obtain ⟨_, q, hqG, hqe⟩ := mem_posetGeneratedBooleanFilter_iff.mp hBitU
    have htDomV : (vbCheck o k).val ∈ domain (cohenRealName e o n).val := by
      rw [← domain_subtype_val hM (cohenRealName e o n)]
      exact mem_domain_cohenRealName_iff.mpr ⟨k, hkω, rfl⟩
    have hApply : (cohenRealName e o n).val ‘ (vbCheck o k).val =
        e.val ‘ (cohenBitCond n k).val := by
      rw [← value_subtype_val hM (cohenRealName e o n) (vbCheck o k),
        cohenRealName_apply hc hn hkω, value_subtype_val hM e (cohenBitCond n k)]
    have hValT : vbPosetVal e.val B.val m.val c.val z.val G (vbCheck o k).val = k.val := by
      rw [vbPosetVal_eq_vbVal]
      exact vbVal_check hM hUF.one_mem k
    exact ⟨(vbCheck o k).val, htDomV, ⟨q, hqG, hApply.symm ▸ hqe⟩, hValT.symm⟩

/-- Set-equality form of `mem_vbPosetVal_cohenRealName_iff`:
`ȧ_n^G = {k ∈ ω^M | ∃ p ∈ G, ⟨⟨n, k⟩ₖ, 1⟩ₖ ∈ p}`. -/
theorem vbPosetVal_cohenRealName_eq
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e B j m c z o n : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : M)) (cohenOrder (ω : M)) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset (ω : M)) (cohenOrder (ω : M)))
    (hn : n ∈ (ω : M)) :
    vbPosetVal e.val B.val m.val c.val z.val G (cohenRealName e o n).val =
      {k ∈ (ω : M).val ; ∃ p ∈ G, ⟨⟨n.val, k⟩ₖ, (1 : V)⟩ₖ ∈ p} := by
  ext y
  rw [mem_vbPosetVal_cohenRealName_iff hM hc hGen hn, mem_sep_iff]

/-- Concrete valuation of the set of Cohen reals `Ȧ` in `M[G]`:
`y ∈ Ȧ^G ↔ ∃ n ∈ ω^M, y = ȧ_n^G`. -/
theorem mem_vbPosetVal_cohenRealsSetName_iff
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : M)) (cohenOrder (ω : M)) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset (ω : M)) (cohenOrder (ω : M))) (y : V) :
    y ∈ vbPosetVal e.val B.val m.val c.val z.val G (cohenRealsSetName e o).val ↔
      ∃ n : M, n ∈ (ω : M) ∧
        y = vbPosetVal e.val B.val m.val c.val z.val G (cohenRealName e o n).val := by
  have hB := hc.1.1
  have hBV := (isBooleanAlgebraOn_subtype_iff hM B j m c z o).mp hB
  have hAVB : InBooleanUniverse B (cohenRealsSetName e o) := cohenRealsSetName_inBooleanUniverse hc
  have hAFunV : IsFunction (cohenRealsSetName e o).val :=
    (isFunction_subtype_iff hM (cohenRealsSetName e o)).mp (isFunction_of_inBooleanUniverse hAVB)
  rw [mem_vbPosetVal_iff_of_isFunction hAFunV]
  constructor
  · rintro ⟨t, htDomV, _, rfl⟩
    have htDomM : t ∈ (domain (cohenRealsSetName e o)).val :=
      (domain_subtype_val hM (cohenRealsSetName e o)).symm ▸ htDomV
    let tM : M := ⟨t, hM _ (domain (cohenRealsSetName e o)).property t htDomM⟩
    have htInDom : tM ∈ cohenRealsDom e o := by
      have hDomEq : domain (cohenRealsSetName e o) = cohenRealsDom e o :=
        domain_vbConstOne (o := o) (D := cohenRealsDom e o)
      exact hDomEq ▸ (show tM ∈ domain (cohenRealsSetName e o) from htDomM)
    obtain ⟨n, hnω, htEq⟩ := mem_cohenRealsDom_iff.mp htInDom
    exact ⟨n, hnω,
      congrArg (vbPosetVal e.val B.val m.val c.val z.val G) (congrArg Subtype.val htEq)⟩
  · rintro ⟨n, hnω, rfl⟩
    have htInDom : cohenRealName e o n ∈ domain (cohenRealsSetName e o) := by
      rw [cohenRealsSetName, domain_vbConstOne]
      exact mem_cohenRealsDom_iff.mpr ⟨n, hnω, rfl⟩
    have htDomV : (cohenRealName e o n).val ∈ domain (cohenRealsSetName e o).val := by
      rw [← domain_subtype_val hM (cohenRealsSetName e o)]
      exact htInDom
    obtain ⟨p, hpG⟩ := hGen.1.2.1
    have hpP : p ∈ (cohenPoset (ω : M)).val := hGen.1.1 p hpG
    let pM : M := ⟨p, hM (cohenPoset (ω : M)).val (cohenPoset (ω : M)).property p hpP⟩
    have hepB : e.val ‘ p ∈ B.val := by
      rw [← value_subtype_val hM e pM]; exact hc.mem_carrier hpP
    have hApply : (cohenRealsSetName e o).val ‘ (cohenRealName e o n).val = o.val := by
      rw [← value_subtype_val hM (cohenRealsSetName e o) (cohenRealName e o n),
        cohenRealsSetName, vbConstOne_apply (mem_cohenRealsDom_iff.mpr ⟨n, hnω, rfl⟩)]
    refine ⟨(cohenRealName e o n).val, htDomV, ⟨p, hpG, ?_⟩, rfl⟩
    rw [hApply]
    exact hBV.le_one hepB

/-- In the poset generic extension `M[G]`, the set `A_G = Ȧ^G` satisfies
`cohenSymmetricSetForm`. -/
theorem posetGenericExtension_eval_cohenSymmetricSetForm
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : M)) (cohenOrder (ω : M)) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset (ω : M)) (cohenOrder (ω : M))) :
    (PosetGenericExtension M e B m c z G) ⊧/![(⟨vbPosetVal e.val B.val m.val c.val z.val G
        (cohenRealsSetName e o).val,
        vbPosetVal_mem_posetGenericExtension (cohenRealsSetName_inBooleanUniverse hc)⟩ :
      PosetGenericExtension M e B m c z G)] cohenSymmetricSetForm := by
  have hEv := (eval_posetGenericExtension_iff hM hc hGen cohenSymmetricSetForm
    ![cohenRealsSetName e o] Empty.elim
    (fun i ↦ by fin_cases i; exact cohenRealsSetName_inBooleanUniverse hc)
    (fun a ↦ Empty.elim a)).mpr (by
      obtain ⟨p, hpG⟩ := hGen.1.2.1
      have hpP : p ∈ (cohenPoset (ω : M)).val := hGen.1.1 p hpG
      let pM : M := ⟨p, hM (cohenPoset (ω : M)).val (cohenPoset (ω : M)).property p hpP⟩
      exact ⟨pM, hpG, forces_of_vbFormulaVal_eq_one hc hpP (vb_cohenSymmetricSetForm hc)⟩)
  have h1 : (fun i : Fin 1 ↦
      (⟨vbPosetVal e.val B.val m.val c.val z.val G (![cohenRealsSetName e o] i).val,
        vbPosetVal_mem_posetGenericExtension
          (by fin_cases i; exact cohenRealsSetName_inBooleanUniverse hc)⟩ :
        PosetGenericExtension M e B m c z G)) =
      ![⟨vbPosetVal e.val B.val m.val c.val z.val G (cohenRealsSetName e o).val,
        vbPosetVal_mem_posetGenericExtension (cohenRealsSetName_inBooleanUniverse hc)⟩] := by
    funext i; fin_cases i; rfl
  have hE : (fun a : Empty ↦
      (⟨vbPosetVal e.val B.val m.val c.val z.val G (Empty.elim a : M).val,
        vbPosetVal_mem_posetGenericExtension (Empty.elim a)⟩ :
        PosetGenericExtension M e B m c z G)) = Empty.elim := funext fun a ↦ Empty.elim a
  rw [h1, hE] at hEv
  exact hEv

/-- **Cohen's First Model in `M[G]` (pure `ZF`)**: for any transitive model `M ⊧ ZF` and any
`M`-generic filter `G` on `Add(ω, ω)`, the inner model `N := HOD(A_G)^{M[G]}` satisfies `ZF`,
contains the non-well-orderable set of reals `A_G ⊆ ℘ ω` with no choice function on `℘ A_G \ {∅}`,
and refutes both `Axiom.wellOrdering` and `Axiom.choice`. -/
theorem posetGenericExtension_hodOver_fails_AC
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e B j m c z o : M}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : M)) (cohenOrder (ω : M)) B j m c z o)
    (hGen : IsGenericPosetFilterOn G (cohenPoset (ω : M)) (cohenOrder (ω : M))) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
      posetGenericExtension_models_ZF hM hc hGen
    let A_G : PosetGenericExtension M e B m c z G :=
      ⟨vbPosetVal e.val B.val m.val c.val z.val G (cohenRealsSetName e o).val,
        vbPosetVal_mem_posetGenericExtension (cohenRealsSetName_inBooleanUniverse hc)⟩
    (HereditarilyOrdinalDefinableOver (PosetGenericExtension M e B m c z G) A_G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧
    (HereditarilyOrdinalDefinableOver (PosetGenericExtension M e B m c z G) A_G)↓[ℒₛₑₜ] ⊧
      Axiom.existsNonWellOrderableSetOfReals ∧
    (HereditarilyOrdinalDefinableOver (PosetGenericExtension M e B m c z G) A_G)↓[ℒₛₑₜ] ⊧
      ∼Axiom.wellOrdering ∧
    (HereditarilyOrdinalDefinableOver (PosetGenericExtension M e B m c z G) A_G)↓[ℒₛₑₜ] ⊧
      ∼Axiom.choice := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    posetGenericExtension_models_ZF hM hc hGen
  let A_G : PosetGenericExtension M e B m c z G :=
    ⟨vbPosetVal e.val B.val m.val c.val z.val G (cohenRealsSetName e o).val,
      vbPosetVal_mem_posetGenericExtension (cohenRealsSetName_inBooleanUniverse hc)⟩
  have hSym : (PosetGenericExtension M e B m c z G) ⊧/![A_G] cohenSymmetricSetForm :=
    posetGenericExtension_eval_cohenSymmetricSetForm hM hc hGen
  exact ⟨hodOver_modelsZF A_G,
    hodOver_models_existsNonWellOrderableSetOfReals hSym,
    hodOver_models_neg_wellOrdering hSym,
    hodOver_models_neg_choice hSym⟩

end GenericExtensionCohenHOD

/-! ### Part 4: Unconditional First-Order Models via `VBQuotient` and `V = L` -/

section VBQuotientCohenHOD
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In any ultrafilter quotient `W := V^B / U` of a complete Boolean completion of `Add(ω, ω)`
(over `V ⊧ ZF` with `HasChoice V`), the quotient class `A_W = [Ȧ]_U` satisfies
`cohenSymmetricSetForm`. -/
theorem vbQuotient_eval_cohenSymmetricSetForm (hAC : HasChoice V)
    {e B j m c z o U : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B j m c z o)
    (hU : IsBooleanUltrafilterOn U B j m c z o) :
    (VBQuotient hc.1 hU.1) ⊧/![vbQuotMk hc.1 hU.1 (cohenRealsSetName e o)
      (cohenRealsSetName_inBooleanUniverse hc)] cohenSymmetricSetForm := by
  have hEv := vbQuotient_eval_of_vb_eq_one hc.1 hAC hU
    (e := ![cohenRealsSetName e o])
    (fun i ↦ by fin_cases i; exact cohenRealsSetName_inBooleanUniverse hc)
    (vb_cohenSymmetricSetForm hc)
  have h1 : (fun i : Fin 1 ↦ vbQuotMk hc.1 hU.1 (![cohenRealsSetName e o] i)
      (by fin_cases i; exact cohenRealsSetName_inBooleanUniverse hc)) =
      ![vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)] := by
    funext i; fin_cases i; rfl
  rwa [h1] at hEv

/-- **Unconditional Ground-Model-to-`ZF + ¬AC` Model Theorem (from any `V ⊧ ZFC`)**:
given any model `V ⊧ ZF` satisfying `HasChoice V`, without assuming any generic filter, there exist
a complete Boolean completion of `Add(ω, ω)` and an ultrafilter `U` on `B` such that inside
`W := V^B / U`, the symmetric inner model `N := HOD(A_W)^W` satisfies `ZF`,
`Axiom.existsNonWellOrderableSetOfReals`, `∼Axiom.wellOrdering`, and `∼Axiom.choice`. -/
theorem exists_hodOver_cohenModel_neg_choice (hAC : HasChoice V) :
    ∃ (B j m c z o e : V)
      (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B j m c z o)
      (U : V) (hU : IsBooleanUltrafilterOn U B j m c z o),
      have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
      let A_W : VBQuotient hc.1 hU.1 :=
        vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧
        Axiom.existsNonWellOrderableSetOfReals ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧ ∼Axiom.choice := by
  obtain ⟨B, j, m, c, z, o, e, hc⟩ :=
    (cohenOrder_isPartialOrderOn (ω : V)).exists_posetBooleanCompletion
      (cohenPoset_isNonempty (ω : V))
  obtain ⟨U, hU⟩ := exists_vbUltrafilter hc.1.1 hAC
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := vbQuotient_models_ZF hc.1 hAC hU
  let A_W : VBQuotient hc.1 hU.1 :=
    vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
  have hSym : (VBQuotient hc.1 hU.1) ⊧/![A_W] cohenSymmetricSetForm :=
    vbQuotient_eval_cohenSymmetricSetForm hAC hc hU
  exact ⟨B, j, m, c, z, o, e, hc, U, hU,
    hodOver_modelsZF A_W,
    hodOver_models_existsNonWellOrderableSetOfReals hSym,
    hodOver_models_neg_wellOrdering hSym,
    hodOver_models_neg_choice hSym⟩

/-- **Unconditional Pure-`ZF` Model Construction via `V = L`**: starting from ANY model `V` of pure
`ZF` (with NO ambient AC and NO generic filter), passing first to Gödel's constructible universe
`L = Constructible V` (which satisfies `ZFC` and `V = L`), then to `W = L^B / U`, and finally to
`N = HOD(A_W)^W`, yields a first-order model of
`ZF + Axiom.existsNonWellOrderableSetOfReals + ∼Axiom.wellOrdering + ∼Axiom.choice`. -/
theorem exists_cohenModel_neg_choice_of_zf :
    have : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
    ∃ (B j m c z o e : Constructible V)
      (hc : IsPosetBooleanCompletion e (cohenPoset (ω : Constructible V))
        (cohenOrder (ω : Constructible V)) B j m c z o)
      (U : Constructible V) (hU : IsBooleanUltrafilterOn U B j m c z o),
      have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
        vbQuotient_models_ZF hc.1 constructible_hasChoice hU
      let A_W : VBQuotient hc.1 hU.1 :=
        vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧
        Axiom.existsNonWellOrderableSetOfReals ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering ∧
      (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧ ∼Axiom.choice := by
  have : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact exists_hodOver_cohenModel_neg_choice (V := Constructible V) constructible_hasChoice

end VBQuotientCohenHOD

/-! ### Part 5: Relative Consistency from `Con(ZF)` and Gödel–Cohen Independence of `AC` & `WO` -/

section ConsistencyAndIndependence

private theorem modelsTheory_add_singleton' {W : Type*} [SetStructure W] [Nonempty W]
    {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ} (hT : W↓[ℒₛₑₜ] ⊧* T) (hσ : W↓[ℒₛₑₜ] ⊧ σ) :
    W↓[ℒₛₑₜ] ⊧* (T ∪ {σ}) := by
  rw [Semantics.modelsSet_iff]
  intro τ hτ
  rcases hτ with hτT | hτS
  · exact Semantics.modelsSet_iff.mp hT hτT
  · rw [Set.mem_singleton_iff.mp hτS]
    exact hσ

private theorem unprovable_of_consistent_add_neg'
    {T : Theory ℒₛₑₜ} [𝗘𝗤 ℒₛₑₜ ⪯ T] {σ : Sentence ℒₛₑₜ}
    (hCon : Entailment.Consistent (T ∪ {∼σ})) : T ⊬ σ := by
  intro hPrf
  have : 𝗘𝗤 ℒₛₑₜ ⪯ (T ∪ {∼σ}) :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ T) inferInstance
  have hBot : (T ∪ {∼σ}) ⊢ ⊥ := by
    apply provable_of_models.{0} (T ∪ {∼σ})
    intro M _ _ hM
    have hMT : M↓[ℒₛₑₜ] ⊧* T :=
      Semantics.modelsSet_iff.mpr fun _ h ↦ Semantics.modelsSet_iff.mp hM (Or.inl h)
    have hNeg : M↓[ℒₛₑₜ] ⊧ ∼σ :=
      Semantics.modelsSet_iff.mp hM (show ∼σ ∈ (T ∪ {∼σ}) from Or.inr (Set.mem_singleton _))
    have hPos : M↓[ℒₛₑₜ] ⊧ σ := models_of_provable hMT hPrf
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
    exact hNeg hPos
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Cohen's Theorem (Strong Form)**: relative consistency of `ZF` together with the existence of
a set `A ⊆ ℘ ω` that is neither well-orderable nor admits a choice function on its nonempty subsets,
assuming only `Con(ZF)`. -/
theorem consistent_zf_existsNonWellOrderableSetOfReals_of_consistent_zf
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {Axiom.existsNonWellOrderableSetOfReals}) := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ _
  have : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZF, hSent, _, _⟩ :=
    exists_cohenModel_neg_choice_of_zf (V := V)
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    vbQuotient_models_ZF hc.1 constructible_hasChoice hU
  let A_W : VBQuotient hc.1 hU.1 :=
    vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
  let : (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧*
      (𝗭𝗙 ∪ {Axiom.existsNonWellOrderableSetOfReals}) :=
    modelsTheory_add_singleton' hModZF hSent
  exact consistent_of_model (𝗭𝗙 ∪ {Axiom.existsNonWellOrderableSetOfReals})
    (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)

/-- **Cohen's Theorem — Relative consistency of `ZF + ¬WO`** from `Con(ZF)`. -/
theorem consistent_zf_neg_wellOrdering_of_consistent_zf
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {∼Axiom.wellOrdering}) := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ _
  have : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZF, _, hNegWO, _⟩ :=
    exists_cohenModel_neg_choice_of_zf (V := V)
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    vbQuotient_models_ZF hc.1 constructible_hasChoice hU
  let A_W : VBQuotient hc.1 hU.1 :=
    vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
  let : (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧*
      (𝗭𝗙 ∪ {∼Axiom.wellOrdering}) :=
    modelsTheory_add_singleton' hModZF hNegWO
  exact consistent_of_model (𝗭𝗙 ∪ {∼Axiom.wellOrdering})
    (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)

/-- **Cohen's Theorem — Relative consistency of `ZF + ¬AC`** from `Con(ZF)`. -/
theorem consistent_zf_neg_choice_of_consistent_zf
    (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent (𝗭𝗙 ∪ {∼Axiom.choice}) := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ _
  have : (Constructible V)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  obtain ⟨B, j, m, c, z, o, e, hc, U, hU, hModZF, _, _, hNegAC⟩ :=
    exists_cohenModel_neg_choice_of_zf (V := V)
  have : (VBQuotient hc.1 hU.1)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    vbQuotient_models_ZF hc.1 constructible_hasChoice hU
  let A_W : VBQuotient hc.1 hU.1 :=
    vbQuotMk hc.1 hU.1 (cohenRealsSetName e o) (cohenRealsSetName_inBooleanUniverse hc)
  let : (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)↓[ℒₛₑₜ] ⊧*
      (𝗭𝗙 ∪ {∼Axiom.choice}) :=
    modelsTheory_add_singleton' hModZF hNegAC
  exact consistent_of_model (𝗭𝗙 ∪ {∼Axiom.choice})
    (HereditarilyOrdinalDefinableOver (VBQuotient hc.1 hU.1) A_W)

/-- **Unprovability of the Axiom of Choice (`AC`) from `ZF`** (assuming `Con(ZF)`). -/
theorem not_provable_choice_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙 ⊬ Axiom.choice :=
  unprovable_of_consistent_add_neg' (consistent_zf_neg_choice_of_consistent_zf hZF)

/-- **Irrefutability of the Axiom of Choice (`AC`) from `ZF`** (via Gödel's `L`, assuming
`Con(ZF)`). -/
theorem not_refutable_choice_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙 ⊬ ∼Axiom.choice := by
  intro hRef
  have hCon := consistent_zfc_of_consistent_zf hZF
  have : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗖 :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙)
      (inferInstance : 𝗭𝗙 ⪯ 𝗭𝗙𝗖)
  have hBot : 𝗭𝗙𝗖 ⊢ ⊥ := by
    apply provable_of_models.{0} 𝗭𝗙𝗖
    intro M _ _ hM
    have hPos : M↓[ℒₛₑₜ] ⊧ Axiom.choice :=
      Semantics.modelsSet_iff.mp hM (show Axiom.choice ∈ 𝗭𝗙𝗖 from Or.inr (Set.mem_singleton _))
    have hNeg : M↓[ℒₛₑₜ] ⊧ ∼Axiom.choice :=
      models_of_provable (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) hRef
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
    exact hNeg hPos
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Unprovability of the Well-Ordering Principle (`WO`) from `ZF`** (assuming `Con(ZF)`). -/
theorem not_provable_wellOrdering_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙 ⊬ Axiom.wellOrdering :=
  unprovable_of_consistent_add_neg' (consistent_zf_neg_wellOrdering_of_consistent_zf hZF)

/-- **Irrefutability of the Well-Ordering Principle (`WO`) from `ZF`** (via Gödel's `L`, assuming
`Con(ZF)`). -/
theorem not_refutable_wellOrdering_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    𝗭𝗙 ⊬ ∼Axiom.wellOrdering := by
  intro hRef
  have hCon := consistent_zfc_of_consistent_zf hZF
  have : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙𝗖 :=
    Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙)
      (inferInstance : 𝗭𝗙 ⪯ 𝗭𝗙𝗖)
  have hBot : 𝗭𝗙𝗖 ⊢ ⊥ := by
    apply provable_of_models.{0} 𝗭𝗙𝗖
    intro M _ _ hM
    have hAC : M↓[ℒₛₑₜ] ⊧ Axiom.choice :=
      Semantics.modelsSet_iff.mp hM (show Axiom.choice ∈ 𝗭𝗙𝗖 from Or.inr (Set.mem_singleton _))
    have hWO : M↓[ℒₛₑₜ] ⊧ Axiom.wellOrdering := models_choice_iff_wellOrdering.mp hAC
    have hNeg : M↓[ℒₛₑₜ] ⊧ ∼Axiom.wellOrdering :=
      models_of_provable (inferInstance : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙) hRef
    rw [models_iff, LogicalConnective.HomClass.map_neg, ← models_iff] at hNeg
    exact hNeg hWO
  exact hCon.not_inc (Entailment.inconsistent_iff_provable_bot.mpr hBot)

/-- **Gödel–Cohen Independence of the Axiom of Choice (`AC`) from `ZF`** (assuming `Con(ZF)`). -/
theorem independent_choice_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Independent 𝗭𝗙 Axiom.choice :=
  ⟨not_provable_choice_of_consistent_zf hZF, not_refutable_choice_of_consistent_zf hZF⟩

/-- **Gödel–Cohen Independence of the Well-Ordering Principle (`WO`) from `ZF`** (assuming
`Con(ZF)`). -/
theorem independent_wellOrdering_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Independent 𝗭𝗙 Axiom.wellOrdering :=
  ⟨not_provable_wellOrdering_of_consistent_zf hZF, not_refutable_wellOrdering_of_consistent_zf hZF⟩

end ConsistencyAndIndependence

end FFL.FirstOrder.SetTheory
