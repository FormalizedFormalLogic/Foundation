module

public import Foundation.FirstOrder.SetTheory.Constructible.OrdinalDefinable
public import Foundation.FirstOrder.SetTheory.Forcing.Automorphism
public import Foundation.FirstOrder.SetTheory.Forcing.CohenContinuum
public import Foundation.FirstOrder.SetTheory.Forcing.Ordinals
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Mathlib.Tactic.FinCases

/-!
# Cohen's First Symmetric Model HOD(A)

Finite-support permutation symmetry for adding `ω`-many Cohen reals, showing the set
`A` of Cohen reals is not well-orderable in the symmetric inner model `HOD(A)`.

## References

- [Jec03, Chapter 15]
- [Sch14, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Cohen's Symmetric Names `ȧ_n`, `Ȧ`, Swap Automorphisms, and Non-Definability

For the Cohen poset `P = cohenPoset ω` (`Add(ω, ω)`, finite partial functions `ω × ω ⇀ 2` ordered
by reverse inclusion `cohenOrder ω`) and any complete Boolean completion
`hc : IsPosetBooleanCompletion e (cohenPoset ω) (cohenOrder ω) B J M C z o` in pure `ZF`
(`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`, choice-free), we formalize:

1. **Canonical Cohen real names `ȧ_n` (`cohenRealName e o n`) and `Ȧ` (`cohenRealsSetName e o`)**:
   - Single-bit conditions `cohenBitCond n k = {⟨⟨n, k⟩ₖ, 1⟩ₖ} ∈ cohenPoset ω`, proved equal to the
     Boolean join `⋁ {e ‘ p | p ∈ cohenPoset ω ∧ ⟨⟨n, k⟩ₖ, 1⟩ₖ ∈ p}` (`cohenBitCond_isBooleanJoin`).
   - `cohenRealName e o n` has domain `{ǩ | k ∈ ω}` and evaluates `ǩ` to `e ‘ (cohenBitCond n k)`.
   - `cohenRealsSetName e o = vbConstOne o {ȧ_n | n ∈ ω}`.
   - Distinct Cohen real names have Boolean equality `z` (`vbEqVal_cohenRealName_eq_zero_of_ne`),
     so every condition forces `ȧ_n ≠ ȧ_m` for `n ≠ m ∈ ω` (`forces_cohenRealName_ne`).
   - `Ȧ ⊆ ℘ ω` holds with Boolean value `o` (`vb_cohenRealsSet_subset_power_omega`).
2. **Coordinate-swap automorphisms `cohenSwapPosetAuto n m` and lifted `V^B` action**:
   - Transposition `omegaSwap n m` of `n, m ∈ ω` induces a poset automorphism
     `cohenSwapPosetAuto n m` of `(cohenPoset ω, cohenOrder ω)` (`IsPosetAutomorphism`).
   - Its unique lifted Boolean automorphism `π` satisfies the literal equalities:
     - `vbAuto π (cohenRealName e o k) = cohenRealName e o (omegaSwap n m k)`,
     - `vbAuto π (cohenRealsSetName e o) = cohenRealsSetName e o`,
     - `vbAuto π (cohenSeqName e o k h) = cohenSeqName e o k h` whenever `n, m ∉ range h`.
   - Whenever `m` does not occur in the first coordinates of `domain p`, `p ∪ cohenSwapCond n m p`
     is a common lower bound in `cohenPoset ω` (`cohenSwapCond_union_mem_cohenPoset`).
3. **Finite-sequence witness pinning and infiniteness of `Ȧ` in `V^B`**:
   - Exact `V^B` evaluation of `boundedKPair` and `boundedPairMem` on `vbKPair`.
   - By internal `naturalNumber_induction` (valid for arbitrary nonstandard `k ∈ ω^V`), whenever
     `p ⊩ boundedFunction(ṡ, ǩ, Ȧ)`, there exist `q ≤_P p` and `h ∈ ω ^ k` with
     `q ⊩ (ṡ = cohenSeqName e o k h)` (`forces_exists_eq_cohenSeqName`).
   - Consequently `Ȧ` is infinite in `V^B` (`vb_cohenRealsSet_infinite`).
4. **Symmetry contradiction and non-definability of any injection `A ↪ Ord` in `OD(A)`**:
   - Using the single parameter-free formula `cohenUniqueElemForm` built from
     `odOverMemberByOrdinal.dfn`, we prove in pure `ZF` that no element of `Ȧ` outside a finite
     sequence `s ∈ Ȧ ^ k` is uniquely definable from `Ȧ`, `s`, and ordinals
     (**`vb_cohen_noODUniqueElemOutsideFiniteSeq`**), and that this together with infiniteness
     rules out any `OD(A)` injection from `A` into ordinals in any model of `ZF`
     (`not_exists_odOver_injection_to_ordinal`). -/

/-! ### Part 0: First-Order Formulas and Pure `ZF` Helpers -/

/-- `Δ₀` formula asserting `⟨x, y⟩ₖ ∈ R` (via `boundedPairMemGraph`). -/
def boundedPairMem : Semisentence ℒₛₑₜ 3 := boundedPairMemGraph #0 #1 #2

theorem boundedPairMem_membershipBounded : IsMembershipBounded boundedPairMem :=
  boundedPairMemGraph_membershipBounded _ _ _

/-- Unary formula asserting `a ⊆ ω` (using `boundedNatural`). -/
def cohenRealSubsetOmegaForm : Semisentence ℒₛₑₜ 1 :=
  ∀¹ (.rel Language.Set.Rel.mem ![#0, #1] 🡒 (boundedNatural ⇜ ![#0]))

/-- Unary formula asserting `∀ a ∈ A, a ⊆ ω`. -/
def cohenRealsSubsetPowerOmegaForm : Semisentence ℒₛₑₜ 1 :=
  ∀¹ (.rel Language.Set.Rel.mem ![#0, #1] 🡒 (cohenRealSubsetOmegaForm ⇜ ![#0]))

/-- Unary formula asserting `A` is infinite (no finite sequence `s ∈ A ^ k` covers `A`). -/
def cohenInfiniteForm : Semisentence ℒₛₑₜ 1 :=
  ∀¹ ((boundedNatural ⇜ ![#0]) 🡒
    ∀¹ ((boundedFunction ⇜ ![#0, #1, #2]) 🡒
      ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏
        (∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒 ∼(boundedPairMem ⇜ ![#2, #0, #1]))))))

/-- Fixed 5-ary parameter-free formula pinning down `x` from `A`, a finite sequence `s`, and
ordinals `ξ, η` via `odOverMemberByOrdinal.dfn`: `∃ p, p ∈ Z_ξ(A, s) ∧ p = ⟨x, η⟩ₖ`. -/
def cohenUniqueElemForm : Semisentence ℒₛₑₜ 5 :=
  ∃¹ ((odOverMemberByOrdinal.dfn ⇜ ![#0, #2, #3, #4]) ⋏ (boundedKPair ⇜ ![#0, #1, #5]))

/-- 5-ary formula on `(a, A, s, ξ, η)`: `∀ x, φ(x, A, s, ξ, η) ↔ x = a`, parameterized by an
arbitrary 5-ary formula `φ : Semisentence ℒₛₑₜ 5`. -/
def cohenUniqSolForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 5 :=
  ∀¹ ((φ ⇜ ![#0, #2, #3, #4, #5]) 🡘 .rel Language.Set.Rel.eq ![#0, #1])

/-- Layered subformulas of `noUniqueElemOutsideFiniteSeqForm φ` for direct `V^B` unpacking. -/
def cohenAfterEtaForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 6 :=
  cohenUniqSolForm φ ⇜ ![#2, #5, #3, #1, #0]

def cohenAfterXiForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 5 :=
  ∃¹ ((IsOrdinal.dfn ⇜ ![#0]) ⋏ cohenAfterEtaForm φ)

def cohenAfterAForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 4 :=
  (∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒 ∼(boundedPairMem ⇜ ![#2, #0, #1]))) ⋏
    (∃¹ ((IsOrdinal.dfn ⇜ ![#0]) ⋏ cohenAfterXiForm φ))

def cohenAfterSForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 3 :=
  ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏ cohenAfterAForm φ)

def cohenAfterKForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ((boundedFunction ⇜ ![#0, #1, #2]) ⋏ cohenAfterSForm φ)

def noUniqueElemOutsideFiniteSeqBody (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 1 :=
  ∃¹ ((boundedNatural ⇜ ![#0]) ⋏ cohenAfterKForm φ)

/-- Unary formula asserting that no element `a ∈ A` outside the range of a finite sequence
`s ∈ A ^ k` is uniquely characterized by `φ(x, A, s, ξ, η)` with ordinal parameters `ξ, η`. -/
def noUniqueElemOutsideFiniteSeqForm (φ : Semisentence ℒₛₑₜ 5) : Semisentence ℒₛₑₜ 1 :=
  ∼noUniqueElemOutsideFiniteSeqBody φ

/-- Specialization to `cohenUniqueElemForm` (built from `odOverMemberByOrdinal.dfn`). -/
def noODUniqueElemOutsideFiniteSeqForm : Semisentence ℒₛₑₜ 1 :=
  noUniqueElemOutsideFiniteSeqForm cohenUniqueElemForm

/-- Combined unary property of the set `A` of Cohen reals in `V^B`: `A ⊆ ℘ ω`, `A` is infinite,
and `noODUniqueElemOutsideFiniteSeqForm`. -/
def cohenSymmetricSetForm : Semisentence ℒₛₑₜ 1 :=
  cohenRealsSubsetPowerOmegaForm ⋏ (cohenInfiniteForm ⋏ noODUniqueElemOutsideFiniteSeqForm)

section PureZFConsequence
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedPairMem_iff (e : Fin 3 → V) :
    V ⊧/e boundedPairMem ↔ ⟨e 1, e 2⟩ₖ ∈ e 0 := by
  simp [boundedPairMem]

theorem eval_cohenRealSubsetOmegaForm_iff (a : V) :
    V ⊧/![a] cohenRealSubsetOmegaForm ↔ a ⊆ (ω : V) := by
  simp only [cohenRealSubsetOmegaForm, Semiformula.eval_all, LogicalConnective.HomClass.map_imply,
    Semiformula.eval_rel, Semiformula.eval_substs, eval_boundedNatural_iff, subset_def]
  rfl

theorem eval_cohenRealsSubsetPowerOmegaForm_iff (A : V) :
    V ⊧/![A] cohenRealsSubsetPowerOmegaForm ↔ ∀ a ∈ A, a ⊆ (ω : V) := by
  simp only [cohenRealsSubsetPowerOmegaForm, Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply, Semiformula.eval_rel, Semiformula.eval_substs]
  refine forall_congr' fun a ↦ imp_congr Iff.rfl ?_
  have hVec :
      (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 2).val (M := V) (a :> ![A]) Empty.elim) =
      ![a] := by funext i; fin_cases i; rfl
  change (V ⊧/
    (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 2).val (M := V) (a :> ![A]) Empty.elim)
    cohenRealSubsetOmegaForm) ↔ a ⊆ (ω : V)
  rw [hVec]
  exact eval_cohenRealSubsetOmegaForm_iff a

theorem eval_cohenInfiniteForm_iff (A : V) :
    V ⊧/![A] cohenInfiniteForm ↔
      ∀ k ∈ (ω : V), ∀ s ∈ A ^ k, ∃ a ∈ A, ∀ r ∈ k, ⟨r, a⟩ₖ ∉ s := by
  simp only [cohenInfiniteForm, Semiformula.eval_all, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_neg, Semiformula.eval_rel, Semiformula.eval_substs,
    eval_boundedNatural_iff, eval_boundedFunction_iff, eval_boundedPairMem_iff]
  rfl

theorem eval_cohenUniqueElemForm_iff (x A s ξ η : V) :
    V ⊧/![x, A, s, ξ, η] cohenUniqueElemForm ↔
      V ⊧/![⟨x, η⟩ₖ, A, s, ξ] odOverMemberByOrdinal.dfn := by
  have hRaw : V ⊧/![x, A, s, ξ, η] cohenUniqueElemForm ↔
      ∃ p : V, V ⊧/![p, A, s, ξ] odOverMemberByOrdinal.dfn ∧ p = ⟨x, η⟩ₖ := by
    simp only [cohenUniqueElemForm, Semiformula.eval_ex, LogicalConnective.HomClass.map_and,
      Semiformula.eval_substs, eval_boundedKPair_iff]
    refine exists_congr fun p ↦ and_congr ?_ Iff.rfl
    have hVec : (fun i : Fin 4 ↦ (![#0, #2, #3, #4] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        (p :> ![x, A, s, ξ, η]) Empty.elim) = ![p, A, s, ξ] := by
      funext i; fin_cases i <;> rfl
    exact iff_of_eq (congrArg (fun v ↦ V ⊧/v odOverMemberByOrdinal.dfn) hVec)
  rw [hRaw]
  exact ⟨fun ⟨p, hp, hEq⟩ ↦ hEq ▸ hp, fun h ↦ ⟨⟨x, η⟩ₖ, h, rfl⟩⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_cohenUniqSolForm_iff (φ : Semisentence ℒₛₑₜ 5) (a A s ξ η : V) :
    V ⊧/![a, A, s, ξ, η] (cohenUniqSolForm φ) ↔
      ∀ x : V, V ⊧/![x, A, s, ξ, η] φ ↔ x = a := by
  simp only [cohenUniqSolForm, Semiformula.eval_all, LogicalConnective.HomClass.map_iff,
    LogicalConnective.Prop.iff_eq, Semiformula.eval_substs, Semiformula.eval_rel]
  refine forall_congr' fun x ↦ iff_congr ?_ Iff.rfl
  have hVec : (fun i : Fin 5 ↦ (![#0, #2, #3, #4, #5] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
      (x :> ![a, A, s, ξ, η]) Empty.elim) = ![x, A, s, ξ, η] := by
    funext i; fin_cases i <;> rfl
  exact iff_of_eq (congrArg (fun v ↦ V ⊧/v φ) hVec)

theorem eval_noUniqueElemOutsideFiniteSeqForm_iff (φ : Semisentence ℒₛₑₜ 5) (A : V) :
    V ⊧/![A] (noUniqueElemOutsideFiniteSeqForm φ) ↔
      ¬ ∃ k ∈ (ω : V), ∃ s ∈ A ^ k, ∃ a ∈ A, (∀ r ∈ k, ⟨r, a⟩ₖ ∉ s) ∧
        ∃ ξ : V, IsOrdinal ξ ∧ ∃ η : V, IsOrdinal η ∧
          ∀ x : V, V ⊧/![x, A, s, ξ, η] φ ↔ x = a := by
  simp only [noUniqueElemOutsideFiniteSeqForm, noUniqueElemOutsideFiniteSeqBody,
    cohenAfterKForm, cohenAfterSForm, cohenAfterAForm, cohenAfterXiForm, cohenAfterEtaForm,
    LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_and,
    LogicalConnective.HomClass.map_imply, Semiformula.eval_ex, Semiformula.eval_all,
    Semiformula.eval_rel, Semiformula.eval_substs,
    eval_boundedPairMem_iff, Defined.eval_iff]
  apply not_congr
  refine exists_congr fun k ↦ and_congr Iff.rfl <|
    exists_congr fun s ↦ and_congr Iff.rfl <|
    exists_congr fun a ↦ and_congr Iff.rfl <| and_congr Iff.rfl <|
    exists_congr fun ξ ↦ and_congr Iff.rfl <|
    exists_congr fun η ↦ and_congr Iff.rfl ?_
  have hVec : (fun i : Fin 5 ↦ (![#2, #5, #3, #1, #0] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
      (η :> ξ :> a :> s :> k :> ![A]) Empty.elim) = ![a, A, s, ξ, η] := by
    funext i; fin_cases i <;> rfl
  change (V ⊧/(fun i : Fin 5 ↦ (![#2, #5, #3, #1, #0] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
      (η :> ξ :> a :> s :> k :> ![A]) Empty.elim) (cohenUniqSolForm φ)) ↔ _
  rw [hVec]
  exact eval_cohenUniqSolForm_iff φ a A s ξ η

theorem eval_noODUniqueElemOutsideFiniteSeqForm_iff (A : V) :
    V ⊧/![A] noODUniqueElemOutsideFiniteSeqForm ↔
      ¬ ∃ k ∈ (ω : V), ∃ s ∈ A ^ k, ∃ a ∈ A, (∀ r ∈ k, ⟨r, a⟩ₖ ∉ s) ∧
        ∃ ξ : V, IsOrdinal ξ ∧ ∃ η : V, IsOrdinal η ∧
          ∀ x : V, V ⊧/![x, A, s, ξ, η] cohenUniqueElemForm ↔ x = a :=
  eval_noUniqueElemOutsideFiniteSeqForm_iff cohenUniqueElemForm A

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_cohenSymmetricSetForm_iff (A : V) :
    V ⊧/![A] cohenSymmetricSetForm ↔
      V ⊧/![A] cohenRealsSubsetPowerOmegaForm ∧
      V ⊧/![A] cohenInfiniteForm ∧
      V ⊧/![A] noODUniqueElemOutsideFiniteSeqForm := by
  simp only [cohenSymmetricSetForm, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq]

/-- **Pure `ZF` non-existence of an `OD(A)` injection into ordinals**: if `A` is infinite and
satisfies `noODUniqueElemOutsideFiniteSeqForm`, then no injective function `f : A → Ord` belongs
to `OD(A)`. -/
theorem not_exists_odOver_injection_to_ordinal {A : V}
    (hInf : V ⊧/![A] cohenInfiniteForm)
    (hNoUniq : V ⊧/![A] noODUniqueElemOutsideFiniteSeqForm) :
    ¬ ∃ f : V, IsFunction f ∧ domain f = A ∧ (∀ a ∈ A, IsOrdinal (f ‘ a)) ∧
      Injective f ∧ IsOrdinalDefinableOver A f := by
  rintro ⟨f, hfFun, hfDom, hfOrd, hfInj, hfOD⟩
  obtain ⟨s, hsFin, hfFrom⟩ := isOrdinalDefinableOver_iff_exists_odFrom_kpair.mp hfOD
  obtain ⟨k, hkω, hsFun⟩ := mem_internalFiniteAssignments_iff_exists.mp hsFin
  obtain ⟨a, haA, haNotS⟩ := (eval_cohenInfiniteForm_iff A).mp hInf k hkω s hsFun
  let ξ : V := odFromOrdinalIndex ⟨A, s⟩ₖ f
  have hξOrd : IsOrdinal ξ := odFromOrdinalIndex_isOrdinal hfFrom
  let η : V := f ‘ a
  have hηOrd : IsOrdinal η := hfOrd a haA
  have hMemDef (p : V) : p ∈ f ↔ V ⊧/![p, A, s, ξ] odOverMemberByOrdinal.dfn := by
    rw [eval_odOverMemberByOrdinal]
    constructor
    · intro hpf
      exact ⟨f, ⟨hfFrom, rfl⟩, hpf⟩
    · rintro ⟨Z, ⟨hZ, hIdx⟩, hpZ⟩
      have hEq : Z = f := odFromOrdinalIndex_injective hZ hfFrom hIdx.symm
      exact hEq ▸ hpZ
  have hUnique (x : V) : V ⊧/![x, A, s, ξ, η] cohenUniqueElemForm ↔ x = a := by
    rw [eval_cohenUniqueElemForm_iff, ← hMemDef]
    have haDom : a ∈ domain f := hfDom.symm ▸ haA
    obtain ⟨y, _, hay⟩ := exists_of_mem_function hfFun.mem_function a haDom
    have hVal : η = y := value_eq_of_kpair_mem hfFun.mem_function hay
    have haPair : ⟨a, η⟩ₖ ∈ f := by rw [hVal]; exact hay
    constructor
    · intro hxPair
      exact hfInj x a η hxPair haPair
    · rintro rfl
      exact haPair
  exact ((eval_noODUniqueElemOutsideFiniteSeqForm_iff A).mp hNoUniq)
    ⟨k, hkω, s, hsFun, a, haA, haNotS, ξ, hξOrd, η, hηOrd, hUnique⟩

end PureZFConsequence

/-! ### Part 1: Canonical Cohen Real Names `ȧ_n` and `Ȧ` in `V^B` -/

section CohenRealNames
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Single-bit condition `p_{n, k} = {⟨⟨n, k⟩ₖ, 1⟩ₖ}` in `cohenPoset ω`. -/
noncomputable def cohenBitCond (n k : V) : V := ({⟨⟨n, k⟩ₖ, (1 : V)⟩ₖ} : V)

instance cohenBitCond.definable : ℒₛₑₜ-function₂[V] cohenBitCond := by
  unfold cohenBitCond
  definability

theorem cohenBitCond_mem_cohenPoset {n k : V} (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    cohenBitCond n k ∈ cohenPoset (ω : V) := by
  have hEq : cohenBitCond n k = insert ⟨⟨n, k⟩ₖ, (1 : V)⟩ₖ (∅ : V) := by
    ext w; simp [cohenBitCond]
  rw [hEq]
  apply insert_mem_cohenPoset (empty_mem_cohenPoset (ω : V))
    (kpair_mem_iff.mpr ⟨hn, hk⟩) _ one_mem_two
  intro hDom
  obtain ⟨y, hy⟩ := mem_domain_iff.mp hDom
  exact not_mem_empty hy

theorem cohenBitCond_subset_iff {n k p : V} :
    cohenBitCond n k ⊆ p ↔ ⟨⟨n, k⟩ₖ, (1 : V)⟩ₖ ∈ p := by
  constructor
  · intro hSub
    exact hSub _ (mem_singleton_iff.mpr rfl)
  · intro hMem w hw
    rw [mem_singleton_iff.mp hw]
    exact hMem

/-- The single-bit value `e ‘ (cohenBitCond n k)` is literally the Boolean join of
`{e ‘ p | p ∈ cohenPoset ω ∧ ⟨⟨n, k⟩ₖ, 1⟩ₖ ∈ p}`. -/
theorem cohenBitCond_isBooleanJoin {e B J M C z o n k : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    IsBooleanJoin B M C z
      {b ∈ B ; ∃ p ∈ cohenPoset (ω : V), ⟨⟨n, k⟩ₖ, (1 : V)⟩ₖ ∈ p ∧ b = e ‘ p}
      (e ‘ (cohenBitCond n k)) := by
  have hBitP := cohenBitCond_mem_cohenPoset hn hk
  refine ⟨⟨hc.mem_carrier hBitP, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨_, p, hpP, hIn, rfl⟩ := mem_sep_iff.mp hb
    exact hc.2.2.1 p hpP (cohenBitCond n k) hBitP
      (kpair_mem_cohenOrder_iff.mpr ⟨hpP, hBitP, cohenBitCond_subset_iff.mpr hIn⟩)
  · intro d hd
    apply hd.2 (e ‘ (cohenBitCond n k))
    exact mem_sep_iff.mpr ⟨hc.mem_carrier hBitP, cohenBitCond n k, hBitP,
      mem_singleton_iff.mpr rfl, rfl⟩

/-- Canonical `V^B`-name `ȧ_n` for the `n`-th Cohen real: domain `{ǩ | k ∈ ω}`, with
`ȧ_n ‘ ǩ = e ‘ (cohenBitCond n k)`. -/
noncomputable def cohenRealName (e o n : V) : V :=
  repl (fun k ↦ ⟨vbCheck o k, e ‘ (cohenBitCond n k)⟩ₖ)
    (by let := vbCheck.definable o; definability) (ω : V)

theorem mem_cohenRealName_iff {e o n w : V} :
    w ∈ cohenRealName e o n ↔ ∃ k ∈ (ω : V), w = ⟨vbCheck o k, e ‘ (cohenBitCond n k)⟩ₖ :=
  repl_spec (by let := vbCheck.definable o; definability)

instance cohenRealName.definable (e o : V) : ℒₛₑₜ-function₁[V] (cohenRealName e o) := by
  let := vbCheck.definable o
  have hd : ℒₛₑₜ-relation[V] (fun y n : V ↦
      ∀ w : V, w ∈ y ↔ ∃ k ∈ (ω : V), w = ⟨vbCheck o k, e ‘ (cohenBitCond n k)⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cohenRealName e o (v 1) ↔ _
  simp only [mem_ext_iff, mem_cohenRealName_iff]

@[simp] theorem mem_domain_cohenRealName_iff {e o n t : V} :
    t ∈ domain (cohenRealName e o n) ↔ ∃ k ∈ (ω : V), t = vbCheck o k := by
  rw [mem_domain_iff]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨k, hk, hEq⟩ := mem_cohenRealName_iff.mp hb
    exact ⟨k, hk, (kpair_inj hEq).1⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨e ‘ (cohenBitCond n k), mem_cohenRealName_iff.mpr ⟨k, hk, rfl⟩⟩

theorem cohenRealName_mem_function {e B J M C z o n : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) :
    cohenRealName e o n ∈ B ^ domain (cohenRealName e o n) := by
  apply mem_function.intro
  · intro w hw
    obtain ⟨k, hk, rfl⟩ := mem_cohenRealName_iff.mp hw
    exact kpair_mem_iff.mpr
      ⟨mem_domain_cohenRealName_iff.mpr ⟨k, hk, rfl⟩,
       hc.mem_carrier (cohenBitCond_mem_cohenPoset hn hk)⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_domain_cohenRealName_iff.mp ht
    refine ExistsUnique.intro (e ‘ (cohenBitCond n k))
      (mem_cohenRealName_iff.mpr ⟨k, hk, rfl⟩) ?_
    intro b hb
    obtain ⟨k', _, hEq⟩ := mem_cohenRealName_iff.mp hb
    obtain ⟨hkEq, hbEq⟩ := kpair_inj hEq
    rw [hbEq, vbCheck_injective o hkEq]

theorem cohenRealName_apply {e B J M C z o n k : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    (cohenRealName e o n) ‘ (vbCheck o k) = e ‘ (cohenBitCond n k) :=
  value_eq_of_kpair_mem (cohenRealName_mem_function hc hn)
    (mem_cohenRealName_iff.mpr ⟨k, hk, rfl⟩)

theorem cohenRealName_inBooleanUniverse {e B J M C z o n : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) :
    InBooleanUniverse B (cohenRealName e o n) := by
  apply inBooleanUniverse_of_function_to_carrier (cohenRealName_mem_function hc hn)
  intro t ht
  obtain ⟨k, _, rfl⟩ := mem_domain_cohenRealName_iff.mp ht
  exact vbCheck_inBooleanUniverse hc.1.1 k

/-- Exact check-membership truth value in `ȧ_n`: `‖ǩ ∈ ȧ_n‖ = e ‘ (cohenBitCond n k)`. -/
theorem vbMemVal_check_cohenRealName {e B J M C z o n k : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    vbMemVal B J M C z (vbCheck o k) (cohenRealName e o n) = e ‘ (cohenBitCond n k) := by
  have hB := hc.1.1
  have hAnVB := cohenRealName_inBooleanUniverse hc hn
  have hBitB := hc.mem_carrier (cohenBitCond_mem_cohenPoset hn hk)
  have hJoin := vbMemVal_isFamilyJoin hc.1 (vbCheck_inBooleanUniverse hB k) hAnVB
  apply hB.order_antisymm hJoin.1 hBitB
  · apply hJoin.2.2 _ hBitB
    intro t ht
    obtain ⟨j, hj, rfl⟩ := mem_domain_cohenRealName_iff.mp ht
    dsimp only
    rw [cohenRealName_apply hc hn hj]
    by_cases hkj : k = j
    · subst hkj
      rw [vbEqVal_refl hc.1 (vbCheck_inBooleanUniverse hB k),
        hB.meet_comm hB.one_mem hBitB, hB.meet_one hBitB]
      exact hB.order_refl hBitB
    · rw [vbEqVal_vbCheck_of_ne hc.1 hkj,
        hB.meet_comm hB.zero_mem (hc.mem_carrier (cohenBitCond_mem_cohenPoset hn hj)),
        hB.meet_zero (hc.mem_carrier (cohenBitCond_mem_cohenPoset hn hj))]
      exact hB.zero_le hBitB
  · have hStep := hJoin.2.1 (vbCheck o k) (mem_domain_cohenRealName_iff.mpr ⟨k, hk, rfl⟩)
    dsimp only at hStep
    rw [cohenRealName_apply hc hn hk, vbEqVal_refl hc.1 (vbCheck_inBooleanUniverse hB k),
      hB.meet_comm hB.one_mem hBitB, hB.meet_one hBitB] at hStep
    exact hStep

/-- Domain `{ȧ_n | n ∈ ω}` of the canonical name `Ȧ` for the set of Cohen reals. -/
noncomputable def cohenRealsDom (e o : V) : V :=
  repl (cohenRealName e o) (by let := cohenRealName.definable e o; definability) (ω : V)

theorem mem_cohenRealsDom_iff {e o x : V} :
    x ∈ cohenRealsDom e o ↔ ∃ n ∈ (ω : V), x = cohenRealName e o n :=
  repl_spec (by let := cohenRealName.definable e o; definability)

/-- Canonical `V^B`-name `Ȧ = vbConstOne o {ȧ_n | n ∈ ω}` for the set of Cohen reals. -/
noncomputable def cohenRealsSetName (e o : V) : V :=
  vbConstOne o (cohenRealsDom e o)

theorem domain_cohenRealsSetName (e o : V) :
    domain (cohenRealsSetName e o) = cohenRealsDom e o :=
  domain_vbConstOne

theorem cohenRealsSetName_inBooleanUniverse {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o) :
    InBooleanUniverse B (cohenRealsSetName e o) := by
  apply vbConstOne_inBooleanUniverse hc.1.1
  intro t ht
  obtain ⟨n, hn, rfl⟩ := mem_cohenRealsDom_iff.mp ht
  exact cohenRealName_inBooleanUniverse hc hn

theorem vbMemVal_cohenRealName_cohenRealsSetName {e B J M C z o n : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) :
    vbMemVal B J M C z (cohenRealName e o n) (cohenRealsSetName e o) = o :=
  vbMemVal_vbConstOne_eq_one_of_mem hc.1 (fun t ht ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_cohenRealsDom_iff.mp ht
    exact cohenRealName_inBooleanUniverse hc hk)
    (mem_cohenRealsDom_iff.mpr ⟨n, hn, rfl⟩)

/-- Helper: every element of `(2 : V)` is either `0` or `1`. -/
private theorem mem_two_iff_zero_or_one {v : V} (hv : v ∈ (2 : V)) : v = (0 : V) ∨ v = (1 : V) := by
  rw [show (2 : V) = succ (1 : V) from rfl, mem_succ_iff] at hv
  rcases hv with rfl | h1
  · exact Or.inr rfl
  · rw [show (1 : V) = succ (0 : V) from rfl, mem_succ_iff] at h1
    rcases h1 with rfl | h0
    · exact Or.inl rfl
    · exact (not_mem_empty h0).elim

/-- **Pairwise distinctness of Cohen reals in `V^B`**: for distinct `n, m ∈ ω`,
`‖ȧ_n = ȧ_m‖^{V^B} = z`. -/
theorem vbEqVal_cohenRealName_eq_zero_of_ne {e B J M C z o n m : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hNe : n ≠ m) :
    vbEqVal B J M C z (cohenRealName e o n) (cohenRealName e o m) = z := by
  have hB := hc.1.1
  have hAn := cohenRealName_inBooleanUniverse hc hn
  have hAm := cohenRealName_inBooleanUniverse hc hm
  by_contra hEqNe
  obtain ⟨p, hpP, hpLe⟩ := hc.exists_poset_le (vbEqVal_mem hc.1 hAn hAm) hEqNe
  obtain ⟨q, hqDiff, hqp⟩ := (cohenDiffDense_isDense hn hm hNe).2 p hpP
  obtain ⟨hqP, k, hkω, hDomN, hDomM, hValNe⟩ := mem_cohenDiffDense_iff.mp hqDiff
  have hqFun := (mem_cohenPoset_iff.mp hqP).1
  have hqRan := (mem_cohenPoset_iff.mp hqP).2.2.2
  have hqLeEq : ⟨e ‘ q, vbEqVal B J M C z (cohenRealName e o n) (cohenRealName e o m)⟩ₖ ∈
      booleanOrder B M C z :=
    hB.order_trans (hc.mem_carrier hqP) (hc.mem_carrier hpP) (vbEqVal_mem hc.1 hAn hAm)
      (hc.2.2.1 q hqP p hpP hqp) hpLe
  have hContrad (a b : V) (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V))
      (hLeAB : ⟨e ‘ q, vbEqVal B J M C z (cohenRealName e o a) (cohenRealName e o b)⟩ₖ ∈
        booleanOrder B M C z)
      (hDomA : ⟨a, k⟩ₖ ∈ domain q) (hDomB : ⟨b, k⟩ₖ ∈ domain q)
      (hA1 : q ‘ ⟨a, k⟩ₖ = (1 : V)) (hB0 : q ‘ ⟨b, k⟩ₖ = (0 : V)) : False := by
    have hPairA : ⟨⟨a, k⟩ₖ, (1 : V)⟩ₖ ∈ q := by
      obtain ⟨v, _, hkv⟩ := exists_of_mem_function hqFun.mem_function ⟨a, k⟩ₖ hDomA
      rwa [← hA1, value_eq_of_kpair_mem hqFun.mem_function hkv]
    have hPairB : ⟨⟨b, k⟩ₖ, (0 : V)⟩ₖ ∈ q := by
      obtain ⟨v, _, hkv⟩ := exists_of_mem_function hqFun.mem_function ⟨b, k⟩ₖ hDomB
      rwa [← hB0, value_eq_of_kpair_mem hqFun.mem_function hkv]
    have hBitA := cohenBitCond_mem_cohenPoset ha hkω
    have hBitB := cohenBitCond_mem_cohenPoset hb hkω
    have hqLeA : ⟨e ‘ q, vbMemVal B J M C z (vbCheck o k) (cohenRealName e o a)⟩ₖ ∈
        booleanOrder B M C z := by
      rw [vbMemVal_check_cohenRealName hc ha hkω]
      exact hc.2.2.1 q hqP (cohenBitCond a k) hBitA
        (kpair_mem_cohenOrder_iff.mpr ⟨hqP, hBitA, cohenBitCond_subset_iff.mpr hPairA⟩)
    have hqLeB : ⟨e ‘ q, e ‘ (cohenBitCond b k)⟩ₖ ∈ booleanOrder B M C z := by
      rw [← vbMemVal_check_cohenRealName hc hb hkω]
      have hAa := cohenRealName_inBooleanUniverse hc ha
      have hAb := cohenRealName_inBooleanUniverse hc hb
      have hkVB := vbCheck_inBooleanUniverse hB k
      exact hB.order_trans (hc.mem_carrier hqP)
        (hB.meet_mem (vbMemVal_mem hc.1 hkVB hAa) (vbEqVal_mem hc.1 hAa hAb))
        (vbMemVal_mem hc.1 hkVB hAb)
        (hB.le_meet (vbMemVal_mem hc.1 hkVB hAa) (vbEqVal_mem hc.1 hAa hAb)
          (hc.mem_carrier hqP) hqLeA hLeAB)
        (vbMemVal_congr_right hc.1 hAa hkVB hAb)
    have hMeetEq : M ‘ ⟨e ‘ q, e ‘ (cohenBitCond b k)⟩ₖ = e ‘ q :=
      (hB.order_iff_meet_eq (hc.mem_carrier hqP) (hc.mem_carrier hBitB)).mp hqLeB
    have hComp : IsCompatibleIn (cohenPoset (ω : V)) (cohenOrder (ω : V)) q (cohenBitCond b k) :=
      (hc.2.2.2.1 q hqP (cohenBitCond b k) hBitB).mpr (hMeetEq.symm ▸ hc.ne_zero hqP)
    obtain ⟨r, hrP, hrq, hrBit⟩ := hComp
    have hrFun := (mem_cohenPoset_iff.mp hrP).1
    have h0InR : ⟨⟨b, k⟩ₖ, (0 : V)⟩ₖ ∈ r := (kpair_mem_cohenOrder_iff.mp hrq).2.2 _ hPairB
    have h1InR : ⟨⟨b, k⟩ₖ, (1 : V)⟩ₖ ∈ r :=
      (kpair_mem_cohenOrder_iff.mp hrBit).2.2 _ (mem_singleton_iff.mpr rfl)
    exact zero_ne_one (IsFunction.unique (hf := hrFun) h0InR h1InR)
  have hvN : q ‘ ⟨n, k⟩ₖ ∈ (2 : V) := hqRan _ (value_mem_range hqFun.mem_function hDomN)
  have hvM : q ‘ ⟨m, k⟩ₖ ∈ (2 : V) := hqRan _ (value_mem_range hqFun.mem_function hDomM)
  rcases mem_two_iff_zero_or_one hvN with hN0 | hN1 <;>
    rcases mem_two_iff_zero_or_one hvM with hM0 | hM1
  · exact hValNe (hN0.trans hM0.symm)
  · have hqLeSymm : ⟨e ‘ q, vbEqVal B J M C z (cohenRealName e o m) (cohenRealName e o n)⟩ₖ ∈
        booleanOrder B M C z := by
      rwa [vbEqVal_symm hc.1 hAm hAn]
    exact hContrad m n hm hn hqLeSymm hDomM hDomN hM1 hN0
  · exact hContrad n m hn hm hqLeEq hDomN hDomM hN1 hM0
  · exact hValNe (hN1.trans hM1.symm)

/-- Every condition `p ∈ cohenPoset ω` forces `ȧ_n ≠ ȧ_m` for distinct `n, m ∈ ω`. -/
theorem forces_cohenRealName_ne {e B J M C z o p n m : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hp : p ∈ cohenPoset (ω : V)) (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hNe : n ≠ m) :
    Forces e (cohenPoset (ω : V)) B J M C z o p
      ![cohenRealName e o n, cohenRealName e o m] Empty.elim
      (“x y. x ≠ y” : Semisentence ℒₛₑₜ 2) := by
  apply forces_of_vbFormulaVal_eq_one hc hp
  change C ‘ (vbEqVal B J M C z (cohenRealName e o n) (cohenRealName e o m)) = o
  rw [vbEqVal_cohenRealName_eq_zero_of_ne hc hn hm hNe, hc.1.1.compl_zero]

/-- Helper: if `⟦ψ(t, e)⟧^{V^B} = o` for every `t ∈ D`, then `‖a ∈ vbConstOne o D‖ ≤_B ⟦ψ(a, e)⟧`
for all `a ∈ V^B`. -/
theorem vbMemVal_vbConstOne_le_of_domain {B J M C z o D : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t)
    {n : ℕ} {e : Fin n → V} (he : ∀ i, InBooleanUniverse B (e i))
    (ψ : Semisentence ℒₛₑₜ (n + 1))
    (hAll : ∀ t ∈ D, vbFormulaVal B J M C z o (t :> e) Empty.elim ψ = o)
    {a : V} (ha : InBooleanUniverse B a) :
    ⟨vbMemVal B J M C z a (vbConstOne o D),
      vbFormulaVal B J M C z o (a :> e) Empty.elim ψ⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hComp.1
  have hJoin := vbMemVal_vbConstOne_isFamilyJoin hComp hD ha
  have hψaB := vbFormulaVal_mem hComp (e := a :> e) (ε := Empty.elim)
    (fun i ↦ Fin.cases ha he i) (fun x ↦ Empty.elim x) ψ
  apply hJoin.2.2 _ hψaB
  intro t ht
  have htV := hD t ht
  have hCongr := vbFormulaVal_congr_head hComp he (ε := Empty.elim) (fun x ↦ Empty.elim x) htV ha ψ
  rw [hAll t ht, hB.meet_one (vbEqVal_mem hComp htV ha), vbEqVal_symm hComp htV ha] at hCongr
  exact hCongr

/-- Helper: if `p ⊩ ȧ ∈ vbConstOne o D`, then some extension `q ≤_P p` forces `ȧ = t` for some
`t ∈ D`. -/
theorem forces_mem_vbConstOne_exists_le_eq {e P R B J M C z o D p a : V}
    (hPO : IsPartialOrderOn R P) (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hD : ∀ t ∈ D, InBooleanUniverse B t)
    (hp : p ∈ P) (ha : InBooleanUniverse B a)
    (hMem : ⟨e ‘ p, vbMemVal B J M C z a (vbConstOne o D)⟩ₖ ∈ booleanOrder B M C z) :
    ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧ ∃ t ∈ D, ⟨e ‘ q, vbEqVal B J M C z a t⟩ₖ ∈ booleanOrder B M C z := by
  have hJoinFam := vbMemVal_vbConstOne_isFamilyJoin hc.1 hD ha
  have hJoinClass : IsBooleanClassJoin B M C z (fun t ↦ t ∈ D) (fun t ↦ vbEqVal B J M C z a t)
      (vbMemVal B J M C z a (vbConstOne o D)) :=
    ⟨hJoinFam.1, hJoinFam.2.1, hJoinFam.2.2⟩
  exact ((hc.le_classJoin_iff_dense_below hPO hp
    (fun t ht ↦ vbEqVal_mem hc.1 ha (hD t ht)) hJoinClass).mp hMem) p hp (hPO.2.1 p hp)

/-- Every Cohen real name `ȧ_n` is a subset of `ω` in `V^B`:
`⟦cohenRealSubsetOmegaForm(ȧ_n)⟧ = o`. -/
theorem vb_cohenRealName_subset_omega {e B J M C z o n : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hn : n ∈ (ω : V)) :
    vbFormulaVal B J M C z o ![cohenRealName e o n] Empty.elim cohenRealSubsetOmegaForm = o := by
  have hB := hc.1.1
  have hAn := cohenRealName_inBooleanUniverse hc hn
  have he1 : ∀ i : Fin 1, InBooleanUniverse B ((![cohenRealName e o n] : Fin 1 → V) i) :=
    fun i ↦ by fin_cases i; exact hAn
  unfold cohenRealSubsetOmegaForm
  rw [vbFormulaVal_all_eq_one_iff hc.1 he1 (fun x ↦ Empty.elim x)]
  intro w hw
  have he2 : ∀ i : Fin 2, InBooleanUniverse B ((w :> ![cohenRealName e o n]) i) :=
    fun i ↦ Fin.cases hw he1 i
  rw [vbFormulaVal_imp_eq_one_iff hc.1 he2 (fun x ↦ Empty.elim x)]
  have hRhs : vbFormulaVal B J M C z o (w :> ![cohenRealName e o n]) Empty.elim
      (boundedNatural ⇜ ![#0]) =
      vbFormulaVal B J M C z o ![w] Empty.elim boundedNatural := by
    rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i; rfl
  change ⟨vbMemVal B J M C z w (cohenRealName e o n),
    vbFormulaVal B J M C z o (w :> ![cohenRealName e o n]) Empty.elim
      (boundedNatural ⇜ ![#0])⟩ₖ ∈ booleanOrder B M C z
  rw [hRhs]
  have hJoin := vbMemVal_isFamilyJoin hc.1 hw hAn
  have hNatW := vbFormulaVal_mem hc.1 (e := ![w]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i; exact hw) (fun x ↦ Empty.elim x) boundedNatural
  apply hJoin.2.2 _ hNatW
  intro t ht
  obtain ⟨k, hkω, rfl⟩ := mem_domain_cohenRealName_iff.mp ht
  have hkVB := vbCheck_inBooleanUniverse hB k
  have hNatK : vbFormulaVal B J M C z o ![vbCheck o k] Empty.elim boundedNatural = o := by
    have hEq := (boundedNatural_membershipBounded.eval_iff_vbFormulaVal_check_eq_one
      hc.1 ![k] Empty.elim).mp ((eval_boundedNatural_iff ![k]).mpr hkω)
    have hVec : (vbCheck o ∘ ![k]) = ![vbCheck o k] := by funext i; fin_cases i; rfl
    have hE : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := funext fun x ↦ Empty.elim x
    rwa [hVec, hE] at hEq
  have hCongr := vbFormulaVal_congr_head hc.1 (e := ![]) (ε := Empty.elim)
    (fun i ↦ Fin.elim0 i) (fun x ↦ Empty.elim x) hkVB hw boundedNatural
  have hVecK : (vbCheck o k :> (![] : Fin 0 → V)) = ![vbCheck o k] := by
    funext i; fin_cases i; rfl
  have hVecW : (w :> (![] : Fin 0 → V)) = ![w] := by
    funext i; fin_cases i; rfl
  rw [hVecK, hVecW, hNatK, hB.meet_one (vbEqVal_mem hc.1 hkVB hw),
    vbEqVal_symm hc.1 hkVB hw] at hCongr
  exact hB.order_trans
    (hB.meet_mem (vbEqVal_mem hc.1 hw hkVB) (vbVal_mem_carrier hAn ht))
    (vbEqVal_mem hc.1 hw hkVB) hNatW
    (hB.meet_le_left (vbEqVal_mem hc.1 hw hkVB) (vbVal_mem_carrier hAn ht)) hCongr

/-- **`Ȧ ⊆ ℘ ω` in `V^B`**: `⟦cohenRealsSubsetPowerOmegaForm(Ȧ)⟧^{V^B} = o`. -/
theorem vb_cohenRealsSet_subset_power_omega {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o) :
    vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
      cohenRealsSubsetPowerOmegaForm = o := by
  have hA := cohenRealsSetName_inBooleanUniverse hc
  have he1 : ∀ i : Fin 1, InBooleanUniverse B ((![cohenRealsSetName e o] : Fin 1 → V) i) :=
    fun i ↦ by fin_cases i; exact hA
  unfold cohenRealsSubsetPowerOmegaForm
  rw [vbFormulaVal_all_eq_one_iff hc.1 he1 (fun x ↦ Empty.elim x)]
  intro a ha
  have he2 : ∀ i : Fin 2, InBooleanUniverse B ((a :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases ha he1 i
  rw [vbFormulaVal_imp_eq_one_iff hc.1 he2 (fun x ↦ Empty.elim x)]
  apply vbMemVal_vbConstOne_le_of_domain hc.1 (fun t ht ↦ by
    obtain ⟨n, hn, rfl⟩ := mem_cohenRealsDom_iff.mp ht
    exact cohenRealName_inBooleanUniverse hc hn) he1
    (cohenRealSubsetOmegaForm ⇜ ![#0]) _ ha
  intro t ht
  obtain ⟨n, hn, rfl⟩ := mem_cohenRealsDom_iff.mp ht
  rw [vbFormulaVal_substs]
  have hVec : (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 2).val (M := V)
      (cohenRealName e o n :> ![cohenRealsSetName e o]) Empty.elim) =
      ![cohenRealName e o n] := by funext i; fin_cases i; rfl
  rw [hVec]
  exact vb_cohenRealName_subset_omega hc hn

end CohenRealNames

/-! ### Part 2: Coordinate-Swap Transpositions on `cohenPoset ω` and Their Lifts to `V^B` -/

section CoordinateSwaps
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Transposition swapping `n` and `m` and fixing all other sets. -/
noncomputable def omegaSwap (n m x : V) : V := by
  classical
  exact if x = n then m else if x = m then n else x

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem omegaSwap_left (n m : V) : omegaSwap n m n = m := by
  classical simp [omegaSwap]

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem omegaSwap_right (n m : V) : omegaSwap n m m = n := by
  classical
  unfold omegaSwap
  by_cases h : m = n <;> simp [h]

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem omegaSwap_other {n m x : V} (h1 : x ≠ n) (h2 : x ≠ m) : omegaSwap n m x = x := by
  classical simp [omegaSwap, h1, h2]

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem omegaSwap_involutive (n m x : V) : omegaSwap n m (omegaSwap n m x) = x := by
  classical
  by_cases h1 : x = n
  · subst h1; rw [omegaSwap_left, omegaSwap_right]
  · by_cases h2 : x = m
    · subst h2; rw [omegaSwap_right, omegaSwap_left]
    · rw [omegaSwap_other h1 h2, omegaSwap_other h1 h2]

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem omegaSwap_injective {n m x y : V} (h : omegaSwap n m x = omegaSwap n m y) : x = y := by
  rw [← omegaSwap_involutive n m x, h, omegaSwap_involutive]

theorem omegaSwap_mem_omega {n m x : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hx : x ∈ (ω : V)) :
    omegaSwap n m x ∈ (ω : V) := by
  classical
  unfold omegaSwap
  split_ifs <;> assumption

instance omegaSwap.definable (n m : V) : ℒₛₑₜ-function₁[V] (omegaSwap n m) := by
  have hd : ℒₛₑₜ-relation[V] (fun y x : V ↦
      (x = n ∧ y = m) ∨ (x ≠ n ∧ x = m ∧ y = n) ∨ (x ≠ n ∧ x ≠ m ∧ y = x)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = omegaSwap n m (v 1) ↔ _
  classical
  by_cases h1 : v 1 = n
  · simp [omegaSwap, h1]
  · by_cases h2 : v 1 = m
    · rw [h2] at h1 ⊢
      simp [omegaSwap, h1]
    · simp [omegaSwap, h1, h2]

/-- Action of the transposition `omegaSwap n m` on conditions `p ∈ cohenPoset ω`:
swaps the first coordinate `i` of every domain entry `⟨i, k⟩ₖ`. -/
noncomputable def cohenSwapCond (n m p : V) : V :=
  sep (((ω : V) ×ˢ (ω : V)) ×ˢ (2 : V))
    (fun w ↦ ∃ i ∈ (ω : V), ∃ k ∈ (ω : V), ∃ v ∈ (2 : V),
      ⟨⟨i, k⟩ₖ, v⟩ₖ ∈ p ∧ w = ⟨⟨omegaSwap n m i, k⟩ₖ, v⟩ₖ)
    (by let := omegaSwap.definable n m; definability)

@[simp] theorem mem_cohenSwapCond_iff_raw {n m p w : V} :
    w ∈ cohenSwapCond n m p ↔
      w ∈ (((ω : V) ×ˢ (ω : V)) ×ˢ (2 : V)) ∧
      ∃ i ∈ (ω : V), ∃ k ∈ (ω : V), ∃ v ∈ (2 : V),
        ⟨⟨i, k⟩ₖ, v⟩ₖ ∈ p ∧ w = ⟨⟨omegaSwap n m i, k⟩ₖ, v⟩ₖ :=
  mem_sep_iff

instance cohenSwapCond.definable (n m : V) : ℒₛₑₜ-function₁[V] (cohenSwapCond n m) := by
  let := omegaSwap.definable n m
  have hd : ℒₛₑₜ-relation[V] (fun q p : V ↦
      ∀ w : V, w ∈ q ↔
        w ∈ (((ω : V) ×ˢ (ω : V)) ×ˢ (2 : V)) ∧
        ∃ i ∈ (ω : V), ∃ k ∈ (ω : V), ∃ v ∈ (2 : V),
          ⟨⟨i, k⟩ₖ, v⟩ₖ ∈ p ∧ w = ⟨⟨omegaSwap n m i, k⟩ₖ, v⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cohenSwapCond n m (v 1) ↔ _
  simp only [mem_ext_iff, mem_cohenSwapCond_iff_raw]

theorem kpair_mem_cohenSwapCond_iff {n m p i k v : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hp : p ∈ cohenPoset (ω : V)) :
    ⟨⟨i, k⟩ₖ, v⟩ₖ ∈ cohenSwapCond n m p ↔ ⟨⟨omegaSwap n m i, k⟩ₖ, v⟩ₖ ∈ p := by
  obtain ⟨hpFun, _, hpDom, hpRan⟩ := mem_cohenPoset_iff.mp hp
  rw [mem_cohenSwapCond_iff_raw]
  constructor
  · rintro ⟨_, i', _, k', _, v', _, hIn, hEq⟩
    obtain ⟨h1, rfl⟩ := kpair_inj hEq
    obtain ⟨rfl, rfl⟩ := kpair_inj h1
    rwa [omegaSwap_involutive]
  · intro hIn
    have hDom := hpDom _ (mem_domain_of_kpair_mem hIn)
    have hv2 : v ∈ (2 : V) := hpRan _ (mem_range_of_kpair_mem hIn)
    obtain ⟨hi', hk⟩ := kpair_mem_iff.mp hDom
    have hi : i ∈ (ω : V) := by
      have := omegaSwap_mem_omega hn hm hi'
      rwa [omegaSwap_involutive] at this
    refine ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi, hk⟩, hv2⟩,
      omegaSwap n m i, hi', k, hk, v, hv2, hIn, ?_⟩
    rw [omegaSwap_involutive]

theorem cohenSwapCond_subset_prod (n m p : V) :
    cohenSwapCond n m p ⊆ (((ω : V) ×ˢ (ω : V)) ×ˢ (2 : V)) :=
  sep_subset

theorem cohenSwapCond_mono {n m p q : V} (hpq : p ⊆ q) :
    cohenSwapCond n m p ⊆ cohenSwapCond n m q := by
  intro w hw
  obtain ⟨hwProd, i, hi, k, hk, v, hv, hIn, rfl⟩ := mem_cohenSwapCond_iff_raw.mp hw
  exact mem_cohenSwapCond_iff_raw.mpr ⟨hwProd, i, hi, k, hk, v, hv, hpq _ hIn, rfl⟩

theorem cohenSwapCond_mem_cohenPoset {n m p : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hp : p ∈ cohenPoset (ω : V)) :
    cohenSwapCond n m p ∈ cohenPoset (ω : V) := by
  obtain ⟨hpFun, hpFin, hpDom, hpRan⟩ := mem_cohenPoset_iff.mp hp
  have hDomEq : ∀ x : V, x ∈ domain (cohenSwapCond n m p) ↔
      ∃ i ∈ (ω : V), ∃ k ∈ (ω : V), ⟨i, k⟩ₖ ∈ domain p ∧ x = ⟨omegaSwap n m i, k⟩ₖ := by
    intro x
    rw [mem_domain_iff]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨_, i, hi, k, hk, v', _, hIn, hEq⟩ := mem_cohenSwapCond_iff_raw.mp hv
      obtain ⟨rfl, rfl⟩ := kpair_inj hEq
      exact ⟨i, hi, k, hk, mem_domain_of_kpair_mem hIn, rfl⟩
    · rintro ⟨i, hi, k, hk, hDomIK, rfl⟩
      obtain ⟨v, hIn⟩ := mem_domain_iff.mp hDomIK
      have hv2 : v ∈ (2 : V) := hpRan _ (mem_range_of_kpair_mem hIn)
      exact ⟨v, mem_cohenSwapCond_iff_raw.mpr
        ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨omegaSwap_mem_omega hn hm hi, hk⟩, hv2⟩,
         i, hi, k, hk, v, hv2, hIn, rfl⟩⟩
  have hFun : IsFunction (cohenSwapCond n m p) := by
    refine ⟨domain (cohenSwapCond n m p), (2 : V), mem_function.intro ?_ ?_⟩
    · intro w hw
      obtain ⟨hwProd, _, _, _, _, _, _, _, _⟩ := mem_cohenSwapCond_iff_raw.mp hw
      obtain ⟨x, _, v, hv2, rfl⟩ := mem_prod_iff.mp hwProd
      exact kpair_mem_iff.mpr ⟨mem_domain_of_kpair_mem hw, hv2⟩
    · intro x hx
      obtain ⟨v, hxv⟩ := mem_domain_iff.mp hx
      refine ExistsUnique.intro v hxv ?_
      intro v' hxv'
      obtain ⟨_, i, _, k, _, _, _, hIn1, hEq1⟩ := mem_cohenSwapCond_iff_raw.mp hxv
      obtain ⟨_, i', _, k', _, _, _, hIn2, hEq2⟩ := mem_cohenSwapCond_iff_raw.mp hxv'
      obtain ⟨hx1, hv1⟩ := kpair_inj hEq1
      obtain ⟨hx2, hv2⟩ := kpair_inj hEq2
      obtain ⟨hiEq, hkEq⟩ := kpair_inj (hx1.symm.trans hx2)
      have hII' : i = i' := omegaSwap_injective hiEq
      subst hII' hkEq hv1 hv2
      exact IsFunction.unique (hf := hpFun) hIn2 hIn1
  let := omegaSwap.definable n m
  obtain ⟨f, hfFun, hfGraph⟩ := graph_exists_mem_function_of_definableFunction
    (domain p) ((ω : V) ×ˢ (ω : V))
    (fun t ↦ ⟨omegaSwap n m (kpair.π₁ t), kpair.π₂ t⟩ₖ) (by definability) (fun t ht ↦ by
      obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp (hpDom t ht)
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
      exact kpair_mem_iff.mpr ⟨omegaSwap_mem_omega hn hm hi, hk⟩)
  have hDomImg : domain (cohenSwapCond n m p) = image f (domain p) := by
    ext x
    rw [hDomEq, mem_image_iff]
    constructor
    · rintro ⟨i, hi, k, hk, hDomIK, rfl⟩
      refine ⟨⟨i, k⟩ₖ, hDomIK, (hfGraph ⟨i, k⟩ₖ hDomIK _).mpr ?_⟩
      simp only [kpair.π₁_kpair, kpair.π₂_kpair]
    · rintro ⟨t, ht, htx⟩
      obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp (hpDom t ht)
      have hEq : x = ⟨omegaSwap n m i, k⟩ₖ := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (hfGraph ⟨i, k⟩ₖ ht x).mp htx
      exact ⟨i, hi, k, hk, ht, hEq⟩
  have hFin : IsFinite (domain (cohenSwapCond n m p)) := by
    rw [hDomImg]
    exact IsFinite.image_of_mem_function hpFin hfFun (subset_refl _)
  exact mem_cohenPoset_iff.mpr ⟨hFun, hFin,
    domain_subset_of_subset_prod (cohenSwapCond_subset_prod n m p),
    range_subset_of_subset_prod (cohenSwapCond_subset_prod n m p)⟩

theorem cohenSwapCond_involutive {n m p : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hp : p ∈ cohenPoset (ω : V)) :
    cohenSwapCond n m (cohenSwapCond n m p) = p := by
  obtain ⟨hpFun, _, hpDom, hpRan⟩ := mem_cohenPoset_iff.mp hp
  ext w
  constructor
  · intro hw
    obtain ⟨_, i, hi, k, hk, v, hv, hIn1, rfl⟩ := mem_cohenSwapCond_iff_raw.mp hw
    obtain ⟨_, i', _, k', _, v', _, hIn2, hEq⟩ := mem_cohenSwapCond_iff_raw.mp hIn1
    obtain ⟨h1, rfl⟩ := kpair_inj hEq
    obtain ⟨rfl, rfl⟩ := kpair_inj h1
    rwa [omegaSwap_involutive]
  · intro hw
    obtain ⟨t, ht, v, hv, rfl⟩ :=
      mem_prod_iff.mp ((mem_function_iff.mp hpFun.mem_function).1 w hw)
    obtain ⟨i, hi, k, hk, rfl⟩ := mem_prod_iff.mp (hpDom t ht)
    have hv2 : v ∈ (2 : V) := hpRan v hv
    have hMid : ⟨⟨omegaSwap n m i, k⟩ₖ, v⟩ₖ ∈ cohenSwapCond n m p :=
      mem_cohenSwapCond_iff_raw.mpr
        ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨omegaSwap_mem_omega hn hm hi, hk⟩, hv2⟩,
         i, hi, k, hk, v, hv2, hw, rfl⟩
    refine mem_cohenSwapCond_iff_raw.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hi, hk⟩, hv2⟩,
       omegaSwap n m i, omegaSwap_mem_omega hn hm hi, k, hk, v, hv2, hMid, ?_⟩
    rw [omegaSwap_involutive]

theorem cohenSwapCond_bitCond {n m i k : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hi : i ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    cohenSwapCond n m (cohenBitCond i k) = cohenBitCond (omegaSwap n m i) k := by
  ext w
  simp only [cohenBitCond, mem_cohenSwapCond_iff_raw, mem_singleton_iff]
  constructor
  · rintro ⟨_, i', _, k', _, v', _, hEq1, rfl⟩
    obtain ⟨h1, rfl⟩ := kpair_inj hEq1
    obtain ⟨rfl, rfl⟩ := kpair_inj h1
    rfl
  · rintro rfl
    exact ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨omegaSwap_mem_omega hn hm hi, hk⟩, one_mem_two⟩,
      i, hi, k, hk, (1 : V), one_mem_two, rfl, rfl⟩

/-- Internal poset automorphism `cohenSwapPosetAuto n m` of `(cohenPoset ω, cohenOrder ω)` induced
by swapping coordinates `n` and `m` in `ω`. -/
noncomputable def cohenSwapPosetAuto (n m : V) : V :=
  {w ∈ cohenPoset (ω : V) ×ˢ cohenPoset (ω : V) ;
    ∃ p ∈ cohenPoset (ω : V), w = ⟨p, cohenSwapCond n m p⟩ₖ}

theorem cohenSwapPosetAuto_mem_function {n m : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) :
    cohenSwapPosetAuto n m ∈ cohenPoset (ω : V) ^ cohenPoset (ω : V) := by
  apply mem_function.intro sep_subset
  intro p hp
  refine ExistsUnique.intro (cohenSwapCond n m p)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, cohenSwapCond_mem_cohenPoset hn hm hp⟩, p, hp, rfl⟩) ?_
  intro q hq
  obtain ⟨_, p', _, hEq⟩ := mem_sep_iff.mp hq
  obtain ⟨rfl, rfl⟩ := kpair_inj hEq
  rfl

theorem cohenSwapPosetAuto_apply {n m p : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hp : p ∈ cohenPoset (ω : V)) :
    (cohenSwapPosetAuto n m) ‘ p = cohenSwapCond n m p :=
  value_eq_of_kpair_mem (cohenSwapPosetAuto_mem_function hn hm)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hp, cohenSwapCond_mem_cohenPoset hn hm hp⟩, p, hp, rfl⟩)

/-- `cohenSwapPosetAuto n m` is an order-automorphism of `(cohenPoset ω, cohenOrder ω)`. -/
theorem cohenSwapPosetAuto_isPosetAutomorphism {n m : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) :
    IsPosetAutomorphism (cohenSwapPosetAuto n m) (cohenPoset (ω : V)) (cohenOrder (ω : V)) := by
  have hFun := cohenSwapPosetAuto_mem_function hn hm
  refine ⟨hFun, ?_, ?_, ?_⟩
  · intro p₁ p₂ q h₁ h₂
    have hp₁ := (mem_of_mem_functions hFun h₁).1
    have hp₂ := (mem_of_mem_functions hFun h₂).1
    have hEq : cohenSwapCond n m p₁ = cohenSwapCond n m p₂ := by
      rw [← cohenSwapPosetAuto_apply hn hm hp₁, ← cohenSwapPosetAuto_apply hn hm hp₂,
        value_eq_of_kpair_mem hFun h₁, value_eq_of_kpair_mem hFun h₂]
    rw [← cohenSwapCond_involutive hn hm hp₁, hEq, cohenSwapCond_involutive hn hm hp₂]
  · ext q
    constructor
    · intro hq
      exact range_subset_of_mem_function hFun q hq
    · intro hq
      have hSq := cohenSwapCond_mem_cohenPoset hn hm hq
      have hVal := cohenSwapPosetAuto_apply hn hm hSq
      rw [cohenSwapCond_involutive hn hm hq] at hVal
      rw [← hVal]
      exact value_mem_range hFun hSq
  · intro p hp q hq
    rw [cohenSwapPosetAuto_apply hn hm hp, cohenSwapPosetAuto_apply hn hm hq,
      kpair_mem_cohenOrder_iff, kpair_mem_cohenOrder_iff]
    simp only [hp, hq, cohenSwapCond_mem_cohenPoset hn hm hp,
      cohenSwapCond_mem_cohenPoset hn hm hq, true_and]
    constructor
    · exact cohenSwapCond_mono
    · intro hSub
      have hMono := cohenSwapCond_mono (n := n) (m := m) hSub
      rwa [cohenSwapCond_involutive hn hm hq, cohenSwapCond_involutive hn hm hp] at hMono

/-- **Compatibility with coordinate swap**: if `m ∈ ω` does not appear as the first coordinate of
any entry in `domain p`, then `p ∪ cohenSwapCond n m p ∈ cohenPoset ω` is a common lower bound of
`p` and `cohenSwapCond n m p`. -/
theorem cohenSwapCond_union_mem_cohenPoset {n m p : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hp : p ∈ cohenPoset (ω : V))
    (hFresh : ∀ j ∈ (ω : V), ⟨m, j⟩ₖ ∉ domain p) :
    p ∪ cohenSwapCond n m p ∈ cohenPoset (ω : V) := by
  have hSp := cohenSwapCond_mem_cohenPoset hn hm hp
  have hpFun := (mem_cohenPoset_iff.mp hp).1
  have hpDom := (mem_cohenPoset_iff.mp hp).2.2.1
  have hSpFun := (mem_cohenPoset_iff.mp hSp).1
  apply union_mem_finitePartialFunctions hp hSp
  apply isFunction_union_of_restrict_eq hpFun hSpFun
  ext w
  constructor
  · intro hw
    obtain ⟨hwp, t, htInter, v, rfl⟩ := mem_restrict_iff.mp hw
    obtain ⟨htP, htSp⟩ := mem_inter_iff.mp htInter
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (hpDom t htP)
    have hiNeM : i ≠ m := fun hEq ↦ hFresh j hj (hEq ▸ htP)
    have hSwapInP : ⟨omegaSwap n m i, j⟩ₖ ∈ domain p := by
      obtain ⟨v', hv'⟩ := mem_domain_iff.mp htSp
      exact mem_domain_of_kpair_mem ((kpair_mem_cohenSwapCond_iff hn hm hp).mp hv')
    have hiNeN : i ≠ n := by
      intro hEq
      subst hEq
      rw [omegaSwap_left] at hSwapInP
      exact hFresh j hj hSwapInP
    have hFix : omegaSwap n m i = i := omegaSwap_other hiNeN hiNeM
    refine kpair_mem_restrict_iff.mpr ⟨?_, htInter⟩
    rw [kpair_mem_cohenSwapCond_iff hn hm hp, hFix]
    exact hwp
  · intro hw
    obtain ⟨hwSp, t, htInter, v, rfl⟩ := mem_restrict_iff.mp hw
    obtain ⟨htP, _⟩ := mem_inter_iff.mp htInter
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_prod_iff.mp (hpDom t htP)
    have hiNeM : i ≠ m := fun hEq ↦ hFresh j hj (hEq ▸ htP)
    have hInP := (kpair_mem_cohenSwapCond_iff hn hm hp).mp hwSp
    have hiNeN : i ≠ n := by
      intro hEq
      subst hEq
      rw [omegaSwap_left] at hInP
      exact hFresh j hj (mem_domain_of_kpair_mem hInP)
    have hFix : omegaSwap n m i = i := omegaSwap_other hiNeN hiNeM
    rw [hFix] at hInP
    exact kpair_mem_restrict_iff.mpr ⟨hInP, htInter⟩

/-- Action of a lifted swap automorphism `π` on Cohen real names:
`vbAuto π (cohenRealName e o k) = cohenRealName e o (omegaSwap n m k)`. -/
theorem vbAuto_cohenRealName {e B J M C z o n m π k : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hπ : IsBooleanAutomorphism π B J M C z o)
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V))
    (hComm : ∀ p ∈ cohenPoset (ω : V), π ‘ (e ‘ p) = e ‘ (cohenSwapCond n m p)) :
    vbAuto π (cohenRealName e o k) = cohenRealName e o (omegaSwap n m k) := by
  have hB := hc.1.1
  have hAkVB := cohenRealName_inBooleanUniverse hc hk
  ext p
  rw [mem_vbAuto_iff_of_inVB hπ hAkVB, mem_cohenRealName_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨j, hj, rfl⟩ := mem_domain_cohenRealName_iff.mp ht
    refine ⟨j, hj, ?_⟩
    rw [vbAuto_check hB hπ j, cohenRealName_apply hc hk hj,
      hComm _ (cohenBitCond_mem_cohenPoset hk hj), cohenSwapCond_bitCond hn hm hk hj]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨vbCheck o j, mem_domain_cohenRealName_iff.mpr ⟨j, hj, rfl⟩, ?_⟩
    rw [vbAuto_check hB hπ j, cohenRealName_apply hc hk hj,
      hComm _ (cohenBitCond_mem_cohenPoset hk hj), cohenSwapCond_bitCond hn hm hk hj]

/-- Every lifted swap automorphism fixes `Ȧ` literally:
`vbAuto π (cohenRealsSetName e o) = cohenRealsSetName e o`. -/
theorem vbAuto_cohenRealsSetName {e B J M C z o n m π : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hπ : IsBooleanAutomorphism π B J M C z o)
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hComm : ∀ p ∈ cohenPoset (ω : V), π ‘ (e ‘ p) = e ‘ (cohenSwapCond n m p)) :
    vbAuto π (cohenRealsSetName e o) = cohenRealsSetName e o := by
  apply vbAuto_vbConstOne hc.1.1 hπ (fun t ht ↦ by
    obtain ⟨k, hk, rfl⟩ := mem_cohenRealsDom_iff.mp ht
    exact cohenRealName_inBooleanUniverse hc hk)
  intro u
  rw [mem_cohenRealsDom_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨cohenRealName e o (omegaSwap n m k),
      mem_cohenRealsDom_iff.mpr ⟨omegaSwap n m k, omegaSwap_mem_omega hn hm hk, rfl⟩, ?_⟩
    rw [vbAuto_cohenRealName hc hπ hn hm (omegaSwap_mem_omega hn hm hk) hComm,
      omegaSwap_involutive]
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨k, hk, rfl⟩ := mem_cohenRealsDom_iff.mp ht
    exact ⟨omegaSwap n m k, omegaSwap_mem_omega hn hm hk,
      vbAuto_cohenRealName hc hπ hn hm hk hComm⟩

/-- Domain `{vbKPair o ř ȧ_{h ‘ r} | r ∈ k}` of the canonical name for a finite sequence of
Cohen reals indexed by `h ∈ ω ^ k`. -/
noncomputable def cohenSeqDom (e o k h : V) : V :=
  repl (fun r ↦ vbKPair o (vbCheck o r) (cohenRealName e o (h ‘ r)))
    (by let := vbCheck.definable o; let := cohenRealName.definable e o; definability) k

theorem mem_cohenSeqDom_iff {e o k h x : V} :
    x ∈ cohenSeqDom e o k h ↔ ∃ r ∈ k, x = vbKPair o (vbCheck o r) (cohenRealName e o (h ‘ r)) :=
  repl_spec (by let := vbCheck.definable o; let := cohenRealName.definable e o; definability)

/-- Canonical `V^B`-name for the finite sequence `r ↦ ȧ_{h ‘ r}` (`r ∈ k`). -/
noncomputable def cohenSeqName (e o k h : V) : V :=
  vbConstOne o (cohenSeqDom e o k h)

theorem cohenSeqName_inBooleanUniverse {e B J M C z o k h : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hh : h ∈ (ω : V) ^ k) :
    InBooleanUniverse B (cohenSeqName e o k h) := by
  apply vbConstOne_inBooleanUniverse hc.1.1
  intro t ht
  obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp ht
  have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hh _ (value_mem_range hh hr)
  exact vbKPair_inBooleanUniverse hc.1.1
    (vbCheck_inBooleanUniverse hc.1.1 r) (cohenRealName_inBooleanUniverse hc hhrω)

/-- Whenever `n, m ∉ range h`, the lifted swap automorphism fixes `cohenSeqName e o k h`
literally. -/
theorem vbAuto_cohenSeqName_of_not_mem_range {e B J M C z o n m π k h : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hπ : IsBooleanAutomorphism π B J M C z o)
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hh : h ∈ (ω : V) ^ k) (hnNot : n ∉ range h) (hmNot : m ∉ range h)
    (hComm : ∀ p ∈ cohenPoset (ω : V), π ‘ (e ‘ p) = e ‘ (cohenSwapCond n m p)) :
    vbAuto π (cohenSeqName e o k h) = cohenSeqName e o k h := by
  have hB := hc.1.1
  have hFixElem (r : V) (hr : r ∈ k) :
      vbAuto π (vbKPair o (vbCheck o r) (cohenRealName e o (h ‘ r))) =
        vbKPair o (vbCheck o r) (cohenRealName e o (h ‘ r)) := by
    have hhrRan : h ‘ r ∈ range h := value_mem_range hh hr
    have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hh _ hhrRan
    have hNeN : h ‘ r ≠ n := fun hEq ↦ hnNot (hEq ▸ hhrRan)
    have hNeM : h ‘ r ≠ m := fun hEq ↦ hmNot (hEq ▸ hhrRan)
    rw [vbAuto_vbKPair hB hπ (vbCheck_inBooleanUniverse hB r)
      (cohenRealName_inBooleanUniverse hc hhrω),
      vbAuto_check hB hπ r, vbAuto_cohenRealName hc hπ hn hm hhrω hComm,
      omegaSwap_other hNeN hNeM]
  apply vbAuto_vbConstOne hB hπ (fun t ht ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp ht
    have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hh _ (value_mem_range hh hr)
    exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB r)
      (cohenRealName_inBooleanUniverse hc hhrω))
  intro u
  rw [mem_cohenSeqDom_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, mem_cohenSeqDom_iff.mpr ⟨r, hr, rfl⟩, (hFixElem r hr).symm⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp ht
    exact ⟨r, hr, hFixElem r hr⟩

end CoordinateSwaps

/-! ### Part 3: Kuratowski Pair Valuation, Finite-Sequence Pinning, and Infiniteness of `Ȧ` -/

section SequencePinningAndInfiniteness
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem models_allClosure_imp_iff_eval_sym {M : Type*} [SetStructure M] [Nonempty M]
    {k : ℕ} (φ ψ : Semisentence ℒₛₑₜ k) :
    M↓[ℒₛₑₜ] ⊧ ∀¹* (φ 🡒 ψ) ↔ ∀ v : Fin k → M, M ⊧/v φ → M ⊧/v ψ := by
  rw [models_iff, Semiformula.eval_allClosure]
  simp only [LogicalConnective.HomClass.map_imply]
  rfl

/-- `vbPair o x y` satisfies `boundedDoubleton` with Boolean value `o`. -/
theorem vb_boundedDoubleton_vbPair {B J M C z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B J M C z o ![vbPair o x y, x, y] Empty.elim boundedDoubleton = o := by
  have hB := hComp.1
  have hpV := vbPair_inBooleanUniverse hB hx hy
  have h3 : ∀ i : Fin 3, InBooleanUniverse B ((![vbPair o x y, x, y] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i <;> assumption
  have hXIn : vbMemVal B J M C z x (vbPair o x y) = o := by
    rw [vbMemVal_vbPair hComp hx hy hx, vbEqVal_refl hComp hx,
      hB.join_comm hB.one_mem (vbEqVal_mem hComp hx hy),
      hB.join_one (vbEqVal_mem hComp hx hy)]
  have hYIn : vbMemVal B J M C z y (vbPair o x y) = o := by
    rw [vbMemVal_vbPair hComp hx hy hy, vbEqVal_refl hComp hy,
      hB.join_one (vbEqVal_mem hComp hy hx)]
  have hBall : vbFormulaVal B J M C z o ![vbPair o x y, x, y] Empty.elim
      (membershipBall #0 (.rel Language.Set.Rel.eq ![#0, #2] ⋎
        .rel Language.Set.Rel.eq ![#0, #3])) = o := by
    have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim)
      h3 (fun a ↦ Empty.elim a) #0
      (.rel Language.Set.Rel.eq ![#0, #2] ⋎ .rel Language.Set.Rel.eq ![#0, #3])
    have hVal0 : (#0 : Semiterm ℒₛₑₜ Empty 3).val (M := V) ![vbPair o x y, x, y] Empty.elim =
        vbPair o x y := rfl
    rw [hVal0] at hMeet
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro t ht
    have htDom : t ∈ domain (vbPair o x y) := ht
    rw [vbPair, domain_vbConstOne] at ht
    dsimp only
    rcases mem_doubleton_iff.mp ht with htx | hty
    · rw [htx]
      change ⟨o, J ‘ ⟨C ‘ ((vbPair o x y) ‘ x),
          J ‘ ⟨vbEqVal B J M C z x x, vbEqVal B J M C z x y⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B M C z
      rw [vbEqVal_refl hComp hx, hB.join_comm hB.one_mem (vbEqVal_mem hComp hx hy),
        hB.join_one (vbEqVal_mem hComp hx hy),
        hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV (htx ▸ htDom)))]
      exact hB.order_refl hB.one_mem
    · rw [hty]
      change ⟨o, J ‘ ⟨C ‘ ((vbPair o x y) ‘ y),
          J ‘ ⟨vbEqVal B J M C z y x, vbEqVal B J M C z y y⟩ₖ⟩ₖ⟩ₖ ∈ booleanOrder B M C z
      rw [vbEqVal_refl hComp hy, hB.join_one (vbEqVal_mem hComp hy hx),
        hB.join_one (hB.compl_mem (vbVal_mem_carrier hpV (hty ▸ htDom)))]
      exact hB.order_refl hB.one_mem
  change M ‘ ⟨vbMemVal B J M C z x (vbPair o x y),
    M ‘ ⟨vbMemVal B J M C z y (vbPair o x y),
      vbFormulaVal B J M C z o ![vbPair o x y, x, y] Empty.elim
        (membershipBall #0 (.rel Language.Set.Rel.eq ![#0, #2] ⋎
          .rel Language.Set.Rel.eq ![#0, #3]))⟩ₖ⟩ₖ = o
  rw [hXIn, hYIn, hBall, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

/-- `vbSingleton o x` satisfies `boundedSingleton` with Boolean value `o`. -/
theorem vb_boundedSingleton_vbSingleton {B J M C z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hx : InBooleanUniverse B x) :
    vbFormulaVal B J M C z o ![vbSingleton o x, x] Empty.elim boundedSingleton = o := by
  have h1 := vb_boundedDoubleton_vbPair hComp hx hx
  have hEq : vbFormulaVal B J M C z o ![vbSingleton o x, x] Empty.elim boundedSingleton =
      vbFormulaVal B J M C z o ![vbPair o x x, x, x] Empty.elim boundedDoubleton := by
    have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
      ![vbPair o x x, x] Empty.elim ![#0, #1, #1] boundedDoubleton
    have hVec : (fun i : Fin 3 ↦ (![#0, #1, #1] i : Semiterm ℒₛₑₜ Empty 2).val (M := V)
        ![vbPair o x x, x] Empty.elim) = ![vbPair o x x, x, x] := by
      funext i; fin_cases i <;> rfl
    rw [hVec] at hSub
    exact hSub
  rw [hEq]
  exact h1

/-- `vbKPair o x y` satisfies `boundedKPair` with Boolean value `o`. -/
theorem vb_boundedKPair_vbKPair {B J M C z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B J M C z o ![vbKPair o x y, x, y] Empty.elim boundedKPair = o := by
  have hB := hComp.1
  have hsV := vbSingleton_inBooleanUniverse hB hx
  have hpV := vbPair_inBooleanUniverse hB hx hy
  have hkV := vbKPair_inBooleanUniverse hB hx hy
  let e3 : Fin 3 → V := ![vbKPair o x y, x, y]
  have he3 : ∀ i : Fin 3, InBooleanUniverse B (e3 i) := fun i ↦ by fin_cases i <;> assumption
  let body1 : Semisentence ℒₛₑₜ 4 :=
    membershipBex #1
      (boundedSingletonGraph #1 #3 ⋏
        (boundedDoubletonGraph #0 #3 #4 ⋏ boundedDoubletonGraph #2 #1 #0))
  have hOuter := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) he3 (fun a ↦ Empty.elim a)
    (.rel Language.Set.Rel.mem ![#0, #1] ⋏ body1)
  apply hB.eq_one_of_one_le hOuter.1
  have hInst1 := hOuter.2.1 (vbSingleton o x) hsV
  have hSInK : vbMemVal B J M C z (vbSingleton o x) (vbKPair o x y) = o := by
    rw [vbKPair, vbMemVal_vbPair hComp hsV hpV hsV, vbEqVal_refl hComp hsV,
      hB.join_comm hB.one_mem (vbEqVal_mem hComp hsV hpV),
      hB.join_one (vbEqVal_mem hComp hsV hpV)]
  have he4 : ∀ i : Fin 4, InBooleanUniverse B ((vbSingleton o x :> e3) i) :=
    fun i ↦ Fin.cases hsV he3 i
  have hInner := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) he4 (fun a ↦ Empty.elim a)
    (.rel Language.Set.Rel.mem ![#0, #2] ⋏
      (boundedSingletonGraph #1 #3 ⋏
        (boundedDoubletonGraph #0 #3 #4 ⋏ boundedDoubletonGraph #2 #1 #0)))
  have hInst2 := hInner.2.1 (vbPair o x y) hpV
  have hPInK : vbMemVal B J M C z (vbPair o x y) (vbKPair o x y) = o := by
    rw [vbKPair, vbMemVal_vbPair hComp hsV hpV hpV, vbEqVal_refl hComp hpV,
      hB.join_one (vbEqVal_mem hComp hpV hsV)]
  have hSing1 : vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
      (boundedSingletonGraph #1 #3) = o := by
    have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
      (vbPair o x y :> vbSingleton o x :> e3) Empty.elim ![#1, #3] boundedSingleton
    have hVec : (fun i : Fin 2 ↦ (![#1, #3] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (vbPair o x y :> vbSingleton o x :> e3) Empty.elim) = ![vbSingleton o x, x] := by
      funext i; fin_cases i <;> rfl
    rw [hVec] at hSub
    exact hSub.trans (vb_boundedSingleton_vbSingleton hComp hx)
  have hPair1 : vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
      (boundedDoubletonGraph #0 #3 #4) = o := by
    have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
      (vbPair o x y :> vbSingleton o x :> e3) Empty.elim ![#0, #3, #4] boundedDoubleton
    have hVec : (fun i : Fin 3 ↦ (![#0, #3, #4] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (vbPair o x y :> vbSingleton o x :> e3) Empty.elim) = ![vbPair o x y, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hVec] at hSub
    exact hSub.trans (vb_boundedDoubleton_vbPair hComp hx hy)
  have hKPair1 : vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
      (boundedDoubletonGraph #2 #1 #0) = o := by
    have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
      (vbPair o x y :> vbSingleton o x :> e3) Empty.elim ![#2, #1, #0] boundedDoubleton
    have hVec : (fun i : Fin 3 ↦ (![#2, #1, #0] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (vbPair o x y :> vbSingleton o x :> e3) Empty.elim) =
        ![vbPair o (vbSingleton o x) (vbPair o x y), vbSingleton o x, vbPair o x y] := by
      funext i; fin_cases i <;> rfl
    rw [hVec] at hSub
    exact hSub.trans (vb_boundedDoubleton_vbPair hComp hsV hpV)
  have hInnerVal : vbFormulaVal B J M C z o (vbSingleton o x :> e3) Empty.elim body1 = o := by
    apply hB.eq_one_of_one_le hInner.1
    change ⟨M ‘ ⟨vbMemVal B J M C z (vbPair o x y) (vbKPair o x y),
      M ‘ ⟨vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
            (boundedSingletonGraph #1 #3),
        M ‘ ⟨vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
              (boundedDoubletonGraph #0 #3 #4),
          vbFormulaVal B J M C z o (vbPair o x y :> vbSingleton o x :> e3) Empty.elim
            (boundedDoubletonGraph #2 #1 #0)⟩ₖ⟩ₖ⟩ₖ, _⟩ₖ ∈ booleanOrder B M C z at hInst2
    rw [hPInK, hSing1, hPair1, hKPair1, hB.meet_self hB.one_mem,
      hB.meet_self hB.one_mem, hB.meet_self hB.one_mem] at hInst2
    exact hInst2
  change ⟨M ‘ ⟨vbMemVal B J M C z (vbSingleton o x) (vbKPair o x y),
    vbFormulaVal B J M C z o (vbSingleton o x :> e3) Empty.elim body1⟩ₖ, _⟩ₖ ∈
      booleanOrder B M C z at hInst1
  rw [hSInK, hInnerVal, hB.meet_self hB.one_mem] at hInst1
  exact hInst1

/-- Exact `V^B` valuation of `boundedKPair`: `⟦boundedKPair(p, x, y)⟧ = ‖p = vbKPair o x y‖`. -/
theorem vbFormulaVal_boundedKPair_eq_vbEqVal {B J M C z o p x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hp : InBooleanUniverse B p) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B J M C z o ![p, x, y] Empty.elim boundedKPair =
      vbEqVal B J M C z p (vbKPair o x y) := by
  have hB := hComp.1
  have hkV := vbKPair_inBooleanUniverse hB hx hy
  have hKpB := vbFormulaVal_mem hComp (e := ![p, x, y]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) boundedKPair
  have hEqB := vbEqVal_mem hComp hp hkV
  apply hB.order_antisymm hKpB hEqB
  · let φ : Semisentence ℒₛₑₜ 4 :=
      (boundedKPair ⇜ ![#0, #2, #3]) ⋏ (boundedKPair ⇜ ![#1, #2, #3])
    let ψ : Semisentence ℒₛₑₜ 4 := .rel Language.Set.Rel.eq ![#0, #1]
    have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp) (φ := φ) (ψ := ψ)
      (fun M _ _ _ ↦ by
        rw [models_allClosure_imp_iff_eval_sym]
        intro v hAnt
        simp only [φ, ψ, LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
          Semiformula.eval_rel, eval_boundedKPair_iff] at hAnt ⊢
        exact hAnt.1.trans hAnt.2.symm)
      (e := ![p, vbKPair o x y, x, y]) (fun i ↦ by fin_cases i <;> assumption)
    have hL1 : vbFormulaVal B J M C z o ![p, vbKPair o x y, x, y] Empty.elim
        (boundedKPair ⇜ ![#0, #2, #3]) =
        vbFormulaVal B J M C z o ![p, x, y] Empty.elim boundedKPair := by
      rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
    have hL2 : vbFormulaVal B J M C z o ![p, vbKPair o x y, x, y] Empty.elim
        (boundedKPair ⇜ ![#1, #2, #3]) = o := by
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ (![#1, #2, #3] i : Semiterm ℒₛₑₜ Empty 4).val (M := V)
          ![p, vbKPair o x y, x, y] Empty.elim) = ![vbKPair o x y, x, y] := by
        funext i; fin_cases i <;> rfl
      rw [hVec]
      exact vb_boundedKPair_vbKPair hComp hx hy
    change ⟨M ‘ ⟨vbFormulaVal B J M C z o ![p, vbKPair o x y, x, y] Empty.elim
        (boundedKPair ⇜ ![#0, #2, #3]),
      vbFormulaVal B J M C z o ![p, vbKPair o x y, x, y] Empty.elim
        (boundedKPair ⇜ ![#1, #2, #3])⟩ₖ, vbEqVal B J M C z p (vbKPair o x y)⟩ₖ ∈
        booleanOrder B M C z at hLe
    rwa [hL1, hL2, hB.meet_one hKpB] at hLe
  · have hCongr := vbFormulaVal_congr_head hComp (e := ![x, y]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a) hkV hp boundedKPair
    have hVec1 : (vbKPair o x y :> ![x, y]) = ![vbKPair o x y, x, y] := by
      funext i; fin_cases i <;> rfl
    have hVec2 : (p :> ![x, y]) = ![p, x, y] := by
      funext i; fin_cases i <;> rfl
    rw [hVec1, hVec2, vb_boundedKPair_vbKPair hComp hx hy,
      hB.meet_one (vbEqVal_mem hComp hkV hp), vbEqVal_symm hComp hkV hp] at hCongr
    exact hCongr

/-- Exact `V^B` valuation of `boundedPairMem`: `⟦boundedPairMem(s, x, y)⟧ = ‖vbKPair o x y ∈ s‖`. -/
theorem vbFormulaVal_boundedPairMem_eq_vbMemVal {B J M C z o s x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hs : InBooleanUniverse B s) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbFormulaVal B J M C z o ![s, x, y] Empty.elim boundedPairMem =
      vbMemVal B J M C z (vbKPair o x y) s := by
  have hB := hComp.1
  have hkV := vbKPair_inBooleanUniverse hB hx hy
  have h3 : ∀ i : Fin 3, InBooleanUniverse B ((![s, x, y] : Fin 3 → V) i) := fun i ↦ by
    fin_cases i <;> assumption
  have hJoin := vbFormulaVal_exs_isClassJoin hComp (ε := Empty.elim) h3 (fun a ↦ Empty.elim a)
    (.rel Language.Set.Rel.mem ![#0, #1] ⋏ boundedKPairGraph #0 #2 #3)
  have hTerm (p : V) (hp : InBooleanUniverse B p) :
      vbFormulaVal B J M C z o (p :> ![s, x, y]) Empty.elim
        (.rel Language.Set.Rel.mem ![#0, #1] ⋏ boundedKPairGraph #0 #2 #3) =
        M ‘ ⟨vbMemVal B J M C z p s, vbEqVal B J M C z p (vbKPair o x y)⟩ₖ := by
    have hKp : vbFormulaVal B J M C z o (p :> ![s, x, y]) Empty.elim (boundedKPairGraph #0 #2 #3) =
        vbFormulaVal B J M C z o ![p, x, y] Empty.elim boundedKPair := by
      have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
        (p :> ![s, x, y]) Empty.elim ![#0, #2, #3] boundedKPair
      have hVec : (fun i : Fin 3 ↦ (![#0, #2, #3] i : Semiterm ℒₛₑₜ Empty 4).val (M := V)
          (p :> ![s, x, y]) Empty.elim) = ![p, x, y] := by
        funext i; fin_cases i <;> rfl
      rw [hVec] at hSub
      exact hSub
    change M ‘ ⟨vbMemVal B J M C z p s,
      vbFormulaVal B J M C z o (p :> ![s, x, y]) Empty.elim (boundedKPairGraph #0 #2 #3)⟩ₖ = _
    rw [hKp, vbFormulaVal_boundedKPair_eq_vbEqVal hComp hp hx hy]
  have hMemB := vbMemVal_mem hComp hkV hs
  apply hB.order_antisymm hJoin.1 hMemB
  · apply hJoin.2.2 _ hMemB
    intro p hp
    dsimp only
    rw [hTerm p hp]
    exact vbMemVal_congr_left hComp hp hs hkV
  · have hStep := hJoin.2.1 (vbKPair o x y) hkV
    dsimp only at hStep
    rw [hTerm (vbKPair o x y) hkV, vbEqVal_refl hComp hkV, hB.meet_one hMemB] at hStep
    exact hStep

/-- Kuratowski pair injectivity in `V^B`:
`‖vbKPair o x₁ y₁ = vbKPair o x₂ y₂‖ ≤_B ‖y₁ = y₂‖`. -/
theorem vbEqVal_vbKPair_le_snd {B J M C z o x₁ y₁ x₂ y₂ : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hx₁ : InBooleanUniverse B x₁) (hy₁ : InBooleanUniverse B y₁)
    (hx₂ : InBooleanUniverse B x₂) (hy₂ : InBooleanUniverse B y₂) :
    ⟨vbEqVal B J M C z (vbKPair o x₁ y₁) (vbKPair o x₂ y₂),
      vbEqVal B J M C z y₁ y₂⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hComp.1
  have hk₁ := vbKPair_inBooleanUniverse hB hx₁ hy₁
  have hk₂ := vbKPair_inBooleanUniverse hB hx₂ hy₂
  let φ : Semisentence ℒₛₑₜ 6 :=
    (boundedKPair ⇜ ![#0, #2, #3]) ⋏ (boundedKPair ⇜ ![#1, #4, #5]) ⋏
      .rel Language.Set.Rel.eq ![#0, #1]
  let ψ : Semisentence ℒₛₑₜ 6 := .rel Language.Set.Rel.eq ![#3, #5]
  have hLe := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp) (φ := φ) (ψ := ψ)
    (fun M _ _ _ ↦ by
      rw [models_allClosure_imp_iff_eval_sym]
      intro v hAnt
      simp only [φ, ψ, LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
        Semiformula.eval_rel, eval_boundedKPair_iff] at hAnt ⊢
      rcases hAnt with ⟨h1, h2, hEq⟩
      exact (kpair_inj (h1.symm.trans (hEq.trans h2))).2)
    (e := ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂])
    (fun i ↦ by fin_cases i <;> assumption)
  have h1 : vbFormulaVal B J M C z o ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂]
      Empty.elim (boundedKPair ⇜ ![#0, #2, #3]) = o := by
    rw [vbFormulaVal_substs]
    have hVec : (fun i : Fin 3 ↦ (![#0, #2, #3] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂] Empty.elim) =
        ![vbKPair o x₁ y₁, x₁, y₁] := by funext i; fin_cases i <;> rfl
    rw [hVec]
    exact vb_boundedKPair_vbKPair hComp hx₁ hy₁
  have h2 : vbFormulaVal B J M C z o ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂]
      Empty.elim (boundedKPair ⇜ ![#1, #4, #5]) = o := by
    rw [vbFormulaVal_substs]
    have hVec : (fun i : Fin 3 ↦ (![#1, #4, #5] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂] Empty.elim) =
        ![vbKPair o x₂ y₂, x₂, y₂] := by funext i; fin_cases i <;> rfl
    rw [hVec]
    exact vb_boundedKPair_vbKPair hComp hx₂ hy₂
  have hEqB := vbEqVal_mem hComp hk₁ hk₂
  change ⟨M ‘ ⟨vbFormulaVal B J M C z o ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂]
      Empty.elim (boundedKPair ⇜ ![#0, #2, #3]),
    M ‘ ⟨vbFormulaVal B J M C z o ![vbKPair o x₁ y₁, vbKPair o x₂ y₂, x₁, y₁, x₂, y₂]
      Empty.elim (boundedKPair ⇜ ![#1, #4, #5]),
      vbEqVal B J M C z (vbKPair o x₁ y₁) (vbKPair o x₂ y₂)⟩ₖ⟩ₖ,
    vbEqVal B J M C z y₁ y₂⟩ₖ ∈ booleanOrder B M C z at hLe
  rwa [h1, h2, hB.meet_comm hB.one_mem hEqB, hB.meet_one hEqB,
    hB.meet_comm hB.one_mem hEqB, hB.meet_one hEqB] at hLe

/-- For `r ∈ k`, `⟦boundedPairMem(cohenSeqName e o k h, ř, ȧ_{h ‘ r})⟧ = o`. -/
theorem vb_boundedPairMem_cohenSeqName_eq_one {e B J M C z o k h r : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hh : h ∈ (ω : V) ^ k) (hr : r ∈ k) :
    vbFormulaVal B J M C z o
      ![cohenSeqName e o k h, vbCheck o r, cohenRealName e o (h ‘ r)] Empty.elim
      boundedPairMem = o := by
  have hB := hc.1.1
  have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hh _ (value_mem_range hh hr)
  rw [vbFormulaVal_boundedPairMem_eq_vbMemVal hc.1 (cohenSeqName_inBooleanUniverse hc hh)
    (vbCheck_inBooleanUniverse hB r) (cohenRealName_inBooleanUniverse hc hhrω)]
  exact vbMemVal_vbConstOne_eq_one_of_mem hc.1 (fun t ht ↦ by
    obtain ⟨r', hr', rfl⟩ := mem_cohenSeqDom_iff.mp ht
    have hhr'ω : h ‘ r' ∈ (ω : V) := range_subset_of_mem_function hh _ (value_mem_range hh hr')
    exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB r')
      (cohenRealName_inBooleanUniverse hc hhr'ω))
    (mem_cohenSeqDom_iff.mpr ⟨r, hr, rfl⟩)

/-- For `n₀ ∈ ω` outside `range h` and any `r`,
`⟦boundedPairMem(cohenSeqName e o k h, ř, ȧ_{n₀})⟧ = z`. -/
theorem vb_boundedPairMem_cohenSeqName_eq_zero_of_not_mem_range {e B J M C z o k h n₀ r : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hh : h ∈ (ω : V) ^ k) (hn₀ : n₀ ∈ (ω : V)) (hNotRan : n₀ ∉ range h) :
    vbFormulaVal B J M C z o
      ![cohenSeqName e o k h, vbCheck o r, cohenRealName e o n₀] Empty.elim
      boundedPairMem = z := by
  have hB := hc.1.1
  have hrVB := vbCheck_inBooleanUniverse hB r
  have hanVB := cohenRealName_inBooleanUniverse hc hn₀
  have hkVB := vbKPair_inBooleanUniverse hB hrVB hanVB
  rw [vbFormulaVal_boundedPairMem_eq_vbMemVal hc.1
    (cohenSeqName_inBooleanUniverse hc hh) hrVB hanVB]
  have hJoin := vbMemVal_vbConstOne_isFamilyJoin hc.1 (fun t ht ↦ by
    obtain ⟨t', ht', rfl⟩ := mem_cohenSeqDom_iff.mp ht
    have hht'ω : h ‘ t' ∈ (ω : V) := range_subset_of_mem_function hh _ (value_mem_range hh ht')
    exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB t')
      (cohenRealName_inBooleanUniverse hc hht'ω)) hkVB
  apply hB.order_antisymm hJoin.1 hB.zero_mem _ (hB.zero_le hJoin.1)
  apply hJoin.2.2 z hB.zero_mem
  intro t ht
  obtain ⟨t', ht', rfl⟩ := mem_cohenSeqDom_iff.mp ht
  have hht'Ran : h ‘ t' ∈ range h := value_mem_range hh ht'
  have hht'ω : h ‘ t' ∈ (ω : V) := range_subset_of_mem_function hh _ hht'Ran
  have hNe : n₀ ≠ h ‘ t' := fun hEq ↦ hNotRan (hEq ▸ hht'Ran)
  have hLe := vbEqVal_vbKPair_le_snd hc.1 hrVB hanVB
    (vbCheck_inBooleanUniverse hB t') (cohenRealName_inBooleanUniverse hc hht'ω)
  rwa [vbEqVal_cohenRealName_eq_zero_of_ne hc hn₀ hht'ω hNe] at hLe

/-- Abstract internal induction step for pinning finite sequence witnesses, keeping the definable
relation `PmForce` and poset set `Pset` opaque so `definability` closes instantaneously. -/
private theorem cohenSeq_induction_helper {Pset p k : V} (PmForce : V → V → V → Prop)
    (hDef : ℒₛₑₜ-relation₃[V] PmForce) (hp : p ∈ Pset)
    (hMono : ∀ q₁ q₂ r n : V, q₁ ∈ Pset → q₂ ∈ Pset → q₁ ⊆ q₂ → n ∈ (ω : V) →
      PmForce q₁ r n → PmForce q₂ r n)
    (hStep : ∀ q j : V, q ∈ Pset → p ⊆ q → j ∈ k →
      ∃ q' ∈ Pset, q ⊆ q' ∧ ∃ n ∈ (ω : V), PmForce q' j n) :
    ∀ j ∈ (ω : V), j ⊆ k →
      ∃ q ∈ Pset, p ⊆ q ∧ ∃ h ∈ (ω : V) ^ j, ∀ r ∈ j, PmForce q r (h ‘ r) := by
  let : ℒₛₑₜ-relation₃[V] PmForce := hDef
  apply naturalNumber_induction
    (P := fun j : V ↦ j ⊆ k →
      ∃ q ∈ Pset, p ⊆ q ∧ ∃ h ∈ (ω : V) ^ j, ∀ r ∈ j, PmForce q r (h ‘ r))
    (by definability)
  · intro _
    refine ⟨p, hp, subset_refl p, ∅, ?_, fun r hr ↦ (not_mem_empty hr).elim⟩
    apply mem_function.intro
    · intro w hw; exact (not_mem_empty hw).elim
    · intro r hr; exact (not_mem_empty hr).elim
  · intro j _ ih hSuccSub
    have hjSub : j ⊆ k := fun r hr ↦ hSuccSub r (mem_succ_iff.mpr (Or.inr hr))
    have hjk : j ∈ k := hSuccSub j (mem_succ_self j)
    obtain ⟨q₀, hq₀P, hpq₀, h₀, hh₀Fun, hh₀Spec⟩ := ih hjSub
    obtain ⟨q₁, hq₁P, hq₀q₁, n, hnω, hq₁n⟩ := hStep q₀ j hq₀P hpq₀ hjk
    let h₁ : V := insert ⟨j, n⟩ₖ h₀
    have hh₁Fun : h₁ ∈ (ω : V) ^ succ j := by
      apply mem_function.intro
      · intro w hw
        rcases mem_insert.mp hw with rfl | hwh₀
        · exact kpair_mem_iff.mpr ⟨mem_succ_self j, hnω⟩
        · obtain ⟨r, hr, v, hv, rfl⟩ :=
            mem_prod_iff.mp ((mem_function_iff.mp hh₀Fun).1 w hwh₀)
          exact kpair_mem_iff.mpr ⟨mem_succ_iff.mpr (Or.inr hr), hv⟩
      · intro r hr
        rcases mem_succ_iff.mp hr with hrEq | hrj
        · rw [hrEq]
          refine ExistsUnique.intro n (mem_insert.mpr (Or.inl rfl)) ?_
          intro v hv
          rcases mem_insert.mp hv with hEq | hIn
          · exact (kpair_inj hEq).2
          · exact (mem_irrefl j (mem_of_mem_functions hh₀Fun hIn).1).elim
        · obtain ⟨v, _, hrv⟩ := exists_of_mem_function hh₀Fun r hrj
          refine ExistsUnique.intro v (mem_insert.mpr (Or.inr hrv)) ?_
          intro v' hv'
          rcases mem_insert.mp hv' with hEq | hIn
          · exact (mem_irrefl j ((kpair_inj hEq).1 ▸ hrj)).elim
          · exact (exists_unique_of_mem_function hh₀Fun r hrj).unique hIn hrv
    refine ⟨q₁, hq₁P, subset_trans hpq₀ hq₀q₁, h₁, hh₁Fun, ?_⟩
    intro r hr
    rcases mem_succ_iff.mp hr with hrEq | hrj
    · rw [hrEq]
      have hValJ : h₁ ‘ j = n := value_eq_of_kpair_mem hh₁Fun (mem_insert.mpr (Or.inl rfl))
      rwa [hValJ]
    · obtain ⟨v, _, hrv⟩ := exists_of_mem_function hh₀Fun r hrj
      have hVal0 : h₀ ‘ r = v := value_eq_of_kpair_mem hh₀Fun hrv
      have hVal1 : h₁ ‘ r = v := value_eq_of_kpair_mem hh₁Fun (mem_insert.mpr (Or.inr hrv))
      have hvω : v ∈ (ω : V) :=
        hVal0 ▸ range_subset_of_mem_function hh₀Fun _ (value_mem_range hh₀Fun hrj)
      rw [hVal1, ← hVal0]
      exact hMono q₀ q₁ r (h₀ ‘ r) hq₀P hq₁P hq₀q₁ (hVal0.symm ▸ hvω) (hh₀Spec r hrj)

/-- **Internal-induction finite-sequence witness pinning**: whenever `p ∈ cohenPoset ω`, `k ∈ ω`,
`s ∈ V^B`, and `p ⊩ boundedFunction(s, ǩ, Ȧ)`, there exist `q ∈ cohenPoset ω` extending `p` and
`h ∈ ω ^ k` such that `q ⊩ (s = cohenSeqName e o k h)`. -/
theorem forces_exists_eq_cohenSeqName {e B J M C z o p k s : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hp : p ∈ cohenPoset (ω : V)) (hk : k ∈ (ω : V))
    (hs : InBooleanUniverse B s)
    (hFun : Forces e (cohenPoset (ω : V)) B J M C z o p
      ![s, vbCheck o k, cohenRealsSetName e o] Empty.elim boundedFunction) :
    ∃ q ∈ cohenPoset (ω : V), p ⊆ q ∧ ∃ h ∈ (ω : V) ^ k,
      Forces e (cohenPoset (ω : V)) B J M C z o q
        ![s, cohenSeqName e o k h] Empty.elim (“x y. x = y” : Semisentence ℒₛₑₜ 2) := by
  have hB := hc.1.1
  have hPO := cohenOrder_isPartialOrderOn (ω : V)
  have hA := cohenRealsSetName_inBooleanUniverse hc
  have hkVB := vbCheck_inBooleanUniverse hB k
  -- Step 1: Definable witness-pinning induction over `j ∈ ω` with `j ⊆ k`.
  obtain ⟨Rpm, hRpmDef, hRpmSpec⟩ :=
    (vbFormulaVal_mem_and_definable hc.1 Empty.elim (fun a ↦ Empty.elim a) boundedPairMem).2
  set O : V := booleanOrder B M C z
  have hRelDef : ℒₛₑₜ-relation₃[V] (fun q r n : V ↦
      ∃ b : V, Rpm ![b, s, vbCheck o r, cohenRealName e o n] ∧ ⟨e ‘ q, b⟩ₖ ∈ O) := by
    let := vbCheck.definable o
    let := cohenRealName.definable e o
    have hRpmSub : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V ↦
        Rpm ![v 0, s, vbCheck o (v 2), cohenRealName e o (v 3)]) := by
      have hSub := Language.Definable.substitution
        (f := ![(fun v : Fin 4 → V ↦ v 0), (fun _ ↦ s),
                (fun v ↦ vbCheck o (v 2)), (fun v ↦ cohenRealName e o (v 3))])
        hRpmDef (by intro i; fin_cases i <;> definability)
      apply hSub.of_iff
      intro v
      apply iff_of_eq
      congr 1
      funext i
      fin_cases i <;> rfl
    have hOrdSub : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V ↦ ⟨e ‘ (v 1), v 0⟩ₖ ∈ O) :=
      Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction.const O)
        (Language.DefinableFunction₂.comp (F := kpair)
          (Language.DefinableFunction₂.comp (F := value)
            (Language.DefinableFunction.const e)
            (Language.DefinableFunction.projection (1 : Fin 4)))
          (Language.DefinableFunction.projection (0 : Fin 4)))
    exact Language.Definable.exs (Language.Definable.and hRpmSub hOrdSub)
  have hRelIff (q r n : V) (hn : n ∈ (ω : V)) :
      (∃ b : V, Rpm ![b, s, vbCheck o r, cohenRealName e o n] ∧
        ⟨e ‘ q, b⟩ₖ ∈ booleanOrder B M C z) ↔
      ⟨e ‘ q, vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
        boundedPairMem⟩ₖ ∈ booleanOrder B M C z := by
    have h3 : ∀ i : Fin 3, InBooleanUniverse B
        ((![s, vbCheck o r, cohenRealName e o n] : Fin 3 → V) i) := fun i ↦ by
      fin_cases i
      · exact hs
      · exact vbCheck_inBooleanUniverse hB r
      · exact cohenRealName_inBooleanUniverse hc hn
    constructor
    · rintro ⟨b, hR, hLe⟩
      have hbEq : b = vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
          boundedPairMem := (hRpmSpec _ h3 b).mp (by
        have hVec : (b :> ![s, vbCheck o r, cohenRealName e o n]) =
            ![b, s, vbCheck o r, cohenRealName e o n] := by funext i; fin_cases i <;> rfl
        rwa [hVec])
      exact hbEq ▸ hLe
    · intro hLe
      refine ⟨vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
          boundedPairMem, ?_, hLe⟩
      have hVec : (vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
            boundedPairMem :> ![s, vbCheck o r, cohenRealName e o n]) =
          ![vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
            boundedPairMem, s, vbCheck o r, cohenRealName e o n] := by
        funext i; fin_cases i <;> rfl
      rw [← hVec]
      exact (hRpmSpec _ h3 _).mpr rfl
  -- Step 1b: For each `r ∈ k`, `boundedFunction(s, ǩ, Ȧ)` yields
  -- `∃ y ∈ Ȧ, boundedPairMem(s, ř, y)`.
  have hTotalForce (q r : V) (hqP : q ∈ cohenPoset (ω : V)) (hpq : p ⊆ q) (hrk : r ∈ k) :
      ∃ q' ∈ cohenPoset (ω : V), q ⊆ q' ∧ ∃ n ∈ (ω : V),
        ⟨e ‘ q', vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n] Empty.elim
          boundedPairMem⟩ₖ ∈ booleanOrder B M C z := by
    let φF : Semisentence ℒₛₑₜ 4 :=
      (boundedFunction ⇜ ![#0, #1, #2]) ⋏ .rel Language.Set.Rel.mem ![#3, #1]
    let ψF : Semisentence ℒₛₑₜ 4 :=
      ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏ (boundedPairMem ⇜ ![#1, #4, #0]))
    have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1) (φ := φF) (ψ := ψF)
      (fun M _ _ _ ↦ by
        rw [models_allClosure_imp_iff_eval_sym]
        intro v hAnt
        simp only [φF, ψF, LogicalConnective.HomClass.map_and, Semiformula.eval_substs,
          Semiformula.eval_rel, Semiformula.eval_ex, eval_boundedFunction_iff,
          eval_boundedPairMem_iff] at hAnt ⊢
        obtain ⟨y, hy, hry⟩ := exists_of_mem_function hAnt.1 (v 3) hAnt.2
        exact ⟨y, hy, hry⟩)
      (e := ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r])
      (fun i ↦ by
        fin_cases i <;> [exact hs; exact hkVB; exact hA; exact vbCheck_inBooleanUniverse hB r])
    have hqFun : ⟨e ‘ q, vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o]
        Empty.elim boundedFunction⟩ₖ ∈ booleanOrder B M C z :=
      (forces_of_le hc (fun i ↦ by fin_cases i <;> [exact hs; exact hkVB; exact hA])
        (fun a ↦ Empty.elim a) hFun hqP (kpair_mem_cohenOrder_iff.mpr ⟨hqP, hp, hpq⟩)).2
    have hL1 : vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r]
        Empty.elim (boundedFunction ⇜ ![#0, #1, #2]) =
        vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o] Empty.elim
          boundedFunction := by
      rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
    have hL2 : vbMemVal B J M C z (vbCheck o r) (vbCheck o k) = o :=
      vbMemVal_vbCheck_of_mem hc.1 hrk
    have hFunB := vbFormulaVal_mem hc.1 (e := ![s, vbCheck o k, cohenRealsSetName e o])
      (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact hs; exact hkVB; exact hA])
      (fun a ↦ Empty.elim a) boundedFunction
    have hPsiB := vbFormulaVal_mem hc.1
      (e := ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r]) (ε := Empty.elim)
      (fun i ↦ by
        fin_cases i <;> [exact hs; exact hkVB; exact hA; exact vbCheck_inBooleanUniverse hB r])
      (fun a ↦ Empty.elim a) ψF
    change ⟨M ‘ ⟨vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r]
        Empty.elim (boundedFunction ⇜ ![#0, #1, #2]),
      vbMemVal B J M C z (vbCheck o r) (vbCheck o k)⟩ₖ, _⟩ₖ ∈ booleanOrder B M C z at hImp
    rw [hL1, hL2, hB.meet_one hFunB] at hImp
    have hqEx : Forces e (cohenPoset (ω : V)) B J M C z o q
        ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r] Empty.elim ψF :=
      ⟨hqP, hB.order_trans (hc.mem_carrier hqP) hFunB hPsiB hqFun hImp⟩
    obtain ⟨q₁, hq₁P, hq₁q, u, huVB, hq₁And⟩ :=
      (forces_exs_iff hPO hc
        (fun i ↦ by
          fin_cases i <;> [exact hs; exact hkVB; exact hA; exact vbCheck_inBooleanUniverse hB r])
        (fun a ↦ Empty.elim a) hqP).mp hqEx q hqP (hPO.2.1 q hqP)
    obtain ⟨hq₁Mem, hq₁Pm⟩ := (forces_and_iff hc
      (fun i ↦ Fin.cases huVB (fun j ↦ by
        fin_cases j <;> [exact hs; exact hkVB; exact hA; exact vbCheck_inBooleanUniverse hB r]) i)
      (fun a ↦ Empty.elim a)).mp hq₁And
    obtain ⟨q₂, hq₂P, hq₂q₁, t, htDom, hq₂Eq⟩ :=
      forces_mem_vbConstOne_exists_le_eq hPO hc
        (fun t ht ↦ by
          obtain ⟨n, hn, rfl⟩ := mem_cohenRealsDom_iff.mp ht
          exact cohenRealName_inBooleanUniverse hc hn) hq₁P huVB hq₁Mem.2
    obtain ⟨n, hnω, rfl⟩ := mem_cohenRealsDom_iff.mp htDom
    have hq₂Pm : ⟨e ‘ q₂, vbFormulaVal B J M C z o ![s, vbCheck o r, u] Empty.elim
        boundedPairMem⟩ₖ ∈ booleanOrder B M C z := by
      have hStep := (forces_of_le hc
        (fun i ↦ Fin.cases huVB (fun j ↦ by
          fin_cases j <;> [exact hs; exact hkVB; exact hA; exact vbCheck_inBooleanUniverse hB r]) i)
        (fun a ↦ Empty.elim a) hq₁Pm hq₂P hq₂q₁).2
      rw [vbFormulaVal_substs] at hStep
      have hVec : (fun i : Fin 3 ↦ (![#1, #4, #0] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
          (u :> ![s, vbCheck o k, cohenRealsSetName e o, vbCheck o r]) Empty.elim) =
          ![s, vbCheck o r, u] := by funext i; fin_cases i <;> rfl
      rwa [hVec] at hStep
    have hAnVB := cohenRealName_inBooleanUniverse hc hnω
    have hCongr := vbFormulaVal_congr_update hc.1
      (e := ![s, vbCheck o r, u]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB r; exact huVB])
      (fun a ↦ Empty.elim a) (2 : Fin 3) huVB hAnVB boundedPairMem
    have hUpd1 : Function.update ![s, vbCheck o r, u] (2 : Fin 3) u =
        ![s, vbCheck o r, u] := by funext i; fin_cases i <;> rfl
    have hUpd2 : Function.update ![s, vbCheck o r, u] (2 : Fin 3) (cohenRealName e o n) =
        ![s, vbCheck o r, cohenRealName e o n] := by funext i; fin_cases i <;> rfl
    rw [hUpd1, hUpd2] at hCongr
    have hPmUB := vbFormulaVal_mem hc.1 (e := ![s, vbCheck o r, u]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB r; exact huVB])
      (fun a ↦ Empty.elim a) boundedPairMem
    have hPmAnB := vbFormulaVal_mem hc.1 (e := ![s, vbCheck o r, cohenRealName e o n])
      (ε := Empty.elim)
      (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB r; exact hAnVB])
      (fun a ↦ Empty.elim a) boundedPairMem
    have hq₂An : ⟨e ‘ q₂, vbFormulaVal B J M C z o ![s, vbCheck o r, cohenRealName e o n]
        Empty.elim boundedPairMem⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans (hc.mem_carrier hq₂P) (hB.meet_mem (vbEqVal_mem hc.1 huVB hAnVB) hPmUB) hPmAnB
        (hB.le_meet (vbEqVal_mem hc.1 huVB hAnVB) hPmUB (hc.mem_carrier hq₂P) hq₂Eq hq₂Pm) hCongr
    exact ⟨q₂, hq₂P,
      subset_trans (kpair_mem_cohenOrder_iff.mp hq₁q).2.2 (kpair_mem_cohenOrder_iff.mp hq₂q₁).2.2,
      n, hnω, hq₂An⟩
  -- Step 1c: Run internal `naturalNumber_induction` via `cohenSeq_induction_helper`.
  have hInd := cohenSeq_induction_helper (Pset := cohenPoset (ω : V)) (p := p) (k := k)
    (fun q r n ↦ ∃ b : V, Rpm ![b, s, vbCheck o r, cohenRealName e o n] ∧ ⟨e ‘ q, b⟩ₖ ∈ O)
    hRelDef hp
    (fun q₁ q₂ r n hq₁P hq₂P hq₁q₂ hnω hPm ↦ by
      have hOld := (hRelIff q₁ r n hnω).mp hPm
      apply (hRelIff q₂ r n hnω).mpr
      have hPmB := vbFormulaVal_mem hc.1
        (e := ![s, vbCheck o r, cohenRealName e o n]) (ε := Empty.elim)
        (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB r;
          exact cohenRealName_inBooleanUniverse hc hnω])
        (fun a ↦ Empty.elim a) boundedPairMem
      exact hB.order_trans (hc.mem_carrier hq₂P) (hc.mem_carrier hq₁P) hPmB
        (hc.2.2.1 q₂ hq₂P q₁ hq₁P (kpair_mem_cohenOrder_iff.mpr ⟨hq₂P, hq₁P, hq₁q₂⟩)) hOld)
    (fun q j hqP hpq hjk ↦ by
      obtain ⟨q', hq'P, hqq', n, hnω, hq'n⟩ := hTotalForce q j hqP hpq hjk
      exact ⟨q', hq'P, hqq', n, hnω, (hRelIff q' j n hnω).mpr hq'n⟩)
  -- Step 2: Instantiate at `j = k` and prove `q ⊩ (s = cohenSeqName e o k h)`.
  obtain ⟨q, hqP, hpq, h, hhFun, hhSpec⟩ := hInd k hk (subset_refl k)
  refine ⟨q, hqP, hpq, h, hhFun, ?_⟩
  let t := cohenSeqName e o k h
  have htVB := cohenSeqName_inBooleanUniverse hc hhFun
  have hqFun : ⟨e ‘ q, vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o]
      Empty.elim boundedFunction⟩ₖ ∈ booleanOrder B M C z :=
    (forces_of_le hc (fun i ↦ by fin_cases i <;> [exact hs; exact hkVB; exact hA])
      (fun a ↦ Empty.elim a) hFun hqP (kpair_mem_cohenOrder_iff.mpr ⟨hqP, hp, hpq⟩)).2
  -- First-order Z theorem: `s ∈ A ^ k ∧ t ⊆ s ∧ (∀ r ∈ k, ∃ y, ⟨r, y⟩ₖ ∈ t) → s = t`.
  let subForm : Semisentence ℒₛₑₜ 4 := ∀¹ (.rel Language.Set.Rel.mem ![#0, #2] 🡒
    .rel Language.Set.Rel.mem ![#0, #1])
  let totForm : Semisentence ℒₛₑₜ 4 := ∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒
    ∃¹ (boundedPairMem ⇜ ![#3, #1, #0]))
  let φEq : Semisentence ℒₛₑₜ 4 := (boundedFunction ⇜ ![#0, #2, #3]) ⋏ subForm ⋏ totForm
  let ψEq : Semisentence ℒₛₑₜ 4 := .rel Language.Set.Rel.eq ![#0, #1]
  have hImpEq := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1) (φ := φEq) (ψ := ψEq)
    (fun M _ _ _ ↦ by
      rw [models_allClosure_imp_iff_eval_sym]
      intro v hAnt
      simp only [φEq, subForm, totForm, ψEq, LogicalConnective.HomClass.map_and,
        LogicalConnective.HomClass.map_imply, Semiformula.eval_all, Semiformula.eval_ex,
        Semiformula.eval_substs, Semiformula.eval_rel,
        eval_boundedFunction_iff, eval_boundedPairMem_iff] at hAnt ⊢
      rcases hAnt with ⟨hsFun, htSub, htTot⟩
      ext w
      constructor
      · intro hws
        obtain ⟨r, hr, y, _, rfl⟩ :=
          mem_prod_iff.mp ((mem_function_iff.mp hsFun).1 w hws)
        obtain ⟨y', hy't⟩ := htTot r hr
        have hy's : ⟨r, y'⟩ₖ ∈ v 0 := htSub _ hy't
        have hyEq : y' = y := (exists_unique_of_mem_function hsFun r hr).unique hy's hws
        exact hyEq ▸ hy't
      · exact htSub w)
    (e := ![s, t, vbCheck o k, cohenRealsSetName e o])
    (fun i ↦ by fin_cases i <;> [exact hs; exact htVB; exact hkVB; exact hA])
  have he4 : ∀ i : Fin 4, InBooleanUniverse B
      ((![s, t, vbCheck o k, cohenRealsSetName e o] : Fin 4 → V) i) :=
    fun i ↦ by fin_cases i <;> [exact hs; exact htVB; exact hkVB; exact hA]
  -- Verify `q ⊩ subForm` (`∀ w ∈ t, w ∈ s`).
  have hqSub : ⟨e ‘ q, vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o]
      Empty.elim subForm⟩ₖ ∈ booleanOrder B M C z := by
    have hMeet := vbFormulaVal_all_isClassMeet hc.1 (ε := Empty.elim) he4 (fun a ↦ Empty.elim a)
      (.rel Language.Set.Rel.mem ![#0, #2] 🡒 .rel Language.Set.Rel.mem ![#0, #1])
    apply hMeet.2.2 (e ‘ q) (hc.mem_carrier hqP)
    intro w hw
    dsimp only
    change ⟨e ‘ q, J ‘ ⟨C ‘ (vbMemVal B J M C z w t), vbMemVal B J M C z w s⟩ₖ⟩ₖ ∈
      booleanOrder B M C z
    apply (hB.meet_le_iff_le_compl_join_right (hc.mem_carrier hqP)
      (vbMemVal_mem hc.1 hw htVB) (vbMemVal_mem hc.1 hw hs)).mp
    have hJoinT := vbMemVal_vbConstOne_isFamilyJoin hc.1 (fun u hu ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp hu
      have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hhFun _ (value_mem_range hhFun hr)
      exact vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB r)
        (cohenRealName_inBooleanUniverse hc hhrω)) hw
    have hDist := hB.isBooleanFamilyJoin_meet_left (hc.mem_carrier hqP) (fun u hu ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp hu
      have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hhFun _ (value_mem_range hhFun hr)
      exact vbEqVal_mem hc.1 hw (vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB r)
        (cohenRealName_inBooleanUniverse hc hhrω))) hJoinT
    apply hDist.2.2 _ (vbMemVal_mem hc.1 hw hs)
    intro u hu
    obtain ⟨r, hr, rfl⟩ := mem_cohenSeqDom_iff.mp hu
    have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hhFun _ (value_mem_range hhFun hr)
    have hKpVB := vbKPair_inBooleanUniverse hB (vbCheck_inBooleanUniverse hB r)
      (cohenRealName_inBooleanUniverse hc hhrω)
    have hqInS :
        ⟨e ‘ q,
          vbMemVal B J M C z (vbKPair o (vbCheck o r) (cohenRealName e o (h ‘ r))) s⟩ₖ ∈
        booleanOrder B M C z := by
      have hPm := (hRelIff q r (h ‘ r) hhrω).mp (hhSpec r hr)
      rwa [vbFormulaVal_boundedPairMem_eq_vbMemVal hc.1 hs
        (vbCheck_inBooleanUniverse hB r) (cohenRealName_inBooleanUniverse hc hhrω)] at hPm
    have hM1 := hB.meet_mono (hc.mem_carrier hqP) (vbMemVal_mem hc.1 hKpVB hs)
      (vbEqVal_mem hc.1 hw hKpVB) (vbEqVal_mem hc.1 hKpVB hw) hqInS
      (by rw [vbEqVal_symm hc.1 hw hKpVB]; exact hB.order_refl (vbEqVal_mem hc.1 hKpVB hw))
    exact hB.order_trans (hB.meet_mem (hc.mem_carrier hqP) (vbEqVal_mem hc.1 hw hKpVB))
      (hB.meet_mem (vbMemVal_mem hc.1 hKpVB hs) (vbEqVal_mem hc.1 hKpVB hw))
      (vbMemVal_mem hc.1 hw hs) hM1 (vbMemVal_congr_left hc.1 hKpVB hs hw)
  -- Verify `⟦totForm⟧ = o` (`∀ r ∈ ǩ, ∃ y, boundedPairMem(t, r, y)`).
  have hTotOne : vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o]
      Empty.elim totForm = o := by
    rw [vbFormulaVal_all_eq_one_iff hc.1 he4 (fun a ↦ Empty.elim a)]
    intro u hu
    have he5 :
        ∀ i : Fin 5,
          InBooleanUniverse B ((u :> ![s, t, vbCheck o k, cohenRealsSetName e o]) i) :=
      fun i ↦ Fin.cases hu he4 i
    rw [vbFormulaVal_imp_eq_one_iff hc.1 he5 (fun a ↦ Empty.elim a)]
    have hExB := vbFormulaVal_mem hc.1 (ε := Empty.elim) he5 (fun a ↦ Empty.elim a)
      (∃¹ (boundedPairMem ⇜ ![#3, #1, #0]))
    have hJoinK := vbMemVal_isFamilyJoin hc.1 hu hkVB
    apply hJoinK.2.2 _ hExB
    intro x hx
    obtain ⟨r, hrk, rfl⟩ := mem_domain_vbCheck_iff.mp hx
    have hrVB := vbCheck_inBooleanUniverse hB r
    have hhrω : h ‘ r ∈ (ω : V) := range_subset_of_mem_function hhFun _ (value_mem_range hhFun hrk)
    have hAnVB := cohenRealName_inBooleanUniverse hc hhrω
    have hExR : vbFormulaVal B J M C z o
        (vbCheck o r :> ![s, t, vbCheck o k, cohenRealsSetName e o]) Empty.elim
        (∃¹ (boundedPairMem ⇜ ![#3, #1, #0])) = o := by
      have he5r : ∀ i : Fin 5, InBooleanUniverse B
          ((vbCheck o r :> ![s, t, vbCheck o k, cohenRealsSetName e o]) i) :=
        fun i ↦ Fin.cases hrVB he4 i
      have hInst := vbFormulaVal_inst_le_exs hc.1 (ε := Empty.elim) he5r (fun a ↦ Empty.elim a)
        (boundedPairMem ⇜ ![#3, #1, #0]) hAnVB
      rw [vbFormulaVal_substs] at hInst
      have hVec : (fun i : Fin 3 ↦ (![#3, #1, #0] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
          (cohenRealName e o (h ‘ r) :> vbCheck o r :>
            ![s, t, vbCheck o k, cohenRealsSetName e o]) Empty.elim) =
          ![t, vbCheck o r, cohenRealName e o (h ‘ r)] := by funext i; fin_cases i <;> rfl
      rw [hVec, vb_boundedPairMem_cohenSeqName_eq_one hc hhFun hrk] at hInst
      exact hB.eq_one_of_one_le
        (vbFormulaVal_mem hc.1 (ε := Empty.elim) he5r (fun a ↦ Empty.elim a) _) hInst
    have hCongr := vbFormulaVal_congr_head hc.1 (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) hrVB hu
      (∃¹ (boundedPairMem ⇜ ![#3, #1, #0]))
    rw [hExR, hB.meet_one (vbEqVal_mem hc.1 hrVB hu), vbEqVal_symm hc.1 hrVB hu] at hCongr
    dsimp only
    rw [vbCheck_apply hx, hB.meet_one (vbEqVal_mem hc.1 hu hrVB)]
    exact hCongr
  -- Combine via `hImpEq`.
  have hFun4 : vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o] Empty.elim
      (boundedFunction ⇜ ![#0, #2, #3]) =
      vbFormulaVal B J M C z o ![s, vbCheck o k, cohenRealsSetName e o] Empty.elim
        boundedFunction := by
    rw [vbFormulaVal_substs]; congr 1; funext i; fin_cases i <;> rfl
  have hFunB := vbFormulaVal_mem hc.1 (e := ![s, vbCheck o k, cohenRealsSetName e o])
    (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact hs; exact hkVB; exact hA])
    (fun a ↦ Empty.elim a) boundedFunction
  have hSubB := vbFormulaVal_mem hc.1 (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) subForm
  have hAntLe : ⟨e ‘ q, vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o]
      Empty.elim φEq⟩ₖ ∈ booleanOrder B M C z := by
    change ⟨e ‘ q, M ‘ ⟨vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o]
        Empty.elim (boundedFunction ⇜ ![#0, #2, #3]),
      M ‘ ⟨vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o] Empty.elim subForm,
        vbFormulaVal B J M C z o ![s, t, vbCheck o k, cohenRealsSetName e o]
          Empty.elim totForm⟩ₖ⟩ₖ⟩ₖ ∈
      booleanOrder B M C z
    rw [hFun4, hTotOne, hB.meet_one hSubB]
    exact hB.le_meet hFunB hSubB (hc.mem_carrier hqP) hqFun hqSub
  exact ⟨hqP, hB.order_trans (hc.mem_carrier hqP)
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) φEq)
    (vbEqVal_mem hc.1 hs htVB)
    hAntLe hImpEq⟩

/-- Helper: if `p ⊩ boundedNatural k̇`, then some extension `q ≤_P p` forces `k̇ = ǩ` for some
`k ∈ (ω : V)`. -/
theorem forces_boundedNatural_exists_le_check {e B J M C z o p kDot : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (hp : p ∈ cohenPoset (ω : V)) (hkDot : InBooleanUniverse B kDot)
    (hNat : Forces e (cohenPoset (ω : V)) B J M C z o p ![kDot] Empty.elim boundedNatural) :
    ∃ q ∈ cohenPoset (ω : V), p ⊆ q ∧ ∃ k ∈ (ω : V),
      ⟨e ‘ q, vbEqVal B J M C z kDot (vbCheck o k)⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hPO := cohenOrder_isPartialOrderOn (ω : V)
  have hOrdLe : ⟨vbFormulaVal B J M C z o ![kDot] Empty.elim boundedNatural,
      vbFormulaVal B J M C z o ![kDot] Empty.elim IsOrdinal.dfn⟩ₖ ∈ booleanOrder B M C z := by
    have hEq1 :
        vbFormulaVal B J M C z o ![kDot] Empty.elim
          (Rew.bind ![#0] Empty.elim ▹ IsOrdinal.dfn) =
        vbFormulaVal B J M C z o ![kDot] Empty.elim IsOrdinal.dfn := by
      have hSub := vbFormulaVal_substs (B := B) (j := J) (m := M) (c := C) (z := z) (o := o)
        ![kDot] Empty.elim ![#0] IsOrdinal.dfn
      have hVec :
          (fun i : Fin 1 ↦
            (![#0] i : Semiterm ℒₛₑₜ Empty 1).val (M := V) ![kDot] Empty.elim) =
          ![kDot] := by funext i; fin_cases i; rfl
      rw [hVec] at hSub
      exact hSub
    have hOrdB := vbFormulaVal_mem hc.1 (e := ![kDot]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i; exact hkDot) (fun a ↦ Empty.elim a) IsOrdinal.dfn
    have hRestB := vbFormulaVal_mem hc.1 (e := ![kDot]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i; exact hkDot) (fun a ↦ Empty.elim a)
      (boundedZeroOrSuccessorGraph #0 ⋏ membershipBall #0 (boundedZeroOrSuccessorGraph #0))
    change ⟨M ‘ ⟨vbFormulaVal B J M C z o ![kDot] Empty.elim
        (Rew.bind ![#0] Empty.elim ▹ IsOrdinal.dfn),
      vbFormulaVal B J M C z o ![kDot] Empty.elim
        (boundedZeroOrSuccessorGraph #0 ⋏ membershipBall #0 (boundedZeroOrSuccessorGraph #0))⟩ₖ,
      vbFormulaVal B J M C z o ![kDot] Empty.elim IsOrdinal.dfn⟩ₖ ∈ booleanOrder B M C z
    rw [hEq1]
    exact hB.meet_le_left hOrdB hRestB
  have hNatB := vbFormulaVal_mem hc.1 (e := ![kDot]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i; exact hkDot) (fun a ↦ Empty.elim a) boundedNatural
  have hOrdB := vbFormulaVal_mem hc.1 (e := ![kDot]) (ε := Empty.elim)
    (fun i ↦ by fin_cases i; exact hkDot) (fun a ↦ Empty.elim a) IsOrdinal.dfn
  have hpOrd : ⟨e ‘ p, vbFormulaVal B J M C z o ![kDot] Empty.elim IsOrdinal.dfn⟩ₖ ∈
      booleanOrder B M C z :=
    hB.order_trans (hc.mem_carrier hp) hNatB hOrdB hNat.2 hOrdLe
  have hJoin := vbOrdinal_isClassJoin_check hc.1 hkDot
  obtain ⟨q, hqP, hqp, α, hαOrd, hqEq⟩ :=
    ((hc.le_classJoin_iff_dense_below hPO hp
      (fun α _ ↦ vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB α)) hJoin).mp hpOrd)
      p hp (hPO.2.1 p hp)
  have hαVB := vbCheck_inBooleanUniverse hB α
  have hqNat : ⟨e ‘ q, vbFormulaVal B J M C z o ![vbCheck o α] Empty.elim boundedNatural⟩ₖ ∈
      booleanOrder B M C z := by
    have hqNatDot := (forces_of_le hc (fun i ↦ by fin_cases i; exact hkDot)
      (fun a ↦ Empty.elim a) hNat hqP hqp).2
    have hCongr := vbFormulaVal_congr_head hc.1 (e := ![]) (ε := Empty.elim)
      (fun i ↦ Fin.elim0 i) (fun a ↦ Empty.elim a) hkDot hαVB boundedNatural
    have hVec1 : (kDot :> (![] : Fin 0 → V)) = ![kDot] := by funext i; fin_cases i; rfl
    have hVec2 : (vbCheck o α :> (![] : Fin 0 → V)) = ![vbCheck o α] := by
      funext i; fin_cases i; rfl
    rw [hVec1, hVec2] at hCongr
    have hNatαB := vbFormulaVal_mem hc.1 (e := ![vbCheck o α]) (ε := Empty.elim)
      (fun i ↦ by fin_cases i; exact hαVB) (fun a ↦ Empty.elim a) boundedNatural
    exact hB.order_trans (hc.mem_carrier hqP)
      (hB.meet_mem (vbEqVal_mem hc.1 hkDot hαVB) hNatB) hNatαB
      (hB.le_meet (vbEqVal_mem hc.1 hkDot hαVB) hNatB (hc.mem_carrier hqP) hqEq hqNatDot) hCongr
  have hαω : α ∈ (ω : V) := by
    by_contra hNotω
    have hNotSat : ¬ V ⊧/![α] boundedNatural := fun hSat ↦
      hNotω ((eval_boundedNatural_iff ![α]).mp hSat)
    have hValZ : vbFormulaVal B J M C z o ![vbCheck o α] Empty.elim boundedNatural = z := by
      have hTwo := boundedNatural_membershipBounded.vbFormulaVal_check_twoValued
        hc.1 ![α] Empty.elim
      have hVec : (vbCheck o ∘ ![α]) = ![vbCheck o α] := by funext i; fin_cases i; rfl
      have hE : (vbCheck o ∘ (Empty.elim : Empty → V)) = Empty.elim := funext fun a ↦ Empty.elim a
      rw [hVec, hE] at hTwo
      exact hTwo.2 hNotSat
    rw [hValZ] at hqNat
    exact hc.ne_zero hqP
      (hB.order_antisymm (hc.mem_carrier hqP) hB.zero_mem hqNat (hB.zero_le (hc.mem_carrier hqP)))
  exact ⟨q, hqP, (kpair_mem_cohenOrder_iff.mp hqp).2.2, α, hαω, hqEq⟩

/-- **`Ȧ` is infinite in `V^B`**: `⟦cohenInfiniteForm(Ȧ)⟧^{V^B} = o`. -/
theorem vb_cohenRealsSet_infinite {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o) :
    vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim cohenInfiniteForm = o := by
  have hB := hc.1.1
  have hPO := cohenOrder_isPartialOrderOn (ω : V)
  have hA := cohenRealsSetName_inBooleanUniverse hc
  have h1 : ∀ i : Fin 1, InBooleanUniverse B ((![cohenRealsSetName e o] : Fin 1 → V) i) :=
    fun i ↦ by fin_cases i; exact hA
  unfold cohenInfiniteForm
  rw [vbFormulaVal_all_eq_one_iff hc.1 h1 (fun a ↦ Empty.elim a)]
  intro kDot hkDot
  have h2 : ∀ i : Fin 2, InBooleanUniverse B ((kDot :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hkDot h1 i
  rw [vbFormulaVal_imp_eq_one_iff hc.1 h2 (fun a ↦ Empty.elim a)]
  let innerK : Semisentence ℒₛₑₜ 2 :=
    ∀¹ ((boundedFunction ⇜ ![#0, #1, #2]) 🡒
      ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏
        (∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒 ∼(boundedPairMem ⇜ ![#2, #0, #1])))))
  have hInnerB := vbFormulaVal_mem hc.1 (ε := Empty.elim) h2 (fun a ↦ Empty.elim a) innerK
  have hNatB := vbFormulaVal_mem hc.1 (ε := Empty.elim) h2 (fun a ↦ Empty.elim a)
    (boundedNatural ⇜ ![#0])
  apply (hc.2.2.2.2.order_iff hB hNatB hInnerB).mpr
  intro d hdRan hdLe
  obtain ⟨p, hpP, rfl⟩ := function_range_preimage hc.mem_function_carrier hdRan
  have hpNat : Forces e (cohenPoset (ω : V)) B J M C z o p ![kDot] Empty.elim boundedNatural := by
    refine ⟨hpP, ?_⟩
    rw [vbFormulaVal_substs] at hdLe
    have hVec : (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 2).val (M := V)
        (kDot :> ![cohenRealsSetName e o]) Empty.elim) = ![kDot] := by funext i; fin_cases i; rfl
    rwa [hVec] at hdLe
  apply (hc.order_iff_dense_below hPO hpP hInnerB).mpr
  intro q hqP hqp
  have hqNat := forces_of_le hc (fun i ↦ by fin_cases i; exact hkDot)
    (fun a ↦ Empty.elim a) hpNat hqP hqp
  obtain ⟨q₁, hq₁P, hqq₁, k, hkω, hq₁EqK⟩ :=
    forces_boundedNatural_exists_le_check hc hqP hkDot hqNat
  refine ⟨q₁, hq₁P, kpair_mem_cohenOrder_iff.mpr ⟨hq₁P, hqP, hqq₁⟩, ?_⟩
  have hMeetS := vbFormulaVal_all_isClassMeet hc.1 (ε := Empty.elim) h2 (fun a ↦ Empty.elim a)
    ((boundedFunction ⇜ ![#0, #1, #2]) 🡒
      ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏
        (∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒 ∼(boundedPairMem ⇜ ![#2, #0, #1])))))
  apply hMeetS.2.2 (e ‘ q₁) (hc.mem_carrier hq₁P)
  intro s hs
  have h3 : ∀ i : Fin 3, InBooleanUniverse B ((s :> kDot :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hs h2 i
  have hImp3 : Forces e (cohenPoset (ω : V)) B J M C z o q₁ (s :> kDot :> ![cohenRealsSetName e o])
      Empty.elim ((boundedFunction ⇜ ![#0, #1, #2]) 🡒
        ∃¹ (.rel Language.Set.Rel.mem ![#0, #3] ⋏
          (∀¹ (.rel Language.Set.Rel.mem ![#0, #3] 🡒 ∼(boundedPairMem ⇜ ![#2, #0, #1]))))) := by
    rw [forces_imp_iff hc h3 (fun a ↦ Empty.elim a) hq₁P]
    intro r hrP hrq₁ hrFunDot
    have hrFunCheck : Forces e (cohenPoset (ω : V)) B J M C z o r
        ![s, vbCheck o k, cohenRealsSetName e o] Empty.elim boundedFunction := by
      have hrEqK : ⟨e ‘ r, vbEqVal B J M C z kDot (vbCheck o k)⟩ₖ ∈ booleanOrder B M C z :=
        hB.order_trans (hc.mem_carrier hrP) (hc.mem_carrier hq₁P)
          (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k))
          (hc.2.2.1 r hrP q₁ hq₁P hrq₁) hq₁EqK
      have hrFunRaw : ⟨e ‘ r, vbFormulaVal B J M C z o ![s, kDot, cohenRealsSetName e o]
          Empty.elim boundedFunction⟩ₖ ∈ booleanOrder B M C z := by
        have hStep := hrFunDot.2
        rw [vbFormulaVal_substs] at hStep
        have hVec : (fun i : Fin 3 ↦ (![#0, #1, #2] i : Semiterm ℒₛₑₜ Empty 3).val (M := V)
            (s :> kDot :> ![cohenRealsSetName e o]) Empty.elim) =
            ![s, kDot, cohenRealsSetName e o] := by funext i; fin_cases i <;> rfl
        rwa [hVec] at hStep
      have hCongr := vbFormulaVal_congr_update hc.1 (e := ![s, kDot, cohenRealsSetName e o])
        (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact hs; exact hkDot; exact hA])
        (fun a ↦ Empty.elim a) (1 : Fin 3) hkDot (vbCheck_inBooleanUniverse hB k) boundedFunction
      have hUpd1 : Function.update ![s, kDot, cohenRealsSetName e o] (1 : Fin 3) kDot =
          ![s, kDot, cohenRealsSetName e o] := by funext i; fin_cases i <;> rfl
      have hUpd2 : Function.update ![s, kDot, cohenRealsSetName e o] (1 : Fin 3) (vbCheck o k) =
          ![s, vbCheck o k, cohenRealsSetName e o] := by funext i; fin_cases i <;> rfl
      rw [hUpd1, hUpd2] at hCongr
      have hFB1 := vbFormulaVal_mem hc.1 (e := ![s, kDot, cohenRealsSetName e o]) (ε := Empty.elim)
        (fun i ↦ by fin_cases i <;> [exact hs; exact hkDot; exact hA])
        (fun a ↦ Empty.elim a) boundedFunction
      have hFB2 := vbFormulaVal_mem hc.1 (e := ![s, vbCheck o k, cohenRealsSetName e o])
        (ε := Empty.elim)
        (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB k; exact hA])
        (fun a ↦ Empty.elim a) boundedFunction
      exact ⟨hrP, hB.order_trans (hc.mem_carrier hrP)
        (hB.meet_mem (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k)) hFB1) hFB2
        (hB.le_meet (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k)) hFB1
          (hc.mem_carrier hrP) hrEqK hrFunRaw) hCongr⟩
    rw [forces_iff_dense_below hPO hc h3 (fun a ↦ Empty.elim a) hrP]
    intro u huP hur
    have huFun := forces_of_le hc
      (fun i ↦ by fin_cases i <;> [exact hs; exact vbCheck_inBooleanUniverse hB k; exact hA])
      (fun a ↦ Empty.elim a) hrFunCheck huP hur
    obtain ⟨v, hvP, huv, h, hhFun, hvEqS⟩ := forces_exists_eq_cohenSeqName hc huP hkω hs huFun
    have hFinK : IsFinite k := ⟨k, hkω, CardEQ.refl k⟩
    have hFinRan : IsFinite (range h) := by
      have hEqImg : range h = image h k := by
        ext y; simp only [mem_range_iff, mem_image_iff]
        exact ⟨fun ⟨x, hxy⟩ ↦ ⟨x, (mem_of_mem_functions hhFun hxy).1, hxy⟩,
          fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩⟩
      rw [hEqImg]
      exact IsFinite.image_of_mem_function hFinK hhFun (subset_refl k)
    obtain ⟨n₀, hn₀ω, hBound⟩ := hFinRan.bounded_in_omega (range_subset_of_mem_function hhFun)
    have hn₀NotRan : n₀ ∉ range h := fun hIn ↦ mem_irrefl n₀ (hBound n₀ hIn)
    have hanVB := cohenRealName_inBooleanUniverse hc hn₀ω
    have htVB := cohenSeqName_inBooleanUniverse hc hhFun
    refine ⟨v, hvP, kpair_mem_cohenOrder_iff.mpr ⟨hvP, huP, huv⟩, ?_⟩
    apply forces_exs_of_witness hc h3 (fun a ↦ Empty.elim a) hanVB
    have h4 : ∀ i : Fin 4, InBooleanUniverse B
        ((cohenRealName e o n₀ :> s :> kDot :> ![cohenRealsSetName e o]) i) :=
      fun i ↦ Fin.cases hanVB h3 i
    rw [forces_and_iff hc h4 (fun a ↦ Empty.elim a)]
    refine ⟨forces_of_vbFormulaVal_eq_one hc hvP (vbMemVal_cohenRealName_cohenRealsSetName hc hn₀ω),
      ?_⟩
    rw [forces_all_iff hc h4 (fun a ↦ Empty.elim a) hvP]
    intro rDot hrDot
    have h5 : ∀ i : Fin 5, InBooleanUniverse B
        ((rDot :> cohenRealName e o n₀ :> s :> kDot :> ![cohenRealsSetName e o]) i) :=
      fun i ↦ Fin.cases hrDot h4 i
    rw [forces_imp_iff hc h5 (fun a ↦ Empty.elim a) hvP]
    intro w hwP hwv hwMem
    have hwEqK : ⟨e ‘ w, vbEqVal B J M C z kDot (vbCheck o k)⟩ₖ ∈ booleanOrder B M C z := by
      have hwq₁ : ⟨w, q₁⟩ₖ ∈ cohenOrder (ω : V) :=
        hPO.2.2.2 w hwP r hrP q₁ hq₁P
          (kpair_mem_cohenOrder_iff.mpr ⟨hwP, hrP,
            subset_trans (kpair_mem_cohenOrder_iff.mp hur).2.2
              (subset_trans huv (kpair_mem_cohenOrder_iff.mp hwv).2.2)⟩) hrq₁
      exact hB.order_trans (hc.mem_carrier hwP) (hc.mem_carrier hq₁P)
        (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k))
        (hc.2.2.1 w hwP q₁ hq₁P hwq₁) hq₁EqK
    have hwEqS : ⟨e ‘ w, vbEqVal B J M C z s (cohenSeqName e o k h)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans (hc.mem_carrier hwP) (hc.mem_carrier hvP) (vbEqVal_mem hc.1 hs htVB)
        (hc.2.2.1 w hwP v hvP hwv) hvEqS.2
    have hwInKCheck : ⟨e ‘ w, vbMemVal B J M C z rDot (vbCheck o k)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans (hc.mem_carrier hwP)
        (hB.meet_mem (vbMemVal_mem hc.1 hrDot hkDot)
          (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k)))
        (vbMemVal_mem hc.1 hrDot (vbCheck_inBooleanUniverse hB k))
        (hB.le_meet (vbMemVal_mem hc.1 hrDot hkDot)
          (vbEqVal_mem hc.1 hkDot (vbCheck_inBooleanUniverse hB k))
          (hc.mem_carrier hwP) hwMem.2 hwEqK)
        (vbMemVal_congr_right hc.1 hkDot hrDot (vbCheck_inBooleanUniverse hB k))
    rw [forces_neg_iff hc h5 (fun a ↦ Empty.elim a) hwP]
    rintro ⟨w', hw'P, hw'w, hw'Pm⟩
    have hw'InK : ⟨e ‘ w', vbMemVal B J M C z rDot (vbCheck o k)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans (hc.mem_carrier hw'P) (hc.mem_carrier hwP)
        (vbMemVal_mem hc.1 hrDot (vbCheck_inBooleanUniverse hB k))
        (hc.2.2.1 w' hw'P w hwP hw'w) hwInKCheck
    have hJoinK := vbMemVal_isFamilyJoin hc.1 hrDot (vbCheck_inBooleanUniverse hB k)
    have hJoinClass : IsBooleanClassJoin B M C z (fun x ↦ x ∈ domain (vbCheck o k))
        (fun x ↦ M ‘ ⟨vbEqVal B J M C z rDot x, (vbCheck o k) ‘ x⟩ₖ)
        (vbMemVal B J M C z rDot (vbCheck o k)) :=
      ⟨hJoinK.1, hJoinK.2.1, hJoinK.2.2⟩
    obtain ⟨w₂, hw₂P, hw₂w', x, hxDom, hw₂Term⟩ :=
      ((hc.le_classJoin_iff_dense_below hPO hw'P
        (fun x hx ↦ hB.meet_mem (vbEqVal_mem hc.1 hrDot
          (inBooleanUniverse_of_mem_domain (vbCheck_inBooleanUniverse hB k) hx))
          (vbVal_mem_carrier (vbCheck_inBooleanUniverse hB k) hx)) hJoinClass).mp hw'InK)
        w' hw'P (hPO.2.1 w' hw'P)
    obtain ⟨r₀, hr₀k, rfl⟩ := mem_domain_vbCheck_iff.mp hxDom
    rw [vbCheck_apply hxDom, hB.meet_one (vbEqVal_mem hc.1 hrDot (vbCheck_inBooleanUniverse hB r₀))]
      at hw₂Term
    have hw₂EqS : ⟨e ‘ w₂, vbEqVal B J M C z s (cohenSeqName e o k h)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans (hc.mem_carrier hw₂P) (hc.mem_carrier hwP) (vbEqVal_mem hc.1 hs htVB)
        (hc.2.2.1 w₂ hw₂P w hwP (hPO.2.2.2 w₂ hw₂P w' hw'P w hwP hw₂w' hw'w)) hwEqS
    have hw₂Pm : ⟨e ‘ w₂, vbFormulaVal B J M C z o ![s, rDot, cohenRealName e o n₀]
        Empty.elim boundedPairMem⟩ₖ ∈ booleanOrder B M C z := by
      have hStep := (forces_of_le hc h5 (fun a ↦ Empty.elim a) hw'Pm hw₂P hw₂w').2
      rw [vbFormulaVal_substs] at hStep
      have hVec : (fun i : Fin 3 ↦ (![#2, #0, #1] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
          (rDot :> cohenRealName e o n₀ :> s :> kDot :> ![cohenRealsSetName e o]) Empty.elim) =
          ![s, rDot, cohenRealName e o n₀] := by funext i; fin_cases i <;> rfl
      rwa [hVec] at hStep
    have hPm1 : ⟨e ‘ w₂, vbFormulaVal B J M C z o
        ![cohenSeqName e o k h, rDot, cohenRealName e o n₀] Empty.elim boundedPairMem⟩ₖ ∈
        booleanOrder B M C z := by
      have hC := vbFormulaVal_congr_head hc.1 (e := ![rDot, cohenRealName e o n₀])
        (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact hrDot; exact hanVB])
        (fun a ↦ Empty.elim a) hs htVB boundedPairMem
      have hV1 : (s :> ![rDot, cohenRealName e o n₀]) = ![s, rDot, cohenRealName e o n₀] := by
        funext i; fin_cases i <;> rfl
      have hV2 : (cohenSeqName e o k h :> ![rDot, cohenRealName e o n₀]) =
          ![cohenSeqName e o k h, rDot, cohenRealName e o n₀] := by funext i; fin_cases i <;> rfl
      rw [hV1, hV2] at hC
      have hB1 := vbFormulaVal_mem hc.1 (e := ![s, rDot, cohenRealName e o n₀]) (ε := Empty.elim)
        (fun i ↦ by fin_cases i <;> [exact hs; exact hrDot; exact hanVB])
        (fun a ↦ Empty.elim a) boundedPairMem
      have hB2 := vbFormulaVal_mem hc.1 (e := ![cohenSeqName e o k h, rDot, cohenRealName e o n₀])
        (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact htVB; exact hrDot; exact hanVB])
        (fun a ↦ Empty.elim a) boundedPairMem
      exact hB.order_trans (hc.mem_carrier hw₂P)
        (hB.meet_mem (vbEqVal_mem hc.1 hs htVB) hB1) hB2
        (hB.le_meet (vbEqVal_mem hc.1 hs htVB) hB1 (hc.mem_carrier hw₂P) hw₂EqS hw₂Pm) hC
    have hPm2 : ⟨e ‘ w₂, vbFormulaVal B J M C z o
        ![cohenSeqName e o k h, vbCheck o r₀, cohenRealName e o n₀] Empty.elim boundedPairMem⟩ₖ ∈
        booleanOrder B M C z := by
      have hC := vbFormulaVal_congr_update hc.1
        (e := ![cohenSeqName e o k h, rDot, cohenRealName e o n₀]) (ε := Empty.elim)
        (fun i ↦ by fin_cases i <;> [exact htVB; exact hrDot; exact hanVB])
        (fun a ↦ Empty.elim a) (1 : Fin 3) hrDot (vbCheck_inBooleanUniverse hB r₀) boundedPairMem
      have hUpd1 : Function.update ![cohenSeqName e o k h, rDot, cohenRealName e o n₀] (1 : Fin 3)
          rDot = ![cohenSeqName e o k h, rDot, cohenRealName e o n₀] := by
        funext i; fin_cases i <;> rfl
      have hUpd2 : Function.update ![cohenSeqName e o k h, rDot, cohenRealName e o n₀] (1 : Fin 3)
          (vbCheck o r₀) = ![cohenSeqName e o k h, vbCheck o r₀, cohenRealName e o n₀] := by
        funext i; fin_cases i <;> rfl
      rw [hUpd1, hUpd2] at hC
      have hB2 := vbFormulaVal_mem hc.1 (e := ![cohenSeqName e o k h, rDot, cohenRealName e o n₀])
        (ε := Empty.elim) (fun i ↦ by fin_cases i <;> [exact htVB; exact hrDot; exact hanVB])
        (fun a ↦ Empty.elim a) boundedPairMem
      have hB3 := vbFormulaVal_mem hc.1
        (e := ![cohenSeqName e o k h, vbCheck o r₀, cohenRealName e o n₀]) (ε := Empty.elim)
        (fun i ↦ by
          fin_cases i <;> [exact htVB; exact vbCheck_inBooleanUniverse hB r₀; exact hanVB])
        (fun a ↦ Empty.elim a) boundedPairMem
      exact hB.order_trans (hc.mem_carrier hw₂P)
        (hB.meet_mem (vbEqVal_mem hc.1 hrDot (vbCheck_inBooleanUniverse hB r₀)) hB2) hB3
        (hB.le_meet (vbEqVal_mem hc.1 hrDot (vbCheck_inBooleanUniverse hB r₀)) hB2
          (hc.mem_carrier hw₂P) hw₂Term hPm1) hC
    rw [vb_boundedPairMem_cohenSeqName_eq_zero_of_not_mem_range hc hhFun hn₀ω hn₀NotRan] at hPm2
    exact hc.ne_zero hw₂P
      (hB.order_antisymm (hc.mem_carrier hw₂P) hB.zero_mem hPm2 (hB.zero_le (hc.mem_carrier hw₂P)))
  exact hImp3.2

end SequencePinningAndInfiniteness

/-! ### Part 4: Main Pure-`ZF` Symmetry Theorem in `V^B` -/

section MainSymmetryTheorem
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem forces_congr_head {e P R B J M C z o p x y : V} {n : ℕ}
    {eᵥ : Fin n → V} {φ : Semisentence ℒₛₑₜ (n + 1)}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i))
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hp : p ∈ P)
    (hEq : ⟨e ‘ p, vbEqVal B J M C z x y⟩ₖ ∈ booleanOrder B M C z)
    (hOld : Forces e P B J M C z o p (x :> eᵥ) Empty.elim φ) :
    Forces e P B J M C z o p (y :> eᵥ) Empty.elim φ := by
  have hB := hc.1.1
  have hCongr := vbFormulaVal_congr_head hc.1 (ε := Empty.elim) heᵥ (fun a ↦ Empty.elim a) hx hy φ
  have hB1 := vbFormulaVal_mem hc.1 (e := x :> eᵥ) (ε := Empty.elim)
    (fun i ↦ Fin.cases hx heᵥ i) (fun a ↦ Empty.elim a) φ
  have hB2 := vbFormulaVal_mem hc.1 (e := y :> eᵥ) (ε := Empty.elim)
    (fun i ↦ Fin.cases hy heᵥ i) (fun a ↦ Empty.elim a) φ
  exact ⟨hp, hB.order_trans (hc.mem_carrier hp)
    (hB.meet_mem (vbEqVal_mem hc.1 hx hy) hB1) hB2
    (hB.le_meet (vbEqVal_mem hc.1 hx hy) hB1 (hc.mem_carrier hp) hEq hOld.2) hCongr⟩

/-- Witness extraction from `p₀ ⊩ noUniqueElemOutsideFiniteSeqBody φ (Ȧ)` for an arbitrary
5-ary formula `φ`: produces an extension `p₁₀`, a natural number `k ∈ ω`, a finite index function
`h ∈ ω ^ k`, an index `n₀ ∈ ω \ range h`, and ordinals `ξ, η` such that
`p₁₀ ⊩ cohenUniqSolForm φ (ȧ_{n₀}, Ȧ, cohenSeqName e o k h, ξ̌, η̌)`. -/
private theorem cohen_noOD_extract {e B J M C z o p₀ : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (φ : Semisentence ℒₛₑₜ 5)
    (hp₀ : Forces e (cohenPoset (ω : V)) B J M C z o p₀ ![cohenRealsSetName e o] Empty.elim
      (noUniqueElemOutsideFiniteSeqBody φ)) :
    ∃ p₁₀ ∈ cohenPoset (ω : V), ∃ k ∈ (ω : V), ∃ h ∈ (ω : V) ^ k,
      ∃ n₀ ∈ (ω : V), n₀ ∉ range h ∧ ∃ ξ η : V,
        Forces e (cohenPoset (ω : V)) B J M C z o p₁₀
          ![cohenRealName e o n₀, cohenRealsSetName e o, cohenSeqName e o k h,
            vbCheck o ξ, vbCheck o η] Empty.elim (cohenUniqSolForm φ) := by
  have hB := hc.1.1
  have hPO := cohenOrder_isPartialOrderOn (ω : V)
  have hA := cohenRealsSetName_inBooleanUniverse hc
  have h1 : ∀ i : Fin 1, InBooleanUniverse B ((![cohenRealsSetName e o] : Fin 1 → V) i) :=
    fun i ↦ by fin_cases i; exact hA
  -- Step 1: Unpack `k` and replace `kDot` by `ǩ`.
  obtain ⟨p₁, hp₁P, _, kDot, hkDot, hp₁And⟩ :=
    (forces_exs_iff hPO hc h1 (fun a ↦ Empty.elim a) hp₀.1).mp hp₀ p₀ hp₀.1 (hPO.2.1 p₀ hp₀.1)
  have h2 : ∀ i : Fin 2, InBooleanUniverse B ((kDot :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hkDot h1 i
  obtain ⟨hp₁NatRaw, hp₁ExS⟩ := (forces_and_iff hc h2 (fun a ↦ Empty.elim a)).mp hp₁And
  have hp₁Nat : Forces e (cohenPoset (ω : V)) B J M C z o p₁ ![kDot] Empty.elim boundedNatural := by
    refine ⟨hp₁P, ?_⟩
    have hStep := hp₁NatRaw.2
    rw [vbFormulaVal_substs] at hStep
    have hVec : (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 2).val (M := V)
        (kDot :> ![cohenRealsSetName e o]) Empty.elim) = ![kDot] := by funext i; fin_cases i; rfl
    rwa [hVec] at hStep
  obtain ⟨p₂, hp₂P, hp₁p₂, k, hkω, hp₂EqK⟩ :=
    forces_boundedNatural_exists_le_check hc hp₁P hkDot hp₁Nat
  have hkVB := vbCheck_inBooleanUniverse hB k
  have hp₂AfterK : Forces e (cohenPoset (ω : V)) B J M C z o p₂
      (vbCheck o k :> ![cohenRealsSetName e o]) Empty.elim (cohenAfterKForm φ) :=
    forces_congr_head hc h1 hkDot hkVB hp₂P hp₂EqK
      (forces_of_le hc h2 (fun a ↦ Empty.elim a) hp₁ExS hp₂P
        (kpair_mem_cohenOrder_iff.mpr ⟨hp₂P, hp₁P, hp₁p₂⟩))
  have h2k : ∀ i : Fin 2, InBooleanUniverse B ((vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hkVB h1 i
  -- Step 2: Unpack `s` and pin `sDot = cohenSeqName e o k h`.
  obtain ⟨p₃, hp₃P, _, sDot, hsDot, hp₃And⟩ :=
    (forces_exs_iff hPO hc h2k (fun a ↦ Empty.elim a) hp₂P).mp hp₂AfterK p₂ hp₂P (hPO.2.1 p₂ hp₂P)
  have h3 : ∀ i : Fin 3, InBooleanUniverse B
      ((sDot :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hsDot h2k i
  obtain ⟨hp₃FunRaw, hp₃ExA⟩ := (forces_and_iff hc h3 (fun a ↦ Empty.elim a)).mp hp₃And
  have hp₃Fun : Forces e (cohenPoset (ω : V)) B J M C z o p₃
      ![sDot, vbCheck o k, cohenRealsSetName e o] Empty.elim boundedFunction := by
    refine ⟨hp₃P, ?_⟩
    have hStep := hp₃FunRaw.2
    rw [vbFormulaVal_substs] at hStep
    have hVec : (fun i : Fin 3 ↦ (![#0, #1, #2] i : Semiterm ℒₛₑₜ Empty 3).val (M := V)
        (sDot :> vbCheck o k :> ![cohenRealsSetName e o]) Empty.elim) =
        ![sDot, vbCheck o k, cohenRealsSetName e o] := by funext i; fin_cases i <;> rfl
    rwa [hVec] at hStep
  obtain ⟨p₄, hp₄P, hp₃p₄, h, hhFun, hp₄EqS⟩ :=
    forces_exists_eq_cohenSeqName hc hp₃P hkω hsDot hp₃Fun
  let sH := cohenSeqName e o k h
  have hsHVB := cohenSeqName_inBooleanUniverse hc hhFun
  have hp₄AfterS : Forces e (cohenPoset (ω : V)) B J M C z o p₄
      (sH :> vbCheck o k :> ![cohenRealsSetName e o]) Empty.elim (cohenAfterSForm φ) :=
    forces_congr_head hc h2k hsDot hsHVB hp₄P hp₄EqS.2
      (forces_of_le hc h3 (fun a ↦ Empty.elim a) hp₃ExA hp₄P
        (kpair_mem_cohenOrder_iff.mpr ⟨hp₄P, hp₃P, hp₃p₄⟩))
  have h3s : ∀ i : Fin 3, InBooleanUniverse B
      ((sH :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hsHVB h2k i
  -- Step 3: Unpack `a ∈ Ȧ`, pin `aDot = ȧ_{n₀}`, and verify `n₀ ∉ range h`.
  obtain ⟨p₅, hp₅P, _, aDot, haDot, hp₅And⟩ :=
    (forces_exs_iff hPO hc h3s (fun a ↦ Empty.elim a) hp₄P).mp hp₄AfterS p₄ hp₄P (hPO.2.1 p₄ hp₄P)
  have h4a : ∀ i : Fin 4, InBooleanUniverse B
      ((aDot :> sH :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases haDot h3s i
  obtain ⟨hp₅MemA, hp₅RestA⟩ := (forces_and_iff hc h4a (fun a ↦ Empty.elim a)).mp hp₅And
  obtain ⟨p₆, hp₆P, hp₆p₅, tA, htADom, hp₆EqA⟩ :=
    forces_mem_vbConstOne_exists_le_eq hPO hc
      (fun t ht ↦ by
        obtain ⟨n, hn, rfl⟩ := mem_cohenRealsDom_iff.mp ht
        exact cohenRealName_inBooleanUniverse hc hn) hp₅P haDot hp₅MemA.2
  obtain ⟨n₀, hn₀ω, rfl⟩ := mem_cohenRealsDom_iff.mp htADom
  have han₀VB := cohenRealName_inBooleanUniverse hc hn₀ω
  have hp₆AfterA : Forces e (cohenPoset (ω : V)) B J M C z o p₆
      (cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o]) Empty.elim
      (cohenAfterAForm φ) :=
    forces_congr_head hc h3s haDot han₀VB hp₆P hp₆EqA
      (forces_of_le hc h4a (fun a ↦ Empty.elim a) hp₅RestA hp₆P hp₆p₅)
  have h4n : ∀ i : Fin 4, InBooleanUniverse B
      ((cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases han₀VB h3s i
  obtain ⟨hp₆NotInS, hp₆ExΞ⟩ := (forces_and_iff hc h4n (fun a ↦ Empty.elim a)).mp hp₆AfterA
  have hn₀NotRan : n₀ ∉ range h := by
    intro hIn
    obtain ⟨r, hrk, hhrEq⟩ := function_range_preimage hhFun hIn
    have hInstR := (forces_all_iff hc h4n (fun a ↦ Empty.elim a) hp₆P).mp hp₆NotInS
      (vbCheck o r) (vbCheck_inBooleanUniverse hB r)
    have h5r : ∀ i : Fin 5, InBooleanUniverse B
        ((vbCheck o r :> cohenRealName e o n₀ :> sH :> vbCheck o k :>
          ![cohenRealsSetName e o]) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB r) h4n i
    have hNegPm := (forces_imp_iff hc h5r (fun a ↦ Empty.elim a) hp₆P).mp hInstR
      p₆ hp₆P (hPO.2.1 p₆ hp₆P)
      (forces_of_vbFormulaVal_eq_one hc hp₆P (vbMemVal_vbCheck_of_mem hc.1 hrk))
    have hPosPm : Forces e (cohenPoset (ω : V)) B J M C z o p₆
        (vbCheck o r :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o])
        Empty.elim (boundedPairMem ⇜ ![#2, #0, #1]) := by
      apply forces_of_vbFormulaVal_eq_one hc hp₆P
      rw [vbFormulaVal_substs]
      have hVec : (fun i : Fin 3 ↦ (![#2, #0, #1] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
          (vbCheck o r :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o])
          Empty.elim) = ![sH, vbCheck o r, cohenRealName e o (h ‘ r)] := by
        funext i; fin_cases i <;> [rfl; rfl; exact congrArg (cohenRealName e o) hhrEq.symm]
      rw [hVec]
      exact vb_boundedPairMem_cohenSeqName_eq_one hc hhFun hrk
    exact not_forces_and_forces_neg hc h5r (fun a ↦ Empty.elim a) ⟨hPosPm, hNegPm⟩
  -- Step 4: Unpack ordinals `ξ` and `η` and pin them to check names `ξ̌, η̌`.
  obtain ⟨p₇, hp₇P, _, ξDot, hξDot, hp₇And⟩ :=
    (forces_exs_iff hPO hc h4n (fun a ↦ Empty.elim a) hp₆P).mp hp₆ExΞ p₆ hp₆P (hPO.2.1 p₆ hp₆P)
  have h5ξ : ∀ i : Fin 5, InBooleanUniverse B
      ((ξDot :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hξDot h4n i
  obtain ⟨hp₇OrdΞ, hp₇ExΗ⟩ := (forces_and_iff hc h5ξ (fun a ↦ Empty.elim a)).mp hp₇And
  have hp₇OrdΞ' : ⟨e ‘ p₇, vbFormulaVal B J M C z o ![ξDot] Empty.elim IsOrdinal.dfn⟩ₖ ∈
      booleanOrder B M C z := by
    have hStep := hp₇OrdΞ.2
    rw [vbFormulaVal_substs] at hStep
    have hVec : (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 5).val (M := V)
        (ξDot :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o])
        Empty.elim) = ![ξDot] := by funext i; fin_cases i; rfl
    rwa [hVec] at hStep
  obtain ⟨p₈, hp₈P, hp₈p₇, ξ, _, hp₈EqΞ⟩ :=
    ((hc.le_classJoin_iff_dense_below hPO hp₇P
      (fun α _ ↦ vbEqVal_mem hc.1 hξDot (vbCheck_inBooleanUniverse hB α))
      (vbOrdinal_isClassJoin_check hc.1 hξDot)).mp hp₇OrdΞ') p₇ hp₇P (hPO.2.1 p₇ hp₇P)
  have hξVB := vbCheck_inBooleanUniverse hB ξ
  have hp₈AfterΞ : Forces e (cohenPoset (ω : V)) B J M C z o p₈
      (vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o])
      Empty.elim (cohenAfterXiForm φ) :=
    forces_congr_head hc h4n hξDot hξVB hp₈P hp₈EqΞ
      (forces_of_le hc h5ξ (fun a ↦ Empty.elim a) hp₇ExΗ hp₈P hp₈p₇)
  have h5c : ∀ i : Fin 5, InBooleanUniverse B
      ((vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :> ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hξVB h4n i
  obtain ⟨p₉, hp₉P, _, ηDot, hηDot, hp₉And⟩ :=
    (forces_exs_iff hPO hc h5c (fun a ↦ Empty.elim a) hp₈P).mp hp₈AfterΞ p₈ hp₈P (hPO.2.1 p₈ hp₈P)
  have h6η : ∀ i : Fin 6, InBooleanUniverse B
      ((ηDot :> vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :>
        ![cohenRealsSetName e o]) i) :=
    fun i ↦ Fin.cases hηDot h5c i
  obtain ⟨hp₉OrdΗ, hp₉UniqRaw⟩ := (forces_and_iff hc h6η (fun a ↦ Empty.elim a)).mp hp₉And
  have hp₉OrdΗ' : ⟨e ‘ p₉, vbFormulaVal B J M C z o ![ηDot] Empty.elim IsOrdinal.dfn⟩ₖ ∈
      booleanOrder B M C z := by
    have hStep := hp₉OrdΗ.2
    rw [vbFormulaVal_substs] at hStep
    have hVec : (fun i : Fin 1 ↦ (![#0] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        (ηDot :> vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :>
          ![cohenRealsSetName e o]) Empty.elim) = ![ηDot] := by funext i; fin_cases i; rfl
    rwa [hVec] at hStep
  obtain ⟨p₁₀, hp₁₀P, hp₁₀p₉, η, _, hp₁₀EqΗ⟩ :=
    ((hc.le_classJoin_iff_dense_below hPO hp₉P
      (fun α _ ↦ vbEqVal_mem hc.1 hηDot (vbCheck_inBooleanUniverse hB α))
      (vbOrdinal_isClassJoin_check hc.1 hηDot)).mp hp₉OrdΗ') p₉ hp₉P (hPO.2.1 p₉ hp₉P)
  have hηVB := vbCheck_inBooleanUniverse hB η
  have hp₁₀Eta : Forces e (cohenPoset (ω : V)) B J M C z o p₁₀
      (vbCheck o η :> vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :>
        ![cohenRealsSetName e o]) Empty.elim (cohenAfterEtaForm φ) :=
    forces_congr_head hc h5c hηDot hηVB hp₁₀P hp₁₀EqΗ
      (forces_of_le hc h6η (fun a ↦ Empty.elim a) hp₉UniqRaw hp₁₀P hp₁₀p₉)
  have hSub : vbFormulaVal B J M C z o
      (vbCheck o η :> vbCheck o ξ :> cohenRealName e o n₀ :> sH :> vbCheck o k :>
        ![cohenRealsSetName e o]) Empty.elim (cohenAfterEtaForm φ) =
      vbFormulaVal B J M C z o
        ![cohenRealName e o n₀, cohenRealsSetName e o, sH, vbCheck o ξ, vbCheck o η] Empty.elim
        (cohenUniqSolForm φ) := by
    unfold cohenAfterEtaForm
    rw [vbFormulaVal_substs]
    congr 1; funext i; fin_cases i <;> rfl
  exact ⟨p₁₀, hp₁₀P, k, hkω, h, hhFun, n₀, hn₀ω, hn₀NotRan, ξ, η, hp₁₀P, hSub ▸ hp₁₀Eta.2⟩

/-- **General Symmetry Contradiction in `V^B` (pure `ZF`, choice-free)** for any 5-ary first-order
formula `φ(x, A, s, ξ, η)`: `⟦noUniqueElemOutsideFiniteSeqForm φ (Ȧ)⟧^{V^B} = o`. -/
theorem vb_cohen_noUniqueElemOutsideFiniteSeq {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o)
    (φ : Semisentence ℒₛₑₜ 5) :
    vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
      (noUniqueElemOutsideFiniteSeqForm φ) = o := by
  have hB := hc.1.1
  have hPO := cohenOrder_isPartialOrderOn (ω : V)
  have hA := cohenRealsSetName_inBooleanUniverse hc
  have h1 : ∀ i : Fin 1, InBooleanUniverse B ((![cohenRealsSetName e o] : Fin 1 → V) i) :=
    fun i ↦ by fin_cases i; exact hA
  unfold noUniqueElemOutsideFiniteSeqForm
  rw [vbFormulaVal_neg hc.1 (ε := Empty.elim) h1 (fun a ↦ Empty.elim a)
    (noUniqueElemOutsideFiniteSeqBody φ)]
  have hExB := vbFormulaVal_mem hc.1 (ε := Empty.elim) h1 (fun a ↦ Empty.elim a)
    (noUniqueElemOutsideFiniteSeqBody φ)
  suffices hZero : vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
      (noUniqueElemOutsideFiniteSeqBody φ) = z by
    rw [hZero, hB.compl_zero]
  by_contra hNeZ
  obtain ⟨p₀, hp₀P, hp₀Le⟩ := hc.exists_poset_le hExB hNeZ
  obtain ⟨p₁₀, hp₁₀P, k, hkω, h, hhFun, n₀, hn₀ω, hn₀NotRan, ξ, η, hp₁₀Uniq⟩ :=
    cohen_noOD_extract hc φ ⟨hp₀P, hp₀Le⟩
  let sH := cohenSeqName e o k h
  have han₀VB := cohenRealName_inBooleanUniverse hc hn₀ω
  have hsHVB := cohenSeqName_inBooleanUniverse hc hhFun
  have hξVB := vbCheck_inBooleanUniverse hB ξ
  have hηVB := vbCheck_inBooleanUniverse hB η
  -- Choose `m₀ ∈ ω` fresh for `{n₀} ∪ range h ∪ π₁[domain p₁₀]`.
  obtain ⟨_, hp₁₀Fin, hp₁₀Dom, _⟩ := mem_cohenPoset_iff.mp hp₁₀P
  obtain ⟨proj₁, hProj₁Fun, hProj₁Graph⟩ := graph_exists_mem_function_of_definableFunction
    (domain p₁₀) (ω : V) kpair.π₁ (by definability) (fun t ht ↦ by
      obtain ⟨i, hi, _, _, rfl⟩ := mem_prod_iff.mp (hp₁₀Dom t ht)
      simpa using hi)
  let Sdom := image proj₁ (domain p₁₀)
  have hSdomFin : IsFinite Sdom := IsFinite.image_of_mem_function hp₁₀Fin hProj₁Fun (subset_refl _)
  have hSdomω : Sdom ⊆ (ω : V) := fun y hy ↦
    range_subset_of_mem_function hProj₁Fun y
      ((mem_image_iff.mp hy).elim fun _ hx ↦ mem_range_of_kpair_mem hx.2)
  have hRanHFin : IsFinite (range h) := by
    have hEqImg : range h = image h k := by
      ext y; simp only [mem_range_iff, mem_image_iff]
      exact ⟨fun ⟨x, hxy⟩ ↦ ⟨x, (mem_of_mem_functions hhFun hxy).1, hxy⟩,
        fun ⟨x, _, hxy⟩ ↦ ⟨x, hxy⟩⟩
    rw [hEqImg]
    exact IsFinite.image_of_mem_function ⟨k, hkω, CardEQ.refl k⟩ hhFun (subset_refl k)
  let F : V := ({n₀} : V) ∪ (range h ∪ Sdom)
  have hFFin : IsFinite F := (IsFinite.singleton n₀).union (hRanHFin.union hSdomFin)
  have hFω : F ⊆ (ω : V) := by
    intro y hy
    rcases mem_union_iff.mp hy with h1' | h2'
    · rwa [mem_singleton_iff.mp h1']
    · rcases mem_union_iff.mp h2' with h3' | h4'
      · exact range_subset_of_mem_function hhFun y h3'
      · exact hSdomω y h4'
  obtain ⟨m₀, hm₀ω, hFBound⟩ := hFFin.bounded_in_omega hFω
  have hm₀NotF : m₀ ∉ F := fun hIn ↦ mem_irrefl m₀ (hFBound m₀ hIn)
  have hNeNM : n₀ ≠ m₀ := fun hEq ↦
    hm₀NotF (mem_union_iff.mpr (Or.inl (mem_singleton_iff.mpr hEq.symm)))
  have hm₀NotRan : m₀ ∉ range h := fun hIn ↦
    hm₀NotF (mem_union_iff.mpr (Or.inr (mem_union_iff.mpr (Or.inl hIn))))
  have hm₀Fresh : ∀ j ∈ (ω : V), ⟨m₀, j⟩ₖ ∉ domain p₁₀ := by
    intro j _ hIn
    apply hm₀NotF
    apply mem_union_iff.mpr; right; apply mem_union_iff.mpr; right
    exact mem_image_iff.mpr ⟨⟨m₀, j⟩ₖ, hIn, (hProj₁Graph ⟨m₀, j⟩ₖ hIn m₀).mpr (by simp)⟩
  -- Apply the transposition automorphism `σ = cohenSwapPosetAuto n₀ m₀` and its Boolean lift `π`.
  have hσ := cohenSwapPosetAuto_isPosetAutomorphism hn₀ω hm₀ω
  obtain ⟨π, ⟨hπ, hCommRaw⟩, _⟩ :=
    hc.existsUnique_automorphism_of_posetAutomorphism hPO hσ
  have hComm (p : V) (hp : p ∈ cohenPoset (ω : V)) :
      π ‘ (e ‘ p) = e ‘ (cohenSwapCond n₀ m₀ p) := by
    rw [hCommRaw p hp, cohenSwapPosetAuto_apply hn₀ω hm₀ω hp]
  have hParam5 : ∀ i : Fin 5, InBooleanUniverse B
      ((![cohenRealName e o n₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η] : Fin 5 → V) i) :=
    fun i ↦ by fin_cases i <;> [exact han₀VB; exact hA; exact hsHVB; exact hξVB; exact hηVB]
  have hp₁₀SwapRaw := (forces_vbAuto_iff hc hσ hπ hCommRaw hp₁₀P hParam5
    (fun a ↦ Empty.elim a)).mp hp₁₀Uniq
  have hAutoVec : vbAuto π ∘ ![cohenRealName e o n₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η] =
      ![cohenRealName e o m₀, cohenRealsSetName e o, sH, vbCheck o ξ, vbCheck o η] := by
    funext i
    fin_cases i
    · change vbAuto π (cohenRealName e o n₀) = cohenRealName e o m₀
      rw [vbAuto_cohenRealName hc hπ hn₀ω hm₀ω hn₀ω hComm, omegaSwap_left]
    · exact vbAuto_cohenRealsSetName hc hπ hn₀ω hm₀ω hComm
    · exact vbAuto_cohenSeqName_of_not_mem_range hc hπ hn₀ω hm₀ω hhFun hn₀NotRan hm₀NotRan hComm
    · exact vbAuto_check hB hπ ξ
    · exact vbAuto_check hB hπ η
  have hAutoE : vbAuto π ∘ (Empty.elim : Empty → V) = Empty.elim := funext fun a ↦ Empty.elim a
  rw [cohenSwapPosetAuto_apply hn₀ω hm₀ω hp₁₀P, hAutoVec, hAutoE] at hp₁₀SwapRaw
  -- Take the common lower bound `r = p₁₀ ∪ cohenSwapCond n₀ m₀ p₁₀ ∈ cohenPoset ω`.
  let r := p₁₀ ∪ cohenSwapCond n₀ m₀ p₁₀
  have hrP : r ∈ cohenPoset (ω : V) := cohenSwapCond_union_mem_cohenPoset hn₀ω hm₀ω hp₁₀P hm₀Fresh
  have hrLe1 : ⟨r, p₁₀⟩ₖ ∈ cohenOrder (ω : V) :=
    kpair_mem_cohenOrder_iff.mpr ⟨hrP, hp₁₀P, subset_union_left _ _⟩
  have hrLe2 : ⟨r, cohenSwapCond n₀ m₀ p₁₀⟩ₖ ∈ cohenOrder (ω : V) :=
    kpair_mem_cohenOrder_iff.mpr ⟨hrP, cohenSwapCond_mem_cohenPoset hn₀ω hm₀ω hp₁₀P,
      subset_union_right _ _⟩
  have ham₀VB := cohenRealName_inBooleanUniverse hc hm₀ω
  have hParam5M : ∀ i : Fin 5, InBooleanUniverse B
      ((![cohenRealName e o m₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η] : Fin 5 → V) i) :=
    fun i ↦ by fin_cases i <;> [exact ham₀VB; exact hA; exact hsHVB; exact hξVB; exact hηVB]
  have hrUniqN := forces_of_le hc hParam5 (fun a ↦ Empty.elim a) hp₁₀Uniq hrP hrLe1
  have hrUniqM := forces_of_le hc hParam5M (fun a ↦ Empty.elim a) hp₁₀SwapRaw hrP hrLe2
  -- Instantiate both uniqueness biconditionals at `x := cohenRealName e o n₀`.
  have hrInstN := (forces_all_iff hc hParam5 (fun a ↦ Empty.elim a) hrP).mp hrUniqN
    (cohenRealName e o n₀) han₀VB
  have hrInstM := (forces_all_iff hc hParam5M (fun a ↦ Empty.elim a) hrP).mp hrUniqM
    (cohenRealName e o n₀) han₀VB
  have h6N : ∀ i : Fin 6, InBooleanUniverse B
      ((cohenRealName e o n₀ :> ![cohenRealName e o n₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η]) i) := fun i ↦ Fin.cases han₀VB hParam5 i
  have h6M : ∀ i : Fin 6, InBooleanUniverse B
      ((cohenRealName e o n₀ :> ![cohenRealName e o m₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η]) i) := fun i ↦ Fin.cases han₀VB hParam5M i
  have hrNBack := ((forces_and_iff hc h6N (fun a ↦ Empty.elim a)).mp hrInstN).2
  have hrMFwd := ((forces_and_iff hc h6M (fun a ↦ Empty.elim a)).mp hrInstM).1
  have hrPhiN : Forces e (cohenPoset (ω : V)) B J M C z o r
      (cohenRealName e o n₀ :> ![cohenRealName e o n₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η]) Empty.elim (φ ⇜ ![#0, #2, #3, #4, #5]) :=
    (forces_imp_iff hc h6N (fun a ↦ Empty.elim a) hrP).mp hrNBack r hrP (hPO.2.1 r hrP)
      (forces_of_vbFormulaVal_eq_one hc hrP (vbEqVal_refl hc.1 han₀VB))
  have hrPhiM : Forces e (cohenPoset (ω : V)) B J M C z o r
      (cohenRealName e o n₀ :> ![cohenRealName e o m₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η]) Empty.elim (φ ⇜ ![#0, #2, #3, #4, #5]) := by
    refine ⟨hrP, ?_⟩
    have hStep := hrPhiN.2
    rw [vbFormulaVal_substs] at hStep ⊢
    have hVecN : (fun i : Fin 5 ↦ (![#0, #2, #3, #4, #5] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        (cohenRealName e o n₀ :> ![cohenRealName e o n₀, cohenRealsSetName e o, sH,
          vbCheck o ξ, vbCheck o η]) Empty.elim) =
        ![cohenRealName e o n₀, cohenRealsSetName e o, sH, vbCheck o ξ, vbCheck o η] := by
      funext i; fin_cases i <;> rfl
    have hVecM : (fun i : Fin 5 ↦ (![#0, #2, #3, #4, #5] i : Semiterm ℒₛₑₜ Empty 6).val (M := V)
        (cohenRealName e o n₀ :> ![cohenRealName e o m₀, cohenRealsSetName e o, sH,
          vbCheck o ξ, vbCheck o η]) Empty.elim) =
        ![cohenRealName e o n₀, cohenRealsSetName e o, sH, vbCheck o ξ, vbCheck o η] := by
      funext i; fin_cases i <;> rfl
    rw [hVecN] at hStep
    rw [hVecM]
    exact hStep
  have hrEqNM : Forces e (cohenPoset (ω : V)) B J M C z o r
      (cohenRealName e o n₀ :> ![cohenRealName e o m₀, cohenRealsSetName e o, sH,
        vbCheck o ξ, vbCheck o η]) Empty.elim (.rel Language.Set.Rel.eq ![#0, #1]) :=
    (forces_imp_iff hc h6M (fun a ↦ Empty.elim a) hrP).mp hrMFwd r hrP
      (hPO.2.1 r hrP) hrPhiM
  have hrLeZ : ⟨e ‘ r, z⟩ₖ ∈ booleanOrder B M C z := by
    have hStep := hrEqNM.2
    change ⟨e ‘ r, vbEqVal B J M C z (cohenRealName e o n₀) (cohenRealName e o m₀)⟩ₖ ∈
      booleanOrder B M C z at hStep
    rwa [vbEqVal_cohenRealName_eq_zero_of_ne hc hn₀ω hm₀ω hNeNM] at hStep
  exact hc.ne_zero hrP
    (hB.order_antisymm (hc.mem_carrier hrP) hB.zero_mem hrLeZ (hB.zero_le (hc.mem_carrier hrP)))

/-- **Main Symmetry Contradiction in `V^B` (pure `ZF`, choice-free)** for `cohenUniqueElemForm`:
`⟦noODUniqueElemOutsideFiniteSeqForm(Ȧ)⟧^{V^B} = o`. -/
theorem vb_cohen_noODUniqueElemOutsideFiniteSeq {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o) :
    vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
      noODUniqueElemOutsideFiniteSeqForm = o :=
  vb_cohen_noUniqueElemOutsideFiniteSeq hc cohenUniqueElemForm

/-- **Combined `V^B` theorem for Cohen's set of reals `Ȧ` (pure `ZF`)**:
`⟦cohenSymmetricSetForm(Ȧ)⟧^{V^B} = o`, i.e., `Ȧ ⊆ ℘ ω`, `Ȧ` is infinite, and no element of `Ȧ`
outside a finite sequence is uniquely ordinal-definable from `Ȧ` and that sequence. -/
theorem vb_cohenSymmetricSetForm {e B J M C z o : V}
    (hc : IsPosetBooleanCompletion e (cohenPoset (ω : V)) (cohenOrder (ω : V)) B J M C z o) :
    vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim cohenSymmetricSetForm = o := by
  have hB := hc.1.1
  change M ‘ ⟨vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
      cohenRealsSubsetPowerOmegaForm,
    M ‘ ⟨vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim cohenInfiniteForm,
      vbFormulaVal B J M C z o ![cohenRealsSetName e o] Empty.elim
        noODUniqueElemOutsideFiniteSeqForm⟩ₖ⟩ₖ = o
  rw [vb_cohenRealsSet_subset_power_omega hc, vb_cohenRealsSet_infinite hc,
    vb_cohen_noODUniqueElemOutsideFiniteSeq hc, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]

end MainSymmetryTheorem

end FFL.FirstOrder.SetTheory
