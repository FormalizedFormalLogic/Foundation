module

public import Foundation.FirstOrder.SetTheory.Cardinal.Aleph
public import Foundation.FirstOrder.SetTheory.Cardinal.Power
public import Foundation.FirstOrder.SetTheory.Forcing.CCC
public import Foundation.FirstOrder.SetTheory.Forcing.PosetExtension
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Partition.DushnikMiller
public import Mathlib.Tactic.FinCases

/-!
# Preservation of Cofinalities, Cardinals, and ℵ_α Under c.c.c. Forcing

Approximation of functions by countable sets in c.c.c. extensions, preservation of
regular cardinals, cofinalities, all cardinals, and the aleph hierarchy.

## References

- [Jec03, Chapters 14–15]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Preservation of Regular Cardinals, Cardinals, Cofinalities, and `ℵ_α` under c.c.c. Forcing

Given a c.c.c. partial order `(P, R)` (`IsPosetCCC P R`) with complete Boolean completion
`IsPosetBooleanCompletion e P R B J M C z o` over a ground model `V` of `ZFC` (`HasChoice V`), we
prove:

1. **Canonical first-order formulas** (independent of `V`):
   - `boundedLimitOrdinal` (`Δ₀`, `IsLimitOrdinal`),
   - `boundedIsOmega` (`Δ₀`, `x = ω`),
   - `boundedInjection` (`Δ₀`, `h ∈ B ^ A ∧ Injective h`),
   - `boundedStrictIncCofinal` (`Δ₀`, `IsCofinalFunction f κ α` for limit `α`),
   - `isCardinalForm` (`IsCardinal κ`),
   - `isCofinalFunctionForm` (`IsCofinalFunction f α X`),
   - `cofinalityEqForm` (`α = cofinality X`),
   - `isRegularForm` (`IsRegular κ`),
   - `hartogsEqForm` (`α = hartogs X`),
   - `alephEqForm` (`IsOrdinal α ∧ κ = alephValue α`).
2. **c.c.c. Forcing Bounding Lemma** (`forces_boundedFunction_smaller_codomain_of_ccc`):
   for every regular uncountable cardinal `λ`, every `μ <# λ`, every `V^B`-name `f ∈ V^B`, and
   every `p ∈ P` with `p ⊩ boundedFunction(f, μ̌, λ̌)`, there exists `γ ∈ λ` such that
   `p ⊩ boundedFunction(f, μ̌, γ̌)`.
3. **Preservation in `V^B`**:
   - Regular cardinals (`vb_isRegular_omega`, `vb_isRegular_check_of_ccc`),
   - All cardinals (`vb_isCardinal_check_of_ccc`),
   - Hartogs successors of cardinals (`vb_hartogs_check_of_ccc`),
   - Cofinalities of all limit ordinals (`vb_cofinality_check_of_ccc`),
   - All `ℵ_α` values (`vb_alephValue_check_of_ccc`).
4. **Transfer to poset generic extensions `PosetGenericExtension M e B m c z G`**:
   `posetGenericExtension_isRegular_of_ccc`, `posetGenericExtension_isCardinal_of_ccc`,
   `posetGenericExtension_cofinality_of_ccc`, `posetGenericExtension_alephValue_of_ccc`. -/

/-! ### Part 1: Canonical First-Order Formulas for Cardinals, Regularity, Cofinality, and `ℵ_α` -/

/-- `Δ₀` formula characterizing limit ordinals:
`IsOrdinal α ∧ (∃ x ∈ α, x = x) ∧ ∀ x ∈ α, ∃ y ∈ α, x ∈ y`. -/
def boundedLimitOrdinal : Semisentence ℒₛₑₜ 1 :=
  IsOrdinal.dfn ⋏
    membershipBex #0 (Semiformula.rel Language.Eq.eq ![#0, #0]) ⋏
    membershipBall #0 (membershipBex #1 (Semiformula.rel Language.Set.Rel.mem ![#1, #0]))

theorem boundedLimitOrdinal_membershipBounded : IsMembershipBounded boundedLimitOrdinal :=
  .and isOrdinal_membershipBounded
    (.and (.bex #0 (.rel Language.Eq.eq ![#0, #0]))
      (.ball #0 (.bex #1 (.rel Language.Set.Rel.mem ![#1, #0]))))

/-- `Δ₀` formula characterizing `ω`: the least limit ordinal. -/
def boundedIsOmega : Semisentence ℒₛₑₜ 1 :=
  boundedLimitOrdinal ⋏
    membershipBall #0 (∼ (Rew.bind ![#0] Empty.elim ▹ boundedLimitOrdinal))

theorem boundedIsOmega_membershipBounded : IsMembershipBounded boundedIsOmega :=
  .and boundedLimitOrdinal_membershipBounded
    (.ball #0 (.neg (boundedLimitOrdinal_membershipBounded.rew _)))

/-- `Δ₀` formula characterizing an injection `h ∈ B ^ A`. -/
def boundedInjection : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #1
      (membershipBall #2
        (membershipBall #4
          ((boundedPairMemGraph #3 #2 #0 ⋏ boundedPairMemGraph #3 #1 #0) 🡒
            Semiformula.rel Language.Eq.eq ![#2, #1])))

theorem boundedInjection_membershipBounded : IsMembershipBounded boundedInjection :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball #1 (.ball #2 (.ball #4
      (.imp (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))
        (.rel Language.Eq.eq ![#2, #1])))))

/-- `Δ₀` formula characterizing a strictly increasing cofinal map `f ∈ α ^ κ` (for limit `α`). -/
def boundedStrictIncCofinal : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏
    membershipBall #1
      (membershipBall #2
        (Semiformula.rel Language.Set.Rel.mem ![#1, #0] 🡒
          membershipBall #4
            (membershipBall #5
              ((boundedPairMemGraph #4 #3 #1 ⋏ boundedPairMemGraph #4 #2 #0) 🡒
                Semiformula.rel Language.Set.Rel.mem ![#1, #0])))) ⋏
    membershipBall #2
      (membershipBex #2
        (membershipBex #4
          (boundedPairMemGraph #3 #1 #0 ⋏ Semiformula.rel Language.Set.Rel.mem ![#2, #0])))

theorem boundedStrictIncCofinal_membershipBounded : IsMembershipBounded boundedStrictIncCofinal :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and
      (.ball #1 (.ball #2 (.imp (.rel Language.Set.Rel.mem ![#1, #0])
        (.ball #4 (.ball #5 (.imp (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedPairMemGraph_membershipBounded _ _ _))
          (.rel Language.Set.Rel.mem ![#1, #0])))))))
      (.ball #2 (.bex #2 (.bex #4 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.rel Language.Set.Rel.mem ![#2, #0]))))))

/-- Canonical first-order formula for `IsCardinal κ`. -/
def isCardinalForm : Semisentence ℒₛₑₜ 1 :=
  f“κ. !IsOrdinal.dfn κ ∧ ∀ α ∈ κ, ¬ !CardEQ.dfn α κ”

/-- Canonical first-order formula for `IsCofinalFunction f α X`. -/
def isCofinalFunctionForm : Semisentence ℒₛₑₜ 3 :=
  f“f α X. (f ∈ !function.dfn X α ∧ ∀ β ∈ α, ∀ γ ∈ α, β ∈ γ → !value.dfn f β ∈ !value.dfn f γ) ∧
    (!range.dfn f ⊆ X ∧ !sUnion.dfn (!range.dfn f) = X)”

/-- Canonical first-order formula for `α = cofinality X`. -/
def cofinalityEqForm : Semisentence ℒₛₑₜ 2 :=
  f“α X. (!IsOrdinal.dfn α ∧ (∃ f, !isCofinalFunctionForm f α X) ∧
      ∀ ξ, !IsOrdinal.dfn ξ → (∃ g, !isCofinalFunctionForm g ξ X) → α ⊆ ξ) ∨
    ((¬ ∃ ξ, !IsOrdinal.dfn ξ ∧ ∃ f, !isCofinalFunctionForm f ξ X) ∧ !isEmpty α)”

/-- Canonical first-order formula for `IsRegular κ`. -/
def isRegularForm : Semisentence ℒₛₑₜ 1 :=
  f“κ. !cofinalityEqForm κ κ”

/-- Canonical first-order formula for `α = hartogs X`. -/
def hartogsEqForm : Semisentence ℒₛₑₜ 2 :=
  f“α X. !IsOrdinal.dfn α ∧ ¬ !CardLE.dfn α X ∧
    ∀ ξ, !IsOrdinal.dfn ξ → ¬ !CardLE.dfn ξ X → α ⊆ ξ”

/-- Canonical first-order formula for `IsOrdinal α ∧ κ = alephValue α`. -/
def alephEqForm : Semisentence ℒₛₑₜ 2 :=
  f“α κ. !IsOrdinal.dfn α ∧
    ∃ F, !IsFunction.dfn F ∧ !domain.dfn F = !succ.dfn α ∧
      !value.dfn F (!isEmpty) = !isω ∧
      (∀ β ∈ α, !hartogsEqForm (!value.dfn F (!succ.dfn β)) (!value.dfn F β)) ∧
      (∀ γ ∈ !succ.dfn α, !boundedLimitOrdinal γ →
        ∀ y, y ∈ !value.dfn F γ ↔ ∃ β ∈ γ, y ∈ !value.dfn F β) ∧
      !value.dfn F α = κ”

/-- `Δ₀` formula encoding the `Δ₀` portion of an `alephValue` witness function `F ∈ R ^ succ α`:
domain/codomain, `⟨0, ω⟩ₖ ∈ F`, `⟨α, κ⟩ₖ ∈ F`, and the limit-union property on `succ α`. -/
def boundedAlephWitness : Semisentence ℒₛₑₜ 7 :=
  -- Variables: #0 = F, #1 = α, #2 = sα (= succ α), #3 = R, #4 = z (= 0), #5 = w (= ω), #6 = κ
  boundedFunctionGraph #0 #2 #3 ⋏
    boundedPairMemGraph #0 #4 #5 ⋏
    boundedPairMemGraph #0 #1 #6 ⋏
    membershipBall #2
      ((Rew.bind ![#0] Empty.elim ▹ boundedLimitOrdinal) 🡒
        membershipBall #4
          (boundedPairMemGraph #2 #1 #0 🡒
            (membershipBall #0
              (membershipBex #2
                (membershipBex #7 (boundedPairMemGraph #5 #1 #0 ⋏
                  Semiformula.rel Language.Set.Rel.mem ![#2, #0]))) ⋏
            membershipBall #1
              (membershipBall #6
                (boundedPairMemGraph #4 #1 #0 🡒
                  membershipBall #0 (Semiformula.rel Language.Set.Rel.mem ![#0, #3]))))))

theorem boundedAlephWitness_membershipBounded : IsMembershipBounded boundedAlephWitness :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.and (boundedPairMemGraph_membershipBounded _ _ _)
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.ball #2 (.imp (boundedLimitOrdinal_membershipBounded.rew _)
          (.ball #4 (.imp (boundedPairMemGraph_membershipBounded _ _ _)
            (.and
              (.ball #0 (.bex #2 (.bex #7 (.and (boundedPairMemGraph_membershipBounded _ _ _)
                (.rel Language.Set.Rel.mem ![#2, #0])))))
              (.ball #1 (.ball #6 (.imp (boundedPairMemGraph_membershipBounded _ _ _)
                (.ball #0 (.rel Language.Set.Rel.mem ![#0, #3]))))))))))))

section EvalFormulas
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
/-- Evaluation of a `Rew.bind`-substituted `Semisentence ℒₛₑₜ k` in any `SetStructure V`. -/
theorem eval_rew_bind {n k : ℕ}
    (e : Fin n → V) (f : Fin k → Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ k) :
    Semiformula.Eval (M := V) e Empty.elim (Rew.bind f Empty.elim ▹ φ) ↔
      Semiformula.Eval (M := V) (fun i ↦ (f i).val (M := V) e Empty.elim) Empty.elim φ := by
  rw [Semiformula.eval_rew]
  have hE : (Semiterm.val (M := V) e Empty.elim ∘
      ⇑(Rew.bind f Empty.elim) ∘ Semiterm.fvar) = Empty.elim := by
    funext a; exact Empty.elim a
  have hB : (Semiterm.val (M := V) e Empty.elim ∘
      ⇑(Rew.bind f Empty.elim) ∘ Semiterm.bvar) = (fun i ↦ (f i).val (M := V) e Empty.elim) := by
    funext i; rfl
  rw [hB, hE]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem eval_rew_bind₁ {n : ℕ}
    (e : Fin n → V) (t₀ : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ 1) :
    Semiformula.Eval (M := V) e Empty.elim (Rew.bind ![t₀] Empty.elim ▹ φ) ↔
      V ⊧/![t₀.val (M := V) e Empty.elim] φ := by
  rw [eval_rew_bind]
  have h : (fun i : Fin 1 ↦ ((![t₀] : Fin 1 → Semiterm ℒₛₑₜ Empty n) i).val (M := V) e Empty.elim) =
      ![t₀.val (M := V) e Empty.elim] := by funext i; fin_cases i; rfl
  rw [h]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem eval_rew_bind₂ {n : ℕ}
    (e : Fin n → V) (t₀ t₁ : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ 2) :
    Semiformula.Eval (M := V) e Empty.elim (Rew.bind ![t₀, t₁] Empty.elim ▹ φ) ↔
      V ⊧/![t₀.val (M := V) e Empty.elim, t₁.val (M := V) e Empty.elim] φ := by
  rw [eval_rew_bind]
  have h :
      (fun i : Fin 2 ↦
        ((![t₀, t₁] : Fin 2 → Semiterm ℒₛₑₜ Empty n) i).val (M := V) e Empty.elim) =
      ![t₀.val (M := V) e Empty.elim, t₁.val (M := V) e Empty.elim] := by
    funext i; fin_cases i <;> rfl
  rw [h]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] in
@[simp] theorem eval_rew_bind₃ {n : ℕ}
    (e : Fin n → V) (t₀ t₁ t₂ : Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ 3) :
    Semiformula.Eval (M := V) e Empty.elim (Rew.bind ![t₀, t₁, t₂] Empty.elim ▹ φ) ↔
      V ⊧/![t₀.val (M := V) e Empty.elim,
        t₁.val (M := V) e Empty.elim, t₂.val (M := V) e Empty.elim] φ := by
  rw [eval_rew_bind]
  have h :
      (fun i : Fin 3 ↦
        ((![t₀, t₁, t₂] : Fin 3 → Semiterm ℒₛₑₜ Empty n) i).val (M := V) e Empty.elim) =
      ![t₀.val (M := V) e Empty.elim,
        t₁.val (M := V) e Empty.elim, t₂.val (M := V) e Empty.elim] := by
    funext i; fin_cases i <;> rfl
  rw [h]

/-- `ω` is a limit ordinal in pure `Z`. -/
theorem isLimitOrdinal_ω_Z : IsLimitOrdinal (ω : V) :=
  ⟨inferInstance, fun hZero ↦ not_mem_empty (hZero ▸ zero_mem_ω), fun _ hn ↦ ω_succ_closed hn⟩

@[simp] theorem eval_boundedLimitOrdinal_iff (α : V) :
    V ⊧/![α] boundedLimitOrdinal ↔ IsLimitOrdinal α := by
  suffices H : (IsOrdinal α ∧ (∃ x ∈ α, x = x) ∧ ∀ x ∈ α, ∃ y ∈ α, x ∈ y) ↔ IsLimitOrdinal α by
    simpa [boundedLimitOrdinal, Semiformula.Evalb, Tarski.Structure.rel] using H
  constructor
  · rintro ⟨hOrd, ⟨x₀, hx₀, _⟩, hNoMax⟩
    refine ⟨hOrd, fun hZero ↦ not_mem_empty (hZero ▸ hx₀), fun β hβ ↦ ?_⟩
    obtain ⟨y, hy, hβy⟩ := hNoMax β hβ
    have hβOrd : IsOrdinal β := hOrd.of_mem hβ
    have hyOrd : IsOrdinal y := hOrd.of_mem hy
    let : IsOrdinal β := hβOrd
    let : IsOrdinal y := hyOrd
    have hSub : succ β ⊆ y := fun z hz ↦
      (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hβy) (hyOrd.toIsTransitive.transitive _ hβy z)
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact hEq ▸ hy
    · exact hOrd.transitive y hy (succ β) hMem
  · intro hLim
    refine ⟨hLim.1, ?_, fun x hx ↦ ⟨succ x, hLim.succ_mem hx, mem_succ_iff.mpr (Or.inl rfl)⟩⟩
    by_contra hNone
    push Not at hNone
    apply hLim.2.1
    ext x
    simp only [not_mem_empty, iff_false]
    exact fun hx ↦ hNone x hx rfl

@[simp] theorem eval_boundedIsOmega_iff (x : V) :
    V ⊧/![x] boundedIsOmega ↔ x = (ω : V) := by
  suffices H : (IsLimitOrdinal x ∧ ∀ y ∈ x, ¬ IsLimitOrdinal y) ↔ x = (ω : V) by
    simpa [boundedIsOmega, Matrix.constant_eq_singleton] using H
  constructor
  · rintro ⟨hLim, hNoLim⟩
    let : IsOrdinal x := hLim.1
    let : IsOrdinal (ω : V) := inferInstance
    rcases IsOrdinal.mem_trichotomy (α := x) (β := (ω : V)) with hxω | rfl | hωx
    · exfalso
      rcases mem_ω_eq_zero_or_eq_succ hxω with rfl | ⟨n, _, rfl⟩
      · exact hLim.2.1 rfl
      · exact mem_irrefl (succ n) (hLim.2.2 n (mem_succ_self n))
    · rfl
    · exact (hNoLim ω hωx isLimitOrdinal_ω_Z).elim
  · rintro rfl
    refine ⟨isLimitOrdinal_ω_Z, fun y hy hLimY ↦ ?_⟩
    rcases mem_ω_eq_zero_or_eq_succ hy with rfl | ⟨n, _, rfl⟩
    · exact hLimY.2.1 rfl
    · exact mem_irrefl (succ n) (hLimY.2.2 n (mem_succ_self n))

@[simp] theorem eval_isCardinalForm_iff (κ : V) :
    V ⊧/![κ] isCardinalForm ↔ IsCardinal κ := by
  simp [isCardinalForm, IsCardinal]

@[simp] theorem eval_isCofinalFunctionForm_iff (f α X : V) :
    V ⊧/![f, α, X] isCofinalFunctionForm ↔ IsCofinalFunction f α X := by
  simp [isCofinalFunctionForm, IsCofinalFunction, IsStrictIncreasingFunction, IsCofinal]

@[simp] theorem eval_cofinalityEqForm_iff (α X : V) :
    V ⊧/![α, X] cofinalityEqForm ↔ α = cofinality X := by
  rw [cofinality_eq_total_iff]
  suffices H :
      ((IsOrdinal α ∧ (∃ f, IsCofinalFunction f α X) ∧
          ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → α ⊆ ξ) ∨
        (∀ ξ, ¬ IsOrdinal ξ ∨ ∀ f, ¬ IsCofinalFunction f ξ X) ∧ α = ∅) ↔
      ((IsOrdinal α ∧ (∃ f, IsCofinalFunction f α X) ∧
          ∀ ξ, IsOrdinal ξ → (∃ g, IsCofinalFunction g ξ X) → α ⊆ ξ) ∨
        (∀ ξ, IsOrdinal ξ → ∀ f, ¬ IsCofinalFunction f ξ X) ∧ α = ∅) by
    simpa [cofinalityEqForm, HasCofinalFunction, isEmpty_iff_eq_empty] using H
  simp only [← imp_iff_not_or]

@[simp] theorem eval_isRegularForm_iff (κ : V) :
    V ⊧/![κ] isRegularForm ↔ IsRegular κ := by
  simp [isRegularForm, IsRegular, eq_comm]

end EvalFormulas

section EvalFormulasZF
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInjection_iff (h A B : V) :
    V ⊧/![h, A, B] boundedInjection ↔ h ∈ B ^ A ∧ Injective h := by
  suffices H :
      (h ∈ B ^ A ∧ ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ y ∈ B, ⟨x₁, y⟩ₖ ∈ h → ⟨x₂, y⟩ₖ ∈ h → x₁ = x₂) ↔
        h ∈ B ^ A ∧ Injective h by
    simpa [boundedInjection, Semiformula.Evalb, Tarski.Structure.rel] using H
  constructor
  · rintro ⟨hhFun, hInj⟩
    refine ⟨hhFun, fun x₁ x₂ y h₁ h₂ ↦ ?_⟩
    have hx₁ := (mem_of_mem_functions hhFun h₁).1
    have hx₂ := (mem_of_mem_functions hhFun h₂).1
    have hy := (mem_of_mem_functions hhFun h₁).2
    exact hInj x₁ hx₁ x₂ hx₂ y hy h₁ h₂
  · rintro ⟨hhFun, hInj⟩
    exact ⟨hhFun, fun x₁ _ x₂ _ y _ h₁ h₂ ↦ hInj x₁ x₂ y h₁ h₂⟩

theorem eval_boundedStrictIncCofinal_iff {f κ α : V} (hα : IsLimitOrdinal α) :
    V ⊧/![f, κ, α] boundedStrictIncCofinal ↔ IsCofinalFunction f κ α := by
  suffices H :
      (f ∈ α ^ κ ∧
        (∀ β ∈ κ, ∀ γ ∈ κ, β ∈ γ → ∀ a ∈ α, ∀ b ∈ α, ⟨β, a⟩ₖ ∈ f → ⟨γ, b⟩ₖ ∈ f → a ∈ b) ∧
        (∀ z ∈ α, ∃ x ∈ κ, ∃ y ∈ α, ⟨x, y⟩ₖ ∈ f ∧ z ∈ y)) ↔ IsCofinalFunction f κ α by
    simpa [boundedStrictIncCofinal, Semiformula.Evalb, Tarski.Structure.rel] using H
  constructor
  · rintro ⟨hfFun, hInc, hCof⟩
    refine ⟨⟨hfFun, fun β hβ γ hγ hβγ ↦ ?_⟩, ⟨range_subset_of_mem_function hfFun, ?_⟩⟩
    · obtain ⟨a, haα, h1⟩ := exists_of_mem_function hfFun β hβ
      obtain ⟨b, hbα, h2⟩ := exists_of_mem_function hfFun γ hγ
      rw [value_eq_of_kpair_mem hfFun h1, value_eq_of_kpair_mem hfFun h2]
      exact hInc β hβ γ hγ hβγ a haα b hbα h1 h2
    · ext z
      constructor
      · intro hz
        obtain ⟨y, hyRan, hzy⟩ := mem_sUnion_iff.mp hz
        exact hα.1.transitive y (range_subset_of_mem_function hfFun y hyRan) z hzy
      · intro hz
        obtain ⟨x, _, y, _, hxy, hzy⟩ := hCof z hz
        exact mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem hxy, hzy⟩
  · rintro ⟨⟨hfFun, hInc⟩, ⟨_, hUnion⟩⟩
    refine ⟨hfFun, ?_, ?_⟩
    · intro β hβ γ hγ hβγ a _ b _ h1 h2
      rw [← value_eq_of_kpair_mem hfFun h1, ← value_eq_of_kpair_mem hfFun h2]
      exact hInc β hβ γ hγ hβγ
    · intro z hz
      have hzU : z ∈ ⋃ˢ range f := hUnion.symm ▸ hz
      obtain ⟨y, hyRan, hzy⟩ := mem_sUnion_iff.mp hzU
      obtain ⟨x, hxy⟩ := mem_range_iff.mp hyRan
      exact ⟨x, (mem_of_mem_functions hfFun hxy).1, y, (mem_of_mem_functions hfFun hxy).2, hxy, hzy⟩

theorem eval_hartogsEqForm_iff (α X : V) :
    V ⊧/![α, X] hartogsEqForm ↔ α = hartogs X := by
  rw [hartogs_eq_iff]
  simp [hartogsEqForm]

theorem eval_alephEqForm_iff (α κ : V) :
    V ⊧/![α, κ] alephEqForm ↔ IsOrdinal α ∧ κ = aleph α := by
  suffices H :
      (IsOrdinal α ∧ ∃ F, IsFunction F ∧ domain F = succ α ∧ F ‘ ∅ = (ω : V) ∧
        (∀ β ∈ α, F ‘ (succ β) = hartogs (F ‘ β)) ∧
        (∀ γ ∈ succ α, IsLimitOrdinal γ → ∀ y, y ∈ F ‘ γ ↔ ∃ β ∈ γ, y ∈ F ‘ β) ∧
        F ‘ α = κ) ↔ IsOrdinal α ∧ κ = aleph α by
    simpa [alephEqForm, eval_hartogsEqForm_iff, eval_boundedLimitOrdinal_iff] using H
  constructor
  · rintro ⟨hα, F, hFFun, hDom, hZero, hSucc, hLim, hVal⟩
    refine ⟨hα, ?_⟩
    have hAgree : ∀ β : Ordinal V, β.val ∈ succ α → F ‘ β.val = aleph β.val := by
      let P : V → Prop := fun β ↦ β ∈ succ α → F ‘ β = aleph β
      have hP : ℒₛₑₜ-predicate[V] P := by
        let := aleph.definable (V := V)
        unfold P
        definability
      refine transfinite_induction (P := P) hP ?_
      intro β ih hβ
      by_cases hβ0 : β = ⊥
      · subst hβ0
        change F ‘ (0 : V) = aleph (0 : V)
        rw [aleph_zero]
        simpa only [zero_def] using hZero
      · by_cases hS : ∃ δ : Ordinal V, β = δ.succ
        · obtain ⟨δ, rfl⟩ := hS
          have hδα : δ.val ∈ α := by
            rcases mem_succ_iff.mp hβ with hEq | hMem
            · exact hEq ▸ mem_succ_iff.mpr (Or.inl rfl)
            · exact hα.transitive _ hMem _ (mem_succ_iff.mpr (Or.inl rfl))
          have hδMem : δ.val ∈ succ α := mem_succ_iff.mpr (Or.inr hδα)
          have hδlt : δ < δ.succ := Ordinal.lt_def.mpr (mem_succ_iff.mpr (Or.inl rfl))
          let : IsOrdinal δ.val := δ.ordinal
          change F ‘ (succ δ.val) = aleph (succ δ.val)
          rw [hSucc δ.val hδα, ih δ hδlt hδMem, aleph_succ δ.val]
        · have hβLim : IsLimitOrdinal β.val := by
            refine ⟨β.ordinal,
              fun hZ ↦ hβ0 (Ordinal.ext (by simpa [Ordinal.bot_val_eq] using hZ)),
              fun δ hδ ↦ ?_⟩
            have hδOrd : IsOrdinal δ := β.ordinal.of_mem hδ
            let : IsOrdinal δ := hδOrd
            let : IsOrdinal β.val := β.ordinal
            have hSub : succ δ ⊆ β.val := fun z hz ↦
              (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hδ)
                (β.ordinal.toIsTransitive.transitive _ hδ z)
            rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
            · exact (hS ⟨⟨δ, hδOrd⟩, Ordinal.ext hEq.symm⟩).elim
            · exact hMem
          ext y
          rw [hLim β.val hβ hβLim y, mem_aleph_limit_iff hβLim]
          constructor
          · rintro ⟨δ, hδβ, hyF⟩
            have hδOrd : IsOrdinal δ := β.ordinal.of_mem hδβ
            have hδlt : (⟨δ, hδOrd⟩ : Ordinal V) < β := Ordinal.lt_def.mpr hδβ
            have hδSucc : δ ∈ succ α := (IsOrdinal.succ (α := α)).transitive _ hβ _ hδβ
            exact ⟨δ, hδβ, by rwa [← ih ⟨δ, hδOrd⟩ hδlt hδSucc]⟩
          · rintro ⟨δ, hδβ, hyA⟩
            have hδOrd : IsOrdinal δ := β.ordinal.of_mem hδβ
            have hδlt : (⟨δ, hδOrd⟩ : Ordinal V) < β := Ordinal.lt_def.mpr hδβ
            have hδSucc : δ ∈ succ α := (IsOrdinal.succ (α := α)).transitive _ hβ _ hδβ
            exact ⟨δ, hδβ, by rwa [ih ⟨δ, hδOrd⟩ hδlt hδSucc]⟩
    rw [← hVal]
    exact hAgree ⟨α, hα⟩ (mem_succ_iff.mpr (Or.inl rfl))
  · rintro ⟨hα, rfl⟩
    refine ⟨hα, ?_⟩
    let F : V := classFunctionRestriction aleph aleph.definable (succ α)
    have hFFun : IsFunction F := classFunctionRestriction.isFunction aleph aleph.definable (succ α)
    have hFDom : domain F = succ α :=
      domain_classFunctionRestriction aleph aleph.definable (succ α)
    have hFval : ∀ β ∈ succ α, F ‘ β = aleph β := by
      intro β hβ
      exact value_eq_of_kpair_mem hFFun.mem_function
        (kpair_mem_classFunctionRestriction.mpr ⟨hβ, rfl⟩)
    refine ⟨F, hFFun, hFDom, ?_, ?_, ?_, hFval α (mem_succ_iff.mpr (Or.inl rfl))⟩
    · have h0 : (∅ : V) ∈ succ α := by
        let := hα
        rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with h | h | h
        · exact mem_succ_iff.mpr (Or.inr (by simpa [zero_def] using h))
        · exact mem_succ_iff.mpr (Or.inl (by simpa [zero_def] using h))
        · simp [zero_def] at h
      rw [hFval ∅ h0]
      exact aleph_empty
    · intro β hβα
      have hβOrd : IsOrdinal β := hα.of_mem hβα
      have hβS : β ∈ succ α := mem_succ_iff.mpr (Or.inr hβα)
      have hSβS : succ β ∈ succ α := by
        let : IsOrdinal β := hβOrd
        let : IsOrdinal α := hα
        have hSub : succ β ⊆ α := fun z hz ↦
          (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hβα) (hα.toIsTransitive.transitive _ hβα z)
        rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
        · exact mem_succ_iff.mpr (Or.inl hEq)
        · exact mem_succ_iff.mpr (Or.inr hMem)
      let : IsOrdinal β := hβOrd
      rw [hFval (succ β) hSβS, hFval β hβS]
      exact aleph_succ β
    · intro γ hγ hγLim y
      rw [hFval γ hγ, mem_aleph_limit_iff hγLim]
      constructor
      · rintro ⟨β, hβγ, hyβ⟩
        have hβS : β ∈ succ α := (IsOrdinal.succ (α := α)).transitive _ hγ _ hβγ
        exact ⟨β, hβγ, by rwa [hFval β hβS]⟩
      · rintro ⟨β, hβγ, hyF⟩
        have hβS : β ∈ succ α := (IsOrdinal.succ (α := α)).transitive _ hγ _ hβγ
        rw [hFval β hβS] at hyF
        exact ⟨β, hβγ, hyF⟩

end EvalFormulasZF

/-! ### Part 2: Helper `V^B` and Forcing Lemmas for Check Names and Bounded Quantifiers -/

section ForcingHelpers
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Evaluation of a `Rew.bind`-substituted `Semisentence ℒₛₑₜ k` in `V^B`. -/
theorem vbFormulaVal_rew_bind {B J M C z o : V} {n k : ℕ}
    (e : Fin n → V) (f : Fin k → Semiterm ℒₛₑₜ Empty n) (φ : Semisentence ℒₛₑₜ k) :
    vbFormulaVal B J M C z o e Empty.elim (Rew.bind f Empty.elim ▹ φ) =
      vbFormulaVal B J M C z o (fun i ↦ (f i).val (M := V) e Empty.elim) Empty.elim φ := by
  rw [vbFormulaVal_rew]
  have hE :
      (Semiterm.val (M := V) e Empty.elim ∘ ⇑(Rew.bind f Empty.elim) ∘ Semiterm.fvar) =
        Empty.elim := by
    funext a; exact Empty.elim a
  have hB : (Semiterm.val (M := V) e Empty.elim ∘ ⇑(Rew.bind f Empty.elim) ∘ Semiterm.bvar) =
      (fun i ↦ (f i).val (M := V) e Empty.elim) := by
    funext i; rfl
  rw [hB, hE]

/-- Evaluation invariance of `boundedKPairGraph` in `V^B`. -/
theorem vbFormulaVal_boundedKPairGraph {B J M C z o : V} {n : ℕ}
    (e : Fin n → V) (p x y : Semiterm ℒₛₑₜ Empty n) :
    vbFormulaVal B J M C z o e Empty.elim (boundedKPairGraph p x y) =
      vbFormulaVal B J M C z o
        ![p.val (M := V) e Empty.elim, x.val (M := V) e Empty.elim, y.val (M := V) e Empty.elim]
        Empty.elim boundedKPair := by
  simp only [boundedKPair, boundedKPairGraph, boundedDoubletonGraph, boundedSingletonGraph,
    membershipBall, membershipBex,
    vbFormulaVal_and, vbFormulaVal_or, vbFormulaVal_all, vbFormulaVal_exs,
    vbFormulaVal_rel_mem, vbFormulaVal_nrel_mem, vbFormulaVal_rel_eq,
    Semiterm.val_bvar, Semiterm.val_bShift,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- Evaluation invariance of `boundedPairMemGraph` in `V^B`. -/
theorem vbFormulaVal_boundedPairMemGraph {B J M C z o : V} {n : ℕ}
    (e : Fin n → V) (R x y : Semiterm ℒₛₑₜ Empty n) :
    vbFormulaVal B J M C z o e Empty.elim (boundedPairMemGraph R x y) =
      vbFormulaVal B J M C z o
        ![R.val (M := V) e Empty.elim, x.val (M := V) e Empty.elim, y.val (M := V) e Empty.elim]
        Empty.elim (boundedPairMemGraph #0 #1 #2) := by
  simp only [boundedPairMemGraph, boundedKPairGraph, boundedDoubletonGraph, boundedSingletonGraph,
    membershipBall, membershipBex,
    vbFormulaVal_and, vbFormulaVal_or, vbFormulaVal_all, vbFormulaVal_exs,
    vbFormulaVal_rel_mem, vbFormulaVal_nrel_mem, vbFormulaVal_rel_eq,
    Semiterm.val_bvar, Semiterm.val_bShift,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

/-- If every condition `p ∈ P` satisfies `e ‘ p ≤_B b`, then `b = o` (by density of `range e`). -/
theorem IsPosetBooleanCompletion.eq_one_of_forall_poset_le
    {e P R B J M C z o b : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hb : b ∈ B) (hAll : ∀ p ∈ P, ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B M C z) :
    b = o := by
  have hB := hc.1.1
  by_contra hNe
  have hCNe : C ‘ b ≠ z := by
    intro hCZ
    apply hNe
    have h1 : C ‘ (C ‘ b) = C ‘ z := congrArg (C ‘ ·) hCZ
    rw [hB.compl_involutive hb, hB.compl_zero] at h1
    exact h1
  obtain ⟨d, hdRan, hdLe⟩ := hc.2.2.2.2.2.2 (C ‘ b) (hB.compl_mem hb) hCNe
  obtain ⟨p, hpP, hpe⟩ := function_range_preimage hc.2.1 hdRan
  have hpLeC : ⟨e ‘ p, C ‘ b⟩ₖ ∈ booleanOrder B M C z := hpe.symm ▸ hdLe
  exact hc.ne_zero hpP (hB.eq_zero_of_below_complements (hc.mem_carrier hpP) hb (hAll p hpP) hpLeC)

/-- Bounded universal quantification over a check name `X̌` in `V^B`:
`b ≤_B ⟦∀ w ∈ X̌, φ(w)⟧^{V^B}` iff `∀ x ∈ X, b ≤_B ⟦φ(x̌)⟧^{V^B}`. -/
theorem le_vbFormulaVal_membershipBall_check_iff
    {B J M C z o b X : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hb : b ∈ B)
    {n : ℕ} {eᵥ : Fin n → V}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i))
    {t : Semiterm ℒₛₑₜ Empty n} (ht : t.val (M := V) eᵥ Empty.elim = vbCheck o X)
    (φ : Semiformula ℒₛₑₜ Empty (n + 1)) :
    ⟨b, vbFormulaVal B J M C z o eᵥ Empty.elim (membershipBall t φ)⟩ₖ ∈ booleanOrder B M C z ↔
      ∀ x ∈ X, ⟨b, vbFormulaVal B J M C z o (vbCheck o x :> eᵥ) Empty.elim φ⟩ₖ ∈
        booleanOrder B M C z := by
  have hB := hComp.1
  have hMeet := vbFormulaVal_membershipBall_isFamilyMeet hComp (ε := Empty.elim) heᵥ
    (fun a ↦ Empty.elim a) t φ
  dsimp only at hMeet
  rw [ht] at hMeet
  have hTermSimp (x : V) (hx : x ∈ X) :
      J ‘ ⟨C ‘ ((vbCheck o X) ‘ (vbCheck o x)),
        vbFormulaVal B J M C z o (vbCheck o x :> eᵥ) Empty.elim φ⟩ₖ =
      vbFormulaVal B J M C z o (vbCheck o x :> eᵥ) Empty.elim φ := by
    have hMemDom : vbCheck o x ∈ domain (vbCheck o X) := mem_domain_vbCheck_iff.mpr ⟨x, hx, rfl⟩
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o x :> eᵥ) (ε := Empty.elim)
      (fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB x) heᵥ i) (fun a ↦ Empty.elim a) φ
    rw [vbCheck_apply hMemDom, hB.compl_one, hB.join_comm hB.zero_mem hφB, hB.join_zero hφB]
  constructor
  · intro hLe x hx
    have hMemDom : vbCheck o x ∈ domain (vbCheck o X) := mem_domain_vbCheck_iff.mpr ⟨x, hx, rfl⟩
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o x :> eᵥ) (ε := Empty.elim)
      (fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB x) heᵥ i) (fun a ↦ Empty.elim a) φ
    have hBound := hMeet.2.1 (vbCheck o x) hMemDom
    dsimp only at hBound
    rw [hTermSimp x hx] at hBound
    exact hB.order_trans hb hMeet.1 hφB hLe hBound
  · intro hAll
    apply hMeet.2.2 b hb
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_domain_vbCheck_iff.mp hw
    dsimp only
    rw [hTermSimp x hx]
    exact hAll x hx

/-- `⟦∀ w ∈ X̌, φ(w)⟧^{V^B} = o` iff `∀ x ∈ X, ⟦φ(x̌)⟧^{V^B} = o`. -/
theorem vbFormulaVal_membershipBall_check_eq_one_iff
    {B J M C z o X : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    {n : ℕ} {eᵥ : Fin n → V}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i))
    {t : Semiterm ℒₛₑₜ Empty n} (ht : t.val (M := V) eᵥ Empty.elim = vbCheck o X)
    (φ : Semiformula ℒₛₑₜ Empty (n + 1)) :
    vbFormulaVal B J M C z o eᵥ Empty.elim (membershipBall t φ) = o ↔
      ∀ x ∈ X, vbFormulaVal B J M C z o (vbCheck o x :> eᵥ) Empty.elim φ = o := by
  have hB := hComp.1
  have hBallB :=
    vbFormulaVal_mem hComp (ε := Empty.elim) heᵥ (fun a ↦ Empty.elim a) (membershipBall t φ)
  constructor
  · intro hEq x hx
    have hφB := vbFormulaVal_mem hComp (e := vbCheck o x :> eᵥ) (ε := Empty.elim)
      (fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB x) heᵥ i) (fun a ↦ Empty.elim a) φ
    have hLe := (le_vbFormulaVal_membershipBall_check_iff hComp hB.one_mem heᵥ ht φ).mp
      (by rw [hEq]; exact hB.order_refl hB.one_mem) x hx
    exact hB.eq_one_of_one_le hφB hLe
  · intro hAll
    apply hB.eq_one_of_one_le hBallB
    apply (le_vbFormulaVal_membershipBall_check_iff hComp hB.one_mem heᵥ ht φ).mpr
    intro x hx
    rw [hAll x hx]
    exact hB.order_refl hB.one_mem

/-- Forcing a bounded universal quantifier over a check name `X̌`. -/
theorem forces_membershipBall_check_iff
    {e P R B J M C z o p X : V}
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {n : ℕ} {eᵥ : Fin n → V}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i))
    {t : Semiterm ℒₛₑₜ Empty n} (ht : t.val (M := V) eᵥ Empty.elim = vbCheck o X)
    (φ : Semiformula ℒₛₑₜ Empty (n + 1))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ Empty.elim (membershipBall t φ) ↔
      ∀ x ∈ X, Forces e P B J M C z o p (vbCheck o x :> eᵥ) Empty.elim φ := by
  simp only [Forces, hp, true_and]
  exact le_vbFormulaVal_membershipBall_check_iff hc.1 (hc.mem_carrier hp) heᵥ ht φ

/-- In `V^B`, `⟦boundedPairMemGraph f ξ̌ η̌⟧^{V^B} = ‖(⟨ξ, η⟩ₖ)̌ ∈ f‖`. -/
theorem vbFormulaVal_boundedPairMemGraph_check
    {B J M C z o f ξ η : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o)
    (hf : InBooleanUniverse B f) :
    vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η] Empty.elim
        (boundedPairMemGraph #0 #1 #2) =
      vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f := by
  have hB := hComp.1
  have hξV := vbCheck_inBooleanUniverse hB ξ
  have hηV := vbCheck_inBooleanUniverse hB η
  have hPairV := vbCheck_inBooleanUniverse hB ⟨ξ, η⟩ₖ
  have he4 :
      ∀ i : Fin 4,
        InBooleanUniverse B (![f, vbCheck o ξ, vbCheck o η, vbCheck o ⟨ξ, η⟩ₖ] i) := by
    intro i; fin_cases i
    · exact hf
    · exact hξV
    · exact hηV
    · exact hPairV
  have hKPairOne :
      vbFormulaVal B J M C z o ![vbCheck o ⟨ξ, η⟩ₖ, vbCheck o ξ, vbCheck o η] Empty.elim
        boundedKPair = o := by
    have hEval : V ⊧/![⟨ξ, η⟩ₖ, ξ, η] boundedKPair := by
      simp [boundedKPair, eval_boundedKPairGraph_iff]
    have hUp := (boundedKPair_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
      ![⟨ξ, η⟩ₖ, ξ, η] Empty.elim).mp hEval
    have h1 : (vbCheck o ∘ ![⟨ξ, η⟩ₖ, ξ, η]) = ![vbCheck o ⟨ξ, η⟩ₖ, vbCheck o ξ, vbCheck o η] := by
      funext i; fin_cases i <;> rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1, hE] at hUp
  have hKPairOne4 :
      vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η, vbCheck o ⟨ξ, η⟩ₖ] Empty.elim
        (boundedKPairGraph #3 #1 #2) = o := by
    rw [vbFormulaVal_boundedKPairGraph]
    exact hKPairOne
  have hPairMemEq :
      vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η, vbCheck o ⟨ξ, η⟩ₖ] Empty.elim
        (boundedPairMemGraph #0 #1 #2) =
      vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η] Empty.elim
        (boundedPairMemGraph #0 #1 #2) := by
    rw [vbFormulaVal_boundedPairMemGraph]
    rfl
  have hLe1 := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := boundedKPairGraph #3 #1 #2 ⋏ boundedPairMemGraph #0 #1 #2)
    (ψ := Semiformula.rel Language.Set.Rel.mem ![#3, #0])
    (fun M _ _ _ ↦ by
      suffices H : ∀ pM ηM ξM fM : M, pM = ⟨ξM, ηM⟩ₖ → ⟨ξM, ηM⟩ₖ ∈ fM → pM ∈ fM by
        simpa [models_iff, allClosure_succ, Semiformula.Evalb, Tarski.Structure.rel,
          eval_boundedKPairGraph_iff, eval_boundedPairMemGraph_iff] using H
      intro pM ηM ξM fM hpEq hMem
      exact hpEq ▸ hMem)
    he4
  have hLe2 := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := boundedKPairGraph #3 #1 #2 ⋏ Semiformula.rel Language.Set.Rel.mem ![#3, #0])
    (ψ := boundedPairMemGraph #0 #1 #2)
    (fun M _ _ _ ↦ by
      suffices H : ∀ pM ηM ξM fM : M, pM = ⟨ξM, ηM⟩ₖ → pM ∈ fM → ⟨ξM, ηM⟩ₖ ∈ fM by
        simpa [models_iff, allClosure_succ, Semiformula.Evalb, Tarski.Structure.rel,
          eval_boundedKPairGraph_iff, eval_boundedPairMemGraph_iff] using H
      intro pM ηM ξM fM hpEq hMem
      exact hpEq ▸ hMem)
    he4
  have hPMB := vbFormulaVal_mem hComp (ε := Empty.elim)
    (e := ![f, vbCheck o ξ, vbCheck o η])
    (fun i ↦ by fin_cases i <;> assumption) (fun a ↦ Empty.elim a)
    (boundedPairMemGraph #0 #1 #2)
  have hMemB := vbMemVal_mem hComp hPairV hf
  rw [vbFormulaVal_and, hKPairOne4, hPairMemEq] at hLe1 hLe2
  change ⟨M ‘ ⟨o, vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η] Empty.elim
      (boundedPairMemGraph #0 #1 #2)⟩ₖ, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈
    booleanOrder B M C z at hLe1
  change ⟨M ‘ ⟨o, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ,
      vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η] Empty.elim
        (boundedPairMemGraph #0 #1 #2)⟩ₖ ∈ booleanOrder B M C z at hLe2
  rw [hB.meet_comm hB.one_mem hPMB, hB.meet_one hPMB] at hLe1
  rw [hB.meet_comm hB.one_mem hMemB, hB.meet_one hMemB] at hLe2
  exact hB.order_antisymm hPMB hMemB hLe1 hLe2

end ForcingHelpers

/-! ### Part 3: c.c.c. Forcing Bounding Lemma -/

section CCCBoundingHelpers
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Set of conditions `q ∈ P` below `p` forcing `(⟨ξ, η⟩ₖ)̌ ∈ f`. -/
noncomputable def cccWitnessSetAux (e P R B J M C z o O p f ξ η : V) : V :=
  sep P (fun q ↦ ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O)
    (by let := vbMemVal.definable B J M C z; let := vbCheck.definable o; definability)

theorem mem_cccWitnessSetAux_iff {e P R B J M C z o O p f ξ η q : V} :
    q ∈ cccWitnessSetAux e P R B J M C z o O p f ξ η ↔
      q ∈ P ∧ ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O := by
  unfold cccWitnessSetAux
  exact mem_sep_iff

instance cccWitnessSetAux.definable (e P R B J M C z o O p f ξ : V) :
    ℒₛₑₜ-function₁[V] (cccWitnessSetAux e P R B J M C z o O p f ξ) := by
  let := vbMemVal.definable B J M C z
  let := vbCheck.definable o
  have hd : ℒₛₑₜ-relation[V] (fun W η ↦ ∀ q, q ∈ W ↔
      q ∈ P ∧ ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cccWitnessSetAux e P R B J M C z o O p f ξ (v 1) ↔ _
  simp only [mem_ext_iff, mem_cccWitnessSetAux_iff]

/-- Set of possible values `η ∈ λ` that some `q ≤_P p` forces to equal `f(ξ̌)`. -/
noncomputable def cccPossibleValsAux (e P R B J M C z o O p f lam ξ : V) : V :=
  sep lam (fun η ↦ ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O)
    (by let := vbMemVal.definable B J M C z; let := vbCheck.definable o; definability)

theorem mem_cccPossibleValsAux_iff {e P R B J M C z o O p f lam ξ η : V} :
    η ∈ cccPossibleValsAux e P R B J M C z o O p f lam ξ ↔
      η ∈ lam ∧ ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O := by
  unfold cccPossibleValsAux
  exact mem_sep_iff

instance cccPossibleValsAux.definable (e P R B J M C z o O p f lam : V) :
    ℒₛₑₜ-function₁[V] (cccPossibleValsAux e P R B J M C z o O p f lam) := by
  let := vbMemVal.definable B J M C z
  let := vbCheck.definable o
  have hd : ℒₛₑₜ-relation[V] (fun A ξ ↦ ∀ η, η ∈ A ↔
      η ∈ lam ∧ ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧
        ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = cccPossibleValsAux e P R B J M C z o O p f lam (v 1) ↔ _
  simp only [mem_ext_iff, mem_cccPossibleValsAux_iff]

/-- **c.c.c. Forcing Bounding Lemma**:
if `(P, R)` satisfies the countable chain condition, `lam` is a regular uncountable cardinal,
`μ <# lam`, `f ∈ V^B`, and `p ⊩ boundedFunction(f, μ̌, lam̌)`, then there exists `γ ∈ lam` such
that `p ⊩ boundedFunction(f, μ̌, γ̌)`. -/
theorem forces_boundedFunction_smaller_codomain_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o lam μ p f : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hCard : IsCardinal lam) (hωLam : (ω : V) ∈ lam) (hReg : IsRegular lam)
    (hμLt : μ <# lam)
    (hf : InBooleanUniverse B f)
    (hForces :
      Forces e P B J M C z o p ![f, vbCheck o μ, vbCheck o lam] Empty.elim boundedFunction) :
    ∃ γ ∈ lam,
      Forces e P B J M C z o p ![f, vbCheck o μ, vbCheck o γ] Empty.elim boundedFunction := by
  have hB := hc.1.1
  have hpP : p ∈ P := hForces.1
  let O := booleanOrder B M C z
  have hωSubLam : (ω : V) ⊆ lam := hCard.1.transitive _ hωLam
  have hLamLim : IsLimitOrdinal lam := isLimitOrdinal_of_isCardinal_of_ω_subset hCard hωSubLam
  -- Step 1: Conditions forcing distinct check-name outputs `η₁ ≠ η₂` for the same `ξ`
  -- are incompatible.
  have hIncompat : ∀ ξ η₁ η₂ q₁ q₂ : V, η₁ ≠ η₂ →
      q₁ ∈ P → ⟨q₁, p⟩ₖ ∈ R → ⟨e ‘ q₁, vbMemVal B J M C z (vbCheck o ⟨ξ, η₁⟩ₖ) f⟩ₖ ∈ O →
      q₂ ∈ P → ⟨q₂, p⟩ₖ ∈ R → ⟨e ‘ q₂, vbMemVal B J M C z (vbCheck o ⟨ξ, η₂⟩ₖ) f⟩ₖ ∈ O →
      ¬ IsCompatibleIn P R q₁ q₂ := by
    intro ξ η₁ η₂ q₁ q₂ hNe hq₁P hq₁p hq₁Val hq₂P hq₂p hq₂Val ⟨r, hrP, hrq₁, hrq₂⟩
    have hrp : ⟨r, p⟩ₖ ∈ R := hPO.2.2.2 r hrP q₁ hq₁P p hpP hrq₁ hq₁p
    have hrB := hc.mem_carrier hrP
    let e6 : Fin 6 → V := ![f, vbCheck o μ, vbCheck o lam, vbCheck o ξ, vbCheck o η₁, vbCheck o η₂]
    have he6 : ∀ i : Fin 6, InBooleanUniverse B (e6 i) := by
      intro i; fin_cases i
      · exact hf
      · exact vbCheck_inBooleanUniverse hB μ
      · exact vbCheck_inBooleanUniverse hB lam
      · exact vbCheck_inBooleanUniverse hB ξ
      · exact vbCheck_inBooleanUniverse hB η₁
      · exact vbCheck_inBooleanUniverse hB η₂
    have hFunB := vbFormulaVal_mem hc.1 (ε := Empty.elim)
      (e := ![f, vbCheck o μ, vbCheck o lam])
      (fun i ↦ by fin_cases i <;> first | exact hf | exact vbCheck_inBooleanUniverse hB _)
      (fun a ↦ Empty.elim a) boundedFunction
    have hLeFun : ⟨e ‘ r, vbFormulaVal B J M C z o ![f, vbCheck o μ, vbCheck o lam] Empty.elim
        boundedFunction⟩ₖ ∈ O :=
      hB.order_trans hrB (hc.mem_carrier hpP) hFunB (hc.2.2.1 r hrP p hpP hrp) hForces.2
    have hLe1 : ⟨e ‘ r, vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₁] Empty.elim
        (boundedPairMemGraph #0 #1 #2)⟩ₖ ∈ O := by
      rw [vbFormulaVal_boundedPairMemGraph_check hc.1 hf]
      exact hB.order_trans hrB (hc.mem_carrier hq₁P)
        (vbMemVal_mem hc.1 (vbCheck_inBooleanUniverse hB ⟨ξ, η₁⟩ₖ) hf)
        (hc.2.2.1 r hrP q₁ hq₁P hrq₁) hq₁Val
    have hLe2 : ⟨e ‘ r, vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₂] Empty.elim
        (boundedPairMemGraph #0 #1 #2)⟩ₖ ∈ O := by
      rw [vbFormulaVal_boundedPairMemGraph_check hc.1 hf]
      exact hB.order_trans hrB (hc.mem_carrier hq₂P)
        (vbMemVal_mem hc.1 (vbCheck_inBooleanUniverse hB ⟨ξ, η₂⟩ₖ) hf)
        (hc.2.2.1 r hrP q₂ hq₂P hrq₂) hq₂Val
    have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
      (φ := (Rew.bind ![#0, #1, #2] Empty.elim ▹ boundedFunction) ⋏
        boundedPairMemGraph #0 #3 #4 ⋏ boundedPairMemGraph #0 #3 #5)
      (ψ := Semiformula.rel Language.Eq.eq ![#4, #5])
      (fun M _ _ _ ↦ by
        suffices H : ∀ η₂M η₁M ξM lamM μM fM : M,
            fM ∈ lamM ^ μM → ⟨ξM, η₁M⟩ₖ ∈ fM → ⟨ξM, η₂M⟩ₖ ∈ fM → η₁M = η₂M by
          simpa [models_iff, allClosure_succ, eval_boundedPairMemGraph_iff] using H
        intro η₂M η₁M ξM lamM μM fM hfM h1M h2M
        exact IsFunction.unique (hf := ⟨μM, lamM, hfM⟩) h1M h2M)
      he6
    rw [vbFormulaVal_and, vbFormulaVal_and, vbFormulaVal_rew_bind,
      vbFormulaVal_boundedPairMemGraph, vbFormulaVal_boundedPairMemGraph] at hImp
    have hE6012 :
        (fun i : Fin 3 ↦
          ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 6) i).val (M := V) e6 Empty.elim) =
        ![f, vbCheck o μ, vbCheck o lam] := by funext i; fin_cases i <;> rfl
    rw [hE6012] at hImp
    change ⟨M ‘ ⟨
      vbFormulaVal B J M C z o ![f, vbCheck o μ, vbCheck o lam] Empty.elim boundedFunction,
      M ‘ ⟨vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₁] Empty.elim
          (boundedPairMemGraph #0 #1 #2),
        vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₂] Empty.elim
          (boundedPairMemGraph #0 #1 #2)⟩ₖ⟩ₖ,
      vbEqVal B J M C z (vbCheck o η₁) (vbCheck o η₂)⟩ₖ ∈ O at hImp
    have hPM1B := vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![f, vbCheck o ξ, vbCheck o η₁])
      (fun i ↦ by fin_cases i <;> first | exact hf | exact vbCheck_inBooleanUniverse hB _)
      (fun a ↦ Empty.elim a) (boundedPairMemGraph #0 #1 #2)
    have hPM2B := vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![f, vbCheck o ξ, vbCheck o η₂])
      (fun i ↦ by fin_cases i <;> first | exact hf | exact vbCheck_inBooleanUniverse hB _)
      (fun a ↦ Empty.elim a) (boundedPairMemGraph #0 #1 #2)
    have hMeetLe : ⟨e ‘ r, M ‘ ⟨vbFormulaVal B J M C z o ![f, vbCheck o μ, vbCheck o lam] Empty.elim
        boundedFunction, M ‘ ⟨vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₁] Empty.elim
          (boundedPairMemGraph #0 #1 #2),
          vbFormulaVal B J M C z o ![f, vbCheck o ξ, vbCheck o η₂] Empty.elim
            (boundedPairMemGraph #0 #1 #2)⟩ₖ⟩ₖ⟩ₖ ∈ O :=
      hB.le_meet hFunB (hB.meet_mem hPM1B hPM2B) hrB hLeFun (hB.le_meet hPM1B hPM2B hrB hLe1 hLe2)
    have hLeEq : ⟨e ‘ r, vbEqVal B J M C z (vbCheck o η₁) (vbCheck o η₂)⟩ₖ ∈ O :=
      hB.order_trans hrB (hB.meet_mem hFunB (hB.meet_mem hPM1B hPM2B))
        (vbEqVal_mem hc.1 (vbCheck_inBooleanUniverse hB η₁) (vbCheck_inBooleanUniverse hB η₂))
        hMeetLe hImp
    rw [vbEqVal_vbCheck_of_ne hc.1 hNe] at hLeEq
    exact hc.ne_zero hrP (hB.order_antisymm hrB hB.zero_mem hLeEq (hB.zero_le hrB))
  -- Step 2: For each `ξ ∈ μ`, `cccPossibleValsAux ... ξ` is at most countable (by AC + c.c.c.).
  obtain ⟨ch, _, hCh⟩ := hAC.exists_power_choiceFunction P
  have hEachCountable : ∀ ξ ∈ μ, cccPossibleValsAux e P R B J M C z o O p f lam ξ ≤# (ω : V) := by
    intro ξ _
    let A := cccPossibleValsAux e P R B J M C z o O p f lam ξ
    let W := cccWitnessSetAux e P R B J M C z o O p f ξ
    have hWMem : ∀ η ∈ A, ch ‘ (W η) ∈ W η := by
      intro η hη
      obtain ⟨_, q, hqP, hqp, hqVal⟩ := mem_cccPossibleValsAux_iff.mp hη
      exact hCh (W η) (fun x hx ↦ (mem_cccWitnessSetAux_iff.mp hx).1)
        ⟨q, mem_cccWitnessSetAux_iff.mpr ⟨hqP, hqp, hqVal⟩⟩
    obtain ⟨g, hgFun, hgGraph⟩ := graph_exists_mem_function_of_definableFunction A P
      (fun η ↦ ch ‘ (W η))
      (by let := cccWitnessSetAux.definable e P R B J M C z o O p f ξ; definability)
      (fun η hη ↦ (mem_cccWitnessSetAux_iff.mp (hWMem η hη)).1)
    have hgVal : ∀ η ∈ A, g ‘ η = ch ‘ (W η) :=
      fun η hη ↦ value_eq_of_kpair_mem hgFun ((hgGraph η hη _).mpr rfl)
    have hgInj : Injective g := by
      intro η₁ η₂ q h₁ h₂
      have hη₁ := (mem_of_mem_functions hgFun h₁).1
      have hη₂ := (mem_of_mem_functions hgFun h₂).1
      have hq1 : q ∈ W η₁ := by
        rw [← value_eq_of_kpair_mem hgFun h₁, hgVal η₁ hη₁]; exact hWMem η₁ hη₁
      have hq2 : q ∈ W η₂ := by
        rw [← value_eq_of_kpair_mem hgFun h₂, hgVal η₂ hη₂]; exact hWMem η₂ hη₂
      obtain ⟨hqP, hqp, hqV1⟩ := mem_cccWitnessSetAux_iff.mp hq1
      obtain ⟨_, _, hqV2⟩ := mem_cccWitnessSetAux_iff.mp hq2
      by_contra hNe
      exact hIncompat ξ η₁ η₂ q q hNe hqP hqp hqV1 hqP hqp hqV2
        ⟨q, hqP, hPO.2.1 q hqP, hPO.2.1 q hqP⟩
    have hAnti : IsPosetAntichainOn (range g) P R := by
      refine ⟨range_subset_of_mem_function hgFun, fun q₁ hq₁ q₂ hq₂ hqNe ↦ ?_⟩
      obtain ⟨η₁, h1⟩ := mem_range_iff.mp hq₁
      obtain ⟨η₂, h2⟩ := mem_range_iff.mp hq₂
      have hη₁ := (mem_of_mem_functions hgFun h1).1
      have hη₂ := (mem_of_mem_functions hgFun h2).1
      have hηNe : η₁ ≠ η₂ := fun hEq ↦ hqNe (IsFunction.unique (hf := ⟨A, P, hgFun⟩) h1 (hEq ▸ h2))
      have hW1 : q₁ ∈ W η₁ := by
        rw [← value_eq_of_kpair_mem hgFun h1, hgVal η₁ hη₁]; exact hWMem η₁ hη₁
      have hW2 : q₂ ∈ W η₂ := by
        rw [← value_eq_of_kpair_mem hgFun h2, hgVal η₂ hη₂]; exact hWMem η₂ hη₂
      obtain ⟨hq₁P, hq₁p, hq₁V⟩ := mem_cccWitnessSetAux_iff.mp hW1
      obtain ⟨hq₂P, hq₂p, hq₂V⟩ := mem_cccWitnessSetAux_iff.mp hW2
      exact hIncompat ξ η₁ η₂ q₁ q₂ hηNe hq₁P hq₁p hq₁V hq₂P hq₂p hq₂V
    have hAInjRan : A ≤# range g := ⟨g, mem_function_range_of_mem_function hgFun, hgInj⟩
    exact hAInjRan.trans (hCCC (range g) hAnti)
  -- Step 3: Collect `U = ⋃_{ξ ∈ μ} cccPossibleValsAux ... ξ ⊆ lam`, show `U <# lam`,
  -- and bound by `γ ∈ lam`.
  obtain ⟨F, hFFun, hFGraph⟩ := graph_exists_mem_function_of_definableFunction μ (℘ lam)
    (cccPossibleValsAux e P R B J M C z o O p f lam)
    (by let := cccPossibleValsAux.definable e P R B J M C z o O p f lam; definability)
    (fun ξ _ ↦ mem_power_iff.mpr (fun η hη ↦ (mem_cccPossibleValsAux_iff.mp hη).1))
  have hRanLT : range F <# cofinality lam := by
    rw [hReg]
    have hLe : range F ≤# μ := hAC.range_cardLE hFFun
    exact ⟨hLe.trans hμLt.1, fun hLamLe ↦ hμLt.2 (hLamLe.trans hLe)⟩
  have hEachLT : ∀ A ∈ range F, A <# lam := by
    intro A hA
    obtain ⟨ξ, hξA⟩ := mem_range_iff.mp hA
    have hξμ := (mem_of_mem_functions hFFun hξA).1
    have hEq : A = cccPossibleValsAux e P R B J M C z o O p f lam ξ := (hFGraph ξ hξμ A).mp hξA
    have hLeω : A ≤# (ω : V) := hEq ▸ hEachCountable ξ hξμ
    have hωLT : (ω : V) <# lam := (cardLT_iff_mem_of_isCardinal isCardinal_ω hCard).mpr hωLam
    exact ⟨hLeω.trans hωLT.1, fun hLamLe ↦ hωLT.2 (hLamLe.trans hLeω)⟩
  let U := ⋃ˢ range F
  have hULT : U <# lam := hAC.sUnion_cardLT_of_lt_cofinality hCard hωLam hRanLT hEachLT
  have hUSub : U ⊆ lam := by
    intro η hη
    obtain ⟨A, hAF, hηA⟩ := mem_sUnion_iff.mp hη
    exact mem_power_iff.mp (range_subset_of_mem_function hFFun A hAF) η hηA
  obtain ⟨idU, hIdFun, hIdGraph⟩ := graph_exists_mem_function_of_definableFunction U lam
    (fun η ↦ η) (by definability) hUSub
  obtain ⟨γ, hγLam, hRanSubγ⟩ := hReg.bounded_range_of_cardLT hLamLim hULT hIdFun
  have hUSubγ : U ⊆ γ := by
    intro η hη
    exact hRanSubγ η (mem_range_of_kpair_mem ((hIdGraph η hη η).mpr rfl))
  -- Step 4: Show `p ⊩ boundedFunction(f, μ̌, γ̌)`.
  refine ⟨γ, hγLam, ?_⟩
  let bodyForm : Semisentence ℒₛₑₜ 4 :=
    membershipBall #1
      (membershipBall #3
        (boundedPairMemGraph #2 #1 #0 🡒 Semiformula.rel Language.Set.Rel.mem ![#0, #5]))
  let e4 : Fin 4 → V := ![f, vbCheck o μ, vbCheck o lam, vbCheck o γ]
  have he4 : ∀ i : Fin 4, InBooleanUniverse B (e4 i) := by
    intro i; fin_cases i
    · exact hf
    · exact vbCheck_inBooleanUniverse hB μ
    · exact vbCheck_inBooleanUniverse hB lam
    · exact vbCheck_inBooleanUniverse hB γ
  have hForcesBody : Forces e P B J M C z o p e4 Empty.elim bodyForm := by
    refine (forces_membershipBall_check_iff hc he4 rfl _ hpP).mpr ?_
    intro ξ hξμ
    have he5 : ∀ i : Fin 5, InBooleanUniverse B ((vbCheck o ξ :> e4) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB ξ) he4 i
    refine (forces_membershipBall_check_iff hc he5 rfl _ hpP).mpr ?_
    intro η hηLam
    have he6 : ∀ i : Fin 6, InBooleanUniverse B ((vbCheck o η :> vbCheck o ξ :> e4) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB η) he5 i
    refine (forces_imp_iff hc he6 (fun a ↦ Empty.elim a) hpP).mpr ?_
    intro q hqP hqp hqPM
    have hqPMVal : ⟨e ‘ q, vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f⟩ₖ ∈ O := by
      have hEq : vbFormulaVal B J M C z o (vbCheck o η :> vbCheck o ξ :> e4) Empty.elim
            (boundedPairMemGraph #2 #1 #0) =
          vbMemVal B J M C z (vbCheck o ⟨ξ, η⟩ₖ) f := by
        rw [vbFormulaVal_boundedPairMemGraph]
        exact vbFormulaVal_boundedPairMemGraph_check hc.1 hf
      exact hEq ▸ hqPM.2
    have hηA : η ∈ cccPossibleValsAux e P R B J M C z o O p f lam ξ :=
      mem_cccPossibleValsAux_iff.mpr ⟨hηLam, q, hqP, hqp, hqPMVal⟩
    have hηU : η ∈ U := mem_sUnion_iff.mpr
      ⟨cccPossibleValsAux e P R B J M C z o O p f lam ξ,
       mem_range_of_kpair_mem ((hFGraph ξ hξμ _).mpr rfl), hηA⟩
    have hηγ : η ∈ γ := hUSubγ η hηU
    refine ⟨hqP, ?_⟩
    change ⟨e ‘ q, vbMemVal B J M C z (vbCheck o η) (vbCheck o γ)⟩ₖ ∈ O
    rw [vbMemVal_vbCheck_of_mem hc.1 hηγ]
    exact hB.le_one (hc.mem_carrier hqP)
  have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := (Rew.bind ![#0, #1, #2] Empty.elim ▹ boundedFunction) ⋏ bodyForm)
    (ψ := Rew.bind ![#0, #1, #3] Empty.elim ▹ boundedFunction)
    (fun M _ _ _ ↦ by
      suffices H : ∀ γM lamM μM fM : M,
          fM ∈ lamM ^ μM → (∀ x ∈ μM, ∀ y ∈ lamM, ⟨x, y⟩ₖ ∈ fM → y ∈ γM) → fM ∈ γM ^ μM by
        simpa [bodyForm, models_iff, allClosure_succ, Semiformula.Evalb, Tarski.Structure.rel]
          using H
      intro γM lamM μM fM hfM hBound
      apply mem_function.intro
      · intro pr hpr
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hfM pr hpr)
        exact kpair_mem_iff.mpr ⟨hx, hBound x hx y hy hpr⟩
      · intro x hx
        exact exists_unique_of_mem_function hfM x hx)
    he4
  rw [vbFormulaVal_and, vbFormulaVal_rew_bind, vbFormulaVal_rew_bind] at hImp
  have hE4L :
      (fun i : Fin 3 ↦
        ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val (M := V) e4 Empty.elim) =
      ![f, vbCheck o μ, vbCheck o lam] := by funext i; fin_cases i <;> rfl
  have hE4R :
      (fun i : Fin 3 ↦
        ((![#0, #1, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val (M := V) e4 Empty.elim) =
      ![f, vbCheck o μ, vbCheck o γ] := by funext i; fin_cases i <;> rfl
  rw [hE4L, hE4R] at hImp
  have hFunB := vbFormulaVal_mem hc.1 (ε := Empty.elim)
    (e := ![f, vbCheck o μ, vbCheck o lam])
    (fun i ↦ by fin_cases i <;> first | exact hf | exact vbCheck_inBooleanUniverse hB _)
    (fun a ↦ Empty.elim a) boundedFunction
  have hBodyB := vbFormulaVal_mem hc.1 (ε := Empty.elim) he4 (fun a ↦ Empty.elim a) bodyForm
  have hGoalB := vbFormulaVal_mem hc.1 (ε := Empty.elim)
    (e := ![f, vbCheck o μ, vbCheck o γ])
    (fun i ↦ by fin_cases i <;> first | exact hf | exact vbCheck_inBooleanUniverse hB _)
    (fun a ↦ Empty.elim a) boundedFunction
  exact ⟨hpP, hB.order_trans (hc.mem_carrier hpP) (hB.meet_mem hFunB hBodyB) hGoalB
    (hB.le_meet hFunB hBodyB (hc.mem_carrier hpP) hForces.2 hForcesBody.2) hImp⟩

end CCCBoundingHelpers

/-! ### Part 4: Preservation of Regularity, Cardinals, Cofinalities, and `ℵ_α` in `V^B` -/

section VBPreservation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- In any complete Boolean algebra `V^B` (pure `ZF`), `ω̌` satisfies `boundedIsOmega`
with value `o`. -/
theorem vb_boundedIsOmega_check {B J M C z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o) :
    vbFormulaVal B J M C z o ![vbCheck o (ω : V)] Empty.elim boundedIsOmega = o := by
  have hEval : V ⊧/![(ω : V)] boundedIsOmega := (eval_boundedIsOmega_iff ω).mpr rfl
  have hUp := (boundedIsOmega_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hComp
    ![(ω : V)] Empty.elim).mp hEval
  have h1 : (vbCheck o ∘ ![(ω : V)]) = ![vbCheck o (ω : V)] := by funext i; fin_cases i; rfl
  have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
  rwa [h1, hE] at hUp

/-- In any complete Boolean algebra `V^B` (pure `ZF`), `ω̌` satisfies `isRegularForm`
with value `o`. -/
theorem vb_isRegular_omega {B J M C z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B J M C z o) :
    vbFormulaVal B J M C z o ![vbCheck o (ω : V)] Empty.elim isRegularForm = o := by
  have hB := hComp.1
  have hImp := vb_le_of_models_allClosure_imp hComp 𝗭𝗙 (vbModels_ZF hComp)
    (φ := boundedIsOmega) (ψ := isRegularForm)
    (fun M _ _ _ ↦ by
      suffices H : IsRegular (ω : M) by
        simpa [models_iff, allClosure_succ] using H
      have hωLim : IsLimitOrdinal (ω : M) := isLimitOrdinal_ω_Z
      have hSub := cofinality_subset (V := M) hωLim
      have hLim := cofinality_isLimitOrdinal (V := M) hωLim
      let : IsOrdinal (cofinality (ω : M)) := hLim.1
      let : IsOrdinal (ω : M) := inferInstance
      change cofinality (ω : M) = ω
      rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
      · exact hEq
      · rcases mem_ω_eq_zero_or_eq_succ hMem with h0 | ⟨n, _, hn⟩
        · exact (hLim.2.1 h0).elim
        · rw [hn] at hLim
          exact (mem_irrefl (succ n) (hLim.2.2 n (mem_succ_self n))).elim)
    (e := ![vbCheck o (ω : V)]) (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB ω)
  rw [vb_boundedIsOmega_check hComp] at hImp
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hComp (ε := Empty.elim) (e := ![vbCheck o (ω : V)])
      (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB ω)
      (fun a ↦ Empty.elim a) isRegularForm) hImp

/-- In `V^B` for a c.c.c. poset `(P, R)`, every regular uncountable cardinal `lam` of `V` remains
regular (`⟦isRegularForm(lam̌)⟧^{V^B} = o`). -/
theorem vb_isRegular_check_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o lam : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hCard : IsCardinal lam) (hωLam : (ω : V) ∈ lam) (hReg : IsRegular lam) :
    vbFormulaVal B J M C z o ![vbCheck o lam] Empty.elim isRegularForm = o := by
  have hB := hc.1.1
  have hLamV := vbCheck_inBooleanUniverse hB lam
  have hLamLim : IsLimitOrdinal lam :=
    isLimitOrdinal_of_isCardinal_of_ω_subset hCard (hCard.1.transitive _ hωLam)
  have hLimOne : vbFormulaVal B J M C z o ![vbCheck o lam] Empty.elim boundedLimitOrdinal = o := by
    have hEval : V ⊧/![lam] boundedLimitOrdinal := (eval_boundedLimitOrdinal_iff lam).mpr hLamLim
    have hUp := (boundedLimitOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![lam] Empty.elim).mp hEval
    have h1 : (vbCheck o ∘ ![lam]) = ![vbCheck o lam] := by funext i; fin_cases i; rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1, hE] at hUp
  let boundedMapsForm : Semisentence ℒₛₑₜ 1 :=
    membershipBall #0
      (∀¹ ((Rew.bind ![#0, #1, #2] Empty.elim ▹ boundedFunction) 🡒
        membershipBex #2 (Rew.bind ![#1, #2, #0] Empty.elim ▹ boundedFunction)))
  have hMapsOne : vbFormulaVal B J M C z o ![vbCheck o lam] Empty.elim boundedMapsForm = o := by
    apply hc.eq_one_of_forall_poset_le
      (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o lam])
        (fun i ↦ by fin_cases i; exact hLamV)
        (fun a ↦ Empty.elim a) boundedMapsForm)
    intro p hpP
    have hForc : Forces e P B J M C z o p ![vbCheck o lam] Empty.elim boundedMapsForm := by
      refine (forces_membershipBall_check_iff hc
        (fun i ↦ by fin_cases i; exact hLamV) rfl _ hpP).mpr ?_
      intro μ hμLam
      have he2 : ∀ i : Fin 2, InBooleanUniverse B ((vbCheck o μ :> ![vbCheck o lam]) i) :=
        fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB μ) (fun j ↦ by fin_cases j; exact hLamV) i
      refine (forces_all_iff hc he2 (fun a ↦ Empty.elim a) hpP).mpr ?_
      intro f hf
      have he3 : ∀ i : Fin 3, InBooleanUniverse B ((f :> vbCheck o μ :> ![vbCheck o lam]) i) :=
        fun i ↦ Fin.cases hf he2 i
      refine (forces_imp_iff hc he3 (fun a ↦ Empty.elim a) hpP).mpr ?_
      intro q hqP _ hqFun
      have hμLT : μ <# lam := by
        refine ⟨cardLE_of_subset (hCard.1.transitive μ hμLam), fun hLamLe ↦ ?_⟩
        exact hCard.2 μ hμLam ⟨cardLE_of_subset (hCard.1.transitive μ hμLam), hLamLe⟩
      have hqFun' : Forces e P B J M C z o q ![f, vbCheck o μ, vbCheck o lam] Empty.elim
          boundedFunction := by
        refine ⟨hqP, ?_⟩
        have hEq := vbFormulaVal_rew_bind (B := B) (J := J) (M := M) (C := C) (z := z) (o := o)
          (f :> vbCheck o μ :> ![vbCheck o lam]) ![#0, #1, #2] boundedFunction
        have h1 : (fun i : Fin 3 ↦ ((![#0, #1, #2] : Fin 3 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V)
            (f :> vbCheck o μ :> ![vbCheck o lam]) Empty.elim) =
          ![f, vbCheck o μ, vbCheck o lam] := by
          funext i; fin_cases i <;> rfl
        rw [h1] at hEq
        exact hEq ▸ hqFun.2
      obtain ⟨γ, hγLam, hqGamma⟩ :=
        forces_boundedFunction_smaller_codomain_of_ccc
          hAC hPO hCCC hc hCard hωLam hReg hμLT hf hqFun'
      have hγV := vbCheck_inBooleanUniverse hB γ
      refine forces_exs_of_witness hc he3 (fun a ↦ Empty.elim a) hγV ?_
      refine (forces_and_iff hc (fun i ↦ Fin.cases hγV he3 i) (fun a ↦ Empty.elim a)).mpr ⟨?_, ?_⟩
      · refine ⟨hqP, ?_⟩
        change ⟨e ‘ q, vbMemVal B J M C z (vbCheck o γ) (vbCheck o lam)⟩ₖ ∈ booleanOrder B M C z
        rw [vbMemVal_vbCheck_of_mem hc.1 hγLam]
        exact hB.le_one (hc.mem_carrier hqP)
      · refine ⟨hqP, ?_⟩
        rw [vbFormulaVal_rew_bind]
        have h1 : (fun i : Fin 3 ↦ ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val (M := V)
            (vbCheck o γ :> f :> vbCheck o μ :> ![vbCheck o lam]) Empty.elim) =
            ![f, vbCheck o μ, vbCheck o γ] := by
          funext i; fin_cases i <;> rfl
        rw [h1]
        exact hqGamma.2
    exact hForc.2
  have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := boundedLimitOrdinal ⋏ boundedMapsForm) (ψ := isRegularForm)
    (fun M _ _ _ ↦ by
      suffices H : ∀ lamM : M, IsLimitOrdinal lamM →
          (∀ μM ∈ lamM, ∀ fM, fM ∈ lamM ^ μM → ∃ γM ∈ lamM, fM ∈ γM ^ μM) → IsRegular lamM by
        simpa [boundedMapsForm, models_iff, allClosure_succ] using H
      intro lamM hLimM hMapsM
      apply (hLimM.isRegular_iff_no_short_cofinalFunction).mpr
      intro μM hμM fM hfCof
      obtain ⟨γM, hγM, hfGamma⟩ := hMapsM μM hμM fM hfCof.1.1
      have hγInU : γM ∈ ⋃ˢ range fM := hfCof.2.2.symm ▸ hγM
      obtain ⟨yM, hyRan, hγy⟩ := mem_sUnion_iff.mp hγInU
      have hyγ : yM ∈ γM := range_subset_of_mem_function hfGamma yM hyRan
      exact mem_asymm hγy hyγ)
    (e := ![vbCheck o lam]) (fun i ↦ by fin_cases i; exact hLamV)
  rw [vbFormulaVal_and, hLimOne, hMapsOne, hB.meet_self hB.one_mem] at hImp
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o lam])
      (fun i ↦ by fin_cases i; exact hLamV) (fun a ↦ Empty.elim a) isRegularForm) hImp

/-- In `V^B` for a c.c.c. poset `(P, R)`, every cardinal `κ` of `V` remains a cardinal
(`⟦isCardinalForm(κ̌)⟧^{V^B} = o`). -/
theorem vb_isCardinal_check_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o κ : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hκ : IsCardinal κ) :
    vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim isCardinalForm = o := by
  have hB := hc.1.1
  have hκV := vbCheck_inBooleanUniverse hB κ
  let : IsOrdinal κ := hκ.1
  let : IsOrdinal (ω : V) := inferInstance
  rcases IsOrdinal.mem_trichotomy (α := κ) (β := (ω : V)) with hκω | rfl | hωκ
  · -- Case 1: finite cardinal `κ ∈ ω`.
    have hMemOne : vbFormulaVal B J M C z o ![vbCheck o κ, vbCheck o (ω : V)] Empty.elim
        ((Rew.bind ![#1] Empty.elim ▹ boundedIsOmega) ⋏
          Semiformula.rel Language.Set.Rel.mem ![#0, #1]) = o := by
      rw [vbFormulaVal_and, vbFormulaVal_rew_bind]
      have h1 : (fun i : Fin 1 ↦ ((![#1] : Fin 1 → Semiterm ℒₛₑₜ Empty 2) i).val (M := V)
          ![vbCheck o κ, vbCheck o (ω : V)] Empty.elim) = ![vbCheck o (ω : V)] := by
        funext i; fin_cases i; rfl
      rw [h1, vb_boundedIsOmega_check hc.1]
      change M ‘ ⟨o, vbMemVal B J M C z (vbCheck o κ) (vbCheck o (ω : V))⟩ₖ = o
      rw [vbMemVal_vbCheck_of_mem hc.1 hκω, hB.meet_self hB.one_mem]
    have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
      (φ := (Rew.bind ![#1] Empty.elim ▹ boundedIsOmega) ⋏
        Semiformula.rel Language.Set.Rel.mem ![#0, #1])
      (ψ := Rew.bind ![#0] Empty.elim ▹ isCardinalForm)
      (fun M _ _ _ ↦ by
        suffices H : ∀ wM nM : M, wM = (ω : M) → nM ∈ wM → IsCardinal nM by
          simpa [models_iff, allClosure_succ, Semiformula.Evalb, Tarski.Structure.rel,
            Matrix.constant_eq_singleton] using H
        intro wM nM hwEq hnM
        exact isCardinal_of_mem_ω (hwEq ▸ hnM))
      (e := ![vbCheck o κ, vbCheck o (ω : V)])
      (fun i ↦ by fin_cases i <;> exact vbCheck_inBooleanUniverse hB _)
    rw [hMemOne, vbFormulaVal_rew_bind] at hImp
    have h1 : (fun i : Fin 1 ↦ ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 2) i).val (M := V)
        ![vbCheck o κ, vbCheck o (ω : V)] Empty.elim) = ![vbCheck o κ] := by
      funext i; fin_cases i; rfl
    rw [h1] at hImp
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o κ])
        (fun i ↦ by fin_cases i; exact hκV) (fun a ↦ Empty.elim a) isCardinalForm) hImp
  · -- Case 2: `κ = ω`.
    have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
      (φ := boundedIsOmega) (ψ := isCardinalForm)
      (fun M _ _ _ ↦ by
        suffices H : IsCardinal (ω : M) by
          simpa [models_iff, allClosure_succ] using H
        exact isCardinal_ω)
      (e := ![vbCheck o (ω : V)]) (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB ω)
    rw [vb_boundedIsOmega_check hc.1] at hImp
    exact hB.eq_one_of_one_le
      (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o (ω : V)])
        (fun i ↦ by fin_cases i; exact vbCheck_inBooleanUniverse hB ω)
        (fun a ↦ Empty.elim a) isCardinalForm) hImp
  · -- Case 3: uncountable cardinal `ω ∈ κ`.
    have hRegCard : ∀ lam : V, IsCardinal lam → (ω : V) ∈ lam → IsRegular lam →
        vbFormulaVal B J M C z o ![vbCheck o lam] Empty.elim isCardinalForm = o := by
      intro lam hLC hωL hLR
      have hLV := vbCheck_inBooleanUniverse hB lam
      have hLimOne :
          vbFormulaVal B J M C z o ![vbCheck o lam] Empty.elim boundedLimitOrdinal = o := by
        have hEval : V ⊧/![lam] boundedLimitOrdinal :=
          (eval_boundedLimitOrdinal_iff lam).mpr
            (isLimitOrdinal_of_isCardinal_of_ω_subset hLC (hLC.1.transitive _ hωL))
        have hUp := (boundedLimitOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
          ![lam] Empty.elim).mp hEval
        have h1 : (vbCheck o ∘ ![lam]) = ![vbCheck o lam] := by funext i; fin_cases i; rfl
        have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
        rwa [h1, hE] at hUp
      have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
        (φ := boundedLimitOrdinal ⋏ isRegularForm) (ψ := isCardinalForm)
        (fun M _ _ _ ↦ by
          suffices H : ∀ lamM : M, IsLimitOrdinal lamM → IsRegular lamM → IsCardinal lamM by
            simpa [models_iff, allClosure_succ] using H
          intro lamM hLimM hRegM
          exact hRegM ▸ cofinality_isCardinal hLimM)
        (e := ![vbCheck o lam]) (fun i ↦ by fin_cases i; exact hLV)
      rw [vbFormulaVal_and, hLimOne, vb_isRegular_check_of_ccc hAC hPO hCCC hc hLC hωL hLR,
        hB.meet_self hB.one_mem] at hImp
      exact hB.eq_one_of_one_le
        (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o lam])
          (fun i ↦ by fin_cases i; exact hLV) (fun a ↦ Empty.elim a) isCardinalForm) hImp
    by_cases hκReg : IsRegular κ
    · exact hRegCard κ hκ hωκ hκReg
    · -- Uncountable singular cardinal `κ`: every `α ∈ κ` lies below a regular
      -- uncountable cardinal `lam ∈ κ`.
      have hOrdOne : vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim IsOrdinal.dfn = o := by
        have hEval : V ⊧/![κ] IsOrdinal.dfn := (IsOrdinal.defined.eval_iff (M := V) ![κ]).mpr hκ.1
        have hUp := (isOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
          ![κ] Empty.elim).mp hEval
        have h1 : (vbCheck o ∘ ![κ]) = ![vbCheck o κ] := by funext i; fin_cases i; rfl
        have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
        rwa [h1, hE] at hUp
      let limitOfCardForm : Semisentence ℒₛₑₜ 1 :=
        membershipBall #0
          (membershipBex #1
            (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
              (Rew.bind ![#0] Empty.elim ▹ isCardinalForm)))
      have hLimCardOne :
          vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim limitOfCardForm = o := by
        apply (vbFormulaVal_membershipBall_check_eq_one_iff hc.1
          (fun i ↦ by fin_cases i; exact hκV) rfl _).mpr
        intro α hακ
        have hαOrd : IsOrdinal α := hκ.1.of_mem hακ
        let β : V := α ∪ (ω : V)
        have hβκ : β ∈ κ := by
          dsimp only [β]
          let : IsOrdinal α := hαOrd
          rcases IsOrdinal.subset_or_supset (α := α) (β := (ω : V)) with h | h
          · rw [union_eq_iff_left.mpr h]; exact hωκ
          · rw [union_eq_iff_right.mpr h]; exact hακ
        have hβSpec := hAC.card_spec β
        have hωβ : (ω : V) ⊆ card β := (cardLE_iff_subset_of_isCardinal isCardinal_ω hβSpec.1).mp
          ((cardLE_of_subset (subset_union_right α ω)).trans hβSpec.2.ge)
        let lam : V := hartogs (card β)
        have hLamCard : IsCardinal lam := hartogs_isCardinal (card β)
        have hBetaMemLam : card β ∈ lam := self_mem_hartogs_of_isOrdinal hβSpec.1.1
        have hLamReg : IsRegular lam := hAC.hartogs_isRegular hβSpec.1 hωβ
        have hωLam : (ω : V) ∈ lam := by
          let : IsOrdinal (ω : V) := inferInstance
          let : IsOrdinal (card β) := hβSpec.1.1
          rcases IsOrdinal.subset_iff.mp hωβ with hEq | hMem
          · exact hEq ▸ hBetaMemLam
          · exact hLamCard.1.transitive _ hBetaMemLam _ hMem
        have hLamSubκ : lam ⊆ κ := by
          apply hartogs_least (card β) κ hκ.1
          intro hκLe
          have hκLeβ : κ ≤# β := hκLe.trans hβSpec.2.le
          exact hκ.2 β hβκ ⟨cardLE_of_subset (hκ.1.transitive β hβκ), hκLeβ⟩
        have hLamκ : lam ∈ κ := by
          let : IsOrdinal lam := hLamCard.1
          rcases IsOrdinal.subset_iff.mp hLamSubκ with hEq | hMem
          · exact (hκReg (hEq ▸ hLamReg)).elim
          · exact hMem
        have hαLam : α ∈ lam := by
          by_contra hNot
          let : IsOrdinal α := hαOrd
          let : IsOrdinal lam := hLamCard.1
          have hSub : lam ⊆ α := by
            rcases IsOrdinal.mem_trichotomy (α := α) (β := lam) with h | h | h
            · exact (hNot h).elim
            · exact h ▸ subset_refl _
            · exact hαOrd.transitive _ h
          have hLe : lam ≤# card β :=
            ((cardLE_of_subset hSub).trans (cardLE_of_subset (subset_union_left α ω))).trans
              hβSpec.2.ge
          exact hartogs_not_cardLE (card β) hLe
        have hLV := vbCheck_inBooleanUniverse hB lam
        have he2 : ∀ i : Fin 2, InBooleanUniverse B ((vbCheck o α :> ![vbCheck o κ]) i) :=
          fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB α) (fun j ↦ by fin_cases j; exact hκV) i
        have hJoin := vbFormulaVal_exs_isClassJoin hc.1 (ε := Empty.elim) he2 (fun a ↦ Empty.elim a)
          (Semiformula.rel Language.Set.Rel.mem ![#0, #2] ⋏
            (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
              (Rew.bind ![#0] Empty.elim ▹ isCardinalForm)))
        apply hB.eq_one_of_one_le hJoin.1
        have hWit := hJoin.2.1 (vbCheck o lam) hLV
        have hWitEq : vbFormulaVal B J M C z o
            (vbCheck o lam :> vbCheck o α :> ![vbCheck o κ]) Empty.elim
            (Semiformula.rel Language.Set.Rel.mem ![#0, #2] ⋏
              (Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏
                (Rew.bind ![#0] Empty.elim ▹ isCardinalForm))) = o := by
          rw [vbFormulaVal_and, vbFormulaVal_and, vbFormulaVal_rew_bind]
          have h1 : (fun i : Fin 1 ↦ ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V)
              (vbCheck o lam :> vbCheck o α :> ![vbCheck o κ]) Empty.elim) = ![vbCheck o lam] := by
            funext i; fin_cases i; rfl
          rw [h1, hRegCard lam hLamCard hωLam hLamReg]
          change M ‘ ⟨vbMemVal B J M C z (vbCheck o lam) (vbCheck o κ),
            M ‘ ⟨vbMemVal B J M C z (vbCheck o α) (vbCheck o lam), o⟩ₖ⟩ₖ = o
          rw [vbMemVal_vbCheck_of_mem hc.1 hLamκ, vbMemVal_vbCheck_of_mem hc.1 hαLam,
            hB.meet_self hB.one_mem, hB.meet_self hB.one_mem]
        simpa only [membershipBex, hWitEq] using hWit
      have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
        (φ := IsOrdinal.dfn ⋏ limitOfCardForm) (ψ := isCardinalForm)
        (fun M _ _ _ ↦ by
          suffices H : ∀ κM : M, IsOrdinal κM →
              (∀ αM ∈ κM, ∃ lamM ∈ κM, αM ∈ lamM ∧ IsCardinal lamM) → IsCardinal κM by
            simpa [limitOfCardForm, models_iff, allClosure_succ, Semiformula.Evalb,
              Tarski.Structure.rel, Matrix.constant_eq_singleton] using H
          intro κM hOrdM hLimC
          refine ⟨hOrdM, fun αM hαM hEqM ↦ ?_⟩
          obtain ⟨lamM, hLamκM, hαLamM, hLC⟩ := hLimC αM hαM
          have hLamLeα : lamM ≤# αM :=
            (cardLE_of_subset (hOrdM.transitive lamM hLamκM)).trans hEqM.ge
          exact hLC.2 αM hαLamM ⟨cardLE_of_subset (hLC.1.transitive αM hαLamM), hLamLeα⟩)
        (e := ![vbCheck o κ]) (fun i ↦ by fin_cases i; exact hκV)
      rw [vbFormulaVal_and, hOrdOne, hLimCardOne, hB.meet_self hB.one_mem] at hImp
      exact hB.eq_one_of_one_le
        (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o κ])
          (fun i ↦ by fin_cases i; exact hκV) (fun a ↦ Empty.elim a) isCardinalForm) hImp

/-- In `V^B` for a c.c.c. poset `(P, R)`, `hartogs κ` is preserved for every
ground-model cardinal `κ`. -/
theorem vb_hartogs_check_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o κ : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hκ : IsCardinal κ) :
    vbFormulaVal B J M C z o ![vbCheck o (hartogs κ), vbCheck o κ]
      Empty.elim hartogsEqForm = o := by
  have hB := hc.1.1
  have hθCard : IsCardinal (hartogs κ) := hartogs_isCardinal κ
  have hκMemθ : κ ∈ hartogs κ := self_mem_hartogs_of_isOrdinal hκ.1
  let θ := hartogs κ
  have hθV := vbCheck_inBooleanUniverse hB θ
  have hκV := vbCheck_inBooleanUniverse hB κ
  let e2 : Fin 2 → V := ![vbCheck o θ, vbCheck o κ]
  have he2 : ∀ i : Fin 2, InBooleanUniverse B (e2 i) := by
    intro i
    fin_cases i
    · exact hθV
    · exact hκV
  have hθCardOne : vbFormulaVal B J M C z o e2 Empty.elim
      (Rew.bind ![#0] Empty.elim ▹ isCardinalForm) = o := by
    rw [vbFormulaVal_rew_bind]
    have h1 :
        (fun i : Fin 1 ↦
          ((![#0] : Fin 1 → Semiterm ℒₛₑₜ Empty 2) i).val (M := V) e2 Empty.elim) =
        ![vbCheck o θ] := by funext i; fin_cases i; rfl
    rw [h1]
    exact vb_isCardinal_check_of_ccc hAC hPO hCCC hc hθCard
  have hMemOne : vbFormulaVal B J M C z o e2 Empty.elim
      (Semiformula.rel Language.Set.Rel.mem ![#1, #0]) = o := by
    change vbMemVal B J M C z (vbCheck o κ) (vbCheck o θ) = o
    exact vbMemVal_vbCheck_of_mem hc.1 hκMemθ
  let belowCardLE : Semisentence ℒₛₑₜ 2 :=
    membershipBall #0 (∃¹ (Rew.bind ![#0, #1, #3] Empty.elim ▹ boundedInjection))
  have hBelowOne : vbFormulaVal B J M C z o e2 Empty.elim belowCardLE = o := by
    apply (vbFormulaVal_membershipBall_check_eq_one_iff hc.1 he2 rfl _).mpr
    intro γ hγθ
    obtain ⟨h, hhFun, hhInj⟩ := cardLE_of_mem_hartogs hγθ
    have hEval : V ⊧/![h, γ, κ] boundedInjection :=
      (eval_boundedInjection_iff h γ κ).mpr ⟨hhFun, hhInj⟩
    have hUp := (boundedInjection_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![h, γ, κ] Empty.elim).mp hEval
    have h1 : (vbCheck o ∘ ![h, γ, κ]) = ![vbCheck o h, vbCheck o γ, vbCheck o κ] := by
      funext i; fin_cases i <;> rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rw [h1, hE] at hUp
    have he3 : ∀ i : Fin 3, InBooleanUniverse B ((vbCheck o γ :> e2) i) :=
      fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB γ) he2 i
    have hJoin := vbFormulaVal_exs_isClassJoin hc.1 (ε := Empty.elim) he3 (fun a ↦ Empty.elim a)
      (Rew.bind ![#0, #1, #3] Empty.elim ▹ boundedInjection)
    apply hB.eq_one_of_one_le hJoin.1
    have hWit := hJoin.2.1 (vbCheck o h) (vbCheck_inBooleanUniverse hB h)
    dsimp only at hWit
    rw [vbFormulaVal_rew_bind] at hWit
    have h1' : (fun i : Fin 3 ↦ ((![#0, #1, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val (M := V)
        (vbCheck o h :> vbCheck o γ :> e2) Empty.elim) =
        ![vbCheck o h, vbCheck o γ, vbCheck o κ] := by funext i; fin_cases i <;> rfl
    rw [h1', hUp] at hWit
    exact hWit
  have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := (Rew.bind ![#0] Empty.elim ▹ isCardinalForm) ⋏
      Semiformula.rel Language.Set.Rel.mem ![#1, #0] ⋏ belowCardLE)
    (ψ := hartogsEqForm)
    (fun M _ _ _ ↦ by
      suffices H : ∀ κM θM : M, IsCardinal θM → κM ∈ θM →
          (∀ γM ∈ θM, ∃ hM : M, hM ∈ κM ^ γM ∧ Injective hM) → θM = hartogs κM by
        simpa [belowCardLE, models_iff, allClosure_succ, Semiformula.Evalb, Tarski.Structure.rel,
          eval_hartogsEqForm_iff, Matrix.constant_eq_singleton] using H
      intro κM θM hθCard hκθ hBelow
      rw [hartogs_eq_iff]
      refine ⟨hθCard.1, fun hLe ↦ ?_, fun ξ hξOrd hξNotLe ↦ ?_⟩
      · exact hθCard.2 κM hκθ ⟨cardLE_of_subset (hθCard.1.transitive κM hκθ), hLe⟩
      · let : IsOrdinal θM := hθCard.1
        let : IsOrdinal ξ := hξOrd
        rcases IsOrdinal.mem_trichotomy (α := ξ) (β := θM) with hξθ | rfl | hθξ
        · exfalso
          obtain ⟨hM, hhFun, hhInj⟩ := hBelow ξ hξθ
          exact hξNotLe ⟨hM, hhFun, hhInj⟩
        · exact subset_refl _
        · exact hξOrd.transitive _ hθξ)
    he2
  rw [vbFormulaVal_and, vbFormulaVal_and, hθCardOne, hMemOne, hBelowOne,
    hB.meet_self hB.one_mem, hB.meet_self hB.one_mem] at hImp
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) he2 (fun a ↦ Empty.elim a) hartogsEqForm) hImp

/-- In `V^B` for a c.c.c. poset `(P, R)`, the cofinality of every limit ordinal `α` of `V` is
preserved: `⟦cofinalityEqForm((cofinality α)̌, α̌)⟧^{V^B} = o`. -/
theorem vb_cofinality_check_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o α : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hα : IsLimitOrdinal α) :
    vbFormulaVal B J M C z o ![vbCheck o (cofinality α), vbCheck o α]
      Empty.elim cofinalityEqForm = o := by
  have hB := hc.1.1
  let κ := cofinality α
  have hκLim : IsLimitOrdinal κ := cofinality_isLimitOrdinal hα
  have hκCard : IsCardinal κ := cofinality_isCardinal hα
  have hκReg : IsRegular κ := cofinality_isRegular hα
  obtain ⟨f, hfCof⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hα)
  have hκRegOne : vbFormulaVal B J M C z o ![vbCheck o κ] Empty.elim isRegularForm = o := by
    let : IsOrdinal κ := hκCard.1
    let : IsOrdinal (ω : V) := inferInstance
    rcases IsOrdinal.mem_trichotomy (α := κ) (β := (ω : V)) with hκω | hEq | hωκ
    · exfalso
      rcases mem_ω_eq_zero_or_eq_succ hκω with h0 | ⟨n, _, hn⟩
      · exact hκLim.2.1 h0
      · rw [hn] at hκLim
        exact mem_irrefl (succ n) (hκLim.2.2 n (mem_succ_self n))
    · exact hEq ▸ vb_isRegular_omega hc.1
    · exact vb_isRegular_check_of_ccc hAC hPO hCCC hc hκCard hωκ hκReg
  let e3 : Fin 3 → V := ![vbCheck o f, vbCheck o κ, vbCheck o α]
  have he3 : ∀ i : Fin 3, InBooleanUniverse B (e3 i) := by
    intro i; fin_cases i
    · exact vbCheck_inBooleanUniverse hB f
    · exact vbCheck_inBooleanUniverse hB κ
    · exact vbCheck_inBooleanUniverse hB α
  have hLimαOne : vbFormulaVal B J M C z o e3 Empty.elim
      (Rew.bind ![#2] Empty.elim ▹ boundedLimitOrdinal) = o := by
    rw [vbFormulaVal_rew_bind]
    have h1 :
        (fun i : Fin 1 ↦
          ((![#2] : Fin 1 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V) e3 Empty.elim) =
        ![vbCheck o α] := by funext i; fin_cases i; rfl
    rw [h1]
    have hUp := (boundedLimitOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![α] Empty.elim).mp ((eval_boundedLimitOrdinal_iff α).mpr hα)
    have h1' : (vbCheck o ∘ ![α]) = ![vbCheck o α] := by funext i; fin_cases i; rfl
    have hE' : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1', hE'] at hUp
  have hLimκOne : vbFormulaVal B J M C z o e3 Empty.elim
      (Rew.bind ![#1] Empty.elim ▹ boundedLimitOrdinal) = o := by
    rw [vbFormulaVal_rew_bind]
    have h1 :
        (fun i : Fin 1 ↦
          ((![#1] : Fin 1 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V) e3 Empty.elim) =
        ![vbCheck o κ] := by funext i; fin_cases i; rfl
    rw [h1]
    have hUp := (boundedLimitOrdinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![κ] Empty.elim).mp ((eval_boundedLimitOrdinal_iff κ).mpr hκLim)
    have h1' : (vbCheck o ∘ ![κ]) = ![vbCheck o κ] := by funext i; fin_cases i; rfl
    have hE' : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1', hE'] at hUp
  have hRegκOne3 : vbFormulaVal B J M C z o e3 Empty.elim
      (Rew.bind ![#1] Empty.elim ▹ isRegularForm) = o := by
    rw [vbFormulaVal_rew_bind]
    have h1 :
        (fun i : Fin 1 ↦
          ((![#1] : Fin 1 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V) e3 Empty.elim) =
        ![vbCheck o κ] := by funext i; fin_cases i; rfl
    rw [h1]
    exact hκRegOne
  have hCofOne : vbFormulaVal B J M C z o e3 Empty.elim boundedStrictIncCofinal = o := by
    have hEval : V ⊧/![f, κ, α] boundedStrictIncCofinal :=
      (eval_boundedStrictIncCofinal_iff hα).mpr hfCof
    have hUp := (boundedStrictIncCofinal_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![f, κ, α] Empty.elim).mp hEval
    have h1 : (vbCheck o ∘ ![f, κ, α]) = e3 := by funext i; fin_cases i <;> rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1, hE] at hUp
  have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := (Rew.bind ![#2] Empty.elim ▹ boundedLimitOrdinal) ⋏
      (Rew.bind ![#1] Empty.elim ▹ boundedLimitOrdinal) ⋏
      (Rew.bind ![#1] Empty.elim ▹ isRegularForm) ⋏
      boundedStrictIncCofinal)
    (ψ := Rew.bind ![#1, #2] Empty.elim ▹ cofinalityEqForm)
    (fun M _ _ _ ↦ by
      suffices H : ∀ αM κM fM : M, IsLimitOrdinal αM → IsLimitOrdinal κM → IsRegular κM →
          M ⊧/![fM, κM, αM] boundedStrictIncCofinal → κM = cofinality αM by
        simpa [models_iff, allClosure_succ, Matrix.constant_eq_singleton] using H
      intro αM κM fM hαLim hκLimM hκRegM hCofM
      have hfCofM : IsCofinalFunction fM κM αM := (eval_boundedStrictIncCofinal_iff hαLim).mp hCofM
      have hfNondec : IsNondecreasingFunction fM κM αM :=
        ⟨hfCofM.1.1, fun β hβ γ hγ hβγ ↦
          (hαLim.1.of_mem (range_subset_of_mem_function hfCofM.1.1 _
            (value_mem_range hfCofM.1.1 hγ))).transitive _ (hfCofM.1.2 β hβ γ hγ hβγ)⟩
      have hEqCof : cofinality αM = cofinality κM :=
        cofinality_eq_of_isNondecreasing_of_isCofinal hκLimM hαLim hfNondec hfCofM.2
      exact hκRegM.symm.trans hEqCof.symm)
    he3
  rw [vbFormulaVal_and, vbFormulaVal_and, vbFormulaVal_and,
    hLimαOne, hLimκOne, hRegκOne3, hCofOne,
    hB.meet_self hB.one_mem, hB.meet_self hB.one_mem, hB.meet_self hB.one_mem,
    vbFormulaVal_rew_bind] at hImp
  have h1 :
      (fun i : Fin 2 ↦
        ((![#1, #2] : Fin 2 → Semiterm ℒₛₑₜ Empty 3) i).val (M := V) e3 Empty.elim) =
      ![vbCheck o κ, vbCheck o α] := by funext i; fin_cases i <;> rfl
  rw [h1] at hImp
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o κ, vbCheck o α])
      (fun i ↦ by fin_cases i <;> exact vbCheck_inBooleanUniverse hB _)
      (fun a ↦ Empty.elim a) cofinalityEqForm) hImp

private def alephAuxMetaForm : Semisentence ℒₛₑₜ 7 :=
  (Rew.bind ![#1] Empty.elim ▹ IsOrdinal.dfn) ⋏
  boundedInsertGraph #2 #1 #1 ⋏
  (Rew.bind ![#4] Empty.elim ▹ boundedIsEmpty) ⋏
  (Rew.bind ![#5] Empty.elim ▹ boundedIsOmega)

private theorem alephAuxMetaForm_membershipBounded : IsMembershipBounded alephAuxMetaForm :=
  .and (isOrdinal_membershipBounded.rew _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedIsEmpty_membershipBounded.rew _)
        (boundedIsOmega_membershipBounded.rew _)))

private def alephSuccStepForm : Semisentence ℒₛₑₜ 7 :=
  membershipBall #1
    (membershipBex #3
      (membershipBex #5
        (membershipBex #6
          (boundedInsertGraph #2 #3 #3 ⋏
            boundedPairMemGraph #4 #3 #1 ⋏
            boundedPairMemGraph #4 #2 #0 ⋏
            (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm)))))

private theorem eval_boundedAlephWitness_iff
    {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (FM αM sαM RM zM wM κM : W) :
    W ⊧/![FM, αM, sαM, RM, zM, wM, κM] boundedAlephWitness ↔
      FM ∈ RM ^ sαM ∧ ⟨zM, wM⟩ₖ ∈ FM ∧ ⟨αM, κM⟩ₖ ∈ FM ∧
        ∀ γM ∈ sαM, IsLimitOrdinal γM → ∀ vM ∈ RM, ⟨γM, vM⟩ₖ ∈ FM →
          (∀ yM ∈ vM, ∃ βM ∈ γM, ∃ z' ∈ RM, ⟨βM, z'⟩ₖ ∈ FM ∧ yM ∈ z') ∧
          (∀ βM ∈ γM, ∀ z' ∈ RM, ⟨βM, z'⟩ₖ ∈ FM → ∀ yM ∈ z', yM ∈ vM) := by
  simp [boundedAlephWitness, Semiformula.Evalb, Tarski.Structure.rel]

private theorem eval_alephAuxMetaForm_iff
    {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (FM αM sαM RM zM wM κM : W) :
    W ⊧/![FM, αM, sαM, RM, zM, wM, κM] alephAuxMetaForm ↔
      IsOrdinal αM ∧ sαM = insert αM αM ∧ IsEmpty zM ∧ wM = (ω : W) := by
  simp [alephAuxMetaForm, Semiformula.Evalb, eval_boundedInsertGraph_iff]

private theorem eval_alephSuccStepForm_iff
    {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (FM αM sαM RM zM wM κM : W) :
    W ⊧/![FM, αM, sαM, RM, zM, wM, κM] alephSuccStepForm ↔
      ∀ βM ∈ αM, ∃ sβM ∈ sαM, ∃ uM ∈ RM, ∃ vM ∈ RM,
        sβM = insert βM βM ∧ ⟨βM, uM⟩ₖ ∈ FM ∧ ⟨sβM, vM⟩ₖ ∈ FM ∧ vM = hartogs uM := by
  simp [alephSuccStepForm, Semiformula.Evalb, eval_boundedInsertGraph_iff,
    eval_hartogsEqForm_iff]

private theorem eval_alephEqForm_iff_witness {W : Type*} [SetStructure W] [Nonempty W]
    [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (αM κM : W) :
    W ⊧/![αM, κM] alephEqForm ↔
      IsOrdinal αM ∧ ∃ F' : W, IsFunction F' ∧ domain F' = succ αM ∧
        F' ‘ ∅ = (ω : W) ∧
        (∀ βM ∈ αM, F' ‘ (succ βM) = hartogs (F' ‘ βM)) ∧
        (∀ γM ∈ succ αM, IsLimitOrdinal γM → ∀ yM, yM ∈ F' ‘ γM ↔ ∃ βM ∈ γM, yM ∈ F' ‘ βM) ∧
        F' ‘ αM = κM := by
  simp [alephEqForm, eval_hartogsEqForm_iff, eval_boundedLimitOrdinal_iff]

private theorem models_allClosure_imp_iff_eval {M : Type*} [SetStructure M] [Nonempty M]
    {k : ℕ} (φ ψ : Semisentence ℒₛₑₜ k) :
    M↓[ℒₛₑₜ] ⊧ ∀¹* (φ 🡒 ψ) ↔ ∀ v : Fin k → M, M ⊧/v φ → M ⊧/v ψ := by
  rw [models_iff, Semiformula.eval_allClosure]
  simp only [LogicalConnective.HomClass.map_imply]
  rfl

private theorem models_alephEqForm_of_witness
    (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    M↓[ℒₛₑₜ] ⊧ ∀¹* ((boundedAlephWitness ⋏ alephAuxMetaForm ⋏ alephSuccStepForm) 🡒
      (Rew.bind ![#1, #6] Empty.elim ▹ alephEqForm)) := by
  rw [models_allClosure_imp_iff_eval]
  intro v hAnt
  have hvEq : v = ![v 0, v 1, v 2, v 3, v 4, v 5, v 6] := by
    funext i; fin_cases i <;> rfl
  rw [hvEq] at hAnt ⊢
  generalize v 0 = FM, v 1 = αM, v 2 = sαM, v 3 = RM, v 4 = zM, v 5 = wM, v 6 = κM at hAnt ⊢
  simp only [LogicalConnective.HomClass.map_and] at hAnt
  have h1 : M ⊧/![FM, αM, sαM, RM, zM, wM, κM] boundedAlephWitness ∧
      M ⊧/![FM, αM, sαM, RM, zM, wM, κM] alephAuxMetaForm ∧
      M ⊧/![FM, αM, sαM, RM, zM, wM, κM] alephSuccStepForm := hAnt
  have hWitM := (eval_boundedAlephWitness_iff FM αM sαM RM zM wM κM).mp h1.1
  have hAuxM := (eval_alephAuxMetaForm_iff FM αM sαM RM zM wM κM).mp h1.2.1
  have hSuccM := (eval_alephSuccStepForm_iff FM αM sαM RM zM wM κM).mp h1.2.2
  rw [eval_rew_bind₂]
  change M ⊧/![αM, κM] alephEqForm
  obtain ⟨hFFunM, h0M, hαValM, hLimM⟩ := hWitM
  obtain ⟨hαOrdM, hsαEq, hzEmpty, hwEq⟩ := hAuxM
  have hzEq : zM = ∅ := isEmpty_iff_eq_empty.mp hzEmpty
  subst hsαEq; subst hzEq; subst hwEq
  rw [eval_alephEqForm_iff_witness]
  refine ⟨hαOrdM, FM, ⟨succ αM, RM, hFFunM⟩, domain_eq_of_mem_function hFFunM,
    value_eq_of_kpair_mem hFFunM h0M, ?_, ?_, value_eq_of_kpair_mem hFFunM hαValM⟩
  · intro βM hβαM
    obtain ⟨sβM, _, uM, _, vM, _, hsβEq, huFM, hvFM, hHart⟩ := hSuccM βM hβαM
    rw [value_eq_of_kpair_mem hFFunM huFM]
    change FM ‘ (insert βM βM) = hartogs uM
    rw [← hsβEq, value_eq_of_kpair_mem hFFunM hvFM]
    exact hHart
  · intro γM hγM hγLimM yM
    obtain ⟨vγ, hvγR, hPairγ⟩ := exists_of_mem_function hFFunM γM hγM
    rw [value_eq_of_kpair_mem hFFunM hPairγ]
    obtain ⟨hFwd, hBwd⟩ := hLimM γM hγM hγLimM vγ hvγR hPairγ
    constructor
    · intro hy
      obtain ⟨βM, hβγ, z', _, hβzF, hyz⟩ := hFwd yM hy
      exact ⟨βM, hβγ, (value_eq_of_kpair_mem hFFunM hβzF).symm ▸ hyz⟩
    · rintro ⟨βM, hβγ, hyF⟩
      have hβS : βM ∈ succ αM := (IsOrdinal.succ (α := αM)).transitive _ hγM _ hβγ
      obtain ⟨vβ, hvβR, hPairβ⟩ := exists_of_mem_function hFFunM βM hβS
      rw [value_eq_of_kpair_mem hFFunM hPairβ] at hyF
      exact hBwd βM hβγ vβ hvβR hPairβ yM hyF

private theorem vb_alephSuccStep_eq_one
    (hAC : HasChoice V)
    {e P R B J M C z o α F : V}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hα : IsOrdinal α)
    (hFSpec : ∀ β ∈ succ α, ⟨β, aleph β⟩ₖ ∈ F) :
    vbFormulaVal B J M C z o
      ![vbCheck o F, vbCheck o α, vbCheck o (succ α), vbCheck o (range F),
        vbCheck o (∅ : V), vbCheck o (ω : V), vbCheck o (aleph α)] Empty.elim
      alephSuccStepForm = o := by
  have hB := hc.1.1
  let RF := range F
  let e7 : Fin 7 → V :=
    ![vbCheck o F, vbCheck o α, vbCheck o (succ α), vbCheck o RF,
      vbCheck o (∅ : V), vbCheck o (ω : V), vbCheck o (aleph α)]
  have he7 : ∀ i : Fin 7, InBooleanUniverse B (e7 i) := by
    intro i; fin_cases i <;> exact vbCheck_inBooleanUniverse hB _
  apply (vbFormulaVal_membershipBall_check_eq_one_iff hc.1 he7 rfl _).mpr
  intro β hβα
  have hβOrd : IsOrdinal β := hα.of_mem hβα
  have hβS : β ∈ succ α := mem_succ_iff.mpr (Or.inr hβα)
  have hSβS : succ β ∈ succ α := by
    let : IsOrdinal β := hβOrd
    let : IsOrdinal α := hα
    have hSub : succ β ⊆ α := fun z hz ↦
      (mem_succ_iff.mp hz).elim (fun h ↦ h ▸ hβα) (hα.toIsTransitive.transitive _ hβα z)
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact mem_succ_iff.mpr (Or.inl hEq)
    · exact mem_succ_iff.mpr (Or.inr hMem)
  let : IsOrdinal β := hβOrd
  let u := aleph β
  let v := aleph (succ β)
  have hvEq : v = hartogs u := aleph_succ β
  have huF : ⟨β, u⟩ₖ ∈ F := hFSpec β hβS
  have hvF : ⟨succ β, v⟩ₖ ∈ F := hFSpec (succ β) hSβS
  have huRF : u ∈ RF := mem_range_of_kpair_mem huF
  have hvRF : v ∈ RF := mem_range_of_kpair_mem hvF
  have he8 : ∀ i : Fin 8, InBooleanUniverse B ((vbCheck o β :> e7) i) :=
    fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB β) he7 i
  have he9 : ∀ i : Fin 9, InBooleanUniverse B ((vbCheck o (succ β) :> vbCheck o β :> e7) i) :=
    fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB (succ β)) he8 i
  have he10 : ∀ i : Fin 10, InBooleanUniverse B
      ((vbCheck o u :> vbCheck o (succ β) :> vbCheck o β :> e7) i) :=
    fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB u) he9 i
  have he11 : ∀ i : Fin 11, InBooleanUniverse B
      ((vbCheck o v :> vbCheck o u :> vbCheck o (succ β) :> vbCheck o β :> e7) i) :=
    fun i ↦ Fin.cases (vbCheck_inBooleanUniverse hB v) he10 i
  let e11 : Fin 11 → V := vbCheck o v :> vbCheck o u :> vbCheck o (succ β) :> vbCheck o β :> e7
  let raw11 : Fin 11 → V :=
    v :> u :> succ β :> β :> ![F, α, succ α, RF, (∅ : V), (ω : V), aleph α]
  have hRawCheck : (vbCheck o ∘ raw11) = e11 := by funext i; fin_cases i <;> rfl
  have hE11 : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
  let bodyMB : Semisentence ℒₛₑₜ 11 :=
    boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏ boundedPairMemGraph #4 #2 #0
  have hBodyMB : IsMembershipBounded bodyMB :=
    .and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedPairMemGraph_membershipBounded _ _ _))
  have hBodyOne : vbFormulaVal B J M C z o e11 Empty.elim bodyMB = o := by
    have hEval : V ⊧/raw11 bodyMB := by
      suffices H : succ β = insert β β ∧ ⟨β, u⟩ₖ ∈ F ∧ ⟨succ β, v⟩ₖ ∈ F by
        simpa [bodyMB, raw11, eval_boundedInsertGraph_iff, eval_boundedPairMemGraph_iff] using H
      exact ⟨rfl, huF, hvF⟩
    have hUp := (hBodyMB.eval_iff_vbFormulaVal_check_eq_one hc.1 raw11 Empty.elim).mp hEval
    rwa [hRawCheck, hE11] at hUp
  have hHartogsOne : vbFormulaVal B J M C z o e11 Empty.elim
      (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm) = o := by
    rw [vbFormulaVal_rew_bind]
    have h1 :
        (fun i : Fin 2 ↦
          ((![#0, #1] : Fin 2 → Semiterm ℒₛₑₜ Empty 11) i).val (M := V) e11 Empty.elim) =
        ![vbCheck o v, vbCheck o u] := by funext i; fin_cases i <;> rfl
    rw [h1, hvEq]
    exact vb_hartogs_check_of_ccc hAC hPO hCCC hc aleph_isCardinal
  have hInner11 : vbFormulaVal B J M C z o e11 Empty.elim
      (Semiformula.rel Language.Set.Rel.mem ![#0, #7] ⋏
        (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
          boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm))) = o := by
    rw [vbFormulaVal_and]
    have hMemV : vbFormulaVal B J M C z o e11 Empty.elim
        (Semiformula.rel Language.Set.Rel.mem ![#0, #7]) = o := by
      change vbMemVal B J M C z (vbCheck o v) (vbCheck o RF) = o
      exact vbMemVal_vbCheck_of_mem hc.1 hvRF
    have hConj : vbFormulaVal B J M C z o e11 Empty.elim
        (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
          boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm)) = o := by
      have hB1 := vbFormulaVal_mem hc.1 (ε := Empty.elim) he11
        (fun a ↦ Empty.elim a) (boundedInsertGraph #2 #3 #3)
      have hB2 := vbFormulaVal_mem hc.1 (ε := Empty.elim) he11
        (fun a ↦ Empty.elim a) (boundedPairMemGraph #4 #3 #1)
      have hB3 := vbFormulaVal_mem hc.1 (ε := Empty.elim) he11
        (fun a ↦ Empty.elim a) (boundedPairMemGraph #4 #2 #0)
      simp only [bodyMB, vbFormulaVal_and] at hBodyOne
      have h1 : vbFormulaVal B J M C z o e11 Empty.elim (boundedInsertGraph #2 #3 #3) = o :=
        hB.eq_one_of_one_le hB1 (hBodyOne ▸ hB.meet_le_left hB1 (hB.meet_mem hB2 hB3))
      have h23 : M ‘ ⟨vbFormulaVal B J M C z o e11 Empty.elim (boundedPairMemGraph #4 #3 #1),
          vbFormulaVal B J M C z o e11 Empty.elim (boundedPairMemGraph #4 #2 #0)⟩ₖ = o :=
        hB.eq_one_of_one_le (hB.meet_mem hB2 hB3)
          (hBodyOne ▸ hB.meet_le_right hB1 (hB.meet_mem hB2 hB3))
      have h2 : vbFormulaVal B J M C z o e11 Empty.elim (boundedPairMemGraph #4 #3 #1) = o :=
        hB.eq_one_of_one_le hB2 (h23 ▸ hB.meet_le_left hB2 hB3)
      have h3 : vbFormulaVal B J M C z o e11 Empty.elim (boundedPairMemGraph #4 #2 #0) = o :=
        hB.eq_one_of_one_le hB3 (h23 ▸ hB.meet_le_right hB2 hB3)
      simp only [vbFormulaVal_and, h1, h2, h3, hHartogsOne, hB.meet_self hB.one_mem]
    rw [hMemV, hConj, hB.meet_self hB.one_mem]
  have hEx10 : vbFormulaVal B J M C z o
      (vbCheck o u :> vbCheck o (succ β) :> vbCheck o β :> e7) Empty.elim
      (membershipBex #6
        (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
          boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm))) = o := by
    have hJ := vbFormulaVal_exs_isClassJoin hc.1 (ε := Empty.elim) he10 (fun a ↦ Empty.elim a)
      (Semiformula.rel Language.Set.Rel.mem ![#0, #7] ⋏
        (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
          boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm)))
    apply hB.eq_one_of_one_le hJ.1
    have hW := hJ.2.1 (vbCheck o v) (vbCheck_inBooleanUniverse hB v)
    dsimp only at hW
    simpa only [membershipBex, e11, hInner11] using hW
  have hEx9 : vbFormulaVal B J M C z o (vbCheck o (succ β) :> vbCheck o β :> e7) Empty.elim
      (membershipBex #5
        (membershipBex #6
          (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
            boundedPairMemGraph #4 #2 #0 ⋏
              (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm)))) = o := by
    have hJ := vbFormulaVal_exs_isClassJoin hc.1 (ε := Empty.elim) he9 (fun a ↦ Empty.elim a)
      (Semiformula.rel Language.Set.Rel.mem ![#0, #6] ⋏
        membershipBex #6
          (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
            boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm)))
    apply hB.eq_one_of_one_le hJ.1
    have hW := hJ.2.1 (vbCheck o u) (vbCheck_inBooleanUniverse hB u)
    dsimp only at hW
    have hMemU : vbFormulaVal B J M C z o
        (vbCheck o u :> vbCheck o (succ β) :> vbCheck o β :> e7) Empty.elim
        (Semiformula.rel Language.Set.Rel.mem ![#0, #6]) = o := by
      change vbMemVal B J M C z (vbCheck o u) (vbCheck o RF) = o
      exact vbMemVal_vbCheck_of_mem hc.1 huRF
    rw [vbFormulaVal_and, hMemU, hEx10, hB.meet_self hB.one_mem] at hW
    exact hW
  have hJ := vbFormulaVal_exs_isClassJoin hc.1 (ε := Empty.elim) he8 (fun a ↦ Empty.elim a)
    (Semiformula.rel Language.Set.Rel.mem ![#0, #4] ⋏
      membershipBex #5
        (membershipBex #6
          (boundedInsertGraph #2 #3 #3 ⋏ boundedPairMemGraph #4 #3 #1 ⋏
            boundedPairMemGraph #4 #2 #0 ⋏ (Rew.bind ![#0, #1] Empty.elim ▹ hartogsEqForm))))
  apply hB.eq_one_of_one_le hJ.1
  have hW := hJ.2.1 (vbCheck o (succ β)) (vbCheck_inBooleanUniverse hB (succ β))
  dsimp only at hW
  have hMemSβ : vbFormulaVal B J M C z o (vbCheck o (succ β) :> vbCheck o β :> e7) Empty.elim
      (Semiformula.rel Language.Set.Rel.mem ![#0, #4]) = o := by
    change vbMemVal B J M C z (vbCheck o (succ β)) (vbCheck o (succ α)) = o
    exact vbMemVal_vbCheck_of_mem hc.1 hSβS
  rw [vbFormulaVal_and, hMemSβ, hEx9, hB.meet_self hB.one_mem] at hW
  exact hW

/-- In `V^B` for a c.c.c. poset `(P, R)`, `aleph α` is preserved for every ordinal `α` of `V`:
`⟦alephEqForm(α̌, (aleph α)̌)⟧^{V^B} = o`. -/
theorem vb_aleph_check_of_ccc
    (hAC : HasChoice V)
    {e P R B J M C z o α : V}
    (hPO : IsPartialOrderOn R P)
    (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    (hα : IsOrdinal α) :
    vbFormulaVal B J M C z o ![vbCheck o α, vbCheck o (aleph α)]
      Empty.elim alephEqForm = o := by
  have hB := hc.1.1
  let F : V := classFunctionRestriction aleph aleph.definable (succ α)
  have hFIsFun : IsFunction F := classFunctionRestriction.isFunction aleph aleph.definable (succ α)
  have hFDom : domain F = succ α := domain_classFunctionRestriction aleph aleph.definable (succ α)
  let RF := range F
  have hFFun : F ∈ RF ^ succ α := hFDom ▸ hFIsFun.mem_function
  let e7 : Fin 7 → V :=
    ![vbCheck o F, vbCheck o α, vbCheck o (succ α), vbCheck o RF,
      vbCheck o (∅ : V), vbCheck o (ω : V), vbCheck o (aleph α)]
  have he7 : ∀ i : Fin 7, InBooleanUniverse B (e7 i) := by
    intro i; fin_cases i <;> exact vbCheck_inBooleanUniverse hB _
  -- 1. `boundedAlephWitness` holds on `e7` with value `o`.
  have hWitV : V ⊧/![F, α, succ α, RF, (∅ : V), (ω : V), aleph α] boundedAlephWitness := by
    suffices H :
        F ∈ RF ^ succ α ∧ ⟨(∅ : V), (ω : V)⟩ₖ ∈ F ∧ ⟨α, aleph α⟩ₖ ∈ F ∧
        ∀ γ ∈ succ α, IsLimitOrdinal γ → ∀ v ∈ RF, ⟨γ, v⟩ₖ ∈ F →
          (∀ y ∈ v, ∃ β ∈ γ, ∃ z ∈ RF, ⟨β, z⟩ₖ ∈ F ∧ y ∈ z) ∧
          (∀ β ∈ γ, ∀ z ∈ RF, ⟨β, z⟩ₖ ∈ F → ∀ y ∈ z, y ∈ v) by
      simpa [boundedAlephWitness, Semiformula.Evalb, Tarski.Structure.rel,
        Matrix.constant_eq_singleton] using H
    have h0S : (∅ : V) ∈ succ α := by
      let := hα
      rcases IsOrdinal.mem_trichotomy (α := (0 : V)) (β := α) with h | h | h
      · exact mem_succ_iff.mpr (Or.inr (by simpa [zero_def] using h))
      · exact mem_succ_iff.mpr (Or.inl (by simpa [zero_def] using h))
      · simp [zero_def] at h
    refine ⟨hFFun, ?_,
      kpair_mem_classFunctionRestriction.mpr ⟨mem_succ_iff.mpr (Or.inl rfl), rfl⟩, ?_⟩
    · exact kpair_mem_classFunctionRestriction.mpr ⟨h0S, aleph_empty.symm⟩
    · intro γ hγ hγLim v _ hγv
      have hvEq : v = aleph γ := (kpair_mem_classFunctionRestriction.mp hγv).2
      constructor
      · intro y hyv
        rw [hvEq, mem_aleph_limit_iff hγLim] at hyv
        obtain ⟨β, hβγ, hyβ⟩ := hyv
        have hβS : β ∈ succ α := (IsOrdinal.succ (α := α)).transitive _ hγ _ hβγ
        have hβzF : ⟨β, aleph β⟩ₖ ∈ F := kpair_mem_classFunctionRestriction.mpr ⟨hβS, rfl⟩
        exact ⟨β, hβγ, aleph β, mem_range_of_kpair_mem hβzF, hβzF, hyβ⟩
      · intro β hβγ z _ hβz y hyz
        have hzEq : z = aleph β := (kpair_mem_classFunctionRestriction.mp hβz).2
        rw [hvEq, mem_aleph_limit_iff hγLim]
        exact ⟨β, hβγ, hzEq ▸ hyz⟩
  have hWitOne : vbFormulaVal B J M C z o e7 Empty.elim boundedAlephWitness = o := by
    have hUp := (boundedAlephWitness_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![F, α, succ α, RF, (∅ : V), (ω : V), aleph α] Empty.elim).mp hWitV
    have h1 : (vbCheck o ∘ ![F, α, succ α, RF, (∅ : V), (ω : V), aleph α]) = e7 := by
      funext i; fin_cases i <;> rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1, hE] at hUp
  -- 2. `alephAuxMetaForm` holds on `e7` with value `o`.
  have hAuxOne : vbFormulaVal B J M C z o e7 Empty.elim alephAuxMetaForm = o := by
    have hAuxV : V ⊧/![F, α, succ α, RF, (∅ : V), (ω : V), aleph α] alephAuxMetaForm := by
      suffices H : IsOrdinal α ∧ succ α = insert α α ∧ IsEmpty (∅ : V) ∧ (ω : V) = (ω : V) by
        simpa [alephAuxMetaForm, Semiformula.Evalb, eval_boundedInsertGraph_iff,
          Matrix.constant_eq_singleton] using H
      exact ⟨hα, rfl, isEmpty_iff_eq_empty.mpr rfl, rfl⟩
    have hUp := (alephAuxMetaForm_membershipBounded.eval_iff_vbFormulaVal_check_eq_one hc.1
      ![F, α, succ α, RF, (∅ : V), (ω : V), aleph α] Empty.elim).mp hAuxV
    have h1 : (vbCheck o ∘ ![F, α, succ α, RF, (∅ : V), (ω : V), aleph α]) = e7 := by
      funext i; fin_cases i <;> rfl
    have hE : (vbCheck o ∘ Empty.elim) = Empty.elim := by funext a; exact Empty.elim a
    rwa [h1, hE] at hUp
  -- 3. `alephSuccStepForm` holds on `e7` with value `o`.
  have hSuccOne : vbFormulaVal B J M C z o e7 Empty.elim alephSuccStepForm = o :=
    vb_alephSuccStep_eq_one hAC hPO hCCC hc hα
      (fun β hβ ↦ kpair_mem_classFunctionRestriction.mpr ⟨hβ, rfl⟩)
  -- 4. Transfer `models_alephEqForm_of_witness` into `V^B`.
  have hImp := vb_le_of_models_allClosure_imp hc.1 𝗭𝗙 (vbModels_ZF hc.1)
    (φ := boundedAlephWitness ⋏ alephAuxMetaForm ⋏ alephSuccStepForm)
    (ψ := Rew.bind ![#1, #6] Empty.elim ▹ alephEqForm)
    (fun M _ _ _ ↦ models_alephEqForm_of_witness M) he7
  rw [vbFormulaVal_and, vbFormulaVal_and, hWitOne, hAuxOne, hSuccOne,
    hB.meet_self hB.one_mem, hB.meet_self hB.one_mem, vbFormulaVal_rew_bind] at hImp
  have h1 :
      (fun i : Fin 2 ↦
        ((![#1, #6] : Fin 2 → Semiterm ℒₛₑₜ Empty 7) i).val (M := V) e7 Empty.elim) =
      ![vbCheck o α, vbCheck o (aleph α)] := by funext i; fin_cases i <;> rfl
  rw [h1] at hImp
  exact hB.eq_one_of_one_le
    (vbFormulaVal_mem hc.1 (ε := Empty.elim) (e := ![vbCheck o α, vbCheck o (aleph α)])
      (fun i ↦ by fin_cases i <;> exact vbCheck_inBooleanUniverse hB _)
      (fun a ↦ Empty.elim a) alephEqForm) hImp

end VBPreservation

/-! ### Part 5: Transfer to Poset Generic Extensions `PosetGenericExtension` -/

section GenericExtensionCCCPreservation
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {M : Set V} [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem genericExtension_eval_of_vb_eq_one
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M)
    {G : V} {e P R B j m c z o : M}
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    {n : ℕ} (φ : Semisentence ℒₛₑₜ n) (a : Fin n → M)
    (hOne : vbFormulaVal B j m c z o (fun i ↦ vbCheck o (a i)) Empty.elim φ = o) :
    Semiformula.Eval (M := (PosetGenericExtension M e B m c z G))
      (fun i ↦ ⟨(a i).val, subset_posetGenericExtension hM hc hGen (a i).property⟩)
      Empty.elim φ := by
  have hB := hc.1.1
  let eᵥ : Fin n → M := fun i ↦ vbCheck o (a i)
  let ε0 : Empty → M := Empty.elim
  have heᵥ : ∀ i, InBooleanUniverse B (eᵥ i) := fun i ↦ vbCheck_inBooleanUniverse hB (a i)
  have hε0 : ∀ x, InBooleanUniverse B (ε0 x) := fun x ↦ Empty.elim x
  have hTruth := eval_posetGenericExtension_iff hM hc hGen φ eᵥ ε0 heᵥ hε0
  have hValEq : (fun i ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (eᵥ i).val,
      vbPosetVal_mem_posetGenericExtension (heᵥ i)⟩ : PosetGenericExtension M e B m c z G)) =
      (fun i ↦ ⟨(a i).val, subset_posetGenericExtension hM hc hGen (a i).property⟩) := by
    funext i
    apply Subtype.ext
    change vbPosetVal e.val B.val m.val c.val z.val G (vbCheck o (a i)).val = (a i).val
    rw [vbPosetVal_eq_vbVal]
    exact vbVal_check hM (hGen.generatedFilter_isFilter hM hc).one_mem (a i)
  have hEmptyEq : (fun x : Empty ↦ (⟨vbPosetVal e.val B.val m.val c.val z.val G (ε0 x).val,
      vbPosetVal_mem_posetGenericExtension (hε0 x)⟩ : PosetGenericExtension M e B m c z G)) =
      Empty.elim := funext fun x ↦ Empty.elim x
  rw [hValEq, hEmptyEq] at hTruth
  apply hTruth.mpr
  obtain ⟨p, hpG⟩ := hGen.1.2.1
  have hpP : p ∈ P.val := hGen.1.1 p hpG
  let pM : M := ⟨p, hM P.val P.property p hpP⟩
  refine ⟨pM, hpG, hpP, ?_⟩
  rw [hOne]
  exact hB.le_one (hc.mem_carrier hpP)

/-- In a c.c.c. poset generic extension `M[G]` of `M ⊧ ZFC`, every regular uncountable cardinal
of `M` remains regular in `M[G]`. -/
theorem posetGenericExtension_isRegular_of_ccc
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {e P R B j m c z o lam : M}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    (hCard : IsCardinal lam) (hωLam : (ω : M) ∈ lam) (hReg : IsRegular lam) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
      posetGenericExtension_models_Z hM hc hGen
    IsRegular (⟨lam.val, subset_posetGenericExtension hM hc hGen lam.property⟩ :
      PosetGenericExtension M e B m c z G) := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
    posetGenericExtension_models_Z hM hc hGen
  have hEv := genericExtension_eval_of_vb_eq_one hM hc hGen isRegularForm ![lam]
    (by
      have h1 : (fun i : Fin 1 ↦ vbCheck o (![lam] i)) = ![vbCheck o lam] := by
        funext i; fin_cases i; rfl
      rw [h1]
      exact vb_isRegular_check_of_ccc hAC hPO hCCC hc hCard hωLam hReg)
  have h1 : (fun i : Fin 1 ↦ (⟨(![lam] i).val,
      subset_posetGenericExtension hM hc hGen (![lam] i).property⟩ :
      PosetGenericExtension M e B m c z G)) =
      ![⟨lam.val, subset_posetGenericExtension hM hc hGen lam.property⟩] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_isRegularForm_iff _).mp hEv

/-- In a c.c.c. poset generic extension `M[G]` of `M ⊧ ZFC`, every cardinal of `M` remains a
cardinal in `M[G]`. -/
theorem posetGenericExtension_isCardinal_of_ccc
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {e P R B j m c z o κ : M}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    (hκ : IsCardinal κ) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
      posetGenericExtension_models_Z hM hc hGen
    IsCardinal (⟨κ.val, subset_posetGenericExtension hM hc hGen κ.property⟩ :
      PosetGenericExtension M e B m c z G) := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
    posetGenericExtension_models_Z hM hc hGen
  have hEv := genericExtension_eval_of_vb_eq_one hM hc hGen isCardinalForm ![κ]
    (by
      have h1 : (fun i : Fin 1 ↦ vbCheck o (![κ] i)) = ![vbCheck o κ] := by
        funext i; fin_cases i; rfl
      rw [h1]
      exact vb_isCardinal_check_of_ccc hAC hPO hCCC hc hκ)
  have h1 : (fun i : Fin 1 ↦ (⟨(![κ] i).val,
      subset_posetGenericExtension hM hc hGen (![κ] i).property⟩ :
      PosetGenericExtension M e B m c z G)) =
      ![⟨κ.val, subset_posetGenericExtension hM hc hGen κ.property⟩] := by
    funext i; fin_cases i; rfl
  rw [h1] at hEv
  exact (eval_isCardinalForm_iff _).mp hEv

/-- In a c.c.c. poset generic extension `M[G]` of `M ⊧ ZFC`, cofinalities of all limit ordinals of
`M` are preserved. -/
theorem posetGenericExtension_cofinality_of_ccc
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {e P R B j m c z o α : M}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    (hα : IsLimitOrdinal α) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
      posetGenericExtension_models_Z hM hc hGen
    cofinality (⟨α.val, subset_posetGenericExtension hM hc hGen α.property⟩ :
        PosetGenericExtension M e B m c z G) =
      ⟨(cofinality α).val, subset_posetGenericExtension hM hc hGen (cofinality α).property⟩ := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭 :=
    posetGenericExtension_models_Z hM hc hGen
  have hEv := genericExtension_eval_of_vb_eq_one hM hc hGen cofinalityEqForm ![cofinality α, α]
    (by
      have h1 : (fun i : Fin 2 ↦ vbCheck o (![cofinality α, α] i)) =
          ![vbCheck o (cofinality α), vbCheck o α] := by
        funext i; fin_cases i <;> rfl
      rw [h1]
      exact vb_cofinality_check_of_ccc hAC hPO hCCC hc hα)
  have h1 : (fun i : Fin 2 ↦ (⟨(![cofinality α, α] i).val,
      subset_posetGenericExtension hM hc hGen (![cofinality α, α] i).property⟩ :
      PosetGenericExtension M e B m c z G)) =
      ![⟨(cofinality α).val, subset_posetGenericExtension hM hc hGen (cofinality α).property⟩,
        ⟨α.val, subset_posetGenericExtension hM hc hGen α.property⟩] := by
    funext i; fin_cases i <;> rfl
  rw [h1] at hEv
  exact ((eval_cofinalityEqForm_iff _ _).mp hEv).symm

/-- In a c.c.c. poset generic extension `M[G]` of `M ⊧ ZFC`, all `ℵ_α` values are preserved. -/
theorem posetGenericExtension_aleph_of_ccc
    (hM : ∀ a ∈ M, ∀ b ∈ a, b ∈ M) (hAC : HasChoice M)
    {G : V} {e P R B j m c z o α : M}
    (hPO : IsPartialOrderOn R P) (hCCC : IsPosetCCC P R)
    (hc : IsPosetBooleanCompletion e P R B j m c z o)
    (hGen : IsGenericPosetFilterOn G P R)
    (hα : IsOrdinal α) :
    have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
      posetGenericExtension_models_ZF hM hc hGen
    aleph (⟨α.val, subset_posetGenericExtension hM hc hGen α.property⟩ :
        PosetGenericExtension M e B m c z G) =
      ⟨(aleph α).val, subset_posetGenericExtension hM hc hGen (aleph α).property⟩ := by
  have : (PosetGenericExtension M e B m c z G)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
    posetGenericExtension_models_ZF hM hc hGen
  have hEv := genericExtension_eval_of_vb_eq_one hM hc hGen alephEqForm ![α, aleph α]
    (by
      have h1 : (fun i : Fin 2 ↦ vbCheck o (![α, aleph α] i)) =
          ![vbCheck o α, vbCheck o (aleph α)] := by
        funext i; fin_cases i <;> rfl
      rw [h1]
      exact vb_aleph_check_of_ccc hAC hPO hCCC hc hα)
  have h1 : (fun i : Fin 2 ↦ (⟨(![α, aleph α] i).val,
      subset_posetGenericExtension hM hc hGen (![α, aleph α] i).property⟩ :
      PosetGenericExtension M e B m c z G)) =
      ![⟨α.val, subset_posetGenericExtension hM hc hGen α.property⟩,
        ⟨(aleph α).val, subset_posetGenericExtension hM hc hGen (aleph α).property⟩] := by
    funext i; fin_cases i <;> rfl
  rw [h1] at hEv
  exact ((eval_alephEqForm_iff _ _).mp hEv).2.symm

end GenericExtensionCCCPreservation

end FFL.FirstOrder.SetTheory
