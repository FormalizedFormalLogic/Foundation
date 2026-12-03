module

public import Foundation.FirstOrder.SetTheory.Forcing.UniverseHierarchy

/-!
# First-Order Semantics in the Boolean-Valued Universe V^B

Boolean-valued formula evaluation `vbFormulaVal` in `V^B`, substitution, rewriting,
and bounded quantifier identities.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Boolean-Valued Formula Semantics and Equality Congruence on the Proper Class `V^B`

Given a complete Boolean algebra `(B, j, m, c, z, o)` in `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`), we extend
the set-domain Boolean-valued semantics of `BooleanValuedModel` to the proper class `V^B`
(`InBooleanUniverse B`):
1. **Class-indexed Boolean joins and meets** (`IsBooleanClassJoin`, `IsBooleanClassMeet`,
   `booleanClassJoin`, `booleanClassMeet`) together with infinite De Morgan laws and infinite
   distributivity of binary meet `m` over arbitrary joins (`isBooleanFamilyJoin_meet_left`,
   `isBooleanJoin_meet_left`).
2. **Formula valuation `vbFormulaVal`** on `V^B`: atomic `=` and `∈` use `vbEqVal` and `vbMemVal`,
   propositional connectives use `c`, `m`, `j`, and quantifiers `∀¹` / `∃¹` range over the entire
   proper class `InBooleanUniverse B`. Because `B` is a set and every formula's value graph is
   first-order definable in `ZF` (`vbFormulaVal_mem_and_definable`), the set of instance values
   exists by Separation on `B`, yielding exact class-join and class-meet characterizations in pure
   `ZF` (choice-free).
3. **Boolean substitutivity of equality on `V^B`** (`vbFormulaVal_congr_update`,
   `vbFormulaVal_congr_head`): for every formula `φ` and `x, y ∈ V^B`,
   `‖x = y‖ ∧ ⟦φ(x, …)⟧ ≤_B ⟦φ(y, …)⟧`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Infinite Distributivity of Meet over Joins (Pure Z) -/

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

/-- Infinite distributivity (left): binary meet `m` distributes over any family join in `B`. -/
theorem isBooleanFamilyJoin_meet_left {M p b : V} {f : V → V}
    (hp : p ∈ B) (hf : ∀ x ∈ M, f x ∈ B)
    (hJ : IsBooleanFamilyJoin B m c z M f b) :
    IsBooleanFamilyJoin B m c z M (fun x ↦ m ‘ ⟨p, f x⟩ₖ) (m ‘ ⟨p, b⟩ₖ) := by
  refine ⟨h.meet_mem hp hJ.1, ?_, ?_⟩
  · intro x hx
    exact h.meet_mono hp hp (hf x hx) hJ.1 (h.order_refl hp) (hJ.2.1 x hx)
  · intro d hd hUb
    apply (h.meet_le_iff_le_compl_join hp hJ.1 hd).mpr
    apply hJ.2.2 (j ‘ ⟨c ‘ p, d⟩ₖ) (h.join_mem (h.compl_mem hp) hd)
    intro x hx
    exact (h.meet_le_iff_le_compl_join hp (hf x hx) hd).mp (hUb x hx)

/-- Infinite distributivity (right): binary meet `m` distributes over any family join in `B`. -/
theorem isBooleanFamilyJoin_meet_right {M p b : V} {f : V → V}
    (hp : p ∈ B) (hf : ∀ x ∈ M, f x ∈ B)
    (hJ : IsBooleanFamilyJoin B m c z M f b) :
    IsBooleanFamilyJoin B m c z M (fun x ↦ m ‘ ⟨f x, p⟩ₖ) (m ‘ ⟨b, p⟩ₖ) := by
  have hL := h.isBooleanFamilyJoin_meet_left hp hf hJ
  rw [h.meet_comm hp hJ.1] at hL
  refine ⟨hL.1, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [h.meet_comm (hf x hx) hp]
    exact hL.2.1 x hx
  · intro d hd hUb
    apply hL.2.2 d hd
    intro x hx
    dsimp only
    rw [h.meet_comm hp (hf x hx)]
    exact hUb x hx

/-- Infinite distributivity of `m` over `IsBooleanJoin` on a set `H ⊆ B`. -/
theorem isBooleanJoin_meet_left {H p b : V}
    (hHB : H ⊆ B) (hp : p ∈ B) (hJ : IsBooleanJoin B m c z H b) :
    IsBooleanFamilyJoin B m c z H (fun x ↦ m ‘ ⟨p, x⟩ₖ) (m ‘ ⟨p, b⟩ₖ) := by
  have hFam : IsBooleanFamilyJoin B m c z H id b :=
    ⟨hJ.1.1, fun x hx ↦ hJ.1.2 x hx, fun d hd hUb ↦ hJ.2 d ⟨hd, hUb⟩⟩
  exact h.isBooleanFamilyJoin_meet_left hp hHB hFam

end IsBooleanAlgebraOn

/-! ### Class-Indexed Boolean Joins and Meets -/

/-- `b` is the least upper bound in `B` of the class-indexed family `{f x | P x}`. -/
def IsBooleanClassJoin (B m c z : V) (P : V → Prop) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x, P x → ⟨f x, b⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x, P x → ⟨f x, d⟩ₖ ∈ booleanOrder B m c z) → ⟨b, d⟩ₖ ∈ booleanOrder B m c z

/-- `b` is the greatest lower bound in `B` of the class-indexed family `{f x | P x}`. -/
def IsBooleanClassMeet (B m c z : V) (P : V → Prop) (f : V → V) (b : V) : Prop :=
  b ∈ B ∧
  (∀ x, P x → ⟨b, f x⟩ₖ ∈ booleanOrder B m c z) ∧
  ∀ d ∈ B, (∀ x, P x → ⟨d, f x⟩ₖ ∈ booleanOrder B m c z) → ⟨d, b⟩ₖ ∈ booleanOrder B m c z

/-- The unique least upper bound in `B` of `{f x | P x}` (when it exists). -/
noncomputable def booleanClassJoin (B m c z : V) (P : V → Prop) (f : V → V) : V :=
  Classical.epsilon (IsBooleanClassJoin B m c z P f)

/-- The unique greatest lower bound in `B` of `{f x | P x}` (when it exists). -/
noncomputable def booleanClassMeet (B m c z : V) (P : V → Prop) (f : V → V) : V :=
  Classical.epsilon (IsBooleanClassMeet B m c z P f)

theorem isBooleanClassJoin_of_isBooleanJoin {B m c z H b : V} {P : V → Prop} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x, P x ∧ y = f x)
    (hb : IsBooleanJoin B m c z H b) :
    IsBooleanClassJoin B m c z P f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

theorem isBooleanClassMeet_of_isBooleanMeet {B m c z H b : V} {P : V → Prop} {f : V → V}
    (hH : ∀ y, y ∈ H ↔ ∃ x, P x ∧ y = f x)
    (hb : IsBooleanMeet B m c z H b) :
    IsBooleanClassMeet B m c z P f b := by
  refine ⟨hb.1.1, ?_, ?_⟩
  · intro x hx
    exact hb.1.2 (f x) ((hH (f x)).mpr ⟨x, hx, rfl⟩)
  · intro d hd hBound
    apply hb.2 d
    refine ⟨hd, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hH y).mp hy
    exact hBound x hx

namespace IsBooleanAlgebraOn
variable {B j m c z o : V} (h : IsBooleanAlgebraOn B j m c z o)
include h

theorem isBooleanClassJoin_unique {P : V → Prop} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanClassJoin B m c z P f b₁) (hb₂ : IsBooleanClassJoin B m c z P f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₁.2.2 b₂ hb₂.1 hb₂.2.1) (hb₂.2.2 b₁ hb₁.1 hb₁.2.1)

theorem isBooleanClassMeet_unique {P : V → Prop} {f : V → V} {b₁ b₂ : V}
    (hb₁ : IsBooleanClassMeet B m c z P f b₁) (hb₂ : IsBooleanClassMeet B m c z P f b₂) :
    b₁ = b₂ :=
  h.order_antisymm hb₁.1 hb₂.1 (hb₂.2.2 b₁ hb₁.1 hb₁.2.1) (hb₁.2.2 b₂ hb₂.1 hb₂.2.1)

theorem booleanClassJoin_eq_of {P : V → Prop} {f : V → V} {b : V}
    (hb : IsBooleanClassJoin B m c z P f b) :
    booleanClassJoin B m c z P f = b :=
  h.isBooleanClassJoin_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

theorem booleanClassMeet_eq_of {P : V → Prop} {f : V → V} {b : V}
    (hb : IsBooleanClassMeet B m c z P f b) :
    booleanClassMeet B m c z P f = b :=
  h.isBooleanClassMeet_unique (Classical.epsilon_spec ⟨b, hb⟩) hb

/-- Infinite De Morgan law for class-indexed joins. -/
theorem isBooleanClassJoin_compl_iff {P : V → Prop} {f : V → V} {b : V}
    (hf : ∀ x, P x → f x ∈ B) (hb : b ∈ B) :
    IsBooleanClassJoin B m c z P f b ↔
      IsBooleanClassMeet B m c z P (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  constructor
  · intro hJ
    refine ⟨h.compl_mem hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mpr (hJ.2.1 x hx)
    · intro d hd hLow
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hUb : ∀ x, P x → ⟨f x, c ‘ d⟩ₖ ∈ booleanOrder B m c z := by
        intro x hx
        have hxLe := (h.compl_le_compl_iff hd (h.compl_mem (hf x hx))).mpr (hLow x hx)
        rwa [h.compl_involutive (hf x hx)] at hxLe
      have hbLe := hJ.2.2 (c ‘ d) hcd hUb
      have hOut := (h.compl_le_compl_iff hb hcd).mpr hbLe
      rwa [h.compl_involutive hd] at hOut
  · intro hM
    refine ⟨hb, ?_, ?_⟩
    · intro x hx
      exact (h.compl_le_compl_iff (hf x hx) hb).mp (hM.2.1 x hx)
    · intro d hd hUb
      have hcd : c ‘ d ∈ B := h.compl_mem hd
      have hLow : ∀ x, P x → ⟨c ‘ d, c ‘ (f x)⟩ₖ ∈ booleanOrder B m c z := fun x hx ↦
        (h.compl_le_compl_iff (hf x hx) hd).mpr (hUb x hx)
      exact (h.compl_le_compl_iff hb hd).mp (hM.2.2 (c ‘ d) hcd hLow)

/-- Dual infinite De Morgan law for class-indexed meets. -/
theorem isBooleanClassMeet_compl_iff {P : V → Prop} {f : V → V} {b : V}
    (hf : ∀ x, P x → f x ∈ B) (hb : b ∈ B) :
    IsBooleanClassMeet B m c z P f b ↔
      IsBooleanClassJoin B m c z P (fun x ↦ c ‘ (f x)) (c ‘ b) := by
  have h1 := h.isBooleanClassJoin_compl_iff (P := P) (f := fun x ↦ c ‘ (f x)) (b := c ‘ b)
    (fun x hx ↦ h.compl_mem (hf x hx)) (h.compl_mem hb)
  rw [h.compl_involutive hb] at h1
  have hEq : IsBooleanClassMeet B m c z P (fun x ↦ c ‘ (c ‘ (f x))) b ↔
      IsBooleanClassMeet B m c z P f b := by
    simp only [IsBooleanClassMeet]
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · exact forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)]
    · exact forall₂_congr fun d _ ↦ imp_congr_left
        (forall₂_congr fun x hx ↦ by rw [h.compl_involutive (hf x hx)])
  exact hEq.symm.trans h1.symm

end IsBooleanAlgebraOn

/-! ### Boolean-Valued Formula Semantics on the Proper Class `V^B` -/

/-- The Boolean truth value `⟦φ⟧^{V^B}` of a first-order formula `φ : Semiformula ℒₛₑₜ ξ n`
in the Boolean-valued universe `V^B` under variable assignments `e : Fin n → V` and `ε : ξ → V`. -/
noncomputable def vbFormulaVal {ξ : Type*} {n : ℕ}
    (B j m c z o : V)
    (e : Fin n → V) (ε : ξ → V) : Semiformula ℒₛₑₜ ξ n → V
  | ⊤ => o
  | ⊥ => z
  | .rel r v =>
    match r with
    | Language.Set.Rel.eq => vbEqVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε)
    | Language.Set.Rel.mem => vbMemVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε)
  | .nrel r v =>
    match r with
    | Language.Set.Rel.eq =>
      c ‘ (vbEqVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε))
    | Language.Set.Rel.mem =>
      c ‘ (vbMemVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε))
  | φ ⋏ ψ =>
    m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ
  | φ ⋎ ψ =>
    j ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ
  | ∀¹ φ =>
    booleanClassMeet B m c z (InBooleanUniverse B)
      (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)
  | ∃¹ φ =>
    booleanClassJoin B m c z (InBooleanUniverse B)
      (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)

/-- The Boolean truth value of a closed sentence `σ : Sentence ℒₛₑₜ` in `V^B`. -/
noncomputable abbrev vbFormulaValSentence (B j m c z o : V) (σ : Sentence ℒₛₑₜ) : V :=
  vbFormulaVal B j m c z o ![] Empty.elim σ

/-- A sentence holds in `V^B` when its Boolean truth value equals `o`. -/
def VBModelsSentence (B j m c z o : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  vbFormulaValSentence B j m c z o σ = o

/-- A theory holds in `V^B` when every sentence in it evaluates to `o`. -/
def VBModelsTheory (B j m c z o : V) (T : Theory ℒₛₑₜ) : Prop :=
  ∀ σ ∈ T, VBModelsSentence B j m c z o σ

section BasicEquations
variable {B j m c z o : V} {ξ : Type*} {n : ℕ}

@[simp] theorem vbFormulaVal_verum (e : Fin n → V) (ε : ξ → V) :
    vbFormulaVal B j m c z o e ε ⊤ = o := rfl

@[simp] theorem vbFormulaVal_falsum (e : Fin n → V) (ε : ξ → V) :
    vbFormulaVal B j m c z o e ε ⊥ = z := rfl

@[simp] theorem vbFormulaVal_rel_eq (e : Fin n → V) (ε : ξ → V)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (.rel Language.Set.Rel.eq v) =
      vbEqVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε) := rfl

@[simp] theorem vbFormulaVal_rel_mem (e : Fin n → V) (ε : ξ → V)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (.rel Language.Set.Rel.mem v) =
      vbMemVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε) := rfl

@[simp] theorem vbFormulaVal_nrel_eq (e : Fin n → V) (ε : ξ → V)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (.nrel Language.Set.Rel.eq v) =
      c ‘ (vbEqVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε)) := rfl

@[simp] theorem vbFormulaVal_nrel_mem (e : Fin n → V) (ε : ξ → V)
    (v : Fin 2 → Semiterm ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (.nrel Language.Set.Rel.mem v) =
      c ‘ (vbMemVal B j m c z ((v 0).val (M := V) e ε) ((v 1).val (M := V) e ε)) := rfl

@[simp] theorem vbFormulaVal_and (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ ⋏ ψ) =
      m ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ := rfl

@[simp] theorem vbFormulaVal_or (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ ⋎ ψ) =
      j ‘ ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ := rfl

@[simp] theorem vbFormulaVal_all (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    vbFormulaVal B j m c z o e ε (∀¹ φ) =
      booleanClassMeet B m c z (InBooleanUniverse B)
        (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ) := rfl

@[simp] theorem vbFormulaVal_exs (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    vbFormulaVal B j m c z o e ε (∃¹ φ) =
      booleanClassJoin B m c z (InBooleanUniverse B)
        (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ) := rfl

/-- Syntactic rewriting commutes with `vbFormulaVal`. -/
theorem vbFormulaVal_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : ℕ}
    (e₂ : Fin n₂ → V) (ε₂ : ξ₂ → V)
    (ω : Rew ℒₛₑₜ ξ₁ n₁ ξ₂ n₂) (φ : Semiformula ℒₛₑₜ ξ₁ n₁) :
    vbFormulaVal B j m c z o e₂ ε₂ (ω ▹ φ) =
    vbFormulaVal B j m c z o
      (Semiterm.val (M := V) e₂ ε₂ ∘ ω ∘ Semiterm.bvar)
      (Semiterm.val (M := V) e₂ ε₂ ∘ ω ∘ Semiterm.fvar) φ := by
  match φ with
  | ⊤ => rfl
  | ⊥ => rfl
  | .rel r v =>
    cases r <;> simp [Semiterm.val_rew]
  | .nrel r v =>
    cases r <;> simp [Semiterm.val_rew]
  | φ ⋏ ψ =>
    simp only [LogicalConnective.HomClass.map_and, vbFormulaVal_and,
      vbFormulaVal_rew e₂ ε₂ ω φ, vbFormulaVal_rew e₂ ε₂ ω ψ]
  | φ ⋎ ψ =>
    simp only [LogicalConnective.HomClass.map_or, vbFormulaVal_or,
      vbFormulaVal_rew e₂ ε₂ ω φ, vbFormulaVal_rew e₂ ε₂ ω ψ]
  | ∀¹ φ =>
    simp only [Rewriting.app_all, vbFormulaVal_all]
    congr 1
    funext x
    rw [vbFormulaVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]
  | ∃¹ φ =>
    simp only [Rewriting.app_exs, vbFormulaVal_exs]
    congr 1
    funext x
    rw [vbFormulaVal_rew (x :> e₂) ε₂ ω.q φ]
    congr 1
    · funext i
      cases i using Fin.cases <;> simp [Function.comp_def]
    · funext a
      simp [Function.comp_def]

theorem vbFormulaVal_substs {k : ℕ} (e : Fin n → V) (ε : ξ → V)
    (w : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ k) :
    vbFormulaVal B j m c z o e ε (φ ⇜ w) =
    vbFormulaVal B j m c z o (fun i ↦ (w i).val (M := V) e ε) ε φ := by
  rw [vbFormulaVal_rew]
  congr 1

theorem vbFormulaVal_emb {ξ' : Type*} (e : Fin n → V) (ε : ξ' → V) (φ : Semisentence ℒₛₑₜ n) :
    vbFormulaVal B j m c z o e ε (Rewriting.emb φ : Semiformula ℒₛₑₜ ξ' n) =
    vbFormulaVal B j m c z o e Empty.elim φ := by
  rw [vbFormulaVal_rew]
  congr 1
  · funext a
    exact Empty.elim a

theorem vbFormulaVal_subst_single (ε : ℕ → V) (t : Term ℒₛₑₜ ℕ)
    (φ : Semiproposition ℒₛₑₜ 1) :
    vbFormulaVal B j m c z o ![] ε (φ/[t]) =
    vbFormulaVal B j m c z o ![t.val (M := V) ![] ε] ε φ := by
  rw [vbFormulaVal_substs]
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp

end BasicEquations

/-! ### Definability and Membership in Pure ZF -/

private theorem semiterm_val_inVB {ξ : Type*} {n : ℕ} {B : V}
    (t : Semiterm ℒₛₑₜ ξ n) {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    InBooleanUniverse B (t.val (M := V) e ε) := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vb_semiterm_val_definable {ξ : Type*} {n : ℕ} (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    Language.DefinableFunction ℒₛₑₜ (fun e : Fin n → V ↦ t.val (M := V) e ε) := by
  cases t with
  | bvar i => exact Language.DefinableFunction.projection i
  | fvar a => exact Language.DefinableFunction.const (ε a)
  | func f _ => exact Empty.elim f

private theorem vb_definable_binOp_graph {n : ℕ} {R₁ R₂ : (Fin (n + 1) → V) → Prop} (op : V)
    (hR₁ : Language.Definable ℒₛₑₜ R₁) (hR₂ : Language.Definable ℒₛₑₜ R₂) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      ∃ u : V, ∃ w : V, R₁ (u :> (v ·.succ)) ∧ R₂ (w :> (v ·.succ)) ∧ v 0 = op ‘ ⟨u, w⟩ₖ) := by
  apply Language.Definable.exs
  apply Language.Definable.exs
  apply Language.Definable.and
  · have hr := hR₁.retraction (1 :> fun i : Fin n ↦ i.succ.succ.succ)
    apply hr.of_iff
    intro x
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  · apply Language.Definable.and
    · have hr := hR₂.retraction (0 :> fun i : Fin n ↦ i.succ.succ.succ)
      apply hr.of_iff
      intro x
      apply iff_of_eq
      congr 1
      funext i
      cases i using Fin.cases <;> rfl
    · exact Language.DefinableRel.comp (P := Eq)
        (Language.DefinableFunction.projection (2 : Fin (n + 3)))
        (Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const op)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (1 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))))

private theorem vb_definable_image_pred {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B : V) (e : Fin n → V) (hR : Language.Definable ℒₛₑₜ R) :
    ℒₛₑₜ-predicate[V] (fun y : V ↦ ∃ x : V, InBooleanUniverse B x ∧ R (y :> x :> e)) := by
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact (InBooleanUniverse.definable B).retraction (fun _ : Fin 1 ↦ (0 : Fin 2))
  · let f : Fin (n + 2) → (Fin 2 → V) → V :=
      (fun w ↦ w 1) :> (fun w ↦ w 0) :> fun i _ ↦ e i
    have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
      intro i
      cases i using Fin.cases with
      | zero => exact Language.DefinableFunction.projection (1 : Fin 2)
      | succ i =>
        cases i using Fin.cases with
        | zero => exact Language.DefinableFunction.projection (0 : Fin 2)
        | succ j => exact Language.DefinableFunction.const (e j)
    have hs := Language.Definable.substitution hR hf
    apply hs.of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

private theorem vb_definable_classUpperBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
        ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact (InBooleanUniverse.definable B).retraction (fun _ : Fin 1 ↦ (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (0 : Fin (n + 3)))
            (Language.DefinableFunction.projection (2 : Fin (n + 3))))

private theorem vb_definable_classLowerBound_rel {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      v 0 ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
        ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) := by
  apply Language.Definable.and
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const B)
      (Language.DefinableFunction.projection (0 : Fin (n + 1)))
  · apply Language.Definable.all
    apply Language.Definable.imp
    · exact (InBooleanUniverse.definable B).retraction (fun _ : Fin 1 ↦ (0 : Fin (n + 2)))
    · apply Language.Definable.all
      apply Language.Definable.imp
      · have hr := hR.retraction (0 :> 1 :> fun i : Fin n ↦ i.succ.succ.succ)
        apply hr.of_iff
        intro w
        apply iff_of_eq
        congr 1
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
      · exact Language.DefinableRel.comp (P := Membership.mem)
          (Language.DefinableFunction.const O)
          (Language.DefinableFunction₂.comp (F := kpair)
            (Language.DefinableFunction.projection (2 : Fin (n + 3)))
            (Language.DefinableFunction.projection (0 : Fin (n + 3))))

private theorem vb_definable_classJoin_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
        ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, v 0⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
          ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨y, d⟩ₖ ∈ O) →
        ⟨v 0, d⟩ₖ ∈ O) := by
  have hUB := vb_definable_classUpperBound_rel B O hR
  apply Language.Definable.and hUB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hUB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (1 : Fin (n + 2)))
        (Language.DefinableFunction.projection (0 : Fin (n + 2))))

private theorem vb_definable_classMeet_graph {n : ℕ} {R : (Fin (n + 2) → V) → Prop}
    (B O : V) (hR : Language.Definable ℒₛₑₜ R) :
    Language.Definable ℒₛₑₜ (fun v : Fin (n + 1) → V ↦
      (v 0 ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
        ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨v 0, y⟩ₖ ∈ O) ∧
      ∀ d : V,
        (d ∈ B ∧ ∀ x : V, InBooleanUniverse B x →
          ∀ y : V, R (y :> x :> (v ·.succ)) → ⟨d, y⟩ₖ ∈ O) →
        ⟨d, v 0⟩ₖ ∈ O) := by
  have hLB := vb_definable_classLowerBound_rel B O hR
  apply Language.Definable.and hLB
  apply Language.Definable.all
  apply Language.Definable.imp
  · have hr := hLB.retraction (0 :> fun i : Fin n ↦ i.succ.succ)
    apply hr.of_iff
    intro w
    apply iff_of_eq
    congr 1
  · exact Language.DefinableRel.comp (P := Membership.mem)
      (Language.DefinableFunction.const O)
      (Language.DefinableFunction₂.comp (F := kpair)
        (Language.DefinableFunction.projection (0 : Fin (n + 2)))
        (Language.DefinableFunction.projection (1 : Fin (n + 2))))

/-- Core well-definedness & definability theorem on the proper class `V^B` (pure `ZF`):
for every formula `φ` and `V^B`-parameter assignment `ε`, `vbFormulaVal` always lands in `B`
on `V^B`-tuples and its graph on `V^B`-tuples is first-order definable over `V`. -/
theorem vbFormulaVal_mem_and_definable {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ}
    (ε : ξ → V) (hε : ∀ a, InBooleanUniverse B (ε a)) (φ : Semiformula ℒₛₑₜ ξ n) :
    (∀ e : Fin n → V, (∀ i, InBooleanUniverse B (e i)) →
      vbFormulaVal B j m c z o e ε φ ∈ B) ∧
    ∃ R : (Fin (n + 1) → V) → Prop,
      Language.Definable ℒₛₑₜ R ∧
      ∀ (e : Fin n → V), (∀ i, InBooleanUniverse B (e i)) →
        ∀ b : V, R (b :> e) ↔ b = vbFormulaVal B j m c z o e ε φ := by
  have hB := hComp.1
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  induction φ with
  | verum =>
    refine ⟨fun _ _ ↦ hB.one_mem, fun v ↦ v 0 = o,
      Language.DefinableFunction.const o, fun _ _ _ ↦ Iff.rfl⟩
  | falsum =>
    refine ⟨fun _ _ ↦ hB.zero_mem, fun v ↦ v 0 = z,
      Language.DefinableFunction.const z, fun _ _ _ ↦ Iff.rfl⟩
  | rel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ vbEqVal_mem hComp (semiterm_val_inVB (v 0) he hε)
          (semiterm_val_inVB (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := vbEqVal B j m c z)
          (vb_semiterm_val_definable ε (v 0)) (vb_semiterm_val_definable ε (v 1)),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ vbMemVal_mem hComp (semiterm_val_inVB (v 0) he hε)
          (semiterm_val_inVB (v 1) he hε),
        _, Language.DefinableFunction₂.comp (F := vbMemVal B j m c z)
          (vb_semiterm_val_definable ε (v 0)) (vb_semiterm_val_definable ε (v 1)),
        fun _ _ _ ↦ Iff.rfl⟩
  | nrel r v =>
    cases r with
    | eq =>
      refine ⟨fun e he ↦ hB.compl_mem
          (vbEqVal_mem hComp (semiterm_val_inVB (v 0) he hε) (semiterm_val_inVB (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := vbEqVal B j m c z)
            (vb_semiterm_val_definable ε (v 0)) (vb_semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
    | mem =>
      refine ⟨fun e he ↦ hB.compl_mem
          (vbMemVal_mem hComp (semiterm_val_inVB (v 0) he hε) (semiterm_val_inVB (v 1) he hε)),
        _, Language.DefinableFunction₂.comp (F := value)
          (Language.DefinableFunction.const c)
          (Language.DefinableFunction₂.comp (F := vbMemVal B j m c z)
            (vb_semiterm_val_definable ε (v 0)) (vb_semiterm_val_definable ε (v 1))),
        fun _ _ _ ↦ Iff.rfl⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.meet_mem (hMemφ e he) (hMemψ e he),
      _, vb_definable_binOp_graph m hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ihφ
    obtain ⟨hMemψ, Rψ, hDefψ, hSpecψ⟩ := ihψ
    refine ⟨fun e he ↦ hB.join_mem (hMemφ e he) (hMemψ e he),
      _, vb_definable_binOp_graph j hDefφ hDefψ, ?_⟩
    intro e he b
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨u, w, hu, hw, rfl⟩
      rw [(hSpecφ e he u).mp hu, (hSpecψ e he w).mp hw]
      rfl
    · rintro rfl
      exact ⟨_, _, (hSpecφ e he _).mpr rfl, (hSpecψ e he _).mpr rfl, rfl⟩
  | all φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hMeetExists : ∀ (e : Fin _ → V), (∀ i, InBooleanUniverse B (e i)) →
        IsBooleanClassMeet B m c z (InBooleanUniverse B)
          (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)
          (vbFormulaVal B j m c z o e ε (∀¹ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, InBooleanUniverse B x ∧ Rφ (y :> x :> e))
        (vb_definable_image_pred B e hDefφ)
      have hH : ∀ y, y ∈ H ↔
          ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (hComp.2 H sep_subset).2
      have hCls := isBooleanClassMeet_of_isBooleanMeet hH hb₀
      rw [vbFormulaVal_all, hB.booleanClassMeet_eq_of hCls]
      exact hCls
    refine ⟨fun e he ↦ (hMeetExists e he).1,
      _, vb_definable_classMeet_graph B (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqLB (d : V) :
        (∀ x : V, InBooleanUniverse B x → ∀ y : V, Rφ (y :> x :> e) →
          ⟨d, y⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x, InBooleanUniverse B x →
          ⟨d, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hLB⟩, hGreat⟩
      have hCls : IsBooleanClassMeet B m c z (InBooleanUniverse B)
          (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ) b :=
        ⟨hbB, (hEqLB b).mp hLB, fun d hd hD ↦ hGreat d ⟨hd, (hEqLB d).mpr hD⟩⟩
      exact hB.isBooleanClassMeet_unique hCls (hMeetExists e he)
    · rintro rfl
      have hM := hMeetExists e he
      exact ⟨⟨hM.1, (hEqLB _).mpr hM.2.1⟩, fun d ⟨hd, hD⟩ ↦ hM.2.2 d hd ((hEqLB d).mp hD)⟩
  | exs φ ih =>
    obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := ih
    have hJoinExists : ∀ (e : Fin _ → V), (∀ i, InBooleanUniverse B (e i)) →
        IsBooleanClassJoin B m c z (InBooleanUniverse B)
          (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)
          (vbFormulaVal B j m c z o e ε (∃¹ φ)) := by
      intro e he
      let H : V := sep B (fun y ↦ ∃ x : V, InBooleanUniverse B x ∧ Rφ (y :> x :> e))
        (vb_definable_image_pred B e hDefφ)
      have hH : ∀ y, y ∈ H ↔
          ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ := by
        intro y
        simp only [H, mem_sep_iff]
        constructor
        · rintro ⟨_, x, hx, hRxy⟩
          exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
            (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
      obtain ⟨b₀, hb₀⟩ := (hComp.2 H sep_subset).1
      have hCls := isBooleanClassJoin_of_isBooleanJoin hH hb₀
      rw [vbFormulaVal_exs, hB.booleanClassJoin_eq_of hCls]
      exact hCls
    refine ⟨fun e he ↦ (hJoinExists e he).1,
      _, vb_definable_classJoin_graph B (booleanOrder B m c z) hDefφ, ?_⟩
    intro e he b
    have hEqUB (d : V) :
        (∀ x : V, InBooleanUniverse B x → ∀ y : V, Rφ (y :> x :> e) →
          ⟨y, d⟩ₖ ∈ booleanOrder B m c z) ↔
        (∀ x, InBooleanUniverse B x →
          ⟨vbFormulaVal B j m c z o (x :> e) ε φ, d⟩ₖ ∈ booleanOrder B m c z) := by
      constructor
      · intro hAll x hx
        exact hAll x hx _ ((hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl)
      · intro hAll x hx y hy
        rw [(hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hy]
        exact hAll x hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨hbB, hUB⟩, hLeast⟩
      have hCls : IsBooleanClassJoin B m c z (InBooleanUniverse B)
          (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ) b :=
        ⟨hbB, (hEqUB b).mp hUB, fun d hd hD ↦ hLeast d ⟨hd, (hEqUB d).mpr hD⟩⟩
      exact hB.isBooleanClassJoin_unique hCls (hJoinExists e he)
    · rintro rfl
      have hJ := hJoinExists e he
      exact ⟨⟨hJ.1, (hEqUB _).mpr hJ.2.1⟩, fun d ⟨hd, hD⟩ ↦ hJ.2.2 d hd ((hEqUB d).mp hD)⟩

theorem vbFormulaVal_mem {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε φ ∈ B :=
  (vbFormulaVal_mem_and_definable hComp ε hε φ).1 e he

theorem vbFormulaVal_exs_exists_joinSet {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ) ∧
      IsBooleanJoin B m c z H (vbFormulaVal B j m c z o e ε (∃¹ φ)) := by
  have hB := hComp.1
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, InBooleanUniverse B x ∧ Rφ (y :> x :> e))
    (vb_definable_image_pred B e hDefφ)
  have hH : ∀ y, y ∈ H ↔
      ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (hComp.2 H sep_subset).1
  have hCls := isBooleanClassJoin_of_isBooleanJoin hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [vbFormulaVal_exs, hB.booleanClassJoin_eq_of hCls]
  exact hb₀

theorem vbFormulaVal_all_exists_meetSet {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ∃ H : V, H ⊆ B ∧
      (∀ y, y ∈ H ↔ ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ) ∧
      IsBooleanMeet B m c z H (vbFormulaVal B j m c z o e ε (∀¹ φ)) := by
  have hB := hComp.1
  obtain ⟨hMemφ, Rφ, hDefφ, hSpecφ⟩ := vbFormulaVal_mem_and_definable hComp ε hε φ
  let H : V := sep B (fun y ↦ ∃ x : V, InBooleanUniverse B x ∧ Rφ (y :> x :> e))
    (vb_definable_image_pred B e hDefφ)
  have hH : ∀ y, y ∈ H ↔
      ∃ x, InBooleanUniverse B x ∧ y = vbFormulaVal B j m c z o (x :> e) ε φ := by
    intro y
    simp only [H, mem_sep_iff]
    constructor
    · rintro ⟨_, x, hx, hRxy⟩
      exact ⟨x, hx, (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) y).mp hRxy⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hMemφ (x :> e) (fun i ↦ Fin.cases hx he i), x, hx,
        (hSpecφ (x :> e) (fun i ↦ Fin.cases hx he i) _).mpr rfl⟩
  obtain ⟨b₀, hb₀⟩ := (hComp.2 H sep_subset).2
  have hCls := isBooleanClassMeet_of_isBooleanMeet hH hb₀
  refine ⟨H, sep_subset, hH, ?_⟩
  rw [vbFormulaVal_all, hB.booleanClassMeet_eq_of hCls]
  exact hb₀

theorem vbFormulaVal_exs_isClassJoin {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanClassJoin B m c z (InBooleanUniverse B)
      (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)
      (vbFormulaVal B j m c z o e ε (∃¹ φ)) := by
  obtain ⟨_, _, hH, hJoin⟩ := vbFormulaVal_exs_exists_joinSet hComp he hε φ
  exact isBooleanClassJoin_of_isBooleanJoin hH hJoin

theorem vbFormulaVal_all_isClassMeet {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    IsBooleanClassMeet B m c z (InBooleanUniverse B)
      (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε φ)
      (vbFormulaVal B j m c z o e ε (∀¹ φ)) := by
  obtain ⟨_, _, hH, hMeet⟩ := vbFormulaVal_all_exists_meetSet hComp he hε φ
  exact isBooleanClassMeet_of_isBooleanMeet hH hMeet

theorem vbFormulaVal_all_le_inst {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : InBooleanUniverse B x) :
    ⟨vbFormulaVal B j m c z o e ε (∀¹ φ),
     vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ ∈ booleanOrder B m c z :=
  (vbFormulaVal_all_isClassMeet hComp he hε φ).2.1 x hx

theorem vbFormulaVal_inst_le_exs {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) {x : V} (hx : InBooleanUniverse B x) :
    ⟨vbFormulaVal B j m c z o (x :> e) ε φ,
     vbFormulaVal B j m c z o e ε (∃¹ φ)⟩ₖ ∈ booleanOrder B m c z :=
  (vbFormulaVal_exs_isClassJoin hComp he hε φ).2.1 x hx

/-! ### Negation, Implication, Biconditional, and Quantifier Truth Laws on `V^B` -/

theorem vbFormulaVal_neg {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (∼φ) = c ‘ (vbFormulaVal B j m c z o e ε φ) := by
  have hB := hComp.1
  induction φ with
  | verum => exact hB.compl_one.symm
  | falsum => exact hB.compl_zero.symm
  | rel r v => cases r <;> rfl
  | nrel r v =>
    cases r with
    | eq =>
      exact (hB.compl_involutive
        (vbEqVal_mem hComp (semiterm_val_inVB (v 0) he hε) (semiterm_val_inVB (v 1) he hε))).symm
    | mem =>
      exact (hB.compl_involutive
        (vbMemVal_mem hComp (semiterm_val_inVB (v 0) he hε) (semiterm_val_inVB (v 1) he hε))).symm
  | and φ ψ ihφ ihψ =>
    change j ‘ ⟨vbFormulaVal B j m c z o e ε (∼φ), vbFormulaVal B j m c z o e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_meet (vbFormulaVal_mem hComp he hε φ)
      (vbFormulaVal_mem hComp he hε ψ)).symm
  | or φ ψ ihφ ihψ =>
    change m ‘ ⟨vbFormulaVal B j m c z o e ε (∼φ), vbFormulaVal B j m c z o e ε (∼ψ)⟩ₖ = _
    rw [ihφ he, ihψ he]
    exact (hB.deMorgan_join (vbFormulaVal_mem hComp he hε φ)
      (vbFormulaVal_mem hComp he hε ψ)).symm
  | all φ ih =>
    have hMeet := vbFormulaVal_all_isClassMeet hComp he hε φ
    have hJoinC := (hB.isBooleanClassMeet_compl_iff
      (fun x hx ↦ vbFormulaVal_mem hComp (fun i ↦ Fin.cases hx he i) hε φ) hMeet.1).mp hMeet
    have hJoinNeg : IsBooleanClassJoin B m c z (InBooleanUniverse B)
        (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε (∼φ))
        (c ‘ (vbFormulaVal B j m c z o e ε (∀¹ φ))) := by
      refine ⟨hJoinC.1, fun x hx ↦ ?_, fun d hd hUb ↦ hJoinC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hJoinC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hUb x hx
    exact hB.booleanClassJoin_eq_of hJoinNeg
  | exs φ ih =>
    have hJoin := vbFormulaVal_exs_isClassJoin hComp he hε φ
    have hMeetC := (hB.isBooleanClassJoin_compl_iff
      (fun x hx ↦ vbFormulaVal_mem hComp (fun i ↦ Fin.cases hx he i) hε φ) hJoin.1).mp hJoin
    have hMeetNeg : IsBooleanClassMeet B m c z (InBooleanUniverse B)
        (fun x ↦ vbFormulaVal B j m c z o (x :> e) ε (∼φ))
        (c ‘ (vbFormulaVal B j m c z o e ε (∃¹ φ))) := by
      refine ⟨hMeetC.1, fun x hx ↦ ?_, fun d hd hLow ↦ hMeetC.2.2 d hd (fun x hx ↦ ?_)⟩
      · dsimp only
        rw [ih (fun i ↦ Fin.cases hx he i)]
        exact hMeetC.2.1 x hx
      · dsimp only
        rw [← ih (fun i ↦ Fin.cases hx he i)]
        exact hLow x hx
    exact hB.booleanClassMeet_eq_of hMeetNeg

theorem vbFormulaVal_imp {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ 🡒 ψ) =
      j ‘ ⟨c ‘ (vbFormulaVal B j m c z o e ε φ), vbFormulaVal B j m c z o e ε ψ⟩ₖ := by
  change j ‘ ⟨vbFormulaVal B j m c z o e ε (∼φ), vbFormulaVal B j m c z o e ε ψ⟩ₖ = _
  rw [vbFormulaVal_neg hComp he hε φ]

theorem vbFormulaVal_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ 🡘 ψ) =
      m ‘ ⟨j ‘ ⟨c ‘ (vbFormulaVal B j m c z o e ε φ), vbFormulaVal B j m c z o e ε ψ⟩ₖ,
           j ‘ ⟨c ‘ (vbFormulaVal B j m c z o e ε ψ), vbFormulaVal B j m c z o e ε φ⟩ₖ⟩ₖ := by
  change m ‘ ⟨vbFormulaVal B j m c z o e ε (φ 🡒 ψ), vbFormulaVal B j m c z o e ε (ψ 🡒 φ)⟩ₖ = _
  rw [vbFormulaVal_imp hComp he hε φ ψ, vbFormulaVal_imp hComp he hε ψ φ]

theorem vbFormulaVal_imp_eq_one_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ 🡒 ψ) = o ↔
      ⟨vbFormulaVal B j m c z o e ε φ, vbFormulaVal B j m c z o e ε ψ⟩ₖ ∈ booleanOrder B m c z := by
  rw [vbFormulaVal_imp hComp he hε φ ψ]
  exact hComp.1.join_compl_eq_one_iff (vbFormulaVal_mem hComp he hε φ)
    (vbFormulaVal_mem hComp he hε ψ)

theorem vbFormulaVal_iff_eq_one_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ ψ : Semiformula ℒₛₑₜ ξ n) :
    vbFormulaVal B j m c z o e ε (φ 🡘 ψ) = o ↔
      vbFormulaVal B j m c z o e ε φ = vbFormulaVal B j m c z o e ε ψ := by
  rw [vbFormulaVal_iff hComp he hε φ ψ]
  exact hComp.1.biconditional_eq_one_iff (vbFormulaVal_mem hComp he hε φ)
    (vbFormulaVal_mem hComp he hε ψ)

theorem vbFormulaVal_all_eq_one_iff {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    vbFormulaVal B j m c z o e ε (∀¹ φ) = o ↔
      ∀ x, InBooleanUniverse B x → vbFormulaVal B j m c z o (x :> e) ε φ = o := by
  have hB := hComp.1
  have hMeet := vbFormulaVal_all_isClassMeet hComp he hε φ
  constructor
  · intro hAll x hx
    have hLe := hMeet.2.1 x hx
    rw [hAll] at hLe
    exact hB.eq_one_of_one_le (vbFormulaVal_mem hComp (fun i ↦ Fin.cases hx he i) hε φ) hLe
  · intro hInst
    apply hB.eq_one_of_one_le hMeet.1
    apply hMeet.2.2 o hB.one_mem
    intro x hx
    dsimp only
    rw [hInst x hx]
    exact hB.order_refl hB.one_mem

/-! ### Boolean Substitutivity of Equality for Arbitrary Formulas on `V^B` -/

/-- 4-variable congruence of Boolean equality itself on `V^B`:
`‖x = y‖ ∧ ‖x' = x‖ ∧ ‖y' = y‖ ≤_B ‖x' = y'‖`. -/
theorem vbEqVal_congr {B j m c z o x y x' y' : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hx' : InBooleanUniverse B x') (hy' : InBooleanUniverse B y') :
    ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z x' x⟩ₖ, vbEqVal B j m c z y' y⟩ₖ,
      vbEqVal B j m c z x' y'⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hxy := vbEqVal_mem hComp hx hy
  have hx'x := vbEqVal_mem hComp hx' hx
  have hy'y := vbEqVal_mem hComp hy' hy
  have hyy' := vbEqVal_mem hComp hy hy'
  have hx'y := vbEqVal_mem hComp hx' hy
  have h1 : ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z x' x⟩ₖ,
      vbEqVal B j m c z x' y⟩ₖ ∈ booleanOrder B m c z := by
    rw [hB.meet_comm hxy hx'x]
    exact vbEqVal_trans hComp hx' hx hy
  have h2 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z x' x⟩ₖ, vbEqVal B j m c z y' y⟩ₖ,
      m ‘ ⟨vbEqVal B j m c z x' y, vbEqVal B j m c z y y'⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
    rw [vbEqVal_symm hComp hy' hy]
    exact hB.meet_mono (hB.meet_mem hxy hx'x) hx'y hyy' hyy' h1 (hB.order_refl hyy')
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hxy hx'x) hy'y) (hB.meet_mem hx'y hyy')
    (vbEqVal_mem hComp hx' hy') h2 (vbEqVal_trans hComp hx' hy hy')

private theorem vbEqVal_le_term_update {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (k : Fin n) {x y : V} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (t : Semiterm ℒₛₑₜ ξ n) :
    ⟨vbEqVal B j m c z x y,
     vbEqVal B j m c z (t.val (M := V) (Function.update e k x) ε)
                       (t.val (M := V) (Function.update e k y) ε)⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  cases t with
  | bvar i =>
    by_cases hik : i = k
    · subst hik
      simp only [Semiterm.val_bvar, Function.update_self]
      exact hB.order_refl (vbEqVal_mem hComp hx hy)
    · simp only [Semiterm.val_bvar, Function.update_of_ne hik]
      rw [vbEqVal_refl hComp (he i)]
      exact hB.le_one (vbEqVal_mem hComp hx hy)
  | fvar a =>
    simp only [Semiterm.val_fvar]
    rw [vbEqVal_refl hComp (hε a)]
    exact hB.le_one (vbEqVal_mem hComp hx hy)
  | func f _ => exact Empty.elim f

private theorem vb_update_inVB {B : V} {n : ℕ} {e : Fin n → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (k : Fin n) {x : V} (hx : InBooleanUniverse B x) :
    ∀ i, InBooleanUniverse B (Function.update e k x i) := by
  intro i
  by_cases hik : i = k
  · subst hik; simpa using hx
  · simpa [Function.update_of_ne hik] using he i

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem vecCons_update_succ {n : ℕ} (w : V) (e : Fin n → V) (k : Fin n) (x : V) :
    (w :> Function.update e k x) = Function.update (w :> e) k.succ x := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Function.update_of_ne (Fin.succ_ne_zero k).symm]
  | succ j =>
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, Function.update_of_ne (Fin.succ_inj.not.mpr hjk)]

/-- **Boolean Substitutivity of Equality** on `V^B` for arbitrary formulas
`φ : Semiformula ℒₛₑₜ ξ n` at any variable position `k : Fin n`:
`‖x = y‖ ∧ ⟦φ(x, …)⟧ ≤_B ⟦φ(y, …)⟧`. -/
theorem vbFormulaVal_congr_update {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (k : Fin n) {x y : V} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbFormulaVal B j m c z o (Function.update e k x) ε φ⟩ₖ,
     vbFormulaVal B j m c z o (Function.update e k y) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  induction φ with
  | verum =>
    exact hB.le_one (hB.meet_mem (vbEqVal_mem hComp hx hy) hB.one_mem)
  | falsum =>
    change ⟨m ‘ ⟨vbEqVal B j m c z x y, z⟩ₖ, z⟩ₖ ∈ booleanOrder B m c z
    rw [hB.meet_zero (vbEqVal_mem hComp hx hy)]
    exact hB.order_refl hB.zero_mem
  | rel r v =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    cases r with
    | eq =>
      have ht0x := semiterm_val_inVB (v 0) hUpdateX hε
      have ht1x := semiterm_val_inVB (v 1) hUpdateX hε
      have ht0y := semiterm_val_inVB (v 0) hUpdateY hε
      have ht1y := semiterm_val_inVB (v 1) hUpdateY hε
      have hLe0 : ⟨vbEqVal B j m c z x y,
          vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
            ((v 0).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp ht0y ht0x]
        exact vbEqVal_le_term_update hComp he hε k hx hy (v 0)
      have hLe1 : ⟨vbEqVal B j m c z x y,
          vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k y) ε)
            ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp ht1y ht1x]
        exact vbEqVal_le_term_update hComp he hε k hx hy (v 1)
      have hE0 := vbEqVal_mem hComp ht0y ht0x
      have hE1 := vbEqVal_mem hComp ht1y ht1x
      have hAx := vbEqVal_mem hComp ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨vbEqVal B j m c z x y,
            vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                              ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ,
          m ‘ ⟨m ‘ ⟨vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                                      ((v 1).val (M := V) (Function.update e k x) ε),
                    vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                      ((v 0).val (M := V) (Function.update e k x) ε)⟩ₖ,
               vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k y) ε)
                                 ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ⟩ₖ ∈
          booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (vbEqVal_mem hComp ht0y ht1y) hStep1 (vbEqVal_congr hComp ht0x ht1x ht0y ht1y)
    | mem =>
      have ht0x := semiterm_val_inVB (v 0) hUpdateX hε
      have ht1x := semiterm_val_inVB (v 1) hUpdateX hε
      have ht0y := semiterm_val_inVB (v 0) hUpdateY hε
      have ht1y := semiterm_val_inVB (v 1) hUpdateY hε
      have hLe0 : ⟨vbEqVal B j m c z x y,
          vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
            ((v 0).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp ht0y ht0x]
        exact vbEqVal_le_term_update hComp he hε k hx hy (v 0)
      have hLe1 : ⟨vbEqVal B j m c z x y,
          vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k y) ε)
            ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        rw [vbEqVal_symm hComp ht1y ht1x]
        exact vbEqVal_le_term_update hComp he hε k hx hy (v 1)
      have hE0 := vbEqVal_mem hComp ht0y ht0x
      have hE1 := vbEqVal_mem hComp ht1y ht1x
      have hAx := vbMemVal_mem hComp ht0x ht1x
      have hStep1 : ⟨m ‘ ⟨vbEqVal B j m c z x y,
            vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                               ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ,
          m ‘ ⟨m ‘ ⟨vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                                       ((v 1).val (M := V) (Function.update e k x) ε),
                    vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                      ((v 0).val (M := V) (Function.update e k x) ε)⟩ₖ,
               vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k y) ε)
                                 ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ⟩ₖ ∈
          booleanOrder B m c z := by
        apply hB.le_meet (hB.meet_mem hAx hE0) hE1 (hB.meet_mem hEqXY hAx)
        · exact hB.le_meet hAx hE0 (hB.meet_mem hEqXY hAx) (hB.meet_le_right hEqXY hAx)
            (hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE0 (hB.meet_le_left hEqXY hAx) hLe0)
        · exact hB.order_trans (hB.meet_mem hEqXY hAx) hEqXY hE1 (hB.meet_le_left hEqXY hAx) hLe1
      exact hB.order_trans (hB.meet_mem hEqXY hAx) (hB.meet_mem (hB.meet_mem hAx hE0) hE1)
        (vbMemVal_mem hComp ht0y ht1y) hStep1 (vbMemVal_congr hComp ht0x ht1x ht0y ht1y)
  | nrel r v =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    cases r with
    | eq =>
      have ht0x := semiterm_val_inVB (v 0) hUpdateX hε
      have ht1x := semiterm_val_inVB (v 1) hUpdateX hε
      have ht0y := semiterm_val_inVB (v 0) hUpdateY hε
      have ht1y := semiterm_val_inVB (v 1) hUpdateY hε
      have hLe0 := vbEqVal_le_term_update hComp he hε k hx hy (v 0)
      have hLe1 := vbEqVal_le_term_update hComp he hε k hx hy (v 1)
      have hE0 := vbEqVal_mem hComp ht0x ht0y
      have hE1 := vbEqVal_mem hComp ht1x ht1y
      have hAy := vbEqVal_mem hComp ht0y ht1y
      have hAx := vbEqVal_mem hComp ht0x ht1x
      have hRev : ⟨m ‘ ⟨vbEqVal B j m c z x y,
            vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                              ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ,
          vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
            ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        have hStep1 : ⟨m ‘ ⟨vbEqVal B j m c z x y,
              vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ,
            m ‘ ⟨m ‘ ⟨vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                        ((v 1).val (M := V) (Function.update e k y) ε),
                      vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                                        ((v 0).val (M := V) (Function.update e k y) ε)⟩ₖ,
                 vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k x) ε)
                                   ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ⟩ₖ ∈
            booleanOrder B m c z := by
          apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
          · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
              (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
          · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
        exact hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1)
          hAx hStep1 (vbEqVal_congr hComp ht0y ht1y ht0x ht1x)
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
    | mem =>
      have ht0x := semiterm_val_inVB (v 0) hUpdateX hε
      have ht1x := semiterm_val_inVB (v 1) hUpdateX hε
      have ht0y := semiterm_val_inVB (v 0) hUpdateY hε
      have ht1y := semiterm_val_inVB (v 1) hUpdateY hε
      have hLe0 := vbEqVal_le_term_update hComp he hε k hx hy (v 0)
      have hLe1 := vbEqVal_le_term_update hComp he hε k hx hy (v 1)
      have hE0 := vbEqVal_mem hComp ht0x ht0y
      have hE1 := vbEqVal_mem hComp ht1x ht1y
      have hAy := vbMemVal_mem hComp ht0y ht1y
      have hAx := vbMemVal_mem hComp ht0x ht1x
      have hRev : ⟨m ‘ ⟨vbEqVal B j m c z x y,
            vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                               ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ,
          vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
            ((v 1).val (M := V) (Function.update e k x) ε)⟩ₖ ∈ booleanOrder B m c z := by
        have hStep1 : ⟨m ‘ ⟨vbEqVal B j m c z x y,
              vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                 ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ,
            m ‘ ⟨m ‘ ⟨vbMemVal B j m c z ((v 0).val (M := V) (Function.update e k y) ε)
                                         ((v 1).val (M := V) (Function.update e k y) ε),
                      vbEqVal B j m c z ((v 0).val (M := V) (Function.update e k x) ε)
                                        ((v 0).val (M := V) (Function.update e k y) ε)⟩ₖ,
                 vbEqVal B j m c z ((v 1).val (M := V) (Function.update e k x) ε)
                                   ((v 1).val (M := V) (Function.update e k y) ε)⟩ₖ⟩ₖ ∈
            booleanOrder B m c z := by
          apply hB.le_meet (hB.meet_mem hAy hE0) hE1 (hB.meet_mem hEqXY hAy)
          · exact hB.le_meet hAy hE0 (hB.meet_mem hEqXY hAy) (hB.meet_le_right hEqXY hAy)
              (hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE0 (hB.meet_le_left hEqXY hAy) hLe0)
          · exact hB.order_trans (hB.meet_mem hEqXY hAy) hEqXY hE1 (hB.meet_le_left hEqXY hAy) hLe1
        exact hB.order_trans (hB.meet_mem hEqXY hAy) (hB.meet_mem (hB.meet_mem hAy hE0) hE1)
          hAx hStep1 (vbMemVal_congr hComp ht0y ht1y ht0x ht1x)
      exact hB.meet_le_compl_of_meet_le hEqXY hAx hAy hRev
  | and φ ψ ihφ ihψ =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    have hφx := vbFormulaVal_mem hComp hUpdateX hε φ
    have hψx := vbFormulaVal_mem hComp hUpdateX hε ψ
    have hφy := vbFormulaVal_mem hComp hUpdateY hε φ
    have hψy := vbFormulaVal_mem hComp hUpdateY hε ψ
    apply hB.le_meet hφy hψy (hB.meet_mem hEqXY (hB.meet_mem hφx hψx))
    · have h1 := hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hφx
        (hB.order_refl hEqXY) (hB.meet_le_left hφx hψx)
      exact hB.order_trans (hB.meet_mem hEqXY (hB.meet_mem hφx hψx)) (hB.meet_mem hEqXY hφx)
        hφy h1 (ihφ he k)
    · have h2 := hB.meet_mono hEqXY hEqXY (hB.meet_mem hφx hψx) hψx
        (hB.order_refl hEqXY) (hB.meet_le_right hφx hψx)
      exact hB.order_trans (hB.meet_mem hEqXY (hB.meet_mem hφx hψx)) (hB.meet_mem hEqXY hψx)
        hψy h2 (ihψ he k)
  | or φ ψ ihφ ihψ =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    have hφx := vbFormulaVal_mem hComp hUpdateX hε φ
    have hψx := vbFormulaVal_mem hComp hUpdateX hε ψ
    have hφy := vbFormulaVal_mem hComp hUpdateY hε φ
    have hψy := vbFormulaVal_mem hComp hUpdateY hε ψ
    change ⟨m ‘ ⟨vbEqVal B j m c z x y,
      j ‘ ⟨vbFormulaVal B j m c z o (Function.update e k x) ε φ,
           vbFormulaVal B j m c z o (Function.update e k x) ε ψ⟩ₖ⟩ₖ,
      j ‘ ⟨vbFormulaVal B j m c z o (Function.update e k y) ε φ,
           vbFormulaVal B j m c z o (Function.update e k y) ε ψ⟩ₖ⟩ₖ ∈ booleanOrder B m c z
    rw [hB.meet_distrib hEqXY hφx hψx]
    exact hB.join_mono (hB.meet_mem hEqXY hφx) hφy (hB.meet_mem hEqXY hψx) hψy
      (ihφ he k) (ihψ he k)
  | all φ ih =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    have hAllX := vbFormulaVal_mem hComp hUpdateX hε (∀¹ φ)
    have hMeetY := vbFormulaVal_all_isClassMeet hComp hUpdateY hε φ
    apply hMeetY.2.2 _ (hB.meet_mem hEqXY hAllX)
    intro w hw
    have hUpdX := vecCons_update_succ w e k x
    have hUpdY := vecCons_update_succ w e k y
    have hInstX := vbFormulaVal_all_le_inst hComp hUpdateX hε φ hw
    have hφwx := vbFormulaVal_mem hComp (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := vbFormulaVal_mem hComp (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    have hStep1 := hB.meet_mono hEqXY hEqXY hAllX hφwx (hB.order_refl hEqXY) hInstX
    have hStep2 := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdX, ← hUpdY] at hStep2
    exact hB.order_trans (hB.meet_mem hEqXY hAllX) (hB.meet_mem hEqXY hφwx) hφwy hStep1 hStep2
  | exs φ ih =>
    have hUpdateX := vb_update_inVB he k hx
    have hUpdateY := vb_update_inVB he k hy
    have hEqXY := vbEqVal_mem hComp hx hy
    have hExsX := vbFormulaVal_mem hComp hUpdateX hε (∃¹ φ)
    have hExsY := vbFormulaVal_mem hComp hUpdateY hε (∃¹ φ)
    have hJoinX := vbFormulaVal_exs_isClassJoin hComp hUpdateX hε φ
    apply (hB.meet_le_iff_le_compl_join hEqXY hExsX hExsY).mpr
    apply hJoinX.2.2 _ (hB.join_mem (hB.compl_mem hEqXY) hExsY)
    intro w hw
    have hUpdX := vecCons_update_succ w e k x
    have hUpdY := vecCons_update_succ w e k y
    have hφwx := vbFormulaVal_mem hComp (e := w :> Function.update e k x)
      (fun i ↦ Fin.cases hw hUpdateX i) hε φ
    have hφwy := vbFormulaVal_mem hComp (e := w :> Function.update e k y)
      (fun i ↦ Fin.cases hw hUpdateY i) hε φ
    apply (hB.meet_le_iff_le_compl_join hEqXY hφwx hExsY).mp
    have hStep1 := ih (e := w :> e) (fun i ↦ Fin.cases hw he i) k.succ
    rw [← hUpdX, ← hUpdY] at hStep1
    exact hB.order_trans (hB.meet_mem hEqXY hφwx) hφwy hExsY hStep1
      (vbFormulaVal_inst_le_exs hComp hUpdateY hε φ hw)

/-- Substitutivity of equality at the head bound variable (`x :> e` vs `y :> e`):
`‖x = y‖ ∧ ⟦φ(x, e)⟧ ≤_B ⟦φ(y, e)⟧`. -/
theorem vbFormulaVal_congr_head {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    {ξ : Type*} {n : ℕ} {e : Fin n → V} {ε : ξ → V}
    (he : ∀ i, InBooleanUniverse B (e i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    {x y : V} (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbFormulaVal B j m c z o (x :> e) ε φ⟩ₖ,
     vbFormulaVal B j m c z o (y :> e) ε φ⟩ₖ ∈ booleanOrder B m c z := by
  have h1 : Function.update (x :> e) 0 x = x :> e := by
    funext i; cases i using Fin.cases <;> simp
  have h2 : Function.update (x :> e) 0 y = y :> e := by
    funext i; cases i using Fin.cases <;> simp
  have hCongr := vbFormulaVal_congr_update hComp (e := x :> e)
    (fun i ↦ Fin.cases hx he i) hε 0 hx hy φ
  rwa [h1, h2] at hCongr

end FFL.FirstOrder.SetTheory
