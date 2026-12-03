module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedFunctions
public import Foundation.FirstOrder.SetTheory.Constructible.DeterministicEnumeration
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubstSteps
public import Foundation.FirstOrder.SetTheory.Provability.HFRecursion
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Mathlib.Tactic.FinCases

/-!
# Guarded Elimination Correctness, Domains, and Sparsity

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetGuardedElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Hole, ordinary names, initial context, and operation argument terms.
No syntax program or evaluator is encoded as an element of the seed. -/
noncomputable def internalSetGuardedEliminationSeed (s X n t : V) : V :=
  ⟨s, ⟨X, ⟨n, t⟩ₖ⟩ₖ⟩ₖ

instance internalSetGuardedEliminationSeed.definable :
    ℒₛₑₜ-function₄[V] internalSetGuardedEliminationSeed := by
  unfold internalSetGuardedEliminationSeed
  zdef

/-- Native context after d binder lifts. The unused initial bound map
is empty; the operation argument map is carried in the free-map slot. -/
noncomputable def internalSetGuardedEliminationContextAt (q d : V) : V :=
  internalSetSubstContextAt (kpair.π₁ (kpair.π₂ q))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ q))) ∅
    (kpair.π₂ (kpair.π₂ (kpair.π₂ q))) d

noncomputable def internalSetGuardedEliminationTermsAt (q d : V) : V :=
  internalSetSubstFreeAt (kpair.π₁ (kpair.π₂ q))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ q))) ∅
    (kpair.π₂ (kpair.π₂ (kpair.π₂ q))) d

instance internalSetGuardedEliminationContextAt.definable :
    ℒₛₑₜ-function₂[V] internalSetGuardedEliminationContextAt := by
  unfold internalSetGuardedEliminationContextAt
  exact Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (by zdef) (by zdef) (.const ∅) (by zdef) (.projection 1)

instance internalSetGuardedEliminationTermsAt.definable :
    ℒₛₑₜ-function₂[V] internalSetGuardedEliminationTermsAt := by
  unfold internalSetGuardedEliminationTermsAt
  exact Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (by zdef) (by zdef) (.const ∅) (by zdef) (.projection 1)

@[simp] theorem internalSetGuardedEliminationContextAt_zero (q : V) :
    internalSetGuardedEliminationContextAt q 0 = kpair.π₁ (kpair.π₂ (kpair.π₂ q)) := by
  simp only [internalSetGuardedEliminationContextAt, internalSetSubstContextAt_zero]

@[simp] theorem internalSetGuardedEliminationTermsAt_zero (q : V) :
    internalSetGuardedEliminationTermsAt q 0 = kpair.π₂ (kpair.π₂ (kpair.π₂ q)) := by
  simp only [internalSetGuardedEliminationTermsAt, internalSetSubstFreeAt_zero]

theorem internalSetGuardedEliminationContextAt_succ (q : V) {d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationContextAt q (succ d) =
      succ (internalSetGuardedEliminationContextAt q d) :=
  internalSetSubstContextAt_succ _ _ _ _ hd

theorem internalSetGuardedEliminationTermsAt_succ (q : V) {d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationTermsAt q (succ d) =
      internalSetShiftMap (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationTermsAt q d) :=
  internalSetSubstFreeAt_succ _ _ _ _ hd

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem guardedElimination_definable_if {m : ℕ}
    {P : (Fin m → V) → Prop} {f g : (Fin m → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  classical
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (m + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

open Classical in
/-- The raw guarded fold. Binary reads are at d; guarded quantifiers
read only their right body (three second projections) at succ d.
The guard is retained literally unless its RHS is the operation hole.
Malformed raw inputs have explicit totalized behavior but no grammar
claim. In particular the guard itself is never recursively compiled. -/
noncomputable def internalSetGuardedEliminationStepAt (E : V → V → V → V → V)
    (q p H d : V) : V :=
  if kpair.π₁ p = (0 : V) then
    internalSetEnumeratorAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
      (internalSetGuardedEliminationContextAt q d)
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
      (internalSetGuardedEliminationTermsAt q d) else
  if kpair.π₁ p = (1 : V) then
    internalSetEnumeratorNAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
      (internalSetGuardedEliminationContextAt q d)
      (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p))))
      (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
      (internalSetGuardedEliminationTermsAt q d) else
  if kpair.π₁ p = (2 : V) then internalSetVerum else
  if kpair.π₁ p = (3 : V) then internalSetFalsum else
  if kpair.π₁ p = (4 : V) then
    internalSetAnd ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (5 : V) then
    internalSetOr ((H ‘ (kpair.π₁ (kpair.π₂ p))) ‘ d)
      ((H ‘ (kpair.π₂ (kpair.π₂ p))) ‘ d) else
  if kpair.π₁ p = (6 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) =
        internalSetFvar (kpair.π₁ q) then
      internalSetEnumeratorBall E (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d) body
    else internalSetAll (internalSetOr guard body) else
  if kpair.π₁ p = (7 : V) then
    let guard := kpair.π₁ (kpair.π₂ (kpair.π₂ p))
    let body := (H ‘ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))) ‘ (succ d)
    if kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ guard)))) =
        internalSetFvar (kpair.π₁ q) then
      E (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d) body
    else internalSetExs (internalSetAnd guard body) else ∅

instance internalSetGuardedEliminationStepAt.definable (E : V → V → V → V → V)
    [ℒₛₑₜ-function₄[V] E] :
    ℒₛₑₜ-function₄[V] (internalSetGuardedEliminationStepAt E) := by
  have hQ : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (w 0)) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 0)
  have hX : Language.DefinableFunction ℒₛₑₜ (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (w 0))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0))
  have hN : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalSetGuardedEliminationContextAt (w 0) (w 3)) :=
    Language.DefinableFunction₂.comp (F :=
      internalSetGuardedEliminationContextAt) (.projection 0) (.projection 3)
  have hT : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ internalSetGuardedEliminationTermsAt (w 0) (w 3)) :=
    Language.DefinableFunction₂.comp (F :=
      internalSetGuardedEliminationTermsAt) (.projection 0) (.projection 3)
  have hRest : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₂ (kpair.π₂ (w 1))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1))
  have hR : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) hRest
  have hTail : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₂) hRest
  have hZ : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁) hTail
  have hU : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))))) :=
    Language.DefinableFunction₁.comp (F := kpair.π₁)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) hTail)
  let args : Fin 7 → (Fin 4 → V) → V := ![
    (fun w ↦ kpair.π₁ (w 0)), (fun w ↦ kpair.π₁ (kpair.π₂ (w 0))),
    (fun w ↦ internalSetGuardedEliminationContextAt (w 0) (w 3)),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))),
    (fun w ↦ kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1)))))),
    (fun w ↦ internalSetGuardedEliminationTermsAt (w 0) (w 3))]
  have hArgs : ∀ i, Language.DefinableFunction ℒₛₑₜ (args i) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hQ, hX, hN, hR, hZ, hU, hT, fun i ↦ Fin.elim0 i⟩
  have hAtom := Language.DefinableFunction.substitution (f := args)
    (internalSetEnumeratorAtom.definable E) hArgs
  have hNAtom := Language.DefinableFunction.substitution (f := args)
    (internalSetEnumeratorNAtom.definable E) hArgs
  have hTag (j : ℕ) : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦ kpair.π₁ (w 1) = (j : V)) :=
    Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 1)) (.const (j : V))
  have hLeft : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ value (value (w 2) (kpair.π₁ (kpair.π₂ (w 1)))) (w 3)) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2)
        (Language.DefinableFunction₁.comp (F := kpair.π₁)
          (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 1))))
      (.projection 3)
  have hRight : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦ value (value (w 2) (kpair.π₂ (kpair.π₂ (w 1)))) (w 3)) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) hRest) (.projection 3)
  have hBody : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 4 → V ↦
        value (value (w 2) (kpair.π₂ (kpair.π₂ (kpair.π₂ (w 1))))) (succ (w 3))) :=
    Language.DefinableFunction₂.comp (F := value)
      (Language.DefinableFunction₂.comp (F := value) (.projection 2) hTail)
      (Language.DefinableFunction₁.comp (F := succ) (.projection 3))
  have hHole : Language.Definable ℒₛₑₜ
      (fun w : Fin 4 → V ↦
        let g := kpair.π₁ (kpair.π₂ (kpair.π₂ (w 1)))
        kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ g)))) =
          internalSetFvar (kpair.π₁ (w 0))) :=
    Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction₁.comp (F := kpair.π₁)
        (Language.DefinableFunction₁.comp (F := kpair.π₂)
          (Language.DefinableFunction₁.comp (F := kpair.π₂)
            (Language.DefinableFunction₁.comp (F := kpair.π₂)
              (Language.DefinableFunction₁.comp (F := kpair.π₂) hR)))))
      (Language.DefinableFunction₁.comp (F := internalSetFvar) hQ)
  unfold internalSetGuardedEliminationStepAt
  apply guardedElimination_definable_if (hTag 0)
  · exact hAtom
  · apply guardedElimination_definable_if (hTag 1)
    · exact hNAtom
    · apply guardedElimination_definable_if (hTag 2)
      · exact .const _
      · apply guardedElimination_definable_if (hTag 3)
        · exact .const _
        · apply guardedElimination_definable_if (hTag 4)
          · exact Language.DefinableFunction₂.comp (F := internalSetAnd) hLeft hRight
          · apply guardedElimination_definable_if (hTag 5)
            · exact Language.DefinableFunction₂.comp (F := internalSetOr) hLeft hRight
            · apply guardedElimination_definable_if (hTag 6)
              · apply guardedElimination_definable_if hHole
                · exact Language.DefinableFunction₄.comp (F :=
                  internalSetEnumeratorBall E) hX hN hT hBody
                · exact Language.DefinableFunction₁.comp (F := internalSetAll)
                    (Language.DefinableFunction₂.comp (F := internalSetOr) hR hBody)
              · apply guardedElimination_definable_if (hTag 7)
                · apply guardedElimination_definable_if hHole
                  · exact Language.DefinableFunction₄.comp (F := E) hX hN hT hBody
                  · exact Language.DefinableFunction₁.comp (F := internalSetExs)
                      (Language.DefinableFunction₂.comp (F := internalSetAnd) hR hBody)
                · exact .const ∅

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The full depth table is used for native rank recursion only.
Finite certificates must later retain only requested child/depth reads. -/
noncomputable def internalSetGuardedEliminationStep (q p H : V) : V :=
  classFunctionRestriction (internalSetGuardedEliminationStepAt E q p H)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.const q) (.const p) (.const H) (.projection 0)) ω

instance internalSetGuardedEliminationStep.definable :
    ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationStep E) := by
  have hStep : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦ internalSetGuardedEliminationStepAt E (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.projection 3) (.projection 4) (.projection 5) (.projection 0)
  have hd : ℒₛₑₜ-relation₄[V] (fun z q p H ↦ ∀ x,
      x ∈ z ↔ ∃ d ∈ (ω : V), x = ⟨d, internalSetGuardedEliminationStepAt E q p H d⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetGuardedEliminationStep, mem_classFunctionRestriction]
  rfl

noncomputable def internalSetGuardedEliminationTable (q p : V) : V :=
  rankRecursion (internalSetGuardedEliminationStep E q) (by zdef) p

instance internalSetGuardedEliminationTable.definable :
    ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationTable E) :=
  rankRecursion_parameter_definable (internalSetGuardedEliminationStep E)
    (internalSetGuardedEliminationStep.definable E)

/-- Exact lower-rank formula history; its values are depth tables. -/
noncomputable def internalSetGuardedEliminationHistory (q p : V) : V :=
  classFunctionRestriction (internalSetGuardedEliminationTable E q) (by zdef)
    (cumulativeHierarchy (rank p))

theorem internalSetGuardedEliminationTable_eq (q p : V) :
    internalSetGuardedEliminationTable E q p =
      internalSetGuardedEliminationStep E q p (internalSetGuardedEliminationHistory E q p) :=
  rankRecursion_eq (internalSetGuardedEliminationStep E q) (by zdef) p

theorem internalSetGuardedEliminationHistory_value {q p c : V} (h : rank c ∈ rank p) :
    (internalSetGuardedEliminationHistory E q p) ‘ c = internalSetGuardedEliminationTable E q c :=
  rankRecursion_history_value (internalSetGuardedEliminationStep E q) (by zdef) h

noncomputable def internalSetGuardedEliminationPackedAt (q d p : V) : V :=
  (internalSetGuardedEliminationTable E q p) ‘ d

instance internalSetGuardedEliminationPackedAt.definable :
    ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationPackedAt E) := by
  unfold internalSetGuardedEliminationPackedAt
  exact Language.DefinableFunction₂.comp (F := value)
    (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTable E)
      (.projection 0) (.projection 2)) (.projection 1)

theorem internalSetGuardedEliminationPackedAt_eq {q d p : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationPackedAt E q d p =
      internalSetGuardedEliminationStepAt E q p (internalSetGuardedEliminationHistory E q p) d := by
  unfold internalSetGuardedEliminationPackedAt
  rw [internalSetGuardedEliminationTable_eq]
  unfold internalSetGuardedEliminationStep
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hd, rfl⟩)

noncomputable def internalSetGuardedEliminationAt (s X n t d p : V) : V :=
  internalSetGuardedEliminationPackedAt E (internalSetGuardedEliminationSeed s X n t) d p

instance internalSetGuardedEliminationAt.definable :
    Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦
        internalSetGuardedEliminationAt E (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold internalSetGuardedEliminationAt
  exact Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 0) (.projection 1) (.projection 2) (.projection 3))
    (.projection 4) (.projection 5)

theorem internalSetGuardedEliminationAt_parameter_definable (s X n t : V) :
    ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
  Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (.const (internalSetGuardedEliminationSeed s X n t)) (.projection 0) (.projection 1)

/-- The requested output is depth zero, never the whole omega table. -/
noncomputable def internalSetGuardedElimination (s X n t p : V) : V :=
  internalSetGuardedEliminationAt E s X n t 0 p

instance internalSetGuardedElimination.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetGuardedElimination E) := by
  unfold internalSetGuardedElimination internalSetGuardedEliminationAt
  exact Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationSeed)
      (.projection 0) (.projection 1) (.projection 2) (.projection 3))
    (.const 0) (.projection 4)

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_rel (q r z u H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetRel r z u) H d =
      internalSetEnumeratorAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) r z u (internalSetGuardedEliminationTermsAt
          q d) := by
  simp [internalSetGuardedEliminationStepAt, internalSetRel]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_nrel (q r z u H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetNRel r z u) H d =
      internalSetEnumeratorNAtom E (kpair.π₁ q) (kpair.π₁ (kpair.π₂ q))
        (internalSetGuardedEliminationContextAt q d) r z u (internalSetGuardedEliminationTermsAt
          q d) := by
  simp [internalSetGuardedEliminationStepAt, internalSetNRel]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_and (q p r H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetAnd p r) H d =
      internalSetAnd ((H ‘ p) ‘ d) ((H ‘ r) ‘ d) := by
  simp [internalSetGuardedEliminationStepAt, internalSetAnd]

omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_or (q p r H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetOr p r) H d =
      internalSetOr ((H ‘ p) ‘ d) ((H ‘ r) ‘ d) := by
  simp [internalSetGuardedEliminationStepAt, internalSetOr]

@[simp] theorem internalSetGuardedEliminationAt_rel {s X n t d r z u : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetRel r z u) =
      internalSetEnumeratorAtom E s X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
        r z u (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t)
          d) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_rel]
  simp only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem internalSetGuardedEliminationAt_nrel {s X n t d r z u : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetNRel r z u) =
      internalSetEnumeratorNAtom E s X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
        r z u (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t)
          d) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_nrel]
  simp only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem internalSetGuardedEliminationAt_verum {s X n t d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d internalSetVerum = internalSetVerum := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd]
  simp [internalSetGuardedEliminationStepAt, internalSetVerum]

@[simp] theorem internalSetGuardedEliminationAt_falsum {s X n t d : V} (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d internalSetFalsum = internalSetFalsum := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd]
  simp [internalSetGuardedEliminationStepAt, internalSetFalsum]

@[simp] theorem internalSetGuardedEliminationAt_and {s X n t d p r : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetAnd p r) =
      internalSetAnd (internalSetGuardedEliminationAt E s X n t d p)
        (internalSetGuardedEliminationAt E s X n t d r) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd]
  rw [guardedStep_and,
    internalSetGuardedEliminationHistory_value E (rank_lt_internalSetAnd_left p r),
    internalSetGuardedEliminationHistory_value E (rank_lt_internalSetAnd_right p r)]
  rfl

@[simp] theorem internalSetGuardedEliminationAt_or {s X n t d p r : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetOr p r) =
      internalSetOr (internalSetGuardedEliminationAt E s X n t d p)
        (internalSetGuardedEliminationAt E s X n t d r) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd]
  rw [guardedStep_or, internalSetGuardedEliminationHistory_value E (rank_lt_internalSetOr_left p r),
    internalSetGuardedEliminationHistory_value E (rank_lt_internalSetOr_right p r)]
  rfl

open Classical in
omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_membershipBall (q u p H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetMembershipBall u p) H d =
      if internalSetTermShift u = internalSetFvar (kpair.π₁ q) then
        internalSetEnumeratorBall E (kpair.π₁ (kpair.π₂ q))
          (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d)
          ((H ‘ p) ‘ (succ d))
      else internalSetMembershipBall u ((H ‘ p) ‘ (succ d)) := by
  simp [internalSetGuardedEliminationStepAt, internalSetMembershipBall,
    internalSetAll, internalSetOr, internalSetNRel]

open Classical in
omit [ℒₛₑₜ-function₄[V] E] in
private theorem guardedStep_membershipBex (q u p H d : V) :
    internalSetGuardedEliminationStepAt E q (internalSetMembershipBex u p) H d =
      if internalSetTermShift u = internalSetFvar (kpair.π₁ q) then
        E (kpair.π₁ (kpair.π₂ q))
          (internalSetGuardedEliminationContextAt q d) (internalSetGuardedEliminationTermsAt q d)
          ((H ‘ p) ‘ (succ d))
      else internalSetMembershipBex u ((H ‘ p) ‘ (succ d)) := by
  simp [internalSetGuardedEliminationStepAt, internalSetMembershipBex,
    internalSetExs, internalSetAnd, internalSetRel]

open Classical in
theorem internalSetGuardedEliminationAt_membershipBall {s X n t d u p : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetMembershipBall u p) =
      if internalSetTermShift u = internalSetFvar s then
        internalSetEnumeratorBall E X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationAt E s X n t (succ d) p)
      else internalSetMembershipBall u (internalSetGuardedEliminationAt E s X n t (succ d) p) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_membershipBall,
      internalSetGuardedEliminationHistory_value E (rank_lt_internalSetMembershipBall_body u p)]
  simp only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]
  rfl

open Classical in
theorem internalSetGuardedEliminationAt_membershipBex {s X n t d u p : V}
    (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d (internalSetMembershipBex u p) =
      if internalSetTermShift u = internalSetFvar s then
        E X
          (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d)
          (internalSetGuardedEliminationAt E s X n t (succ d) p)
      else internalSetMembershipBex u (internalSetGuardedEliminationAt E s X n t (succ d) p) := by
  rw [internalSetGuardedEliminationAt, internalSetGuardedEliminationPackedAt_eq E hd,
    guardedStep_membershipBex,
      internalSetGuardedEliminationHistory_value E (rank_lt_internalSetMembershipBex_body u p)]
  simp only [internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair]
  rfl

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedEliminationCorrectness -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem guardedCorrectness_term_without_hole {X s n z : V}
    (hz : IsInternalSetTerm (insert s X) n z) (hs : z ≠ internalSetFvar s) :
    IsInternalSetTerm X n z := by
  refine ⟨hz.1, ?_⟩
  rcases hz.2 with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
  · exact Or.inl ⟨i, hi, rfl⟩
  · rcases (show i = s ∨ i ∈ X from by simpa using hi) with rfl | hi
    · exact (hs rfl).elim
    · exact Or.inr ⟨i, hi, rfl⟩

private theorem guardedCorrectness_shift_eq_hole_iff {X s n u : V}
    (hu : IsInternalSetTerm X n u) :
    internalSetTermShift u = internalSetFvar s ↔ u = internalSetFvar s := by
  rcases hu.2 with ⟨i, _hi, rfl⟩ | ⟨i, _hi, rfl⟩
  · rw [internalSetTermShift_bvar]
    simp [internalSetBvar, internalSetFvar]
  · rw [internalSetTermShift_fvar]

/-- Every internally finite binder lift preserves the actual operation
argument map. Initial n is explicitly natural: an empty-domain term map
alone would not imply this. -/
theorem internalSetGuardedEliminationTermsAt_mem_function
    {k s X n t d : V} (_hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d ∈
      internalSetTerms X
        (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) ^
          k := by
  let q := internalSetGuardedEliminationSeed s X n t
  let : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationTermsAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTermsAt)
      (.const q) (.projection 0)
  let : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  have hAll : ∀ d ∈ (ω : V), internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k := by
    apply naturalNumber_induction (P := fun d ↦ internalSetGuardedEliminationTermsAt q d ∈
      internalSetTerms X (internalSetGuardedEliminationContextAt q d) ^ k) (by zdef)
    · simpa only [internalSetGuardedEliminationTermsAt_zero,
        internalSetGuardedEliminationContextAt_zero, q, internalSetGuardedEliminationSeed,
        kpair.π₁_kpair, kpair.π₂_kpair] using ht
    · intro i hi ih
      rw [internalSetGuardedEliminationTermsAt_succ q hi,
        internalSetGuardedEliminationContextAt_succ q hi]
      simpa only [q, internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
        internalSetShiftMap_mem_function ih
  exact hAll d hd

variable {k : V} {F : V → V} {E : V → V → V → V → V}
variable [ℒₛₑₜ-function₄[V] E]

/-- Native bounded grammar at any native binder depth. This induction is
purely syntactic: it needs zdef of E, not zdef of F. -/
theorem internalSetGuardedElimination_boundedAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalBoundedFormula X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalSetGuardedEliminationAt E s X n t d p) := by
  let q := internalSetGuardedEliminationSeed s X n t
  let : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  let : ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
    internalSetGuardedEliminationAt_parameter_definable E s X n t
  have hAll : ∀ a ∈ (ω : V),
      internalSetGuardedEliminationContextAt q d = internalSetGuardedEliminationContextAt q a →
      IsInternalBoundedFormula X (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationAt E s X n t a p) := by
    apply hp.induction (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalBoundedFormula X m (internalSetGuardedEliminationAt E s X n t a p)) (by zdef)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_rel E ha]
      exact hE.atom_bounded hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_nrel E ha]
      exact hE.natom_bounded hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m hm a ha he
      subst m
      rw [internalSetGuardedEliminationAt_verum E ha]
      exact .verum hm
    · intro m hm a ha he
      subst m
      rw [internalSetGuardedEliminationAt_falsum E ha]
      exact .falsum hm
    · intro m p r _hp _hr ihp ihr a ha hm
      rw [internalSetGuardedEliminationAt_and E ha]
      exact (ihp a ha hm).and (ihr a ha hm)
    · intro m p r _hp _hr ihp ihr a ha hm
      rw [internalSetGuardedEliminationAt_or E ha]
      exact (ihp a ha hm).or (ihr a ha hm)
    · intro m u p hu _hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      rw [internalSetGuardedEliminationAt_membershipBall E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [ite_eq_left hGuard]
        exact hE.ball_bounded (internalSetGuardedEliminationTermsAt_mem_function hn ht ha) hChild
      · rw [ite_eq_right hGuard]
        exact hChild.ball (guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h)))
    · intro m u p hu _hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      rw [internalSetGuardedEliminationAt_membershipBex E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [ite_eq_left hGuard]
        exact hE.bounded (internalSetGuardedEliminationTermsAt_mem_function hn ht ha) hChild
      · rw [ite_eq_right hGuard]
        exact hChild.bex (guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h)))
  exact hAll d hd rfl

/-- The requested depth-zero output preserves native bounded grammar,
without any zdef hypothesis on the semantic operation F. -/
theorem internalSetGuardedElimination_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalBoundedFormula X n (internalSetGuardedElimination E s X n t p) := by
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero, internalSetGuardedEliminationSeed,
      kpair.π₁_kpair, kpair.π₂_kpair] using hp
  simpa only [internalSetGuardedElimination, internalSetGuardedEliminationContextAt_zero,
    internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
      internalSetGuardedElimination_boundedAt hE hp.context_mem_omega ht zero_mem_ω hp'

/-- Actual output-code HF at every native depth requires only pointwise
HF ordinary names. It does not assert that the full depth table or a
finite production certificate is HF. -/
theorem internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationAt E s X n t d p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetGuardedElimination_boundedAt hE hn ht hd
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

theorem internalSetGuardedElimination_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetGuardedElimination E s X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetGuardedElimination_bounded hE hp
    ht).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

variable [ℒₛₑₜ-function₁[V] F]

/-- Exact free-hole semantics at arbitrary native binder depth. The
semantic induction predicate uses zdef of F; the raw program and
the preceding grammar/HF theorems do not. -/
theorem internalSetGuardedElimination_eliminatesAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p) :
    IsInternalSetOperationElimination F s X
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d)
      (internalSetGuardedEliminationTermsAt (internalSetGuardedEliminationSeed s X n t) d) p
      (internalSetGuardedEliminationAt E s X n t d p) := by
  let q := internalSetGuardedEliminationSeed s X n t
  let : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationContextAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
      (.const q) (.projection 0)
  let : ℒₛₑₜ-function₁[V] (internalSetGuardedEliminationTermsAt q) :=
    Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationTermsAt)
      (.const q) (.projection 0)
  let : ℒₛₑₜ-function₂[V] (internalSetGuardedEliminationAt E s X n t) :=
    internalSetGuardedEliminationAt_parameter_definable E s X n t
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦
      IsInternalSetOperationElimination F s X (w 1)
        (internalSetGuardedEliminationTermsAt q (w 0)) (w 2)
        (internalSetGuardedEliminationAt E s X n t (w 0) (w 2))) := by
    apply Language.Definable.substitution
      (f := ![(fun _ : Fin 3 → V ↦ s), (fun _ ↦ X), (fun w ↦ w 1),
        (fun w ↦ internalSetGuardedEliminationTermsAt q (w 0)), (fun w ↦ w 2),
        (fun w ↦ internalSetGuardedEliminationAt E s X n t (w 0) (w 2))])
      (IsInternalSetOperationElimination.definable F)
    intro i
    fin_cases i
    · exact .const s
    · exact .const X
    · exact .projection 1
    · exact Language.DefinableFunction₁.comp
        (F := internalSetGuardedEliminationTermsAt q) (.projection 0)
    · exact .projection 2
    · exact Language.DefinableFunction₂.comp
        (F := internalSetGuardedEliminationAt E s X n t) (.projection 0) (.projection 2)
  have hNat : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦ w 0 ∈ (ω : V)) := by
    zdef
  have hCtx : Language.Definable ℒₛₑₜ (fun w : Fin 3 → V ↦
      w 1 = internalSetGuardedEliminationContextAt q (w 0)) :=
    Language.DefinableRel.comp (P := Eq) (.projection 1)
      (Language.DefinableFunction₁.comp
        (F := internalSetGuardedEliminationContextAt q) (.projection 0))
  have hP : ℒₛₑₜ-relation[V] (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X m (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p)) :=
    Language.Definable.all (hNat.imp (hCtx.imp hR))
  have hAll : ∀ a ∈ (ω : V),
      internalSetGuardedEliminationContextAt q d = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X (internalSetGuardedEliminationContextAt q d)
        (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p) := by
    apply hp.induction (fun m p ↦ ∀ a ∈ (ω : V),
      m = internalSetGuardedEliminationContextAt q a →
      IsInternalSetOperationElimination F s X m (internalSetGuardedEliminationTermsAt q a) p
        (internalSetGuardedEliminationAt E s X n t a p)) hP
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_rel E ha]
      exact hE.atom_eliminates hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht ha)
    · intro m r z u _hm hr hz hu a ha hm
      subst m
      rw [internalSetGuardedEliminationAt_nrel E ha]
      exact hE.natom_eliminates hr hz hu (internalSetGuardedEliminationTermsAt_mem_function hn ht
        ha)
    · intro m hm a ha he
      rw [internalSetGuardedEliminationAt_verum E ha]
      refine ⟨.verum hm, ?_⟩
      intro M ε η v _hM _hC _hε hv _hHole _hAgree
      exact iff_of_true (internalSetEval_verum hv) (internalSetEval_verum hv)
    · intro m hm a ha he
      rw [internalSetGuardedEliminationAt_falsum E ha]
      refine ⟨.falsum hm, ?_⟩
      intro M ε η v _hM _hC _hε _hv _hHole _hAgree
      exact iff_of_false (internalSetEval_falsum _ _ _ _) (internalSetEval_falsum _ _ _ _)
    · intro m p r hp hr ihp ihr a ha hm
      have hLeft := ihp a ha hm
      have hRight := ihr a ha hm
      rw [internalSetGuardedEliminationAt_and E ha]
      refine ⟨hLeft.1.and hRight.1, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_and hv hLeft.1.formula hRight.1.formula,
        internalSetEval_and hv hp.formula hr.formula]
      exact and_congr (hLeft.2 M ε η v hM hC hε hv hHole hAgree)
        (hRight.2 M ε η v hM hC hε hv hHole hAgree)
    · intro m p r hp hr ihp ihr a ha hm
      have hLeft := ihp a ha hm
      have hRight := ihr a ha hm
      rw [internalSetGuardedEliminationAt_or E ha]
      refine ⟨hLeft.1.or hRight.1, ?_⟩
      intro M ε η v hM hC hε hv hHole hAgree
      rw [internalSetEval_or hv hLeft.1.formula hRight.1.formula,
        internalSetEval_or hv hp.formula hr.formula]
      exact or_congr (hLeft.2 M ε η v hM hC hε hv hHole hAgree)
        (hRight.2 M ε η v hM hC hε hv hHole hAgree)
    · intro m u p hu hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      have hTerms : internalSetGuardedEliminationTermsAt q (succ a) =
          internalSetShiftMap X (internalSetGuardedEliminationContextAt q a)
            (internalSetGuardedEliminationTermsAt q a) := by
        simpa only [q, internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
          internalSetGuardedEliminationTermsAt_succ q ha
      rw [hTerms] at hChild
      have htA := internalSetGuardedEliminationTermsAt_mem_function (s := s) hn ht ha
      rw [internalSetGuardedEliminationAt_membershipBall E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [ite_eq_left hGuard]
        refine ⟨hE.ball_bounded htA hChild.1, ?_⟩
        have huS := (guardedCorrectness_shift_eq_hole_iff hu).mp hGuard
        subst u
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hE.ball_eval htA hChild.1 hM hC hε hv,
          internalSetEval_membershipBall hv hu hp.formula, internalSetTermValue_fvar, hHole]
        apply forall_congr'
        intro x
        apply imp_congr_right
        intro hx
        apply imp_congr_right
        intro _hF
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
      · rw [ite_eq_right hGuard]
        have hu' := guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h))
        refine ⟨hChild.1.ball hu', ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBall hv hu' hChild.1.formula,
          internalSetEval_membershipBall hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply forall_congr'
        intro x
        apply imp_congr_right
        intro hx
        apply imp_congr_right
        intro _hU
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
    · intro m u p hu hp ih a ha hm
      subst m
      have hChild := ih (succ a) (ω_succ_closed ha)
        (internalSetGuardedEliminationContextAt_succ q ha).symm
      have hTerms : internalSetGuardedEliminationTermsAt q (succ a) =
          internalSetShiftMap X (internalSetGuardedEliminationContextAt q a)
            (internalSetGuardedEliminationTermsAt q a) := by
        simpa only [q, internalSetGuardedEliminationSeed, kpair.π₁_kpair, kpair.π₂_kpair] using
          internalSetGuardedEliminationTermsAt_succ q ha
      rw [hTerms] at hChild
      have htA := internalSetGuardedEliminationTermsAt_mem_function (s := s) hn ht ha
      rw [internalSetGuardedEliminationAt_membershipBex E ha]
      by_cases hGuard : internalSetTermShift u = internalSetFvar s
      · rw [ite_eq_left hGuard]
        refine ⟨hE.bounded htA hChild.1, ?_⟩
        have huS := (guardedCorrectness_shift_eq_hole_iff hu).mp hGuard
        subst u
        intro M ε η v hM hC hε hv hHole hAgree
        rw [hE.eval htA hChild.1 hM hC hε hv,
          internalSetEval_membershipBex hv hu hp.formula, internalSetTermValue_fvar, hHole]
        apply exists_congr
        intro x
        apply and_congr_right
        intro hx
        apply and_congr_right
        intro _hF
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
      · rw [ite_eq_right hGuard]
        have hu' := guardedCorrectness_term_without_hole hu
          (fun h ↦ hGuard ((guardedCorrectness_shift_eq_hole_iff hu).mpr h))
        refine ⟨hChild.1.bex hu', ?_⟩
        intro M ε η v hM hC hε hv hHole hAgree
        rw [internalSetEval_membershipBex hv hu' hChild.1.formula,
          internalSetEval_membershipBex hv hu hp.formula,
          hu'.value_eq_of_free_agree (v := v) hAgree]
        apply exists_congr
        intro x
        apply and_congr_right
        intro hx
        apply and_congr_right
        intro _hU
        apply hChild.2 M ε η _ hM hC hε (hv.prepend hx) _ hAgree
        rw [internalSetSubstitutionValues_shiftMap htA hε hv hx]
        exact hHole
  exact hAll d hd rfl

/-- Depth-zero correctness is the existing exact native elimination
contract, now for the specified deterministic output. -/
theorem internalSetGuardedElimination_eliminates
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    IsInternalSetOperationElimination F s X n t p
      (internalSetGuardedElimination E s X n t p) := by
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero, internalSetGuardedEliminationSeed,
      kpair.π₁_kpair, kpair.π₂_kpair] using hp
  simpa only [internalSetGuardedElimination, internalSetGuardedEliminationContextAt_zero,
    internalSetGuardedEliminationTermsAt_zero, internalSetGuardedEliminationSeed,
    kpair.π₁_kpair, kpair.π₂_kpair] using
      internalSetGuardedElimination_eliminatesAt hE hp.context_mem_omega ht zero_mem_ω hp'

theorem internalSetGuardedElimination_eval
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p M ε η v : V} (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v)
    (hHole : η ‘ s = F (internalSetSubstitutionValues M ε v t))
    (hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i) :
    InternalSetEval M X ε v (internalSetGuardedElimination E s X n t p) ↔
      InternalSetEval M (insert s X) η v p :=
  (internalSetGuardedElimination_eliminates hE hp ht).2 M ε η v hM hC hε hv hHole hAgree

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedEliminationLocal -/

namespace FFL.FirstOrder.SetTheory
section

/-- The requested formula/depth reads of guarded hole elimination.
A guarded quantifier reads only the right-hand body inside its guard,
not the guard itself. This fixed formula is not claimed bounded. -/
def internalSetGuardedEliminationRead.dfn : Semisentence ℒₛₑₜ 4 := f“q l p d.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨
      q = !kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = d) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧
    q = !kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = !succ.dfn d)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Raw recursive reads, with no syntax or finiteness test inserted.
Total projections also give the specified reads on malformed inputs. -/
def internalSetGuardedEliminationRead (q l p d : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p)) ∧ l = d) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧
    q = kpair.π₂ (kpair.π₂ (kpair.π₂ p)) ∧ l = succ d)

instance internalSetGuardedEliminationRead.defined :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead via internalSetGuardedEliminationRead.dfn :=
  ⟨fun v ↦ by simp [internalSetGuardedEliminationRead.dfn, internalSetGuardedEliminationRead]⟩

instance internalSetGuardedEliminationRead.definable :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead :=
  internalSetGuardedEliminationRead.defined.to_definable


/-- Recursive reads decrease the formula rank, even for malformed HF
nodes. There is no claim about the rank of the packed formula/depth pair. -/
theorem internalSetGuardedEliminationRead_rank_lt_of_hf {q l p d : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetGuardedEliminationRead q l p d) : rank q ∈ rank p := by
  have h0 : p ≠ ∅ := by
    intro he
    rw [he] at hRead
    have hTag : kpair.π₁ (∅ : V) = (0 : V) := by simp [kpair.π₁, zero_def]
    simp [internalSetGuardedEliminationRead, hTag] at hRead
  rcases hRead with ⟨_, hChild, _⟩ | ⟨_, rfl, _⟩
  · rcases hChild with rfl | rfl
    · exact rank_kpair_fst_snd_lt_of_hf hp h0
    · exact rank_kpair_snd_snd_lt_of_hf hp h0
  · apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
    exact (rank_isOrdinal p).kpair_snd_mem_cumulativeHierarchy
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr
        (rank_kpair_snd_snd_lt_of_hf hp h0))

/-- Only the actual requested child/depth pairs matter to the step.
The seed and both histories remain arbitrary raw sets. -/
theorem internalSetGuardedEliminationStepAt_local (E : V → V → V → V → V)
    {s p h₁ h₂ d : V}
    (hAgree : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (h₁ ‘ q) ‘ l = (h₂ ‘ q) ‘ l) :
    internalSetGuardedEliminationStepAt E s p h₁ d =
      internalSetGuardedEliminationStepAt E s p h₂ d := by
  classical
  unfold internalSetGuardedEliminationStepAt
  by_cases h0 : kpair.π₁ p = (0 : V)
  · simp only [ite_eq_left h0]
  simp only [ite_eq_right h0]
  by_cases h1 : kpair.π₁ p = (1 : V)
  · simp only [ite_eq_left h1]
  simp only [ite_eq_right h1]
  by_cases h2 : kpair.π₁ p = (2 : V)
  · simp only [ite_eq_left h2]
  simp only [ite_eq_right h2]
  by_cases h3 : kpair.π₁ p = (3 : V)
  · simp only [ite_eq_left h3]
  simp only [ite_eq_right h3]
  by_cases h4 : kpair.π₁ p = (4 : V)
  · simp only [ite_eq_left h4]
    rw [hAgree _ _ (Or.inl ⟨Or.inl h4, Or.inl rfl, rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inl h4, Or.inr rfl, rfl⟩)]
  simp only [ite_eq_right h4]
  by_cases h5 : kpair.π₁ p = (5 : V)
  · simp only [ite_eq_left h5]
    rw [hAgree _ _ (Or.inl ⟨Or.inr h5, Or.inl rfl, rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inr h5, Or.inr rfl, rfl⟩)]
  simp only [ite_eq_right h5]
  by_cases h6 : kpair.π₁ p = (6 : V)
  · simp only [ite_eq_left h6]
    rw [hAgree _ _ (Or.inr ⟨Or.inl h6, rfl, rfl⟩)]
  simp only [ite_eq_right h6]
  by_cases h7 : kpair.π₁ p = (7 : V)
  · simp only [ite_eq_left h7]
    rw [hAgree _ _ (Or.inr ⟨Or.inr h7, rfl, rfl⟩)]
  simp only [ite_eq_right h7]


/-- A requested pair domain consists of HF formula nodes and native
natural depths, and contains every actual child/depth read. It need not
be a product: quantifiers may increase the second coordinate. -/
def IsInternalSetGuardedEliminationDependencyDomain (D : V) : Prop :=
  D ⊆ (cumulativeHierarchy (ω : V) ×ˢ (ω : V)) ∧
    ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q, l⟩ₖ ∈ D

instance IsInternalSetGuardedEliminationDependencyDomain.definable :
    ℒₛₑₜ-predicate[V] (IsInternalSetGuardedEliminationDependencyDomain : V → Prop) := by
  unfold IsInternalSetGuardedEliminationDependencyDomain
  zdef

theorem IsInternalSetGuardedEliminationDependencyDomain.empty :
    IsInternalSetGuardedEliminationDependencyDomain (∅ : V) := by
  constructor
  · intro x hx
    exact (not_mem_empty hx).elim
  · intro p k hpk
    exact (not_mem_empty hpk).elim

theorem IsInternalSetGuardedEliminationDependencyDomain.union {D E : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D)
    (hE : IsInternalSetGuardedEliminationDependencyDomain E) :
    IsInternalSetGuardedEliminationDependencyDomain (D ∪ E) := by
  constructor
  · intro x hx
    rcases mem_union_iff.mp hx with hx | hx
    · exact hD.1 x hx
    · exact hE.1 x hx
  · intro p k hpk q l hRead
    rcases mem_union_iff.mp hpk with hpk | hpk
    · exact mem_union_iff.mpr (Or.inl (hD.2 p k hpk q l hRead))
    · exact mem_union_iff.mpr (Or.inr (hE.2 p k hpk q l hRead))

theorem IsInternalSetGuardedEliminationDependencyDomain.insert {D p k : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D)
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hReads : ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q, l⟩ₖ ∈ D) :
    IsInternalSetGuardedEliminationDependencyDomain (insert ⟨p, k⟩ₖ D) := by
  constructor
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact kpair_mem_iff.mpr ⟨hp, hk⟩
    · exact hD.1 x hx
  · intro q l hql u v hRead
    rcases mem_insert.mp hql with hEq | hql
    · obtain ⟨rfl, rfl⟩ := kpair_inj hEq
      exact mem_insert.mpr (Or.inr (hReads u v hRead))
    · exact mem_insert.mpr (Or.inr (hD.2 q l hql u v hRead))

/-- Every requested native finite computation has an HF dependency-closed
pair domain. Native rank induction combines only the one or two actual
child domains. No uniform depth table, external enumeration, or choice
of a family of certificates is used. -/
theorem exists_hf_internalSetGuardedEliminationDependencyDomain {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨p, k⟩ₖ ∈ D) (by zdef)
    intro p _ ih hp k hk
    have hRoot : ⟨p, k⟩ₖ ∈ cumulativeHierarchy (ω : V) :=
      isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hp
        (mem_cumulativeHierarchy_omega_of_mem_omega hk)
    have hAdjoin (D : V) (hD : D ∈ cumulativeHierarchy (ω : V))
        (hDom : IsInternalSetGuardedEliminationDependencyDomain D)
        (hReads : ∀ q l, internalSetGuardedEliminationRead q l p k → ⟨q, l⟩ₖ ∈ D) :
        ∃ E ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain E ∧ ⟨p, k⟩ₖ ∈ E :=
      ⟨insert ⟨p, k⟩ₖ D, isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hRoot hD,
        hDom.insert hp hk hReads, mem_insert.mpr (Or.inl rfl)⟩
    have hChild (q l : V) (hRead : internalSetGuardedEliminationRead q l p k) :
        ∃ D ∈ cumulativeHierarchy (ω : V),
          IsInternalSetGuardedEliminationDependencyDomain D ∧ ⟨q, l⟩ₖ ∈ D := by
      have hRank := internalSetGuardedEliminationRead_rank_lt_of_hf hp hRead
      have hq : q ∈ cumulativeHierarchy (ω : V) :=
        (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
          (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
      have hl : l ∈ (ω : V) := by
        rcases hRead with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
        · exact hk
        · exact ω_succ_closed hk
      exact ih q trivial hRank hq l hl
    classical
    by_cases hBinary : kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)
    · obtain ⟨D, hD, hDom, hLeft⟩ := hChild _ k (Or.inl ⟨hBinary, Or.inl rfl, rfl⟩)
      obtain ⟨E, hE, hEom, hRight⟩ := hChild _ k (Or.inl ⟨hBinary, Or.inr rfl, rfl⟩)
      apply hAdjoin (D ∪ E) (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hD hE)
        (hDom.union hEom)
      intro q l hRead
      rcases hRead with ⟨_, hTarget, rfl⟩ | ⟨hTag, _, _⟩
      · rcases hTarget with rfl | rfl
        · exact mem_union_iff.mpr (Or.inl hLeft)
        · exact mem_union_iff.mpr (Or.inr hRight)
      · rcases hBinary with h4 | h5 <;> rcases hTag with h6 | h7 <;>
          simp_all
    · by_cases hUnary : kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)
      · obtain ⟨D, hD, hDom, hChildMem⟩ := hChild _ (succ k) (Or.inr ⟨hUnary, rfl, rfl⟩)
        apply hAdjoin D hD hDom
        intro q l hRead
        rcases hRead with ⟨hTag, _, _⟩ | ⟨_, rfl, rfl⟩
        · exact (hBinary hTag).elim
        · exact hChildMem
      · apply hAdjoin ∅ isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
          IsInternalSetGuardedEliminationDependencyDomain.empty
        intro q l hRead
        rcases hRead with ⟨hTag, _, _⟩ | ⟨hTag, _, _⟩
        · exact (hBinary hTag).elim
        · exact (hUnary hTag).elim
  exact hAll p trivial hp k hk


variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The native recursion table is a genuine total function on omega,
without any syntax or seed premise. -/
theorem internalSetGuardedEliminationTable_isFunction (s p : V) :
    IsFunction (internalSetGuardedEliminationTable E s p) := by
  rw [internalSetGuardedEliminationTable_eq, internalSetGuardedEliminationStep]
  infer_instance

theorem internalSetGuardedEliminationTable_domain (s p : V) :
    domain (internalSetGuardedEliminationTable E s p) = (ω : V) := by
  rw [internalSetGuardedEliminationTable_eq, internalSetGuardedEliminationStep,
    domain_classFunctionRestriction]

/-- Even HF syntax and seed do not make the complete omega table HF.
Finite production certificates must keep only requested depths. -/
theorem internalSetGuardedEliminationTable_not_mem_cumulativeHierarchy_omega (s p : V) :
    internalSetGuardedEliminationTable E s p ∉ cumulativeHierarchy (ω : V) := by
  intro hTable
  have hDomain := IsOrdinal.ω.domain_mem_cumulativeHierarchy hTable
  rw [internalSetGuardedEliminationTable_domain] at hDomain
  have hRank := rank_mem_omega_of_mem_cumulativeHierarchy_omega hDomain
  rw [rank_ordinal IsOrdinal.ω] at hRank
  exact mem_irrefl (ω : V) hRank

/-- Exact recurrence from an arbitrary sparse raw history that agrees
at the actual reads. Only the source node is HF and the depth natural. -/
theorem internalSetGuardedEliminationPackedAt_eq_of_read_agreement {s p d h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V))
    (hAgree : ∀ q l, internalSetGuardedEliminationRead q l p d →
      (h ‘ q) ‘ l = internalSetGuardedEliminationPackedAt E s l q) :
    internalSetGuardedEliminationPackedAt E s d p =
      internalSetGuardedEliminationStepAt E s p h d := by
  refine (internalSetGuardedEliminationPackedAt_eq E hd).trans
    (internalSetGuardedEliminationStepAt_local E ?_)
  intro q l hRead
  have hValue := internalSetGuardedEliminationHistory_value E
    (q := s) (internalSetGuardedEliminationRead_rank_lt_of_hf hp hRead)
  exact (congrArg (fun z : V ↦ z ‘ l) hValue).trans (hAgree q l hRead).symm


end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedStateCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Normalize the eleven unchanged state witnesses into a common outer
support, in order value, packed iteration seed, depth, support. Inner finite
iteration supports remain literal registers and are never enlarged. -/
def boundedInternalSetSubstStateContainerWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8
      (membershipBex #9 (membershipBex #10 (membershipBex #11
        (membershipBex #12 (membershipBex #13
          (boundedInternalSetSubstStateWitness.subst
            ![#11, #12, #13, #10, #9, #8, #7, #6, #5, #4, #3, #2, #1, #0])))))))))))

theorem boundedInternalSetSubstStateContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstStateContainerWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8
    (.bex #9 (.bex #10 (.bex #11 (.bex #12 (.bex #13
      (boundedInternalSetSubstStateWitness_membershipBounded.subst _)))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
@[simp] theorem eval_boundedInternalSetSubstStateContainerWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetSubstStateContainerWitness ↔
      ∃ Y ∈ e 3, ∃ m ∈ e 3, ∃ b ∈ e 3, ∃ f ∈ e 3,
        ∃ t ∈ e 3, ∃ u ∈ e 3, ∃ r ∈ e 3, ∃ a ∈ e 3,
          ∃ h ∈ e 3, ∃ K ∈ e 3, ∃ U ∈ e 3,
            V ⊧/![e 0, e 1, e 2, Y, m, b, f, t, u, r, a, h, K,
              U] boundedInternalSetSubstStateWitness := by
  have hInner (ρ : Fin 15 → V) :
      V ⊧/ρ (boundedInternalSetSubstStateWitness.subst
          ![#11, #12, #13, #10, #9, #8, #7, #6, #5, #4, #3, #2, #1, #0]) ↔
        V ⊧/![ρ 11, ρ 12, ρ 13, ρ 10, ρ 9, ρ 8, ρ 7, ρ 6, ρ 5, ρ 4, ρ 3, ρ 2, ρ 1, ρ 0]
          boundedInternalSetSubstStateWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#11, #12, #13, #10, #9, #8, #7, #6, #5, #4, #3, #2, #1, #0] :
          Fin 14 → Semiterm ℒₛₑₜ Empty 15) =
        ![ρ 11, ρ 12, ρ 13, ρ 10, ρ 9, ρ 8, ρ 7, ρ 6, ρ 5, ρ 4, ρ 3, ρ 2, ρ 1, ρ 0] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetSubstStateContainerWitness, eval_membershipBex,
    Semiterm.val_bvar, Matrix.cons_val, hInner]

attribute [local irreducible] boundedInternalSetSubstStateContainerWitness

omit [Nonempty V] in
theorem boundedInternalSetSubstStateContainerWitness_mono_support {v s d C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![v, s, d, C] boundedInternalSetSubstStateContainerWitness) :
    V ⊧/![v, s, d, D] boundedInternalSetSubstStateContainerWitness := by
  obtain ⟨Y, hY, m, hm, b, hb, f, hf, t, ht, u, hu, r, hr, a, ha, H, hH, K, hK, U, hU, hState⟩ :=
    (eval_boundedInternalSetSubstStateContainerWitness_iff _).mp h
  exact (eval_boundedInternalSetSubstStateContainerWitness_iff _).mpr
    ⟨Y, hCD _ hY, m, hCD _ hm, b, hCD _ hb, f, hCD _ hf, t, hCD _ ht, u, hCD _ hu,
      r, hCD _ hr, a, hCD _ ha, H, hCD _ hH, K, hCD _ hK, U, hCD _ hU, hState⟩


theorem boundedInternalSetSubstStateContainerWitness_sound {v s d C : V}
    (h : V ⊧/![v, s, d, C] boundedInternalSetSubstStateContainerWitness) :
    IsInternalSetSubstStateValue v s d := by
  obtain ⟨Y, _hY, m, _hm, b, _hb, f, _hf, t, _ht, u, _hu, r, _hr, a, _ha, H, _hH, K, _hK, U, _hU,
    hState⟩ :=
    (eval_boundedInternalSetSubstStateContainerWitness_iff _).mp h
  exact boundedInternalSetSubstStateWitness_sound hState

private theorem guarded_state_finite_hf {j : ℕ} (a : Fin j → V)
    (ha : ∀ i, a i ∈ cumulativeHierarchy (ω : V)) :
    quoteInternalFiniteSet a Finset.univ ∈ cumulativeHierarchy (ω : V) :=
  (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
    intro x hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    exact ha i)

theorem exists_hf_boundedInternalSetSubstStateContainerWitness {s d : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
        (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) d, s, d, C]
          boundedInternalSetSubstStateContainerWitness := by
  obtain ⟨Y, hY, m, hm, b, hb, f, hf, t, ht, u, hu, r, hr, a, ha, H, hH, K, hK, U, hU, hState⟩ :=
    exists_hf_boundedInternalSetSubstStateWitness hs hd
  let values : Fin 11 → V := ![Y, m, b, f, t, u, r, a, H, K, U]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hY, hm, hb, hf, ht, hu, hr, ha, hH, hK, hU, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  refine ⟨C, guarded_state_finite_hf values hValues, ?_⟩
  exact (eval_boundedInternalSetSubstStateContainerWitness_iff _).mpr
    ⟨Y, hMem 0, m, hMem 1, b, hMem 2, f, hMem 3, t, hMem 4, u, hMem 5, r, hMem 6, a, hMem 7,
      H, hMem 8, K, hMem 9, U, hMem 10, hState⟩

/-- Simultaneous actual context and argument-map production. Arguments
are N, T, q, d, C. Only the ordinary-name/context/map tail of q is stored:
the distinguished hole name is not required to be HF. -/
def boundedInternalSetGuardedStateWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (membershipBex #10 (membershipBex #11 (membershipBex #12
        (membershipBex #13 (membershipBex #14
          (boundedPi2Graph #10 #13 ⋏ boundedPi1Graph #9 #10 ⋏
            boundedPi2Graph #8 #10 ⋏ boundedPi1Graph #7 #8 ⋏
            boundedPi2Graph #6 #8 ⋏ boundedNumeralGraph 0 #5 ⋏
            boundedKPairGraph #4 #5 #6 ⋏ boundedKPairGraph #3 #7 #4 ⋏
            boundedKPairGraph #2 #9 #3 ⋏
            boundedInternalSetSubstStateContainerWitness.subst ![#1, #2, #14, #15] ⋏
            boundedPi2Graph #0 #1 ⋏ boundedPi1Graph #11 #1 ⋏ boundedPi2Graph #12 #0)))))))))))

theorem boundedInternalSetGuardedStateWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedStateWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.bex #10 (.bex #11 (.bex #12 (.bex #13 (.bex #14
      (.and (boundedPi2Graph_membershipBounded _ _)
        (.and (boundedPi1Graph_membershipBounded _ _)
          (.and (boundedPi2Graph_membershipBounded _ _)
            (.and (boundedPi1Graph_membershipBounded _ _)
              (.and (boundedPi2Graph_membershipBounded _ _)
                (.and (boundedNumeralGraph_membershipBounded _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (.and (boundedKPairGraph_membershipBounded _ _ _)
                        (.and
                          (boundedInternalSetSubstStateContainerWitness_membershipBounded.subst _)
                          (.and (boundedPi2Graph_membershipBounded _ _)
                            (.and (boundedPi1Graph_membershipBounded _ _)
                              (boundedPi2Graph_membershipBounded _ _)))))))))))))))))))))))

@[simp] theorem eval_boundedInternalSetGuardedStateWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetGuardedStateWitness ↔
      ∃ A ∈ e 4, ∃ X ∈ e 4, ∃ B ∈ e 4, ∃ n ∈ e 4, ∃ t ∈ e 4,
        ∃ z ∈ e 4, ∃ P ∈ e 4, ∃ R ∈ e 4, ∃ a ∈ e 4, ∃ v ∈ e 4, ∃ J ∈ e 4,
          A = kpair.π₂ (e 2) ∧ X = kpair.π₁ A ∧ B = kpair.π₂ A ∧
            n = kpair.π₁ B ∧ t = kpair.π₂ B ∧ z = (0 : V) ∧
            P = ⟨z, t⟩ₖ ∧ R = ⟨n, P⟩ₖ ∧ a = ⟨X, R⟩ₖ ∧
            (V ⊧/![v, a, e 3, e 4] boundedInternalSetSubstStateContainerWitness) ∧
            J = kpair.π₂ v ∧ e 0 = kpair.π₁ v ∧ e 1 = kpair.π₂ J := by
  have hInner (ρ : Fin 16 → V) :
      V ⊧/ρ (boundedInternalSetSubstStateContainerWitness.subst ![#1, #2, #14, #15]) ↔
        V ⊧/![ρ 1, ρ 2, ρ 14, ρ 15] boundedInternalSetSubstStateContainerWitness := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val ρ Empty.elim ∘
        (![#1, #2, #14, #15] : Fin 4 → Semiterm ℒₛₑₜ Empty 16) =
        ![ρ 1, ρ 2, ρ 14, ρ 15] := by
      funext i
      fin_cases i <;> rfl
    rw [hEnv]
  simp only [boundedInternalSetGuardedStateWitness, eval_membershipBex, Semiterm.val_bvar,
    Matrix.cons_val, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff, cast_zero_def, hInner]

attribute [local irreducible] boundedInternalSetGuardedStateWitness

theorem boundedInternalSetGuardedStateWitness_sound {N T q d C : V}
    (h : V ⊧/![N, T, q, d, C] boundedInternalSetGuardedStateWitness) :
    d ∈ (ω : V) ∧ N = internalSetGuardedEliminationContextAt q d ∧
      T = internalSetGuardedEliminationTermsAt q d := by
  have hData := (eval_boundedInternalSetGuardedStateWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨A, _hA, X, _hX, B, _hB, n, _hn, t, _ht, z, _hz, P, _hP, R, _hR, a, _ha, v, _hv, J, _hJ,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hState, rfl, hN, hT⟩ := hData
  have hValue := boundedInternalSetSubstStateContainerWitness_sound hState
  simp only [IsInternalSetSubstStateValue, kpair.π₁_kpair, kpair.π₂_kpair] at hValue
  refine ⟨hValue.1, ?_, ?_⟩
  · simpa only [hValue.2, internalSetGuardedEliminationContextAt,
      internalSetSubstContextAt, zero_def] using hN
  · simpa only [hValue.2, internalSetGuardedEliminationTermsAt,
      internalSetSubstFreeAt, zero_def] using hT

theorem boundedInternalSetGuardedStateWitness_mono_support {N T q d C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![N, T, q, d, C] boundedInternalSetGuardedStateWitness) :
    V ⊧/![N, T, q, d, D] boundedInternalSetGuardedStateWitness := by
  have hData := (eval_boundedInternalSetGuardedStateWitness_iff _).mp h
  dsimp only [Matrix.cons_val] at hData
  obtain ⟨A, hA, X, hX, B, hB, n, hn, t, ht, z, hz, P, hP, R, hR, a, ha, v, hv, J, hJ,
    hAEq, hXEq, hBEq, hnEq, htEq, hzEq, hPEq, hREq, haEq, hState, hJEq, hN, hT⟩ := hData
  apply (eval_boundedInternalSetGuardedStateWitness_iff ![N, T, q, d, D]).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨A, hCD _ hA, X, hCD _ hX, B, hCD _ hB, n, hCD _ hn, t, hCD _ ht, z, hCD _ hz,
    P, hCD _ hP, R, hCD _ hR, a, hCD _ ha, v, hCD _ hv, J, hCD _ hJ,
    hAEq, hXEq, hBEq, hnEq, htEq, hzEq, hPEq, hREq, haEq,
    boundedInternalSetSubstStateContainerWitness_mono_support hCD hState, hJEq, hN, hT⟩

/-- Native finite iteration needs only the HF ordinary-data tail, not
HF of the whole seed or its erased hole marker. No external enumeration
of the native depth, choice of certificates, or full omega table is used. -/
theorem internalSetGuardedState_complete {q d : V}
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    internalSetGuardedEliminationContextAt q d ∈ cumulativeHierarchy (ω : V) ∧
      internalSetGuardedEliminationTermsAt q d ∈ cumulativeHierarchy (ω : V) ∧
        ∃ C ∈ cumulativeHierarchy (ω : V),
          V ⊧/![internalSetGuardedEliminationContextAt q d,
            internalSetGuardedEliminationTermsAt q d, q, d,
              C] boundedInternalSetGuardedStateWitness := by
  let A := kpair.π₂ q
  let X := kpair.π₁ A
  let B := kpair.π₂ A
  let n := kpair.π₁ B
  let t := kpair.π₂ B
  let P := (⟨(0 : V), t⟩ₖ : V)
  let R := (⟨n, P⟩ₖ : V)
  let a := (⟨X, R⟩ₖ : V)
  let v := internalSetSubstState X n ∅ t d
  let J := kpair.π₂ v
  have hX : X ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail
  have hB : B ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail
  have hn := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hB
  have ht := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hB
  have h0 : (0 : V) ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω
  have hP := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy h0 ht
  have hR := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hn hP
  have ha := isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hX hR
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    internalSetSubstState_mem_cumulativeHierarchy_omega hX hn
      isLimitOrdinal_omega.empty_mem_cumulativeHierarchy ht hd
  have hJ : J ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hv
  have hN : internalSetGuardedEliminationContextAt q d ∈ cumulativeHierarchy (ω : V) := by
    change kpair.π₁ v ∈ cumulativeHierarchy (ω : V)
    exact IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hv
  have hT : internalSetGuardedEliminationTermsAt q d ∈ cumulativeHierarchy (ω : V) := by
    change kpair.π₂ J ∈ cumulativeHierarchy (ω : V)
    exact IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hJ
  obtain ⟨CS, hCS, hState⟩ := exists_hf_boundedInternalSetSubstStateContainerWitness ha hd
  have hState' : V ⊧/![v, a, d, CS] boundedInternalSetSubstStateContainerWitness := by
    simpa only [a, R, P, kpair.π₁_kpair, kpair.π₂_kpair, zero_def] using hState
  let values : Fin 11 → V := ![A, X, B, n, t, 0, P, R, a, v, J]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hTail, hX, hB, hn, ht, h0, hP, hR, ha, hv, hJ, fun i ↦ Fin.elim0 i⟩
  let C := CS ∪ quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCS (guarded_state_finite_hf values hValues)
  have hSub : CS ⊆ C := fun x hx ↦ mem_union_iff.mpr (.inl hx)
  have hMem (i : Fin 11) : values i ∈ C :=
    mem_union_iff.mpr (.inr (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨hN, hT, C, hC, ?_⟩
  apply (eval_boundedInternalSetGuardedStateWitness_iff _).mpr
  dsimp only [Matrix.cons_val]
  exact ⟨A, hMem 0, X, hMem 1, B, hMem 2, n, hMem 3, t, hMem 4, 0, hMem 5, P, hMem 6, R, hMem 7,
    a, hMem 8, v, hMem 9, J, hMem 10, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    boundedInternalSetSubstStateContainerWitness_mono_support hSub hState', rfl, rfl, rfl⟩

theorem internalSetGuardedState_eq_iff_hf_bounded_certificate {q d N T : V}
    (hTail : kpair.π₂ q ∈ cumulativeHierarchy (ω : V)) (hd : d ∈ (ω : V)) :
    (N = internalSetGuardedEliminationContextAt q d ∧ T =
      internalSetGuardedEliminationTermsAt q d) ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![N, T, q, d,
        C] boundedInternalSetGuardedStateWitness := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (internalSetGuardedState_complete hTail hd).2.2
  · rintro ⟨C, _hC, h⟩
    exact (boundedInternalSetGuardedStateWitness_sound h).2

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetDeterministicBodyElimination -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Replace the distinguished first bound input by a free marker X.
The ordinary free-name context is enlarged to insert X X, leaving the
arbitrary native bound tail unchanged. Foundation makes X fresh for X.
This is a total raw syntax function, not a selected semantic witness. -/
noncomputable def internalSetDeterministicBodySource (X n p : V) : V :=
  internalSetBoundedInstantiateBody (insert X X) n (internalSetFvar X) p

instance internalSetDeterministicBodySource.definable :
    ℒₛₑₜ-function₃[V] internalSetDeterministicBodySource := by
  let : ℒₛₑₜ-function₄[V] internalSetBoundedInstantiateBody :=
    internalSetBoundedInstantiateBody_function_definable
  unfold internalSetDeterministicBodySource
  exact Language.DefinableFunction₄.comp (F := internalSetBoundedInstantiateBody)
    (Language.DefinableFunction₂.comp (F := insert) (.projection 0) (.projection 0))
    (.projection 1)
    (Language.DefinableFunction₁.comp (F := internalSetFvar) (.projection 0))
    (.projection 2)

private theorem deterministicBody_context_nat {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) : n ∈ (ω : V) :=
  IsOrdinal.ω.transitive (succ n) hp.formula.context_mem_omega n (mem_succ_self n)

private theorem deterministicBody_hole_term {X n : V} (hn : n ∈ (ω : V)) :
    IsInternalSetTerm (insert X X) n (internalSetFvar X) :=
  isInternalSetTerm_fvar_iff.mpr ⟨hn, mem_insert.mpr (.inl rfl)⟩

/-- Context naturalness comes from the bounded source formula, not from
the operation argument map. In particular no zero-arity exception is used. -/
theorem internalSetDeterministicBodySource_bounded {X n p : V}
    (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula (insert X X) n (internalSetDeterministicBodySource X n p) :=
  internalSetBoundedInstantiateBody_bounded
    (deterministicBody_hole_term (deterministicBody_context_nat hp))
    (hp.mono_free (fun _ hi ↦ mem_insert.mpr (.inr hi)))

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

/-- The specified bounded-output body transformer: first introduce the
fresh free marker X, then apply the unchanged native guarded elimination.
Only one requested output is returned, never its whole depth table.
The source fragment is bounded; no full-formula production is asserted. -/
noncomputable def internalSetDeterministicBodyElimination (X n t p : V) : V :=
  internalSetGuardedElimination E X X n t (internalSetDeterministicBodySource X n p)

instance internalSetDeterministicBodyElimination.definable :
    ℒₛₑₜ-function₄[V] (internalSetDeterministicBodyElimination E) := by
  unfold internalSetDeterministicBodyElimination
  exact Language.DefinableFunction₅.comp (F := internalSetGuardedElimination E)
    (.projection 0) (.projection 0) (.projection 1) (.projection 2)
    (Language.DefinableFunction₃.comp (F := internalSetDeterministicBodySource)
      (.projection 0) (.projection 1) (.projection 3))

variable {E}
variable {k : V} {F : V → V}

/-- Native bounded grammar is independent of zdef of F and has
no HF premise on free names, source codes, input maps or semantic carriers. -/
theorem internalSetDeterministicBodyElimination_bounded
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalBoundedFormula X n (internalSetDeterministicBodyElimination E X n t p) :=
  internalSetGuardedElimination_bounded hE (internalSetDeterministicBodySource_bounded hp) ht

/-- OutputHF follows from its bounded grammar and pointwise HF ordinary
names. This is not a sourceHF or a finite production-certificate theorem:
the erased fresh marker X itself may be non-HF. -/
theorem internalSetDeterministicBodyElimination_mem_cumulativeHierarchy_omega
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    internalSetDeterministicBodyElimination E X n t p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetDeterministicBodyElimination_bounded hE ht
    hp).formula.mem_cumulativeHierarchy_omega_of_free_codes hNames

variable [ℒₛₑₜ-function₁[V] F]

/-- The named raw output has the existing full bounded-function semantic
contract. DefF is explicit for the inherited native semantic induction.
Only the selected value belongs to the semantic carrier; neither syntax
codes nor the temporary free-assignment graph are required to belong to it. -/
theorem internalSetDeterministicBodyElimination_eliminates
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p) :
    IsInternalSetBoundedFunctionElimination F X n t p
      (internalSetDeterministicBodyElimination E X n t p) := by
  classical
  have hXY : X ⊆ insert X X := fun _ hi ↦ mem_insert.mpr (.inr hi)
  have hHoleTerm := deterministicBody_hole_term (X := X) (deterministicBody_context_nat hp)
  have hp' := hp.mono_free hXY
  have hBody := internalSetDeterministicBodySource_bounded hp
  have hElim := internalSetGuardedElimination_eliminates hE hBody ht
  refine ⟨internalSetDeterministicBodyElimination_bounded hE ht hp, ?_⟩
  intro M ε v hM hC hε hv
  let a := F (internalSetSubstitutionValues M ε v t)
  have ha : a ∈ M := hE.value_mem M _ hM hC
    (internalSetSubstitutionValues_mem_function ht hε hv)
  let G : V → V := fun i ↦ if i = X then a else ε ‘ i
  have hG : ℒₛₑₜ-function₁[V] G := by
    have hd : ℒₛₑₜ-relation[V] (fun z i : V ↦
        (i = X ∧ z = a) ∨ (i ≠ X ∧ z = ε ‘ i)) := by
      apply Language.Definable.or
      · apply Language.Definable.and
        · zdef
        · exact Language.Definable.substitution
            (f := ![(fun v : Fin 2 → V ↦ v 0), (fun _ ↦ a)]) Language.Definable.eq
            (by
              intro i
              exact Fin.cases (.projection 0)
                (fun j ↦ Fin.cases (.const a) (fun l ↦ Fin.elim0 l) j) i)
      · zdef
    apply hd.of_iff
    intro w
    change w 0 = G (w 1) ↔ _
    by_cases h : w 1 = X <;> simp [G, h]
  let η := classFunctionRestriction G hG (insert X X)
  have hGmem (i : V) (hi : i ∈ insert X X) : G i ∈ M := by
    rcases (show i = X ∨ i ∈ X from by simpa using hi) with rfl | hi
    · simpa only [G, ite_eq_left rfl] using ha
    · have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
      simpa only [G, ite_eq_right hne] using
        range_subset_of_mem_function hε _ (value_mem_range hε hi)
  have hη : η ∈ M ^ insert X X := by
    apply mem_function.intro
    · intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_classFunctionRestriction.mp hz
      exact kpair_mem_iff.mpr ⟨hi, hGmem i hi⟩
    · intro i hi
      exact ⟨G i, kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩,
        fun y hy ↦ (kpair_mem_classFunctionRestriction.mp hy).2⟩
  have hηValue (i : V) (hi : i ∈ insert X X) : η ‘ i = G i :=
    value_eq_of_kpair_mem hη (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)
  have hHole : η ‘ X = a := by
    rw [hηValue X (by simp)]
    simp only [G, ite_eq_left rfl]
  have hAgree : ∀ i ∈ X, η ‘ i = ε ‘ i := by
    intro i hi
    rw [hηValue i (hXY i hi)]
    have hne : i ≠ X := fun he ↦ mem_irrefl X (he ▸ hi)
    exact show (if i = X then a else ε ‘ i) = ε ‘ i from ite_eq_right hne
  change InternalSetEval M X ε v
      (internalSetGuardedElimination E X X n t (internalSetDeterministicBodySource X n p)) ↔ _
  rw [hElim.2 M ε η v hM hC hε hv hHole hAgree, internalSetDeterministicBodySource,
    internalSetEval_boundedInstantiateBody hHoleTerm hp'.formula hη hv,
    internalSetTermValue_fvar, hHole]
  exact (internalSetEval_mono_free hp.formula hXY (hv.prepend ha)
    (fun i hi ↦ (hAgree i hi).symm)).symm

theorem internalSetDeterministicBodyElimination_eval
    (hE : IsInternalSetDeterministicEnumerator k F E) {X n t p M ε v : V}
    (ht : t ∈ internalSetTerms X n ^ k) (hp : IsInternalBoundedFormula X (succ n) p)
    (hM : IsTransitive M) (hC : IsClosedUnderGodelOperations (fun x ↦ x ∈ M))
    (hε : ε ∈ M ^ X) (hv : IsInternalAssignment M n v) :
    InternalSetEval M X ε v (internalSetDeterministicBodyElimination E X n t p) ↔
      InternalSetEval M X ε
        (assignmentPrepend M n (F (internalSetSubstitutionValues M ε v t)) v) p :=
  (internalSetDeterministicBodyElimination_eliminates hE ht hp).2 M ε v hM hC hε hv

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedEliminationDomains -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A raw guarded read from a typed bounded source remains typed in the
same free-name context and its own native binder context. This statement
needs neither a syntax enumerator nor a semantic operation. -/
theorem internalSetGuardedEliminationRead_bounded
    {Y seed p d q l : V}
    (hp : IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p)
    (hd : d ∈ (ω : V)) (hRead : internalSetGuardedEliminationRead q l p d) :
    IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed l) q := by
  rcases hp.cases with h | h | h | h | h | h | h | h
  · obtain ⟨r, z, u, rfl, _hr, _hz, _hu⟩ := h
    simp [internalSetGuardedEliminationRead, internalSetRel] at hRead
  · obtain ⟨r, z, u, rfl, _hr, _hz, _hu⟩ := h
    simp [internalSetGuardedEliminationRead, internalSetNRel] at hRead
  · subst p
    simp [internalSetGuardedEliminationRead, internalSetVerum] at hRead
  · subst p
    simp [internalSetGuardedEliminationRead, internalSetFalsum] at hRead
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    have h : (q = a ∨ q = b) ∧ l = d := by
      simpa [internalSetGuardedEliminationRead, internalSetAnd] using hRead
    rcases h with ⟨rfl | rfl, rfl⟩
    · exact ha
    · exact hb
  · obtain ⟨a, b, rfl, ha, hb⟩ := h
    have h : (q = a ∨ q = b) ∧ l = d := by
      simpa [internalSetGuardedEliminationRead, internalSetOr] using hRead
    rcases h with ⟨rfl | rfl, rfl⟩
    · exact ha
    · exact hb
  · obtain ⟨u, a, rfl, _hu, ha⟩ := h
    have h : q = a ∧ l = succ d := by
      simpa [internalSetGuardedEliminationRead, internalSetMembershipBall,
        internalSetAll, internalSetOr] using hRead
    obtain ⟨rfl, rfl⟩ := h
    rw [internalSetGuardedEliminationContextAt_succ seed hd]
    exact ha
  · obtain ⟨u, a, rfl, _hu, ha⟩ := h
    have h : q = a ∧ l = succ d := by
      simpa [internalSetGuardedEliminationRead, internalSetMembershipBex,
        internalSetExs, internalSetAnd] using hRead
    obtain ⟨rfl, rfl⟩ := h
    rw [internalSetGuardedEliminationContextAt_succ seed hd]
    exact ha

/-- A sparse requested-pair domain is both raw dependency-closed and
typed at each pair's own native binder context. Y and seed are independent
parameters; the actual compiler specializes them to insert s X and its seed. -/
def IsInternalSetGuardedEliminationTypedDependencyDomain (Y seed D : V) : Prop :=
  IsInternalSetGuardedEliminationDependencyDomain D ∧
    ∀ p d, ⟨p, d⟩ₖ ∈ D →
      IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p

instance IsInternalSetGuardedEliminationTypedDependencyDomain.definable :
    ℒₛₑₜ-relation₃[V] IsInternalSetGuardedEliminationTypedDependencyDomain := by
  let : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  unfold IsInternalSetGuardedEliminationTypedDependencyDomain
  apply Language.Definable.and
  · exact Language.DefinablePred.comp
      (P := IsInternalSetGuardedEliminationDependencyDomain) (.projection 2)
  · apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp
    · exact Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
        (Language.DefinableFunction₂.comp (F := kpair) (.projection 1) (.projection 0))
        (.projection 4)
    · exact Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 2)
        (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
          (.projection 3) (.projection 0)) (.projection 1)

/-- Deterministic Separation trims a raw domain to exactly its typed
pairs. No new recursion or choice of certificates is involved. -/
noncomputable def internalSetGuardedEliminationTypedDomain (Y seed D : V) : V :=
  {a ∈ D ; IsInternalBoundedFormula Y
    (internalSetGuardedEliminationContextAt seed (kpair.π₂ a)) (kpair.π₁ a)}

instance internalSetGuardedEliminationTypedDomain.definable :
    ℒₛₑₜ-function₃[V] internalSetGuardedEliminationTypedDomain := by
  let : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  have hR : ℒₛₑₜ-relation₄[V] (fun T Y seed D ↦ ∀ a,
      a ∈ T ↔ a ∈ D ∧ IsInternalBoundedFormula Y
        (internalSetGuardedEliminationContextAt seed (kpair.π₂ a)) (kpair.π₁ a)) :=
    Language.Definable.all
      ((Language.DefinableRel.comp (P := fun x y : V ↦ x ∈
        y) (.projection 0) (.projection 1)).biconditional
        ((Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y) (.projection 0) (.projection 4)).and
          (Language.DefinableRel₃.comp (P := IsInternalBoundedFormula) (.projection 2)
            (Language.DefinableFunction₂.comp (F := internalSetGuardedEliminationContextAt)
              (.projection 3) (Language.DefinableFunction₁.comp (F := kpair.π₂) (.projection 0)))
            (Language.DefinableFunction₁.comp (F := kpair.π₁) (.projection 0)))))
  apply hR.of_iff
  intro w
  simp only [mem_ext_iff, internalSetGuardedEliminationTypedDomain, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetGuardedEliminationTypedDomain_iff
    {Y seed D p d : V} :
    ⟨p, d⟩ₖ ∈ internalSetGuardedEliminationTypedDomain Y seed D ↔
      ⟨p, d⟩ₖ ∈ D ∧
        IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p := by
  simp only [internalSetGuardedEliminationTypedDomain, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetGuardedEliminationTypedDomain_subset (Y seed D : V) :
    internalSetGuardedEliminationTypedDomain Y seed D ⊆ D :=
  sep_subset

/-- Typed read preservation makes the Separation-trimmed domain raw
dependency-closed as well as typed. -/
theorem internalSetGuardedEliminationTypedDomain_isTyped {Y seed D : V}
    (hD : IsInternalSetGuardedEliminationDependencyDomain D) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed
      (internalSetGuardedEliminationTypedDomain Y seed D) := by
  constructor
  · constructor
    · intro a ha
      exact hD.1 a (internalSetGuardedEliminationTypedDomain_subset Y seed D a ha)
    · intro p d hpd q l hRead
      obtain ⟨hpd, hp⟩ := kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mp hpd
      have hd : d ∈ (ω : V) := (kpair_mem_iff.mp (hD.1 _ hpd)).2
      exact kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mpr
        ⟨hD.2 p d hpd q l hRead, internalSetGuardedEliminationRead_bounded hp hd hRead⟩
  · intro p d hpd
    exact (kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mp hpd).2

/-- An actual subset of an actual HF set is HF in ZF. This bound does
not replace HF membership of the domain by pointwise HF membership. -/
theorem internalSetGuardedEliminationTypedDomain_mem_cumulativeHierarchy_omega
    {Y seed D : V} (hD : D ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationTypedDomain Y seed D ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset hD
    (internalSetGuardedEliminationTypedDomain_subset Y seed D)

/-- A typed root has an actual HF typed dependency domain: first take
the prior raw HF domain, then apply the fixed Separation trim. -/
theorem exists_hf_internalSetGuardedEliminationTypedDependencyDomain
    {Y seed p d : V} (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula Y (internalSetGuardedEliminationContextAt seed d) p) :
    ∃ D ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D ∧ ⟨p, d⟩ₖ ∈ D := by
  obtain ⟨D, hD, hRaw, hRoot⟩ := exists_hf_internalSetGuardedEliminationDependencyDomain hpHF hd
  exact ⟨internalSetGuardedEliminationTypedDomain Y seed D,
    internalSetGuardedEliminationTypedDomain_mem_cumulativeHierarchy_omega hD,
    internalSetGuardedEliminationTypedDomain_isTyped hRaw,
    kpair_mem_internalSetGuardedEliminationTypedDomain_iff.mpr ⟨hRoot, hp⟩⟩

theorem internalSetGuardedEliminationTypedDependencyDomain_empty (Y seed : V) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed (∅ : V) := by
  refine ⟨IsInternalSetGuardedEliminationDependencyDomain.empty, ?_⟩
  intro p d hpd
  exact (not_mem_empty hpd).elim

/-- Typed domains for the same names and seed can be combined without
changing the binder contexts or choosing new recursive computations. -/
theorem internalSetGuardedEliminationTypedDependencyDomain_union
    {Y seed D T : V}
    (hD : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed D)
    (hT : IsInternalSetGuardedEliminationTypedDependencyDomain Y seed T) :
    IsInternalSetGuardedEliminationTypedDependencyDomain Y seed (D ∪ T) := by
  refine ⟨hD.1.union hT.1, ?_⟩
  intro p d hpd
  rcases mem_union_iff.mp hpd with hpd | hpd
  · exact hD.2 p d hpd
  · exact hT.2 p d hpd

theorem internalSetGuardedEliminationTypedDomain_idempotent (Y seed D : V) :
    internalSetGuardedEliminationTypedDomain Y seed
      (internalSetGuardedEliminationTypedDomain Y seed D) =
      internalSetGuardedEliminationTypedDomain Y seed D := by
  apply mem_ext_iff.mpr
  intro a
  constructor
  · intro ha
    exact (mem_sep_iff.mp ha).1
  · intro ha
    exact mem_sep_iff.mpr ⟨ha, (mem_sep_iff.mp ha).2⟩

end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedReadBounded -/

namespace FFL.FirstOrder.SetTheory
section

/-- Literal finite-production matrix for the guarded recursive reads.
Arguments q, l, p, d, tag, payload, left, right, body, nextDepth. The actual guarded
body is the third second projection, not the raw quantifier body. -/
def boundedInternalSetGuardedReadCore : Semisentence ℒₛₑₜ 10 :=
  boundedPi1Graph #4 #2 ⋏
    boundedPi2Graph #5 #2 ⋏
    boundedPi1Graph #6 #5 ⋏
    boundedPi2Graph #7 #5 ⋏
    boundedPi2Graph #8 #7 ⋏
    boundedInsertGraph #9 #3 #3 ⋏
    (((boundedNumeralGraph 4 #4 ⋎ boundedNumeralGraph 5 #4) ⋏
        ((Semiformula.rel Language.Set.Rel.eq ![#0, #6] ⋎
          Semiformula.rel Language.Set.Rel.eq ![#0, #7]) ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1, #3])) ⋎
      ((boundedNumeralGraph 6 #4 ⋎ boundedNumeralGraph 7 #4) ⋏
        (Semiformula.rel Language.Set.Rel.eq ![#0, #8] ⋏
          Semiformula.rel Language.Set.Rel.eq ![#1, #9])))

theorem boundedInternalSetGuardedReadCore_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadCore := by
  unfold boundedInternalSetGuardedReadCore
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedInsertGraph_membershipBounded _ _ _) ?_
  exact .or (.and (.or (boundedNumeralGraph_membershipBounded _ _)
    (boundedNumeralGraph_membershipBounded _ _))
      (.and (.or (.rel _ _) (.rel _ _)) (.rel _ _)))
    (.and (.or (boundedNumeralGraph_membershipBounded _ _)
      (boundedNumeralGraph_membershipBounded _ _)) (.and (.rel _ _) (.rel _ _)))

/-- All six actual intermediates are bounded by U. The leading container
is data, not a formula/depth rank or an implicit total history. -/
def boundedInternalSetGuardedReadWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedInternalSetGuardedReadCore.subst ![#6, #7, #8, #9, #5, #4, #3, #2, #1, #0]))))))

theorem boundedInternalSetGuardedReadWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (boundedInternalSetGuardedReadCore_membershipBounded.subst _))))))

/-- Exact existential graph of the raw guarded read. Only its matrix,
not the leading unrestricted existential, is declared bounded. -/
def internalSetGuardedReadCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ boundedInternalSetGuardedReadWitness.subst ![#1, #2, #3, #4, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem val_terms_cons {ξ : Type*} {n j : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (v : Fin j → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    (fun i ↦ ((t :> v) i).val e ε) =
      (t.val e ε :> fun i ↦ (v i).val e ε) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] in
private theorem val_terms_nil {ξ : Type*} {n : ℕ}
    (e : Fin n → V) (ε : ξ → V) :
    (fun i : Fin 0 ↦ ((![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) i).val e ε) = ![] := by
  funext i
  exact Fin.elim0 i

@[simp] theorem eval_boundedInternalSetGuardedReadCore_iff (e : Fin 10 → V) :
    V ⊧/e boundedInternalSetGuardedReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = kpair.π₂ (e 7) ∧ e 9 = succ (e 3) ∧
            internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e boundedInternalSetGuardedReadCore ↔
      e 4 = kpair.π₁ (e 2) ∧ e 5 = kpair.π₂ (e 2) ∧
        e 6 = kpair.π₁ (e 5) ∧ e 7 = kpair.π₂ (e 5) ∧
          e 8 = kpair.π₂ (e 7) ∧ e 9 = succ (e 3) ∧
          (((e 4 = (4 : V) ∨ e 4 = (5 : V)) ∧
            (e 0 = e 6 ∨ e 0 = e 7) ∧ e 1 = e 3) ∨
            ((e 4 = (6 : V) ∨ e 4 = (7 : V)) ∧ e 0 = e 8 ∧ e 1 = e 9)) := by
    simp only [boundedInternalSetGuardedReadCore, LogicalConnective.HomClass.map_and,
      LogicalConnective.HomClass.map_or, LogicalConnective.Prop.and_eq,
      LogicalConnective.Prop.or_eq, Semiformula.eval_rel₂, Semiterm.val_bvar, rel_eq_iff,
      eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff, eval_boundedInsertGraph_iff,
      eval_boundedNumeralGraph_iff, SetTheory.succ]
    simp only [Nat.cast_ofNat]
  rw [hEval]
  constructor <;> rintro ⟨ht, ha, hb, hc, hd, hn, hRead⟩ <;>
    refine ⟨ht, ha, hb, hc, hd, hn, ?_⟩ <;>
    simpa only [internalSetGuardedEliminationRead, ht, ha, hb, hc, hd, hn] using hRead

@[simp] theorem eval_boundedInternalSetGuardedReadWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetGuardedReadWitness ↔
      kpair.π₁ (e 2) ∈ e 4 ∧ kpair.π₂ (e 2) ∈ e 4 ∧
        kpair.π₁ (kpair.π₂ (e 2)) ∈ e 4 ∧
          kpair.π₂ (kpair.π₂ (e 2)) ∈ e 4 ∧
            kpair.π₂ (kpair.π₂ (kpair.π₂ (e 2))) ∈ e 4 ∧
              succ (e 3) ∈ e 4 ∧
                internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetGuardedReadWitness]

theorem boundedInternalSetGuardedReadWitness_sound {q l p k U : V}
    (h : V ⊧/![q, l, p, k, U] boundedInternalSetGuardedReadWitness) :
    internalSetGuardedEliminationRead q l p k :=
  ((eval_boundedInternalSetGuardedReadWitness_iff _).mp h).2.2.2.2.2.2

/-- Enlarging the common container never changes the actual read. -/
theorem boundedInternalSetGuardedReadWitness_mono_support {q l p k U W : V}
    (hUW : U ⊆ W) (h : V ⊧/![q, l, p, k, U] boundedInternalSetGuardedReadWitness) :
    V ⊧/![q, l, p, k, W] boundedInternalSetGuardedReadWitness := by
  obtain ⟨ht, ha, hb, hc, hd, hn, hRead⟩ := (eval_boundedInternalSetGuardedReadWitness_iff _).mp h
  exact (eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hUW _ ht, hUW _ ha, hUW _ hb, hUW _ hc, hUW _ hd, hUW _ hn, hRead⟩

theorem exists_boundedInternalSetGuardedReadWitness {q l p k : V}
    (hRead : internalSetGuardedEliminationRead q l p k) :
    ∃ U, V ⊧/![q, l, p, k, U] boundedInternalSetGuardedReadWitness := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p),
      kpair.π₂ (kpair.π₂ (kpair.π₂ p)), succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 6) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨U, (eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hMem 5, hRead⟩⟩

@[simp] theorem eval_internalSetGuardedReadCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetGuardedReadCertificateGraph ↔
      internalSetGuardedEliminationRead (e 0) (e 1) (e 2) (e 3) := by
  have hEval : V ⊧/e internalSetGuardedReadCertificateGraph ↔
      ∃ U, V ⊧/![e 0, e 1, e 2, e 3, U] boundedInternalSetGuardedReadWitness := by
    simp [internalSetGuardedReadCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_, h⟩ ↦ boundedInternalSetGuardedReadWitness_sound h,
    exists_boundedInternalSetGuardedReadWitness⟩

instance internalSetGuardedReadCertificateGraph.defined :
    ℒₛₑₜ-relation₄[V] internalSetGuardedEliminationRead via
      internalSetGuardedReadCertificateGraph :=
  ⟨eval_internalSetGuardedReadCertificateGraph_iff⟩

theorem eval_internalSetGuardedReadCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetGuardedReadCertificateGraph ↔ V ⊧/e internalSetGuardedEliminationRead.dfn := by
  simp

section HF

/-- HF intermediates need HF of only the raw formula and depth, not of
the read target or any operation seed. No object-level Choice is used. -/
theorem exists_hf_boundedInternalSetGuardedReadWitness {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetGuardedEliminationRead q l p k) :
    ∃ U ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, l, p, k, U] boundedInternalSetGuardedReadWitness := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p),
      kpair.π₂ (kpair.π₂ (kpair.π₂ p)), succ k]
  let U := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hd := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hc
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht, ha, hb, hc, hd, hn, fun i ↦ Fin.elim0 i⟩
  have hU : U ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 6) : a i ∈ U :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨U, hU, (eval_boundedInternalSetGuardedReadWitness_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hMem 5, hRead⟩⟩

theorem internalSetGuardedEliminationRead_iff_hf_bounded_certificate {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetGuardedEliminationRead q l p k ↔
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![q, l, p, k, U] boundedInternalSetGuardedReadWitness :=
  ⟨exists_hf_boundedInternalSetGuardedReadWitness hp hk,
    fun ⟨_, _, h⟩ ↦ boundedInternalSetGuardedReadWitness_sound h⟩

end HF

/-- Six actual projection/successor intermediates, whether or not a
read exists. Arguments p, d, C. This is independent of the enumerator. -/
def boundedInternalSetGuardedReadSupport : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (membershipBex #5 (membershipBex #6 (membershipBex #7
      (boundedPi1Graph #5 #6 ⋏ boundedPi2Graph #4 #6 ⋏
        boundedPi1Graph #3 #4 ⋏ boundedPi2Graph #2 #4 ⋏
          boundedPi2Graph #1 #2 ⋏ boundedInsertGraph #0 #7 #7))))))

theorem boundedInternalSetGuardedReadSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadSupport := by
  unfold boundedInternalSetGuardedReadSupport
  refine .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 ?_)))))
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  refine .and (boundedPi1Graph_membershipBounded _ _) ?_
  refine .and (boundedPi2Graph_membershipBounded _ _) ?_
  exact .and (boundedPi2Graph_membershipBounded _ _)
    (boundedInsertGraph_membershipBounded _ _ _)

/-- Bounded sparse read closure with actual outer and inner rows.
Arguments h, p, d, C. No absent-row default lookup counts as a read. -/
def boundedInternalSetGuardedReadClosed : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetGuardedReadSupport.subst ![#1, #2, #3] ⋏
    membershipBall #3 (membershipBall #4
      (boundedInternalSetGuardedReadWitness.subst ![#1, #0, #3, #4, #5] 🡒
        membershipBex #5
          (boundedPairMemGraph #3 #2 #0 ⋏ boundedDomainMemGraph #1 #0)))

theorem boundedInternalSetGuardedReadClosed_membershipBounded :
    IsMembershipBounded boundedInternalSetGuardedReadClosed :=
  .and (boundedInternalSetGuardedReadSupport_membershipBounded.subst _)
    (.ball #3 (.ball #4 ((boundedInternalSetGuardedReadWitness_membershipBounded.subst _).imp
      (.bex #5 (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (boundedDomainMemGraph_membershipBounded _ _))))))

@[simp] theorem eval_boundedInternalSetGuardedReadSupport_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetGuardedReadSupport ↔
      kpair.π₁ (e 0) ∈ e 2 ∧ kpair.π₂ (e 0) ∈ e 2 ∧
        kpair.π₁ (kpair.π₂ (e 0)) ∈ e 2 ∧
          kpair.π₂ (kpair.π₂ (e 0)) ∈ e 2 ∧
            kpair.π₂ (kpair.π₂ (kpair.π₂ (e 0))) ∈ e 2 ∧ succ (e 1) ∈ e 2 := by
  simp [boundedInternalSetGuardedReadSupport, eval_boundedPi1Graph_iff,
    eval_boundedPi2Graph_iff, eval_boundedInsertGraph_iff, SetTheory.succ]

theorem boundedInternalSetGuardedReadSupport_mono {p k C D : V}
    (hCD : C ⊆ D) (h : V ⊧/![p, k, C] boundedInternalSetGuardedReadSupport) :
    V ⊧/![p, k, D] boundedInternalSetGuardedReadSupport := by
  obtain ⟨ht, ha, hb, hc, hd, hn⟩ := (eval_boundedInternalSetGuardedReadSupport_iff _).mp h
  exact (eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hCD _ ht, hCD _ ha, hCD _ hb, hCD _ hc, hCD _ hd, hCD _ hn⟩

theorem boundedInternalSetGuardedReadSupport_bounds {p k C q l : V}
    (h : V ⊧/![p, k, C] boundedInternalSetGuardedReadSupport) (hk : k ∈ C)
    (hRead : internalSetGuardedEliminationRead q l p k) : q ∈ C ∧ l ∈ C := by
  obtain ⟨_ht, _ha, hb, hc, hd, hn⟩ := (eval_boundedInternalSetGuardedReadSupport_iff _).mp h
  rcases hRead with ⟨_, hq, rfl⟩ | ⟨_, rfl, rfl⟩
  · rcases hq with rfl | rfl
    · exact ⟨hb, hk⟩
    · exact ⟨hc, hk⟩
  · exact ⟨hd, hn⟩

/-- Exact bounded semantics on raw histories. This theorem does not
assume either inner or outer functionhood. -/
theorem eval_boundedInternalSetGuardedReadClosed_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetGuardedReadClosed ↔
      (V ⊧/![e 1, e 2, e 3] boundedInternalSetGuardedReadSupport) ∧
        ∀ q ∈ e 3, ∀ l ∈ e 3, internalSetGuardedEliminationRead q l (e 1) (e 2) →
          ∃ r ∈ e 3, ⟨q, r⟩ₖ ∈ e 0 ∧ l ∈ domain r := by
  rw [boundedInternalSetGuardedReadClosed, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.and_eq]
  have hLeft : V ⊧/e (boundedInternalSetGuardedReadSupport.subst ![#1, #2, #3]) ↔
      V ⊧/![e 1, e 2, e 3] boundedInternalSetGuardedReadSupport := by
    rw [Semiformula.eval_substs]
    have hEnv : Semiterm.val e Empty.elim ∘ (![#1, #2, #3] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) =
        ![e 1, e 2, e 3] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
  rw [hLeft]
  refine and_congr_right fun hSupp ↦ ?_
  obtain ⟨ht, ha, hb, hc, hd, hn⟩ := (eval_boundedInternalSetGuardedReadSupport_iff _).mp hSupp
  dsimp only [Matrix.cons_val] at ht ha hb hc hd hn
  simp [eval_boundedDomainMemGraph_iff, eval_boundedInternalSetGuardedReadWitness_iff,
    ht, ha, hb, hc, hd, hn]

theorem boundedInternalSetGuardedReadClosed_sound {h p k A C : V}
    (hh : h ∈ C ^ A) (hk : k ∈ C)
    (hClosed : V ⊧/![h, p, k, C] boundedInternalSetGuardedReadClosed) :
    ∀ q l, internalSetGuardedEliminationRead q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q) := by
  obtain ⟨hSupport, hRows⟩ := (eval_boundedInternalSetGuardedReadClosed_iff _).mp hClosed
  intro q l hRead
  obtain ⟨hq, hl⟩ := boundedInternalSetGuardedReadSupport_bounds hSupport hk hRead
  obtain ⟨r, _hr, hqr, hlr⟩ := hRows q hq l hl hRead
  have hValue : h ‘ q = r := value_eq_of_kpair_mem hh hqr
  exact ⟨mem_domain_of_kpair_mem hqr, hValue.symm ▸ hlr⟩

/-- If every actual read is present, any adequate support accepts. This
also yields enlargement without claiming that arbitrary raw histories
have monotone total lookup. -/
theorem boundedInternalSetGuardedReadClosed_complete {h p k A C : V}
    (hh : h ∈ C ^ A)
    (hSupport : V ⊧/![p, k, C] boundedInternalSetGuardedReadSupport)
    (hClosed : ∀ q l, internalSetGuardedEliminationRead q l p k →
      q ∈ domain h ∧ l ∈ domain (h ‘ q)) :
    V ⊧/![h, p, k, C] boundedInternalSetGuardedReadClosed := by
  apply (eval_boundedInternalSetGuardedReadClosed_iff _).mpr
  refine ⟨hSupport, ?_⟩
  intro q _hq l _hl hRead
  obtain ⟨hq, hl⟩ := hClosed q l hRead
  have hqA : q ∈ A := domain_eq_of_mem_function hh ▸ hq
  obtain ⟨r, _hrC, hqr⟩ := exists_of_mem_function hh q hqA
  have hRow : ⟨q, h ‘ q⟩ₖ ∈ h := (value_eq_of_kpair_mem hh hqr).symm ▸ hqr
  exact ⟨h ‘ q, range_subset_of_mem_function hh _ (mem_range_of_kpair_mem hRow), hRow, hl⟩

theorem exists_boundedInternalSetGuardedReadSupport (p k : V) :
    ∃ C, V ⊧/![p, k, C] boundedInternalSetGuardedReadSupport := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p),
      kpair.π₂ (kpair.π₂ (kpair.π₂ p)), succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have hMem (i : Fin 6) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, (eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hMem 5⟩⟩

theorem exists_hf_boundedInternalSetGuardedReadSupport {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![p, k, C] boundedInternalSetGuardedReadSupport := by
  let a : Fin 6 → V :=
    ![kpair.π₁ p, kpair.π₂ p, kpair.π₁ (kpair.π₂ p), kpair.π₂ (kpair.π₂ p),
      kpair.π₂ (kpair.π₂ (kpair.π₂ p)), succ k]
  let C := quoteInternalFiniteSet a Finset.univ
  have ht := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hp
  have ha := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hb := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ha
  have hc := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ha
  have hd := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hc
  have hn := isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hk hk
  have hA : ∀ i, a i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨ht, ha, hb, hc, hd, hn, fun i ↦ Fin.elim0 i⟩
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite a Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hA i)
  have hMem (i : Fin 6) : a i ∈ C :=
    mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
  exact ⟨C, hC, (eval_boundedInternalSetGuardedReadSupport_iff _).mpr
    ⟨hMem 0, hMem 1, hMem 2, hMem 3, hMem 4, hMem 5⟩⟩


end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetGuardedEliminationSparse -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A sparse guarded computation stores only requested native depths at
HF formula nodes. Its recurrence is the literal raw compiler step. No
correctness hypothesis on the enumerator occurs in this graph predicate,
and this predicate is not claimed membership-bounded. -/
def IsInternalSetGuardedEliminationSparseGraph
    (E : V → V → V → V → V) (seed h : V) : Prop :=
  IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
    (internalSetGuardedEliminationStepAt E seed) h ∧
    domain h ⊆ cumulativeHierarchy (ω : V) ∧
      ∀ p ∈ domain h, domain (h ‘ p) ⊆ (ω : V)

instance IsInternalSetGuardedEliminationSparseGraph.definable
    (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E] (seed : V) :
    ℒₛₑₜ-predicate[V] (IsInternalSetGuardedEliminationSparseGraph E seed) := by
  let : ℒₛₑₜ-function₃[V] (internalSetGuardedEliminationStepAt E seed) :=
    Language.DefinableFunction₄.comp (F := internalSetGuardedEliminationStepAt E)
      (.const seed) (.projection 0) (.projection 1) (.projection 2)
  unfold IsInternalSetGuardedEliminationSparseGraph
  zdef

variable (E : V → V → V → V → V) [ℒₛₑₜ-function₄[V] E]

private theorem guarded_sparse_reference_definable (seed : V) :
    ℒₛₑₜ-function₂[V] (fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p) :=
  Language.DefinableFunction₃.comp (F := internalSetGuardedEliminationPackedAt E)
    (.const seed) (.projection 1) (.projection 0)

variable {E}

/-- Soundness is entirely a native rank-recursion fact. The seed,
histories, and enumerator need no semantic correctness premise. -/
theorem IsInternalSetGuardedEliminationSparseGraph.value_eq {seed h p d : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E seed h)
    (hp : p ∈ domain h) (hd : d ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ d = internalSetGuardedEliminationPackedAt E seed d p := by
  apply hh.1.value_eq (fun p d ↦ internalSetGuardedEliminationPackedAt E seed d p)
    (guarded_sparse_reference_definable E seed) ?_ ?_ hp hd
  · intro p hp d _hd q l hRead
    exact internalSetGuardedEliminationRead_rank_lt_of_hf (hh.2.1 p hp) hRead
  · intro p hp d hd hAgree
    exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
      (hh.2.1 p hp) (hh.2.2 p hp d hd) hAgree

/-- Genuine outer and inner graph rows determine the exact raw output,
not a totalized lookup at an absent node or depth. -/
theorem IsInternalSetGuardedEliminationSparseGraph.row_pair_eq {seed h p d r y : V}
    (hh : IsInternalSetGuardedEliminationSparseGraph E seed h)
    (hpr : ⟨p, r⟩ₖ ∈ h) (hdy : ⟨d, y⟩ₖ ∈ r) :
    y = internalSetGuardedEliminationPackedAt E seed d p := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.1.mem_function hpr
  have hdy' : ⟨d, y⟩ₖ ∈ h ‘ p := hr.symm ▸ hdy
  exact (value_eq_of_kpair_mem (hh.1.2 p hp).1.mem_function hdy').symm.trans
    (hh.value_eq hp (mem_domain_of_kpair_mem hdy'))

variable (E)

/-- Actual HF sparse extraction needs only an HF dependency-closed pair
domain and HF reference values at its requested rows. This general form
does not assume that arbitrary malformed compiler inputs yield HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraph_of_domain
    (seed : V) {D p d : V} (hD : D ∈ cumulativeHierarchy (ω : V))
    (hDom : IsInternalSetGuardedEliminationDependencyDomain D)
    (hValues : ∀ q l, ⟨q, l⟩ₖ ∈ D →
      internalSetGuardedEliminationPackedAt E seed l q ∈ cumulativeHierarchy (ω : V))
    (hpd : ⟨p, d⟩ₖ ∈ D) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsInternalSetGuardedEliminationSparseGraph E seed h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, internalSetGuardedEliminationPackedAt E seed d p⟩ₖ ∈ r := by
  let G := fun p d : V ↦ internalSetGuardedEliminationPackedAt E seed d p
  have hG := guarded_sparse_reference_definable E seed
  let h := indexedLocalRecursionRestriction G hG D
  have hParts {q l : V} (hql : ⟨q, l⟩ₖ ∈ D) :
      q ∈ cumulativeHierarchy (ω : V) ∧ l ∈ (ω : V) :=
    kpair_mem_iff.mp (hDom.1 _ hql)
  have hGraph : IsIndexedLocalRecursionGraph internalSetGuardedEliminationRead
      (internalSetGuardedEliminationStepAt E seed) h :=
    indexedLocalRecursionRestriction_isGraph _ _ G hG D hDom.2 (by
      intro q l hql H hAgree
      exact internalSetGuardedEliminationPackedAt_eq_of_read_agreement E
        (hParts hql).1 (hParts hql).2 hAgree)
  refine ⟨h, indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD hValues,
    ⟨hGraph, ?_, ?_⟩, indexedLocalRecursionRestriction_pair G hG hpd⟩
  · intro q hq
    have hqD : q ∈ domain D := by
      simpa only [h, indexedLocalRecursionRestriction_domain] using hq
    obtain ⟨l, hql⟩ := mem_domain_iff.mp hqD
    exact (hParts hql).1
  · intro q hq l hl
    have hqD : q ∈ domain D := by
      simpa only [h, indexedLocalRecursionRestriction_domain] using hq
    have hql : ⟨q, l⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
      (indexedLocalRecursionRestriction_row_domain G hG hqD ▸ hl)
    exact (hParts hql).2

variable {E}
variable {k : V} {F : V → V}

/-- Typed HF dependency domains make every requested reference output
HF by native bounded grammar. Definability of the semantic operation F
is not needed. Neither the seed nor the whole name set is required HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraphAt
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, internalSetGuardedEliminationAt E s X n t d p⟩ₖ ∈ r := by
  obtain ⟨D, hD, hTyped, hpd⟩ :=
    exists_hf_internalSetGuardedEliminationTypedDependencyDomain hpHF hd hp
  apply exists_hf_internalSetGuardedEliminationSparseGraph_of_domain E
    (internalSetGuardedEliminationSeed s X n t) hD hTyped.1 ?_ hpd
  intro q l hql
  have hl : l ∈ (ω : V) := (kpair_mem_iff.mp (hTyped.1.1 _ hql)).2
  exact internalSetGuardedElimination_mem_cumulativeHierarchy_omegaAt hE hn ht hl
    (hTyped.2 q l hql) hNames

/-- Exact actual-HF sparse presentation at an arbitrary native depth.
The recurrence certificate is not a literal bounded production checker. -/
theorem internalSetGuardedEliminationAt_eq_iff_hf_sparse_certificate
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t d p : V} (hn : n ∈ (ω : V))
    (ht : t ∈ internalSetTerms X n ^ k) (hd : d ∈ (ω : V))
    (hp : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) d) p)
    (hpHF : p ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetGuardedEliminationAt E s X n t d p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
        ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨d, y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetGuardedEliminationSparseGraphAt hE hn ht hd hp hpHF hNames
  · rintro ⟨h, _hHF, hh, r, hpr, hdy⟩
    exact hh.row_pair_eq hpr hdy

/-- An HF hole name and pointwise HF ordinary names put the source code
in HF. They do not force the whole name set or the full depth table HF. -/
theorem exists_hf_internalSetGuardedEliminationSparseGraph
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hs : s ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) :
    ∃ h ∈ cumulativeHierarchy (ω : V),
      IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨(0 : V), internalSetGuardedElimination E s X n t p⟩ₖ ∈ r := by
  have hpHF : p ∈ cumulativeHierarchy (ω : V) :=
    hp.formula.mem_cumulativeHierarchy_omega_of_free_codes (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hs
      · exact hNames x hx)
  have hp' : IsInternalBoundedFormula (insert s X)
      (internalSetGuardedEliminationContextAt (internalSetGuardedEliminationSeed s X n t) 0) p := by
    simpa only [internalSetGuardedEliminationContextAt_zero, internalSetGuardedEliminationSeed,
      kpair.π₁_kpair, kpair.π₂_kpair] using hp
  exact exists_hf_internalSetGuardedEliminationSparseGraphAt hE
    hp.context_mem_omega ht zero_mem_ω hp' hpHF hNames

theorem internalSetGuardedElimination_eq_iff_hf_sparse_certificate
    (hE : IsInternalSetDeterministicEnumerator k F E)
    {s X n t p : V} (hs : s ∈ cumulativeHierarchy (ω : V))
    (hNames : X ⊆ cumulativeHierarchy (ω : V))
    (hp : IsInternalBoundedFormula (insert s X) n p)
    (ht : t ∈ internalSetTerms X n ^ k) (y : V) :
    y = internalSetGuardedElimination E s X n t p ↔
      ∃ h ∈ cumulativeHierarchy (ω : V),
        IsInternalSetGuardedEliminationSparseGraph E (internalSetGuardedEliminationSeed s X n t) h ∧
        ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨(0 : V), y⟩ₖ ∈ r := by
  constructor
  · rintro rfl
    exact exists_hf_internalSetGuardedEliminationSparseGraph hE hs hNames hp ht
  · rintro ⟨h, _hHF, hh, r, hpr, hdy⟩
    exact hh.row_pair_eq hpr hdy

end
end FFL.FirstOrder.SetTheory
