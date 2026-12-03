module

public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Filter.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.Syntax.Classical.BinderGraphEvaluation

/-!
# Internal Syntactic Operations and Free-Variable Shifts

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetSyntacticOperations -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Identity substitution for native natural-number free names. -/
noncomputable def internalSetFreeIdentityMap : V :=
  {p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ; kpair.π₂ p = internalSetFvar (kpair.π₁ p)}

/-- Free-name shift, distinct from the bound-index term shift. -/
noncomputable def internalSetFreeShiftMap : V :=
  {p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ;
    kpair.π₂ p = internalSetFvar (succ (kpair.π₁ p))}

instance internalSetFreeIdentityMap.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFreeIdentityMap : V) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w ↦ ∀ p,
      p ∈ w ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
        kpair.π₂ p = internalSetFvar (kpair.π₁ p)) := by zdef
  change ℒₛₑₜ-predicate[V] (fun w ↦ w = (internalSetFreeIdentityMap : V))
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetFreeIdentityMap, mem_sep_iff]

instance internalSetFreeShiftMap.definable :
    Language.DefinableFunction₀ ℒₛₑₜ (internalSetFreeShiftMap : V) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w ↦ ∀ p,
      p ∈ w ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
        kpair.π₂ p = internalSetFvar (succ (kpair.π₁ p))) := by zdef
  change ℒₛₑₜ-predicate[V] (fun w ↦ w = (internalSetFreeShiftMap : V))
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetFreeShiftMap, mem_sep_iff]

@[simp] theorem kpair_mem_internalSetFreeIdentityMap {i t : V} :
    ⟨i, t⟩ₖ ∈ (internalSetFreeIdentityMap : V) ↔
      (i ∈ (ω : V) ∧ t ∈ internalSetTerms (ω : V) (0 : V)) ∧ t = internalSetFvar i := by
  simp only [internalSetFreeIdentityMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem kpair_mem_internalSetFreeShiftMap {i t : V} :
    ⟨i, t⟩ₖ ∈ (internalSetFreeShiftMap : V) ↔
      (i ∈ (ω : V) ∧ t ∈ internalSetTerms (ω : V) (0 : V)) ∧ t = internalSetFvar (succ i) := by
  simp only [internalSetFreeShiftMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetFreeIdentityMap_mem_function :
    (internalSetFreeIdentityMap : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  refine ⟨internalSetFvar i, kpair_mem_internalSetFreeIdentityMap.mpr
    ⟨⟨hi, mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)⟩, rfl⟩, ?_⟩
  intro t ht
  exact (kpair_mem_internalSetFreeIdentityMap.mp ht).2

theorem internalSetFreeShiftMap_mem_function :
    (internalSetFreeShiftMap : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  refine ⟨internalSetFvar (succ i), kpair_mem_internalSetFreeShiftMap.mpr
    ⟨⟨hi, mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ω_succ_closed hi⟩)⟩, rfl⟩, ?_⟩
  intro t ht
  exact (kpair_mem_internalSetFreeShiftMap.mp ht).2

theorem internalSetFreeIdentityMap_value {i : V} (hi : i ∈ (ω : V)) :
    (internalSetFreeIdentityMap : V) ‘ i = internalSetFvar i :=
  value_eq_of_kpair_mem internalSetFreeIdentityMap_mem_function
    (kpair_mem_internalSetFreeIdentityMap.mpr
      ⟨⟨hi, mem_internalSetTerms.mpr
        (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hi⟩)⟩, rfl⟩)

theorem internalSetFreeShiftMap_value {i : V} (hi : i ∈ (ω : V)) :
    (internalSetFreeShiftMap : V) ‘ i = internalSetFvar (succ i) :=
  value_eq_of_kpair_mem internalSetFreeShiftMap_mem_function
    (kpair_mem_internalSetFreeShiftMap.mpr
      ⟨⟨hi, mem_internalSetTerms.mpr
        (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, ω_succ_closed hi⟩)⟩, rfl⟩)

/-- The one-entry bound substitution, valid also for arbitrary native t. -/
noncomputable def internalSetBoundSingletonMap (t : V) : V := {⟨(0 : V), t⟩ₖ}

instance internalSetBoundSingletonMap.definable :
    ℒₛₑₜ-function₁[V] internalSetBoundSingletonMap := by
  unfold internalSetBoundSingletonMap
  zdef

@[simp] theorem kpair_mem_internalSetBoundSingletonMap {t i u : V} :
    ⟨i, u⟩ₖ ∈ internalSetBoundSingletonMap t ↔ i = (0 : V) ∧ u = t := by
  simp only [internalSetBoundSingletonMap, mem_singleton_iff, kpair_iff]

theorem internalSetBoundSingletonMap_mem_function {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetBoundSingletonMap t ∈ internalSetTerms (ω : V) (0 : V) ^ (1 : V) := by
  apply mem_function.intro
  · intro p hp
    have he : p = ⟨(0 : V), t⟩ₖ := mem_singleton_iff.mp hp
    subst p
    exact kpair_mem_iff.mpr ⟨by simp [one_def, zero_def], mem_internalSetTerms.mpr ht⟩
  · intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    refine ⟨t, kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl, rfl⟩, ?_⟩
    intro u hu
    exact (kpair_mem_internalSetBoundSingletonMap.mp hu).2

theorem internalSetBoundSingletonMap_value (t : V) :
    (internalSetBoundSingletonMap t) ‘ (0 : V) = t := by
  have : IsFunction (internalSetBoundSingletonMap t) := by
    unfold internalSetBoundSingletonMap
    infer_instance
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl, rfl⟩)


/-- Shift every free natural-number name in an open, zero-bound-context code. -/
noncomputable def internalSetSyntacticShift (p : V) : V :=
  internalSetSubst ω 0 ∅ internalSetFreeShiftMap p

/-- Open the sole bound variable as free name zero, shifting old free names. -/
noncomputable def internalSetSyntacticFree (p : V) : V :=
  internalSetSubst ω 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap p

/-- Substitute a native zero-context term for the sole bound variable. -/
noncomputable def internalSetSyntacticSubst (t p : V) : V :=
  internalSetSubst ω 0 (internalSetBoundSingletonMap t) internalSetFreeIdentityMap p

instance internalSetSyntacticShift.definable :
    ℒₛₑₜ-function₁[V] internalSetSyntacticShift := by
  unfold internalSetSyntacticShift
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

instance internalSetSyntacticFree.definable :
    ℒₛₑₜ-function₁[V] internalSetSyntacticFree := by
  unfold internalSetSyntacticFree
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction.const (internalSetBoundSingletonMap (internalSetFvar (0 : V))))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

instance internalSetSyntacticSubst.definable :
    ℒₛₑₜ-function₂[V] internalSetSyntacticSubst := by
  unfold internalSetSyntacticSubst
  exact Language.DefinableFunction₅.comp (F := internalSetSubst)
    (Language.DefinableFunction.const (ω : V)) (Language.DefinableFunction.const (0 : V))
    (Language.DefinableFunction₁.comp (F := internalSetBoundSingletonMap)
      (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.const (internalSetFreeIdentityMap : V))
    (Language.DefinableFunction.projection 1)

theorem IsInternalSetFormula.syntacticShift {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticShift p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

theorem IsInternalSetFormula.syntacticFree {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticFree p) :=
  hp.subst zero_mem_ω
    (internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩))
    internalSetFreeShiftMap_mem_function

theorem IsInternalSetFormula.syntacticSubst {p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetFormula (ω : V) (0 : V) (internalSetSyntacticSubst t p) :=
  hp.subst zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
    internalSetFreeIdentityMap_mem_function

/-- Exact agreement with external free-variable shift. -/
theorem internalSetSyntacticShift_quoteFormula (φ : Proposition ℒₛₑₜ) :
    internalSetSyntacticShift
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (Rewriting.shift φ) := by
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.shift : SyntacticRew ℒₛₑₜ 0 0) (∅ : V) internalSetFreeShiftMap := by
    refine ⟨ofNat_mem_ω, (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2,
      internalSetFreeShiftMap_mem_function, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      rw [internalSetFreeShiftMap_value (ofNat_mem_ω i), Rew.shift_fvar, quoteSetTerm_fvar]
      rfl
  exact internalSetSubst_quoteFormula _ _ Rew.shift zero_mem_ω hR φ

/-- Exact agreement with opening the sole bound variable. -/
theorem internalSetSyntacticFree_quoteFormula (φ : Semiproposition ℒₛₑₜ 1) :
    internalSetSyntacticFree
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (Rewriting.free φ) := by
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.free : SyntacticRew ℒₛₑₜ 1 0)
      (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap := by
    refine ⟨ofNat_mem_ω, internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩),
      internalSetFreeShiftMap_mem_function, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero, cast_zero_def, internalSetBoundSingletonMap_value,
        Rew.free_bvar_last_zero, quoteSetTerm_fvar]
    · intro i
      rw [internalSetFreeShiftMap_value (ofNat_mem_ω i), Rew.free_fvar, quoteSetTerm_fvar]
      rfl
  exact internalSetSubst_quoteFormula _ _ Rew.free zero_mem_ω hR φ

/-- Exact agreement with external one-bound-variable term substitution. -/
theorem internalSetSyntacticSubst_quoteFormula
    (t : SyntacticTerm ℒₛₑₜ) (φ : Semiproposition ℒₛₑₜ 1) :
    internalSetSyntacticSubst
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (fun i : ℕ ↦ (i : V)) t)
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode (fun i : ℕ ↦ (i : V)) (φ/[t]) := by
  have ht := IsInternalSetTerm.quoteTerm (fun i : ℕ ↦ (i : V)) ofNat_mem_ω t
  have hR : IsInternalSetRewQuotation (ω : V) (ω : V) (0 : V)
      (fun i : ℕ ↦ (i : V)) (fun i : ℕ ↦ (i : V))
      (Rew.subst ![t] : SyntacticRew ℒₛₑₜ 1 0)
      (internalSetBoundSingletonMap
        (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode (fun i : ℕ ↦ (i : V)) t))
      internalSetFreeIdentityMap := by
    refine ⟨ofNat_mem_ω, internalSetBoundSingletonMap_mem_function ht,
      internalSetFreeIdentityMap_mem_function, ?_, ?_⟩
    · intro i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst i
      simp only [Fin.val_zero, cast_zero_def, internalSetBoundSingletonMap_value,
        Rew.subst_bvar, Matrix.cons_val_zero]
    · intro i
      rw [internalSetFreeIdentityMap_value (ofNat_mem_ω i), Rew.subst_fvar, quoteSetTerm_fvar]
  exact internalSetSubst_quoteFormula _ _ (Rew.subst ![t]) zero_mem_ω hR φ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionBasicDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-! Fixed output-first graph formulas for nonrecursive substitution data.
All formulas describe the actual total operations, without native grammar
or functionhood assumptions on their arguments. -/

def internalSetTermValue.dfn : Semisentence ℒₛₑₜ 4 := f“y ε v t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ (
    ((!kpair.π₁.dfn t = z) ∧ y = !value.dfn v (!kpair.π₂.dfn t)) ∨
    ((!kpair.π₁.dfn t ≠ z) ∧ y = !value.dfn ε (!kpair.π₂.dfn t)))”

def internalSetTermSubst.dfn : Semisentence ℒₛₑₜ 4 := f“y b f t.
  !internalSetTermValue.dfn y f b t”

def internalSetFreeIdentityMap.dfn : Semisentence ℒₛₑₜ 1 := f“S.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ S ↔ p ∈ !prod.dfn (!isω) (!internalSetTerms.dfn (!isω) z) ∧
      !kpair.π₂.dfn p = !internalSetFvar.dfn (!kpair.π₁.dfn p)”

def internalSetFreeShiftMap.dfn : Semisentence ℒₛₑₜ 1 := f“S.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ S ↔ p ∈ !prod.dfn (!isω) (!internalSetTerms.dfn (!isω) z) ∧
      !kpair.π₂.dfn p = !internalSetFvar.dfn (!succ.dfn (!kpair.π₁.dfn p))”

def internalSetBoundSingletonMap.dfn : Semisentence ℒₛₑₜ 2 := f“w t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ !singleton.dfn w (!kpair.dfn z t)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetTermValue.defined :
    ℒₛₑₜ-function₃[V] internalSetTermValue via internalSetTermValue.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  have hEval : V ⊧/v internalSetTermValue.dfn ↔
      (kpair.π₁ (v 3) = (0 : V) ∧ v 0 = (v 2) ‘ (kpair.π₂ (v 3))) ∨
      (kpair.π₁ (v 3) ≠ (0 : V) ∧ v 0 = (v 1) ‘ (kpair.π₂ (v 3))) := by
    simp [internalSetTermValue.dfn]
  rw [hEval]
  unfold internalSetTermValue
  dsimp only
  split_ifs <;> simp_all

instance internalSetTermSubst.defined :
    ℒₛₑₜ-function₃[V] internalSetTermSubst via internalSetTermSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetTermSubst.dfn, internalSetTermSubst]⟩

instance internalSetFreeIdentityMap.defined :
    ℒₛₑₜ-function₀[V] (internalSetFreeIdentityMap : V) via internalSetFreeIdentityMap.dfn :=
  ⟨fun v ↦ by
    have hEval : V ⊧/v internalSetFreeIdentityMap.dfn ↔
        ∀ p, p ∈ v 0 ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
          kpair.π₂ p = internalSetFvar (kpair.π₁ p) := by
      simp [internalSetFreeIdentityMap.dfn]
    rw [hEval]
    simp [internalSetFreeIdentityMap, mem_ext_iff]⟩

instance internalSetFreeShiftMap.defined :
    ℒₛₑₜ-function₀[V] (internalSetFreeShiftMap : V) via internalSetFreeShiftMap.dfn :=
  ⟨fun v ↦ by
    have hEval : V ⊧/v internalSetFreeShiftMap.dfn ↔
        ∀ p, p ∈ v 0 ↔ p ∈ (ω : V) ×ˢ internalSetTerms (ω : V) (0 : V) ∧
          kpair.π₂ p = internalSetFvar (succ (kpair.π₁ p)) := by
      simp [internalSetFreeShiftMap.dfn]
    rw [hEval]
    simp [internalSetFreeShiftMap, mem_ext_iff]⟩

instance internalSetBoundSingletonMap.defined :
    ℒₛₑₜ-function₁[V] internalSetBoundSingletonMap via internalSetBoundSingletonMap.dfn :=
  ⟨fun v ↦ by simp [internalSetBoundSingletonMap.dfn, internalSetBoundSingletonMap]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionIdentity -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A typed action fixes only the variables in the tested source grammar.
The free-map domain may be larger than that support, and the target bound
context need not equal the source context. -/
def InternalSetSubstMapsFixOn (X n Y m b f D : V) : Prop :=
  m ∈ (ω : V) ∧ b ∈ internalSetTerms Y m ^ n ∧
    f ∈ internalSetTerms Y m ^ D ∧ X ⊆ D ∧
      (∀ i ∈ n, b ‘ i = internalSetBvar i) ∧ ∀ x ∈ X, f ‘ x = internalSetFvar x

instance InternalSetSubstMapsFixOn.definable :
    Language.Definable ℒₛₑₜ (fun v : Fin 7 → V ↦
      InternalSetSubstMapsFixOn (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold InternalSetSubstMapsFixOn
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef

/-- Identity on the variables read by a term suffices for the raw term
output. This local equality requires no typing of the supplied maps. -/
theorem internalSetTermSubst_eq_self {X n t b f : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, b ‘ i = internalSetBvar i)
    (hf : ∀ x ∈ X, f ‘ x = internalSetFvar x) :
    internalSetTermSubst b f t = t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

theorem InternalSetSubstMapsFixOn.term {X n Y m b f D t : V}
    (h : InternalSetSubstMapsFixOn X n Y m b f D) (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b f t = t :=
  internalSetTermSubst_eq_self ht h.2.2.2.2.1 h.2.2.2.2.2

/-- One binder preserves the identity action, using native zero/successor
index cases. Old free names are unchanged by bound-variable shifting. -/
theorem InternalSetSubstMapsFixOn.q {X n Y m b f D : V}
    (h : InternalSetSubstMapsFixOn X n Y m b f D) (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsFixOn X (succ n) Y (succ m)
      (internalSetBoundLift Y m b) (internalSetShiftMap Y m f) D := by
  obtain ⟨hm,hb,hf,hXD,hBound,hFree⟩ := h
  refine ⟨ω_succ_closed hm,internalSetBoundLift_mem_function hn hm hb,
    internalSetShiftMap_mem_function hf,hXD,?_,?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · exact internalSetBoundLift_zero hn hm hb
    · rw [internalSetBoundLift_succ hn hm hb hj,hBound j hj,internalSetTermShift_bvar]
  · intro x hx
    rw [internalSetShiftMap_value hf (hXD x hx),hFree x hx,internalSetTermShift_fvar]

private instance contextAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance boundAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance freeAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private def mapsFixAt (X Y m b f D n k : V) : Prop :=
  InternalSetSubstMapsFixOn X n Y
    (internalSetSubstContextAt Y m b f k)
    (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) D

private instance mapsFixAt_parameter_definable (X Y m b f D : V) :
    ℒₛₑₜ-relation[V] (mapsFixAt X Y m b f D) := by
  unfold mapsFixAt InternalSetSubstMapsFixOn
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef


/-- Native formula induction propagates the current identity action
through arbitrary binder depth. No external traversal or standardness of
the source contexts, depth or formula code is assumed. -/
theorem internalSetSubstAt_eq_self {X n p Y m b f k D : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hFix : InternalSetSubstMapsFixOn X n Y
      (internalSetSubstContextAt Y m b f k)
      (internalSetSubstBoundAt Y m b f k) (internalSetSubstFreeAt Y m b f k) D) :
    internalSetSubstAt Y m b f k p = p := by
  have hAll : ∀ k ∈ (ω : V), mapsFixAt X Y m b f D n k →
      internalSetSubstAt Y m b f k p = p := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V), mapsFixAt X Y m b f D n k →
        internalSetSubstAt Y m b f k p = p) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn _hr ht hu k hk h
      rw [internalSetSubstAt_rel hk,InternalSetSubstMapsFixOn.term h ht,
        InternalSetSubstMapsFixOn.term h hu]
    · intro n r t u _hn _hr ht hu k hk h
      rw [internalSetSubstAt_nrel hk,InternalSetSubstMapsFixOn.term h ht,
        InternalSetSubstMapsFixOn.term h hu]
    · intro n _hn k hk _h
      exact internalSetSubstAt_verum hk
    · intro n _hn k hk _h
      exact internalSetSubstAt_falsum hk
    · intro n p q _hp _hq ihp ihq k hk h
      rw [internalSetSubstAt_and hk,ihp k hk h,ihq k hk h]
    · intro n p q _hp _hq ihp ihq k hk h
      rw [internalSetSubstAt_or hk,ihp k hk h,ihq k hk h]
    · intro n p hn _hp ih k hk h
      rw [internalSetSubstAt_all hk]
      apply congrArg internalSetAll
      apply ih (succ k) (ω_succ_closed hk)
      dsimp only [mapsFixAt]
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,internalSetSubstFreeAt_succ Y m b f hk]
      exact InternalSetSubstMapsFixOn.q h hn
    · intro n p hn _hp ih k hk h
      rw [internalSetSubstAt_exs hk]
      apply congrArg internalSetExs
      apply ih (succ k) (ω_succ_closed hk)
      dsimp only [mapsFixAt]
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,internalSetSubstFreeAt_succ Y m b f hk]
      exact InternalSetSubstMapsFixOn.q h hn
  exact hAll k hk hFix

theorem internalSetSubst_eq_self {X n p Y m b f D : V}
    (hp : IsInternalSetFormula X n p) (hFix : InternalSetSubstMapsFixOn X n Y m b f D) :
    internalSetSubst Y m b f p = p := by
  apply internalSetSubstAt_eq_self hp zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hFix

/-- A closed native sentence has no source variables to move. The
identity condition is initially vacuous, and native binder lifting supplies
it at every later depth. No quoted-sentence representation is needed. -/
theorem internalSetSyntacticShift_eq_self_of_sentence {p : V} (hp : IsInternalSetSentence p) :
    internalSetSyntacticShift p = p := by
  apply internalSetSubst_eq_self (show IsInternalSetFormula (∅ : V) (0 : V) p from hp)
  refine ⟨zero_mem_ω,?_,internalSetFreeShiftMap_mem_function,empty_subset _,?_,?_⟩
  · simpa only [zero_def] using
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
  · intro i hi
    simp only [zero_def,not_mem_empty] at hi
  · intro x hx
    exact (not_mem_empty hx).elim
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionNegation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneous native substitution commutes with NNF negation at every
native natural binder depth. This is a constructor identity: the maps and
their target context may be arbitrary raw values. Their typedness is
needed separately for output grammar, not for this equality. -/
theorem internalSetSubstAt_neg {X n p Y m b f k : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetNeg p) =
      internalSetNeg (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstAt Y m b f k (internalSetNeg p) =
        internalSetNeg (internalSetSubstAt Y m b f k p) := by
    refine IsInternalSetFormula.induction
      (fun _ p ↦ ∀ k ∈ (ω : V),
        internalSetSubstAt Y m b f k (internalSetNeg p) =
          internalSetNeg (internalSetSubstAt Y m b f k p)) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn _hr _ht _hu k hk
      rw [internalSetNeg_rel,internalSetSubstAt_nrel hk,
        internalSetSubstAt_rel hk,internalSetNeg_rel]
    · intro n r t u _hn _hr _ht _hu k hk
      rw [internalSetNeg_nrel,internalSetSubstAt_rel hk,
        internalSetSubstAt_nrel hk,internalSetNeg_nrel]
    · intro n _hn k hk
      rw [internalSetNeg_verum,internalSetSubstAt_falsum hk,
        internalSetSubstAt_verum hk,internalSetNeg_verum]
    · intro n _hn k hk
      rw [internalSetNeg_falsum,internalSetSubstAt_verum hk,
        internalSetSubstAt_falsum hk,internalSetNeg_falsum]
    · intro n p q _hp _hq ihp ihq k hk
      rw [internalSetNeg_and,internalSetSubstAt_or hk,
        internalSetSubstAt_and hk,internalSetNeg_and,ihp k hk,ihq k hk]
    · intro n p q _hp _hq ihp ihq k hk
      rw [internalSetNeg_or,internalSetSubstAt_and hk,
        internalSetSubstAt_or hk,internalSetNeg_or,ihp k hk,ihq k hk]
    · intro n p _hn _hp ih k hk
      rw [internalSetNeg_all,internalSetSubstAt_exs hk,
        internalSetSubstAt_all hk,internalSetNeg_all,ih (succ k) (ω_succ_closed hk)]
    · intro n p _hn _hp ih k hk
      rw [internalSetNeg_exs,internalSetSubstAt_all hk,
        internalSetSubstAt_exs hk,internalSetNeg_exs,ih (succ k) (ω_succ_closed hk)]
  exact hAll k hk

/-- The initial-depth substitution identity has no typing assumptions on
its supplied maps or their target context. -/
theorem internalSetSubst_neg {X n p Y m b f : V}
    (hp : IsInternalSetFormula X n p) :
    internalSetSubst Y m b f (internalSetNeg p) =
      internalSetNeg (internalSetSubst Y m b f p) :=
  internalSetSubstAt_neg hp zero_mem_ω

/-- Free-name shifting commutes with negation on every grammatical native
input. Usual zero-context output-grammar guards remain separate. -/
theorem internalSetSyntacticShift_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticShift (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticShift p) :=
  internalSetSubst_neg hp

/-- Opening a bound variable commutes with native NNF negation. -/
theorem internalSetSyntacticFree_neg {X n p : V} (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticFree (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticFree p) :=
  internalSetSubst_neg hp

/-- The substituted term may be an arbitrary raw value for this syntax
identity. Its typing is required separately by existential proof rules. -/
theorem internalSetSyntacticSubst_neg (t : V) {X n p : V}
    (hp : IsInternalSetFormula X n p) :
    internalSetSyntacticSubst t (internalSetNeg p) =
      internalSetNeg (internalSetSyntacticSubst t p) :=
  internalSetSubst_neg hp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionOpening -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Apply a raw term action pointwise on the actual domain of a native
map. Replacement supplies the map without any external enumeration. -/
noncomputable def internalSetTermSubstMap (b f g : V) : V :=
  classFunctionRestriction (fun i ↦ internalSetTermSubst b f (g ‘ i))
    (by zdef) (domain g)

instance internalSetTermSubstMap.definable :
    ℒₛₑₜ-function₃[V] internalSetTermSubstMap := by
  have hd : ℒₛₑₜ-relation₄[V] (fun u b f g ↦ ∀ p,
      p ∈ u ↔ ∃ i ∈ domain g, p = ⟨i, internalSetTermSubst b f (g ‘ i)⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro e
  simp only [mem_ext_iff,internalSetTermSubstMap,mem_classFunctionRestriction]
  rfl

theorem mem_internalSetTermSubstMap {b f g p : V} :
    p ∈ internalSetTermSubstMap b f g ↔
      ∃ i ∈ domain g, p = ⟨i, internalSetTermSubst b f (g ‘ i)⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_internalSetTermSubstMap {b f g i t : V} :
    ⟨i,t⟩ₖ ∈ internalSetTermSubstMap b f g ↔
      i ∈ domain g ∧ t = internalSetTermSubst b f (g ‘ i) :=
  kpair_mem_classFunctionRestriction

instance internalSetTermSubstMap.isFunction (b f g : V) :
    IsFunction (internalSetTermSubstMap b f g) := classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetTermSubstMap_domain (b f g : V) :
    domain (internalSetTermSubstMap b f g) = domain g := domain_classFunctionRestriction _ _ _

theorem internalSetTermSubstMap_value {b f g i : V} (hi : i ∈ domain g) :
    (internalSetTermSubstMap b f g) ‘ i = internalSetTermSubst b f (g ‘ i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetTermSubstMap.mpr ⟨hi,rfl⟩)

theorem internalSetTermSubstMap_mem_function {X n Y m b f g D : V}
    (hg : g ∈ internalSetTerms X n ^ D)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    internalSetTermSubstMap b f g ∈ internalSetTerms Y m ^ D := by
  have hDom := domain_eq_of_mem_function hg
  have hTerm (i : V) (hi : i ∈ D) :
      IsInternalSetTerm Y m (internalSetTermSubst b f (g ‘ i)) :=
    (mem_internalSetTerms.mp (range_subset_of_mem_function hg _
      (value_mem_range hg hi))).subst hb hf
  apply mem_function.intro
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_internalSetTermSubstMap.mp hp
    exact kpair_mem_iff.mpr ⟨hDom ▸ hi,mem_internalSetTerms.mpr (hTerm i (hDom ▸ hi))⟩
  · intro i hi
    refine ⟨internalSetTermSubst b f (g ‘ i),
      kpair_mem_internalSetTermSubstMap.mpr ⟨hDom.symm ▸ hi,rfl⟩,?_⟩
    intro t ht
    exact (kpair_mem_internalSetTermSubstMap.mp ht).2

/-- Shift free names in a zero-context term. This is deliberately
different from internalSetTermShift, which shifts bound indices. -/
noncomputable def internalSetTermFreeShift (t : V) : V :=
  internalSetTermSubst ∅ internalSetFreeShiftMap t

instance internalSetTermFreeShift.definable :
    ℒₛₑₜ-function₁[V] internalSetTermFreeShift := by
  unfold internalSetTermFreeShift
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubst)
    (Language.DefinableFunction.const (∅ : V))
    (Language.DefinableFunction.const (internalSetFreeShiftMap : V))
    (Language.DefinableFunction.projection 0)

theorem internalSetTermFreeShift_fvar {i : V} (hi : i ∈ (ω : V)) :
    internalSetTermFreeShift (internalSetFvar i) = internalSetFvar (succ i) := by
  rw [internalSetTermFreeShift,internalSetTermSubst_fvar,internalSetFreeShiftMap_value hi]

theorem IsInternalSetTerm.termFreeShift {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    IsInternalSetTerm (ω : V) (0 : V) (internalSetTermFreeShift t) := by
  exact ht.subst (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    internalSetFreeShiftMap_mem_function

private theorem termSubst_open_shift {t : V}
    (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetTermSubst (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeShiftMap (internalSetTermShift t) = internalSetTermFreeShift t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨i,_hi,rfl⟩
  · simp only [zero_def,not_mem_empty] at hi
  · simp only [internalSetTermShift_fvar,internalSetTermSubst_fvar,internalSetTermFreeShift]

/-- Lift a zero-target-context bound action through a binder, and then
open its new bound variable as fresh free name zero. -/
noncomputable def internalSetOpenedBoundMap (b : V) : V :=
  internalSetTermSubstMap (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap (internalSetBoundLift (ω : V) 0 b)

/-- The matching free action after opening a substituted binder. -/
noncomputable def internalSetOpenedFreeMap (f : V) : V :=
  internalSetTermSubstMap (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    internalSetFreeShiftMap (internalSetShiftMap (ω : V) 0 f)

instance internalSetOpenedBoundMap.definable :
    ℒₛₑₜ-function₁[V] internalSetOpenedBoundMap := by
  unfold internalSetOpenedBoundMap
  zdef

instance internalSetOpenedFreeMap.definable :
    ℒₛₑₜ-function₁[V] internalSetOpenedFreeMap := by
  unfold internalSetOpenedFreeMap
  zdef

private theorem fresh_bound_map_mem_function :
    internalSetBoundSingletonMap (internalSetFvar (0 : V)) ∈
      internalSetTerms (ω : V) (0 : V) ^ (1 : V) :=
  internalSetBoundSingletonMap_mem_function
    (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩)

private theorem succ_zero_eq_one : succ (0 : V) = (1 : V) := by
  simp [one_def, zero_def, succ]

theorem internalSetOpenedBoundMap_mem_function {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    internalSetOpenedBoundMap b ∈ internalSetTerms (ω : V) (0 : V) ^ succ n := by
  apply internalSetTermSubstMap_mem_function
    (internalSetBoundLift_mem_function hn zero_mem_ω hb)
  · simpa only [succ_zero_eq_one] using (fresh_bound_map_mem_function (V := V))
  · exact internalSetFreeShiftMap_mem_function

theorem internalSetOpenedFreeMap_mem_function {D f : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) :
    internalSetOpenedFreeMap f ∈ internalSetTerms (ω : V) (0 : V) ^ D := by
  apply internalSetTermSubstMap_mem_function (internalSetShiftMap_mem_function hf)
  · simpa only [succ_zero_eq_one] using (fresh_bound_map_mem_function (V := V))
  · exact internalSetFreeShiftMap_mem_function

theorem internalSetOpenedBoundMap_zero {n b : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) :
    (internalSetOpenedBoundMap b) ‘ (0 : V) = internalSetFvar (0 : V) := by
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hZero : (0 : V) ∈ succ n := by
    have := IsOrdinal.nat hn
    have hh : (∅ : V) ∈ succ n :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨n,mem_succ_self n⟩
    simpa only [zero_def] using hh
  rw [internalSetOpenedBoundMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hLift).symm ▸ hZero),
    internalSetBoundLift_zero hn zero_mem_ω hb,internalSetTermSubst_bvar,
    internalSetBoundSingletonMap_value]

theorem internalSetOpenedBoundMap_succ {n b i : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n) (hi : i ∈ n) :
    (internalSetOpenedBoundMap b) ‘ (succ i) = internalSetTermFreeShift (b ‘ i) := by
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hSucc : succ i ∈ succ n := by
    have hOrdN := IsOrdinal.nat hn
    have hOrdI := hOrdN.of_mem hi
    have hSub : succ i ⊆ n := fun x hx ↦
      (mem_succ_iff.mp hx).elim (fun h ↦ h ▸ hi) (fun h ↦ hOrdN.transitive _ hi _ h)
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hSub)
  rw [internalSetOpenedBoundMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hLift).symm ▸ hSucc),
    internalSetBoundLift_succ hn zero_mem_ω hb hi]
  exact termSubst_open_shift (mem_internalSetTerms.mp
    (range_subset_of_mem_function hb _ (value_mem_range hb hi)))

theorem internalSetOpenedFreeMap_value {D f x : V}
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ D) (hx : x ∈ D) :
    (internalSetOpenedFreeMap f) ‘ x = internalSetTermFreeShift (f ‘ x) := by
  have hShift := internalSetShiftMap_mem_function hf
  rw [internalSetOpenedFreeMap,internalSetTermSubstMap_value
    ((domain_eq_of_mem_function hShift).symm ▸ hx),internalSetShiftMap_value hf hx]
  exact termSubst_open_shift (mem_internalSetTerms.mp
    (range_subset_of_mem_function hf _ (value_mem_range hf hx)))

/-- The fresh-variable body of a substituted quantifier is exactly the
simultaneous substitution by the opened maps. All contexts and syntax
are native, including internally nonstandard contexts and formulas. -/
theorem internalSetSyntacticFree_substBody {n p b f : V}
    (hp : IsInternalSetFormula (ω : V) (succ n) p)
    (hb : b ∈ internalSetTerms (ω : V) (0 : V) ^ n)
    (hf : f ∈ internalSetTerms (ω : V) (0 : V) ^ (ω : V)) :
    internalSetSyntacticFree (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
      internalSetSubst (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) p := by
  have hn : n ∈ (ω : V) :=
    IsOrdinal.ω.transitive (succ n) hp.context_mem_omega n (mem_succ_self n)
  have hLift := internalSetBoundLift_mem_function hn zero_mem_ω hb
  have hShift := internalSetShiftMap_mem_function hf
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (succ n) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 b) (internalSetShiftMap (ω : V) 0 f) ω
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω
      0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) ω := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,fresh_bound_map_mem_function,
      internalSetFreeShiftMap_mem_function,internalSetOpenedBoundMap_mem_function hn hb,
      internalSetOpenedFreeMap_mem_function hf,subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · simpa only [succ_zero_eq_one] using hLift
    · simpa only [succ_zero_eq_one] using hShift
    · intro i hi
      exact (internalSetTermSubstMap_value
        ((domain_eq_of_mem_function hLift).symm ▸ hi)).symm
    · intro x hx
      exact (internalSetTermSubstMap_value
        ((domain_eq_of_mem_function hShift).symm ▸ hx)).symm
  change internalSetSubstAt (ω : V) 0
      (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap 0
      (internalSetSubstAt (ω : V) 0 b f (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetOpenedBoundMap b) (internalSetOpenedFreeMap f) 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  have h1 : ((1 : ℕ) : V) = succ (0 : V) := by simp [one_def, zero_def, succ]
  rw [h1, internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω]
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero, succ_zero_eq_one]
  exact hCompose

/-- Raw constructor equalities identify the free-name term action used
when shifting actual equality-premise proofs. -/
theorem internalSetSyntacticShift_rel (r t u : V) :
    internalSetSyntacticShift (internalSetRel r t u) =
      internalSetRel r (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  unfold internalSetSyntacticShift internalSetSubst internalSetTermFreeShift
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
    (internalSetSubstAt_rel (Y := (ω : V)) (m := (0 : V)) (b := (∅ : V))
      (f := (internalSetFreeShiftMap : V)) (k := (0 : V)) (r := r) (t := t) (u := u) zero_mem_ω)

theorem internalSetSyntacticShift_nrel (r t u : V) :
    internalSetSyntacticShift (internalSetNRel r t u) =
      internalSetNRel r (internalSetTermFreeShift t) (internalSetTermFreeShift u) := by
  unfold internalSetSyntacticShift internalSetSubst internalSetTermFreeShift
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
    (internalSetSubstAt_nrel (Y := (ω : V)) (m := (0 : V)) (b := (∅ : V))
      (f := (internalSetFreeShiftMap : V)) (k := (0 : V)) (r := r) (t := t) (u := u) zero_mem_ω)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntacticComposition -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Opening the body of a shifted quantifier returns exactly the
checker's native fresh-variable body. The source may have arbitrary
native free natural-number names and a nonstandard formula tree. -/
theorem internalSetSyntacticSubst_shiftBody_eq_free {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    internalSetSyntacticSubst (internalSetFvar (0 : V))
        (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) =
      internalSetSyntacticFree p := by
  have hEmpty : (∅ : V) ∈ internalSetTerms (ω : V) (0 : V) ^ (0 : V) := by
    simpa only [zero_def] using
      (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
  have hFvar : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) :=
    isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω,zero_mem_ω⟩
  have hBound := internalSetBoundSingletonMap_mem_function hFvar
  have hCompose : InternalSetSubstMapsComposeOn
      (ω : V) (1 : V) (ω : V) (1 : V)
      (internalSetBoundLift (ω : V) 0 ∅) (internalSetShiftMap (ω : V) 0 internalSetFreeShiftMap) ω
      (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
        internalSetFreeIdentityMap ω
      0 (internalSetBoundSingletonMap (internalSetFvar (0 : V))) internalSetFreeShiftMap ω := by
    refine ⟨ofNat_mem_ω 1,zero_mem_ω,zero_mem_ω,?_,?_,hBound,
      internalSetFreeIdentityMap_mem_function,hBound,internalSetFreeShiftMap_mem_function,
      subset_refl _,subset_refl _,subset_refl _,?_,?_⟩
    · rw [← succ_zero_eq_one]
      exact internalSetBoundLift_mem_function zero_mem_ω zero_mem_ω hEmpty
    · rw [← succ_zero_eq_one]
      exact internalSetShiftMap_mem_function internalSetFreeShiftMap_mem_function
    · intro i hi
      have hiZero : i = (0 : V) := by simpa only [one_def,mem_singleton_iff] using hi
      subst i
      rw [internalSetBoundLift_zero zero_mem_ω zero_mem_ω hEmpty,internalSetTermSubst_bvar]
    · intro x hx
      simp only [internalSetShiftMap_value internalSetFreeShiftMap_mem_function hx,
        internalSetFreeShiftMap_value hx,internalSetTermShift_fvar,internalSetTermSubst_fvar,
        internalSetFreeIdentityMap_value (ω_succ_closed hx)]
  change internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeIdentityMap 0
      (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) =
    internalSetSubstAt (ω : V) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
      internalSetFreeShiftMap 0 p
  apply internalSetSubstAt_comp (D₁ := (ω : V)) (D₂ := (ω : V)) (D₃ := (ω : V))
    hp (ofNat_mem_ω 1) zero_mem_ω zero_mem_ω
  have h1 : ((1 : ℕ) : V) = succ (0 : V) := by simp [one_def, zero_def, succ]
  rw [h1, internalSetSubstContextAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstBoundAt_succ _ _ _ _ zero_mem_ω,
    internalSetSubstFreeAt_succ _ _ _ _ zero_mem_ω]
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero, succ_zero_eq_one]
  exact hCompose

/-- The body is the actual depth-one substitution, not a simplification
of free-name movement under the quantifier. No grammar guard is needed. -/
theorem internalSetSyntacticShift_all (p : V) :
    internalSetSyntacticShift (internalSetAll p) =
      internalSetAll (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) := by
  exact internalSetSubstAt_all zero_mem_ω

theorem internalSetSyntacticShift_exs (p : V) :
    internalSetSyntacticShift (internalSetExs p) =
      internalSetExs (internalSetSubstAt (ω : V) 0 ∅ internalSetFreeShiftMap (1 : V) p) := by
  exact internalSetSubstAt_exs zero_mem_ω
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntacticSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Drop the first entry of a native omega-indexed assignment. -/
noncomputable def internalSetOmegaTail (A ε : V) : V :=
  {p ∈ (ω : V) ×ˢ A ; kpair.π₂ p = ε ‘ (succ (kpair.π₁ p))}

instance internalSetOmegaTail.definable : ℒₛₑₜ-function₂[V] internalSetOmegaTail := by
  have hd : ℒₛₑₜ-relation₃[V] (fun t A ε ↦ ∀ p,
      p ∈ t ↔ p ∈ (ω : V) ×ˢ A ∧ kpair.π₂ p = ε ‘ (succ (kpair.π₁ p))) := by
    zdef
  apply hd.of_iff
  intro v
  simp only [mem_ext_iff, internalSetOmegaTail, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetOmegaTail {A ε i y : V} :
    ⟨i, y⟩ₖ ∈ internalSetOmegaTail A ε ↔ i ∈ (ω : V) ∧ y ∈ A ∧ y = ε ‘ (succ i) := by
  simp only [internalSetOmegaTail, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]

theorem internalSetOmegaTail_mem_function {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetOmegaTail A ε ∈ A ^ (ω : V) := by
  apply mem_function.intro sep_subset
  intro i hi
  have hy : ε ‘ (succ i) ∈ A :=
    range_subset_of_mem_function hε _ (value_mem_range hε (ω_succ_closed hi))
  refine ⟨ε ‘ (succ i), kpair_mem_internalSetOmegaTail.mpr ⟨hi, hy, rfl⟩, ?_⟩
  intro y hy
  exact (kpair_mem_internalSetOmegaTail.mp hy).2.2

theorem internalSetOmegaTail_value {A ε i : V} (hε : ε ∈ A ^ (ω : V)) (hi : i ∈ (ω : V)) :
    (internalSetOmegaTail A ε) ‘ i = ε ‘ (succ i) :=
  value_eq_of_kpair_mem (internalSetOmegaTail_mem_function hε)
    (kpair_mem_internalSetOmegaTail.mpr ⟨hi,
      range_subset_of_mem_function hε _ (value_mem_range hε (ω_succ_closed hi)), rfl⟩)

/-- Reuse the canonical de Bruijn prepend graph, restricted to omega.
Unlike a finite prepend existence theorem, this is one definable native
operation on entire omega-indexed assignments. -/
noncomputable def internalSetOmegaPrepend (A a ε : V) : V :=
  (assignmentPrepend A (ω : V) a ε) ↾ (ω : V)

instance internalSetOmegaPrepend.definable : ℒₛₑₜ-function₃[V] internalSetOmegaPrepend := by
  unfold internalSetOmegaPrepend
  exact Language.DefinableFunction₂.comp (F := restrict)
    (Language.DefinableFunction₄.comp (F := assignmentPrepend)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const (ω : V))
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const (ω : V))

@[simp] theorem kpair_mem_internalSetOmegaPrepend {A a ε i y : V} :
    ⟨i, y⟩ₖ ∈ internalSetOmegaPrepend A a ε ↔
      (i ∈ (ω : V) ∧ y ∈ A) ∧
        ((i = (0 : V) ∧ y = a) ∨ ∃ j ∈ (ω : V), i = succ j ∧ y = ε ‘ j) := by
  rw [internalSetOmegaPrepend, kpair_mem_restrict_iff, pair_mem_assignmentPrepend]
  constructor
  · rintro ⟨⟨⟨_, hy⟩, h⟩, hi⟩
    exact ⟨⟨hi, hy⟩, h⟩
  · rintro ⟨⟨hi, hy⟩, h⟩
    exact ⟨⟨⟨mem_succ_iff.mpr (Or.inr hi), hy⟩, h⟩, hi⟩

theorem internalSetOmegaPrepend_mem_function {A a ε : V}
    (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) : internalSetOmegaPrepend A a ε ∈ A ^ (ω : V) := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨hPre, i, hi, y, rfl⟩ := mem_restrict_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hi, (pair_mem_assignmentPrepend.mp hPre).1.2⟩
  · intro i hi
    rcases mem_ω_eq_zero_or_eq_succ hi with rfl | ⟨j, hj, rfl⟩
    · refine ⟨a, kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨zero_mem_ω, ha⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_internalSetOmegaPrepend.mp hy).2 with ⟨_, he⟩ | ⟨j, _, he, _⟩
      · exact he
      · have hBad := mem_succ_self j
        rw [← he, zero_def] at hBad
        exact (not_mem_empty hBad).elim
    · have hy : ε ‘ j ∈ A := range_subset_of_mem_function hε _ (value_mem_range hε hj)
      refine ⟨ε ‘ j, kpair_mem_internalSetOmegaPrepend.mpr
        ⟨⟨ω_succ_closed hj, hy⟩, Or.inr ⟨j, hj, rfl, rfl⟩⟩, ?_⟩
      intro y hy
      rcases (kpair_mem_internalSetOmegaPrepend.mp hy).2 with ⟨he, _⟩ | ⟨k, _, he, hy⟩
      · exact (not_mem_empty (by simpa only [he, zero_def] using mem_succ_self j)).elim
      · simpa only [succ_inj.mp he] using hy

theorem internalSetOmegaPrepend_zero {A a ε : V} (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) :
    (internalSetOmegaPrepend A a ε) ‘ (0 : V) = a :=
  value_eq_of_kpair_mem (internalSetOmegaPrepend_mem_function hε ha)
    (kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨zero_mem_ω, ha⟩, Or.inl ⟨rfl, rfl⟩⟩)

theorem internalSetOmegaPrepend_succ {A a ε i : V}
    (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) (hi : i ∈ (ω : V)) :
    (internalSetOmegaPrepend A a ε) ‘ (succ i) = ε ‘ i :=
  value_eq_of_kpair_mem (internalSetOmegaPrepend_mem_function hε ha)
    (kpair_mem_internalSetOmegaPrepend.mpr ⟨⟨ω_succ_closed hi,
      range_subset_of_mem_function hε _ (value_mem_range hε hi)⟩,
      Or.inr ⟨i, hi, rfl, rfl⟩⟩)

private theorem syntactic_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D) (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  have := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _ hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

theorem internalSetOmegaTail_prepend {A a ε : V} (hε : ε ∈ A ^ (ω : V)) (ha : a ∈ A) :
    internalSetOmegaTail A (internalSetOmegaPrepend A a ε) = ε := by
  apply syntactic_function_ext (internalSetOmegaTail_mem_function
    (internalSetOmegaPrepend_mem_function hε ha)) hε
  intro i hi
  rw [internalSetOmegaTail_value (internalSetOmegaPrepend_mem_function hε ha) hi,
    internalSetOmegaPrepend_succ hε ha hi]

theorem internalSetOmegaPrepend_tail {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetOmegaPrepend A (ε ‘ (0 : V)) (internalSetOmegaTail A ε) = ε := by
  have hZero : ε ‘ (0 : V) ∈ A := range_subset_of_mem_function hε _ (value_mem_range hε zero_mem_ω)
  apply syntactic_function_ext (internalSetOmegaPrepend_mem_function
    (internalSetOmegaTail_mem_function hε) hZero) hε
  intro i hi
  rcases mem_ω_eq_zero_or_eq_succ hi with rfl | ⟨j, hj, rfl⟩
  · exact internalSetOmegaPrepend_zero (internalSetOmegaTail_mem_function hε) hZero
  · rw [internalSetOmegaPrepend_succ (internalSetOmegaTail_mem_function hε) hZero hj,
      internalSetOmegaTail_value hε hj]

theorem internalSetSubstitutionValues_empty (A ε v : V) :
    internalSetSubstitutionValues A ε v ∅ = ∅ := by
  ext p
  simp [internalSetSubstitutionValues]

theorem internalSetSubstitutionValues_freeIdentity {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetSubstitutionValues A ε ∅ internalSetFreeIdentityMap = ε := by
  have hf := internalSetFreeIdentityMap_mem_function (V := V)
  apply syntactic_function_ext
    (internalSetSubstitutionValues_mem_function hf hε (IsInternalAssignment.empty A)) hε
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε (IsInternalAssignment.empty A) hi,
    internalSetFreeIdentityMap_value hi, internalSetTermValue_fvar]

theorem internalSetSubstitutionValues_freeShift {A ε : V} (hε : ε ∈ A ^ (ω : V)) :
    internalSetSubstitutionValues A ε ∅ internalSetFreeShiftMap = internalSetOmegaTail A ε := by
  have hf := internalSetFreeShiftMap_mem_function (V := V)
  apply syntactic_function_ext
    (internalSetSubstitutionValues_mem_function hf hε (IsInternalAssignment.empty A))
    (internalSetOmegaTail_mem_function hε)
  intro i hi
  rw [internalSetSubstitutionValues_value hf hε (IsInternalAssignment.empty A) hi,
    internalSetFreeShiftMap_value hi, internalSetTermValue_fvar, internalSetOmegaTail_value hε hi]

theorem internalSetSubstitutionValues_boundSingleton {A ε t : V}
    (hε : ε ∈ A ^ (ω : V)) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    internalSetSubstitutionValues A ε ∅ (internalSetBoundSingletonMap t) =
      assignmentPrepend A (0 : V) (internalSetTermValue ε ∅ t) ∅ := by
  have hb := internalSetBoundSingletonMap_mem_function ht
  have hv := IsInternalAssignment.empty A
  have ha := ht.value_mem hε hv
  apply syntactic_function_ext
    (internalSetSubstitutionValues_mem_function hb hε hv) (hv.prepend ha).2
  intro i hi
  have he : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
  subst i
  rw [internalSetSubstitutionValues_value hb hε hv (by simp),
    internalSetBoundSingletonMap_value, assignmentPrepend_zero hv ha]


theorem internalSetEval_syntacticShift {A ε p : V}
    (hε : ε ∈ A ^ (ω : V)) (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticShift p) ↔
      InternalSetEval A ω (internalSetOmegaTail A ε) ∅ p := by
  unfold internalSetSyntacticShift
  rw [internalSetEval_subst hp zero_mem_ω
      (IsInternalAssignment.empty (internalSetTerms ω (0 : V))).2
      internalSetFreeShiftMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeShift hε, internalSetSubstitutionValues_empty]

theorem internalSetEval_syntacticFree {A ε p : V}
    (hε : ε ∈ A ^ (ω : V)) (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticFree p) ↔
      InternalSetEval A ω (internalSetOmegaTail A ε)
        (assignmentPrepend A (0 : V) (ε ‘ (0 : V)) ∅) p := by
  have ht : IsInternalSetTerm (ω : V) (0 : V) (internalSetFvar (0 : V)) := by simp
  unfold internalSetSyntacticFree
  rw [internalSetEval_subst hp zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
      internalSetFreeShiftMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeShift hε,
    internalSetSubstitutionValues_boundSingleton hε ht, internalSetTermValue_fvar]

theorem internalSetEval_syntacticSubst {A ε t p : V}
    (hε : ε ∈ A ^ (ω : V)) (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    InternalSetEval A ω ε ∅ (internalSetSyntacticSubst t p) ↔
      InternalSetEval A ω ε (assignmentPrepend A (0 : V) (internalSetTermValue ε ∅ t) ∅) p := by
  unfold internalSetSyntacticSubst
  rw [internalSetEval_subst hp zero_mem_ω (internalSetBoundSingletonMap_mem_function ht)
      internalSetFreeIdentityMap_mem_function hε (IsInternalAssignment.empty A),
    internalSetSubstitutionValues_freeIdentity hε,
    internalSetSubstitutionValues_boundSingleton hε ht]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalAssignmentDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-- Name a finite tuple graph whose entries are closed set constructions.
The carrier is itself formula-named; no constants or numeric syntax
encodings are introduced. Recursion is only on this fixed finite tuple. -/
def quoteInternalAssignment.dfn (carrier : Semisentence ℒₛₑₜ 1) :
    {n : ℕ} → (Fin n → SetCodeExpr) → Semisentence ℒₛₑₜ 1
  | 0, _ => isEmpty
  | n + 1, e => f“v.
      v = !assignmentPrepend.dfn (!carrier) (!((SetCodeExpr.nat n).name))
        (!((e 0).name)) (!(quoteInternalAssignment.dfn carrier (fun i : Fin n ↦ e i.succ)))”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- One fixed formula names the actual native finite assignment graph,
uniformly in every model in which the carrier formula names A. -/
instance quoteInternalAssignment.defined (A : V) (carrier : Semisentence ℒₛₑₜ 1)
    [ℒₛₑₜ-function₀[V] A via carrier] {n : ℕ} (e : Fin n → SetCodeExpr) :
    ℒₛₑₜ-function₀[V] (quoteInternalAssignment A (fun i ↦ (e i).value))
      via quoteInternalAssignment.dfn carrier e := by
  induction n with
  | zero =>
    exact ⟨fun v ↦ by simp [quoteInternalAssignment.dfn, isEmpty_iff_eq_empty]⟩
  | succ n ih =>
    refine ⟨fun v ↦ ?_⟩
    have := ih (fun i : Fin n ↦ e i.succ)
    simp [quoteInternalAssignment.dfn, quoteInternalAssignment]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionStateDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-- Guarded packed-state graph. Repacking the projections of s is
intentional: it matches the existing unpacked native state operation even
when s is not a well-formed tuple. -/
def IsInternalSetSubstStateValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  k ∈ !isω ∧
    !internalSetSubstStateBlueprint.resultDef y k
      (!kpair.dfn (!kpair.π₁.dfn s)
        (!kpair.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn s))
          (!kpair.dfn (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn s)))
            (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn s))))))”

def IsInternalSetSubstBoundPackedAtValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  ∃ v, !IsInternalSetSubstStateValue.dfn v s k ∧
    y = !kpair.π₁.dfn (!kpair.π₂.dfn v)”

def IsInternalSetSubstFreePackedAtValue.dfn : Semisentence ℒₛₑₜ 3 := f“y s k.
  ∃ v, !IsInternalSetSubstStateValue.dfn v s k ∧
    y = !kpair.π₂.dfn (!kpair.π₂.dfn v)”

def IsInternalSetSubstTermPackedAtValue.dfn : Semisentence ℒₛₑₜ 4 := f“y s k t.
  ∃ b f, !IsInternalSetSubstBoundPackedAtValue.dfn b s k ∧
    !IsInternalSetSubstFreePackedAtValue.dfn f s k ∧ !internalSetTermSubst.dfn y b f t”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsInternalSetSubstStateValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstState (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

def IsInternalSetSubstBoundPackedAtValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstBoundPackedAt s k

def IsInternalSetSubstFreePackedAtValue (y s k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstFreePackedAt s k

def IsInternalSetSubstTermPackedAtValue (y s k t : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstTermPackedAt s k t

instance IsInternalSetSubstStateValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstStateValue via IsInternalSetSubstStateValue.dfn :=
  ⟨fun v ↦ by
    have : ℒₛₑₜ-relation₃[V]
        (fun y k q ↦ y = internalSetSubstStateConstruction.result ![q] k)
        via internalSetSubstStateBlueprint.resultDef :=
      ⟨fun w ↦ by
        simpa [Matrix.fun_eq_vec_one] using
          internalSetSubstStateConstruction.result_defined.iff w⟩
    simp [IsInternalSetSubstStateValue.dfn, IsInternalSetSubstStateValue,
      internalSetSubstState]⟩

instance IsInternalSetSubstBoundPackedAtValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstBoundPackedAtValue
      via IsInternalSetSubstBoundPackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstBoundPackedAtValue.dfn, IsInternalSetSubstStateValue,
      IsInternalSetSubstBoundPackedAtValue, internalSetSubstBoundPackedAt,
      internalSetSubstBoundAt, and_assoc]⟩

instance IsInternalSetSubstFreePackedAtValue.defined :
    ℒₛₑₜ-relation₃[V] IsInternalSetSubstFreePackedAtValue
      via IsInternalSetSubstFreePackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstFreePackedAtValue.dfn, IsInternalSetSubstStateValue,
      IsInternalSetSubstFreePackedAtValue, internalSetSubstFreePackedAt,
      internalSetSubstFreeAt, and_assoc]⟩

instance IsInternalSetSubstTermPackedAtValue.defined :
    ℒₛₑₜ-relation₄[V] IsInternalSetSubstTermPackedAtValue
      via IsInternalSetSubstTermPackedAtValue.dfn :=
  ⟨fun v ↦ by
    simp [IsInternalSetSubstTermPackedAtValue.dfn, IsInternalSetSubstBoundPackedAtValue,
      IsInternalSetSubstFreePackedAtValue, IsInternalSetSubstTermPackedAtValue,
      internalSetSubstTermPackedAt, and_assoc]⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTermSetBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Check the complete native term set directly. Every output element
must be a term, and each permitted variable must occur. For a nonnatural
bound context the first condition forces the output to be empty. -/
def boundedInternalSetTermsGraph (T X m : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall T (boundedInternalSetTermGraph (Rew.bShift X) (Rew.bShift m) #0) ⋏
    (boundedNaturalGraph m 🡒
      (membershipBall m (membershipBex (Rew.bShift T) (boundedTaggedKPairGraph 0 #0 #1)) ⋏
        membershipBall X (membershipBex (Rew.bShift T) (boundedTaggedKPairGraph 1 #0 #1))))

theorem boundedInternalSetTermsGraph_membershipBounded (T X m : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetTermsGraph T X m) :=
  .and (.ball T (boundedInternalSetTermGraph_membershipBounded _ _ _))
    ((boundedNaturalGraph_membershipBounded m).imp
      (.and (.ball m (.bex _ (boundedTaggedKPairGraph_membershipBounded _ _ _)))
        (.ball X (.bex _ (boundedTaggedKPairGraph_membershipBounded _ _ _)))))

/-- Output-first bounded graph, with argument order T,X,n. No support
or finite-name-set premise is imposed. -/
def boundedInternalSetTerms : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetTermsGraph #0 #1 #2

theorem boundedInternalSetTerms_membershipBounded : IsMembershipBounded boundedInternalSetTerms :=
  boundedInternalSetTermsGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetTermsGraph_iff (T X m : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetTermsGraph T X m) ↔
      T.val e ε = internalSetTerms (X.val e ε) (m.val e ε) := by
  have hEval : Semiformula.Eval e ε (boundedInternalSetTermsGraph T X m) ↔
      (∀ t ∈ T.val e ε, IsInternalSetTerm (X.val e ε) (m.val e ε) t) ∧
        (m.val e ε ∈ (ω : V) →
          (∀ i ∈ m.val e ε, ∃ t ∈ T.val e ε, t = internalSetBvar i) ∧
          (∀ x ∈ X.val e ε, ∃ t ∈ T.val e ε, t = internalSetFvar x)) := by
    simp [boundedInternalSetTermsGraph,eval_boundedInternalSetTermGraph_iff,
      eval_boundedNaturalGraph_iff,eval_boundedTaggedKPairGraph_iff,internalSetBvar,internalSetFvar]
  rw [hEval]
  constructor
  · rintro ⟨hAll,hCover⟩
    apply mem_ext_iff.mpr
    intro t
    constructor
    · intro ht
      exact mem_internalSetTerms.mpr (hAll t ht)
    · intro ht
      have hTerm := mem_internalSetTerms.mp ht
      rcases hTerm.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
      · obtain ⟨u,hu,heq⟩ := (hCover hTerm.1).1 i hi
        exact heq ▸ hu
      · obtain ⟨u,hu,heq⟩ := (hCover hTerm.1).2 x hx
        exact heq ▸ hu
  · intro hT
    rw [hT]
    refine ⟨fun t ht ↦ mem_internalSetTerms.mp ht,?_⟩
    intro hm
    constructor
    · intro i hi
      exact ⟨internalSetBvar i,
        mem_internalSetTerms.mpr (isInternalSetTerm_bvar_iff.mpr ⟨hm, hi⟩), rfl⟩
    · intro x hx
      exact ⟨internalSetFvar x,
        mem_internalSetTerms.mpr (isInternalSetTerm_fvar_iff.mpr ⟨hm, hx⟩), rfl⟩

@[simp] theorem eval_boundedInternalSetTerms_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerms ↔ e 0 = internalSetTerms (e 1) (e 2) :=
  eval_boundedInternalSetTermsGraph_iff #0 #1 #2 e Empty.elim

instance boundedInternalSetTerms.defined :
    ℒₛₑₜ-function₂[V] internalSetTerms via boundedInternalSetTerms :=
  ⟨eval_boundedInternalSetTerms_iff⟩

theorem eval_boundedInternalSetTerms_iff_original (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetTerms ↔ V ⊧/e internalSetTerms.dfn := by
  simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTermValueBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- Literal bounded checking matrix for the unchanged total term-value
operation. The final two arguments are its raw projections, not grammar
certificates or external numeral codes. Arguments: y,ε,v,t,a,b. -/
def boundedInternalSetTermValueWitness : Semisentence ℒₛₑₜ 6 :=
  boundedPi1Graph #4 #3 ⋏ (boundedPi2Graph #5 #3 ⋏
    ((boundedNumeralGraph 0 #4 ⋏ boundedValueGraph #0 #2 #5) ⋎
      (∼(boundedNumeralGraph 0 #4) ⋏ boundedValueGraph #0 #1 #5)))

theorem boundedInternalSetTermValueWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermValueWitness :=
  .and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _)
        (boundedValueGraph_membershipBounded _ _ _))
        (.and (boundedNumeralGraph_membershipBounded _ _).neg
          (boundedValueGraph_membershipBounded _ _ _))))

/-- Two existential intermediate sets; only the matrix is declared
membership-bounded. No support, functionhood, or HF premise is needed. -/
def internalSetTermValueCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ boundedInternalSetTermValueWitness.subst ![#2,#3,#4,#5,#1,#0]

/-- Term substitution is the same total operation with its two maps in
the opposite argument order. Arguments: y,b,f,t,a,c. -/
def boundedInternalSetTermSubstWitness : Semisentence ℒₛₑₜ 6 :=
  boundedInternalSetTermValueWitness.subst ![#0,#2,#1,#3,#4,#5]

theorem boundedInternalSetTermSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetTermSubstWitness :=
  boundedInternalSetTermValueWitness_membershipBounded.subst _

def internalSetTermSubstCertificateGraph : Semisentence ℒₛₑₜ 4 :=
  internalSetTermValueCertificateGraph.subst ![#0,#2,#1,#3]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[simp] theorem eval_boundedInternalSetTermValueWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTermValueWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        e 0 = internalSetTermValue (e 1) (e 2) (e 3) := by
  classical
  have hEval : V ⊧/e boundedInternalSetTermValueWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        ((e 4 = (0 : V) ∧ e 0 = (e 2) ‘ (e 5)) ∨
          (e 4 ≠ (0 : V) ∧ e 0 = (e 1) ‘ (e 5))) := by
    simp [boundedInternalSetTermValueWitness,eval_boundedPi1Graph_iff,
      eval_boundedPi2Graph_iff,eval_boundedNumeralGraph_iff,eval_boundedValueGraph_iff]
  rw [hEval]
  unfold internalSetTermValue
  split_ifs <;> simp_all

@[simp] theorem eval_boundedInternalSetTermSubstWitness_iff (e : Fin 6 → V) :
    V ⊧/e boundedInternalSetTermSubstWitness ↔
      e 4 = kpair.π₁ (e 3) ∧ e 5 = kpair.π₂ (e 3) ∧
        e 0 = internalSetTermSubst (e 1) (e 2) (e 3) := by
  simp [boundedInternalSetTermSubstWitness,internalSetTermSubst]

@[simp] theorem eval_internalSetTermValueCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetTermValueCertificateGraph ↔
      e 0 = internalSetTermValue (e 1) (e 2) (e 3) := by
  simp [internalSetTermValueCertificateGraph]

@[simp] theorem eval_internalSetTermSubstCertificateGraph_iff (e : Fin 4 → V) :
    V ⊧/e internalSetTermSubstCertificateGraph ↔
      e 0 = internalSetTermSubst (e 1) (e 2) (e 3) := by
  simp [internalSetTermSubstCertificateGraph,internalSetTermSubst]

instance internalSetTermValueCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetTermValue via internalSetTermValueCertificateGraph :=
  ⟨eval_internalSetTermValueCertificateGraph_iff⟩

instance internalSetTermSubstCertificateGraph.defined :
    ℒₛₑₜ-function₃[V] internalSetTermSubst via internalSetTermSubstCertificateGraph :=
  ⟨eval_internalSetTermSubstCertificateGraph_iff⟩

theorem eval_internalSetTermValueCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetTermValueCertificateGraph ↔ V ⊧/e internalSetTermValue.dfn := by
  simp

theorem eval_internalSetTermSubstCertificateGraph_iff_original (e : Fin 4 → V) :
    V ⊧/e internalSetTermSubstCertificateGraph ↔ V ⊧/e internalSetTermSubst.dfn := by
  simp


/-- Raw lookup stays in the same rank stage even when its index is
arbitrary or its history is malformed/nonfunctional. -/
theorem IsOrdinal.internalSetTermValue_mem_cumulativeHierarchy {κ ε v : V}
    (hκ : IsOrdinal κ) (hε : ε ∈ cumulativeHierarchy κ)
    (hv : v ∈ cumulativeHierarchy κ) (t : V) :
    internalSetTermValue ε v t ∈ cumulativeHierarchy κ := by
  classical
  unfold internalSetTermValue
  split_ifs
  · exact hκ.value_mem_cumulativeHierarchy hv _
  · exact hκ.value_mem_cumulativeHierarchy hε _

theorem IsOrdinal.internalSetTermSubst_mem_cumulativeHierarchy {κ b f : V}
    (hκ : IsOrdinal κ) (hb : b ∈ cumulativeHierarchy κ)
    (hf : f ∈ cumulativeHierarchy κ) (t : V) :
    internalSetTermSubst b f t ∈ cumulativeHierarchy κ :=
  hκ.internalSetTermValue_mem_cumulativeHierarchy hf hb t

/-- Only the raw term must be HF for these two intermediate witnesses to
be HF. The two maps and the output may still be arbitrary native sets. -/
theorem exists_hf_boundedInternalSetTermValueWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (ε v : V) :
    ∃ a ∈ cumulativeHierarchy (ω : V), ∃ b ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermValue ε v t,ε,v,t,a,b] boundedInternalSetTermValueWitness :=
  ⟨kpair.π₁ t,IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht,
    kpair.π₂ t,IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht,
    (eval_boundedInternalSetTermValueWitness_iff _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem exists_hf_boundedInternalSetTermSubstWitness {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (b f : V) :
    ∃ a ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetTermSubst b f t,b,f,t,a,c] boundedInternalSetTermSubstWitness :=
  ⟨kpair.π₁ t,IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy ht,
    kpair.π₂ t,IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht,
    (eval_boundedInternalSetTermSubstWitness_iff _).mpr ⟨rfl,rfl,rfl⟩⟩

theorem internalSetTermValue_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y ε v : V) :
    y = internalSetTermValue ε v t ↔
      ∃ a ∈ cumulativeHierarchy (ω : V), ∃ b ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,ε,v,t,a,b] boundedInternalSetTermValueWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermValueWitness ht ε v
  · rintro ⟨a,_ha,b,_hb,h⟩
    exact ((eval_boundedInternalSetTermValueWitness_iff _).mp h).2.2

theorem internalSetTermSubst_eq_iff_hf_bounded_certificate {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) (y b f : V) :
    y = internalSetTermSubst b f t ↔
      ∃ a ∈ cumulativeHierarchy (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
        V ⊧/![y,b,f,t,a,c] boundedInternalSetTermSubstWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetTermSubstWitness ht b f
  · rintro ⟨a,_ha,c,_hc,h⟩
    exact ((eval_boundedInternalSetTermSubstWitness_iff _).mp h).2.2
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSequentQuantifiers -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shift every formula in a native sequent. The graph is formed by
Replacement on the supplied set, not an external collection of codes. -/
noncomputable def internalSetShiftSequent (Γ : V) : V :=
  image (classFunctionRestriction internalSetSyntacticShift
    internalSetSyntacticShift.definable Γ) Γ

@[simp] theorem mem_internalSetShiftSequent {Γ q : V} :
    q ∈ internalSetShiftSequent Γ ↔ ∃ p ∈ Γ, q = internalSetSyntacticShift p := by
  simp [internalSetShiftSequent, mem_image_iff]

instance internalSetShiftSequent.definable : ℒₛₑₜ-function₁[V] internalSetShiftSequent := by
  have hd : ℒₛₑₜ-relation[V] (fun Δ Γ ↦ ∀ q,
      q ∈ Δ ↔ ∃ p ∈ Γ, q = internalSetSyntacticShift p) := by zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, mem_internalSetShiftSequent]
  rfl

theorem IsInternalSetSequent.shift {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    IsInternalSetSequent (internalSetShiftSequent Γ) := by
  let g := classFunctionRestriction internalSetSyntacticShift
    internalSetSyntacticShift.definable Γ
  have hg := IsFunction.mem_function g
  have hDom : domain g = Γ := domain_classFunctionRestriction _ _ _
  refine ⟨hΓ.1.image_of_mem_function hg (by rw [hDom]), ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
  exact (hΓ.2 p hp).syntacticShift

theorem internalSetSequentEval_shift {A ε Γ : V}
    (hε : ε ∈ A ^ (ω : V)) (hΓ : IsInternalSetSequent Γ) :
    InternalSetSequentEval A ε (internalSetShiftSequent Γ) ↔
      InternalSetSequentEval A (internalSetOmegaTail A ε) Γ := by
  constructor
  · rintro ⟨q, hq, ht⟩
    obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
    exact ⟨p, hp, (internalSetEval_syntacticShift hε (hΓ.2 p hp)).mp ht⟩
  · rintro ⟨p, hp, ht⟩
    exact ⟨internalSetSyntacticShift p,
      mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩,
      (internalSetEval_syntacticShift hε (hΓ.2 p hp)).mpr ht⟩

theorem InternalSetSequentValid.shift {A Γ : V}
    (hΓ : IsInternalSetSequent Γ) (h : InternalSetSequentValid A Γ) :
    InternalSetSequentValid A (internalSetShiftSequent Γ) := by
  intro ε hε
  exact (internalSetSequentEval_shift hε hΓ).mpr
    (h _ (internalSetOmegaTail_mem_function hε))

/-- Soundness of the eigenvariable rule. Prepending an arbitrary value
to the free assignment implements the fresh variable used in the premise. -/
theorem InternalSetSequentValid.all_rule {A Γ p : V}
    (hΓ : IsInternalSetSequent Γ)
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (hpΓ : internalSetAll p ∈ Γ)
    (hP : InternalSetSequentValid A
      (insert (internalSetSyntacticFree p) (internalSetShiftSequent Γ))) :
    InternalSetSequentValid A Γ := by
  classical
  intro ε hε
  by_cases htΓ : InternalSetSequentEval A ε Γ
  · exact htΓ
  · refine ⟨internalSetAll p, hpΓ, ?_⟩
    apply (internalSetEval_all (IsInternalAssignment.empty A) hp).mpr
    intro a ha
    let η := internalSetOmegaPrepend A a ε
    have hη : η ∈ A ^ (ω : V) := internalSetOmegaPrepend_mem_function hε ha
    have hTail : internalSetOmegaTail A η = ε := internalSetOmegaTail_prepend hε ha
    have hZero : η ‘ (0 : V) = a := internalSetOmegaPrepend_zero hε ha
    have hPrem := internalSetSequentEval_insert.mp (hP η hη)
    have hNotShift : ¬ InternalSetSequentEval A η (internalSetShiftSequent Γ) := by
      rw [internalSetSequentEval_shift hη hΓ, hTail]
      exact htΓ
    have hFree := hPrem.resolve_right hNotShift
    have hBody := (internalSetEval_syntacticFree hη hp).mp hFree
    simpa only [hTail, hZero] using hBody

theorem InternalSetSequentValid.exs_rule {A Γ p t : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p)
    (ht : IsInternalSetTerm (ω : V) (0 : V) t)
    (hpΓ : internalSetExs p ∈ Γ)
    (hP : InternalSetSequentValid A (insert (internalSetSyntacticSubst t p) Γ)) :
    InternalSetSequentValid A Γ := by
  intro ε hε
  rcases internalSetSequentEval_insert.mp (hP ε hε) with hSub | hΓ
  · refine ⟨internalSetExs p, hpΓ, ?_⟩
    apply (internalSetEval_exs (IsInternalAssignment.empty A) hp).mpr
    exact ⟨internalSetTermValue ε (∅ : V) t,
      ht.value_mem hε (IsInternalAssignment.empty A),
      (internalSetEval_syntacticSubst hε ht hp).mp hSub⟩
  · exact hΓ
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionDefinitions -/

namespace FFL.FirstOrder.SetTheory
section
/-! Fixed graph formulas for native simultaneous substitution. Only the
internally natural binder depths used by substitution are named in its
ordinal-recursive state. The step returns the entire omega-indexed table,
so the subsequent rank-recursive operation has a total fixed graph. -/

/-- The exact raw projection/tag step, restricted to native natural depths.
The clauses include malformed payloads and the actual empty-set default;
this is not merely a graph on well-formed syntax. -/
def IsInternalSetSubstStepAtValue.dfn : Semisentence ℒₛₑₜ 5 := f“y s p h k.
  k ∈ !isω ∧ ∃ t a z0 z1 z2 z3 z4 z5 z6 z7,
    !kpair.π₁.dfn t p ∧ !kpair.π₂.dfn a p ∧
    !((SetCodeExpr.nat 0).name) z0 ∧ !((SetCodeExpr.nat 1).name) z1 ∧
    !((SetCodeExpr.nat 2).name) z2 ∧ !((SetCodeExpr.nat 3).name) z3 ∧
    !((SetCodeExpr.nat 4).name) z4 ∧ !((SetCodeExpr.nat 5).name) z5 ∧
    !((SetCodeExpr.nat 6).name) z6 ∧ !((SetCodeExpr.nat 7).name) z7 ∧ (
      (t = z0 ∧ ∃ v w,
        !IsInternalSetSubstTermPackedAtValue.dfn v s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a))) ∧
        !IsInternalSetSubstTermPackedAtValue.dfn w s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a)))) ∧
        !internalSetRel.dfn y (!kpair.π₁.dfn (!kpair.π₂.dfn a)) v w) ∨
      (t = z1 ∧ ∃ v w,
        !IsInternalSetSubstTermPackedAtValue.dfn v s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a))) ∧
        !IsInternalSetSubstTermPackedAtValue.dfn w s k
          (!kpair.π₁.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn (!kpair.π₂.dfn a)))) ∧
        !internalSetNRel.dfn y (!kpair.π₁.dfn (!kpair.π₂.dfn a)) v w) ∨
      (t = z2 ∧ !internalSetVerum.dfn y) ∨
      (t = z3 ∧ !internalSetFalsum.dfn y) ∨
      (t = z4 ∧ !internalSetAnd.dfn y
        (!value.dfn (!value.dfn h (!kpair.π₁.dfn a)) k)
        (!value.dfn (!value.dfn h (!kpair.π₂.dfn a)) k)) ∨
      (t = z5 ∧ !internalSetOr.dfn y
        (!value.dfn (!value.dfn h (!kpair.π₁.dfn a)) k)
        (!value.dfn (!value.dfn h (!kpair.π₂.dfn a)) k)) ∨
      (t = z6 ∧ !internalSetAll.dfn y (!value.dfn (!value.dfn h a) (!succ.dfn k))) ∨
      (t = z7 ∧ !internalSetExs.dfn y (!value.dfn (!value.dfn h a) (!succ.dfn k))) ∨
      (t ≠ z0 ∧ t ≠ z1 ∧ t ≠ z2 ∧ t ≠ z3 ∧
        t ≠ z4 ∧ t ≠ z5 ∧ t ≠ z6 ∧ t ≠ z7 ∧ !isEmpty y))”

/-- The step table is total: it records exactly one output at each
internal natural depth, and does not inspect any off-domain state value. -/
def internalSetSubstStep.dfn : Semisentence ℒₛₑₜ 4 := f“z s p h.
  ∀ a, a ∈ z ↔ ∃ k y, k ∈ !isω ∧ !kpair.dfn a k y ∧
    !IsInternalSetSubstStepAtValue.dfn y s p h k”

/-- Rank-recursion graph for the total native substitution table. -/
def internalSetSubstTable.dfn : Semisentence ℒₛₑₜ 3 :=
  rankRecursion.parameterDfn internalSetSubstStep.dfn

def internalSetSubstPackedAt.dfn : Semisentence ℒₛₑₜ 4 := f“y s k p.
  !value.dfn y (!internalSetSubstTable.dfn s p) k”

def internalSetSubstAt.dfn : Semisentence ℒₛₑₜ 7 := f“y Y m b f k p.
  !internalSetSubstPackedAt.dfn y (!kpair.dfn Y (!kpair.dfn m (!kpair.dfn b f))) k p”

def internalSetSubst.dfn : Semisentence ℒₛₑₜ 6 := f“y Y m b f p.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    !internalSetSubstPackedAt.dfn y (!kpair.dfn Y (!kpair.dfn m (!kpair.dfn b f))) z p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsInternalSetSubstStepAtValue (y s p h k : V) : Prop :=
  k ∈ (ω : V) ∧ y = internalSetSubstStepAt s p h k

instance IsInternalSetSubstStepAtValue.defined :
    Defined (L := ℒₛₑₜ)
      (fun v : Fin 5 → V ↦ IsInternalSetSubstStepAtValue (v 0) (v 1) (v 2) (v 3) (v 4))
      IsInternalSetSubstStepAtValue.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  let t := kpair.π₁ (v 2)
  let a := kpair.π₂ (v 2)
  have hEval : V ⊧/v IsInternalSetSubstStepAtValue.dfn ↔
      v 4 ∈ (ω : V) ∧ (
        (t = (0 : V) ∧ v 4 ∈ (ω : V) ∧ v 0 = internalSetRel (kpair.π₁ (kpair.π₂ a))
          (internalSetSubstTermPackedAt (v 1) (v 4) (kpair.π₁ (kpair.π₂ (kpair.π₂ a))))
          (internalSetSubstTermPackedAt (v 1) (v 4)
            (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a)))))) ∨
        (t = (1 : V) ∧ v 4 ∈ (ω : V) ∧ v 0 = internalSetNRel (kpair.π₁ (kpair.π₂ a))
          (internalSetSubstTermPackedAt (v 1) (v 4) (kpair.π₁ (kpair.π₂ (kpair.π₂ a))))
          (internalSetSubstTermPackedAt (v 1) (v 4)
            (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ a)))))) ∨
        (t = (2 : V) ∧ v 0 = internalSetVerum) ∨
        (t = (3 : V) ∧ v 0 = internalSetFalsum) ∨
        (t = (4 : V) ∧ v 0 = internalSetAnd (((v 3) ‘ (kpair.π₁ a)) ‘ (v 4))
          (((v 3) ‘ (kpair.π₂ a)) ‘ (v 4))) ∨
        (t = (5 : V) ∧ v 0 = internalSetOr (((v 3) ‘ (kpair.π₁ a)) ‘ (v 4))
          (((v 3) ‘ (kpair.π₂ a)) ‘ (v 4))) ∨
        (t = (6 : V) ∧ v 0 = internalSetAll (((v 3) ‘ a) ‘ (succ (v 4)))) ∨
        (t = (7 : V) ∧ v 0 = internalSetExs (((v 3) ‘ a) ‘ (succ (v 4)))) ∨
        (t ≠ (0 : V) ∧ t ≠ (1 : V) ∧ t ≠ (2 : V) ∧ t ≠ (3 : V) ∧
          t ≠ (4 : V) ∧ t ≠ (5 : V) ∧ t ≠ (6 : V) ∧ t ≠ (7 : V) ∧ v 0 = (∅ : V))) := by
    simp [IsInternalSetSubstStepAtValue.dfn, IsInternalSetSubstTermPackedAtValue, t, a]
  rw [hEval]
  unfold IsInternalSetSubstStepAtValue
  by_cases hk : v 4 ∈ (ω : V)
  · simp only [hk, true_and]
    unfold internalSetSubstStepAt
    dsimp only [t, a]
    split_ifs <;> simp_all
  · simp [hk]

instance internalSetSubstStep.defined :
    ℒₛₑₜ-function₃[V] internalSetSubstStep via internalSetSubstStep.dfn := by
  refine ⟨fun v ↦ ?_⟩
  have hNest (a k y : V) :
      Semiformula.Eval (y :> k :> a :> v) Empty.elim
          (IsInternalSetSubstStepAtValue.dfn.nestFormulae
            ![“#0 = #1”, “#0 = #5”, “#0 = #6”, “#0 = #7”, “#0 = #2”]) ↔
        IsInternalSetSubstStepAtValue y (v 1) (v 2) (v 3) k := by
    rw [Semiformula.eval_nestFormulae_of_eq ![y, v 1, v 2, v 3, k]
      (by simp [Fin.forall_fin_succ])]
    simp
  simp [internalSetSubstStep.dfn, hNest, IsInternalSetSubstStepAtValue]
  simp only [mem_ext_iff, internalSetSubstStep, mem_classFunctionRestriction]
  simp [and_comm]

instance internalSetSubstTable.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstTable via internalSetSubstTable.dfn := by
  unfold internalSetSubstTable internalSetSubstTable.dfn
  infer_instance

instance internalSetSubstPackedAt.defined :
    ℒₛₑₜ-function₃[V] internalSetSubstPackedAt via internalSetSubstPackedAt.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstPackedAt.dfn, internalSetSubstPackedAt]⟩

instance internalSetSubstAt.defined :
    DefinedFunction (L := ℒₛₑₜ)
      (fun v : Fin 6 → V ↦ internalSetSubstAt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
      internalSetSubstAt.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstAt.dfn, internalSetSubstAt]⟩

instance internalSetSubst.defined :
    ℒₛₑₜ-function₅[V] internalSetSubst via internalSetSubst.dfn :=
  ⟨fun v ↦ by simp [internalSetSubst.dfn, internalSetSubst, internalSetSubstAt]⟩
end
end FFL.FirstOrder.SetTheory
