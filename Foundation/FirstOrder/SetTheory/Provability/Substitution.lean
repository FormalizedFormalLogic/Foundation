module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.Syntax
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.Syntax.Classical.Rew
public import Foundation.Syntax.Predicate.Rew

/-!
# Internal Term and Formula Substitution

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))


/-! ### InternalSetTermSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Simultaneous substitution of bound variables using b and free names
using f. The maps return term codes, rather than values in a structure. -/
noncomputable def internalSetTermSubst (b f t : V) : V := internalSetTermValue f b t

instance internalSetTermSubst.definable : ℒₛₑₜ-function₃[V] internalSetTermSubst := by
  unfold internalSetTermSubst
  zdef

@[simp] theorem internalSetTermSubst_bvar (b f i : V) :
    internalSetTermSubst b f (internalSetBvar i) = b ‘ i :=
  internalSetTermValue_bvar f b i

@[simp] theorem internalSetTermSubst_fvar (b f x : V) :
    internalSetTermSubst b f (internalSetFvar x) = f ‘ x :=
  internalSetTermValue_fvar f b x

/-- A term-valued pair of native maps preserves the target grammar.
The source and target bound contexts are arbitrary internal naturals. -/
theorem IsInternalSetTerm.subst {X n Y m b f t : V}
    (ht : IsInternalSetTerm X n t)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalSetTerm Y m (internalSetTermSubst b f t) := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermSubst_bvar]
    exact mem_internalSetTerms.mp
      (range_subset_of_mem_function hb _ (value_mem_range hb hi))
  · rw [internalSetTermSubst_fvar]
    exact mem_internalSetTerms.mp
      (range_subset_of_mem_function hf _ (value_mem_range hf hx))

/-- Evaluate each term in a substitution map to obtain its pullback
assignment. Separation on a fixed product makes this a native set. -/
noncomputable def internalSetSubstitutionValues (A ε v s : V) : V :=
  {p ∈ domain s ×ˢ A ;
    kpair.π₂ p = internalSetTermValue ε v (s ‘ (kpair.π₁ p))}

instance internalSetSubstitutionValues.definable :
    ℒₛₑₜ-function₄[V] internalSetSubstitutionValues := by
  have hd : ℒₛₑₜ-relation₅[V] (fun w A ε v s ↦ ∀ p,
      p ∈ w ↔ p ∈ domain s ×ˢ A ∧
        kpair.π₂ p = internalSetTermValue ε v (s ‘ (kpair.π₁ p))) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetSubstitutionValues, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetSubstitutionValues {A ε v s x a : V} :
    ⟨x, a⟩ₖ ∈ internalSetSubstitutionValues A ε v s ↔
      (x ∈ domain s ∧ a ∈ A) ∧ a = internalSetTermValue ε v (s ‘ x) := by
  simp only [internalSetSubstitutionValues, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetSubstitutionValues_mem_function {A Y m ε v s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) : internalSetSubstitutionValues A ε v s ∈ A ^ D := by
  have hDom := domain_eq_of_mem_function hs
  have hValue (x : V) (hx : x ∈ D) : internalSetTermValue ε v (s ‘ x) ∈ A :=
    (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).value_mem hε hv
  apply mem_function.intro
  · intro p hp
    have hBound : internalSetSubstitutionValues A ε v s ⊆ domain s ×ˢ A := sep_subset
    have h := hBound p hp
    simpa only [hDom] using h
  · intro x hx
    refine ⟨internalSetTermValue ε v (s ‘ x),
      kpair_mem_internalSetSubstitutionValues.mpr
        ⟨⟨hDom.symm ▸ hx, hValue x hx⟩, rfl⟩, ?_⟩
    intro y hy
    exact (kpair_mem_internalSetSubstitutionValues.mp hy).2

theorem internalSetSubstitutionValues_value {A Y m ε v s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) (hx : x ∈ D) :
    (internalSetSubstitutionValues A ε v s) ‘ x = internalSetTermValue ε v (s ‘ x) := by
  have ha := (mem_internalSetTerms.mp
    (range_subset_of_mem_function hs _ (value_mem_range hs hx))).value_mem hε hv
  exact value_eq_of_kpair_mem (internalSetSubstitutionValues_mem_function hs hε hv)
    (kpair_mem_internalSetSubstitutionValues.mpr
      ⟨⟨(domain_eq_of_mem_function hs).symm ▸ hx, ha⟩, rfl⟩)

theorem internalSetSubstitutionValues_assignment {A Y m ε v s n : V}
    (hn : n ∈ (ω : V)) (hs : s ∈ internalSetTerms Y m ^ n)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    IsInternalAssignment A n (internalSetSubstitutionValues A ε v s) :=
  ⟨hn, internalSetSubstitutionValues_mem_function hs hε hv⟩

/-- The native term-substitution lemma: substituting codes and evaluating
equals evaluation under the induced bound and free assignments. -/
theorem internalSetTermValue_subst {A X n Y m ε v b f t : V}
    (ht : IsInternalSetTerm X n t)
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    internalSetTermValue ε v (internalSetTermSubst b f t) =
      internalSetTermValue (internalSetSubstitutionValues A ε v f)
        (internalSetSubstitutionValues A ε v b) t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermSubst_bvar, internalSetTermValue_bvar,
      internalSetSubstitutionValues_value hb hε hv hi]
  · rw [internalSetTermSubst_fvar, internalSetTermValue_fvar,
      internalSetSubstitutionValues_value hf hε hv hx]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTermShift -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shift every bound index by one and leave free names unchanged. This
is the term operation required when lifting substitution under a binder. -/
noncomputable def internalSetTermShift (t : V) : V := by
  classical
  exact if kpair.π₁ t = (0 : V) then internalSetBvar (succ (kpair.π₂ t))
    else internalSetFvar (kpair.π₂ t)

instance internalSetTermShift.definable : ℒₛₑₜ-function₁[V] internalSetTermShift := by
  have hd : ℒₛₑₜ-relation[V] (fun u t ↦
      (kpair.π₁ t = (0 : V) ∧ u = internalSetBvar (succ (kpair.π₂ t))) ∨
      (kpair.π₁ t ≠ (0 : V) ∧ u = internalSetFvar (kpair.π₂ t))) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = internalSetTermShift (v 1) ↔ _
  unfold internalSetTermShift
  split <;> simp_all

@[simp] theorem internalSetTermShift_bvar (i : V) :
    internalSetTermShift (internalSetBvar i) = internalSetBvar (succ i) := by
  simp [internalSetTermShift, internalSetBvar]

@[simp] theorem internalSetTermShift_fvar (x : V) :
    internalSetTermShift (internalSetFvar x) = internalSetFvar x := by
  simp [internalSetTermShift, internalSetFvar]

theorem IsInternalSetTerm.shift {X n t : V} (ht : IsInternalSetTerm X n t) :
    IsInternalSetTerm X (succ n) (internalSetTermShift t) := by
  have hn := ht.1
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [internalSetTermShift_bvar, isInternalSetTerm_bvar_iff]
    refine ⟨ω_succ_closed hn, ?_⟩
    have hOrdN := IsOrdinal.nat hn
    have hOrdI := hOrdN.of_mem hi
    have hSub : succ i ⊆ n := fun x hx ↦
      (mem_succ_iff.mp hx).elim (fun h ↦ h ▸ hi) (fun h ↦ hOrdN.transitive _ hi _ h)
    exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hSub)
  · rw [internalSetTermShift_fvar, isInternalSetTerm_fvar_iff]
    exact ⟨ω_succ_closed hn, hx⟩

/-- Shifting a term commutes with extending its bound assignment.
No assumption on the free assignment is needed for this equality. -/
theorem internalSetTermValue_shift {A X n ε v a t : V}
    (ht : IsInternalSetTerm X n t) (hv : IsInternalAssignment A n v) (ha : a ∈ A) :
    internalSetTermValue ε (assignmentPrepend A n a v) (internalSetTermShift t) =
      internalSetTermValue ε v t := by
  rcases ht.2 with ⟨i, hi, rfl⟩ | ⟨x, _hx, rfl⟩
  · rw [internalSetTermShift_bvar, internalSetTermValue_bvar, internalSetTermValue_bvar]
    exact assignmentPrepend_succ hv ha hi
  · simp only [internalSetTermShift_fvar, internalSetTermValue_fvar]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionLift -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Shift every term in a native term-valued map. Separation on a fixed
product handles arbitrary source sets, including the empty source. -/
noncomputable def internalSetShiftMap (Y m s : V) : V :=
  {p ∈ domain s ×ˢ internalSetTerms Y (succ m) ;
    kpair.π₂ p = internalSetTermShift (s ‘ (kpair.π₁ p))}

instance internalSetShiftMap.definable : ℒₛₑₜ-function₃[V] internalSetShiftMap := by
  have hd : ℒₛₑₜ-relation₄[V] (fun w Y m s ↦ ∀ p,
      p ∈ w ↔ p ∈ domain s ×ˢ internalSetTerms Y (succ m) ∧
        kpair.π₂ p = internalSetTermShift (s ‘ (kpair.π₁ p))) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetShiftMap, mem_sep_iff]
  rfl

@[simp] theorem kpair_mem_internalSetShiftMap {Y m s x t : V} :
    ⟨x, t⟩ₖ ∈ internalSetShiftMap Y m s ↔
      (x ∈ domain s ∧ t ∈ internalSetTerms Y (succ m)) ∧
        t = internalSetTermShift (s ‘ x) := by
  simp only [internalSetShiftMap, mem_sep_iff, kpair_mem_iff,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetShiftMap_mem_function {Y m s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) :
    internalSetShiftMap Y m s ∈ internalSetTerms Y (succ m) ^ D := by
  have hDom := domain_eq_of_mem_function hs
  have hValue (x : V) (hx : x ∈ D) :
      internalSetTermShift (s ‘ x) ∈ internalSetTerms Y (succ m) :=
    mem_internalSetTerms.mpr (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).shift
  apply mem_function.intro
  · intro p hp
    have hBound : internalSetShiftMap Y m s ⊆
        domain s ×ˢ internalSetTerms Y (succ m) := sep_subset
    simpa only [hDom] using hBound p hp
  · intro x hx
    refine ⟨internalSetTermShift (s ‘ x), kpair_mem_internalSetShiftMap.mpr
      ⟨⟨hDom.symm ▸ hx, hValue x hx⟩, rfl⟩, ?_⟩
    intro t ht
    exact (kpair_mem_internalSetShiftMap.mp ht).2

theorem internalSetShiftMap_value {Y m s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hx : x ∈ D) :
    (internalSetShiftMap Y m s) ‘ x = internalSetTermShift (s ‘ x) := by
  apply value_eq_of_kpair_mem (internalSetShiftMap_mem_function hs)
  apply kpair_mem_internalSetShiftMap.mpr
  exact ⟨⟨(domain_eq_of_mem_function hs).symm ▸ hx,
    mem_internalSetTerms.mpr (mem_internalSetTerms.mp
      (range_subset_of_mem_function hs _ (value_mem_range hs hx))).shift⟩, rfl⟩

theorem internalSetShiftMap_term {Y m s D x : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hx : x ∈ D) :
    IsInternalSetTerm Y (succ m) ((internalSetShiftMap Y m s) ‘ x) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function
    (internalSetShiftMap_mem_function hs) _ (value_mem_range
      (internalSetShiftMap_mem_function hs) hx))

/-- Lifting a bound substitution inserts the new bound variable at zero
and shifts the old substitution at every successor index. -/
noncomputable def internalSetBoundLift (Y m b : V) : V :=
  assignmentPrepend (internalSetTerms Y (succ m)) (domain b)
    (internalSetBvar (0 : V)) (internalSetShiftMap Y m b)

instance internalSetBoundLift.definable : ℒₛₑₜ-function₃[V] internalSetBoundLift := by
  unfold internalSetBoundLift
  exact Language.DefinableFunction₄.comp (F := assignmentPrepend)
    (Language.DefinableFunction₂.comp (F := internalSetTerms)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction₁.comp (F := succ)
        (Language.DefinableFunction.projection 1)))
    (Language.DefinableFunction₁.comp (F := domain)
      (Language.DefinableFunction.projection 2))
    (Language.DefinableFunction.const (internalSetBvar (0 : V)))
    (Language.DefinableFunction₃.comp (F := internalSetShiftMap)
      (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 2))

private theorem lift_bvar_zero_mem {Y m : V} (hm : m ∈ (ω : V)) :
    internalSetBvar (0 : V) ∈ internalSetTerms Y (succ m) := by
  apply mem_internalSetTerms.mpr
  apply isInternalSetTerm_bvar_iff.mpr
  refine ⟨ω_succ_closed hm, ?_⟩
  have := IsOrdinal.nat hm
  have hZero : (∅ : V) ∈ succ m :=
    IsOrdinal.empty_mem_iff_nonempty.mpr ⟨m, mem_succ_self m⟩
  simpa only [zero_def] using hZero

/-- Both contexts are explicitly internal naturals: an empty map alone
cannot establish finiteness of its source or its target context. -/
theorem internalSetBoundLift_mem_function {Y m b n : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) :
    internalSetBoundLift Y m b ∈ internalSetTerms Y (succ m) ^ succ n := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb] using
    (hs.prepend (lift_bvar_zero_mem hm)).2

theorem internalSetBoundLift_zero {Y m b n : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) :
    (internalSetBoundLift Y m b) ‘ (0 : V) = internalSetBvar (0 : V) := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb] using
    assignmentPrepend_zero hs (lift_bvar_zero_mem hm)

theorem internalSetBoundLift_succ {Y m b n i : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hi : i ∈ n) :
    (internalSetBoundLift Y m b) ‘ (succ i) = internalSetTermShift (b ‘ i) := by
  have hs : IsInternalAssignment (internalSetTerms Y (succ m)) n
      (internalSetShiftMap Y m b) := ⟨hn, internalSetShiftMap_mem_function hb⟩
  have he := assignmentPrepend_succ hs (lift_bvar_zero_mem hm) hi
  simpa only [internalSetBoundLift, domain_eq_of_mem_function hb,
    internalSetShiftMap_value hb hi] using he

theorem internalSetBoundLift_term {Y m b n i : V}
    (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hi : i ∈ succ n) :
    IsInternalSetTerm Y (succ m) ((internalSetBoundLift Y m b) ‘ i) :=
  mem_internalSetTerms.mp (range_subset_of_mem_function
    (internalSetBoundLift_mem_function hn hm hb) _ (value_mem_range
      (internalSetBoundLift_mem_function hn hm hb) hi))

private theorem lift_function_ext {D A f g : V}
    (hf : f ∈ A ^ D) (hg : g ∈ A ^ D)
    (h : ∀ x ∈ D, f ‘ x = g ‘ x) : f = g := by
  have := IsFunction.of_mem hg
  apply function_ext hf hg
  intro x hx y _hy hxy
  apply (IsFunction.value_eq_iff_kpair_mem ((domain_eq_of_mem_function hg).symm ▸ hx)).mp
  exact (h x hx).symm.trans (value_eq_of_kpair_mem hf hxy)

/-- The shifted free map pulls back the extended bound assignment to
the same free assignment as before extending the context. -/
theorem internalSetSubstitutionValues_shiftMap {A Y m ε v a s D : V}
    (hs : s ∈ internalSetTerms Y m ^ D) (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A m v) (ha : a ∈ A) :
    internalSetSubstitutionValues A ε (assignmentPrepend A m a v)
        (internalSetShiftMap Y m s) =
      internalSetSubstitutionValues A ε v s := by
  apply lift_function_ext
    (internalSetSubstitutionValues_mem_function
      (internalSetShiftMap_mem_function hs) hε (hv.prepend ha))
    (internalSetSubstitutionValues_mem_function hs hε hv)
  intro x hx
  rw [internalSetSubstitutionValues_value
      (internalSetShiftMap_mem_function hs) hε (hv.prepend ha) hx,
    internalSetShiftMap_value hs hx, internalSetTermValue_shift
      (mem_internalSetTerms.mp (range_subset_of_mem_function hs _
        (value_mem_range hs hx))) hv ha,
    internalSetSubstitutionValues_value hs hε hv hx]

/-- The lifted bound map pulls back the extended assignment to the
prepend of the old pullback assignment. This includes the empty source
context, and uses no Replacement or choice. -/
theorem internalSetSubstitutionValues_boundLift {A Y m ε v a b n : V}
    (hn : n ∈ (ω : V)) (hb : b ∈ internalSetTerms Y m ^ n)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) (ha : a ∈ A) :
    internalSetSubstitutionValues A ε (assignmentPrepend A m a v)
        (internalSetBoundLift Y m b) =
      assignmentPrepend A n a (internalSetSubstitutionValues A ε v b) := by
  have hbLift := internalSetBoundLift_mem_function hn hv.1 hb
  have hw := internalSetSubstitutionValues_assignment hn hb hε hv
  apply lift_function_ext
    (internalSetSubstitutionValues_mem_function hbLift hε (hv.prepend ha))
    (hw.prepend ha).2
  intro i hi
  rw [internalSetSubstitutionValues_value hbLift hε (hv.prepend ha) hi]
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j, hj, rfl⟩
  · rw [internalSetBoundLift_zero hn hv.1 hb, internalSetTermValue_bvar,
      assignmentPrepend_zero hv ha, assignmentPrepend_zero hw ha]
  · rw [internalSetBoundLift_succ hn hv.1 hb hj, internalSetTermValue_shift
      (mem_internalSetTerms.mp (range_subset_of_mem_function hb _
        (value_mem_range hb hj))) hv ha,
      assignmentPrepend_succ hw ha hj,
      internalSetSubstitutionValues_value hb hε hv hj]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetTermSubstitutionQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Native simultaneous term substitution agrees with any external
rewriting whose bound and free actions are realized by the supplied
native map values. No injectivity, map typing, or choice of encodings
is needed for this pointwise compatibility statement. -/
theorem internalSetTermSubst_quoteTerm {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {n m : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ m) {b f : V}
    (hB : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i)))
    (hF : ∀ x : ξ, f ‘ (sourceCode x) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x)))
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) := by
  cases t with
  | bvar i =>
    simpa only [quoteSetTerm_bvar, internalSetTermSubst_bvar] using hB i
  | fvar x =>
    simpa only [quoteSetTerm_fvar, internalSetTermSubst_fvar] using hF x
  | func g _ => exact Empty.elim g

/-- Quotation commutes with the bound-variable shift used beneath a
binder. This is independent of membership assumptions on free-name codes. -/
theorem internalSetTermShift_quoteTerm {ξ : Type*} (freeCode : ξ → V)
    {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermShift
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode freeCode (Rew.bShift t) := by
  cases t with
  | bvar i =>
    simp only [quoteSetTerm_bvar, internalSetTermShift_bvar, Rew.bShift_bvar]
    rfl
  | fvar x =>
    simp only [quoteSetTerm_fvar, internalSetTermShift_fvar, Rew.bShift_fvar]
  | func g _ => exact Empty.elim g

/-- The explicit bound/free-map specialization of rewriting compatibility.
In the pure membership language these maps return variables, not closed
terms naming arbitrary native sets. -/
theorem internalSetTermSubst_quoteTerm_bind {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {n m : ℕ}
    (B : Fin n → Semiterm ℒₛₑₜ ζ m) (F : ξ → Semiterm ℒₛₑₜ ζ m) {b f : V}
    (hB : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (B i))
    (hF : ∀ x : ξ, f ‘ (sourceCode x) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (F x))
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode
        (Rew.bind B F t) :=
  internalSetTermSubst_quoteTerm sourceCode targetCode (Rew.bind B F) hB hF t
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionAgreementLift -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Substitution reads only the bound variables and free names appearing
in the source grammar. No typing or equality of target contexts is needed
for this local equality of raw term outputs. -/
theorem internalSetTermSubst_eq_of_agree {X n t b₁ b₂ f₁ f₂ : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetTermSubst b₁ f₁ t = internalSetTermSubst b₂ f₂ t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

/-- Shifting two typed maps preserves agreement at each common source
point, even when their source sets and their target contexts differ. -/
theorem internalSetShiftMap_value_eq_of_agree {Y₁ Y₂ m₁ m₂ s₁ s₂ D₁ D₂ x : V}
    (hs₁ : s₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hs₂ : s₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hx₁ : x ∈ D₁) (hx₂ : x ∈ D₂) (hx : s₁ ‘ x = s₂ ‘ x) :
    (internalSetShiftMap Y₁ m₁ s₁) ‘ x = (internalSetShiftMap Y₂ m₂ s₂) ‘ x := by
  rw [internalSetShiftMap_value hs₁ hx₁, internalSetShiftMap_value hs₂ hx₂, hx]

/-- Agreement on a shared free-name support is stable under a binder.
The shifted maps keep their original, possibly different, source sets. -/
theorem internalSetShiftMap_agree_on {X Y₁ Y₂ m₁ m₂ s₁ s₂ D₁ D₂ : V}
    (hs₁ : s₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hs₂ : s₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (h : ∀ x ∈ X, s₁ ‘ x = s₂ ‘ x) :
    internalSetShiftMap Y₁ m₁ s₁ ∈ internalSetTerms Y₁ (succ m₁) ^ D₁ ∧
      internalSetShiftMap Y₂ m₂ s₂ ∈ internalSetTerms Y₂ (succ m₂) ^ D₂ ∧
        ∀ x ∈ X, (internalSetShiftMap Y₁ m₁ s₁) ‘ x =
          (internalSetShiftMap Y₂ m₂ s₂) ‘ x := by
  refine ⟨internalSetShiftMap_mem_function hs₁, internalSetShiftMap_mem_function hs₂, ?_⟩
  intro x hx
  exact internalSetShiftMap_value_eq_of_agree hs₁ hs₂ (hX₁ x hx) (hX₂ x hx) (h x hx)

/-- The newly bound variable has the same code in both targets; old
indices have equal shifted images. Native index cases cover all of
`succ n`, including internally nonstandard natural contexts. -/
theorem internalSetBoundLift_value_eq_of_agree {Y₁ Y₂ m₁ m₂ b₁ b₂ n i : V}
    (hn : n ∈ (ω : V)) (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (h : ∀ j ∈ n, b₁ ‘ j = b₂ ‘ j) (hi : i ∈ succ n) :
    (internalSetBoundLift Y₁ m₁ b₁) ‘ i = (internalSetBoundLift Y₂ m₂ b₂) ‘ i := by
  rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
  · rw [internalSetBoundLift_zero hn hm₁ hb₁, internalSetBoundLift_zero hn hm₂ hb₂]
  · rw [internalSetBoundLift_succ hn hm₁ hb₁ hj,
      internalSetBoundLift_succ hn hm₂ hb₂ hj, h j hj]

/-- One-binder lifting preserves typing and pointwise agreement without
identifying the two target carriers or their natural bound contexts. -/
theorem internalSetBoundLift_agree_on {Y₁ Y₂ m₁ m₂ b₁ b₂ n : V}
    (hn : n ∈ (ω : V)) (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (h : ∀ j ∈ n, b₁ ‘ j = b₂ ‘ j) :
    internalSetBoundLift Y₁ m₁ b₁ ∈ internalSetTerms Y₁ (succ m₁) ^ succ n ∧
      internalSetBoundLift Y₂ m₂ b₂ ∈ internalSetTerms Y₂ (succ m₂) ^ succ n ∧
        ∀ i ∈ succ n, (internalSetBoundLift Y₁ m₁ b₁) ‘ i =
          (internalSetBoundLift Y₂ m₂ b₂) ‘ i := by
  exact ⟨internalSetBoundLift_mem_function hn hm₁ hb₁,
    internalSetBoundLift_mem_function hn hm₂ hb₂,
    fun i hi ↦ internalSetBoundLift_value_eq_of_agree hn hm₁ hm₂ hb₁ hb₂ h hi⟩

/-- The combined bound/free action agrees on every source term after one
binder. This is independent of unused free-map entries and target sizes. -/
theorem internalSetTermSubst_lift_eq_of_agree
    {X Y₁ Y₂ m₁ m₂ b₁ b₂ f₁ f₂ D₁ D₂ n t : V}
    (ht : IsInternalSetTerm X (succ n) t) (hn : n ∈ (ω : V))
    (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (hf₁ : f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hf₂ : f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetTermSubst (internalSetBoundLift Y₁ m₁ b₁)
        (internalSetShiftMap Y₁ m₁ f₁) t =
      internalSetTermSubst (internalSetBoundLift Y₂ m₂ b₂)
        (internalSetShiftMap Y₂ m₂ f₂) t := by
  apply internalSetTermSubst_eq_of_agree ht
  · exact (internalSetBoundLift_agree_on hn hm₁ hm₂ hb₁ hb₂ hb).2.2
  · exact (internalSetShiftMap_agree_on hf₁ hf₂ hX₁ hX₂ hf).2.2
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionIteration -/

namespace FFL.FirstOrder.SetTheory
section
/-- Every grammatical term already lies in the original bounding product,
so membership in the term set can be stated directly by the fixed grammar. -/
def internalSetTerms.dfn : Semisentence ℒₛₑₜ 3 := f“T X n.
  ∀ t, t ∈ T ↔ !IsInternalSetTerm.dfn X n t”

def internalSetTermShift.dfn : Semisentence ℒₛₑₜ 2 := f“y t.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧ (
    ((!kpair.π₁.dfn t = z) ∧ !internalSetBvar.dfn y (!succ.dfn (!kpair.π₂.dfn t))) ∨
    ((!kpair.π₁.dfn t ≠ z) ∧ !internalSetFvar.dfn y (!kpair.π₂.dfn t)))”

def internalSetShiftMap.dfn : Semisentence ℒₛₑₜ 4 := f“w Y m s.
  ∀ p, p ∈ w ↔
    p ∈ !prod.dfn (!domain.dfn s) (!internalSetTerms.dfn Y (!succ.dfn m)) ∧
      !kpair.π₂.dfn p = !internalSetTermShift.dfn (!value.dfn s (!kpair.π₁.dfn p))”

def assignmentPrepend.dfn : Semisentence ℒₛₑₜ 5 := f“g A n a v.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    ∀ p, p ∈ g ↔ p ∈ !prod.dfn (!succ.dfn n) A ∧ (
      ((!kpair.π₁.dfn p = z) ∧ !kpair.π₂.dfn p = a) ∨
      ∃ i ∈ n, !kpair.π₁.dfn p = !succ.dfn i ∧ !kpair.π₂.dfn p = !value.dfn v i)”

def internalSetBoundLift.dfn : Semisentence ℒₛₑₜ 4 := f“g Y m b.
  ∃ z, !((SetCodeExpr.nat 0).name) z ∧
    g = !assignmentPrepend.dfn (!internalSetTerms.dfn Y (!succ.dfn m))
      (!domain.dfn b) (!internalSetBvar.dfn z) (!internalSetShiftMap.dfn Y m b)”

/-- The exact one-binder lift, with all native arguments explicit. -/
def internalSetSubstStateStep.dfn : Semisentence ℒₛₑₜ 3 := f“y Y s.
  y = !kpair.dfn (!succ.dfn (!kpair.π₁.dfn s))
    (!kpair.dfn
      (!internalSetBoundLift.dfn Y (!kpair.π₁.dfn s) (!kpair.π₁.dfn (!kpair.π₂.dfn s)))
      (!internalSetShiftMap.dfn Y (!kpair.π₁.dfn s) (!kpair.π₂.dfn (!kpair.π₂.dfn s))))”

/-- Natural-number recursion blueprint iterating one-binder lifts from packed seed
`q = ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ`. -/
def internalSetSubstStateBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := f“y q. y = !kpair.π₂.dfn q”
  succ := f“y prev i q. !internalSetSubstStateStep.dfn y (!kpair.π₁.dfn q) prev”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance internalSetTerms.defined :
    ℒₛₑₜ-function₂[V] internalSetTerms via internalSetTerms.dfn :=
  ⟨fun v ↦ by
    have hEval : V ⊧/v internalSetTerms.dfn ↔
        ∀ t, t ∈ v 0 ↔ IsInternalSetTerm (v 1) (v 2) t := by
      simp [internalSetTerms.dfn]
    rw [hEval]
    simp [mem_ext_iff]⟩

instance internalSetTermShift.defined :
    ℒₛₑₜ-function₁[V] internalSetTermShift via internalSetTermShift.dfn := by
  refine ⟨fun v ↦ ?_⟩
  classical
  have hEval : V ⊧/v internalSetTermShift.dfn ↔
      (kpair.π₁ (v 1) = (0 : V) ∧ v 0 = internalSetBvar (succ (kpair.π₂ (v 1)))) ∨
      (kpair.π₁ (v 1) ≠ (0 : V) ∧ v 0 = internalSetFvar (kpair.π₂ (v 1))) := by
    simp [internalSetTermShift.dfn]
  rw [hEval]
  unfold internalSetTermShift
  dsimp only
  split_ifs <;> simp_all

instance internalSetShiftMap.defined :
    ℒₛₑₜ-function₃[V] internalSetShiftMap via internalSetShiftMap.dfn :=
  ⟨fun v ↦ by
    have hEval : V ⊧/v internalSetShiftMap.dfn ↔
        ∀ p, p ∈ v 0 ↔ p ∈ domain (v 3) ×ˢ internalSetTerms (v 1) (succ (v 2)) ∧
          kpair.π₂ p = internalSetTermShift ((v 3) ‘ (kpair.π₁ p)) := by
      simp [internalSetShiftMap.dfn]
    rw [hEval]
    simp [internalSetShiftMap, mem_ext_iff]⟩

instance assignmentPrepend.defined :
    ℒₛₑₜ-function₄[V] assignmentPrepend via assignmentPrepend.dfn :=
  ⟨fun v ↦ by
    have hEval : V ⊧/v assignmentPrepend.dfn ↔
        ∀ p, p ∈ v 0 ↔ p ∈ succ (v 2) ×ˢ (v 1) ∧
          ((kpair.π₁ p = (0 : V) ∧ kpair.π₂ p = v 3) ∨
            ∃ i ∈ v 2, kpair.π₁ p = succ i ∧ kpair.π₂ p = (v 4) ‘ i) := by
      simp [assignmentPrepend.dfn]
    rw [hEval]
    simp [assignmentPrepend, mem_ext_iff]⟩

instance internalSetBoundLift.defined :
    ℒₛₑₜ-function₃[V] internalSetBoundLift via internalSetBoundLift.dfn :=
  ⟨fun v ↦ by simp [internalSetBoundLift.dfn, internalSetBoundLift]⟩

/-- One binder lift of the native context/bound-map/free-map state. -/
noncomputable def internalSetSubstStateStep (Y s : V) : V :=
  ⟨succ (kpair.π₁ s),
    ⟨internalSetBoundLift Y (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s)),
      internalSetShiftMap Y (kpair.π₁ s) (kpair.π₂ (kpair.π₂ s))⟩ₖ⟩ₖ

instance internalSetSubstStateStep.definable : ℒₛₑₜ-function₂[V] internalSetSubstStateStep := by
  unfold internalSetSubstStateStep
  zdef

instance internalSetSubstStateStep.defined :
    ℒₛₑₜ-function₂[V] internalSetSubstStateStep via internalSetSubstStateStep.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstStateStep.dfn, internalSetSubstStateStep]⟩

noncomputable def internalSetSubstStateConstruction :
    NaturalNumberRec.Construction V internalSetSubstStateBlueprint where
  zero v := kpair.π₂ (v 0)
  succ v _ prev := internalSetSubstStateStep (kpair.π₁ (v 0)) prev
  zero_defined := ⟨fun v ↦ by simp [internalSetSubstStateBlueprint]⟩
  succ_defined := ⟨fun v ↦ by simp [internalSetSubstStateBlueprint]⟩

/-- Substitution data after an internally finite number of binder lifts.
This is internal natural-number recursion, not an external loop. -/
noncomputable def internalSetSubstState (Y m b f k : V) : V :=
  internalSetSubstStateConstruction.result ![⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ] k

instance internalSetSubstState.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstState (V := V)) := by
  have hRec : ℒₛₑₜ-function₂[V]
      (fun k q ↦ internalSetSubstStateConstruction.result ![q] k) := by
    refine ⟨Rewriting.emb internalSetSubstStateBlueprint.resultDef, fun v ↦ ?_⟩
    simpa [Semiformula.eval_emb, Matrix.fun_eq_vec_one] using
      internalSetSubstStateConstruction.result_defined.iff v
  unfold internalSetSubstState
  exact Language.DefinableFunction₂.comp
    (F := fun k q ↦ internalSetSubstStateConstruction.result ![q] k) (hF := hRec)
    (Language.DefinableFunction.projection 4) (by zdef)

noncomputable def internalSetSubstContextAt (Y m b f k : V) : V :=
  kpair.π₁ (internalSetSubstState Y m b f k)

noncomputable def internalSetSubstBoundAt (Y m b f k : V) : V :=
  kpair.π₁ (kpair.π₂ (internalSetSubstState Y m b f k))

noncomputable def internalSetSubstFreeAt (Y m b f k : V) : V :=
  kpair.π₂ (kpair.π₂ (internalSetSubstState Y m b f k))

instance internalSetSubstContextAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstContextAt (V := V)) := by
  unfold internalSetSubstContextAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₁) internalSetSubstState.definable

instance internalSetSubstBoundAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstBoundAt (V := V)) := by
  unfold internalSetSubstBoundAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₁)
    (Language.DefinableFunction₁.comp (F := kpair.π₂) internalSetSubstState.definable)

instance internalSetSubstFreeAt.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubstFreeAt (V := V)) := by
  unfold internalSetSubstFreeAt
  exact Language.DefinableFunction₁.comp (F := kpair.π₂)
    (Language.DefinableFunction₁.comp (F := kpair.π₂) internalSetSubstState.definable)


@[simp] theorem internalSetSubstState_zero (Y m b f : V) :
    internalSetSubstState Y m b f 0 = ⟨m, ⟨b, f⟩ₖ⟩ₖ := by
  simpa only [internalSetSubstState, internalSetSubstStateConstruction,
    Matrix.cons_val_zero, kpair.π₂_kpair] using
    internalSetSubstStateConstruction.result_zero (V := V) ![⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ]

theorem internalSetSubstState_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstState Y m b f (succ k) =
      internalSetSubstStateStep Y (internalSetSubstState Y m b f k) := by
  simpa only [internalSetSubstState, internalSetSubstStateConstruction,
    Matrix.cons_val_zero, kpair.π₁_kpair] using
    internalSetSubstStateConstruction.result_succ (V := V) ![⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ] hk

@[simp] theorem internalSetSubstContextAt_zero (Y m b f : V) :
    internalSetSubstContextAt Y m b f 0 = m := by
  simp only [internalSetSubstContextAt, internalSetSubstState_zero, kpair.π₁_kpair]

@[simp] theorem internalSetSubstBoundAt_zero (Y m b f : V) :
    internalSetSubstBoundAt Y m b f 0 = b := by
  simp only [internalSetSubstBoundAt, internalSetSubstState_zero,
    kpair.π₁_kpair, kpair.π₂_kpair]

@[simp] theorem internalSetSubstFreeAt_zero (Y m b f : V) :
    internalSetSubstFreeAt Y m b f 0 = f := by
  simp only [internalSetSubstFreeAt, internalSetSubstState_zero, kpair.π₂_kpair]

theorem internalSetSubstContextAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f (succ k) =
      succ (internalSetSubstContextAt Y m b f k) := by
  simp only [internalSetSubstContextAt, internalSetSubstState_succ Y m b f hk,
    internalSetSubstStateStep, kpair.π₁_kpair]

theorem internalSetSubstBoundAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstBoundAt Y m b f (succ k) =
      internalSetBoundLift Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstBoundAt Y m b f k) := by
  simp only [internalSetSubstBoundAt, internalSetSubstContextAt,
    internalSetSubstState_succ Y m b f hk, internalSetSubstStateStep,
    kpair.π₁_kpair, kpair.π₂_kpair]

theorem internalSetSubstFreeAt_succ (Y m b f : V) {k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstFreeAt Y m b f (succ k) =
      internalSetShiftMap Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k) := by
  simp only [internalSetSubstFreeAt, internalSetSubstContextAt,
    internalSetSubstState_succ Y m b f hk, internalSetSubstStateStep,
    kpair.π₂_kpair]

theorem internalSetSubstContextAt_mem_omega {Y m b f k : V}
    (hm : m ∈ (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f k ∈ (ω : V) := by
  have hContext : ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
    Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
      (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
      (Language.DefinableFunction.projection 0)
  have hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  have hPredicate : ℒₛₑₜ-predicate[V]
      (fun k ↦ internalSetSubstContextAt Y m b f k ∈ (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      hContext (Language.DefinableFunction.const (ω : V))
  apply naturalNumber_induction
    (P := fun k ↦ internalSetSubstContextAt Y m b f k ∈ (ω : V)) hPredicate ?_ ?_ k hk
  · simpa only [internalSetSubstContextAt_zero] using hm
  · intro i hi ih
    rw [internalSetSubstContextAt_succ Y m b f hi]
    exact ω_succ_closed ih
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitution -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def internalSetSubstBoundPackedAt (s k : V) : V :=
  internalSetSubstBoundAt (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

instance internalSetSubstBoundPackedAt.definable :
    ℒₛₑₜ-function₂[V] internalSetSubstBoundPackedAt :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (by zdef) (by zdef) (by zdef) (by zdef)
    (Language.DefinableFunction.projection 1)

noncomputable def internalSetSubstFreePackedAt (s k : V) : V :=
  internalSetSubstFreeAt (kpair.π₁ s) (kpair.π₁ (kpair.π₂ s))
    (kpair.π₁ (kpair.π₂ (kpair.π₂ s))) (kpair.π₂ (kpair.π₂ (kpair.π₂ s))) k

instance internalSetSubstFreePackedAt.definable :
    ℒₛₑₜ-function₂[V] internalSetSubstFreePackedAt :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (by zdef) (by zdef) (by zdef) (by zdef)
    (Language.DefinableFunction.projection 1)

noncomputable def internalSetSubstTermPackedAt (s k t : V) : V :=
  internalSetTermSubst (internalSetSubstBoundPackedAt s k) (internalSetSubstFreePackedAt s k) t

instance internalSetSubstTermPackedAt.definable :
    ℒₛₑₜ-function₃[V] internalSetSubstTermPackedAt := by
  unfold internalSetSubstTermPackedAt
  exact Language.DefinableFunction₃.comp (F := internalSetTermSubst)
    (Language.DefinableFunction₂.comp (F := internalSetSubstBoundPackedAt)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction₂.comp (F := internalSetSubstFreePackedAt)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1))
    (Language.DefinableFunction.projection 2)

/-- One native substitution step at a binder depth. Recursive children are
native depth tables supplied by the lower-rank history. -/
noncomputable def internalSetSubstStepAt (s p h k : V) : V := by
  classical
  exact if kpair.π₁ p = (0 : V) then
      internalSetRel (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
        (internalSetSubstTermPackedAt s k
          (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))) else
    if kpair.π₁ p = (1 : V) then
      internalSetNRel (kpair.π₁ (kpair.π₂ (kpair.π₂ p)))
        (internalSetSubstTermPackedAt s k (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))
        (internalSetSubstTermPackedAt s k
          (kpair.π₁ (kpair.π₂ (kpair.π₂ (kpair.π₂ (kpair.π₂ p)))))) else
    if kpair.π₁ p = (2 : V) then internalSetVerum else
    if kpair.π₁ p = (3 : V) then internalSetFalsum else
    if kpair.π₁ p = (4 : V) then
      internalSetAnd ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k)
        ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k) else
    if kpair.π₁ p = (5 : V) then
      internalSetOr ((h ‘ (kpair.π₁ (kpair.π₂ p))) ‘ k)
        ((h ‘ (kpair.π₂ (kpair.π₂ p))) ‘ k) else
    if kpair.π₁ p = (6 : V) then internalSetAll ((h ‘ (kpair.π₂ p)) ‘ (succ k)) else
    if kpair.π₁ p = (7 : V) then internalSetExs ((h ‘ (kpair.π₂ p)) ‘ (succ k)) else ∅

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem substDefinable_if {k : ℕ}
    {P : (Fin k → V) → Prop} {f g : (Fin k → V) → V}
    (hP : Language.Definable ℒₛₑₜ P)
    (hf : Language.DefinableFunction ℒₛₑₜ f)
    (hg : Language.DefinableFunction ℒₛₑₜ g) :
    Language.DefinableFunction ℒₛₑₜ
      (fun w ↦ @ite V (P w) (Classical.propDecidable _) (f w) (g w)) := by
  classical
  have hR : Language.Definable ℒₛₑₜ (fun w : Fin (k + 1) → V ↦
      (P (w ·.succ) ∧ w 0 = f (w ·.succ)) ∨
        (¬ P (w ·.succ) ∧ w 0 = g (w ·.succ))) :=
    ((Language.Definable.retraction hP Fin.succ).and hf).or
      ((Language.Definable.retraction hP Fin.succ).not.and hg)
  apply Language.Definable.of_iff hR
  intro w
  change w 0 = (if P (w ·.succ) then f (w ·.succ) else g (w ·.succ)) ↔ _
  by_cases h : P (w ·.succ) <;> simp [h]

instance internalSetSubstStepAt.definable : ℒₛₑₜ-function₄[V] internalSetSubstStepAt := by
  unfold internalSetSubstStepAt
  apply substDefinable_if (by zdef)
  · zdef
  · apply substDefinable_if (by zdef)
    · zdef
    · apply substDefinable_if (by zdef)
      · zdef
      · apply substDefinable_if (by zdef)
        · zdef
        · apply substDefinable_if (by zdef)
          · zdef
          · apply substDefinable_if (by zdef)
            · zdef
            · apply substDefinable_if (by zdef)
              · zdef
              · apply substDefinable_if (by zdef)
                · zdef
                · zdef


/-- The recursive step returns a native table over all internal natural
binder depths, rather than a single fixed-context formula. -/
noncomputable def internalSetSubstStep (s p h : V) : V :=
  classFunctionRestriction (internalSetSubstStepAt s p h)
    (Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.const s) (Language.DefinableFunction.const p)
      (Language.DefinableFunction.const h) (Language.DefinableFunction.projection 0)) ω

instance internalSetSubstStep.definable : ℒₛₑₜ-function₃[V] internalSetSubstStep := by
  have hStep : Language.DefinableFunction ℒₛₑₜ
      (fun w : Fin 6 → V ↦ internalSetSubstStepAt (w 3) (w 4) (w 5) (w 0)) :=
    Language.DefinableFunction₄.comp (F := internalSetSubstStepAt)
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 4)
      (Language.DefinableFunction.projection 5) (Language.DefinableFunction.projection 0)
  have hd : ℒₛₑₜ-relation₄[V] (fun z s p h ↦ ∀ x,
      x ∈ z ↔ ∃ k ∈ (ω : V), x = ⟨k, internalSetSubstStepAt s p h k⟩ₖ) := by
    zdef
  apply hd.of_iff
  intro w
  simp only [mem_ext_iff, internalSetSubstStep, mem_classFunctionRestriction]
  rfl

/-- Native rank recursion supplies substitution tables for all formula
codes, including internally finite codes of nonstandard models. -/
noncomputable def internalSetSubstTable (s p : V) : V :=
  rankRecursion (internalSetSubstStep s) (by zdef) p

instance internalSetSubstTable.definable : ℒₛₑₜ-function₂[V] internalSetSubstTable :=
  rankRecursion_parameter_definable internalSetSubstStep internalSetSubstStep.definable

private noncomputable def substHistory (s p : V) : V :=
  classFunctionRestriction (internalSetSubstTable s) (by zdef)
    (cumulativeHierarchy (rank p))

private theorem substTable_eq (s p : V) :
    internalSetSubstTable s p = internalSetSubstStep s p (substHistory s p) :=
  rankRecursion_eq (internalSetSubstStep s) (by zdef) p

private theorem substHistory_value {s p c : V} (hc : rank c ∈ rank p) :
    (substHistory s p) ‘ c = internalSetSubstTable s c :=
  rankRecursion_history_value (internalSetSubstStep s) (by zdef) hc

/-- Packed form of simultaneous capture-avoiding substitution. -/
noncomputable def internalSetSubstPackedAt (s k p : V) : V :=
  (internalSetSubstTable s p) ‘ k

instance internalSetSubstPackedAt.definable : ℒₛₑₜ-function₃[V] internalSetSubstPackedAt := by
  unfold internalSetSubstPackedAt
  zdef

/-- Substitution at native binder depth k; b and f supply the initial
bound- and free-variable term maps into context m over free names Y. -/
noncomputable def internalSetSubstAt (Y m b f k p : V) : V :=
  internalSetSubstPackedAt ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ k p

/-- All six native arguments vary simultaneously. Packing is only an
implementation device, not a restriction to fixed substitution maps. -/
instance internalSetSubstAt.definable : Language.DefinableFunction ℒₛₑₜ
    (fun w : Fin 6 → V ↦ internalSetSubstAt (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)) := by
  unfold internalSetSubstAt
  exact Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (by zdef) (Language.DefinableFunction.projection 4)
    (Language.DefinableFunction.projection 5)

instance internalSetSubstAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₂[V] (internalSetSubstAt Y m b f) := by
  unfold internalSetSubstAt
  zdef

/-- Simultaneous capture-avoiding substitution in a native formula. -/
noncomputable def internalSetSubst (Y m b f p : V) : V :=
  internalSetSubstAt Y m b f 0 p

instance internalSetSubst.definable :
    Language.DefinableFunction₅ ℒₛₑₜ (internalSetSubst (V := V)) := by
  unfold internalSetSubst internalSetSubstAt
  exact Language.DefinableFunction₃.comp (F := internalSetSubstPackedAt)
    (by zdef) (Language.DefinableFunction.const 0)
    (Language.DefinableFunction.projection 4)

private theorem substAt_eq {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k p =
      internalSetSubstStepAt ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ p
        (substHistory ⟨Y, ⟨m, ⟨b, f⟩ₖ⟩ₖ⟩ₖ p) k := by
  unfold internalSetSubstAt internalSetSubstPackedAt
  rw [substTable_eq]
  unfold internalSetSubstStep
  exact value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_classFunctionRestriction.mpr ⟨hk, rfl⟩)


private theorem substStep_rel (s r t u h k : V) :
    internalSetSubstStepAt s (internalSetRel r t u) h k =
      internalSetRel r (internalSetSubstTermPackedAt s k t)
        (internalSetSubstTermPackedAt s k u) := by
  simp [internalSetSubstStepAt, internalSetRel]

theorem internalSetSubstAt_rel {Y m b f k r t u : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetRel r t u) =
      internalSetRel r
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) u) := by
  rw [substAt_eq hk, substStep_rel]
  simp only [internalSetSubstTermPackedAt, internalSetSubstBoundPackedAt,
    internalSetSubstFreePackedAt, kpair.π₁_kpair, kpair.π₂_kpair]

private theorem substStep_nrel (s r t u h k : V) :
    internalSetSubstStepAt s (internalSetNRel r t u) h k =
      internalSetNRel r (internalSetSubstTermPackedAt s k t)
        (internalSetSubstTermPackedAt s k u) := by
  simp [internalSetSubstStepAt, internalSetNRel]

theorem internalSetSubstAt_nrel {Y m b f k r t u : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetNRel r t u) =
      internalSetNRel r
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) t)
        (internalSetTermSubst (internalSetSubstBoundAt Y m b f k)
          (internalSetSubstFreeAt Y m b f k) u) := by
  rw [substAt_eq hk, substStep_nrel]
  simp only [internalSetSubstTermPackedAt, internalSetSubstBoundPackedAt,
    internalSetSubstFreePackedAt, kpair.π₁_kpair, kpair.π₂_kpair]

private theorem substStep_verum (s h k : V) :
    internalSetSubstStepAt s internalSetVerum h k = internalSetVerum := by
  simp [internalSetSubstStepAt, internalSetVerum]

theorem internalSetSubstAt_verum {Y m b f k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k internalSetVerum = internalSetVerum := by
  rw [substAt_eq hk, substStep_verum]

private theorem substStep_falsum (s h k : V) :
    internalSetSubstStepAt s internalSetFalsum h k = internalSetFalsum := by
  simp [internalSetSubstStepAt, internalSetFalsum]

theorem internalSetSubstAt_falsum {Y m b f k : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k internalSetFalsum = internalSetFalsum := by
  rw [substAt_eq hk, substStep_falsum]

private theorem substStep_and (s p q h k : V) :
    internalSetSubstStepAt s (internalSetAnd p q) h k =
      internalSetAnd ((h ‘ p) ‘ k) ((h ‘ q) ‘ k) := by
  simp [internalSetSubstStepAt, internalSetAnd]

theorem internalSetSubstAt_and {Y m b f k p q : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetAnd p q) =
      internalSetAnd (internalSetSubstAt Y m b f k p)
        (internalSetSubstAt Y m b f k q) := by
  rw [substAt_eq hk, substStep_and,
    substHistory_value (rank_lt_internalSetAnd_left p q),
    substHistory_value (rank_lt_internalSetAnd_right p q)]
  rfl

private theorem substStep_or (s p q h k : V) :
    internalSetSubstStepAt s (internalSetOr p q) h k =
      internalSetOr ((h ‘ p) ‘ k) ((h ‘ q) ‘ k) := by
  simp [internalSetSubstStepAt, internalSetOr]

theorem internalSetSubstAt_or {Y m b f k p q : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetOr p q) =
      internalSetOr (internalSetSubstAt Y m b f k p)
        (internalSetSubstAt Y m b f k q) := by
  rw [substAt_eq hk, substStep_or,
    substHistory_value (rank_lt_internalSetOr_left p q),
    substHistory_value (rank_lt_internalSetOr_right p q)]
  rfl

private theorem substStep_all (s p h k : V) :
    internalSetSubstStepAt s (internalSetAll p) h k =
      internalSetAll ((h ‘ p) ‘ (succ k)) := by
  simp [internalSetSubstStepAt, internalSetAll]

theorem internalSetSubstAt_all {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetAll p) =
      internalSetAll (internalSetSubstAt Y m b f (succ k) p) := by
  rw [substAt_eq hk, substStep_all,
    substHistory_value (rank_lt_internalSetAll p)]
  rfl

private theorem substStep_exs (s p h k : V) :
    internalSetSubstStepAt s (internalSetExs p) h k =
      internalSetExs ((h ‘ p) ‘ (succ k)) := by
  simp [internalSetSubstStepAt, internalSetExs]

theorem internalSetSubstAt_exs {Y m b f k p : V} (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k (internalSetExs p) =
      internalSetExs (internalSetSubstAt Y m b f (succ k) p) := by
  rw [substAt_eq hk, substStep_exs,
    substHistory_value (rank_lt_internalSetExs p)]
  rfl
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionQuotationMaps -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- External quotation compatibility for a pair of native term-valued
substitution maps. The native target context `M` need not be the quotation
of the external target length: only the actual native map typing matters.
This is an external compatibility certificate, not a native coding of all
external rewritings or free-name functions. -/
structure IsInternalSetRewQuotation {ξ ζ : Type*} (X Y M : V)
    (sourceCode : ξ → V) (targetCode : ζ → V) {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (b f : V) : Prop where
  sourceNames : ∀ x, sourceCode x ∈ X
  bound : b ∈ internalSetTerms Y M ^ (n : V)
  free : f ∈ internalSetTerms Y M ^ X
  bound_value : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i))
  free_value : ∀ x : ξ, f ‘ (sourceCode x) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x))

namespace IsInternalSetRewQuotation
variable {ξ ζ : Type*} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}

theorem term (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f)
    (t : Semiterm ℒₛₑₜ ξ n) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) :=
  internalSetTermSubst_quoteTerm sourceCode targetCode R hR.bound_value hR.free_value t

/-- The two native binder-lift operations realize the existing external
quantifier lift. No representative choice or free-code injectivity is used. -/
theorem q (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f)
    (hM : M ∈ (ω : V)) :
    IsInternalSetRewQuotation X Y (succ M) sourceCode targetCode R.q
      (internalSetBoundLift Y M b) (internalSetShiftMap Y M f) := by
  refine ⟨hR.sourceNames,
    internalSetBoundLift_mem_function (ofNat_mem_ω n) hM hR.bound,
    internalSetShiftMap_mem_function hR.free, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, cast_zero_def]
      rw [internalSetBoundLift_zero (ofNat_mem_ω n) hM hR.bound]
      simp only [Rew.q_bvar_zero, quoteSetTerm_bvar, Fin.val_zero, cast_zero_def]
    · change (internalSetBoundLift Y M b) ‘ (succ ((j : ℕ) : V)) = _
      rw [internalSetBoundLift_succ (i := ((j : ℕ) : V)) (ofNat_mem_ω n) hM hR.bound
        (by simpa only [SetSyntaxQuotation.natCode] using
          ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)),
        hR.bound_value, internalSetTermShift_quoteTerm]
      simp only [Rew.q_bvar_succ]
  · intro x
    rw [internalSetShiftMap_value hR.free (hR.sourceNames x), hR.free_value,
      internalSetTermShift_quoteTerm]
    simp only [Rew.q_fvar]


/-- An initial compatibility certificate is exactly the zero-depth
certificate of native substitution iteration. In particular this applies
to the usual native context `M = (l : V)`. -/
theorem at_zero (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f) :
    IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y M b f 0)
      sourceCode targetCode R (internalSetSubstBoundAt Y M b f 0)
      (internalSetSubstFreeAt Y M b f 0) := by
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hR

/-- One native iteration step preserves quotation compatibility beneath a
quantifier. The external target length is deliberately not identified with
the native target context. -/
theorem at_succ {m b₀ f₀ k : V}
    (hR : IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b₀ f₀ k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b₀ f₀ k)
      (internalSetSubstFreeAt Y m b₀ f₀ k))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Y m b₀ f₀ k ∈ (ω : V)) :
    IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b₀ f₀ (succ k))
      sourceCode targetCode R.q (internalSetSubstBoundAt Y m b₀ f₀ (succ k))
      (internalSetSubstFreeAt Y m b₀ f₀ (succ k)) := by
  rw [internalSetSubstContextAt_succ Y m b₀ f₀ hk,
    internalSetSubstBoundAt_succ Y m b₀ f₀ hk, internalSetSubstFreeAt_succ Y m b₀ f₀ hk]
  exact hR.q hM

end IsInternalSetRewQuotation
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionSemantics -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private instance substContextAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstContextAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstContextAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substBoundAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstBoundAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstBoundAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substFreeAt_parameter_definable (Y m b f : V) :
    ℒₛₑₜ-function₁[V] (internalSetSubstFreeAt Y m b f) :=
  Language.DefinableFunction₅.comp (F := internalSetSubstFreeAt)
    (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
    (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
    (Language.DefinableFunction.projection 0)

private instance substValues_parameter_definable (A ε : V) :
    ℒₛₑₜ-function₂[V] (internalSetSubstitutionValues A ε) :=
  Language.DefinableFunction₄.comp (F := internalSetSubstitutionValues)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.const ε)
    (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)


private instance truthAssignments_carrier_definable (A : V) :
    ℒₛₑₜ-function₃[V] (internalSetTruthAssignments A) :=
  Language.DefinableFunction₄.comp (F := internalSetTruthAssignments)
    (Language.DefinableFunction.const A) (Language.DefinableFunction.projection 0)
    (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 2)

/-- Capture-avoiding substitution preserves the native formula grammar.
The statement covers every native binder depth, not only standard depths
or quotations of external syntax. -/
theorem IsInternalSetFormula.substAt {X n p Y m b f k : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X) :
    IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
      (internalSetSubstAt Y m b f k p) := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
        (internalSetSubstAt Y m b f k p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        IsInternalSetFormula Y (internalSetSubstContextAt Y m b f k)
          (internalSetSubstAt Y m b f k p)) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_rel hk, isInternalSetFormula_rel_iff]
      exact ⟨hm, hr, ht.subst hb hf, hu.subst hb hf⟩
    · intro n r t u _hn hr ht hu k hk hm hb hf
      rw [internalSetSubstAt_nrel hk, isInternalSetFormula_nrel_iff]
      exact ⟨hm, hr, ht.subst hb hf, hu.subst hb hf⟩
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_verum hk, isInternalSetFormula_verum_iff]
      exact hm
    · intro n _hn k hk hm _hb _hf
      rw [internalSetSubstAt_falsum hk, isInternalSetFormula_falsum_iff]
      exact hm
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_and hk, isInternalSetFormula_and_iff]
      exact ⟨ihp k hk hm hb hf, ihq k hk hm hb hf⟩
    · intro n p q _hp _hq ihp ihq k hk hm hb hf
      rw [internalSetSubstAt_or hk, isInternalSetFormula_or_iff]
      exact ⟨ihp k hk hm hb hf, ihq k hk hm hb hf⟩
    · intro n p hn _hp ih k hk hm hb hf
      rw [internalSetSubstAt_all hk, isInternalSetFormula_all_iff]
      refine ⟨hm, ?_⟩
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function hn hm hb)
        (internalSetShiftMap_mem_function hf)
    · intro n p hn _hp ih k hk hm hb hf
      rw [internalSetSubstAt_exs hk, isInternalSetFormula_exs_iff]
      refine ⟨hm, ?_⟩
      have hChild := ih (succ k) (ω_succ_closed hk)
      rw [internalSetSubstContextAt_succ Y m b f hk,
        internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk] at hChild
      exact hChild (ω_succ_closed hm)
        (internalSetBoundLift_mem_function hn hm hb)
        (internalSetShiftMap_mem_function hf)
  exact hAll k hk hm hb hf

/-- The usual zero-depth substitution preserves grammar for arbitrary
native source and target contexts. -/
theorem IsInternalSetFormula.subst {X n p Y m b f : V}
    (hp : IsInternalSetFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X) :
    IsInternalSetFormula Y m (internalSetSubst Y m b f p) := by
  have h := hp.substAt (Y := Y) (m := m) (b := b) (f := f) (k := 0)
    (zero_mem_ω : (0 : V) ∈ ω)
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  simpa only [internalSetSubst] using h hm hb hf

/-- The native capture-avoiding substitution lemma. Evaluation after
substitution equals evaluation under the assignments obtained by evaluating
the substitution maps. All contexts, depths, maps and codes are native. -/
theorem internalSetEval_substAt {A X n p Y m b f k ε v : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hb : internalSetSubstBoundAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n)
    (hf : internalSetSubstFreeAt Y m b f k ∈
      internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X)
    (hε : ε ∈ A ^ Y)
    (hv : IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v) :
    InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
      InternalSetEval A X
        (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
        (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p := by
  have hAll : ∀ k ∈ (ω : V),
      internalSetSubstContextAt Y m b f k ∈ (ω : V) →
      internalSetSubstBoundAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
      internalSetSubstFreeAt Y m b f k ∈
        internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
      ∀ v, IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v →
      (InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
        InternalSetEval A X
          (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
          (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p) := by
    refine IsInternalSetFormula.induction
      (fun n p ↦ ∀ k ∈ (ω : V),
        internalSetSubstContextAt Y m b f k ∈ (ω : V) →
        internalSetSubstBoundAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ n →
        internalSetSubstFreeAt Y m b f k ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f k) ^ X →
        ∀ v, IsInternalAssignment A (internalSetSubstContextAt Y m b f k) v →
        (InternalSetEval A Y ε v (internalSetSubstAt Y m b f k p) ↔
          InternalSetEval A X
            (internalSetSubstitutionValues A ε v (internalSetSubstFreeAt Y m b f k))
            (internalSetSubstitutionValues A ε v (internalSetSubstBoundAt Y m b f k)) p))
      (by unfold InternalSetEval; zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
    · intro n r t u hn hr ht hu k hk _hm hb hf v hv
      rw [internalSetSubstAt_rel hk,
        internalSetEval_rel hv hr (ht.subst hb hf) (hu.subst hb hf),
        internalSetEval_rel (internalSetSubstitutionValues_assignment hn hb hε hv) hr ht hu]
      unfold InternalSetAtomicTruth
      rw [internalSetTermValue_subst ht hb hf hε hv,
        internalSetTermValue_subst hu hb hf hε hv]
    · intro n r t u hn hr ht hu k hk _hm hb hf v hv
      rw [internalSetSubstAt_nrel hk,
        internalSetEval_nrel hv hr (ht.subst hb hf) (hu.subst hb hf),
        internalSetEval_nrel (internalSetSubstitutionValues_assignment hn hb hε hv) hr ht hu]
      unfold InternalSetAtomicTruth
      rw [internalSetTermValue_subst ht hb hf hε hv,
        internalSetTermValue_subst hu hb hf hε hv]
    · intro n hn k hk _hm hb _hf v hv
      rw [internalSetSubstAt_verum hk]
      exact iff_of_true (internalSetEval_verum hv)
        (internalSetEval_verum (internalSetSubstitutionValues_assignment hn hb hε hv))
    · intro n _hn k hk _hm _hb _hf v _hv
      simp only [internalSetSubstAt_falsum hk, internalSetEval_falsum]
    · intro n p q hp hq ihp ihq k hk hm hb hf v hv
      rw [internalSetSubstAt_and hk,
        internalSetEval_and hv (hp.substAt hk hm hb hf) (hq.substAt hk hm hb hf),
        internalSetEval_and
          (internalSetSubstitutionValues_assignment hp.context_mem_omega hb hε hv) hp hq,
        ihp k hk hm hb hf v hv, ihq k hk hm hb hf v hv]
    · intro n p q hp hq ihp ihq k hk hm hb hf v hv
      rw [internalSetSubstAt_or hk,
        internalSetEval_or hv (hp.substAt hk hm hb hf) (hq.substAt hk hm hb hf),
        internalSetEval_or
          (internalSetSubstitutionValues_assignment hp.context_mem_omega hb hε hv) hp hq,
        ihp k hk hm hb hf v hv, ihq k hk hm hb hf v hv]
    · intro n p hn hp ih k hk hm hb hf v hv
      have hks := ω_succ_closed hk
      have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact ω_succ_closed hm
      have hbs : internalSetSubstBoundAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ succ n := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstBoundAt_succ Y m b f hk]
        exact internalSetBoundLift_mem_function hn hm hb
      have hfs : internalSetSubstFreeAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ X := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstFreeAt_succ Y m b f hk]
        exact internalSetShiftMap_mem_function hf
      have hForm := hp.substAt hks hms hbs hfs
      rw [internalSetSubstContextAt_succ Y m b f hk] at hForm
      rw [internalSetSubstAt_all hk, internalSetEval_all hv hForm,
        internalSetEval_all (internalSetSubstitutionValues_assignment hn hb hε hv) hp]
      apply forall_congr'
      intro a
      apply forall_congr'
      intro ha
      have hvs : IsInternalAssignment A
          (internalSetSubstContextAt Y m b f (succ k))
          (assignmentPrepend A (internalSetSubstContextAt Y m b f k) a v) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact hv.prepend ha
      have hChild := ih (succ k) hks hms hbs hfs _ hvs
      simpa only [internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk,
        internalSetSubstitutionValues_shiftMap hf hε hv ha,
        internalSetSubstitutionValues_boundLift hn hb hε hv ha] using hChild
    · intro n p hn hp ih k hk hm hb hf v hv
      have hks := ω_succ_closed hk
      have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact ω_succ_closed hm
      have hbs : internalSetSubstBoundAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ succ n := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstBoundAt_succ Y m b f hk]
        exact internalSetBoundLift_mem_function hn hm hb
      have hfs : internalSetSubstFreeAt Y m b f (succ k) ∈
          internalSetTerms Y (internalSetSubstContextAt Y m b f (succ k)) ^ X := by
        rw [internalSetSubstContextAt_succ Y m b f hk,
          internalSetSubstFreeAt_succ Y m b f hk]
        exact internalSetShiftMap_mem_function hf
      have hForm := hp.substAt hks hms hbs hfs
      rw [internalSetSubstContextAt_succ Y m b f hk] at hForm
      rw [internalSetSubstAt_exs hk, internalSetEval_exs hv hForm,
        internalSetEval_exs (internalSetSubstitutionValues_assignment hn hb hε hv) hp]
      apply exists_congr
      intro a
      apply and_congr_right
      intro ha
      have hvs : IsInternalAssignment A
          (internalSetSubstContextAt Y m b f (succ k))
          (assignmentPrepend A (internalSetSubstContextAt Y m b f k) a v) := by
        rw [internalSetSubstContextAt_succ Y m b f hk]
        exact hv.prepend ha
      have hChild := ih (succ k) hks hms hbs hfs _ hvs
      simpa only [internalSetSubstBoundAt_succ Y m b f hk,
        internalSetSubstFreeAt_succ Y m b f hk,
        internalSetSubstitutionValues_shiftMap hf hε hv ha,
        internalSetSubstitutionValues_boundLift hn hb hε hv ha] using hChild
  exact hAll k hk hm hb hf v hv

/-- Zero-depth native substitution semantics. The two pullback assignments
are genuine bounded graphs; no external assignment is implicitly lifted. -/
theorem internalSetEval_subst {A X n p Y m b f ε v : V}
    (hp : IsInternalSetFormula X n p) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ X)
    (hε : ε ∈ A ^ Y) (hv : IsInternalAssignment A m v) :
    InternalSetEval A Y ε v (internalSetSubst Y m b f p) ↔
      InternalSetEval A X (internalSetSubstitutionValues A ε v f)
        (internalSetSubstitutionValues A ε v b) p := by
  have h := internalSetEval_substAt (A := A) (ε := ε) (v := v)
    (Y := Y) (m := m) (b := b) (f := f) (k := 0)
    hp (zero_mem_ω : (0 : V) ∈ ω)
  simp only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] at h
  simpa only [internalSetSubst] using h hm hb hf hε hv
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionSupportQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- External rewriting compatibility on a supplied finite free support.
The native maps retain their actual domains and typing, but neither the
source-name membership nor the free action is prescribed at unused names.
In particular X may be a finite native context, or even the empty set. -/
structure IsInternalSetRewQuotationOn {ξ ζ : Type*} (D : Finset ξ) (X Y M : V)
    (sourceCode : ξ → V) (targetCode : ζ → V) {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (b f : V) : Prop where
  sourceNames : ∀ x ∈ D, sourceCode x ∈ X
  bound : b ∈ internalSetTerms Y M ^ (n : V)
  free : f ∈ internalSetTerms Y M ^ X
  bound_value : ∀ i : Fin n, b ‘ ((i : ℕ) : V) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.bvar i))
  free_value : ∀ x ∈ D, f ‘ (sourceCode x) =
    SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R (.fvar x))

theorem IsInternalSetRewQuotation.toOn {ξ ζ : Type*} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}
    (hR : IsInternalSetRewQuotation X Y M sourceCode targetCode R b f) (D : Finset ξ) :
    IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f :=
  ⟨fun x _ ↦ hR.sourceNames x, hR.bound, hR.free, hR.bound_value,
    fun x _ ↦ hR.free_value x⟩

namespace IsInternalSetRewQuotationOn
variable {ξ ζ : Type*} {D E : Finset ξ} {X Y M b f : V}
    {sourceCode : ξ → V} {targetCode : ζ → V} {n l : ℕ}
    {R : Rew ℒₛₑₜ ξ n ζ l}

/-- Restricting the external support imposes fewer compatibility conditions. -/
theorem restrict (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (hED : E ⊆ D) : IsInternalSetRewQuotationOn E X Y M sourceCode targetCode R b f :=
  ⟨fun x hx ↦ hR.sourceNames x (hED hx), hR.bound, hR.free, hR.bound_value,
    fun x hx ↦ hR.free_value x (hED hx)⟩

/-- Only free names actually occurring in the external term are needed. -/
theorem term [DecidableEq ξ]
    (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (t : Semiterm ℒₛₑₜ ξ n) (hSupport : t.freeVariables ⊆ D) :
    internalSetTermSubst b f
      (SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode sourceCode t) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (R t) := by
  cases t with
  | bvar i =>
    simpa only [quoteSetTerm_bvar, internalSetTermSubst_bvar] using hR.bound_value i
  | fvar x =>
    simpa only [quoteSetTerm_fvar, internalSetTermSubst_fvar] using
      hR.free_value x (hSupport (by simp))
  | func g _ => exact Empty.elim g

/-- Binder lifting preserves the same external free support. The bound
action is lifted at every index, and the free action only on D. -/
theorem q (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f)
    (hM : M ∈ (ω : V)) :
    IsInternalSetRewQuotationOn D X Y (succ M) sourceCode targetCode R.q
      (internalSetBoundLift Y M b) (internalSetShiftMap Y M f) := by
  refine ⟨hR.sourceNames,
    internalSetBoundLift_mem_function (ofNat_mem_ω n) hM hR.bound,
    internalSetShiftMap_mem_function hR.free, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [Fin.val_zero, cast_zero_def]
      rw [internalSetBoundLift_zero (ofNat_mem_ω n) hM hR.bound]
      simp only [Rew.q_bvar_zero, quoteSetTerm_bvar, Fin.val_zero, cast_zero_def]
    · change (internalSetBoundLift Y M b) ‘ (succ ((j : ℕ) : V)) = _
      rw [internalSetBoundLift_succ (i := ((j : ℕ) : V)) (ofNat_mem_ω n) hM hR.bound
        (by simpa only [SetSyntaxQuotation.natCode] using
          ((SetSyntaxQuotation.natCode_mem_iff (j : ℕ) n).mpr j.isLt)),
        hR.bound_value, internalSetTermShift_quoteTerm]
      simp only [Rew.q_bvar_succ]
  · intro x hx
    rw [internalSetShiftMap_value hR.free (hR.sourceNames x hx), hR.free_value x hx,
      internalSetTermShift_quoteTerm]
    simp only [Rew.q_fvar]


theorem at_zero (hR : IsInternalSetRewQuotationOn D X Y M sourceCode targetCode R b f) :
    IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y M b f 0)
      sourceCode targetCode R (internalSetSubstBoundAt Y M b f 0)
      (internalSetSubstFreeAt Y M b f 0) := by
  simpa only [internalSetSubstContextAt_zero, internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hR

theorem at_succ {m b₀ f₀ k : V}
    (hR : IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b₀ f₀ k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b₀ f₀ k)
      (internalSetSubstFreeAt Y m b₀ f₀ k))
    (hk : k ∈ (ω : V)) (hM : internalSetSubstContextAt Y m b₀ f₀ k ∈ (ω : V)) :
    IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b₀ f₀ (succ k))
      sourceCode targetCode R.q (internalSetSubstBoundAt Y m b₀ f₀ (succ k))
      (internalSetSubstFreeAt Y m b₀ f₀ (succ k)) := by
  rw [internalSetSubstContextAt_succ Y m b₀ f₀ hk,
    internalSetSubstBoundAt_succ Y m b₀ f₀ hk, internalSetSubstFreeAt_succ Y m b₀ f₀ hk]
  exact hR.q hM

end IsInternalSetRewQuotationOn


/-- Local-support quotation compatibility at any native binder depth.
External structural induction proves this quotation bridge only; native
substitution itself is already defined uniformly on all internal codes. -/
theorem internalSetSubstAt_quoteFormula_on {ξ ζ : Type*} [DecidableEq ξ]
    (sourceCode : ξ → V) (targetCode : ζ → V) {D : Finset ξ}
    {X Y m b f k : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotationOn D X Y (internalSetSubstContextAt Y m b f k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k))
    (φ : Semiformula ℒₛₑₜ ξ n) (hSupport : φ.freeVariables ⊆ D) :
    internalSetSubstAt Y m b f k
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  induction φ generalizing l k with
  | rel r v =>
    have hTerms (i) := hR.term (v i) (fun x hx ↦
      hSupport (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    cases r <;> simp only [Semiformula.rew_rel, quoteSetFormula_rel,
      internalSetSubstAt_rel hk, hTerms]
  | nrel r v =>
    have hTerms (i) := hR.term (v i) (fun x hx ↦
      hSupport (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩))
    cases r <;> simp only [Semiformula.rew_nrel, quoteSetFormula_nrel,
      internalSetSubstAt_nrel hk, hTerms]
  | verum =>
    change internalSetSubstAt Y m b f k internalSetVerum = internalSetVerum
    exact internalSetSubstAt_verum hk
  | falsum =>
    change internalSetSubstAt Y m b f k internalSetFalsum = internalSetFalsum
    exact internalSetSubstAt_falsum hk
  | and φ ψ ihφ ihψ =>
    change internalSetSubstAt Y m b f k (internalSetAnd _ _) = internalSetAnd _ _
    rw [internalSetSubstAt_and hk,
      ihφ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_left _ hx)),
      ihψ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_right _ hx))]
    rfl
  | or φ ψ ihφ ihψ =>
    change internalSetSubstAt Y m b f k (internalSetOr _ _) = internalSetOr _ _
    rw [internalSetSubstAt_or hk,
      ihφ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_left _ hx)),
      ihψ R hk hm hR (fun _ hx ↦ hSupport (Finset.mem_union_right _ hx))]
    rfl
  | all φ ih =>
    change internalSetSubstAt Y m b f k (internalSetAll _) = internalSetAll _
    rw [internalSetSubstAt_all hk]
    have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
      rw [internalSetSubstContextAt_succ Y m b f hk]
      exact ω_succ_closed hm
    exact congrArg internalSetAll
      (ih R.q (ω_succ_closed hk) hms (hR.at_succ hk hm) hSupport)
  | exs φ ih =>
    change internalSetSubstAt Y m b f k (internalSetExs _) = internalSetExs _
    rw [internalSetSubstAt_exs hk]
    have hms : internalSetSubstContextAt Y m b f (succ k) ∈ (ω : V) := by
      rw [internalSetSubstContextAt_succ Y m b f hk]
      exact ω_succ_closed hm
    exact congrArg internalSetExs
      (ih R.q (ω_succ_closed hk) hms (hR.at_succ hk hm) hSupport)

/-- Finite-context substitution needs agreement only on actual free names.
There is no native graph assumption for an arbitrary external function. -/
theorem internalSetSubst_quoteFormula_on {ξ ζ : Type*} [DecidableEq ξ]
    (sourceCode : ξ → V) (targetCode : ζ → V) {D : Finset ξ}
    {X Y m b f : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hm : m ∈ (ω : V))
    (hR : IsInternalSetRewQuotationOn D X Y m sourceCode targetCode R b f)
    (φ : Semiformula ℒₛₑₜ ξ n) (hSupport : φ.freeVariables ⊆ D) :
    internalSetSubst Y m b f
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) :=
  internalSetSubstAt_quoteFormula_on sourceCode targetCode R zero_mem_ω
    (by simpa only [internalSetSubstContextAt_zero] using hm) hR.at_zero φ hSupport
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionAgreement -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Two typed substitution actions agree only on the source variables
being tested. Their free-map domains, target name sets and target bound
contexts may differ. This is a semantic predicate, not a bounded matrix. -/
def InternalSetSubstMapsAgreeOn
    (X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V) : Prop :=
  m₁ ∈ (ω : V) ∧ m₂ ∈ (ω : V) ∧
    b₁ ∈ internalSetTerms Y₁ m₁ ^ n ∧ b₂ ∈ internalSetTerms Y₂ m₂ ^ n ∧
    f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁ ∧ f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂ ∧
    X ⊆ D₁ ∧ X ⊆ D₂ ∧
    (∀ i ∈ n, b₁ ‘ i = b₂ ‘ i) ∧ ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x

theorem InternalSetSubstMapsAgreeOn.q
    {X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V}
    (h : InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂)
    (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsAgreeOn X (succ n)
      Y₁ (succ m₁) (internalSetBoundLift Y₁ m₁ b₁) (internalSetShiftMap Y₁ m₁ f₁) D₁
      Y₂ (succ m₂) (internalSetBoundLift Y₂ m₂ b₂) (internalSetShiftMap Y₂ m₂ f₂) D₂ := by
  obtain ⟨hm₁,hm₂,hb₁,hb₂,hf₁,hf₂,hX₁,hX₂,hb,hf⟩ := h
  obtain ⟨hb₁',hb₂',hb'⟩ := internalSetBoundLift_agree_on hn hm₁ hm₂ hb₁ hb₂ hb
  obtain ⟨hf₁',hf₂',hf'⟩ := internalSetShiftMap_agree_on hf₁ hf₂ hX₁ hX₂ hf
  exact ⟨ω_succ_closed hm₁,ω_succ_closed hm₂,hb₁',hb₂',hf₁',hf₂',hX₁,hX₂,hb',hf'⟩

theorem InternalSetSubstMapsAgreeOn.term
    {X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ t : V}
    (h : InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂)
    (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b₁ f₁ t = internalSetTermSubst b₂ f₂ t := by
  exact internalSetTermSubst_eq_of_agree ht h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2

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

private def mapsAgreeAt
    (X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l : V) : Prop :=
  InternalSetSubstMapsAgreeOn X n
    Y₁ (internalSetSubstContextAt Y₁ m₁ b₁ f₁ k)
      (internalSetSubstBoundAt Y₁ m₁ b₁ f₁ k) (internalSetSubstFreeAt Y₁ m₁ b₁ f₁ k) D₁
    Y₂ (internalSetSubstContextAt Y₂ m₂ b₂ f₂ l)
      (internalSetSubstBoundAt Y₂ m₂ b₂ f₂ l) (internalSetSubstFreeAt Y₂ m₂ b₂ f₂ l) D₂

private instance mapsAgreeAt_parameter_definable
    (X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V) :
    ℒₛₑₜ-relation₃[V] (mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂) := by
  unfold mapsAgreeAt InternalSetSubstMapsAgreeOn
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
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef


/-- Native formula induction propagates current action agreement through
all binders, at independently chosen native natural depths. No external
quotation, enumeration, standardness or HF assumption is involved. -/
theorem internalSetSubstAt_eq_of_agree
    {X n p Y₁ m₁ b₁ f₁ Y₂ m₂ b₂ f₂ k l D₁ D₂ : V}
    (hp : IsInternalSetFormula X n p) (hk : k ∈ (ω : V)) (hl : l ∈ (ω : V))
    (hAgree : InternalSetSubstMapsAgreeOn X n
      Y₁ (internalSetSubstContextAt Y₁ m₁ b₁ f₁ k)
        (internalSetSubstBoundAt Y₁ m₁ b₁ f₁ k) (internalSetSubstFreeAt Y₁ m₁ b₁ f₁ k) D₁
      Y₂ (internalSetSubstContextAt Y₂ m₂ b₂ f₂ l)
        (internalSetSubstBoundAt Y₂ m₂ b₂ f₂ l) (internalSetSubstFreeAt Y₂ m₂ b₂ f₂ l) D₂) :
    internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p := by
  have hAll : ∀ k ∈ (ω : V), ∀ l ∈ (ω : V),
      mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l →
        internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p := by
    refine hp.induction
      (fun n p ↦ ∀ k ∈ (ω : V), ∀ l ∈ (ω : V),
        mapsAgreeAt X Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ n k l →
          internalSetSubstAt Y₁ m₁ b₁ f₁ k p = internalSetSubstAt Y₂ m₂ b₂ f₂ l p)
      (by zdef) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n r t u _hn _hr ht hu k hk l hl h
      rw [internalSetSubstAt_rel hk,internalSetSubstAt_rel hl,
        InternalSetSubstMapsAgreeOn.term h ht,InternalSetSubstMapsAgreeOn.term h hu]
    · intro n r t u _hn _hr ht hu k hk l hl h
      rw [internalSetSubstAt_nrel hk,internalSetSubstAt_nrel hl,
        InternalSetSubstMapsAgreeOn.term h ht,InternalSetSubstMapsAgreeOn.term h hu]
    · intro n _hn k hk l hl _h
      rw [internalSetSubstAt_verum hk,internalSetSubstAt_verum hl]
    · intro n _hn k hk l hl _h
      rw [internalSetSubstAt_falsum hk,internalSetSubstAt_falsum hl]
    · intro n p q _hp _hq ihp ihq k hk l hl h
      rw [internalSetSubstAt_and hk,internalSetSubstAt_and hl,ihp k hk l hl h,ihq k hk l hl h]
    · intro n p q _hp _hq ihp ihq k hk l hl h
      rw [internalSetSubstAt_or hk,internalSetSubstAt_or hl,ihp k hk l hl h,ihq k hk l hl h]
    · intro n p hn _hp ih k hk l hl h
      rw [internalSetSubstAt_all hk,internalSetSubstAt_all hl]
      apply congrArg internalSetAll
      apply ih (succ k) (ω_succ_closed hk) (succ l) (ω_succ_closed hl)
      dsimp only [mapsAgreeAt]
      rw [internalSetSubstContextAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstBoundAt_succ Y₁ m₁ b₁ f₁ hk,internalSetSubstFreeAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstContextAt_succ Y₂ m₂ b₂ f₂ hl,
        internalSetSubstBoundAt_succ Y₂ m₂ b₂ f₂ hl,internalSetSubstFreeAt_succ Y₂ m₂ b₂ f₂ hl]
      exact InternalSetSubstMapsAgreeOn.q h hn
    · intro n p hn _hp ih k hk l hl h
      rw [internalSetSubstAt_exs hk,internalSetSubstAt_exs hl]
      apply congrArg internalSetExs
      apply ih (succ k) (ω_succ_closed hk) (succ l) (ω_succ_closed hl)
      dsimp only [mapsAgreeAt]
      rw [internalSetSubstContextAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstBoundAt_succ Y₁ m₁ b₁ f₁ hk,internalSetSubstFreeAt_succ Y₁ m₁ b₁ f₁ hk,
        internalSetSubstContextAt_succ Y₂ m₂ b₂ f₂ hl,
        internalSetSubstBoundAt_succ Y₂ m₂ b₂ f₂ hl,internalSetSubstFreeAt_succ Y₂ m₂ b₂ f₂ hl]
      exact InternalSetSubstMapsAgreeOn.q h hn
  exact hAll k hk l hl hAgree

/-- The zero-depth native action-congruence theorem. Agreement is
required only on the source context, not on unused free-map entries.
Both target carriers and target natural contexts may be different. -/
theorem internalSetSubst_eq_of_agree
    {X n p Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ : V}
    (hp : IsInternalSetFormula X n p)
    (hm₁ : m₁ ∈ (ω : V)) (hm₂ : m₂ ∈ (ω : V))
    (hb₁ : b₁ ∈ internalSetTerms Y₁ m₁ ^ n)
    (hb₂ : b₂ ∈ internalSetTerms Y₂ m₂ ^ n)
    (hf₁ : f₁ ∈ internalSetTerms Y₁ m₁ ^ D₁)
    (hf₂ : f₂ ∈ internalSetTerms Y₂ m₂ ^ D₂)
    (hX₁ : X ⊆ D₁) (hX₂ : X ⊆ D₂)
    (hb : ∀ i ∈ n, b₁ ‘ i = b₂ ‘ i)
    (hf : ∀ x ∈ X, f₁ ‘ x = f₂ ‘ x) :
    internalSetSubst Y₁ m₁ b₁ f₁ p = internalSetSubst Y₂ m₂ b₂ f₂ p := by
  apply internalSetSubstAt_eq_of_agree hp zero_mem_ω zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using
      (show InternalSetSubstMapsAgreeOn X n Y₁ m₁ b₁ f₁ D₁ Y₂ m₂ b₂ f₂ D₂ from
        ⟨hm₁,hm₂,hb₁,hb₂,hf₁,hf₂,hX₁,hX₂,hb,hf⟩)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- On quotations of external formulas, native substitution agrees
literally with external rewriting. The induction here concerns external
syntax only: the native operation and its semantic law already cover
all native codes by internal recursion and induction.

The native target context need not equal the external target arity:
only the supplied maps' typing and pointwise quotation compatibility
are used. The binder depth is any internal natural number. -/
theorem internalSetSubstAt_quoteFormula {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {X Y m b f k : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hk : k ∈ (ω : V))
    (hm : internalSetSubstContextAt Y m b f k ∈ (ω : V))
    (hR : IsInternalSetRewQuotation X Y (internalSetSubstContextAt Y m b f k)
      sourceCode targetCode R (internalSetSubstBoundAt Y m b f k)
        (internalSetSubstFreeAt Y m b f k))
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetSubstAt Y m b f k
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  classical
  exact internalSetSubstAt_quoteFormula_on sourceCode targetCode R hk hm
    (hR.toOn φ.freeVariables) φ (fun _ hx ↦ hx)

/-- The usual depth-zero quotation bridge, with explicit native maps
rather than an implicit graph for an arbitrary external free-variable map. -/
theorem internalSetSubst_quoteFormula {ξ ζ : Type*}
    (sourceCode : ξ → V) (targetCode : ζ → V) {X Y m b f : V} {n l : ℕ}
    (R : Rew ℒₛₑₜ ξ n ζ l) (hm : m ∈ (ω : V))
    (hR : IsInternalSetRewQuotation X Y m sourceCode targetCode R b f)
    (φ : Semiformula ℒₛₑₜ ξ n) :
    internalSetSubst Y m b f
      (SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode sourceCode φ) =
      SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
        SetSyntaxQuotation.setRelCode targetCode (R ▹ φ) := by
  classical
  exact internalSetSubst_quoteFormula_on sourceCode targetCode R hm
    (hR.toOn φ.freeVariables) φ (fun _ hx ↦ hx)
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionComposition -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pointwise composition on the variables read by a native term is
enough for equality of the raw term actions. -/
theorem internalSetTermSubst_comp {X n t b₁ f₁ b₂ f₂ b₃ f₃ : V}
    (ht : IsInternalSetTerm X n t)
    (hb : ∀ i ∈ n, internalSetTermSubst b₂ f₂ (b₁ ‘ i) = b₃ ‘ i)
    (hf : ∀ x ∈ X, internalSetTermSubst b₂ f₂ (f₁ ‘ x) = f₃ ‘ x) :
    internalSetTermSubst b₂ f₂ (internalSetTermSubst b₁ f₁ t) =
      internalSetTermSubst b₃ f₃ t := by
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · simpa only [internalSetTermSubst_bvar] using hb i hi
  · simpa only [internalSetTermSubst_fvar] using hf x hx

/-- Term substitution under one binder commutes with bound-index shift.
The outer free map may be defined on a larger set than the used names. -/
theorem internalSetTermSubst_lift_shift {X n t Y m b f D : V}
    (ht : IsInternalSetTerm X n t) (hm : m ∈ (ω : V))
    (hb : b ∈ internalSetTerms Y m ^ n) (hf : f ∈ internalSetTerms Y m ^ D)
    (hXD : X ⊆ D) :
    internalSetTermSubst (internalSetBoundLift Y m b) (internalSetShiftMap Y m f)
        (internalSetTermShift t) = internalSetTermShift (internalSetTermSubst b f t) := by
  have hn := ht.1
  rcases ht.2 with ⟨i,hi,rfl⟩ | ⟨x,hx,rfl⟩
  · rw [internalSetTermShift_bvar,internalSetTermSubst_bvar,
      internalSetBoundLift_succ hn hm hb hi,internalSetTermSubst_bvar]
  · rw [internalSetTermShift_fvar,internalSetTermSubst_fvar,
      internalSetShiftMap_value hf (hXD x hx),internalSetTermSubst_fvar]

/-- Inner, outer and composite typed actions agree by actual term
composition on the tested source support. Free domains may be larger;
outer and composite target contexts l,r need not be equal. -/
def InternalSetSubstMapsComposeOn
    (X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V) : Prop :=
  m ∈ (ω : V) ∧ l ∈ (ω : V) ∧ r ∈ (ω : V) ∧
    b₁ ∈ internalSetTerms Y m ^ n ∧ f₁ ∈ internalSetTerms Y m ^ D₁ ∧
    b₂ ∈ internalSetTerms Z l ^ m ∧ f₂ ∈ internalSetTerms Z l ^ D₂ ∧
    b₃ ∈ internalSetTerms Z r ^ n ∧ f₃ ∈ internalSetTerms Z r ^ D₃ ∧
    X ⊆ D₁ ∧ Y ⊆ D₂ ∧ X ⊆ D₃ ∧
    (∀ i ∈ n, internalSetTermSubst b₂ f₂ (b₁ ‘ i) = b₃ ‘ i) ∧
      ∀ x ∈ X, internalSetTermSubst b₂ f₂ (f₁ ‘ x) = f₃ ‘ x

theorem InternalSetSubstMapsComposeOn.term
    {X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ t : V}
    (h : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃)
    (ht : IsInternalSetTerm X n t) :
    internalSetTermSubst b₂ f₂ (internalSetTermSubst b₁ f₁ t) =
      internalSetTermSubst b₃ f₃ t := by
  obtain ⟨_hm,_hl,_hr,_hb₁,_hf₁,_hb₂,_hf₂,_hb₃,_hf₃,_hX₁,_hY₂,_hX₃,hb,hf⟩ := h
  exact internalSetTermSubst_comp ht hb hf

/-- Composition is stable under one native binder. The only variable
case distinction is the native zero/successor decomposition of succ n. -/
theorem InternalSetSubstMapsComposeOn.q
    {X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V}
    (h : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃)
    (hn : n ∈ (ω : V)) :
    InternalSetSubstMapsComposeOn X (succ n) Y (succ m)
      (internalSetBoundLift Y m b₁) (internalSetShiftMap Y m f₁) D₁
      Z (succ l) (internalSetBoundLift Z l b₂) (internalSetShiftMap Z l f₂) D₂
      (succ r) (internalSetBoundLift Z r b₃) (internalSetShiftMap Z r f₃) D₃ := by
  obtain ⟨hm,hl,hr,hb₁,hf₁,hb₂,hf₂,hb₃,hf₃,hX₁,hY₂,hX₃,hb,hf⟩ := h
  refine ⟨ω_succ_closed hm,ω_succ_closed hl,ω_succ_closed hr,
    internalSetBoundLift_mem_function hn hm hb₁,internalSetShiftMap_mem_function hf₁,
    internalSetBoundLift_mem_function hm hl hb₂,internalSetShiftMap_mem_function hf₂,
    internalSetBoundLift_mem_function hn hr hb₃,internalSetShiftMap_mem_function hf₃,
    hX₁,hY₂,hX₃,?_,?_⟩
  · intro i hi
    rcases internalAssignmentIndex_cases hn hi with rfl | ⟨j,hj,rfl⟩
    · rw [internalSetBoundLift_zero hn hm hb₁,internalSetTermSubst_bvar,
        internalSetBoundLift_zero hm hl hb₂,internalSetBoundLift_zero hn hr hb₃]
    · have ht : IsInternalSetTerm Y m (b₁ ‘ j) :=
        mem_internalSetTerms.mp (range_subset_of_mem_function hb₁ _ (value_mem_range hb₁ hj))
      rw [internalSetBoundLift_succ hn hm hb₁ hj,internalSetBoundLift_succ hn hr hb₃ hj,
        internalSetTermSubst_lift_shift ht hl hb₂ hf₂ hY₂,hb j hj]
  · intro x hx
    have ht : IsInternalSetTerm Y m (f₁ ‘ x) :=
      mem_internalSetTerms.mp (range_subset_of_mem_function hf₁ _
        (value_mem_range hf₁ (hX₁ x hx)))
    rw [internalSetShiftMap_value hf₁ (hX₁ x hx),internalSetShiftMap_value hf₃ (hX₃ x hx),
      internalSetTermSubst_lift_shift ht hl hb₂ hf₂ hY₂,hf x hx]

private def mapsComposeAt
    (X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k : V) : Prop :=
  InternalSetSubstMapsComposeOn X n Y
    (internalSetSubstContextAt Y m b₁ f₁ i)
    (internalSetSubstBoundAt Y m b₁ f₁ i) (internalSetSubstFreeAt Y m b₁ f₁ i) D₁
    Z (internalSetSubstContextAt Z l b₂ f₂ j)
    (internalSetSubstBoundAt Z l b₂ f₂ j) (internalSetSubstFreeAt Z l b₂ f₂ j) D₂
    (internalSetSubstContextAt Z r b₃ f₃ k)
    (internalSetSubstBoundAt Z r b₃ f₃ k) (internalSetSubstFreeAt Z r b₃ f₃ k) D₃

private instance mapsComposeAt_parameter_definable
    (X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V) :
    ℒₛₑₜ-relation₄[V] (mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃) := by
  unfold mapsComposeAt InternalSetSubstMapsComposeOn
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
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  apply Language.Definable.and
  · zdef
  · zdef


/-- Fusion at independently chosen native natural depths. The pointwise
composition invariant is tested on the actual lifted states. -/
theorem internalSetSubstAt_comp
    {X n p Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ i j k : V}
    (hp : IsInternalSetFormula X n p)
    (hi : i ∈ (ω : V)) (hj : j ∈ (ω : V)) (hk : k ∈ (ω : V))
    (hCompose : InternalSetSubstMapsComposeOn X n Y
      (internalSetSubstContextAt Y m b₁ f₁ i)
      (internalSetSubstBoundAt Y m b₁ f₁ i) (internalSetSubstFreeAt Y m b₁ f₁ i) D₁
      Z (internalSetSubstContextAt Z l b₂ f₂ j)
      (internalSetSubstBoundAt Z l b₂ f₂ j) (internalSetSubstFreeAt Z l b₂ f₂ j) D₂
      (internalSetSubstContextAt Z r b₃ f₃ k)
      (internalSetSubstBoundAt Z r b₃ f₃ k) (internalSetSubstFreeAt Z r b₃ f₃ k) D₃) :
    internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
      internalSetSubstAt Z r b₃ f₃ k p := by
  have hAll : ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), ∀ k ∈ (ω : V),
      mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k →
        internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
          internalSetSubstAt Z r b₃ f₃ k p := by
    refine hp.induction
      (fun n p ↦ ∀ i ∈ (ω : V), ∀ j ∈ (ω : V), ∀ k ∈ (ω : V),
        mapsComposeAt X Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ n i j k →
          internalSetSubstAt Z l b₂ f₂ j (internalSetSubstAt Y m b₁ f₁ i p) =
            internalSetSubstAt Z r b₃ f₃ k p) (by zdef)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro n a t u _hn _ha ht hu i hi j hj k hk h
      rw [internalSetSubstAt_rel hi,internalSetSubstAt_rel hj,internalSetSubstAt_rel hk,
        InternalSetSubstMapsComposeOn.term h ht,InternalSetSubstMapsComposeOn.term h hu]
    · intro n a t u _hn _ha ht hu i hi j hj k hk h
      rw [internalSetSubstAt_nrel hi,internalSetSubstAt_nrel hj,internalSetSubstAt_nrel hk,
        InternalSetSubstMapsComposeOn.term h ht,InternalSetSubstMapsComposeOn.term h hu]
    · intro n _hn i hi j hj k hk _h
      rw [internalSetSubstAt_verum hi,internalSetSubstAt_verum hj,internalSetSubstAt_verum hk]
    · intro n _hn i hi j hj k hk _h
      rw [internalSetSubstAt_falsum hi,internalSetSubstAt_falsum hj,internalSetSubstAt_falsum hk]
    · intro n p q _hp _hq ihp ihq i hi j hj k hk h
      rw [internalSetSubstAt_and hi,internalSetSubstAt_and hj,internalSetSubstAt_and hk,
        ihp i hi j hj k hk h,ihq i hi j hj k hk h]
    · intro n p q _hp _hq ihp ihq i hi j hj k hk h
      rw [internalSetSubstAt_or hi,internalSetSubstAt_or hj,internalSetSubstAt_or hk,
        ihp i hi j hj k hk h,ihq i hi j hj k hk h]
    · intro n p hn _hp ih i hi j hj k hk h
      rw [internalSetSubstAt_all hi,internalSetSubstAt_all hj,internalSetSubstAt_all hk]
      apply congrArg internalSetAll
      apply ih (succ i) (ω_succ_closed hi) (succ j) (ω_succ_closed hj) (succ k) (ω_succ_closed hk)
      dsimp only [mapsComposeAt]
      rw [internalSetSubstContextAt_succ Y m b₁ f₁ hi,
        internalSetSubstBoundAt_succ Y m b₁ f₁ hi,internalSetSubstFreeAt_succ Y m b₁ f₁ hi,
        internalSetSubstContextAt_succ Z l b₂ f₂ hj,
        internalSetSubstBoundAt_succ Z l b₂ f₂ hj,internalSetSubstFreeAt_succ Z l b₂ f₂ hj,
        internalSetSubstContextAt_succ Z r b₃ f₃ hk,
        internalSetSubstBoundAt_succ Z r b₃ f₃ hk,internalSetSubstFreeAt_succ Z r b₃ f₃ hk]
      exact InternalSetSubstMapsComposeOn.q h hn
    · intro n p hn _hp ih i hi j hj k hk h
      rw [internalSetSubstAt_exs hi,internalSetSubstAt_exs hj,internalSetSubstAt_exs hk]
      apply congrArg internalSetExs
      apply ih (succ i) (ω_succ_closed hi) (succ j) (ω_succ_closed hj) (succ k) (ω_succ_closed hk)
      dsimp only [mapsComposeAt]
      rw [internalSetSubstContextAt_succ Y m b₁ f₁ hi,
        internalSetSubstBoundAt_succ Y m b₁ f₁ hi,internalSetSubstFreeAt_succ Y m b₁ f₁ hi,
        internalSetSubstContextAt_succ Z l b₂ f₂ hj,
        internalSetSubstBoundAt_succ Z l b₂ f₂ hj,internalSetSubstFreeAt_succ Z l b₂ f₂ hj,
        internalSetSubstContextAt_succ Z r b₃ f₃ hk,
        internalSetSubstBoundAt_succ Z r b₃ f₃ hk,internalSetSubstFreeAt_succ Z r b₃ f₃ hk]
      exact InternalSetSubstMapsComposeOn.q h hn
  exact hAll i hi j hj k hk hCompose

/-- Zero-depth fusion follows from the same native lifted-state theorem. -/
theorem internalSetSubst_comp
    {X n p Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃ : V}
    (hp : IsInternalSetFormula X n p)
    (hCompose : InternalSetSubstMapsComposeOn X n Y m b₁ f₁ D₁ Z l b₂ f₂ D₂ r b₃ f₃ D₃) :
    internalSetSubst Z l b₂ f₂ (internalSetSubst Y m b₁ f₁ p) = internalSetSubst Z r b₃ f₃ p := by
  apply internalSetSubstAt_comp hp zero_mem_ω zero_mem_ω zero_mem_ω
  simpa only [internalSetSubstContextAt_zero,internalSetSubstBoundAt_zero,
    internalSetSubstFreeAt_zero] using hCompose
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundSubstitutionQuotation -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A finite external tuple of replacement terms has a canonical native
graph. Only this finite tuple is quoted; no native graph for an arbitrary
external infinite map is presumed. -/
noncomputable def quoteInternalBoundSubstitution {ζ : Type*}
    (targetCode : ζ → V) (Y : V) {n l : ℕ}
    (u : Fin n → Semiterm ℒₛₑₜ ζ l) : V :=
  quoteInternalAssignment (internalSetTerms Y (l : V))
    (fun i ↦ SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (u i))

/-- The canonical graph has exactly the native quoted source context as
domain, even when the source tuple is empty. -/
theorem quoteInternalBoundSubstitution_mem_function {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) :
    quoteInternalBoundSubstitution targetCode Y u ∈ internalSetTerms Y (l : V) ^ (n : V) := by
  exact (quoteInternalAssignment_valid _
    (fun i ↦ mem_internalSetTerms.mpr
      (IsInternalSetTerm.quoteTerm targetCode hNames (u i)))).2

theorem quoteInternalBoundSubstitution_value {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) (i : Fin n) :
    (quoteInternalBoundSubstitution targetCode Y u) ‘ ((i : ℕ) : V) =
      SetSyntaxQuotation.quoteTerm SetSyntaxQuotation.setFuncCode targetCode (u i) :=
  quoteInternalAssignment_value _
    (fun j ↦ mem_internalSetTerms.mpr
      (IsInternalSetTerm.quoteTerm targetCode hNames (u j))) i

/-- Semisentence rewriting by a finite bound tuple has an explicit native
representation. The source has no free names, so its free map is empty. -/
theorem quoteInternalBoundSubstitution_certificate_embSubsts {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) :
    IsInternalSetRewQuotation (∅ : V) Y (l : V) (Empty.elim : Empty → V) targetCode
      (Rew.embSubsts u) (quoteInternalBoundSubstitution targetCode Y u) (∅ : V) := by
  refine ⟨?_, quoteInternalBoundSubstitution_mem_function targetCode hNames u,
    (IsInternalAssignment.empty (internalSetTerms Y (l : V))).2, ?_, ?_⟩
  · intro x
    exact Empty.elim x
  · intro i
    simpa only [Rew.embSubsts_bvar] using
      quoteInternalBoundSubstitution_value targetCode hNames u i
  · intro x
    exact Empty.elim x


/-- Actual native capture-avoiding substitution commutes with rewriting
an external semisentence by any finite tuple of replacement terms. The
replacement terms may have free names in the explicitly supplied Y. -/
theorem internalSetSubst_quoteSetSemisentence_embSubsts {ζ : Type*}
    (targetCode : ζ → V) {Y : V} (hNames : ∀ x, targetCode x ∈ Y)
    {n l : ℕ} (u : Fin n → Semiterm ℒₛₑₜ ζ l) (φ : Semisentence ℒₛₑₜ n) :
    internalSetSubst Y (l : V) (quoteInternalBoundSubstitution targetCode Y u) (∅ : V)
      (SetSyntaxQuotation.quoteSetSemisentence (V := V) φ) =
        SetSyntaxQuotation.quoteFormula SetSyntaxQuotation.setFuncCode
          SetSyntaxQuotation.setRelCode targetCode (Rew.embSubsts u ▹ φ) := by
  simpa only [SetSyntaxQuotation.quoteSetSemisentence] using
    internalSetSubst_quoteFormula (Empty.elim : Empty → V) targetCode (Rew.embSubsts u)
      (ofNat_mem_ω l) (quoteInternalBoundSubstitution_certificate_embSubsts targetCode hNames u) φ
end
end FFL.FirstOrder.SetTheory
