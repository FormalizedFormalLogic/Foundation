module

public import Foundation.FirstOrder.SetTheory.Constructible.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski

/-!
# Elementary Set Collapse and Ordinals

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### ElementarySetCollapse -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {n : ℕ}

/-- Native elementarity entails elementarity for every fixed external
formula and actual finite parameter tuple. The tuple is the same set
graph on both carriers; no external enumeration of native codes is used. -/
theorem IsInternalSetElementarySubset.evalInSet_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    evalInSet X e Empty.elim φ ↔ evalInSet A e Empty.elim φ := by
  have heA : ∀ i, e i ∈ A := fun i ↦ hX.1 _ (he i)
  have hTuple : quoteInternalAssignment X e = quoteInternalAssignment A e :=
    (quoteNativeTuple_eq_quoteInternalAssignment e he).symm.trans
      (quoteNativeTuple_eq_quoteInternalAssignment e heA)
  have hNative := hX.2 (n : V) (SetSyntaxQuotation.quoteSetSemisentence φ)
    (isInternalSetFormula_quoteSetSemisentence (∅ : V) φ)
    (quoteInternalAssignment X e) (quoteInternalAssignment_valid e he)
  exact (internalSetEval_quoteSetSemisentence_iff X φ e he).symm.trans
    (hNative.trans (by
      rw [hTuple]
      exact internalSetEval_quoteSetSemisentence_iff A φ e heA))

/-- An elementary subset of a transitive set is extensional for its
induced membership relation, even though it need not be transitive. -/
theorem IsInternalSetElementarySubset.isExtensional {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) :
    IsExtensionalClass (fun x : V ↦ x ∈ X) := by
  intro x hx y hy hEq
  let φ : Semisentence ℒₛₑₜ 2 := ∀¹
    ((.rel Language.Set.Rel.mem ![#0, #1]) 🡘 (.rel Language.Set.Rel.mem ![#0, #2]))
  have hTest (B : V) : evalInSet B ![x, y] Empty.elim φ ↔
      ∀ z ∈ B, (z ∈ x ↔ z ∈ y) := by
    simp [φ, Semiformula.iff_eq, evalInSet_all_iff, evalInSet_and_iff, evalInSet_or_iff,
      evalInSet_rel_iff, evalInSet_nrel_iff, Semiformula.eval_rel,
      Semiformula.eval_nrel, rel_mem_iff, ← imp_iff_not_or,
      ← iff_iff_implies_and_implies]
  have hEqA : ∀ z ∈ A, (z ∈ x ↔ z ∈ y) := (hTest A).mp
    ((hX.evalInSet_iff φ ![x, y] (by
      intro i
      exact Fin.cases hx (fun j ↦ Fin.cases hy (fun j ↦ Fin.elim0 j) j) i)).mp
        ((hTest X).mpr hEq))
  apply mem_ext
  intro z
  exact ⟨fun hz ↦ (hEqA z (hA.transitive x (hX.1 x hx) z hz)).mp hz,
    fun hz ↦ (hEqA z (hA.transitive y (hX.1 y hy) z hz)).mpr hz⟩

/-- The canonical membership collapse map of a set. It is defined even
without extensionality; that hypothesis is needed only for injectivity. -/
noncomputable def setMembershipCollapseMap (X : V) : V → V :=
  transitiveCollapse (fun x : V ↦ x ∈ X) (fun y x : V ↦ y ∈ x)
    (by zdef) (by zdef)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by zdef))

instance setMembershipCollapseMap.definable (X : V) :
    ℒₛₑₜ-function₁[V] (setMembershipCollapseMap X) :=
  transitiveCollapse.definable _ _ _ _ _

/-- Replacement realizes the image of the membership collapse as an
actual set, not merely the definable image class. -/
noncomputable def setMembershipCollapse (X : V) : V :=
  range (classFunctionRestriction (setMembershipCollapseMap X)
    (setMembershipCollapseMap.definable X) X)

@[simp] theorem mem_setMembershipCollapse {X z : V} :
    z ∈ setMembershipCollapse X ↔ ∃ x ∈ X, setMembershipCollapseMap X x = z := by
  simp only [setMembershipCollapse, mem_range_iff, kpair_mem_classFunctionRestriction,
    eq_comm]

theorem setMembershipCollapse_isTransitive (X : V) :
    IsTransitive (setMembershipCollapse X) := by
  constructor
  intro z hz w hw
  obtain ⟨x, hx, rfl⟩ := mem_setMembershipCollapse.mp hz
  obtain ⟨y, hy, _, he⟩ := (mem_transitiveCollapse _ _ _ _ _ hx).mp hw
  exact mem_setMembershipCollapse.mpr ⟨y, hy, he.symm⟩

/-- Set-sized Mostowski collapse with its canonical map. No choice is
needed, and the source need only be extensional, not transitive. -/
theorem setMembershipCollapse_isClassMembershipIso (X : V)
    (hExt : IsExtensionalClass (fun x : V ↦ x ∈ X)) :
    IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun z : V ↦ z ∈ setMembershipCollapse X) (setMembershipCollapseMap X) := by
  have hIso := transitiveCollapse_isClassMembershipIso
    (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y) (by zdef) (by zdef)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by zdef)) hExt
  refine ⟨?_, ?_, hIso.injective, hIso.mem_iff⟩
  · intro x hx
    exact mem_setMembershipCollapse.mpr ⟨x, hx, rfl⟩
  · intro z hz
    exact mem_setMembershipCollapse.mp hz

/-- In particular, a native elementary subset of any transitive set has
a canonical isomorphism onto an actual transitive set. Identifying that
set with an initial constructible stage is a separate condensation step. -/
theorem IsInternalSetElementarySubset.collapse_isClassMembershipIso {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) :
    IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun z : V ↦ z ∈ setMembershipCollapse X) (setMembershipCollapseMap X) :=
  setMembershipCollapse_isClassMembershipIso X (hX.isExtensional hA)

/-- On a transitive source the canonical collapse is already the identity. -/
theorem setMembershipCollapseMap_eq_self {X x : V} (hX : IsTransitive X) (hx : x ∈ X) :
    setMembershipCollapseMap X x = x :=
  transitiveCollapse_eq_self_on_transitive_subclass
    (fun z : V ↦ z ∈ X) (fun z : V ↦ z ∈ X) (by zdef) (by zdef)
    (fun a ha b hb ↦ hX.transitive a ha b hb) (fun _ hz ↦ hz) x hx

theorem setMembershipCollapse_eq_self {X : V} (hX : IsTransitive X) :
    setMembershipCollapse X = X := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapse]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [setMembershipCollapseMap_eq_self hX hx] at he
    exact he ▸ hx
  · intro hz
    exact ⟨z, hz, setMembershipCollapseMap_eq_self hX hz⟩

end
end FFL.FirstOrder.SetTheory

/-! ### SetMembershipIsoEvaluation -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] {n k : ℕ}

private theorem isoTerm_mem {ξ : Type*} {X : V} (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    t.val e ε ∈ X := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact hε i
  | func f _ => exact Empty.elim f

private theorem isoTerm_map {ξ : Type*} (F : V → V) (t : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    t.val (F ∘ e) (F ∘ ε) = F (t.val e ε) := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

private theorem isoAtomic_eval {ξ : Type*} {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (r : (ℒₛₑₜ).Rel k) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    evalInSet X e ε (.rel r t) ↔ evalInSet Y (F ∘ e) (F ∘ ε) (.rel r t) := by
  rw [evalInSet_rel_iff, evalInSet_rel_iff]
  cases r with
  | eq =>
    change (t 0).val e ε = (t 1).val e ε ↔
      (t 0).val (F ∘ e) (F ∘ ε) = (t 1).val (F ∘ e) (F ∘ ε)
    rw [isoTerm_map, isoTerm_map]
    exact ⟨congrArg F, hF.injective _ (isoTerm_mem _ _ _ he hε) _
      (isoTerm_mem _ _ _ he hε)⟩
  | mem =>
    change (t 0).val e ε ∈ (t 1).val e ε ↔
      (t 0).val (F ∘ e) (F ∘ ε) ∈ (t 1).val (F ∘ e) (F ∘ ε)
    rw [isoTerm_map, isoTerm_map]
    exact hF.mem_iff _ (isoTerm_mem _ _ _ he hε) _ (isoTerm_mem _ _ _ he hε)

/-- A membership isomorphism between actual sets preserves every fixed
external formula, with arbitrary free-name types and all parameters in
the source. No zdef, nonemptiness, or model axioms are required. -/
theorem IsClassMembershipIso.evalInSet_iff {ξ : Type*} {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (φ : Semiformula ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ X) (hε : ∀ i, ε i ∈ X) :
    evalInSet X e ε φ ↔ evalInSet Y (F ∘ e) (F ∘ ε) φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r t => exact isoAtomic_eval hF r t e ε he hε
  | nrel r t =>
    have h := isoAtomic_eval hF r t e ε he hε
    rw [evalInSet_rel_iff, evalInSet_rel_iff] at h
    exact (evalInSet_nrel_iff X e ε r t).trans
      ((not_congr h).trans (evalInSet_nrel_iff Y (F ∘ e) (F ∘ ε) r t).symm)
  | and φ ψ ihφ ihψ =>
    change (evalInSet X e ε φ ∧ evalInSet X e ε ψ) ↔
      (evalInSet Y (F ∘ e) (F ∘ ε) φ ∧ evalInSet Y (F ∘ e) (F ∘ ε) ψ)
    exact and_congr (ihφ e he) (ihψ e he)
  | or φ ψ ihφ ihψ =>
    change (evalInSet X e ε φ ∨ evalInSet X e ε ψ) ↔
      (evalInSet Y (F ∘ e) (F ∘ ε) φ ∨ evalInSet Y (F ∘ e) (F ∘ ε) ψ)
    exact or_congr (ihφ e he) (ihψ e he)
  | all φ ih =>
    change (∀ x : V, ¬x ∈ X ∨ evalInSet X (x :> e) ε φ) ↔
      ∀ y : V, ¬y ∈ Y ∨ evalInSet Y (y :> F ∘ e) (F ∘ ε) φ
    simp only [← imp_iff_not_or]
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := hF.onto y hy
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp (h x hx)
    · intro h x hx
      apply (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr
      simpa only [Matrix.comp_vecCons''] using h (F x) (hF.mapsTo x hx)
  | exs φ ih =>
    change (∃ x : V, x ∈ X ∧ evalInSet X (x :> e) ε φ) ↔
      ∃ y : V, y ∈ Y ∧ evalInSet Y (y :> F ∘ e) (F ∘ ε) φ
    constructor
    · rintro ⟨x, hx, hφ⟩
      refine ⟨F x, hF.mapsTo x hx, ?_⟩
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp hφ
    · rintro ⟨y, hy, hφ⟩
      obtain ⟨x, hx, rfl⟩ := hF.onto y hy
      refine ⟨x, hx, (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr ?_⟩
      simpa only [Matrix.comp_vecCons''] using hφ

/-- In particular a set-membership isomorphism preserves fixed sentences,
including empty carriers, without imposing any theory on either set. -/
theorem IsClassMembershipIso.setModelsSentence_iff {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F) (σ : Sentence ℒₛₑₜ) :
    setModelsSentence X σ ↔ setModelsSentence Y σ := by
  simpa only [setModelsSentence, Matrix.empty_eq, Empty.eq_elim] using
    hF.evalInSet_iff σ ![] Empty.elim (fun i ↦ Fin.elim0 i) (fun i ↦ nomatch i)

theorem IsClassMembershipIso.setModelsTheory_iff {X Y : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F) (T : Theory ℒₛₑₜ) :
    setModelsTheory X T ↔ setModelsTheory Y T :=
  ⟨fun h σ hσ ↦ (hF.setModelsSentence_iff σ).mp (h σ hσ),
    fun h σ hσ ↦ (hF.setModelsSentence_iff σ).mpr (h σ hσ)⟩

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed-formula elementary truth passes to the actual transitive
collapse, with each source parameter replaced by its collapse value. -/
theorem IsInternalSetElementarySubset.collapse_evalInSet_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (φ : Semisentence ℒₛₑₜ n) (e : Fin n → V) (he : ∀ i, e i ∈ X) :
    evalInSet A e Empty.elim φ ↔ evalInSet (setMembershipCollapse X)
      (setMembershipCollapseMap X ∘ e) Empty.elim φ := by
  have hIso := hX.collapse_isClassMembershipIso hA
  simpa only [Empty.eq_elim] using (hX.evalInSet_iff φ e he).symm.trans
    (hIso.evalInSet_iff φ e Empty.elim he (fun i ↦ nomatch i))

theorem IsInternalSetElementarySubset.collapse_setModelsSentence_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (σ : Sentence ℒₛₑₜ) :
    setModelsSentence A σ ↔ setModelsSentence (setMembershipCollapse X) σ := by
  simpa only [setModelsSentence, Matrix.empty_eq] using
    hX.collapse_evalInSet_iff hA σ ![] (fun i ↦ Fin.elim0 i)

theorem IsInternalSetElementarySubset.collapse_setModelsTheory_iff {X A : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A)
    (T : Theory ℒₛₑₜ) :
    setModelsTheory A T ↔ setModelsTheory (setMembershipCollapse X) T :=
  ⟨fun h σ hσ ↦ (hX.collapse_setModelsSentence_iff hA σ).mp (h σ hσ),
    fun h σ hσ ↦ (hX.collapse_setModelsSentence_iff hA σ).mpr (h σ hσ)⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ElementaryCollapseOrdinals -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {n : ℕ}

/-- Members of a collapse value are exactly the collapsed predecessors
in the source. Extensionality of the whole source is unnecessary here. -/
theorem mem_setMembershipCollapseMap {X x z : V} (hx : x ∈ X) :
    z ∈ setMembershipCollapseMap X x ↔
      ∃ y ∈ X, y ∈ x ∧ z = setMembershipCollapseMap X y :=
  mem_transitiveCollapse (fun x : V ↦ x ∈ X) (fun y x : V ↦ y ∈ x)
    (by zdef) (by zdef)
    (membership_isWellFoundedClassRelation (fun x : V ↦ x ∈ X) (by zdef)) hx

theorem setMembershipCollapseMap_mem_of_mem {X x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ∈ y) :
    setMembershipCollapseMap X x ∈ setMembershipCollapseMap X y :=
  (mem_setMembershipCollapseMap hy).mpr ⟨x, hx, hxy, rfl⟩

/-- Collapsing a source ordinal gives an ordinal, even if the arbitrary
source set itself is not extensional or transitive. -/
theorem setMembershipCollapseMap_isOrdinal {X α : V}
    (hαX : α ∈ X) (hα : IsOrdinal α) : IsOrdinal (setMembershipCollapseMap X α) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro z hz w hw
    obtain ⟨y, hy, hyα, rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hz
    obtain ⟨t, ht, hty, rfl⟩ := (mem_setMembershipCollapseMap hy).mp hw
    exact (mem_setMembershipCollapseMap hαX).mpr
      ⟨t, ht, hα.transitive y hyα t hty, rfl⟩
  · intro z hz w hw
    obtain ⟨y, hy, hyα, rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hz
    obtain ⟨t, ht, htα, rfl⟩ := (mem_setMembershipCollapseMap hαX).mp hw
    let := hα.of_mem hyα
    let := hα.of_mem htα
    rcases IsOrdinal.mem_trichotomy y t with hyt | rfl | hty
    · exact Or.inl (setMembershipCollapseMap_mem_of_mem hy ht hyt)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (setMembershipCollapseMap_mem_of_mem ht hy hty))

/-- The collapse contracts ordinals. This is native membership induction
on a definable predicate, not induction on externally standard ordinals. -/
theorem setMembershipCollapseMap_subset_of_isOrdinal {X α : V}
    (hαX : α ∈ X) (hα : IsOrdinal α) : setMembershipCollapseMap X α ⊆ α := by
  have hAll : ∀ a : V, a ∈ X → IsOrdinal a → setMembershipCollapseMap X a ⊆ a := by
    apply membership_induction
      (fun a ↦ a ∈ X → IsOrdinal a → setMembershipCollapseMap X a ⊆ a) (by zdef)
    intro a ih ha hOrd z hz
    obtain ⟨y, hy, hya, rfl⟩ := (mem_setMembershipCollapseMap ha).mp hz
    have hyOrd := hOrd.of_mem hya
    have hSub := ih y hya hy hyOrd
    let := hyOrd
    let := setMembershipCollapseMap_isOrdinal hy hyOrd
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact hEq.symm ▸ hya
    · exact hOrd.transitive y hya _ hMem
  exact hAll α hαX hα

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem ordinal_evalInSet {M x : V} (hM : IsTransitive M) (hx : x ∈ M) :
    evalInSet M ![x] Empty.elim IsOrdinal.dfn ↔ IsOrdinal x := by
  have h := isOrdinal_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![x] Empty.elim
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i) (fun i ↦ nomatch i)
  simpa only [Defined.eval_iff, Matrix.cons_val_zero] using h

/-- In an elementary collapse, ordinalhood is reflected as well as
preserved, by fixed bounded ordinal syntax and the two transitive carriers. -/
theorem IsInternalSetElementarySubset.collapseMap_isOrdinal_iff {X A x : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) (hx : x ∈ X) :
    IsOrdinal (setMembershipCollapseMap X x) ↔ IsOrdinal x := by
  have h := hX.collapse_evalInSet_iff hA IsOrdinal.dfn ![x]
    (fun i ↦ Fin.cases hx (fun j ↦ Fin.elim0 j) i)
  have hp := (hX.collapse_isClassMembershipIso hA).mapsTo x hx
  have hVec : setMembershipCollapseMap X ∘ ![x] = ![setMembershipCollapseMap X x] := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  rw [hVec, ordinal_evalInSet hA (hX.1 x hx),
    ordinal_evalInSet (setMembershipCollapse_isTransitive X) hp] at h
  exact h.symm

/-- An elementary subset's collapsed ordinal height cannot exceed any
ambient ordinal bounding all ordinals of the original transitive carrier. -/
theorem IsInternalSetElementarySubset.collapse_ordinalPart_subset {X A α : V}
    (hX : IsInternalSetElementarySubset X A) (hA : IsTransitive A) (hα : IsOrdinal α)
    (hBound : ∀ x ∈ A, IsOrdinal x → x ∈ α) :
    ordinalPart (setMembershipCollapse X) ⊆ α := by
  intro β hβ
  obtain ⟨hβM, hβOrd⟩ := mem_ordinalPart.mp hβ
  obtain ⟨x, hx, hEq⟩ := mem_setMembershipCollapse.mp hβM
  have hxOrd := (hX.collapseMap_isOrdinal_iff hA hx).mp (hEq.symm ▸ hβOrd)
  have hxα := hBound x (hX.1 x hx) hxOrd
  have hSub : β ⊆ x := hEq ▸ setMembershipCollapseMap_subset_of_isOrdinal hx hxOrd
  let := hβOrd
  let := hxOrd
  rcases IsOrdinal.subset_iff.mp hSub with hβx | hβx
  · exact hβx.symm ▸ hxα
  · exact hα.transitive x hxα β hβx

/-- In particular, the collapse of an elementary subset of L_alpha has
ordinal height at most alpha. No local ZF or limit-stage assumption is needed. -/
theorem IsInternalSetElementarySubset.collapse_ordinalPart_subset_constructibleHierarchy
    {X α : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy α))
    (hα : IsOrdinal α) : ordinalPart (setMembershipCollapse X) ⊆ α :=
  hX.collapse_ordinalPart_subset (constructibleHierarchy_isTransitive hα) hα
    (fun _x hx hxOrd ↦ (ordinal_mem_constructibleHierarchy_iff hα hxOrd).mp hx)

/-- Once local correctness identifies the collapse with L_beta, its index
automatically lies at or below the original index. This is only the bound,
not the separate condensation existence assertion. -/
theorem IsInternalSetElementarySubset.collapse_constructibleIndex_subset
    {X α β : V} (hX : IsInternalSetElementarySubset X (constructibleHierarchy α))
    (hα : IsOrdinal α) (hβ : IsOrdinal β)
    (hCollapse : setMembershipCollapse X = constructibleHierarchy β) : β ⊆ α := by
  have h := hX.collapse_ordinalPart_subset_constructibleHierarchy hα
  rwa [hCollapse, ordinalPart_constructibleHierarchy hβ] at h

end
end FFL.FirstOrder.SetTheory
