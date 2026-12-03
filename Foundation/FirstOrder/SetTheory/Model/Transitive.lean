module

public import Foundation.FirstOrder.SetTheory.Cardinal.Arithmetic
public import Foundation.FirstOrder.SetTheory.Choice.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Transitive Set Models and Cumulative-Hierarchy Stage Absoluteness

Develops the model theory of transitive internal sets and cumulative-hierarchy stages `V_κ`:
- Choice-free cardinality bounds for stages below an inaccessible cardinal
  (`IsInaccessible.cumulativeHierarchy_cardLT`, `IsInaccessible.mem_cumulativeHierarchy_cardLT`),
- Zermelo set theory, Replacement, and AC transfer for transitive sets and cumulative-hierarchy
  stages (`setModelsZermelo_of_transitive_closure`, `setModelsZF_of_transitive_image_closure`,
  `setModelsChoice_of_transitive_closure`),
- Absoluteness of primitive operations, functions, cardinality, limit ordinals, cofinality,
  regularity, strong limit cardinals, and strong inaccessibility for transitive subtypes
  (`isInaccessible_subtype_iff`).

## References

- [Jec03, Chapter 12]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Inaccessible cumulative-hierarchy rank bounds -/

section InaccessibleRankBounds

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The universe of pointed relation codes over a small set `ρ` stays small below `κ`. -/
theorem IsInaccessible.pointedRelationCodes_cardLT {κ ρ : V}
    (hκ : IsInaccessible κ) (hρ : ρ <# κ) :
    pointedRelationCodes ρ <# κ := by
  unfold pointedRelationCodes
  exact hκ.prod_cardLT (hκ.1.power_cardLT_of_cardLT hρ)
    (hκ.prod_cardLT (hκ.1.power_cardLT_of_cardLT (hκ.prod_cardLT hρ hρ)) hρ)

/-- Every earlier cumulative-hierarchy stage is small below an inaccessible cardinal (in `ZF`). -/
theorem IsInaccessible.cumulativeHierarchy_cardLT {κ α : V}
    (hκ : IsInaccessible κ) (hακ : α ∈ κ) :
    cumulativeHierarchy α <# κ := by
  have hAll : ∀ α : Ordinal V, α.val ∈ κ → cumulativeHierarchy α.val <# κ := by
    apply transfinite_induction
      (P := fun α ↦ α ∈ κ → cumulativeHierarchy α <# κ) (by zdef)
    intro α ih hακ
    rcases α.zero_or_succ_or_limit with rfl | ⟨β, rfl⟩ | hαLim
    · change cumulativeHierarchy (∅ : V) <# κ
      rw [cumulativeHierarchy_empty]
      simpa only [← zero_def] using
        (IsFinite.of_mem_ω (zero_mem_ω (V := V))).cardLT_of_omega_subset hκ.1.2.1
    · have hβα : β.val ∈ (β.succ).val := mem_succ_self β.val
      have hβκ := hκ.1.1.1.transitive _ hακ β.val hβα
      have hSmall := ih β (Ordinal.lt_succ β) hβκ
      change cumulativeHierarchy (succ β.val) <# κ
      rw [cumulativeHierarchy_succ β.ordinal]
      exact hκ.1.power_cardLT_of_cardLT hSmall
    · have hStage (β : V) (hβα : β ∈ α.val) :
          cumulativeHierarchy β <# κ :=
        ih ⟨β, α.ordinal.of_mem hβα⟩ (Ordinal.lt_def.mpr hβα)
          (hκ.1.1.1.transitive α.val hακ β hβα)
      have hCard (β : V) (hβα : β ∈ α.val) :
          IsCardinal (card (cumulativeHierarchy β)) ∧
            card (cumulativeHierarchy β) ≋ cumulativeHierarchy β ∧
            card (cumulativeHierarchy β) ∈ κ :=
        hκ.1.1.card_spec_of_cardLT (hStage β hβα)
      have hDef : ℒₛₑₜ-function₁[V] (fun β ↦ card (cumulativeHierarchy β)) := by zdef
      let F := graphOfDefinable α.val κ (fun β ↦ card (cumulativeHierarchy β)) hDef
      have hF : F ∈ κ ^ α.val :=
        graphOfDefinable_mem_function hDef (fun β hβα ↦ (hCard β hβα).2.2)
      obtain ⟨ρ, hρκ, hBound⟩ := hκ.2.1.bounded_range_of_cardLT
        hκ.isLimitOrdinal (hκ.ordinal_cardLT hακ) hF
      have hStageBound (β : V) (hβα : β ∈ α.val) :
          cumulativeHierarchy β ≤# ρ := by
        have hValue : F ‘ β = card (cumulativeHierarchy β) :=
          value_graphOfDefinable hDef (fun β hβα ↦ (hCard β hβα).2.2) hβα
        have hCardρ : card (cumulativeHierarchy β) ∈ ρ :=
          hValue ▸ hBound _ (value_mem_range hF hβα)
        exact (hCard β hβα).2.1.ge.trans
          (cardLE_of_subset ((hκ.1.1.1.of_mem hρκ).transitive _ hCardρ))
      have hCodes : cumulativeHierarchy α.val ≤# ℘ (pointedRelationCodes ρ) := by
        apply cardLE_power_pointedRelationCodes
        intro x hx
        obtain ⟨β, hβα, hxβ⟩ := (mem_cumulativeHierarchy_limit hαLim).mp hx
        exact ⟨cumulativeHierarchy β,
          cumulativeHierarchy_isTransitive (α.ordinal.of_mem hβα), hxβ,
          hStageBound β hβα⟩
      have hSmallCodes := hκ.1.power_cardLT_of_cardLT
        (hκ.pointedRelationCodes_cardLT (hκ.ordinal_cardLT hρκ))
      exact ⟨hCodes.trans hSmallCodes.1, fun h ↦ hSmallCodes.2 (h.trans hCodes)⟩
  exact hAll ⟨α, hκ.1.1.1.of_mem hακ⟩ hακ

/-- Every member of an inaccessible rank stage `V_κ` has cardinality strictly below `κ`. -/
theorem IsInaccessible.mem_cumulativeHierarchy_cardLT {κ X : V}
    (hκ : IsInaccessible κ) (hX : X ∈ cumulativeHierarchy κ) : X <# κ := by
  obtain ⟨α, hακ, hSub⟩ :=
    exists_subset_stage_of_mem_cumulativeHierarchy hκ.1.1.1 hX
  have hStage := hκ.cumulativeHierarchy_cardLT hακ
  have hLE := cardLE_of_subset hSub
  exact ⟨hLE.trans hStage.1, fun h ↦ hStage.2 (h.trans hLE)⟩

end InaccessibleRankBounds

/-! ### Limit rank stages as models of Zermelo set theory -/

section LimitRankModel

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local instance rankModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- A transitive internal set closed under the Zermelo operations satisfies `𝗭`. -/
theorem setModelsZermelo_of_transitive_closure {A : V} (hA : IsTransitive A)
    (hEmpty : (∅ : V) ∈ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A) (hPower : ∀ x ∈ A, ℘ x ∈ A)
    (hOmega : (ω : V) ∈ A) : setModelsTheory A 𝗭 := by
  have hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A :=
    fun x hx y hy ↦ hA.transitive _ (hPower x hx) _ (mem_power_iff.mpr hy)
  let M := {x : V // x ∈ A}
  have : Nonempty M := ⟨⟨∅, hEmpty⟩⟩
  have hSub (x y : M) : x ⊆ y ↔ x.val ⊆ y.val := by
    constructor
    · intro h z hz
      exact h ⟨z, hA.transitive _ x.property _ hz⟩ hz
    · intro h z hz
      exact h z.val hz
  apply (setModelsTheory_iff_subtype A 𝗭).mpr
  refine ⟨?_⟩
  intro φ hφ
  rcases hφ with hBST | hSep
  · cases hBST with
    | equality φ hφ =>
      have hEq : M↓[ℒₛₑₜ] ⊧* (𝗘𝗤 ℒₛₑₜ : Theory ℒₛₑₜ) := inferInstance
      exact models_theory_iff.mp hEq φ hφ
    | empty_set =>
      suffices ∃ e : M, ∀ y : M, y ∉ e by
        simpa [M, models_iff, IsEmpty] using this
      exact ⟨⟨∅, hEmpty⟩, fun y hy ↦ not_mem_empty (x := y.val) hy⟩
    | extensionality =>
      suffices ∀ x y : M, x = y ↔ ∀ z : M, z ∈ x ↔ z ∈ y by
        simpa [M, models_iff] using this
      intro x y
      constructor
      · rintro rfl
        exact fun _ ↦ Iff.rfl
      · intro h
        apply Subtype.ext
        exact subset_antisymm ((hSub x y).mp (fun z hz ↦ (h z).mp hz))
          ((hSub y x).mp (fun z hz ↦ (h z).mpr hz))
    | pairing =>
      suffices ∀ x y : M, ∃ z : M, ∀ w : M, w ∈ z ↔ w = x ∨ w = y by
        simpa [M, models_iff] using this
      intro x y
      refine ⟨⟨doubleton x.val y.val, hPair _ x.property _ y.property⟩, ?_⟩
      intro w
      change w.val ∈ doubleton x.val y.val ↔ w = x ∨ w = y
      rw [mem_doubleton_iff]
      exact or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    | union =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ ∃ w : M, w ∈ x ∧ z ∈ w by
        simpa [M, models_iff] using this
      intro x
      refine ⟨⟨⋃ˢ x.val, hUnion _ x.property⟩, ?_⟩
      intro z
      constructor
      · intro hz
        obtain ⟨w, hwx, hzw⟩ := mem_sUnion_iff.mp hz
        exact ⟨⟨w, hA.transitive _ x.property _ hwx⟩, hwx, hzw⟩
      · rintro ⟨w, hwx, hzw⟩
        exact mem_sUnion_iff.mpr ⟨w.val, hwx, hzw⟩
    | power_set =>
      suffices ∀ x : M, ∃ y : M, ∀ z : M, z ∈ y ↔ z ⊆ x by
        simpa [M, models_iff, isSubsetOf, subset_def] using this
      intro x
      refine ⟨⟨℘ x.val, hPower _ x.property⟩, ?_⟩
      intro z
      change z.val ∈ ℘ x.val ↔ z ⊆ x
      rw [mem_power_iff, hSub z x]
    | infinity =>
      suffices ∃ I : M,
          (∀ e : M, (∀ y : M, y ∉ e) → e ∈ I) ∧
          ∀ x : M, x ∈ I → ∀ x' : M,
            (∀ z : M, z ∈ x' ↔ z = x ∨ z ∈ x) → x' ∈ I by
        simpa [M, models_iff, val_isSucc_iff, IsEmpty] using this
      refine ⟨⟨ω, hOmega⟩, ?_, ?_⟩
      · intro e he
        have heZero : e.val = ∅ := subset_empty_iff_eq_empty.mp (by
          intro z hz
          exact False.elim (he ⟨z, hA.transitive _ e.property _ hz⟩ hz))
        change e.val ∈ (ω : V)
        simpa only [heZero, zero_def] using (zero_mem_ω (V := V))
      · intro x hx x' hSucc
        have hSuccVal : x'.val = succ x.val := by
          ext z
          constructor
          · intro hz
            have hzA := hA.transitive _ x'.property _ hz
            rcases (hSucc ⟨z, hzA⟩).mp hz with he | hz
            · exact mem_succ_iff.mpr (Or.inl (congrArg Subtype.val he))
            · exact mem_succ_iff.mpr (Or.inr hz)
          · intro hz
            rcases mem_succ_iff.mp hz with he | hz
            · subst z
              exact (hSucc x).mpr (Or.inl rfl)
            · exact (hSucc ⟨z, hA.transitive _ x.property _ hz⟩).mpr (Or.inr hz)
        change x'.val ∈ (ω : V)
        rw [hSuccVal]
        exact ω_succ_closed hx
    | foundation =>
      suffices ∀ x : M, (∃ z : M, z ∈ x) → ∃ y : M, y ∈ x ∧ ∀ z : M, z ∈ x → z ∉ y by
        simpa [M, models_iff, isNonempty_def] using this
      intro x hx
      have : IsNonempty x.val := ⟨by obtain ⟨z, hz⟩ := hx; exact ⟨z.val, hz⟩⟩
      obtain ⟨y, hyx, hMin⟩ := foundation x.val
      exact ⟨⟨y, hA.transitive _ x.property _ hyx⟩, hyx, fun z hz ↦ hMin z.val hz⟩
  · cases hSep with
    | separation φ =>
      let P (ε : ℕ → M) (x : M) : Prop := Semiformula.Eval ![x] ε φ
      suffices ∀ (ε : ℕ → M) (X : M), ∃ Y : M,
          ∀ z : M, z ∈ Y ↔ z ∈ X ∧ P ε z by
        simpa [M, models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton, P] using this
      intro ε X
      obtain ⟨Y, hY⟩ := exists_setFormulaTruthSet A X.val (Subtype.val ∘ ε) φ
      have hYA : Y ∈ A := hSubset _ X.property Y (fun z hz ↦ (hY z).mp hz |>.1)
      refine ⟨⟨Y, hYA⟩, ?_⟩
      intro z
      change z.val ∈ Y ↔ z.val ∈ X.val ∧ Semiformula.Eval ![z] ε φ
      rw [hY z.val]
      apply and_congr Iff.rfl
      simpa only [Matrix.comp₁] using (evalInSet_iff_subtype A φ ![z] ε).symm

/-- Every limit rank stage strictly above `ω` is a model of Zermelo set theory `𝗭`. -/
theorem IsLimitOrdinal.setModelsZermelo_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭 := by
  apply setModelsZermelo_of_transitive_closure hκ.transitive_cumulativeHierarchy
    hκ.empty_mem_cumulativeHierarchy
  · exact fun x hx y hy ↦ hκ.doubleton_mem_cumulativeHierarchy hx hy
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx ↦ hκ.power_mem_cumulativeHierarchy hx
  · exact hκ.omega_mem_cumulativeHierarchy hω

end LimitRankModel

/-! ### Replacement transfer and regular limit stages -/

section RankStageReplacement

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local instance replacementModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- A transitive set closed under native images of its members satisfies every Replacement
instance. -/
theorem setModelsReplacement_of_transitive_image_closure {A : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A)
    (φ : Semiproposition ℒₛₑₜ 2) :
    setModelsSentence A (Axiom.replacementSchema φ) := by
  let M := {x : V // x ∈ A}
  have : Nonempty M := by
    obtain ⟨x, hx⟩ := hNonempty
    exact ⟨⟨x, hx⟩⟩
  apply (setModelsSentence_iff_subtype A _).mpr
  let P (ε : ℕ → M) (x y : M) : Prop := Semiformula.Eval ![x, y] ε φ
  suffices ∀ ε : ℕ → M, (∀ x : M, ∃! y : M, P ε x y) →
      ∀ X : M, ∃ Y : M, ∀ y : M, y ∈ Y ↔ ∃ x : M, x ∈ X ∧ P ε x y by
    simpa [M, models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton,
      Matrix.comp_vecCons', P] using this
  intro ε hUnique X
  have hBridge (x y : M) :
      P ε x y ↔ evalInSet A ![x.val, y.val] (Subtype.val ∘ ε) φ := by
    have hComp : Subtype.val ∘ (![x, y] : Fin 2 → M) = ![x.val, y.val] := by
      funext i
      exact Fin.cases rfl (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl) i
    simpa only [hComp] using (evalInSet_iff_subtype A φ ![x, y] ε)
  have hEval : ℒₛₑₜ-relation[V]
      (fun x y ↦ evalInSet A ![x, y] (Subtype.val ∘ ε) φ) := by
    apply (evalInSet_definable A (Subtype.val ∘ ε) φ).of_iff
    intro w
    have hVec : ![w 0, w 1] = w := by
      funext i
      exact Fin.cases rfl (fun j ↦ by
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        rfl) i
    change evalInSet A ![w 0, w 1] (Subtype.val ∘ ε) φ ↔
      evalInSet A w (Subtype.val ∘ ε) φ
    rw [hVec]
  let R (x y : V) : Prop := y ∈ A ∧ evalInSet A ![x, y] (Subtype.val ∘ ε) φ
  have hR : ℒₛₑₜ-relation[V] R := by
    let _ := hEval
    unfold R
    zdef
  have hRUnique : ∀ x ∈ X.val, ∃! y : V, R x y := by
    intro x hx
    let xM : M := ⟨x, hA.transitive _ X.property _ hx⟩
    obtain ⟨y, hy, hyUnique⟩ := hUnique xM
    refine ⟨y.val, ⟨y.property, (hBridge xM y).mp hy⟩, ?_⟩
    rintro z ⟨hzA, hz⟩
    exact congrArg Subtype.val (hyUnique ⟨z, hzA⟩ ((hBridge xM ⟨z, hzA⟩).mpr hz))
  let Rp (x p : V) : Prop := ∃ y, p = ⟨x, y⟩ₖ ∧ R x y
  have hRp : ℒₛₑₜ-relation[V] Rp := by
    apply Language.Definable.exs
    apply Language.Definable.and (by zdef)
    exact Language.DefinableRel.comp (hP := hR) (by zdef) (by zdef)
  have hRpUnique : ∀ x ∈ X.val, ∃! p : V, Rp x p := by
    intro x hx
    obtain ⟨y, hy, hyU⟩ := hRUnique x hx
    refine ⟨⟨x, y⟩ₖ, ⟨y, rfl, hy⟩, ?_⟩
    rintro p ⟨y', rfl, hy'⟩
    rw [hyU y' hy']
  obtain ⟨f, hfSpec⟩ := replacement_rel_exists_of_mem_existsUnique X.val Rp hRpUnique hRp
  have hGraph : ∀ x ∈ X.val, ∀ y : V, ⟨x, y⟩ₖ ∈ f ↔ R x y := by
    intro x hx y
    rw [hfSpec]
    constructor
    · rintro ⟨x', _, y', hEq, hR'⟩
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp hEq
      exact hR'
    · intro hxy
      exact ⟨x, hx, y, rfl, hxy⟩
  have hfA : f ∈ A ^ X.val := by
    apply mem_function.intro
    · intro p hp
      obtain ⟨x, hx, y, rfl, hRxy⟩ := (hfSpec p).mp hp
      exact kpair_mem_iff.mpr ⟨hx, hRxy.1⟩
    · intro x hx
      obtain ⟨y, hy, hyU⟩ := hRUnique x hx
      refine ⟨y, (hGraph x hx y).mpr hy, fun z hz ↦ hyU z ((hGraph x hx z).mp hz)⟩
  refine ⟨⟨range f, hImage _ X.property f hfA⟩, ?_⟩
  intro y
  constructor
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    have hx : x ∈ X.val := (mem_of_mem_functions hfA hxy).1
    let xM : M := ⟨x, hA.transitive _ X.property _ hx⟩
    exact ⟨xM, hx, (hBridge xM y).mpr ((hGraph x hx y.val).mp hxy).2⟩
  · rintro ⟨x, hx, hP⟩
    exact mem_range_iff.mpr ⟨x.val,
      (hGraph x.val hx y.val).mpr ⟨y.property, (hBridge x y).mp hP⟩⟩

/-- A transitive Zermelo model closed under native images of its members models `𝗭𝗙`. -/
theorem setModelsZF_of_transitive_image_closure {A : V}
    (hA : IsTransitive A) (hNonempty : IsNonempty A) (hZ : setModelsTheory A 𝗭)
    (hImage : ∀ X ∈ A, ∀ f ∈ A ^ X, range f ∈ A) : setModelsTheory A 𝗭𝗙 := by
  intro σ hσ
  rcases hσ with hσ | hRepl
  · exact hZ σ hσ
  · cases hRepl with
    | replacement φ =>
      exact setModelsReplacement_of_transitive_image_closure hA hNonempty hImage φ

theorem IsLimitOrdinal.setModelsZF_cumulativeHierarchy_of_image_closure {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ)
    (hImage : ∀ X ∈ cumulativeHierarchy κ,
      ∀ f ∈ (cumulativeHierarchy κ) ^ X, range f ∈ cumulativeHierarchy κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 :=
  setModelsZF_of_transitive_image_closure hκ.transitive_cumulativeHierarchy
    hκ.nonempty_cumulativeHierarchy (hκ.setModelsZermelo_cumulativeHierarchy hω) hImage

theorem IsRegular.range_mem_cumulativeHierarchy_of_cardLT {κ X f : V}
    (hreg : IsRegular κ) (hκ : IsLimitOrdinal κ) (hX : X <# κ)
    (hf : f ∈ (cumulativeHierarchy κ) ^ X) :
    range f ∈ cumulativeHierarchy κ := by
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ rank (f ‘ x)) := by zdef
  have hMap : ∀ x ∈ X, rank (f ‘ x) ∈ κ := fun x hx ↦
    rank_mem_of_mem_cumulativeHierarchy hκ.1
      (range_subset_of_mem_function hf _ (value_mem_range hf hx))
  let r := graphOfDefinable X κ (fun x ↦ rank (f ‘ x)) hDef
  have hr : r ∈ κ ^ X := graphOfDefinable_mem_function hDef hMap
  obtain ⟨α, hα, hBound⟩ := hreg.bounded_range_of_cardLT hκ hX hr
  apply hκ.mem_cumulativeHierarchy_of_subset (cumulativeHierarchy_mem_of_mem hκ.1 hα)
  intro y hy
  obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
  have hx : x ∈ X := (mem_of_mem_functions hf hxy).1
  have hValue : f ‘ x = y := value_eq_of_kpair_mem hf hxy
  apply (mem_cumulativeHierarchy_iff_rank_lt (hκ.1.of_mem hα)).mpr
  exact hBound _ (mem_range_iff.mpr ⟨x,
    kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hValue ▸ hMap x hx, by rw [hValue]⟩⟩)

theorem IsLimitOrdinal.setModelsZF_cumulativeHierarchy_of_regular_small_members {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) (hreg : IsRegular κ)
    (hSmall : ∀ X ∈ cumulativeHierarchy κ, X <# κ) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗙 := by
  apply hκ.setModelsZF_cumulativeHierarchy_of_image_closure hω
  intro X hX f hf
  exact hreg.range_mem_cumulativeHierarchy_of_cardLT hκ (hSmall X hX) hf

end RankStageReplacement

/-! ### Axiom of Choice transfer to transitive sets -/

section TransitiveSetChoice

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local instance choiceModelElementStructure (A : V) : SetStructure {x : V // x ∈ A} :=
  ⟨fun y x ↦ x.val ∈ y.val⟩

/-- Ambient choice transfers to a transitive set closed under unions and subsets. -/
theorem setModelsChoice_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A)
    (hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A) :
    setModelsSentence A Axiom.choice := by
  let M := {x : V // x ∈ A}
  have hEval : Semiformula.Eval (![] : Fin 0 → M) Empty.elim Axiom.choice := by
    suffices ∀ H : M,
        (∀ X : M, X ∈ H → ∃ z : M, z ∈ X) ∧
        (∀ X : M, X ∈ H → ∀ Y : M, Y ∈ H →
          (∃ z : M, z ∈ X ∧ z ∈ Y) → X = Y) →
        ∃ C : M, ∀ X : M, X ∈ H → ∃! z : M, z ∈ C ∧ z ∈ X by
      simpa [M, Axiom.choice, isNonempty_def] using this
    intro H hH
    have hNonempty : ∀ X ∈ H.val, IsNonempty X := by
      intro X hX
      obtain ⟨z, hz⟩ := hH.1 ⟨X, hA.transitive _ H.property _ hX⟩ hX
      exact ⟨z.val, hz⟩
    have hDisjoint : ∀ X ∈ H.val, ∀ Y ∈ H.val,
        (∃ z : V, z ∈ X ∧ z ∈ Y) → X = Y := by
      intro X hX Y hY hz
      obtain ⟨z, hzX, hzY⟩ := hz
      have hXA := hA.transitive _ H.property _ hX
      have hYA := hA.transitive _ H.property _ hY
      exact congrArg Subtype.val (hH.2 ⟨X, hXA⟩ hX ⟨Y, hYA⟩ hY
        ⟨⟨z, hA.transitive _ hXA _ hzX⟩, hzX, hzY⟩)
    obtain ⟨C, hC⟩ := hAC H.val ⟨hNonempty, hDisjoint⟩
    let C' := C ∩ ⋃ˢ H.val
    have hC'A : C' ∈ A := hSubset _ (hUnion _ H.property) C'
      (fun z hz ↦ (mem_inter_iff.mp hz).2)
    refine ⟨⟨C', hC'A⟩, ?_⟩
    intro X hX
    obtain ⟨z, hz, hUnique⟩ := hC X.val hX
    refine ⟨⟨z, hA.transitive _ X.property _ hz.2⟩, ?_, ?_⟩
    · exact ⟨mem_inter_iff.mpr ⟨hz.1, mem_sUnion_iff.mpr ⟨X.val, hX, hz.2⟩⟩, hz.2⟩
    · intro w hw
      apply Subtype.ext
      exact hUnique w.val ⟨(mem_inter_iff.mp hw.1).1, hw.2⟩
  simpa only [setModelsSentence, Matrix.empty_eq, Empty.eq_elim] using
    (evalInSet_iff_subtype A Axiom.choice ![] Empty.elim).mp hEval

theorem setModelsAC_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A)
    (hSubset : ∀ x ∈ A, ∀ y : V, y ⊆ x → y ∈ A) :
    setModelsTheory A 𝗔𝗖 := by
  intro σ hσ
  have hσ' : σ = Axiom.choice := by simpa only [AxiomOfChoice, Set.mem_singleton_iff] using hσ
  subst σ
  exact setModelsChoice_of_transitive_closure hAC hA hUnion hSubset

theorem setModelsZermeloChoice_of_transitive_closure (hAC : HasChoice V) {A : V}
    (hA : IsTransitive A) (hEmpty : (∅ : V) ∈ A)
    (hPair : ∀ x ∈ A, ∀ y ∈ A, doubleton x y ∈ A)
    (hUnion : ∀ x ∈ A, ⋃ˢ x ∈ A) (hPower : ∀ x ∈ A, ℘ x ∈ A)
    (hOmega : (ω : V) ∈ A) : setModelsTheory A 𝗭𝗖 := by
  have hZ := setModelsZermelo_of_transitive_closure hA hEmpty hPair hUnion hPower hOmega
  have hAC' := setModelsAC_of_transitive_closure hAC hA hUnion
    (fun x hx y hy ↦ hA.transitive _ (hPower x hx) _ (mem_power_iff.mpr hy))
  intro σ hσ
  rcases hσ with hσ | hσ
  · exact hZ σ hσ
  · exact hAC' σ hσ

theorem IsOrdinal.setModelsAC_cumulativeHierarchy {κ : V}
    (hκ : IsOrdinal κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗔𝗖 := by
  apply setModelsAC_of_transitive_closure hAC (cumulativeHierarchy_isTransitive hκ)
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx y hy ↦ hκ.mem_cumulativeHierarchy_of_subset hx hy

theorem IsLimitOrdinal.setModelsAC_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗔𝗖 := hκ.1.setModelsAC_cumulativeHierarchy hAC

theorem IsLimitOrdinal.setModelsZermeloChoice_cumulativeHierarchy {κ : V}
    (hκ : IsLimitOrdinal κ) (hω : (ω : V) ∈ κ) (hAC : HasChoice V) :
    setModelsTheory (cumulativeHierarchy κ) 𝗭𝗖 := by
  apply setModelsZermeloChoice_of_transitive_closure hAC hκ.transitive_cumulativeHierarchy
    hκ.empty_mem_cumulativeHierarchy
  · exact fun x hx y hy ↦ hκ.doubleton_mem_cumulativeHierarchy hx hy
  · exact fun x hx ↦ hκ.sUnion_mem_cumulativeHierarchy hx
  · exact fun x hx ↦ hκ.power_mem_cumulativeHierarchy hx
  · exact hκ.omega_mem_cumulativeHierarchy hω

end TransitiveSetChoice

/-! ### Absoluteness of operations, cardinality, regularity, and inaccessibility -/

section TransitiveSubtypeAbsoluteness

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V}

/-- Extensionality for the inclusion of a transitive induced subtype. -/
theorem transitiveSubtype_val_eq_of_mem_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) (b : V)
    (hb : ∀ x ∈ b, x ∈ U) (h : ∀ x : U, x ∈ a ↔ x.val ∈ b) :
    a.val = b := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let xU : U := ⟨x, hU a.val a.property x hx⟩
    exact (h xU).mp hx
  · intro hx
    let xU : U := ⟨x, hb x hx⟩
    exact (h xU).mpr hx

theorem transitiveSubtype_mem_of_subset
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (a : U) {b : V} (hb : b ⊆ a.val) : b ∈ U :=
  hU (℘ a.val) (hPow a) b (mem_power_iff.mpr hb)

theorem kpair_components_mem_of_mem_transitive
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) {x y : V} (hxy : ⟨x, y⟩ₖ ∈ U) :
    x ∈ U ∧ y ∈ U := by
  have hPair : doubleton x y ∈ U := hU _ hxy _ (by simp [kpair, pair_eq_doubleton])
  exact ⟨hU _ hPair _ (by simp), hU _ hPair _ (by simp)⟩

variable [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem transitiveSubtype_empty_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) :
    (∅ : U).val = (∅ : V) :=
  isEmpty_iff_eq_empty.mp ((isEmpty_subtype_iff hU (∅ : U)).mp IsEmpty.empty)

theorem transitiveSubtype_zero_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) : (0 : U).val = (0 : V) :=
  transitiveSubtype_empty_val hU

theorem transitiveSubtype_doubleton_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (doubleton a b).val = doubleton a.val b.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    rcases mem_doubleton_iff.mp hx with rfl | rfl
    · exact a.property
    · exact b.property
  · intro x
    rw [mem_doubleton_iff, mem_doubleton_iff]
    exact or_congr Subtype.val_injective.eq_iff.symm Subtype.val_injective.eq_iff.symm

theorem transitiveSubtype_singleton_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    ({a} : U).val = ({a.val} : V) :=
  transitiveSubtype_doubleton_val hU a a

theorem transitiveSubtype_kpair_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (⟨a, b⟩ₖ : U).val = (⟨a.val, b.val⟩ₖ : V) := by
  simp only [kpair, pair_eq_doubleton, transitiveSubtype_doubleton_val hU,
    transitiveSubtype_singleton_val hU]

theorem transitiveSubtype_sUnion_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    (⋃ˢ a).val = ⋃ˢ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hU y (hU a.val a.property y hy) x hxy
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨y.val, hy, hxy⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact mem_sUnion_iff.mpr ⟨⟨y, hU a.val a.property y hy⟩, hy, hxy⟩

theorem transitiveSubtype_union_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a ∪ b).val = a.val ∪ b.val := by
  simp only [union_def, transitiveSubtype_sUnion_val hU, transitiveSubtype_doubleton_val hU]

theorem transitiveSubtype_sdiff_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a \ b).val = a.val \ b.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    exact hU a.val a.property x (mem_sdiff_iff.mp hx).1
  · intro x
    simp only [mem_sdiff_iff]
    rfl

theorem transitiveSubtype_succ_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    (succ a).val = succ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro x hx
    rcases mem_succ_iff.mp hx with rfl | hx
    · exact a.property
    · exact hU a.val a.property x hx
  · intro x
    rw [mem_succ_iff, mem_succ_iff]
    exact or_congr Subtype.val_injective.eq_iff.symm Iff.rfl

theorem transitiveSubtype_prod_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a b : U) :
    (a ×ˢ b).val = a.val ×ˢ b.val := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    let pU : U := ⟨p, hU _ (a ×ˢ b).property p hp⟩
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff.mp (show pU ∈ a ×ˢ b from hp)
    exact mem_prod_iff.mpr ⟨x.val, hx, y.val, hy,
      (congrArg Subtype.val he).trans (transitiveSubtype_kpair_val hU x y)⟩
  · intro hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    let xU : U := ⟨x, hU a.val a.property x hx⟩
    let yU : U := ⟨y, hU b.val b.property y hy⟩
    have hm : (⟨xU, yU⟩ₖ : U) ∈ a ×ˢ b :=
      mem_prod_iff.mpr ⟨xU, hx, yU, hy, rfl⟩
    exact (transitiveSubtype_kpair_val hU xU yU) ▸ hm

theorem transitiveSubtype_power_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (a : U) :
    (℘ a).val = ℘ a.val := by
  apply transitiveSubtype_val_eq_of_mem_iff hU
  · intro b hb
    exact transitiveSubtype_mem_of_subset hU hPow a (mem_power_iff.mp hb)
  · intro b
    rw [mem_power_iff, mem_power_iff]
    exact subset_subtype_iff hU b a

theorem isInductive_transitiveSubtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    IsInductive a ↔ IsInductive a.val := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (transitiveSubtype_empty_val hU) ▸ h.1
    · intro x hx
      let xU : U := ⟨x, hU a.val a.property x hx⟩
      exact (transitiveSubtype_succ_val hU xU) ▸ h.2 xU hx
  · intro h
    refine ⟨?_, ?_⟩
    · change (∅ : U).val ∈ a.val
      rw [transitiveSubtype_empty_val hU]
      exact h.1
    · intro x hx
      change (succ x).val ∈ a.val
      rw [transitiveSubtype_succ_val hU]
      exact h.2 x.val hx

theorem transitiveSubtype_omega_val
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (hω : (ω : V) ∈ U) :
    (ω : U).val = (ω : V) := by
  let omegaU : U := ⟨ω, hω⟩
  have hIndU : IsInductive omegaU :=
    (isInductive_transitiveSubtype_iff hU omegaU).mpr ω_isInductive
  have hIndV : IsInductive (ω : U).val :=
    (isInductive_transitiveSubtype_iff hU (ω : U)).mp ω_isInductive
  exact subset_antisymm
    ((subset_subtype_iff hU (ω : U) omegaU).mp hIndU.ω_subset)
    hIndV.ω_subset

theorem kpair_mem_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f x y : U) :
    (⟨x, y⟩ₖ : U) ∈ f ↔ ⟨x.val, y.val⟩ₖ ∈ f.val := by
  change (⟨x, y⟩ₖ : U).val ∈ f.val ↔ _
  rw [transitiveSubtype_kpair_val hU]

theorem domain_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    (domain f).val = domain f.val := by
  ext x
  constructor
  · intro hx
    let xU : U := ⟨x, hU _ (domain f).property _ hx⟩
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp (show xU ∈ domain f from hx)
    exact mem_domain_iff.mpr ⟨y.val, (kpair_mem_subtype_iff hU f xU y).mp hxy⟩
  · intro hx
    obtain ⟨y, hxy⟩ := mem_domain_iff.mp hx
    obtain ⟨hxU, hyU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)
    exact (mem_domain_iff.mpr ⟨(⟨y, hyU⟩ : U),
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨x, hxU⟩ : U) ∈ domain f)

theorem range_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    (range f).val = range f.val := by
  ext y
  constructor
  · intro hy
    let yU : U := ⟨y, hU _ (range f).property _ hy⟩
    obtain ⟨x, hxy⟩ := mem_range_iff.mp (show yU ∈ range f from hy)
    exact mem_range_iff.mpr ⟨x.val, (kpair_mem_subtype_iff hU f x yU).mp hxy⟩
  · intro hy
    obtain ⟨x, hxy⟩ := mem_range_iff.mp hy
    obtain ⟨hxU, hyU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)
    exact (mem_range_iff.mpr ⟨(⟨x, hxU⟩ : U),
      (kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨y, hyU⟩ : U) ∈ range f)

theorem mem_value_iff_exists_kpair {W : Type*} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {f x z : W} : z ∈ f ‘ x ↔ ∃ y, z ∈ y ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · intro h
    exact (mem_sep_iff.mp h).2
  · rintro ⟨y, hzy, hxy⟩
    exact mem_sep_iff.mpr ⟨mem_sUnion_iff.mpr
      ⟨y, mem_range_iff.mpr ⟨x, hxy⟩, hzy⟩, y, hzy, hxy⟩

theorem value_subtype_val (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f x : U) :
    (f ‘ x).val = f.val ‘ x.val := by
  ext z
  constructor
  · intro hz
    let zU : U := ⟨z, hU _ (f ‘ x).property _ hz⟩
    obtain ⟨y, hzy, hxy⟩ := mem_value_iff_exists_kpair.mp
      (show zU ∈ f ‘ x from hz)
    exact mem_value_iff_exists_kpair.mpr ⟨y.val, hzy,
      (kpair_mem_subtype_iff hU f x y).mp hxy⟩
  · intro hz
    obtain ⟨y, hzy, hxy⟩ := mem_value_iff_exists_kpair.mp hz
    have hyU := (kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxy)).2
    have hzU := hU y hyU z hzy
    exact (mem_value_iff_exists_kpair.mpr ⟨(⟨y, hyU⟩ : U), hzy,
      (kpair_mem_subtype_iff hU f x ⟨y, hyU⟩).mpr hxy⟩ :
        (⟨z, hzU⟩ : U) ∈ f ‘ x)

theorem mem_function_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f X Y : U) :
    f ∈ Y ^ X ↔ f.val ∈ Y.val ^ X.val := by
  constructor
  · intro hf
    apply mem_function.intro
    · have hs := (subset_subtype_iff hU f (X ×ˢ Y)).mp (subset_prod_of_mem_function hf)
      simpa only [transitiveSubtype_prod_val hU] using hs
    · intro x hx
      let xU : U := ⟨x, hU _ X.property _ hx⟩
      obtain ⟨y, hxy, hUnique⟩ := exists_unique_of_mem_function hf xU hx
      refine ⟨y.val, (kpair_mem_subtype_iff hU f xU y).mp hxy, ?_⟩
      intro z hxz
      have hzU := (kpair_components_mem_of_mem_transitive hU
        (hU _ f.property _ hxz)).2
      exact congrArg Subtype.val (hUnique ⟨z, hzU⟩
        ((kpair_mem_subtype_iff hU f xU ⟨z, hzU⟩).mpr hxz))
  · intro hf
    apply mem_function.intro
    · apply (subset_subtype_iff hU f (X ×ˢ Y)).mpr
      simpa only [transitiveSubtype_prod_val hU] using subset_prod_of_mem_function hf
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := exists_of_mem_function hf x.val hx
      let yU : U := ⟨y, hU _ Y.property _ hy⟩
      refine ⟨yU, (kpair_mem_subtype_iff hU f x yU).mpr hxy, ?_⟩
      intro z hxz
      apply Subtype.ext
      exact (exists_unique_of_mem_function hf x.val hx).unique
        ((kpair_mem_subtype_iff hU f x z).mp hxz) hxy

theorem isFunction_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    IsFunction f ↔ IsFunction f.val := by
  rw [isFunction_iff, isFunction_iff,
    mem_function_subtype_iff hU, domain_subtype_val hU, range_subtype_val hU]

theorem injective_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f : U) :
    Injective f ↔ Injective f.val := by
  constructor
  · intro hf x y z hxz hyz
    obtain ⟨hxU, hzU⟩ := kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hxz)
    have hyU := (kpair_components_mem_of_mem_transitive hU
      (hU _ f.property _ hyz)).1
    exact congrArg Subtype.val (hf ⟨x, hxU⟩ ⟨y, hyU⟩ ⟨z, hzU⟩
      ((kpair_mem_subtype_iff hU f ⟨x, hxU⟩ ⟨z, hzU⟩).mpr hxz)
      ((kpair_mem_subtype_iff hU f ⟨y, hyU⟩ ⟨z, hzU⟩).mpr hyz))
  · intro hf x y z hxz hyz
    apply Subtype.ext
    exact hf x.val y.val z.val ((kpair_mem_subtype_iff hU f x z).mp hxz)
      ((kpair_mem_subtype_iff hU f y z).mp hyz)

theorem mem_of_mem_function_subtype (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) {X Y : U} {f : V}
    (hf : f ∈ Y.val ^ X.val) : f ∈ U := by
  apply transitiveSubtype_mem_of_subset hU hPow (X ×ˢ Y)
  simpa only [transitiveSubtype_prod_val hU] using subset_prod_of_mem_function hf

theorem cardLE_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X ≤# Y ↔ X.val ≤# Y.val := by
  constructor
  · rintro ⟨f, hf, hInj⟩
    exact ⟨f.val, (mem_function_subtype_iff hU f X Y).mp hf,
      (injective_subtype_iff hU f).mp hInj⟩
  · rintro ⟨f, hf, hInj⟩
    let fU : U := ⟨f, mem_of_mem_function_subtype hU hPow hf⟩
    exact ⟨fU, (mem_function_subtype_iff hU fU X Y).mpr hf,
      (injective_subtype_iff hU fU).mpr hInj⟩

theorem cardEQ_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X ≋ Y ↔ X.val ≋ Y.val :=
  and_congr (cardLE_subtype_iff hU hPow X Y) (cardLE_subtype_iff hU hPow Y X)

theorem cardLT_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (X Y : U) : X <# Y ↔ X.val <# Y.val :=
  and_congr (cardLE_subtype_iff hU hPow X Y) (not_congr (cardLE_subtype_iff hU hPow Y X))

theorem isCardinal_subtype_iff (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (κ : U) : IsCardinal κ ↔ IsCardinal κ.val := by
  constructor
  · intro hκ
    refine ⟨(isOrdinal_subtype_iff hU κ).mp hκ.1, ?_⟩
    intro α hα hEq
    let αU : U := ⟨α, hU _ κ.property _ hα⟩
    exact hκ.2 αU hα ((cardEQ_subtype_iff hU hPow αU κ).mpr hEq)
  · intro hκ
    refine ⟨(isOrdinal_subtype_iff hU κ).mpr hκ.1, ?_⟩
    intro α hα hEq
    exact hκ.2 α.val hα ((cardEQ_subtype_iff hU hPow α κ).mp hEq)

theorem isLimitOrdinal_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (a : U) :
    IsLimitOrdinal a ↔ IsLimitOrdinal a.val := by
  have he : (∅ : U).val = (∅ : V) := transitiveSubtype_empty_val hU
  constructor
  · intro ha
    refine ⟨(isOrdinal_subtype_iff hU a).mp ha.1, ?_, ?_⟩
    · intro h0
      exact ha.2.1 (Subtype.ext (h0.trans he.symm))
    · intro b hb
      let bU : U := ⟨b, hU a.val a.property b hb⟩
      have hs := ha.2.2 bU hb
      change (succ bU).val ∈ a.val at hs
      simpa only [transitiveSubtype_succ_val hU bU] using hs
  · intro ha
    refine ⟨(isOrdinal_subtype_iff hU a).mpr ha.1, ?_, ?_⟩
    · intro h0
      exact ha.2.1 ((congrArg Subtype.val h0).trans he)
    · intro b hb
      change (succ b).val ∈ a.val
      rw [transitiveSubtype_succ_val hU b]
      exact ha.2.2 b.val hb

theorem isCofinalFunction_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U) (f α X : U) :
    IsCofinalFunction f α X ↔ IsCofinalFunction f.val α.val X.val := by
  have hRange := range_subtype_val hU f
  have hUnion : (⋃ˢ range f).val = ⋃ˢ range f.val :=
    (transitiveSubtype_sUnion_val hU (range f)).trans (congrArg sUnion hRange)
  constructor
  · intro hf
    refine ⟨⟨(mem_function_subtype_iff hU f α X).mp hf.1.1, ?_⟩, ?_⟩
    · intro β hβ γ hγ hβγ
      let b : U := ⟨β, hU α.val α.property β hβ⟩
      let c : U := ⟨γ, hU α.val α.property γ hγ⟩
      have hi := hf.1.2 b hβ c hγ hβγ
      change (f ‘ b).val ∈ (f ‘ c).val at hi
      simpa only [value_subtype_val hU f b, value_subtype_val hU f c] using hi
    · refine ⟨?_, ?_⟩
      · simpa only [hRange] using (subset_subtype_iff hU (range f) X).mp hf.2.1
      · exact hUnion.symm.trans (congrArg Subtype.val hf.2.2)
  · intro hf
    refine ⟨⟨(mem_function_subtype_iff hU f α X).mpr hf.1.1, ?_⟩, ?_⟩
    · intro β hβ γ hγ hβγ
      change (f ‘ β).val ∈ (f ‘ γ).val
      rw [value_subtype_val hU f β, value_subtype_val hU f γ]
      exact hf.1.2 β.val hβ γ.val hγ hβγ
    · refine ⟨?_, Subtype.ext ?_⟩
      · apply (subset_subtype_iff hU (range f) X).mpr
        simpa only [hRange] using hf.2.1
      · exact hUnion.trans hf.2.2

theorem isRegular_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (κ : U)
    (hκ : IsLimitOrdinal κ.val) : IsRegular κ ↔ IsRegular κ.val := by
  have hκU := (isLimitOrdinal_subtype_iff hU κ).mpr hκ
  rw [hκU.isRegular_iff_no_short_cofinalFunction,
    hκ.isRegular_iff_no_short_cofinalFunction]
  constructor
  · intro h β hβ f hf
    let βU : U := ⟨β, hU κ.val κ.property β hβ⟩
    have hfU : f ∈ U := mem_of_mem_function_subtype hU hPow
      (X := βU) (Y := κ) hf.1.1
    exact h βU hβ ⟨f, hfU⟩
      ((isCofinalFunction_subtype_iff hU ⟨f, hfU⟩ βU κ).mpr hf)
  · intro h β hβ f hf
    exact h β.val hβ f.val ((isCofinalFunction_subtype_iff hU f β κ).mp hf)

theorem isStrongLimitCardinal_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (hω : (ω : V) ∈ U) (κ : U) :
    IsStrongLimitCardinal κ ↔ IsStrongLimitCardinal κ.val := by
  rw [isStrongLimitCardinal_iff_power, isStrongLimitCardinal_iff_power]
  have hw := transitiveSubtype_omega_val hU hω
  have hωsub : (ω : U) ⊆ κ ↔ (ω : V) ⊆ κ.val := by
    simpa only [hw] using subset_subtype_iff hU (ω : U) κ
  constructor
  · rintro ⟨hc, hi, hp⟩
    refine ⟨(isCardinal_subtype_iff hU hPow κ).mp hc, hωsub.mp hi, ?_⟩
    intro μ hμ hm
    let m : U := ⟨μ, hU κ.val κ.property μ hμ⟩
    have hs := hp m hμ ((isCardinal_subtype_iff hU hPow m).mpr hm)
    have hs' := (cardLT_subtype_iff hU hPow (℘ m) κ).mp hs
    simpa only [transitiveSubtype_power_val hU hPow m] using hs'
  · rintro ⟨hc, hi, hp⟩
    refine ⟨(isCardinal_subtype_iff hU hPow κ).mpr hc, hωsub.mpr hi, ?_⟩
    intro μ hμ hm
    apply (cardLT_subtype_iff hU hPow (℘ μ) κ).mpr
    simpa only [transitiveSubtype_power_val hU hPow μ] using
      hp μ.val hμ ((isCardinal_subtype_iff hU hPow μ).mp hm)

/-- Strong inaccessibility is absolute for transitive full-powerset `ZF` models containing `ω`. -/
theorem isInaccessible_subtype_iff
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (hPow : ∀ a : U, ℘ a.val ∈ U) (hω : (ω : V) ∈ U) (κ : U) :
    IsInaccessible κ ↔ IsInaccessible κ.val := by
  have hs := isStrongLimitCardinal_subtype_iff hU hPow hω κ
  have hw := transitiveSubtype_omega_val hU hω
  constructor
  · intro hi
    have ht := hs.mp hi.1
    refine ⟨ht, (isRegular_subtype_iff hU hPow κ
      (isLimitOrdinal_of_isCardinal_of_ω_subset ht.1 ht.2.1)).mp hi.2.1, ?_⟩
    intro he
    exact hi.2.2 (Subtype.ext (he.trans hw.symm))
  · intro hi
    refine ⟨hs.mpr hi.1, (isRegular_subtype_iff hU hPow κ
      (isLimitOrdinal_of_isCardinal_of_ω_subset hi.1.1 hi.1.2.1)).mpr hi.2.1, ?_⟩
    intro he
    exact hi.2.2 ((congrArg Subtype.val he).trans hw)

end TransitiveSubtypeAbsoluteness

end FFL.FirstOrder.SetTheory
