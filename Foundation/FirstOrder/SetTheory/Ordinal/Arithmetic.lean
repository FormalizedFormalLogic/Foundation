module

public import Foundation.FirstOrder.SetTheory.Recursion.SuccLimit

/-!
# Ordinal arithmetic

This file defines ordinal addition and multiplication by transfinite recursion via
`Recursion.SuccLimit`, establishes their definability, algebraic laws (monotonicity, associativity,
left distributivity), ordinal subtraction, and ordinal division with remainder, and equips
`Ordinal V` with `Add` and `Mul` instances.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 2]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Ordinal addition -/

/-- Blueprint for ordinal addition `β ↦ α + β` parameterized by `α`. -/
def ordAddBlueprint : Recursion.SuccLimit.Blueprint 1 :=
  .sUnion “y a. y = a” “y prev β a. !SetTheory.succ.dfn y prev”

/-- Model-level transfinite recursion construction for ordinal addition. -/
noncomputable def ordAddConstruction : Recursion.SuccLimit.Construction V ordAddBlueprint where
  zero v := v 0
  succ _ _ prev := succ prev
  limit _ f := ⋃ˢ range f
  zero_defined := .mk fun v ↦ by
    simp [ordAddBlueprint, Recursion.SuccLimit.Blueprint.sUnion]
  succ_defined := .mk fun v ↦ by
    simp [ordAddBlueprint, Recursion.SuccLimit.Blueprint.sUnion]
  limit_defined := .mk fun v ↦ by
    simp [ordAddBlueprint, Recursion.SuccLimit.Blueprint.sUnion]

/-- Set-level ordinal addition `α + β` (defined by recursion in `β`). -/
noncomputable def ordAdd (α β : V) : V :=
  (ordAddConstruction (V := V)).result ![α] β

def ordAdd.dfn : SetTheorySemisentence 3 :=
  “y α β. !ordAddBlueprint.resultDef y β α”

instance ordAdd.defined : ℒₛₑₜ-function₂[V] ordAdd via ordAdd.dfn := .mk fun v ↦ by
  simpa [ordAdd.dfn, ordAdd, Matrix.constant_eq_singleton] using
    (ordAddConstruction (V := V)).result_defined_iff ![v 0, v 2, v 1]

instance ordAdd.definable : ℒₛₑₜ-function₂[V] ordAdd := ordAdd.defined.to_definable

@[simp] lemma ordAdd_empty (α : V) : ordAdd α ∅ = α :=
  (ordAddConstruction (V := V)).result_empty ![α]

@[simp] lemma ordAdd_zero (α : V) : ordAdd α 0 = α :=
  (ordAddConstruction (V := V)).result_zero ![α]

@[simp] lemma ordAdd_succ (α β : V) [IsOrdinal β] :
    ordAdd α (succ β) = succ (ordAdd α β) :=
  (ordAddConstruction (V := V)).result_succ ![α] β

lemma ordAdd_limit (α : V) {β : V} (hβ : IsLimitOrdinal β) :
    ordAdd α β = ⋃ˢ repl (ordAdd α) (by definability) β :=
  (ordAddConstruction (V := V)).result_limit_sUnion ![α] (fun _ ↦ rfl) hβ

lemma mem_ordAdd_limit_iff (α : V) {β x : V} (hβ : IsLimitOrdinal β) :
    x ∈ ordAdd α β ↔ ∃ γ ∈ β, x ∈ ordAdd α γ :=
  (ordAddConstruction (V := V)).mem_result_limit_sUnion_iff ![α] (fun _ ↦ rfl) hβ

instance ordAdd_isOrdinal (α β : V) [hα : IsOrdinal α] [hβ : IsOrdinal β] :
    IsOrdinal (ordAdd α β) := by
  suffices ∀ γ : Ordinal V, IsOrdinal (ordAdd α γ.val) from this ⟨β, hβ⟩
  apply transfinite_induction_cases (fun γ ↦ IsOrdinal (ordAdd α γ)) (by definability)
  · simpa using hα
  · intro γ ih
    simpa [Ordinal.succ_val] using IsOrdinal.succ (α := ordAdd α γ.val) (h := ih)
  · intro γ hlim ih
    rw [ordAdd_limit α hlim]
    refine IsOrdinal.sUnion fun x hx ↦ ?_
    obtain ⟨δ, hδγ, rfl⟩ := (repl_spec _).mp hx
    exact ih ⟨δ, IsOrdinal.of_mem (h := hlim.isOrdinal) hδγ⟩ hδγ

lemma ordAdd_strictMono_right (α : V) {β γ : V} [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ]
    (h : β ∈ γ) : ordAdd α β ∈ ordAdd α γ := by
  suffices ∀ γ' : Ordinal V, ∀ β' ∈ γ'.val, ordAdd α β' ∈ ordAdd α γ'.val from
    this ⟨γ, hγ⟩ β h
  apply transfinite_induction_cases
    (fun γ' ↦ ∀ β' ∈ γ', ordAdd α β' ∈ ordAdd α γ') (by definability)
  · intro _ hmem; exact (not_mem_empty hmem).elim
  · intro δ ih β' hβ'
    rw [Ordinal.succ_val, ordAdd_succ]
    rcases mem_succ_iff.mp hβ' with rfl | hlt
    · exact mem_succ_self _
    · exact mem_succ_iff.mpr (Or.inr (ih β' hlt))
  · intro δ hlim ih β' hβ'
    have hsucc : succ β' ∈ δ.val := hlim.succ_mem hβ'
    have : IsOrdinal β' := IsOrdinal.of_mem (h := δ.ordinal) hβ'
    have h₁ : ordAdd α β' ∈ ordAdd α (succ β') := by
      rw [ordAdd_succ]; exact mem_succ_self _
    exact (mem_ordAdd_limit_iff α hlim).mpr ⟨succ β', hsucc, h₁⟩

lemma ordAdd_mono_right (α : V) {β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ]
    (h : β ⊆ γ) : ordAdd α β ⊆ ordAdd α γ := by
  rcases IsOrdinal.subset_iff.mp h with rfl | hlt
  · exact subset_refl _
  · exact IsOrdinal.subset_iff.mpr (Or.inr (ordAdd_strictMono_right α hlt))

lemma ordAdd_lt_iff_right (α : V) {β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ] :
    ordAdd α β ∈ ordAdd α γ ↔ β ∈ γ := by
  constructor
  · intro hlt
    rcases IsOrdinal.mem_trichotomy β γ with h | rfl | h
    · exact h
    · exact (mem_irrefl _ hlt).elim
    · exact (mem_asymm hlt (ordAdd_strictMono_right α h)).elim
  · exact ordAdd_strictMono_right α

lemma ordAdd_inj_right (α : V) {β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ]
    (h : ordAdd α β = ordAdd α γ) : β = γ := by
  rcases IsOrdinal.mem_trichotomy β γ with hlt | heq | hgt
  · exact (mem_irrefl _ (h ▸ ordAdd_strictMono_right α hlt)).elim
  · exact heq
  · exact (mem_irrefl _ (h ▸ ordAdd_strictMono_right α hgt)).elim

@[simp] lemma ordAdd_zero_left (β : V) [hβ : IsOrdinal β] : ordAdd 0 β = β := by
  suffices ∀ γ : Ordinal V, ordAdd 0 γ.val = γ.val from this ⟨β, hβ⟩
  apply transfinite_induction_cases (fun γ ↦ ordAdd 0 γ = γ) (by definability)
  · simp [zero_def]
  · intro γ ih; simp [Ordinal.succ_val, ih]
  · intro γ hlim ih
    ext x
    rw [mem_ordAdd_limit_iff 0 hlim]
    constructor
    · rintro ⟨δ, hδγ, hx⟩
      have hEq : ordAdd 0 δ = δ := ih ⟨δ, IsOrdinal.of_mem (h := γ.ordinal) hδγ⟩ hδγ
      exact γ.ordinal.transitive δ hδγ x (hEq ▸ hx)
    · intro hx
      have hsucc : succ x ∈ γ.val := hlim.succ_mem hx
      have hEq : ordAdd 0 (succ x) = succ x :=
        ih ⟨succ x, IsOrdinal.of_mem (h := γ.ordinal) hsucc⟩ hsucc
      exact ⟨succ x, hsucc, hEq.symm ▸ mem_succ_self x⟩

lemma subset_ordAdd_left (α β : V) [IsOrdinal α] [IsOrdinal β] : α ⊆ ordAdd α β := by
  simpa using ordAdd_mono_right α (empty_subset β)

lemma subset_ordAdd_right (α β : V) [IsOrdinal α] [IsOrdinal β] : β ⊆ ordAdd α β :=
  strictIncreasing_subset_value (F := ordAdd α) (by definability)
    (fun _ _ h ↦ ordAdd_strictMono_right α h)
    (fun h ↦ ordAdd_isOrdinal α _ (hβ := h))

lemma ordAdd_isLimitOrdinal (α : V) {β : V} [IsOrdinal α] (hβ : IsLimitOrdinal β) :
    IsLimitOrdinal (ordAdd α β) := by
  have : IsOrdinal β := hβ.isOrdinal
  have hne : ordAdd α β ≠ ∅ := by
    intro h0
    have h₁ : ∅ ∈ β :=
      IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp hβ.ne_empty)
    exact not_mem_empty (h0 ▸ ordAdd_strictMono_right α h₁)
  refine ⟨inferInstance, hne, fun x hx ↦ ?_⟩
  obtain ⟨δ, hδβ, hxδ⟩ := (mem_ordAdd_limit_iff α hβ).mp hx
  have : IsOrdinal δ := IsOrdinal.of_mem (h := hβ.isOrdinal) hδβ
  have : IsOrdinal x := IsOrdinal.of_mem hxδ
  have hx' : succ x ⊆ ordAdd α δ := Ordinal.subset_succ_iff.mpr hxδ
  have hmem : succ x ∈ ordAdd α (succ δ) := by
    rw [ordAdd_succ]
    exact IsOrdinal.subset_iff.mp hx' |>.elim (fun h ↦ h ▸ mem_succ_self _)
      (fun h ↦ mem_succ_iff.mpr (Or.inr h))
  exact (mem_ordAdd_limit_iff α hβ).mpr ⟨succ δ, hβ.succ_mem hδβ, hmem⟩

lemma ordAdd_assoc (α β γ : V) [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ] :
    ordAdd (ordAdd α β) γ = ordAdd α (ordAdd β γ) := by
  suffices ∀ ξ : Ordinal V, ordAdd (ordAdd α β) ξ.val = ordAdd α (ordAdd β ξ.val) from
    this ⟨γ, hγ⟩
  apply transfinite_induction_cases
    (fun ξ ↦ ordAdd (ordAdd α β) ξ = ordAdd α (ordAdd β ξ)) (by definability)
  · simp
  · intro ξ ih; simp [Ordinal.succ_val, ih]
  · intro ξ hlim ih
    have hlim' : IsLimitOrdinal (ordAdd β ξ.val) := ordAdd_isLimitOrdinal β hlim
    ext x
    rw [mem_ordAdd_limit_iff (ordAdd α β) hlim, mem_ordAdd_limit_iff α hlim']
    constructor
    · rintro ⟨δ, hδξ, hx⟩
      have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
      have hEq := ih ⟨δ, hδord⟩ hδξ
      exact ⟨ordAdd β δ, ordAdd_strictMono_right β hδξ, hEq ▸ hx⟩
    · rintro ⟨η, hη, hx⟩
      obtain ⟨δ, hδξ, hηδ⟩ := (mem_ordAdd_limit_iff β hlim).mp hη
      have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
      have : IsOrdinal η := IsOrdinal.of_mem hηδ
      have hx' : x ∈ ordAdd α (ordAdd β δ) :=
        (ordAdd_mono_right α (IsOrdinal.subset_iff.mpr (Or.inr hηδ))) x hx
      exact ⟨δ, hδξ, (ih ⟨δ, hδord⟩ hδξ).symm ▸ hx'⟩

lemma ordAdd_mono_left {α β : V} (γ : V) [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ]
    (h : α ⊆ β) : ordAdd α γ ⊆ ordAdd β γ := by
  suffices ∀ ξ : Ordinal V, ordAdd α ξ.val ⊆ ordAdd β ξ.val from this ⟨γ, hγ⟩
  apply transfinite_induction_cases (fun ξ ↦ ordAdd α ξ ⊆ ordAdd β ξ) (by definability)
  · simpa using h
  · intro ξ ih x hx
    rw [Ordinal.succ_val, ordAdd_succ] at hx ⊢
    rcases mem_succ_iff.mp hx with rfl | hlt
    · exact IsOrdinal.subset_iff.mp ih |>.elim (fun hEq ↦ hEq ▸ mem_succ_self _)
        (fun hlt' ↦ mem_succ_iff.mpr (Or.inr hlt'))
    · exact mem_succ_iff.mpr (Or.inr (ih x hlt))
  · intro ξ hlim ih x hx
    obtain ⟨δ, hδξ, hxδ⟩ := (mem_ordAdd_limit_iff α hlim).mp hx
    have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
    exact (mem_ordAdd_limit_iff β hlim).mpr ⟨δ, hδξ, ih ⟨δ, hδord⟩ hδξ x hxδ⟩

/-- **Ordinal subtraction**: for any ordinals `α ⊆ γ`, there is a unique ordinal `δ` with
`ordAdd α δ = γ`. -/
theorem existsUnique_ordAdd_eq_of_subset {α γ : V} [IsOrdinal α] [hγ : IsOrdinal γ]
    (h : α ⊆ γ) : ∃! δ : Ordinal V, ordAdd α δ.val = γ := by
  have hP : ℒₛₑₜ-predicate[V] (fun ξ ↦ γ ⊆ ordAdd α ξ) := by definability
  obtain ⟨δ, hδle, hleast⟩ := exists_minimal _ hP ⟨⟨γ, hγ⟩, subset_ordAdd_right α γ⟩
  have hEq : ordAdd α δ.val = γ := by
    rcases IsOrdinal.subset_iff.mp hδle with hEq | hlt
    · exact hEq.symm
    · exfalso
      rcases δ.zero_or_succ_or_limit with rfl | ⟨β, rfl⟩ | hlim
      · rw [Ordinal.bot_val_eq, ordAdd_empty] at hlt
        exact mem_irrefl γ (h γ hlt)
      · have hnot : ¬γ ⊆ ordAdd α β.val := fun hsub ↦
          not_lt_of_ge (hleast β hsub) (Ordinal.lt_succ β)
        have hβlt : ordAdd α β.val ∈ γ := by
          rcases IsOrdinal.mem_trichotomy (ordAdd α β.val) γ with h₁ | rfl | h₁
          · exact h₁
          · exact (hnot (subset_refl _)).elim
          · exact (hnot (IsOrdinal.subset_iff.mpr (Or.inr h₁))).elim
        have hsucc : ordAdd α β.succ.val ⊆ γ := by
          rw [Ordinal.succ_val, ordAdd_succ]
          exact Ordinal.subset_succ_iff.mpr hβlt
        exact mem_irrefl γ (hsucc γ hlt)
      · obtain ⟨β, hβδ, hγβ⟩ := (mem_ordAdd_limit_iff α hlim).mp hlt
        have hβord : IsOrdinal β := IsOrdinal.of_mem (h := δ.ordinal) hβδ
        have hsub : γ ⊆ ordAdd α β := IsOrdinal.subset_iff.mpr (Or.inr hγβ)
        exact not_lt_of_ge (hleast ⟨β, hβord⟩ hsub) hβδ
  exact ExistsUnique.intro δ hEq fun δ' hδ' ↦
    Ordinal.ext (ordAdd_inj_right α (hδ'.trans hEq.symm))

/-! ### Ordinal multiplication -/

/-- Blueprint for ordinal multiplication `β ↦ α * β` parameterized by `α`. -/
def ordMulBlueprint : Recursion.SuccLimit.Blueprint 1 :=
  .sUnion “y a. !isEmpty y” “y prev β a. !ordAdd.dfn y prev a”

/-- Model-level transfinite recursion construction for ordinal multiplication. -/
noncomputable def ordMulConstruction : Recursion.SuccLimit.Construction V ordMulBlueprint where
  zero _ := ∅
  succ v _ prev := ordAdd prev (v 0)
  limit _ f := ⋃ˢ range f
  zero_defined := .mk fun v ↦ by
    simp [ordMulBlueprint, Recursion.SuccLimit.Blueprint.sUnion, isEmpty_iff_eq_empty]
  succ_defined := .mk fun v ↦ by
    simp [ordMulBlueprint, Recursion.SuccLimit.Blueprint.sUnion]
  limit_defined := .mk fun v ↦ by
    simp [ordMulBlueprint, Recursion.SuccLimit.Blueprint.sUnion]

/-- Set-level ordinal multiplication `α * β` (defined by recursion in `β`). -/
noncomputable def ordMul (α β : V) : V :=
  (ordMulConstruction (V := V)).result ![α] β

def ordMul.dfn : SetTheorySemisentence 3 :=
  “y α β. !ordMulBlueprint.resultDef y β α”

instance ordMul.defined : ℒₛₑₜ-function₂[V] ordMul via ordMul.dfn := .mk fun v ↦ by
  simpa [ordMul.dfn, ordMul, Matrix.constant_eq_singleton] using
    (ordMulConstruction (V := V)).result_defined_iff ![v 0, v 2, v 1]

instance ordMul.definable : ℒₛₑₜ-function₂[V] ordMul := ordMul.defined.to_definable

@[simp] lemma ordMul_empty (α : V) : ordMul α ∅ = ∅ :=
  (ordMulConstruction (V := V)).result_empty ![α]

@[simp] lemma ordMul_zero (α : V) : ordMul α 0 = 0 := by
  simp [zero_def]

@[simp] lemma ordMul_succ (α β : V) [IsOrdinal β] :
    ordMul α (succ β) = ordAdd (ordMul α β) α :=
  (ordMulConstruction (V := V)).result_succ ![α] β

lemma ordMul_limit (α : V) {β : V} (hβ : IsLimitOrdinal β) :
    ordMul α β = ⋃ˢ repl (ordMul α) (by definability) β :=
  (ordMulConstruction (V := V)).result_limit_sUnion ![α] (fun _ ↦ rfl) hβ

lemma mem_ordMul_limit_iff (α : V) {β x : V} (hβ : IsLimitOrdinal β) :
    x ∈ ordMul α β ↔ ∃ γ ∈ β, x ∈ ordMul α γ :=
  (ordMulConstruction (V := V)).mem_result_limit_sUnion_iff ![α] (fun _ ↦ rfl) hβ

instance ordMul_isOrdinal (α β : V) [IsOrdinal α] [hβ : IsOrdinal β] :
    IsOrdinal (ordMul α β) := by
  suffices ∀ γ : Ordinal V, IsOrdinal (ordMul α γ.val) from this ⟨β, hβ⟩
  apply transfinite_induction_cases (fun γ ↦ IsOrdinal (ordMul α γ)) (by definability)
  · simp
  · intro γ ih
    rw [Ordinal.succ_val, ordMul_succ]
    exact ordAdd_isOrdinal (ordMul α γ.val) α (hα := ih)
  · intro γ hlim ih
    rw [ordMul_limit α hlim]
    refine IsOrdinal.sUnion fun x hx ↦ ?_
    obtain ⟨δ, hδγ, rfl⟩ := (repl_spec _).mp hx
    exact ih ⟨δ, IsOrdinal.of_mem (h := hlim.isOrdinal) hδγ⟩ hδγ

@[simp] lemma ordMul_zero_left (β : V) [hβ : IsOrdinal β] : ordMul 0 β = 0 := by
  suffices ∀ γ : Ordinal V, ordMul 0 γ.val = 0 from this ⟨β, hβ⟩
  apply transfinite_induction_cases (fun γ ↦ ordMul 0 γ = 0) (by definability)
  · simp [zero_def]
  · intro γ ih; simp [Ordinal.succ_val, ih]
  · intro γ hlim ih
    ext x
    rw [mem_ordMul_limit_iff 0 hlim]
    constructor
    · rintro ⟨δ, hδγ, hx⟩
      have hEq : ordMul 0 δ = 0 := ih ⟨δ, IsOrdinal.of_mem (h := γ.ordinal) hδγ⟩ hδγ
      exact (not_mem_empty (zero_def (V := V) ▸ hEq ▸ hx)).elim
    · intro hx; exact (not_mem_empty (zero_def (V := V) ▸ hx)).elim

@[simp] lemma ordMul_one_right (α : V) [IsOrdinal α] : ordMul α 1 = α := by
  have h1 : (1 : V) = succ (0 : V) := rfl
  rw [h1, ordMul_succ, ordMul_zero, ordAdd_zero_left]

@[simp] lemma ordMul_one_left (β : V) [hβ : IsOrdinal β] : ordMul 1 β = β := by
  suffices ∀ γ : Ordinal V, ordMul 1 γ.val = γ.val from this ⟨β, hβ⟩
  apply transfinite_induction_cases (fun γ ↦ ordMul 1 γ = γ) (by definability)
  · simp
  · intro γ ih
    have h1 : (1 : V) = succ (0 : V) := rfl
    rw [Ordinal.succ_val, ordMul_succ, ih, h1, ordAdd_succ, ordAdd_zero]
  · intro γ hlim ih
    ext x
    rw [mem_ordMul_limit_iff 1 hlim]
    constructor
    · rintro ⟨δ, hδγ, hx⟩
      have hEq : ordMul 1 δ = δ := ih ⟨δ, IsOrdinal.of_mem (h := γ.ordinal) hδγ⟩ hδγ
      exact γ.ordinal.transitive δ hδγ x (hEq ▸ hx)
    · intro hx
      have hsucc : succ x ∈ γ.val := hlim.succ_mem hx
      have hEq : ordMul 1 (succ x) = succ x :=
        ih ⟨succ x, IsOrdinal.of_mem (h := γ.ordinal) hsucc⟩ hsucc
      exact ⟨succ x, hsucc, hEq.symm ▸ mem_succ_self x⟩

lemma ordMul_strictMono_right {α β γ : V} [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ]
    (hα0 : (0 : V) ∈ α) (h : β ∈ γ) : ordMul α β ∈ ordMul α γ := by
  suffices ∀ γ' : Ordinal V, ∀ β' ∈ γ'.val, ordMul α β' ∈ ordMul α γ'.val from
    this ⟨γ, hγ⟩ β h
  apply transfinite_induction_cases
    (fun γ' ↦ ∀ β' ∈ γ', ordMul α β' ∈ ordMul α γ') (by definability)
  · intro _ hmem; exact (not_mem_empty hmem).elim
  · intro δ ih β' hβ'
    rw [Ordinal.succ_val, ordMul_succ]
    have hstep : ordMul α δ.val ∈ ordAdd (ordMul α δ.val) α := by
      simpa using ordAdd_strictMono_right (ordMul α δ.val) hα0
    rcases mem_succ_iff.mp hβ' with rfl | hlt
    · exact hstep
    · exact IsTransitive.mem_trans IsOrdinal.toIsTransitive (ih β' hlt) hstep
  · intro δ hlim ih β' hβ'
    have hsucc : succ β' ∈ δ.val := hlim.succ_mem hβ'
    have : IsOrdinal β' := IsOrdinal.of_mem (h := δ.ordinal) hβ'
    have hstep : ordMul α β' ∈ ordMul α (succ β') := by
      rw [ordMul_succ]; simpa using ordAdd_strictMono_right (ordMul α β') hα0
    exact (mem_ordMul_limit_iff α hlim).mpr ⟨succ β', hsucc, hstep⟩

lemma ordMul_mono_right (α : V) {β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ]
    (h : β ⊆ γ) : ordMul α β ⊆ ordMul α γ := by
  by_cases hα0 : α = 0
  · subst hα0; simp
  · have hpos : (0 : V) ∈ α := by
      simpa [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
        (ne_empty_iff_isNonempty.mp (zero_def (V := V) ▸ hα0))
    rcases IsOrdinal.subset_iff.mp h with rfl | hlt
    · exact subset_refl _
    · exact IsOrdinal.subset_iff.mpr (Or.inr (ordMul_strictMono_right hpos hlt))

lemma ordMul_lt_iff_right {α β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ]
    (hα0 : (0 : V) ∈ α) : ordMul α β ∈ ordMul α γ ↔ β ∈ γ := by
  constructor
  · intro hlt
    rcases IsOrdinal.mem_trichotomy β γ with h | rfl | h
    · exact h
    · exact (mem_irrefl _ hlt).elim
    · exact (mem_asymm hlt (ordMul_strictMono_right hα0 h)).elim
  · exact ordMul_strictMono_right hα0

lemma ordMul_inj_right {α β γ : V} [IsOrdinal α] [IsOrdinal β] [IsOrdinal γ]
    (hα0 : (0 : V) ∈ α) (h : ordMul α β = ordMul α γ) : β = γ := by
  rcases IsOrdinal.mem_trichotomy β γ with hlt | heq | hgt
  · exact (mem_irrefl _ (h ▸ ordMul_strictMono_right hα0 hlt)).elim
  · exact heq
  · exact (mem_irrefl _ (h ▸ ordMul_strictMono_right hα0 hgt)).elim

lemma subset_ordMul_right {α β : V} [IsOrdinal α] [IsOrdinal β] (hα0 : (0 : V) ∈ α) :
    β ⊆ ordMul α β :=
  strictIncreasing_subset_value (F := ordMul α) (by definability)
    (fun _ _ h ↦ ordMul_strictMono_right hα0 h)
    (fun h ↦ ordMul_isOrdinal α _ (hβ := h))

lemma ordMul_isLimitOrdinal {α β : V} [IsOrdinal α] (hα0 : (0 : V) ∈ α)
    (hβ : IsLimitOrdinal β) : IsLimitOrdinal (ordMul α β) := by
  have : IsOrdinal β := hβ.isOrdinal
  have hne : ordMul α β ≠ ∅ := by
    intro h0
    have h₁ : ∅ ∈ β :=
      IsOrdinal.empty_mem_iff_nonempty.mpr (ne_empty_iff_isNonempty.mp hβ.ne_empty)
    exact not_mem_empty (h0 ▸ ordMul_strictMono_right hα0 h₁)
  refine ⟨inferInstance, hne, fun x hx ↦ ?_⟩
  obtain ⟨δ, hδβ, hxδ⟩ := (mem_ordMul_limit_iff α hβ).mp hx
  have : IsOrdinal δ := IsOrdinal.of_mem (h := hβ.isOrdinal) hδβ
  have : IsOrdinal x := IsOrdinal.of_mem hxδ
  have hx' : succ x ⊆ ordMul α δ := Ordinal.subset_succ_iff.mpr hxδ
  have hstep : ordMul α δ ∈ ordMul α (succ δ) := ordMul_strictMono_right hα0 (mem_succ_self δ)
  have hmem : succ x ∈ ordMul α (succ δ) :=
    IsOrdinal.subset_iff.mp hx' |>.elim (fun h ↦ h ▸ hstep)
      (fun h ↦ IsTransitive.mem_trans IsOrdinal.toIsTransitive h hstep)
  exact (mem_ordMul_limit_iff α hβ).mpr ⟨succ δ, hβ.succ_mem hδβ, hmem⟩

lemma ordMul_add_distrib_left (α β γ : V) [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ] :
    ordMul α (ordAdd β γ) = ordAdd (ordMul α β) (ordMul α γ) := by
  by_cases hα0 : α = 0
  · subst hα0; simp
  · have hpos : (0 : V) ∈ α := by
      simpa [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
        (ne_empty_iff_isNonempty.mp (zero_def (V := V) ▸ hα0))
    suffices ∀ ξ : Ordinal V,
        ordMul α (ordAdd β ξ.val) = ordAdd (ordMul α β) (ordMul α ξ.val) from
      this ⟨γ, hγ⟩
    apply transfinite_induction_cases
      (fun ξ ↦ ordMul α (ordAdd β ξ) = ordAdd (ordMul α β) (ordMul α ξ)) (by definability)
    · simp
    · intro ξ ih
      rw [Ordinal.succ_val, ordAdd_succ, ordMul_succ, ih, ordMul_succ, ordAdd_assoc]
    · intro ξ hlim ih
      have hlim1 : IsLimitOrdinal (ordAdd β ξ.val) := ordAdd_isLimitOrdinal β hlim
      have hlim2 : IsLimitOrdinal (ordMul α ξ.val) := ordMul_isLimitOrdinal hpos hlim
      ext x
      rw [mem_ordMul_limit_iff α hlim1, mem_ordAdd_limit_iff (ordMul α β) hlim2]
      constructor
      · rintro ⟨η, hη, hx⟩
        obtain ⟨δ, hδξ, hηδ⟩ := (mem_ordAdd_limit_iff β hlim).mp hη
        have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
        have : IsOrdinal η := IsOrdinal.of_mem hηδ
        have hx' : x ∈ ordMul α (ordAdd β δ) :=
          (ordMul_mono_right α (IsOrdinal.subset_iff.mpr (Or.inr hηδ))) x hx
        exact ⟨ordMul α δ, ordMul_strictMono_right hpos hδξ, (ih ⟨δ, hδord⟩ hδξ) ▸ hx'⟩
      · rintro ⟨η, hη, hx⟩
        obtain ⟨δ, hδξ, hηδ⟩ := (mem_ordMul_limit_iff α hlim).mp hη
        have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
        have : IsOrdinal η := IsOrdinal.of_mem hηδ
        have hx' : x ∈ ordAdd (ordMul α β) (ordMul α δ) :=
          (ordAdd_mono_right (ordMul α β) (IsOrdinal.subset_iff.mpr (Or.inr hηδ))) x hx
        exact ⟨ordAdd β δ, ordAdd_strictMono_right β hδξ, (ih ⟨δ, hδord⟩ hδξ).symm ▸ hx'⟩

lemma ordMul_assoc (α β γ : V) [IsOrdinal α] [IsOrdinal β] [hγ : IsOrdinal γ] :
    ordMul (ordMul α β) γ = ordMul α (ordMul β γ) := by
  by_cases hβ0 : β = 0
  · subst hβ0; simp
  · have hpos : (0 : V) ∈ β := by
      simpa [zero_def] using IsOrdinal.empty_mem_iff_nonempty.mpr
        (ne_empty_iff_isNonempty.mp (zero_def (V := V) ▸ hβ0))
    suffices ∀ ξ : Ordinal V, ordMul (ordMul α β) ξ.val = ordMul α (ordMul β ξ.val) from
      this ⟨γ, hγ⟩
    apply transfinite_induction_cases
      (fun ξ ↦ ordMul (ordMul α β) ξ = ordMul α (ordMul β ξ)) (by definability)
    · simp
    · intro ξ ih
      rw [Ordinal.succ_val, ordMul_succ, ih, ordMul_succ, ordMul_add_distrib_left]
    · intro ξ hlim ih
      have hlim' : IsLimitOrdinal (ordMul β ξ.val) := ordMul_isLimitOrdinal hpos hlim
      ext x
      rw [mem_ordMul_limit_iff (ordMul α β) hlim, mem_ordMul_limit_iff α hlim']
      constructor
      · rintro ⟨δ, hδξ, hx⟩
        have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
        exact ⟨ordMul β δ, ordMul_strictMono_right hpos hδξ, (ih ⟨δ, hδord⟩ hδξ) ▸ hx⟩
      · rintro ⟨η, hη, hx⟩
        obtain ⟨δ, hδξ, hηδ⟩ := (mem_ordMul_limit_iff β hlim).mp hη
        have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := ξ.ordinal) hδξ
        have : IsOrdinal η := IsOrdinal.of_mem hηδ
        have hx' : x ∈ ordMul α (ordMul β δ) :=
          (ordMul_mono_right α (IsOrdinal.subset_iff.mpr (Or.inr hηδ))) x hx
        exact ⟨δ, hδξ, (ih ⟨δ, hδord⟩ hδξ).symm ▸ hx'⟩

/-- **Ordinal division with remainder**: for any ordinal `α` with `0 ∈ α` and any ordinal `γ`, there
exist unique ordinals `δ, ρ` with `ρ ∈ α` and `ordAdd (ordMul α δ) ρ = γ`. -/
theorem existsUnique_ordMul_add_eq {α γ : V} [IsOrdinal α] [hγ : IsOrdinal γ]
    (hα0 : (0 : V) ∈ α) :
    ∃! p : Ordinal V × Ordinal V, p.2.val ∈ α ∧ ordAdd (ordMul α p.1.val) p.2.val = γ := by
  have hP : ℒₛₑₜ-predicate[V] (fun ξ ↦ γ ∈ ordMul α ξ) := by definability
  have hex : ∃ ξ : Ordinal V, γ ∈ ordMul α ξ.val := by
    use ⟨succ γ, inferInstance⟩
    have h₁ : γ ⊆ ordMul α γ := subset_ordMul_right hα0
    have h₂ : ordMul α γ ∈ ordMul α (succ γ) := ordMul_strictMono_right hα0 (mem_succ_self γ)
    rcases IsOrdinal.subset_iff.mp h₁ with hEq | hlt
    · exact Eq.subst (motive := fun x ↦ x ∈ ordMul α (succ γ)) hEq.symm h₂
    · exact IsTransitive.mem_trans IsOrdinal.toIsTransitive hlt h₂
  obtain ⟨ξ, hξgt, hleast⟩ := exists_minimal _ hP hex
  rcases ξ.zero_or_succ_or_limit with rfl | ⟨δ, rfl⟩ | hlim
  · exact (not_mem_empty (ordMul_empty α ▸ hξgt)).elim
  · have hδle : ordMul α δ.val ⊆ γ := by
      have hnot : γ ∉ ordMul α δ.val := fun hlt ↦
        not_lt_of_ge (hleast δ hlt) (Ordinal.lt_succ δ)
      rcases IsOrdinal.mem_trichotomy (ordMul α δ.val) γ with h | rfl | h
      · exact IsOrdinal.subset_iff.mpr (Or.inr h)
      · exact subset_refl _
      · exact (hnot h).elim
    obtain ⟨ρ, hρeq, _⟩ := existsUnique_ordAdd_eq_of_subset hδle
    have hρlt : ρ.val ∈ α := by
      rw [Ordinal.succ_val, ordMul_succ] at hξgt
      exact (ordAdd_lt_iff_right (ordMul α δ.val)).mp (hρeq.symm ▸ hξgt)
    refine ExistsUnique.intro (δ, ρ) ⟨hρlt, hρeq⟩ ?_
    rintro ⟨δ', ρ'⟩ ⟨hρ'lt, hρ'eq⟩
    have hδEq : δ' = δ := by
      have hlt_contra {d₁ d₂ r₁ r₂ : Ordinal V} (hr₁ : r₁.val ∈ α)
          (heq : ordAdd (ordMul α d₁.val) r₁.val = ordAdd (ordMul α d₂.val) r₂.val)
          (hd : d₁ < d₂) : False := by
        have h₁ : ordAdd (ordMul α d₁.val) r₁.val ∈ ordMul α d₁.succ.val := by
          rw [Ordinal.succ_val, ordMul_succ]; exact ordAdd_strictMono_right _ hr₁
        have h₂ : ordMul α d₁.succ.val ⊆ ordMul α d₂.val :=
          ordMul_mono_right α (Ordinal.subset_succ_iff.mpr hd)
        have h₃ : ordMul α d₂.val ⊆ ordAdd (ordMul α d₂.val) r₂.val := subset_ordAdd_left _ _
        exact mem_irrefl _ (h₃ _ (h₂ _ (heq ▸ h₁)))
      rcases lt_trichotomy δ' δ with h | h | h
      · exact (hlt_contra hρ'lt (hρ'eq.trans hρeq.symm) h).elim
      · exact h
      · exact (hlt_contra hρlt (hρeq.trans hρ'eq.symm) h).elim
    subst hδEq
    have hρEq : ρ' = ρ := Ordinal.ext (ordAdd_inj_right (ordMul α δ'.val) (hρ'eq.trans hρeq.symm))
    exact Prod.ext rfl hρEq
  · obtain ⟨β, hβξ, hγβ⟩ := (mem_ordMul_limit_iff α hlim).mp hξgt
    have hβord : IsOrdinal β := IsOrdinal.of_mem (h := ξ.ordinal) hβξ
    exact (not_lt_of_ge (hleast ⟨β, hβord⟩ hγβ) hβξ).elim

/-! ### Algebraic instances on `Ordinal V` -/

namespace Ordinal

noncomputable instance : Add (Ordinal V) :=
  ⟨fun α β ↦ ⟨ordAdd α.val β.val, inferInstance⟩⟩

noncomputable instance : Mul (Ordinal V) :=
  ⟨fun α β ↦ ⟨ordMul α.val β.val, inferInstance⟩⟩

@[simp] lemma add_val (α β : Ordinal V) : (α + β).val = ordAdd α.val β.val := rfl

@[simp] lemma mul_val (α β : Ordinal V) : (α * β).val = ordMul α.val β.val := rfl

@[simp] lemma add_bot (α : Ordinal V) : α + ⊥ = α := Ordinal.ext (ordAdd_empty α.val)

@[simp] lemma bot_add (α : Ordinal V) : ⊥ + α = α :=
  Ordinal.ext (by simp [← zero_def])

@[simp] lemma add_succ (α β : Ordinal V) : α + β.succ = (α + β).succ :=
  Ordinal.ext (ordAdd_succ α.val β.val)

lemma add_assoc (α β γ : Ordinal V) : α + β + γ = α + (β + γ) :=
  Ordinal.ext (ordAdd_assoc α.val β.val γ.val)

lemma add_lt_add_left {α β γ : Ordinal V} (h : β < γ) : α + β < α + γ :=
  ordAdd_strictMono_right α.val h

lemma add_le_add_left {α β γ : Ordinal V} (h : β ≤ γ) : α + β ≤ α + γ :=
  ordAdd_mono_right α.val h

lemma add_le_add_right {α β γ : Ordinal V} (h : α ≤ β) : α + γ ≤ β + γ :=
  ordAdd_mono_left γ.val h

lemma existsUnique_add_eq_of_le {α γ : Ordinal V} (h : α ≤ γ) : ∃! δ : Ordinal V, α + δ = γ := by
  simpa [Ordinal.ext_iff] using existsUnique_ordAdd_eq_of_subset h

@[simp] lemma mul_bot (α : Ordinal V) : α * ⊥ = ⊥ := Ordinal.ext (ordMul_empty α.val)

@[simp] lemma bot_mul (α : Ordinal V) : ⊥ * α = ⊥ :=
  Ordinal.ext (by simp [← zero_def])

@[simp] lemma mul_succ (α β : Ordinal V) : α * β.succ = α * β + α :=
  Ordinal.ext (ordMul_succ α.val β.val)

lemma mul_add (α β γ : Ordinal V) : α * (β + γ) = α * β + α * γ :=
  Ordinal.ext (ordMul_add_distrib_left α.val β.val γ.val)

lemma mul_assoc (α β γ : Ordinal V) : α * β * γ = α * (β * γ) :=
  Ordinal.ext (ordMul_assoc α.val β.val γ.val)

lemma mul_lt_mul_left {α β γ : Ordinal V} (hα : ⊥ < α) (h : β < γ) : α * β < α * γ :=
  ordMul_strictMono_right (zero_def (V := V) ▸ hα) h

lemma mul_le_mul_left {α β γ : Ordinal V} (h : β ≤ γ) : α * β ≤ α * γ :=
  ordMul_mono_right α.val h

lemma existsUnique_mul_add_eq {α γ : Ordinal V} (hα : ⊥ < α) :
    ∃! p : Ordinal V × Ordinal V, p.2 < α ∧ α * p.1 + p.2 = γ := by
  simpa [Ordinal.ext_iff, Ordinal.lt_def] using
    existsUnique_ordMul_add_eq (α := α.val) (γ := γ.val) (zero_def (V := V) ▸ hα)

end Ordinal

end FFL.FirstOrder.SetTheory
