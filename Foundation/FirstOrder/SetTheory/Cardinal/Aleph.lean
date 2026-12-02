module

public import Foundation.FirstOrder.SetTheory.Cardinal.Basic
public import Foundation.FirstOrder.SetTheory.Recursion.SuccLimit

/-!
# The aleph hierarchy

This file defines the transfinite sequence of infinite cardinals `aleph` ($\aleph_\alpha$) in `ZF`
via `Recursion.SuccLimit.Blueprint.sUnion`, proves its recursion equations, strict monotonicity,
and cardinality properties, and shows that every infinite cardinal is $\aleph_\alpha$ for a unique
ordinal $\alpha$.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 3]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Definition of `aleph` -/

/-- Blueprint for the aleph hierarchy: `ℵ_0 = ω`, `ℵ_{α+1} = hartogs ℵ_α`,
`ℵ_λ = ⋃_{δ < λ} ℵ_δ`. -/
def alephBlueprint : Recursion.SuccLimit.Blueprint 0 :=
  .sUnion isω f“y prev β. !hartogs.dfn y prev”

/-- Concrete realization of `alephBlueprint` in `V`. -/
noncomputable def alephConstruction : Recursion.SuccLimit.Construction V alephBlueprint where
  zero _ := ω
  succ _ _ prev := hartogs prev
  limit _ f := ⋃ˢ range f
  zero_defined := .mk fun v ↦ by simp [alephBlueprint, Recursion.SuccLimit.Blueprint.sUnion, isω, ω]
  succ_defined := .mk fun v ↦ by
    simp [alephBlueprint, Recursion.SuccLimit.Blueprint.sUnion, hartogs.defined.iff]
  limit_defined := .mk fun v ↦ by
    simp [alephBlueprint, Recursion.SuccLimit.Blueprint.sUnion]

/-- The `α`-th infinite cardinal `ℵ_α` (or `∅` if `¬IsOrdinal α`). -/
noncomputable def aleph (α : V) : V :=
  alephConstruction.result ![] α

def aleph.dfn : SetTheorySemisentence 2 := alephBlueprint.resultDef

instance aleph.defined : ℒₛₑₜ-function₁[V] aleph via aleph.dfn := .mk fun v ↦ by
  simpa [aleph, aleph.dfn, Matrix.empty_eq]
    using alephConstruction.result_defined.iff v

instance aleph.definable : ℒₛₑₜ-function₁[V] aleph := aleph.defined.to_definable

/-! ### Recursion equations -/

@[simp] lemma aleph_empty : aleph (∅ : V) = ω :=
  alephConstruction.result_empty ![]

@[simp] lemma aleph_zero : aleph (0 : V) = ω := by
  rw [zero_def, aleph_empty]

@[simp] lemma aleph_succ (α : V) [IsOrdinal α] : aleph (succ α) = hartogs (aleph α) :=
  alephConstruction.result_succ ![] α

lemma aleph_limit {γ : V} (hγ : IsLimitOrdinal γ) :
    aleph γ = ⋃ˢ repl aleph aleph.definable γ :=
  alephConstruction.result_limit_sUnion ![] (fun _ ↦ rfl) hγ

lemma mem_aleph_limit_iff {γ x : V} (hγ : IsLimitOrdinal γ) :
    x ∈ aleph γ ↔ ∃ δ ∈ γ, x ∈ aleph δ := by
  simpa [aleph] using alephConstruction.mem_result_limit_sUnion_iff ![] (fun _ ↦ rfl) hγ (x := x)

/-! ### Cardinality, monotonicity, and surjectivity onto infinite cardinals -/

lemma aleph_isCardinal {α : V} [hα : IsOrdinal α] : IsCardinal (aleph α) := by
  suffices ∀ γ : Ordinal V, IsCardinal (aleph γ.val) from this ⟨α, hα⟩
  apply transfinite_induction_cases (fun γ ↦ IsCardinal (aleph γ)) (by definability)
  · rw [aleph_empty]; exact isCardinal_ω
  · intro γ _
    rw [Ordinal.succ_val, aleph_succ]
    exact hartogs_isCardinal (aleph γ.val)
  · intro γ hlim ih
    rw [aleph_limit hlim]
    refine isCardinal_sUnion fun κ hκ ↦ ?_
    obtain ⟨δ, hδγ, rfl⟩ := (repl_spec aleph.definable).mp hκ
    exact ih ⟨δ, IsOrdinal.of_mem (h := γ.ordinal) hδγ⟩ hδγ

instance aleph_isOrdinal {α : V} [IsOrdinal α] : IsOrdinal (aleph α) :=
  aleph_isCardinal.1

lemma aleph_strictMono {α β : V} [IsOrdinal α] [hβ : IsOrdinal β] (h : α ∈ β) :
    aleph α ∈ aleph β := by
  suffices ∀ γ : Ordinal V, ∀ ξ ∈ γ.val, aleph ξ ∈ aleph γ.val from this ⟨β, hβ⟩ α h
  apply transfinite_induction_cases (fun γ ↦ ∀ ξ ∈ γ, aleph ξ ∈ aleph γ) (by definability)
  · simp
  · intro γ ih ξ hξ
    rw [Ordinal.succ_val, aleph_succ]
    have hself : aleph γ.val ∈ hartogs (aleph γ.val) :=
      self_mem_hartogs_of_isOrdinal (aleph_isOrdinal (α := γ.val))
    rcases mem_succ_iff.mp hξ with rfl | hξγ
    · exact hself
    · exact (hartogs_isOrdinal (aleph γ.val)).transitive _ hself _ (ih ξ hξγ)
  · intro γ hlim ih ξ hξ
    have hsucc : succ ξ ∈ γ.val := hlim.succ_mem hξ
    have hξord : IsOrdinal ξ := IsOrdinal.of_mem (h := γ.ordinal) hξ
    refine (mem_aleph_limit_iff hlim).mpr ⟨succ ξ, hsucc, ?_⟩
    rw [aleph_succ]
    exact self_mem_hartogs_of_isOrdinal aleph_isOrdinal

lemma aleph_mono {α β : V} [IsOrdinal α] [IsOrdinal β] (h : α ⊆ β) :
    aleph α ⊆ aleph β := by
  rcases IsOrdinal.subset_iff.mp h with rfl | hlt
  · exact subset_refl _
  · exact aleph_isOrdinal.transitive _ (aleph_strictMono hlt)

lemma aleph_lt_iff {α β : V} [IsOrdinal α] [IsOrdinal β] :
    aleph α ∈ aleph β ↔ α ∈ β := by
  refine ⟨fun h ↦ ?_, aleph_strictMono⟩
  rcases IsOrdinal.mem_trichotomy α β with hlt | rfl | hgt
  · exact hlt
  · exact (mem_irrefl _ h).elim
  · exact (mem_asymm h (aleph_strictMono hgt)).elim

lemma aleph_inj {α β : V} [IsOrdinal α] [IsOrdinal β] (h : aleph α = aleph β) : α = β := by
  rcases IsOrdinal.mem_trichotomy α β with hlt | hEq | hgt
  · have hm : aleph α ∈ aleph β := aleph_strictMono hlt
    rw [h] at hm
    exact (mem_irrefl (aleph β) hm).elim
  · exact hEq
  · have hm : aleph β ∈ aleph α := aleph_strictMono hgt
    rw [← h] at hm
    exact (mem_irrefl (aleph α) hm).elim

lemma ω_subset_aleph (α : V) [IsOrdinal α] : (ω : V) ⊆ aleph α := by
  have h0 : (∅ : V) ⊆ α := by simp
  simpa [aleph_empty] using aleph_mono h0

lemma subset_aleph (α : V) [IsOrdinal α] : α ⊆ aleph α :=
  strictIncreasing_subset_value (F := aleph) aleph.definable
    (fun {_ _} h₁ h₂ h ↦ have : IsOrdinal _ := h₁; have : IsOrdinal _ := h₂; aleph_strictMono h)
    (fun {_} h ↦ have : IsOrdinal _ := h; aleph_isOrdinal)

/-- Every infinite cardinal is `aleph α` for a unique ordinal `α`. -/
theorem existsUnique_aleph_eq_of_isCardinal_of_ω_subset {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃! α : Ordinal V, aleph α.val = κ := by
  have : IsOrdinal κ := hκ.1
  have hP : ℒₛₑₜ-predicate[V] (fun ξ ↦ κ ⊆ aleph ξ) := by definability
  obtain ⟨α, hαle, hleast⟩ := exists_minimal _ hP ⟨⟨κ, hκ.1⟩, subset_aleph κ⟩
  have hEq : aleph α.val = κ := by
    rcases IsOrdinal.subset_iff.mp hαle with h | hlt
    · exact h.symm
    · exfalso
      rcases α.zero_or_succ_or_limit with rfl | ⟨β, rfl⟩ | hlim
      · rw [Ordinal.bot_val_eq, aleph_empty] at hlt
        exact mem_irrefl κ (hω κ hlt)
      · have hnot : ¬ κ ⊆ aleph β.val := fun hsub ↦
          not_lt_of_ge (hleast β hsub) (Ordinal.lt_succ β)
        have hβlt : aleph β.val ∈ κ := by
          rcases IsOrdinal.mem_trichotomy (aleph β.val) κ with h | hEq | hgt
          · exact h
          · exact (hnot (hEq ▸ subset_refl _)).elim
          · exact (hnot (aleph_isOrdinal.transitive κ hgt)).elim
        have hhart : hartogs (aleph β.val) ⊆ κ :=
          hartogs_least_cardinal_above aleph_isCardinal hκ hβlt
        rw [Ordinal.succ_val, aleph_succ] at hlt
        exact mem_irrefl κ (hhart κ hlt)
      · obtain ⟨δ, hδα, hκδ⟩ := (mem_aleph_limit_iff hlim).mp hlt
        have hδord : IsOrdinal δ := IsOrdinal.of_mem (h := α.ordinal) hδα
        have hsub : κ ⊆ aleph δ := (aleph_isOrdinal (α := δ)).transitive κ hκδ
        exact not_lt_of_ge (hleast ⟨δ, hδord⟩ hsub) hδα
  exact ExistsUnique.intro α hEq fun β hβ ↦ Ordinal.ext (aleph_inj (hβ.trans hEq.symm))

end FFL.FirstOrder.SetTheory
