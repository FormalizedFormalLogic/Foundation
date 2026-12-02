module

public import Foundation.FirstOrder.SetTheory.Topology.BaireCategory

/-!
# Cantor–Bendixson theorem and continuum cardinality in `ZF`

This file proves, entirely inside `ZF` (without any form of the Axiom of Choice):
- the Cantor–Bendixson transfinite derivative `cantorBendixsonStage`, its stationarity via
  Hartogs' theorem, and the Cantor–Bendixson decomposition of every closed subset of a Hausdorff
  second-countable space (in particular every Polish space) into a perfect kernel and a countable
  scattered part;
- the perfect-set theorem for Polish spaces: every nonempty perfect subset of a Polish metric
  space has cardinality `2 ^ ω` (via a choice-free binary Cantor scheme built from least-code
  selectors and `ω`-iteration);
- the continuum cardinality theorems `reals ≋ 2 ^ ω` and `ω ^ ω ≋ 2 ^ ω`.

## References

- [Jec03, Chapter 4]
- [Sch14, Chapter 1]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Cantor–Bendixson derivative and decomposition -/

/-- The `α`-th Cantor–Bendixson stage of `A` in `T`:
`A_0 = A`, `A_{β + 1} = A_β ∩ derivedSet T A_β`, and `A_λ = ⋂_{β < λ} A_β` for limit `λ`. -/
noncomputable def cantorBendixsonStage (T A α : V) : V :=
  succLimitRec A (fun S ↦ S ∩ derivedSet T S) (by set_definability)
    (fun r ↦ ⋂ˢ range r) (by set_definability) α

lemma cantorBendixsonStage_definable (T A : V) :
    ℒₛₑₜ-function₁[V] (cantorBendixsonStage T A) :=
  succLimitRec_definable A (by set_definability) (by set_definability)

@[simp] lemma cantorBendixsonStage_empty (T A : V) :
    cantorBendixsonStage T A ∅ = A :=
  succLimitRec_empty A (by set_definability) (by set_definability)

lemma cantorBendixsonStage_succ_inter (T A : V) {β : V} [IsOrdinal β] :
    cantorBendixsonStage T A (succ β) =
      cantorBendixsonStage T A β ∩ derivedSet T (cantorBendixsonStage T A β) :=
  succLimitRec_succ A (by set_definability) (by set_definability)

lemma cantorBendixsonStage_limit (T A : V) {α : V} (hα : IsLimitOrdinal α) :
    cantorBendixsonStage T A α =
      ⋂ˢ repl (cantorBendixsonStage T A) (cantorBendixsonStage_definable T A) α := by
  have h := succLimitRec_limit A (s := fun S ↦ S ∩ derivedSet T S) (by set_definability)
    (l := fun r ↦ ⋂ˢ range r) (by set_definability) hα
  exact h.trans (congrArg sInter (by ext S; simp [cantorBendixsonStage, range_replGraph]))

lemma mem_cantorBendixsonStage_limit {T A α x : V} (hα : IsLimitOrdinal α) :
    x ∈ cantorBendixsonStage T A α ↔ ∀ β ∈ α, x ∈ cantorBendixsonStage T A β := by
  rw [cantorBendixsonStage_limit T A hα, mem_sInter_iff]
  have hne :
      IsNonempty (repl (cantorBendixsonStage T A) (cantorBendixsonStage_definable T A) α) := by
    have : IsOrdinal α := hα.isOrdinal
    have h0α : (∅ : V) ∈ α := by
      rcases IsOrdinal.mem_trichotomy (∅ : V) α with h | h | h
      · exact h
      · exact (hα.ne_empty h.symm).elim
      · exact (not_mem_empty h).elim
    exact ⟨cantorBendixsonStage T A ∅, (repl_spec _).mpr ⟨∅, h0α, rfl⟩⟩
  simp only [hne, true_and]
  constructor
  · intro hall β hβα
    exact hall _ ((repl_spec _).mpr ⟨β, hβα, rfl⟩)
  · intro hall S hS
    obtain ⟨β, hβα, rfl⟩ := (repl_spec _).mp hS
    exact hall β hβα

lemma cantorBendixsonStage_antitone (T A : V) :
    ∀ {α β : V}, IsOrdinal α → IsOrdinal β → β ⊆ α →
      cantorBendixsonStage T A α ⊆ cantorBendixsonStage T A β := by
  let P (α : V) : Prop := ∀ β, IsOrdinal β → β ⊆ α →
    cantorBendixsonStage T A α ⊆ cantorBendixsonStage T A β
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P
    have := cantorBendixsonStage_definable T A
    set_definability
  have hAll : ∀ α : Ordinal V, P α := by
    refine transfinite_induction_cases P hP ?_ ?_ ?_
    · intro β _ hβ0
      have hEq : β = ∅ := by ext x; exact ⟨fun hx ↦ hβ0 x hx, fun hx ↦ (not_mem_empty hx).elim⟩
      rw [hEq]
    · intro γ ih β hβ hsub
      have : IsOrdinal γ.val := γ.ordinal
      have : IsOrdinal β := hβ
      rcases IsOrdinal.subset_iff.mp hsub with rfl | hmem
      · exact subset_refl _
      · have hStep : cantorBendixsonStage T A (succ γ.val) ⊆ cantorBendixsonStage T A γ.val := by
          rw [cantorBendixsonStage_succ_inter]; exact fun _ hx ↦ (mem_inter_iff.mp hx).1
        rcases mem_succ_iff.mp hmem with hEq | hβγ
        · rw [hEq]; exact hStep
        · exact subset_trans hStep (ih β hβ (γ.ordinal.toIsTransitive.transitive β hβγ))
    · intro α hlim ih β hβ hsub
      have : IsOrdinal β := hβ
      have : IsOrdinal α.val := α.ordinal
      rcases IsOrdinal.subset_iff.mp hsub with rfl | hβα
      · exact subset_refl _
      · intro x hx
        exact (mem_cantorBendixsonStage_limit hlim).mp hx β hβα
  intro α β hα hβ hsub
  exact hAll ⟨α, hα⟩ β hβ hsub

lemma cantorBendixsonStage_subset (T A : V) {α : V} (hα : IsOrdinal α) :
    cantorBendixsonStage T A α ⊆ A := by
  simpa [cantorBendixsonStage_empty] using
    cantorBendixsonStage_antitone T A hα inferInstance (empty_subset α)

lemma cantorBendixsonStage_isClosed {T A : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsClosed T A) {α : V} (hα : IsOrdinal α) :
    IsClosed T (cantorBendixsonStage T A α) := by
  let P (ξ : V) : Prop := IsClosed T (cantorBendixsonStage T A ξ)
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P; have := cantorBendixsonStage_definable T A; set_definability
  have hAll : ∀ ξ : Ordinal V, P ξ := by
    refine transfinite_induction_cases P hP (by simpa [P] using hA) ?_ ?_
    · intro β ih
      have : IsOrdinal β.val := β.ordinal
      change IsClosed T (cantorBendixsonStage T A (succ β.val))
      rw [cantorBendixsonStage_succ_inter]
      exact hT.closed_inter ih (hHaus.derivedSet_isClosed hT)
    · intro ξ hlim ih
      change IsClosed T (cantorBendixsonStage T A ξ.val)
      rw [cantorBendixsonStage_limit T A hlim]
      have h0ξ : (∅ : V) ∈ ξ.val := by
        have : IsOrdinal ξ.val := ξ.ordinal
        rcases IsOrdinal.mem_trichotomy (∅ : V) ξ.val with h | h | h
        · exact h
        · exact (hlim.ne_empty h.symm).elim
        · exact (not_mem_empty h).elim
      refine hT.closed_sInter
        ⟨cantorBendixsonStage T A ∅, (repl_spec _).mpr ⟨∅, h0ξ, rfl⟩⟩ fun C hC ↦ ?_
      obtain ⟨β, hβξ, rfl⟩ := (repl_spec _).mp hC
      exact ih ⟨β, ξ.ordinal.of_mem hβξ⟩ (Ordinal.lt_def.mpr hβξ)
  exact hAll ⟨α, hα⟩

lemma cantorBendixsonStage_succ {T A : V} (hT : IsTopologicalSpace T) (hHaus : IsHausdorff T)
    (hA : IsClosed T A) {β : V} [hβ : IsOrdinal β] :
    cantorBendixsonStage T A (succ β) = derivedSet T (cantorBendixsonStage T A β) := by
  rw [cantorBendixsonStage_succ_inter]
  have hSub := (cantorBendixsonStage_isClosed hT hHaus hA hβ).derivedSet_subset hT
  ext x; simp only [mem_inter_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hSub x h, h⟩⟩

/-- By Hartogs' theorem, the Cantor–Bendixson sequence stabilizes at some ordinal `α`. -/
lemma cantorBendixsonStage_exists_stationary (T A : V) :
    ∃ α, IsOrdinal α ∧ cantorBendixsonStage T A (succ α) = cantorBendixsonStage T A α := by
  by_contra hNot
  push Not at hNot
  let κ : V := hartogs (℘ A)
  have hκOrd : IsOrdinal κ := hartogs_isOrdinal (℘ A)
  have hF : ℒₛₑₜ-function₁[V] (cantorBendixsonStage T A) := cantorBendixsonStage_definable T A
  let g : V := funOfRepl κ (cantorBendixsonStage T A) hF
  have hg : g ∈ (℘ A) ^ κ := funOfRepl_mem_function fun α hα ↦
    mem_power_iff.mpr (cantorBendixsonStage_subset T A (hκOrd.of_mem hα))
  have hgInj : Injective g := fun α β S hαg hβg ↦ by
    obtain ⟨hακ, hSα⟩ := kpair_mem_funOfRepl_iff.mp hαg
    obtain ⟨hβκ, hSβ⟩ := kpair_mem_funOfRepl_iff.mp hβg
    have hEq : cantorBendixsonStage T A α = cantorBendixsonStage T A β := hSα.symm.trans hSβ
    have hαOrd : IsOrdinal α := hκOrd.of_mem hακ
    have hβOrd : IsOrdinal β := hκOrd.of_mem hβκ
    rcases IsOrdinal.mem_trichotomy α β with hlt | hEqαβ | hgt
    · have hsub1 : succ α ⊆ β := Ordinal.subset_succ_iff.mpr hlt
      have h1 : cantorBendixsonStage T A β ⊆ cantorBendixsonStage T A (succ α) :=
        cantorBendixsonStage_antitone T A hβOrd IsOrdinal.succ hsub1
      have h2 : cantorBendixsonStage T A (succ α) ⊆ cantorBendixsonStage T A α := by
        rw [cantorBendixsonStage_succ_inter]; exact fun _ hx ↦ (mem_inter_iff.mp hx).1
      exact (hNot α hαOrd (subset_antisymm h2 (hEq ▸ h1))).elim
    · exact hEqαβ
    · have hsub1 : succ β ⊆ α := Ordinal.subset_succ_iff.mpr hgt
      have h1 : cantorBendixsonStage T A α ⊆ cantorBendixsonStage T A (succ β) :=
        cantorBendixsonStage_antitone T A hαOrd IsOrdinal.succ hsub1
      have h2 : cantorBendixsonStage T A (succ β) ⊆ cantorBendixsonStage T A β := by
        rw [cantorBendixsonStage_succ_inter]; exact fun _ hx ↦ (mem_inter_iff.mp hx).1
      exact (hNot β hβOrd (subset_antisymm h2 (hEq.symm ▸ h1))).elim
  exact hartogs_not_cardLE (℘ A) ⟨g, hg, hgInj⟩

lemma cantorBendixsonStage_isPerfect_of_stationary {T A α : V} (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) (hA : IsClosed T A) (hα : IsOrdinal α)
    (hStat : cantorBendixsonStage T A (succ α) = cantorBendixsonStage T A α) :
    IsPerfect T (cantorBendixsonStage T A α) := by
  have : IsOrdinal α := hα
  have hEq : derivedSet T (cantorBendixsonStage T A α) = cantorBendixsonStage T A α :=
    (cantorBendixsonStage_succ hT hHaus hA (β := α)).symm.trans hStat
  exact ⟨cantorBendixsonStage_isClosed hT hHaus hA hα, fun x hx ↦
    (mem_sep_iff.mp (hEq.symm ▸ hx)).2⟩

lemma IsPerfect.subset_cantorBendixsonStage {T A P α : V}
    (hPperf : IsPerfect T P) (hPA : P ⊆ A) (hα : IsOrdinal α) :
    P ⊆ cantorBendixsonStage T A α := by
  let Q (ξ : V) : Prop := P ⊆ cantorBendixsonStage T A ξ
  have hQ : ℒₛₑₜ-predicate[V] Q := by
    unfold Q; have := cantorBendixsonStage_definable T A; set_definability
  have hAll : ∀ ξ : Ordinal V, Q ξ := by
    refine transfinite_induction_cases Q hQ (by simpa [Q] using hPA) ?_ ?_
    · intro β ih
      have : IsOrdinal β.val := β.ordinal
      change P ⊆ cantorBendixsonStage T A (succ β.val)
      rw [cantorBendixsonStage_succ_inter]
      intro x hx
      have hlim := hPperf.2 x hx
      refine mem_inter_iff.mpr ⟨ih x hx, mem_sep_iff.mpr ⟨hlim.1, hlim.1, fun U hU ↦ ?_⟩⟩
      obtain ⟨y, hy⟩ := hlim.2 U hU
      obtain ⟨hyU, hyP⟩ := mem_inter_iff.mp hy
      obtain ⟨hyP', hyne⟩ := mem_sdiff_iff.mp hyP
      exact ⟨y, mem_inter_iff.mpr ⟨hyU, mem_sdiff_iff.mpr ⟨ih y hyP', hyne⟩⟩⟩
    · intro ξ hlim ih x hx
      exact (mem_cantorBendixsonStage_limit hlim).mpr fun β hβξ ↦
        ih ⟨β, ξ.ordinal.of_mem hβξ⟩ (Ordinal.lt_def.mpr hβξ) x hx
  exact hAll ⟨α, hα⟩

private lemma exists_cantorBendixson_removal_stage {T A α x : V} (hα : IsOrdinal α)
    (hxA : x ∈ A) (hxNot : x ∉ cantorBendixsonStage T A α) :
    ∃ β ∈ α, x ∈ cantorBendixsonStage T A β ∧ x ∉ cantorBendixsonStage T A (succ β) := by
  let P (ξ : V) : Prop := x ∉ cantorBendixsonStage T A ξ
  have hP : ℒₛₑₜ-predicate[V] P := by
    unfold P; have := cantorBendixsonStage_definable T A; set_definability
  obtain ⟨γ, hγNot, hγMin⟩ := exists_minimal P hP ⟨⟨α, hα⟩, hxNot⟩
  have hγα : γ.val ⊆ α := Ordinal.le_def.mp (hγMin ⟨α, hα⟩ hxNot)
  rcases γ.zero_or_succ_or_limit with h0 | ⟨β, hEq⟩ | hlim
  · exfalso; exact hγNot (by rw [show γ.val = ∅ from congrArg Ordinal.val h0,
      cantorBendixsonStage_empty]; exact hxA)
  · have hγEq : γ.val = succ β.val := congrArg Ordinal.val hEq
    have hβγ : β.val ∈ γ.val := hγEq.symm ▸ mem_succ_self β.val
    have hβα : β.val ∈ α := hγα β.val hβγ
    have hβIn : x ∈ cantorBendixsonStage T A β.val := by
      by_contra hNotIn
      exact not_lt_of_ge (hγMin β hNotIn) (Ordinal.lt_def.mpr hβγ)
    exact ⟨β.val, hβα, hβIn, hγEq ▸ hγNot⟩
  · exfalso
    apply hγNot
    refine (mem_cantorBendixsonStage_limit hlim).mpr fun β hβγ ↦ ?_
    by_contra hNotIn
    exact not_lt_of_ge (hγMin ⟨β, γ.ordinal.of_mem hβγ⟩ hNotIn) (Ordinal.lt_def.mpr hβγ)

/-- `U` isolates `x` at its Cantor–Bendixson removal stage before `α`. -/
def CantorBendixsonIsolation (T A α x U : V) : Prop :=
  ∃ β ∈ α, x ∈ cantorBendixsonStage T A β ∧ x ∉ cantorBendixsonStage T A (succ β) ∧
    U ∩ cantorBendixsonStage T A β = {x}

lemma cantorBendixson_removed_cardLE_omega {T A α : V} (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) (hSC : IsSecondCountable T) (hA : IsClosed T A) (hα : IsOrdinal α) :
    (A \ cantorBendixsonStage T A α) ≤# (ω : V) := by
  obtain ⟨B, ⟨e, he, heInj⟩, hB⟩ := hSC
  let R (x U : V) : Prop := CantorBendixsonIsolation T A α x U
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R CantorBendixsonIsolation
    have := cantorBendixsonStage_definable T A
    set_definability
  refine cardLE_countable_of_separating_relation he heInj hR ?_ ?_
  · intro x hx
    obtain ⟨hxA, hxNot⟩ := mem_sdiff_iff.mp hx
    obtain ⟨β, hβα, hxβ, hxNotS⟩ := exists_cantorBendixson_removal_stage hα hxA hxNot
    have hβOrd : IsOrdinal β := hα.of_mem hβα
    have hNotLim : ¬ IsLimitPoint T (cantorBendixsonStage T A β) x := by
      intro hlim
      apply hxNotS
      rw [cantorBendixsonStage_succ hT hHaus hA (β := β)]
      exact mem_sep_iff.mpr ⟨hA.1 x hxA, hlim⟩
    obtain ⟨O, hOopen, hxO, hOiso⟩ :=
      exists_isolating_open_of_not_limitPoint (hA.1 x hxA) hNotLim
    obtain ⟨U, hUB, hxU, hUO⟩ := hB.exists_subset_of_open hOopen hxO
    refine ⟨U, hUB, β, hβα, hxβ, hxNotS, ?_⟩
    ext y
    simp only [mem_inter_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hyU, hyβ⟩
      exact hOiso y (hUO y hyU) hyβ
    · rintro rfl; exact ⟨hxU, hxβ⟩
  · intro x _ y _ U _ hxR hyR
    obtain ⟨β₁, hβ₁α, hxβ₁, hxNot₁, hIso₁⟩ := hxR
    obtain ⟨β₂, hβ₂α, hyβ₂, hyNot₂, hIso₂⟩ := hyR
    have hβ₁ : IsOrdinal β₁ := hα.of_mem hβ₁α
    have hβ₂ : IsOrdinal β₂ := hα.of_mem hβ₂α
    rcases IsOrdinal.mem_trichotomy β₁ β₂ with hlt | rfl | hgt
    · have hsub : cantorBendixsonStage T A β₂ ⊆ cantorBendixsonStage T A β₁ :=
        cantorBendixsonStage_antitone T A hβ₂ hβ₁ (hβ₂.toIsTransitive.transitive β₁ hlt)
      have hyU : y ∈ U := (mem_inter_iff.mp (hIso₂.symm ▸ mem_singleton_iff.mpr rfl)).1
      have hyβ₁ : y ∈ cantorBendixsonStage T A β₁ := hsub y hyβ₂
      have hyx : y = x := mem_singleton_iff.mp (hIso₁ ▸ mem_inter_iff.mpr ⟨hyU, hyβ₁⟩)
      have hsubS : cantorBendixsonStage T A β₂ ⊆ cantorBendixsonStage T A (succ β₁) :=
        cantorBendixsonStage_antitone T A hβ₂ IsOrdinal.succ (Ordinal.subset_succ_iff.mpr hlt)
      exact (hxNot₁ (hsubS x (hyx ▸ hyβ₂))).elim
    · have hyU : y ∈ U := (mem_inter_iff.mp (hIso₂.symm ▸ mem_singleton_iff.mpr rfl)).1
      exact (mem_singleton_iff.mp (hIso₁ ▸ mem_inter_iff.mpr ⟨hyU, hyβ₂⟩)).symm
    · have hsub : cantorBendixsonStage T A β₁ ⊆ cantorBendixsonStage T A β₂ :=
        cantorBendixsonStage_antitone T A hβ₁ hβ₂ (hβ₁.toIsTransitive.transitive β₂ hgt)
      have hxU : x ∈ U := (mem_inter_iff.mp (hIso₁.symm ▸ mem_singleton_iff.mpr rfl)).1
      have hxβ₂ : x ∈ cantorBendixsonStage T A β₂ := hsub x hxβ₁
      have hxy : x = y := mem_singleton_iff.mp (hIso₂ ▸ mem_inter_iff.mpr ⟨hxU, hxβ₂⟩)
      have hsubS : cantorBendixsonStage T A β₁ ⊆ cantorBendixsonStage T A (succ β₂) :=
        cantorBendixsonStage_antitone T A hβ₁ IsOrdinal.succ (Ordinal.subset_succ_iff.mpr hgt)
      exact (hyNot₂ (hsubS y (hxy.symm ▸ hxβ₁))).elim

/-- **Cantor–Bendixson theorem** (in `ZF`): every closed subset `A` of a Hausdorff second-countable
space splits uniquely as `A = P ∪ C` with `P` perfect (the largest perfect subset of `A`),
`C ≤# ω`, and `P ∩ C = ∅`.

- [Jec03, Theorem 4.1]
-/
theorem cantorBendixson_perfect_kernel {T A : V} (hT : IsTopologicalSpace T)
    (hHaus : IsHausdorff T) (hSC : IsSecondCountable T) (hA : IsClosed T A) :
    ∃ P C, IsPerfect T P ∧ C ≤# (ω : V) ∧ P ∩ C = ∅ ∧ A = P ∪ C ∧
      ∀ Q, IsPerfect T Q → Q ⊆ A → Q ⊆ P := by
  obtain ⟨α, hα, hStat⟩ := cantorBendixsonStage_exists_stationary T A
  let P : V := cantorBendixsonStage T A α
  let C : V := A \ P
  have hPsub : P ⊆ A := cantorBendixsonStage_subset T A hα
  refine ⟨P, C, cantorBendixsonStage_isPerfect_of_stationary hT hHaus hA hα hStat,
    cantorBendixson_removed_cardLE_omega hT hHaus hSC hA hα, ?_, ?_,
    fun Q hQ hQA ↦ hQ.subset_cantorBendixsonStage hQA hα⟩
  · ext x; simp only [C, mem_inter_iff, mem_sdiff_iff, not_mem_empty, iff_false]
    rintro ⟨hxP, _, hxNot⟩; exact hxNot hxP
  · ext x; simp only [C, mem_union_iff, mem_sdiff_iff]
    refine ⟨fun hxA ↦ ?_, fun h ↦ h.elim (hPsub x) And.left⟩
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr ⟨hxA, hxP⟩

/-- Cantor–Bendixson decomposition for any closed subset of a Polish metric space (in `ZF`). -/
theorem IsPolishMetricSpace.cantorBendixson_decomposition {M A : V} (hM : IsPolishMetricSpace M)
    (hA : IsClosed (Metric.topologicalSpace M) A) :
    ∃ P C, IsPerfect (Metric.topologicalSpace M) P ∧ C ≤# (ω : V) ∧ P ∩ C = ∅ ∧ A = P ∪ C := by
  obtain ⟨P, C, hP, hC, hDisj, hEq, _⟩ := cantorBendixson_perfect_kernel
    (Metric.topologicalSpace_isTopologicalSpace hM.1.1)
    (Metric.topologicalSpace_isHausdorff hM.1.1) hM.secondCountable hA
  exact ⟨P, C, hP, hC, hDisj, hEq⟩

/-! ### Binary perfect tree scheme and perfect-set cardinality in `ZF` -/

/-- Selects the first or second component of a Kuratowski pair according to a bit `i ∈ 2`. -/
noncomputable def binaryPairChild (p i : V) : V := by
  classical exact if i = 0 then kpair.π₁ p else kpair.π₂ p

instance binaryPairChild.definable : ℒₛₑₜ-function₂[V] binaryPairChild := by
  have h : (fun y p i : V ↦ y = binaryPairChild p i) =
      fun y p i ↦ (i = 0 ∧ y = kpair.π₁ p) ∨ (i ≠ 0 ∧ y = kpair.π₂ p) := by
    funext y p i; apply propext; by_cases hi : i = 0 <;> simp [binaryPairChild, hi]
  change ℒₛₑₜ-relation₃[V] (fun y p i ↦ y = binaryPairChild p i)
  rw [h]; set_definability

/-- Basis elements meeting `A`. -/
noncomputable def perfectActiveBasis (A B : V) : V :=
  sep B (fun U ↦ IsNonempty (U ∩ A)) (by set_definability)

@[simp] lemma mem_perfectActiveBasis {A B U : V} :
    U ∈ perfectActiveBasis A B ↔ U ∈ B ∧ IsNonempty (U ∩ A) := by
  simp [perfectActiveBasis]

/-- Every basis element meeting a perfect set `A` splits into two basis elements meeting `A` with
disjoint closures of diameter `< ε` inside `U`. -/
lemma IsMetricOn.exists_smallClosureSplit {d X A B U ε : V} (hd : IsMetricOn d X)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hPerf : IsPerfect (metricTopologicalSpace d X) A)
    (hU : U ∈ perfectActiveBasis A B) (hε : realLT realZero ε) :
    ∃ P ∈ B, ∃ Q ∈ B, IsSmallClosureSplit d X A ε U P Q := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  obtain ⟨hUB, x, hxUA⟩ := mem_perfectActiveBasis.mp hU
  obtain ⟨hxU, hxA⟩ := mem_inter_iff.mp hxUA
  have hUopen := hB.mem_topology hUB
  have hxLim : IsLimitPoint (metricTopologicalSpace d X) A x := hPerf.2 x hxA
  obtain ⟨y, hy⟩ := hxLim.2 U (IsNeighborhood.of_open hT hUopen hxU)
  obtain ⟨hyU, hyAdiff⟩ := mem_inter_iff.mp hy
  obtain ⟨hyA, hyxNe⟩ := mem_sdiff_iff.mp hyAdiff
  have hxX : x ∈ X := by simpa using hPerf.1.1 x hxA
  have hyX : y ∈ X := by simpa using hPerf.1.1 y hyA
  have hne : x ≠ y := fun h ↦ hyxNe (mem_singleton_iff.mpr h.symm)
  have hdPos : 0 < hd.dist hxX hyX := lt_of_le_of_ne (hd.dist_nonneg hxX hyX) fun h0 ↦
    hne (hd.eq_of_dist_zero hxX hyX h0.symm)
  have h3 : (0 : RealSet V) < 3 := by linarith [zero_lt_one (α := RealSet V)]
  let r : RealSet V := hd.dist hxX hyX / 3
  have hrPos : 0 < r := div_pos hdPos h3
  have hBallXOpen : metricBall d X x r.val ∈ Topology.topology (metricTopologicalSpace d X) := by
    simpa using hd.metricBall_open hxX hrPos
  have hBallYOpen : metricBall d X y r.val ∈ Topology.topology (metricTopologicalSpace d X) := by
    simpa using hd.metricBall_open hyX hrPos
  obtain ⟨P, hPB, hxP, hPcl, hPdiam⟩ := hd.exists_basis_refinement_closure_small hB
    (hT.inter_mem hUopen hBallXOpen) (mem_inter_iff.mpr ⟨hxU, hd.mem_metricBall_self hxX hrPos⟩) hε
  obtain ⟨Q, hQB, hyQ, hQcl, hQdiam⟩ := hd.exists_basis_refinement_closure_small hB
    (hT.inter_mem hUopen hBallYOpen) (mem_inter_iff.mpr ⟨hyU, hd.mem_metricBall_self hyX hrPos⟩) hε
  refine ⟨P, hPB, Q, hQB, ⟨x, mem_inter_iff.mpr ⟨hxP, hxA⟩⟩, ⟨y, mem_inter_iff.mpr ⟨hyQ, hyA⟩⟩,
    fun z hz ↦ (mem_inter_iff.mp (hPcl z hz)).1, fun z hz ↦ (mem_inter_iff.mp (hQcl z hz)).1,
    ?_, hPdiam, hQdiam⟩
  ext z
  simp only [mem_inter_iff, not_mem_empty, iff_false]
  rintro ⟨hzP, hzQ⟩
  obtain ⟨hzX, hxz⟩ := mem_metricBall_iff.mp (mem_inter_iff.mp (hPcl z hzP)).2
  obtain ⟨_, hyz⟩ := mem_metricBall_iff.mp (mem_inter_iff.mp (hQcl z hzQ)).2
  have h1 : hd.dist hxX hzX < r := hxz
  have h2 : hd.dist hzX hyX < r := by rw [hd.dist_comm hzX hyX]; exact hyz
  have htri := hd.dist_triangle hxX hzX hyX
  have h3r : r + r + r = hd.dist hxX hyX := by dsimp [r]; field_simp [ne_of_gt h3]; ring
  linarith

/-- Choice-free binary splitting selector on `ω ×ˢ perfectActiveBasis A B`. -/
lemma exists_metricBinarySelector {d X A B e ε : V} (hd : IsMetricOn d X)
    (hB : IsBasisFor (metricTopologicalSpace d X) B)
    (hPerf : IsPerfect (metricTopologicalSpace d X) A)
    (he : e ∈ (ω : V) ^ B) (heInj : Injective e)
    (hε : ∀ n ∈ (ω : V), realLT realZero (ε ‘ n)) :
    ∃ f ∈ (B ×ˢ B) ^ ((ω : V) ×ˢ perfectActiveBasis A B),
      ∀ n ∈ (ω : V), ∀ U ∈ perfectActiveBasis A B,
        IsSmallClosureSplit d X A (ε ‘ n) U
          (kpair.π₁ (f ‘ ⟨n, U⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, U⟩ₖ)) := by
  let codePair : V → V := fun p ↦ omegaPairCode (e ‘ (kpair.π₁ p)) (e ‘ (kpair.π₂ p))
  have hCode : ℒₛₑₜ-function₁[V] codePair := by unfold codePair; set_definability
  let e₂ : V := graphOfDefinable (B ×ˢ B) (ω : V) codePair hCode
  have he₂ : e₂ ∈ (ω : V) ^ (B ×ˢ B) := graphOfDefinable_mem_function hCode fun p hp ↦ by
    obtain ⟨P, hP, Q, hQ, rfl⟩ := mem_prod_iff.mp hp
    simpa [codePair] using omegaPairCode_mem_ω
      (range_subset_of_mem_function he _ (value_mem_range he hP))
      (range_subset_of_mem_function he _ (value_mem_range he hQ))
  have he₂Inj : Injective e₂ := fun p₁ p₂ k h₁ h₂ ↦ by
    obtain ⟨hp₁, _, hk₁⟩ := kpair_mem_graphOfDefinable_iff.mp h₁
    obtain ⟨hp₂, _, hk₂⟩ := kpair_mem_graphOfDefinable_iff.mp h₂
    obtain ⟨P₁, hP₁, Q₁, hQ₁, rfl⟩ := mem_prod_iff.mp hp₁
    obtain ⟨P₂, hP₂, Q₂, hQ₂, rfl⟩ := mem_prod_iff.mp hp₂
    have hEq : omegaPairCode (e ‘ P₁) (e ‘ Q₁) = omegaPairCode (e ‘ P₂) (e ‘ Q₂) := by
      simpa [codePair] using hk₁.symm.trans hk₂
    obtain ⟨hPeq, hQeq⟩ := omegaPairCode_inj
      (range_subset_of_mem_function he _ (value_mem_range he hP₁))
      (range_subset_of_mem_function he _ (value_mem_range he hQ₁))
      (range_subset_of_mem_function he _ (value_mem_range he hP₂))
      (range_subset_of_mem_function he _ (value_mem_range he hQ₂)) hEq
    have hP : P₁ = P₂ := heInj P₁ P₂ (e ‘ P₁)
      (kpair_mem_of_mem_function he hP₁) (hPeq ▸ kpair_mem_of_mem_function he hP₂)
    have hQ : Q₁ = Q₂ := heInj Q₁ Q₂ (e ‘ Q₁)
      (kpair_mem_of_mem_function he hQ₁) (hQeq ▸ kpair_mem_of_mem_function he hQ₂)
    rw [hP, hQ]
  let R (p pair : V) : Prop :=
    IsSmallClosureSplit d X A (ε ‘ (kpair.π₁ p)) (kpair.π₂ p) (kpair.π₁ pair) (kpair.π₂ pair)
  have hR : ℒₛₑₜ-relation[V] R := by unfold R IsSmallClosureSplit; set_definability
  obtain ⟨f, hf, hSel⟩ := exists_leastCodeSelector he₂ he₂Inj hR fun p hp ↦ by
    obtain ⟨n, hn, U, hU, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨P, hPB, Q, hQB, hSplit⟩ := hd.exists_smallClosureSplit hB hPerf hU (hε n hn)
    exact ⟨⟨P, Q⟩ₖ, kpair_mem_iff.mpr ⟨hPB, hQB⟩, by simpa [R] using hSplit⟩
  refine ⟨f, hf, fun n hn U hU ↦ ?_⟩
  simpa [R] using hSel ⟨n, U⟩ₖ (kpair_mem_iff.mpr ⟨hn, hU⟩)

/-- `b` is the unique branch of the binary scheme `f` starting at `U` along `c ∈ 2 ^ ω`. -/
private def IsBinarySchemeBranch (f U A B c b : V) : Prop :=
  b ∈ perfectActiveBasis A B ^ (ω : V) ∧ b ‘ 0 = U ∧
  ∀ n ∈ (ω : V), b ‘ (succ n) = binaryPairChild (f ‘ ⟨n, b ‘ n⟩ₖ) (c ‘ n)

private lemma isBinarySchemeBranch_definable (f U A B : V) :
    ℒₛₑₜ-relation[V] (IsBinarySchemeBranch f U A B) := by
  unfold IsBinarySchemeBranch; set_definability

private lemma existsUnique_binarySchemeBranch {d X A B ε f U c : V}
    (hf : f ∈ (B ×ˢ B) ^ ((ω : V) ×ˢ perfectActiveBasis A B))
    (hSplit : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      IsSmallClosureSplit d X A (ε ‘ n) W (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hU : U ∈ perfectActiveBasis A B) :
    ∃! b, IsBinarySchemeBranch f U A B c b := by
  let stepF : V := funOfRepl ((ω : V) ×ˢ perfectActiveBasis A B)
    (fun p ↦ binaryPairChild (f ‘ p) (c ‘ (kpair.π₁ p))) (by set_definability)
  have hStepMem : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      stepF ‘ ⟨n, W⟩ₖ ∈ perfectActiveBasis A B := fun n hn W hW ↦ by
    have hp : ⟨n, W⟩ₖ ∈ (ω : V) ×ˢ perfectActiveBasis A B := kpair_mem_iff.mpr ⟨hn, hW⟩
    rw [value_funOfRepl hp]
    have hfp : f ‘ ⟨n, W⟩ₖ ∈ B ×ˢ B := range_subset_of_mem_function hf _ (value_mem_range hf hp)
    obtain ⟨P, hPB, Q, hQB, hEq⟩ := mem_prod_iff.mp hfp
    have hs := hSplit n hn W hW
    by_cases hc0 : c ‘ n = 0
    · simp only [binaryPairChild, hc0, ite_true, kpair.π₁_kpair]
      exact mem_perfectActiveBasis.mpr ⟨by rw [hEq]; simpa using hPB, hs.1⟩
    · simp only [binaryPairChild, hc0, ite_false, kpair.π₁_kpair]
      exact mem_perfectActiveBasis.mpr ⟨by rw [hEq]; simpa using hQB, hs.2.1⟩
  obtain ⟨b, hb, hb0, hbStep⟩ := exists_indexedIteration hU hStepMem
  have hbBranch : IsBinarySchemeBranch f U A B c b := ⟨hb, hb0, fun n hn ↦ by
    have hbn := range_subset_of_mem_function hb _ (value_mem_range hb hn)
    rw [hbStep n hn, value_funOfRepl (kpair_mem_iff.mpr ⟨hn, hbn⟩)]; simp⟩
  refine ExistsUnique.intro b hbBranch fun b' hb' ↦ ?_
  have hEqVal : ∀ n ∈ (ω : V), b' ‘ n = b ‘ n := by
    let P (n : V) : Prop := b' ‘ n = b ‘ n
    have hP : ℒₛₑₜ-predicate[V] P := by unfold P; set_definability
    refine naturalNumber_induction P hP (hb'.2.1.trans hb0.symm) fun n hn ih ↦ ?_
    change b' ‘ (succ n) = b ‘ (succ n)
    rw [hb'.2.2 n hn, hbBranch.2.2 n hn, ih]
  apply function_eq_of_subset hb'.1 hb
  intro p hp
  obtain ⟨n, y, rfl⟩ := (IsFunction.of_mem hb'.1).mem_eq_kpair hp
  have hn : n ∈ (ω : V) := domain_eq_of_mem_function hb'.1 ▸ mem_domain_of_kpair_mem hp
  have hy : y = b ‘ n := (value_eq_of_kpair_mem hb'.1 hp).symm.trans (hEqVal n hn)
  exact hy ▸ kpair_mem_of_mem_function hb hn

private lemma mem_closed_of_mem_shrinking_closures {d X A b x : V} (hd : IsMetricOn d X)
    (hA : IsClosed (metricTopologicalSpace d X) A)
    (hMeet : ∀ n ∈ (ω : V), IsNonempty (b ‘ n ∩ A))
    (hx : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n))
    (hSmall : ∀ δ, realLT realZero δ →
      ∃ n ∈ (ω : V), HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n))) :
    x ∈ A := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  rw [← closure_eq_self_of_isClosed hT hA]
  have hxSpace : x ∈ Topology.space (metricTopologicalSpace d X) :=
    (closure_isClosed hT (A := b ‘ 0)).1 x (hx 0 zero_mem_ω)
  have hxX : x ∈ X := by simpa using hxSpace
  refine (mem_closure_iff hT).mpr ⟨hxSpace, fun U hU hxU ↦ ?_⟩
  have hUopen : U ∈ metricTopology d X := by simpa using hU
  obtain ⟨B₀, hB₀, hxB₀, hB₀U⟩ := (mem_basisTopology_iff.mp hUopen).2 x hxU
  obtain ⟨_, a, ha, r₀, hr₀, rfl⟩ := mem_sep_iff.mp hB₀
  obtain ⟨_, hax⟩ := mem_metricBall_iff.mp hxB₀
  let R₀ : RealSet V := ⟨r₀, hr₀.2.1⟩
  let δ : RealSet V := R₀ - hd.dist ha hxX
  have hδPos : 0 < δ := sub_pos.mpr hax
  obtain ⟨n, hnω, hsmall⟩ := hSmall δ.val hδPos
  obtain ⟨y, hy⟩ := (hMeet n hnω).nonempty
  obtain ⟨hybn, hyA⟩ := mem_inter_iff.mp hy
  have hyX : y ∈ X := by simpa using hA.1 y hyA
  have hyCl : y ∈ closure (metricTopologicalSpace d X) (b ‘ n) :=
    (mem_closure_iff hT).mpr ⟨by simpa using hyX, fun W _ hyW ↦
      ⟨y, mem_inter_iff.mpr ⟨hyW, hybn⟩⟩⟩
  have hxy : hd.dist hxX hyX < δ := hsmall x (hx n hnω) y hyCl
  have hyBall : y ∈ metricBall d X a r₀ :=
    hd.metricBall_subset_of_radius_le_sub ha hxX R₀.mem δ.mem (le_refl δ) y
      (mem_metricBall_iff.mpr ⟨hyX, hxy⟩)
  exact ⟨y, mem_inter_iff.mpr ⟨hB₀U y hyBall, hyA⟩⟩

private lemma binaryBranches_eq_of_common_point {d X A B ε f U₀ c₁ c₂ b₁ b₂ x : V}
    (hSplit : ∀ n ∈ (ω : V), ∀ W ∈ perfectActiveBasis A B,
      IsSmallClosureSplit d X A (ε ‘ n) W (kpair.π₁ (f ‘ ⟨n, W⟩ₖ)) (kpair.π₂ (f ‘ ⟨n, W⟩ₖ)))
    (hc₁ : c₁ ∈ (2 : V) ^ (ω : V)) (hc₂ : c₂ ∈ (2 : V) ^ (ω : V))
    (hb₁ : IsBinarySchemeBranch f U₀ A B c₁ b₁) (hb₂ : IsBinarySchemeBranch f U₀ A B c₂ b₂)
    (hx₁ : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b₁ ‘ n))
    (hx₂ : ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b₂ ‘ n)) :
    c₁ = c₂ := by
  by_contra hne
  have hDiff : ∃ n : Ordinal V, n.val ∈ (ω : V) ∧ c₁ ‘ n.val ≠ c₂ ‘ n.val := by
    by_contra hAllEq
    push Not at hAllEq
    apply hne
    apply function_eq_of_subset hc₁ hc₂
    intro p hp
    obtain ⟨n, y, rfl⟩ := (IsFunction.of_mem hc₁).mem_eq_kpair hp
    have hn : n ∈ (ω : V) := domain_eq_of_mem_function hc₁ ▸ mem_domain_of_kpair_mem hp
    have hval : c₁ ‘ n = c₂ ‘ n := hAllEq ⟨n, IsOrdinal.nat hn⟩ hn
    have hy : y = c₂ ‘ n := (value_eq_of_kpair_mem hc₁ hp).symm.trans hval
    exact hy ▸ kpair_mem_of_mem_function hc₂ hn
  have hQ : ℒₛₑₜ-predicate[V] (fun n ↦ n ∈ (ω : V) ∧ c₁ ‘ n ≠ c₂ ‘ n) := by set_definability
  obtain ⟨n₀, ⟨hn₀ω, hcnNe⟩, hn₀Min⟩ := exists_minimal _ hQ hDiff
  have hSame : b₁ ‘ n₀.val = b₂ ‘ n₀.val := by
    let P (k : V) : Prop := k ⊆ n₀.val → b₁ ‘ k = b₂ ‘ k
    have hP : ℒₛₑₜ-predicate[V] P := by unfold P; set_definability
    have hInd : ∀ k ∈ (ω : V), P k := by
      refine naturalNumber_induction P hP (fun _ ↦ hb₁.2.1.trans hb₂.2.1.symm) fun k hk ih hsub ↦ ?_
      have hkn₀ : k ∈ n₀.val := hsub k (mem_succ_self k)
      have hkPrev : k ⊆ n₀.val := (IsTransitive.nat hn₀ω).transitive k hkn₀
      have hck : c₁ ‘ k = c₂ ‘ k := by
        by_contra hckNe
        exact not_lt_of_ge (hn₀Min ⟨k, IsOrdinal.nat hk⟩ ⟨hk, hckNe⟩) (Ordinal.lt_def.mpr hkn₀)
      change b₁ ‘ (succ k) = b₂ ‘ (succ k)
      rw [hb₁.2.2 k hk, hb₂.2.2 k hk, ih hkPrev, hck]
    exact hInd n₀.val hn₀ω (subset_refl n₀.val)
  have hbn₀ := range_subset_of_mem_function hb₁.1 _ (value_mem_range hb₁.1 hn₀ω)
  have hDisj := (hSplit n₀.val hn₀ω (b₁ ‘ n₀.val) hbn₀).2.2.2.2.1
  have hc₁2 : c₁ ‘ n₀.val ∈ (2 : V) := range_subset_of_mem_function hc₁ _ (value_mem_range hc₁ hn₀ω)
  have hc₂2 : c₂ ‘ n₀.val ∈ (2 : V) := range_subset_of_mem_function hc₂ _ (value_mem_range hc₂ hn₀ω)
  have hxS₁ := hx₁ (succ n₀.val) (ω_succ_closed hn₀ω)
  have hxS₂ := hx₂ (succ n₀.val) (ω_succ_closed hn₀ω)
  rw [hb₁.2.2 n₀.val hn₀ω] at hxS₁
  rw [hb₂.2.2 n₀.val hn₀ω, ← hSame] at hxS₂
  have hMem2 : ∀ z ∈ (2 : V), z = 0 ∨ z = 1 := fun z hz ↦ by
    rcases mem_succ_iff.mp hz with rfl | hz1
    · exact Or.inr rfl
    · have : z ∈ succ (0 : V) := hz1
      exact Or.inl (by simpa [zero_def] using mem_succ_iff.mp this)
  rcases hMem2 _ hc₁2 with h10 | h11 <;> rcases hMem2 _ hc₂2 with h20 | h21
  · exact hcnNe (h10.trans h20.symm)
  · simp only [binaryPairChild, h10, h21, ite_true, one_ne_zero, ite_false] at hxS₁ hxS₂
    exact not_mem_empty (hDisj ▸ mem_inter_iff.mpr ⟨hxS₁, hxS₂⟩)
  · simp only [binaryPairChild, h11, h20, one_ne_zero, ite_false, ite_true] at hxS₁ hxS₂
    exact not_mem_empty (hDisj ▸ mem_inter_iff.mpr ⟨hxS₂, hxS₁⟩)
  · exact hcnNe (h11.trans h21.symm)

/-- **Perfect-set lower bound** (in `ZF`): every nonempty perfect subset `A` of a Polish metric
space satisfies `2 ^ ω ≤# A`.

- [Jec03, Theorem 4.3]
-/
theorem cantor_cardLE_of_nonempty_perfect_polish {d X A : V} (hd : IsPolishMetricOn d X)
    (hPerf : IsPerfect (metricTopologicalSpace d X) A) (hAne : IsNonempty A) :
    ((2 : V) ^ (ω : V)) ≤# A := by
  have hT := hd.1.1.metricTopologicalSpace_isTopologicalSpace
  obtain ⟨B, ⟨e, he, heInj⟩, hB⟩ := hd.secondCountable
  obtain ⟨D, ⟨k, hk, hkInj⟩, hDense⟩ := hd.2
  have hH : ∀ U ∈ perfectActiveBasis A B,
      U ∈ Topology.topology (metricTopologicalSpace d X) ∧ IsNonempty U := fun U hU ↦ by
    obtain ⟨hUB, a, ha⟩ := mem_perfectActiveBasis.mp hU
    exact ⟨hB.mem_topology hUB, ⟨a, (mem_inter_iff.mp ha).1⟩⟩
  obtain ⟨g, hg, hSelect⟩ := exists_densePointSelector hT hDense hk hkInj hH
  obtain ⟨ε, hPos, hScale⟩ := exists_positive_shrinking_scale (V := V)
  obtain ⟨f, hf, hSplit⟩ := exists_metricBinarySelector hd.1.1 hB hPerf he heInj hPos
  obtain ⟨a₀, ha₀A⟩ := hAne.nonempty
  obtain ⟨U₀, hU₀B, ha₀U₀, _⟩ :=
    hB.exists_subset_of_open hT.space_mem_topology (hPerf.1.1 a₀ ha₀A)
  have hU₀ : U₀ ∈ perfectActiveBasis A B :=
    mem_perfectActiveBasis.mpr ⟨hU₀B, ⟨a₀, mem_inter_iff.mpr ⟨ha₀U₀, ha₀A⟩⟩⟩
  have hBranchProps : ∀ {c b : V}, IsBinarySchemeBranch f U₀ A B c b →
      (∀ n ∈ (ω : V), b ‘ (succ n) ⊆ b ‘ n) ∧
      (∀ δ, realLT realZero δ → ∃ n ∈ (ω : V),
        HasSmallMetricDiameter d δ (closure (metricTopologicalSpace d X) (b ‘ n))) := by
    intro c b hb
    have hbMem : ∀ n ∈ (ω : V), b ‘ n ∈ perfectActiveBasis A B := fun n hn ↦
      range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 hn)
    have hCtrl : ∀ n ∈ (ω : V),
        closure (metricTopologicalSpace d X) (b ‘ (succ n)) ⊆ b ‘ n ∧
        HasSmallMetricDiameter d (ε ‘ n) (closure (metricTopologicalSpace d X) (b ‘ (succ n))) :=
      fun n hn ↦ by
        rw [hb.2.2 n hn]
        have hs := hSplit n hn _ (hbMem n hn)
        by_cases hc0 : c ‘ n = 0
        · simp only [binaryPairChild, hc0, ite_true]; exact ⟨hs.2.2.1, hs.2.2.2.2.2.1⟩
        · simp only [binaryPairChild, hc0, ite_false]; exact ⟨hs.2.2.2.1, hs.2.2.2.2.2.2⟩
    refine ⟨fun n hn y hy ↦ ?_, fun δ hδ ↦ ?_⟩
    · have hSub := hT.member_subset_space
        (hB.mem_topology (mem_perfectActiveBasis.mp (hbMem (succ n) (ω_succ_closed hn))).1)
      exact (hCtrl n hn).1 y (subset_closure hT hSub y hy)
    · obtain ⟨n, hn, hεδ⟩ := hScale δ hδ
      refine ⟨succ n, ω_succ_closed hn, fun y hy z hz ↦ ?_⟩
      have h1 := (hCtrl n hn).2 y hy z hz
      exact lt_trans (α := RealSet V) (a := ⟨_, h1.1⟩) (b := ⟨_, h1.2.1⟩) (c := ⟨_, hδ.2.1⟩) h1 hεδ
  let R (c x : V) : Prop := ∃ b, IsBinarySchemeBranch f U₀ A B c b ∧
    ∀ n ∈ (ω : V), x ∈ closure (metricTopologicalSpace d X) (b ‘ n)
  have hR : ℒₛₑₜ-relation[V] R := by
    unfold R; have := isBinarySchemeBranch_definable f U₀ A B; set_definability
  let Φ : V := sep (((2 : V) ^ (ω : V)) ×ˢ A) (fun p ↦ R (kpair.π₁ p) (kpair.π₂ p))
    (by have := hR; set_definability)
  have hΦ : Φ ∈ A ^ ((2 : V) ^ (ω : V)) := by
    refine mem_function.intro sep_subset fun c _ ↦ ?_
    obtain ⟨b, hb, hbUniq⟩ := existsUnique_binarySchemeBranch (c := c) hf hSplit hU₀
    obtain ⟨hStep, hSmall⟩ := hBranchProps hb
    obtain ⟨s, hs, hPts⟩ := exists_points_in_neighborhoodSequence hDense.1 hg hSelect hb.1
    obtain ⟨z, hzLim⟩ := hd.1.2 s (points_in_nestedSequence_isCauchy hd.1.1 hs hPts hStep hSmall)
    have hzC := hzLim.mem_closures_of_nestedSequence hT hPts hStep
    have hMeet : ∀ n ∈ (ω : V), IsNonempty (b ‘ n ∩ A) := fun n hn ↦
      (mem_perfectActiveBasis.mp (range_subset_of_mem_function hb.1 _ (value_mem_range hb.1 hn))).2
    have hzA : z ∈ A := mem_closed_of_mem_shrinking_closures hd.1.1 hPerf.1 hMeet hzC hSmall
    refine ExistsUnique.intro z
      (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨‹c ∈ (2 : V) ^ (ω : V)›, hzA⟩, by
        simpa [R] using ⟨b, hb, hzC⟩⟩) fun w hw ↦ ?_
    have hRw : R c w := by simpa [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hw).2
    obtain ⟨b', hb', hwC⟩ := hRw
    have hbb' : b' = b := hbUniq b' hb'
    exact eq_of_mem_shrinking_closures hd.1.1 (hbb' ▸ hwC) hzC hSmall
  refine ⟨Φ, hΦ, fun c₁ c₂ x h₁ h₂ ↦ ?_⟩
  obtain ⟨hc₁, _⟩ := kpair_mem_iff.mp (mem_sep_iff.mp h₁).1
  obtain ⟨hc₂, _⟩ := kpair_mem_iff.mp (mem_sep_iff.mp h₂).1
  obtain ⟨b₁, hb₁, hx₁⟩ : R c₁ x := by
    simpa [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₁).2
  obtain ⟨b₂, hb₂, hx₂⟩ : R c₂ x := by
    simpa [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp h₂).2
  exact binaryBranches_eq_of_common_point hSplit hc₁ hc₂ hb₁ hb₂ hx₁ hx₂

/-- **Perfect-set cardinality theorem** (in `ZF`): every nonempty perfect subset `A` of a Polish
metric space has cardinality `2 ^ ω`. -/
theorem IsPolishMetricOn.perfect_cardEQ_cantor {d X A : V} (hd : IsPolishMetricOn d X)
    (hPerf : IsPerfect (metricTopologicalSpace d X) A) (hAne : IsNonempty A) :
    A ≋ ((2 : V) ^ (ω : V)) := by
  have hHaus := hd.1.1.metricTopologicalSpace_isHausdorff
  have hAsub : A ⊆ Topology.space (metricTopologicalSpace d X) := hPerf.1.1
  have hUpper : A ≤# ((2 : V) ^ (ω : V)) :=
    (cardLE_of_subset hAsub).trans (hd.secondCountable.space_cardLE_cantor hHaus)
  exact ⟨hUpper, cantor_cardLE_of_nonempty_perfect_polish hd hPerf hAne⟩

/-- Every nonempty perfect Polish metric space has underlying set of cardinality `2 ^ ω`. -/
theorem IsPolishMetricOn.space_cardEQ_cantor_of_nonempty_perfect {d X : V}
    (hd : IsPolishMetricOn d X) (hPerf : IsPerfect (metricTopologicalSpace d X) X)
    (hXne : IsNonempty X) :
    X ≋ ((2 : V) ^ (ω : V)) :=
  hd.perfect_cardEQ_cantor hPerf hXne

/-- Bundled form of `space_cardEQ_cantor_of_nonempty_perfect`. -/
theorem IsPolishMetricSpace.space_cardEQ_cantor_of_nonempty_perfect {M : V}
    (hM : IsPolishMetricSpace M)
    (hPerf : IsPerfect (Metric.topologicalSpace M) (Metric.space M))
    (hXne : IsNonempty (Metric.space M)) :
    Metric.space M ≋ ((2 : V) ^ (ω : V)) :=
  IsPolishMetricOn.space_cardEQ_cantor_of_nonempty_perfect hM hPerf hXne

/-! ### Continuum cardinality of `ℝ` and Baire space `ω ^ ω` -/

/-- A metric space is perfect (has no isolated points) if every open ball around every point
contains a distinct point. -/
lemma IsMetricOn.isPerfect_self_of_small_distinct_points {d X : V} (hd : IsMetricOn d X)
    (hNoIso : ∀ x ∈ X, ∀ ε, realLT realZero ε → ∃ y ∈ X, y ≠ x ∧ realLT (d ‘ ⟨x, y⟩ₖ) ε) :
    IsPerfect (metricTopologicalSpace d X) X := by
  have hT := hd.metricTopologicalSpace_isTopologicalSpace
  have hClosed : IsClosed (metricTopologicalSpace d X) X := by
    simpa [space_metricTopologicalSpace] using hT.closed_space
  refine ⟨hClosed, fun x hxX ↦ ?_⟩
  have hxSpace : x ∈ Topology.space (metricTopologicalSpace d X) := by simpa using hxX
  refine ⟨hxSpace, fun U hU ↦ ?_⟩
  obtain ⟨_, O, hOopen, hxO, hOU⟩ := hU
  obtain ⟨B, hB, hxB, hBO⟩ := hd.metricBasis_isBasisFor.exists_subset_of_open hOopen hxO
  obtain ⟨_, a, ha, r₀, hr₀, rfl⟩ := mem_sep_iff.mp hB
  obtain ⟨_, hax⟩ := mem_metricBall_iff.mp hxB
  let R₀ : RealSet V := ⟨r₀, hr₀.2.1⟩
  let η : RealSet V := R₀ - hd.dist ha hxX
  have hηPos : 0 < η := sub_pos.mpr hax
  obtain ⟨y, hyX, hyne, hxy⟩ := hNoIso x hxX η.val hηPos
  have hyBall : y ∈ metricBall d X a r₀ :=
    hd.metricBall_subset_of_radius_le_sub ha hxX R₀.mem η.mem (le_refl η) y
      (mem_metricBall_iff.mpr ⟨hyX, hxy⟩)
  exact ⟨y, mem_inter_iff.mpr ⟨hOU y (hBO y hyBall),
    mem_sdiff_iff.mpr ⟨hyX, mem_singleton_iff.not.mpr hyne⟩⟩⟩

/-- The real line has no isolated points. -/
lemma realMetricTopologicalSpace_isPerfect :
    IsPerfect (realMetricTopologicalSpace : V) (reals : V) := by
  have hM := realDistance_isMetricOn (V := V)
  have hPerf : IsPerfect (metricTopologicalSpace (realDistance : V) (reals : V)) (reals : V) := by
    refine hM.isPerfect_self_of_small_distinct_points fun x hx ε hε ↦ ?_
    let X : RealSet V := ⟨x, hx⟩
    let E : RealSet V := ⟨ε, hε.2.1⟩
    have h2 : (0 : RealSet V) < 2 := by linarith [zero_lt_one (α := RealSet V)]
    let δ : RealSet V := E / 2
    have hδPos : 0 < δ := div_pos hε h2
    let Y : RealSet V := X + δ
    refine ⟨Y.val, Y.mem, fun hEq ↦ ?_, ?_⟩
    · have hXY : Y = X := RealSet.ext hEq
      have : δ = 0 := by dsimp [Y] at hXY; linarith
      exact ne_of_gt hδPos this
    · have hDist : hM.dist hx Y.mem = |X - Y| :=
        RealSet.ext ((realDistance_value hx Y.mem).trans (RealSet.realAbs_eq_abs (X - Y)))
      change hM.dist hx Y.mem < E
      rw [hDist, abs_sub_lt_iff]
      have h2δ : δ + δ = E := by dsimp [δ]; field_simp [ne_of_gt h2]; ring
      dsimp [Y]; exact ⟨by linarith, by linarith⟩
  simpa [realMetricTopologicalSpace, Metric.topologicalSpace, realMetricSpace] using hPerf

/-- **Cardinality of the continuum** (in `ZF`): `reals ≋ 2 ^ ω`.

- [Jec03, Chapter 4]
-/
theorem reals_cardEQ_cantor : (reals : V) ≋ ((2 : V) ^ (ω : V)) := by
  have h := (realMetricSpace_isPolishMetricSpace (V := V)).space_cardEQ_cantor_of_nonempty_perfect
    (by simpa [realMetricSpace, realMetricTopologicalSpace] using
      realMetricTopologicalSpace_isPerfect (V := V))
    (by simpa [realMetricSpace] using (⟨realZero, realZero_mem_reals⟩ : IsNonempty (reals : V)))
  simpa [realMetricSpace] using h

/-- **Baire space has cardinality of the continuum** (in `ZF`): `ω ^ ω ≋ 2 ^ ω`. -/
theorem omega_pow_omega_cardEQ_cantor : ((ω : V) ^ (ω : V)) ≋ ((2 : V) ^ (ω : V)) := by
  have hPol := baireMetricSpace_isPolishMetricSpace (V := V)
  have hTopEq := baireMetricSpace_topologicalSpace_eq (V := V)
  have hSpace : Metric.space (baireMetricSpace : V) = (ω : V) ^ (ω : V) := by
    have h1 : Topology.space (Metric.topologicalSpace (baireMetricSpace : V)) =
        Topology.space (baireSpace : V) := congrArg Topology.space hTopEq
    simpa [Metric.topologicalSpace, space_baireSpace] using h1
  have hPerf : IsPerfect (Metric.topologicalSpace (baireMetricSpace : V))
      (Metric.space (baireMetricSpace : V)) := by
    refine hPol.1.1.isPerfect_self_of_small_distinct_points fun f hf ε hε ↦ ?_
    have hfFun : f ∈ (ω : V) ^ (ω : V) := hSpace ▸ hf
    obtain ⟨N, hNω, hNlt⟩ := exists_inv_succ_lt (ε := ⟨ε, hε.2.1⟩) hε
    let gVal (n : V) : V := by classical exact if n = N then succ (f ‘ N) else f ‘ n
    have hgValDef : ℒₛₑₜ-function₁[V] gVal := by
      have h : (fun y n : V ↦ y = gVal n) =
          fun y n ↦ (n = N ∧ y = succ (f ‘ N)) ∨ (n ≠ N ∧ y = f ‘ n) := by
        funext y n; apply propext; by_cases hn : n = N <;> simp [gVal, hn]
      change ℒₛₑₜ-relation[V] (fun y n ↦ y = gVal n)
      rw [h]; set_definability
    let g : V := funOfRepl (ω : V) gVal hgValDef
    have hgFun : g ∈ (ω : V) ^ (ω : V) := funOfRepl_mem_function fun n hn ↦ by
      by_cases hnN : n = N
      · simp only [gVal, hnN, ite_true]
        exact ω_succ_closed (range_subset_of_mem_function hfFun _ (value_mem_range hfFun hNω))
      · simp only [gVal, hnN, ite_false]
        exact range_subset_of_mem_function hfFun _ (value_mem_range hfFun hn)
    have hg : g ∈ Metric.space (baireMetricSpace : V) := hSpace.symm ▸ hgFun
    have hgfNe : g ≠ f := fun hEq ↦ by
      have hv : g ‘ N = f ‘ N := congrArg (· ‘ N) hEq
      rw [value_funOfRepl hNω] at hv
      simp only [gVal, ite_true] at hv
      have hself : f ‘ N ∈ f ‘ N := by
        have h1 := mem_succ_self (f ‘ N)
        rwa [hv] at h1
      exact mem_irrefl (f ‘ N) hself
    refine ⟨g, hg, hgfNe, ?_⟩
    let B : V := baireMetricFamily
    let W : V := weightedMetricSpaceSequence B
    have hM : IsMetricSpaceSequence B :=
      constantDiscreteMetricFamily_isMetricSpaceSequence (V := V) (ω : V)
    have hW : IsMetricSpaceSequence W := weightedMetricSpaceSequence_isMetricSpaceSequence hM
    have hfC : f ∈ metricSequenceProductCarrier W := by
      simpa [baireMetricSpace, weightedMetricSequenceProduct, metricSequenceProduct, W, B] using hf
    have hgC : g ∈ metricSequenceProductCarrier W := by
      simpa [baireMetricSpace, weightedMetricSequenceProduct, metricSequenceProduct, W, B] using hg
    have hLUB := metricSequenceProductDistanceSet_lub hW hfC hgC
    have hDistEq : (Metric.distance (baireMetricSpace : V)) ‘ ⟨f, g⟩ₖ =
        ⋃ˢ metricSequenceProductDistanceSet W f g := by
      simpa [baireMetricSpace, weightedMetricSequenceProduct, metricSequenceProduct, W, B] using
        metricSequenceProductDistance_value hW hfC hgC
    have hWpos : realLT realZero (metricSequenceWeight N) := metricSequenceWeight_pos hNω
    have hLeW : realLE ((Metric.distance (baireMetricSpace : V)) ‘ ⟨f, g⟩ₖ)
        (metricSequenceWeight N) := by
      rw [hDistEq]
      refine hLUB.2 (metricSequenceWeight N) ⟨hWpos.2.1, fun r hr ↦ ?_⟩
      obtain ⟨hrR, n, hnω, rfl⟩ := mem_sep_iff.mp hr
      have hWn := (hW.2.2 n hnω).2
      have hfnW := (mem_metricSequenceProductCarrier_iff.mp hfC).2 n hnω
      have hgnW := (mem_metricSequenceProductCarrier_iff.mp hgC).2 n hnω
      have hCoordEq : (⟨metricSequenceProductCoordinateDistance W f g n, hrR⟩ : RealSet V) =
          min (hWn.dist hfnW hgnW) 1 :=
        RealSet.ext (RealSet.realMin_eq_min (hWn.dist hfnW hgnW) 1)
      by_cases hnN : n = N
      · subst hnN
        have hMn := (hM.2.2 n hnω).2
        have hb := boundedMetric_isMetricOn hMn
        have hfn : f ‘ n ∈ Metric.space (B ‘ n) := by
          rwa [weightedMetricSpaceSequence_value B hnω, weightedMetricSpaceAt,
            Metric.space_mk] at hfnW
        have hgn : g ‘ n ∈ Metric.space (B ‘ n) := by
          rwa [weightedMetricSpaceSequence_value B hnω, weightedMetricSpaceAt,
            Metric.space_mk] at hgnW
        have hbLe1 : hb.dist hfn hgn ≤ 1 := by
          have h1 : hb.dist hfn hgn = min (hMn.dist hfn hgn) 1 :=
            RealSet.ext ((boundedMetric_value hMn hfn hgn).trans
              (RealSet.realMin_eq_min (hMn.dist hfn hgn) 1))
          rw [h1]; exact min_le_right _ _
        have hWnLe : hWn.dist hfnW hgnW ≤ ⟨metricSequenceWeight n, hWpos.2.1⟩ := by
          have h1 : hWn.dist hfnW hgnW =
              ⟨metricSequenceWeight n, hWpos.2.1⟩ * hb.dist hfn hgn := by
            apply RealSet.ext
            change (Metric.distance (W ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ = _
            rw [weightedMetricSpaceSequence_value B hnω, weightedMetricSpaceAt,
              Metric.distance_mk, scaledMetric_value hWpos.2.1 hb hfn hgn]
            rfl
          rw [h1]
          calc ⟨metricSequenceWeight n, hWpos.2.1⟩ * hb.dist hfn hgn
              ≤ ⟨metricSequenceWeight n, hWpos.2.1⟩ * 1 :=
                mul_le_mul_of_nonneg_left hbLe1 (le_of_lt hWpos)
            _ = ⟨metricSequenceWeight n, hWpos.2.1⟩ := mul_one _
        change (⟨metricSequenceProductCoordinateDistance W f g n, hrR⟩ : RealSet V) ≤
          ⟨metricSequenceWeight n, hWpos.2.1⟩
        rw [hCoordEq]; exact le_trans (min_le_left _ _) hWnLe
      · have hgnEq : g ‘ n = f ‘ n := by rw [value_funOfRepl hnω]; simp [gVal, hnN]
        have h0 : hWn.dist hfnW hgnW = 0 := by
          apply RealSet.ext
          change (Metric.distance (W ‘ n)) ‘ ⟨f ‘ n, g ‘ n⟩ₖ = realZero
          rw [hgnEq]; exact hWn.2.1 (f ‘ n) hfnW
        change (⟨metricSequenceProductCoordinateDistance W f g n, hrR⟩ : RealSet V) ≤
          ⟨metricSequenceWeight N, hWpos.2.1⟩
        rw [hCoordEq, h0, min_eq_left zero_le_one]
        exact le_of_lt hWpos
    have hWlt : (⟨metricSequenceWeight N, hWpos.2.1⟩ : RealSet V) < ⟨ε, hε.2.1⟩ := by
      have hEq : (⟨metricSequenceWeight N, hWpos.2.1⟩ : RealSet V) =
          (⟨realOfNat (succ N), realOfNat_mem_reals (ω_succ_closed hNω)⟩ : RealSet V)⁻¹ :=
        RealSet.ext (metricSequenceWeight_eq_inv hNω)
      rw [hEq]; exact hNlt
    exact lt_of_le_of_lt (α := RealSet V) (a := ⟨_, hLeW.1⟩)
      (b := ⟨metricSequenceWeight N, hWpos.2.1⟩) (c := ⟨ε, hε.2.1⟩) hLeW hWlt
  have hNe : IsNonempty (Metric.space (baireMetricSpace : V)) :=
    ⟨identity (ω : V), hSpace.symm ▸ identity_mem_function (ω : V)⟩
  simpa [hSpace] using hPol.space_cardEQ_cantor_of_nonempty_perfect hPerf hNe

/-- The underlying set of Baire space `baireSpace` has cardinality `2 ^ ω`. -/
theorem baireSpace_cardEQ_cantor : Topology.space (baireSpace : V) ≋ ((2 : V) ^ (ω : V)) := by
  rw [space_baireSpace]; exact omega_pow_omega_cardEQ_cantor

end FFL.FirstOrder.SetTheory
