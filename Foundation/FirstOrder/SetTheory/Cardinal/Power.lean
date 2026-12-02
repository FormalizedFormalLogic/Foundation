module

public import Foundation.FirstOrder.SetTheory.Cardinal.Choice

/-!
# Infinite cardinal exponentiation, the gimel function, and Bukovský–Hechler reduction

This file develops cardinal exponentiation in `ZF` and `ZFC`:
- cofinality of cardinal powers (`power_cardinal_cofinality_gt`,
  `cofinality_two_power_gt_of_choice`),
- strict-bound powers $\kappa^{<\lambda}$ (`cardinalPowerBelow`) and small-subset families
  $[X]^{<K}$ (`subsetsBelowCardinality`), with $|[X]^{<K}| = |X|^{<K}$ and
  $X^\kappa \approx (X^{<\kappa})^{\operatorname{cf}\kappa}$,
- bounded-range union formulas for regular cardinals and Hausdorff's successor-base formula
  $(\kappa^+)^\mu = \kappa^\mu \cdot \kappa^+$,
- limit-base reduction $\kappa^\mu \approx (\sup_{\nu<\kappa} \nu^\mu)^{\operatorname{cf}\kappa}$,
- singular power plateaus and the gimel function (`gimel`),
- the Bukovský–Hechler / Jech power reduction and trichotomy theorems in `ZFC`.

## References

- [Jec03, Chapter 5]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### Shared ordinal and function-space helpers -/

section Helpers

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

lemma omega_subset_of_isLimitOrdinal {α : V} (hα : IsLimitOrdinal α) : (ω : V) ⊆ α := fun n hn ↦
  naturalNumber_induction (P := fun k ↦ k ∈ α) (by zdef)
    (by rw [zero_def]; exact hα.empty_mem) (fun _ _ ih ↦ hα.succ_mem ih) n hn

lemma card_mem_of_mem_of_isCardinal {κ α : V} (hκ : IsCardinal κ) (hα : IsOrdinal α)
    (hακ : α ∈ κ) : card α ∈ κ := by
  have : IsOrdinal (card α) := (card_isCardinal_of_isOrdinal hα).1
  have : IsOrdinal α := hα
  rcases IsOrdinal.subset_iff.mp (card_subset_of_isOrdinal hα) with hEq | hLt
  · rw [hEq]; exact hακ
  · exact hκ.1.transitive α hακ _ hLt

lemma function_cardLE_of_domain_subset {X A B : V} (hX : IsNonempty X) (hAB : A ⊆ B) :
    X ^ A ≤# X ^ B := by
  obtain ⟨x₀, hx₀⟩ := hX
  let E : V → V := fun f ↦ f ∪ ((B \ A) ×ˢ ({x₀} : V))
  have hE : ∀ f ∈ X ^ A, E f ∈ X ^ B := fun f hf ↦ by
    apply mem_function.intro
    · intro p hp
      rcases mem_union_iff.mp hp with hp | hp
      · exact prod_subset_prod_of_subset hAB (subset_refl X) p
          (subset_prod_of_mem_function hf p hp)
      · obtain ⟨b, hb, x, hx, rfl⟩ := mem_prod_iff.mp hp
        exact kpair_mem_iff.mpr ⟨(mem_sdiff_iff.mp hb).1, (mem_singleton_iff.mp hx).symm ▸ hx₀⟩
    · intro b hb
      by_cases hbA : b ∈ A
      · obtain ⟨x, hx, hUnique⟩ := exists_unique_of_mem_function hf b hbA
        refine ⟨x, mem_union_iff.mpr (Or.inl hx), fun y hy ↦ ?_⟩
        rcases mem_union_iff.mp hy with hy | hy
        · exact hUnique y hy
        · exact ((mem_sdiff_iff.mp (kpair_mem_iff.mp hy).1).2 hbA).elim
      · refine ⟨x₀, mem_union_iff.mpr (Or.inr
          (kpair_mem_iff.mpr ⟨mem_sdiff_iff.mpr ⟨hb, hbA⟩, mem_singleton_iff.mpr rfl⟩)),
          fun y hy ↦ ?_⟩
        rcases mem_union_iff.mp hy with hy | hy
        · exact (hbA (mem_of_mem_functions hf hy).1).elim
        · exact mem_singleton_iff.mp (kpair_mem_iff.mp hy).2
  let e := graphOfDefinable (X ^ A) (X ^ B) E (by dsimp [E]; zdef)
  refine ⟨e, graphOfDefinable_mem_function _ hE, fun f g p hfp hgp ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfp
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  have hEq := hEqf.symm.trans hEqg
  apply function_ext hf hg
  intro a ha x _ hax
  have hp : ⟨a, x⟩ₖ ∈ E g := hEq ▸ (mem_union_iff.mpr (Or.inl hax) : ⟨a, x⟩ₖ ∈ E f)
  rcases mem_union_iff.mp hp with hp | hp
  · exact hp
  · exact ((mem_sdiff_iff.mp (kpair_mem_iff.mp hp).1).2 ha).elim

lemma base_cardLE_function_one (X : V) : X ≤# X ^ (1 : V) := by
  have hValues : ∀ x ∈ X, (1 : V) ×ˢ ({x} : V) ∈ X ^ (1 : V) := fun x hx ↦
    mem_function.intro (prod_subset_prod_of_subset (subset_refl _) (by simpa))
      fun a ha ↦ ⟨x, kpair_mem_iff.mpr ⟨ha, mem_singleton_iff.mpr rfl⟩,
        fun _ hy ↦ mem_singleton_iff.mp (kpair_mem_iff.mp hy).2⟩
  let f := graphOfDefinable X (X ^ (1 : V)) (fun x ↦ (1 : V) ×ˢ ({x} : V)) (by zdef)
  refine ⟨f, graphOfDefinable_mem_function _ hValues, fun x y p hxp hyp ↦ ?_⟩
  obtain ⟨_, _, hEqx⟩ := kpair_mem_graphOfDefinable_iff.mp hxp
  obtain ⟨_, _, hEqy⟩ := kpair_mem_graphOfDefinable_iff.mp hyp
  have hp : ⟨(0 : V), x⟩ₖ ∈ (1 : V) ×ˢ ({y} : V) :=
    (hEqx.symm.trans hEqy) ▸ kpair_mem_iff.mpr ⟨by simp, mem_singleton_iff.mpr rfl⟩
  exact mem_singleton_iff.mp (kpair_mem_iff.mp hp).2

lemma base_cardLE_power_of_positive_ordinal {X μ : V}
    (hX : IsNonempty X) (hμ : IsOrdinal μ) (hPos : μ ≠ 0) : X ≤# X ^ μ := by
  have : IsOrdinal μ := hμ
  have hne : IsNonempty μ := ne_empty_iff_isNonempty.mp (by rw [← zero_def]; exact hPos)
  have hz : (∅ : V) ∈ μ := IsOrdinal.empty_mem_iff_nonempty.mpr hne
  have hOne : (1 : V) ⊆ μ := fun x hx ↦ by
    rw [one_def', mem_singleton_iff] at hx; exact hx ▸ hz
  exact (base_cardLE_function_one X).trans (function_cardLE_of_domain_subset hX hOne)

lemma restrict_mem_function_of_subset {f X A B : V}
    (hf : f ∈ X ^ A) (hB : B ⊆ A) : f ↾ B ∈ X ^ B := by
  have : IsFunction f := IsFunction.of_mem hf
  have : IsFunction (f ↾ B) := IsFunction.restrict f B
  have hd : domain (f ↾ B) = B := by
    rw [domain_restrict_eq, domain_eq_of_mem_function hf]
    ext z; simp only [mem_inter_iff]; exact ⟨(·.2), fun hz ↦ ⟨hB z hz, hz⟩⟩
  have hh : f ↾ B ∈ range (f ↾ B) ^ B := by
    have h := IsFunction.mem_function (f ↾ B); rwa [hd] at h
  exact mem_function_of_mem_function_of_subset hh
    (range_subset_of_subset_prod (subset_trans (restrict_subset f B)
      (subset_prod_of_mem_function hf)))

lemma function_cardLE_of_surjective_domain {e A B : V} (he : e ∈ A ^ B)
    (hOnto : range e = A) (X : V) : X ^ A ≤# X ^ B := by
  let E := graphOfDefinable (X ^ A) (X ^ B) (fun f ↦ compose e f) (by zdef)
  refine ⟨E, graphOfDefinable_mem_function _ (fun _ hf ↦ compose_function he hf),
    fun f g p hfp hgp ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfp
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  have hEq := hEqf.symm.trans hEqg
  apply function_ext hf hg
  intro a ha x _ hax
  obtain ⟨b, hba⟩ := mem_range_iff.mp (hOnto.symm ▸ ha)
  have hbx : ⟨b, x⟩ₖ ∈ compose e g := hEq ▸ kpair_mem_compose_iff.mpr ⟨a, hba, hax⟩
  obtain ⟨a', hba', ha'x⟩ := kpair_mem_compose_iff.mp hbx
  have : IsFunction e := IsFunction.of_mem he
  exact (IsFunction.unique hba hba').symm ▸ ha'x

lemma CardEQ.function_domain {A B : V} (hAB : A ≋ B) (X : V) : X ^ A ≋ X ^ B := by
  obtain ⟨e, he⟩ := hAB.exists_bijective
  exact ⟨function_cardLE_of_surjective_domain he.symm.1 he.symm.2.2 X,
    function_cardLE_of_surjective_domain he.1 he.2.2 X⟩

/-- Uncurry `f : B → (A → X)` into a function `B × A → X`. -/
noncomputable def flattenFunction (X A B f : V) : V :=
  sep ((B ×ˢ A) ×ˢ X) (fun p ↦
    kpair.π₂ p = (f ‘ (kpair.π₁ (kpair.π₁ p))) ‘ (kpair.π₂ (kpair.π₁ p))) (by zdef)

instance flattenFunction.definable (X A B : V) :
    ℒₛₑₜ-function₁[V] (flattenFunction X A B) := by
  change ℒₛₑₜ-relation[V] (fun E f ↦ E = flattenFunction X A B f)
  have hEq : (fun E f : V ↦ E = flattenFunction X A B f) =
      (fun E f : V ↦ ∀ p : V, p ∈ E ↔ p ∈ ((B ×ˢ A) ×ˢ X) ∧
        kpair.π₂ p = (f ‘ (kpair.π₁ (kpair.π₁ p))) ‘ (kpair.π₂ (kpair.π₁ p))) := by
    funext E f; apply propext; simp only [flattenFunction, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma kpair_mem_flattenFunction {X A B f b a x : V} :
    ⟨⟨b, a⟩ₖ, x⟩ₖ ∈ flattenFunction X A B f ↔ b ∈ B ∧ a ∈ A ∧ x ∈ X ∧ x = (f ‘ b) ‘ a := by
  simp [flattenFunction, and_assoc]

lemma flattenFunction_mem {X A B f : V} (hf : f ∈ (X ^ A) ^ B) :
    flattenFunction X A B f ∈ X ^ (B ×ˢ A) :=
  mem_function.intro sep_subset fun p hp ↦ by
    obtain ⟨b, hb, a, ha, rfl⟩ := mem_prod_iff.mp hp
    have hfb := range_subset_of_mem_function hf _ (value_mem_range hf hb)
    have hx := range_subset_of_mem_function hfb _ (value_mem_range hfb ha)
    exact ⟨(f ‘ b) ‘ a, kpair_mem_flattenFunction.mpr ⟨hb, ha, hx, rfl⟩,
      fun _ hy ↦ (kpair_mem_flattenFunction.mp hy).2.2.2⟩

lemma flattenFunction_injective {X A B f g : V}
    (hf : f ∈ (X ^ A) ^ B) (hg : g ∈ (X ^ A) ^ B)
    (hEq : flattenFunction X A B f = flattenFunction X A B g) : f = g := by
  apply function_ext hf hg
  intro b hb u hu hbu
  obtain ⟨v, hv, hbv⟩ := exists_of_mem_function hg b hb
  have huv : u = v := by
    apply function_ext hu hv
    intro a ha x hx hax
    have hxCode : ⟨⟨b, a⟩ₖ, x⟩ₖ ∈ flattenFunction X A B f :=
      kpair_mem_flattenFunction.mpr ⟨hb, ha, hx, by
        rw [value_eq_of_kpair_mem hf hbu, value_eq_of_kpair_mem hu hax]⟩
    have hxVal := (kpair_mem_flattenFunction.mp (hEq ▸ hxCode)).2.2.2
    rw [value_eq_of_kpair_mem hg hbv] at hxVal
    obtain ⟨y, _, hay⟩ := exists_of_mem_function hv a ha
    rw [value_eq_of_kpair_mem hv hay] at hxVal
    exact hxVal.symm ▸ hay
  exact huv.symm ▸ hbv

lemma function_function_cardLE_prod (X A B : V) : (X ^ A) ^ B ≤# X ^ (B ×ˢ A) := by
  let E := graphOfDefinable ((X ^ A) ^ B) (X ^ (B ×ˢ A))
    (flattenFunction X A B) (flattenFunction.definable X A B)
  refine ⟨E, graphOfDefinable_mem_function _ (fun _ hf ↦ flattenFunction_mem hf),
    fun f g p hfp hgp ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfp
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  exact flattenFunction_injective hf hg (hEqf.symm.trans hEqg)

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma not_isCofinal_range_of_mem_cofinality {α β f : V} (hα : IsLimitOrdinal α)
    (hβ : β ∈ cofinality α) (hf : f ∈ α ^ β) : ¬ IsCofinal (range f) α := fun hcof ↦ by
  have : IsOrdinal β :=
    (cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hα)).of_mem hβ
  exact mem_irrefl β (cofinality_subset_of_mem_function_of_isCofinal hα hf hcof β hβ)

lemma cofinality_eq_of_isNondecreasing_of_isCofinal {κ S f : V}
    (hκ : IsLimitOrdinal κ) (hS : IsLimitOrdinal S)
    (hf : IsNondecreasingFunction f κ S) (hcof : IsCofinal (range f) S) :
    cofinality S = cofinality κ := by
  apply subset_antisymm
  · obtain ⟨g, hg⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hκ)
    have : IsOrdinal (cofinality κ) :=
      cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hκ)
    have hcomp : compose g f ∈ S ^ cofinality κ := compose_function hg.1.1 hf.1
    refine cofinality_subset_of_isNondecreasing hS ⟨hcomp, fun α hα β hβ hαβ ↦ ?_⟩
      ⟨range_subset_of_mem_function hcomp, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
    · rw [value_compose_eq hg.1.1 hf.1 hα, value_compose_eq hg.1.1 hf.1 hβ]
      exact hf.2 _ (value_mem_of_mem_function hg.1.1 hα) _ (value_mem_of_mem_function hg.1.1 hβ)
        (hg.1.2 α hα β hβ hαβ)
    · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
      exact hS.1.transitive y (range_subset_of_mem_function hcomp y hy) x hxy
    · obtain ⟨y, hyR, hxy⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hx)
      obtain ⟨α, hαy⟩ := mem_range_iff.mp hyR
      have hακ : α ∈ κ := domain_eq_of_mem_function hf.1 ▸ mem_domain_of_kpair_mem hαy
      obtain ⟨β, hβR, hαβ⟩ := mem_sUnion_iff.mp (hg.2.2.symm ▸ hακ)
      obtain ⟨γ, hγβ⟩ := mem_range_iff.mp hβR
      have hγκ : γ ∈ cofinality κ := domain_eq_of_mem_function hg.1.1 ▸ mem_domain_of_kpair_mem hγβ
      have hβeq : g ‘ γ = β := value_eq_of_kpair_mem hg.1.1 hγβ
      have hySub : y ⊆ f ‘ β := by
        rw [← value_eq_of_kpair_mem hf.1 hαy]
        exact hf.2 α hακ β (range_subset_of_mem_function hg.1.1 β hβR) hαβ
      have hval : (compose g f) ‘ γ = f ‘ β := by
        rw [value_compose_eq hg.1.1 hf.1 hγκ, hβeq]
      exact mem_sUnion_iff.mpr ⟨(compose g f) ‘ γ, value_mem_range hcomp hγκ,
        hval.symm ▸ hySub x hxy⟩
  · obtain ⟨h, hh⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hS)
    have hcfSOrd : IsOrdinal (cofinality S) :=
      cofinality_isOrdinal (hasCofinalFunction_of_isLimitOrdinal hS)
    have hWit : ∀ γ ∈ cofinality S, IsNonempty (sep κ (fun α ↦ h ‘ γ ∈ f ‘ α) (by zdef)) := by
      intro γ hγ
      have hval : h ‘ γ ∈ S := value_mem_of_mem_function hh.1.1 hγ
      obtain ⟨y, hyR, hmem⟩ := mem_sUnion_iff.mp (hcof.2.symm ▸ hval)
      obtain ⟨α, hαy⟩ := mem_range_iff.mp hyR
      have hακ : α ∈ κ := domain_eq_of_mem_function hf.1 ▸ mem_domain_of_kpair_mem hαy
      exact ⟨α, mem_sep_iff.mpr ⟨hακ, (value_eq_of_kpair_mem hf.1 hαy).symm ▸ hmem⟩⟩
    let T : V → V := fun γ ↦ ⋂ˢ (sep κ (fun α ↦ h ‘ γ ∈ f ‘ α) (by zdef))
    have hTdef : ℒₛₑₜ-function₁[V] T := by
      change ℒₛₑₜ-relation[V] (fun y γ ↦ y = T γ)
      have hEq : (fun y γ : V ↦ y = T γ) =
          (fun y γ ↦ ∃ A, (∀ α, α ∈ A ↔ α ∈ κ ∧ h ‘ γ ∈ f ‘ α) ∧ y = ⋂ˢ A) := by
        funext y γ; apply propext
        exact ⟨fun hy ↦ ⟨sep κ (fun α ↦ h ‘ γ ∈ f ‘ α) (by zdef), fun _ ↦ mem_sep_iff, hy⟩,
          fun ⟨A, hA, hy⟩ ↦ by
            have hAeq : A = sep κ (fun α ↦ h ‘ γ ∈ f ‘ α) (by zdef) := by
              ext α; rw [hA, mem_sep_iff]
            exact hy.trans (congrArg sInter hAeq)⟩
      rw [hEq]; zdef
    have hTspec : ∀ γ ∈ cofinality S, T γ ∈ κ ∧ h ‘ γ ∈ f ‘ (T γ) := fun γ hγ ↦ by
      have : IsNonempty (sep κ (fun α ↦ h ‘ γ ∈ f ‘ α) (by zdef)) := hWit γ hγ
      exact mem_sep_iff.mp (IsOrdinal.sInter_mem fun α hα ↦
        hκ.1.of_mem (mem_sep_iff.mp hα).1)
    let t := graphOfDefinable (cofinality S) κ T hTdef
    have ht : t ∈ κ ^ cofinality S := graphOfDefinable_mem_function _ (fun γ hγ ↦ (hTspec γ hγ).1)
    have htCof : IsCofinal (range t) κ := by
      refine ⟨range_subset_of_mem_function ht, subset_antisymm (fun x hx ↦ ?_) (fun β hβκ ↦ ?_)⟩
      · obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
        exact hκ.1.transitive y (range_subset_of_mem_function ht y hy) x hxy
      · by_contra hNot
        have hBound : ∀ γ ∈ cofinality S, T γ ⊆ β := fun γ hγ ↦ by
          have : IsOrdinal (T γ) := hκ.1.of_mem (hTspec γ hγ).1
          have : IsOrdinal β := hκ.1.of_mem hβκ
          rcases IsOrdinal.mem_trichotomy β (T γ) with hlt | rfl | hgt
          · exact (hNot (mem_sUnion_iff.mpr ⟨T γ, mem_range_of_kpair_mem
              (kpair_mem_graphOfDefinable_iff.mpr ⟨hγ, (hTspec γ hγ).1, rfl⟩), hlt⟩)).elim
          · exact subset_refl _
          · exact (hκ.1.of_mem hβκ).transitive _ hgt
        have hSubS : S ⊆ f ‘ β := fun x hx ↦ by
          obtain ⟨y, hyR, hxy⟩ := mem_sUnion_iff.mp (hh.2.2.symm ▸ hx)
          obtain ⟨γ, hγy⟩ := mem_range_iff.mp hyR
          have hγ : γ ∈ cofinality S :=
            domain_eq_of_mem_function hh.1.1 ▸ mem_domain_of_kpair_mem hγy
          have hyf : y ∈ f ‘ (T γ) := (value_eq_of_kpair_mem hh.1.1 hγy).symm ▸ (hTspec γ hγ).2
          have hfb : f ‘ (T γ) ⊆ f ‘ β := by
            have : IsOrdinal (T γ) := hκ.1.of_mem (hTspec γ hγ).1
            have : IsOrdinal β := hκ.1.of_mem hβκ
            rcases IsOrdinal.subset_iff.mp (hBound γ hγ) with hEq | hLt
            · rw [hEq]
            · exact hf.2 (T γ) (hTspec γ hγ).1 β hβκ hLt
          exact (hS.1.of_mem (value_mem_of_mem_function hf.1 hβκ)).transitive y (hfb y hyf) x hxy
        exact mem_irrefl (f ‘ β) (hSubS (f ‘ β) (value_mem_of_mem_function hf.1 hβκ))
    exact cofinality_subset_of_mem_function_of_isCofinal hκ ht htCof

end ZF

end Helpers

/-! ### Cofinality of cardinal powers -/

section PowerCofinality

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma iterated_power_cardLE_self {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (X : V) :
    (X ^ κ) ^ κ ≤# X ^ κ :=
  (function_function_cardLE_prod X κ κ).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hωκ).function_domain X).le

lemma omega_subset_power_cardinal {X κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hTwo : (2 : V) ≤# X) (hμ : IsCardinal μ) (hRep : μ ≋ X ^ κ) : (ω : V) ⊆ μ := by
  have hκμ : κ ≤# μ := (cardLT_power κ).1.trans
    ((two_pow_cardEQ_power κ).ge.trans ((hTwo.function_base κ).trans hRep.ge))
  exact subset_trans hωκ ((cardLE_iff_subset_of_isCardinal hκ hμ).mp hκμ)

/-- König's cofinality theorem: if `μ ≋ X ^ κ` with `κ` infinite and `2 ≤# X`, then `κ <# cf μ`. -/
theorem power_cardinal_cofinality_gt {X κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X)
    (hμ : IsCardinal μ) (hRep : μ ≋ X ^ κ) : κ <# cofinality μ := by
  have hωμ := omega_subset_power_cardinal hκ hωκ hTwo hμ hRep
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hμ hωμ
  have hCof := cofinality_isCardinal hLim
  have hAbsorb : μ ^ κ ≤# μ := (hRep.le.function_base κ).trans
    ((iterated_power_cardLE_self hκ hωκ X).trans hRep.ge)
  have hNo : ¬ cofinality μ ⊆ κ := fun hSub ↦
    not_cardLE_power_cofinality hμ hωμ
      ((function_cardLE_of_domain_subset ⟨0, hωμ _ zero_mem_ω⟩ hSub).trans hAbsorb)
  apply (cardLT_iff_mem_of_isCardinal hκ hCof).mpr
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal (cofinality μ) := hCof.1
  rcases IsOrdinal.mem_trichotomy κ (cofinality μ) with hLt | hEq | hGt
  · exact hLt
  · exact (hNo (hEq ▸ subset_refl κ)).elim
  · exact (hNo (hκ.1.transitive _ hGt)).elim

theorem HasChoice.cofinality_power_gt (hAC : HasChoice V) {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X) :
    κ <# cofinality (card (X ^ κ)) :=
  power_cardinal_cofinality_gt hκ hωκ hTwo (hAC.card_spec _).1 (hAC.card_spec _).2

theorem cofinality_power_gt_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {X κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hTwo : (2 : V) ≤# X) :
    κ <# cofinality (card (X ^ κ)) :=
  hasChoice_of_models_ac.cofinality_power_gt hκ hωκ hTwo

theorem cofinality_two_power_gt_of_choice [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖] {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    κ <# cofinality (card ((2 : V) ^ κ)) :=
  cofinality_power_gt_of_choice hκ hωκ (CardLE.refl _)

end PowerCofinality

/-! ### Strict-bound powers `X ^ <K` and small subsets `[X] ^ <K` -/

section PowerBelow

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The family `[X]^<K` of subsets of `X` of cardinality strictly below `K`. -/
noncomputable def subsetsBelowCardinality (X K : V) : V :=
  sep (℘ X) (fun A ↦ ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ) (by zdef)

instance subsetsBelowCardinality.definable : ℒₛₑₜ-function₂[V] subsetsBelowCardinality := by
  change ℒₛₑₜ-relation₃[V] (fun S X K ↦ S = subsetsBelowCardinality X K)
  have hEq : (fun S X K : V ↦ S = subsetsBelowCardinality X K) =
      (fun S X K ↦ ∀ A, A ∈ S ↔ A ⊆ X ∧ ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ) := by
    funext S X K; apply propext
    simp only [subsetsBelowCardinality, mem_ext_iff, mem_sep_iff, mem_power_iff]
  rw [hEq]; zdef

@[simp] lemma mem_subsetsBelowCardinality {A X K : V} :
    A ∈ subsetsBelowCardinality X K ↔ A ⊆ X ∧ ∃ μ ∈ K, IsCardinal μ ∧ A ≋ μ := by
  simp [subsetsBelowCardinality]

@[simp] lemma subsetsBelowCardinality_empty (X : V) : subsetsBelowCardinality X ∅ = ∅ := by
  ext A; simp

lemma subsetsOfCardinality_subset_below {X K μ : V} (hμ : IsCardinal μ) (hμK : μ ∈ K) :
    subsetsOfCardinality X μ ⊆ subsetsBelowCardinality X K := fun _ hA ↦
  let h := mem_subsetsOfCardinality.mp hA
  mem_subsetsBelowCardinality.mpr ⟨h.1, μ, hμK, hμ, h.2⟩

/-- Code each restriction of `f : A → X` along a cover `e` using chosen injections. -/
noncomputable def restrictionFamilyCode (X K I e c f : V) : V :=
  sep (I ×ˢ K) (fun p ↦ kpair.π₂ p =
    (c ‘ (injectionCandidates K (X ^ (e ‘ (kpair.π₁ p))))) ‘ (f ↾ (e ‘ (kpair.π₁ p)))) (by zdef)

instance restrictionFamilyCode.definable (X K I e c : V) :
    ℒₛₑₜ-function₁[V] (restrictionFamilyCode X K I e c) := by
  change ℒₛₑₜ-relation[V] (fun C f ↦ C = restrictionFamilyCode X K I e c f)
  have hEq : (fun C f : V ↦ C = restrictionFamilyCode X K I e c f) =
      (fun C f ↦ ∀ p, p ∈ C ↔ p ∈ I ×ˢ K ∧ kpair.π₂ p =
        (c ‘ (injectionCandidates K (X ^ (e ‘ (kpair.π₁ p))))) ‘
          (f ↾ (e ‘ (kpair.π₁ p)))) := by
    funext C f; apply propext; simp only [restrictionFamilyCode, mem_ext_iff, mem_sep_iff]
  rw [hEq]; zdef

@[simp] lemma kpair_mem_restrictionFamilyCode {X K I e c f i y : V} :
    ⟨i, y⟩ₖ ∈ restrictionFamilyCode X K I e c f ↔ i ∈ I ∧ y ∈ K ∧
      y = (c ‘ (injectionCandidates K (X ^ (e ‘ i)))) ‘ (f ↾ (e ‘ i)) := by
  simp [restrictionFamilyCode, and_assoc]

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def cardinalPowerSpectrum (X K : V) : V :=
  repl (fun μ ↦ card (X ^ μ)) (by zdef) (sep K (fun μ ↦ IsCardinal μ) (by zdef))

@[simp] lemma mem_cardinalPowerSpectrum {X K ν : V} :
    ν ∈ cardinalPowerSpectrum X K ↔ ∃ μ ∈ K, IsCardinal μ ∧ ν = card (X ^ μ) := by
  simp only [cardinalPowerSpectrum, repl_spec, mem_sep_iff]
  exact ⟨fun ⟨μ, ⟨h1, h2⟩, h3⟩ ↦ ⟨μ, h1, h2, h3⟩, fun ⟨μ, h1, h2, h3⟩ ↦ ⟨μ, ⟨h1, h2⟩, h3⟩⟩

instance cardinalPowerSpectrum.definable : ℒₛₑₜ-function₂[V] cardinalPowerSpectrum := by
  change ℒₛₑₜ-relation₃[V] (fun S X K ↦ S = cardinalPowerSpectrum X K)
  have hEq : (fun S X K : V ↦ S = cardinalPowerSpectrum X K) =
      (fun S X K ↦ ∀ ν, ν ∈ S ↔ ∃ μ ∈ K, IsCardinal μ ∧ ν = card (X ^ μ)) := by
    funext S X K; apply propext; simp only [mem_ext_iff, mem_cardinalPowerSpectrum]
  rw [hEq]; zdef

/-- The strict-exponent supremum `|X| ^ <K = sup_{μ < K} |X ^ μ|`. -/
noncomputable def cardinalPowerBelow (X K : V) : V := ⋃ˢ cardinalPowerSpectrum X K

instance cardinalPowerBelow.definable : ℒₛₑₜ-function₂[V] cardinalPowerBelow := by
  unfold cardinalPowerBelow; zdef

@[simp] lemma cardinalPowerBelow_empty (X : V) : cardinalPowerBelow X ∅ = ∅ := by
  ext x; simp [cardinalPowerBelow, mem_sUnion_iff]

lemma power_subset_cardinalPowerBelow {X K μ : V} (hμ : IsCardinal μ) (hμK : μ ∈ K) :
    card (X ^ μ) ⊆ cardinalPowerBelow X K :=
  subset_sUnion_of_mem (mem_cardinalPowerSpectrum.mpr ⟨μ, hμK, hμ, rfl⟩)

lemma cardinalPowerBelow_subset {X K B : V}
    (hBound : ∀ μ ∈ K, IsCardinal μ → card (X ^ μ) ⊆ B) : cardinalPowerBelow X K ⊆ B :=
  fun x hx ↦ by
    obtain ⟨ν, hν, hxν⟩ := mem_sUnion_iff.mp hx
    obtain ⟨μ, hμK, hμ, rfl⟩ := mem_cardinalPowerSpectrum.mp hν
    exact hBound μ hμK hμ x hxν

lemma HasChoice.cardinalPowerBelow_isCardinal (hAC : HasChoice V) (X K : V) :
    IsCardinal (cardinalPowerBelow X K) :=
  isCardinal_sUnion fun _ hν ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_cardinalPowerSpectrum.mp hν
    exact (hAC.card_spec _).1

theorem HasChoice.cardinalPowerBelow_hartogs (hAC : HasChoice V) {X μ : V}
    (hX : IsNonempty X) (hμ : IsCardinal μ) :
    cardinalPowerBelow X (hartogs μ) = card (X ^ μ) :=
  subset_antisymm
    (cardinalPowerBelow_subset fun _ hνH hν ↦ hAC.card_mono (function_cardLE_of_domain_subset hX
      ((cardLE_iff_subset_of_isCardinal hν hμ).mp (cardLE_of_mem_hartogs hνH))))
    (power_subset_cardinalPowerBelow hμ (self_mem_hartogs_of_isOrdinal hμ.1))

lemma HasChoice.cardinalPowerBelow_congr (hAC : HasChoice V) {X Y : V}
    (hXY : X ≋ Y) (K : V) : cardinalPowerBelow X K = cardinalPowerBelow Y K :=
  subset_antisymm
    (cardinalPowerBelow_subset fun μ hμK hμ ↦
      subset_trans (hAC.card_mono (hXY.le.function_base μ))
        (power_subset_cardinalPowerBelow hμ hμK))
    (cardinalPowerBelow_subset fun μ hμK hμ ↦
      subset_trans (hAC.card_mono (hXY.ge.function_base μ))
        (power_subset_cardinalPowerBelow hμ hμK))

lemma HasChoice.omega_subset_card_of_infinite (hAC : HasChoice V) {X : V} (hInf : ¬ IsFinite X) :
    (ω : V) ⊆ card X := by
  have hC := hAC.card_spec X
  have : IsOrdinal (card X) := hC.1.1
  rcases IsOrdinal.mem_trichotomy (card X) (ω : V) with hFin | hEq | hPos
  · exact (hInf ⟨card X, hFin, hC.2.symm⟩).elim
  · rw [hEq]
  · exact hC.1.1.transitive _ hPos

lemma mem_subsetsBelowCardinality_iff_of_isCardinal {A X K : V} (hK : IsCardinal K) :
    A ∈ subsetsBelowCardinality X K ↔ A ⊆ X ∧ A <# K := by
  rw [mem_subsetsBelowCardinality]
  constructor
  · rintro ⟨hAX, μ, hμK, hμ, hAμ⟩
    refine ⟨hAX, hAμ.le.trans (cardLE_of_subset (hK.1.transitive _ hμK)), fun hKA ↦ ?_⟩
    exact mem_irrefl μ ((cardLE_iff_subset_of_isCardinal hK hμ).mp (hKA.trans hAμ.le) μ hμK)
  · rintro ⟨hAX, hAK, hNo⟩
    have hC := card_spec (exists_isCardinal_cardEQ_of_cardLE hAK ⟨K, hK, CardEQ.refl K⟩)
    have hSub := (cardLE_iff_subset_of_isCardinal hC.1 hK).mp (hC.2.le.trans hAK)
    have : IsOrdinal (card A) := hC.1.1
    have : IsOrdinal K := hK.1
    have hMem : card A ∈ K := by
      rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
      · exact (hNo (hEq ▸ hC.2.le)).elim
      · exact hMem
    exact ⟨hAX, card A, hMem, hC.1, hC.2.symm⟩

lemma HasChoice.cardinalPowerBelow_subset_card_subsetsBelow (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hKX : K ≤# X) :
    cardinalPowerBelow X K ⊆ card (subsetsBelowCardinality X K) :=
  cardinalPowerBelow_subset fun _ hμK hμ ↦
    hAC.card_mono ((hAC.subsetsOfCardinality_cardEQ_function hInf
      ((cardLE_of_subset (hK.1.transitive _ hμK)).trans hKX)).ge.trans
      (cardLE_of_subset (subsetsOfCardinality_subset_below hμ hμK)))

lemma HasChoice.subsetsBelow_cardLE_cardinalPowerBelow (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    subsetsBelowCardinality X K ≤# cardinalPowerBelow X K := by
  let L : V := sep K (fun μ ↦ IsCardinal μ) (by zdef)
  have hFdef : ℒₛₑₜ-function₁[V] (subsetsOfCardinality X) := by zdef
  let R : V := repl (subsetsOfCardinality X) hFdef L
  have hUnion : ⋃ˢ R = subsetsBelowCardinality X K := by
    ext A
    simp only [R, mem_sUnion_iff, repl_spec, L, mem_sep_iff, mem_subsetsBelowCardinality]
    constructor
    · rintro ⟨B, ⟨μ, ⟨hμK, hμ⟩, rfl⟩, hA⟩
      have h := mem_subsetsOfCardinality.mp hA
      exact ⟨h.1, μ, hμK, hμ, h.2⟩
    · rintro ⟨hAX, μ, hμK, hμ, hAμ⟩
      exact ⟨subsetsOfCardinality X μ, ⟨μ, ⟨hμK, hμ⟩, rfl⟩,
        mem_subsetsOfCardinality.mpr ⟨hAX, hAμ⟩⟩
  have hRL : R ≤# L := by
    let f := graphOfDefinable L R (subsetsOfCardinality X) hFdef
    have hf : f ∈ R ^ L := graphOfDefinable_mem_function _
      (fun μ hμ ↦ (repl_spec hFdef).mpr ⟨μ, hμ, rfl⟩)
    refine hAC.cardLE_of_surjective hf (subset_antisymm (range_subset_of_mem_function hf) ?_)
    intro B hB
    obtain ⟨μ, hμ, rfl⟩ := (repl_spec hFdef).mp hB
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hμ, hB, rfl⟩)
  have hXS : X ≤# cardinalPowerBelow X K :=
    (base_cardLE_function_one X).trans ((hAC.card_spec _).2.ge.trans
      (cardLE_of_subset (power_subset_cardinalPowerBelow (isCardinal_of_mem_ω one_mem_ω) hOne)))
  have hS := hAC.cardinalPowerBelow_isCardinal X K
  have hωS : (ω : V) ⊆ cardinalPowerBelow X K := subset_trans
    (hAC.omega_subset_card_of_infinite hInf)
    ((cardLE_iff_subset_of_isCardinal (hAC.card_spec X).1 hS).mp ((hAC.card_spec X).2.le.trans hXS))
  rw [← hUnion]
  refine hAC.sUnion_cardLE_of_bound hS hωS
    ((hRL.trans (cardLE_of_subset (show L ⊆ K from sep_subset))).trans (hKX.trans hXS)) ?_
  intro A hA
  obtain ⟨μ, hμL, rfl⟩ := (repl_spec hFdef).mp hA
  obtain ⟨hμK, hμ⟩ := mem_sep_iff.mp hμL
  exact (hAC.subsetsOfCardinality_cardLE_function X μ).trans ((hAC.card_spec _).2.ge.trans
    (cardLE_of_subset (power_subset_cardinalPowerBelow hμ hμK)))

theorem HasChoice.card_subsetsBelowCardinality (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K := by
  rw [hAC.cardinalPowerBelow_congr (hAC.card_spec X).2 K]
  exact subset_antisymm
    ((cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1
      (hAC.cardinalPowerBelow_isCardinal X K)).mp
      ((hAC.card_spec _).2.le.trans (hAC.subsetsBelow_cardLE_cardinalPowerBelow hInf hOne hKX)))
    (hAC.cardinalPowerBelow_subset_card_subsetsBelow hInf hK hKX)

theorem HasChoice.subsetsBelowCardinality_cardEQ (hAC : HasChoice V) {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    subsetsBelowCardinality X K ≋ cardinalPowerBelow (card X) K := by
  rw [← hAC.card_subsetsBelowCardinality hInf hK hOne hKX]
  exact (hAC.card_spec _).2.symm

/-- A function is determined by its restrictions to a cover: `X ^ A ≤# K ^ I`. -/
theorem HasChoice.function_cardLE_power_of_cover (hAC : HasChoice V)
    {X A I e K : V}
    (hSub : ∀ i ∈ I, e ‘ i ⊆ A)
    (hCover : ∀ a ∈ A, ∃ i ∈ I, a ∈ e ‘ i)
    (hBound : ∀ i ∈ I, X ^ (e ‘ i) ≤# K) : X ^ A ≤# K ^ I := by
  have hFdef : ℒₛₑₜ-function₁[V] (fun i ↦ X ^ (e ‘ i)) := by zdef
  let H := repl (fun i ↦ X ^ (e ‘ i)) hFdef I
  obtain ⟨c, hc⟩ := hAC.exists_uniform_injections (H := H) (K := K) fun Y hY ↦ by
    obtain ⟨i, hi, rfl⟩ := (repl_spec hFdef).mp hY
    exact hBound i hi
  have he : ∀ i ∈ I, c ‘ (injectionCandidates K (X ^ (e ‘ i))) ∈ K ^ (X ^ (e ‘ i)) ∧
      Injective (c ‘ (injectionCandidates K (X ^ (e ‘ i)))) :=
    fun i hi ↦ hc _ ((repl_spec hFdef).mpr ⟨i, hi, rfl⟩)
  have hCode : ∀ f ∈ X ^ A, restrictionFamilyCode X K I e c f ∈ K ^ I := fun f hf ↦
    mem_function.intro sep_subset fun i hi ↦
      ⟨_, kpair_mem_restrictionFamilyCode.mpr ⟨hi, range_subset_of_mem_function (he i hi).1 _
        (value_mem_range (he i hi).1 (restrict_mem_function_of_subset hf (hSub i hi))), rfl⟩,
       fun _ hy ↦ (kpair_mem_restrictionFamilyCode.mp hy).2.2⟩
  let C := graphOfDefinable (X ^ A) (K ^ I)
    (restrictionFamilyCode X K I e c) (restrictionFamilyCode.definable X K I e c)
  refine ⟨C, graphOfDefinable_mem_function _ hCode, fun f g p hfp hgp ↦ ?_⟩
  obtain ⟨hf, _, hEqf⟩ := kpair_mem_graphOfDefinable_iff.mp hfp
  obtain ⟨hg, _, hEqg⟩ := kpair_mem_graphOfDefinable_iff.mp hgp
  have hEq := hEqf.symm.trans hEqg
  apply function_ext hf hg
  intro a ha x _ hax
  obtain ⟨i, hi, hai⟩ := hCover a ha
  have hrf := restrict_mem_function_of_subset hf (hSub i hi)
  have hrg := restrict_mem_function_of_subset hg (hSub i hi)
  obtain ⟨y, _, hiy⟩ := exists_of_mem_function (hCode f hf) i hi
  have hvf := (kpair_mem_restrictionFamilyCode.mp hiy).2.2
  have hvg := (kpair_mem_restrictionFamilyCode.mp (hEq ▸ hiy)).2.2
  obtain ⟨z₁, _, hz₁⟩ := exists_of_mem_function (he i hi).1 _ hrf
  obtain ⟨z₂, _, hz₂⟩ := exists_of_mem_function (he i hi).1 _ hrg
  rw [value_eq_of_kpair_mem (he i hi).1 hz₁] at hvf
  rw [value_eq_of_kpair_mem (he i hi).1 hz₂] at hvg
  have hResEq := (he i hi).2 _ _ _ (hvf.symm ▸ hz₁) (hvg.symm ▸ hz₂)
  exact (kpair_mem_restrict_iff.mp (hResEq ▸ kpair_mem_restrict_iff.mpr ⟨hax, hai⟩)).1

lemma HasChoice.power_initialSegment_cardLE_powerBelow (hAC : HasChoice V)
    {X κ α : V} (hκ : IsCardinal κ) (hα : α ∈ κ) :
    X ^ α ≤# cardinalPowerBelow X κ := by
  have ho := hκ.1.of_mem hα
  exact ((card_cardEQ_of_isOrdinal ho).symm.function_domain X).le.trans
    ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
      (power_subset_cardinalPowerBelow (card_isCardinal_of_isOrdinal ho)
        (card_mem_of_mem_of_isCardinal hκ ho hα))))

theorem HasChoice.power_cardLE_powerBelow_cofinality (hAC : HasChoice V)
    {X κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    X ^ κ ≤# (cardinalPowerBelow X κ) ^ cofinality κ := by
  obtain ⟨e, he⟩ := cofinality_hasFunction
    (hasCofinalFunction_of_isLimitOrdinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))
  have hm : ∀ i ∈ cofinality κ, e ‘ i ∈ κ :=
    fun i hi ↦ range_subset_of_mem_function he.1.1 _ (value_mem_range he.1.1 hi)
  refine hAC.function_cardLE_power_of_cover (e := e)
    (fun i hi ↦ hκ.1.transitive _ (hm i hi)) (fun a ha ↦ ?_)
    (fun i hi ↦ hAC.power_initialSegment_cardLE_powerBelow hκ (hm i hi))
  obtain ⟨B, hB, haB⟩ := mem_sUnion_iff.mp (he.2.2.symm ▸ ha)
  obtain ⟨i, hiB⟩ := mem_range_iff.mp hB
  exact ⟨i, (mem_of_mem_functions he.1.1 hiB).1, (value_eq_of_kpair_mem he.1.1 hiB).symm ▸ haB⟩

theorem HasChoice.power_cardEQ_powerBelow_cofinality (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    X ^ κ ≋ (cardinalPowerBelow X κ) ^ cofinality κ := by
  refine ⟨hAC.power_cardLE_powerBelow_cofinality hκ hωκ, ?_⟩
  have hBelow : cardinalPowerBelow X κ ≤# X ^ κ :=
    (cardLE_of_subset (cardinalPowerBelow_subset fun μ hμ _ ↦
      hAC.card_mono (function_cardLE_of_domain_subset hX (hκ.1.transitive _ hμ)))).trans
      (hAC.card_spec _).2.le
  obtain ⟨x, hx⟩ := hX
  have hNe : IsNonempty (X ^ κ) :=
    ⟨graphOfDefinable κ X (fun _ ↦ x) (by zdef),
      graphOfDefinable_mem_function _ (fun _ _ ↦ hx)⟩
  exact (hBelow.function_base (cofinality κ)).trans
    ((function_cardLE_of_domain_subset hNe
      (cofinality_subset (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))).trans
      (iterated_power_cardLE_self hκ hωκ X))

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem cardinalPowerBelow_hartogs_of_choice {X μ : V} (hX : IsNonempty X) (hμ : IsCardinal μ) :
    cardinalPowerBelow X (hartogs μ) = card (X ^ μ) :=
  hasChoice_of_models_ac.cardinalPowerBelow_hartogs hX hμ

theorem card_subsetsBelowCardinality_of_choice {X K : V}
    (hInf : ¬ IsFinite X) (hK : IsCardinal K) (hOne : (1 : V) ∈ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K :=
  hasChoice_of_models_ac.card_subsetsBelowCardinality hInf hK hOne hKX

theorem card_subsetsBelowCardinality_of_infinite_bound {X K : V}
    (hK : IsCardinal K) (hωK : (ω : V) ⊆ K) (hKX : K ≤# X) :
    card (subsetsBelowCardinality X K) = cardinalPowerBelow (card X) K :=
  card_subsetsBelowCardinality_of_choice
    (fun hFin ↦ hFin.not_cardLE_of_omega_subset hωK hKX) hK (hωK _ one_mem_ω) hKX

theorem two_power_cardEQ_powerBelow_cofinality_of_choice {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    (2 : V) ^ κ ≋ (cardinalPowerBelow (2 : V) κ) ^ cofinality κ :=
  hasChoice_of_models_ac.power_cardEQ_powerBelow_cofinality ⟨0, by simp⟩ hκ hωκ

theorem card_two_power_eq_powerBelow_cofinality_of_choice {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ κ) = card ((cardinalPowerBelow (2 : V) κ) ^ cofinality κ) :=
  hasChoice_of_models_ac.card_eq_of_cardEQ (two_power_cardEQ_powerBelow_cofinality_of_choice hκ hωκ)

end ZFC

end ZF

end PowerBelow

/-! ### Regular, successor, and limit cardinal powers -/

section RegularAndLimitPowers

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- The family `α ↦ α ^ μ` for `α ∈ κ`. -/
noncomputable def smallerBasePowerFamily (κ μ : V) : V :=
  sep (κ ×ˢ ℘ (κ ^ μ)) (fun p ↦ kpair.π₂ p = (kpair.π₁ p) ^ μ) (by zdef)

instance smallerBasePowerFamily.definable : ℒₛₑₜ-function₂[V] smallerBasePowerFamily := by
  change ℒₛₑₜ-relation₃[V] (fun F κ μ ↦ F = smallerBasePowerFamily κ μ)
  have he : (fun F κ μ : V ↦ F = smallerBasePowerFamily κ μ) =
      (fun F κ μ : V ↦ ∀ p : V, p ∈ F ↔ p ∈ (κ ×ˢ ℘ (κ ^ μ)) ∧
        kpair.π₂ p = (kpair.π₁ p) ^ μ) := by
    funext F κ μ; apply propext; simp only [smallerBasePowerFamily, mem_ext_iff, mem_sep_iff]
  rw [he]; zdef

lemma smallerBasePowerFamily_mem {κ μ : V} (hκ : IsOrdinal κ) :
    smallerBasePowerFamily κ μ ∈ (℘ (κ ^ μ)) ^ κ :=
  mem_function.intro sep_subset fun α hα ↦
    ⟨α ^ μ, mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨hα, mem_power_iff.mpr
      (function_subset_function_of_subset (hκ.transitive _ hα) μ)⟩, by simp⟩,
     fun _ hY ↦ by simpa using (mem_sep_iff.mp hY).2⟩

lemma smallerBasePowerFamily_value {κ μ α : V} (hκ : IsOrdinal κ) (hα : α ∈ κ) :
    (smallerBasePowerFamily κ μ) ‘ α = α ^ μ := by
  apply value_eq_of_kpair_mem (smallerBasePowerFamily_mem hκ)
  have hp : α ^ μ ∈ ℘ (κ ^ μ) :=
    mem_power_iff.mpr (function_subset_function_of_subset (hκ.transitive _ hα) μ)
  simp [smallerBasePowerFamily, hα, hp]

section ZF

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma function_mem_smaller_base_of_lt_cofinality {κ μ f : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hf : f ∈ κ ^ μ) :
    ∃ α ∈ κ, f ∈ α ^ μ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hNo := not_isCofinal_range_of_mem_cofinality hLim hμ hf
  let α : V := ⋃ˢ range f
  have hαOrd : IsOrdinal α := IsOrdinal.sUnion fun x hx ↦
    hκ.1.of_mem (range_subset_of_mem_function hf x hx)
  have hSub : α ⊆ κ := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hκ.1.transitive y (range_subset_of_mem_function hf y hy) x hxy
  have hακ : α ∈ κ := by
    have : IsOrdinal α := hαOrd
    have : IsOrdinal κ := hκ.1
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exact (hNo ⟨range_subset_of_mem_function hf, hEq⟩).elim
    · exact hMem
  refine ⟨succ α, hLim.succ_mem hακ,
    mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function hf) fun y hy ↦ ?_⟩
  have : IsOrdinal y := hκ.1.of_mem (range_subset_of_mem_function hf y hy)
  have : IsOrdinal α := hαOrd
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp (subset_sUnion_of_mem hy))

theorem power_eq_union_smaller_bases_of_lt_cofinality {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) :
    κ ^ μ = ⋃ˢ range (smallerBasePowerFamily κ μ) := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  ext f
  constructor
  · intro hfκ
    obtain ⟨α, hα, hfa⟩ := function_mem_smaller_base_of_lt_cofinality hκ hωκ hμ hfκ
    have hR := value_mem_range hf hα
    rw [smallerBasePowerFamily_value hκ.1 hα] at hR
    exact mem_sUnion_iff.mpr ⟨α ^ μ, hR, hfa⟩
  · intro hfU
    obtain ⟨A, hA, hfA⟩ := mem_sUnion_iff.mp hfU
    exact (mem_power_iff.mp (range_subset_of_mem_function hf A hA)) f hfA

theorem power_eq_union_smaller_bases_of_regular {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) (hμ : μ ∈ κ) :
    κ ^ μ = ⋃ˢ range (smallerBasePowerFamily κ μ) :=
  power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ (hReg.symm ▸ hμ)

lemma HasChoice.union_range_cardLE_disjointUnion (hAC : HasChoice V) {F I : V}
    (hF : IsFunction F) (hDom : domain F = I) :
    ⋃ˢ range F ≤# indexedDisjointUnion F I := by
  let p := graphOfDefinable (indexedDisjointUnion F I) (⋃ˢ range F) kpair.π₂ (by zdef)
  have hp : p ∈ (⋃ˢ range F) ^ indexedDisjointUnion F I := graphOfDefinable_mem_function _
    fun q hq ↦ by
      obtain ⟨_, _, x, hx, rfl⟩ := mem_prod_iff.mp (indexedDisjointUnion_subset_prod F I q hq)
      rw [kpair.π₂_kpair]; exact hx
  refine hAC.cardLE_of_surjective hp (subset_antisymm (range_subset_of_mem_function hp) ?_)
  intro x hx
  obtain ⟨A, hA, hxA⟩ := mem_sUnion_iff.mp hx
  obtain ⟨i, hiA⟩ := mem_range_iff.mp hA
  have hi : i ∈ I := hDom ▸ mem_domain_of_kpair_mem hiA
  have hix : ⟨i, x⟩ₖ ∈ indexedDisjointUnion F I := (mem_indexedDisjointUnion hF hDom).mpr
    ⟨hi, (value_eq_of_kpair_mem (family_mem_function hF hDom) hiA).symm ▸ hxA⟩
  exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hix, hx, by simp⟩)

lemma HasChoice.prod_cardLE_power_of_bounds (hAC : HasChoice V) {κ μ A B : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsOrdinal μ) (hPos : μ ≠ 0)
    (hA : A ≤# κ ^ μ) (hB : B ≤# κ ^ μ) : A ×ˢ B ≤# κ ^ μ := by
  have hP := hAC.card_spec (κ ^ μ)
  have hBase := base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ hPos
  have hωP := subset_trans hωκ
    ((cardLE_iff_subset_of_isCardinal hκ hP.1).mp (hBase.trans hP.2.ge))
  exact ((hA.trans hP.2.ge).prod (hB.trans hP.2.ge)).trans
    ((prod_cardEQ_self_of_isCardinal_of_ω_subset hP.1 hωP).le.trans hP.2.le)

theorem HasChoice.power_cardEQ_sum_smaller_bases (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hPos : μ ≠ 0) :
    κ ^ μ ≋ indexedDisjointUnion (smallerBasePowerFamily κ μ) κ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  have hUnion := power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ hμ
  have hμord := (cofinality_isCardinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)).1.of_mem hμ
  constructor
  · rw [hUnion]
    exact hAC.union_range_cardLE_disjointUnion (IsFunction.of_mem hf) (domain_eq_of_mem_function hf)
  · have hSub := indexedDisjointUnion_subset_prod (smallerBasePowerFamily κ μ) κ
    change indexedDisjointUnion (smallerBasePowerFamily κ μ) κ ⊆
      κ ×ˢ (⋃ˢ range (smallerBasePowerFamily κ μ)) at hSub
    rw [← hUnion] at hSub
    exact (cardLE_of_subset hSub).trans (hAC.prod_cardLE_power_of_bounds hκ hωκ hμord hPos
      (base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμord hPos) (CardLE.refl _))

theorem HasChoice.card_power_eq_sum_smaller_bases (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ cofinality κ) (hPos : μ ≠ 0) :
    card (κ ^ μ) = indexedCardinalSum (smallerBasePowerFamily κ μ) κ :=
  hAC.card_eq_of_cardEQ (hAC.power_cardEQ_sum_smaller_bases hκ hωκ hμ hPos)

/-- **Hausdorff's formula**: `(κ⁺)^μ ≋ κ^μ × κ⁺` for infinite `κ` and `0 < μ < κ⁺`. -/
theorem HasChoice.hartogs_power_cardEQ_prod (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    (hartogs κ) ^ μ ≋ ((κ ^ μ) ×ˢ hartogs κ) := by
  have hHc : IsCardinal (hartogs κ) := hartogs_isCardinal κ
  have hκH : κ ∈ hartogs κ := self_mem_hartogs_of_isOrdinal hκ.1
  have hωH := subset_trans hωκ (hHc.1.transitive _ hκH)
  have hReg := hAC.hartogs_isRegular hκ hωκ
  have hUnion := power_eq_union_smaller_bases_of_regular hHc hωH hReg hμ
  have hf := smallerBasePowerFamily_mem (μ := μ) hHc.1
  constructor
  · rw [hUnion]
    refine (hAC.sUnion_cardLE_prod (K := κ ^ μ) fun A hA ↦ ?_).trans
      (((hAC.range_cardLE hf).prod (CardLE.refl _)).trans (prod_cardEQ_comm _ _).le)
    obtain ⟨α, hαA⟩ := mem_range_iff.mp hA
    have hα := (mem_of_mem_functions hf hαA).1
    have hv := value_eq_of_kpair_mem hf hαA
    rw [smallerBasePowerFamily_value hHc.1 hα] at hv
    rw [← hv]
    exact (cardLE_of_mem_hartogs hα).function_base μ
  · exact hAC.prod_cardLE_power_of_bounds hHc hωH (hHc.1.of_mem hμ) hPos
      ((cardLE_of_subset (hHc.1.transitive _ hκH)).function_base μ)
      (base_cardLE_power_of_positive_ordinal ⟨0, hωH _ zero_mem_ω⟩ (hHc.1.of_mem hμ) hPos)

theorem HasChoice.card_hartogs_power_eq_cardMul (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    card ((hartogs κ) ^ μ) = cardMul (card (κ ^ μ)) (hartogs κ) := by
  have h := hAC.hartogs_power_cardEQ_prod hκ hωκ hμ hPos
  have hP := hAC.card_spec (κ ^ μ)
  have : IsOrdinal (card (κ ^ μ)) := hP.1.1
  have : IsOrdinal (hartogs κ) := hartogs_isOrdinal κ
  have hM := cardMul_spec_of_isOrdinal (α := card (κ ^ μ)) (β := hartogs κ)
  exact (hAC.card_spec _).1.eq_of_cardEQ hM.1 ((hAC.card_spec _).2.trans (h.trans
    ⟨(hP.2.ge.prod (CardLE.refl _)).trans hM.2.ge,
      hM.2.le.trans (hP.2.le.prod (CardLE.refl _))⟩))

/-- Spectrum of powers `card (ν ^ μ)` for cardinals `ν ∈ κ`. -/
noncomputable def cardinalBasePowerSpectrum (κ μ : V) : V :=
  repl (fun ν ↦ card (ν ^ μ)) (by zdef) (sep κ (fun ν ↦ IsCardinal ν) (by zdef))

@[simp] lemma mem_cardinalBasePowerSpectrum {κ μ τ : V} :
    τ ∈ cardinalBasePowerSpectrum κ μ ↔ ∃ ν ∈ κ, IsCardinal ν ∧ τ = card (ν ^ μ) := by
  simp only [cardinalBasePowerSpectrum, repl_spec, mem_sep_iff]
  exact ⟨fun ⟨ν, ⟨h1, h2⟩, h3⟩ ↦ ⟨ν, h1, h2, h3⟩, fun ⟨ν, h1, h2, h3⟩ ↦ ⟨ν, ⟨h1, h2⟩, h3⟩⟩

instance cardinalBasePowerSpectrum.definable : ℒₛₑₜ-function₂[V] cardinalBasePowerSpectrum := by
  change ℒₛₑₜ-relation₃[V] (fun S κ μ ↦ S = cardinalBasePowerSpectrum κ μ)
  have he : (fun S κ μ : V ↦ S = cardinalBasePowerSpectrum κ μ) =
      (fun S κ μ : V ↦ ∀ τ : V, τ ∈ S ↔ ∃ ν ∈ κ, IsCardinal ν ∧ τ = card (ν ^ μ)) := by
    funext S κ μ; apply propext; simp only [mem_ext_iff, mem_cardinalBasePowerSpectrum]
  rw [he]; zdef

/-- Strict-base power supremum `sup_{ν < κ} |ν ^ μ|`. -/
noncomputable def cardinalBasePowerSup (κ μ : V) : V := ⋃ˢ cardinalBasePowerSpectrum κ μ

instance cardinalBasePowerSup.definable : ℒₛₑₜ-function₂[V] cardinalBasePowerSup := by
  unfold cardinalBasePowerSup; zdef

lemma power_subset_cardinalBasePowerSup {κ μ ν : V} (hν : IsCardinal ν) (hνκ : ν ∈ κ) :
    card (ν ^ μ) ⊆ cardinalBasePowerSup κ μ :=
  subset_sUnion_of_mem (mem_cardinalBasePowerSpectrum.mpr ⟨ν, hνκ, hν, rfl⟩)

lemma HasChoice.cardinalBasePowerSup_isCardinal (hAC : HasChoice V) (κ μ : V) :
    IsCardinal (cardinalBasePowerSup κ μ) :=
  isCardinal_sUnion fun _ hτ ↦ by
    obtain ⟨_, _, _, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
    exact (hAC.card_spec _).1

lemma HasChoice.cardinalBasePowerSup_subset_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsOrdinal κ) : cardinalBasePowerSup κ μ ⊆ card (κ ^ μ) := fun x hx ↦ by
  obtain ⟨τ, hτ, hxτ⟩ := mem_sUnion_iff.mp hx
  obtain ⟨ν, hνκ, _, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
  exact hAC.card_mono ((cardLE_of_subset (hκ.transitive _ hνκ)).function_base μ) x hxτ

lemma hartogs_mono_of_cardLE {A B : V} (hAB : A ≤# B) : hartogs A ⊆ hartogs B :=
  hartogs_least A (hartogs B) (hartogs_isOrdinal B) fun h ↦ hartogs_not_cardLE B (h.trans hAB)

lemma IsLimitCardinal.hartogs_mem {κ α : V} (hκ : IsLimitCardinal κ) (hα : α ∈ κ) :
    hartogs α ∈ κ := by
  have hNo : ¬ κ ≤# α := fun h ↦ hκ.1.2 α hα ⟨cardLE_of_subset (hκ.1.1.transitive _ hα), h⟩
  have hs := hartogs_least α κ hκ.1.1 hNo
  have : IsOrdinal κ := hκ.1.1
  have : IsOrdinal (hartogs α) := hartogs_isOrdinal α
  rcases IsOrdinal.subset_iff.mp hs with he | hm
  · exact (hκ.2.2 ⟨α, he.symm⟩).elim
  · exact hm

theorem IsLimitCardinal.exists_cofinal_cardinal_family {κ : V} (hκ : IsLimitCardinal κ) :
    ∃ F : V, IsCardinalFamilyOn F (cofinality κ) ∧
      IsNondecreasingFamilyOn F (cofinality κ) ∧
      (∀ i ∈ cofinality κ, F ‘ i ∈ κ) ∧
      (∀ i ∈ cofinality κ, IsNonempty (F ‘ i)) ∧ indexedCardinalSup F = κ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have : IsOrdinal (cofinality κ) := (cofinality_isCardinal hLim).1
  obtain ⟨e, he⟩ := cofinality_hasFunction (hasCofinalFunction_of_isLimitOrdinal hLim)
  have hv : ∀ i ∈ cofinality κ, e ‘ i ∈ κ :=
    fun i hi ↦ range_subset_of_mem_function he.1.1 _ (value_mem_range he.1.1 hi)
  have hMap : ∀ i ∈ cofinality κ, hartogs (e ‘ i) ∈ κ := fun i hi ↦ hκ.hartogs_mem (hv i hi)
  let F := graphOfDefinable (cofinality κ) κ (fun i ↦ hartogs (e ‘ i)) (by zdef)
  have hF : F ∈ κ ^ cofinality κ := graphOfDefinable_mem_function _ hMap
  have hVal : ∀ i ∈ cofinality κ, F ‘ i = hartogs (e ‘ i) :=
    fun i hi ↦ value_graphOfDefinable _ hMap hi
  have hFam : IsCardinalFamilyOn F (cofinality κ) :=
    ⟨IsFunction.of_mem hF, domain_eq_of_mem_function hF, fun i hi ↦ by
      rw [hVal i hi]; exact hartogs_isCardinal _⟩
  have hBound : ∀ i ∈ cofinality κ, F ‘ i ∈ κ := fun i hi ↦ by
    rw [hVal i hi]; exact hκ.hartogs_mem (hv i hi)
  refine ⟨F, hFam, fun i hi j hj hij ↦ ?_, hBound, fun i hi ↦ ?_, subset_antisymm
    (hFam.sup_subset fun i hi ↦ hκ.1.1.transitive _ (hBound i hi)) fun x hx ↦ ?_⟩
  · rw [hVal i hi, hVal j hj]
    have : IsOrdinal i := IsOrdinal.of_mem hi
    have : IsOrdinal j := IsOrdinal.of_mem hj
    have hSub : e ‘ i ⊆ e ‘ j := by
      rcases IsOrdinal.subset_iff.mp hij with rfl | hm
      · exact subset_refl _
      · exact (hκ.1.1.of_mem (hv j hj)).transitive _ (he.1.2 i hi j hj hm)
    exact hartogs_mono_of_cardLE (cardLE_of_subset hSub)
  · rw [hVal i hi]; exact ⟨e ‘ i, self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem (hv i hi))⟩
  · obtain ⟨α, hα, hxα⟩ := mem_sUnion_iff.mp (he.2.2.symm ▸ hx)
    obtain ⟨i, hiα⟩ := mem_range_iff.mp hα
    have hi := (mem_of_mem_functions he.1.1 hiα).1
    have hαeq := value_eq_of_kpair_mem he.1.1 hiα
    refine hFam.value_subset_sup hi x ?_
    rw [hVal i hi]
    exact (hartogs_isOrdinal _).transitive _
      (self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem (hv i hi))) x (hαeq.symm ▸ hxα)

lemma IsLimitCardinal.cofinal_family_sum_eq {κ F : V} (hκ : IsLimitCardinal κ)
    (hF : IsCardinalFamilyOn F (cofinality κ))
    (hNe : ∀ i ∈ cofinality κ, IsNonempty (F ‘ i)) (hSup : indexedCardinalSup F = κ) :
    indexedCardinalSum F (cofinality κ) = κ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hC := cofinality_isCardinal hLim
  have hCLim := cofinality_isLimitOrdinal hLim
  have : IsOrdinal (cofinality κ) := hC.1
  have : IsOrdinal κ := hκ.1.1
  rw [hF.sum_eq_cardMul_sup hC (omega_subset_of_isLimitOrdinal hCLim) hNe, hSup, cardMul_comm]
  exact cardMul_eq_self_of_isCardinal_of_ω_subset hκ.1 hκ.2.1 hC.1 hCLim.2.1
    (cofinality_subset hLim)

/-- For a limit cardinal `κ` and `cf κ ≤ μ`, `κ^μ ≋ (sup_{ν < κ} ν^μ)^(cf κ)`. -/
theorem HasChoice.limit_power_cardEQ_basePowerSup (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    κ ^ μ ≋ (cardinalBasePowerSup κ μ) ^ cofinality κ := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1
  have hC := cofinality_isCardinal hLim
  have hCLim := cofinality_isLimitOrdinal hLim
  have hωC := omega_subset_of_isLimitOrdinal hCLim
  obtain ⟨F, hF, hMono, hBound, hNe, hSup⟩ := hκ.exists_cofinal_cardinal_family
  have hProd : indexedProduct F (cofinality κ) ≋ κ ^ cofinality κ := by
    simpa [hSup] using hF.product_cardEQ_power hMono hC hωC hNe
  have hBaseProd : κ ≤# indexedProduct F (cofinality κ) :=
    (base_cardLE_power_of_positive_ordinal ⟨0, hκ.2.1 _ zero_mem_ω⟩ hC.1
      (by rw [zero_def]; exact hCLim.2.1)).trans hProd.ge
  constructor
  · exact (hBaseProd.function_base μ).trans (hAC.indexedProduct_power_cardLE fun i hi ↦
      (hAC.card_spec _).2.ge.trans (cardLE_of_subset
        (power_subset_cardinalBasePowerSup (hF.2.2 i hi) (hBound i hi))))
  · have hS : cardinalBasePowerSup κ μ ≤# κ ^ μ :=
      (cardLE_of_subset (hAC.cardinalBasePowerSup_subset_power hκ.1.1)).trans (hAC.card_spec _).2.le
    have hPne : IsNonempty (κ ^ μ) :=
      ⟨graphOfDefinable μ κ (fun _ ↦ (0 : V)) (by zdef),
        graphOfDefinable_mem_function _ (fun _ _ ↦ hκ.2.1 _ zero_mem_ω)⟩
    exact (hS.function_base (cofinality κ)).trans
      ((function_cardLE_of_domain_subset hPne hCμ).trans
        (iterated_power_cardLE_self hμ (subset_trans hωC hCμ) κ))

theorem HasChoice.card_limit_power_eq_basePowerSup_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    card (κ ^ μ) = card ((cardinalBasePowerSup κ μ) ^ cofinality κ) :=
  hAC.card_eq_of_cardEQ (hAC.limit_power_cardEQ_basePowerSup hκ hμ hCμ)

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem card_power_eq_sum_smaller_bases_of_regular {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ)
    (hμ : μ ∈ κ) (hPos : μ ≠ 0) :
    card (κ ^ μ) = indexedCardinalSum (smallerBasePowerFamily κ μ) κ :=
  hasChoice_of_models_ac.card_power_eq_sum_smaller_bases hκ hωκ (hReg.symm ▸ hμ) hPos

theorem hartogs_power_cardEQ_prod_of_choice {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    (hartogs κ) ^ μ ≋ ((κ ^ μ) ×ˢ hartogs κ) :=
  hasChoice_of_models_ac.hartogs_power_cardEQ_prod hκ hωκ hμ hPos

theorem card_hartogs_power_eq_cardMul_of_choice {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : μ ∈ hartogs κ) (hPos : μ ≠ 0) :
    card ((hartogs κ) ^ μ) = cardMul (card (κ ^ μ)) (hartogs κ) :=
  hasChoice_of_models_ac.card_hartogs_power_eq_cardMul hκ hωκ hμ hPos

theorem limit_power_cardEQ_basePowerSup {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    κ ^ μ ≋ (cardinalBasePowerSup κ μ) ^ cofinality κ :=
  hasChoice_of_models_ac.limit_power_cardEQ_basePowerSup hκ hμ hCμ

theorem card_limit_power_eq_basePowerSup_power {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hCμ : cofinality κ ⊆ μ) :
    card (κ ^ μ) = card ((cardinalBasePowerSup κ μ) ^ cofinality κ) :=
  hasChoice_of_models_ac.card_limit_power_eq_basePowerSup_power hκ hμ hCμ

end ZFC

end ZF

end RegularAndLimitPowers

/-! ### Singular power plateaus and the gimel function -/

section Gimel

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

lemma HasChoice.cardinalPowerBelow_eq_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X) (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    cardinalPowerBelow X κ = τ := by
  have hStart := hStable θ hθκ hθ (subset_refl θ)
  refine subset_antisymm (cardinalPowerBelow_subset fun μ hμκ hμ ↦ ?_)
    (hStart ▸ power_subset_cardinalPowerBelow hθ hθκ)
  have : IsOrdinal μ := hμ.1
  have : IsOrdinal θ := hθ.1
  rcases IsOrdinal.subset_or_supset μ θ with hμθ | hθμ
  · rw [← hStart]; exact hAC.card_mono (function_cardLE_of_domain_subset hX hμθ)
  · rw [hStable μ hμκ hμ hθμ]

lemma exists_cardinal_stage_above_cofinality {κ θ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ) :
    ∃ ν ∈ κ, IsCardinal ν ∧ θ ⊆ ν ∧ cofinality κ ⊆ ν ∧ (ω : V) ⊆ ν := by
  have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
  have hC := cofinality_isCardinal hLim
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal hLim)
  have : IsOrdinal θ := hθ.1
  have : IsOrdinal (cofinality κ) := hC.1
  rcases IsOrdinal.subset_or_supset θ (cofinality κ) with hθC | hCθ
  · exact ⟨cofinality κ, hSing, hC, hθC, subset_refl _, hωC⟩
  · exact ⟨θ, hθκ, hθ, subset_refl _, hCθ, subset_trans hωC hCθ⟩

theorem HasChoice.power_cardEQ_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    X ^ κ ≋ τ := by
  have hBelow := hAC.cardinalPowerBelow_eq_of_eventually_constant hX hθ hθκ hStable
  obtain ⟨ν, hνκ, hν, hθν, hCν, hων⟩ :=
    exists_cardinal_stage_above_cofinality hκ hωκ hSing hθ hθκ
  have hRep : τ ≋ X ^ ν := by rw [← hStable ν hνκ hν hθν]; exact (hAC.card_spec _).2
  obtain ⟨x, hx⟩ := hX
  have hNe : IsNonempty (X ^ ν) :=
    ⟨graphOfDefinable ν X (fun _ ↦ x) (by zdef), graphOfDefinable_mem_function _ (fun _ _ ↦ hx)⟩
  have hAbsorb : τ ^ cofinality κ ≤# τ :=
    (hRep.le.function_base (cofinality κ)).trans
      ((function_cardLE_of_domain_subset hNe hCν).trans
        ((iterated_power_cardLE_self hν hων X).trans hRep.ge))
  refine ⟨?_, hRep.le.trans (function_cardLE_of_domain_subset ⟨x, hx⟩ (hκ.1.transitive _ hνκ))⟩
  have hUpper := hAC.power_cardLE_powerBelow_cofinality (X := X) hκ hωκ
  rw [hBelow] at hUpper
  exact hUpper.trans hAbsorb

theorem HasChoice.card_power_eq_of_eventually_constant (hAC : HasChoice V)
    {X κ θ τ : V} (hX : IsNonempty X)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = τ) :
    card (X ^ κ) = τ := by
  have h := hAC.power_cardEQ_of_eventually_constant hX hκ hωκ hSing hθ hθκ hStable
  have hτ : IsCardinal τ := by
    rw [← hStable θ hθκ hθ (subset_refl θ)]; exact (hAC.card_spec _).1
  exact (hAC.card_spec _).1.eq_of_cardEQ hτ ((hAC.card_spec _).2.trans h)

/-- The gimel function `gimel κ = |κ ^ cf κ|`. -/
noncomputable def gimel (κ : V) : V := card (κ ^ cofinality κ)

instance gimel.definable : ℒₛₑₜ-function₁[V] gimel := by unfold gimel; zdef

lemma HasChoice.gimel_spec (hAC : HasChoice V) (κ : V) :
    IsCardinal (gimel κ) ∧ gimel κ ≋ κ ^ cofinality κ := hAC.card_spec _

/-- Eventual constancy of `μ ↦ |X ^ μ|` on cardinals below `κ`. -/
def HasPowerPlateauBelow (X κ : V) : Prop :=
  ∃ θ ∈ κ, IsCardinal θ ∧ ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card (X ^ μ) = card (X ^ θ)

instance HasPowerPlateauBelow.definable : ℒₛₑₜ-relation[V] HasPowerPlateauBelow := by
  unfold HasPowerPlateauBelow; zdef

lemma HasChoice.power_mem_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ μ : V} (hX : IsNonempty X) (hμ : IsCardinal μ) (hμκ : μ ∈ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) : card (X ^ μ) ∈ cardinalPowerBelow X κ := by
  have hSub := power_subset_cardinalPowerBelow (X := X) hμ hμκ
  have : IsOrdinal (card (X ^ μ)) := (hAC.card_spec _).1.1
  have : IsOrdinal (cardinalPowerBelow X κ) := (hAC.cardinalPowerBelow_isCardinal X κ).1
  rcases IsOrdinal.subset_iff.mp hSub with he | hm
  · exact (hNo ⟨μ, hμκ, hμ, fun ν hνκ hν hμν ↦ subset_antisymm
      (he ▸ power_subset_cardinalPowerBelow hν hνκ)
      (hAC.card_mono (function_cardLE_of_domain_subset hX hμν))⟩).elim
  · exact hm

theorem HasChoice.cofinality_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) :
    cofinality (cardinalPowerBelow X κ) = cofinality κ := by
  let S := cardinalPowerBelow X κ
  let T : V → V := fun α ↦ card (X ^ card α)
  have hT : ∀ α ∈ κ, T α ∈ S := fun α hα ↦
    hAC.power_mem_powerBelow_of_no_plateau hX (card_isCardinal_of_isOrdinal (hκ.1.of_mem hα))
      (card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hα) hα) hNo
  let f := graphOfDefinable κ S T (by dsimp [T]; zdef)
  have hf : f ∈ S ^ κ := graphOfDefinable_mem_function _ hT
  have hv : ∀ α ∈ κ, f ‘ α = T α := fun α hα ↦ value_graphOfDefinable _ hT hα
  have hNondec : IsNondecreasingFunction f κ S := ⟨hf, fun α hα β hβ hαβ ↦ by
    rw [hv α hα, hv β hβ]
    exact hAC.card_mono (function_cardLE_of_domain_subset hX
      (hAC.card_mono (cardLE_of_subset ((hκ.1.of_mem hβ).transitive _ hαβ))))⟩
  have hUnion : ⋃ˢ range f = S := by
    apply subset_antisymm
    · intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨α, hαY⟩ := mem_range_iff.mp hY
      obtain ⟨hα, _, hEq⟩ := kpair_mem_graphOfDefinable_iff.mp hαY
      rw [hEq] at hxY
      exact power_subset_cardinalPowerBelow (card_isCardinal_of_isOrdinal (hκ.1.of_mem hα))
        (card_mem_of_mem_of_isCardinal hκ (hκ.1.of_mem hα) hα) x hxY
    · intro x hx
      obtain ⟨Y, hY, hxY⟩ := mem_sUnion_iff.mp hx
      obtain ⟨μ, hμκ, hμ, rfl⟩ := mem_cardinalPowerSpectrum.mp hY
      have he : T μ = card (X ^ μ) := by dsimp [T]; rw [card_eq_self_of_isCardinal hμ]
      exact mem_sUnion_iff.mpr ⟨_, mem_range_of_kpair_mem
        (kpair_mem_graphOfDefinable_iff.mpr ⟨hμκ, he ▸ hT μ hμκ, he.symm⟩), hxY⟩
  have hSord : IsOrdinal S := (hAC.cardinalPowerBelow_isCardinal X κ).1
  have hLim : IsLimitOrdinal S := by
    refine ⟨hSord, fun hz ↦ not_mem_empty (hz ▸ hT 0 (hωκ _ zero_mem_ω)), fun η hηS ↦ ?_⟩
    have hηOrd : IsOrdinal η := hSord.of_mem hηS
    have hSub : succ η ⊆ S := Ordinal.subset_succ_iff.mpr hηS
    have : IsOrdinal (succ η) := IsOrdinal.succ
    rcases IsOrdinal.subset_iff.mp hSub with hEq | hMem
    · exfalso
      have hm : η ∈ ⋃ˢ range f := hUnion.symm ▸ hEq ▸ mem_succ_self η
      obtain ⟨Y, hY, hηY⟩ := mem_sUnion_iff.mp hm
      have hYS := range_subset_of_mem_function hf Y hY
      rw [← hEq] at hYS
      rcases mem_succ_iff.mp hYS with hEq' | hm'
      · rw [hEq'] at hηY; exact mem_irrefl η hηY
      · exact mem_asymm hm' hηY
    · exact hMem
  exact cofinality_eq_of_isNondecreasing_of_isCofinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ) hLim
    hNondec ⟨range_subset_of_mem_function hf, hUnion⟩

theorem HasChoice.card_power_eq_gimel_powerBelow_of_no_plateau (hAC : HasChoice V)
    {X κ : V} (hX : IsNonempty X) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hNo : ¬ HasPowerPlateauBelow X κ) :
    card (X ^ κ) = gimel (cardinalPowerBelow X κ) := by
  have he := hAC.card_eq_of_cardEQ (hAC.power_cardEQ_powerBelow_cofinality hX hκ hωκ)
  rw [← hAC.cofinality_powerBelow_of_no_plateau hX hκ hωκ hNo] at he
  exact he

lemma HasChoice.cardinal_subset_gimel (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : κ ⊆ gimel κ := by
  have hωC := omega_subset_of_isLimitOrdinal (cofinality_isLimitOrdinal
    (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ))
  have hOne : (1 : V) ⊆ cofinality κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ one_mem_ω) hωC
  have h := hAC.card_mono ((base_cardLE_function_one κ).trans
    (function_cardLE_of_domain_subset ⟨0, hωκ _ zero_mem_ω⟩ hOne))
  rwa [card_eq_self_of_isCardinal hκ] at h

lemma HasChoice.gimel_subset_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) : gimel κ ⊆ card ((2 : V) ^ κ) :=
  hAC.card_mono (function_cardLE_two_pow_base hκ hωκ
    (cofinality_subset (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)))

lemma HasChoice.twoPowerBelow_subset_two_power (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) : cardinalPowerBelow (2 : V) κ ⊆ card ((2 : V) ^ κ) :=
  cardinalPowerBelow_subset fun _ hμ _ ↦
    hAC.card_mono (function_cardLE_of_domain_subset ⟨0, by simp⟩ (hκ.1.transitive _ hμ))

theorem HasChoice.card_two_power_eq_gimel_of_regular (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) :
    card ((2 : V) ^ κ) = gimel κ := by
  have h := function_cardEQ_two_pow_of_subset hκ hωκ
    (subset_trans ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ)
    (subset_refl κ)
  change card ((2 : V) ^ κ) = card (κ ^ cofinality κ)
  rw [hReg]
  exact hAC.card_eq_of_cardEQ h.symm

theorem HasChoice.card_two_power_eq_powerBelow_of_singular_plateau (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardinalPowerBelow (2 : V) κ := by
  obtain ⟨θ, hθκ, hθ, hStable⟩ := hPlateau
  rw [hAC.cardinalPowerBelow_eq_of_eventually_constant ⟨0, by simp⟩ hθ hθκ hStable]
  exact hAC.card_power_eq_of_eventually_constant ⟨0, by simp⟩ hκ hωκ hSing hθ hθκ hStable

theorem HasChoice.card_two_power_eq_powerBelow_mul_gimel_of_plateau (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ)
    (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ) := by
  let S := cardinalPowerBelow (2 : V) κ
  have hS : IsCardinal S := hAC.cardinalPowerBelow_isCardinal _ _
  have hG := (hAC.gimel_spec κ).1
  have hωG : (ω : V) ⊆ gimel κ := subset_trans hωκ (hAC.cardinal_subset_gimel hκ hωκ)
  have hG0 : gimel κ ≠ ∅ := fun hz ↦ not_mem_empty (hz ▸ hωG _ empty_mem_ω)
  have : IsOrdinal S := hS.1
  have : IsOrdinal (gimel κ) := hG.1
  by_cases hReg : IsRegular κ
  · have hEq := hAC.card_two_power_eq_gimel_of_regular hκ hωκ hReg
    have hSG : S ⊆ gimel κ := hEq ▸ hAC.twoPowerBelow_subset_two_power hκ
    have hTwo : (2 : V) ≤# S := (base_cardLE_function_one (2 : V)).trans
      ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
        (power_subset_cardinalPowerBelow (isCardinal_of_mem_ω one_mem_ω) (hωκ _ one_mem_ω))))
    have hTwoS := (cardLE_iff_subset_of_isCardinal (isCardinal_of_mem_ω two_mem_ω) hS).mp hTwo
    have hS0 : S ≠ ∅ := fun hz ↦
      not_mem_empty (hz ▸ hTwoS (∅ : V) (by rw [← zero_def]; simp))
    rw [hEq]
    change gimel κ = cardMul S (gimel κ)
    rw [cardMul_comm, cardMul_eq_self_of_isCardinal_of_ω_subset hG hωG hS.1 hS0 hSG]
  · have hLim := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ
    have : IsOrdinal κ := hκ.1
    have : IsOrdinal (cofinality κ) := (cofinality_isCardinal hLim).1
    have hSing : cofinality κ ∈ κ := by
      rcases IsOrdinal.subset_iff.mp (cofinality_subset hLim) with he | hm
      · exact (hReg he).elim
      · exact hm
    have hEq := hAC.card_two_power_eq_powerBelow_of_singular_plateau hκ hωκ hSing hPlateau
    have hGS : gimel κ ⊆ S := by
      change gimel κ ⊆ cardinalPowerBelow (2 : V) κ
      rw [← hEq]; exact hAC.gimel_subset_two_power hκ hωκ
    rw [hEq]
    exact (cardMul_eq_self_of_isCardinal_of_ω_subset hS (subset_trans hωG hGS) hG.1 hG0 hGS).symm

theorem HasChoice.card_two_power_hartogs_eq_gimel (hAC : HasChoice V)
    {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ hartogs κ) = gimel (hartogs κ) :=
  hAC.card_two_power_eq_gimel_of_regular (hartogs_isCardinal κ)
    (subset_trans hωκ ((hartogs_isOrdinal κ).transitive _ (self_mem_hartogs_of_isOrdinal hκ.1)))
    (hAC.hartogs_isRegular hκ hωκ)

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem card_two_power_eq_of_eventually_constant_below_singular {κ θ τ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hSing : cofinality κ ∈ κ)
    (hθ : IsCardinal θ) (hθκ : θ ∈ κ)
    (hStable : ∀ μ ∈ κ, IsCardinal μ → θ ⊆ μ → card ((2 : V) ^ μ) = τ) :
    card ((2 : V) ^ κ) = τ :=
  hasChoice_of_models_ac.card_power_eq_of_eventually_constant ⟨0, by simp⟩ hκ hωκ hSing hθ hθκ
    hStable

theorem cofinality_twoPowerBelow_of_no_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    cofinality (cardinalPowerBelow (2 : V) κ) = cofinality κ :=
  hasChoice_of_models_ac.cofinality_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ hNo

theorem card_two_power_eq_gimel_of_regular {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hReg : IsRegular κ) :
    card ((2 : V) ^ κ) = gimel κ :=
  hasChoice_of_models_ac.card_two_power_eq_gimel_of_regular hκ hωκ hReg

theorem card_two_power_hartogs_eq_gimel {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ hartogs κ) = gimel (hartogs κ) :=
  hasChoice_of_models_ac.card_two_power_hartogs_eq_gimel hκ hωκ

theorem card_two_power_eq_gimel_powerBelow_of_no_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hNo : ¬ HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = gimel (cardinalPowerBelow (2 : V) κ) :=
  hasChoice_of_models_ac.card_power_eq_gimel_powerBelow_of_no_plateau ⟨0, by simp⟩ hκ hωκ hNo

theorem card_two_power_eq_powerBelow_mul_gimel_of_plateau {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hPlateau : HasPowerPlateauBelow (2 : V) κ) :
    card ((2 : V) ^ κ) = cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ) :=
  hasChoice_of_models_ac.card_two_power_eq_powerBelow_mul_gimel_of_plateau hκ hωκ hPlateau

open Classical in
theorem card_two_power_eq_gimel_cases {κ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) :
    card ((2 : V) ^ κ) =
      if HasPowerPlateauBelow (2 : V) κ then
        cardMul (cardinalPowerBelow (2 : V) κ) (gimel κ)
      else gimel (cardinalPowerBelow (2 : V) κ) := by
  classical
  split_ifs with hP
  · exact card_two_power_eq_powerBelow_mul_gimel_of_plateau hκ hωκ hP
  · exact card_two_power_eq_gimel_powerBelow_of_no_plateau hκ hωκ hP

end ZFC

end Gimel

/-! ### Cardinal power reduction and trichotomy -/

section ReductionAndTrichotomy

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem power_cardEQ_of_base_cardLE_power {A B μ : V}
    (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) (hAB : A ≤# B) (hBA : B ≤# A ^ μ) :
    B ^ μ ≋ A ^ μ :=
  ⟨(hBA.function_base μ).trans (iterated_power_cardLE_self hμ hωμ A), hAB.function_base μ⟩

theorem power_cardEQ_smaller_base_of_large_power {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : κ ^ μ ≋ ν ^ μ :=
  power_cardEQ_of_base_cardLE_power hμ hωμ (cardLE_of_subset (hκ.1.transitive _ hνκ)) hLarge

/-- Every cardinal base strictly below `κ` has `μ`-th power strictly below `κ`. -/
def SmallBasePowers (κ μ : V) : Prop :=
  ∀ ν ∈ κ, IsCardinal ν → ν ^ μ <# κ

instance SmallBasePowers.definable : ℒₛₑₜ-relation[V] SmallBasePowers := by
  unfold SmallBasePowers; zdef

lemma SmallBasePowers.exponent_mem {κ μ : V} (hSmall : SmallBasePowers κ μ)
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) : μ ∈ κ := by
  have hNo : ¬ κ ≤# μ := fun h ↦
    (hSmall 2 (hωκ _ two_mem_ω) (isCardinal_of_mem_ω two_mem_ω)).2
      (h.trans ((cardLT_power μ).1.trans (two_pow_cardEQ_power μ).ge))
  have : IsOrdinal μ := hμ.1
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy μ κ with hm | he | hm
  · exact hm
  · exact (hNo (he ▸ CardLE.refl κ)).elim
  · exact (hNo (cardLE_of_subset (hμ.1.transitive _ hm))).elim

lemma HasChoice.smallBasePowers_of_no_large_power (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hNo : ¬ ∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ) : SmallBasePowers κ μ := by
  intro ν hνκ hν
  have hNot : ¬ κ ≤# ν ^ μ := fun h ↦ hNo ⟨ν, hνκ, hν, h⟩
  refine ⟨?_, hNot⟩
  have hP := hAC.card_spec (ν ^ μ)
  have : IsOrdinal (card (ν ^ μ)) := hP.1.1
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.subset_or_supset (card (ν ^ μ)) κ with hPK | hKP
  · exact hP.2.ge.trans (cardLE_of_subset hPK)
  · exact (hNot ((cardLE_of_subset hKP).trans hP.2.le)).elim

theorem HasChoice.power_cardEQ_base_of_small_powers_of_lt_cofinality (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hPos : μ ≠ 0) (hSmall : SmallBasePowers κ μ) (hμC : μ ∈ cofinality κ) :
    κ ^ μ ≋ κ := by
  have hf := smallerBasePowerFamily_mem (μ := μ) hκ.1
  have hUnion := power_eq_union_smaller_bases_of_lt_cofinality hκ hωκ hμC
  refine ⟨?_, base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ.1 hPos⟩
  rw [hUnion]
  refine hAC.sUnion_cardLE_of_bound hκ hωκ (hAC.range_cardLE hf) fun P hP ↦ ?_
  obtain ⟨α, hαP⟩ := mem_range_iff.mp hP
  have hα := (mem_of_mem_functions hf hαP).1
  have hv := value_eq_of_kpair_mem hf hαP
  rw [smallerBasePowerFamily_value hκ.1 hα] at hv
  rw [← hv]
  have ho := hκ.1.of_mem hα
  exact ((card_cardEQ_of_isOrdinal ho).ge.function_base μ).trans
    (hSmall (card α) (card_mem_of_mem_of_isCardinal hκ ho hα) (card_isCardinal_of_isOrdinal ho)).1

theorem HasChoice.card_power_eq_base_of_small_powers_of_lt_cofinality (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hPos : μ ≠ 0) (hSmall : SmallBasePowers κ μ) (hμC : μ ∈ cofinality κ) :
    card (κ ^ μ) = κ :=
  (hAC.card_spec _).1.eq_of_cardEQ hκ ((hAC.card_spec _).2.trans
    (hAC.power_cardEQ_base_of_small_powers_of_lt_cofinality hκ hωκ hμ hPos hSmall hμC))

theorem HasChoice.cardinalBasePowerSup_eq_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) : cardinalBasePowerSup κ μ = κ := by
  apply subset_antisymm
  · intro x hx
    obtain ⟨τ, hτ, hxτ⟩ := mem_sUnion_iff.mp hx
    obtain ⟨ν, hνκ, hν, rfl⟩ := mem_cardinalBasePowerSpectrum.mp hτ
    exact (cardLE_iff_subset_of_isCardinal (hAC.card_spec _).1 hκ.1).mp
      ((hAC.card_spec _).2.le.trans (hSmall ν hνκ hν).1) x hxτ
  · intro x hx
    have hν := hartogs_isCardinal x
    have hxν := self_mem_hartogs_of_isOrdinal (hκ.1.1.of_mem hx)
    have hInj := (base_cardLE_power_of_positive_ordinal ⟨x, hxν⟩ hμ.1 hPos).trans
      ((hAC.card_spec _).2.ge.trans (cardLE_of_subset
        (power_subset_cardinalBasePowerSup (μ := μ) hν (hκ.hartogs_mem hx))))
    exact (cardLE_iff_subset_of_isCardinal hν (hAC.cardinalBasePowerSup_isCardinal κ μ)).mp hInj x
      hxν

theorem HasChoice.card_limit_power_eq_gimel_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsLimitCardinal κ) (hμ : IsCardinal μ) (hSmall : SmallBasePowers κ μ)
    (hCμ : cofinality κ ⊆ μ) : card (κ ^ μ) = gimel κ := by
  have hωμ := subset_trans (omega_subset_of_isLimitOrdinal
    (cofinality_isLimitOrdinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ.1 hκ.2.1))) hCμ
  have hPos : μ ≠ 0 := fun hz ↦ by
    have h := hωμ 0 zero_mem_ω; rw [hz, zero_def] at h; exact not_mem_empty h
  have he := hAC.card_limit_power_eq_basePowerSup_power hκ hμ hCμ
  rwa [hAC.cardinalBasePowerSup_eq_of_small_powers hκ hμ hPos hSmall] at he

lemma HasChoice.hartogs_isRegular_of_omega_subset (hAC : HasChoice V) {X : V}
    (hωH : (ω : V) ⊆ hartogs X) : IsRegular (hartogs X) := by
  have hC := hAC.card_spec X
  have he : hartogs X = hartogs (card X) := subset_antisymm
    (hartogs_mono_of_cardLE hC.2.ge) (hartogs_mono_of_cardLE hC.2.le)
  rw [he] at hωH ⊢
  have hωC : (ω : V) ⊆ card X := by
    have : IsOrdinal (card X) := hC.1.1
    rcases IsOrdinal.mem_trichotomy (card X) (ω : V) with hFin | hEq | hInf
    · have hSuccω := ω_succ_closed hFin
      have hHS : hartogs (card X) ⊆ succ (card X) :=
        hartogs_least_cardinal_above hC.1 (isCardinal_of_mem_ω hSuccω) (mem_succ_self _)
      exact (mem_irrefl (succ (card X)) (hHS _ (hωH _ hSuccω))).elim
    · rw [hEq]
    · exact hC.1.1.transitive _ hInf
  exact hAC.hartogs_isRegular hC.1 hωC

lemma HasChoice.regular_of_not_limitCardinal (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hNot : ¬ IsLimitCardinal κ) : IsRegular κ := by
  have hex : ∃ X : V, κ = hartogs X := by
    by_contra hn; exact hNot ⟨hκ, hωκ, hn⟩
  obtain ⟨X, rfl⟩ := hex
  exact hAC.hartogs_isRegular_of_omega_subset hωκ

lemma HasChoice.isLimitCardinal_of_small_powers_of_cofinality_le (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hSmall : SmallBasePowers κ μ) (hCμ : cofinality κ ⊆ μ) : IsLimitCardinal κ := by
  by_contra hNot
  have hReg := hAC.regular_of_not_limitCardinal hκ hωκ hNot
  change cofinality κ = κ at hReg
  have hκμ : κ ⊆ μ := hReg ▸ hCμ
  exact mem_irrefl μ (hκμ μ (hSmall.exponent_mem hκ hωκ hμ))

theorem HasChoice.card_power_eq_gimel_of_small_powers_of_cofinality_le (hAC : HasChoice V)
    {κ μ : V} (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ)
    (hSmall : SmallBasePowers κ μ) (hCμ : cofinality κ ⊆ μ) : card (κ ^ μ) = gimel κ :=
  hAC.card_limit_power_eq_gimel_of_small_powers
    (hAC.isLimitCardinal_of_small_powers_of_cofinality_le hκ hωκ hμ hSmall hCμ) hμ hSmall hCμ

theorem HasChoice.card_power_eq_smaller_base_of_large_power (hAC : HasChoice V) {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : card (κ ^ μ) = card (ν ^ μ) :=
  hAC.card_eq_of_cardEQ (power_cardEQ_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge)

open Classical in
theorem HasChoice.card_power_eq_of_small_powers (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) :
    card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ := by
  classical
  split_ifs with hμC
  · exact hAC.card_power_eq_base_of_small_powers_of_lt_cofinality hκ hωκ hμ hPos hSmall hμC
  · have hC := cofinality_isCardinal (isLimitOrdinal_of_isCardinal_of_ω_subset hκ hωκ)
    have : IsOrdinal μ := hμ.1
    have : IsOrdinal (cofinality κ) := hC.1
    have hCμ : cofinality κ ⊆ μ := by
      rcases IsOrdinal.mem_trichotomy μ (cofinality κ) with hm | he | hm
      · exact (hμC hm).elim
      · rw [he]
      · exact hμ.1.transitive _ hm
    exact hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le hκ hωκ hμ hSmall hCμ

/-- Least cardinal base preserving `κ ^ μ` up to equinumerosity. -/
theorem exists_least_cardinal_power_base {κ μ : V} (hκ : IsCardinal κ) :
    ∃ ρ : V, IsCardinal ρ ∧ ρ ⊆ κ ∧ κ ^ μ ≋ ρ ^ μ ∧
      ∀ ν : V, IsCardinal ν → κ ^ μ ≋ ν ^ μ → ρ ⊆ ν := by
  have hP : ℒₛₑₜ-predicate[V] (fun ρ ↦ IsCardinal ρ ∧ κ ^ μ ≋ ρ ^ μ) := by zdef
  obtain ⟨ρo, hρ, hLeast⟩ := exists_minimal _ hP ⟨⟨κ, hκ.1⟩, hκ, CardEQ.refl _⟩
  exact ⟨ρo.val, hρ.1, Ordinal.le_def.mp (hLeast ⟨κ, hκ.1⟩ ⟨hκ, CardEQ.refl _⟩), hρ.2,
    fun ν hν he ↦ Ordinal.le_def.mp (hLeast ⟨ν, hν.1⟩ ⟨hν, he⟩)⟩

theorem HasChoice.exists_gimel_power_base (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hNotBinary : card (κ ^ μ) ≠ card ((2 : V) ^ μ)) (hNotBase : card (κ ^ μ) ≠ κ) :
    ∃ ρ : V, IsLimitCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧
      card (κ ^ μ) = gimel ρ := by
  obtain ⟨ρ, hρ, hρκ, hPower, hLeast⟩ := exists_least_cardinal_power_base (μ := μ) hκ
  have hCard : card (κ ^ μ) = card (ρ ^ μ) := hAC.card_eq_of_cardEQ hPower
  have h2κ : (2 : V) ⊆ κ := subset_trans
    ((inferInstance : IsOrdinal (ω : V)).transitive _ two_mem_ω) hωκ
  have hμρ : μ ∈ ρ := by
    have : IsOrdinal ρ := hρ.1
    have : IsOrdinal μ := hμ.1
    have hNo : ¬ ρ ⊆ μ := fun hρμ ↦ hNotBinary (hAC.card_eq_of_cardEQ
      ⟨hPower.le.trans (function_cardLE_two_pow_of_subsets hμ hωμ hρμ (subset_refl μ)),
        (cardLE_of_subset h2κ).function_base μ⟩)
    rcases IsOrdinal.mem_trichotomy ρ μ with hm | he | hm
    · exact (hNo (hμ.1.transitive _ hm)).elim
    · exact (hNo (he ▸ subset_refl μ)).elim
    · exact hm
  have hωρ : (ω : V) ⊆ ρ := subset_trans hωμ (hρ.1.transitive _ hμρ)
  have hSmall : SmallBasePowers ρ μ := hAC.smallBasePowers_of_no_large_power hρ fun
    ⟨ν, hνρ, hν, hLarge⟩ ↦ mem_irrefl ν (hLeast ν hν
      (hPower.trans (power_cardEQ_smaller_base_of_large_power hρ hνρ hμ hωμ hLarge)) ν hνρ)
  have hPos : μ ≠ 0 := fun hz ↦ by
    have h := hωμ 0 zero_mem_ω; rw [hz, zero_def] at h; exact not_mem_empty h
  have hCμ : cofinality ρ ⊆ μ := by
    have hNo : μ ∉ cofinality ρ := fun hm ↦ by
      have hLow := hAC.power_cardEQ_base_of_small_powers_of_lt_cofinality hρ hωρ hμ hPos hSmall hm
      have hEq : κ ^ μ ≋ κ := ⟨(hPower.trans hLow).le.trans (cardLE_of_subset hρκ),
        base_cardLE_power_of_positive_ordinal ⟨0, hωκ _ zero_mem_ω⟩ hμ.1 hPos⟩
      exact hNotBase ((hAC.card_spec _).1.eq_of_cardEQ hκ ((hAC.card_spec _).2.trans hEq))
    have : IsOrdinal μ := hμ.1
    have : IsOrdinal (cofinality ρ) :=
      (cofinality_isCardinal (isLimitOrdinal_of_isCardinal_of_ω_subset hρ hωρ)).1
    rcases IsOrdinal.mem_trichotomy μ (cofinality ρ) with hm | he | hm
    · exact (hNo hm).elim
    · rw [he]
    · exact hμ.1.transitive _ hm
  exact ⟨ρ, hAC.isLimitCardinal_of_small_powers_of_cofinality_le hρ hωρ hμ hSmall hCμ,
    hμρ, hρκ, hCμ, hCard.trans
      (hAC.card_power_eq_gimel_of_small_powers_of_cofinality_le hρ hωρ hμ hSmall hCμ)⟩

/-- **Cardinal power trichotomy** in `ZFC`: for infinite cardinals `κ, μ`, either `κ^μ = 2^μ`,
or `κ^μ = κ`, or `κ^μ = gimel ρ` for some cardinal `μ < ρ ≤ κ` with `cf ρ ≤ μ`. -/
theorem HasChoice.cardinal_power_trichotomy (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = card ((2 : V) ^ μ) ∨ card (κ ^ μ) = κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ card (κ ^ μ) = gimel ρ := by
  by_cases hBinary : card (κ ^ μ) = card ((2 : V) ^ μ)
  · exact Or.inl hBinary
  by_cases hBase : card (κ ^ μ) = κ
  · exact Or.inr (Or.inl hBase)
  obtain ⟨ρ, hρ, hμρ, hρκ, hCμ, he⟩ := hAC.exists_gimel_power_base hκ hωκ hμ hωμ hBinary hBase
  exact Or.inr (Or.inr ⟨ρ, hρ.1, hμρ, hρκ, hCμ, he⟩)

theorem HasChoice.power_cardEQ_trichotomy (hAC : HasChoice V) {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    κ ^ μ ≋ (2 : V) ^ μ ∨ κ ^ μ ≋ κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ κ ^ μ ≋ gimel ρ := by
  rcases hAC.cardinal_power_trichotomy hκ hωκ hμ hωμ with he | he | ⟨ρ, hρ, hμρ, hρκ, hCμ, he⟩
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inl (h.trans (hAC.card_spec _).2)
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inr (Or.inl h)
  · have h := (hAC.card_spec (κ ^ μ)).2.symm
    rw [he] at h
    exact Or.inr (Or.inr ⟨ρ, hρ, hμρ, hρκ, hCμ, h⟩)

section ZFC

variable [V↓[ℒₛₑₜ] ⊧* 𝗔𝗖]

theorem card_power_eq_smaller_base_of_large_power {κ ν μ : V}
    (hκ : IsCardinal κ) (hνκ : ν ∈ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ)
    (hLarge : κ ≤# ν ^ μ) : card (κ ^ μ) = card (ν ^ μ) :=
  hasChoice_of_models_ac.card_power_eq_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge

open Classical in
theorem card_power_eq_of_small_powers {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hPos : μ ≠ 0)
    (hSmall : SmallBasePowers κ μ) :
    card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ :=
  hasChoice_of_models_ac.card_power_eq_of_small_powers hκ hωκ hμ hPos hSmall

open Classical in
theorem cardinal_power_reduction {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    (∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ ∧ card (κ ^ μ) = card (ν ^ μ)) ∨
      (SmallBasePowers κ μ ∧ card (κ ^ μ) = if μ ∈ cofinality κ then κ else gimel κ) := by
  classical
  have hAC := hasChoice_of_models_ac (V := V)
  by_cases hLarge : ∃ ν ∈ κ, IsCardinal ν ∧ κ ≤# ν ^ μ
  · obtain ⟨ν, hνκ, hν, hLarge⟩ := hLarge
    exact Or.inl ⟨ν, hνκ, hν, hLarge,
      hAC.card_power_eq_smaller_base_of_large_power hκ hνκ hμ hωμ hLarge⟩
  · have hSmall := hAC.smallBasePowers_of_no_large_power hκ hLarge
    have hPos : μ ≠ 0 := fun hz ↦ by
      have h := hωμ 0 zero_mem_ω; rw [hz, zero_def] at h; exact not_mem_empty h
    exact Or.inr ⟨hSmall, hAC.card_power_eq_of_small_powers hκ hωκ hμ hPos hSmall⟩

theorem cardinal_power_trichotomy {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    card (κ ^ μ) = card ((2 : V) ^ μ) ∨ card (κ ^ μ) = κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ card (κ ^ μ) = gimel ρ :=
  hasChoice_of_models_ac.cardinal_power_trichotomy hκ hωκ hμ hωμ

theorem power_cardEQ_trichotomy {κ μ : V}
    (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hμ : IsCardinal μ) (hωμ : (ω : V) ⊆ μ) :
    κ ^ μ ≋ (2 : V) ^ μ ∨ κ ^ μ ≋ κ ∨
      ∃ ρ : V, IsCardinal ρ ∧ μ ∈ ρ ∧ ρ ⊆ κ ∧ cofinality ρ ⊆ μ ∧ κ ^ μ ≋ gimel ρ :=
  hasChoice_of_models_ac.power_cardEQ_trichotomy hκ hωκ hμ hωμ

end ZFC

end ReductionAndTrichotomy

end FFL.FirstOrder.SetTheory
