module

public import Foundation.FirstOrder.SetTheory.Club.Silver
public import Foundation.FirstOrder.SetTheory.Club.SmallSubset
public import Foundation.FirstOrder.SetTheory.Club.Splitting
public import Foundation.FirstOrder.SetTheory.Filter.Uniform
public import Foundation.FirstOrder.SetTheory.Recursion
public import Foundation.FirstOrder.SetTheory.Topology.Basic

/-!
# Families of Sets and the $\Delta$-System Lemma

This file develops basic combinatorial results on families of sets and functions in `ZF` and `ZFC`:
- finite subset transport and maximum-element splitting for finite sets of ordinals;
- transfinite fresh-choice recursion (`exists_fresh_cardinal_sequence`) producing length-$\theta$
  injective sequences from a fresh selector on $P_\theta(M)$;
- a `ZF` construction of a continuum-sized almost disjoint family of infinite subsets of $\omega$
  via finite prefix branches (`exists_continuum_almostDisjointFamily`);
- a `ZFC` construction of a $\kappa^+$-sized family of eventually different (small-agreement)
  functions in $\kappa^\kappa$ for every infinite cardinal $\kappa$
  (`exists_successor_eventuallyDifferentFamily`, `exists_successor_smallAgreementFamily`);
- the uncountable $\Delta$-system (sunflower) lemma for families of finite sets under explicit
  object-level choice (`exists_uncountable_deltaSystem`).

## References
- [Jec03], Chapter 9 (Combinatorial Set Theory: Almost Disjoint Sets and $\Delta$-Systems).
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Finite subset transport -/

/-- Every nonempty finite set of ordinals has a maximum element. -/
theorem finite_ordinals_have_maximum {q : V} (hq : IsFinite q)
    (hOrd : ∀ x ∈ q, IsOrdinal x) (hNe : IsNonempty q) :
    ∃ m ∈ q, ∀ x ∈ q, x ⊆ m := by
  have hall := finiteSet_induction
    (P := fun q : V ↦ (∀ x ∈ q, IsOrdinal x) → q = ∅ ∨ ∃ m ∈ q, ∀ x ∈ q, x ⊆ m)
    (by definability) (fun _ ↦ Or.inl rfl) (fun x s ih hO ↦ by
      have hxO := hO x (mem_insert.mpr (Or.inl rfl))
      have hsO : ∀ y ∈ s, IsOrdinal y := fun y hy ↦ hO y (mem_insert.mpr (Or.inr hy))
      rcases ih hsO with he | ⟨m, hm, hMax⟩
      · right
        refine ⟨x, by simp, fun y hy ↦ ?_⟩
        have hyx : y = x := by simpa [he] using hy
        exact hyx ▸ subset_refl x
      · have : IsOrdinal x := hxO
        have : IsOrdinal m := hsO m hm
        rcases IsOrdinal.subset_or_supset (α := x) (β := m) with hxm | hmx
        · exact Or.inr ⟨m, mem_insert.mpr (Or.inr hm), fun y hy ↦
            (mem_insert.mp hy).elim (fun he ↦ he.symm ▸ hxm) (hMax y)⟩
        · exact Or.inr ⟨x, by simp, fun y hy ↦
            (mem_insert.mp hy).elim (fun he ↦ he ▸ subset_refl x)
              (fun hy ↦ subset_trans (hMax y hy) hmx)⟩) hq hOrd
  rcases hall with he | h
  · obtain ⟨x, hx⟩ := hNe
    exact False.elim (not_mem_empty (he ▸ hx))
  · exact h

private lemma succ_sdiff_singleton_cardEQ_aux {n a : V} (ha : a ∈ succ n) :
    succ n \ {a} ≋ n := by
  by_cases haEq : a = n
  · rw [haEq]
    have hEq : succ n \ {n} = n := by
      ext x
      simp only [mem_sdiff_iff, mem_succ_iff, mem_singleton_iff]
      exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, ne_of_mem hx⟩⟩
    rw [hEq]
  · have han : a ∈ n := (mem_succ_iff.mp ha).resolve_left haEq
    let X₁ := n \ {a}
    have hd₁ : X₁ ∩ {n} = ∅ := by
      ext x
      simp only [X₁, mem_inter_iff, mem_sdiff_iff, mem_singleton_iff, not_mem_empty, iff_false]
      rintro ⟨⟨hxn, _⟩, hEq⟩
      exact mem_irrefl n (hEq ▸ hxn)
    have hd₂ : X₁ ∩ {a} = ∅ := by
      ext x
      simp only [X₁, mem_inter_iff, mem_sdiff_iff, mem_singleton_iff, not_mem_empty, iff_false]
      tauto
    have hu₁ : succ n \ {a} = X₁ ∪ {n} := by
      ext x
      simp only [X₁, mem_sdiff_iff, mem_succ_iff, mem_union_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | hxn, hne⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨hxn, hne⟩
      · rintro (⟨hxn, hne⟩ | rfl)
        · exact ⟨Or.inr hxn, hne⟩
        · exact ⟨Or.inl rfl, Ne.symm haEq⟩
    have hu₂ : n = X₁ ∪ {a} := by
      ext x
      simp only [X₁, mem_union_iff, mem_sdiff_iff, mem_singleton_iff]
      constructor
      · intro hx
        by_cases hxa : x = a
        · exact Or.inr hxa
        · exact Or.inl ⟨hx, hxa⟩
      · rintro (⟨hxn, _⟩ | rfl)
        · exact hxn
        · exact han
    have hsing : ({n} : V) ≋ ({a} : V) := by
      let f : V := {⟨n, a⟩ₖ}
      have hf : Bijective f {n} {a} :=
        ⟨mem_function.intro (fun p hp ↦ by rw [mem_singleton_iff.mp hp]; simp)
          (fun x hx ↦ by
            have hxEq : x = n := mem_singleton_iff.mp hx
            exact ExistsUnique.intro a (by simp [f, hxEq])
              fun y hy ↦ (kpair_iff.mp (mem_singleton_iff.mp hy)).2),
          fun x₁ x₂ y h₁ h₂ ↦ (kpair_iff.mp (mem_singleton_iff.mp h₁)).1.trans
            (kpair_iff.mp (mem_singleton_iff.mp h₂)).1.symm,
          by ext y; simp [f, mem_range_iff]⟩
      exact CardEQ.of_bijective hf
    rw [hu₁]
    conv_rhs => rw [hu₂]
    exact CardEQ.orderedUnion hd₁ hd₂ (CardEQ.refl X₁) hsing

/-- Removing any point from a set of finite successor size leaves the predecessor size. -/
theorem sdiff_singleton_cardEQ_of_finite_succ {q r m : V}
    (hq : q ≋ succ r) (hm : m ∈ q) : q \ {m} ≋ r := by
  obtain ⟨e, he⟩ := hq.symm.exists_bijective
  obtain ⟨a, ham⟩ := mem_range_iff.mp (he.2.2.symm ▸ hm)
  have ha := (mem_of_mem_functions he.1 ham).1
  have hEq : (e “ (succ r \ {a})) = q \ {m} := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, hb, hby⟩ := mem_image_iff.mp hy
      refine mem_sdiff_iff.mpr ⟨(mem_of_mem_functions he.1 hby).2, ?_⟩
      intro hym
      have hey : y = m := mem_singleton_iff.mp hym
      have hba := he.2.1 b a m (hey ▸ hby) ham
      exact (mem_sdiff_iff.mp hb).2 (mem_singleton_iff.mpr hba)
    · intro hy
      have hyq := (mem_sdiff_iff.mp hy).1
      obtain ⟨b, hby⟩ := mem_range_iff.mp (he.2.2.symm ▸ hyq)
      have hb := (mem_of_mem_functions he.1 hby).1
      refine mem_image_iff.mpr ⟨b, mem_sdiff_iff.mpr ⟨hb, ?_⟩, hby⟩
      intro hba
      have heq := mem_singleton_iff.mp hba
      have hym := (IsFunction.of_mem he.1).unique (heq ▸ hby) ham
      exact (mem_sdiff_iff.mp hy).2 (mem_singleton_iff.mpr hym)
  rw [← hEq]
  exact (image_cardEQ_of_injective he.1 he.2.1
    (fun x hx ↦ (mem_sdiff_iff.mp hx).1)).trans (succ_sdiff_singleton_cardEQ_aux ha)

/-- Split off the last index of a finite nonempty subset of an ordinal. -/
theorem finite_ordinal_subset_split_last {q θ r : V} (hθ : IsOrdinal θ)
    (hr : r ∈ (ω : V)) (hqθ : q ⊆ θ) (hq : q ≋ succ r) :
    ∃ m ∈ q, ∃ s, s ⊆ q ∧ s ⊆ m ∧ s ≋ r ∧ q = insert m s := by
  have hNe : IsNonempty q := by
    obtain ⟨e, he, _⟩ := hq.ge
    obtain ⟨x, hx, _⟩ := exists_of_mem_function he r (mem_succ_self r)
    exact ⟨x, hx⟩
  obtain ⟨m, hm, hMax⟩ := finite_ordinals_have_maximum ⟨succ r, ω_succ_closed hr, hq⟩
    (fun x hx ↦ hθ.of_mem (hqθ x hx)) hNe
  refine ⟨m, hm, q \ {m}, fun x hx ↦ (mem_sdiff_iff.mp hx).1, ?_,
    sdiff_singleton_cardEQ_of_finite_succ hq hm, ?_⟩
  · intro x hx
    have hxq := (mem_sdiff_iff.mp hx).1
    have : IsOrdinal x := hθ.of_mem (hqθ x hxq)
    have : IsOrdinal m := hθ.of_mem (hqθ m hm)
    rcases IsOrdinal.subset_iff.mp (hMax x hxq) with he | hxm
    · exact False.elim ((mem_sdiff_iff.mp hx).2 (mem_singleton_iff.mpr he))
    · exact hxm
  · ext x
    simp only [mem_insert, mem_sdiff_iff, mem_singleton_iff]
    constructor
    · intro hx
      by_cases he : x = m
      · exact Or.inl he
      · exact Or.inr ⟨hx, he⟩
    · rintro (rfl | hx)
      · exact hm
      · exact hx.1

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Pull a subset of an injective image back, preserving exact cardinality. -/
theorem exists_subset_preimage_of_injective {F θ X I q : V}
    (hF : F ∈ X ^ θ) (hInj : Injective F) (hq : q ⊆ (F “ I)) :
    ∃ a, a ⊆ I ∧ (F “ a) = q ∧ a ≋ q := by
  let a := image (inverse F) q
  have haθ : a ⊆ θ := by
    intro i hi
    obtain ⟨x, _, hxi⟩ := mem_image_iff.mp hi
    exact (mem_of_mem_functions hF (kpair_mem_inverse_iff.mp hxi)).1
  have haI : a ⊆ I := by
    intro i hi
    obtain ⟨x, hx, hxi⟩ := mem_image_iff.mp hi
    obtain ⟨j, hj, hjx⟩ := mem_image_iff.mp (hq x hx)
    exact (hInj i j x (kpair_mem_inverse_iff.mp hxi) hjx).symm ▸ hj
  have hEq : (F “ a) = q := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, hiy⟩ := mem_image_iff.mp hy
      obtain ⟨x, hx, hxi⟩ := mem_image_iff.mp hi
      have he := (IsFunction.of_mem hF).unique hiy (kpair_mem_inverse_iff.mp hxi)
      exact he.symm ▸ hx
    · intro hy
      obtain ⟨i, _, hiy⟩ := mem_image_iff.mp (hq y hy)
      exact mem_image_iff.mpr ⟨i, mem_image_iff.mpr ⟨y, hy, kpair_mem_inverse_iff.mpr hiy⟩, hiy⟩
  exact ⟨a, haI, hEq, hEq ▸ (image_cardEQ_of_injective hF hInj haθ).symm⟩

theorem image_insert_of_mem_function {F θ X i s : V} (hF : F ∈ X ^ θ) (hi : i ∈ θ) :
    (F “ (insert i s)) = insert (F ‘ i) (F “ s) := by
  ext y
  simp only [mem_image_iff, mem_insert]
  constructor
  · rintro ⟨j, hj, hjy⟩
    rcases hj with rfl | hj
    · exact Or.inl (value_eq_of_kpair_mem hF hjy).symm
    · exact Or.inr ⟨j, hj, hjy⟩
  · rintro (rfl | ⟨j, hj, hjy⟩)
    · obtain ⟨x, _, hix⟩ := exists_of_mem_function hF i hi
      exact ⟨i, Or.inl rfl, (value_eq_of_kpair_mem hF hix).symm ▸ hix⟩
    · exact ⟨j, Or.inr hj, hjy⟩

/-! ### Fresh transfinite recursion -/

/-- A fresh selector on subsets of `M` of size below `θ` yields an injective sequence of
length `θ`. -/
theorem exists_fresh_cardinal_sequence (hAC : HasChoice V) {g M θ : V}
    (hθ : IsCardinal θ) (hg : g ∈ M ^ subsetsBelowCardinality M θ)
    (hFresh : ∀ A ∈ subsetsBelowCardinality M θ, g ‘ A ∉ A) :
    ∃ F ∈ M ^ θ, Injective F ∧
      ∀ i ∈ θ, (F “ i) ∈ subsetsBelowCardinality M θ ∧ F ‘ i = g ‘ (F “ i) := by
  let Step : V → V := fun r ↦ g ‘ (range r)
  have hd : ℒₛₑₜ-function₁[V] Step := by unfold Step; definability
  let v := Replacement.transfiniteRec Step hd
  have hvd : ℒₛₑₜ-function₁[V] v := Replacement.transfiniteRec_definable hd
  have hPairDef : ℒₛₑₜ-function₁[V] (fun β : V ↦ ⟨β, v β⟩ₖ) :=
    Language.DefinableFunction₂.comp (F := kpair) inferInstance hvd
  let R : V → V := fun α ↦ repl (fun β ↦ ⟨β, v β⟩ₖ) hPairDef α
  have hRmem (α : V) (hPrev : ∀ β ∈ α, v β ∈ M) : R α ∈ M ^ α := by
    refine mem_function.intro (fun p hp ↦ ?_) (fun β hβα ↦ ?_)
    · obtain ⟨β, hβα, rfl⟩ := (repl_spec hPairDef).mp hp
      exact kpair_mem_iff.mpr ⟨hβα, hPrev β hβα⟩
    · refine ExistsUnique.intro (v β) ((repl_spec hPairDef).mpr ⟨β, hβα, rfl⟩) fun y hy ↦ ?_
      obtain ⟨β', _, he⟩ := (repl_spec hPairDef).mp hy
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      rfl
  have hSmall {α q : V} (hα : α ∈ θ) (hq : q ∈ M ^ α) :
      range q ∈ subsetsBelowCardinality M θ := by
    have hle := hAC.range_cardLE hq
    have hαθ := cardLE_of_subset (hθ.1.transitive _ hα)
    exact (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mpr
      ⟨range_subset_of_mem_function hq, hle.trans hαθ,
        fun h ↦ hθ.2 α hα ⟨hαθ, h.trans hle⟩⟩
  have hVal (α : V) (hα : IsOrdinal α) : v α = g ‘ (range (R α)) := by
    have hs := Replacement.transfiniteRec_spec Step hd ⟨α, hα⟩
    simpa only [v, Step, R] using hs
  have hAll : ∀ α : Ordinal V, α.val ∈ θ → v α.val ∈ M := by
    apply transfinite_induction (P := fun α ↦ α ∈ θ → v α ∈ M) (by definability)
    intro α ih hαθ
    have hm := hRmem α.val (fun β hβ ↦ ih ⟨β, α.ordinal.of_mem hβ⟩
      (Ordinal.lt_def.mpr hβ) (hθ.1.transitive _ hαθ _ hβ))
    rw [hVal α.val α.ordinal]
    exact range_subset_of_mem_function hg _ (value_mem_range hg (hSmall hαθ hm))
  have hMem (α : V) (hα : α ∈ θ) : v α ∈ M := hAll ⟨α, hθ.1.of_mem hα⟩ hα
  let F := graphOfDefinable θ M v hvd
  have hF : F ∈ M ^ θ := graphOfDefinable_mem_function hvd hMem
  have hFV (i : V) (hi : i ∈ θ) : F ‘ i = v i := value_graphOfDefinable hvd hMem hi
  have hImage (i : V) (hi : i ∈ θ) : range (R i) = (F “ i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hjx⟩ := mem_range_iff.mp hx
      obtain ⟨j', hj', he⟩ := (repl_spec hPairDef).mp hjx
      obtain ⟨rfl, rfl⟩ := kpair_iff.mp he
      have hjθ := hθ.1.transitive _ hi _ hj'
      exact mem_image_iff.mpr ⟨j, hj',
        kpair_mem_graphOfDefinable_iff.mpr ⟨hjθ, hMem j hjθ, rfl⟩⟩
    · intro hx
      obtain ⟨j, hj, hjx⟩ := mem_image_iff.mp hx
      obtain ⟨_, _, rfl⟩ := kpair_mem_graphOfDefinable_iff.mp hjx
      exact mem_range_of_kpair_mem ((repl_spec hPairDef).mpr ⟨j, hj, rfl⟩)
  have hSpec (i : V) (hi : i ∈ θ) :
      (F “ i) ∈ subsetsBelowCardinality M θ ∧ F ‘ i = g ‘ (F “ i) := by
    refine ⟨(hImage i hi) ▸ hSmall hi (hRmem i fun j hj ↦ hMem j (hθ.1.transitive _ hi _ hj)), ?_⟩
    rw [hFV i hi, hVal i (hθ.1.of_mem hi), hImage i hi]
  have hNew (i : V) (hi : i ∈ θ) : F ‘ i ∉ (F “ i) :=
    (hSpec i hi).2.symm ▸ hFresh _ (hSpec i hi).1
  refine ⟨F, hF, ?_, hSpec⟩
  intro i j x hix hjx
  have hi := (mem_of_mem_functions hF hix).1
  have hj := (mem_of_mem_functions hF hjx).1
  have : IsOrdinal i := hθ.1.of_mem hi
  have : IsOrdinal j := hθ.1.of_mem hj
  rcases IsOrdinal.mem_trichotomy (α := i) (β := j) with hij | he | hji
  · exact False.elim (hNew j hj
      ((value_eq_of_kpair_mem hF hjx).symm ▸ mem_image_iff.mpr ⟨i, hij, hix⟩))
  · exact he
  · exact False.elim (hNew i hi
      ((value_eq_of_kpair_mem hF hix).symm ▸ mem_image_iff.mpr ⟨j, hji, hjx⟩))

/-- The successor-cardinal specialization of fresh cardinal recursion. -/
theorem exists_fresh_ordinal_sequence (hAC : HasChoice V) {g M κ : V}
    (hg : g ∈ M ^ subsetsBelowCardinality M (hartogs κ))
    (hFresh : ∀ A ∈ subsetsBelowCardinality M (hartogs κ), g ‘ A ∉ A) :
    ∃ F ∈ M ^ hartogs κ, Injective F ∧
      ∀ i ∈ hartogs κ,
        (F “ i) ∈ subsetsBelowCardinality M (hartogs κ) ∧ F ‘ i = g ‘ (F “ i) :=
  exists_fresh_cardinal_sequence hAC (hartogs_isCardinal κ) hg hFresh

/-! ### Prefix branches and continuum-sized almost disjoint families -/

/-- Length-tagged finite initial segments in the countable carrier `finiteOmegaSeqs`. -/
noncomputable def prefixBranch (f : V) : V :=
  {p ∈ (finiteOmegaSeqs : V) ; ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ}

theorem prefixBranch_subset (f : V) : prefixBranch f ⊆ (finiteOmegaSeqs : V) := sep_subset

theorem prefixBranch_node {f n : V} (hf : f ∈ (ω : V) ^ (ω : V)) (hn : n ∈ (ω : V)) :
    ⟨n, f ↾ n⟩ₖ ∈ prefixBranch f :=
  mem_sep_iff.mpr ⟨mem_finiteOmegaSeqs_iff.mpr
    ⟨n, hn, f ↾ n, restrict_mem_function_of_subset hf (IsOrdinal.ω.transitive _ hn), rfl⟩,
    n, hn, rfl⟩

theorem mem_prefixBranch {f p : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    p ∈ prefixBranch f ↔ ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ := by
  constructor
  · exact fun hp ↦ (mem_sep_iff.mp hp).2
  · rintro ⟨n, hn, rfl⟩
    exact prefixBranch_node hf hn

instance prefixBranch.definable : ℒₛₑₜ-function₁[V] prefixBranch := by
  have hd : ℒₛₑₜ-relation[V] (fun A f ↦ ∀ p, p ∈ A ↔
      p ∈ (finiteOmegaSeqs : V) ∧ ∃ n ∈ (ω : V), p = ⟨n, f ↾ n⟩ₖ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = prefixBranch (v 1) ↔ _
  simp only [mem_ext_iff, prefixBranch, mem_sep_iff]

theorem prefixBranch_cardEQ_omega {f : V} (hf : f ∈ (ω : V) ^ (ω : V)) :
    prefixBranch f ≋ (ω : V) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun n : V ↦ ⟨n, f ↾ n⟩ₖ) := by definability
  let e := graphOfDefinable (ω : V) (prefixBranch f) (fun n ↦ ⟨n, f ↾ n⟩ₖ) hDef
  have he : e ∈ (prefixBranch f) ^ (ω : V) :=
    graphOfDefinable_mem_function hDef fun n hn ↦ prefixBranch_node hf hn
  have hi : Injective e := by
    intro n m p hnp hmp
    obtain ⟨_, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hnp
    obtain ⟨_, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hmp
    have hh := congrArg kpair.π₁ (he₁.symm.trans he₂)
    simpa only [kpair.π₁_kpair] using hh
  have hr : range e = prefixBranch f := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro p hp
    obtain ⟨n, hn, rfl⟩ := (mem_prefixBranch hf).mp hp
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr
      ⟨hn, prefixBranch_node hf hn, rfl⟩)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

theorem finiteOmegaSeqs_cardEQ_omega : (finiteOmegaSeqs : V) ≋ (ω : V) :=
  ⟨finiteOmegaSeqs_cardLE_omega,
    (prefixBranch_cardEQ_omega (identity_mem_function (ω : V))).ge.trans
      (cardLE_of_subset (prefixBranch_subset _))⟩

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem restrict_value_eq_of_mem_function {f X Y A i : V}
    (hf : f ∈ Y ^ X) (hA : A ⊆ X) (hi : i ∈ A) : (f ↾ A) ‘ i = f ‘ i := by
  obtain ⟨y, _, hiy⟩ := exists_of_mem_function hf i (hA i hi)
  exact (value_eq_of_kpair_mem (restrict_mem_function_of_subset hf hA)
    (kpair_mem_restrict_iff.mpr ⟨hiy, hi⟩)).trans (value_eq_of_kpair_mem hf hiy).symm

theorem prefixBranch_injective {f g : V} (hf : f ∈ (ω : V) ^ (ω : V))
    (hg : g ∈ (ω : V) ^ (ω : V)) (he : prefixBranch f = prefixBranch g) : f = g := by
  apply function_ext hf hg
  intro i hi y _ hiy
  have hn := ω_succ_closed hi
  have hp := he ▸ prefixBranch_node hf hn
  obtain ⟨m, _, hEq⟩ := (mem_prefixBranch hg).mp hp
  have hmEq := congrArg kpair.π₁ hEq
  simp only [kpair.π₁_kpair] at hmEq
  have hRest := congrArg kpair.π₂ hEq
  simp only [kpair.π₂_kpair, ← hmEq] at hRest
  have hy : ⟨i, y⟩ₖ ∈ g ↾ (succ i) := hRest ▸
    kpair_mem_restrict_iff.mpr ⟨hiy, mem_succ_self i⟩
  exact (kpair_mem_restrict_iff.mp hy).1

theorem prefixBranch_inter_finite {f g : V} (hf : f ∈ (ω : V) ^ (ω : V))
    (hg : g ∈ (ω : V) ^ (ω : V)) (hne : f ≠ g) :
    IsFinite (prefixBranch f ∩ prefixBranch g) := by
  have hDiff : ∃ i ∈ (ω : V), f ‘ i ≠ g ‘ i := by
    by_contra hh
    push Not at hh
    apply hne
    apply function_ext hf hg
    intro i hi y _ hiy
    obtain ⟨z, _, hiz⟩ := exists_of_mem_function hg i hi
    have hyz := (value_eq_of_kpair_mem hf hiy).symm.trans
      ((hh i hi).trans (value_eq_of_kpair_mem hg hiz))
    exact hyz.symm ▸ hiz
  obtain ⟨i, hi, hDiff⟩ := hDiff
  have hBound (p : V) (hp : p ∈ prefixBranch f ∩ prefixBranch g) : kpair.π₁ p ∈ succ i := by
    obtain ⟨hpf, hpg⟩ := mem_inter_iff.mp hp
    obtain ⟨n, hn, rfl⟩ := (mem_prefixBranch hf).mp hpf
    obtain ⟨m, _, he⟩ := (mem_prefixBranch hg).mp hpg
    have hnm := congrArg kpair.π₁ he
    simp only [kpair.π₁_kpair] at hnm
    have hRest := congrArg kpair.π₂ he
    simp only [kpair.π₂_kpair, ← hnm] at hRest
    simp only [kpair.π₁_kpair]
    rcases IsOrdinal.ω.trichotomy n hn i hi with hni | hni | hin
    · exact mem_succ_iff.mpr (Or.inr hni)
    · exact mem_succ_iff.mpr (Or.inl hni)
    · have hh := congrArg (fun v : V ↦ v ‘ i) hRest
      rw [restrict_value_eq_of_mem_function hf (IsOrdinal.ω.transitive _ hn) hin,
        restrict_value_eq_of_mem_function hg (IsOrdinal.ω.transitive _ hn) hin] at hh
      exact (hDiff hh).elim
  have hDef : ℒₛₑₜ-function₁[V] (kpair.π₁ : V → V) := inferInstance
  let e := graphOfDefinable (prefixBranch f ∩ prefixBranch g) (succ i) kpair.π₁ hDef
  have he : e ∈ (succ i) ^ (prefixBranch f ∩ prefixBranch g) :=
    graphOfDefinable_mem_function hDef hBound
  have hInj : Injective e := by
    intro p q n hpn hqn
    obtain ⟨hp, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hpn
    obtain ⟨hq, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hqn
    have hh := he₁.symm.trans he₂
    obtain ⟨j, _, rfl⟩ := (mem_prefixBranch hf).mp (mem_inter_iff.mp hp).1
    obtain ⟨k, _, rfl⟩ := (mem_prefixBranch hf).mp (mem_inter_iff.mp hq).1
    simp only [kpair.π₁_kpair] at hh
    rw [hh]
  exact IsFinite.of_cardLE_mem_ω (ω_succ_closed hi) ⟨e, he, hInj⟩

/-- Almost disjointness for a family of countably infinite subsets of a carrier. -/
def IsCountableAlmostDisjointFamilyOn (A X : V) : Prop :=
  (∀ a ∈ A, a ⊆ X ∧ a ≋ (ω : V)) ∧
    ∀ a ∈ A, ∀ b ∈ A, a ≠ b → IsFinite (a ∩ b)

instance IsCountableAlmostDisjointFamilyOn.definable :
    ℒₛₑₜ-relation[V] IsCountableAlmostDisjointFamilyOn := by
  unfold IsCountableAlmostDisjointFamilyOn
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem binary_function_mem_omega_function {f : V} (hf : f ∈ (2 : V) ^ (ω : V)) :
    f ∈ (ω : V) ^ (ω : V) :=
  mem_function_of_mem_function_of_subset hf (IsOrdinal.ω.transitive _ two_mem_ω)

/-- The family of prefix sets of all binary branches has continuum cardinality. -/
theorem exists_continuum_prefix_family : ∃ B : V,
    B ≋ (2 : V) ^ (ω : V) ∧ IsCountableAlmostDisjointFamilyOn B finiteOmegaSeqs := by
  let X : V := finiteOmegaSeqs
  let B := {a ∈ ℘ X ; ∃ f ∈ (2 : V) ^ (ω : V), a = prefixBranch f}
  have hb (f : V) (hf : f ∈ (2 : V) ^ (ω : V)) : prefixBranch f ∈ B :=
    mem_sep_iff.mpr ⟨mem_power_iff.mpr (prefixBranch_subset f), f, hf, rfl⟩
  let e := graphOfDefinable ((2 : V) ^ (ω : V)) B prefixBranch inferInstance
  have he : e ∈ B ^ ((2 : V) ^ (ω : V)) := graphOfDefinable_mem_function inferInstance hb
  have hi : Injective e := by
    intro f g a hfa hga
    obtain ⟨hf, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hfa
    obtain ⟨hg, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hga
    exact prefixBranch_injective (binary_function_mem_omega_function hf)
      (binary_function_mem_omega_function hg) (he₁.symm.trans he₂)
  have hr : range e = B := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro a ha
    obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp ha
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hf, hb f hf, rfl⟩)
  refine ⟨B, (CardEQ.of_bijective ⟨he, hi, hr⟩).symm, ?_, ?_⟩
  · intro a ha
    obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp ha
    exact ⟨prefixBranch_subset f,
      prefixBranch_cardEQ_omega (binary_function_mem_omega_function hf)⟩
  · intro a ha b hb hab
    obtain ⟨_, f, hf, rfl⟩ := mem_sep_iff.mp ha
    obtain ⟨_, g, hg, rfl⟩ := mem_sep_iff.mp hb
    exact prefixBranch_inter_finite (binary_function_mem_omega_function hf)
      (binary_function_mem_omega_function hg) (fun he ↦ hab (congrArg prefixBranch he))

theorem IsCountableAlmostDisjointFamilyOn.pullback {A X Y e : V}
    (h : IsCountableAlmostDisjointFamilyOn A Y) (he : Bijective e X Y) :
    IsCountableAlmostDisjointFamilyOn (pullbackFamily e X A) X := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_pullbackFamily.mp ha
    exact ⟨sep_subset, (setPullback_cardEQ he (h.1 b hb).1).trans (h.1 b hb).2⟩
  · intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := mem_pullbackFamily.mp ha
    obtain ⟨d, hd, rfl⟩ := mem_pullbackFamily.mp hb
    have hcd : c ≠ d := fun hh ↦ hab (congrArg (setPullback e X) hh)
    have hi : setPullback e X c ∩ setPullback e X d = setPullback e X (c ∩ d) := by
      ext x
      simp only [mem_inter_iff, mem_setPullback]
      tauto
    rw [hi]
    exact (h.2 c hc d hd hcd).of_cardLE
      (setPullback_cardEQ he (fun x hx ↦ (h.1 c hc).1 x (mem_inter_iff.mp hx).1)).le

/-- In `ZF`, there is a continuum-sized almost disjoint family of infinite subsets of `ω`. -/
theorem exists_continuum_almostDisjointFamily : ∃ A : V,
    A ≋ (2 : V) ^ (ω : V) ∧ IsCountableAlmostDisjointFamilyOn A ω := by
  obtain ⟨B, hB, hAD⟩ := exists_continuum_prefix_family (V := V)
  obtain ⟨e, he⟩ := (finiteOmegaSeqs_cardEQ_omega (V := V)).symm.exists_bijective
  exact ⟨pullbackFamily e ω B,
    (pullbackFamily_cardEQ he (fun b hb ↦ (hAD.1 b hb).1)).trans hB, hAD.pullback he⟩

/-! ### Eventually different and small-agreement function families -/

/-- Diagonalize against at most `κ` functions in `κ ^ κ`, avoiding earlier indices at each
coordinate. -/
theorem exists_eventually_different_extension (hAC : HasChoice V) {κ H : V}
    (hκ : IsCardinal κ) (hH : H ⊆ κ ^ κ) (hc : H ≤# κ) :
    ∃ g ∈ κ ^ κ, ∀ f ∈ H, AreAlmostDisjointOn g f κ := by
  obtain ⟨e, he, hi⟩ := hc
  have hev (f : V) (hf : f ∈ H) : e ‘ f ∈ κ :=
    range_subset_of_mem_function he _ (value_mem_range he hf)
  have hAvoid : ∀ ξ ∈ κ, ∃ y ∈ κ, ∀ f ∈ H, e ‘ f ∈ ξ → y ≠ f ‘ ξ := by
    intro ξ hξ
    let B := {f ∈ H ; e ‘ f ∈ ξ}
    have hBH : B ⊆ H := sep_subset
    have her := restrict_mem_function_of_subset he hBH
    have hr : range (e ↾ B) ⊆ ξ := by
      intro y hy
      obtain ⟨f, hfy⟩ := mem_range_iff.mp hy
      obtain ⟨hfOrig, hfB⟩ := kpair_mem_restrict_iff.mp hfy
      exact (value_eq_of_kpair_mem he hfOrig) ▸ (mem_sep_iff.mp hfB).2
    have hBξ : B ≤# ξ := ⟨e ↾ B,
      mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function her) hr,
      fun f g y hfy hgy ↦
        hi f g y (kpair_mem_restrict_iff.mp hfy).1 (kpair_mem_restrict_iff.mp hgy).1⟩
    have hvDef : ℒₛₑₜ-function₁[V] (fun f : V ↦ f ‘ ξ) :=
      Language.DefinableFunction₂.comp (F := value) inferInstance inferInstance
    let v := graphOfDefinable B κ (fun f ↦ f ‘ ξ) hvDef
    have hv : v ∈ κ ^ B := graphOfDefinable_mem_function hvDef fun f hf ↦
      range_subset_of_mem_function (hH f (hBH f hf)) _
        (value_mem_range (hH f (hBH f hf)) hξ)
    have hRange : range v ≤# ξ := (hAC.range_cardLE hv).trans hBξ
    have hex : ∃ y ∈ κ, y ∉ range v := by
      by_contra hn
      push Not at hn
      exact hκ.2 ξ hξ ⟨cardLE_of_subset (hκ.1.transitive _ hξ),
        (cardLE_of_subset hn).trans hRange⟩
    obtain ⟨y, hy, hny⟩ := hex
    refine ⟨y, hy, fun f hf hef hyf ↦ hny (mem_range_of_kpair_mem (x := f) ?_)⟩
    exact kpair_mem_graphOfDefinable_iff.mpr ⟨mem_sep_iff.mpr ⟨hf, hef⟩, hy, hyf⟩
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation κ κ
    (fun ξ y ↦ ∀ f ∈ H, e ‘ f ∈ ξ → y ≠ f ‘ ξ) (by definability) hAvoid
  exact ⟨g, hg, fun f hf ↦ ⟨hκ.1, mem_function_range_of_mem_function hg,
    mem_function_range_of_mem_function (hH f hf), e ‘ f, hev f hf,
    fun ξ hξ hef ↦ hgs ξ hξ f hf hef⟩⟩

theorem AreAlmostDisjointOn.ne_of_limit {f g κ : V} (h : AreAlmostDisjointOn f g κ)
    (hl : IsLimitOrdinal κ) : f ≠ g := by
  intro he
  obtain ⟨β, hβ, hTail⟩ := h.2.2.2
  exact hTail (succ β) (hl.succ_mem hβ) (mem_succ_self β) (he ▸ rfl)

/-- The set of coordinates in `κ` where two functions agree. -/
noncomputable def functionAgreementSet (f g κ : V) : V := {ξ ∈ κ ; f ‘ ξ = g ‘ ξ}

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem mem_functionAgreementSet {f g κ ξ : V} :
    ξ ∈ functionAgreementSet f g κ ↔ ξ ∈ κ ∧ f ‘ ξ = g ‘ ξ := mem_sep_iff

instance functionAgreementSet.definable : ℒₛₑₜ-function₃[V] functionAgreementSet := by
  have hd : ℒₛₑₜ-relation₄[V] (fun A f g κ ↦ ∀ ξ, ξ ∈ A ↔ ξ ∈ κ ∧ f ‘ ξ = g ‘ ξ) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = functionAgreementSet (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_functionAgreementSet]

theorem AreAlmostDisjointOn.agreement_cardLT {f g κ : V} (h : AreAlmostDisjointOn f g κ)
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) : functionAgreementSet f g κ <# κ := by
  obtain ⟨β, hβ, hTail⟩ := h.2.2.2
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  have hsub : functionAgreementSet f g κ ⊆ succ β := by
    intro ξ hξ
    obtain ⟨hξκ, he⟩ := mem_functionAgreementSet.mp hξ
    rcases hκ.1.trichotomy ξ hξκ β hβ with hlt | heq | hgt
    · exact mem_succ_iff.mpr (Or.inr hlt)
    · exact mem_succ_iff.mpr (Or.inl heq)
    · exact (hTail ξ hξκ hgt he).elim
  refine ⟨cardLE_of_subset (fun ξ hξ ↦ (mem_functionAgreementSet.mp hξ).1), ?_⟩
  intro hc
  exact hκ.2 (succ β) (hl.succ_mem hβ)
    ⟨cardLE_of_subset (hκ.1.transitive _ (hl.succ_mem hβ)), hc.trans (cardLE_of_subset hsub)⟩

/-- A `κ⁺`-sized family of eventually different self-maps of any infinite cardinal `κ`. -/
theorem exists_successor_eventuallyDifferentFamily (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃ H, H ⊆ κ ^ κ ∧ H ≋ hartogs κ ∧ IsAlmostDisjointFamilyOn H κ := by
  let M := κ ^ κ
  let θ := hartogs κ
  have hθ : IsCardinal θ := hartogs_isCardinal _
  have hl := isLimitOrdinal_of_isCardinal_of_ω_subset hκ hω
  let D := subsetsBelowCardinality M θ
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D M
    (fun H f ↦ ∀ h ∈ H, AreAlmostDisjointOn f h κ) (by definability) fun H hH ↦ by
      have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hθ).mp hH
      exact exists_eventually_different_extension hAC hκ hh.1 (hAC.cardLE_of_cardLT_hartogs hh.2)
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_cardinal_sequence hAC hθ hg
    fun H hH hh ↦ (hgs H hH _ hh).ne_of_limit hl rfl
  have hPairs (i : V) (hi : i ∈ θ) (j : V) (hj : j ∈ θ) (hij : i ∈ j) :
      AreAlmostDisjointOn (F ‘ j) (F ‘ i) κ := by
    obtain ⟨f, _, hif⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hif).symm ▸
      mem_image_iff.mpr ⟨i, hij, hif⟩
    rw [(hStep j hj).2]
    exact hgs _ (hStep j hj).1 _ hm
  refine ⟨range F, range_subset_of_mem_function hF,
    (CardEQ.of_bijective ⟨mem_function_range_of_mem_function hF, hInj, rfl⟩).symm,
    hκ.1, ?_, ?_⟩
  · intro f hf
    exact mem_function_range_of_mem_function (range_subset_of_mem_function hF f hf)
  · intro f hf h hh hfh
    obtain ⟨i, hif⟩ := mem_range_iff.mp hf
    obtain ⟨j, hjh⟩ := mem_range_iff.mp hh
    have hi := (mem_of_mem_functions hF hif).1
    have hj := (mem_of_mem_functions hF hjh).1
    have hvf := value_eq_of_kpair_mem hF hif
    have hvh := value_eq_of_kpair_mem hF hjh
    rcases hθ.1.trichotomy i hi j hj with hij | he | hji
    · simpa only [hvf, hvh] using (hPairs i hi j hj hij).symm
    · exact (hfh (hvf.symm.trans (he ▸ hvh))).elim
    · simpa only [hvf, hvh] using hPairs j hj i hi hji

/-- A `κ⁺`-sized family of functions in `κ ^ κ` with pairwise agreement of size `< κ`. -/
theorem exists_successor_smallAgreementFamily (hAC : HasChoice V) {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) :
    ∃ H, H ⊆ κ ^ κ ∧ H ≋ hartogs κ ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → functionAgreementSet f g κ <# κ := by
  obtain ⟨H, hH, hSize, hAD⟩ := exists_successor_eventuallyDifferentFamily hAC hκ hω
  exact ⟨H, hH, hSize, fun f hf g hg hne ↦ (hAD.2.2 f hf g hg hne).agreement_cardLT hκ hω⟩

/-! ### The uncountable $\Delta$-system lemma -/

/-- A $\Delta$-system (sunflower) with root `r`: distinct members intersect in `r`. -/
def IsDeltaSystem (H r : V) : Prop :=
  ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∩ b = r

instance IsDeltaSystem.definable : ℒₛₑₜ-relation[V] IsDeltaSystem := by
  unfold IsDeltaSystem
  definability

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem IsDeltaSystem.of_subset {H K r : V} (h : IsDeltaSystem H r) (hKH : K ⊆ H) :
    IsDeltaSystem K r := fun a ha b hb hn ↦ h a (hKH a ha) b (hKH b hb) hn

/-- The subfamily of `A` consisting of sets of exact cardinality `n`. -/
noncomputable def finiteSizeSlice (A n : V) : V := {a ∈ A ; a ≋ n}

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem mem_finiteSizeSlice {a A n : V} :
    a ∈ finiteSizeSlice A n ↔ a ∈ A ∧ a ≋ n := mem_sep_iff

instance finiteSizeSlice.definable : ℒₛₑₜ-function₂[V] finiteSizeSlice := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A n ↦ ∀ a, a ∈ B ↔ a ∈ A ∧ a ≋ n) := by definability
  apply hd.of_iff
  intro v
  change v 0 = finiteSizeSlice (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_finiteSizeSlice]

/-- The subfamily of `A` consisting of members containing `x`. -/
noncomputable def pointFamily (A x : V) : V := {a ∈ A ; x ∈ a}

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem mem_pointFamily {a A x : V} : a ∈ pointFamily A x ↔ a ∈ A ∧ x ∈ a := mem_sep_iff

instance pointFamily.definable : ℒₛₑₜ-function₂[V] pointFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A x ↦ ∀ a, a ∈ B ↔ a ∈ A ∧ x ∈ a) := by definability
  apply hd.of_iff
  intro v
  change v 0 = pointFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_pointFamily]

/-- A countable, set-coded cover by countable sets has countable union under `AC`. -/
theorem HasChoice.countable_of_indexed_cover (hAC : HasChoice V) {A I e Y : V}
    (hI : I ≤# (ω : V)) (he : e ∈ Y ^ I)
    (hEach : ∀ i ∈ I, e ‘ i ≤# (ω : V)) (hCover : A ⊆ ⋃ˢ range e) : A ≤# (ω : V) := by
  apply (cardLE_of_subset hCover).trans
  apply hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _)
    (range_cardLE_omega_of_mem_function_of_cardLE_omega he hI)
  intro B hB
  obtain ⟨i, hiB⟩ := mem_range_iff.mp hB
  have hi := (mem_of_mem_functions he hiB).1
  exact (value_eq_of_kpair_mem he hiB) ▸ hEach i hi

theorem exists_uncountable_finiteSizeSlice (hAC : HasChoice V) {A : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a) :
    ∃ n ∈ (ω : V), ¬ finiteSizeSlice A n ≤# (ω : V) := by
  by_contra hn
  push Not at hn
  have hDef : ℒₛₑₜ-function₁[V] (fun n ↦ finiteSizeSlice A n) :=
    Language.DefinableFunction₂.comp (F := finiteSizeSlice) inferInstance inferInstance
  let e := graphOfDefinable (ω : V) (℘ A) (fun n ↦ finiteSizeSlice A n) hDef
  have hMap : ∀ n ∈ (ω : V), finiteSizeSlice A n ∈ ℘ A :=
    fun _ _ ↦ mem_power_iff.mpr fun _ ha ↦ (mem_finiteSizeSlice.mp ha).1
  have he : e ∈ (℘ A) ^ (ω : V) := graphOfDefinable_mem_function hDef hMap
  have hv (n : V) (hn' : n ∈ (ω : V)) : e ‘ n = finiteSizeSlice A n :=
    value_graphOfDefinable hDef hMap hn'
  apply hA
  apply hAC.countable_of_indexed_cover (CardLE.refl _) he
    (fun n h ↦ by rw [hv n h]; exact hn n h)
  intro a ha
  obtain ⟨n, hn', han⟩ := hFin a ha
  exact mem_sUnion_iff.mpr ⟨finiteSizeSlice A n,
    mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hn', hMap n hn', rfl⟩),
    mem_finiteSizeSlice.mpr ⟨ha, han⟩⟩

/-- Only countably many members can meet a countable set when all point families are countable. -/
theorem countable_meeting_family (hAC : HasChoice V) {A U : V}
    (hU : U ≤# (ω : V)) (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) :
    {a ∈ A ; ∃ x ∈ U, x ∈ a} ≤# (ω : V) := by
  have hDef : ℒₛₑₜ-function₁[V] (fun x ↦ pointFamily A x) :=
    Language.DefinableFunction₂.comp (F := pointFamily) inferInstance inferInstance
  let e := graphOfDefinable U (℘ A) (fun x ↦ pointFamily A x) hDef
  have hMap : ∀ x ∈ U, pointFamily A x ∈ ℘ A :=
    fun _ _ ↦ mem_power_iff.mpr fun _ ha ↦ (mem_pointFamily.mp ha).1
  have he : e ∈ (℘ A) ^ U := graphOfDefinable_mem_function hDef hMap
  apply hAC.countable_of_indexed_cover hU he
    (fun x hx ↦ (value_graphOfDefinable hDef hMap hx).symm ▸ hPoints x)
  intro a ha
  obtain ⟨haA, x, hx, hxa⟩ := mem_sep_iff.mp ha
  exact mem_sUnion_iff.mpr ⟨pointFamily A x,
    mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨hx, hMap x hx, rfl⟩),
    mem_pointFamily.mpr ⟨haA, hxa⟩⟩

/-- The family obtained by deleting `x` from each member of `A`. -/
noncomputable def deletedPointFamily (A x : V) : V :=
  repl (fun a ↦ a \ {x}) (by definability) A

@[simp] theorem mem_deletedPointFamily {A x b : V} :
    b ∈ deletedPointFamily A x ↔ ∃ a ∈ A, b = a \ {x} := by
  simp only [deletedPointFamily, repl_spec]

instance deletedPointFamily.definable : ℒₛₑₜ-function₂[V] deletedPointFamily := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A x ↦ ∀ b, b ∈ B ↔ ∃ a ∈ A, b = a \ {x}) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = deletedPointFamily (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_deletedPointFamily]

theorem insert_deleted_point {a x : V} (hx : x ∈ a) : insert x (a \ {x}) = a := by
  ext y
  simp only [mem_insert, mem_sdiff_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨hy, _⟩)
    · exact hx
    · exact hy
  · intro hy
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ⟨hy, he⟩

theorem deletedPointFamily_cardEQ {A x : V} (hx : ∀ a ∈ A, x ∈ a) :
    deletedPointFamily A x ≋ A := by
  have hDef : ℒₛₑₜ-function₁[V] (fun a : V ↦ a \ {x}) := by definability
  have hMap : ∀ a ∈ A, a \ {x} ∈ deletedPointFamily A x :=
    fun a ha ↦ mem_deletedPointFamily.mpr ⟨a, ha, rfl⟩
  let e := graphOfDefinable A (deletedPointFamily A x) (fun a ↦ a \ {x}) hDef
  have he : e ∈ (deletedPointFamily A x) ^ A := graphOfDefinable_mem_function hDef hMap
  have hi : Injective e := by
    intro a b c hac hbc
    obtain ⟨ha, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hac
    obtain ⟨hb, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hbc
    have hh := congrArg (insert x) (he₁.symm.trans he₂)
    simpa only [insert_deleted_point (hx a ha), insert_deleted_point (hx b hb)] using hh
  have hr : range e = deletedPointFamily A x := by
    apply subset_antisymm (range_subset_of_mem_function he)
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_deletedPointFamily.mp hb
    exact mem_range_of_kpair_mem (kpair_mem_graphOfDefinable_iff.mpr ⟨ha, hMap a ha, rfl⟩)
  exact (CardEQ.of_bijective ⟨he, hi, hr⟩).symm

/-- Reinsert the common point `x` after applying induction to the deleted family. -/
theorem lift_deleted_deltaSystem {A x K r : V}
    (hx : ∀ a ∈ A, x ∈ a) (hK : K ⊆ deletedPointFamily A x)
    (hUn : ¬ K ≤# (ω : V)) (hDelta : IsDeltaSystem K r) :
    ∃ H, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H (insert x r) := by
  have hInto (b : V) (hb : b ∈ K) : insert x b ∈ A := by
    obtain ⟨a, ha, rfl⟩ := mem_deletedPointFamily.mp (hK b hb)
    simpa only [insert_deleted_point (hx a ha)] using ha
  have hNot (b : V) (hb : b ∈ K) : x ∉ b := by
    obtain ⟨a, _, rfl⟩ := mem_deletedPointFamily.mp (hK b hb)
    intro hh
    exact (mem_sdiff_iff.mp hh).2 (mem_singleton_iff.mpr rfl)
  have hDelete (b : V) (hb : b ∈ K) : (insert x b) \ {x} = b := by
    ext y
    simp only [mem_sdiff_iff, mem_insert, mem_singleton_iff]
    constructor
    · rintro ⟨he | hy, hn⟩
      · exact (hn he).elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, fun he ↦ hNot b hb (he ▸ hy)⟩
  have hDef : ℒₛₑₜ-function₁[V] (insert x) := by definability
  let e := graphOfDefinable K A (insert x) hDef
  have he : e ∈ A ^ K := graphOfDefinable_mem_function hDef hInto
  have hi : Injective e := by
    intro a b c hac hbc
    obtain ⟨ha, _, he₁⟩ := kpair_mem_graphOfDefinable_iff.mp hac
    obtain ⟨hb, _, he₂⟩ := kpair_mem_graphOfDefinable_iff.mp hbc
    have hh := congrArg (fun z : V ↦ z \ {x}) (he₁.symm.trans he₂)
    simpa only [hDelete a ha, hDelete b hb] using hh
  refine ⟨range e, range_subset_of_mem_function he,
    fun hc ↦ hUn ((show K ≤# range e from
      ⟨e, mem_function_range_of_mem_function he, hi⟩).trans hc), ?_⟩
  intro a ha b hb hab
  obtain ⟨c, hca⟩ := mem_range_iff.mp ha
  obtain ⟨d, hdb⟩ := mem_range_iff.mp hb
  obtain ⟨hc, _, hca'⟩ := kpair_mem_graphOfDefinable_iff.mp hca
  obtain ⟨hd, _, hdb'⟩ := kpair_mem_graphOfDefinable_iff.mp hdb
  have hcd : c ≠ d := fun hh ↦ hab (hca'.trans ((congrArg (insert x) hh).trans hdb'.symm))
  rw [hca', hdb', ← hDelta c hc d hd hcd]
  ext y
  simp only [mem_inter_iff, mem_insert]
  tauto

theorem exists_disjoint_fresh_member (hAC : HasChoice V) {A H : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a)
    (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) (hHA : H ⊆ A) (hH : H ≤# (ω : V)) :
    ∃ a ∈ A, a ∉ H ∧ ∀ b ∈ H, a ∩ b = ∅ := by
  have hU := hAC.sUnion_cardLE_of_bound isCardinal_ω (subset_refl _) hH
    (fun a ha ↦ (hFin a (hHA a ha)).cardLE_of_omega_subset (subset_refl _))
  let B := {a ∈ A ; ∃ x ∈ ⋃ˢ H, x ∈ a}
  have hB : B ≤# (ω : V) := countable_meeting_family hAC hU hPoints
  have hBad := hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hH hB
  have hex : ∃ a ∈ A, a ∉ H ∪ B := by
    by_contra hh
    push Not at hh
    exact hA ((cardLE_of_subset hh).trans hBad)
  obtain ⟨a, ha, hn⟩ := hex
  refine ⟨a, ha, fun hh ↦ hn (mem_union_iff.mpr (Or.inl hh)), ?_⟩
  intro b hb
  apply subset_empty_iff_eq_empty.mp
  intro x hx
  obtain ⟨hxa, hxb⟩ := mem_inter_iff.mp hx
  exact (hn (mem_union_iff.mpr (Or.inr (mem_sep_iff.mpr
    ⟨ha, x, mem_sUnion_iff.mpr ⟨b, hb, hxb⟩, hxa⟩)))).elim

/-- The sparse case of the $\Delta$-system lemma, by fresh recursion through $\omega_1$. -/
theorem exists_uncountable_disjoint_subfamily (hAC : HasChoice V) {A : V}
    (hA : ¬ A ≤# (ω : V)) (hFin : ∀ a ∈ A, IsFinite a)
    (hPoints : ∀ x, pointFamily A x ≤# (ω : V)) :
    ∃ H, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H ∅ := by
  let κ := hartogs (ω : V)
  have hκ : IsCardinal κ := hartogs_isCardinal _
  let D := subsetsBelowCardinality A κ
  obtain ⟨g, hg, hgs⟩ := hAC.select_definable_relation D A
    (fun H a ↦ a ∉ H ∧ ∀ b ∈ H, a ∩ b = ∅) (by definability) fun H hH ↦ by
      have hh := (mem_subsetsBelowCardinality_iff_of_isCardinal hκ).mp hH
      exact exists_disjoint_fresh_member hAC hA hFin hPoints hh.1
        (hAC.cardLE_of_cardLT_hartogs hh.2)
  obtain ⟨F, hF, hInj, hStep⟩ := exists_fresh_cardinal_sequence hAC hκ hg
    fun H hH ↦ (hgs H hH).1
  have hPairs (i : V) (hi : i ∈ κ) (j : V) (hj : j ∈ κ) (hij : i ∈ j) :
      (F ‘ j) ∩ (F ‘ i) = ∅ := by
    obtain ⟨a, _, hia⟩ := exists_of_mem_function hF i hi
    have hm : F ‘ i ∈ (F “ j) := (value_eq_of_kpair_mem hF hia).symm ▸
      mem_image_iff.mpr ⟨i, hij, hia⟩
    rw [(hStep j hj).2]
    exact (hgs _ (hStep j hj).1).2 _ hm
  refine ⟨range F, range_subset_of_mem_function hF, ?_, ?_⟩
  · intro hc
    exact hartogs_not_cardLE (ω : V)
      ((show κ ≤# range F from ⟨F, mem_function_range_of_mem_function hF, hInj⟩).trans hc)
  · intro a ha b hb hab
    obtain ⟨i, hia⟩ := mem_range_iff.mp ha
    obtain ⟨j, hjb⟩ := mem_range_iff.mp hb
    have hi := (mem_of_mem_functions hF hia).1
    have hj := (mem_of_mem_functions hF hjb).1
    have hva := value_eq_of_kpair_mem hF hia
    have hvb := value_eq_of_kpair_mem hF hjb
    rcases hκ.1.trichotomy i hi j hj with hij | he | hji
    · have hh := hPairs i hi j hj hij
      rw [hva, hvb] at hh
      simpa only [inter_comm] using hh
    · exact (hab (hva.symm.trans (he ▸ hvb))).elim
    · have hh := hPairs j hj i hi hji
      simpa only [hva, hvb] using hh

/-- Fixed finite-size induction for the uncountable $\Delta$-system lemma. -/
theorem exists_uncountable_deltaSystem_fixedSize (hAC : HasChoice V) {n : V}
    (hn : n ∈ (ω : V)) :
    ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
      ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
  have hall : ∀ n ∈ (ω : V), ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
      ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
    apply naturalNumber_induction
      (P := fun n ↦ ∀ A : V, (∀ a ∈ A, a ≋ n) → ¬ A ≤# (ω : V) →
        ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r) (by definability)
    · intro A hSize hUn
      have hsub : A ⊆ ({∅} : V) := by
        intro a ha
        apply mem_singleton_iff.mpr
        apply subset_empty_iff_eq_empty.mp
        intro x hx
        obtain ⟨f, hf, _⟩ := (hSize a ha).le
        obtain ⟨y, hy, _⟩ := exists_of_mem_function hf x hx
        simp only [zero_def, not_mem_empty] at hy
      exact (hUn ((cardLE_of_subset hsub).trans
        ((IsFinite.singleton _).cardLE_of_omega_subset (subset_refl _)))).elim
    · intro n hn ih A hSize hUn
      by_cases hRich : ∃ x, ¬ pointFamily A x ≤# (ω : V)
      · obtain ⟨x, hxUn⟩ := hRich
        let B := pointFamily A x
        have hBA : B ⊆ A := fun a ha ↦ (mem_pointFamily.mp ha).1
        have hx : ∀ a ∈ B, x ∈ a := fun a ha ↦ (mem_pointFamily.mp ha).2
        have hDUn : ¬ deletedPointFamily B x ≤# (ω : V) :=
          fun hh ↦ hxUn ((deletedPointFamily_cardEQ hx).ge.trans hh)
        have hDSize : ∀ b ∈ deletedPointFamily B x, b ≋ n := by
          intro b hb
          obtain ⟨a, ha, rfl⟩ := mem_deletedPointFamily.mp hb
          exact sdiff_singleton_cardEQ_of_finite_succ (hSize a (hBA a ha)) (hx a ha)
        obtain ⟨K, r, hK, hKUn, hDelta⟩ := ih (deletedPointFamily B x) hDSize hDUn
        obtain ⟨H, hH, hHUn, hDeltaH⟩ := lift_deleted_deltaSystem hx hK hKUn hDelta
        exact ⟨H, insert x r, subset_trans hH hBA, hHUn, hDeltaH⟩
      · have hPoints : ∀ x, pointFamily A x ≤# (ω : V) := by
          simpa only [not_exists, not_not] using hRich
        obtain ⟨H, hH, hHUn, hDelta⟩ := exists_uncountable_disjoint_subfamily hAC hUn
          (fun a ha ↦ ⟨succ n, ω_succ_closed hn, hSize a ha⟩) hPoints
        exact ⟨H, ∅, hH, hHUn, hDelta⟩
  exact hall n hn

/-- Every uncountable family of finite sets contains an uncountable $\Delta$-system
(sunflower), under explicit object-level choice. -/
theorem exists_uncountable_deltaSystem (hAC : HasChoice V) {A : V}
    (hFin : ∀ a ∈ A, IsFinite a) (hUn : ¬ A ≤# (ω : V)) :
    ∃ H r, H ⊆ A ∧ ¬ H ≤# (ω : V) ∧ IsDeltaSystem H r := by
  obtain ⟨n, hn, hSlice⟩ := exists_uncountable_finiteSizeSlice hAC hUn hFin
  obtain ⟨H, r, hH, hHUn, hDelta⟩ := exists_uncountable_deltaSystem_fixedSize hAC hn
    (finiteSizeSlice A n) (fun a ha ↦ (mem_finiteSizeSlice.mp ha).2) hSlice
  exact ⟨H, r, subset_trans hH (fun a ha ↦ (mem_finiteSizeSlice.mp ha).1), hHUn, hDelta⟩

end FFL.FirstOrder.SetTheory
