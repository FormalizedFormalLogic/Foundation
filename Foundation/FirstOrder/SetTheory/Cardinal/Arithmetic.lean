module

public import Foundation.FirstOrder.SetTheory.Cardinal.Basic

/-!
# Hessenberg's theorem and cardinal arithmetic

This file proves Hessenberg's theorem (`(κ ×ˢ κ) ≋ κ` for every infinite cardinal `κ`) via
Gödel's canonical well-ordering of ordinal pairs, defines cardinal addition `cardAdd` and
cardinal multiplication `cardMul`, and establishes their absorption laws for infinite cardinals.

## References

- [Sch14, Chapter 1]
- [Jec03, Chapter 3]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

section Z

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Ordinal maximum and Gödel's canonical well-ordering of ordinal pairs -/

lemma union_eq_right_of_subset {x y : V} (h : x ⊆ y) : x ∪ y = y := by
  ext z; simp only [mem_union_iff]; exact ⟨fun hz ↦ hz.elim (h z) id, Or.inr⟩

lemma union_eq_left_of_subset {x y : V} (h : y ⊆ x) : x ∪ y = x := by
  ext z; simp only [mem_union_iff]; exact ⟨fun hz ↦ hz.elim id (h z), Or.inl⟩

lemma IsOrdinal.union {α β : V} [hα : IsOrdinal α] [hβ : IsOrdinal β] : IsOrdinal (α ∪ β) := by
  rcases IsOrdinal.subset_or_supset α β with h | h
  · rwa [union_eq_right_of_subset h]
  · rwa [union_eq_left_of_subset h]

/-- Gödel's canonical well-ordering on `κ ×ˢ κ`: compare `(a ∪ b, a, b)` lexicographically. -/
noncomputable def godelRel (κ : V) : V :=
  {p ∈ (κ ×ˢ κ) ×ˢ (κ ×ˢ κ) ;
    ∃ a₁ b₁ a₂ b₂, p = ⟨⟨a₁, b₁⟩ₖ, ⟨a₂, b₂⟩ₖ⟩ₖ ∧
      ((a₁ ∪ b₁) ∈ (a₂ ∪ b₂) ∨
        ((a₁ ∪ b₁) = (a₂ ∪ b₂) ∧ (a₁ ∈ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ b₂))))}

@[simp] lemma kpair_mem_godelRel_iff {κ a₁ b₁ a₂ b₂ : V} :
    ⟨⟨a₁, b₁⟩ₖ, ⟨a₂, b₂⟩ₖ⟩ₖ ∈ godelRel κ ↔
      a₁ ∈ κ ∧ b₁ ∈ κ ∧ a₂ ∈ κ ∧ b₂ ∈ κ ∧
      ((a₁ ∪ b₁) ∈ (a₂ ∪ b₂) ∨
        ((a₁ ∪ b₁) = (a₂ ∪ b₂) ∧ (a₁ ∈ a₂ ∨ (a₁ = a₂ ∧ b₁ ∈ b₂)))) := by
  simp [godelRel, and_assoc]

lemma godelRel_isStrictLinearOrderOn {κ : V} [hκ : IsOrdinal κ] :
    IsStrictLinearOrderOn (godelRel κ) (κ ×ˢ κ) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro p hp hpp
    obtain ⟨a, _, b, _, rfl⟩ := mem_prod_iff.mp hp
    rcases (kpair_mem_godelRel_iff.mp hpp).2.2.2.2 with hlt | ⟨_, hlt | ⟨_, hlt⟩⟩ <;>
      exact mem_irrefl _ hlt
  · intro p hp q hq r hr hpq hqr
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hq
    obtain ⟨a₃, ha₃, b₃, hb₃, rfl⟩ := mem_prod_iff.mp hr
    have : IsOrdinal a₁ := IsOrdinal.of_mem ha₁
    have : IsOrdinal b₁ := IsOrdinal.of_mem hb₁
    have : IsOrdinal a₂ := IsOrdinal.of_mem ha₂
    have : IsOrdinal b₂ := IsOrdinal.of_mem hb₂
    have : IsOrdinal a₃ := IsOrdinal.of_mem ha₃
    have : IsOrdinal b₃ := IsOrdinal.of_mem hb₃
    have : IsOrdinal (a₃ ∪ b₃) := IsOrdinal.union
    refine kpair_mem_godelRel_iff.mpr ⟨ha₁, hb₁, ha₃, hb₃, ?_⟩
    rcases (kpair_mem_godelRel_iff.mp hpq).2.2.2.2 with h1 | ⟨he1, h1 | ⟨rfl, h1⟩⟩ <;>
    rcases (kpair_mem_godelRel_iff.mp hqr).2.2.2.2 with h2 | ⟨he2, h2 | ⟨rfl, h2⟩⟩
    · exact Or.inl (IsTransitive.mem_trans IsOrdinal.toIsTransitive h1 h2)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he2 ▸ h1)
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2,
        Or.inl (IsTransitive.mem_trans IsOrdinal.toIsTransitive h1 h2)⟩
    · exact Or.inr ⟨he1.trans he2, Or.inl h1⟩
    · exact Or.inl (he1.symm ▸ h2)
    · exact Or.inr ⟨he1.trans he2, Or.inl h2⟩
    · exact Or.inr ⟨he1.trans he2,
        Or.inr ⟨rfl, IsTransitive.mem_trans IsOrdinal.toIsTransitive h1 h2⟩⟩
  · intro p hp q hq
    obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨a₂, ha₂, b₂, hb₂, rfl⟩ := mem_prod_iff.mp hq
    have : IsOrdinal a₁ := IsOrdinal.of_mem ha₁
    have : IsOrdinal b₁ := IsOrdinal.of_mem hb₁
    have : IsOrdinal a₂ := IsOrdinal.of_mem ha₂
    have : IsOrdinal b₂ := IsOrdinal.of_mem hb₂
    have : IsOrdinal (a₁ ∪ b₁) := IsOrdinal.union
    have : IsOrdinal (a₂ ∪ b₂) := IsOrdinal.union
    rcases IsOrdinal.mem_trichotomy (a₁ ∪ b₁) (a₂ ∪ b₂) with hlt | hEq | hgt
    · exact Or.inl (kpair_mem_godelRel_iff.mpr ⟨ha₁, hb₁, ha₂, hb₂, Or.inl hlt⟩)
    · rcases IsOrdinal.mem_trichotomy a₁ a₂ with hlt | rfl | hgt
      · exact Or.inl (kpair_mem_godelRel_iff.mpr ⟨ha₁, hb₁, ha₂, hb₂, Or.inr ⟨hEq, Or.inl hlt⟩⟩)
      · rcases IsOrdinal.mem_trichotomy b₁ b₂ with hlt | rfl | hgt
        · exact Or.inl (kpair_mem_godelRel_iff.mpr
            ⟨ha₁, hb₁, ha₂, hb₂, Or.inr ⟨hEq, Or.inr ⟨rfl, hlt⟩⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (kpair_mem_godelRel_iff.mpr
            ⟨ha₂, hb₂, ha₁, hb₁, Or.inr ⟨hEq.symm, Or.inr ⟨rfl, hgt⟩⟩⟩))
      · exact Or.inr (Or.inr (kpair_mem_godelRel_iff.mpr
          ⟨ha₂, hb₂, ha₁, hb₁, Or.inr ⟨hEq.symm, Or.inl hgt⟩⟩))
    · exact Or.inr (Or.inr (kpair_mem_godelRel_iff.mpr ⟨ha₂, hb₂, ha₁, hb₁, Or.inl hgt⟩))

lemma godelRel_isWellOrderOn {κ : V} [hκ : IsOrdinal κ] :
    IsWellOrderOn (godelRel κ) (κ ×ˢ κ) := by
  refine ⟨godelRel_isStrictLinearOrderOn, fun A hA hAne ↦ ?_⟩
  let M : V := {m ∈ κ ; ∃ a ∈ κ, ∃ b ∈ κ, a ∪ b = m ∧ ⟨a, b⟩ₖ ∈ A}
  obtain ⟨p₀, hp₀A⟩ := hAne.nonempty
  obtain ⟨a₀, ha₀, b₀, hb₀, rfl⟩ := mem_prod_iff.mp (hA p₀ hp₀A)
  have hm₀κ : a₀ ∪ b₀ ∈ κ := by
    have : IsOrdinal a₀ := IsOrdinal.of_mem ha₀
    have : IsOrdinal b₀ := IsOrdinal.of_mem hb₀
    rcases IsOrdinal.subset_or_supset a₀ b₀ with h | h
    · rwa [union_eq_right_of_subset h]
    · rwa [union_eq_left_of_subset h]
  have hMne : IsNonempty M := ⟨a₀ ∪ b₀, mem_sep_iff.mpr ⟨hm₀κ, a₀, ha₀, b₀, hb₀, rfl, hp₀A⟩⟩
  obtain ⟨m, hmM, hminM⟩ := wellOrderOn_memRelOn.2 M sep_subset hMne
  obtain ⟨hmκ, a₁, ha₁, b₁, hb₁, h1eq, h1A⟩ := mem_sep_iff.mp hmM
  let A₁ : V := {a ∈ κ ; ∃ b ∈ κ, a ∪ b = m ∧ ⟨a, b⟩ₖ ∈ A}
  have hA₁ne : IsNonempty A₁ := ⟨a₁, mem_sep_iff.mpr ⟨ha₁, b₁, hb₁, h1eq, h1A⟩⟩
  obtain ⟨am, hamA₁, hminA⟩ := wellOrderOn_memRelOn.2 A₁ sep_subset hA₁ne
  obtain ⟨hamκ, b₂, hb₂, h2eq, h2A⟩ := mem_sep_iff.mp hamA₁
  let A₂ : V := {b ∈ κ ; am ∪ b = m ∧ ⟨am, b⟩ₖ ∈ A}
  have hA₂ne : IsNonempty A₂ := ⟨b₂, mem_sep_iff.mpr ⟨hb₂, h2eq, h2A⟩⟩
  obtain ⟨bm, hbmA₂, hminB⟩ := wellOrderOn_memRelOn.2 A₂ sep_subset hA₂ne
  obtain ⟨hbmκ, hmeq, hmA⟩ := mem_sep_iff.mp hbmA₂
  refine ⟨⟨am, bm⟩ₖ, hmA, fun p hpA ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp (hA p hpA)
  have habκ : a ∪ b ∈ κ := by
    have : IsOrdinal a := IsOrdinal.of_mem ha
    have : IsOrdinal b := IsOrdinal.of_mem hb
    rcases IsOrdinal.subset_or_supset a b with h | h
    · rwa [union_eq_right_of_subset h]
    · rwa [union_eq_left_of_subset h]
  rcases hminM (a ∪ b) (mem_sep_iff.mpr ⟨habκ, a, ha, b, hb, rfl, hpA⟩) with habEq | hmlt
  · rcases hminA a (mem_sep_iff.mpr ⟨ha, b, hb, habEq, hpA⟩) with rfl | halt
    · rcases hminB b (mem_sep_iff.mpr ⟨hb, habEq, hpA⟩) with rfl | hblt
      · exact Or.inl rfl
      · exact Or.inr (kpair_mem_godelRel_iff.mpr
          ⟨hamκ, hbmκ, ha, hb, Or.inr ⟨hmeq.trans habEq.symm,
            Or.inr ⟨rfl, (kpair_mem_memRelOn_iff.mp hblt).2.2⟩⟩⟩)
    · exact Or.inr (kpair_mem_godelRel_iff.mpr
        ⟨hamκ, hbmκ, ha, hb, Or.inr ⟨hmeq.trans habEq.symm,
          Or.inl (kpair_mem_memRelOn_iff.mp halt).2.2⟩⟩)
  · exact Or.inr (kpair_mem_godelRel_iff.mpr
      ⟨hamκ, hbmκ, ha, hb, Or.inl (hmeq.symm ▸ (kpair_mem_memRelOn_iff.mp hmlt).2.2)⟩)

lemma initialSegment_godelRel_subset {κ a b : V} [hκ : IsOrdinal κ]
    (ha : a ∈ κ) (hb : b ∈ κ) :
    initialSegment (godelRel κ) (κ ×ˢ κ) ⟨a, b⟩ₖ ⊆ succ (a ∪ b) ×ˢ succ (a ∪ b) := by
  intro p hp
  obtain ⟨hpProd, hlt⟩ := mem_initialSegment_iff.mp hp
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
  have : IsOrdinal a := IsOrdinal.of_mem ha
  have : IsOrdinal b := IsOrdinal.of_mem hb
  have : IsOrdinal (a ∪ b) := IsOrdinal.union
  have hsub : x ∪ y ⊆ a ∪ b := by
    rcases (kpair_mem_godelRel_iff.mp hlt).2.2.2.2 with h | ⟨hEq, _⟩
    · exact IsOrdinal.toIsTransitive.transitive (x ∪ y) h
    · rw [hEq]
  have hx' : x ∈ succ (a ∪ b) := by
    have hxs : x ⊆ a ∪ b := subset_trans (subset_union_left x y) hsub
    have : IsOrdinal x := IsOrdinal.of_mem hx
    rcases IsOrdinal.subset_iff.mp hxs with hEq | hmem
    · exact hEq ▸ mem_succ_self (a ∪ b)
    · exact mem_succ_iff.mpr (Or.inr hmem)
  have hy' : y ∈ succ (a ∪ b) := by
    have hys : y ⊆ a ∪ b := subset_trans (subset_union_right x y) hsub
    have : IsOrdinal y := IsOrdinal.of_mem hy
    rcases IsOrdinal.subset_iff.mp hys with hEq | hmem
    · exact hEq ▸ mem_succ_self (a ∪ b)
    · exact mem_succ_iff.mpr (Or.inr hmem)
  exact kpair_mem_iff.mpr ⟨hx', hy'⟩

lemma mem_ω_of_cardEQ_mem_ω {α n : V} [hα : IsOrdinal α] (hn : n ∈ (ω : V)) (heq : α ≋ n) :
    α = n := by
  have hnc : IsCardinal n := isCardinal_of_mem_ω hn
  have hnα : n ⊆ α := hnc.subset_of_cardEQ_of_isOrdinal hα heq.symm
  have hαn : α ⊆ n := by
    have : IsOrdinal n := hnc.1
    rcases IsOrdinal.mem_trichotomy n α with hlt | hEq | hgt
    · exfalso
      have hsucc : succ n ⊆ α := fun x hx ↦ by
        rcases mem_succ_iff.mp hx with rfl | hxn
        · exact hlt
        · exact hα.transitive n hlt x hxn
      exact not_cardLE_succ_of_mem_ω hn ((cardLE_of_subset hsucc).trans heq.le)
    · rw [hEq]
    · exact hnc.1.transitive α hgt
  exact subset_antisymm hαn hnα

end Z

section ZF

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Closure of `ω` under ordinal addition and multiplication -/

lemma ordAdd_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    ordAdd m n ∈ (ω : V) := by
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordAdd m x ∈ (ω : V)) := by definability
  refine naturalNumber_induction (P := fun x ↦ ordAdd m x ∈ (ω : V)) hP ?_ ?_ n hn
  · simpa using hm
  · intro k hk ih
    have : IsOrdinal k := IsOrdinal.nat hk
    rw [ordAdd_succ]
    exact ω_succ_closed ih

lemma ordMul_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    ordMul m n ∈ (ω : V) := by
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ ordMul m x ∈ (ω : V)) := by definability
  refine naturalNumber_induction (P := fun x ↦ ordMul m x ∈ (ω : V)) hP ?_ ?_ n hn
  · simp
  · intro k hk ih
    have : IsOrdinal k := IsOrdinal.nat hk
    rw [ordMul_succ]
    exact ordAdd_mem_ω ih hm

/-! ### Hessenberg's theorem -/

/-- **Hessenberg's theorem**: for every infinite cardinal `κ`, `(κ ×ˢ κ) ≋ κ`. -/
theorem prod_cardEQ_self_of_isCardinal_of_ω_subset {κ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) : (κ ×ˢ κ) ≋ κ := by
  by_contra hcontra
  have hP : ℒₛₑₜ-predicate[V] (fun x ↦ IsCardinal x ∧ (ω : V) ⊆ x ∧ ¬ (x ×ˢ x) ≋ x) := by
    definability
  obtain ⟨κ₀, ⟨hκ₀c, hωκ₀, hneq⟩, hleast⟩ :=
    exists_minimal _ hP ⟨⟨κ, hκ.1⟩, hκ, hω, hcontra⟩
  let k := κ₀.val
  have hkord : IsOrdinal k := κ₀.ordinal
  have hklim : IsLimitOrdinal k := isLimitOrdinal_of_isCardinal_of_ω_subset hκ₀c hωκ₀
  have hwo : IsWellOrderOn (godelRel k) (k ×ˢ k) := godelRel_isWellOrderOn
  let τ := wellOrderTypeVal (godelRel k) (k ×ˢ k) hwo
  obtain ⟨hτord, f, hf⟩ := wellOrderTypeVal_spec (godelRel k) (k ×ˢ k) hwo
  have hτsub : τ ⊆ k := by
    intro ξ hξ
    have hξord : IsOrdinal ξ := IsOrdinal.of_mem (h := hτord) hξ
    obtain ⟨p, hp, hξp⟩ := exists_of_mem_function hf.1 ξ hξ
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_prod_iff.mp hp
    have : IsOrdinal a := IsOrdinal.of_mem (h := hkord) ha
    have : IsOrdinal b := IsOrdinal.of_mem (h := hkord) hb
    have hab : a ∪ b ∈ k := by
      rcases IsOrdinal.subset_or_supset a b with h | h
      · rwa [union_eq_right_of_subset h]
      · rwa [union_eq_left_of_subset h]
    let μ := succ (a ∪ b)
    have hμk : μ ∈ k := hklim.succ_mem hab
    have hμord : IsOrdinal μ := IsOrdinal.of_mem (h := hkord) hμk
    have hres := hf.restrict_memRelOn hξ hξp
    have hξle : ξ ≤# (μ ×ˢ μ) :=
      (CardEQ.of_bijective hres.bijective).le.trans
        (cardLE_of_subset (initialSegment_godelRel_subset ha hb))
    have hnotk : ¬ k ≤# (μ ×ˢ μ) := by
      by_cases hμω : μ ∈ (ω : V)
      · obtain ⟨g, hg⟩ := ordMul_isOrderIso_orderProd (α := μ) (β := μ)
        have hfin : ordMul μ μ ∈ (ω : V) := ordMul_mem_ω hμω hμω
        have hfc : IsCardinal (ordMul μ μ) := isCardinal_of_mem_ω hfin
        intro hle
        have hsub := hκ₀c.subset_of_cardLE_of_isCardinal hfc
          (hle.trans (CardEQ.of_bijective hg.bijective).le)
        exact mem_irrefl (ordMul μ μ) (hsub (ordMul μ μ) (hωκ₀ _ hfin))
      · have hωμ : (ω : V) ⊆ μ := by
          rcases IsOrdinal.mem_trichotomy (ω : V) μ with hlt | hEq | hgt
          · exact hμord.transitive ω hlt
          · rw [hEq]
          · exact (hμω hgt).elim
        let c := card μ
        have hcCard : IsCardinal c := card_isCardinal_of_isOrdinal hμord
        have : IsOrdinal c := hcCard.1
        have hcEq : c ≋ μ := card_cardEQ_of_isOrdinal hμord
        have hcSub : c ⊆ μ := card_subset_of_isOrdinal hμord
        have hck : c ∈ k := by
          rcases IsOrdinal.subset_iff.mp hcSub with hEq | hlt
          · exact hEq.symm ▸ hμk
          · exact hkord.transitive μ hμk c hlt
        have hωc : (ω : V) ⊆ c := by
          rcases IsOrdinal.mem_trichotomy (ω : V) c with hlt | hEq | hgt
          · exact hcCard.1.transitive ω hlt
          · rw [hEq]
          · exfalso
            exact hμω (mem_ω_of_cardEQ_mem_ω hgt hcEq.symm ▸ hgt)
        have hcProd : (c ×ˢ c) ≋ c := by
          by_contra hcNot
          exact not_lt_of_ge (hleast ⟨c, hcCard.1⟩ ⟨hcCard, hωc, hcNot⟩) hck
        have hμProd : (μ ×ˢ μ) ≋ c := (CardEQ.prod hcEq.symm hcEq.symm).trans hcProd
        intro hle
        have hsub := hκ₀c.subset_of_cardLE_of_isCardinal hcCard (hle.trans hμProd.le)
        exact mem_irrefl c (hsub c hck)
    rcases IsOrdinal.mem_trichotomy ξ k with hlt | hEq | hgt
    · exact hlt
    · exact (hnotk (hEq ▸ hξle)).elim
    · exact (hnotk ((cardLE_of_subset (hξord.transitive k hgt)).trans hξle)).elim
  have hle₁ : (k ×ˢ k) ≤# k :=
    (CardEQ.of_bijective hf.bijective).ge.trans (cardLE_of_subset hτsub)
  have hle₂ : k ≤# (k ×ˢ k) :=
    (CardEQ.tagProd k 0).le.trans (cardLE_of_subset fun p hp ↦ by
      obtain ⟨x, hx, i, hi, rfl⟩ := mem_prod_iff.mp hp
      exact kpair_mem_iff.mpr ⟨hx, mem_singleton_iff.mp hi ▸ hωκ₀ 0 zero_mem_ω⟩)
  exact hneq ⟨hle₁, hle₂⟩

/-! ### Cardinal addition and multiplication -/

/-- Cardinal addition `cardAdd X Y := card (orderSumCarrier X Y)`. -/
noncomputable def cardAdd (X Y : V) : V := card (orderSumCarrier X Y)

/-- Cardinal multiplication `cardMul X Y := card (X ×ˢ Y)`. -/
noncomputable def cardMul (X Y : V) : V := card (X ×ˢ Y)

instance cardAdd.definable : ℒₛₑₜ-function₂[V] cardAdd := by unfold cardAdd; definability

instance cardMul.definable : ℒₛₑₜ-function₂[V] cardMul := by unfold cardMul; definability

lemma exists_isCardinal_cardEQ_orderSumCarrier {α β : V} [IsOrdinal α] [IsOrdinal β] :
    ∃ κ, IsCardinal κ ∧ κ ≋ orderSumCarrier α β := by
  obtain ⟨f, hf⟩ := ordAdd_isOrderIso_orderSum (α := α) (β := β)
  obtain ⟨κ, hκ, hκeq⟩ := exists_isCardinal_cardEQ_of_isOrdinal (α := ordAdd α β) inferInstance
  exact ⟨κ, hκ, hκeq.trans (CardEQ.of_bijective hf.bijective).symm⟩

lemma exists_isCardinal_cardEQ_prod {α β : V} [IsOrdinal α] [IsOrdinal β] :
    ∃ κ, IsCardinal κ ∧ κ ≋ (α ×ˢ β) := by
  obtain ⟨f, hf⟩ := ordMul_isOrderIso_orderProd (α := α) (β := β)
  obtain ⟨κ, hκ, hκeq⟩ := exists_isCardinal_cardEQ_of_isOrdinal (α := ordMul α β) inferInstance
  exact ⟨κ, hκ, hκeq.trans (CardEQ.of_bijective hf.bijective).symm⟩

lemma cardAdd_spec_of_isOrdinal {α β : V} [IsOrdinal α] [IsOrdinal β] :
    IsCardinal (cardAdd α β) ∧ cardAdd α β ≋ orderSumCarrier α β :=
  card_spec exists_isCardinal_cardEQ_orderSumCarrier

lemma cardMul_spec_of_isOrdinal {α β : V} [IsOrdinal α] [IsOrdinal β] :
    IsCardinal (cardMul α β) ∧ cardMul α β ≋ (α ×ˢ β) :=
  card_spec exists_isCardinal_cardEQ_prod

lemma cardAdd_isCardinal_of_isOrdinal {α β : V} [IsOrdinal α] [IsOrdinal β] :
    IsCardinal (cardAdd α β) := (cardAdd_spec_of_isOrdinal (α := α) (β := β)).1

lemma cardMul_isCardinal_of_isOrdinal {α β : V} [IsOrdinal α] [IsOrdinal β] :
    IsCardinal (cardMul α β) := (cardMul_spec_of_isOrdinal (α := α) (β := β)).1

lemma cardAdd_comm {α β : V} [IsOrdinal α] [IsOrdinal β] : cardAdd α β = cardAdd β α := by
  have h₁ := cardAdd_spec_of_isOrdinal (α := α) (β := β)
  have h₂ := cardAdd_spec_of_isOrdinal (α := β) (β := α)
  exact h₁.1.eq_of_cardEQ h₂.1 (h₁.2.trans ((orderSumCarrier_cardEQ_comm α β).trans h₂.2.symm))

lemma cardMul_comm {α β : V} [IsOrdinal α] [IsOrdinal β] : cardMul α β = cardMul β α := by
  have h₁ := cardMul_spec_of_isOrdinal (α := α) (β := β)
  have h₂ := cardMul_spec_of_isOrdinal (α := β) (β := α)
  exact h₁.1.eq_of_cardEQ h₂.1 (h₁.2.trans ((prod_cardEQ_comm α β).trans h₂.2.symm))

lemma cardAdd_eq_ordAdd_of_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    cardAdd m n = ordAdd m n := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal n := IsOrdinal.nat hn
  obtain ⟨f, hf⟩ := ordAdd_isOrderIso_orderSum (α := m) (β := n)
  have hspec := cardAdd_spec_of_isOrdinal (α := m) (β := n)
  exact hspec.1.eq_of_cardEQ (isCardinal_of_mem_ω (ordAdd_mem_ω hm hn))
    (hspec.2.trans (CardEQ.of_bijective hf.bijective))

lemma cardMul_eq_ordMul_of_mem_ω {m n : V} (hm : m ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    cardMul m n = ordMul m n := by
  have : IsOrdinal m := IsOrdinal.nat hm
  have : IsOrdinal n := IsOrdinal.nat hn
  obtain ⟨f, hf⟩ := ordMul_isOrderIso_orderProd (α := m) (β := n)
  have hspec := cardMul_spec_of_isOrdinal (α := m) (β := n)
  exact hspec.1.eq_of_cardEQ (isCardinal_of_mem_ω (ordMul_mem_ω hm hn))
    (hspec.2.trans (CardEQ.of_bijective hf.bijective))

/-- Absorption law for cardinal addition: if `κ` is an infinite cardinal and `μ ⊆ κ` is an ordinal,
then `cardAdd κ μ = κ`. -/
theorem cardAdd_eq_self_of_isCardinal_of_ω_subset {κ μ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hμ : IsOrdinal μ) (hsub : μ ⊆ κ) :
    cardAdd κ μ = κ := by
  have : IsOrdinal κ := hκ.1
  have hspec := cardAdd_spec_of_isOrdinal (α := κ) (β := μ)
  have hge : κ ≤# orderSumCarrier κ μ :=
    (CardEQ.tagProd κ 0).le.trans (cardLE_of_subset (subset_union_left _ _))
  have hle : orderSumCarrier κ μ ≤# (κ ×ˢ κ) := by
    apply cardLE_of_subset
    intro p hp
    rcases mem_union_iff.mp hp with h0 | h1
    · obtain ⟨x, hx, i, hi, rfl⟩ := mem_prod_iff.mp h0
      exact kpair_mem_iff.mpr ⟨hx, mem_singleton_iff.mp hi ▸ hω 0 zero_mem_ω⟩
    · obtain ⟨y, hy, i, hi, rfl⟩ := mem_prod_iff.mp h1
      exact kpair_mem_iff.mpr ⟨hsub y hy, mem_singleton_iff.mp hi ▸ hω 1 one_mem_ω⟩
  have heq : orderSumCarrier κ μ ≋ κ :=
    ⟨hle.trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hω).le, hge⟩
  exact hspec.1.eq_of_cardEQ hκ (hspec.2.trans heq)

/-- Absorption law for cardinal multiplication: if `κ` is an infinite cardinal and `0 ∈ μ ⊆ κ` is
a nonzero ordinal, then `cardMul κ μ = κ`. -/
theorem cardMul_eq_self_of_isCardinal_of_ω_subset {κ μ : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hμ : IsOrdinal μ) (hμ0 : μ ≠ ∅) (hsub : μ ⊆ κ) :
    cardMul κ μ = κ := by
  have : IsOrdinal κ := hκ.1
  have hspec := cardMul_spec_of_isOrdinal (α := κ) (β := μ)
  have h0μ : (0 : V) ∈ μ := by
    rcases IsOrdinal.mem_trichotomy (0 : V) μ with h | h | h
    · exact h
    · rw [zero_def] at h; exact (hμ0 h.symm).elim
    · rw [zero_def] at h; exact (not_mem_empty h).elim
  have hge : κ ≤# (κ ×ˢ μ) :=
    (CardEQ.tagProd κ 0).le.trans (cardLE_of_subset fun p hp ↦ by
      obtain ⟨x, hx, i, hi, rfl⟩ := mem_prod_iff.mp hp
      exact kpair_mem_iff.mpr ⟨hx, mem_singleton_iff.mp hi ▸ h0μ⟩)
  have hle : (κ ×ˢ μ) ≤# (κ ×ˢ κ) := cardLE_of_subset fun p hp ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨hx, hsub y hy⟩
  have heq : (κ ×ˢ μ) ≋ κ :=
    ⟨hle.trans (prod_cardEQ_self_of_isCardinal_of_ω_subset hκ hω).le, hge⟩
  exact hspec.1.eq_of_cardEQ hκ (hspec.2.trans heq)

theorem cardAdd_eq_max_of_isCardinal_of_ω_subset {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hω : (ω : V) ⊆ κ ∪ μ) :
    cardAdd κ μ = κ ∪ μ := by
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset κ μ with h | h
  · rw [union_eq_right_of_subset h] at hω ⊢
    rw [cardAdd_comm]
    exact cardAdd_eq_self_of_isCardinal_of_ω_subset hμ hω hκ.1 h
  · rw [union_eq_left_of_subset h] at hω ⊢
    exact cardAdd_eq_self_of_isCardinal_of_ω_subset hκ hω hμ.1 h

theorem cardMul_eq_max_of_isCardinal_of_ω_subset {κ μ : V}
    (hκ : IsCardinal κ) (hμ : IsCardinal μ) (hκ0 : κ ≠ ∅) (hμ0 : μ ≠ ∅)
    (hω : (ω : V) ⊆ κ ∪ μ) : cardMul κ μ = κ ∪ μ := by
  have : IsOrdinal κ := hκ.1
  have : IsOrdinal μ := hμ.1
  rcases IsOrdinal.subset_or_supset κ μ with h | h
  · rw [union_eq_right_of_subset h] at hω ⊢
    rw [cardMul_comm]
    exact cardMul_eq_self_of_isCardinal_of_ω_subset hμ hω hκ.1 hκ0 h
  · rw [union_eq_left_of_subset h] at hω ⊢
    exact cardMul_eq_self_of_isCardinal_of_ω_subset hκ hω hμ.1 hμ0 h

/-- An infinite cardinal `κ` is closed under cardinal multiplication of smaller ordinals. -/
theorem cardMul_mem_of_isCardinal_of_mem {κ α β : V}
    (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ) (hα : α ∈ κ) (hβ : β ∈ κ) :
    cardMul α β ∈ κ := by
  have hαord : IsOrdinal α := IsOrdinal.of_mem (h := hκ.1) hα
  have hβord : IsOrdinal β := IsOrdinal.of_mem (h := hκ.1) hβ
  let γ := α ∪ β
  have hγk : γ ∈ κ := by
    rcases IsOrdinal.subset_or_supset α β with h | h
    · simpa [γ, union_eq_right_of_subset h] using hβ
    · simpa [γ, union_eq_left_of_subset h] using hα
  have hγord : IsOrdinal γ := IsOrdinal.of_mem (h := hκ.1) hγk
  have hspec := cardMul_spec_of_isOrdinal (α := α) (β := β)
  have hsubProd : (α ×ˢ β) ⊆ (γ ×ˢ γ) := fun p hp ↦ by
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hp
    exact kpair_mem_iff.mpr ⟨subset_union_left α β x hx, subset_union_right α β y hy⟩
  have hlt : ¬ κ ≤# (γ ×ˢ γ) := by
    by_cases hγω : γ ∈ (ω : V)
    · obtain ⟨g, hg⟩ := ordMul_isOrderIso_orderProd (α := γ) (β := γ)
      have hfin := ordMul_mem_ω hγω hγω
      intro hle
      have hsub := hκ.subset_of_cardLE_of_isCardinal (isCardinal_of_mem_ω hfin)
        (hle.trans (CardEQ.of_bijective hg.bijective).le)
      exact mem_irrefl (ordMul γ γ) (hsub _ (hω _ hfin))
    · let c := card γ
      have hcCard := card_isCardinal_of_isOrdinal hγord
      have : IsOrdinal c := hcCard.1
      have hcEq := card_cardEQ_of_isOrdinal hγord
      have hck : c ∈ κ := by
        rcases IsOrdinal.subset_iff.mp (card_subset_of_isOrdinal hγord) with hEq | hlt
        · change card γ ∈ κ; rw [hEq]; exact hγk
        · exact hκ.1.transitive γ hγk c hlt
      have hωc : (ω : V) ⊆ c := by
        rcases IsOrdinal.mem_trichotomy (ω : V) c with hlt | hEq | hgt
        · exact hcCard.1.transitive ω hlt
        · rw [hEq]
        · exact (hγω (mem_ω_of_cardEQ_mem_ω hgt hcEq.symm ▸ hgt)).elim
      have hγProd : (γ ×ˢ γ) ≋ c :=
        (CardEQ.prod hcEq.symm hcEq.symm).trans
          (prod_cardEQ_self_of_isCardinal_of_ω_subset hcCard hωc)
      intro hle
      have hsub := hκ.subset_of_cardLE_of_isCardinal hcCard (hle.trans hγProd.le)
      exact mem_irrefl c (hsub c hck)
  have : IsOrdinal (cardMul α β) := hspec.1.1
  have : IsOrdinal κ := hκ.1
  rcases IsOrdinal.mem_trichotomy (cardMul α β) κ with h | hEq | hgt
  · exact h
  · exact (hlt (hEq ▸ hspec.2.le.trans (cardLE_of_subset hsubProd))).elim
  · exact (hlt ((cardLE_of_subset (hspec.1.1.transitive κ hgt)).trans
      (hspec.2.le.trans (cardLE_of_subset hsubProd)))).elim

end ZF

end FFL.FirstOrder.SetTheory
