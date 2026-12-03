module

public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Forcing.BooleanValued
public import Foundation.FirstOrder.SetTheory.Regularity.Mostowski

/-!
# The Boolean-Valued Universe V^B: Hierarchy and Atomic Axioms

Transfinite cumulative construction of the Boolean-valued universe `V^B`, mutual rank
recursion for `‖x = y‖` and `‖x ∈ y‖`, and the equality/extensionality axioms.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## BooleanUniverseHierarchy -/

namespace FFL.FirstOrder.SetTheory

/-! ### The Boolean-Valued Universe `V^B` and Recursive Atomic Valuations

For a complete Boolean algebra `(B, j, m, c, z, o)` in `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`), we construct:
1. **The cumulative hierarchy `vbStage B α` (`V^B_α`)**:
   - `vbStage B 0 = ∅`
   - `vbStage B (succ α) = {f | ∃ D ⊆ vbStage B α, f ∈ B ^ D}`
   - `vbStage B λ = ⋃_{β < λ} vbStage B β` for limit ordinals `λ`.
   Every `x` in the class `InBooleanUniverse B x` (`V^B`) has a minimal rank `vbRank B x` with
   `x ∈ vbStage B (succ (vbRank B x))` (equivalently `x ∈ vbLayer B (vbRank B x)`), and every
   `t ∈ domain x` lies in `V^B` with `vbRank B t ∈ vbRank B x`.
2. **Well-foundedness of `OrdinalPairLT` on `IsOrdinalPair`**
   (`ordinalPairLT_isWellFoundedClassRelation`) with the three rank-decrease lemmas needed for
   mutual recursion.
3. **Mutually recursive atomic valuations `vbEqVal` (`‖x = y‖`) and `vbMemVal` (`‖x ∈ y‖`)**:
   constructed by well-founded class recursion (`classRecursion`) over
   `(IsOrdinalPair, OrdinalPairLT)`, mapping each ordinal pair `⟨α, β⟩ₖ` to the pair of internal
   functions on `vbLayer B α ×ˢ vbLayer B β` satisfying:
   - `‖x ∈ y‖ = ⋁_{t ∈ dom y} (‖x = t‖ ∧ y(t))`
   - `‖x = y‖ = (⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖)) ∧ (⋀_{s ∈ dom y} (c(y(s)) ∨ ‖s ∈ x‖))`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 0: Ordinal Pair Ordering Helpers -/

theorem exists_least_ordinal_of_exists
    (P : V → Prop) (hP : ℒₛₑₜ-predicate[V] P)
    (h : ∃ α : V, IsOrdinal α ∧ P α) :
    ∃ α : V, IsOrdinal α ∧ P α ∧ ∀ ξ : V, IsOrdinal ξ → P ξ → α ⊆ ξ := by
  rcases h with ⟨α, hαord, hαP⟩
  let αo : Ordinal V := IsOrdinal.toOrdinal α
  have h' : ∃ β : Ordinal V, P β := ⟨αo, by simpa [αo] using hαP⟩
  rcases exists_minimal P hP h' with ⟨β, hβP, hβleast⟩
  refine ⟨β.val, β.ordinal, ?_, ?_⟩
  · simpa using hβP
  · intro ξ hξord hξP
    let ξo : Ordinal V := IsOrdinal.toOrdinal ξ
    have hβle : β ≤ ξo := hβleast ξo (by simpa [ξo] using hξP)
    simpa [Ordinal.le_def, ξo] using hβle

noncomputable def ordinalMax (α β : V) : V := α ∪ β

instance ordinalMax.definable : ℒₛₑₜ-function₂[V] ordinalMax := by
  unfold ordinalMax
  definability

theorem ordinalMax_isOrdinal {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    IsOrdinal (ordinalMax α β) := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with (hαβ | hβα)
  · have : ordinalMax α β = β := union_eq_iff_left.mpr hαβ
    simpa [this] using hβ
  · have : ordinalMax α β = α := union_eq_iff_right.mpr hβα
    simpa [this] using hα

def IsOrdinalPair (p : V) : Prop :=
  ∃ α β : V, p = ⟨α, β⟩ₖ ∧ IsOrdinal α ∧ IsOrdinal β

instance IsOrdinalPair.definable : ℒₛₑₜ-predicate[V] IsOrdinalPair := by
  let : ℒₛₑₜ-function₂[V] kpair := kpair.definable
  let : ℒₛₑₜ-predicate[V] IsOrdinal := IsOrdinal.definable
  unfold IsOrdinalPair
  definability

namespace IsOrdinalPair

theorem mk {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    IsOrdinalPair ⟨α, β⟩ₖ := ⟨α, β, rfl, hα, hβ⟩

theorem fst {p : V} (hp : IsOrdinalPair p) : IsOrdinal (kpair.π₁ p) := by
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  simpa using hα

theorem snd {p : V} (hp : IsOrdinalPair p) : IsOrdinal (kpair.π₂ p) := by
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  simpa using hβ

theorem eq_kpair_proj {p : V} (hp : IsOrdinalPair p) :
    p = ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ := by
  rcases hp with ⟨α, β, rfl, _, _⟩
  simp

theorem max_isOrdinal {p : V} (hp : IsOrdinalPair p) :
    IsOrdinal (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) :=
  ordinalMax_isOrdinal hp.fst hp.snd

end IsOrdinalPair

def OrdinalLex2 (α₁ β₁ α₂ β₂ : V) : Prop :=
  α₁ ∈ α₂ ∨ (α₁ = α₂ ∧ β₁ ∈ β₂)

def OrdinalLex3 (α₁ β₁ γ₁ α₂ β₂ γ₂ : V) : Prop :=
  α₁ ∈ α₂ ∨ (α₁ = α₂ ∧ OrdinalLex2 β₁ γ₁ β₂ γ₂)

private theorem ordinalLex2_irrefl {α β : V} : ¬ OrdinalLex2 α β α β := by
  rintro (h | ⟨_, hββ⟩)
  · exact (mem_irrefl α h).elim
  · exact (mem_irrefl β hββ).elim

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem ordinalLex2_trans {α₁ β₁ α₂ β₂ α₃ β₃ : V}
    (hα₃ : IsOrdinal α₃) (hβ₃ : IsOrdinal β₃)
    (h₁₂ : OrdinalLex2 α₁ β₁ α₂ β₂) (h₂₃ : OrdinalLex2 α₂ β₂ α₃ β₃) :
    OrdinalLex2 α₁ β₁ α₃ β₃ := by
  rcases h₁₂ with hα₁₂ | ⟨hαEq, hβ₁₂⟩
  · rcases h₂₃ with hα₂₃ | ⟨hαEq', _⟩
    · exact Or.inl <| hα₃.toIsTransitive.transitive _ hα₂₃ _ hα₁₂
    · exact Or.inl <| by simpa [hαEq'] using hα₁₂
  · rcases h₂₃ with hα₂₃ | ⟨hαEq', hβ₂₃⟩
    · exact Or.inl <| by simpa [hαEq] using hα₂₃
    · exact Or.inr ⟨hαEq.trans hαEq', hβ₃.toIsTransitive.transitive _ hβ₂₃ _ hβ₁₂⟩

private theorem ordinalLex3_irrefl {α β γ : V} : ¬ OrdinalLex3 α β γ α β γ := by
  rintro (h | ⟨_, hrest⟩)
  · exact (mem_irrefl α h).elim
  · exact ordinalLex2_irrefl hrest

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem ordinalLex3_trans {α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : V}
    (hα₃ : IsOrdinal α₃) (hβ₃ : IsOrdinal β₃) (hγ₃ : IsOrdinal γ₃)
    (h₁₂ : OrdinalLex3 α₁ β₁ γ₁ α₂ β₂ γ₂) (h₂₃ : OrdinalLex3 α₂ β₂ γ₂ α₃ β₃ γ₃) :
    OrdinalLex3 α₁ β₁ γ₁ α₃ β₃ γ₃ := by
  rcases h₁₂ with hα₁₂ | ⟨hαEq, hrest₁₂⟩
  · rcases h₂₃ with hα₂₃ | ⟨hαEq', _⟩
    · exact Or.inl <| hα₃.toIsTransitive.transitive _ hα₂₃ _ hα₁₂
    · exact Or.inl <| by simpa [hαEq'] using hα₁₂
  · rcases h₂₃ with hα₂₃ | ⟨hαEq', hrest₂₃⟩
    · exact Or.inl <| by simpa [hαEq] using hα₂₃
    · exact Or.inr ⟨hαEq.trans hαEq', ordinalLex2_trans hβ₃ hγ₃ hrest₁₂ hrest₂₃⟩

def OrdinalPairLT (p q : V) : Prop :=
  IsOrdinalPair p ∧ IsOrdinalPair q ∧
    OrdinalLex3
      (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) (kpair.π₁ p) (kpair.π₂ p)
      (ordinalMax (kpair.π₁ q) (kpair.π₂ q)) (kpair.π₁ q) (kpair.π₂ q)

instance OrdinalPairLT.definable : ℒₛₑₜ-relation[V] OrdinalPairLT := by
  let : ℒₛₑₜ-predicate[V] IsOrdinalPair := IsOrdinalPair.definable
  let : ℒₛₑₜ-function₂[V] ordinalMax := ordinalMax.definable (V := V)
  let : ℒₛₑₜ-function₁[V] kpair.π₁ := kpair.π₁.definable
  let : ℒₛₑₜ-function₁[V] kpair.π₂ := kpair.π₂.definable
  unfold OrdinalPairLT OrdinalLex3 OrdinalLex2
  definability

private theorem ordinalPairLT_kpair_iff_of_ordinals {α₁ β₁ α₂ β₂ : V}
    (hα₁ : IsOrdinal α₁) (hβ₁ : IsOrdinal β₁)
    (hα₂ : IsOrdinal α₂) (hβ₂ : IsOrdinal β₂) :
    OrdinalPairLT ⟨α₁, β₁⟩ₖ ⟨α₂, β₂⟩ₖ ↔
      OrdinalLex3 (ordinalMax α₁ β₁) α₁ β₁ (ordinalMax α₂ β₂) α₂ β₂ := by
  simp [OrdinalPairLT, IsOrdinalPair, OrdinalLex3, OrdinalLex2, hα₁, hβ₁, hα₂, hβ₂]

theorem ordinalPairLT_irrefl {p : V} (hp : IsOrdinalPair p) : ¬ OrdinalPairLT p p := by
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  rw [ordinalPairLT_kpair_iff_of_ordinals hα hβ hα hβ]
  exact ordinalLex3_irrefl

theorem ordinalPairLT_trans {p q r : V}
    (hp : IsOrdinalPair p) (hq : IsOrdinalPair q) (hr : IsOrdinalPair r)
    (hpq : OrdinalPairLT p q) (hqr : OrdinalPairLT q r) :
    OrdinalPairLT p r := by
  rcases hp with ⟨α₁, β₁, rfl, hα₁, hβ₁⟩
  rcases hq with ⟨α₂, β₂, rfl, hα₂, hβ₂⟩
  rcases hr with ⟨α₃, β₃, rfl, hα₃, hβ₃⟩
  rw [ordinalPairLT_kpair_iff_of_ordinals hα₁ hβ₁ hα₃ hβ₃]
  rw [ordinalPairLT_kpair_iff_of_ordinals hα₁ hβ₁ hα₂ hβ₂] at hpq
  rw [ordinalPairLT_kpair_iff_of_ordinals hα₂ hβ₂ hα₃ hβ₃] at hqr
  exact ordinalLex3_trans (ordinalMax_isOrdinal hα₃ hβ₃) hα₃ hβ₃ hpq hqr

theorem exists_least_ordinalPairLT_of_ne_empty {A : V}
    (hA : ∀ p ∈ A, IsOrdinalPair p) (hAne : A ≠ ∅) :
    ∃ m, m ∈ A ∧ ∀ p ∈ A, p = m ∨ OrdinalPairLT m p := by
  let MaxProp : V → Prop := fun μ ↦ ∃ p ∈ A, ordinalMax (kpair.π₁ p) (kpair.π₂ p) = μ
  have hMaxProp : ℒₛₑₜ-predicate[V] MaxProp := by
    let : ℒₛₑₜ-function₂[V] ordinalMax := ordinalMax.definable (V := V)
    unfold MaxProp
    definability
  have hMaxExists : ∃ μ : V, IsOrdinal μ ∧ MaxProp μ := by
    rcases ne_empty_iff_isNonempty.mp hAne with ⟨p, hpA⟩
    exact ⟨ordinalMax (kpair.π₁ p) (kpair.π₂ p), (hA p hpA).max_isOrdinal, ⟨p, hpA, rfl⟩⟩
  rcases exists_least_ordinal_of_exists MaxProp hMaxProp hMaxExists with
    ⟨μ, hμord, hμProp, hμleast⟩
  let FstProp : V → Prop := fun α ↦
    ∃ p ∈ A, ordinalMax (kpair.π₁ p) (kpair.π₂ p) = μ ∧ kpair.π₁ p = α
  have hFstProp : ℒₛₑₜ-predicate[V] FstProp := by
    let : ℒₛₑₜ-function₂[V] ordinalMax := ordinalMax.definable (V := V)
    unfold FstProp
    definability
  have hFstExists : ∃ α : V, IsOrdinal α ∧ FstProp α := by
    rcases hμProp with ⟨p, hpA, hpμ⟩
    exact ⟨kpair.π₁ p, (hA p hpA).fst, ⟨p, hpA, hpμ, rfl⟩⟩
  rcases exists_least_ordinal_of_exists FstProp hFstProp hFstExists with
    ⟨α, hαord, hαProp, hαleast⟩
  let SndProp : V → Prop := fun β ↦
    ∃ p ∈ A, ordinalMax (kpair.π₁ p) (kpair.π₂ p) = μ ∧ kpair.π₁ p = α ∧ kpair.π₂ p = β
  have hSndProp : ℒₛₑₜ-predicate[V] SndProp := by
    let : ℒₛₑₜ-function₂[V] ordinalMax := ordinalMax.definable (V := V)
    unfold SndProp
    definability
  have hSndExists : ∃ β : V, IsOrdinal β ∧ SndProp β := by
    rcases hαProp with ⟨p, hpA, hpμ, hpα⟩
    exact ⟨kpair.π₂ p, (hA p hpA).snd, ⟨p, hpA, hpμ, hpα, rfl⟩⟩
  rcases exists_least_ordinal_of_exists SndProp hSndProp hSndExists with
    ⟨β, hβord, hβProp, hβleast⟩
  rcases hβProp with ⟨m, hmA, hmμ, hmα, hmβ⟩
  have hmEq : m = ⟨α, β⟩ₖ := (hA m hmA).eq_kpair_proj.trans (by simp [hmα, hmβ])
  have hmMax : ordinalMax α β = μ := by simpa [hmα, hmβ] using hmμ
  refine ⟨m, hmA, fun p hpA ↦ ?_⟩
  have hpOrd : IsOrdinalPair p := hA p hpA
  have hpEq : p = ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ := hpOrd.eq_kpair_proj
  have hνord : IsOrdinal (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) := hpOrd.max_isOrdinal
  have hμsub : μ ⊆ ordinalMax (kpair.π₁ p) (kpair.π₂ p) := hμleast _ hνord ⟨p, hpA, rfl⟩
  let : IsOrdinal μ := hμord
  let : IsOrdinal (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) := hνord
  rcases (IsOrdinal.subset_iff (α := μ) (β := ordinalMax (kpair.π₁ p) (kpair.π₂ p))).1 hμsub with
    hμEq | hμν
  · have hαsub : α ⊆ kpair.π₁ p := hαleast _ hpOrd.fst ⟨p, hpA, hμEq.symm, rfl⟩
    let : IsOrdinal α := hαord
    let : IsOrdinal (kpair.π₁ p) := hpOrd.fst
    rcases (IsOrdinal.subset_iff (α := α) (β := kpair.π₁ p)).1 hαsub with hαEq | hαp
    · have hβsub : β ⊆ kpair.π₂ p :=
        hβleast _ hpOrd.snd ⟨p, hpA, hμEq.symm, hαEq.symm, rfl⟩
      let : IsOrdinal β := hβord
      let : IsOrdinal (kpair.π₂ p) := hpOrd.snd
      rcases (IsOrdinal.subset_iff (α := β) (β := kpair.π₂ p)).1 hβsub with hβEq | hβp
      · exact Or.inl (hpEq.trans ((by simp [hαEq, hβEq] : ⟨kpair.π₁ p, kpair.π₂ p⟩ₖ = ⟨α, β⟩ₖ).trans
          hmEq.symm))
      · right; rw [hmEq, hpEq]
        exact (ordinalPairLT_kpair_iff_of_ordinals hαord hβord hpOrd.fst hpOrd.snd).2 <|
          Or.inr ⟨hmMax.trans hμEq, Or.inr ⟨hαEq, hβp⟩⟩
    · right; rw [hmEq, hpEq]
      exact (ordinalPairLT_kpair_iff_of_ordinals hαord hβord hpOrd.fst hpOrd.snd).2 <|
        Or.inr ⟨hmMax.trans hμEq, Or.inl hαp⟩
  · right; rw [hmEq, hpEq]
    exact (ordinalPairLT_kpair_iff_of_ordinals hαord hβord hpOrd.fst hpOrd.snd).2 <|
      Or.inl (hmMax.symm ▸ hμν)

private theorem succ_subset_of_mem_ordinal {α β : V} (hβ : IsOrdinal β) (h : α ∈ β) :
    succ α ⊆ β :=
  fun z hz ↦ (mem_succ_iff.mp hz).elim (fun hEq ↦ hEq ▸ h) (hβ.toIsTransitive.transitive _ h z)

private theorem fst_mem_succ_ordinalMax {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    α ∈ succ (ordinalMax α β) := by
  let : IsOrdinal α := hα
  let : IsOrdinal (ordinalMax α β) := ordinalMax_isOrdinal hα hβ
  rcases (IsOrdinal.subset_iff (α := α) (β := ordinalMax α β)).1 (by simp [ordinalMax]) with
    hEq | hαμ
  · exact mem_succ_iff.mpr (Or.inl hEq)
  · exact mem_succ_iff.mpr (Or.inr hαμ)

private theorem snd_mem_succ_ordinalMax {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    β ∈ succ (ordinalMax α β) := by
  let : IsOrdinal β := hβ
  let : IsOrdinal (ordinalMax α β) := ordinalMax_isOrdinal hα hβ
  rcases (IsOrdinal.subset_iff (α := β) (β := ordinalMax α β)).1 (by simp [ordinalMax]) with
    hEq | hβμ
  · exact mem_succ_iff.mpr (Or.inl hEq)
  · exact mem_succ_iff.mpr (Or.inr hβμ)

private theorem ordinalPairLT_mem_prod_succ_max {p q : V}
    (hp : IsOrdinalPair p) (hqp : OrdinalPairLT q p) :
    q ∈ succ (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) ×ˢ
        succ (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) := by
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  rcases hqp.1 with ⟨γ, δ, rfl, hγ, hδ⟩
  have hμord : IsOrdinal (ordinalMax α β) := ordinalMax_isOrdinal hα hβ
  have hγνs : γ ∈ succ (ordinalMax γ δ) := fst_mem_succ_ordinalMax hγ hδ
  have hδνs : δ ∈ succ (ordinalMax γ δ) := snd_mem_succ_ordinalMax hγ hδ
  have hqp' := (ordinalPairLT_kpair_iff_of_ordinals hγ hδ hα hβ).1 hqp
  have hγμs : γ ∈ succ (ordinalMax α β) := by
    rcases hqp' with hνμ | ⟨hEq, _⟩
    · exact mem_succ_iff.mpr <| Or.inr (succ_subset_of_mem_ordinal hμord hνμ _ hγνs)
    · simpa [hEq] using hγνs
  have hδμs : δ ∈ succ (ordinalMax α β) := by
    rcases hqp' with hνμ | ⟨hEq, _⟩
    · exact mem_succ_iff.mpr <| Or.inr (succ_subset_of_mem_ordinal hμord hνμ _ hδνs)
    · simpa [hEq] using hδνs
  simpa [kpair_mem_iff] using And.intro hγμs hδμs

noncomputable def ordinalPairInitialSegment (p : V) : V :=
  sep (succ (ordinalMax (kpair.π₁ p) (kpair.π₂ p)) ×ˢ
      succ (ordinalMax (kpair.π₁ p) (kpair.π₂ p))) (fun q ↦ OrdinalPairLT q p)
    (Language.DefinableRel.comp (P := OrdinalPairLT)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.const p))

theorem mem_ordinalPairInitialSegment_iff_of_isOrdinalPair {p q : V}
    (hp : IsOrdinalPair p) :
    q ∈ ordinalPairInitialSegment p ↔ OrdinalPairLT q p := by
  simp only [ordinalPairInitialSegment, mem_sep_iff]
  exact ⟨And.right, fun hqp ↦ ⟨ordinalPairLT_mem_prod_succ_max hp hqp, hqp⟩⟩

/-! ### Part 1: The `V^B` Cumulative Hierarchy -/

/-- One successor step of the `V^B` hierarchy: all internal functions with domain a subset of `X`
and values in `B`. -/
noncomputable def vbSuccStep (B X : V) : V :=
  {f ∈ ℘ (X ×ˢ B) ; IsFunction f}

@[simp] theorem mem_vbSuccStep {B X f : V} :
    f ∈ vbSuccStep B X ↔ f ⊆ X ×ˢ B ∧ IsFunction f := by
  simp [vbSuccStep]

theorem mem_vbSuccStep_iff_domain_range {B X f : V} :
    f ∈ vbSuccStep B X ↔ IsFunction f ∧ domain f ⊆ X ∧ range f ⊆ B := by
  rw [mem_vbSuccStep]
  constructor
  · rintro ⟨hSub, hFun⟩
    exact ⟨hFun, domain_subset_of_subset_prod hSub, range_subset_of_subset_prod hSub⟩
  · rintro ⟨hFun, hDom, hRan⟩
    refine ⟨?_, hFun⟩
    intro p hp
    have hMem : f ∈ range f ^ domain f := IsFunction.mem_function f
    have hpProd : p ∈ domain f ×ˢ range f := (mem_function_iff.mp hMem).1 p hp
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpProd
    exact kpair_mem_iff.mpr ⟨hDom x hx, hRan y hy⟩

theorem mem_vbSuccStep_iff_exists_function {B X f : V} :
    f ∈ vbSuccStep B X ↔ ∃ D : V, D ⊆ X ∧ f ∈ B ^ D := by
  rw [mem_vbSuccStep_iff_domain_range]
  constructor
  · rintro ⟨hFun, hDom, hRan⟩
    exact ⟨domain f, hDom,
      mem_function_of_mem_function_of_subset (IsFunction.mem_function f) hRan⟩
  · rintro ⟨D, hD, hf⟩
    have hFun : IsFunction f := ⟨D, B, hf⟩
    refine ⟨hFun, ?_, range_subset_of_mem_function hf⟩
    exact (domain_eq_of_mem_function hf).symm ▸ hD

theorem vbSuccStep_mono {B X Y : V} (hXY : X ⊆ Y) :
    vbSuccStep B X ⊆ vbSuccStep B Y := by
  intro f hf
  obtain ⟨hFun, hDom, hRan⟩ := mem_vbSuccStep_iff_domain_range.mp hf
  exact mem_vbSuccStep_iff_domain_range.mpr ⟨hFun, subset_trans hDom hXY, hRan⟩

instance vbSuccStep.definable : ℒₛₑₜ-function₂[V] vbSuccStep := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S B X : V ↦
      ∀ f, f ∈ S ↔ f ∈ ℘ (X ×ˢ B) ∧ IsFunction f) := by definability
  apply hd.of_iff
  intro v
  change v 0 = vbSuccStep (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbSuccStep, mem_sep_iff]

theorem vbSuccStep_partial_definable (B : V) : ℒₛₑₜ-function₁[V] (vbSuccStep B) :=
  Language.DefinableFunction₂.comp (F := vbSuccStep)
    (Language.DefinableFunction.const B) (Language.DefinableFunction.projection 0)

/-- The `α`-th stage `V^B_α` of the Boolean-valued universe hierarchy. -/
noncomputable def vbStage (B α : V) : V :=
  IsOrdinal.transfiniteRecursionValueFn (generalSuccLimitStep ∅ (vbSuccStep B) sUnion) α

instance vbStage.definable (B : V) : ℒₛₑₜ-function₁[V] (vbStage B) :=
  IsOrdinal.transfiniteRecursionValueFn_definable _
    (generalSuccLimitStep.definable ∅ (vbSuccStep B) sUnion
      (vbSuccStep_partial_definable B) sUnion.definable)

theorem vbStage_zero (B : V) : vbStage B (0 : V) = ∅ :=
  generalSuccLimitValue_zero ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable

theorem vbStage_succ (B : V) {α : V} (hα : IsOrdinal α) :
    vbStage B (succ α) = vbSuccStep B (vbStage B α) :=
  generalSuccLimitValue_succ ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable hα

theorem mem_vbStage_limit (B : V) {α x : V} (hα : IsLimitOrdinal α) :
    x ∈ vbStage B α ↔ ∃ β ∈ α, x ∈ vbStage B β := by
  unfold vbStage
  rw [generalSuccLimitValue_limit ∅ (vbSuccStep B) sUnion
    (vbSuccStep_partial_definable B) sUnion.definable hα, mem_sUnion_iff]
  constructor
  · rintro ⟨S, hSRan, hxS⟩
    obtain ⟨β, hβα, rfl⟩ := (mem_range_transfiniteRecursionValueFnReplacementGraph _ _ α S).mp hSRan
    exact ⟨β, hβα, hxS⟩
  · rintro ⟨β, hβα, hxβ⟩
    exact ⟨_, (mem_range_transfiniteRecursionValueFnReplacementGraph _ _ α _).mpr ⟨β, hβα, rfl⟩,
      hxβ⟩

private theorem ordinal_cases {α : V} (hα : IsOrdinal α) :
    α = 0 ∨ (∃ β : V, IsOrdinal β ∧ α = succ β) ∨ IsLimitOrdinal α := by
  by_cases h0 : α = 0
  · exact Or.inl h0
  · by_cases hS : ∃ β : V, α = succ β
    · obtain ⟨β, hβEq⟩ := hS
      exact Or.inr (Or.inl ⟨β, hα.of_mem (hβEq.symm ▸ mem_succ_self β), hβEq⟩)
    · refine Or.inr (Or.inr ⟨hα, h0, fun β hβα ↦ ?_⟩)
      have hβ : IsOrdinal β := hα.of_mem hβα
      rcases IsOrdinal.mem_trichotomy (α := succ β) (β := α) with hlt | heq | hgt
      · exact hlt
      · exact False.elim (hS ⟨β, heq.symm⟩)
      · exact False.elim (mem_irrefl β (by
          rcases mem_succ_iff.mp hgt with rfl | hαβ
          · exact hβα
          · exact hβ.toIsTransitive.transitive α hαβ β hβα))

theorem vbStage_mono (B : V) :
    ∀ {α β : V}, IsOrdinal α → IsOrdinal β → α ⊆ β → vbStage B α ⊆ vbStage B β := by
  let := vbStage.definable B
  have hAll : ∀ β : Ordinal V, ∀ α : V, IsOrdinal α → α ⊆ β.val →
      vbStage B α ⊆ vbStage B β.val := by
    apply transfinite_induction (P := fun β ↦ ∀ α : V, IsOrdinal α → α ⊆ β →
        vbStage B α ⊆ vbStage B β) (by definability)
    intro β ih α hα hαβ
    rcases (IsOrdinal.subset_iff (α := α) (β := β.val)).mp hαβ with rfl | hαMem
    · exact subset_refl _
    · rcases ordinal_cases β.ordinal with h0 | ⟨γ, hγ, hβEq⟩ | hLim
      · rw [h0, zero_def] at hαMem
        exact False.elim (not_mem_empty hαMem)
      · rw [hβEq, vbStage_succ B hγ]
        have hαγ : α ⊆ γ := by
          have hmem : α ∈ succ γ := hβEq ▸ hαMem
          rcases mem_succ_iff.mp hmem with rfl | hlt
          · exact subset_refl _
          · exact (IsOrdinal.subset_iff (α := α) (β := γ)).mpr (Or.inr hlt)
        have hPrev : vbStage B α ⊆ vbStage B γ :=
          ih (IsOrdinal.toOrdinal γ) (Ordinal.lt_def.mpr (by simp [hβEq]))
            α hα hαγ
        -- Show `vbStage B γ ⊆ vbSuccStep B (vbStage B γ)` via cases on `γ`.
        have hStep : vbStage B γ ⊆ vbSuccStep B (vbStage B γ) := by
          rcases ordinal_cases hγ with hγ0 | ⟨δ, hδ, rfl⟩ | hγLim
          · rw [hγ0, vbStage_zero]; exact empty_subset _
          · rw [vbStage_succ B hδ]
            have hδγ : δ ⊆ succ δ := fun u hu ↦ mem_succ_iff.mpr (Or.inr hu)
            have hSub : vbStage B δ ⊆ vbStage B (succ δ) :=
              ih (IsOrdinal.toOrdinal (succ δ))
                (Ordinal.lt_def.mpr (by simp [hβEq]))
                δ hδ hδγ
            rw [vbStage_succ B hδ] at hSub
            exact vbSuccStep_mono hSub
          · intro x hx
            obtain ⟨δ, hδγ, hxδ⟩ := (mem_vbStage_limit B hγLim).mp hx
            have hδ : IsOrdinal δ := hγLim.1.of_mem hδγ
            have hSuccMem : succ δ ∈ γ := hγLim.succ_mem hδγ
            have hSub1 : vbStage B δ ⊆ vbStage B (succ δ) :=
              ih (IsOrdinal.toOrdinal (succ δ))
                (Ordinal.lt_def.mpr (by
                  have hlt : succ δ ∈ β.val := by
                    rw [hβEq]
                    exact mem_succ_iff.mpr (Or.inr hSuccMem)
                  simpa using hlt))
                δ hδ (fun u hu ↦ mem_succ_iff.mpr (Or.inr hu))
            have hSub2 : vbStage B δ ⊆ vbStage B γ :=
              ih (IsOrdinal.toOrdinal γ)
                (Ordinal.lt_def.mpr (by simp [hβEq]))
                δ hδ ((IsOrdinal.subset_iff (α := δ) (β := γ)).mpr (Or.inr hδγ))
            have hxSucc : x ∈ vbSuccStep B (vbStage B δ) :=
              (vbStage_succ B hδ) ▸ hSub1 x hxδ
            exact vbSuccStep_mono hSub2 x hxSucc
        exact subset_trans hPrev hStep
      · intro x hx
        exact (mem_vbStage_limit B hLim).mpr ⟨α, hαMem, hx⟩
  intro α β hα hβ hαβ
  exact hAll (IsOrdinal.toOrdinal β) α hα hαβ

/-- The Boolean-valued universe class `V^B = ⋃_{α ∈ Ord} V^B_α`. -/
def InBooleanUniverse (B x : V) : Prop :=
  ∃ α : V, IsOrdinal α ∧ x ∈ vbStage B α

instance InBooleanUniverse.definable (B : V) : ℒₛₑₜ-predicate[V] (InBooleanUniverse B) := by
  let := vbStage.definable B
  unfold InBooleanUniverse
  definability

theorem mem_vbStage_inBooleanUniverse {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B α) :
    InBooleanUniverse B x :=
  ⟨α, hα, hx⟩

theorem exists_least_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    ∃ α : V, IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧ ∀ β ∈ α, x ∉ vbStage B (succ β) := by
  let := vbStage.definable B
  obtain ⟨γ, hγ, hxγ, hLeast⟩ := exists_least_ordinal_of_exists (P := fun ξ ↦ x ∈ vbStage B ξ)
    (by definability) hx
  rcases ordinal_cases hγ with h0 | ⟨α, hα, rfl⟩ | hLim
  · exact False.elim (not_mem_empty (vbStage_zero B ▸ h0 ▸ hxγ))
  · refine ⟨α, hα, hxγ, ?_⟩
    intro β hβα hxβ
    have hβ : IsOrdinal β := hα.of_mem hβα
    have hSub : succ α ⊆ succ β := hLeast (succ β) (IsOrdinal.succ (α := β)) hxβ
    have hαMem : α ∈ succ β := hSub α (mem_succ_self α)
    rcases mem_succ_iff.mp hαMem with rfl | hαβ
    · exact mem_irrefl α hβα
    · exact mem_irrefl α (hα.toIsTransitive.transitive β hβα α hαβ)
  · obtain ⟨β, hβγ, hxβ⟩ := (mem_vbStage_limit B hLim).mp hxγ
    have hSub : γ ⊆ β := hLeast β (hLim.1.of_mem hβγ) hxβ
    exact False.elim (mem_irrefl β (hSub β hβγ))

/-- The `V^B`-rank of `x`: the least ordinal `α` such that `x ∈ vbStage B (succ α)` (when
`InBooleanUniverse B x`), and `0` otherwise. -/
noncomputable def vbRank (B x : V) : V := by
  classical
  exact if h : InBooleanUniverse B x then Classical.choose (exists_least_vbRank h) else 0

theorem vbRank_spec {B x : V} (hx : InBooleanUniverse B x) :
    IsOrdinal (vbRank B x) ∧ x ∈ vbStage B (succ (vbRank B x)) ∧
      ∀ β ∈ vbRank B x, x ∉ vbStage B (succ β) := by
  classical
  simpa [vbRank, hx] using Classical.choose_spec (exists_least_vbRank hx)

theorem vbRank_eq_zero_of_not_mem {B x : V} (hx : ¬ InBooleanUniverse B x) :
    vbRank B x = 0 := by
  classical
  simp [vbRank, hx]

theorem vbRank_isOrdinal (B x : V) : IsOrdinal (vbRank B x) := by
  classical
  by_cases hx : InBooleanUniverse B x
  · exact (vbRank_spec hx).1
  · rw [vbRank_eq_zero_of_not_mem hx]; exact IsOrdinal.zero

theorem mem_vbStage_succ_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ vbStage B (succ (vbRank B x)) :=
  (vbRank_spec hx).2.1

theorem vbRank_eq_iff (B x α : V) :
    α = vbRank B x ↔
      (InBooleanUniverse B x ∧ IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧
        ∀ β ∈ α, x ∉ vbStage B (succ β)) ∨
      (¬ InBooleanUniverse B x ∧ α = 0) := by
  constructor
  · rintro rfl
    by_cases hx : InBooleanUniverse B x
    · exact Or.inl ⟨hx, vbRank_spec hx⟩
    · exact Or.inr ⟨hx, vbRank_eq_zero_of_not_mem hx⟩
  · rintro (⟨hx, hα, hxα, hMin⟩ | ⟨hx, rfl⟩)
    · have hSpec := vbRank_spec hx
      let : IsOrdinal α := hα
      let : IsOrdinal (vbRank B x) := hSpec.1
      rcases IsOrdinal.mem_trichotomy (α := α) (β := vbRank B x) with hlt | hEq | hgt
      · exact False.elim (hSpec.2.2 α hlt hxα)
      · exact hEq
      · exact False.elim (hMin (vbRank B x) hgt hSpec.2.1)
    · exact (vbRank_eq_zero_of_not_mem hx).symm

instance vbRank.definable (B : V) : ℒₛₑₜ-function₁[V] (vbRank B) := by
  let := vbStage.definable B
  let := InBooleanUniverse.definable B
  have hd : ℒₛₑₜ-relation[V] (fun α x : V ↦
      (InBooleanUniverse B x ∧ IsOrdinal α ∧ x ∈ vbStage B (succ α) ∧
        ∀ β ∈ α, x ∉ vbStage B (succ β)) ∨
      (¬ InBooleanUniverse B x ∧ α = 0)) := by definability
  apply hd.of_iff
  intro v
  exact vbRank_eq_iff B (v 1) (v 0)

theorem vbRank_le_of_mem_succ {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B (succ α)) :
    vbRank B x ⊆ α := by
  have hxV : InBooleanUniverse B x := ⟨succ α, IsOrdinal.succ (α := α), hx⟩
  have hSpec := vbRank_spec hxV
  let : IsOrdinal α := hα
  let : IsOrdinal (vbRank B x) := hSpec.1
  rcases IsOrdinal.mem_trichotomy (α := α) (β := vbRank B x) with hlt | hEq | hgt
  · exact False.elim (hSpec.2.2 α hlt hx)
  · rw [hEq]
  · exact (IsOrdinal.subset_iff (α := vbRank B x) (β := α)).mpr (Or.inr hgt)

theorem vbRank_lt_of_mem_stage {B α x : V} (hα : IsOrdinal α) (hx : x ∈ vbStage B α) :
    vbRank B x ∈ α := by
  rcases ordinal_cases hα with h0 | ⟨β, hβ, rfl⟩ | hLim
  · exact False.elim (not_mem_empty (vbStage_zero B ▸ h0 ▸ hx))
  · have hSub : vbRank B x ⊆ β := vbRank_le_of_mem_succ hβ hx
    let : IsOrdinal β := hβ
    let : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := β)).mp hSub with rfl | hlt
    · exact mem_succ_self _
    · exact mem_succ_iff.mpr (Or.inr hlt)
  · obtain ⟨β, hβα, hxβ⟩ := (mem_vbStage_limit B hLim).mp hx
    have hβ : IsOrdinal β := hLim.1.of_mem hβα
    have hSucc : succ β ∈ α := hLim.succ_mem hβα
    have hSub : vbRank B x ⊆ β := vbRank_le_of_mem_succ hβ
      (vbStage_mono B hβ (IsOrdinal.succ (α := β)) (fun u hu ↦ mem_succ_iff.mpr (Or.inr hu)) x hxβ)
    let : IsOrdinal β := hβ
    let : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := β)).mp hSub with rfl | hlt
    · exact hβα
    · exact hLim.1.toIsTransitive.transitive β hβα _ hlt

theorem isFunction_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) : IsFunction x := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep] at hxSucc
  exact hxSucc.2

theorem domain_subset_vbStage_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    domain x ⊆ vbStage B (vbRank B x) := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep_iff_domain_range] at hxSucc
  exact hxSucc.2.1

theorem range_subset_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) :
    range x ⊆ B := by
  have hxSucc := mem_vbStage_succ_vbRank hx
  rw [vbStage_succ B (vbRank_isOrdinal B x), mem_vbSuccStep_iff_domain_range] at hxSucc
  exact hxSucc.2.2

theorem mem_function_of_inBooleanUniverse {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ B ^ domain x := by
  let : IsFunction x := isFunction_of_inBooleanUniverse hx
  exact mem_function_of_mem_function_of_subset (IsFunction.mem_function x)
    (range_subset_of_inBooleanUniverse hx)

theorem vbVal_mem_carrier {B x t : V} (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    x ‘ t ∈ B :=
  range_subset_of_mem_function (mem_function_of_inBooleanUniverse hx) _
    (value_mem_range (mem_function_of_inBooleanUniverse hx) ht)

theorem inBooleanUniverse_of_mem_domain {B x t : V} (hx : InBooleanUniverse B x)
    (ht : t ∈ domain x) : InBooleanUniverse B t :=
  ⟨vbRank B x, vbRank_isOrdinal B x, domain_subset_vbStage_vbRank hx t ht⟩

theorem vbRank_lt_of_mem_domain {B x t : V} (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    vbRank B t ∈ vbRank B x :=
  vbRank_lt_of_mem_stage (vbRank_isOrdinal B x) (domain_subset_vbStage_vbRank hx t ht)

/-- The `α`-th exact-rank layer of `V^B`: elements first appearing at `vbStage B (succ α)`. -/
noncomputable def vbLayer (B α : V) : V :=
  vbStage B (succ α) \ vbStage B α

instance vbLayer.definable (B : V) : ℒₛₑₜ-function₁[V] (vbLayer B) := by
  let := vbStage.definable B
  unfold vbLayer
  definability

theorem mem_vbLayer_iff {B α x : V} (hα : IsOrdinal α) :
    x ∈ vbLayer B α ↔ InBooleanUniverse B x ∧ vbRank B x = α := by
  simp only [vbLayer, mem_sdiff_iff]
  constructor
  · rintro ⟨hxSucc, hxNot⟩
    have hxV : InBooleanUniverse B x := ⟨succ α, IsOrdinal.succ (α := α), hxSucc⟩
    have hSub : vbRank B x ⊆ α := vbRank_le_of_mem_succ hα hxSucc
    let : IsOrdinal α := hα
    let : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
    rcases (IsOrdinal.subset_iff (α := vbRank B x) (β := α)).mp hSub with hEq | hlt
    · exact ⟨hxV, hEq⟩
    · have hSuccSub : succ (vbRank B x) ⊆ α := succ_subset_of_mem_ordinal hα hlt
      exact False.elim (hxNot (vbStage_mono B (IsOrdinal.succ (α := vbRank B x)) hα hSuccSub x
        (mem_vbStage_succ_vbRank hxV)))
  · rintro ⟨hxV, hRank⟩
    refine ⟨hRank ▸ mem_vbStage_succ_vbRank hxV, fun hxα ↦ ?_⟩
    have hlt := vbRank_lt_of_mem_stage hα hxα
    rw [hRank] at hlt
    exact mem_irrefl α hlt

theorem mem_vbLayer_vbRank {B x : V} (hx : InBooleanUniverse B x) :
    x ∈ vbLayer B (vbRank B x) :=
  (mem_vbLayer_iff (vbRank_isOrdinal B x)).mpr ⟨hx, rfl⟩

/-! ### Part 2: Well-Foundedness of `OrdinalPairLT` and Rank-Decrease Lemmas -/

/-- `OrdinalPairLT` is an internal well-founded, set-like class relation on `IsOrdinalPair`. -/
theorem ordinalPairLT_isWellFoundedClassRelation :
    IsWellFoundedClassRelation (IsOrdinalPair (V := V)) OrdinalPairLT := by
  constructor
  · intro p hp
    refine ⟨ordinalPairInitialSegment p, fun q ↦ ?_⟩
    rw [mem_ordinalPairInitialSegment_iff_of_isOrdinalPair hp]
    exact ⟨fun hqp ↦ ⟨hqp.1, hqp⟩, fun h ↦ h.2⟩
  · intro A hA ⟨p₀, hp₀⟩
    have hAne : A ≠ ∅ := fun hEq ↦ not_mem_empty (hEq ▸ hp₀)
    obtain ⟨m, hmA, hLeast⟩ := exists_least_ordinalPairLT_of_ne_empty hA hAne
    refine ⟨m, hmA, fun q hqA hqm ↦ ?_⟩
    rcases hLeast q hqA with hEq | hmq
    · exact ordinalPairLT_irrefl (hA m hmA) (hEq ▸ hqm)
    · exact ordinalPairLT_irrefl (hA q hqA)
        (ordinalPairLT_trans (hA q hqA) (hA m hmA) (hA q hqA) hqm hmq)

theorem ordinalPairLT_kpair_iff {α₁ β₁ α₂ β₂ : V}
    (hα₁ : IsOrdinal α₁) (hβ₁ : IsOrdinal β₁)
    (hα₂ : IsOrdinal α₂) (hβ₂ : IsOrdinal β₂) :
    OrdinalPairLT ⟨α₁, β₁⟩ₖ ⟨α₂, β₂⟩ₖ ↔
      OrdinalLex3 (ordinalMax α₁ β₁) α₁ β₁ (ordinalMax α₂ β₂) α₂ β₂ := by
  simp [OrdinalPairLT, IsOrdinalPair, OrdinalLex3, OrdinalLex2, hα₁, hβ₁, hα₂, hβ₂]

private theorem ordinalMax_eq_left_of_subset {α β : V} (h : β ⊆ α) : ordinalMax α β = α :=
  union_eq_iff_right.mpr h

private theorem ordinalMax_eq_right_of_subset {α β : V} (h : α ⊆ β) : ordinalMax α β = β :=
  union_eq_iff_left.mpr h

private theorem ordinalMax_lt_of_both_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαγ : α ∈ γ) (hβγ : β ∈ γ) :
    ordinalMax α β ∈ γ := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMax_eq_right_of_subset h]
  · rwa [ordinalMax_eq_left_of_subset h]

/-- Decreasing the second coordinate strictly decreases an ordinal pair in `OrdinalPairLT`. -/
theorem ordinalPairLT_of_snd_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγβ : γ ∈ β) :
    OrdinalPairLT ⟨α, γ⟩ₖ ⟨α, β⟩ₖ := by
  have hγ : IsOrdinal γ := hβ.of_mem hγβ
  rw [ordinalPairLT_kpair_iff hα hγ hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · left
    rw [ordinalMax_eq_right_of_subset ((IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ))]
    exact ordinalMax_lt_of_both_lt hα hγ hαβ hγβ
  · right
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγβ)
    refine ⟨?_, Or.inr ⟨rfl, hγβ⟩⟩
    rw [ordinalMax_eq_left_of_subset hγSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · right
    have hγα : γ ∈ α := hα.toIsTransitive.transitive β hβα γ hγβ
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγα)
    have hβSub : β ⊆ α := (IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα)
    refine ⟨?_, Or.inr ⟨rfl, hγβ⟩⟩
    rw [ordinalMax_eq_left_of_subset hγSub, ordinalMax_eq_left_of_subset hβSub]

/-- Decreasing the first coordinate strictly decreases an ordinal pair in `OrdinalPairLT`. -/
theorem ordinalPairLT_of_fst_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγα : γ ∈ α) :
    OrdinalPairLT ⟨γ, β⟩ₖ ⟨α, β⟩ₖ := by
  have hγ : IsOrdinal γ := hα.of_mem hγα
  rw [ordinalPairLT_kpair_iff hγ hβ hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · right
    have hγβ : γ ∈ β := hβ.toIsTransitive.transitive α hαβ γ hγα
    have hγSub : γ ⊆ β := (IsOrdinal.subset_iff (α := γ) (β := β)).mpr (Or.inr hγβ)
    have hαSub : α ⊆ β := (IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ)
    refine ⟨?_, Or.inl hγα⟩
    rw [ordinalMax_eq_right_of_subset hγSub, ordinalMax_eq_right_of_subset hαSub]
  · right
    have hγSub : γ ⊆ α := (IsOrdinal.subset_iff (α := γ) (β := α)).mpr (Or.inr hγα)
    refine ⟨?_, Or.inl hγα⟩
    rw [ordinalMax_eq_right_of_subset hγSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · left
    rw [ordinalMax_eq_left_of_subset ((IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα))]
    exact ordinalMax_lt_of_both_lt hγ hβ hγα hβα

/-- Decreasing the second coordinate and swapping (`⟨δ, α⟩ₖ < ⟨α, β⟩ₖ` for `δ ∈ β`). -/
theorem ordinalPairLT_swap_of_snd_lt {α β δ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hδβ : δ ∈ β) :
    OrdinalPairLT ⟨δ, α⟩ₖ ⟨α, β⟩ₖ := by
  have hδ : IsOrdinal δ := hβ.of_mem hδβ
  rw [ordinalPairLT_kpair_iff hδ hα hα hβ]
  rcases IsOrdinal.mem_trichotomy (α := α) (β := β) with hαβ | rfl | hβα
  · left
    rw [ordinalMax_eq_right_of_subset ((IsOrdinal.subset_iff (α := α) (β := β)).mpr (Or.inr hαβ))]
    exact ordinalMax_lt_of_both_lt hδ hα hδβ hαβ
  · right
    have hδSub : δ ⊆ α := (IsOrdinal.subset_iff (α := δ) (β := α)).mpr (Or.inr hδβ)
    refine ⟨?_, Or.inl hδβ⟩
    rw [ordinalMax_eq_right_of_subset hδSub, ordinalMax_eq_left_of_subset (subset_refl α)]
  · right
    have hδα : δ ∈ α := hα.toIsTransitive.transitive β hβα δ hδβ
    have hδSub : δ ⊆ α := (IsOrdinal.subset_iff (α := δ) (β := α)).mpr (Or.inr hδα)
    have hβSub : β ⊆ α := (IsOrdinal.subset_iff (α := β) (β := α)).mpr (Or.inr hβα)
    refine ⟨?_, Or.inl hδα⟩
    rw [ordinalMax_eq_right_of_subset hδSub, ordinalMax_eq_left_of_subset hβSub]

/-! ### Part 3: Mutually Recursive Valuation Functions `vbEqVal` and `vbMemVal` -/

noncomputable def vbEqFromHist (B h x y : V) : V :=
  (kpair.π₁ (h ‘ ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

noncomputable def vbMemFromHist (B h x y : V) : V :=
  (kpair.π₂ (h ‘ ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

instance vbEqFromHist.definable (B : V) : ℒₛₑₜ-function₃[V] (vbEqFromHist B) := by
  let := vbRank.definable B
  unfold vbEqFromHist
  definability

instance vbMemFromHist.definable (B : V) : ℒₛₑₜ-function₃[V] (vbMemFromHist B) := by
  let := vbRank.definable B
  unfold vbMemFromHist
  definability

def vbStepMemUB (B m O h x y b : V) : Prop :=
  b ∈ B ∧ ∀ t ∈ domain y, ⟨m ‘ ⟨vbEqFromHist B h x t, y ‘ t⟩ₖ, b⟩ₖ ∈ O

instance vbStepMemUB.definable (B m O : V) : ℒₛₑₜ-relation₄[V] (vbStepMemUB B m O) := by
  let := vbEqFromHist.definable B
  unfold vbStepMemUB
  definability

def vbStepMemRel (B m O h x y b : V) : Prop :=
  vbStepMemUB B m O h x y b ∧ ∀ d : V, vbStepMemUB B m O h x y d → ⟨b, d⟩ₖ ∈ O

instance vbStepMemRel.definable (B m O : V) : ℒₛₑₜ-relation₄[V] (vbStepMemRel B m O) := by
  let := vbStepMemUB.definable B m O
  unfold vbStepMemRel
  definability

def vbStepSubLB (B j c O h x y b : V) : Prop :=
  b ∈ B ∧ ∀ t ∈ domain x, ⟨b, j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B h t y⟩ₖ⟩ₖ ∈ O

instance vbStepSubLB.definable (B j c O : V) : ℒₛₑₜ-relation₄[V] (vbStepSubLB B j c O) := by
  let := vbMemFromHist.definable B
  unfold vbStepSubLB
  definability

def vbStepSubRel (B j c O h x y b : V) : Prop :=
  vbStepSubLB B j c O h x y b ∧ ∀ d : V, vbStepSubLB B j c O h x y d → ⟨d, b⟩ₖ ∈ O

instance vbStepSubRel.definable (B j c O : V) : ℒₛₑₜ-relation₄[V] (vbStepSubRel B j c O) := by
  let := vbStepSubLB.definable B j c O
  unfold vbStepSubRel
  definability

def vbStepEqRel (B j m c O h x y b : V) : Prop :=
  ∃ b₁ b₂ : V, vbStepSubRel B j c O h x y b₁ ∧ vbStepSubRel B j c O h y x b₂ ∧ b = m ‘ ⟨b₁, b₂⟩ₖ

instance vbStepEqRel.definable (B j m c O : V) :
    ℒₛₑₜ-relation₄[V] (vbStepEqRel B j m c O) := by
  let := vbStepSubRel.definable B j c O
  unfold vbStepEqRel
  definability

noncomputable def vbRecStepEq (B j m c O p h : V) : V :=
  sep ((vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B)
    (fun w ↦ vbStepEqRel B j m c O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w))
    (by let := vbStepEqRel.definable B j m c O; definability)

noncomputable def vbRecStepMem (B m O p h : V) : V :=
  sep ((vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B)
    (fun w ↦ vbStepMemRel B m O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w))
    (by let := vbStepMemRel.definable B m O; definability)

instance vbRecStepEq.definable (B j m c O : V) :
    ℒₛₑₜ-function₂[V] (vbRecStepEq B j m c O) := by
  let := vbLayer.definable B
  let := vbStepEqRel.definable B j m c O
  have hd : ℒₛₑₜ-relation₃[V] (fun E p h : V ↦
      ∀ w, w ∈ E ↔ w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ∧
        vbStepEqRel B j m c O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbRecStepEq B j m c O (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbRecStepEq, mem_sep_iff]

instance vbRecStepMem.definable (B m O : V) :
    ℒₛₑₜ-function₂[V] (vbRecStepMem B m O) := by
  let := vbLayer.definable B
  let := vbStepMemRel.definable B m O
  have hd : ℒₛₑₜ-relation₃[V] (fun M' p h : V ↦
      ∀ w, w ∈ M' ↔ w ∈ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ×ˢ B ∧
        vbStepMemRel B m O h (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)) (kpair.π₂ w)) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = vbRecStepMem B m O (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, vbRecStepMem, mem_sep_iff]

noncomputable def vbRecStep (B j m c z p h : V) : V :=
  ⟨vbRecStepEq B j m c (booleanOrder B m c z) p h,
   vbRecStepMem B m (booleanOrder B m c z) p h⟩ₖ

instance vbRecStep.definable (B j m c z : V) :
    ℒₛₑₜ-function₂[V] (vbRecStep B j m c z) := by
  let := vbRecStepEq.definable B j m c (booleanOrder B m c z)
  let := vbRecStepMem.definable B m (booleanOrder B m c z)
  unfold vbRecStep
  definability

/-- The transfinite recursion over `(IsOrdinalPair, OrdinalPairLT)` assigning to each ordinal pair
`⟨α, β⟩ₖ` the pair of internal functions `⟨E_{α,β}, M_{α,β}⟩ₖ` on `vbLayer B α ×ˢ vbLayer B β`. -/
noncomputable def vbValLayerTable (B j m c z p : V) : V :=
  classRecursion (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z) p

instance vbValLayerTable.definable (B j m c z : V) :
    ℒₛₑₜ-function₁[V] (vbValLayerTable B j m c z) :=
  classRecursion.definable (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z)

/-- The Boolean equality truth value `‖x = y‖^B` for `x, y ∈ V^B`. -/
noncomputable def vbEqVal (B j m c z x y : V) : V :=
  (kpair.π₁ (vbValLayerTable B j m c z ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

/-- The Boolean membership truth value `‖x ∈ y‖^B` for `x, y ∈ V^B`. -/
noncomputable def vbMemVal (B j m c z x y : V) : V :=
  (kpair.π₂ (vbValLayerTable B j m c z ⟨vbRank B x, vbRank B y⟩ₖ)) ‘ ⟨x, y⟩ₖ

/-- The one-sided inclusion truth value `‖x ⊆ y‖^B = ⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖^B)`. -/
noncomputable def vbSubVal (B j m c z x y : V) : V :=
  booleanFamilyMeet B m c z (domain x) (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ)

instance vbEqVal.definable (B j m c z : V) : ℒₛₑₜ-function₂[V] (vbEqVal B j m c z) := by
  let := vbValLayerTable.definable B j m c z
  let := vbRank.definable B
  unfold vbEqVal
  definability

instance vbMemVal.definable (B j m c z : V) : ℒₛₑₜ-function₂[V] (vbMemVal B j m c z) := by
  let := vbValLayerTable.definable B j m c z
  let := vbRank.definable B
  unfold vbMemVal
  definability

private theorem vbValLayerTable_eq {B j m c z p : V} (hp : IsOrdinalPair p) :
    vbValLayerTable B j m c z p =
      vbRecStep B j m c z p
        (classFunctionRestriction (vbValLayerTable B j m c z)
          (vbValLayerTable.definable B j m c z)
          (relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
            ordinalPairLT_isWellFoundedClassRelation.setLike p)) :=
  classRecursion_eq (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (vbRecStep B j m c z) (vbRecStep.definable B j m c z) hp

/-- Inductive verification that at every ordinal pair `⟨α, β⟩ₖ`, the recursion table produces
total internal functions `E_{α,β}, M_{α,β} ∈ B ^ (vbLayer B α ×ˢ vbLayer B β)`. -/
theorem vbValLayerTable_isFunctionPair {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ p : V, IsOrdinalPair p →
      kpair.π₁ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ∧
      kpair.π₂ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) := by
  have hB := hComp.1
  let := vbValLayerTable.definable B j m c z
  let := vbLayer.definable B
  apply classRelation_induction (IsOrdinalPair (V := V)) OrdinalPairLT
    IsOrdinalPair.definable OrdinalPairLT.definable
    ordinalPairLT_isWellFoundedClassRelation
    (fun p ↦
      kpair.π₁ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)) ∧
      kpair.π₂ (vbValLayerTable B j m c z p) ∈
        B ^ (vbLayer B (kpair.π₁ p) ×ˢ vbLayer B (kpair.π₂ p)))
    (by definability)
  intro p hp ih
  rcases hp with ⟨α, β, rfl, hα, hβ⟩
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  rw [hEqTable, kpair.π₁_kpair, kpair.π₂_kpair, kpair.π₁_kpair, kpair.π₂_kpair]
  have hHistVal : ∀ q : V, IsOrdinalPair q → OrdinalPairLT q ⟨α, β⟩ₖ →
      hist ‘ q = vbValLayerTable B j m c z q := by
    intro q hq hqlt
    have hqPred : q ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hq, hqlt⟩
    let : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    exact value_eq_of_kpair_mem (IsFunction.mem_function hist)
      (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
  -- Helper: `vbEqFromHist` and `vbMemFromHist` land in `B` whenever the pair is strictly smaller.
  have hEqHistMem (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hlt : OrdinalPairLT ⟨vbRank B x, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      vbEqFromHist B hist x y ∈ B := by
    have hPairOrd := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    have hFun := (ih _ hPairOrd hlt).1
    rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
    unfold vbEqFromHist
    rw [hHistVal _ hPairOrd hlt]
    exact range_subset_of_mem_function hFun _
      (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))
  have hMemHistMem (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hlt : OrdinalPairLT ⟨vbRank B x, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      vbMemFromHist B hist x y ∈ B := by
    have hPairOrd := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    have hFun := (ih _ hPairOrd hlt).2
    rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
    unfold vbMemFromHist
    rw [hHistVal _ hPairOrd hlt]
    exact range_subset_of_mem_function hFun _
      (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))
  let := vbEqFromHist.definable B
  let := vbMemFromHist.definable B
  let O := booleanOrder B m c z
  -- Helper: existence/uniqueness of `vbStepSubRel` for `x ∈ L_γ, y ∈ L_δ` with `(t, y) < (α, β)`.
  have hSubExists (x y : V) (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
      (hDomLt : ∀ t ∈ domain x, OrdinalPairLT ⟨vbRank B t, vbRank B y⟩ₖ ⟨α, β⟩ₖ) :
      ∃! b : V, vbStepSubRel B j c O hist x y b := by
    let H : V := sep B (fun u ↦ ∃ t ∈ domain x, u = j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B hist t y⟩ₖ)
      (by definability)
    have hH : ∀ u, u ∈ H ↔ ∃ t ∈ domain x, u = j ‘ ⟨c ‘ (x ‘ t), vbMemFromHist B hist t y⟩ₖ := by
      intro u
      simp only [H, mem_sep_iff]
      constructor
      · exact And.right
      · rintro ⟨t, ht, rfl⟩
        have hValB := vbVal_mem_carrier hx ht
        have hMemB := hMemHistMem t y (inBooleanUniverse_of_mem_domain hx ht) hy (hDomLt t ht)
        exact ⟨hB.join_mem (hB.compl_mem hValB) hMemB, t, ht, rfl⟩
    obtain ⟨b, hbMeet⟩ := (hComp.2 H sep_subset).2
    have hLB : ∀ d : V, BooleanLowerBound B m c z H d ↔ vbStepSubLB B j c O hist x y d := by
      intro d
      simp only [BooleanLowerBound, vbStepSubLB, O]
      apply and_congr_right
      intro _
      constructor
      · intro hAll t ht
        exact hAll _ ((hH _).mpr ⟨t, ht, rfl⟩)
      · intro hAll u hu
        obtain ⟨t, ht, rfl⟩ := (hH u).mp hu
        exact hAll t ht
    have hbRel : vbStepSubRel B j c O hist x y b :=
      ⟨(hLB b).mp hbMeet.1, fun d hd ↦ hbMeet.2 d ((hLB d).mpr hd)⟩
    refine ExistsUnique.intro b hbRel ?_
    intro b' hb'
    exact hB.order_antisymm hb'.1.1 hbRel.1.1 (hbRel.2 b' hb'.1) (hb'.2 b hbRel.1)
  constructor
  · -- `E_{α, β} ∈ B ^ (L_α ×ˢ L_β)`
    apply mem_function.intro (by
      intro w hw
      have hwProd := (mem_sep_iff.mp hw).1
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hwProd)
    intro pair hpair
    obtain ⟨x, hxL, y, hyL, rfl⟩ := mem_prod_iff.mp hpair
    obtain ⟨hxV, hxRank⟩ := (mem_vbLayer_iff hα).mp hxL
    obtain ⟨hyV, hyRank⟩ := (mem_vbLayer_iff hβ).mp hyL
    obtain ⟨b₁, hb₁, hb₁Uniq⟩ := hSubExists x y hxV hyV (fun t ht ↦ by
      have hlt := vbRank_lt_of_mem_domain hxV ht
      rw [hxRank] at hlt
      rw [hyRank]
      exact ordinalPairLT_of_fst_lt hα hβ hlt)
    obtain ⟨b₂, hb₂, hb₂Uniq⟩ := hSubExists y x hyV hxV (fun s hs ↦ by
      have hlt := vbRank_lt_of_mem_domain hyV hs
      rw [hyRank] at hlt
      rw [hxRank]
      exact ordinalPairLT_swap_of_snd_lt hα hβ hlt)
    have hbMem : m ‘ ⟨b₁, b₂⟩ₖ ∈ B := hB.meet_mem hb₁.1.1 hb₂.1.1
    refine ExistsUnique.intro (m ‘ ⟨b₁, b₂⟩ₖ) ?_ ?_
    · exact mem_sep_iff.mpr
        ⟨by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
            kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hxL, hyL⟩, hbMem⟩,
         by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using ⟨b₁, b₂, hb₁, hb₂, rfl⟩⟩
    · intro b hb
      have hRel : vbStepEqRel B j m c O hist x y b := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb).2
      obtain ⟨b₁', b₂', hb₁', hb₂', rfl⟩ := hRel
      rw [hb₁Uniq b₁' hb₁', hb₂Uniq b₂' hb₂']
  · -- `M_{α, β} ∈ B ^ (L_α ×ˢ L_β)`
    apply mem_function.intro (by
      intro w hw
      have hwProd := (mem_sep_iff.mp hw).1
      simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hwProd)
    intro pair hpair
    obtain ⟨x, hxL, y, hyL, rfl⟩ := mem_prod_iff.mp hpair
    obtain ⟨hxV, hxRank⟩ := (mem_vbLayer_iff hα).mp hxL
    obtain ⟨hyV, hyRank⟩ := (mem_vbLayer_iff hβ).mp hyL
    let H : V := sep B (fun u ↦ ∃ t ∈ domain y, u = m ‘ ⟨vbEqFromHist B hist x t, y ‘ t⟩ₖ)
      (by definability)
    have hH : ∀ u, u ∈ H ↔ ∃ t ∈ domain y, u = m ‘ ⟨vbEqFromHist B hist x t, y ‘ t⟩ₖ := by
      intro u
      simp only [H, mem_sep_iff]
      constructor
      · exact And.right
      · rintro ⟨t, ht, rfl⟩
        have hlt := vbRank_lt_of_mem_domain hyV ht
        rw [hyRank] at hlt
        have hEqB := hEqHistMem x t hxV (inBooleanUniverse_of_mem_domain hyV ht)
          (by rw [hxRank]; exact ordinalPairLT_of_snd_lt hα hβ hlt)
        exact ⟨hB.meet_mem hEqB (vbVal_mem_carrier hyV ht), t, ht, rfl⟩
    obtain ⟨b, hbJoin⟩ := (hComp.2 H sep_subset).1
    have hUB : ∀ d : V, BooleanUpperBound B m c z H d ↔ vbStepMemUB B m O hist x y d := by
      intro d
      simp only [BooleanUpperBound, vbStepMemUB, O]
      apply and_congr_right
      intro _
      constructor
      · intro hAll t ht
        exact hAll _ ((hH _).mpr ⟨t, ht, rfl⟩)
      · intro hAll u hu
        obtain ⟨t, ht, rfl⟩ := (hH u).mp hu
        exact hAll t ht
    have hbRel : vbStepMemRel B m O hist x y b :=
      ⟨(hUB b).mp hbJoin.1, fun d hd ↦ hbJoin.2 d ((hUB d).mpr hd)⟩
    refine ExistsUnique.intro b ?_ ?_
    · exact mem_sep_iff.mpr
        ⟨by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using
            kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hxL, hyL⟩, hbRel.1.1⟩,
         by simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using hbRel⟩
    · intro b' hb'
      have hRel' : vbStepMemRel B m O hist x y b' := by
        simpa only [kpair.π₁_kpair, kpair.π₂_kpair] using (mem_sep_iff.mp hb').2
      exact hB.order_antisymm hRel'.1.1 hbRel.1.1 (hRel'.2 b hbRel.1) (hbRel.2 b' hRel'.1)

/-! ### Exact Recursive Equations for `vbEqVal` and `vbMemVal` -/

theorem vbEqVal_mem {B j m c z o x y : V} (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y ∈ B := by
  have hPair := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hPair).1
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  exact range_subset_of_mem_function hFun _
    (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))

theorem vbMemVal_mem {B j m c z o x y : V} (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z x y ∈ B := by
  have hPair := IsOrdinalPair.mk (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hPair).2
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  exact range_subset_of_mem_function hFun _
    (value_mem_range hFun (kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩))

/-- The exact recursive specification of `‖x ∈ y‖^B`:
`‖x ∈ y‖^B = ⋁_{t ∈ dom y} (‖x = t‖^B ∧ y(t))`. -/
theorem vbMemVal_isFamilyJoin {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyJoin B m c z (domain y)
      (fun t ↦ m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) (vbMemVal B j m c z x y) := by
  set α := vbRank B x
  set β := vbRank B y
  have hα := vbRank_isOrdinal B x
  have hβ := vbRank_isOrdinal B y
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hpOrd).2
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  have hPairIn : ⟨⟨x, y⟩ₖ, vbMemVal B j m c z x y⟩ₖ ∈
      kpair.π₂ (vbValLayerTable B j m c z ⟨α, β⟩ₖ) := by
    have hDom : ⟨x, y⟩ₖ ∈ vbLayer B α ×ˢ vbLayer B β :=
      kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩
    obtain ⟨b, _, hkb⟩ := exists_of_mem_function hFun ⟨x, y⟩ₖ hDom
    have hVal : vbMemVal B j m c z x y = b := value_eq_of_kpair_mem hFun hkb
    exact hVal.symm ▸ hkb
  rw [hEqTable, kpair.π₂_kpair] at hPairIn
  have hRel : vbStepMemRel B m (booleanOrder B m c z) hist x y (vbMemVal B j m c z x y) := by
    simpa only [vbRecStepMem, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hPairIn).2
  have hHistEq (t : V) (ht : t ∈ domain y) :
      vbEqFromHist B hist x t = vbEqVal B j m c z x t := by
    have hlt := vbRank_lt_of_mem_domain hy ht
    have hqOrd := IsOrdinalPair.mk hα (vbRank_isOrdinal B t)
    have hqlt : OrdinalPairLT ⟨α, vbRank B t⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_of_snd_lt hα hβ hlt
    have hqPred : ⟨α, vbRank B t⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    let : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨α, vbRank B t⟩ₖ = vbValLayerTable B j m c z ⟨α, vbRank B t⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbEqFromHist vbEqVal
    rw [hVal]
  refine ⟨hRel.1.1, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [← hHistEq t ht]
    exact hRel.1.2 t ht
  · intro d hd hUb
    apply hRel.2 d
    refine ⟨hd, fun t ht ↦ ?_⟩
    rw [hHistEq t ht]
    exact hUb t ht

theorem vbMemVal_eq_familyJoin {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbMemVal B j m c z x y =
      booleanFamilyJoin B m c z (domain y) (fun t ↦ m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ) :=
  (hComp.1.booleanFamilyJoin_eq_of (vbMemVal_isFamilyJoin hComp hx hy)).symm

/-- The exact recursive specification of `‖x = y‖^B`:
`‖x = y‖^B = (⋀_{t ∈ dom x} (c(x(t)) ∨ ‖t ∈ y‖^B)) ∧ (⋀_{s ∈ dom y} (c(y(s)) ∨ ‖s ∈ x‖^B))`. -/
theorem vbEqVal_spec {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) (vbSubVal B j m c z x y) ∧
    IsBooleanFamilyMeet B m c z (domain y)
      (fun s ↦ j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ) (vbSubVal B j m c z y x) ∧
    vbEqVal B j m c z x y = m ‘ ⟨vbSubVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ := by
  have hB := hComp.1
  set α := vbRank B x
  set β := vbRank B y
  have hα := vbRank_isOrdinal B x
  have hβ := vbRank_isOrdinal B y
  have hpOrd : IsOrdinalPair ⟨α, β⟩ₖ := IsOrdinalPair.mk hα hβ
  set Pred := relationExtensionSet (IsOrdinalPair (V := V)) OrdinalPairLT
    ordinalPairLT_isWellFoundedClassRelation.setLike ⟨α, β⟩ₖ
  set hist := classFunctionRestriction (vbValLayerTable B j m c z)
    (vbValLayerTable.definable B j m c z) Pred
  have hFun := (vbValLayerTable_isFunctionPair hComp _ hpOrd).1
  rw [kpair.π₁_kpair, kpair.π₂_kpair] at hFun
  have hEqTable : vbValLayerTable B j m c z ⟨α, β⟩ₖ =
      ⟨vbRecStepEq B j m c (booleanOrder B m c z) ⟨α, β⟩ₖ hist,
       vbRecStepMem B m (booleanOrder B m c z) ⟨α, β⟩ₖ hist⟩ₖ :=
    vbValLayerTable_eq hpOrd
  have hPairIn : ⟨⟨x, y⟩ₖ, vbEqVal B j m c z x y⟩ₖ ∈
      kpair.π₁ (vbValLayerTable B j m c z ⟨α, β⟩ₖ) := by
    have hDom : ⟨x, y⟩ₖ ∈ vbLayer B α ×ˢ vbLayer B β :=
      kpair_mem_iff.mpr ⟨mem_vbLayer_vbRank hx, mem_vbLayer_vbRank hy⟩
    obtain ⟨b, _, hkb⟩ := exists_of_mem_function hFun ⟨x, y⟩ₖ hDom
    have hVal : vbEqVal B j m c z x y = b := value_eq_of_kpair_mem hFun hkb
    exact hVal.symm ▸ hkb
  rw [hEqTable, kpair.π₁_kpair] at hPairIn
  have hRel : vbStepEqRel B j m c (booleanOrder B m c z) hist x y (vbEqVal B j m c z x y) := by
    simpa only [vbRecStepEq, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hPairIn).2
  obtain ⟨b₁, b₂, hb₁, hb₂, hEqMeet⟩ := hRel
  have hHistMemLeft (t : V) (ht : t ∈ domain x) :
      vbMemFromHist B hist t y = vbMemVal B j m c z t y := by
    have hlt := vbRank_lt_of_mem_domain hx ht
    have hqOrd := IsOrdinalPair.mk (vbRank_isOrdinal B t) hβ
    have hqlt : OrdinalPairLT ⟨vbRank B t, β⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_of_fst_lt hα hβ hlt
    have hqPred : ⟨vbRank B t, β⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    let : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨vbRank B t, β⟩ₖ = vbValLayerTable B j m c z ⟨vbRank B t, β⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbMemFromHist vbMemVal
    rw [hVal]
  have hHistMemRight (s : V) (hs : s ∈ domain y) :
      vbMemFromHist B hist s x = vbMemVal B j m c z s x := by
    have hlt := vbRank_lt_of_mem_domain hy hs
    have hqOrd := IsOrdinalPair.mk (vbRank_isOrdinal B s) hα
    have hqlt : OrdinalPairLT ⟨vbRank B s, α⟩ₖ ⟨α, β⟩ₖ := ordinalPairLT_swap_of_snd_lt hα hβ hlt
    have hqPred : ⟨vbRank B s, α⟩ₖ ∈ Pred :=
      (mem_relationExtensionSet _ _ _ _ _).mpr ⟨hpOrd, hqOrd, hqlt⟩
    let : IsFunction hist := classFunctionRestriction.isFunction _ _ _
    have hVal : hist ‘ ⟨vbRank B s, α⟩ₖ = vbValLayerTable B j m c z ⟨vbRank B s, α⟩ₖ :=
      value_eq_of_kpair_mem (IsFunction.mem_function hist)
        (kpair_mem_classFunctionRestriction.mpr ⟨hqPred, rfl⟩)
    unfold vbMemFromHist vbMemVal
    rw [hVal]
  have hb₁Meet : IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) b₁ := by
    refine ⟨hb₁.1.1, fun t ht ↦ ?_, fun d hd hLow ↦ hb₁.2 d ⟨hd, fun t ht ↦ ?_⟩⟩
    · dsimp only; rw [← hHistMemLeft t ht]; exact hb₁.1.2 t ht
    · rw [hHistMemLeft t ht]; exact hLow t ht
  have hb₂Meet : IsBooleanFamilyMeet B m c z (domain y)
      (fun s ↦ j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ) b₂ := by
    refine ⟨hb₂.1.1, fun s hs ↦ ?_, fun d hd hLow ↦ hb₂.2 d ⟨hd, fun s hs ↦ ?_⟩⟩
    · dsimp only; rw [← hHistMemRight s hs]; exact hb₂.1.2 s hs
    · rw [hHistMemRight s hs]; exact hLow s hs
  have hSub₁ : vbSubVal B j m c z x y = b₁ := hB.booleanFamilyMeet_eq_of hb₁Meet
  have hSub₂ : vbSubVal B j m c z y x = b₂ := hB.booleanFamilyMeet_eq_of hb₂Meet
  rw [hSub₁, hSub₂]
  exact ⟨hb₁Meet, hb₂Meet, hEqMeet⟩

theorem vbSubVal_isFamilyMeet {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    IsBooleanFamilyMeet B m c z (domain x)
      (fun t ↦ j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ) (vbSubVal B j m c z x y) :=
  (vbEqVal_spec hComp hx hy).1

theorem vbSubVal_mem {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbSubVal B j m c z x y ∈ B :=
  (vbSubVal_isFamilyMeet hComp hx hy).1

theorem vbEqVal_eq_meet_sub {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y = m ‘ ⟨vbSubVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ :=
  (vbEqVal_spec hComp hx hy).2.2

theorem meet_eq_val_le_vbMemVal {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain y) :
    ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, vbMemVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z :=
  (vbMemVal_isFamilyJoin hComp hx hy).2.1 t ht

end FFL.FirstOrder.SetTheory

/-! ## BooleanUniverseAxioms -/

namespace FFL.FirstOrder.SetTheory

/-! ### Boolean-Valued Equality and Congruence Axioms for `V^B`

For any complete Boolean algebra `(B, j, m, c, z, o)` in `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`), we prove
that the mutually recursive valuations `vbEqVal` (`‖x = y‖`) and `vbMemVal` (`‖x ∈ y‖`) on `V^B`
satisfy all four Boolean-valued structure axioms:
1. **Symmetry** (`vbEqVal_symm`): `‖x = y‖ = ‖y = x‖`.
2. **Reflexivity** (`vbEqVal_refl`): `‖x = x‖ = o`, proved by ordinal induction on `vbRank B x`
   simultaneously with `vbMemVal_ge_val` (`∀ t ∈ dom x, x(t) ≤_B ‖t ∈ x‖`).
3. **Simultaneous triple induction** (`vb_triple_inequalities`): by nested ordinal induction on the
   descending-sorted rank triple `(μ₁, μ₂, μ₃)` of `(vbRank B x, vbRank B y, vbRank B w)`:
   - **(1) Transitivity** (`vbEqVal_trans`): `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖` (using (3) & IH),
   - **(2) Left congruence** (`vbMemVal_congr_left`): `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`
     (using (1) & IH & least upper bounds),
   - **(3) Right congruence** (`vbMemVal_congr_right`): `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`
     (using (2) & IH & least upper bounds).
4. **4-variable congruence** (`vbMemVal_congr`):
   `‖x ∈ y‖ ∧ ‖x' = x‖ ∧ ‖y' = y‖ ≤_B ‖x' ∈ y'‖`.
5. **Stage-wise Boolean-valued structures** (`vbStage_isBooleanValuedStructureOn`): for every
   ordinal `α`, restricting `vbEqVal` and `vbMemVal` to `vbStage B α ×ˢ vbStage B α` yields a
   literal set-sized `IsBooleanValuedStructureOn`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Residuation Helpers for `vbSubVal`, `vbEqVal`, and `vbMemVal` -/

theorem meet_vbEqVal_val_le_vbMemVal_left {B j m c z o x y t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ht : t ∈ domain x) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, x ‘ t⟩ₖ, vbMemVal B j m c z t y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have htV := inBooleanUniverse_of_mem_domain hx ht
  have hSubXY := vbSubVal_mem hComp hx hy
  have hSubYX := vbSubVal_mem hComp hy hx
  have hValB := vbVal_mem_carrier hx ht
  have hMemB := vbMemVal_mem hComp htV hy
  have hEqLeSub : ⟨vbEqVal B j m c z x y, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
    rw [vbEqVal_eq_meet_sub hComp hx hy]
    exact hB.meet_le_left hSubXY hSubYX
  have hSubLe : ⟨vbSubVal B j m c z x y,
      j ‘ ⟨c ‘ (x ‘ t), vbMemVal B j m c z t y⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
    (vbSubVal_isFamilyMeet hComp hx hy).2.1 t ht
  have hEqLe := hB.order_trans (vbEqVal_mem hComp hx hy) hSubXY
    (hB.join_mem (hB.compl_mem hValB) hMemB) hEqLeSub hSubLe
  exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy) hValB hMemB).mpr hEqLe

theorem meet_vbEqVal_val_le_vbMemVal_right {B j m c z o x y s : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hs : s ∈ domain y) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, y ‘ s⟩ₖ, vbMemVal B j m c z s x⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hsV := inBooleanUniverse_of_mem_domain hy hs
  have hSubXY := vbSubVal_mem hComp hx hy
  have hSubYX := vbSubVal_mem hComp hy hx
  have hValB := vbVal_mem_carrier hy hs
  have hMemB := vbMemVal_mem hComp hsV hx
  have hEqLeSub : ⟨vbEqVal B j m c z x y, vbSubVal B j m c z y x⟩ₖ ∈ booleanOrder B m c z := by
    rw [vbEqVal_eq_meet_sub hComp hx hy]
    exact hB.meet_le_right hSubXY hSubYX
  have hSubLe : ⟨vbSubVal B j m c z y x,
      j ‘ ⟨c ‘ (y ‘ s), vbMemVal B j m c z s x⟩ₖ⟩ₖ ∈ booleanOrder B m c z :=
    (vbSubVal_isFamilyMeet hComp hy hx).2.1 s hs
  have hEqLe := hB.order_trans (vbEqVal_mem hComp hx hy) hSubYX
    (hB.join_mem (hB.compl_mem hValB) hMemB) hEqLeSub hSubLe
  exact (hB.meet_le_iff_le_compl_join_right (vbEqVal_mem hComp hx hy) hValB hMemB).mpr hEqLe

theorem le_vbSubVal_of_meet_val_le {B j m c z o x y d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hd : d ∈ B)
    (hAll : ∀ t ∈ domain x,
      ⟨m ‘ ⟨d, x ‘ t⟩ₖ, vbMemVal B j m c z t y⟩ₖ ∈ booleanOrder B m c z) :
    ⟨d, vbSubVal B j m c z x y⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (vbSubVal_isFamilyMeet hComp hx hy).2.2 d hd
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hx ht
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right hd (vbVal_mem_carrier hx ht)
    (vbMemVal_mem hComp htV hy)).mp (hAll t ht)

/-- Least-upper-bound elimination for `‖x ∈ y‖ ∧ a ≤_B d`: it suffices to check
`(‖x = t‖ ∧ y(t)) ∧ a ≤_B d` for every `t ∈ dom y`. -/
theorem meet_vbMemVal_le_of_domain {B j m c z o x y a d : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (ha : a ∈ B) (hd : d ∈ B)
    (hAll : ∀ t ∈ domain y,
      ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, a⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z) :
    ⟨m ‘ ⟨vbMemVal B j m c z x y, a⟩ₖ, d⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  apply (hB.meet_le_iff_le_compl_join_right (vbMemVal_mem hComp hx hy) ha hd).mpr
  apply (vbMemVal_isFamilyJoin hComp hx hy).2.2 _ (hB.join_mem (hB.compl_mem ha) hd)
  intro t ht
  have htV := inBooleanUniverse_of_mem_domain hy ht
  have hTermB := hB.meet_mem (vbEqVal_mem hComp hx htV) (vbVal_mem_carrier hy ht)
  dsimp only
  exact (hB.meet_le_iff_le_compl_join_right hTermB ha hd).mp (hAll t ht)

/-! ### Part 1: Symmetry and Reflexivity -/

/-- Symmetry of Boolean equality in `V^B`: `‖x = y‖^B = ‖y = x‖^B`. -/
theorem vbEqVal_symm {B j m c z o x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) :
    vbEqVal B j m c z x y = vbEqVal B j m c z y x := by
  rw [vbEqVal_eq_meet_sub hComp hx hy, vbEqVal_eq_meet_sub hComp hy hx]
  exact hComp.1.meet_comm (vbSubVal_mem hComp hx hy) (vbSubVal_mem hComp hy hx)

private def VBReflLevel (B j m c z o O α : V) : Prop :=
  ∀ x : V, InBooleanUniverse B x → vbRank B x = α →
    vbEqVal B j m c z x x = o ∧
    ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ O

private instance VBReflLevel.definable (B j m c z o O : V) :
    ℒₛₑₜ-predicate[V] (VBReflLevel B j m c z o O) := by
  let := InBooleanUniverse.definable B
  let := vbRank.definable B
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  unfold VBReflLevel
  definability

/-- Simultaneous induction for reflexivity (`‖x = x‖^B = o`) and the domain lower bound
(`∀ t ∈ dom x, x(t) ≤_B ‖t ∈ x‖^B`). -/
theorem vbEqVal_refl_and_val_le_mem {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x : V, InBooleanUniverse B x →
      vbEqVal B j m c z x x = o ∧
      ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hOrd : ∀ α : Ordinal V, VBReflLevel B j m c z o (booleanOrder B m c z) α.val := by
    apply transfinite_induction
      (P := VBReflLevel B j m c z o (booleanOrder B m c z))
      (VBReflLevel.definable B j m c z o (booleanOrder B m c z))
    intro α ih x hx hRank
    have hGe : ∀ t ∈ domain x, ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z := by
      intro t ht
      have htV := inBooleanUniverse_of_mem_domain hx ht
      have hRankT : IsOrdinal (vbRank B t) := vbRank_isOrdinal B t
      have hlt : vbRank B t ∈ α.val := hRank ▸ vbRank_lt_of_mem_domain hx ht
      have hReflT : vbEqVal B j m c z t t = o :=
        (ih (IsOrdinal.toOrdinal (vbRank B t)) (Ordinal.lt_def.mpr (by simpa using hlt))
          t htV rfl).1
      have hLe := meet_eq_val_le_vbMemVal hComp htV hx ht
      rw [hReflT, hB.meet_comm hB.one_mem (vbVal_mem_carrier hx ht),
        hB.meet_one (vbVal_mem_carrier hx ht)] at hLe
      exact hLe
    have hSubOne : vbSubVal B j m c z x x = o := by
      apply hB.eq_one_of_one_le (vbSubVal_mem hComp hx hx)
      apply le_vbSubVal_of_meet_val_le hComp hx hx hB.one_mem
      intro t ht
      rw [hB.meet_comm hB.one_mem (vbVal_mem_carrier hx ht),
        hB.meet_one (vbVal_mem_carrier hx ht)]
      exact hGe t ht
    refine ⟨?_, hGe⟩
    rw [vbEqVal_eq_meet_sub hComp hx hx, hSubOne, hB.meet_self hB.one_mem]
  intro x hx
  have hRankX : IsOrdinal (vbRank B x) := vbRank_isOrdinal B x
  exact hOrd (IsOrdinal.toOrdinal (vbRank B x)) x hx rfl

/-- Reflexivity of Boolean equality in `V^B`: `‖x = x‖^B = o`. -/
theorem vbEqVal_refl {B j m c z o x : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hx : InBooleanUniverse B x) :
    vbEqVal B j m c z x x = o :=
  (vbEqVal_refl_and_val_le_mem hComp x hx).1

/-- Every element `t ∈ dom x` satisfies `x(t) ≤_B ‖t ∈ x‖^B`. -/
theorem vbMemVal_ge_val {B j m c z o x t : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (ht : t ∈ domain x) :
    ⟨x ‘ t, vbMemVal B j m c z t x⟩ₖ ∈ booleanOrder B m c z :=
  (vbEqVal_refl_and_val_le_mem hComp x hx).2 t ht

/-! ### Part 2: Descending-Sorted Ordinal Triples for Symmetric Triple Induction -/

/-- Minimum of two ordinals, realized as intersection. -/
noncomputable def ordinalMin (α β : V) : V := α ∩ β

instance ordinalMin.definable : ℒₛₑₜ-function₂[V] ordinalMin := by
  unfold ordinalMin
  definability

private theorem ordinalMin_eq_left_of_subset {α β : V} (h : α ⊆ β) : ordinalMin α β = α := by
  ext u
  simp only [ordinalMin, mem_inter_iff]
  exact ⟨fun hu ↦ hu.1, fun hu ↦ ⟨hu, h u hu⟩⟩

private theorem ordinalMin_eq_right_of_subset {α β : V} (h : β ⊆ α) : ordinalMin α β = β := by
  ext u
  simp only [ordinalMin, mem_inter_iff]
  exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨h u hu, hu⟩⟩

private theorem ordinalMax_eq_left {α β : V} (h : β ⊆ α) : ordinalMax α β = α :=
  union_eq_iff_right.mpr h

private theorem ordinalMax_eq_right {α β : V} (h : α ⊆ β) : ordinalMax α β = β :=
  union_eq_iff_left.mpr h

theorem ordinalMin_isOrdinal {α β : V} (hα : IsOrdinal α) (hβ : IsOrdinal β) :
    IsOrdinal (ordinalMin α β) := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMin_eq_left_of_subset h]
  · rwa [ordinalMin_eq_right_of_subset h]

/-- Largest of three ordinals. -/
noncomputable def ordinalTripleMax (α β γ : V) : V := ordinalMax α (ordinalMax β γ)

/-- Middle of three ordinals. -/
noncomputable def ordinalTripleMid (α β γ : V) : V :=
  ordinalMin (ordinalMax α β) (ordinalMax (ordinalMin α β) γ)

/-- Smallest of three ordinals. -/
noncomputable def ordinalTripleMin (α β γ : V) : V := ordinalMin α (ordinalMin β γ)

instance ordinalTripleMax.definable : ℒₛₑₜ-function₃[V] ordinalTripleMax := by
  unfold ordinalTripleMax; definability

instance ordinalTripleMid.definable : ℒₛₑₜ-function₃[V] ordinalTripleMid := by
  unfold ordinalTripleMid; definability

instance ordinalTripleMin.definable : ℒₛₑₜ-function₃[V] ordinalTripleMin := by
  unfold ordinalTripleMin; definability

private theorem ordinalTripleMax_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMax α β γ) :=
  ordinalMax_isOrdinal hα (ordinalMax_isOrdinal hβ hγ)

private theorem ordinalTripleMid_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMid α β γ) :=
  ordinalMin_isOrdinal (ordinalMax_isOrdinal hα hβ)
    (ordinalMax_isOrdinal (ordinalMin_isOrdinal hα hβ) hγ)

private theorem ordinalTripleMin_isOrdinal {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) :
    IsOrdinal (ordinalTripleMin α β γ) :=
  ordinalMin_isOrdinal hα (ordinalMin_isOrdinal hβ hγ)

private theorem ordinalTripleSorted_swap12 (α β γ : V) :
    ordinalTripleMax α β γ = ordinalTripleMax β α γ ∧
    ordinalTripleMid α β γ = ordinalTripleMid β α γ ∧
    ordinalTripleMin α β γ = ordinalTripleMin β α γ := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax ordinalMax
    ext u; simp only [mem_union_iff]; tauto
  · unfold ordinalTripleMid ordinalMax ordinalMin
    ext u; simp only [mem_inter_iff, mem_union_iff]; tauto
  · unfold ordinalTripleMin ordinalMin
    ext u; simp only [mem_inter_iff]; tauto

private theorem ordinalTripleSorted_swap23 (α β γ : V) :
    ordinalTripleMax α β γ = ordinalTripleMax α γ β ∧
    ordinalTripleMid α β γ = ordinalTripleMid α γ β ∧
    ordinalTripleMin α β γ = ordinalTripleMin α γ β := by
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax ordinalMax
    ext u; simp only [mem_union_iff]; tauto
  · unfold ordinalTripleMid ordinalMax ordinalMin
    ext u; simp only [mem_inter_iff, mem_union_iff]; tauto
  · unfold ordinalTripleMin ordinalMin
    ext u; simp only [mem_inter_iff]; tauto

private theorem ordinalTripleSorted_of_ordered {a b c : V}
    (hab : b ⊆ a) (hbc : c ⊆ b) :
    ordinalTripleMax a b c = a ∧
    ordinalTripleMid a b c = b ∧
    ordinalTripleMin a b c = c := by
  have hac : c ⊆ a := subset_trans hbc hab
  refine ⟨?_, ?_, ?_⟩
  · unfold ordinalTripleMax
    rw [ordinalMax_eq_left hbc, ordinalMax_eq_left hab]
  · unfold ordinalTripleMid
    rw [ordinalMax_eq_left hab, ordinalMin_eq_right_of_subset hab,
      ordinalMax_eq_left hbc, ordinalMin_eq_right_of_subset hab]
  · unfold ordinalTripleMin
    rw [ordinalMin_eq_right_of_subset hbc, ordinalMin_eq_right_of_subset hac]

private theorem ordinalMax_lt_of_lt {α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hαγ : α ∈ γ) (hβγ : β ∈ γ) :
    ordinalMax α β ∈ γ := by
  rcases IsOrdinal.subset_or_supset (α := α) (β := β) with h | h
  · rwa [ordinalMax_eq_right h]
  · rwa [ordinalMax_eq_left h]

/-- Strictly decreasing the first ordinal of a triple strictly decreases its descending-sorted
triple in `OrdinalLex3`. -/
private theorem ordinalTripleSorted_lt_of_fst {α' α β γ : V}
    (hα : IsOrdinal α) (hβ : IsOrdinal β) (hγ : IsOrdinal γ) (hα' : α' ∈ α) :
    OrdinalLex3
      (ordinalTripleMax α' β γ) (ordinalTripleMid α' β γ) (ordinalTripleMin α' β γ)
      (ordinalTripleMax α β γ) (ordinalTripleMid α β γ) (ordinalTripleMin α β γ) := by
  have hα'Ord : IsOrdinal α' := hα.of_mem hα'
  -- WLOG `γ ⊆ β` by `ordinalTripleSorted_swap23`.
  suffices hWlog : ∀ {u v : V}, IsOrdinal u → IsOrdinal v → v ⊆ u →
      OrdinalLex3
        (ordinalTripleMax α' u v) (ordinalTripleMid α' u v) (ordinalTripleMin α' u v)
        (ordinalTripleMax α u v) (ordinalTripleMid α u v) (ordinalTripleMin α u v) by
    rcases IsOrdinal.subset_or_supset (α := β) (β := γ) with hβγ | hγβ
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap23 α' β γ
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 α β γ
      rw [h1, h2, h3, h4, h5, h6]
      exact hWlog hγ hβ hβγ
    · exact hWlog hβ hγ hγβ
  intro u v hu hv hvu
  rcases IsOrdinal.mem_trichotomy (α := u) (β := α) with huα | huEq | hαu
  · -- Case 1: `v ⊆ u < α` -> sorted of `(α, u, v)` is `(α, u, v)`, and `Max(α', u, v) < α`.
    have huSub : u ⊆ α := (IsOrdinal.subset_iff (α := u) (β := α)).mpr (Or.inr huα)
    obtain ⟨hMax, _, _⟩ := ordinalTripleSorted_of_ordered huSub hvu
    rw [hMax]
    left
    unfold ordinalTripleMax
    rw [ordinalMax_eq_left hvu]
    exact ordinalMax_lt_of_lt hα'Ord hu hα' huα
  · -- Case 2: `α = u ≥ v` -> sorted of `(α, α, v)` is `(α, α, v)`; `α' < α`.
    subst u
    obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered (subset_refl α) hvu
    rw [hMax, hMid, hMin]
    have hα'Sub : α' ⊆ α := (IsOrdinal.subset_iff (α := α') (β := α)).mpr (Or.inr hα')
    -- Compare `α'` vs `v`.
    rcases IsOrdinal.subset_or_supset (α := α') (β := v) with hα'v | hvα'
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α' α v
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 α α' v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hvu hα'v
      rw [h1, h2, h3, h4, h5, h6, hMax', hMid', hMin']
      rcases (IsOrdinal.subset_iff (α := v) (β := α)).mp hvu with rfl | hvα
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩
      · exact Or.inr ⟨rfl, Or.inl hvα⟩
    · obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α' α v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hα'Sub hvα'
      rw [h1, h2, h3, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inl hα'⟩
  · -- Case 3: `α < u`, with `v ⊆ u`.
    have hαSubU : α ⊆ u := (IsOrdinal.subset_iff (α := α) (β := u)).mpr (Or.inr hαu)
    have hα'u : α' ∈ u := hu.toIsTransitive.transitive α hαu α' hα'
    have hα'SubU : α' ⊆ u := (IsOrdinal.subset_iff (α := α') (β := u)).mpr (Or.inr hα'u)
    rcases IsOrdinal.mem_trichotomy (α := v) (β := α) with hvα | hvEq | hαv
    · -- Subcase 3a: `v < α < u` -> sorted `(u, α, v)`, `Max' = u`, `Mid' = max(α', v) < α`.
      have hvSubα : v ⊆ α := (IsOrdinal.subset_iff (α := v) (β := α)).mpr (Or.inr hvα)
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u v
      obtain ⟨hMax, hMid, _⟩ := ordinalTripleSorted_of_ordered hαSubU hvSubα
      rw [h1, h2, h3, hMax, hMid]
      rcases IsOrdinal.subset_or_supset (α := α') (β := v) with hα'v | hvα'
      · obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
        obtain ⟨t1, t2, t3⟩ := ordinalTripleSorted_swap23 u α' v
        obtain ⟨hMax', hMid', _⟩ := ordinalTripleSorted_of_ordered hvu hα'v
        rw [s1, s2, s3, t1, t2, t3, hMax', hMid']
        exact Or.inr ⟨rfl, Or.inl hvα⟩
      · obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
        obtain ⟨hMax', hMid', _⟩ := ordinalTripleSorted_of_ordered hα'SubU hvα'
        rw [s1, s2, s3, hMax', hMid']
        exact Or.inr ⟨rfl, Or.inl hα'⟩
    · -- Subcase 3b: `α = v < u` -> sorted `(u, α, α)`, and `(α', u, α)` has `(u, α, α')`.
      subst v
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u α
      obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered hαSubU (subset_refl α)
      have hα'Subα : α' ⊆ α := (IsOrdinal.subset_iff (α := α') (β := α)).mpr (Or.inr hα')
      obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u α
      obtain ⟨t1, t2, t3⟩ := ordinalTripleSorted_swap23 u α' α
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hαSubU hα'Subα
      rw [h1, h2, h3, hMax, hMid, hMin, s1, s2, s3, t1, t2, t3, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩
    · -- Subcase 3c: `α' < α < v ≤ u` -> `(α, u, v) ↦ (u, v, α)`, `(α', u, v) ↦ (u, v, α')`.
      have hαSubV : α ⊆ v := (IsOrdinal.subset_iff (α := α) (β := v)).mpr (Or.inr hαv)
      have hα'v : α' ∈ v := hv.toIsTransitive.transitive α hαv α' hα'
      have hα'SubV : α' ⊆ v := (IsOrdinal.subset_iff (α := α') (β := v)).mpr (Or.inr hα'v)
      obtain ⟨h1, h2, h3⟩ := ordinalTripleSorted_swap12 α u v
      obtain ⟨h4, h5, h6⟩ := ordinalTripleSorted_swap23 u α v
      obtain ⟨hMax, hMid, hMin⟩ := ordinalTripleSorted_of_ordered hvu hαSubV
      obtain ⟨s1, s2, s3⟩ := ordinalTripleSorted_swap12 α' u v
      obtain ⟨s4, s5, s6⟩ := ordinalTripleSorted_swap23 u α' v
      obtain ⟨hMax', hMid', hMin'⟩ := ordinalTripleSorted_of_ordered hvu hα'SubV
      rw [h1, h2, h3, h4, h5, h6, hMax, hMid, hMin, s1, s2, s3, s4, s5, s6, hMax', hMid', hMin']
      exact Or.inr ⟨rfl, Or.inr ⟨rfl, hα'⟩⟩

/-! ### Part 3: Simultaneous Triple Induction for Transitivity & Congruence -/

private def VBTripleProp (B j m c z O x y w : V) : Prop :=
  InBooleanUniverse B x → InBooleanUniverse B y → InBooleanUniverse B w →
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, vbEqVal B j m c z x w⟩ₖ ∈ O ∧
    ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ, vbMemVal B j m c z w y⟩ₖ ∈ O ∧
    ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ, vbMemVal B j m c z y w⟩ₖ ∈ O

private instance VBTripleProp.definable (B j m c z O : V) :
    ℒₛₑₜ-relation₃[V] (VBTripleProp B j m c z O) := by
  let := InBooleanUniverse.definable B
  let := vbEqVal.definable B j m c z
  let := vbMemVal.definable B j m c z
  unfold VBTripleProp
  definability

private def VBTripleLevel3 (B j m c z O μ₁ μ₂ μ₃ : V) : Prop :=
  ∀ x y w : V,
    ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w) = μ₁ →
    ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w) = μ₂ →
    ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w) = μ₃ →
    VBTripleProp B j m c z O x y w

private instance VBTripleLevel3.definable (B j m c z O : V) :
    ℒₛₑₜ-relation₃[V] (VBTripleLevel3 B j m c z O) := by
  let := vbRank.definable B
  let := VBTripleProp.definable B j m c z O
  unfold VBTripleLevel3
  definability

private theorem VBTripleLevel3.definable_pred (B j m c z O μ₁ μ₂ : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel3 B j m c z O μ₁ μ₂) := by
  let := VBTripleLevel3.definable B j m c z O
  definability

private def VBTripleLevel2 (B j m c z O μ₁ μ₂ : V) : Prop :=
  ∀ μ₃ : V, IsOrdinal μ₃ → VBTripleLevel3 B j m c z O μ₁ μ₂ μ₃

private instance VBTripleLevel2.definable (B j m c z O : V) :
    ℒₛₑₜ-relation[V] (VBTripleLevel2 B j m c z O) := by
  let := VBTripleLevel3.definable B j m c z O
  unfold VBTripleLevel2
  definability

private theorem VBTripleLevel2.definable_pred (B j m c z O μ₁ : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel2 B j m c z O μ₁) := by
  let := VBTripleLevel2.definable B j m c z O
  definability

private def VBTripleLevel1 (B j m c z O μ₁ : V) : Prop :=
  ∀ μ₂ : V, IsOrdinal μ₂ → VBTripleLevel2 B j m c z O μ₁ μ₂

private instance VBTripleLevel1.definable (B j m c z O : V) :
    ℒₛₑₜ-predicate[V] (VBTripleLevel1 B j m c z O) := by
  let := VBTripleLevel2.definable B j m c z O
  unfold VBTripleLevel1
  definability

/-- **Simultaneous triple induction** establishing transitivity of `‖· = ·‖` and left/right
congruence of `‖· ∈ ·‖` on `V^B`:
1. `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖`,
2. `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`,
3. `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`. -/
theorem vb_triple_inequalities {B j m c z o : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) :
    ∀ x y w : V, InBooleanUniverse B x → InBooleanUniverse B y → InBooleanUniverse B w →
      ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ,
        vbEqVal B j m c z x w⟩ₖ ∈ booleanOrder B m c z ∧
      ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ,
        vbMemVal B j m c z w y⟩ₖ ∈ booleanOrder B m c z ∧
      ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ,
        vbMemVal B j m c z y w⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hMain : ∀ μ₁ : Ordinal V, VBTripleLevel1 B j m c z (booleanOrder B m c z) μ₁.val := by
    apply transfinite_induction
      (P := VBTripleLevel1 B j m c z (booleanOrder B m c z))
      (VBTripleLevel1.definable B j m c z (booleanOrder B m c z))
    intro μ₁ ih₁
    have hStep2 : ∀ μ₂ : Ordinal V,
        VBTripleLevel2 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val := by
      apply transfinite_induction
        (P := VBTripleLevel2 B j m c z (booleanOrder B m c z) μ₁.val)
        (VBTripleLevel2.definable_pred B j m c z (booleanOrder B m c z) μ₁.val)
      intro μ₂ ih₂
      have hStep3 : ∀ μ₃ : Ordinal V,
          VBTripleLevel3 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val μ₃.val := by
        apply transfinite_induction
          (P := VBTripleLevel3 B j m c z (booleanOrder B m c z) μ₁.val μ₂.val)
          (VBTripleLevel3.definable_pred B j m c z (booleanOrder B m c z) μ₁.val μ₂.val)
        intro μ₃ ih₃ x y w hMax hMid hMin hx hy hw
        -- Unified induction hypothesis for any triple strictly smaller in `OrdinalLex3`.
        have hIH : ∀ x' y' w' : V,
            OrdinalLex3
              (ordinalTripleMax (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMid (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMin (vbRank B x') (vbRank B y') (vbRank B w'))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) →
            VBTripleProp B j m c z (booleanOrder B m c z) x' y' w' := by
          intro x' y' w' hLex
          rw [hMax, hMid, hMin] at hLex
          have h1Ord := ordinalTripleMax_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          have h2Ord := ordinalTripleMid_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          have h3Ord := ordinalTripleMin_isOrdinal (vbRank_isOrdinal B x')
            (vbRank_isOrdinal B y') (vbRank_isOrdinal B w')
          rcases hLex with h1lt | ⟨h1eq, h2lt | ⟨h2eq, h3lt⟩⟩
          · exact ih₁
              (IsOrdinal.toOrdinal (ordinalTripleMax (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h1lt))
              _ h2Ord _ h3Ord x' y' w' rfl rfl rfl
          · exact ih₂
              (IsOrdinal.toOrdinal (ordinalTripleMid (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h2lt))
              _ h3Ord x' y' w' h1eq rfl rfl
          · exact ih₃
              (IsOrdinal.toOrdinal (ordinalTripleMin (vbRank B x') (vbRank B y') (vbRank B w')))
              (Ordinal.lt_def.mpr (by simpa using h3lt))
              x' y' w' h1eq h2eq rfl
        have hExy := vbEqVal_mem hComp hx hy
        have hEyw := vbEqVal_mem hComp hy hw
        have hExw := vbEqVal_mem hComp hx hw
        have hMxy := vbMemVal_mem hComp hx hy
        have hMyx := vbMemVal_mem hComp hy hx
        have hMwy := vbMemVal_mem hComp hw hy
        have hMyw := vbMemVal_mem hComp hy hw
        refine ⟨?_, ?_, ?_⟩
        · -- (1) Transitivity `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖` via (3) and IH.
          rw [vbEqVal_eq_meet_sub hComp hx hw]
          apply hB.le_meet (vbSubVal_mem hComp hx hw) (vbSubVal_mem hComp hw hx)
            (hB.meet_mem hExy hEyw)
          · -- First half: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x ⊆ w‖`
            apply le_vbSubVal_of_meet_val_le hComp hx hw (hB.meet_mem hExy hEyw)
            intro t ht
            have htV := inBooleanUniverse_of_mem_domain hx ht
            have hxtB := vbVal_mem_carrier hx ht
            have hMty := vbMemVal_mem hComp htV hy
            have hMtw := vbMemVal_mem hComp htV hw
            have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, x ‘ t⟩ₖ,
                m ‘ ⟨vbMemVal B j m c z t y, vbEqVal B j m c z y w⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
              have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, x ‘ t⟩ₖ =
                  m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, x ‘ t⟩ₖ, vbEqVal B j m c z y w⟩ₖ := by
                rw [hB.meet_assoc hExy hEyw hxtB, hB.meet_comm hEyw hxtB,
                  ← hB.meet_assoc hExy hxtB hEyw]
              rw [hRearr]
              exact hB.meet_mono (hB.meet_mem hExy hxtB) hMty hEyw hEyw
                (meet_vbEqVal_val_le_vbMemVal_left hComp hx hy ht) (hB.order_refl hEyw)
            have hCall : OrdinalLex3
                (ordinalTripleMax (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMid (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMin (vbRank B y) (vbRank B t) (vbRank B w))
                (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
              obtain ⟨s1, s2, s3⟩ :=
                ordinalTripleSorted_swap12 (vbRank B y) (vbRank B t) (vbRank B w)
              rw [s1, s2, s3]
              exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
                (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hx ht)
            have hStep2 := (hIH y t w hCall hy htV hw).2.2
            exact hB.order_trans (hB.meet_mem (hB.meet_mem hExy hEyw) hxtB)
              (hB.meet_mem hMty hEyw) hMtw hStep1 hStep2
          · -- Second half: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖w ⊆ x‖`
            apply le_vbSubVal_of_meet_val_le hComp hw hx (hB.meet_mem hExy hEyw)
            intro s hs
            have hsV := inBooleanUniverse_of_mem_domain hw hs
            have hwsB := vbVal_mem_carrier hw hs
            have hMsy := vbMemVal_mem hComp hsV hy
            have hMsx := vbMemVal_mem hComp hsV hx
            have hEyx := vbEqVal_mem hComp hy hx
            have hStep1 : ⟨m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, w ‘ s⟩ₖ,
                m ‘ ⟨vbMemVal B j m c z s y, vbEqVal B j m c z y x⟩ₖ⟩ₖ ∈ booleanOrder B m c z := by
              have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ, w ‘ s⟩ₖ =
                  m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y w, w ‘ s⟩ₖ, vbEqVal B j m c z y x⟩ₖ := by
                rw [hB.meet_assoc hExy hEyw hwsB, hB.meet_comm hExy (hB.meet_mem hEyw hwsB),
                  vbEqVal_symm hComp hx hy]
              rw [hRearr]
              exact hB.meet_mono (hB.meet_mem hEyw hwsB) hMsy hEyx hEyx
                (meet_vbEqVal_val_le_vbMemVal_right hComp hy hw hs) (hB.order_refl hEyx)
            have hCall : OrdinalLex3
                (ordinalTripleMax (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMid (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMin (vbRank B y) (vbRank B s) (vbRank B x))
                (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
                (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
              -- Permute `(y, s, x) ↦ (s, y, x)` and `(x, y, w) ↦ (w, y, x)`.
              obtain ⟨a1, a2, a3⟩ :=
                ordinalTripleSorted_swap12 (vbRank B y) (vbRank B s) (vbRank B x)
              obtain ⟨b1, b2, b3⟩ :=
                ordinalTripleSorted_swap23 (vbRank B x) (vbRank B y) (vbRank B w)
              obtain ⟨c1, c2, c3⟩ :=
                ordinalTripleSorted_swap12 (vbRank B x) (vbRank B w) (vbRank B y)
              obtain ⟨d1, d2, d3⟩ :=
                ordinalTripleSorted_swap23 (vbRank B w) (vbRank B x) (vbRank B y)
              rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
              exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B w) (vbRank_isOrdinal B y)
                (vbRank_isOrdinal B x) (vbRank_lt_of_mem_domain hw hs)
            have hStep2 := (hIH y s x hCall hy hsV hx).2.2
            exact hB.order_trans (hB.meet_mem (hB.meet_mem hExy hEyw) hwsB)
              (hB.meet_mem hMsy hEyx) hMsx hStep1 hStep2
        · -- (2) Left congruence `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖` via (1), IH, and LUB.
          apply meet_vbMemVal_le_of_domain hComp hx hy hExw hMwy
          intro t ht
          have htV := inBooleanUniverse_of_mem_domain hy ht
          have hExt := vbEqVal_mem hComp hx htV
          have hEwx := vbEqVal_mem hComp hw hx
          have hEwt := vbEqVal_mem hComp hw htV
          have hytB := vbVal_mem_carrier hy ht
          have hCall : OrdinalLex3
              (ordinalTripleMax (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMid (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMin (vbRank B w) (vbRank B x) (vbRank B t))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
            -- Permute `(w, x, t) ↦ (t, x, w)` and `(x, y, w) ↦ (y, x, w)`.
            obtain ⟨a1, a2, a3⟩ := ordinalTripleSorted_swap23 (vbRank B w) (vbRank B x) (vbRank B t)
            obtain ⟨b1, b2, b3⟩ := ordinalTripleSorted_swap12 (vbRank B w) (vbRank B t) (vbRank B x)
            obtain ⟨c1, c2, c3⟩ := ordinalTripleSorted_swap23 (vbRank B t) (vbRank B w) (vbRank B x)
            obtain ⟨d1, d2, d3⟩ := ordinalTripleSorted_swap12 (vbRank B x) (vbRank B y) (vbRank B w)
            rw [a1, a2, a3, b1, b2, b3, c1, c2, c3, d1, d2, d3]
            exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B y) (vbRank_isOrdinal B x)
              (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hy ht)
          have hTrans := (hIH w x t hCall hw hx htV).1
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x t, y ‘ t⟩ₖ, vbEqVal B j m c z x w⟩ₖ =
              m ‘ ⟨m ‘ ⟨vbEqVal B j m c z w x, vbEqVal B j m c z x t⟩ₖ, y ‘ t⟩ₖ := by
            rw [vbEqVal_symm hComp hx hw,
              hB.meet_assoc hExt hytB hEwx, hB.meet_comm hytB hEwx,
              ← hB.meet_assoc hExt hEwx hytB, hB.meet_comm hExt hEwx]
          rw [hRearr]
          have hStep1 := hB.meet_mono (hB.meet_mem hEwx hExt) hEwt hytB hytB
            hTrans (hB.order_refl hytB)
          exact hB.order_trans (hB.meet_mem (hB.meet_mem hEwx hExt) hytB)
            (hB.meet_mem hEwt hytB) hMwy hStep1 (meet_eq_val_le_vbMemVal hComp hw hy ht)
        · -- (3) Right congruence `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖` via (2), IH, and LUB.
          apply meet_vbMemVal_le_of_domain hComp hy hx hExw hMyw
          intro t ht
          have htV := inBooleanUniverse_of_mem_domain hx ht
          have hEyt := vbEqVal_mem hComp hy htV
          have hEty := vbEqVal_mem hComp htV hy
          have hxtB := vbVal_mem_carrier hx ht
          have hMtw := vbMemVal_mem hComp htV hw
          have hCall : OrdinalLex3
              (ordinalTripleMax (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMid (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMin (vbRank B t) (vbRank B w) (vbRank B y))
              (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMid (vbRank B x) (vbRank B y) (vbRank B w))
              (ordinalTripleMin (vbRank B x) (vbRank B y) (vbRank B w)) := by
            obtain ⟨a1, a2, a3⟩ := ordinalTripleSorted_swap23 (vbRank B t) (vbRank B w) (vbRank B y)
            rw [a1, a2, a3]
            exact ordinalTripleSorted_lt_of_fst (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
              (vbRank_isOrdinal B w) (vbRank_lt_of_mem_domain hx ht)
          have hLeftCongr := (hIH t w y hCall htV hw hy).2.1
          have hRearr : m ‘ ⟨m ‘ ⟨vbEqVal B j m c z y t, x ‘ t⟩ₖ, vbEqVal B j m c z x w⟩ₖ =
              m ‘ ⟨m ‘ ⟨vbEqVal B j m c z x w, x ‘ t⟩ₖ, vbEqVal B j m c z t y⟩ₖ := by
            rw [vbEqVal_symm hComp hy htV, hB.meet_assoc hEty hxtB hExw,
              hB.meet_comm hxtB hExw, hB.meet_comm hEty (hB.meet_mem hExw hxtB)]
          rw [hRearr]
          have hStep1 := hB.meet_mono (hB.meet_mem hExw hxtB) hMtw hEty hEty
            (meet_vbEqVal_val_le_vbMemVal_left hComp hx hw ht) (hB.order_refl hEty)
          exact hB.order_trans (hB.meet_mem (hB.meet_mem hExw hxtB) hEty)
            (hB.meet_mem hMtw hEty) hMyw hStep1 hLeftCongr
      intro μ₃ hμ₃
      exact hStep3 (IsOrdinal.toOrdinal μ₃)
    intro μ₂ hμ₂
    exact hStep2 (IsOrdinal.toOrdinal μ₂)
  intro x y w hx hy hw
  have h1 := ordinalTripleMax_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  have h2 := ordinalTripleMid_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  have h3 := ordinalTripleMin_isOrdinal (vbRank_isOrdinal B x) (vbRank_isOrdinal B y)
    (vbRank_isOrdinal B w)
  exact hMain (IsOrdinal.toOrdinal (ordinalTripleMax (vbRank B x) (vbRank B y) (vbRank B w)))
    _ h2 _ h3 x y w rfl rfl rfl hx hy hw

/-- Transitivity of Boolean equality on `V^B`: `‖x = y‖ ∧ ‖y = w‖ ≤_B ‖x = w‖`. -/
theorem vbEqVal_trans {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbEqVal B j m c z x y, vbEqVal B j m c z y w⟩ₖ,
      vbEqVal B j m c z x w⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).1

/-- Left congruence of Boolean membership on `V^B`: `‖x ∈ y‖ ∧ ‖x = w‖ ≤_B ‖w ∈ y‖`. -/
theorem vbMemVal_congr_left {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x w⟩ₖ,
      vbMemVal B j m c z w y⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).2.1

/-- Right congruence of Boolean membership on `V^B`: `‖y ∈ x‖ ∧ ‖x = w‖ ≤_B ‖y ∈ w‖`. -/
theorem vbMemVal_congr_right {B j m c z o x y w : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y) (hw : InBooleanUniverse B w) :
    ⟨m ‘ ⟨vbMemVal B j m c z y x, vbEqVal B j m c z x w⟩ₖ,
      vbMemVal B j m c z y w⟩ₖ ∈ booleanOrder B m c z :=
  (vb_triple_inequalities hComp x y w hx hy hw).2.2

/-- Full 4-variable congruence of Boolean membership on `V^B`:
`‖x ∈ y‖ ∧ ‖x' = x‖ ∧ ‖y' = y‖ ≤_B ‖x' ∈ y'‖`. -/
theorem vbMemVal_congr {B j m c z o x y x' y' : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o)
    (hx : InBooleanUniverse B x) (hy : InBooleanUniverse B y)
    (hx' : InBooleanUniverse B x') (hy' : InBooleanUniverse B y') :
    ⟨m ‘ ⟨m ‘ ⟨vbMemVal B j m c z x y, vbEqVal B j m c z x' x⟩ₖ, vbEqVal B j m c z y' y⟩ₖ,
      vbMemVal B j m c z x' y'⟩ₖ ∈ booleanOrder B m c z := by
  have hB := hComp.1
  have hMxy := vbMemVal_mem hComp hx hy
  have hMx'y := vbMemVal_mem hComp hx' hy
  have hMx'y' := vbMemVal_mem hComp hx' hy'
  have hExx' := vbEqVal_mem hComp hx hx'
  have hEyy' := vbEqVal_mem hComp hy hy'
  rw [vbEqVal_symm hComp hx' hx, vbEqVal_symm hComp hy' hy]
  have hStep1 := hB.meet_mono (hB.meet_mem hMxy hExx') hMx'y hEyy' hEyy'
    (vbMemVal_congr_left hComp hx hy hx') (hB.order_refl hEyy')
  exact hB.order_trans (hB.meet_mem (hB.meet_mem hMxy hExx') hEyy')
    (hB.meet_mem hMx'y hEyy') hMx'y' hStep1 (vbMemVal_congr_right hComp hy hx' hy')

/-! ### Part 4: Every Stage `V^B_α` Forms a Boolean-Valued Structure -/

/-- The internal equality-valuation function on `vbStage B α ×ˢ vbStage B α`. -/
noncomputable def vbStageEqFun (B j m c z α : V) : V :=
  sep ((vbStage B α ×ˢ vbStage B α) ×ˢ B)
    (fun w ↦ kpair.π₂ w = vbEqVal B j m c z (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)))
    (by let := vbEqVal.definable B j m c z; definability)

/-- The internal membership-valuation function on `vbStage B α ×ˢ vbStage B α`. -/
noncomputable def vbStageMemFun (B j m c z α : V) : V :=
  sep ((vbStage B α ×ˢ vbStage B α) ×ˢ B)
    (fun w ↦ kpair.π₂ w = vbMemVal B j m c z (kpair.π₁ (kpair.π₁ w)) (kpair.π₂ (kpair.π₁ w)))
    (by let := vbMemVal.definable B j m c z; definability)

theorem vbStageEqFun_mem_function {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    vbStageEqFun B j m c z α ∈ B ^ (vbStage B α ×ˢ vbStage B α) := by
  apply mem_function.intro sep_subset
  intro pair hpair
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpair
  have hxV : InBooleanUniverse B x := ⟨α, hα, hx⟩
  have hyV : InBooleanUniverse B y := ⟨α, hα, hy⟩
  refine ExistsUnique.intro (vbEqVal B j m c z x y) ?_ ?_
  · exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, vbEqVal_mem hComp hxV hyV⟩, by simp⟩
  · intro b hb
    simpa only [vbStageEqFun, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hb).2

theorem vbStageMemFun_mem_function {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    vbStageMemFun B j m c z α ∈ B ^ (vbStage B α ×ˢ vbStage B α) := by
  apply mem_function.intro sep_subset
  intro pair hpair
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp hpair
  have hxV : InBooleanUniverse B x := ⟨α, hα, hx⟩
  have hyV : InBooleanUniverse B y := ⟨α, hα, hy⟩
  refine ExistsUnique.intro (vbMemVal B j m c z x y) ?_ ?_
  · exact mem_sep_iff.mpr
      ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩, vbMemVal_mem hComp hxV hyV⟩, by simp⟩
  · intro b hb
    simpa only [vbStageMemFun, mem_sep_iff, kpair.π₁_kpair, kpair.π₂_kpair] using
      (mem_sep_iff.mp hb).2

theorem vbStageEqFun_apply {B j m c z o α x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α)
    (hx : x ∈ vbStage B α) (hy : y ∈ vbStage B α) :
    (vbStageEqFun B j m c z α) ‘ ⟨x, y⟩ₖ = vbEqVal B j m c z x y :=
  value_eq_of_kpair_mem (vbStageEqFun_mem_function hComp hα)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩,
      vbEqVal_mem hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩⟩, by simp⟩)

theorem vbStageMemFun_apply {B j m c z o α x y : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α)
    (hx : x ∈ vbStage B α) (hy : y ∈ vbStage B α) :
    (vbStageMemFun B j m c z α) ‘ ⟨x, y⟩ₖ = vbMemVal B j m c z x y :=
  value_eq_of_kpair_mem (vbStageMemFun_mem_function hComp hα)
    (mem_sep_iff.mpr ⟨kpair_mem_iff.mpr ⟨kpair_mem_iff.mpr ⟨hx, hy⟩,
      vbMemVal_mem hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩⟩, by simp⟩)

/-- Every stage `V^B_α`, equipped with the restricted internal functions `vbStageEqFun` and
`vbStageMemFun`, is a Boolean-valued structure (`IsBooleanValuedStructureOn`) over `B`. -/
theorem vbStage_isBooleanValuedStructureOn {B j m c z o α : V}
    (hComp : IsCompleteBooleanAlgebraOn B j m c z o) (hα : IsOrdinal α) :
    IsBooleanValuedStructureOn B j m c z o (vbStage B α)
      (vbStageEqFun B j m c z α) (vbStageMemFun B j m c z α) := by
  refine ⟨hComp, vbStageEqFun_mem_function hComp hα, vbStageMemFun_mem_function hComp hα,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [vbStageEqFun_apply hComp hα hx hx]
    exact vbEqVal_refl hComp ⟨α, hα, hx⟩
  · intro x hx y hy
    rw [vbStageEqFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hy hx]
    exact vbEqVal_symm hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩
  · intro x hx y hy w hw
    rw [vbStageEqFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hy hw,
      vbStageEqFun_apply hComp hα hx hw]
    exact vbEqVal_trans hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩ ⟨α, hα, hw⟩
  · intro x hx y hy x' hx' y' hy'
    rw [vbStageMemFun_apply hComp hα hx hy, vbStageEqFun_apply hComp hα hx' hx,
      vbStageEqFun_apply hComp hα hy' hy, vbStageMemFun_apply hComp hα hx' hy']
    exact vbMemVal_congr hComp ⟨α, hα, hx⟩ ⟨α, hα, hy⟩ ⟨α, hα, hx'⟩ ⟨α, hα, hy'⟩

end FFL.FirstOrder.SetTheory
