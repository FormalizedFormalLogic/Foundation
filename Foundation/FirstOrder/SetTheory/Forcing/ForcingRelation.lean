module

public import Foundation.FirstOrder.SetTheory.Forcing.Ordinals
public import Foundation.FirstOrder.SetTheory.Forcing.Separative
public import Foundation.FirstOrder.SetTheory.Forcing.UniverseZFC
public import Mathlib.Tactic.FinCases

/-!
# The Poset Forcing Relation

Poset forcing `p ⊩ φ` defined via dense embedding into a complete Boolean algebra,
establishing monotonicity, consistency, decidability, negation, connectives, and quantifiers.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### The Forcing Relation via Complete Boolean Algebra Completions

Given a partial order `(P, R)` and a complete Boolean completion
`IsPosetBooleanCompletion e P R B J M C z o` (whose existence for every nonempty partial order is
established by `IsPartialOrderOn.exists_posetBooleanCompletion`), we define the forcing relation
`Forces e P B J M C z o p eᵥ ε φ` (`p ⊩ φ(eᵥ, ε)`) for `p ∈ P` and `V^B`-name parameters `eᵥ, ε`
(including check names `vbCheck o v` as a special case) by
$$p \Vdash \varphi(eᵥ, \varepsilon) \iff
  p \in P \land e(p) \le_B \llbracket \varphi(eᵥ, \varepsilon) \rrbracket^{V^B}.$$

In pure `ZF` (`[V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]`, choice-free), we prove:
1. **Poset completion density laws** (`IsPosetBooleanCompletion.exists_le_of_meet_ne_zero`,
   `exists_le_decide_elem`, `le_compl_iff_no_le_below`, `order_iff_dense_below`,
   `le_join_iff_dense_below`, `le_classJoin_iff_dense_below`).
2. **Fundamental forcing laws**:
   - Monotonicity (`forces_of_le`): `p ⊩ φ ∧ q ≤_P p → q ⊩ φ`.
   - Consistency (`not_forces_and_forces_neg`): `¬ (p ⊩ φ ∧ p ⊩ ∼φ)`.
   - Decidability (`exists_le_forces_or_forces_neg`): `∀ p ∈ P, ∃ q ≤_P p, q ⊩ φ ∨ q ⊩ ∼φ`.
   - Negation (`forces_neg_iff`): `p ⊩ ∼φ ↔ ¬ ∃ q ≤_P p, q ⊩ φ`.
   - Density closure (`forces_iff_dense_below`): `p ⊩ φ ↔ ∀ q ≤_P p, ∃ r ≤_P q, r ⊩ φ`.
   - Conjunction (`forces_and_iff`): `p ⊩ φ ⋏ ψ ↔ p ⊩ φ ∧ p ⊩ ψ`.
   - Implication (`forces_imp_iff`): `p ⊩ φ 🡒 ψ ↔ ∀ q ≤_P p, q ⊩ φ → q ⊩ ψ`.
   - Universal quantification (`forces_all_iff`):
     `p ⊩ ∀¹ φ ↔ ∀ u ∈ V^B, p ⊩ φ(u)`.
   - Disjunction (`forces_or_iff`):
     `p ⊩ φ ⋎ ψ ↔ ∀ q ≤_P p, ∃ r ≤_P q, r ⊩ φ ∨ r ⊩ ψ`.
   - Existential quantification in pure `ZF` (`forces_exs_iff`):
     `p ⊩ ∃¹ φ ↔ ∀ q ≤_P p, ∃ r ≤_P q, ∃ u ∈ V^B, r ⊩ φ(u)`.
   - Existential quantification with `HasChoice V` (`forces_exs_iff_of_hasChoice`), via fullness
     (`vb_fullness`):
     `p ⊩ ∃¹ φ ↔ ∃ u ∈ V^B, p ⊩ φ(u)`.
   - Soundness for `ZF` / `ZFC` (`forces_sentence_of_ZF`, `forces_sentence_of_ZFC`).
3. **Ground-value forcing relation** (`ForcesEqCheck`, `ForcesGroundValue`):
   `ForcesGroundValue e P R B J M C z o p x` holds iff `p ∈ P` and
   `∀ q ≤_P p, ∃ r ≤_P q, ∃ v : V, r ⊩ (x = v̌)`. We prove persistence, equivalence with
   `e(p) ≤_B ⋁_{v ∈ V} ‖x = v̌‖` (`forcesGroundValue_iff_le_classJoin`), and the ordinal forcing
   characterization (`forces_isOrdinal_iff_dense_eq_check_ordinal`,
   `forcesGroundValue_of_forces_isOrdinal`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! ### Part 1: Poset Boolean Completion Density Laws -/

namespace IsPosetBooleanCompletion
variable {e P R B J M C z o : V}

/-- Key density-with-compatibility lemma for arbitrary (not necessarily separative) partial orders:
if `q ∈ P`, `b ∈ B`, and `M ‘ ⟨e ‘ q, b⟩ₖ ≠ z`, then there is `r ∈ P` with `r ≤_P q` and
`e ‘ r ≤_B b`. -/
theorem exists_le_of_meet_ne_zero
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {q b : V} (hq : q ∈ P) (hb : b ∈ B) (hNe : M ‘ ⟨e ‘ q, b⟩ₖ ≠ z) :
    ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ ⟨e ‘ r, b⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hqB := hc.mem_carrier hq
  obtain ⟨d, hdRan, hdLe⟩ := hc.2.2.2.2.2.2 _ (hB.meet_mem hqB hb) hNe
  obtain ⟨s, hsP, hse⟩ := function_range_preimage hc.2.1 hdRan
  have hsB := hc.mem_carrier hsP
  have hsLe : ⟨e ‘ s, M ‘ ⟨e ‘ q, b⟩ₖ⟩ₖ ∈ booleanOrder B M C z := hse.symm ▸ hdLe
  have hsqB : ⟨e ‘ s, e ‘ q⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hsB (hB.meet_mem hqB hb) hqB hsLe (hB.meet_le_left hqB hb)
  have hsbB : ⟨e ‘ s, b⟩ₖ ∈ booleanOrder B M C z :=
    hB.order_trans hsB (hB.meet_mem hqB hb) hb hsLe (hB.meet_le_right hqB hb)
  have hMeetEq : M ‘ ⟨e ‘ s, e ‘ q⟩ₖ = e ‘ s := (hB.order_iff_meet_eq hsB hqB).mp hsqB
  have hCompSQ : IsCompatibleIn P R s q :=
    (hc.2.2.2.1 s hsP q hq).mpr (hMeetEq.symm ▸ hc.ne_zero hsP)
  obtain ⟨r, hrP, hrs, hrq⟩ := hCompSQ
  have hrB := hc.mem_carrier hrP
  have hrsB : ⟨e ‘ r, e ‘ s⟩ₖ ∈ booleanOrder B M C z := hc.2.2.1 r hrP s hsP hrs
  exact ⟨r, hrP, hrq, hB.order_trans hrB hsB hb hrsB hsbB⟩

/-- Every `p ∈ P` has an extension `q ≤_P p` deciding any Boolean element `b ∈ B` (either
`e ‘ q ≤_B b` or `e ‘ q ≤_B C ‘ b`). -/
theorem exists_le_decide_elem (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p b : V} (hp : p ∈ P) (hb : b ∈ B) :
    ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧
      (⟨e ‘ q, b⟩ₖ ∈ booleanOrder B M C z ∨ ⟨e ‘ q, C ‘ b⟩ₖ ∈ booleanOrder B M C z) := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  by_cases hMeet : M ‘ ⟨e ‘ p, b⟩ₖ = z
  · refine ⟨p, hp, hPO.2.1 p hp, Or.inr ?_⟩
    exact mem_booleanOrder.mpr ⟨hpB, hB.compl_mem hb, by
      change M ‘ ⟨e ‘ p, C ‘ (C ‘ b)⟩ₖ = z
      rw [hB.compl_involutive hb]
      exact hMeet⟩
  · obtain ⟨q, hqP, hqp, hqb⟩ := hc.exists_le_of_meet_ne_zero hp hb hMeet
    exact ⟨q, hqP, hqp, Or.inl hqb⟩

/-- `e ‘ p ≤_B C ‘ b` iff no `q ≤_P p` satisfies `e ‘ q ≤_B b`. -/
theorem le_compl_iff_no_le_below
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p b : V} (hp : p ∈ P) (hb : b ∈ B) :
    ⟨e ‘ p, C ‘ b⟩ₖ ∈ booleanOrder B M C z ↔
      ¬ ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧ ⟨e ‘ q, b⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  constructor
  · rintro hpC ⟨q, hqP, hqp, hqb⟩
    have hqB := hc.mem_carrier hqP
    have hqC : ⟨e ‘ q, C ‘ b⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB hpB (hB.compl_mem hb) (hc.2.2.1 q hqP p hp hqp) hpC
    exact hc.ne_zero hqP (hB.eq_zero_of_below_complements hqB hb hqb hqC)
  · intro hNo
    apply mem_booleanOrder.mpr
    refine ⟨hpB, hB.compl_mem hb, ?_⟩
    change M ‘ ⟨e ‘ p, C ‘ (C ‘ b)⟩ₖ = z
    rw [hB.compl_involutive hb]
    by_contra hNe
    obtain ⟨q, hqP, hqp, hqb⟩ := hc.exists_le_of_meet_ne_zero hp hb hNe
    exact hNo ⟨q, hqP, hqp, hqb⟩

/-- Density closure of `e ‘ p ≤_B b` below `p`. -/
theorem order_iff_dense_below (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p b : V} (hp : p ∈ P) (hb : b ∈ B) :
    ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B M C z ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R → ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ ⟨e ‘ r, b⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  constructor
  · intro hpb q hqP hqp
    exact ⟨q, hqP, hPO.2.1 q hqP,
      hB.order_trans (hc.mem_carrier hqP) hpB hb (hc.2.2.1 q hqP p hp hqp) hpb⟩
  · intro hDense
    by_contra hNot
    have hDiffNe : M ‘ ⟨e ‘ p, C ‘ b⟩ₖ ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hpB, hb, hZero⟩)
    obtain ⟨q, hqP, hqp, hqC⟩ := hc.exists_le_of_meet_ne_zero hp (hB.compl_mem hb) hDiffNe
    obtain ⟨r, hrP, hrq, hrb⟩ := hDense q hqP hqp
    exact (hc.le_compl_iff_no_le_below hqP hb).mp hqC ⟨r, hrP, hrq, hrb⟩

/-- Binary join characterization via density in `(P, R)`. -/
theorem le_join_iff_dense_below (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p b₁ b₂ : V} (hp : p ∈ P) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) :
    ⟨e ‘ p, J ‘ ⟨b₁, b₂⟩ₖ⟩ₖ ∈ booleanOrder B M C z ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧
          (⟨e ‘ r, b₁⟩ₖ ∈ booleanOrder B M C z ∨ ⟨e ‘ r, b₂⟩ₖ ∈ booleanOrder B M C z) := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  have hJb := hB.join_mem hb₁ hb₂
  constructor
  · intro hpJ q hqP hqp
    have hqB := hc.mem_carrier hqP
    have hqJ : ⟨e ‘ q, J ‘ ⟨b₁, b₂⟩ₖ⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB hpB hJb (hc.2.2.1 q hqP p hp hqp) hpJ
    by_cases h1 : M ‘ ⟨e ‘ q, b₁⟩ₖ = z
    · have h2 : M ‘ ⟨e ‘ q, b₂⟩ₖ ≠ z := by
        intro h2Z
        have hMeetJ : M ‘ ⟨e ‘ q, J ‘ ⟨b₁, b₂⟩ₖ⟩ₖ = z := by
          rw [hB.meet_distrib hqB hb₁ hb₂, h1, h2Z, hB.join_self hB.zero_mem]
        have hEq := (hB.order_iff_meet_eq hqB hJb).mp hqJ
        exact hc.ne_zero hqP (hEq.symm.trans hMeetJ)
      obtain ⟨r, hrP, hrq, hrb₂⟩ := hc.exists_le_of_meet_ne_zero hqP hb₂ h2
      exact ⟨r, hrP, hrq, Or.inr hrb₂⟩
    · obtain ⟨r, hrP, hrq, hrb₁⟩ := hc.exists_le_of_meet_ne_zero hqP hb₁ h1
      exact ⟨r, hrP, hrq, Or.inl hrb₁⟩
  · intro hDense
    apply (hc.order_iff_dense_below hPO hp hJb).mpr
    intro q hqP hqp
    obtain ⟨r, hrP, hrq, hr1 | hr2⟩ := hDense q hqP hqp
    · exact ⟨r, hrP, hrq,
        hB.order_trans (hc.mem_carrier hrP) hb₁ hJb hr1 (hB.le_join_left hb₁ hb₂)⟩
    · exact ⟨r, hrP, hrq,
        hB.order_trans (hc.mem_carrier hrP) hb₂ hJb hr2 (hB.le_join_right hb₁ hb₂)⟩

/-- Arbitrary class-join characterization via density in `(P, R)`. -/
theorem le_classJoin_iff_dense_below (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p b : V} {K : V → Prop} {f : V → V}
    (hp : p ∈ P) (hf : ∀ x, K x → f x ∈ B)
    (hJoin : IsBooleanClassJoin B M C z K f b) :
    ⟨e ‘ p, b⟩ₖ ∈ booleanOrder B M C z ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ ∃ x : V, K x ∧ ⟨e ‘ r, f x⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  constructor
  · intro hpb q hqP hqp
    have hqB := hc.mem_carrier hqP
    have hqb : ⟨e ‘ q, b⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB hpB hJoin.1 (hc.2.2.1 q hqP p hp hqp) hpb
    have hEx : ∃ x : V, K x ∧ M ‘ ⟨e ‘ q, f x⟩ₖ ≠ z := by
      by_contra hNone
      push Not at hNone
      have hbLeC : ⟨b, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z := by
        apply hJoin.2.2 (C ‘ (e ‘ q)) (hB.compl_mem hqB)
        intro x hx
        have hfxB := hf x hx
        exact mem_booleanOrder.mpr ⟨hfxB, hB.compl_mem hqB, by
          change M ‘ ⟨f x, C ‘ (C ‘ (e ‘ q))⟩ₖ = z
          rw [hB.compl_involutive hqB, hB.meet_comm hfxB hqB]
          exact hNone x hx⟩
      have hqLeC : ⟨e ‘ q, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
        hB.order_trans hqB hJoin.1 (hB.compl_mem hqB) hqb hbLeC
      exact hc.ne_zero hqP (hB.eq_zero_of_below_complements hqB hqB (hB.order_refl hqB) hqLeC)
    obtain ⟨x, hxK, hNe⟩ := hEx
    obtain ⟨r, hrP, hrq, hrfx⟩ := hc.exists_le_of_meet_ne_zero hqP (hf x hxK) hNe
    exact ⟨r, hrP, hrq, x, hxK, hrfx⟩
  · intro hDense
    apply (hc.order_iff_dense_below hPO hp hJoin.1).mpr
    intro q hqP hqp
    obtain ⟨r, hrP, hrq, x, hxK, hrfx⟩ := hDense q hqP hqp
    exact ⟨r, hrP, hrq,
      hB.order_trans (hc.mem_carrier hrP) (hf x hxK) hJoin.1 hrfx (hJoin.2.1 x hxK)⟩

end IsPosetBooleanCompletion

/-! ### Part 2: The Forcing Relation `p ⊩ φ(eᵥ, ε)` and Its Fundamental Laws (Pure `ZF`) -/

/-- The forcing relation `p ⊩ φ(eᵥ, ε)` associated with a complete Boolean algebra
`(B, J, M, C, z, o)` and map `e : P → B \ {z}`: `p ∈ P` and
`e ‘ p ≤_B ⟦φ(eᵥ, ε)⟧^{V^B}`. -/
def Forces {ξ : Type*} {n : ℕ}
    (e P B J M C z o : V) (p : V)
    (eᵥ : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  p ∈ P ∧ ⟨e ‘ p, vbFormulaVal B J M C z o eᵥ ε φ⟩ₖ ∈ booleanOrder B M C z

/-- Sentence forcing `p ⊩ σ` for a closed sentence `σ : Sentence ℒₛₑₜ`. -/
abbrev ForcesSentence (e P B J M C z o p : V) (σ : Sentence ℒₛₑₜ) : Prop :=
  Forces e P B J M C z o p ![] Empty.elim σ

/-- Forcing with ground-model parameters substituted via canonical check names `x ↦ x̌`. -/
abbrev ForcesCheck {ξ : Type*} {n : ℕ}
    (e P B J M C z o p : V) (eᵥ : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) : Prop :=
  Forces e P B J M C z o p (vbCheck o ∘ eᵥ) (vbCheck o ∘ ε) φ

section ForcingLaws
variable {e P R B J M C z o : V}
variable {ξ : Type*} {n : ℕ}

/-- **Monotonicity (Persistence)**: if `p ⊩ φ` and `q ≤_P p`, then `q ⊩ φ`. -/
theorem forces_of_le
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p q : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : Forces e P B J M C z o p eᵥ ε φ) (hq : q ∈ P) (hqp : ⟨q, p⟩ₖ ∈ R) :
    Forces e P B J M C z o q eᵥ ε φ := by
  have hB := hc.1.1
  have hφB := vbFormulaVal_mem hc.1 heᵥ hε φ
  exact ⟨hq, hB.order_trans (hc.mem_carrier hq) (hc.mem_carrier hp.1) hφB
    (hc.2.2.1 q hq p hp.1 hqp) hp.2⟩

/-- **Consistency**: no condition `p ∈ P` forces both `φ` and `∼φ`. -/
theorem not_forces_and_forces_neg
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    ¬ (Forces e P B J M C z o p eᵥ ε φ ∧ Forces e P B J M C z o p eᵥ ε (∼φ)) := by
  have hB := hc.1.1
  rintro ⟨⟨hpP, hpφ⟩, ⟨_, hpNeg⟩⟩
  rw [vbFormulaVal_neg hc.1 heᵥ hε φ] at hpNeg
  exact hc.ne_zero hpP
    (hB.eq_zero_of_below_complements (hc.mem_carrier hpP)
      (vbFormulaVal_mem hc.1 heᵥ hε φ) hpφ hpNeg)

/-- **Decidability**: below every `p ∈ P`, some `q ≤_P p` forces either `φ` or `∼φ`. -/
theorem exists_le_forces_or_forces_neg
    (hPO : IsPartialOrderOn R P) (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧
      (Forces e P B J M C z o q eᵥ ε φ ∨ Forces e P B J M C z o q eᵥ ε (∼φ)) := by
  obtain ⟨q, hqP, hqp, hqφ | hqC⟩ :=
    hc.exists_le_decide_elem hPO hp (vbFormulaVal_mem hc.1 heᵥ hε φ)
  · exact ⟨q, hqP, hqp, Or.inl ⟨hqP, hqφ⟩⟩
  · refine ⟨q, hqP, hqp, Or.inr ⟨hqP, ?_⟩⟩
    rwa [vbFormulaVal_neg hc.1 heᵥ hε φ]

/-- **Negation**: `p ⊩ ∼φ` iff no `q ≤_P p` forces `φ`. -/
theorem forces_neg_iff
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε (∼φ) ↔
      ¬ ∃ q ∈ P, ⟨q, p⟩ₖ ∈ R ∧ Forces e P B J M C z o q eᵥ ε φ := by
  simp only [Forces, hp, true_and, vbFormulaVal_neg hc.1 heᵥ hε φ]
  rw [hc.le_compl_iff_no_le_below hp (vbFormulaVal_mem hc.1 heᵥ hε φ)]
  constructor
  · rintro hNo ⟨q, hqP, hqp, _, hqφ⟩
    exact hNo ⟨q, hqP, hqp, hqφ⟩
  · rintro hNo ⟨q, hqP, hqp, hqφ⟩
    exact hNo ⟨q, hqP, hqp, hqP, hqφ⟩

/-- **Density closure**: `p ⊩ φ` iff densely below `p` conditions force `φ`. -/
theorem forces_iff_dense_below
    (hPO : IsPartialOrderOn R P) (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε φ ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R → ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ Forces e P B J M C z o r eᵥ ε φ := by
  simp only [Forces, hp, true_and]
  rw [hc.order_iff_dense_below hPO hp (vbFormulaVal_mem hc.1 heᵥ hε φ)]
  constructor
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, hrφ⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, hrP, hrφ⟩
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, _, hrφ⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, hrφ⟩

/-- **Conjunction**: `p ⊩ φ ⋏ ψ` iff `p ⊩ φ` and `p ⊩ ψ`. -/
theorem forces_and_iff
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    Forces e P B J M C z o p eᵥ ε (φ ⋏ ψ) ↔
      Forces e P B J M C z o p eᵥ ε φ ∧ Forces e P B J M C z o p eᵥ ε ψ := by
  have hB := hc.1.1
  have hφB := vbFormulaVal_mem hc.1 heᵥ hε φ
  have hψB := vbFormulaVal_mem hc.1 heᵥ hε ψ
  constructor
  · rintro ⟨hpP, hpAnd⟩
    have hpB := hc.mem_carrier hpP
    exact ⟨⟨hpP, hB.order_trans hpB (hB.meet_mem hφB hψB) hφB hpAnd (hB.meet_le_left hφB hψB)⟩,
      ⟨hpP, hB.order_trans hpB (hB.meet_mem hφB hψB) hψB hpAnd (hB.meet_le_right hφB hψB)⟩⟩
  · rintro ⟨⟨hpP, hpφ⟩, ⟨_, hpψ⟩⟩
    exact ⟨hpP, hB.le_meet hφB hψB (hc.mem_carrier hpP) hpφ hpψ⟩

/-- **Implication**: `p ⊩ φ 🡒 ψ` iff every `q ≤_P p` forcing `φ` also forces `ψ`. -/
theorem forces_imp_iff
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε (φ 🡒 ψ) ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        Forces e P B J M C z o q eᵥ ε φ → Forces e P B J M C z o q eᵥ ε ψ := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  have hφB := vbFormulaVal_mem hc.1 heᵥ hε φ
  have hψB := vbFormulaVal_mem hc.1 heᵥ hε ψ
  simp only [Forces, hp, true_and, vbFormulaVal_imp hc.1 heᵥ hε φ ψ]
  constructor
  · intro hpImp q hqP hqp ⟨_, hqφ⟩
    refine ⟨hqP, ?_⟩
    have hqB := hc.mem_carrier hqP
    have hqImp : ⟨e ‘ q, J ‘ ⟨C ‘ (vbFormulaVal B J M C z o eᵥ ε φ),
        vbFormulaVal B J M C z o eᵥ ε ψ⟩ₖ⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB hpB (hB.join_mem (hB.compl_mem hφB) hψB)
        (hc.2.2.1 q hqP p hp hqp) hpImp
    have hMeet := (hB.meet_le_iff_le_compl_join hφB hqB hψB).mpr hqImp
    have hEq := (hB.order_iff_meet_eq hqB hφB).mp hqφ
    rw [hB.meet_comm hφB hqB, hEq] at hMeet
    exact hMeet
  · intro hAll
    by_contra hNot
    have hDiffNe : M ‘ ⟨e ‘ p, C ‘ (J ‘ ⟨C ‘ (vbFormulaVal B J M C z o eᵥ ε φ),
        vbFormulaVal B J M C z o eᵥ ε ψ⟩ₖ)⟩ₖ ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hpB, hB.join_mem (hB.compl_mem hφB) hψB, hZero⟩)
    rw [hB.deMorgan_join (hB.compl_mem hφB) hψB, hB.compl_involutive hφB] at hDiffNe
    obtain ⟨q, hqP, hqp, hqLe⟩ :=
      hc.exists_le_of_meet_ne_zero hp (hB.meet_mem hφB (hB.compl_mem hψB)) hDiffNe
    have hqB := hc.mem_carrier hqP
    have hqφ : ⟨e ‘ q, vbFormulaVal B J M C z o eᵥ ε φ⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB (hB.meet_mem hφB (hB.compl_mem hψB)) hφB hqLe
        (hB.meet_le_left hφB (hB.compl_mem hψB))
    have hqCψ : ⟨e ‘ q, C ‘ (vbFormulaVal B J M C z o eᵥ ε ψ)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hqB (hB.meet_mem hφB (hB.compl_mem hψB)) (hB.compl_mem hψB) hqLe
        (hB.meet_le_right hφB (hB.compl_mem hψB))
    have hqψ := (hAll q hqP hqp ⟨hqP, hqφ⟩).2
    exact hc.ne_zero hqP (hB.eq_zero_of_below_complements hqB hψB hqψ hqCψ)

/-- **Universal quantification**: `p ⊩ ∀¹ φ` iff `p ⊩ φ(u)` for every `V^B`-name `u ∈ V^B`. -/
theorem forces_all_iff
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε (∀¹ φ) ↔
      ∀ u : V, InBooleanUniverse B u → Forces e P B J M C z o p (u :> eᵥ) ε φ := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  have hMeet := vbFormulaVal_all_isClassMeet hc.1 heᵥ hε φ
  simp only [Forces, hp, true_and]
  constructor
  · intro hpAll u hu
    exact hB.order_trans hpB hMeet.1
      (vbFormulaVal_mem hc.1 (e := u :> eᵥ) (fun i ↦ Fin.cases hu heᵥ i) hε φ)
      hpAll (hMeet.2.1 u hu)
  · intro hAll
    exact hMeet.2.2 (e ‘ p) hpB hAll

/-- **Disjunction**: `p ⊩ φ ⋎ ψ` iff densely below `p` conditions force `φ` or force `ψ`. -/
theorem forces_or_iff
    (hPO : IsPartialOrderOn R P) (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ ψ : Semiformula ℒₛₑₜ ξ n}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε (φ ⋎ ψ) ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧
          (Forces e P B J M C z o r eᵥ ε φ ∨ Forces e P B J M C z o r eᵥ ε ψ) := by
  simp only [Forces, hp, true_and, vbFormulaVal_or]
  rw [hc.le_join_iff_dense_below hPO hp
    (vbFormulaVal_mem hc.1 heᵥ hε φ) (vbFormulaVal_mem hc.1 heᵥ hε ψ)]
  constructor
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, hrφ | hrψ⟩ := h q hqP hqp
    · exact ⟨r, hrP, hrq, Or.inl ⟨hrP, hrφ⟩⟩
    · exact ⟨r, hrP, hrq, Or.inr ⟨hrP, hrψ⟩⟩
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, ⟨_, hrφ⟩ | ⟨_, hrψ⟩⟩ := h q hqP hqp
    · exact ⟨r, hrP, hrq, Or.inl hrφ⟩
    · exact ⟨r, hrP, hrq, Or.inr hrψ⟩

/-- **Existential quantification (pure `ZF`)**: `p ⊩ ∃¹ φ` iff densely below `p` some condition
forces `φ(u)` for some `V^B`-name `u ∈ V^B`. -/
theorem forces_exs_iff
    (hPO : IsPartialOrderOn R P) (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hp : p ∈ P) :
    Forces e P B J M C z o p eᵥ ε (∃¹ φ) ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧
          ∃ u : V, InBooleanUniverse B u ∧ Forces e P B J M C z o r (u :> eᵥ) ε φ := by
  have hJoin := vbFormulaVal_exs_isClassJoin hc.1 heᵥ hε φ
  simp only [Forces, hp, true_and]
  rw [hc.le_classJoin_iff_dense_below hPO hp
    (fun u hu ↦ vbFormulaVal_mem hc.1 (e := u :> eᵥ) (fun i ↦ Fin.cases hu heᵥ i) hε φ) hJoin]
  constructor
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, u, hu, hru⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, u, hu, hrP, hru⟩
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, u, hu, _, hru⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, u, hu, hru⟩

/-- **Existential introduction (pure `ZF`)**: if `p ⊩ φ(u)` for some `u ∈ V^B`, then `p ⊩ ∃¹ φ`. -/
theorem forces_exs_of_witness
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p u : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a))
    (hu : InBooleanUniverse B u)
    (hWit : Forces e P B J M C z o p (u :> eᵥ) ε φ) :
    Forces e P B J M C z o p eᵥ ε (∃¹ φ) := by
  have hB := hc.1.1
  have hφuB := vbFormulaVal_mem hc.1 (e := u :> eᵥ) (fun i ↦ Fin.cases hu heᵥ i) hε φ
  exact ⟨hWit.1, hB.order_trans (hc.mem_carrier hWit.1) hφuB
    (vbFormulaVal_mem hc.1 heᵥ hε (∃¹ φ)) hWit.2
    (vbFormulaVal_inst_le_exs hc.1 heᵥ hε φ hu)⟩

/-- **Existential quantification with Axiom of Choice (Fullness / Maximum Principle)**:
under `HasChoice V`, `p ⊩ ∃¹ φ` iff there exists a single `V^B`-name `u ∈ V^B` with `p ⊩ φ(u)`. -/
theorem forces_exs_iff_of_hasChoice
    (hc : IsPosetBooleanCompletion e P R B J M C z o) (hAC : HasChoice V)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (heᵥ : ∀ i, InBooleanUniverse B (eᵥ i)) (hε : ∀ a, InBooleanUniverse B (ε a)) :
    Forces e P B J M C z o p eᵥ ε (∃¹ φ) ↔
      ∃ u : V, InBooleanUniverse B u ∧ Forces e P B J M C z o p (u :> eᵥ) ε φ := by
  constructor
  · intro hpEx
    obtain ⟨u, huV, hEq⟩ := vb_fullness hc.1 hAC heᵥ hε φ
    exact ⟨u, huV, hpEx.1, hEq ▸ hpEx.2⟩
  · rintro ⟨u, huV, hWit⟩
    exact forces_exs_of_witness hc heᵥ hε huV hWit

/-- Every formula with Boolean truth value `o` is forced by every condition `p ∈ P`. -/
theorem forces_of_vbFormulaVal_eq_one
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} {eᵥ : Fin n → V} {ε : ξ → V} {φ : Semiformula ℒₛₑₜ ξ n}
    (hp : p ∈ P) (hOne : vbFormulaVal B J M C z o eᵥ ε φ = o) :
    Forces e P B J M C z o p eᵥ ε φ := by
  refine ⟨hp, ?_⟩
  rw [hOne]
  exact hc.1.1.le_one (hc.mem_carrier hp)

/-- Every theorem of `ZF` is forced by every condition `p ∈ P` (pure `ZF`). -/
theorem forces_sentence_of_ZF
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p : V} (hp : p ∈ P) {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙 ⊢ σ) :
    ForcesSentence e P B J M C z o p σ :=
  forces_of_vbFormulaVal_eq_one hc hp (vb_sound_ZF hc.1 hd)

/-- Under `HasChoice V`, every theorem of `ZFC` is forced by every condition `p ∈ P`. -/
theorem forces_sentence_of_ZFC
    (hc : IsPosetBooleanCompletion e P R B J M C z o) (hAC : HasChoice V)
    {p : V} (hp : p ∈ P) {σ : Sentence ℒₛₑₜ} (hd : 𝗭𝗙𝗖 ⊢ σ) :
    ForcesSentence e P B J M C z o p σ :=
  forces_of_vbFormulaVal_eq_one hc hp (vb_sound_ZFC hc.1 hAC hd)

end ForcingLaws

/-! ### Part 3: Ground-Value Forcing (`ForcesGroundValue`) and Ordinal Forcing -/

/-- `ForcesEqCheck e P B J M C z o p x v` asserts `p ⊩ (x = v̌)`. -/
def ForcesEqCheck (e P B J M C z o p x v : V) : Prop :=
  Forces e P B J M C z o p ![x, vbCheck o v] Empty.elim (“a b. a = b” : Semisentence ℒₛₑₜ 2)

/-- `ForcesGroundValue e P R B J M C z o p x` holds when `p ∈ P` and for every `q ≤_P p` there
exists `r ≤_P q` and a ground-model value `v : V` such that `r ⊩ (x = v̌)`. -/
def ForcesGroundValue (e P R B J M C z o p x : V) : Prop :=
  p ∈ P ∧ ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
    ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ ∃ v : V, ForcesEqCheck e P B J M C z o r x v

section GroundValueForcing
variable {e P R B J M C z o : V}

theorem forcesEqCheck_iff {p x v : V} :
    ForcesEqCheck e P B J M C z o p x v ↔
      p ∈ P ∧ ⟨e ‘ p, vbEqVal B J M C z x (vbCheck o v)⟩ₖ ∈ booleanOrder B M C z := Iff.rfl

/-- Persistence of `ForcesGroundValue`: if `p` forces `x` to be a ground value and `q ≤_P p`, then
`q` also does. -/
theorem forcesGroundValue_of_le (hPO : IsPartialOrderOn R P)
    {p q x : V} (hp : ForcesGroundValue e P R B J M C z o p x)
    (hq : q ∈ P) (hqp : ⟨q, p⟩ₖ ∈ R) :
    ForcesGroundValue e P R B J M C z o q x :=
  ⟨hq, fun s hs hsq ↦ hp.2 s hs (hPO.2.2.2 s hs q hq p hp.1 hsq hqp)⟩

/-- If `p ⊩ (x = v̌)` for some `v : V`, then `ForcesGroundValue ... p x`. -/
theorem forcesGroundValue_of_forcesEqCheck (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p x v : V} (hx : InBooleanUniverse B x)
    (hEq : ForcesEqCheck e P B J M C z o p x v) :
    ForcesGroundValue e P R B J M C z o p x := by
  refine ⟨hEq.1, fun q hq hqp ↦ ⟨q, hq, hPO.2.1 q hq, v, ?_⟩⟩
  have hB := hc.1.1
  have he2 : ∀ i : Fin 2, InBooleanUniverse B ((![x, vbCheck o v] : Fin 2 → V) i) := fun i ↦ by
    fin_cases i
    · exact hx
    · exact vbCheck_inBooleanUniverse hB v
  exact forces_of_le hc he2 (fun a ↦ Empty.elim a) hEq hq hqp

/-- Every check name `v̌` is forced by every `p ∈ P` to be a ground value. -/
theorem forcesGroundValue_check (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p v : V} (hp : p ∈ P) :
    ForcesGroundValue e P R B J M C z o p (vbCheck o v) := by
  have hB := hc.1.1
  have hvVB := vbCheck_inBooleanUniverse hB v
  apply forcesGroundValue_of_forcesEqCheck hPO hc hvVB
  rw [forcesEqCheck_iff, vbEqVal_refl hc.1 hvVB]
  exact ⟨hp, hB.le_one (hc.mem_carrier hp)⟩

/-- `ForcesGroundValue` is equivalent to `e ‘ p ≤_B ⋁_{v ∈ V} ‖x = v̌‖`. -/
theorem forcesGroundValue_iff_le_classJoin (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p x : V} (hp : p ∈ P) (hx : InBooleanUniverse B x) :
    ForcesGroundValue e P R B J M C z o p x ↔
      ⟨e ‘ p, booleanClassJoin B M C z (fun _ ↦ True)
        (fun v ↦ vbEqVal B J M C z x (vbCheck o v))⟩ₖ ∈ booleanOrder B M C z := by
  have hB := hc.1.1
  let := vbCheck.definable o
  let := vbEqVal.definable B J M C z
  let H : V := {b ∈ B ; ∃ v : V, b = vbEqVal B J M C z x (vbCheck o v)}
  obtain ⟨b₀, hb₀⟩ := (hc.1.2 H sep_subset).1
  have hJoin : IsBooleanClassJoin B M C z (fun _ ↦ True)
      (fun v ↦ vbEqVal B J M C z x (vbCheck o v)) b₀ := by
    apply isBooleanClassJoin_of_isBooleanJoin (H := H) _ hb₀
    intro y
    simp only [H, mem_sep_iff, true_and]
    constructor
    · exact And.right
    · rintro ⟨v, rfl⟩
      exact ⟨vbEqVal_mem hc.1 hx (vbCheck_inBooleanUniverse hB v), v, rfl⟩
  rw [hB.booleanClassJoin_eq_of hJoin]
  rw [hc.le_classJoin_iff_dense_below hPO hp
    (fun v _ ↦ vbEqVal_mem hc.1 hx (vbCheck_inBooleanUniverse hB v)) hJoin]
  simp only [ForcesGroundValue, ForcesEqCheck, Forces, hp, true_and]
  constructor
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, v, _, hrv⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, v, hrv⟩
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, v, hrv⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, v, hrP, hrv⟩

/-- **Ordinal forcing characterization** (pure `ZF`): for `p ∈ P` and `x ∈ V^B`,
`p ⊩ IsOrdinal(x)` iff densely below `p` some condition forces `x = α̌` for a ground-model
ordinal `α`. -/
theorem forces_isOrdinal_iff_dense_eq_check_ordinal (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p x : V} (hp : p ∈ P) (hx : InBooleanUniverse B x) :
    Forces e P B J M C z o p ![x] Empty.elim IsOrdinal.dfn ↔
      ∀ q ∈ P, ⟨q, p⟩ₖ ∈ R →
        ∃ r ∈ P, ⟨r, q⟩ₖ ∈ R ∧ ∃ α : V, IsOrdinal α ∧ ForcesEqCheck e P B J M C z o r x α := by
  have hB := hc.1.1
  have hJoin := vbOrdinal_isClassJoin_check hc.1 hx
  simp only [Forces, ForcesEqCheck, hp, true_and]
  rw [hc.le_classJoin_iff_dense_below hPO hp
    (fun α _ ↦ vbEqVal_mem hc.1 hx (vbCheck_inBooleanUniverse hB α)) hJoin]
  constructor
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, α, hα, hrα⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, α, hα, hrP, hrα⟩
  · intro h q hqP hqp
    obtain ⟨r, hrP, hrq, α, hα, _, hrα⟩ := h q hqP hqp
    exact ⟨r, hrP, hrq, α, hα, hrα⟩

/-- Every condition forcing `IsOrdinal(x)` forces `x` to be a ground value (`ForcesGroundValue`). -/
theorem forcesGroundValue_of_forces_isOrdinal (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o)
    {p x : V} (hx : InBooleanUniverse B x)
    (hOrd : Forces e P B J M C z o p ![x] Empty.elim IsOrdinal.dfn) :
    ForcesGroundValue e P R B J M C z o p x := by
  refine ⟨hOrd.1, fun q hq hqp ↦ ?_⟩
  obtain ⟨r, hrP, hrq, α, _, hrα⟩ :=
    (forces_isOrdinal_iff_dense_eq_check_ordinal hPO hc hOrd.1 hx).mp hOrd q hq hqp
  exact ⟨r, hrP, hrq, α, hrα⟩

end GroundValueForcing

end FFL.FirstOrder.SetTheory
