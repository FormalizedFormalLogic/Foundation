module

public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Basic
public import Foundation.FirstOrder.SetTheory.BooleanAlgebra.Completion

/-!
# Separative Posets, Regular Open Completion, and Separative Quotients

Complete Boolean completions of separative partial orders via regular open cuts,
and construction of the separative quotient for arbitrary forcing partial orders.

## References

- [Jec03, Chapter 14]
- [Sch14, Chapter 4]
-/

@[expose] public section

/-! ## SeparativePosetCompletion -/

namespace FFL.FirstOrder.SetTheory

/-! ### Separative Posets and Complete Boolean Algebra Embeddings via Regular Cuts

We formalize in pure `Z` (choice-free):
1. **Dense subsets of Boolean algebras are separative**
   (`IsDenseBooleanSubset.exists_incompatible_below`,
   `IsDenseBooleanSubset.isSeparativePartialOrderOn`): if `D` is a dense subset of a Boolean
   algebra `B` (`z ∉ D` and every nonzero `b ∈ B` lies above some `d ∈ D`), then whenever
   `p, q ∈ D` satisfy `p ≰_B q`, there exists `r ∈ D` with `r ≤_B p` having no common nonzero
   lower bound with `q` in `B` (and hence no common lower bound with `q` in `D`).
2. **Separativity characterizes regularity of principal cuts**
   (`IsPartialOrderOn.principalCut_regular_iff_separative`): for a partial order `(P, R)`, every
   principal downward cut `principalCut P R q = {x ∈ P ; ⟨x, q⟩ₖ ∈ R}` is regular iff `(P, R)` is
   separative.
3. **Boolean completion of any nonempty separative poset as a literal dense subset**
   (`IsSeparativePartialOrderOn.exists_regularCut_embedding`,
   `IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset`):
   - First, `p ↦ principalCut P R p` densely order-embeds `(P, R)` into the complete Boolean
     algebra `regularCuts P R`.
   - Second, transporting `regularCuts P R` along the choice-free bijection
     `Q ≃ P ∪ ((Q \ range f) ×ˢ {P})` (using Foundation `⟨U, P⟩ₖ ∉ P` for disjointness) yields a
     complete Boolean algebra `(B, J, M, C, z, o)` such that literally `P ⊆ B`,
     `booleanOrder B M C z ∩ (P ×ˢ P) = R`, and `IsDenseBooleanSubset P B M C z`. -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- If `F` is definable and maps `X` into `Y`, separation on `X ×ˢ Y` produces a set-theoretic
function graph representing `F` on `X`. -/
theorem graph_exists_mem_function_of_definableFunction
    (X Y : V) (F : V → V) (hFdef : ℒₛₑₜ-function₁[V] F)
    (hF : ∀ x ∈ X, F x ∈ Y) :
    ∃ f : V, f ∈ Y ^ X ∧
      ∀ x ∈ X, ∀ y, ⟨x, y⟩ₖ ∈ f ↔ y = F x :=
  ⟨graphOfDefinable X Y F hFdef, graphOfDefinable_mem_function hFdef hF, fun x hx y ↦ by
    simp only [kpair_mem_graphOfDefinable_iff, hx, true_and]
    exact ⟨And.right, fun hy ↦ ⟨hy ▸ hF x hx, hy⟩⟩⟩

/-! ### Separative Partial Orders -/

/-- The separativity condition on an internal order `(P, R)`: whenever `p ≰ q`, there is `r ≤ p`
incompatible with `q` (having no common lower bound with `q` in `P`). -/
def IsSeparativeOrderOn (R P : V) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∉ R →
    ∃ r ∈ P, ⟨r, p⟩ₖ ∈ R ∧ ¬ ∃ s ∈ P, ⟨s, r⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R

instance IsSeparativeOrderOn.definable : ℒₛₑₜ-relation[V] IsSeparativeOrderOn := by
  unfold IsSeparativeOrderOn
  definability

/-- A separative partially ordered set `(P, R)`. -/
def IsSeparativePartialOrderOn (R P : V) : Prop :=
  IsPartialOrderOn R P ∧ IsSeparativeOrderOn R P

instance IsSeparativePartialOrderOn.definable : ℒₛₑₜ-relation[V] IsSeparativePartialOrderOn := by
  unfold IsSeparativePartialOrderOn
  definability

/-! ### Part 1: Dense Subsets of a Boolean Algebra Are Separative -/

/-- If `D` is a dense subset of a Boolean algebra `B` and `p, q ∈ D` satisfy `p ≰_B q`, then there
is `r ∈ D` with `r ≤_B p` that shares no common nonzero lower bound with `q` in `B`. -/
theorem IsDenseBooleanSubset.exists_incompatible_below
    {B j m c z o D p q : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z)
    (hp : p ∈ D) (hq : q ∈ D) (hNotLE : ⟨p, q⟩ₖ ∉ booleanOrder B m c z) :
    ∃ r ∈ D, ⟨r, p⟩ₖ ∈ booleanOrder B m c z ∧
      ¬ ∃ w ∈ B, w ≠ z ∧ ⟨w, r⟩ₖ ∈ booleanOrder B m c z ∧ ⟨w, q⟩ₖ ∈ booleanOrder B m c z := by
  have hpB : p ∈ B := hD.1 p hp
  have hqB : q ∈ B := hD.1 q hq
  have hDiffNe : booleanDifference m c p q ≠ z :=
    fun hZero ↦ hNotLE (mem_booleanOrder.mpr ⟨hpB, hqB, hZero⟩)
  obtain ⟨r, hrD, hrDiff⟩ := hD.2.2 (booleanDifference m c p q) (hB.difference_mem hpB hqB) hDiffNe
  have hrB : r ∈ B := hD.1 r hrD
  have hrp : ⟨r, p⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hrB (hB.difference_mem hpB hqB) hpB hrDiff
      (hB.meet_le_left hpB (hB.compl_mem hqB))
  have hrcq : ⟨r, c ‘ q⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hrB (hB.difference_mem hpB hqB) (hB.compl_mem hqB) hrDiff
      (hB.meet_le_right hpB (hB.compl_mem hqB))
  refine ⟨r, hrD, hrp, ?_⟩
  rintro ⟨w, hwB, hwNe, hwr, hwq⟩
  have hwcq : ⟨w, c ‘ q⟩ₖ ∈ booleanOrder B m c z :=
    hB.order_trans hwB hrB (hB.compl_mem hqB) hwr hrcq
  exact hwNe (hB.eq_zero_of_below_complements hwB hqB hwq hwcq)

/-- Every dense subset `D` of a Boolean algebra `B`, equipped with the restricted Boolean order
`booleanOrder B m c z ∩ (D ×ˢ D)`, is a separative partial order. -/
theorem IsDenseBooleanSubset.isSeparativePartialOrderOn
    {B j m c z o D : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z) :
    IsSeparativePartialOrderOn (booleanOrder B m c z ∩ (D ×ˢ D)) D := by
  have hPO : IsPartialOrderOn (booleanOrder B m c z ∩ (D ×ˢ D)) D := by
    refine ⟨fun p hp ↦ (mem_inter_iff.mp hp).2, ?_, ?_, ?_⟩
    · intro x hx
      exact mem_inter_iff.mpr ⟨hB.order_refl (hD.1 x hx), kpair_mem_iff.mpr ⟨hx, hx⟩⟩
    · intro x hx y hy hxy hyx
      exact hB.order_antisymm (hD.1 x hx) (hD.1 y hy)
        (mem_inter_iff.mp hxy).1 (mem_inter_iff.mp hyx).1
    · intro x hx y hy t ht hxy hyt
      exact mem_inter_iff.mpr
        ⟨hB.order_trans (hD.1 x hx) (hD.1 y hy) (hD.1 t ht)
          (mem_inter_iff.mp hxy).1 (mem_inter_iff.mp hyt).1,
         kpair_mem_iff.mpr ⟨hx, ht⟩⟩
  refine ⟨hPO, ?_⟩
  intro p hp q hq hNotLE
  have hNotLEB : ⟨p, q⟩ₖ ∉ booleanOrder B m c z :=
    fun h ↦ hNotLE (mem_inter_iff.mpr ⟨h, kpair_mem_iff.mpr ⟨hp, hq⟩⟩)
  obtain ⟨r, hrD, hrp, hIncomp⟩ := hD.exists_incompatible_below hB hp hq hNotLEB
  refine ⟨r, hrD, mem_inter_iff.mpr ⟨hrp, kpair_mem_iff.mpr ⟨hrD, hp⟩⟩, ?_⟩
  rintro ⟨s, hsD, hsr, hsq⟩
  have hsNe : s ≠ z := fun hEq ↦ hD.2.1 (hEq ▸ hsD)
  exact hIncomp ⟨s, hD.1 s hsD, hsNe, (mem_inter_iff.mp hsr).1, (mem_inter_iff.mp hsq).1⟩

/-! ### Part 2: Regularity of Principal Cuts for Separative Partial Orders -/

theorem IsPartialOrderOn.toCutPreorderOn {R P : V} (h : IsPartialOrderOn R P) :
    IsCutPreorderOn P R :=
  ⟨h.2.1, h.2.2.2⟩

theorem IsPartialOrderOn.principalCut_isDownwardCut {R P q : V}
    (h : IsPartialOrderOn R P) (hq : q ∈ P) :
    IsDownwardCut P R (principalCut P R q) := by
  refine ⟨sep_subset, ?_⟩
  intro x hx y hy hyx
  obtain ⟨hxP, hxq⟩ := mem_principalCut.mp hx
  exact mem_principalCut.mpr ⟨hy, h.2.2.2 y hy x hxP q hq hyx hxq⟩

/-- In a partially ordered set `(P, R)`, every principal cut `principalCut P R q` is regular if and
only if `(P, R)` is separative. -/
theorem IsPartialOrderOn.principalCut_regular_iff_separative {R P : V}
    (h : IsPartialOrderOn R P) :
    (∀ q ∈ P, IsRegularCut P R (principalCut P R q)) ↔ IsSeparativeOrderOn R P := by
  have hPre := h.toCutPreorderOn
  constructor
  · intro hReg p hp q hq hNotLE
    have hpNotCut : p ∉ principalCut P R q :=
      fun hpC ↦ hNotLE (mem_principalCut.mp hpC).2
    obtain ⟨r, hrP, hrp, hrNeg⟩ :=
      (hPre.regular_iff_witness (h.principalCut_isDownwardCut hq)).mp (hReg q hq) p hp hpNotCut
    refine ⟨r, hrP, hrp, ?_⟩
    rintro ⟨s, hsP, hsr, hsq⟩
    exact (mem_cutNeg.mp hrNeg).2 s hsP hsr (mem_principalCut.mpr ⟨hsP, hsq⟩)
  · intro hSep q hq
    apply (hPre.regular_iff_witness (h.principalCut_isDownwardCut hq)).mpr
    intro p hp hpNotCut
    have hNotLE : ⟨p, q⟩ₖ ∉ R := fun hLE ↦ hpNotCut (mem_principalCut.mpr ⟨hp, hLE⟩)
    obtain ⟨r, hrP, hrp, hIncomp⟩ := hSep p hp q hq hNotLE
    refine ⟨r, hrP, hrp, mem_cutNeg.mpr ⟨hrP, ?_⟩⟩
    intro s hsP hsr hsqCut
    exact hIncomp ⟨s, hsP, hsr, (mem_principalCut.mp hsqCut).2⟩

theorem IsSeparativePartialOrderOn.principalCut_regular {R P q : V}
    (h : IsSeparativePartialOrderOn R P) (hq : q ∈ P) :
    IsRegularCut P R (principalCut P R q) :=
  (h.1.principalCut_regular_iff_separative.mpr h.2) q hq

theorem IsPartialOrderOn.principalCut_subset_iff {R P p q : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) (hq : q ∈ P) :
    principalCut P R p ⊆ principalCut P R q ↔ ⟨p, q⟩ₖ ∈ R := by
  constructor
  · intro hSub
    exact (mem_principalCut.mp (hSub p (mem_principalCut.mpr ⟨hp, h.2.1 p hp⟩))).2
  · intro hpq x hx
    obtain ⟨hxP, hxp⟩ := mem_principalCut.mp hx
    exact mem_principalCut.mpr ⟨hxP, h.2.2.2 x hxP p hp q hq hxp hpq⟩

theorem IsPartialOrderOn.principalCut_injective {R P p q : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) (hq : q ∈ P)
    (hEq : principalCut P R p = principalCut P R q) : p = q :=
  h.2.2.1 p hp q hq
    ((h.principalCut_subset_iff hp hq).mp (hEq ▸ subset_refl _))
    ((h.principalCut_subset_iff hq hp).mp (hEq.symm ▸ subset_refl _))

theorem IsPartialOrderOn.principalCut_ne_empty {R P p : V}
    (h : IsPartialOrderOn R P) (hp : p ∈ P) : principalCut P R p ≠ ∅ :=
  ne_empty_iff_isNonempty.mpr ⟨p, mem_principalCut.mpr ⟨hp, h.2.1 p hp⟩⟩

/-- Every nonempty separative partial order `(P, R)` embeds densely and order-isomorphically into
the complete Boolean algebra `regularCuts P R` via `p ↦ principalCut P R p`. -/
theorem IsSeparativePartialOrderOn.exists_regularCut_embedding
    {R P : V} (h : IsSeparativePartialOrderOn R P) (hNe : IsNonempty P) :
    let Q := regularCuts P R
    ∃ J M C f : V,
      IsCompleteBooleanAlgebraOn Q J M C ∅ P ∧
      f ∈ Q ^ P ∧ Injective f ∧
      (∀ p ∈ P, f ‘ p = principalCut P R p) ∧
      (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨f ‘ p, f ‘ q⟩ₖ ∈ booleanOrder Q M C ∅) ∧
      IsDenseBooleanSubset (range f) Q M C ∅ := by
  let Q := regularCuts P R
  have hPre := h.1.toCutPreorderOn
  obtain ⟨J, M, C, hBA, _hJv, hMv, _hCv⟩ := hPre.regularCuts_algebra hNe
  have hComp := hPre.regularCuts_complete hBA hMv
  have hPr : ∀ p ∈ P, principalCut P R p ∈ Q :=
    fun p hp ↦ mem_regularCuts.mpr (h.principalCut_regular hp)
  obtain ⟨f, hf, hfg⟩ :=
    graph_exists_mem_function_of_definableFunction P Q (principalCut P R) (by definability) hPr
  have hfv : ∀ p ∈ P, f ‘ p = principalCut P R p :=
    fun p hp ↦ value_eq_of_kpair_mem hf ((hfg p hp _).mpr rfl)
  have hInj : Injective f := by
    intro p q U hpU hqU
    have hp := (mem_of_mem_functions hf hpU).1
    have hq := (mem_of_mem_functions hf hqU).1
    apply h.1.principalCut_injective hp hq
    rw [← hfv p hp, ← hfv q hq]
    exact (value_eq_of_kpair_mem hf hpU).trans (value_eq_of_kpair_mem hf hqU).symm
  have hOrd : ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨f ‘ p, f ‘ q⟩ₖ ∈ booleanOrder Q M C ∅ := by
    intro p hp q hq
    rw [hfv p hp, hfv q hq, regularCut_order_iff hBA hMv (hPr p hp) (hPr q hq)]
    exact (h.1.principalCut_subset_iff hp hq).symm
  have hDense : IsDenseBooleanSubset (range f) Q M C ∅ := by
    refine ⟨range_subset_of_mem_function hf, ?_, ?_⟩
    · intro hEmpty
      obtain ⟨p, hpP, hpEq⟩ := function_range_preimage hf hEmpty
      exact h.1.principalCut_ne_empty hpP ((hfv p hpP).symm.trans hpEq)
    · intro U hUQ hUNe
      obtain ⟨p, hpU⟩ := ne_empty_iff_isNonempty.mp hUNe
      have hUReg := mem_regularCuts.mp hUQ
      have hpP : p ∈ P := hUReg.1.1 p hpU
      have hSub : principalCut P R p ⊆ U :=
        fun x hx ↦ hUReg.1.2 p hpU x (mem_principalCut.mp hx).1 (mem_principalCut.mp hx).2
      refine ⟨f ‘ p, value_mem_range hf hpP, ?_⟩
      rw [hfv p hpP]
      exact (regularCut_order_iff hBA hMv (hPr p hpP) hUQ).mpr hSub
  exact ⟨J, M, C, f, hComp, hf, hInj, hfv, hOrd, hDense⟩

/-! ### Part 3: Transporting a Complete Boolean Algebra to Make `P` a Literal Dense Subset -/

/-- By Foundation, no Kuratowski pair `⟨U, P⟩ₖ` can belong to `P`. -/
theorem kpair_right_not_mem (U P : V) : (⟨U, P⟩ₖ : V) ∉ P := by
  intro hMem
  let S : V := SetTheory.insert P (SetTheory.doubleton (SetTheory.doubleton U P) (⟨U, P⟩ₖ : V))
  have hP_S : P ∈ S := mem_insert.mpr (Or.inl rfl)
  have hDbl_S : SetTheory.doubleton U P ∈ S :=
    mem_insert.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inl rfl)))
  have hPair_S : (⟨U, P⟩ₖ : V) ∈ S :=
    mem_insert.mpr (Or.inr (mem_doubleton_iff.mpr (Or.inr rfl)))
  let : IsNonempty S := ⟨P, hP_S⟩
  obtain ⟨y, hyS, hMin⟩ := foundation S
  rcases mem_insert.mp hyS with hEq | hyDbl
  · exact hMin (⟨U, P⟩ₖ : V) hPair_S (hEq.symm ▸ hMem)
  · rcases mem_doubleton_iff.mp hyDbl with hEq | hEq
    · exact hMin P hP_S (hEq.symm ▸ mem_doubleton_iff.mpr (Or.inr rfl))
    · exact hMin (SetTheory.doubleton U P) hDbl_S
        (hEq.symm ▸ (by simp [SetTheory.kpair, pair_eq_doubleton]))

/-- Transporting a complete Boolean algebra `(Q, J, M, C, Z, O)` along an internal bijection
`π : Q ≃ B` produces an isomorphic complete Boolean algebra `(B, J', M', C', π ‘ Z, π ‘ O)`. -/
theorem IsCompleteBooleanAlgebraOn.transport_along_bijection
    {Q J M C Z O B π : V}
    (hQ : IsCompleteBooleanAlgebraOn Q J M C Z O)
    (hπ : Bijective π Q B) :
    ∃ J' M' C' : V,
      IsCompleteBooleanAlgebraOn B J' M' C' (π ‘ Z) (π ‘ O) ∧
      IsBooleanIsomorphism π Q B J M C Z O J' M' C' (π ‘ Z) (π ‘ O) := by
  let πInv : V := inverse π
  have hπInv : Bijective πInv B Q := hπ.symm
  have hInvLeft : ∀ u ∈ Q, πInv ‘ (π ‘ u) = u := by
    intro u hu
    obtain ⟨b, _, hub⟩ := exists_of_mem_function hπ.mem_function u hu
    have hVal : π ‘ u = b := value_eq_of_kpair_mem hπ.mem_function hub
    rw [hVal]
    exact value_eq_of_kpair_mem hπInv.mem_function (kpair_mem_inverse_iff.mpr hub)
  have hInvRight : ∀ x ∈ B, π ‘ (πInv ‘ x) = x := by
    intro x hx
    obtain ⟨u, _, hxu⟩ := exists_of_mem_function hπInv.mem_function x hx
    have hVal : πInv ‘ x = u := value_eq_of_kpair_mem hπInv.mem_function hxu
    rw [hVal]
    exact value_eq_of_kpair_mem hπ.mem_function (kpair_mem_inverse_iff.mp hxu)
  have hπMem : ∀ u ∈ Q, π ‘ u ∈ B :=
    fun u hu ↦ range_subset_of_mem_function hπ.mem_function _ (value_mem_range hπ.mem_function hu)
  have hπInvMem : ∀ x ∈ B, πInv ‘ x ∈ Q :=
    fun x hx ↦ range_subset_of_mem_function hπInv.mem_function _
      (value_mem_range hπInv.mem_function hx)
  obtain ⟨J', hJ'Fun, hJ'Val⟩ := exists_binaryOperation_on B
    (fun x y ↦ π ‘ (J ‘ ⟨πInv ‘ x, πInv ‘ y⟩ₖ)) (by definability)
    (fun x hx y hy ↦ hπMem _ (hQ.1.join_mem (hπInvMem x hx) (hπInvMem y hy)))
  obtain ⟨M', hM'Fun, hM'Val⟩ := exists_binaryOperation_on B
    (fun x y ↦ π ‘ (M ‘ ⟨πInv ‘ x, πInv ‘ y⟩ₖ)) (by definability)
    (fun x hx y hy ↦ hπMem _ (hQ.1.meet_mem (hπInvMem x hx) (hπInvMem y hy)))
  obtain ⟨C', hC'Fun, hC'Graph⟩ := graph_exists_mem_function_of_definableFunction B B
    (fun x ↦ π ‘ (C ‘ (πInv ‘ x))) (by definability)
    (fun x hx ↦ hπMem _ (hQ.1.compl_mem (hπInvMem x hx)))
  have hC'Val : ∀ x ∈ B, C' ‘ x = π ‘ (C ‘ (πInv ‘ x)) :=
    fun x hx ↦ value_eq_of_kpair_mem hC'Fun ((hC'Graph x hx _).mpr rfl)
  have hBA' : IsBooleanAlgebraOn B J' M' C' (π ‘ Z) (π ‘ O) := by
    refine ⟨hJ'Fun, hM'Fun, hC'Fun, hπMem Z hQ.1.zero_mem, hπMem O hQ.1.one_mem, ?_, ?_, ?_, ?_⟩
    · intro hEq
      exact hQ.1.zero_ne_one
        (function_injective_value hπ.mem_function hπ.injective hQ.1.zero_mem hQ.1.one_mem hEq)
    · intro x hx y hy
      have hx' := hπInvMem x hx
      have hy' := hπInvMem y hy
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hJ'Val x hx y hy, hJ'Val y hy x hx, hQ.1.join_comm hx' hy']
      · rw [hM'Val x hx y hy, hM'Val y hy x hx, hQ.1.meet_comm hx' hy']
      · rw [hM'Val x hx y hy, hJ'Val x hx _ (hπMem _ (hQ.1.meet_mem hx' hy')),
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hQ.1.join_absorb hx' hy', hInvRight x hx]
      · rw [hJ'Val x hx y hy, hM'Val x hx _ (hπMem _ (hQ.1.join_mem hx' hy')),
          hInvLeft _ (hQ.1.join_mem hx' hy'), hQ.1.meet_absorb hx' hy', hInvRight x hx]
    · intro x hx y hy t ht
      have hx' := hπInvMem x hx
      have hy' := hπInvMem y hy
      have ht' := hπInvMem t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hJ'Val x hx y hy, hJ'Val _ (hπMem _ (hQ.1.join_mem hx' hy')) t ht,
          hInvLeft _ (hQ.1.join_mem hx' hy'), hJ'Val y hy t ht,
          hJ'Val x hx _ (hπMem _ (hQ.1.join_mem hy' ht')),
          hInvLeft _ (hQ.1.join_mem hy' ht'), hQ.1.join_assoc hx' hy' ht']
      · rw [hM'Val x hx y hy, hM'Val _ (hπMem _ (hQ.1.meet_mem hx' hy')) t ht,
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hM'Val y hy t ht,
          hM'Val x hx _ (hπMem _ (hQ.1.meet_mem hy' ht')),
          hInvLeft _ (hQ.1.meet_mem hy' ht'), hQ.1.meet_assoc hx' hy' ht']
      · rw [hM'Val y hy t ht, hJ'Val x hx _ (hπMem _ (hQ.1.meet_mem hy' ht')),
          hInvLeft _ (hQ.1.meet_mem hy' ht'), hJ'Val x hx y hy, hJ'Val x hx t ht,
          hM'Val _ (hπMem _ (hQ.1.join_mem hx' hy')) _ (hπMem _ (hQ.1.join_mem hx' ht')),
          hInvLeft _ (hQ.1.join_mem hx' hy'), hInvLeft _ (hQ.1.join_mem hx' ht'),
          hQ.1.join_distrib hx' hy' ht']
      · rw [hJ'Val y hy t ht, hM'Val x hx _ (hπMem _ (hQ.1.join_mem hy' ht')),
          hInvLeft _ (hQ.1.join_mem hy' ht'), hM'Val x hx y hy, hM'Val x hx t ht,
          hJ'Val _ (hπMem _ (hQ.1.meet_mem hx' hy')) _ (hπMem _ (hQ.1.meet_mem hx' ht')),
          hInvLeft _ (hQ.1.meet_mem hx' hy'), hInvLeft _ (hQ.1.meet_mem hx' ht'),
          hQ.1.meet_distrib hx' hy' ht']
    · intro x hx
      have hx' := hπInvMem x hx
      have hcx' := hQ.1.compl_mem hx'
      refine ⟨?_, ?_⟩
      · rw [hC'Val x hx, hJ'Val x hx _ (hπMem _ hcx'), hInvLeft _ hcx', hQ.1.join_compl hx']
      · rw [hC'Val x hx, hM'Val x hx _ (hπMem _ hcx'), hInvLeft _ hcx', hQ.1.meet_compl hx']
  have hIso : IsBooleanIsomorphism π Q B J M C Z O J' M' C' (π ‘ Z) (π ‘ O) := by
    refine ⟨⟨⟨hπ.mem_function, rfl, rfl, ?_, ?_, ?_⟩, hπ.injective⟩, hπ.range_eq⟩
    · intro u hu w hw
      rw [hJ'Val _ (hπMem u hu) _ (hπMem w hw), hInvLeft u hu, hInvLeft w hw]
    · intro u hu w hw
      rw [hM'Val _ (hπMem u hu) _ (hπMem w hw), hInvLeft u hu, hInvLeft w hw]
    · intro u hu
      rw [hC'Val _ (hπMem u hu), hInvLeft u hu]
  have hCompB : IsCompleteBooleanAlgebraOn B J' M' C' (π ‘ Z) (π ‘ O) := by
    refine ⟨hBA', fun H hH ↦ ?_⟩
    let S : V := πInv “ H
    have hS : S ⊆ Q := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ := mem_image_iff.mp hx
      rw [← value_eq_of_kpair_mem hπInv.mem_function hyx]
      exact hπInvMem y (hH y hy)
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := hQ.2 S hS
    have hImg : (π “ S) = H := by
      apply mem_ext_iff.mpr; intro y; constructor
      · intro hy
        obtain ⟨x, hx, hxy⟩ := mem_image_iff.mp hy
        obtain ⟨y', hy', hyx⟩ := mem_image_iff.mp hx
        have hEq : x = πInv ‘ y' := (value_eq_of_kpair_mem hπInv.mem_function hyx).symm
        rw [← value_eq_of_kpair_mem hπ.mem_function hxy, hEq, hInvRight y' (hH y' hy')]
        exact hy'
      · intro hy
        have hyS : πInv ‘ y ∈ S :=
          function_value_mem_image hπInv.mem_function (hH y hy) hy
        have hImgY : π ‘ (πInv ‘ y) ∈ (π “ S) :=
          function_value_mem_image hπ.mem_function (hπInvMem y (hH y hy)) hyS
        rwa [hInvRight y (hH y hy)] at hImgY
    exact ⟨⟨π ‘ s, hImg ▸ hIso.preserves_join hQ.1 hBA' hS hs⟩,
      ⟨π ‘ t, hImg ▸ hIso.preserves_meet hQ.1 hBA' hS ht⟩⟩
  exact ⟨J', M', C', hCompB, hIso⟩

/-- **Main Theorem (Boolean Completion of a Separative Poset as a Literal Dense Superset):**
For every nonempty separative partially ordered set `(P, R)`, there exists a complete Boolean
algebra `(B, J, M, C, z, o)` such that:
1. `P ⊆ B` literally,
2. the Boolean order on `B` restricts to `R` on `P`
   (`∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z`,
   equivalently `booleanOrder B M C z ∩ (P ×ˢ P) = R`), and
3. `P` is a dense subset of `(B, J, M, C, z, o)` (`IsDenseBooleanSubset P B M C z`). -/
theorem IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset
    {R P : V} (h : IsSeparativePartialOrderOn R P) (hNe : IsNonempty P) :
    ∃ B J M C z o : V,
      IsCompleteBooleanAlgebraOn B J M C z o ∧
      P ⊆ B ∧
      (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z) ∧
      booleanOrder B M C z ∩ (P ×ˢ P) = R ∧
      IsDenseBooleanSubset P B M C z := by
  let Q := regularCuts P R
  obtain ⟨JQ, MQ, CQ, f, hQComp, hfFun, hfInj, hfv, hfOrd, hDenseRan⟩ :=
    h.exists_regularCut_embedding hNe
  let A : V := range f
  let B : V := P ∪ ((Q \ A) ×ˢ ({P} : V))
  have hPSubB : P ⊆ B := subset_union_left _ _
  have hfInvFun : inverse f ∈ P ^ A :=
    (Bijective.symm ⟨mem_function_range_of_mem_function hfFun, hfInj, rfl⟩).mem_function
  let π : V := {q ∈ Q ×ˢ B ;
    (kpair.π₁ q ∈ A ∧ kpair.π₂ q = (inverse f) ‘ (kpair.π₁ q)) ∨
    (kpair.π₁ q ∉ A ∧ kpair.π₂ q = ⟨kpair.π₁ q, P⟩ₖ)}
  have hKpairπ (U b : V) : ⟨U, b⟩ₖ ∈ π ↔
      U ∈ Q ∧ b ∈ B ∧
      ((U ∈ A ∧ b = (inverse f) ‘ U) ∨ (U ∉ A ∧ b = ⟨U, P⟩ₖ)) := by
    simp only [π, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hπFun : π ∈ B ^ Q := by
    apply mem_function.intro sep_subset
    intro U hUQ
    by_cases hUA : U ∈ A
    · have hInvMem : (inverse f) ‘ U ∈ P :=
        range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hUA)
      refine ExistsUnique.intro ((inverse f) ‘ U) ?_ ?_
      · exact (hKpairπ U _).mpr ⟨hUQ, hPSubB _ hInvMem, Or.inl ⟨hUA, rfl⟩⟩
      · intro b hb
        rcases ((hKpairπ U b).mp hb).2.2 with ⟨_, hEq⟩ | ⟨hNot, _⟩
        · exact hEq
        · exact (hNot hUA).elim
    · have hFresh : (⟨U, P⟩ₖ : V) ∈ B :=
        mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
          ⟨mem_sdiff_iff.mpr ⟨hUQ, hUA⟩, mem_singleton_iff.mpr rfl⟩))
      refine ExistsUnique.intro (⟨U, P⟩ₖ : V) ?_ ?_
      · exact (hKpairπ U _).mpr ⟨hUQ, hFresh, Or.inr ⟨hUA, rfl⟩⟩
      · intro b hb
        rcases ((hKpairπ U b).mp hb).2.2 with ⟨hIn, _⟩ | ⟨_, hEq⟩
        · exact (hUA hIn).elim
        · exact hEq
  have hπOnA : ∀ p ∈ P, π ‘ (f ‘ p) = p := by
    intro p hp
    have hfpQ : f ‘ p ∈ Q :=
      range_subset_of_mem_function hfFun _ (value_mem_range hfFun hp)
    have hfpA : f ‘ p ∈ A := value_mem_range hfFun hp
    have hInvVal : (inverse f) ‘ (f ‘ p) = p := by
      obtain ⟨U, _, hpU⟩ := exists_of_mem_function hfFun p hp
      have hEq : f ‘ p = U := value_eq_of_kpair_mem hfFun hpU
      rw [hEq]
      exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hpU)
    apply value_eq_of_kpair_mem hπFun
    exact (hKpairπ (f ‘ p) p).mpr ⟨hfpQ, hPSubB p hp, Or.inl ⟨hfpA, hInvVal.symm⟩⟩
  have hπOffA : ∀ U ∈ Q, U ∉ A → π ‘ U = ⟨U, P⟩ₖ := by
    intro U hUQ hUA
    have hFresh : (⟨U, P⟩ₖ : V) ∈ B :=
      mem_union_iff.mpr (Or.inr (kpair_mem_iff.mpr
        ⟨mem_sdiff_iff.mpr ⟨hUQ, hUA⟩, mem_singleton_iff.mpr rfl⟩))
    apply value_eq_of_kpair_mem hπFun
    exact (hKpairπ U _).mpr ⟨hUQ, hFresh, Or.inr ⟨hUA, rfl⟩⟩
  have hπInj : Injective π := by
    intro U₁ U₂ b h₁ h₂
    have h₁' := (hKpairπ U₁ b).mp h₁
    have h₂' := (hKpairπ U₂ b).mp h₂
    rcases h₁'.2.2 with ⟨hU₁A, rfl⟩ | ⟨hU₁Not, rfl⟩
    · have hbP : (inverse f) ‘ U₁ ∈ P :=
        range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hU₁A)
      rcases h₂'.2.2 with ⟨hU₂A, hEq⟩ | ⟨_, hEq⟩
      · obtain ⟨p₁, hp₁, hp₁Eq⟩ := function_range_preimage hfFun hU₁A
        obtain ⟨p₂, hp₂, hp₂Eq⟩ := function_range_preimage hfFun hU₂A
        have h1 : (inverse f) ‘ U₁ = p₁ := by
          rw [← hp₁Eq]
          obtain ⟨W, _, hW⟩ := exists_of_mem_function hfFun p₁ hp₁
          rw [value_eq_of_kpair_mem hfFun hW]
          exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hW)
        have h2 : (inverse f) ‘ U₂ = p₂ := by
          rw [← hp₂Eq]
          obtain ⟨W, _, hW⟩ := exists_of_mem_function hfFun p₂ hp₂
          rw [value_eq_of_kpair_mem hfFun hW]
          exact value_eq_of_kpair_mem hfInvFun (kpair_mem_inverse_iff.mpr hW)
        have hpEq : p₁ = p₂ := h1.symm.trans (hEq.trans h2)
        rw [← hp₁Eq, ← hp₂Eq, hpEq]
      · exact (kpair_right_not_mem U₂ P (hEq ▸ hbP)).elim
    · rcases h₂'.2.2 with ⟨hU₂A, hEq⟩ | ⟨_, hEq⟩
      · have hbP : (inverse f) ‘ U₂ ∈ P :=
          range_subset_of_mem_function hfInvFun _ (value_mem_range hfInvFun hU₂A)
        exact (kpair_right_not_mem U₁ P (hEq.symm ▸ hbP)).elim
      · exact (kpair_inj hEq).1
  have hπRange : range π = B := by
    apply subset_antisymm (range_subset_of_mem_function hπFun)
    intro b hb
    rcases mem_union_iff.mp hb with hbP | hbFresh
    · have hfpQ : f ‘ b ∈ Q :=
        range_subset_of_mem_function hfFun _ (value_mem_range hfFun hbP)
      rw [← hπOnA b hbP]
      exact value_mem_range hπFun hfpQ
    · obtain ⟨U, hU, x, hx, rfl⟩ := mem_prod_iff.mp hbFresh
      rw [mem_singleton_iff.mp hx]
      obtain ⟨hUQ, hUA⟩ := mem_sdiff_iff.mp hU
      rw [← hπOffA U hUQ hUA]
      exact value_mem_range hπFun hUQ
  have hπBij : Bijective π Q B := ⟨hπFun, hπInj, hπRange⟩
  obtain ⟨J, M, C, hBComp, hIso⟩ := hQComp.transport_along_bijection hπBij
  let z : V := π ‘ (∅ : V)
  let o : V := π ‘ P
  have hOrderIso : ∀ U ∈ Q, ∀ W ∈ Q,
      ⟨U, W⟩ₖ ∈ booleanOrder Q MQ CQ ∅ ↔ ⟨π ‘ U, π ‘ W⟩ₖ ∈ booleanOrder B M C z :=
    fun U hU W hW ↦ (hIso.1.1.order_iff_of_injective hQComp.1 hBComp.1 hIso.1.2 hU hW).symm
  have hOrdP : ∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R ↔ ⟨p, q⟩ₖ ∈ booleanOrder B M C z := by
    intro p hp q hq
    have hfpQ : f ‘ p ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hp)
    have hfqQ : f ‘ q ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hq)
    rw [hfOrd p hp q hq, hOrderIso (f ‘ p) hfpQ (f ‘ q) hfqQ, hπOnA p hp, hπOnA q hq]
  have hRestrictEq : booleanOrder B M C z ∩ (P ×ˢ P) = R := by
    apply mem_ext
    intro t
    constructor
    · intro ht
      obtain ⟨htOrd, htProd⟩ := mem_inter_iff.mp ht
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp htProd
      exact (hOrdP p hp q hq).mpr htOrd
    · intro htR
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_prod_iff.mp (h.1.1 t htR)
      exact mem_inter_iff.mpr ⟨(hOrdP p hp q hq).mp htR, kpair_mem_iff.mpr ⟨hp, hq⟩⟩
  have hDenseP : IsDenseBooleanSubset P B M C z := by
    refine ⟨hPSubB, ?_, ?_⟩
    · intro hzP
      have hfpQ : f ‘ z ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hzP)
      have hEq : f ‘ z = (∅ : V) :=
        function_injective_value hπFun hπInj hfpQ hQComp.1.zero_mem (hπOnA z hzP)
      exact hDenseRan.2.1 (hEq ▸ value_mem_range hfFun hzP)
    · intro b hbB hbNe
      obtain ⟨U, hUQ, hUb⟩ := function_range_preimage hπFun (hπRange.symm ▸ hbB)
      have hUNe : U ≠ (∅ : V) := fun hEmpty ↦ hbNe (hUb.symm.trans (hEmpty ▸ rfl))
      obtain ⟨W, hWA, hWU⟩ := hDenseRan.2.2 U hUQ hUNe
      obtain ⟨p, hpP, hfpW⟩ := function_range_preimage hfFun hWA
      have hfpQ : f ‘ p ∈ Q := range_subset_of_mem_function hfFun _ (value_mem_range hfFun hpP)
      refine ⟨p, hpP, ?_⟩
      rw [← hπOnA p hpP, ← hUb]
      exact (hOrderIso (f ‘ p) hfpQ U hUQ).mp (hfpW ▸ hWU)
  exact ⟨B, J, M, C, z, o, hBComp, hPSubB, hOrdP, hRestrictEq, hDenseP⟩

end FFL.FirstOrder.SetTheory

/-! ## SeparativeQuotient -/

namespace FFL.FirstOrder.SetTheory

/-! ### Separative Quotient and Boolean Completions of Arbitrary Partial Orders

We formalize in pure `Z` (choice-free):
1. **Separative quotient of a partial order `(P, R)`**:
   - Compatibility `IsCompatibleIn P R p q` (`∃ s ∈ P, ⟨s, p⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R`),
   - Separative preorder `SeparativeLE P R p q` (`∀ r ∈ P, ⟨r, p⟩ₖ ∈ R → IsCompatibleIn P R r q`),
   - Separative equivalence `SeparativeEquiv P R p q` (having the same set of compatible elements,
     proved equivalent to `SeparativeLE P R p q ∧ SeparativeLE P R q p`),
   - Quotient partial order `(separativeQuotient P R, separativeQuotientOrder P R)`, proved to be
     well-defined on equivalence classes, a partial order
     (`IsPartialOrderOn.separativeQuotient_isPartialOrder`), compatibility-preserving
     (`IsPartialOrderOn.separativeQuotient_compatible_iff`), and separative
     (`IsPartialOrderOn.separativeQuotient_isSeparative`).
2. **Existence of Boolean completions for arbitrary nonempty partial orders**
   (`IsPartialOrderOn.exists_posetBooleanCompletion`): composing the quotient map with
   `IsSeparativePartialOrderOn.exists_completeBooleanAlgebra_dense_superset` yields a complete
   Boolean algebra `(B, J, M, C, z, o)` and a map `e : P → B \ {z}` that preserves the order,
   characterizes compatibility via `M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z`, and has dense range in `B`.
3. **Uniqueness up to Boolean isomorphism** (`IsPosetBooleanCompletion.existsUnique_isomorphism`,
   `IsPosetBooleanCompletion.exists_isomorphism`): any two complete Boolean algebras with such a
   map from `(P, R)` are canonically isomorphic via a unique commuting Boolean isomorphism
   `Φ : B₁ ≃ B₂` (`Φ ‘ (e₁ ‘ p) = e₂ ‘ p`). -/

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-! ### Compatibility, Separative Preorder, and Separative Equivalence -/

/-- Two elements `p, q` are compatible in `(P, R)` if they share a common lower bound in `P`. -/
def IsCompatibleIn (P R p q : V) : Prop :=
  ∃ s ∈ P, ⟨s, p⟩ₖ ∈ R ∧ ⟨s, q⟩ₖ ∈ R

instance IsCompatibleIn.definable : ℒₛₑₜ-relation₄[V] IsCompatibleIn := by
  unfold IsCompatibleIn
  definability

/-- The separative preorder on `(P, R)`: every element `r ≤ p` in `P` is compatible with `q`. -/
def SeparativeLE (P R p q : V) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∀ r ∈ P, ⟨r, p⟩ₖ ∈ R → IsCompatibleIn P R r q

instance SeparativeLE.definable : ℒₛₑₜ-relation₄[V] SeparativeLE := by
  unfold SeparativeLE
  definability

/-- The separative equivalence relation on `(P, R)`: `p` and `q` have the same compatible
elements in `P`. -/
def SeparativeEquiv (P R p q : V) : Prop :=
  p ∈ P ∧ q ∈ P ∧ ∀ t ∈ P, IsCompatibleIn P R t p ↔ IsCompatibleIn P R t q

instance SeparativeEquiv.definable : ℒₛₑₜ-relation₄[V] SeparativeEquiv := by
  unfold SeparativeEquiv
  definability

/-- The equivalence class `[p]` of `p` under `SeparativeEquiv P R`. -/
noncomputable def separativeClass (P R p : V) : V :=
  {x ∈ P ; SeparativeEquiv P R p x}

@[simp] theorem mem_separativeClass {P R p x : V} :
    x ∈ separativeClass P R p ↔ x ∈ P ∧ SeparativeEquiv P R p x := mem_sep_iff

instance separativeClass.definable : ℒₛₑₜ-function₃[V] separativeClass := by
  have hd : ℒₛₑₜ-relation₄[V] (fun C P R p : V ↦ ∀ x, x ∈ C ↔ x ∈ P ∧ SeparativeEquiv P R p x) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = separativeClass (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_separativeClass]

/-- The set `P / ~` of separative equivalence classes. -/
noncomputable def separativeQuotient (P R : V) : V :=
  {C ∈ ℘ P ; ∃ p ∈ P, C = separativeClass P R p}

@[simp] theorem mem_separativeQuotient {P R C : V} :
    C ∈ separativeQuotient P R ↔ ∃ p ∈ P, C = separativeClass P R p := by
  simp only [separativeQuotient, mem_sep_iff, mem_power_iff]
  constructor
  · exact And.right
  · rintro ⟨p, hp, rfl⟩
    exact ⟨sep_subset, p, hp, rfl⟩

instance separativeQuotient.definable : ℒₛₑₜ-function₂[V] separativeQuotient := by
  have hd : ℒₛₑₜ-relation₃[V]
      (fun Q P R : V ↦ ∀ C, C ∈ Q ↔ ∃ p ∈ P, C = separativeClass P R p) := by
    definability
  apply hd.of_iff
  intro v
  change v 0 = separativeQuotient (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_separativeQuotient]

/-- The induced relation on separative equivalence classes: `[p] ≤* [q]` iff
`SeparativeLE P R p q`. -/
noncomputable def separativeQuotientOrder (P R : V) : V :=
  {w ∈ separativeQuotient P R ×ˢ separativeQuotient P R ;
    ∃ p ∈ P, ∃ q ∈ P, w = ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∧ SeparativeLE P R p q}

instance separativeQuotientOrder.definable : ℒₛₑₜ-function₂[V] separativeQuotientOrder := by
  have hd : ℒₛₑₜ-relation₃[V] (fun S P R : V ↦ ∀ w, w ∈ S ↔
      w ∈ separativeQuotient P R ×ˢ separativeQuotient P R ∧
      ∃ p ∈ P, ∃ q ∈ P, w = ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∧
        SeparativeLE P R p q) := by definability
  apply hd.of_iff
  intro v
  change v 0 = separativeQuotientOrder (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, separativeQuotientOrder, mem_sep_iff]

theorem compatible_symm {P R p q : V} (hc : IsCompatibleIn P R p q) : IsCompatibleIn P R q p := by
  obtain ⟨s, hs, hsp, hsq⟩ := hc
  exact ⟨s, hs, hsq, hsp⟩

theorem separativeEquiv_refl {P R p : V} (hp : p ∈ P) : SeparativeEquiv P R p p :=
  ⟨hp, hp, fun _ _ ↦ Iff.rfl⟩

theorem separativeEquiv_symm {P R p q : V} (heq : SeparativeEquiv P R p q) :
    SeparativeEquiv P R q p :=
  ⟨heq.2.1, heq.1, fun t ht ↦ (heq.2.2 t ht).symm⟩

theorem separativeEquiv_trans {P R p q w : V}
    (hpq : SeparativeEquiv P R p q) (hqw : SeparativeEquiv P R q w) :
    SeparativeEquiv P R p w :=
  ⟨hpq.1, hqw.2.1, fun t ht ↦ (hpq.2.2 t ht).trans (hqw.2.2 t ht)⟩

theorem mem_separativeClass_self {P R p : V} (hp : p ∈ P) : p ∈ separativeClass P R p :=
  mem_separativeClass.mpr ⟨hp, separativeEquiv_refl hp⟩

theorem separativeClass_mem_quotient {P R p : V} (hp : p ∈ P) :
    separativeClass P R p ∈ separativeQuotient P R :=
  mem_separativeQuotient.mpr ⟨p, hp, rfl⟩

theorem separativeClass_eq_iff {P R p q : V} (hq : q ∈ P) :
    separativeClass P R p = separativeClass P R q ↔ SeparativeEquiv P R p q := by
  constructor
  · intro hEq
    have hqMem : q ∈ separativeClass P R p := hEq ▸ mem_separativeClass_self hq
    exact (mem_separativeClass.mp hqMem).2
  · intro heq
    apply mem_ext
    intro x
    simp only [mem_separativeClass]
    exact and_congr_right fun _ ↦
      ⟨fun hpx ↦ separativeEquiv_trans (separativeEquiv_symm heq) hpx,
       fun hqx ↦ separativeEquiv_trans heq hqx⟩

namespace IsPartialOrderOn
variable {R P : V} (h : IsPartialOrderOn R P)
include h

theorem compatible_self {p : V} (hp : p ∈ P) : IsCompatibleIn P R p p :=
  ⟨p, hp, h.2.1 p hp, h.2.1 p hp⟩

theorem separativeLE_of_mem_order {p q : V} (hp : p ∈ P) (hq : q ∈ P) (hpq : ⟨p, q⟩ₖ ∈ R) :
    SeparativeLE P R p q :=
  ⟨hp, hq, fun r hr hrp ↦ ⟨r, hr, h.2.1 r hr, h.2.2.2 r hr p hp q hq hrp hpq⟩⟩

theorem separativeLE_refl {p : V} (hp : p ∈ P) : SeparativeLE P R p p :=
  h.separativeLE_of_mem_order hp hp (h.2.1 p hp)

theorem separativeLE_trans {p q w : V}
    (hpq : SeparativeLE P R p q) (hqw : SeparativeLE P R q w) :
    SeparativeLE P R p w := by
  refine ⟨hpq.1, hqw.2.1, fun r hr hrp ↦ ?_⟩
  obtain ⟨s, hs, hsr, hsq⟩ := hpq.2.2 r hr hrp
  obtain ⟨u, hu, hus, huw⟩ := hqw.2.2 s hs hsq
  exact ⟨u, hu, h.2.2.2 u hu s hs r hr hus hsr, huw⟩

/-- Two elements have the same compatible elements if and only if they are mutually below each
other in the separative preorder `SeparativeLE`. -/
theorem separativeEquiv_iff_separativeLE_and {p q : V} :
    SeparativeEquiv P R p q ↔ SeparativeLE P R p q ∧ SeparativeLE P R q p := by
  constructor
  · intro heq
    refine ⟨⟨heq.1, heq.2.1, fun r hr hrp ↦ ?_⟩, ⟨heq.2.1, heq.1, fun r hr hrq ↦ ?_⟩⟩
    · exact (heq.2.2 r hr).mp ⟨r, hr, h.2.1 r hr, hrp⟩
    · exact (heq.2.2 r hr).mpr ⟨r, hr, h.2.1 r hr, hrq⟩
  · rintro ⟨hpq, hqp⟩
    refine ⟨hpq.1, hpq.2.1, fun t ht ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨r, hr, hrt, hrp⟩
      obtain ⟨s, hs, hsr, hsq⟩ := hpq.2.2 r hr hrp
      exact ⟨s, hs, h.2.2.2 s hs r hr t ht hsr hrt, hsq⟩
    · rintro ⟨r, hr, hrt, hrq⟩
      obtain ⟨s, hs, hsr, hsp⟩ := hqp.2.2 r hr hrq
      exact ⟨s, hs, h.2.2.2 s hs r hr t ht hsr hrt, hsp⟩

/-- `SeparativeLE` respects `SeparativeEquiv`, so `separativeQuotientOrder` is well-defined on
equivalence classes. -/
theorem kpair_mem_separativeQuotientOrder {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    ⟨separativeClass P R p, separativeClass P R q⟩ₖ ∈ separativeQuotientOrder P R ↔
      SeparativeLE P R p q := by
  simp only [separativeQuotientOrder, mem_sep_iff, kpair_mem_iff, kpair_iff]
  constructor
  · rintro ⟨_, p', hp', q', hq', ⟨hEqP, hEqQ⟩, hLE⟩
    have hpEquiv : SeparativeEquiv P R p p' := (separativeClass_eq_iff hp').mp hEqP
    have hqEquiv : SeparativeEquiv P R q' q := (separativeClass_eq_iff hq).mp hEqQ.symm
    exact h.separativeLE_trans
      ((h.separativeEquiv_iff_separativeLE_and.mp hpEquiv).1)
      (h.separativeLE_trans hLE (h.separativeEquiv_iff_separativeLE_and.mp hqEquiv).1)
  · intro hLE
    exact ⟨⟨separativeClass_mem_quotient hp, separativeClass_mem_quotient hq⟩,
      p, hp, q, hq, ⟨rfl, rfl⟩, hLE⟩

/-- The separative quotient `(separativeQuotient P R, separativeQuotientOrder P R)` is a partial
order. -/
theorem separativeQuotient_isPartialOrder :
    IsPartialOrderOn (separativeQuotientOrder P R) (separativeQuotient P R) := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    exact (h.kpair_mem_separativeQuotientOrder hp hp).mpr (h.separativeLE_refl hp)
  · intro C hC D hD hCD hDC
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
    exact (separativeClass_eq_iff hq).mpr
      (h.separativeEquiv_iff_separativeLE_and.mpr
        ⟨(h.kpair_mem_separativeQuotientOrder hp hq).mp hCD,
         (h.kpair_mem_separativeQuotientOrder hq hp).mp hDC⟩)
  · intro C hC D hD E hE hCD hDE
    obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
    obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
    obtain ⟨w, hw, rfl⟩ := mem_separativeQuotient.mp hE
    exact (h.kpair_mem_separativeQuotientOrder hp hw).mpr
      (h.separativeLE_trans
        ((h.kpair_mem_separativeQuotientOrder hp hq).mp hCD)
        ((h.kpair_mem_separativeQuotientOrder hq hw).mp hDE))

/-- Compatibility in the separative quotient coincides with compatibility in `(P, R)`. -/
theorem separativeQuotient_compatible_iff {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    IsCompatibleIn (separativeQuotient P R) (separativeQuotientOrder P R)
      (separativeClass P R p) (separativeClass P R q) ↔ IsCompatibleIn P R p q := by
  constructor
  · rintro ⟨S, hSQ, hSp, hSq⟩
    obtain ⟨s, hs, rfl⟩ := mem_separativeQuotient.mp hSQ
    have hsp : SeparativeLE P R s p := (h.kpair_mem_separativeQuotientOrder hs hp).mp hSp
    have hsq : SeparativeLE P R s q := (h.kpair_mem_separativeQuotientOrder hs hq).mp hSq
    obtain ⟨u, hu, hus, hup⟩ := hsp.2.2 s hs (h.2.1 s hs)
    obtain ⟨v, hv, hvu, hvq⟩ := hsq.2.2 u hu hus
    exact ⟨v, hv, h.2.2.2 v hv u hu p hp hvu hup, hvq⟩
  · rintro ⟨s, hs, hsp, hsq⟩
    exact ⟨separativeClass P R s, separativeClass_mem_quotient hs,
      (h.kpair_mem_separativeQuotientOrder hs hp).mpr (h.separativeLE_of_mem_order hs hp hsp),
      (h.kpair_mem_separativeQuotientOrder hs hq).mpr (h.separativeLE_of_mem_order hs hq hsq)⟩

/-- The separative quotient `(separativeQuotient P R, separativeQuotientOrder P R)` is a
separative partial order. -/
theorem separativeQuotient_isSeparative :
    IsSeparativePartialOrderOn (separativeQuotientOrder P R) (separativeQuotient P R) := by
  refine ⟨h.separativeQuotient_isPartialOrder, ?_⟩
  intro C hC D hD hNotLE
  obtain ⟨p, hp, rfl⟩ := mem_separativeQuotient.mp hC
  obtain ⟨q, hq, rfl⟩ := mem_separativeQuotient.mp hD
  have hNotSep : ¬ SeparativeLE P R p q :=
    fun hLE ↦ hNotLE ((h.kpair_mem_separativeQuotientOrder hp hq).mpr hLE)
  have hWitness : ∃ r ∈ P, ⟨r, p⟩ₖ ∈ R ∧ ¬ IsCompatibleIn P R r q := by
    by_contra hAll
    apply hNotSep
    refine ⟨hp, hq, fun r hr hrp ↦ ?_⟩
    by_contra hNotComp
    exact hAll ⟨r, hr, hrp, hNotComp⟩
  obtain ⟨r, hr, hrp, hNotComp⟩ := hWitness
  refine ⟨separativeClass P R r, separativeClass_mem_quotient hr,
    (h.kpair_mem_separativeQuotientOrder hr hp).mpr (h.separativeLE_of_mem_order hr hp hrp), ?_⟩
  intro hCompQ
  exact hNotComp ((h.separativeQuotient_compatible_iff hr hq).mp hCompQ)

end IsPartialOrderOn

/-! ### Boolean Completions of Arbitrary Partial Orders: Existence -/

/-- A complete Boolean algebra `(B, J, M, C, z, o)` together with a map `e : P → B \ {z}` that
preserves `R`, characterizes compatibility in `(P, R)` by nonzero meet in `B`, and has dense
image in `B`. -/
def IsPosetBooleanCompletion (e P R B J M C z o : V) : Prop :=
  IsCompleteBooleanAlgebraOn B J M C z o ∧
    e ∈ (booleanPositive B z) ^ P ∧
    (∀ p ∈ P, ∀ q ∈ P, ⟨p, q⟩ₖ ∈ R → ⟨e ‘ p, e ‘ q⟩ₖ ∈ booleanOrder B M C z) ∧
    (∀ p ∈ P, ∀ q ∈ P, IsCompatibleIn P R p q ↔ M ‘ ⟨e ‘ p, e ‘ q⟩ₖ ≠ z) ∧
    IsDenseBooleanSubset (range e) B M C z

/-- **Existence of Boolean completions for arbitrary nonempty partial orders**: every nonempty
partial order `(P, R)` admits a complete Boolean algebra `(B, J, M, C, z, o)` and a dense
order-preserving, compatibility-characterizing map `e : P → B \ {z}`. -/
theorem IsPartialOrderOn.exists_posetBooleanCompletion
    {R P : V} (h : IsPartialOrderOn R P) (hNe : IsNonempty P) :
    ∃ B J M C z o e : V, IsPosetBooleanCompletion e P R B J M C z o := by
  have hSep := h.separativeQuotient_isSeparative
  have hQNe : IsNonempty (separativeQuotient P R) := by
    obtain ⟨p₀, hp₀⟩ := hNe
    exact ⟨separativeClass P R p₀, separativeClass_mem_quotient hp₀⟩
  obtain ⟨B, J, M, C, z, o, hBComp, hQSubB, hOrdQ, _, hDenseQ⟩ :=
    hSep.exists_completeBooleanAlgebra_dense_superset hQNe
  have hMapMem : ∀ p ∈ P, separativeClass P R p ∈ booleanPositive B z := by
    intro p hp
    have hpQ : separativeClass P R p ∈ separativeQuotient P R := separativeClass_mem_quotient hp
    exact mem_booleanPositive.mpr ⟨hQSubB _ hpQ, fun hEq ↦ hDenseQ.2.1 (hEq ▸ hpQ)⟩
  obtain ⟨e, heFun, heGraph⟩ := graph_exists_mem_function_of_definableFunction
    P (booleanPositive B z) (separativeClass P R) (by definability) hMapMem
  have heVal : ∀ p ∈ P, e ‘ p = separativeClass P R p :=
    fun p hp ↦ value_eq_of_kpair_mem heFun ((heGraph p hp _).mpr rfl)
  have heRan : range e = separativeQuotient P R := by
    apply mem_ext
    intro U
    rw [mem_separativeQuotient]
    constructor
    · intro hU
      obtain ⟨p, hpP, hpEq⟩ := function_range_preimage heFun hU
      exact ⟨p, hpP, hpEq.symm.trans (heVal p hpP)⟩
    · rintro ⟨p, hpP, rfl⟩
      rw [← heVal p hpP]
      exact value_mem_range heFun hpP
  refine ⟨B, J, M, C, z, o, e, hBComp, heFun, ?_, ?_, heRan.symm ▸ hDenseQ⟩
  · intro p hp q hq hpq
    rw [heVal p hp, heVal q hq]
    exact (hOrdQ _ (separativeClass_mem_quotient hp) _ (separativeClass_mem_quotient hq)).mp
      ((h.kpair_mem_separativeQuotientOrder hp hq).mpr (h.separativeLE_of_mem_order hp hq hpq))
  · intro p hp q hq
    rw [heVal p hp, heVal q hq]
    have hpQ : separativeClass P R p ∈ separativeQuotient P R := separativeClass_mem_quotient hp
    have hqQ : separativeClass P R q ∈ separativeQuotient P R := separativeClass_mem_quotient hq
    have hpB := hQSubB _ hpQ
    have hqB := hQSubB _ hqQ
    constructor
    · rintro ⟨s, hs, hsp, hsq⟩
      have hsQ : separativeClass P R s ∈ separativeQuotient P R := separativeClass_mem_quotient hs
      have hsB := hQSubB _ hsQ
      have hspB : ⟨separativeClass P R s, separativeClass P R p⟩ₖ ∈ booleanOrder B M C z :=
        (hOrdQ _ hsQ _ hpQ).mp
          ((h.kpair_mem_separativeQuotientOrder hs hp).mpr (h.separativeLE_of_mem_order hs hp hsp))
      have hsqB : ⟨separativeClass P R s, separativeClass P R q⟩ₖ ∈ booleanOrder B M C z :=
        (hOrdQ _ hsQ _ hqQ).mp
          ((h.kpair_mem_separativeQuotientOrder hs hq).mpr (h.separativeLE_of_mem_order hs hq hsq))
      have hsMeet : ⟨separativeClass P R s, M ‘ ⟨separativeClass P R p, separativeClass P R q⟩ₖ⟩ₖ ∈
          booleanOrder B M C z := hBComp.1.le_meet hpB hqB hsB hspB hsqB
      intro hMeetZero
      rw [hMeetZero] at hsMeet
      exact hDenseQ.2.1
        ((hBComp.1.order_antisymm hsB hBComp.1.zero_mem hsMeet (hBComp.1.zero_le hsB)) ▸ hsQ)
    · intro hMeetNe
      obtain ⟨S, hSQ, hSMeet⟩ := hDenseQ.2.2 _ (hBComp.1.meet_mem hpB hqB) hMeetNe
      have hSB := hQSubB _ hSQ
      have hSpB : ⟨S, separativeClass P R p⟩ₖ ∈ booleanOrder B M C z :=
        hBComp.1.order_trans hSB (hBComp.1.meet_mem hpB hqB) hpB hSMeet
          (hBComp.1.meet_le_left hpB hqB)
      have hSqB : ⟨S, separativeClass P R q⟩ₖ ∈ booleanOrder B M C z :=
        hBComp.1.order_trans hSB (hBComp.1.meet_mem hpB hqB) hqB hSMeet
          (hBComp.1.meet_le_right hpB hqB)
      exact (h.separativeQuotient_compatible_iff hp hq).mp
        ⟨S, hSQ, (hOrdQ _ hSQ _ hpQ).mpr hSpB, (hOrdQ _ hSQ _ hqQ).mpr hSqB⟩

/-! ### Boolean Completions of Arbitrary Partial Orders: Uniqueness up to Isomorphism -/

/-- Order on a Boolean algebra is completely detected by any dense subset `D`. -/
theorem IsDenseBooleanSubset.order_iff
    {B j m c z o D x y : V}
    (hB : IsBooleanAlgebraOn B j m c z o)
    (hD : IsDenseBooleanSubset D B m c z)
    (hx : x ∈ B) (hy : y ∈ B) :
    ⟨x, y⟩ₖ ∈ booleanOrder B m c z ↔
      ∀ d ∈ D, ⟨d, x⟩ₖ ∈ booleanOrder B m c z → ⟨d, y⟩ₖ ∈ booleanOrder B m c z := by
  constructor
  · intro hxy d hd hdx
    exact hB.order_trans (hD.1 d hd) hx hy hdx hxy
  · intro hTest
    by_contra hNot
    have hDiffNe : booleanDifference m c x y ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hx, hy, hZero⟩)
    obtain ⟨d, hdD, hdDiff⟩ := hD.2.2 (booleanDifference m c x y) (hB.difference_mem hx hy) hDiffNe
    have hdB := hD.1 d hdD
    have hdx : ⟨d, x⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.difference_mem hx hy) hx hdDiff (hB.meet_le_left hx (hB.compl_mem hy))
    have hdc : ⟨d, c ‘ y⟩ₖ ∈ booleanOrder B m c z :=
      hB.order_trans hdB (hB.difference_mem hx hy) (hB.compl_mem hy) hdDiff
        (hB.meet_le_right hx (hB.compl_mem hy))
    have hdy : ⟨d, y⟩ₖ ∈ booleanOrder B m c z := hTest d hdD hdx
    exact hD.2.1 ((hB.eq_zero_of_below_complements hdB hy hdy hdc) ▸ hdD)

namespace IsPosetBooleanCompletion
variable {e P R B J M C z o : V}

theorem mem_carrier (hc : IsPosetBooleanCompletion e P R B J M C z o) {p : V} (hp : p ∈ P) :
    e ‘ p ∈ B :=
  (mem_booleanPositive.mp (range_subset_of_mem_function hc.2.1 _ (value_mem_range hc.2.1 hp))).1

theorem ne_zero (hc : IsPosetBooleanCompletion e P R B J M C z o) {p : V} (hp : p ∈ P) :
    e ‘ p ≠ z :=
  (mem_booleanPositive.mp (range_subset_of_mem_function hc.2.1 _ (value_mem_range hc.2.1 hp))).2

theorem mem_function_carrier (hc : IsPosetBooleanCompletion e P R B J M C z o) : e ∈ B ^ P :=
  mem_function_of_mem_function_of_subset hc.2.1 (fun _ ha ↦ (mem_booleanPositive.mp ha).1)

/-- In any Boolean completion of a partial order `(P, R)`, the induced Boolean order on `e ‘ p`
and `e ‘ q` coincides with the separative preorder `SeparativeLE P R p q`. -/
theorem order_iff_separativeLE (hPO : IsPartialOrderOn R P)
    (hc : IsPosetBooleanCompletion e P R B J M C z o) {p q : V} (hp : p ∈ P) (hq : q ∈ P) :
    ⟨e ‘ p, e ‘ q⟩ₖ ∈ booleanOrder B M C z ↔ SeparativeLE P R p q := by
  have hB := hc.1.1
  have hpB := hc.mem_carrier hp
  have hqB := hc.mem_carrier hq
  constructor
  · intro hpqB
    refine ⟨hp, hq, fun r hr hrp ↦ ?_⟩
    have hrB := hc.mem_carrier hr
    have hrqB : ⟨e ‘ r, e ‘ q⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB hpB hqB (hc.2.2.1 r hr p hp hrp) hpqB
    have hMeet : M ‘ ⟨e ‘ r, e ‘ q⟩ₖ = e ‘ r := (hB.order_iff_meet_eq hrB hqB).mp hrqB
    exact (hc.2.2.2.1 r hr q hq).mpr (hMeet.symm ▸ hc.ne_zero hr)
  · intro hSep
    by_contra hNot
    have hDiffNe : booleanDifference M C (e ‘ p) (e ‘ q) ≠ z :=
      fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hpB, hqB, hZero⟩)
    obtain ⟨d, hdRan, hdDiff⟩ := hc.2.2.2.2.2.2 _ (hB.difference_mem hpB hqB) hDiffNe
    obtain ⟨r, hrP, hre⟩ := function_range_preimage hc.2.1 hdRan
    have hrB := hc.mem_carrier hrP
    have hrDiff : ⟨e ‘ r, booleanDifference M C (e ‘ p) (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hre.symm ▸ hdDiff
    have hrpB : ⟨e ‘ r, e ‘ p⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB (hB.difference_mem hpB hqB) hpB hrDiff
        (hB.meet_le_left hpB (hB.compl_mem hqB))
    have hrcqB : ⟨e ‘ r, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hrB (hB.difference_mem hpB hqB) (hB.compl_mem hqB) hrDiff
        (hB.meet_le_right hpB (hB.compl_mem hqB))
    have hrpMeet : M ‘ ⟨e ‘ r, e ‘ p⟩ₖ ≠ z := by
      rw [(hB.order_iff_meet_eq hrB hpB).mp hrpB]
      exact hc.ne_zero hrP
    obtain ⟨r', hr'P, hr'r, hr'p⟩ := (hc.2.2.2.1 r hrP p hp).mpr hrpMeet
    obtain ⟨s, hsP, hsr', hsq⟩ := hSep.2.2 r' hr'P hr'p
    have hsr : ⟨s, r⟩ₖ ∈ R := hPO.2.2.2 s hsP r' hr'P r hrP hsr' hr'r
    have hsB := hc.mem_carrier hsP
    have hscqB : ⟨e ‘ s, C ‘ (e ‘ q)⟩ₖ ∈ booleanOrder B M C z :=
      hB.order_trans hsB hrB (hB.compl_mem hqB) (hc.2.2.1 s hsP r hrP hsr) hrcqB
    have hsqB : ⟨e ‘ s, e ‘ q⟩ₖ ∈ booleanOrder B M C z := hc.2.2.1 s hsP q hq hsq
    exact hc.ne_zero hsP (hB.eq_zero_of_below_complements hsB hqB hsqB hscqB)

/-- The downward cut in `P` whose `e`-images lie below `b` with respect to an order relation `O`. -/
noncomputable def posetCutBelow (e P O b : V) : V :=
  {p ∈ P ; ⟨e ‘ p, b⟩ₖ ∈ O}

@[simp] theorem mem_posetCutBelow {e P O b p : V} :
    p ∈ posetCutBelow e P O b ↔ p ∈ P ∧ ⟨e ‘ p, b⟩ₖ ∈ O := by
  simp [posetCutBelow]

private def posetCutUpperBound (B₂ e₁ e₂ P O₁ O₂ b d : V) : Prop :=
  d ∈ B₂ ∧ ∀ p ∈ P, ∀ a : V, ⟨e₁ ‘ p, b⟩ₖ ∈ O₁ → ⟨p, a⟩ₖ ∈ e₂ → ⟨a, d⟩ₖ ∈ O₂

private instance posetCutUpperBound.definable (B₂ e₁ e₂ P O₁ O₂ : V) :
    ℒₛₑₜ-relation[V] (posetCutUpperBound B₂ e₁ e₂ P O₁ O₂) := by
  unfold posetCutUpperBound
  definability

private def posetCutJoin (B₂ e₁ e₂ P O₁ O₂ b c : V) : Prop :=
  posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ b c ∧
    ∀ d : V, posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ b d → ⟨c, d⟩ₖ ∈ O₂

private instance posetCutJoin.definable (B₂ e₁ e₂ P O₁ O₂ : V) :
    ℒₛₑₜ-relation[V] (posetCutJoin B₂ e₁ e₂ P O₁ O₂) := by
  unfold posetCutJoin
  definability

private theorem isBooleanJoin_image_posetCutBelow_definable
    (B₂ M₂ C₂ z₂ e₁ e₂ P O₁ O₂ : V) (hO₂ : O₂ = booleanOrder B₂ M₂ C₂ z₂) :
    ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (posetCutBelow e₁ P O₁ (kpair.π₁ w))) (kpair.π₂ w)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun w : V ↦
      posetCutJoin B₂ e₁ e₂ P O₁ O₂ (kpair.π₁ w) (kpair.π₂ w)) := by definability
  apply hd.of_iff
  intro v
  have hUB (d : V) :
      BooleanUpperBound B₂ M₂ C₂ z₂ (e₂ “ (posetCutBelow e₁ P O₁ (kpair.π₁ v))) d ↔
      posetCutUpperBound B₂ e₁ e₂ P O₁ O₂ (kpair.π₁ v) d := by
    simp only [BooleanUpperBound, posetCutUpperBound, ← hO₂]
    apply and_congr_right
    intro _
    constructor
    · intro h p hp a hO₁ hpa
      exact h a (mem_image_iff.mpr ⟨p, mem_posetCutBelow.mpr ⟨hp, hO₁⟩, hpa⟩)
    · intro h a ha
      obtain ⟨p, hpCut, hpa⟩ := mem_image_iff.mp ha
      obtain ⟨hp, hO₁⟩ := mem_posetCutBelow.mp hpCut
      exact h p hp a hO₁ hpa
  simp only [IsBooleanJoin, posetCutJoin, hUB, ← hO₂]

/-- Every element `b ∈ B` is the Boolean join of `{e ‘ p | p ∈ P ∧ e ‘ p ≤_B b}`. -/
theorem join_below (hc : IsPosetBooleanCompletion e P R B J M C z o) {b : V} (hb : b ∈ B) :
    IsBooleanJoin B M C z (e “ (posetCutBelow e P (booleanOrder B M C z) b)) b := by
  have hB := hc.1.1
  have heB := hc.mem_function_carrier
  refine ⟨⟨hb, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hpx⟩ := mem_image_iff.mp hx
    have hVal : e ‘ p = x := value_eq_of_kpair_mem heB hpx
    exact hVal ▸ (mem_posetCutBelow.mp hp).2
  · intro d hd
    apply (hc.2.2.2.2.order_iff hB hb hd.1).mpr
    intro x hxRan hxb
    obtain ⟨p, hpP, hpx⟩ := function_range_preimage heB hxRan
    have hMemImg : x ∈ e “ (posetCutBelow e P (booleanOrder B M C z) b) := by
      obtain ⟨y, _, hpy⟩ := exists_of_mem_function heB p hpP
      have hyx : y = x := (value_eq_of_kpair_mem heB hpy).symm.trans hpx
      exact mem_image_iff.mpr ⟨p, mem_posetCutBelow.mpr ⟨hpP, hpx.symm ▸ hxb⟩, hyx ▸ hpy⟩
    exact hd.2 x hMemImg

/-- **Uniqueness of Boolean completions of a partial order**: any two complete Boolean algebras
`(B₁, e₁)` and `(B₂, e₂)` completing `(P, R)` admit a unique Boolean isomorphism `Φ : B₁ ≃ B₂`
commuting with `e₁` and `e₂` (`∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p`). -/
theorem existsUnique_isomorphism
    {e₁ e₂ B₁ J₁ M₁ C₁ z₁ o₁ B₂ J₂ M₂ C₂ z₂ o₂ : V}
    (hPO : IsPartialOrderOn R P)
    (h₁ : IsPosetBooleanCompletion e₁ P R B₁ J₁ M₁ C₁ z₁ o₁)
    (h₂ : IsPosetBooleanCompletion e₂ P R B₂ J₂ M₂ C₂ z₂ o₂) :
    ∃! Φ : V,
      IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ ∧
      ∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p := by
  have hB₁ := h₁.1.1
  have hB₂ := h₂.1.1
  have he₁B := h₁.mem_function_carrier
  have he₂B := h₂.mem_function_carrier
  -- Helper: order and compatibility coincide on `P` between `B₁` and `B₂`.
  have hOrd12 (p q : V) (hp : p ∈ P) (hq : q ∈ P) :
      ⟨e₁ ‘ p, e₁ ‘ q⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔
      ⟨e₂ ‘ p, e₂ ‘ q⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
    (h₁.order_iff_separativeLE hPO hp hq).trans (h₂.order_iff_separativeLE hPO hp hq).symm
  have hDisj12 (p q : V) (hp : p ∈ P) (hq : q ∈ P) :
      M₁ ‘ ⟨e₁ ‘ p, e₁ ‘ q⟩ₖ = z₁ ↔ M₂ ‘ ⟨e₂ ‘ p, e₂ ‘ q⟩ₖ = z₂ :=
    not_iff_not.mp ((h₁.2.2.2.1 p hp q hq).symm.trans (h₂.2.2.2.1 p hp q hq))
  -- Construct `Φ : B₁ → B₂` via `Φ(b) = ⋁^{B₂} {e₂ ‘ p | p ∈ P, e₁ ‘ p ≤_{B₁} b}`.
  let cut₁ (b : V) : V := posetCutBelow e₁ P (booleanOrder B₁ M₁ C₁ z₁) b
  have hJoinUnique₂ (H c₁ c₂ : V) (hc₁ : IsBooleanJoin B₂ M₂ C₂ z₂ H c₁)
      (hc₂ : IsBooleanJoin B₂ M₂ C₂ z₂ H c₂) : c₁ = c₂ :=
    hB₂.order_antisymm hc₁.1.1 hc₂.1.1 (hc₁.2 c₂ hc₂.1) (hc₂.2 c₁ hc₁.1)
  have hPhiRelDef : ℒₛₑₜ-predicate[V] (fun w : V ↦
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ (kpair.π₁ w))) (kpair.π₂ w)) :=
    isBooleanJoin_image_posetCutBelow_definable
      B₂ M₂ C₂ z₂ e₁ e₂ P (booleanOrder B₁ M₁ C₁ z₁) (booleanOrder B₂ M₂ C₂ z₂) rfl
  let Φ : V := sep (B₁ ×ˢ B₂)
    (fun w ↦ IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ (kpair.π₁ w))) (kpair.π₂ w)) hPhiRelDef
  have hKpairΦ (b c : V) : ⟨b, c⟩ₖ ∈ Φ ↔
      b ∈ B₁ ∧ c ∈ B₂ ∧ IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) c := by
    simp only [Φ, mem_sep_iff, kpair_mem_iff, kpair.π₁_kpair, kpair.π₂_kpair, and_assoc]
  have hΦFun : Φ ∈ B₂ ^ B₁ := by
    apply mem_function.intro sep_subset
    intro b hb
    have hImgSub : e₂ “ (cut₁ b) ⊆ B₂ := image_subset_of_mem_function he₂B
    obtain ⟨c, hcJoin⟩ := (h₂.1.2 (e₂ “ (cut₁ b)) hImgSub).1
    refine ExistsUnique.intro c ((hKpairΦ b c).mpr ⟨hb, hcJoin.1.1, hcJoin⟩) ?_
    intro c' hc'
    exact hJoinUnique₂ (e₂ “ (cut₁ b)) c' c ((hKpairΦ b c').mp hc').2.2 hcJoin
  have hΦJoin (b : V) (hb : b ∈ B₁) :
      IsBooleanJoin B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) (Φ ‘ b) := by
    obtain ⟨c, _, hbc⟩ := exists_of_mem_function hΦFun b hb
    have hEq : Φ ‘ b = c := value_eq_of_kpair_mem hΦFun hbc
    exact hEq.symm ▸ ((hKpairΦ b c).mp hbc).2.2
  have hΦMem (b : V) (hb : b ∈ B₁) : Φ ‘ b ∈ B₂ := (hΦJoin b hb).1.1
  -- Key characterization: `e₂ ‘ q ≤_{B₂} Φ ‘ b ↔ e₁ ‘ q ≤_{B₁} b`.
  have hKey (b : V) (hb : b ∈ B₁) (q : V) (hq : q ∈ P) :
      ⟨e₂ ‘ q, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ ↔
      ⟨e₁ ‘ q, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ := by
    constructor
    · intro hqΦ
      by_contra hNot
      have hqB₁ := h₁.mem_carrier hq
      have hDiffNe : booleanDifference M₁ C₁ (e₁ ‘ q) b ≠ z₁ :=
        fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hqB₁, hb, hZero⟩)
      obtain ⟨d, hdRan, hdDiff⟩ := h₁.2.2.2.2.2.2 _ (hB₁.difference_mem hqB₁ hb) hDiffNe
      obtain ⟨r, hrP, hre⟩ := function_range_preimage he₁B hdRan
      have hrB₁ := h₁.mem_carrier hrP
      have hrB₂ := h₂.mem_carrier hrP
      have hrDiff : ⟨e₁ ‘ r, booleanDifference M₁ C₁ (e₁ ‘ q) b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hre.symm ▸ hdDiff
      have hrq₁ : ⟨e₁ ‘ r, e₁ ‘ q⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hB₁.order_trans hrB₁ (hB₁.difference_mem hqB₁ hb) hqB₁ hrDiff
          (hB₁.meet_le_left hqB₁ (hB₁.compl_mem hb))
      have hrcb₁ : ⟨e₁ ‘ r, C₁ ‘ b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
        hB₁.order_trans hrB₁ (hB₁.difference_mem hqB₁ hb) (hB₁.compl_mem hb) hrDiff
          (hB₁.meet_le_right hqB₁ (hB₁.compl_mem hb))
      have hrΦ : ⟨e₂ ‘ r, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
        hB₂.order_trans hrB₂ (h₂.mem_carrier hq) (hΦMem b hb)
          ((hOrd12 r q hrP hq).mp hrq₁) hqΦ
      have hUB : BooleanUpperBound B₂ M₂ C₂ z₂ (e₂ “ (cut₁ b)) (C₂ ‘ (e₂ ‘ r)) := by
        refine ⟨hB₂.compl_mem hrB₂, ?_⟩
        intro y hy
        obtain ⟨p, hpCut, hpy⟩ := mem_image_iff.mp hy
        obtain ⟨hpP, hpb₁⟩ := mem_posetCutBelow.mp hpCut
        have hVal : e₂ ‘ p = y := value_eq_of_kpair_mem he₂B hpy
        have hpB₁ := h₁.mem_carrier hpP
        have hpB₂ := h₂.mem_carrier hpP
        have hMeet₁ : M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ = z₁ := by
          have hm := hB₁.meet_mem hrB₁ hpB₁
          have hm_b : ⟨M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
            hB₁.order_trans hm hpB₁ hb (hB₁.meet_le_right hrB₁ hpB₁) hpb₁
          have hm_cb : ⟨M₁ ‘ ⟨e₁ ‘ r, e₁ ‘ p⟩ₖ, C₁ ‘ b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
            hB₁.order_trans hm hrB₁ (hB₁.compl_mem hb) (hB₁.meet_le_left hrB₁ hpB₁) hrcb₁
          exact hB₁.eq_zero_of_below_complements hm hb hm_b hm_cb
        have hMeet₂ : M₂ ‘ ⟨e₂ ‘ p, e₂ ‘ r⟩ₖ = z₂ := by
          rw [hB₂.meet_comm hpB₂ hrB₂]
          exact (hDisj12 r p hrP hpP).mp hMeet₁
        rw [← hVal]
        refine mem_booleanOrder.mpr ⟨hpB₂, hB₂.compl_mem hrB₂, ?_⟩
        unfold booleanDifference
        rw [hB₂.compl_involutive hrB₂]
        exact hMeet₂
      have hΦle : ⟨Φ ‘ b, C₂ ‘ (e₂ ‘ r)⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := (hΦJoin b hb).2 _ hUB
      have hrleC : ⟨e₂ ‘ r, C₂ ‘ (e₂ ‘ r)⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
        hB₂.order_trans hrB₂ (hΦMem b hb) (hB₂.compl_mem hrB₂) hrΦ hΦle
      exact h₂.ne_zero hrP
        (hB₂.eq_zero_of_below_complements hrB₂ hrB₂ (hB₂.order_refl hrB₂) hrleC)
    · intro hqb
      obtain ⟨y, _, hqy⟩ := exists_of_mem_function he₂B q hq
      have hVal : e₂ ‘ q = y := value_eq_of_kpair_mem he₂B hqy
      have hyImg : e₂ ‘ q ∈ e₂ “ (cut₁ b) :=
        mem_image_iff.mpr ⟨q, mem_posetCutBelow.mpr ⟨hq, hqb⟩, hVal.symm ▸ hqy⟩
      exact (hΦJoin b hb).1.2 _ hyImg
  -- Order isomorphism property of `Φ`.
  have hΦOrder (a : V) (ha : a ∈ B₁) (b : V) (hb : b ∈ B₁) :
      ⟨a, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔ ⟨Φ ‘ a, Φ ‘ b⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := by
    rw [h₁.2.2.2.2.order_iff hB₁ ha hb, h₂.2.2.2.2.order_iff hB₂ (hΦMem a ha) (hΦMem b hb)]
    constructor
    · intro hAll d hdRan hdΦa
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦa ⊢
      exact (hKey b hb q hqP).mpr (hAll (e₁ ‘ q) (value_mem_range he₁B hqP)
        ((hKey a ha q hqP).mp hdΦa))
    · intro hAll d hdRan hda
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₁B hdRan
      rw [← hqe] at hda ⊢
      exact (hKey b hb q hqP).mp (hAll (e₂ ‘ q) (value_mem_range he₂B hqP)
        ((hKey a ha q hqP).mpr hda))
  have hΦInj : Injective Φ := by
    intro a b y hay hby
    have ha := (mem_of_mem_functions hΦFun hay).1
    have hb := (mem_of_mem_functions hΦFun hby).1
    have hEq : Φ ‘ a = Φ ‘ b :=
      (value_eq_of_kpair_mem hΦFun hay).trans (value_eq_of_kpair_mem hΦFun hby).symm
    apply hB₁.order_antisymm ha hb
    · exact (hΦOrder a ha b hb).mpr (by rw [hEq]; exact hB₂.order_refl (hΦMem b hb))
    · exact (hΦOrder b hb a ha).mpr (by rw [hEq]; exact hB₂.order_refl (hΦMem b hb))
  -- Surjectivity of `Φ` via the symmetric join in `B₁`.
  have hΦRange : range Φ = B₂ := by
    apply subset_antisymm (range_subset_of_mem_function hΦFun)
    intro c hc
    let cut₂c : V := posetCutBelow e₂ P (booleanOrder B₂ M₂ C₂ z₂) c
    obtain ⟨b, hbJoin⟩ := (h₁.1.2 (e₁ “ cut₂c) (image_subset_of_mem_function he₁B)).1
    have hbB₁ : b ∈ B₁ := hbJoin.1.1
    -- Show `e₁ ‘ q ≤_{B₁} b ↔ e₂ ‘ q ≤_{B₂} c` for all `q ∈ P`, just as in `hKey`.
    have hBack (q : V) (hq : q ∈ P) :
        ⟨e₁ ‘ q, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔
        ⟨e₂ ‘ q, c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ := by
      constructor
      · intro hqb
        by_contra hNot
        have hqB₂ := h₂.mem_carrier hq
        have hDiffNe : booleanDifference M₂ C₂ (e₂ ‘ q) c ≠ z₂ :=
          fun hZero ↦ hNot (mem_booleanOrder.mpr ⟨hqB₂, hc, hZero⟩)
        obtain ⟨d, hdRan, hdDiff⟩ := h₂.2.2.2.2.2.2 _ (hB₂.difference_mem hqB₂ hc) hDiffNe
        obtain ⟨r, hrP, hre⟩ := function_range_preimage he₂B hdRan
        have hrB₁ := h₁.mem_carrier hrP
        have hrB₂ := h₂.mem_carrier hrP
        have hrDiff : ⟨e₂ ‘ r, booleanDifference M₂ C₂ (e₂ ‘ q) c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hre.symm ▸ hdDiff
        have hrq₂ : ⟨e₂ ‘ r, e₂ ‘ q⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hB₂.order_trans hrB₂ (hB₂.difference_mem hqB₂ hc) hqB₂ hrDiff
            (hB₂.meet_le_left hqB₂ (hB₂.compl_mem hc))
        have hrcc₂ : ⟨e₂ ‘ r, C₂ ‘ c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
          hB₂.order_trans hrB₂ (hB₂.difference_mem hqB₂ hc) (hB₂.compl_mem hc) hrDiff
            (hB₂.meet_le_right hqB₂ (hB₂.compl_mem hc))
        have hrb₁ : ⟨e₁ ‘ r, b⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
          hB₁.order_trans hrB₁ (h₁.mem_carrier hq) hbB₁ ((hOrd12 r q hrP hq).mpr hrq₂) hqb
        have hUB : BooleanUpperBound B₁ M₁ C₁ z₁ (e₁ “ cut₂c) (C₁ ‘ (e₁ ‘ r)) := by
          refine ⟨hB₁.compl_mem hrB₁, ?_⟩
          intro y hy
          obtain ⟨p, hpCut, hpy⟩ := mem_image_iff.mp hy
          obtain ⟨hpP, hpc₂⟩ := mem_posetCutBelow.mp hpCut
          have hVal : e₁ ‘ p = y := value_eq_of_kpair_mem he₁B hpy
          have hpB₁ := h₁.mem_carrier hpP
          have hpB₂ := h₂.mem_carrier hpP
          have hMeet₂ : M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ = z₂ := by
            have hm := hB₂.meet_mem hrB₂ hpB₂
            have hm_c : ⟨M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ, c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
              hB₂.order_trans hm hpB₂ hc (hB₂.meet_le_right hrB₂ hpB₂) hpc₂
            have hm_cc : ⟨M₂ ‘ ⟨e₂ ‘ r, e₂ ‘ p⟩ₖ, C₂ ‘ c⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
              hB₂.order_trans hm hrB₂ (hB₂.compl_mem hc) (hB₂.meet_le_left hrB₂ hpB₂) hrcc₂
            exact hB₂.eq_zero_of_below_complements hm hc hm_c hm_cc
          have hMeet₁ : M₁ ‘ ⟨e₁ ‘ p, e₁ ‘ r⟩ₖ = z₁ := by
            rw [hB₁.meet_comm hpB₁ hrB₁]
            exact (hDisj12 r p hrP hpP).mpr hMeet₂
          rw [← hVal]
          refine mem_booleanOrder.mpr ⟨hpB₁, hB₁.compl_mem hrB₁, ?_⟩
          unfold booleanDifference
          rw [hB₁.compl_involutive hrB₁]
          exact hMeet₁
        have hble : ⟨b, C₁ ‘ (e₁ ‘ r)⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ := hbJoin.2 _ hUB
        have hrleC : ⟨e₁ ‘ r, C₁ ‘ (e₁ ‘ r)⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ :=
          hB₁.order_trans hrB₁ hbB₁ (hB₁.compl_mem hrB₁) hrb₁ hble
        exact h₁.ne_zero hrP
          (hB₁.eq_zero_of_below_complements hrB₁ hrB₁ (hB₁.order_refl hrB₁) hrleC)
      · intro hqc
        obtain ⟨y, _, hqy⟩ := exists_of_mem_function he₁B q hq
        have hVal : e₁ ‘ q = y := value_eq_of_kpair_mem he₁B hqy
        have hyImg : e₁ ‘ q ∈ e₁ “ cut₂c :=
          mem_image_iff.mpr ⟨q, mem_posetCutBelow.mpr ⟨hq, hqc⟩, hVal.symm ▸ hqy⟩
        exact hbJoin.1.2 _ hyImg
    have hΦbEq : Φ ‘ b = c := by
      apply hB₂.order_antisymm (hΦMem b hbB₁) hc
      · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem b hbB₁) hc).mpr
        intro d hdRan hdΦ
        obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
        rw [← hqe] at hdΦ ⊢
        exact (hBack q hqP).mp ((hKey b hbB₁ q hqP).mp hdΦ)
      · apply (h₂.2.2.2.2.order_iff hB₂ hc (hΦMem b hbB₁)).mpr
        intro d hdRan hdc
        obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
        rw [← hqe] at hdc ⊢
        exact (hKey b hbB₁ q hqP).mpr ((hBack q hqP).mpr hdc)
    rw [← hΦbEq]
    exact value_mem_range hΦFun hbB₁
  have hΦOrderIso : IsOrderIso (booleanOrder B₁ M₁ C₁ z₁) B₁ (booleanOrder B₂ M₂ C₂ z₂) B₂ Φ :=
    ⟨hΦFun, hΦInj, hΦRange, hΦOrder⟩
  have hΦIso : IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ :=
    hΦOrderIso.isBooleanIsomorphism hB₁ hB₂
  have hΦComm : ∀ p ∈ P, Φ ‘ (e₁ ‘ p) = e₂ ‘ p := by
    intro p hp
    have hpB₁ := h₁.mem_carrier hp
    have hpB₂ := h₂.mem_carrier hp
    apply hB₂.order_antisymm (hΦMem _ hpB₁) hpB₂
    · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem _ hpB₁) hpB₂).mpr
      intro d hdRan hdΦ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦ ⊢
      exact (hOrd12 q p hqP hp).mp ((hKey (e₁ ‘ p) hpB₁ q hqP).mp hdΦ)
    · apply (h₂.2.2.2.2.order_iff hB₂ hpB₂ (hΦMem _ hpB₁)).mpr
      intro d hdRan hdp
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdp ⊢
      exact (hKey (e₁ ‘ p) hpB₁ q hqP).mpr ((hOrd12 q p hqP hp).mpr hdp)
  refine ExistsUnique.intro Φ ⟨hΦIso, hΦComm⟩ ?_
  -- Uniqueness: any Boolean isomorphism `Θ` with `Θ ‘ (e₁ ‘ p) = e₂ ‘ p` must agree with `Φ`.
  rintro Θ ⟨hΘIso, hΘComm⟩
  apply function_ext hΘIso.1.1.1 hΦFun
  intro b hb c _
  have hΘOrder : ∀ a ∈ B₁, ∀ b' ∈ B₁,
      ⟨a, b'⟩ₖ ∈ booleanOrder B₁ M₁ C₁ z₁ ↔ ⟨Θ ‘ a, Θ ‘ b'⟩ₖ ∈ booleanOrder B₂ M₂ C₂ z₂ :=
    (hΘIso.isOrderIso hB₁ hB₂).2.2.2
  have hΘMem : Θ ‘ b ∈ B₂ :=
    range_subset_of_mem_function hΘIso.1.1.1 _ (value_mem_range hΘIso.1.1.1 hb)
  have hEqVal : Θ ‘ b = Φ ‘ b := by
    apply hB₂.order_antisymm hΘMem (hΦMem b hb)
    · apply (h₂.2.2.2.2.order_iff hB₂ hΘMem (hΦMem b hb)).mpr
      intro d hdRan hdΘ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΘ ⊢
      rw [← hΘComm q hqP] at hdΘ
      exact (hKey b hb q hqP).mpr ((hΘOrder (e₁ ‘ q) (h₁.mem_carrier hqP) b hb).mpr hdΘ)
    · apply (h₂.2.2.2.2.order_iff hB₂ (hΦMem b hb) hΘMem).mpr
      intro d hdRan hdΦ
      obtain ⟨q, hqP, hqe⟩ := function_range_preimage he₂B hdRan
      rw [← hqe] at hdΦ ⊢
      rw [← hΘComm q hqP]
      exact (hΘOrder (e₁ ‘ q) (h₁.mem_carrier hqP) b hb).mp ((hKey b hb q hqP).mp hdΦ)
  intro hbc
  have hcb : c = Φ ‘ b := (value_eq_of_kpair_mem hΘIso.1.1.1 hbc).symm.trans hEqVal
  obtain ⟨w, _, hbw⟩ := exists_of_mem_function hΦFun b hb
  have hw : w = c := (value_eq_of_kpair_mem hΦFun hbw).symm.trans hcb.symm
  exact hw ▸ hbw

/-- Any two complete Boolean algebras completing the same partial order `(P, R)` are isomorphic. -/
theorem exists_isomorphism
    {e₁ e₂ B₁ J₁ M₁ C₁ z₁ o₁ B₂ J₂ M₂ C₂ z₂ o₂ : V}
    (hPO : IsPartialOrderOn R P)
    (h₁ : IsPosetBooleanCompletion e₁ P R B₁ J₁ M₁ C₁ z₁ o₁)
    (h₂ : IsPosetBooleanCompletion e₂ P R B₂ J₂ M₂ C₂ z₂ o₂) :
    ∃ Φ : V, IsBooleanIsomorphism Φ B₁ B₂ J₁ M₁ C₁ z₁ o₁ J₂ M₂ C₂ z₂ o₂ := by
  obtain ⟨Φ, ⟨hIso, _⟩, _⟩ := existsUnique_isomorphism hPO h₁ h₂
  exact ⟨Φ, hIso⟩

end IsPosetBooleanCompletion

end FFL.FirstOrder.SetTheory
