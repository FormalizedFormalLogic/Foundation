module

public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubst
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSubstSteps
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Tait
public import Foundation.FirstOrder.SetTheory.Provability.TaitAxioms

/-!
# Bounded Syntactic Operations and Closure

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

/-! ### InternalSetClosedBoundRenameBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
private theorem matrix_conj_membershipBounded {k : ℕ}
    (φ : Fin k → Semiformula ℒₛₑₜ ξ n) (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (Matrix.conj φ) := by
  induction k with
  | zero => exact .verum
  | succ k ih => exact .and (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

private theorem matrix_disj_membershipBounded {k : ℕ}
    (φ : Fin k → Semiformula ℒₛₑₜ ξ n) (hφ : ∀ i, IsMembershipBounded (φ i)) :
    IsMembershipBounded (Matrix.disj φ) := by
  induction k with
  | zero => exact .falsum
  | succ k ih => exact .or (hφ 0) (ih (fun i ↦ φ i.succ) (fun i ↦ hφ i.succ))

/-- Exact finite-set literals assembled from formula-named external code
expressions. Repetition is harmless and the empty vector forces the empty
set. No internal graph for an arbitrary external map is introduced. -/
def boundedSetCodeExprFiniteSetGraph {k : ℕ} (a : Fin k → SetCodeExpr)
    (z : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (Matrix.disj fun i ↦ boundedSetCodeExprGraph (a i) #0) ⋏
    Matrix.conj fun i ↦ membershipBex z (boundedSetCodeExprGraph (a i) #0)

theorem boundedSetCodeExprFiniteSetGraph_membershipBounded {k : ℕ}
    (a : Fin k → SetCodeExpr) (z : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedSetCodeExprFiniteSetGraph a z) :=
  .and (.ball z (matrix_disj_membershipBounded _ (fun i ↦
    boundedSetCodeExprGraph_membershipBounded (a i) #0)))
    (matrix_conj_membershipBounded _ (fun i ↦
      .bex z (boundedSetCodeExprGraph_membershipBounded (a i) #0)))

/-- Each finite renaming row is a finite code expression, even though the
set of all rows need not itself have the restricted SetCodeExpr shape. -/
def internalSetClosedBoundRenamingEntryExpr {n m : ℕ} (σ : Fin n → Fin m) (i : Fin n) :
  SetCodeExpr :=
  .pair (.nat i.val) (.pair (.nat 0) (.nat (σ i).val))

/-- A bounded literal check for the unchanged finite renaming graph. -/
def boundedInternalSetClosedBoundRenamingMapGraph {k m : ℕ} (σ : Fin k → Fin m)
    (b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedSetCodeExprFiniteSetGraph (internalSetClosedBoundRenamingEntryExpr σ) b

theorem boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetClosedBoundRenamingMapGraph σ b) :=
  boundedSetCodeExprFiniteSetGraph_membershipBounded _ _

/-- The full sparse-substitution matrix with its eight auxiliaries in
one supplied common container. Arguments y, s, p, k, C. -/
def boundedInternalSetSubstContainerWitness : Semisentence ℒₛₑₜ 5 :=
  membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (membershipBex #8 (membershipBex #9 (membershipBex #10 (membershipBex #11
      (boundedInternalSetSubstWitness.subst ![#8, #9, #10, #11, #7, #6, #5, #4, #3, #2, #1,
        #0]))))))))

theorem boundedInternalSetSubstContainerWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSubstContainerWitness :=
  .bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10 (.bex #11
    (boundedInternalSetSubstWitness_membershipBounded.subst _))))))))

/-- Common-container closed renaming, with argument order y,p,C. The
fourteen bounded auxiliaries name the fixed seed and the eight actual
sparse-substitution witnesses. No old unbounded graph call occurs here. -/
def boundedInternalSetClosedBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7
      (boundedSetCodeExprGraph .empty #4 ⋏
        boundedSetCodeExprGraph (.nat m) #2 ⋏
        boundedInternalSetClosedBoundRenamingMapGraph σ #3 ⋏
        boundedKPairGraph #0 #3 #4 ⋏ boundedKPairGraph #1 #2 #0 ⋏
        boundedKPairGraph #5 #4 #1 ⋏
        boundedInternalSetSubstContainerWitness.subst ![#6, #5, #7, #4, #8]))))))

theorem boundedInternalSetClosedBoundRenameWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded (boundedInternalSetClosedBoundRenameWitness σ) :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedSetCodeExprGraph_membershipBounded _ _)
          (.and (boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded σ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))))

/-- Only the common container is unrestricted. The graph is guarded by
the HF domain certified inside the literal bounded substitution matrix. -/
def internalSetClosedBoundRenameCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedInternalSetClosedBoundRenameWitness σ).subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_matrix_conj {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (Matrix.conj φ) ↔ ∀ i, Semiformula.Eval e ε (φ i) :=
  iff_of_eq (Matrix.conj_hom_prop (Semiformula.Eval e ε) φ)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_matrix_disj {k : ℕ} (φ : Fin k → Semiformula ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (Matrix.disj φ) ↔ ∃ i, Semiformula.Eval e ε (φ i) :=
  iff_of_eq (Matrix.disj_hom_prop (Semiformula.Eval e ε) φ)

theorem eval_boundedSetCodeExprFiniteSetGraph_iff {k : ℕ} (a : Fin k → SetCodeExpr)
    (z : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedSetCodeExprFiniteSetGraph a z) ↔
      z.val e ε = quoteInternalFiniteSet (fun i ↦ (a i).value (V := V)) Finset.univ := by
  have hEval : Semiformula.Eval e ε (boundedSetCodeExprFiniteSetGraph a z) ↔
      (∀ x ∈ z.val e ε, ∃ i, x = (a i).value (V := V)) ∧
        ∀ i, ∃ x ∈ z.val e ε, x = (a i).value (V := V) := by
    simp only [boundedSetCodeExprFiniteSetGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall,
      eval_membershipBex, eval_matrix_conj, eval_matrix_disj, eval_boundedSetCodeExprGraph_iff,
      Semiterm.val_bvar, Matrix.cons_val_zero]
    rfl
  rw [hEval]
  constructor
  · rintro ⟨hRows, hAll⟩
    apply mem_ext_iff.mpr
    intro x
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := hRows x hx
      exact mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · intro hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      obtain ⟨y, hy, hyx⟩ := hAll i
      exact hyx ▸ hy
  · intro hEq
    rw [hEq]
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _hi, he⟩ := mem_quoteInternalFiniteSet.mp hx
      exact ⟨i, he⟩
    · intro i
      exact ⟨(a i).value, mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩, rfl⟩

theorem internalSetClosedBoundRenamingMap_eq_finiteLiteral {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedBoundRenamingMap σ : V) =
      quoteInternalFiniteSet (fun i ↦ (internalSetClosedBoundRenamingEntryExpr σ i).value (V := V))
        Finset.univ := by
  have hb := internalSetClosedBoundRenamingMap_mem_function (V := V) σ
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    obtain ⟨j, hj, t, _ht, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hb x hx)
    obtain ⟨i, rfl⟩ := (mem_natCast_iff_exists_fin n j).mp hj
    have hValue : t = internalSetBvar ((σ i).val : V) :=
      (value_eq_of_kpair_mem hb hx).symm.trans (internalSetClosedBoundRenamingMap_value σ i)
    apply mem_quoteInternalFiniteSet.mpr
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simp [internalSetClosedBoundRenamingEntryExpr, SetCodeExpr.value, internalSetBvar, hValue]
  · intro hx
    obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
    have hi : ((i : ℕ) : V) ∈ (n : V) :=
      (mem_natCast_iff_exists_fin n _).mpr ⟨i, rfl⟩
    obtain ⟨t, _ht, hit⟩ := exists_of_mem_function hb ((i : ℕ) : V) hi
    have hValue : t = internalSetBvar ((σ i).val : V) :=
      (value_eq_of_kpair_mem hb hit).symm.trans (internalSetClosedBoundRenamingMap_value σ i)
    simpa [internalSetClosedBoundRenamingEntryExpr, SetCodeExpr.value, internalSetBvar,
      hValue] using hit

theorem eval_boundedInternalSetClosedBoundRenamingMapGraph_iff {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetClosedBoundRenamingMapGraph σ b) ↔
      b.val e ε = internalSetClosedBoundRenamingMap σ := by
  rw [boundedInternalSetClosedBoundRenamingMapGraph, eval_boundedSetCodeExprFiniteSetGraph_iff,
    ← internalSetClosedBoundRenamingMap_eq_finiteLiteral σ]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetSubstContainerWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedInternalSetSubstContainerWitness ↔
      ∃ h ∈ e 4, ∃ A ∈ e 4, ∃ B ∈ e 4, ∃ U ∈ e 4,
        ∃ c ∈ e 4, ∃ D ∈ e 4, ∃ E ∈ e 4, ∃ g ∈ e 4,
          V ⊧/![e 0, e 1, e 2, e 3, h, A, B, U, c, D, E, g] boundedInternalSetSubstWitness := by
  simp [-Defined.eval_iff, boundedInternalSetSubstContainerWitness]

theorem eval_boundedInternalSetClosedBoundRenameWitness_iff {n m : ℕ}
    (σ : Fin n → Fin m) (y p C : V) :
    V ⊧/![y, p, C] (boundedInternalSetClosedBoundRenameWitness σ) ↔
      ∃ s ∈ C, ∃ z ∈ C, ∃ b ∈ C, ∃ M ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        ∃ h ∈ C, ∃ A ∈ C, ∃ B ∈ C, ∃ U ∈ C, ∃ c ∈ C, ∃ D ∈ C, ∃ E ∈ C, ∃ g ∈ C,
          z = ∅ ∧ M = (m : V) ∧ b = internalSetClosedBoundRenamingMap σ ∧
            u = ⟨b, z⟩ₖ ∧ t = ⟨M, u⟩ₖ ∧ s = ⟨z, t⟩ₖ ∧
              V ⊧/![y, s, p, z, h, A, B, U, c, D, E, g] boundedInternalSetSubstWitness := by
  have hSeed : V ⊧/![y, p, C] (boundedInternalSetClosedBoundRenameWitness σ) ↔
      ∃ s ∈ C, ∃ z ∈ C, ∃ b ∈ C, ∃ M ∈ C, ∃ t ∈ C, ∃ u ∈ C,
        z = ∅ ∧ M = (m : V) ∧ b = internalSetClosedBoundRenamingMap σ ∧
          u = ⟨b, z⟩ₖ ∧ t = ⟨M, u⟩ₖ ∧ s = ⟨z, t⟩ₖ ∧
            V ⊧/![y, s, p, z, C] boundedInternalSetSubstContainerWitness := by
    simp [-Defined.eval_iff, boundedInternalSetClosedBoundRenameWitness,
      eval_boundedSetCodeExprGraph_iff,
      eval_boundedInternalSetClosedBoundRenamingMapGraph_iff, eval_boundedKPairGraph_iff,
      SetCodeExpr.value]
  rw [hSeed]
  constructor
  · rintro ⟨s, hs, z, hz, b, hb, M, hM, t, ht, u, hu, hz0, hM0, hb0, hu0, ht0, hs0, hContainer⟩
    obtain ⟨h, hh, A, hA, B, hB, U, hU, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
      (eval_boundedInternalSetSubstContainerWitness_iff _).mp hContainer
    exact ⟨s, hs, z, hz, b, hb, M, hM, t, ht, u, hu, h, hh, A, hA, B, hB, U, hU, c, hc, D, hD, E,
      hE, g, hg,
      hz0, hM0, hb0, hu0, ht0, hs0, hSubst⟩
  · rintro ⟨s, hs, z, hz, b, hb, M, hM, t, ht, u, hu, h, hh, A, hA, B, hB, U, hU, c, hc, D, hD,
      E, hE, g, hg,
      hz0, hM0, hb0, hu0, ht0, hs0, hSubst⟩
    exact ⟨s, hs, z, hz, b, hb, M, hM, t, ht, u, hu, hz0, hM0, hb0, hu0, ht0, hs0,
      (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
        ⟨h, hh, A, hA, B, hB, U, hU, c, hc, D, hD, E, hE, g, hg, hSubst⟩⟩

theorem boundedInternalSetClosedBoundRenameWitness_mono_support {n m : ℕ}
    (σ : Fin n → Fin m) {y p C D : V} (hCD : C ⊆ D)
    (hAccept : V ⊧/![y, p, C] (boundedInternalSetClosedBoundRenameWitness σ)) :
    V ⊧/![y, p, D] (boundedInternalSetClosedBoundRenameWitness σ) := by
  obtain ⟨s, hs, z, hz, b, hb, M, hM, t, ht, u, hu, h, hh, A, hA, B, hB, U, hU, c, hc, E, hE, F,
    hF, g, hg, hBody⟩ :=
    (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mp hAccept
  exact (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mpr
    ⟨s, hCD _ hs, z, hCD _ hz, b, hCD _ hb, M, hCD _ hM, t, hCD _ ht, u, hCD _ hu,
      h, hCD _ hh, A, hCD _ hA, B, hCD _ hB, U, hCD _ hU, c, hCD _ hc, E, hCD _ hE, F, hCD _ hF,
        g, hCD _ hg, hBody⟩

private noncomputable def closedRenameSeed {n m : ℕ} (σ : Fin n → Fin m) : V :=
  ⟨∅, ⟨(m : V), ⟨(internalSetClosedBoundRenamingMap σ : V), ∅⟩ₖ⟩ₖ⟩ₖ

private theorem closedRenameSeed_hf {n m : ℕ} (σ : Fin n → Fin m) :
    closedRenameSeed (V := V) σ ∈ cumulativeHierarchy (ω : V) := by
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have hN := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) n)
  have hMap : (internalSetClosedBoundRenamingMap σ : V) ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
      (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hN
        (internalSetTerms_mem_cumulativeHierarchy_omega hZero hM))
      (subset_prod_of_mem_function (internalSetClosedBoundRenamingMap_mem_function σ))
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hZero
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hM
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hMap hZero))

theorem boundedInternalSetClosedBoundRenameWitness_sound {n m : ℕ} (σ : Fin n → Fin m)
    {y p C : V} (hAccept : V ⊧/![y, p, C] (boundedInternalSetClosedBoundRenameWitness σ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetClosedBoundRename σ p := by
  obtain ⟨s, _hs, z, _hz, b, _hb, M, _hM, t, _ht, u, _hu, h, _hh, A, _hA, B, _hB, U, _hU,
    c, _hc, D, _hD, E, _hE, g, _hg, hz, hM, hb, hu, ht, hs, hSubst⟩ :=
      (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mp hAccept
  have hResult := boundedInternalSetSubstWitness_sound hSubst
  have hSeed : s = closedRenameSeed (V := V) σ := by
    simp only [closedRenameSeed, hs, ht, hu, hz, hM, hb]
  refine ⟨hResult.2.1, ?_⟩
  simpa only [hSeed, hz, closedRenameSeed, internalSetClosedBoundRename,
    internalSetSubst, internalSetSubstAt, zero_def] using hResult.2.2.2

theorem internalSetClosedBoundRename_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetClosedBoundRename σ p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega (closedRenameSeed_hf σ) hp zero_mem_ω

theorem exists_hf_boundedInternalSetClosedBoundRenameWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetClosedBoundRename σ p, p,
        C] (boundedInternalSetClosedBoundRenameWitness σ) := by
  let b : V := internalSetClosedBoundRenamingMap σ
  let u : V := ⟨b, ∅⟩ₖ
  let t : V := ⟨(m : V), u⟩ₖ
  let s : V := ⟨∅, t⟩ₖ
  have hs : s ∈ cumulativeHierarchy (ω : V) := closedRenameSeed_hf σ
  obtain ⟨h, hh, A, hA, B, hB, U, hU, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hp zero_mem_ω
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have ht : t ∈ cumulativeHierarchy (ω : V) := by
    simpa only [s, kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hu : u ∈ cumulativeHierarchy (ω : V) := by
    simpa only [t, kpair.π₂_kpair] using IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy ht
  have hb : b ∈ cumulativeHierarchy (ω : V) := by
    simpa only [u, kpair.π₁_kpair] using IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hu
  let values : Fin 14 → V := ![s, ∅, b, (m : V), t, u, h, A, B, U, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hs, hZero, hb, hM, ht, hu, hh, hA, hB, hU, hc, hD, hE, hg, fun i ↦ Fin.elim0 i⟩
  let C := quoteInternalFiniteSet values Finset.univ
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 14) : values i ∈ C := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i,
    rfl⟩
  refine ⟨C, hC, (eval_boundedInternalSetClosedBoundRenameWitness_iff σ _ _ _).mpr ?_⟩
  refine ⟨s, hMem 0, ∅, hMem 1, b, hMem 2, (m : V), hMem 3, t, hMem 4, u, hMem 5,
    h, hMem 6, A, hMem 7, B, hMem 8, U, hMem 9, c, hMem 10, D, hMem 11, E, hMem 12, g, hMem 13,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simpa only [internalSetClosedBoundRename, internalSetSubst, internalSetSubstAt, zero_def,
    s, t, u, b] using hSubst

@[simp] theorem eval_internalSetClosedBoundRenameCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedBoundRenameCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetClosedBoundRename σ (e 1) := by
  have hEval : V ⊧/e (internalSetClosedBoundRenameCertificateGraph σ) ↔
      ∃ C, V ⊧/![e 0, e 1, C] (boundedInternalSetClosedBoundRenameWitness σ) := by
    simp [internalSetClosedBoundRenameCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨C, hAccept⟩
    exact boundedInternalSetClosedBoundRenameWitness_sound σ hAccept
  · rintro ⟨hp, hy⟩
    obtain ⟨C, _hC, hAccept⟩ := exists_hf_boundedInternalSetClosedBoundRenameWitness σ hp
    exact ⟨C, hy.symm ▸ hAccept⟩

instance internalSetClosedBoundRenameCertificateGraph.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetClosedBoundRename σ p) via internalSetClosedBoundRenameCertificateGraph σ :=
  ⟨eval_internalSetClosedBoundRenameCertificateGraph_iff σ⟩

theorem eval_internalSetClosedBoundRenameCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) {y p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] (internalSetClosedBoundRenameCertificateGraph σ) ↔
      V ⊧/![y, p] (internalSetClosedBoundRename.dfn σ) := by
  simp [hp]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetBoundRenameBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A finite tuple of bound-variable codes is independent of the unused
free-name carrier used to certify its construction. -/
theorem internalSetBoundRenamingMap_eq_closed {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) = internalSetClosedBoundRenamingMap σ := by
  have hb := internalSetBoundRenamingMap_mem_function (V := V) σ
  have hc : (internalSetClosedBoundRenamingMap σ : V) ∈
      internalSetTerms (ω : V) (m : V) ^ (n : V) :=
    mem_function_of_mem_function_of_subset (internalSetClosedBoundRenamingMap_mem_function σ)
      (fun t ht ↦ mem_internalSetTerms.mpr
        ((mem_internalSetTerms.mp ht).mono_free (empty_subset (ω : V))))
  have := IsFunction.of_mem hc
  apply function_ext hb hc
  intro i hi t _ht hRow
  obtain ⟨j, rfl⟩ := (mem_natCast_iff_exists_fin n i).mp hi
  apply (IsFunction.value_eq_iff_kpair_mem (domain_eq_of_mem_function hc |>.symm ▸ hi)).mp
  exact (internalSetClosedBoundRenamingMap_value σ j).trans
    ((internalSetBoundRenamingMap_value σ j).symm.trans (value_eq_of_kpair_mem hb hRow))

/-- All rows are bound variables, so every free-name target carrier works. -/
theorem internalSetBoundRenamingMap_mem_function_context {n m : ℕ}
    (σ : Fin n → Fin m) (K : V) :
    (internalSetBoundRenamingMap σ : V) ∈ internalSetTerms K (m : V) ^ (n : V) := by
  rw [internalSetBoundRenamingMap_eq_closed σ]
  apply mem_function_of_mem_function_of_subset (internalSetClosedBoundRenamingMap_mem_function σ)
  intro t ht
  exact mem_internalSetTerms.mpr ((mem_internalSetTerms.mp ht).mono_free (empty_subset K))

/-- Literal bounded checking reuses the same fixed finite tuple checker. -/
def boundedInternalSetBoundRenamingMapGraph {k m : ℕ} (σ : Fin k → Fin m)
    (b : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedInternalSetClosedBoundRenamingMapGraph σ b

theorem boundedInternalSetBoundRenamingMapGraph_membershipBounded {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetBoundRenamingMapGraph σ b) :=
  boundedInternalSetClosedBoundRenamingMapGraph_membershipBounded σ b

theorem eval_boundedInternalSetBoundRenamingMapGraph_iff {k m : ℕ}
    (σ : Fin k → Fin m) (b : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetBoundRenamingMapGraph σ b) ↔
      b.val e ε = internalSetBoundRenamingMap σ := by
  rw [boundedInternalSetBoundRenamingMapGraph,
    eval_boundedInternalSetClosedBoundRenamingMapGraph_iff,
    internalSetBoundRenamingMap_eq_closed σ]

theorem internalSetBoundRenamingMap_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) :
    (internalSetBoundRenamingMap σ : V) ∈ cumulativeHierarchy (ω : V) := by
  have hZero := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hn := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) n)
  have hm := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  rw [internalSetBoundRenamingMap_eq_closed σ]
  exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy hn
      (internalSetTerms_mem_cumulativeHierarchy_omega hZero hm))
    (subset_prod_of_mem_function (internalSetClosedBoundRenamingMap_mem_function σ))

/-- The finite free-name action has an HF seed and preserves all native
formula structure, including internally nonstandard binders. -/
noncomputable def internalSetFiniteBoundRename {n m : ℕ}
    (σ : Fin n → Fin m) (K p : V) : V :=
  internalSetSubst K (m : V) (internalSetBoundRenamingMap σ) (internalSetFiniteFreeIdentityMap K) p

theorem internalSetFiniteBoundRename_eq {n m : ℕ} (σ : Fin n → Fin m) {K p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    internalSetFiniteBoundRename σ K p = internalSetBoundRename σ p := by
  apply internalSetSubst_eq_of_agree hp (ofNat_mem_ω m) (ofNat_mem_ω m)
    (internalSetBoundRenamingMap_mem_function_context σ K)
      (internalSetBoundRenamingMap_mem_function σ)
    (internalSetFiniteFreeIdentityMap_mem_function (ofNat_mem_ω m) (subset_refl K))
    (internalSetFreeIdentityMap_mem_function_context (ofNat_mem_ω m))
    (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeIdentityMap_agrees hK hi

/-- Arguments y,p,W. The eight outer auxiliaries are K,M,z,b,f,s,v,u.
The parser and finite free map share K; the packed seed has no omega component. -/
def boundedInternalSetBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (membershipBex #6 (membershipBex #7 (membershipBex #8 (membershipBex #9
      ((boundedInternalSetNaturalFreeFormulaWithBoundWitness n).subst ![#7, #9, #10] ⋏
        (boundedNumeralGraph m #6 ⋏ (boundedNumeralGraph 0 #5 ⋏
          (boundedInternalSetBoundRenamingMapGraph σ #4 ⋏
            (boundedInternalSetFiniteFreeMapGraph false #3 #7 #10 ⋏
              (boundedKPairGraph #0 #4 #3 ⋏ (boundedKPairGraph #1 #6 #0 ⋏
                (boundedKPairGraph #2 #7 #1 ⋏
                  boundedInternalSetSubstContainerWitness.subst ![#8, #2, #9, #5,
                    #10])))))))))))))))

theorem boundedInternalSetBoundRenameWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded (boundedInternalSetBoundRenameWitness σ) :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and ((boundedInternalSetNaturalFreeFormulaWithBoundWitness_membershipBounded n).subst _)
      (.and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and (boundedInternalSetBoundRenamingMapGraph_membershipBounded σ _)
            (.and (boundedInternalSetFiniteFreeMapGraph_membershipBounded _ _ _ _)
              (.and (boundedKPairGraph_membershipBounded _ _ _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (boundedInternalSetSubstContainerWitness_membershipBounded.subst
                      _))))))))))))))))

def internalSetBoundRenameCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedInternalSetBoundRenameWitness σ).subst ![#1, #2, #0]

theorem eval_boundedInternalSetBoundRenameWitness_iff {n m : ℕ} (σ : Fin n → Fin m)
    (y p W : V) :
    V ⊧/![y, p, W] (boundedInternalSetBoundRenameWitness σ) ↔
      ∃ K ∈ W, ∃ M ∈ W, ∃ z ∈ W, ∃ b ∈ W, ∃ f ∈ W, ∃ s ∈ W, ∃ v ∈ W, ∃ u ∈ W,
        (V ⊧/![K, p, W] (boundedInternalSetNaturalFreeFormulaWithBoundWitness n)) ∧
          M = (m : V) ∧ z = ∅ ∧ b = internalSetBoundRenamingMap σ ∧
            (Semiformula.Eval ![f, K,
              W] Empty.elim (boundedInternalSetFiniteFreeMapGraph false #0 #1 #2)) ∧
              u = ⟨b, f⟩ₖ ∧ v = ⟨M, u⟩ₖ ∧ s = ⟨K, v⟩ₖ ∧
                V ⊧/![y, s, p, z, W] boundedInternalSetSubstContainerWitness := by
  simp [-Defined.eval_iff, boundedInternalSetBoundRenameWitness,
    eval_boundedNumeralGraph_iff, eval_boundedInternalSetBoundRenamingMapGraph_iff,
    eval_boundedInternalSetFiniteFreeMapGraph_iff, eval_boundedKPairGraph_iff,
    zero_def]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- Shared-container monotonicity for the existing full substitution matrix. -/
theorem boundedInternalSetSubstContainerWitness_mono_support {y s p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, s, p, k, W] boundedInternalSetSubstContainerWitness) :
    V ⊧/![y, s, p, k, D] boundedInternalSetSubstContainerWitness := by
  obtain ⟨h, hh, A, hA, B, hB, U, hU, c, hc, E, hE, F, hF, g, hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, k, W]).mp h
  exact (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, k, D]).mpr
    ⟨h, hWD _ hh, A, hWD _ hA, B, hWD _ hB, U, hWD _ hU, c, hWD _ hc, E, hWD _ hE, F, hWD _ hF,
      g, hWD _ hg, hBody⟩

theorem boundedInternalSetBoundRenameWitness_mono_support {n m : ℕ} (σ : Fin n → Fin m)
    {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, p, W] (boundedInternalSetBoundRenameWitness σ)) :
    V ⊧/![y, p, D] (boundedInternalSetBoundRenameWitness σ) := by
  obtain ⟨K, hK, M, hM, z, hz, b, hb, f, hf, s, hs, v, hv, u, hu,
    hParse, hMEq, hzEq, hbEq, hMap, huEq, hvEq, hsEq, hSubst⟩ :=
      (eval_boundedInternalSetBoundRenameWitness_iff σ y p W).mp h
  exact (eval_boundedInternalSetBoundRenameWitness_iff σ y p D).mpr
    ⟨K, hWD _ hK, M, hWD _ hM, z, hWD _ hz, b, hWD _ hb, f, hWD _ hf, s, hWD _ hs,
      v, hWD _ hv, u, hWD _ hu,
      boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hWD hParse,
      hMEq, hzEq, hbEq, boundedInternalSetFiniteFreeMapGraph_mono_support false hWD hMap,
      huEq, hvEq, hsEq, boundedInternalSetSubstContainerWitness_mono_support hWD hSubst⟩

theorem boundedInternalSetBoundRenameWitness_sound_finite {n m : ℕ} (σ : Fin n → Fin m)
    {y p W : V} (h : V ⊧/![y, p, W] (boundedInternalSetBoundRenameWitness σ)) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (n : V) p ∧ y = internalSetFiniteBoundRename σ K p := by
  obtain ⟨K, _hK, M, _hM, z, _hz, b, _hb, f, _hf, s, _hs, v, _hv, u, _hu,
    hParse, hMEq, hzEq, hbEq, hMap, huEq, hvEq, hsEq, hSubst⟩ :=
      (eval_boundedInternalSetBoundRenameWitness_iff σ y p W).mp h
  obtain ⟨hKNat, hp⟩ := boundedInternalSetNaturalFreeFormulaWithBoundWitness_sound n hParse
  have hfEq : f = internalSetFiniteFreeIdentityMap K :=
    ((eval_boundedInternalSetFiniteFreeMapGraph_iff false #0 #1 #2 ![f, K, W] Empty.elim).mp hMap).1
  obtain ⟨h, _hh, A, _hA, B, _hB, U, _hU, c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, z, W]).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  refine ⟨K, hKNat, hp, ?_⟩
  have hEq := hResult.2.2.2
  dsimp only [Matrix.cons_val] at hEq
  rw [hsEq, hvEq, huEq, hMEq, hbEq, hzEq, hfEq] at hEq
  simpa only [internalSetFiniteBoundRename, internalSetSubst, internalSetSubstAt, zero_def]
    using hEq

theorem boundedInternalSetBoundRenameWitness_sound {n m : ℕ} (σ : Fin n → Fin m)
    {y p W : V} (h : V ⊧/![y, p, W] (boundedInternalSetBoundRenameWitness σ)) :
    IsInternalSetFormula (ω : V) (n : V) p ∧ y = internalSetBoundRename σ p := by
  obtain ⟨K, hK, hp, hy⟩ := boundedInternalSetBoundRenameWitness_sound_finite σ h
  exact ⟨hp.mono_free (IsOrdinal.ω.transitive K hK),
    hy.trans (internalSetFiniteBoundRename_eq σ hK hp)⟩

theorem exists_hf_boundedInternalSetBoundRenameWitness_finite {n m : ℕ} (σ : Fin n → Fin m)
    {K p : V} (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFiniteBoundRename σ K p, p, W] (boundedInternalSetBoundRenameWitness σ) := by
  let M : V := (m : V)
  let z : V := ∅
  let b : V := internalSetBoundRenamingMap σ
  let f : V := internalSetFiniteFreeIdentityMap K
  let u : V := ⟨b, f⟩ₖ
  let v : V := ⟨M, u⟩ₖ
  let s : V := ⟨K, v⟩ₖ
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  have hM := mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω (V := V) m)
  have hz := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy (V := V)
  have hb := internalSetBoundRenamingMap_mem_cumulativeHierarchy_omega (V := V) σ
  have hf := internalSetFiniteFreeIdentityMap_mem_cumulativeHierarchy_omega hK
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hM hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hKHF hv
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨CP, hCP, hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWithBoundWitness n hK hp
  obtain ⟨CF, hCF, hMap⟩ := exists_hf_boundedInternalSetFiniteFreeMapGraph false hK
  obtain ⟨h, hh, A, hA, B, hB, U, hU, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 16 → V := ![K, M, z, b, f, s, v, u, h, A, B, U, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hKHF, hM, hz, hb, hf, hs, hv, hu, hh, hA, hB, hU, hc, hD, hE, hg, fun i ↦ Fin.elim0 i⟩
  let Q := quoteInternalFiniteSet values Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let W := Q ∪ (CP ∪ CF)
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hCP hCF)
  have hMem (i : Fin 16) : values i ∈ W :=
    mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  have hCPW : CP ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inl hx)))
  have hCFW : CF ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr (mem_union_iff.mpr (.inr hx)))
  refine ⟨W, hW,
    (eval_boundedInternalSetBoundRenameWitness_iff σ
      (internalSetFiniteBoundRename σ K p) p W).mpr ?_⟩
  refine ⟨K, hMem 0, M, hMem 1, z, hMem 2, b, hMem 3, f, hMem 4, s, hMem 5, v, hMem 6, u, hMem 7,
    boundedInternalSetNaturalFreeFormulaWithBoundWitness_mono_support n hCPW hParse,
    rfl, rfl, rfl, boundedInternalSetFiniteFreeMapGraph_mono_support false hCFW hMap, rfl, rfl,
      rfl, ?_⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff ![internalSetFiniteBoundRename σ K p,
    s, p, z, W]).mpr
  refine ⟨h, hMem 8, A, hMem 9, B, hMem 10, U, hMem 11, c, hMem 12, D, hMem 13, E, hMem 14, g,
    hMem 15, ?_⟩
  have hz0 : z = (0 : V) := zero_def.symm
  rw [hz0]
  exact hSubst

theorem exists_hf_boundedInternalSetBoundRenameWitness {n m : ℕ} (σ : Fin n → Fin m)
    {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBoundRename σ p, p, W] (boundedInternalSetBoundRenameWitness σ) := by
  obtain ⟨K, hK, hpK⟩ := hp.exists_finite_free_bound
  obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetBoundRenameWitness_finite σ hK hpK
  exact ⟨W, hW, internalSetFiniteBoundRename_eq σ hK hpK ▸ hAccept⟩

@[simp] theorem eval_internalSetBoundRenameCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetBoundRenameCertificateGraph σ) ↔
      IsInternalSetFormula (ω : V) (n : V) (e 1) ∧ e 0 = internalSetBoundRename σ (e 1) := by
  have hRaw : V ⊧/e (internalSetBoundRenameCertificateGraph σ) ↔
      ∃ W, V ⊧/![e 0, e 1, W] (boundedInternalSetBoundRenameWitness σ) := by
    simp [-Defined.eval_iff, internalSetBoundRenameCertificateGraph]
  rw [hRaw]
  constructor
  · rintro ⟨_W, h⟩
    exact boundedInternalSetBoundRenameWitness_sound σ h
  · rintro ⟨hp, hy⟩
    obtain ⟨W, _hW, h⟩ := exists_hf_boundedInternalSetBoundRenameWitness σ hp
    exact ⟨W, hy.symm ▸ h⟩

instance internalSetBoundRenameCertificateGraph.defined {n m : ℕ} (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (n : V) p ∧
      y = internalSetBoundRename σ p) via internalSetBoundRenameCertificateGraph σ :=
  ⟨eval_internalSetBoundRenameCertificateGraph_iff σ⟩

theorem eval_internalSetBoundRenameCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) {y p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    V ⊧/![y, p] (internalSetBoundRenameCertificateGraph σ) ↔
      V ⊧/![y, p] (internalSetBoundRename.dfn σ) := by simp [hp]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetClosedGraphCallBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A fixed external number of universal constructors, with every
intermediate payload bounded intrinsically by its output pair. The raw
input remains arbitrary native syntax; this is not native omega iteration. -/
def boundedInternalSetAllIterGraph : (r : ℕ) → {n : ℕ} →
    Semiterm ℒₛₑₜ ξ n → Semiterm ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ ξ n
  | 0, _, y, p => Semiformula.rel Language.Set.Rel.eq ![y, p]
  | r + 1, _, y, p => boundedTaggedPayloadGraph 6 y
      (boundedInternalSetAllIterGraph r #0 (Rew.bShift p))

theorem boundedInternalSetAllIterGraph_membershipBounded (r : ℕ)
    (y p : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInternalSetAllIterGraph r y p) := by
  induction r generalizing n with
  | zero => exact .rel _ _
  | succ r ih =>
    exact boundedTaggedPayloadGraph_membershipBounded 6 y (ih _ _)

/-- The fixed external guard is negated externally and quoted literally.
No new boundedness assertion is made for the old native negation graph. -/
def internalSetClosedGraphNegGuardExpr {n m : ℕ} (σ : Fin n → Fin m) : SetCodeExpr :=
  setFormulaCodeExpr (∼internalSetClosedGraphGuard σ)

/-- Exact plain-variable graph application, with all renaming auxiliaries
and the three local intermediate codes bounded by one common container.
The renaming certificate supplies the raw-input HF guard. -/
def boundedInternalSetClosedGraphCallWitness {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    ((boundedInternalSetClosedBoundRenameWitness (fun i : Fin n ↦ i.addCast m)).subst ![#2, #4,
      #5] ⋏
      boundedSetCodeExprGraph (internalSetClosedGraphNegGuardExpr σ) #1 ⋏
        boundedInternalSetOrGraph #0 #1 #2 ⋏ boundedInternalSetAllIterGraph n #3 #0)))

theorem boundedInternalSetClosedGraphCallWitness_membershipBounded {n m : ℕ}
    (σ : Fin n → Fin m) : IsMembershipBounded ((boundedInternalSetClosedGraphCallWitness σ)) :=
  .bex #2 (.bex #3 (.bex #4
    (.and ((boundedInternalSetClosedBoundRenameWitness_membershipBounded _).subst _)
      (.and (boundedSetCodeExprGraph_membershipBounded _ _)
        (.and (boundedInternalSetOrGraph_membershipBounded _ _ _)
          (boundedInternalSetAllIterGraph_membershipBounded _ _ _))))))

/-- Applying the closed bounded template to arbitrary native terms does
not introduce graph-call quantifiers or restrict the free-variable type. -/
def boundedInternalSetClosedGraphCallGraph {n m k : ℕ} (σ : Fin n → Fin m)
    (y p C : Semiterm ℒₛₑₜ ξ k) : Semiformula ℒₛₑₜ ξ k :=
  Rew.bind ![y, p, C] Empty.elim ▹ (boundedInternalSetClosedGraphCallWitness σ)

theorem boundedInternalSetClosedGraphCallGraph_membershipBounded {n m k : ℕ}
    (σ : Fin n → Fin m) (y p C : Semiterm ℒₛₑₜ ξ k) :
    IsMembershipBounded (boundedInternalSetClosedGraphCallGraph σ y p C) :=
  (boundedInternalSetClosedGraphCallWitness_membershipBounded σ).apply _

/-- The common container is an unrestricted existential. Only its
matrix is claimed membership-bounded; the native input is HF-guarded. -/
def internalSetClosedGraphCallCertificateGraph {n m : ℕ} (σ : Fin n → Fin m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ ((boundedInternalSetClosedGraphCallWitness σ)).subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetAllIterGraph_iff (r : ℕ)
    (y p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetAllIterGraph r y p) ↔
      y.val e ε = internalSetAllClosure (p.val e ε) (r : V) := by
  induction r generalizing n with
  | zero =>
    simp [boundedInternalSetAllIterGraph]
    rfl
  | succ r ih =>
    rw [boundedInternalSetAllIterGraph, eval_boundedTaggedPayloadGraph_iff]
    simp [ih, num_succ_def, internalSetAllClosure_succ _ (ofNat_mem_ω r), internalSetAll]

theorem internalSetClosedGraphNegGuardExpr_value {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedGraphNegGuardExpr σ).value (V := V) =
      internalSetNeg (SetSyntaxQuotation.quoteSetSemisentence (internalSetClosedGraphGuard σ)) := by
  rw [internalSetClosedGraphNegGuardExpr, value_setFormulaCodeExpr]
  exact (internalSetNeg_quoteFormula Empty.elim (internalSetClosedGraphGuard σ)).symm

theorem internalSetAllClosure_nat_mem_cumulativeHierarchy_omega (r : ℕ) {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetAllClosure p (r : V) ∈ cumulativeHierarchy (ω : V) := by
  induction r with
  | zero =>
    change internalSetAllClosure p (0 : V) ∈ cumulativeHierarchy (ω : V)
    simpa only [internalSetAllClosure_zero] using hp
  | succ r ih =>
    rw [num_succ_def, internalSetAllClosure_succ _ (ofNat_mem_ω r)]
    exact internalSetAll_mem_cumulativeHierarchy_omega ih

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetClosedGraphCallGraph_iff {n m k : ℕ}
    (σ : Fin n → Fin m) (y p C : Semiterm ℒₛₑₜ ξ k) (e : Fin k → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetClosedGraphCallGraph σ y p C) ↔
      V ⊧/![y.val e ε, p.val e ε, C.val e ε]
        (boundedInternalSetClosedGraphCallWitness σ) := by
  have hVec : Semiterm.val e ε ∘ ⇑(Rew.bind ![y, p, C] Empty.elim) ∘ Semiterm.bvar =
      ![y.val e ε, p.val e ε, C.val e ε] := by
    funext i; fin_cases i <;> rfl
  simp [boundedInternalSetClosedGraphCallGraph, Semiformula.eval_rew, Empty.eq_elim,
    Semiformula.Evalb, hVec]

theorem eval_boundedInternalSetClosedGraphCallWitness_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetClosedGraphCallWitness σ) ↔
      ∃ q ∈ e 2, ∃ a ∈ e 2, ∃ b ∈ e 2,
        (V ⊧/![q, e 1, e 2] (boundedInternalSetClosedBoundRenameWitness
          (fun i : Fin n ↦ i.addCast m))) ∧
          a = (internalSetClosedGraphNegGuardExpr σ).value ∧
            b = internalSetOr a q ∧ e 0 = internalSetAllClosure b (n : V) := by
  simp [-Defined.eval_iff, boundedInternalSetClosedGraphCallWitness,
    eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetOrGraph_iff, eval_boundedInternalSetAllIterGraph_iff]

theorem boundedInternalSetClosedGraphCallWitness_mono_support {n m : ℕ}
    {σ : Fin n → Fin m} {y p C D : V} (hCD : C ⊆ D)
    (hAccept : V ⊧/![y, p, C] (boundedInternalSetClosedGraphCallWitness σ)) :
    V ⊧/![y, p, D] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨q, hq, a, ha, b, hb, hRename, hA, hB, hY⟩ :=
    (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mp hAccept
  exact (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mpr
    ⟨q, hCD _ hq, a, hCD _ ha, b, hCD _ hb,
      boundedInternalSetClosedBoundRenameWitness_mono_support _ hCD hRename, hA, hB, hY⟩

/-- The original raw native operation is retained literally, including
the graph guard's trailing verum and the fixed number of outer binders. -/
theorem boundedInternalSetClosedGraphCallWitness_sound {n m : ℕ}
    {σ : Fin n → Fin m} {y p C : V}
    (hAccept : V ⊧/![y, p, C] (boundedInternalSetClosedGraphCallWitness σ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetClosedGraphCall σ p := by
  obtain ⟨q, _hq, a, _ha, b, _hb, hRename, hA, hB, hY⟩ :=
    (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mp hAccept
  obtain ⟨hp, hQ⟩ := boundedInternalSetClosedBoundRenameWitness_sound _ hRename
  refine ⟨hp, ?_⟩
  have hY' : y = internalSetAllClosure b (n : V) := hY
  rw [hY', hB, hA, hQ, internalSetClosedGraphNegGuardExpr_value]
  rfl

private theorem negGuard_mem_hf {n m : ℕ} (σ : Fin n → Fin m) :
    (internalSetClosedGraphNegGuardExpr σ).value (V := V) ∈ cumulativeHierarchy (ω : V) := by
  exact (internalSetClosedGraphNegGuardExpr σ).value_mem_cumulativeHierarchy_omega

theorem internalSetClosedGraphCall_mem_cumulativeHierarchy_omega {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetClosedGraphCall σ p ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetClosedGraphCall internalSetImp
  apply internalSetAllClosure_nat_mem_cumulativeHierarchy_omega
  apply internalSetOr_mem_cumulativeHierarchy_omega
  · simpa only [internalSetClosedGraphNegGuardExpr_value] using negGuard_mem_hf (V := V) σ
  · exact internalSetClosedBoundRename_mem_cumulativeHierarchy_omega _ hp

/-- Raw HF input suffices. No native grammar condition or external
standardness is required, and the full omega-indexed table is not named. -/
theorem exists_hf_boundedInternalSetClosedGraphCallWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetClosedGraphCall σ p, p, C] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨E, hE, hRename⟩ :=
    exists_hf_boundedInternalSetClosedBoundRenameWitness (fun i : Fin n ↦ i.addCast m) hp
  let q : V := internalSetClosedBoundRename (fun i : Fin n ↦ i.addCast m) p
  let a : V := (internalSetClosedGraphNegGuardExpr σ).value
  let b : V := internalSetOr a q
  let C := insert q (insert a (insert b E))
  have hq : q ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedBoundRename_mem_cumulativeHierarchy_omega _ hp
  have ha : a ∈ cumulativeHierarchy (ω : V) := negGuard_mem_hf σ
  have hb : b ∈ cumulativeHierarchy (ω : V) := internalSetOr_mem_cumulativeHierarchy_omega ha hq
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ha
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hb hE))
  have hEC : E ⊆ C := by intro x hx; simp [C, hx]
  refine ⟨C, hC, (eval_boundedInternalSetClosedGraphCallWitness_iff σ _).mpr ?_⟩
  refine ⟨q, by simp [C], a, by simp [C], b, by simp [C],
    boundedInternalSetClosedBoundRenameWitness_mono_support _ hEC hRename, rfl, rfl, ?_⟩
  simp only [internalSetClosedGraphCall, internalSetImp, b, a, q,
    internalSetClosedGraphNegGuardExpr_value]
  rfl

theorem exists_boundedInternalSetClosedGraphCallWitness {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ C, V ⊧/![internalSetClosedGraphCall σ p, p,
      C] (boundedInternalSetClosedGraphCallWitness σ) := by
  obtain ⟨C, _hC, hAccept⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness σ hp
  exact ⟨C, hAccept⟩

theorem internalSetClosedGraphCall_eq_iff_hf_bounded_certificate {n m : ℕ}
    (σ : Fin n → Fin m) {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetClosedGraphCall σ p ↔
      ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, p,
        C] (boundedInternalSetClosedGraphCallWitness σ) := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetClosedGraphCallWitness σ hp
  · rintro ⟨C, _hC, hAccept⟩
    exact (boundedInternalSetClosedGraphCallWitness_sound hAccept).2

@[simp] theorem eval_internalSetClosedGraphCallCertificateGraph_iff {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetClosedGraphCall σ (e 1) := by
  have hEval : V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      ∃ C, V ⊧/![e 0, e 1, C] (boundedInternalSetClosedGraphCallWitness σ) := by
    simp [internalSetClosedGraphCallCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨C, hAccept⟩
    exact boundedInternalSetClosedGraphCallWitness_sound hAccept
  · rintro ⟨hp, hy⟩
    obtain ⟨C, hAccept⟩ := exists_boundedInternalSetClosedGraphCallWitness σ hp
    exact ⟨C, hy.symm ▸ hAccept⟩

instance internalSetClosedGraphCallCertificateGraph.defined {n m : ℕ}
    (σ : Fin n → Fin m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetClosedGraphCall σ p) via (internalSetClosedGraphCallCertificateGraph σ) :=
  ⟨eval_internalSetClosedGraphCallCertificateGraph_iff σ⟩

theorem eval_internalSetClosedGraphCallCertificateGraph_iff_original {n m : ℕ}
    (σ : Fin n → Fin m) (e : Fin 2 → V) :
    V ⊧/e (internalSetClosedGraphCallCertificateGraph σ) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e (internalSetClosedGraphCall.dfn σ) := by
  simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFreeClosureBodyBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Arguments y,p,k,W. Five seed/map auxiliaries and the eight existing
substitution auxiliaries are membership-bounded. The map is checked
intrinsically, without replacing any raw total operation. -/
def boundedInternalSetFreeClosureBodyWitness : Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6 (membershipBex #7
    (boundedNumeralGraph 0 #4 ⋏
      (boundedInternalSetFreeClosureMapGraph #3 #7 ⋏
        (boundedKPairGraph #2 #4 #3 ⋏
          (boundedKPairGraph #1 #7 #2 ⋏
            (boundedKPairGraph #0 #4 #1 ⋏
              boundedInternalSetSubstContainerWitness.subst ![#5, #0, #6, #4, #8])))))))))

theorem boundedInternalSetFreeClosureBodyWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetFreeClosureBodyWitness :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInternalSetFreeClosureMapGraph_membershipBounded _ _)
        (.and (boundedKPairGraph_membershipBounded _ _ _)
          (.and (boundedKPairGraph_membershipBounded _ _ _)
            (.and (boundedKPairGraph_membershipBounded _ _ _)
              (boundedInternalSetSubstContainerWitness_membershipBounded.subst _))))))))))

/-- The graph deliberately covers arbitrary HF p and k, including malformed
codes and nonordinal HF contexts. Naturalness is imposed only by later
universal-closure grammar checks, not by this total-operation compiler. -/
def internalSetFreeClosureBodyCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  ∃¹ boundedInternalSetFreeClosureBodyWitness.subst ![#1, #2, #3, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetFreeClosureBodyWitness_iff (e : Fin 4 → V) :
    V ⊧/e boundedInternalSetFreeClosureBodyWitness ↔
      ∃ z ∈ e 3, ∃ f ∈ e 3, ∃ u ∈ e 3, ∃ v ∈ e 3, ∃ s ∈ e 3,
        z = ∅ ∧ f = internalSetFreeClosureMap (e 2) ∧ u = ⟨z, f⟩ₖ ∧
          v = ⟨e 2, u⟩ₖ ∧ s = ⟨z, v⟩ₖ ∧
            V ⊧/![e 0, s, e 1, z, e 3] boundedInternalSetSubstContainerWitness := by
  simp [-Defined.eval_iff, boundedInternalSetFreeClosureBodyWitness,
    eval_boundedNumeralGraph_iff, eval_boundedInternalSetFreeClosureMapGraph_iff,
    eval_boundedKPairGraph_iff, zero_def]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem subst_container_mono {y s p k W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, s, p, k, W] boundedInternalSetSubstContainerWitness) :
    V ⊧/![y, s, p, k, D] boundedInternalSetSubstContainerWitness := by
  obtain ⟨a, ha, A, hA, B, hB, C, hC, c, hc, E, hE, F, hF, g, hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, k, W]).mp h
  exact (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, k, D]).mpr
    ⟨a, hWD _ ha, A, hWD _ hA, B, hWD _ hB, C, hWD _ hC, c, hWD _ hc,
      E, hWD _ hE, F, hWD _ hF, g, hWD _ hg, hBody⟩

theorem boundedInternalSetFreeClosureBodyWitness_mono_support {y p k W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, p, k, W] boundedInternalSetFreeClosureBodyWitness) :
    V ⊧/![y, p, k, D] boundedInternalSetFreeClosureBodyWitness := by
  obtain ⟨z, hz, f, hf, u, hu, v, hv, s, hs, hZero, hMap, huEq, hvEq, hsEq, hSubst⟩ :=
    (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y, p, k, W]).mp h
  exact (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y, p, k, D]).mpr
    ⟨z, hWD _ hz, f, hWD _ hf, u, hWD _ hu, v, hWD _ hv, s, hWD _ hs,
      hZero, hMap, huEq, hvEq, hsEq, subst_container_mono hWD hSubst⟩

theorem boundedInternalSetFreeClosureBodyWitness_sound {y p k W : V}
    (h : V ⊧/![y, p, k, W] boundedInternalSetFreeClosureBodyWitness) :
    p ∈ cumulativeHierarchy (ω : V) ∧ k ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetFreeClosureBody p k := by
  obtain ⟨z, _hz, f, _hf, u, _hu, v, _hv, s, _hs, hZero, hMap, huEq, hvEq, hsEq, hSubst⟩ :=
    (eval_boundedInternalSetFreeClosureBodyWitness_iff ![y, p, k, W]).mp h
  obtain ⟨a, _ha, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff ![y, s, p, z, W]).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hsHF : s ∈ cumulativeHierarchy (ω : V) := hResult.1
  have hpHF : p ∈ cumulativeHierarchy (ω : V) := hResult.2.1
  have hEq : y = internalSetSubstPackedAt s z p := hResult.2.2.2
  have hvEq' : v = ⟨k, u⟩ₖ := hvEq
  have hMap' : f = internalSetFreeClosureMap k := hMap
  have hvHF : v ∈ cumulativeHierarchy (ω : V) := by
    simpa only [hsEq, kpair.π₂_kpair] using (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hsHF)
  have hkHF : k ∈ cumulativeHierarchy (ω : V) := by
    simpa only [hvEq', kpair.π₁_kpair] using (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hvHF)
  refine ⟨hpHF, hkHF, ?_⟩
  rw [hEq, hsEq, hvEq', huEq, hZero, hMap']
  simp only [internalSetFreeClosureBody, internalSetSubst, internalSetSubstAt, zero_def]

private noncomputable def freeClosureSeed (k : V) : V :=
  ⟨∅, ⟨k, ⟨∅, internalSetFreeClosureMap k⟩ₖ⟩ₖ⟩ₖ

private theorem freeClosureSeed_hf {k : V} (hk : k ∈ cumulativeHierarchy (ω : V)) :
    freeClosureSeed k ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hk
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
        isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
        (internalSetFreeClosureMap_mem_cumulativeHierarchy_omega hk)))

theorem internalSetFreeClosureBody_mem_cumulativeHierarchy_omega {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    internalSetFreeClosureBody p k ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega (freeClosureSeed_hf hk) hp zero_mem_ω

/-- Thirteen actual HF auxiliaries fit in one HF container. No enumeration
of the possibly internally nonstandard finite input syntax is used. -/
theorem exists_hf_boundedInternalSetFreeClosureBodyWitness {p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFreeClosureBody p k, p, k, W] boundedInternalSetFreeClosureBodyWitness := by
  let z : V := ∅
  let f : V := internalSetFreeClosureMap k
  let u : V := ⟨z, f⟩ₖ
  let v : V := ⟨k, u⟩ₖ
  let s : V := ⟨z, v⟩ₖ
  have hz : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeClosureMap_mem_cumulativeHierarchy_omega hk
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hz hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hk hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hz hv
  obtain ⟨a, ha, A, hA, B, hB, C, hC, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hp zero_mem_ω
  let values : Fin 13 → V := ![z, f, u, v, s, a, A, B, C, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hz, hf, hu, hv, hs, ha, hA, hB, hC, hc, hD, hE, hg, fun i ↦ Fin.elim0 i⟩
  let W := quoteInternalFiniteSet values Finset.univ
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  have hMem (i : Fin 13) : values i ∈ W := mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i,
    rfl⟩
  refine ⟨W, hW, (eval_boundedInternalSetFreeClosureBodyWitness_iff
    ![internalSetFreeClosureBody p k, p, k, W]).mpr
    ⟨z, hMem 0, f, hMem 1, u, hMem 2, v, hMem 3, s, hMem 4, rfl, rfl, rfl, rfl, rfl, ?_⟩⟩
  apply (eval_boundedInternalSetSubstContainerWitness_iff
    ![internalSetFreeClosureBody p k, s, p, z, W]).mpr
  refine ⟨a, hMem 5, A, hMem 6, B, hMem 7, C, hMem 8, c, hMem 9, D, hMem 10, E, hMem 11, g,
    hMem 12, ?_⟩
  have hz0 : z = (0 : V) := zero_def.symm
  rw [hz0]
  exact hSubst

@[simp] theorem eval_internalSetFreeClosureBodyCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetFreeClosureBodyCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetFreeClosureBody (e 1) (e 2) := by
  have hEval : V ⊧/e internalSetFreeClosureBodyCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, W] boundedInternalSetFreeClosureBodyWitness := by
    simp [internalSetFreeClosureBodyCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨_W, hAccept⟩
    exact boundedInternalSetFreeClosureBodyWitness_sound hAccept
  · rintro ⟨hp, hk, hy⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetFreeClosureBodyWitness hp hk
    exact ⟨W, hy.symm ▸ hAccept⟩

instance internalSetFreeClosureBodyCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y p k ↦ p ∈ cumulativeHierarchy (ω : V) ∧
      k ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetFreeClosureBody p k)
      via internalSetFreeClosureBodyCertificateGraph :=
  ⟨eval_internalSetFreeClosureBodyCertificateGraph_iff⟩

theorem eval_internalSetFreeClosureBodyCertificateGraph_iff_original {y p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p, k] internalSetFreeClosureBodyCertificateGraph ↔
      V ⊧/![y, p, k] internalSetFreeClosureBody.dfn := by simp [hp, hk]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntacticOperationsBounded -/

namespace FFL.FirstOrder.SetTheory
section
/-- The three native open-syntax actions use one finite certificate format. -/
inductive InternalSetSyntacticOperation
  | shift | free | subst

namespace InternalSetSyntacticOperation

def sourceContext : InternalSetSyntacticOperation → ℕ
  | .shift => 0
  | .free | .subst => 1

def shiftsFree : InternalSetSyntacticOperation → Bool
  | .shift | .free => true
  | .subst => false

end InternalSetSyntacticOperation

/-- Local action data, in the order K,n,Y,z,b,r,t. The extra r is used
only for the singleton bound-substitution graph in the substitution case. -/
def boundedInternalSetSyntacticOperationData (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 7 :=
  match op with
  | .shift => boundedNumeralGraph 0 #1 ⋏
      (boundedInsertGraph #2 #0 #0 ⋏ boundedNumeralGraph 0 #4)
  | .free => boundedNumeralGraph 1 #1 ⋏
      (boundedInsertGraph #2 #0 #0 ⋏
        boundedSetCodeExprFiniteSetGraph ![.pair (.nat 0) (.pair (.nat 1) (.nat 0))] #4)
  | .subst => boundedNumeralGraph 1 #1 ⋏
      (Semiformula.rel Language.Eq.eq ![#2, #0] ⋏
        (boundedKPairGraph #5 #3 #6 ⋏
          (boundedSingletonGraph #4 #5 ⋏ boundedInternalSetTermGraph #0 #3 #6)))

theorem boundedInternalSetSyntacticOperationData_membershipBounded
    (op : InternalSetSyntacticOperation) :
    IsMembershipBounded (boundedInternalSetSyntacticOperationData op) := by
  cases op with
  | shift =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedNumeralGraph_membershipBounded _ _))
  | free =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (boundedInsertGraph_membershipBounded _ _ _)
          (boundedSetCodeExprFiniteSetGraph_membershipBounded _ _))
  | subst =>
      exact .and (boundedNumeralGraph_membershipBounded _ _)
        (.and (.rel _ _) (.and (boundedKPairGraph_membershipBounded _ _ _)
          (.and (boundedSingletonGraph_membershipBounded _ _)
            (boundedInternalSetTermGraph_membershipBounded _ _ _))))

/-- Output,term,input,common container. All twelve action/parser/seed
auxiliaries and all eight sparse-substitution auxiliaries are membership
bounded. In particular, no infinite free-name map is claimed to be HF. -/
def boundedInternalSetSyntacticOperationWitness (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9 (membershipBex #10
      (membershipBex #11 (membershipBex #12 (membershipBex #13 (membershipBex #14
        (boundedNaturalGraph #11 ⋏ (boundedNumeralGraph 0 #8 ⋏
          ((boundedInternalSetSyntacticOperationData op).subst ![#11, #10, #9, #8, #7, #0, #13] ⋏
            (boundedInternalSetFiniteFreeMapGraph op.shiftsFree #6 #11 #15 ⋏
              (boundedInternalSetFormulaWitness.subst ![#11, #10, #14, #2, #1] ⋏
                (boundedKPairGraph #3 #7 #6 ⋏ (boundedKPairGraph #4 #8 #3 ⋏
                  (boundedKPairGraph #5 #9 #4 ⋏
                    boundedInternalSetSubstContainerWitness.subst ![#12, #5, #14, #8,
                      #15])))))))))))))))))))

theorem boundedInternalSetSyntacticOperationWitness_membershipBounded
    (op : InternalSetSyntacticOperation) :
    IsMembershipBounded (boundedInternalSetSyntacticOperationWitness op) :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9 (.bex #10
    (.bex #11 (.bex #12 (.bex #13 (.bex #14
      (.and (boundedNaturalGraph_membershipBounded _)
        (.and (boundedNumeralGraph_membershipBounded _ _)
          (.and ((boundedInternalSetSyntacticOperationData_membershipBounded op).subst _)
            (.and (boundedInternalSetFiniteFreeMapGraph_membershipBounded _ _ _ _)
              (.and (boundedInternalSetFormulaWitness_membershipBounded.subst _)
                (.and (boundedKPairGraph_membershipBounded _ _ _)
                  (.and (boundedKPairGraph_membershipBounded _ _ _)
                    (.and (boundedKPairGraph_membershipBounded _ _ _)
                      (boundedInternalSetSubstContainerWitness_membershipBounded.subst
                        _))))))))))))))))))))

def internalSetSyntacticOperationCertificateGraph (op : InternalSetSyntacticOperation) :
    Semisentence ℒₛₑₜ 3 :=
  ∃¹ (boundedInternalSetSyntacticOperationWitness op).subst ![#1, #2, #3, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace InternalSetSyntacticOperation

noncomputable def target : InternalSetSyntacticOperation → V → V
  | .shift, K | .free, K => succ K
  | .subst, K => K

noncomputable def boundMap : InternalSetSyntacticOperation → V → V
  | .shift, _ => ∅
  | .free, _ => internalSetBoundSingletonMap (internalSetFvar (0 : V))
  | .subst, t => internalSetBoundSingletonMap t

def termCondition : InternalSetSyntacticOperation → V → V → Prop
  | .shift, _, _ | .free, _, _ => True
  | .subst, K, t => IsInternalSetTerm K (0 : V) t

end InternalSetSyntacticOperation

theorem eval_boundedInternalSetSyntacticOperationData_iff
    (op : InternalSetSyntacticOperation) (K n Y z b r t : V) (hz : z = ∅) :
    V ⊧/![K, n, Y, z, b, r, t] (boundedInternalSetSyntacticOperationData op) ↔
      n = (op.sourceContext : V) ∧ Y = op.target K ∧ b = op.boundMap t ∧
        op.termCondition K t ∧ (op = .subst → r = ⟨(0 : V), t⟩ₖ) := by
  cases op with
  | shift =>
      simp [boundedInternalSetSyntacticOperationData, InternalSetSyntacticOperation.sourceContext,
        InternalSetSyntacticOperation.target, InternalSetSyntacticOperation.boundMap,
        InternalSetSyntacticOperation.termCondition, eval_boundedNumeralGraph_iff,
        eval_boundedInsertGraph_iff, succ, zero_def]
  | free =>
      simp [boundedInternalSetSyntacticOperationData, InternalSetSyntacticOperation.sourceContext,
        InternalSetSyntacticOperation.target, InternalSetSyntacticOperation.boundMap,
        InternalSetSyntacticOperation.termCondition, eval_boundedNumeralGraph_iff,
        eval_boundedInsertGraph_iff, eval_boundedSetCodeExprFiniteSetGraph_iff,
        SetCodeExpr.value, internalSetBoundSingletonMap, internalSetFvar, succ,
        quoteInternalFiniteSet, Finset.univ_unique]
  | subst =>
      have hRaw : V ⊧/![K, n, Y, z, b, r, t] (boundedInternalSetSyntacticOperationData .subst) ↔
          n = (1 : V) ∧ Y = K ∧ r = ⟨∅, t⟩ₖ ∧ b = {r} ∧ IsInternalSetTerm K 0 t := by
        simp [boundedInternalSetSyntacticOperationData, eval_boundedNumeralGraph_iff,
          eval_boundedKPairGraph_iff, eval_boundedSingletonGraph_iff,
          eval_boundedInternalSetTermGraph_iff, hz, zero_def]
      rw [hRaw]
      simp only [InternalSetSyntacticOperation.sourceContext, InternalSetSyntacticOperation.target,
        InternalSetSyntacticOperation.boundMap, InternalSetSyntacticOperation.termCondition,
        internalSetBoundSingletonMap, zero_def]
      constructor
      · rintro ⟨hn, hY, hr, hb, ht⟩
        exact ⟨hn, hY, hr ▸ hb, ht, fun _ ↦ hr⟩
      · rintro ⟨hn, hY, hb, ht, hr⟩
        exact ⟨hn, hY, hr trivial, (hr trivial).symm ▸ hb, ht⟩

namespace InternalSetSyntacticOperation

noncomputable def finiteValue (op : InternalSetSyntacticOperation) (K t p : V) : V :=
  internalSetSubst (op.target K) 0 (op.boundMap t)
    (internalSetFiniteFreeMap op.shiftsFree K) p

noncomputable def value : InternalSetSyntacticOperation → V → V → V
  | .shift, _, p => internalSetSyntacticShift p
  | .free, _, p => internalSetSyntacticFree p
  | .subst, t, p => internalSetSyntacticSubst t p

def guard (op : InternalSetSyntacticOperation) (t p : V) : Prop :=
  IsInternalSetFormula (ω : V) (op.sourceContext : V) p ∧ op.termCondition (ω : V) t

end InternalSetSyntacticOperation

/-- Exposing only the outer finite action data leaves the existing
parser and sparse substitution matrices intact, so evaluation is
compositional rather than an expansion of their certificate syntax. -/
theorem eval_boundedInternalSetSyntacticOperationWitness_iff
    (op : InternalSetSyntacticOperation) (y t p W : V) :
    V ⊧/![y, t, p, W] (boundedInternalSetSyntacticOperationWitness op) ↔
      ∃ K ∈ W, ∃ n ∈ W, ∃ Y ∈ W, ∃ z ∈ W, ∃ b ∈ W, ∃ f ∈ W,
        ∃ s ∈ W, ∃ v ∈ W, ∃ u ∈ W, ∃ P ∈ W, ∃ U ∈ W, ∃ r ∈ W,
          K ∈ (ω : V) ∧ z = ∅ ∧
            (V ⊧/![K, n, Y, z, b, r, t] (boundedInternalSetSyntacticOperationData op)) ∧
            (Semiformula.Eval ![f, K, W] Empty.elim
              (boundedInternalSetFiniteFreeMapGraph op.shiftsFree #0 #1 #2)) ∧
            (V ⊧/![K, n, p, P, U] boundedInternalSetFormulaWitness) ∧
            u = ⟨b, f⟩ₖ ∧ v = ⟨z, u⟩ₖ ∧ s = ⟨Y, v⟩ₖ ∧
              (V ⊧/![y, s, p, z, W] boundedInternalSetSubstContainerWitness) := by
  simp [-Defined.eval_iff, boundedInternalSetSyntacticOperationWitness,
    eval_boundedNaturalGraph_iff, eval_boundedNumeralGraph_iff,
    eval_boundedKPairGraph_iff,
    eval_boundedInternalSetFiniteFreeMapGraph_iff,
    -eval_boundedInternalSetFormulaWitness_iff, zero_def]

theorem boundedInternalSetSyntacticOperationWitness_mono_support
    (op : InternalSetSyntacticOperation) {y t p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, t, p, W] (boundedInternalSetSyntacticOperationWitness op)) :
    V ⊧/![y, t, p, D] (boundedInternalSetSyntacticOperationWitness op) := by
  obtain ⟨K, hK, n, hn, Y, hY, z, hz, b, hb, f, hf, s, hs, v, hv, u, hu, P, hP, U, hU, r, hr,
    hNat, hZero, hData, hMap, hParse, huEq, hvEq, hsEq, hSubst⟩ :=
      (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mp h
  refine (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mpr
    ⟨K, hWD _ hK, n, hWD _ hn, Y, hWD _ hY, z, hWD _ hz, b, hWD _ hb, f, hWD _ hf,
      s, hWD _ hs, v, hWD _ hv, u, hWD _ hu, P, hWD _ hP, U, hWD _ hU, r, hWD _ hr,
      hNat, hZero, hData, ?_, hParse, huEq, hvEq, hsEq, ?_⟩
  · exact boundedInternalSetFiniteFreeMapGraph_mono_support op.shiftsFree hWD hMap
  · obtain ⟨h, hh, A, hA, B, hB, C, hC, c, hc, E, hE, F, hF, g, hg, hBody⟩ :=
      (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
    exact (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
      ⟨h, hWD _ hh, A, hWD _ hA, B, hWD _ hB, C, hWD _ hC, c, hWD _ hc, E, hWD _ hE, F, hWD _ hF,
        g, hWD _ hg, hBody⟩

namespace InternalSetSyntacticOperation

theorem termCondition_mono (op : InternalSetSyntacticOperation) {K L t : V}
    (hKL : K ⊆ L) (ht : op.termCondition K t) : op.termCondition L t := by
  cases op with
  | shift | free => trivial
  | subst => exact ht.mono_free hKL

theorem guard_exists_finite_free_bound (op : InternalSetSyntacticOperation) {t p : V}
    (h : op.guard t p) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (op.sourceContext : V) p ∧ op.termCondition K t := by
  obtain ⟨K, hK, hp⟩ := h.1.exists_finite_free_bound
  cases op with
  | shift => exact ⟨K, hK, hp, True.intro⟩
  | free => exact ⟨K, hK, hp, True.intro⟩
  | subst =>
      obtain ⟨L, hL, ht⟩ := h.2.exists_finite_free_bound
      have := IsOrdinal.nat hK
      have := IsOrdinal.nat hL
      rcases IsOrdinal.subset_or_supset K L with hKL | hLK
      · exact ⟨L, hL, hp.mono_free hKL, ht⟩
      · exact ⟨K, hK, hp, ht.mono_free hLK⟩

theorem target_mem_cumulativeHierarchy_omega (op : InternalSetSyntacticOperation) {K : V}
    (hK : K ∈ (ω : V)) : op.target K ∈ cumulativeHierarchy (ω : V) := by
  cases op with
  | shift | free => exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hK)
  | subst => exact mem_cumulativeHierarchy_omega_of_mem_omega hK

theorem boundMap_mem_cumulativeHierarchy_omega (op : InternalSetSyntacticOperation) {K t : V}
    (hK : K ∈ (ω : V)) (ht : op.termCondition K t) :
    op.boundMap t ∈ cumulativeHierarchy (ω : V) := by
  cases op with
  | shift => exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  | free =>
      exact internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega
        (internalSetFvar_mem_cumulativeHierarchy_omega
          (mem_cumulativeHierarchy_omega_of_mem_omega (V := V) zero_mem_ω))
  | subst =>
      exact internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega
        (ht.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK))

end InternalSetSyntacticOperation

theorem boundedInternalSetSyntacticOperationWitness_sound_finite
    (op : InternalSetSyntacticOperation) {y t p W : V}
    (h : V ⊧/![y, t, p, W] (boundedInternalSetSyntacticOperationWitness op)) :
    ∃ K ∈ (ω : V), IsInternalSetFormula K (op.sourceContext : V) p ∧
      op.termCondition K t ∧ y = op.finiteValue K t p := by
  obtain ⟨K, _hK, n, _hn, Y, _hY, z, _hz, b, _hb, f, _hf, s, _hs, v, _hv, u, _hu, P, _hP, U, _hU,
    r, _hr,
    hNat, hZero, hData, hMap, hParse, huEq, hvEq, hsEq, hSubst⟩ :=
      (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mp h
  obtain ⟨hn, hY, hb, ht, _hr⟩ :=
    (eval_boundedInternalSetSyntacticOperationData_iff op _ _ _ _ _ _ _ hZero).mp hData
  have hf :=
    (eval_boundedInternalSetFiniteFreeMapGraph_iff op.shiftsFree #0 #1 #2 _ Empty.elim).mp hMap
  have hfEq : f = internalSetFiniteFreeMap op.shiftsFree K := hf.1
  have hp := boundedInternalSetFormulaWitness_sound hParse
  obtain ⟨h, _hh, A, _hA, B, _hB, C, _hC, c, _hc, D, _hD, E, _hE, g, _hg, hBody⟩ :=
    (eval_boundedInternalSetSubstContainerWitness_iff _).mp hSubst
  have hResult := boundedInternalSetSubstWitness_sound hBody
  have hy : y = internalSetSubstPackedAt s z p := hResult.2.2.2
  refine ⟨K, hNat, hn ▸ hp, ht, ?_⟩
  simpa only [InternalSetSyntacticOperation.finiteValue, internalSetSubst, internalSetSubstAt,
    hsEq, hvEq, huEq, hY, hb, hZero, hfEq, zero_def] using hy

/-- Completeness uses native finite free bounds and native HF witnesses;
the fixed external vector below merely packs the finitely many auxiliary
objects, not the internally finite syntax or natural-number indices. -/
theorem exists_hf_boundedInternalSetSyntacticOperationWitness_finite
    (op : InternalSetSyntacticOperation) {K t p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (op.sourceContext : V) p) (ht : op.termCondition K t) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![op.finiteValue K t p, t, p, W] (boundedInternalSetSyntacticOperationWitness op) := by
  let n : V := (op.sourceContext : V)
  let Y : V := op.target K
  let z : V := ∅
  let b : V := op.boundMap t
  let f : V := internalSetFiniteFreeMap op.shiftsFree K
  let u : V := ⟨b, f⟩ₖ
  let v : V := ⟨z, u⟩ₖ
  let s : V := ⟨Y, v⟩ₖ
  let r : V := match op with | .subst => ⟨(0 : V), t⟩ₖ | _ => ∅
  have hZero : z ∈ cumulativeHierarchy (ω : V) := isLimitOrdinal_omega.empty_mem_cumulativeHierarchy
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  have hn : n ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω op.sourceContext)
  have hY : Y ∈ cumulativeHierarchy (ω : V) := op.target_mem_cumulativeHierarchy_omega hK
  have hb : b ∈ cumulativeHierarchy (ω : V) := op.boundMap_mem_cumulativeHierarchy_omega hK ht
  have hf : f ∈ cumulativeHierarchy (ω : V) :=
    internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega op.shiftsFree hK
  have hu : u ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf
  have hv : v ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hZero hu
  have hs : s ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hY hv
  have hr : r ∈ cumulativeHierarchy (ω : V) := by
    cases op with
    | shift | free => exact hZero
    | subst =>
        exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
          (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
          (ht.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK))
  have hpHF := hp.mem_cumulativeHierarchy_omega_of_free_subset (IsOrdinal.ω.transitive K hK)
  obtain ⟨P, hP, U, hU, hParse⟩ := hp.exists_hf_bounded_certificate hpHF
  obtain ⟨C0, hC0, hMap⟩ := exists_hf_boundedInternalSetFiniteFreeMapGraph op.shiftsFree hK
  obtain ⟨h, hh, A, hA, B, hB, C, hC, c, hc, D, hD, E, hE, g, hg, hSubst⟩ :=
    exists_hf_boundedInternalSetSubstWitness hs hpHF zero_mem_ω
  let values : Fin 20 → V := ![K, n, Y, z, b, f, s, v, u, P, U, r, h, A, B, C, c, D, E, g]
  have hValues : ∀ i, values i ∈ cumulativeHierarchy (ω : V) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨hKHF, hn, hY, hZero, hb, hf, hs, hv, hu, hP, hU, hr, hh, hA, hB, hC, hc, hD, hE, hg,
      fun i ↦ Fin.elim0 i⟩
  let Q := quoteInternalFiniteSet values Finset.univ
  have hQ : Q ∈ cumulativeHierarchy (ω : V) :=
    (quoteInternalFiniteSet_isFinite values Finset.univ).mem_cumulativeHierarchy_omega (by
      intro x hx
      obtain ⟨i, _hi, rfl⟩ := mem_quoteInternalFiniteSet.mp hx
      exact hValues i)
  let W : V := Q ∪ C0
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy hQ hC0
  have hMem (i : Fin 20) : values i ∈ W :=
    mem_union_iff.mpr (.inl (mem_quoteInternalFiniteSet.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  refine ⟨W, hW, (eval_boundedInternalSetSyntacticOperationWitness_iff op _ _ _ _).mpr ?_⟩
  refine ⟨K, hMem 0, n, hMem 1, Y, hMem 2, z, hMem 3, b, hMem 4, f, hMem 5,
    s, hMem 6, v, hMem 7, u, hMem 8, P, hMem 9, U, hMem 10, r, hMem 11, hK, rfl, ?_, ?_, hParse,
      rfl, rfl, rfl, ?_⟩
  · apply (eval_boundedInternalSetSyntacticOperationData_iff op _ _ _ _ _ _ _ rfl).mpr
    refine ⟨rfl, rfl, rfl, ht, ?_⟩
    cases op <;> simp [r]
  · exact boundedInternalSetFiniteFreeMapGraph_mono_support op.shiftsFree
      (fun x hx ↦ mem_union_iff.mpr (.inr hx)) hMap
  · apply (eval_boundedInternalSetSubstContainerWitness_iff _).mpr
    refine ⟨h, hMem 12, A, hMem 13, B, hMem 14, C, hMem 15, c, hMem 16, D, hMem 17, E, hMem 18,
      g, hMem 19, ?_⟩
    have hz0 : z = (0 : V) := zero_def.symm
    rw [hz0]
    exact hSubst

namespace InternalSetSyntacticOperation

theorem finiteValue_eq (op : InternalSetSyntacticOperation) {K t p : V}
    (hK : K ∈ (ω : V)) (hp : IsInternalSetFormula K (op.sourceContext : V) p)
    (ht : op.termCondition K t) : op.finiteValue K t p = op.value t p := by
  cases op with
  | shift =>
      change internalSetFiniteSyntacticShift K p = internalSetSyntacticShift p
      exact internalSetFiniteSyntacticShift_eq hK hp
  | free =>
      change internalSetFiniteSyntacticFree K p = internalSetSyntacticFree p
      exact internalSetFiniteSyntacticFree_eq hK hp
  | subst =>
      change internalSetFiniteSyntacticSubst K t p = internalSetSyntacticSubst t p
      exact internalSetFiniteSyntacticSubst_eq hK hp ht

end InternalSetSyntacticOperation

theorem boundedInternalSetSyntacticOperationWitness_sound
    (op : InternalSetSyntacticOperation) {y t p W : V}
    (h : V ⊧/![y, t, p, W] (boundedInternalSetSyntacticOperationWitness op)) :
    op.guard t p ∧ y = op.value t p := by
  obtain ⟨K, hK, hp, ht, hy⟩ := boundedInternalSetSyntacticOperationWitness_sound_finite op h
  have hKω : K ⊆ (ω : V) := IsOrdinal.ω.transitive K hK
  exact ⟨⟨hp.mono_free hKω, op.termCondition_mono hKω ht⟩,
    hy.trans (op.finiteValue_eq hK hp ht)⟩

theorem exists_hf_boundedInternalSetSyntacticOperationWitness
    (op : InternalSetSyntacticOperation) {t p : V} (h : op.guard t p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![op.value t p, t, p, W] (boundedInternalSetSyntacticOperationWitness op) := by
  obtain ⟨K, hK, hp, ht⟩ := op.guard_exists_finite_free_bound h
  obtain ⟨W, hW, hAccept⟩ :=
    exists_hf_boundedInternalSetSyntacticOperationWitness_finite op hK hp ht
  exact ⟨W, hW, op.finiteValue_eq hK hp ht ▸ hAccept⟩

@[simp] theorem eval_internalSetSyntacticOperationCertificateGraph_iff
    (op : InternalSetSyntacticOperation) (e : Fin 3 → V) :
    V ⊧/e (internalSetSyntacticOperationCertificateGraph op) ↔
      op.guard (e 1) (e 2) ∧ e 0 = op.value (e 1) (e 2) := by
  have hEval : V ⊧/e (internalSetSyntacticOperationCertificateGraph op) ↔
      ∃ W, V ⊧/![e 0, e 1, e 2, W] (boundedInternalSetSyntacticOperationWitness op) := by
    simp [internalSetSyntacticOperationCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨W, hAccept⟩
    exact boundedInternalSetSyntacticOperationWitness_sound op hAccept
  · rintro ⟨hGuard, hy⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness op hGuard
    exact ⟨W, hy.symm ▸ hAccept⟩

instance internalSetSyntacticOperationCertificateGraph.defined (op :
  InternalSetSyntacticOperation) :
    ℒₛₑₜ-relation₃[V] (fun y t p ↦ op.guard t p ∧ y = op.value t p)
      via internalSetSyntacticOperationCertificateGraph op :=
  ⟨eval_internalSetSyntacticOperationCertificateGraph_iff op⟩

/-- Public zero-bound-context shift matrix, in the order y,p,W. -/
def boundedInternalSetSyntacticShiftWitness : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetSyntacticOperationWitness .shift).subst ![#0, #1, #1, #2]

/-- Public one-bound-variable opening matrix, in the order y,p,W. -/
def boundedInternalSetSyntacticFreeWitness : Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetSyntacticOperationWitness .free).subst ![#0, #1, #1, #2]

/-- Public one-bound-variable substitution matrix, in the order y,t,p,W. -/
def boundedInternalSetSyntacticSubstWitness : Semisentence ℒₛₑₜ 4 :=
  boundedInternalSetSyntacticOperationWitness .subst

theorem boundedInternalSetSyntacticShiftWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticShiftWitness :=
  (boundedInternalSetSyntacticOperationWitness_membershipBounded .shift).subst _

theorem boundedInternalSetSyntacticFreeWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticFreeWitness :=
  (boundedInternalSetSyntacticOperationWitness_membershipBounded .free).subst _

theorem boundedInternalSetSyntacticSubstWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSyntacticSubstWitness :=
  boundedInternalSetSyntacticOperationWitness_membershipBounded .subst

def internalSetSyntacticShiftCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetSyntacticShiftWitness.subst ![#1, #2, #0]

def internalSetSyntacticFreeCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetSyntacticFreeWitness.subst ![#1, #2, #0]

def internalSetSyntacticSubstCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetSyntacticOperationCertificateGraph .subst

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetSyntacticShiftWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSyntacticShiftWitness ↔
      V ⊧/![e 0, e 1, e 1, e 2] (boundedInternalSetSyntacticOperationWitness .shift) := by
  simp [boundedInternalSetSyntacticShiftWitness]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_boundedInternalSetSyntacticFreeWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSyntacticFreeWitness ↔
      V ⊧/![e 0, e 1, e 1, e 2] (boundedInternalSetSyntacticOperationWitness .free) := by
  simp [boundedInternalSetSyntacticFreeWitness]

@[simp] theorem eval_internalSetSyntacticShiftCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSyntacticShiftCertificateGraph ↔
      IsInternalSetFormula (ω : V) (0 : V) (e 1) ∧ e 0 = internalSetSyntacticShift (e 1) := by
  have h := eval_internalSetSyntacticOperationCertificateGraph_iff .shift ![e 0, e 1, e 1]
  simpa [internalSetSyntacticShiftCertificateGraph, internalSetSyntacticOperationCertificateGraph,
    boundedInternalSetSyntacticShiftWitness,
    InternalSetSyntacticOperation.guard, InternalSetSyntacticOperation.sourceContext,
    InternalSetSyntacticOperation.termCondition, InternalSetSyntacticOperation.value,
    Matrix.constant_eq_singleton] using h

@[simp] theorem eval_internalSetSyntacticFreeCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSyntacticFreeCertificateGraph ↔
      IsInternalSetFormula (ω : V) (1 : V) (e 1) ∧ e 0 = internalSetSyntacticFree (e 1) := by
  have h := eval_internalSetSyntacticOperationCertificateGraph_iff .free ![e 0, e 1, e 1]
  simpa [internalSetSyntacticFreeCertificateGraph, internalSetSyntacticOperationCertificateGraph,
    boundedInternalSetSyntacticFreeWitness,
    InternalSetSyntacticOperation.guard, InternalSetSyntacticOperation.sourceContext,
    InternalSetSyntacticOperation.termCondition, InternalSetSyntacticOperation.value,
    Matrix.constant_eq_singleton] using h

@[simp] theorem eval_internalSetSyntacticSubstCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetSyntacticSubstCertificateGraph ↔
      (IsInternalSetFormula (ω : V) (1 : V) (e 2) ∧ IsInternalSetTerm (ω : V) (0 : V) (e 1)) ∧
        e 0 = internalSetSyntacticSubst (e 1) (e 2) := by
  simp [internalSetSyntacticSubstCertificateGraph, InternalSetSyntacticOperation.guard,
    InternalSetSyntacticOperation.sourceContext, InternalSetSyntacticOperation.termCondition,
    InternalSetSyntacticOperation.value]

theorem eval_internalSetSyntacticShiftCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    V ⊧/![y, p] internalSetSyntacticShiftCertificateGraph ↔
      V ⊧/![y, p] internalSetSyntacticShift.dfn := by simp [hp]

theorem eval_internalSetSyntacticFreeCertificateGraph_iff_original {y p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    V ⊧/![y, p] internalSetSyntacticFreeCertificateGraph ↔
      V ⊧/![y, p] internalSetSyntacticFree.dfn := by simp [hp]

theorem eval_internalSetSyntacticSubstCertificateGraph_iff_original {y t p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    V ⊧/![y, t, p] internalSetSyntacticSubstCertificateGraph ↔
      V ⊧/![y, t, p] internalSetSyntacticSubst.dfn := by simp [hp, ht]

instance internalSetSyntacticShiftCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (0 : V) p ∧
      y = internalSetSyntacticShift p) via internalSetSyntacticShiftCertificateGraph :=
  ⟨eval_internalSetSyntacticShiftCertificateGraph_iff⟩

instance internalSetSyntacticFreeCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (1 : V) p ∧
      y = internalSetSyntacticFree p) via internalSetSyntacticFreeCertificateGraph :=
  ⟨eval_internalSetSyntacticFreeCertificateGraph_iff⟩

instance internalSetSyntacticSubstCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y t p ↦
      (IsInternalSetFormula (ω : V) (1 : V) p ∧ IsInternalSetTerm (ω : V) (0 : V) t) ∧
        y = internalSetSyntacticSubst t p) via internalSetSyntacticSubstCertificateGraph :=
  ⟨eval_internalSetSyntacticSubstCertificateGraph_iff⟩

theorem boundedInternalSetSyntacticShiftWitness_sound {y p W : V}
    (h : V ⊧/![y, p, W] boundedInternalSetSyntacticShiftWitness) :
    IsInternalSetFormula (ω : V) (0 : V) p ∧ y = internalSetSyntacticShift p := by
  have hResult := boundedInternalSetSyntacticOperationWitness_sound .shift
    ((eval_boundedInternalSetSyntacticShiftWitness_iff _).mp h)
  exact ⟨hResult.1.1, hResult.2⟩

theorem boundedInternalSetSyntacticFreeWitness_sound {y p W : V}
    (h : V ⊧/![y, p, W] boundedInternalSetSyntacticFreeWitness) :
    IsInternalSetFormula (ω : V) (1 : V) p ∧ y = internalSetSyntacticFree p := by
  have hResult := boundedInternalSetSyntacticOperationWitness_sound .free
    ((eval_boundedInternalSetSyntacticFreeWitness_iff _).mp h)
  exact ⟨hResult.1.1, hResult.2⟩

theorem boundedInternalSetSyntacticSubstWitness_sound {y t p W : V}
    (h : V ⊧/![y, t, p, W] boundedInternalSetSyntacticSubstWitness) :
    (IsInternalSetFormula (ω : V) (1 : V) p ∧ IsInternalSetTerm (ω : V) (0 : V) t) ∧
      y = internalSetSyntacticSubst t p :=
  boundedInternalSetSyntacticOperationWitness_sound .subst h

theorem exists_hf_boundedInternalSetSyntacticShiftWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (0 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticShift p, p, W] boundedInternalSetSyntacticShiftWitness := by
  obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness
    .shift (t := p) ⟨hp, True.intro⟩
  exact ⟨W, hW, (eval_boundedInternalSetSyntacticShiftWitness_iff _).mpr hAccept⟩

theorem exists_hf_boundedInternalSetSyntacticFreeWitness {p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticFree p, p, W] boundedInternalSetSyntacticFreeWitness := by
  obtain ⟨W, hW, hAccept⟩ := exists_hf_boundedInternalSetSyntacticOperationWitness
    .free (t := p) ⟨hp, True.intro⟩
  exact ⟨W, hW, (eval_boundedInternalSetSyntacticFreeWitness_iff _).mpr hAccept⟩

theorem exists_hf_boundedInternalSetSyntacticSubstWitness {t p : V}
    (hp : IsInternalSetFormula (ω : V) (1 : V) p) (ht : IsInternalSetTerm (ω : V) (0 : V) t) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSyntacticSubst t p, t, p, W] boundedInternalSetSyntacticSubstWitness :=
  exists_hf_boundedInternalSetSyntacticOperationWitness .subst ⟨hp, ht⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFormulaTemplateBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- The code of the fixed relation atom occurring in an external
template. Only this finite template, never the native input formula,
is represented by an external set-code expression. -/
def internalSetFormulaTemplateRelExpr {m : ℕ} (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) : SetCodeExpr :=
  .pair (.nat 0) (.pair (.nat 2) (.pair (setRelCodeExpr 2 r)
    (.pair (.pair (.nat 0) (.nat i.val)) (.pair (.pair (.nat 0) (.nat j.val)) .empty))))

/-- Recursive compilation of a fixed template. Arguments y,p,W. The
recursion is external only on the fixed template, not on its arbitrary
native formula input. Source grammar is checked once by the wrapper. -/
def boundedInternalSetFormulaTemplateBody {n : ℕ} :
    {m : ℕ} → InternalSetFormulaTemplate n m → Semisentence ℒₛₑₜ 3
  | _, .rel r i j => boundedSetCodeExprGraph (internalSetFormulaTemplateRelExpr r i j) #0
  | _, .hole σ => boundedInternalSetBoundRenameWitness σ
  | _, .neg a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0, #2, #3] ⋏
        boundedInternalSetNegContainerWitness.subst ![#1, #0, #3])
  | _, .and a b => membershipBex #2 (membershipBex #3
      ((boundedInternalSetFormulaTemplateBody a).subst ![#1, #3, #4] ⋏
        ((boundedInternalSetFormulaTemplateBody b).subst ![#0, #3, #4] ⋏
          boundedInternalSetAndGraph #2 #1 #0)))
  | _, .or a b => membershipBex #2 (membershipBex #3
      ((boundedInternalSetFormulaTemplateBody a).subst ![#1, #3, #4] ⋏
        ((boundedInternalSetFormulaTemplateBody b).subst ![#0, #3, #4] ⋏
          boundedInternalSetOrGraph #2 #1 #0)))
  | _, .all a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0, #2, #3] ⋏
        boundedInternalSetAllGraph #1 #0)
  | _, .exs a => membershipBex #2
      ((boundedInternalSetFormulaTemplateBody a).subst ![#0, #2, #3] ⋏
        boundedInternalSetExsGraph #1 #0)

theorem boundedInternalSetFormulaTemplateBody_membershipBounded {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) :
      IsMembershipBounded (boundedInternalSetFormulaTemplateBody a) := by
  induction a with
  | rel r i j => exact boundedSetCodeExprGraph_membershipBounded _ _
  | hole σ => exact boundedInternalSetBoundRenameWitness_membershipBounded σ
  | neg a ih => exact .bex #2 (.and (ih.subst _)
    (boundedInternalSetNegContainerWitness_membershipBounded.subst _))
  | and a b ihA ihB =>
      exact .bex #2 (.bex #3
        (.and (ihA.subst _) (.and (ihB.subst _)
          (boundedInternalSetAndGraph_membershipBounded _ _ _))))
  | or a b ihA ihB =>
      exact .bex #2 (.bex #3
        (.and (ihA.subst _) (.and (ihB.subst _)
          (boundedInternalSetOrGraph_membershipBounded _ _ _))))
  | all a ih => exact .bex #2 (.and (ih.subst _) (boundedInternalSetAllGraph_membershipBounded _ _))
  | exs a ih => exact .bex #2 (.and (ih.subst _) (boundedInternalSetExsGraph_membershipBounded _ _))

/-- Even a constant template with no holes checks the input's native
grammar in the prescribed source context. Arguments y, p, W. -/
def boundedInternalSetFormulaTemplateWitness {n m : ℕ} (a : InternalSetFormulaTemplate n m) :
    Semisentence ℒₛₑₜ 3 :=
  (boundedInternalSetNaturalFreeFormulaWitness n).subst ![#1, #2] ⋏
    boundedInternalSetFormulaTemplateBody a

theorem boundedInternalSetFormulaTemplateWitness_membershipBounded {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) :
      IsMembershipBounded (boundedInternalSetFormulaTemplateWitness a) :=
  .and ((boundedInternalSetNaturalFreeFormulaWitness_membershipBounded n).subst _)
    (boundedInternalSetFormulaTemplateBody_membershipBounded a)

def internalSetFormulaTemplateCertificateGraph {n m : ℕ} (a : InternalSetFormulaTemplate n m) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ (boundedInternalSetFormulaTemplateWitness a).subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetFormulaTemplateBody_rel_iff {n m : ℕ}
    (r : (ℒₛₑₜ).Rel 2) (i j : Fin m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.rel r i j : InternalSetFormulaTemplate n m)) ↔
      e 0 = internalSetRel (SetSyntaxQuotation.setRelCode 2 r)
        (internalSetBvar (i.val : V)) (internalSetBvar (j.val : V)) := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody, eval_boundedSetCodeExprGraph_iff,
    internalSetFormulaTemplateRelExpr, SetCodeExpr.value, internalSetRel, internalSetBvar]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetFormulaTemplateBody_neg_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.neg a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c, e 1, e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        V ⊧/![e 0, c, e 2] boundedInternalSetNegContainerWitness := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody]

theorem eval_boundedInternalSetFormulaTemplateBody_and_iff {n m : ℕ}
    (a b : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.and a b)) ↔
      ∃ c ∈ e 2, ∃ d ∈ e 2, (V ⊧/![c, e 1, e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        (V ⊧/![d, e 1, e 2] (boundedInternalSetFormulaTemplateBody b)) ∧ e 0 =
          internalSetAnd c d := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody,
    eval_boundedInternalSetAndGraph_iff]

theorem eval_boundedInternalSetFormulaTemplateBody_or_iff {n m : ℕ}
    (a b : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.or a b)) ↔
      ∃ c ∈ e 2, ∃ d ∈ e 2, (V ⊧/![c, e 1, e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        (V ⊧/![d, e 1, e 2] (boundedInternalSetFormulaTemplateBody b)) ∧ e 0 =
          internalSetOr c d := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody,
    eval_boundedInternalSetOrGraph_iff]

theorem eval_boundedInternalSetFormulaTemplateBody_all_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n (m + 1)) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.all a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c, e 1, e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        e 0 = internalSetAll c := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody,
    eval_boundedInternalSetAllGraph_iff]

theorem eval_boundedInternalSetFormulaTemplateBody_exs_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n (m + 1)) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateBody (.exs a)) ↔
      ∃ c ∈ e 2, (V ⊧/![c, e 1, e 2] (boundedInternalSetFormulaTemplateBody a)) ∧
        e 0 = internalSetExs c := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateBody,
    eval_boundedInternalSetExsGraph_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetFormulaTemplateWitness_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 3 → V) :
    V ⊧/e (boundedInternalSetFormulaTemplateWitness a) ↔
      (V ⊧/![e 1, e 2] (boundedInternalSetNaturalFreeFormulaWitness n)) ∧
        V ⊧/e (boundedInternalSetFormulaTemplateBody a) := by
  simp [-Defined.eval_iff, boundedInternalSetFormulaTemplateWitness]

theorem boundedInternalSetFormulaTemplateBody_mono_support {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, p, W] (boundedInternalSetFormulaTemplateBody a)) :
    V ⊧/![y, p, D] (boundedInternalSetFormulaTemplateBody a) := by
  induction a generalizing y W D with
  | rel r i j =>
      exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y, p, D]).mpr
        ((eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y, p, W]).mp h)
  | hole σ => exact boundedInternalSetBoundRenameWitness_mono_support σ hWD h
  | neg a ih =>
      obtain ⟨c, hc, hChild, hNeg⟩ := (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y,
        p, W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y, p, D]).mpr
        ⟨c, hWD _ hc, ih hWD hChild, boundedInternalSetNegContainerWitness_mono_support hWD hNeg⟩
  | and a b ihA ihB =>
      obtain ⟨c, hc, d, hd, hA, hB, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y, p, W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y, p, D]).mpr
        ⟨c, hWD _ hc, d, hWD _ hd, ihA hWD hA, ihB hWD hB, hEq⟩
  | or a b ihA ihB =>
      obtain ⟨c, hc, d, hd, hA, hB, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y, p, W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y, p, D]).mpr
        ⟨c, hWD _ hc, d, hWD _ hd, ihA hWD hA, ihB hWD hB, hEq⟩
  | all a ih =>
      obtain ⟨c, hc, hChild, hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y,
        p, W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y, p, D]).mpr
        ⟨c, hWD _ hc, ih hWD hChild, hEq⟩
  | exs a ih =>
      obtain ⟨c, hc, hChild, hEq⟩ := (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y,
        p, W]).mp h
      exact (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y, p, D]).mpr
        ⟨c, hWD _ hc, ih hWD hChild, hEq⟩

theorem boundedInternalSetFormulaTemplateWitness_mono_support {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W D : V} (hWD : W ⊆ D)
    (h : V ⊧/![y, p, W] (boundedInternalSetFormulaTemplateWitness a)) :
    V ⊧/![y, p, D] (boundedInternalSetFormulaTemplateWitness a) := by
  obtain ⟨hParse, hBody⟩ := (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y, p, W]).mp h
  exact (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y, p, D]).mpr
    ⟨boundedInternalSetNaturalFreeFormulaWitness_mono_support n hWD hParse,
      boundedInternalSetFormulaTemplateBody_mono_support a hWD hBody⟩

theorem boundedInternalSetFormulaTemplateBody_sound {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W : V}
    (h : V ⊧/![y, p, W] (boundedInternalSetFormulaTemplateBody a)) : y = a.nativeValue p := by
  induction a generalizing y W with
  | rel r i j => exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![y, p, W]).mp h
  | hole σ => exact (boundedInternalSetBoundRenameWitness_sound σ h).2
  | neg a ih =>
      obtain ⟨c, _hc, hChild, hNeg⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![y, p, W]).mp h
      have hNegEq : y = internalSetNeg c := (boundedInternalSetNegContainerWitness_sound hNeg).2
      rw [hNegEq, ih hChild]
      rfl
  | and a b ihA ihB =>
      obtain ⟨c, _hc, d, _hd, hA, hB, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![y, p, W]).mp h
      have hEq' : y = internalSetAnd c d := hEq
      rw [hEq', ihA hA, ihB hB]
      rfl
  | or a b ihA ihB =>
      obtain ⟨c, _hc, d, _hd, hA, hB, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![y, p, W]).mp h
      have hEq' : y = internalSetOr c d := hEq
      rw [hEq', ihA hA, ihB hB]
      rfl
  | all a ih =>
      obtain ⟨c, _hc, hChild, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![y, p, W]).mp h
      have hEq' : y = internalSetAll c := hEq
      rw [hEq', ih hChild]
      rfl
  | exs a ih =>
      obtain ⟨c, _hc, hChild, hEq⟩ :=
        (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![y, p, W]).mp h
      have hEq' : y = internalSetExs c := hEq
      rw [hEq', ih hChild]
      rfl

theorem boundedInternalSetFormulaTemplateWitness_sound {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p W : V}
    (h : V ⊧/![y, p, W] (boundedInternalSetFormulaTemplateWitness a)) :
    IsInternalSetFormula (ω : V) (n : V) p ∧ y = a.nativeValue p := by
  obtain ⟨hParse, hBody⟩ := (eval_boundedInternalSetFormulaTemplateWitness_iff a ![y, p, W]).mp h
  have hp := boundedInternalSetNaturalFreeFormulaWitness_sound n hParse
  exact ⟨hp, boundedInternalSetFormulaTemplateBody_sound a hBody⟩

private theorem exists_hf_support_with_two_values {x y A B : V}
    (hx : x ∈ cumulativeHierarchy (ω : V)) (hy : y ∈ cumulativeHierarchy (ω : V))
    (hA : A ∈ cumulativeHierarchy (ω : V)) (hB : B ∈ cumulativeHierarchy (ω : V)) :
    ∃ W ∈ cumulativeHierarchy (ω : V), x ∈ W ∧ y ∈ W ∧ A ⊆ W ∧ B ⊆ W := by
  let W : V := insert x (insert y (A ∪ B))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx
    (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hy
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))
  refine ⟨W, hW, mem_insert.mpr (.inl rfl), mem_insert.mpr (.inr (mem_insert.mpr (.inl rfl))),
    ?_, ?_⟩
  · intro z hz
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union_iff.mpr (.inl hz)))))
  · intro z hz
    exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_union_iff.mpr (.inr hz)))))

/-- Every fixed template has HF support for every native source formula.
Only the fixed template is externally traversed; its source formula may
be internally nonstandard and is never decoded as Lean syntax. -/
theorem exists_hf_boundedInternalSetFormulaTemplateBody {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![a.nativeValue p, p, W] (boundedInternalSetFormulaTemplateBody a) := by
  induction a with
  | rel r i j =>
      refine ⟨∅, isLimitOrdinal_omega.empty_mem_cumulativeHierarchy, ?_⟩
      exact (eval_boundedInternalSetFormulaTemplateBody_rel_iff r i j ![_, p, (∅ : V)]).mpr rfl
  | hole σ => exact exists_hf_boundedInternalSetBoundRenameWitness σ hp
  | neg a ih =>
      obtain ⟨A, hA, hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨B, hB, hNeg⟩ := exists_hf_boundedInternalSetNegContainerWitness hc
      obtain ⟨W, hW, hcW, _hcW, hAW, hBW⟩ := exists_hf_support_with_two_values hc hc hA hB
      refine ⟨W, hW, (eval_boundedInternalSetFormulaTemplateBody_neg_iff a ![_, p, W]).mpr ?_⟩
      exact ⟨a.nativeValue p, hcW, boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild,
        boundedInternalSetNegContainerWitness_mono_support hBW hNeg⟩
  | and a b ihA ihB =>
      obtain ⟨A, hA, hChildA⟩ := ihA
      obtain ⟨B, hB, hChildB⟩ := ihB
      obtain ⟨W, hW, hcW, hdW, hAW, hBW⟩ := exists_hf_support_with_two_values
        (a.formula hp).mem_cumulativeHierarchy_omega
          (b.formula hp).mem_cumulativeHierarchy_omega hA hB
      refine ⟨W, hW, (eval_boundedInternalSetFormulaTemplateBody_and_iff a b ![_, p, W]).mpr ?_⟩
      exact ⟨a.nativeValue p, hcW, b.nativeValue p, hdW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChildA,
        boundedInternalSetFormulaTemplateBody_mono_support b hBW hChildB, rfl⟩
  | or a b ihA ihB =>
      obtain ⟨A, hA, hChildA⟩ := ihA
      obtain ⟨B, hB, hChildB⟩ := ihB
      obtain ⟨W, hW, hcW, hdW, hAW, hBW⟩ := exists_hf_support_with_two_values
        (a.formula hp).mem_cumulativeHierarchy_omega
          (b.formula hp).mem_cumulativeHierarchy_omega hA hB
      refine ⟨W, hW, (eval_boundedInternalSetFormulaTemplateBody_or_iff a b ![_, p, W]).mpr ?_⟩
      exact ⟨a.nativeValue p, hcW, b.nativeValue p, hdW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChildA,
        boundedInternalSetFormulaTemplateBody_mono_support b hBW hChildB, rfl⟩
  | all a ih =>
      obtain ⟨A, hA, hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨W, hW, hcW, _hcW, hAW, _hAW⟩ := exists_hf_support_with_two_values hc hc hA hA
      refine ⟨W, hW, (eval_boundedInternalSetFormulaTemplateBody_all_iff a ![_, p, W]).mpr ?_⟩
      exact ⟨a.nativeValue p, hcW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild, rfl⟩
  | exs a ih =>
      obtain ⟨A, hA, hChild⟩ := ih
      have hc := (a.formula hp).mem_cumulativeHierarchy_omega
      obtain ⟨W, hW, hcW, _hcW, hAW, _hAW⟩ := exists_hf_support_with_two_values hc hc hA hA
      refine ⟨W, hW, (eval_boundedInternalSetFormulaTemplateBody_exs_iff a ![_, p, W]).mpr ?_⟩
      exact ⟨a.nativeValue p, hcW,
        boundedInternalSetFormulaTemplateBody_mono_support a hAW hChild, rfl⟩

theorem exists_hf_boundedInternalSetFormulaTemplateWitness {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![a.nativeValue p, p, W] (boundedInternalSetFormulaTemplateWitness a) := by
  obtain ⟨A, hA, hParse⟩ := exists_hf_boundedInternalSetNaturalFreeFormulaWitness n hp
  obtain ⟨B, hB, hBody⟩ := exists_hf_boundedInternalSetFormulaTemplateBody a hp
  let W : V := A ∪ B
  have hAW : A ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inl hx)
  have hBW : B ⊆ W := fun x hx ↦ mem_union_iff.mpr (.inr hx)
  exact ⟨W, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB,
    (eval_boundedInternalSetFormulaTemplateWitness_iff a ![_, p, W]).mpr
      ⟨boundedInternalSetNaturalFreeFormulaWitness_mono_support n hAW hParse,
        boundedInternalSetFormulaTemplateBody_mono_support a hBW hBody⟩⟩

@[simp] theorem eval_internalSetFormulaTemplateCertificateGraph_iff {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) (e : Fin 2 → V) :
    V ⊧/e (internalSetFormulaTemplateCertificateGraph a) ↔
      IsInternalSetFormula (ω : V) (n : V) (e 1) ∧ e 0 = a.nativeValue (e 1) := by
  have hEval : V ⊧/e (internalSetFormulaTemplateCertificateGraph a) ↔
      ∃ W, V ⊧/![e 0, e 1, W] (boundedInternalSetFormulaTemplateWitness a) := by
    simp [-Defined.eval_iff, internalSetFormulaTemplateCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨W, hAccept⟩
    exact boundedInternalSetFormulaTemplateWitness_sound a hAccept
  · rintro ⟨hp, hy⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetFormulaTemplateWitness a hp
    exact ⟨W, hy.symm ▸ hAccept⟩

instance internalSetFormulaTemplateCertificateGraph.defined {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) :
    ℒₛₑₜ-relation[V] (fun y p ↦ IsInternalSetFormula (ω : V) (n : V) p ∧ y = a.nativeValue p)
      via internalSetFormulaTemplateCertificateGraph a :=
  ⟨eval_internalSetFormulaTemplateCertificateGraph_iff a⟩

theorem eval_internalSetFormulaTemplateCertificateGraph_iff_original {n m : ℕ}
    (a : InternalSetFormulaTemplate n m) {y p : V} (hp : IsInternalSetFormula (ω : V) (n : V) p) :
    V ⊧/![y, p] (internalSetFormulaTemplateCertificateGraph a) ↔ V ⊧/![y, p] a.dfn := by simp [hp]
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNameConstructorsBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- The empty name is a fixed literal set-code expression. -/
def boundedInternalSetEmptyName : Semisentence ℒₛₑₜ 1 :=
  boundedSetCodeExpr (setFormulaCodeExpr isEmpty)

theorem boundedInternalSetEmptyName_membershipBounded :
    IsMembershipBounded boundedInternalSetEmptyName :=
  boundedSetCodeExpr_membershipBounded _

/-- One common support contains the fixed relation code, its graph-call
results and the one intermediate conjunction. Every quantifier here is
a literal membership bound. Arguments are y, a, C. -/
def boundedInternalSetSuccNameWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4 (membershipBex #5
    (boundedSetCodeExprGraph (setFormulaCodeExpr isSucc) #3 ⋏
      boundedInternalSetClosedGraphCallGraph (n := 1) (m := 2) ![0] #2 #5 #6 ⋏
      boundedInternalSetClosedGraphCallGraph (n := 2) (m := 2) ![1, 0] #1 #3 #6 ⋏
      boundedInternalSetAndGraph #0 #2 #1 ⋏ boundedInternalSetExsGraph #4 #0))))

theorem boundedInternalSetSuccNameWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetSuccNameWitness :=
  .bex #2 (.bex #3 (.bex #4 (.bex #5
    (.and (boundedSetCodeExprGraph_membershipBounded _ _)
      (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
          (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
            (boundedInternalSetExsGraph_membershipBounded _ _))))))))

/-- A single constructor scheme covers pair names and insertion names;
only the fixed output-first binary relation is varied. Arguments y, a, b, C.
Seven auxiliaries encode the literal host AST, including both existential
binders and all three graph-call wrappers. -/
def boundedInternalSetBinaryNameWitness (r : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 4 :=
  membershipBex #3 (membershipBex #4 (membershipBex #5 (membershipBex #6
    (membershipBex #7 (membershipBex #8 (membershipBex #9
      (boundedSetCodeExprGraph (setFormulaCodeExpr r) #6 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 1) (m := 3) ![1] #5 #8 #10 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 1) (m := 3) ![0] #4 #9 #10 ⋏
        boundedInternalSetClosedGraphCallGraph (n := 3) (m := 3) ![2, 1, 0] #3 #6 #10 ⋏
        boundedInternalSetAndGraph #2 #4 #3 ⋏
        boundedInternalSetAndGraph #1 #5 #2 ⋏
        boundedInternalSetExsGraph #0 #1 ⋏ boundedInternalSetExsGraph #7 #0)))))))

theorem boundedInternalSetBinaryNameWitness_membershipBounded
    (r : Semisentence ℒₛₑₜ 3) : IsMembershipBounded (boundedInternalSetBinaryNameWitness r) :=
  .bex #3 (.bex #4 (.bex #5 (.bex #6 (.bex #7 (.bex #8 (.bex #9
    (.and (boundedSetCodeExprGraph_membershipBounded _ _)
      (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
        (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
          (.and (boundedInternalSetClosedGraphCallGraph_membershipBounded _ _ _ _)
            (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
              (.and (boundedInternalSetAndGraph_membershipBounded _ _ _)
                (.and (boundedInternalSetExsGraph_membershipBounded _ _)
                  (boundedInternalSetExsGraph_membershipBounded _ _))))))))))))))

def internalSetSuccNameCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetSuccNameWitness.subst ![#1, #2, #0]

def internalSetBinaryNameCertificateGraph (r : Semisentence ℒₛₑₜ 3) :
    Semisentence ℒₛₑₜ 3 :=
  ∃¹ (boundedInternalSetBinaryNameWitness r).subst ![#1, #2, #3, #0]

def internalSetPairNameCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetBinaryNameCertificateGraph kpair.dfn

def internalSetInsertNameCertificateGraph : Semisentence ℒₛₑₜ 3 :=
  internalSetBinaryNameCertificateGraph isInsert

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- This native expression is shared by the two existing binary-name
constructors, without changing either original total function. -/
noncomputable def internalSetBinaryNameOf (r : Semisentence ℒₛₑₜ 3) (a b : V) : V :=
  internalSetExs (internalSetExs (internalSetAnd
    (internalSetClosedGraphCall (n := 1) (m := 3) ![1] a)
    (internalSetAnd
      (internalSetClosedGraphCall (n := 1) (m := 3) ![0] b)
      (internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
        (SetSyntaxQuotation.quoteSetSemisentence r)))))

@[simp] theorem eval_boundedInternalSetEmptyName_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetEmptyName ↔ e 0 = internalSetEmptyName := by
  simp [boundedInternalSetEmptyName, internalSetEmptyName]

instance boundedInternalSetEmptyName.defined :
    ℒₛₑₜ-function₀[V] (internalSetEmptyName : V) via boundedInternalSetEmptyName :=
  ⟨eval_boundedInternalSetEmptyName_iff⟩

theorem eval_boundedInternalSetSuccNameWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetSuccNameWitness ↔
      ∃ q ∈ e 2, ∃ a ∈ e 2, ∃ r ∈ e 2, ∃ b ∈ e 2,
        q = SetSyntaxQuotation.quoteSetSemisentence isSucc ∧
        (V ⊧/![a, e 1, e 2] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 2) ![0])) ∧
        (V ⊧/![r, q, e 2] (boundedInternalSetClosedGraphCallWitness (n := 2) (m := 2) ![1, 0])) ∧
        b = internalSetAnd a r ∧ e 0 = internalSetExs b := by
  simp [boundedInternalSetSuccNameWitness, eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetClosedGraphCallGraph_iff, eval_boundedInternalSetAndGraph_iff,
    eval_boundedInternalSetExsGraph_iff, -Defined.eval_iff]

theorem eval_boundedInternalSetBinaryNameWitness_iff
    (r : Semisentence ℒₛₑₜ 3) (e : Fin 4 → V) :
    V ⊧/e (boundedInternalSetBinaryNameWitness r) ↔
      ∃ q ∈ e 3, ∃ a ∈ e 3, ∃ b ∈ e 3, ∃ c ∈ e 3,
        ∃ i ∈ e 3, ∃ o ∈ e 3, ∃ x ∈ e 3,
          q = SetSyntaxQuotation.quoteSetSemisentence r ∧
          (V ⊧/![a, e 1, e 3] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![1])) ∧
          (V ⊧/![b, e 2, e 3] (boundedInternalSetClosedGraphCallWitness (n := 1) (m := 3) ![0])) ∧
          (V ⊧/![c, q, e 3] (boundedInternalSetClosedGraphCallWitness (n := 3) (m := 3) ![2, 1,
            0])) ∧
          i = internalSetAnd b c ∧ o = internalSetAnd a i ∧
          x = internalSetExs o ∧ e 0 = internalSetExs x := by
  simp [boundedInternalSetBinaryNameWitness, eval_boundedSetCodeExprGraph_iff,
    eval_boundedInternalSetClosedGraphCallGraph_iff, eval_boundedInternalSetAndGraph_iff,
    eval_boundedInternalSetExsGraph_iff, -Defined.eval_iff]

theorem boundedInternalSetSuccNameWitness_sound {y a C : V}
    (h : V ⊧/![y, a, C] boundedInternalSetSuccNameWitness) :
    a ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetSuccName a := by
  have hSem := (eval_boundedInternalSetSuccNameWitness_iff _).mp h
  obtain ⟨q, _hq, c, _hc, r, _hr, b, _hb, rfl, hc, hr, rfl, rfl⟩ := hSem
  obtain ⟨ha, hcEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hc
  obtain ⟨_hq, hrEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hr
  change c = internalSetClosedGraphCall (n := 1) (m := 2) ![0] a at hcEq
  change r = internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0]
    (SetSyntaxQuotation.quoteSetSemisentence isSucc) at hrEq
  exact ⟨ha, by simp only [internalSetSuccName, hcEq, hrEq]⟩

theorem boundedInternalSetBinaryNameWitness_sound {r : Semisentence ℒₛₑₜ 3}
    {y a b C : V} (h : V ⊧/![y, a, b, C] (boundedInternalSetBinaryNameWitness r)) :
    a ∈ cumulativeHierarchy (ω : V) ∧ b ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetBinaryNameOf r a b := by
  have hSem := (eval_boundedInternalSetBinaryNameWitness_iff _ _).mp h
  obtain ⟨q, _hq, ca, _ha, cb, _hb, cq, _hc, i, _hi, o, _ho, x, _hx, rfl, ha, hb, hq, rfl, rfl,
    rfl, rfl⟩ := hSem
  obtain ⟨ha, hcaEq⟩ := boundedInternalSetClosedGraphCallWitness_sound ha
  obtain ⟨hb, hcbEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hb
  obtain ⟨_hq, hcqEq⟩ := boundedInternalSetClosedGraphCallWitness_sound hq
  change ca = internalSetClosedGraphCall (n := 1) (m := 3) ![1] a at hcaEq
  change cb = internalSetClosedGraphCall (n := 1) (m := 3) ![0] b at hcbEq
  change cq = internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0]
    (SetSyntaxQuotation.quoteSetSemisentence r) at hcqEq
  exact ⟨ha, hb, by simp only [internalSetBinaryNameOf, hcaEq, hcbEq, hcqEq]⟩

theorem exists_hf_boundedInternalSetSuccNameWitness {a : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetSuccName a, a, C] boundedInternalSetSuccNameWitness := by
  let q : V := SetSyntaxQuotation.quoteSetSemisentence isSucc
  let ca : V := internalSetClosedGraphCall (n := 1) (m := 2) ![0] a
  let cq : V := internalSetClosedGraphCall (n := 2) (m := 2) ![1, 0] q
  let b := internalSetAnd ca cq
  have hq : q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [q, value_setFormulaCodeExpr] using
      (setFormulaCodeExpr isSucc).value_mem_cumulativeHierarchy_omega (V := V)
  obtain ⟨A, hA, hca⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m :=
    2) ![0] ha
  obtain ⟨B, hB, hcq⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 2) (m :=
    2) ![1, 0] hq
  have hcaHF : ca ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  have hcqHF : cq ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hq
  have hb : b ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcaHF hcqHF
  let C := insert q (insert ca (insert cq (insert b (A ∪ B))))
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcaHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcqHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hb
            (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB))))
  have hAC : A ⊆ C := by intro z hz; simp [C, hz]
  have hBC : B ⊆ C := by intro z hz; simp [C, hz]
  refine ⟨C, hC, (eval_boundedInternalSetSuccNameWitness_iff _).mpr ?_⟩
  exact ⟨q, by simp [C], ca, by simp [C], cq, by simp [C], b, by simp [C], rfl,
    boundedInternalSetClosedGraphCallWitness_mono_support hAC hca,
    boundedInternalSetClosedGraphCallWitness_mono_support hBC hcq, rfl, rfl⟩

theorem exists_hf_boundedInternalSetBinaryNameWitness (r : Semisentence ℒₛₑₜ 3)
    {a b : V} (ha : a ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetBinaryNameOf r a b, a, b, C] (boundedInternalSetBinaryNameWitness r) := by
  let q : V := SetSyntaxQuotation.quoteSetSemisentence r
  let ca : V := internalSetClosedGraphCall (n := 1) (m := 3) ![1] a
  let cb : V := internalSetClosedGraphCall (n := 1) (m := 3) ![0] b
  let cq : V := internalSetClosedGraphCall (n := 3) (m := 3) ![2, 1, 0] q
  let i := internalSetAnd cb cq
  let o := internalSetAnd ca i
  let x := internalSetExs o
  have hq : q ∈ cumulativeHierarchy (ω : V) := by
    simpa only [q, value_setFormulaCodeExpr] using
      (setFormulaCodeExpr r).value_mem_cumulativeHierarchy_omega (V := V)
  obtain ⟨A, hA, hca⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m :=
    3) ![1] ha
  obtain ⟨B, hB, hcb⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 1) (m :=
    3) ![0] hb
  obtain ⟨R, hR, hcq⟩ := exists_hf_boundedInternalSetClosedGraphCallWitness (n := 3) (m :=
    3) ![2, 1, 0] hq
  have hcaHF : ca ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  have hcbHF : cb ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hb
  have hcqHF : cq ∈ cumulativeHierarchy (ω : V) :=
    internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hq
  have hi : i ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcbHF hcqHF
  have ho : o ∈ cumulativeHierarchy (ω : V) :=
    internalSetAnd_mem_cumulativeHierarchy_omega hcaHF hi
  have hx : x ∈ cumulativeHierarchy (ω : V) :=
    internalSetExs_mem_cumulativeHierarchy_omega ho
  let C := insert q (insert ca (insert cb (insert cq (insert i (insert o (insert x
    ((A ∪ B) ∪ R)))))))
  have hC : C ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hq
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcaHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcbHF
          (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hcqHF
            (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hi
              (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy ho
                (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hx
                  (isLimitOrdinal_omega.union_mem_cumulativeHierarchy
                    (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA hB) hR)))))))
  have hAC : A ⊆ C := by intro z hz; simp [C, hz]
  have hBC : B ⊆ C := by intro z hz; simp [C, hz]
  have hRC : R ⊆ C := by intro z hz; simp [C, hz]
  refine ⟨C, hC, (eval_boundedInternalSetBinaryNameWitness_iff _ _).mpr ?_⟩
  exact ⟨q, by simp [C], ca, by simp [C], cb, by simp [C], cq, by simp [C],
    i, by simp [C], o, by simp [C], x, by simp [C], rfl,
    boundedInternalSetClosedGraphCallWitness_mono_support hAC hca,
    boundedInternalSetClosedGraphCallWitness_mono_support hBC hcb,
    boundedInternalSetClosedGraphCallWitness_mono_support hRC hcq, rfl, rfl, rfl, rfl⟩

@[simp] theorem eval_internalSetSuccNameCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetSuccNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 0 = internalSetSuccName (e 1) := by
  have hRaw : V ⊧/e internalSetSuccNameCertificateGraph ↔
      ∃ C, V ⊧/![e 0, e 1, C] boundedInternalSetSuccNameWitness := by
    simp [internalSetSuccNameCertificateGraph]
  rw [hRaw]
  constructor
  · rintro ⟨C, h⟩
    exact boundedInternalSetSuccNameWitness_sound h
  · rintro ⟨ha, hy⟩
    obtain ⟨C, _hC, h⟩ := exists_hf_boundedInternalSetSuccNameWitness ha
    exact ⟨C, hy.symm ▸ h⟩

@[simp] theorem eval_internalSetBinaryNameCertificateGraph_iff
    (r : Semisentence ℒₛₑₜ 3) (e : Fin 3 → V) :
    V ⊧/e (internalSetBinaryNameCertificateGraph r) ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetBinaryNameOf r (e 1) (e 2) := by
  have hRaw : V ⊧/e (internalSetBinaryNameCertificateGraph r) ↔
      ∃ C, V ⊧/![e 0, e 1, e 2, C] (boundedInternalSetBinaryNameWitness r) := by
    simp [internalSetBinaryNameCertificateGraph, -Defined.eval_iff]
  rw [hRaw]
  constructor
  · rintro ⟨C, h⟩
    exact boundedInternalSetBinaryNameWitness_sound h
  · rintro ⟨ha, hb, hy⟩
    obtain ⟨C, _hC, h⟩ := exists_hf_boundedInternalSetBinaryNameWitness r ha hb
    exact ⟨C, hy.symm ▸ h⟩

@[simp] theorem eval_internalSetPairNameCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetPairNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetPairName (e 1) (e 2) :=
  eval_internalSetBinaryNameCertificateGraph_iff kpair.dfn e

@[simp] theorem eval_internalSetInsertNameCertificateGraph_iff (e : Fin 3 → V) :
    V ⊧/e internalSetInsertNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        e 0 = internalSetInsertName (e 1) (e 2) :=
  eval_internalSetBinaryNameCertificateGraph_iff isInsert e

instance internalSetSuccNameCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun y a ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      y = internalSetSuccName a) via internalSetSuccNameCertificateGraph :=
  ⟨eval_internalSetSuccNameCertificateGraph_iff⟩

instance internalSetBinaryNameCertificateGraph.defined (r : Semisentence ℒₛₑₜ 3) :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetBinaryNameOf r a b)
        via internalSetBinaryNameCertificateGraph r :=
  ⟨eval_internalSetBinaryNameCertificateGraph_iff r⟩

instance internalSetPairNameCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetPairName a b)
        via internalSetPairNameCertificateGraph :=
  ⟨eval_internalSetPairNameCertificateGraph_iff⟩

instance internalSetInsertNameCertificateGraph.defined :
    ℒₛₑₜ-relation₃[V] (fun y a b ↦ a ∈ cumulativeHierarchy (ω : V) ∧
      b ∈ cumulativeHierarchy (ω : V) ∧ y = internalSetInsertName a b)
        via internalSetInsertNameCertificateGraph :=
  ⟨eval_internalSetInsertNameCertificateGraph_iff⟩

theorem eval_internalSetSuccNameCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetSuccNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ V ⊧/e internalSetSuccName.dfn := by simp

theorem eval_internalSetPairNameCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetPairNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        V ⊧/e internalSetPairName.dfn := by simp

theorem eval_internalSetInsertNameCertificateGraph_iff_original (e : Fin 3 → V) :
    V ⊧/e internalSetInsertNameCertificateGraph ↔
      e 1 ∈ cumulativeHierarchy (ω : V) ∧ e 2 ∈ cumulativeHierarchy (ω : V) ∧
        V ⊧/e internalSetInsertName.dfn := by simp

theorem internalSetSuccName_mem_cumulativeHierarchy_omega {a : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) :
    internalSetSuccName a ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetSuccName
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetAnd_mem_cumulativeHierarchy_omega
  · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  · apply internalSetClosedGraphCall_mem_cumulativeHierarchy_omega
    simpa only [value_setFormulaCodeExpr] using
      (setFormulaCodeExpr isSucc).value_mem_cumulativeHierarchy_omega (V := V)

theorem internalSetBinaryNameOf_mem_cumulativeHierarchy_omega
    (r : Semisentence ℒₛₑₜ 3) {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetBinaryNameOf r a b ∈ cumulativeHierarchy (ω : V) := by
  unfold internalSetBinaryNameOf
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetExs_mem_cumulativeHierarchy_omega
  apply internalSetAnd_mem_cumulativeHierarchy_omega
  · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ ha
  · apply internalSetAnd_mem_cumulativeHierarchy_omega
    · exact internalSetClosedGraphCall_mem_cumulativeHierarchy_omega _ hb
    · apply internalSetClosedGraphCall_mem_cumulativeHierarchy_omega
      simpa only [value_setFormulaCodeExpr] using
        (setFormulaCodeExpr r).value_mem_cumulativeHierarchy_omega (V := V)

theorem internalSetPairName_mem_cumulativeHierarchy_omega {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetPairName a b ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryNameOf_mem_cumulativeHierarchy_omega kpair.dfn ha hb

theorem internalSetInsertName_mem_cumulativeHierarchy_omega {a b : V}
    (ha : a ∈ cumulativeHierarchy (ω : V)) (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetInsertName a b ∈ cumulativeHierarchy (ω : V) :=
  internalSetBinaryNameOf_mem_cumulativeHierarchy_omega isInsert ha hb
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetUnivClosureBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Exact native universal closure. Arguments q,p,W. The least free
bound, rather than an arbitrary sufficient bound, determines both the
free-name substitution and the number of universal quantifiers. -/
def boundedInternalSetUnivClosureWitness : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (membershipBex #3 (membershipBex #4
    (boundedNumeralGraph 0 #2 ⋏
      (boundedInternalSetLeastFreeBoundWitness.subst ![#2, #4, #1, #5] ⋏
        (boundedInternalSetFreeClosureBodyWitness.subst ![#0, #4, #1, #5] ⋏
          boundedInternalSetAllClosureWitness.subst ![#3, #0, #1, #5])))))

theorem boundedInternalSetUnivClosureWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetUnivClosureWitness :=
  .bex #2 (.bex #3 (.bex #4
    (.and (boundedNumeralGraph_membershipBounded _ _)
      (.and (boundedInternalSetLeastFreeBoundWitness_membershipBounded.subst _)
        (.and (boundedInternalSetFreeClosureBodyWitness_membershipBounded.subst _)
          (boundedInternalSetAllClosureWitness_membershipBounded.subst _))))))

/-- Only the leading common-container quantifier is unbounded. -/
def internalSetUnivClosureCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetUnivClosureWitness.subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedInternalSetUnivClosureWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetUnivClosureWitness ↔
      ∃ z ∈ e 2, ∃ k ∈ e 2, ∃ t ∈ e 2, z = ∅ ∧
        (V ⊧/![z, e 1, k, e 2] boundedInternalSetLeastFreeBoundWitness) ∧
        (V ⊧/![t, e 1, k, e 2] boundedInternalSetFreeClosureBodyWitness) ∧
        V ⊧/![e 0, t, k, e 2] boundedInternalSetAllClosureWitness := by
  simp [-Defined.eval_iff, boundedInternalSetUnivClosureWitness,
    eval_boundedNumeralGraph_iff, zero_def]

theorem boundedInternalSetUnivClosureWitness_mono_support {q p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![q, p, W] boundedInternalSetUnivClosureWitness) :
    V ⊧/![q, p, D] boundedInternalSetUnivClosureWitness := by
  obtain ⟨z, hz, k, hk, t, ht, hZero, hLeast, hBody, hAll⟩ :=
    (eval_boundedInternalSetUnivClosureWitness_iff ![q, p, W]).mp h
  exact (eval_boundedInternalSetUnivClosureWitness_iff ![q, p, D]).mpr
    ⟨z, hWD _ hz, k, hWD _ hk, t, hWD _ ht, hZero,
      boundedInternalSetLeastFreeBoundWitness_mono_support hWD hLeast,
      boundedInternalSetFreeClosureBodyWitness_mono_support hWD hBody,
      boundedInternalSetAllClosureWitness_mono_support hWD hAll⟩

theorem boundedInternalSetUnivClosureWitness_sound {q p W : V}
    (h : V ⊧/![q, p, W] boundedInternalSetUnivClosureWitness) :
    IsInternalSetUnivClosure q p := by
  obtain ⟨z, _hz, k, _hk, t, _ht, hZero, hLeast, hBody, hAll⟩ :=
    (eval_boundedInternalSetUnivClosureWitness_iff ![q, p, W]).mp h
  have hk : IsInternalSetLeastFreeBound (0 : V) p k := by
    have hL : IsInternalSetLeastFreeBound z p k :=
      boundedInternalSetLeastFreeBoundWitness_sound hLeast
    simpa only [hZero, zero_def] using hL
  have hBodyEq : t = internalSetFreeClosureBody p k :=
    (boundedInternalSetFreeClosureBodyWitness_sound hBody).2.2
  have hAllEq : q = internalSetAllClosure t k :=
    (boundedInternalSetAllClosureWitness_sound hAll).2.2
  exact ⟨k, hk, by simpa only [hBodyEq] using hAllEq⟩

/-- All native universal closures admit HF certificates. The source may
be internally nonstandard; only the finitely many kinds of auxiliary
objects, not its syntax or its native closure depth, are listed here. -/
theorem exists_hf_boundedInternalSetUnivClosureWitness {q p : V}
    (hq : IsInternalSetUnivClosure q p) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![q, p, W] boundedInternalSetUnivClosureWitness := by
  obtain ⟨k, hk, rfl⟩ := hq
  have hpHF := hk.2.1.mem_cumulativeHierarchy_omega_of_free_subset
    (IsOrdinal.ω.transitive k hk.1)
  have hkHF := mem_cumulativeHierarchy_omega_of_mem_omega hk.1
  let t : V := internalSetFreeClosureBody p k
  have htHF : t ∈ cumulativeHierarchy (ω : V) :=
    internalSetFreeClosureBody_mem_cumulativeHierarchy_omega hpHF hkHF
  obtain ⟨A, hA, hLeast⟩ := exists_hf_boundedInternalSetLeastFreeBoundWitness hk
  obtain ⟨B, hB, hBody⟩ := exists_hf_boundedInternalSetFreeClosureBodyWitness hpHF hkHF
  obtain ⟨C, hC, hAll⟩ := exists_hf_boundedInternalSetAllClosureWitness htHF hk.1
  let W : V := insert (0 : V) (insert k (insert t (A ∪ (B ∪ C))))
  have hW : W ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.insert_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hkHF
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy htHF
          (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hA
            (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hB hC))))
  have hAW : A ⊆ W := fun x hx ↦ by simp [W, hx]
  have hBW : B ⊆ W := fun x hx ↦ by simp [W, hx]
  have hCW : C ⊆ W := fun x hx ↦ by simp [W, hx]
  refine ⟨W, hW, (eval_boundedInternalSetUnivClosureWitness_iff
    ![internalSetAllClosure t k, p, W]).mpr
    ⟨0, by simp [W], k, by simp [W], t, by simp [W], by simp [zero_def], ?_, ?_, ?_⟩⟩
  · exact boundedInternalSetLeastFreeBoundWitness_mono_support hAW hLeast
  · exact boundedInternalSetFreeClosureBodyWitness_mono_support hBW hBody
  · exact boundedInternalSetAllClosureWitness_mono_support hCW hAll

@[simp] theorem eval_internalSetUnivClosureCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetUnivClosureCertificateGraph ↔
      IsInternalSetUnivClosure (e 0) (e 1) := by
  have hEval : V ⊧/e internalSetUnivClosureCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, W] boundedInternalSetUnivClosureWitness := by
    simp [-Defined.eval_iff, internalSetUnivClosureCertificateGraph]
  rw [hEval]
  exact ⟨fun ⟨_W, h⟩ ↦ boundedInternalSetUnivClosureWitness_sound h,
    fun h ↦ by obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetUnivClosureWitness h
               exact ⟨W, hAccept⟩⟩

instance internalSetUnivClosureCertificateGraph.defined :
    ℒₛₑₜ-relation[V] IsInternalSetUnivClosure via internalSetUnivClosureCertificateGraph :=
  ⟨eval_internalSetUnivClosureCertificateGraph_iff⟩

theorem eval_internalSetUnivClosureCertificateGraph_iff_original (e : Fin 2 → V) :
    V ⊧/e internalSetUnivClosureCertificateGraph ↔ V ⊧/e IsInternalSetUnivClosure.dfn := by simp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetShiftSequentBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Two-sided finite image checking, with arguments Δ,Γ,W. The source
sequent and every actual formula shift use the same supplied support.
Neither that support nor the candidate output is assumed HF. -/
def boundedInternalSetShiftSequentWitness : Semisentence ℒₛₑₜ 3 :=
  boundedInternalSetSequentContainerWitness.subst ![#1, #2] ⋏
    (membershipBall #0 (membershipBex #2
      (boundedInternalSetSyntacticShiftWitness.subst ![#1, #0, #4])) ⋏
      membershipBall #1 (membershipBex #1
        (boundedInternalSetSyntacticShiftWitness.subst ![#0, #1, #4])))

theorem boundedInternalSetShiftSequentWitness_membershipBounded :
    IsMembershipBounded boundedInternalSetShiftSequentWitness :=
  .and (boundedInternalSetSequentContainerWitness_membershipBounded.subst _)
    (.and (.ball #0 (.bex #2 (boundedInternalSetSyntacticShiftWitness_membershipBounded.subst _)))
      (.ball #1 (.bex #1 (boundedInternalSetSyntacticShiftWitness_membershipBounded.subst _))))

/-- Only the outer common support is unbounded. This is a guarded graph
on genuine native sequents, not a replacement off their domain. -/
def internalSetShiftSequentCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ boundedInternalSetShiftSequentWitness.subst ![#1, #2, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_boundedInternalSetShiftSequentWitness_iff (e : Fin 3 → V) :
    V ⊧/e boundedInternalSetShiftSequentWitness ↔
      (V ⊧/![e 1, e 2] boundedInternalSetSequentContainerWitness) ∧
        (∀ q ∈ e 0, ∃ p ∈ e 1, V ⊧/![q, p, e 2] boundedInternalSetSyntacticShiftWitness) ∧
          ∀ p ∈ e 1, ∃ q ∈ e 0, V ⊧/![q, p, e 2] boundedInternalSetSyntacticShiftWitness := by
  simp [-Defined.eval_iff, boundedInternalSetShiftSequentWitness,
    -eval_boundedInternalSetSyntacticShiftWitness_iff]

theorem boundedInternalSetSyntacticShiftWitness_mono_support {y p W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![y, p, W] boundedInternalSetSyntacticShiftWitness) :
    V ⊧/![y, p, D] boundedInternalSetSyntacticShiftWitness := by
  apply (eval_boundedInternalSetSyntacticShiftWitness_iff _).mpr
  exact boundedInternalSetSyntacticOperationWitness_mono_support .shift hWD
    ((eval_boundedInternalSetSyntacticShiftWitness_iff _).mp h)

theorem boundedInternalSetShiftSequentWitness_mono_support {Δ Γ W D : V}
    (hWD : W ⊆ D) (h : V ⊧/![Δ, Γ, W] boundedInternalSetShiftSequentWitness) :
    V ⊧/![Δ, Γ, D] boundedInternalSetShiftSequentWitness := by
  obtain ⟨hΓ, hForward, hBackward⟩ := (eval_boundedInternalSetShiftSequentWitness_iff _).mp h
  refine (eval_boundedInternalSetShiftSequentWitness_iff _).mpr
    ⟨boundedInternalSetSequentContainerWitness_mono_support hWD hΓ, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, hShift⟩ := hForward q hq
    exact ⟨p, hp, boundedInternalSetSyntacticShiftWitness_mono_support hWD hShift⟩
  · intro p hp
    obtain ⟨q, hq, hShift⟩ := hBackward p hp
    exact ⟨q, hq, boundedInternalSetSyntacticShiftWitness_mono_support hWD hShift⟩

/-- The image equations force the output exactly, even for raw supports. -/
theorem boundedInternalSetShiftSequentWitness_sound {Δ Γ W : V}
    (h : V ⊧/![Δ, Γ, W] boundedInternalSetShiftSequentWitness) :
    IsInternalSetSequent Γ ∧ Δ = internalSetShiftSequent Γ := by
  obtain ⟨hΓ, hForward, hBackward⟩ := (eval_boundedInternalSetShiftSequentWitness_iff _).mp h
  refine ⟨boundedInternalSetSequentContainerWitness_sound hΓ, mem_ext_iff.mpr ?_⟩
  intro q
  constructor
  · intro hq
    obtain ⟨p, hp, hShift⟩ := hForward q hq
    exact mem_internalSetShiftSequent.mpr ⟨p, hp,
      (boundedInternalSetSyntacticShiftWitness_sound hShift).2⟩
  · intro hq
    obtain ⟨p, hp, hEq⟩ := mem_internalSetShiftSequent.mp hq
    obtain ⟨r, hr, hShift⟩ := hBackward p hp
    have hrEq := (boundedInternalSetSyntacticShiftWitness_sound hShift).2
    exact hrEq.trans hEq.symm ▸ hr

theorem boundedInternalSetShiftSequentWitness_output_sequent {Δ Γ W : V}
    (h : V ⊧/![Δ, Γ, W] boundedInternalSetShiftSequentWitness) : IsInternalSetSequent Δ := by
  obtain ⟨hΓ, hΔ⟩ := boundedInternalSetShiftSequentWitness_sound h
  exact hΔ.symm ▸ hΓ.shift

private theorem shift_witness_family_definable :
    ℒₛₑₜ-relation[V] (fun p W ↦
      V ⊧/![internalSetSyntacticShift p, p, W] boundedInternalSetSyntacticShiftWitness) := by
  have hφ : Defined (fun e : Fin 3 → V ↦ V ⊧/e boundedInternalSetSyntacticShiftWitness)
      boundedInternalSetSyntacticShiftWitness := ⟨fun _ ↦ Iff.rfl⟩
  have ha : ∀ i : Fin 3, Language.DefinableFunction ℒₛₑₜ
      (fun v : Fin 2 → V ↦ (![internalSetSyntacticShift (v 0), v 0, v 1] : Fin 3 → V) i) := by
    simp only [Fin.forall_fin_succ]
    exact ⟨Language.DefinableFunction₁.comp (F := internalSetSyntacticShift)
      (Language.DefinableFunction.projection 0), Language.DefinableFunction.projection 0,
        Language.DefinableFunction.projection 1, fun i ↦ Fin.elim0 i⟩
  exact Language.Definable.substitution hφ.to_definable ha

/-- One common HF support serves every formula of an internally finite
sequent. The finite selection theorem is native ZF, not external choice
over the possibly nonstandard number of formula codes. -/
theorem IsInternalSetSequent.exists_hf_common_shift_support {Γ : V}
    (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      (V ⊧/![Γ, W] boundedInternalSetSequentContainerWitness) ∧
        ∀ p ∈ Γ, V ⊧/![internalSetSyntacticShift p, p,
          W] boundedInternalSetSyntacticShiftWitness := by
  obtain ⟨S, hS, hParse⟩ := hΓ.exists_hf_bounded_certificate
  obtain ⟨W, hW, hSW, hAll⟩ := exists_hf_common_support_extending
    (fun p W ↦ V ⊧/![internalSetSyntacticShift p, p, W] boundedInternalSetSyntacticShiftWitness)
    shift_witness_family_definable hΓ.1 hS
    (fun _ _ _ _ hCD hAccept ↦ boundedInternalSetSyntacticShiftWitness_mono_support hCD hAccept)
    (fun p hp ↦ exists_hf_boundedInternalSetSyntacticShiftWitness (hΓ.2 p hp))
  exact ⟨W, hW, boundedInternalSetSequentContainerWitness_mono_support hSW hParse, hAll⟩

theorem exists_hf_boundedInternalSetShiftSequentWitness {Γ : V} (hΓ : IsInternalSetSequent Γ) :
    ∃ W ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetShiftSequent Γ, Γ, W] boundedInternalSetShiftSequentWitness := by
  obtain ⟨W, hW, hParse, hAll⟩ := hΓ.exists_hf_common_shift_support
  refine ⟨W, hW, (eval_boundedInternalSetShiftSequentWitness_iff _).mpr ⟨hParse, ?_, ?_⟩⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_internalSetShiftSequent.mp hq
    exact ⟨p, hp, hAll p hp⟩
  · intro p hp
    exact ⟨internalSetSyntacticShift p, mem_internalSetShiftSequent.mpr ⟨p, hp, rfl⟩, hAll p hp⟩

theorem internalSetShiftSequent_eq_iff_hf_bounded_certificate {Γ : V}
    (hΓ : IsInternalSetSequent Γ) (Δ : V) :
    Δ = internalSetShiftSequent Γ ↔
      ∃ W ∈ cumulativeHierarchy (ω : V), V ⊧/![Δ, Γ, W] boundedInternalSetShiftSequentWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedInternalSetShiftSequentWitness hΓ
  · rintro ⟨W, _hW, hAccept⟩
    exact (boundedInternalSetShiftSequentWitness_sound hAccept).2

@[simp] theorem eval_internalSetShiftSequentCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetShiftSequentCertificateGraph ↔
      IsInternalSetSequent (e 1) ∧ e 0 = internalSetShiftSequent (e 1) := by
  have hEval : V ⊧/e internalSetShiftSequentCertificateGraph ↔
      ∃ W, V ⊧/![e 0, e 1, W] boundedInternalSetShiftSequentWitness := by
    simp [internalSetShiftSequentCertificateGraph]
  rw [hEval]
  constructor
  · rintro ⟨W, hAccept⟩
    exact boundedInternalSetShiftSequentWitness_sound hAccept
  · rintro ⟨hΓ, hΔ⟩
    obtain ⟨W, _hW, hAccept⟩ := exists_hf_boundedInternalSetShiftSequentWitness hΓ
    exact ⟨W, hΔ.symm ▸ hAccept⟩

instance internalSetShiftSequentCertificateGraph.defined :
    ℒₛₑₜ-relation[V] (fun Δ Γ ↦ IsInternalSetSequent Γ ∧ Δ = internalSetShiftSequent Γ)
      via internalSetShiftSequentCertificateGraph :=
  ⟨eval_internalSetShiftSequentCertificateGraph_iff⟩

theorem eval_internalSetShiftSequentCertificateGraph_iff_original {Δ Γ : V}
    (hΓ : IsInternalSetSequent Γ) :
    V ⊧/![Δ, Γ] internalSetShiftSequentCertificateGraph ↔
      V ⊧/![Δ, Γ] internalSetShiftSequent.dfn := by simp [hΓ]
end
end FFL.FirstOrder.SetTheory
