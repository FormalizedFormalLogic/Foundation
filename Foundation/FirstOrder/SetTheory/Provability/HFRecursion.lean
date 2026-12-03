module

public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.BoundedSyntax
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Provability.Syntax

/-!
# Hereditarily Finite Recursion Witnesses

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### InternalSetNegationLocal -/

namespace FFL.FirstOrder.SetTheory
section
/-- Actual recursive reads of the totalized negation step. This relation
does not test formula grammar or hereditary finiteness. Its fixed formula
is not asserted to be membership-bounded. -/
def internalSetNegChild.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨ q = !kpair.π₂.dfn (!kpair.π₂.dfn p))) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧ q = !kpair.π₂.dfn p)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def internalSetNegChild (q p : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p))) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧ q = kpair.π₂ p)

instance internalSetNegChild.defined :
    ℒₛₑₜ-relation[V] internalSetNegChild via internalSetNegChild.dfn :=
  ⟨fun v ↦ by simp [internalSetNegChild.dfn, internalSetNegChild]⟩

instance internalSetNegChild.definable : ℒₛₑₜ-relation[V] internalSetNegChild :=
  internalSetNegChild.defined.to_definable

/-- Locality holds on arbitrary raw histories, including malformed ones.
Rank decrease is a separate property, established below only on HF nodes. -/
theorem internalSetNegStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetNegChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetNegStep p h₁ = internalSetNegStep p h₂ := by
  classical
  unfold internalSetNegStep
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [hAgree _ (Or.inl ⟨Or.inl h4, Or.inl rfl⟩),
      hAgree _ (Or.inl ⟨Or.inl h4, Or.inr rfl⟩)]
  · rw [hAgree _ (Or.inl ⟨Or.inr h5, Or.inl rfl⟩),
      hAgree _ (Or.inl ⟨Or.inr h5, Or.inr rfl⟩)]
  · rw [hAgree _ (Or.inr ⟨Or.inl h6, rfl⟩)]
  · rw [hAgree _ (Or.inr ⟨Or.inr h7, rfl⟩)]

theorem internalSetNegStep_isPredecessorLocal :
    IsPredecessorLocal internalSetNegChild (internalSetNegStep : V → V → V) := by
  intro p f g _hf _hg hAgree
  exact internalSetNegStep_local hAgree

/-- Raw total projections do not increase rank. Equality can occur at
infinite limit ranks, so this is deliberately not a strict bound. -/
theorem rank_kpair_fst_subset (p : V) : rank (kpair.π₁ p) ⊆ rank p := by
  have hOrd : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  have hMem := rank_mem_of_mem_cumulativeHierarchy hOrd
    (hOrd.kpair_fst_mem_cumulativeHierarchy (mem_cumulativeHierarchy_succ_rank p))
  rcases mem_succ_iff.mp hMem with he | hlt
  · rw [he]
  · exact (rank_isOrdinal p).transitive _ hlt

theorem rank_kpair_snd_subset (p : V) : rank (kpair.π₂ p) ⊆ rank p := by
  have hOrd : IsOrdinal (succ (rank p)) := (rank_isOrdinal p).succ
  have hMem := rank_mem_of_mem_cumulativeHierarchy hOrd
    (hOrd.kpair_snd_mem_cumulativeHierarchy (mem_cumulativeHierarchy_succ_rank p))
  rcases mem_succ_iff.mp hMem with he | hlt
  · rw [he]
  · exact (rank_isOrdinal p).transitive _ hlt

private theorem exists_succ_rank_of_hf_ne_empty {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    ∃ n ∈ (ω : V), rank p = succ n := by
  rcases mem_ω_eq_zero_or_eq_succ
      (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) with hZero | hSucc
  · have hSub := subset_cumulativeHierarchy_rank p
    rw [hZero, cumulativeHierarchy_zero] at hSub
    exact (h0 (subset_empty_iff_eq_empty.mp hSub)).elim
  · exact hSucc

private theorem rank_sUnion_lt_of_subset_union_at_successor_rank {p n S : V}
    (hn : IsOrdinal n) (hRank : rank p = succ n) (hS : S ⊆ ⋃ˢ p) :
    rank (⋃ˢ S) ∈ rank p := by
  have hSupport : p ⊆ ℘ (cumulativeHierarchy n) := by
    simpa only [hRank, cumulativeHierarchy_succ hn] using subset_cumulativeHierarchy_rank p
  have hUnion : ⋃ˢ p ⊆ cumulativeHierarchy n := by
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_sUnion_iff.mp hz
    exact mem_power_iff.mp (hSupport u hu) z hzu
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  rw [hRank, cumulativeHierarchy_succ hn]
  apply mem_power_iff.mpr
  intro z hz
  obtain ⟨u, hu, hzu⟩ := mem_sUnion_iff.mp hz
  exact (cumulativeHierarchy_isTransitive hn).transitive u (hUnion u (hS u hu)) z hzu

/-- Every nonempty native HF set has successor rank, so even its total
raw projections have strictly smaller rank. No pair grammar is assumed. -/
theorem rank_kpair_fst_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₁ p) ∈ rank p := by
  obtain ⟨n, hn, hRank⟩ := exists_succ_rank_of_hf_ne_empty hp h0
  unfold kpair.π₁
  exact rank_sUnion_lt_of_subset_union_at_successor_rank (IsOrdinal.nat hn) hRank
    (show ⋂ˢ p ⊆ ⋃ˢ p from sep_subset)

theorem rank_kpair_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₂ p) ∈ rank p := by
  obtain ⟨n, hn, hRank⟩ := exists_succ_rank_of_hf_ne_empty hp h0
  unfold kpair.π₂
  exact rank_sUnion_lt_of_subset_union_at_successor_rank (IsOrdinal.nat hn) hRank sep_subset

/-- A malformed payload may be empty. Stage closure still bounds its
nested projections strictly below the original nonempty HF input. -/
theorem rank_kpair_fst_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₁ (kpair.π₂ p)) ∈ rank p := by
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  exact (rank_isOrdinal p).kpair_fst_mem_cumulativeHierarchy
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_kpair_snd_lt_of_hf hp h0))

theorem rank_kpair_snd_snd_lt_of_hf {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (h0 : p ≠ ∅) :
    rank (kpair.π₂ (kpair.π₂ p)) ∈ rank p := by
  apply (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mp
  exact (rank_isOrdinal p).kpair_snd_mem_cumulativeHierarchy
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_kpair_snd_lt_of_hf hp h0))

/-- Raw negation dependencies decrease rank at HF nodes only. There is
no assertion of this property on arbitrary infinite raw inputs. -/
theorem internalSetNegChild_rank_lt_of_hf {q p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hChild : internalSetNegChild q p) :
    rank q ∈ rank p := by
  have h0 : p ≠ ∅ := by
    intro he
    rw [he] at hChild
    have hTag : kpair.π₁ (∅ : V) = (0 : V) := by simp [kpair.π₁, zero_def]
    simp [internalSetNegChild, hTag] at hChild
  rcases hChild with ⟨_hTag, hq⟩ | ⟨_hTag, rfl⟩
  · rcases hq with rfl | rfl
    · exact rank_kpair_fst_snd_lt_of_hf hp h0
    · exact rank_kpair_snd_snd_lt_of_hf hp h0
  · exact rank_kpair_snd_lt_of_hf hp h0
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFDecodeBounded -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Recognize a pair with both components in a supplied support. This
is a literal bounded formula, with no unbounded pair graph call. -/
def boundedPairInGraph (c A : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift A)
    (boundedKPairGraph (Rew.bShift (Rew.bShift c)) #1 #0))

theorem boundedPairInGraph_membershipBounded (c A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedPairInGraph c A) :=
  .bex A (.bex _ (boundedKPairGraph_membershipBounded _ _ _))

/-- The decoder's one-step graph, with every intermediate witness
bounded explicitly by the input support or the value bound. -/
def boundedHFDecodeStepGraph (y c f A B : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBex A (membershipBex (Rew.bShift A)
    (membershipBex (Rew.bShift (Rew.bShift B))
      (membershipBex (Rew.bShift (Rew.bShift (Rew.bShift B)))
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift c)))) #3 #2 ⋏
        (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #3 #1 ⋏
          (boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #2 #0 ⋏
            boundedInsertGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift y)))) #1 #0)))))) ⋎
  (∼boundedPairInGraph c A ⋏ membershipBall y ⊥)

theorem boundedHFDecodeStepGraph_membershipBounded
    (y c f A B : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedHFDecodeStepGraph y c f A B) :=
  .or (.bex A (.bex _ (.bex _ (.bex _
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (boundedPairMemGraph_membershipBounded _ _ _)
        (.and (boundedPairMemGraph_membershipBounded _ _ _)
          (boundedInsertGraph_membershipBounded _ _ _))))))))
    (.and (boundedPairInGraph_membershipBounded c A).neg (.ball y .falsum))

/-- Parameters are support A, value bound B, and computation graph f.
There are no rank, hierarchy, power-set or unbounded graph-call formulas
inside this verifier. It checks the recurrence only at actual graph rows. -/
def boundedHFDecodeCertificate : Semisentence ℒₛₑₜ 3 :=
  IsTransitive.dfn.subst ![#0] ⋏
    (boundedFunctionGraph #2 #0 #1 ⋏
      membershipBall #0 (membershipBall #2
        (boundedPairMemGraph #4 #1 #0 🡒 boundedHFDecodeStepGraph #0 #1 #4 #2 #3)))

theorem boundedHFDecodeCertificate_membershipBounded :
    IsMembershipBounded boundedHFDecodeCertificate :=
  .and (isTransitive_membershipBounded.subst ![#0])
    (.and (boundedFunctionGraph_membershipBounded _ _ _)
      (.ball #0 (.ball #2 ((boundedPairMemGraph_membershipBounded _ _ _).imp
        (boundedHFDecodeStepGraph_membershipBounded _ _ _ _ _)))))

/-- Output-first application witness: y, c, support A, bound B, graph f.
Only the three supplied certificate sets will be existentially quantified
in the finite-witness theorem; the checking formula itself is bounded. -/
def boundedHFDecodeWitness : Semisentence ℒₛₑₜ 5 :=
  Semiformula.rel Language.Set.Rel.mem ![#1, #2] ⋏
    (boundedHFDecodeCertificate.subst ![#2, #3, #4] ⋏ boundedPairMemGraph #4 #1 #0)

theorem boundedHFDecodeWitness_membershipBounded :
    IsMembershipBounded boundedHFDecodeWitness :=
  .and (.rel _ _) (.and (boundedHFDecodeCertificate_membershipBounded.subst ![#2, #3, #4])
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- An existential certificate presentation of the actual decoder.
The matrix is membership-bounded, but the three leading existential
quantifiers are not; this formula itself is not declared bounded. -/
def internalSetHFDecodeCertificateGraph : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ boundedHFDecodeWitness.subst ![#3, #4, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedPairInGraph_iff (c A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedPairInGraph c A) ↔
      ∃ a ∈ A.val e ε, ∃ b ∈ A.val e ε, c.val e ε = ⟨a, b⟩ₖ := by
  simp [boundedPairInGraph, eval_boundedKPairGraph_iff]

theorem eval_boundedHFDecodeStepGraph_iff_rows (y c f A B : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedHFDecodeStepGraph y c f A B) ↔
      (∃ a ∈ A.val e ε, ∃ b ∈ A.val e ε,
        ∃ u ∈ B.val e ε, ∃ v ∈ B.val e ε,
          c.val e ε = ⟨a, b⟩ₖ ∧ ⟨a, u⟩ₖ ∈ f.val e ε ∧
            ⟨b, v⟩ₖ ∈ f.val e ε ∧ y.val e ε = insert u v) ∨
      ((¬ ∃ a ∈ A.val e ε, ∃ b ∈ A.val e ε, c.val e ε = ⟨a, b⟩ₖ) ∧
        IsEmpty (y.val e ε)) := by
  simp [boundedHFDecodeStepGraph, eval_boundedPairInGraph_iff,
    eval_boundedKPairGraph_iff, eval_boundedInsertGraph_iff, IsEmpty]

private theorem pair_components_mem_of_transitive {A a b : V} (hA : IsTransitive A)
    (hab : ⟨a, b⟩ₖ ∈ A) : a ∈ A ∧ b ∈ A := by
  have hDoubleton : doubleton a b ∈ A :=
    hA.transitive _ hab _ (by simp [kpair, ← pair_eq_doubleton])
  exact ⟨hA.transitive _ hDoubleton a (by simp), hA.transitive _ hDoubleton b (by simp)⟩

theorem eval_boundedHFDecodeStepGraph_iff
    (y c f A B : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V)
    (hA : IsTransitive (A.val e ε))
    (hf : f.val e ε ∈ B.val e ε ^ A.val e ε)
    (hc : c.val e ε ∈ A.val e ε) :
    Semiformula.Eval e ε (boundedHFDecodeStepGraph y c f A B) ↔
      y.val e ε = internalSetHFDecodeStep (c.val e ε) (f.val e ε) := by
  classical
  rw [eval_boundedHFDecodeStepGraph_iff_rows]
  constructor
  · rintro (⟨a, ha, b, hb, u, _hu, v, _hv, hPair, hau, hbv, hy⟩ | ⟨hNot, hy⟩)
    · rw [hPair, internalSetHFDecodeStep]
      simp only [isKPair_kpair, ite_true, kpair.π₁_kpair, kpair.π₂_kpair]
      simpa only [value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv] using hy
    · have hNotPair : ¬ IsKPair (c.val e ε) := by
        rintro ⟨a, b, hPair⟩
        have hParts := pair_components_mem_of_transitive hA (hPair ▸ hc)
        exact hNot ⟨a, hParts.1, b, hParts.2, hPair⟩
      simpa only [internalSetHFDecodeStep, hNotPair, ite_false, ← isEmpty_iff_eq_empty] using hy
  · intro hy
    by_cases hPair : IsKPair (c.val e ε)
    · obtain ⟨a, b, hPair⟩ := hPair
      have hParts := pair_components_mem_of_transitive hA (hPair ▸ hc)
      obtain ⟨u, hu, hau⟩ := exists_of_mem_function hf a hParts.1
      obtain ⟨v, hv, hbv⟩ := exists_of_mem_function hf b hParts.2
      refine Or.inl ⟨a, hParts.1, b, hParts.2, u, hu, v, hv, hPair, hau, hbv, ?_⟩
      simpa only [hPair, internalSetHFDecodeStep, isKPair_kpair, ite_true, kpair.π₁_kpair,
        kpair.π₂_kpair, value_eq_of_kpair_mem hf hau, value_eq_of_kpair_mem hf hbv] using hy
    · refine Or.inr ⟨?_, ?_⟩
      · rintro ⟨a, _ha, b, _hb, hPairEq⟩
        exact hPair ⟨a, b, hPairEq⟩
      · simpa only [internalSetHFDecodeStep, hPair, ite_false, ← isEmpty_iff_eq_empty] using hy

/-- Exact semantics of the bounded checker. Its explicit support and
value bound force genuine functionhood, rather than treating malformed
graphs as totalized lookups. -/
@[simp] theorem eval_boundedHFDecodeCertificate_iff (e : Fin 3 → V) :
    V ⊧/e boundedHFDecodeCertificate ↔
      IsTransitive (e 0) ∧ e 2 ∈ e 1 ^ e 0 ∧
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep (e 2) := by
  have hRaw : V ⊧/e boundedHFDecodeCertificate ↔
      IsTransitive (e 0) ∧ e 2 ∈ e 1 ^ e 0 ∧
        ∀ p ∈ e 0, ∀ y ∈ e 1, ⟨p, y⟩ₖ ∈ e 2 →
          Semiformula.Eval (y :> p :> e) Empty.elim
            (boundedHFDecodeStepGraph #0 #1 #4 #2 #3) := by
    simp [boundedHFDecodeCertificate]
  rw [hRaw]
  constructor
  · rintro ⟨hA, hf, hRec⟩
    have hDom := domain_eq_of_mem_function hf
    refine ⟨hA, hf, IsFunction.of_mem hf, ?_, ?_⟩
    · intro p hp q hqp
      have hpA : p ∈ e 0 := hDom ▸ hp
      obtain ⟨a, b, hPair, hq⟩ := hqp
      have hParts := pair_components_mem_of_transitive hA (hPair ▸ hpA)
      rw [hDom]
      rcases hq with rfl | rfl
      · exact hParts.1
      · exact hParts.2
    · intro p hp
      have hpA : p ∈ e 0 := hDom ▸ hp
      obtain ⟨y, hy, hpy⟩ := exists_of_mem_function hf p hpA
      have hEq := (eval_boundedHFDecodeStepGraph_iff #0 #1 #4 #2 #3
        (y :> p :> e) Empty.elim hA hf hpA).mp (hRec p hpA y hy hpy)
      change y = internalSetHFDecodeStep p (e 2) at hEq
      exact hEq ▸ hpy
  · rintro ⟨hA, hf, hLocal⟩
    refine ⟨hA, hf, ?_⟩
    intro p hp y _hy hpy
    apply (eval_boundedHFDecodeStepGraph_iff #0 #1 #4 #2 #3
      (y :> p :> e) Empty.elim hA hf hp).mpr
    have hpDom : p ∈ domain (e 2) := mem_domain_of_kpair_mem hpy
    exact (value_eq_of_kpair_mem hf hpy).symm.trans
      (value_eq_of_kpair_mem hf (hLocal.2.2 p hpDom))

@[simp] theorem eval_boundedHFDecodeWitness_iff (e : Fin 5 → V) :
    V ⊧/e boundedHFDecodeWitness ↔
      e 1 ∈ e 2 ∧
        (IsTransitive (e 2) ∧ e 4 ∈ e 3 ^ e 2 ∧
          IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep (e 4)) ∧
        ⟨e 1, e 0⟩ₖ ∈ e 4 := by
  simp [boundedHFDecodeWitness, rel_mem_iff]

/-- Every accepted certificate computes the original decoder, even when
the witness sets are not HF. This is native rank-inductive soundness of
the local recurrence, not external induction over a finite trace. -/
theorem boundedHFDecodeWitness_sound {y c A B f : V}
    (h : V ⊧/![y, c, A, B, f] boundedHFDecodeWitness) : y = internalSetHFDecode c := by
  obtain ⟨_hc, ⟨_hA, _hf, hLocal⟩, hPair⟩ := eval_boundedHFDecodeWitness_iff _ |>.mp h
  exact hLocal.pair_eq_rankRecursion internalSetPairChild.definable
    internalSetHFDecodeStep.definable (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal hPair

/-- An HF input has HF support, bound and graph witnesses for the new
bounded verifier. The input may have nonstandard native finite rank. -/
theorem exists_hf_boundedHFDecodeWitness {c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) :
    ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
      ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![internalSetHFDecode c, c, A, B, f] boundedHFDecodeWitness := by
  obtain ⟨f, hfHF, hRank, hPair⟩ := exists_hf_internalSetHFDecode_certificate hc
  have hA : IsTransitive (domain f) := hRank.domain_isTransitive
  have hLocal := hRank.to_local (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal
  refine ⟨domain f, IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF,
    range f, IsOrdinal.ω.range_mem_cumulativeHierarchy hfHF, f, hfHF, ?_⟩
  apply (eval_boundedHFDecodeWitness_iff _).mpr
  exact ⟨mem_domain_of_kpair_mem hPair, ⟨hA, isFunction_iff.mp hRank.1, hLocal⟩, hPair⟩

theorem internalSetHFDecode_eq_iff_hf_bounded_certificate {c : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode c ↔
      ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V), V ⊧/![y, c, A, B, f] boundedHFDecodeWitness := by
  constructor
  · rintro rfl
    exact exists_hf_boundedHFDecodeWitness hc
  · rintro ⟨A, _hA, B, _hB, f, _hf, h⟩
    exact boundedHFDecodeWitness_sound h

/-- Literal replacement for the existing fixed decoder graph at HF
inputs. The checking formula, unlike the old rank-based graph, now has
an actual syntactic membership-boundedness proof. No derivation is yet
produced by this evaluation theorem. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_bounded_certificate {c y : V}
    (hc : c ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, c] internalSetHFDecode.dfn ↔
      ∃ A ∈ cumulativeHierarchy (ω : V), ∃ B ∈ cumulativeHierarchy (ω : V),
        ∃ f ∈ cumulativeHierarchy (ω : V), V ⊧/![y, c, A, B, f] boundedHFDecodeWitness := by
  simpa using internalSetHFDecode_eq_iff_hf_bounded_certificate hc y

/-- Every native input admits a checked certificate; these witnesses
need not be HF when the input is not HF. -/
theorem exists_boundedHFDecodeWitness (c : V) :
    ∃ A B f, V ⊧/![internalSetHFDecode c, c, A, B, f] boundedHFDecodeWitness := by
  let f := classFunctionRestriction
    (rankRecursion internalSetHFDecodeStep internalSetHFDecodeStep.definable)
    (rankRecursion.definable internalSetHFDecodeStep internalSetHFDecodeStep.definable)
    (cumulativeHierarchy (succ (rank c)))
  have hRank : IsRankRecursionGraph internalSetHFDecodeStep f :=
    rankRecursion_stage_isRankRecursionGraph
      internalSetHFDecodeStep internalSetHFDecodeStep.definable c
  have hPair : ⟨c, internalSetHFDecode c⟩ₖ ∈ f :=
    rankRecursion_stage_pair internalSetHFDecodeStep internalSetHFDecodeStep.definable c
  have hLocal := hRank.to_local (fun _ _ ↦ internalSetPairChild_rank_lt)
    internalSetHFDecodeStep_isPredecessorLocal
  refine ⟨domain f, range f, f, (eval_boundedHFDecodeWitness_iff _).mpr ?_⟩
  exact ⟨mem_domain_of_kpair_mem hPair,
    ⟨hRank.domain_isTransitive, isFunction_iff.mp hRank.1, hLocal⟩, hPair⟩

theorem internalSetHFDecode_eq_iff_bounded_certificate (c y : V) :
    y = internalSetHFDecode c ↔ ∃ A B f, V ⊧/![y, c, A, B, f] boundedHFDecodeWitness := by
  constructor
  · rintro rfl
    exact exists_boundedHFDecodeWitness c
  · rintro ⟨A, B, f, h⟩
    exact boundedHFDecodeWitness_sound h

theorem eval_internalSetHFDecode_dfn_iff_bounded_certificate {c y : V} :
    V ⊧/![y, c] internalSetHFDecode.dfn ↔ ∃ A B f, V ⊧/![y, c, A, B, f] boundedHFDecodeWitness := by
  simpa using internalSetHFDecode_eq_iff_bounded_certificate c y

@[simp] theorem eval_internalSetHFDecodeCertificateGraph_iff (e : Fin 2 → V) :
    V ⊧/e internalSetHFDecodeCertificateGraph ↔ e 0 = internalSetHFDecode (e 1) := by
  have hEval : V ⊧/e internalSetHFDecodeCertificateGraph ↔
      ∃ A B f, V ⊧/![e 0, e 1, A, B, f] boundedHFDecodeWitness := by
    simp [internalSetHFDecodeCertificateGraph]
  rw [hEval]
  exact (internalSetHFDecode_eq_iff_bounded_certificate (e 1) (e 0)).symm

instance internalSetHFDecodeCertificateGraph.defined :
    ℒₛₑₜ-function₁[V] internalSetHFDecode via internalSetHFDecodeCertificateGraph :=
  ⟨eval_internalSetHFDecodeCertificateGraph_iff⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationBoundedStep -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
def boundedNegTagged (k : ℕ) : Semisentence ℒₛₑₜ 3 :=
  membershipBex #2 (boundedNumeralGraph k #0 ⋏ boundedKPairGraph #1 #0 #2)

private theorem boundedNegTagged_mb (k : ℕ) : IsMembershipBounded (boundedNegTagged k) :=
  .bex #2 (.and (boundedNumeralGraph_membershipBounded _ _)
    (boundedKPairGraph_membershipBounded _ _ _))

def boundedNegConstant (k : ℕ) : Semisentence ℒₛₑₜ 2 :=
  membershipBex #1 (boundedNumeralGraph 0 #0 ⋏ (boundedNegTagged k).subst ![#1, #0, #2])

private theorem boundedNegConstant_mb (k : ℕ) : IsMembershipBounded (boundedNegConstant k) :=
  .bex #1 (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb k).subst _))

def boundedNegBinary (k : ℕ) : Semisentence ℒₛₑₜ 6 :=
  membershipBex #4 (membershipBex #5
    (boundedPi1Graph #1 #3 ⋏ (boundedPi2Graph #0 #3 ⋏
      membershipBex #7 (membershipBex #8
        (boundedValueGraph #1 #6 #3 ⋏ (boundedValueGraph #0 #6 #2 ⋏
          membershipBex #7 (boundedKPairGraph #0 #2 #1 ⋏
            (boundedNegTagged k).subst ![#5, #0, #8])))))))

private theorem boundedNegBinary_mb (k : ℕ) : IsMembershipBounded (boundedNegBinary k) :=
  .bex #4 (.bex #5 (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.bex #7 (.bex #8 (.and (boundedValueGraph_membershipBounded _ _ _)
        (.and (boundedValueGraph_membershipBounded _ _ _)
          (.bex #7 (.and (boundedKPairGraph_membershipBounded _ _ _)
            ((boundedNegTagged_mb k).subst _))))))))))

def boundedNegUnary (k : ℕ) : Semisentence ℒₛₑₜ 6 :=
  Semiformula.rel Language.Set.Rel.mem ![#1, #4] ⋏
    membershipBex #5 (boundedValueGraph #0 #3 #2 ⋏ (boundedNegTagged k).subst ![#1, #0, #4])

private theorem boundedNegUnary_mb (k : ℕ) : IsMembershipBounded (boundedNegUnary k) :=
  .and (.rel _ _) (.bex #5 (.and (boundedValueGraph_membershipBounded _ _ _)
    ((boundedNegTagged_mb k).subst _)))

def boundedNegNoTag : Semisentence ℒₛₑₜ 1 :=
  ∼(boundedNumeralGraph 0 #0 ⋎ boundedNumeralGraph 1 #0 ⋎
    boundedNumeralGraph 2 #0 ⋎ boundedNumeralGraph 3 #0 ⋎
    boundedNumeralGraph 4 #0 ⋎ boundedNumeralGraph 5 #0 ⋎
    boundedNumeralGraph 6 #0 ⋎ boundedNumeralGraph 7 #0)

private theorem boundedNegNoTag_mb : IsMembershipBounded boundedNegNoTag :=
  (IsMembershipBounded.or (boundedNumeralGraph_membershipBounded _ _)
    (.or (boundedNumeralGraph_membershipBounded _ _)
      (.or (boundedNumeralGraph_membershipBounded _ _)
        (.or (boundedNumeralGraph_membershipBounded _ _)
          (.or (boundedNumeralGraph_membershipBounded _ _)
            (.or (boundedNumeralGraph_membershipBounded _ _)
              (.or (boundedNumeralGraph_membershipBounded _ _)
                (boundedNumeralGraph_membershipBounded _ _)))))))).neg

/-- Literal bounded closure conditions for the auxiliary support: all
total projections stay in the support, and the finite constructor tags
are available. This does not assert that the support is HF. -/
def boundedInternalSetNegSupport : Semisentence ℒₛₑₜ 1 :=
  membershipBex #0 (boundedNumeralGraph 7 #0) ⋏
    membershipBall #0
      (membershipBex #1 (boundedPi1Graph #0 #1) ⋏
        membershipBex #1 (boundedPi2Graph #0 #1))

theorem boundedInternalSetNegSupport_membershipBounded :
    IsMembershipBounded boundedInternalSetNegSupport :=
  .and (.bex #0 (boundedNumeralGraph_membershipBounded _ _))
    (.ball #0 (.and (.bex #1 (boundedPi1Graph_membershipBounded _ _))
      (.bex #1 (boundedPi2Graph_membershipBounded _ _))))

/-- Exact raw negation step, with explicit support, domain and value
bounds. Recursive children must have domain entries; malformed projection
tags retain the actual native empty default. No grammar is assumed. -/
def boundedInternalSetNegStep : Semisentence ℒₛₑₜ 6 :=
  membershipBex #3 (membershipBex #4
    (boundedPi1Graph #1 #3 ⋏ (boundedPi2Graph #0 #3 ⋏ (
      (boundedNumeralGraph 0 #1 ⋏ (boundedNegTagged 1).subst ![#2, #0, #5]) ⋎
      (boundedNumeralGraph 1 #1 ⋏ (boundedNegTagged 0).subst ![#2, #0, #5]) ⋎
      (boundedNumeralGraph 2 #1 ⋏ (boundedNegConstant 3).subst ![#2, #5]) ⋎
      (boundedNumeralGraph 3 #1 ⋏ (boundedNegConstant 2).subst ![#2, #5]) ⋎
      (boundedNumeralGraph 4 #1 ⋏ (boundedNegBinary 5).subst ![#2, #0, #4, #5, #6, #7]) ⋎
      (boundedNumeralGraph 5 #1 ⋏ (boundedNegBinary 4).subst ![#2, #0, #4, #5, #6, #7]) ⋎
      (boundedNumeralGraph 6 #1 ⋏ (boundedNegUnary 7).subst ![#2, #0, #4, #5, #6, #7]) ⋎
      (boundedNumeralGraph 7 #1 ⋏ (boundedNegUnary 6).subst ![#2, #0, #4, #5, #6, #7]) ⋎
      (boundedNegNoTag.subst ![#1] ⋏ membershipBall #2 ⊥)))))

theorem boundedInternalSetNegStep_membershipBounded :
    IsMembershipBounded boundedInternalSetNegStep :=
  .bex #3 (.bex #4 (.and (boundedPi1Graph_membershipBounded _ _)
    (.and (boundedPi2Graph_membershipBounded _ _)
      (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb 1).subst _))
        (.or (.and (boundedNumeralGraph_membershipBounded _ _) ((boundedNegTagged_mb 0).subst _))
          (.or (.and (boundedNumeralGraph_membershipBounded _ _)
              ((boundedNegConstant_mb 3).subst _))
            (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                ((boundedNegConstant_mb 2).subst _))
              (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                  ((boundedNegBinary_mb 5).subst _))
                (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                    ((boundedNegBinary_mb 4).subst _))
                  (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                      ((boundedNegUnary_mb 7).subst _))
                    (.or (.and (boundedNumeralGraph_membershipBounded _ _)
                        ((boundedNegUnary_mb 6).subst _))
                      (.and (boundedNegNoTag_mb.subst _) (.ball #2 .falsum)))))))))))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_boundedNegTagged (k : ℕ) (e : Fin 3 → V) :
    V ⊧/e (boundedNegTagged k) ↔ (k : V) ∈ e 2 ∧ e 0 = ⟨(k : V), e 1⟩ₖ := by
  simp [boundedNegTagged, eval_boundedNumeralGraph_iff, eval_boundedKPairGraph_iff]

private theorem eval_boundedNegConstant (k : ℕ) (e : Fin 2 → V) :
    V ⊧/e (boundedNegConstant k) ↔
      (0 : V) ∈ e 1 ∧ (k : V) ∈ e 1 ∧ e 0 = ⟨(k : V), (0 : V)⟩ₖ := by
  simp [boundedNegConstant, eval_boundedNumeralGraph_iff, eval_boundedNegTagged]

private theorem eval_boundedNegBinary (k : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedNegBinary k) ↔
      kpair.π₁ (e 1) ∈ e 4 ∧ kpair.π₂ (e 1) ∈ e 4 ∧
        (e 2) ‘ (kpair.π₁ (e 1)) ∈ e 5 ∧ (e 2) ‘ (kpair.π₂ (e 1)) ∈ e 5 ∧
        ⟨(e 2) ‘ (kpair.π₁ (e 1)), (e 2) ‘ (kpair.π₂ (e 1))⟩ₖ ∈ e 3 ∧
        (k : V) ∈ e 3 ∧ e 0 = ⟨(k : V), ⟨(e 2) ‘ (kpair.π₁ (e 1)),
          (e 2) ‘ (kpair.π₂ (e 1))⟩ₖ⟩ₖ := by
  simp [boundedNegBinary, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
    eval_boundedValueGraph_iff, eval_boundedKPairGraph_iff, eval_boundedNegTagged]

private theorem eval_boundedNegUnary (k : ℕ) (e : Fin 6 → V) :
    V ⊧/e (boundedNegUnary k) ↔ e 1 ∈ e 4 ∧ (e 2) ‘ (e 1) ∈ e 5 ∧
      (k : V) ∈ e 3 ∧ e 0 = ⟨(k : V), (e 2) ‘ (e 1)⟩ₖ := by
  change (e 1 ∈ e 4 ∧ ∃ u ∈ e 5,
    Semiformula.Eval (u :> e) Empty.elim
      (boundedValueGraph #0 #3 #2 ⋏ (boundedNegTagged k).subst ![#1, #0, #4])) ↔ _
  simp [eval_boundedValueGraph_iff, eval_boundedNegTagged]

@[simp] theorem eval_boundedInternalSetNegSupport_iff (e : Fin 1 → V) :
    V ⊧/e boundedInternalSetNegSupport ↔ (7 : V) ∈ e 0 ∧
      ∀ x ∈ e 0, kpair.π₁ x ∈ e 0 ∧ kpair.π₂ x ∈ e 0 := by
  simp [boundedInternalSetNegSupport, eval_boundedNumeralGraph_iff,
    eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff]

private theorem pair_components_mem {U a b : V} (hU : IsTransitive U)
    (hab : ⟨a, b⟩ₖ ∈ U) : a ∈ U ∧ b ∈ U := by
  have ht : ({a, b} : V) ∈ U := hU.transitive _ hab _ (by simp [kpair])
  exact ⟨hU.transitive _ ht a (by simp), hU.transitive _ ht b (by simp)⟩

/-- On arbitrary raw nodes, acceptance is exactly the unchanged total
step together with closure of its actual recursive reads. The support
and history are not assumed HF; that guard belongs to the later checker. -/
theorem eval_boundedInternalSetNegStep_iff (U A B f p y : V)
    (hU : IsTransitive U) (hAU : A ⊆ U) (hBU : B ⊆ U)
    (hSupport : V ⊧/![U] boundedInternalSetNegSupport)
    (hf : f ∈ B ^ A) (hp : p ∈ A) (hy : y ∈ B) :
    V ⊧/![y, p, f, U, A, B] boundedInternalSetNegStep ↔
      y = internalSetNegStep p f ∧ ∀ q, internalSetNegChild q p → q ∈ A := by
  classical
  obtain ⟨hSeven, hProj⟩ := (eval_boundedInternalSetNegSupport_iff _).mp hSupport
  have hP1 : kpair.π₁ p ∈ U := (hProj p (hAU p hp)).1
  have hP2 : kpair.π₂ p ∈ U := (hProj p (hAU p hp)).2
  have hyU := hBU y hy
  have hTag (k : Fin 8) : ((k : ℕ) : V) ∈ U := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with hk | hk
    · exact hU.transitive (7 : V) hSeven _
        ((SetSyntaxQuotation.natCode_mem_iff (V := V) k 7).mpr hk)
    · rw [hk]
      exact hSeven
  have h0U : (0 : V) ∈ U := hTag 0
  have h1U : (1 : V) ∈ U := hTag 1
  have h2U : (2 : V) ∈ U := hTag 2
  have h3U : (3 : V) ∈ U := hTag 3
  have h4U : (4 : V) ∈ U := hTag 4
  have h5U : (5 : V) ∈ U := hTag 5
  have h6U : (6 : V) ∈ U := hTag 6
  have h7U : (7 : V) ∈ U := hTag 7
  have hValue (q : V) (hq : q ∈ A) : f ‘ q ∈ B :=
    range_subset_of_mem_function hf _ (value_mem_range hf hq)
  have hBinary (k : ℕ) (hk : (k : V) ∈ U) (a : V) :
      V ⊧/![y, a, f, U, A, B] (boundedNegBinary k) ↔
        y = ⟨(k : V), ⟨f ‘ (kpair.π₁ a), f ‘ (kpair.π₂ a)⟩ₖ⟩ₖ ∧
          kpair.π₁ a ∈ A ∧ kpair.π₂ a ∈ A := by
    rw [eval_boundedNegBinary]
    constructor
    · rintro ⟨hq, hr, _hu, _hv, _hPair, _hk, heq⟩
      exact ⟨heq, hq, hr⟩
    · rintro ⟨heq, hq, hr⟩
      exact ⟨hq, hr, hValue _ hq, hValue _ hr, (pair_components_mem hU (heq ▸ hyU)).2, hk, heq⟩
  have hUnary (k : ℕ) (hk : (k : V) ∈ U) (a : V) :
      V ⊧/![y, a, f, U, A, B] (boundedNegUnary k) ↔
        y = ⟨(k : V), f ‘ a⟩ₖ ∧ a ∈ A := by
    rw [eval_boundedNegUnary]
    constructor
    · rintro ⟨ha, _hu, _hk, heq⟩
      exact ⟨heq, ha⟩
    · rintro ⟨heq, ha⟩
      exact ⟨ha, hValue _ ha, hk, heq⟩
  have hB5 := hBinary 5 h5U (kpair.π₂ p)
  have hB4 := hBinary 4 h4U (kpair.π₂ p)
  have hU7 := hUnary 7 h7U (kpair.π₂ p)
  have hU6 := hUnary 6 h6U (kpair.π₂ p)
  have hEmpty (z : V) : (∀ x ∈ z, False) ↔ z = ∅ := isEmpty_iff_eq_empty
  have hShape : V ⊧/![y, p, f, U, A, B] boundedInternalSetNegStep ↔
      (kpair.π₁ p = (0 : V) ∧ y = ⟨(1 : V), kpair.π₂ p⟩ₖ) ∨
      (kpair.π₁ p = (1 : V) ∧ y = ⟨(0 : V), kpair.π₂ p⟩ₖ) ∨
      (kpair.π₁ p = (2 : V) ∧ y = internalSetFalsum) ∨
      (kpair.π₁ p = (3 : V) ∧ y = internalSetVerum) ∨
      (kpair.π₁ p = (4 : V) ∧ y = internalSetOr (f ‘ (kpair.π₁ (kpair.π₂ p)))
        (f ‘ (kpair.π₂ (kpair.π₂ p))) ∧ kpair.π₁ (kpair.π₂ p) ∈ A ∧ kpair.π₂ (kpair.π₂ p) ∈ A) ∨
      (kpair.π₁ p = (5 : V) ∧ y = internalSetAnd (f ‘ (kpair.π₁ (kpair.π₂ p)))
        (f ‘ (kpair.π₂ (kpair.π₂ p))) ∧ kpair.π₁ (kpair.π₂ p) ∈ A ∧ kpair.π₂ (kpair.π₂ p) ∈ A) ∨
      (kpair.π₁ p = (6 : V) ∧ y = internalSetExs (f ‘ (kpair.π₂ p)) ∧ kpair.π₂ p ∈ A) ∨
      (kpair.π₁ p = (7 : V) ∧ y = internalSetAll (f ‘ (kpair.π₂ p)) ∧ kpair.π₂ p ∈ A) ∨
      ((kpair.π₁ p ≠ (0 : V) ∧ kpair.π₁ p ≠ (1 : V) ∧ kpair.π₁ p ≠ (2 : V) ∧
        kpair.π₁ p ≠ (3 : V) ∧ kpair.π₁ p ≠ (4 : V) ∧ kpair.π₁ p ≠ (5 : V) ∧
        kpair.π₁ p ≠ (6 : V) ∧ kpair.π₁ p ≠ (7 : V)) ∧ y = ∅) := by
    simp [boundedInternalSetNegStep, eval_boundedPi1Graph_iff, eval_boundedPi2Graph_iff,
      eval_boundedNumeralGraph_iff, eval_boundedNegTagged, eval_boundedNegConstant,
      boundedNegNoTag, hP1, hP2, h0U, h1U, h2U, h3U,
      hB5, hB4, hU7, hU6, internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
      internalSetAll, internalSetExs, hEmpty]
    rfl
  rw [hShape]
  clear hShape hBinary hUnary hB5 hB4 hU7 hU6
  unfold internalSetNegStep
  split_ifs <;>
    simp_all [internalSetNegChild,
      internalSetVerum, internalSetFalsum, internalSetAnd, internalSetOr,
      internalSetAll, internalSetExs,
      and_assoc, and_comm]

theorem boundedInternalSetNegSupport_stage {n : V} (hn : n ∈ (ω : V))
    (hSeed : (7 : V) ∈ cumulativeHierarchy n) :
    V ⊧/![cumulativeHierarchy n] boundedInternalSetNegSupport := by
  apply (eval_boundedInternalSetNegSupport_iff _).mpr
  refine ⟨hSeed, ?_⟩
  intro x hx
  exact ⟨(IsOrdinal.nat hn).kpair_fst_mem_cumulativeHierarchy hx,
    (IsOrdinal.nat hn).kpair_snd_mem_cumulativeHierarchy hx⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionLocal -/

namespace FFL.FirstOrder.SetTheory
section
/-- The two-level recursive reads of native substitution. The formula
node and binder depth are separate: a quantifier decreases the former
but increases the latter. No grammar or finiteness guard is inserted. -/
def internalSetSubstRead.dfn : Semisentence ℒₛₑₜ 4 := f“q l p k.
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 4).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 5).name))) ∧
    (q = !kpair.π₁.dfn (!kpair.π₂.dfn p) ∨
      q = !kpair.π₂.dfn (!kpair.π₂.dfn p)) ∧ l = k) ∨
  (((!kpair.π₁.dfn p = !((SetCodeExpr.nat 6).name) ∨
      !kpair.π₁.dfn p = !((SetCodeExpr.nat 7).name))) ∧
    q = !kpair.π₂.dfn p ∧ l = !succ.dfn k)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def internalSetSubstRead (q l p k : V) : Prop :=
  ((kpair.π₁ p = (4 : V) ∨ kpair.π₁ p = (5 : V)) ∧
    (q = kpair.π₁ (kpair.π₂ p) ∨ q = kpair.π₂ (kpair.π₂ p)) ∧ l = k) ∨
  ((kpair.π₁ p = (6 : V) ∨ kpair.π₁ p = (7 : V)) ∧
    q = kpair.π₂ p ∧ l = succ k)

instance internalSetSubstRead.defined :
    ℒₛₑₜ-relation₄[V] internalSetSubstRead via internalSetSubstRead.dfn :=
  ⟨fun v ↦ by simp [internalSetSubstRead.dfn, internalSetSubstRead]⟩

instance internalSetSubstRead.definable : ℒₛₑₜ-relation₄[V] internalSetSubstRead :=
  internalSetSubstRead.defined.to_definable

/-- Agreement is needed only at the actual child/depth pairs. Histories
may be arbitrary raw sets, not necessarily functions or depth tables. -/
theorem internalSetSubstStepAt_local {s p h₁ h₂ k : V}
    (hAgree : ∀ q l, internalSetSubstRead q l p k →
      (h₁ ‘ q) ‘ l = (h₂ ‘ q) ‘ l) :
    internalSetSubstStepAt s p h₁ k = internalSetSubstStepAt s p h₂ k := by
  classical
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 <;> try rfl
  · rw [hAgree _ _ (Or.inl ⟨Or.inl h4, Or.inl rfl, rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inl h4, Or.inr rfl, rfl⟩)]
  · rw [hAgree _ _ (Or.inl ⟨Or.inr h5, Or.inl rfl, rfl⟩),
      hAgree _ _ (Or.inl ⟨Or.inr h5, Or.inr rfl, rfl⟩)]
  · rw [hAgree _ _ (Or.inr ⟨Or.inl h6, rfl, rfl⟩)]
  · rw [hAgree _ _ (Or.inr ⟨Or.inr h7, rfl, rfl⟩)]

/-- The underlying formula child decreases rank at native HF inputs.
There is deliberately no claim about the rank of the packed child/depth
pair, or about arbitrary infinite malformed formula inputs. -/
theorem internalSetSubstRead_rank_lt_of_hf {q l p k : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hRead : internalSetSubstRead q l p k) : rank q ∈ rank p := by
  apply internalSetNegChild_rank_lt_of_hf hp
  rcases hRead with ⟨hTag, hChild, _hDepth⟩ | ⟨hTag, hChild, _hDepth⟩
  · exact Or.inl ⟨hTag, hChild⟩
  · exact Or.inr ⟨hTag, hChild⟩

/-- Every old substitution table is a genuine total native function on
omega, independently of its seed or the shape of its formula argument. -/
theorem internalSetSubstTable_isFunction (s p : V) :
    IsFunction (internalSetSubstTable s p) := by
  rw [internalSetSubstTable, rankRecursion_eq, internalSetSubstStep]
  infer_instance

theorem internalSetSubstTable_domain (s p : V) :
    domain (internalSetSubstTable s p) = (ω : V) := by
  rw [internalSetSubstTable, rankRecursion_eq, internalSetSubstStep,
    domain_classFunctionRestriction]

/-- In particular, even a closed HF seed does not make the full table
HF. Finite computation certificates must retain only requested depths. -/
theorem internalSetSubstTable_not_mem_cumulativeHierarchy_omega (s p : V) :
    internalSetSubstTable s p ∉ cumulativeHierarchy (ω : V) := by
  intro hTable
  have hDomain := IsOrdinal.ω.domain_mem_cumulativeHierarchy hTable
  rw [internalSetSubstTable_domain] at hDomain
  have hRank := rank_mem_omega_of_mem_cumulativeHierarchy_omega hDomain
  rw [rank_ordinal IsOrdinal.ω] at hRank
  exact mem_irrefl (ω : V) hRank

/-- Exact pointwise recurrence for the unchanged old substitution. A
sparse history is sufficient if it agrees at the actual reads. Only the
formula input is required HF and only the requested depth is required
native-natural; the substitution seed and history remain arbitrary. -/
theorem internalSetSubstPackedAt_eq_of_read_agreement {s p k h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hAgree : ∀ q l, internalSetSubstRead q l p k →
      (h ‘ q) ‘ l = internalSetSubstPackedAt s l q) :
    internalSetSubstPackedAt s k p = internalSetSubstStepAt s p h k := by
  let H := classFunctionRestriction (rankRecursion (internalSetSubstStep s) (by zdef))
    (rankRecursion.definable (internalSetSubstStep s) (by zdef))
    (cumulativeHierarchy (rank p))
  have hAt : internalSetSubstPackedAt s k p = internalSetSubstStepAt s p H k := by
    unfold internalSetSubstPackedAt internalSetSubstTable
    rw [rankRecursion_eq]
    unfold internalSetSubstStep
    exact value_eq_of_kpair_mem (IsFunction.mem_function _)
      (kpair_mem_classFunctionRestriction.mpr ⟨hk, rfl⟩)
  refine hAt.trans (internalSetSubstStepAt_local ?_)
  intro q l hRead
  have hValue : H ‘ q = internalSetSubstTable s q :=
    rankRecursion_history_value (internalSetSubstStep s) (by zdef)
      (internalSetSubstRead_rank_lt_of_hf hp hRead)
  exact (congrArg (fun z : V ↦ z ‘ l) hValue).trans (hAgree q l hRead).symm
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetHFCertifiedSupport -/

namespace FFL.FirstOrder.SetTheory
section
/-- An existential bounded-matrix presentation of native hereditary
finiteness, obtained from the verified adjunction decoder. The four
leading existential quantifiers are not themselves membership bounds. -/
def internalSetHFMembershipCertificateGraph : Semisentence ℒₛₑₜ 1 :=
  ∃¹ ∃¹ ∃¹ ∃¹ boundedHFDecodeWitness.subst ![#4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every native HF object has a presentation and computation witnesses
which are themselves HF. Only pointwise existential witnesses are used. -/
theorem exists_hf_boundedHFMembershipWitness {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ c ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        V ⊧/![p, c, A, B, f] boundedHFDecodeWitness := by
  obtain ⟨c, hc, hDecode⟩ := exists_internalSetHFDecode_code_of_mem_cumulativeHierarchy_omega hp
  obtain ⟨A, hA, B, hB, f, hf, hWitness⟩ :=
    exists_hf_boundedHFDecodeWitness hc.mem_cumulativeHierarchy_omega
  exact ⟨c, hc.mem_cumulativeHierarchy_omega, A, hA, B, hB, f, hf, hDecode ▸ hWitness⟩

/-- An accepted decoder witness forces its output to be HF even if its
input or its witness sets were arbitrary native sets. -/
theorem boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega {p c A B f : V}
    (h : V ⊧/![p, c, A, B, f] boundedHFDecodeWitness) :
    p ∈ cumulativeHierarchy (ω : V) :=
  (boundedHFDecodeWitness_sound h).symm ▸ internalSetHFDecode_mem_cumulativeHierarchy_omega c

theorem mem_cumulativeHierarchy_omega_iff_boundedHFMembershipWitness (p : V) :
    p ∈ cumulativeHierarchy (ω : V) ↔
      ∃ c A B f, V ⊧/![p, c, A, B, f] boundedHFDecodeWitness := by
  constructor
  · intro hp
    obtain ⟨c, _hc, A, _hA, B, _hB, f, _hf, h⟩ := exists_hf_boundedHFMembershipWitness hp
    exact ⟨c, A, B, f, h⟩
  · rintro ⟨c, A, B, f, h⟩
    exact boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega h

@[simp] theorem eval_internalSetHFMembershipCertificateGraph_iff (e : Fin 1 → V) :
    V ⊧/e internalSetHFMembershipCertificateGraph ↔ e 0 ∈ cumulativeHierarchy (ω : V) := by
  have hEval : V ⊧/e internalSetHFMembershipCertificateGraph ↔
      ∃ c A B f, V ⊧/![e 0, c, A, B, f] boundedHFDecodeWitness := by
    simp [internalSetHFMembershipCertificateGraph]
  rw [hEval]
  exact (mem_cumulativeHierarchy_omega_iff_boundedHFMembershipWitness (e 0)).symm

instance internalSetHFMembershipCertificateGraph.defined :
    ℒₛₑₜ-predicate[V] (fun p ↦ p ∈ cumulativeHierarchy (ω : V))
      via internalSetHFMembershipCertificateGraph :=
  ⟨eval_internalSetHFMembershipCertificateGraph_iff⟩

/-- A certified support makes all its members HF. This is
useful for computations whose raw dependencies decrease rank only at
HF inputs, rather than at arbitrary malformed infinite inputs. -/
theorem boundedHFDecodeWitness_mem_support {U c A B f p : V}
    (h : V ⊧/![U, c, A, B, f] boundedHFDecodeWitness)
    (hp : p ∈ U) :
    p ∈ cumulativeHierarchy (ω : V) :=
  (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive U
    (boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega h) p hp

/-- Canonical transitive HF supports exist pointwise without a global
choice of presentations, enumerations, or support sizes. -/
theorem exists_hf_transitive_support {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), IsTransitive U ∧ p ∈ U := by
  refine ⟨cumulativeHierarchy (succ (rank p)), ?_,
    cumulativeHierarchy_isTransitive (IsOrdinal.succ (h := rank_isOrdinal p)),
    mem_cumulativeHierarchy_succ_rank p⟩
  exact cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
    (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp))
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSubstitutionHF -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The literal bounding product gives an HF term set even for malformed
HF contexts. No native-natural or term-validity hypothesis is needed. -/
theorem internalSetTerms_mem_cumulativeHierarchy_omega {Y m : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V)) :
    internalSetTerms Y m ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 2))
      (isLimitOrdinal_omega.union_mem_cumulativeHierarchy hm hY)) sep_subset

/-- A raw map is filtered by the same finite bounding product as in the
old operation. Functionhood and validity of its entries are unnecessary. -/
theorem internalSetShiftMap_mem_cumulativeHierarchy_omega {Y m s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    internalSetShiftMap Y m s ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (IsOrdinal.ω.domain_mem_cumulativeHierarchy hs)
      (internalSetTerms_mem_cumulativeHierarchy_omega hY
        (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm))) sep_subset

/-- The prepend filter has an HF bounding product regardless of the
inserted value and the raw history supplied to it. -/
theorem assignmentPrepend_mem_cumulativeHierarchy_omega {A n : V}
    (hA : A ∈ cumulativeHierarchy (ω : V))
    (hn : n ∈ cumulativeHierarchy (ω : V)) (a v : V) :
    assignmentPrepend A n a v ∈ cumulativeHierarchy (ω : V) :=
  isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
    (isLimitOrdinal_omega.prod_mem_cumulativeHierarchy
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hn hn) hA) sep_subset

theorem internalSetBoundLift_mem_cumulativeHierarchy_omega {Y m b : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundLift Y m b ∈ cumulativeHierarchy (ω : V) :=
  assignmentPrepend_mem_cumulativeHierarchy_omega
    (internalSetTerms_mem_cumulativeHierarchy_omega hY
      (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm))
    (IsOrdinal.ω.domain_mem_cumulativeHierarchy hb) _ _

theorem internalSetSubstStateStep_mem_cumulativeHierarchy_omega {Y s : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hs : s ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstStateStep Y s ∈ cumulativeHierarchy (ω : V) := by
  have hm := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs
  have hTail := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hm hm)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (internalSetBoundLift_mem_cumulativeHierarchy_omega hY hm
        (IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail))
      (internalSetShiftMap_mem_cumulativeHierarchy_omega hY hm
        (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail)))

/-- Every individual internally finite iteration state is HF for an HF
seed. Native natural induction includes nonstandard finite depths. -/
theorem internalSetSubstState_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V) := by
  have hState : ℒₛₑₜ-function₁[V] (internalSetSubstState Y m b f) :=
    Language.DefinableFunction₅.comp (F := internalSetSubstState)
      (Language.DefinableFunction.const Y) (Language.DefinableFunction.const m)
      (Language.DefinableFunction.const b) (Language.DefinableFunction.const f)
      (Language.DefinableFunction.projection 0)
  have hMem : ℒₛₑₜ-relation[V] (fun x y : V ↦ x ∈ y) := by zdef
  have hPredicate : ℒₛₑₜ-predicate[V]
      (fun k ↦ internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V)) :=
    Language.DefinableRel.comp (P := fun x y : V ↦ x ∈ y)
      hState (Language.DefinableFunction.const (cumulativeHierarchy (ω : V)))
  apply naturalNumber_induction
    (P := fun k ↦ internalSetSubstState Y m b f k ∈ cumulativeHierarchy (ω : V))
    hPredicate ?_ ?_ k hk
  · rw [internalSetSubstState_zero]
    exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf)
  · intro i hi ih
    rw [internalSetSubstState_succ Y m b f hi]
    exact internalSetSubstStateStep_mem_cumulativeHierarchy_omega hY ih

theorem internalSetSubstContextAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstContextAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk)

theorem internalSetSubstBoundAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstBoundAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk))

theorem internalSetSubstFreeAt_mem_cumulativeHierarchy_omega {Y m b f k : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstFreeAt Y m b f k ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (internalSetSubstState_mem_cumulativeHierarchy_omega hY hm hb hf hk))

private theorem seed_parts_hf {s : V} (hs : s ∈ cumulativeHierarchy (ω : V)) :
    kpair.π₁ s ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₁ (kpair.π₂ s) ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₁ (kpair.π₂ (kpair.π₂ s)) ∈ cumulativeHierarchy (ω : V) ∧
      kpair.π₂ (kpair.π₂ (kpair.π₂ s)) ∈ cumulativeHierarchy (ω : V) := by
  have hTail := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hs
  have hMaps := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hTail
  exact ⟨IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hs,
    IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hTail,
    IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy hMaps,
    IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hMaps⟩

theorem internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstBoundPackedAt s k ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨hY, hm, hb, hf⟩ := seed_parts_hf hs
  exact internalSetSubstBoundAt_mem_cumulativeHierarchy_omega hY hm hb hf hk

theorem internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstFreePackedAt s k ∈ cumulativeHierarchy (ω : V) := by
  obtain ⟨hY, hm, hb, hf⟩ := seed_parts_hf hs
  exact internalSetSubstFreeAt_mem_cumulativeHierarchy_omega hY hm hb hf hk

/-- Total lookup stays HF even for an arbitrary malformed term input. -/
theorem internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega {s k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) (t : V) :
    internalSetSubstTermPackedAt s k t ∈ cumulativeHierarchy (ω : V) :=
  IsOrdinal.ω.internalSetTermSubst_mem_cumulativeHierarchy
    (internalSetSubstBoundPackedAt_mem_cumulativeHierarchy_omega hs hk)
    (internalSetSubstFreePackedAt_mem_cumulativeHierarchy_omega hs hk) t

/-- A pointwise HF bound needs only the values actually read at the
current child/depth pairs. The complete history may be infinite. -/
theorem internalSetSubstStepAt_mem_cumulativeHierarchy_omega_of_reads {s p h k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V))
    (hRead : ∀ q l, internalSetSubstRead q l p k →
      (h ‘ q) ‘ l ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubstStepAt s p h k ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hRel := IsOrdinal.ω.kpair_fst_mem_cumulativeHierarchy
    (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy
      (IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp))
  have hTerm := internalSetSubstTermPackedAt_mem_cumulativeHierarchy_omega hs hk
  unfold internalSetSubstStepAt
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7
  · exact internalSetRel_mem_cumulativeHierarchy_omega hRel (hTerm _) (hTerm _)
  · exact internalSetNRel_mem_cumulativeHierarchy_omega hRel (hTerm _) (hTerm _)
  · exact internalSetVerum_mem_cumulativeHierarchy_omega
  · exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · exact internalSetAnd_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inl ⟨Or.inl h4, Or.inl rfl, rfl⟩))
      (hRead _ _ (Or.inl ⟨Or.inl h4, Or.inr rfl, rfl⟩))
  · exact internalSetOr_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inl ⟨Or.inr h5, Or.inl rfl, rfl⟩))
      (hRead _ _ (Or.inl ⟨Or.inr h5, Or.inr rfl, rfl⟩))
  · exact internalSetAll_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inr ⟨Or.inl h6, rfl, rfl⟩))
  · exact internalSetExs_mem_cumulativeHierarchy_omega
      (hRead _ _ (Or.inr ⟨Or.inr h7, rfl, rfl⟩))
  · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- Requested substitution values are HF for raw HF seeds and inputs.
The proof inducts internally on the formula rank and quantifies over all
native finite depths; it never asserts that an omega-indexed table is HF. -/
theorem internalSetSubstPackedAt_mem_cumulativeHierarchy_omega {s p k : V}
    (hs : s ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ p : V, True → p ∈ cumulativeHierarchy (ω : V) →
      ∀ k ∈ (ω : V), internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ cumulativeHierarchy (ω : V) → ∀ k ∈ (ω : V),
        internalSetSubstPackedAt s k p ∈ cumulativeHierarchy (ω : V)) (by zdef)
    intro p _ ih hp k hk
    let H := classFunctionRestriction (rankRecursion (internalSetSubstStep s) (by zdef))
      (rankRecursion.definable (internalSetSubstStep s) (by zdef))
      (cumulativeHierarchy (rank p))
    have hReadValue (q l : V) (hRead : internalSetSubstRead q l p k) :
        (H ‘ q) ‘ l = internalSetSubstPackedAt s l q := by
      have hValue : H ‘ q = internalSetSubstTable s q :=
        rankRecursion_history_value (internalSetSubstStep s) (by zdef)
          (internalSetSubstRead_rank_lt_of_hf hp hRead)
      exact congrArg (fun z : V ↦ z ‘ l) hValue
    rw [internalSetSubstPackedAt_eq_of_read_agreement hp hk hReadValue]
    apply internalSetSubstStepAt_mem_cumulativeHierarchy_omega_of_reads hs hp hk
    intro q l hRead
    rw [hReadValue q l hRead]
    have hRank := internalSetSubstRead_rank_lt_of_hf hp hRead
    have hqHF : q ∈ cumulativeHierarchy (ω : V) :=
      (mem_cumulativeHierarchy_iff_rank_lt IsOrdinal.ω).mpr
        (IsOrdinal.ω.transitive _ (rank_mem_omega_of_mem_cumulativeHierarchy_omega hp) _ hRank)
    have hl : l ∈ (ω : V) := by
      rcases hRead with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact hk
      · exact ω_succ_closed hk
    exact ih q trivial hRank hqHF l hl
  exact hAll p trivial hp k hk

theorem internalSetSubstAt_mem_cumulativeHierarchy_omega {Y m b f k p : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) (hk : k ∈ (ω : V)) :
    internalSetSubstAt Y m b f k p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstPackedAt_mem_cumulativeHierarchy_omega
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hY
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hm
        (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb hf))) hp hk

theorem internalSetSubst_mem_cumulativeHierarchy_omega {Y m b f p : V}
    (hY : Y ∈ cumulativeHierarchy (ω : V))
    (hm : m ∈ cumulativeHierarchy (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V))
    (hf : f ∈ cumulativeHierarchy (ω : V))
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetSubst Y m b f p ∈ cumulativeHierarchy (ω : V) :=
  internalSetSubstAt_mem_cumulativeHierarchy_omega hY hm hb hf hp zero_mem_ω
end
end FFL.FirstOrder.SetTheory

/-! ### BoundedHFRecursion -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A bounded computation checker with an explicitly certified HF
support. Parameters are U, A, B, f, c, D, E, g. The step template uses
y, p, f, U, A, B; the support template has the single parameter U. -/
def boundedHFRecursionCertificate (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 8 :=
  boundedHFDecodeWitness.subst ![#0, #4, #5, #6, #7] ⋏
    (IsTransitive.dfn.subst ![#0] ⋏
      (isSubsetOf.subst ![#1, #0] ⋏
        (isSubsetOf.subst ![#2, #0] ⋏
          (ψ.subst ![#0] ⋏
            (boundedFunctionGraph #3 #1 #2 ⋏
              membershipBall #1 (membershipBall #3
                (boundedPairMemGraph #5 #1 #0 🡒 φ.subst ![#0, #1, #5, #2, #3, #4])))))))

theorem boundedHFRecursionCertificate_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} {ψ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedHFRecursionCertificate φ ψ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (isTransitive_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (isSubsetOf_membershipBounded.subst _)
          (.and (hψ.subst _)
            (.and (boundedFunctionGraph_membershipBounded _ _ _)
              (.ball _ (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
                (hφ.subst _)))))))))

/-- Root application: y,p,U,A,B,f,c,D,E,g. All existential computation
data remain outside this literal membership-bounded checking matrix. -/
def boundedHFRecursionWitness (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 10 :=
  Semiformula.rel Language.Set.Rel.mem ![#1, #3] ⋏
    ((boundedHFRecursionCertificate φ ψ).subst ![#2, #3, #4, #5, #6, #7, #8, #9] ⋏
      boundedPairMemGraph #5 #1 #0)

theorem boundedHFRecursionWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 6} {ψ : Semisentence ℒₛₑₜ 1}
    (hφ : IsMembershipBounded φ) (hψ : IsMembershipBounded ψ) :
    IsMembershipBounded (boundedHFRecursionWitness φ ψ) :=
  .and (.rel _ _) (.and ((boundedHFRecursionCertificate_membershipBounded hφ hψ).subst _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- An existential bounded-matrix graph. It describes the computation
only on its certified HF domain, not on arbitrary infinite raw inputs.
The eight leading existential quantifiers are not membership bounds. -/
def hfRecursionCertificateGraph (φ : Semisentence ℒₛₑₜ 6)
    (ψ : Semisentence ℒₛₑₜ 1) : Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedHFRecursionWitness φ ψ).subst ![#8, #9, #7, #6, #5, #4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedHFRecursionCertificate_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 8 → V) :
    V ⊧/e (boundedHFRecursionCertificate φ ψ) ↔
      V ⊧/![e 0, e 4, e 5, e 6, e 7] boundedHFDecodeWitness ∧
        IsTransitive (e 0) ∧ e 1 ⊆ e 0 ∧ e 2 ⊆ e 0 ∧
          V ⊧/![e 0] ψ ∧ e 3 ∈ e 2 ^ e 1 ∧
            ∀ p ∈ e 1, ∀ y ∈ e 2, ⟨p, y⟩ₖ ∈ e 3 → V ⊧/![y, p, e 3, e 0, e 1, e 2] φ := by
  simp [boundedHFRecursionCertificate, subset_def]

theorem eval_boundedHFRecursionWitness_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 10 → V) :
    V ⊧/e (boundedHFRecursionWitness φ ψ) ↔
      e 1 ∈ e 3 ∧
        V ⊧/![e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9] (boundedHFRecursionCertificate φ ψ) ∧
          ⟨e 1, e 0⟩ₖ ∈ e 5 := by
  simp [boundedHFRecursionWitness, rel_mem_iff]

/-- Soundness requires a concrete step verification theorem, not merely
a bound on a definable function's values. Local rank decrease is needed
only at HF inputs because the support is itself explicitly certified. -/
theorem boundedHFRecursionWitness_sound
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hStep : ∀ U A B f p y : V, U ∈ cumulativeHierarchy (ω : V) →
      IsTransitive U → A ⊆ U → B ⊆ U → V ⊧/![U] ψ →
      f ∈ B ^ A → p ∈ A → y ∈ B → V ⊧/![y, p, f, U, A, B] φ →
      y = F p f ∧ ∀ q, R q p → q ∈ A)
    {y p U A B f c D E g : V}
    (h : V ⊧/![y, p, U, A, B, f, c, D, E, g] (boundedHFRecursionWitness φ ψ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = rankRecursion F hF p := by
  obtain ⟨hp, hCert, hPair⟩ := (eval_boundedHFRecursionWitness_iff φ ψ _).mp h
  obtain ⟨hUCert, hU, hAU, hBU, hψ, hf, hRows⟩ :=
    (eval_boundedHFRecursionCertificate_iff φ ψ _).mp hCert
  have hUHF := boundedHFDecodeWitness_output_mem_cumulativeHierarchy_omega hUCert
  have hAHF : ∀ x ∈ A, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ boundedHFDecodeWitness_mem_support hUCert (hAU x hx)
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hGraph : IsLocalRecursionGraph R F f := by
    refine ⟨IsFunction.of_mem hf, ?_, ?_⟩
    · intro x hx q hqx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z, hz, hxz⟩ := exists_of_mem_function hf x hxA
      have hh := hStep U A B f x z hUHF hU hAU hBU hψ hf hxA hz (hRows x hxA z hz hxz)
      rw [hDomain]
      exact hh.2 q hqx
    · intro x hx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z, hz, hxz⟩ := exists_of_mem_function hf x hxA
      have hh := hStep U A B f x z hUHF hU hAU hBU hψ hf hxA hz (hRows x hxA z hz hxz)
      exact hh.1 ▸ hxz
  exact ⟨hAHF p hp, hGraph.pair_eq_rankRecursion_on hF
    (fun x hx q hqx ↦ hRank x (hAHF x (hDomain ▸ hx)) q hqx) hLocal hPair⟩

/-- HF-preserving native computations have finite certificates when
their concrete step verifier is complete on local solution graphs.
Support closure is supplied by a fixed HF seed and a hierarchy-stage
law; no family of support bounds or encodings is selected. -/
theorem exists_hf_boundedHFRecursionWitness
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ p ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF p ∈ cumulativeHierarchy (ω : V))
    (s : V) (hs : s ∈ cumulativeHierarchy (ω : V))
    (hStages : ∀ n ∈ (ω : V), s ∈ cumulativeHierarchy n →
      V ⊧/![cumulativeHierarchy n] ψ)
    (hComplete : ∀ U A B f p y : V, U ∈ cumulativeHierarchy (ω : V) →
      IsTransitive U → A ⊆ U → B ⊆ U → V ⊧/![U] ψ →
      f ∈ B ^ A → IsLocalRecursionGraph R F f → p ∈ A → y ∈ B →
      ⟨p, y⟩ₖ ∈ f → V ⊧/![y, p, f, U, A, B] φ)
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            V ⊧/![rankRecursion F hF p, p, U, A, B, f, c, D, E, g]
              (boundedHFRecursionWitness φ ψ) := by
  obtain ⟨f, hfHF, hRankGraph, hPair⟩ :=
    exists_hf_rankRecursionGraph_of_values F hF hValues hp
  let A := domain f
  let B := range f
  have hAHF : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF
  have hBHF : B ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.range_mem_cumulativeHierarchy hfHF
  have hDomainHF : ∀ x ∈ domain f, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive A hAHF x hx
  have hLocalGraph := hRankGraph.to_local_on
    (fun x hx q hqx ↦ hRank x (hDomainHF x hx) q hqx) hLocal
  have hBs := isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy hBHF hs
  obtain ⟨n, hn, hAn, hBsn⟩ :=
    isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hAHF hBs
  let U := cumulativeHierarchy n
  have hU : IsTransitive U := cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega hn
  have hBn : B ∈ U := hU.transitive _ hBsn B (mem_doubleton_iff.mpr (Or.inl rfl))
  have hsn : s ∈ U := hU.transitive _ hBsn s (mem_doubleton_iff.mpr (Or.inr rfl))
  have hAU : A ⊆ U := hU.transitive A hAn
  have hBU : B ⊆ U := hU.transitive B hBn
  have hψ : V ⊧/![U] ψ := hStages n hn hsn
  have hf : f ∈ B ^ A := isFunction_iff.mp hRankGraph.1
  obtain ⟨c, hc, D, hD, E, hE, g, hg, hUCert⟩ := exists_hf_boundedHFMembershipWitness hUHF
  refine ⟨U, hUHF, A, hAHF, B, hBHF, f, hfHF, c, hc, D, hD, E, hE, g, hg, ?_⟩
  apply (eval_boundedHFRecursionWitness_iff φ ψ _).mpr
  refine ⟨mem_domain_of_kpair_mem hPair, ?_, hPair⟩
  apply (eval_boundedHFRecursionCertificate_iff φ ψ _).mpr
  refine ⟨hUCert, hU, hAU, hBU, hψ, hf, ?_⟩
  intro x hx y hy hxy
  exact hComplete U A B f x y hUHF hU hAU hBU hψ hf hLocalGraph hx hy hxy

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_hfRecursionCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 6) (ψ : Semisentence ℒₛₑₜ 1) (e : Fin 2 → V) :
    V ⊧/e (hfRecursionCertificateGraph φ ψ) ↔
      ∃ U A B f c D E g, V ⊧/![e 0, e 1, U, A, B, f, c, D, E, g]
        (boundedHFRecursionWitness φ ψ) := by
  simp [hfRecursionCertificateGraph]
end
end FFL.FirstOrder.SetTheory

/-! ### BoundedHFAuxRecursion -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- Local auxiliary supports need not fit inside the recursion's value
support. A supplied step has arguments y, p, f, A, C; C bounds the concrete
local certificates while A is the exact domain of the native graph.
Certificate arguments: U, A, B, f, c, D, E, g, C. -/
def boundedHFAuxRecursionCertificate (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 9 :=
  boundedHFDecodeWitness.subst ![#0, #4, #5, #6, #7] ⋏
    IsTransitive.dfn.subst ![#0] ⋏ isSubsetOf.subst ![#1, #0] ⋏
    isSubsetOf.subst ![#2, #0] ⋏ boundedFunctionGraph #3 #1 #2 ⋏
    membershipBall #1 (membershipBall #3
      (boundedPairMemGraph #5 #1 #0 🡒 φ.subst ![#0, #1, #5, #3, #10]))

theorem boundedHFAuxRecursionCertificate_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedHFAuxRecursionCertificate φ) :=
  .and (boundedHFDecodeWitness_membershipBounded.subst _)
    (.and (isTransitive_membershipBounded.subst _)
      (.and (isSubsetOf_membershipBounded.subst _)
        (.and (isSubsetOf_membershipBounded.subst _)
          (.and (boundedFunctionGraph_membershipBounded _ _ _)
            (.ball #1 (.ball #3 ((boundedPairMemGraph_membershipBounded _ _ _).imp
              (hφ.subst _))))))))

/-- Root arguments y,p,U,A,B,f,c,D,E,g,C. The actual requested graph row
is required; no empty or unrelated computation certificate can suffice. -/
def boundedHFAuxRecursionWitness (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 11 :=
  Semiformula.rel Language.Set.Rel.mem ![#1, #3] ⋏
    (boundedHFAuxRecursionCertificate φ).subst ![#2, #3, #4, #5, #6, #7, #8, #9, #10] ⋏
    boundedPairMemGraph #5 #1 #0

theorem boundedHFAuxRecursionWitness_membershipBounded
    {φ : Semisentence ℒₛₑₜ 5} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedHFAuxRecursionWitness φ) :=
  .and (.rel _ _) (.and ((boundedHFAuxRecursionCertificate_membershipBounded hφ).subst _)
    (boundedPairMemGraph_membershipBounded _ _ _))

/-- Nine unrestricted existential auxiliaries, followed by the bounded
checking matrix. The whole graph is not asserted membership-bounded. -/
def hfAuxRecursionCertificateGraph (φ : Semisentence ℒₛₑₜ 5) :
    Semisentence ℒₛₑₜ 2 :=
  ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
    (boundedHFAuxRecursionWitness φ).subst ![#9, #10, #8, #7, #6, #5, #4, #3, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Acceptance of one fixed external step formula is definable. This is
not a satisfaction predicate for arbitrary native formula codes. -/
def HFAuxRecursionStepAccepted (φ : Semisentence ℒₛₑₜ 5) (y p f A C : V) : Prop :=
  V ⊧/![y, p, f, A, C] φ

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem HFAuxRecursionStepAccepted.defined (φ : Semisentence ℒₛₑₜ 5) :
    Defined (L := ℒₛₑₜ)
      (fun e : Fin 5 → V ↦ HFAuxRecursionStepAccepted φ (e 0) (e 1) (e 2) (e 3) (e 4)) φ :=
  ⟨fun (e : Fin 5 → V) ↦ by
    have he : ![e 0, e 1, e 2, e 3, e 4] = e := by
      funext i
      exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i))))) i
    simp only [HFAuxRecursionStepAccepted, he]⟩

instance HFAuxRecursionStepAccepted.definable (φ : Semisentence ℒₛₑₜ 5) :
    ℒₛₑₜ-relation₅[V] (HFAuxRecursionStepAccepted φ : V → V → V → V → V → Prop) :=
  (HFAuxRecursionStepAccepted.defined φ).to_definable

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_transitive (e : Fin 1 → V) :
    V ⊧/e IsTransitive.dfn ↔ IsTransitive (e 0) :=
  IsTransitive.defined.iff e

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_subset (e : Fin 2 → V) :
    V ⊧/e isSubsetOf ↔ e 0 ⊆ e 1 :=
  Subset.defined_isSubsetOf.iff e

theorem eval_boundedHFAuxRecursionCertificate_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 9 → V) :
    V ⊧/e (boundedHFAuxRecursionCertificate φ) ↔
      (V ⊧/![e 0, e 4, e 5, e 6, e 7] boundedHFDecodeWitness) ∧
        IsTransitive (e 0) ∧ e 1 ⊆ e 0 ∧ e 2 ⊆ e 0 ∧ e 3 ∈ e 2 ^ e 1 ∧
          ∀ p ∈ e 1, ∀ y ∈ e 2, ⟨p, y⟩ₖ ∈ e 3 →
            V ⊧/![y, p, e 3, e 1, e 8] φ := by
  simp [boundedHFAuxRecursionCertificate, eval_transitive, eval_subset, subset_def,
    -Defined.eval_iff]

theorem eval_boundedHFAuxRecursionWitness_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 11 → V) :
    V ⊧/e (boundedHFAuxRecursionWitness φ) ↔
      e 1 ∈ e 3 ∧
        (V ⊧/![e 2, e 3, e 4, e 5, e 6, e 7, e 8, e 9, e 10]
          (boundedHFAuxRecursionCertificate φ)) ∧ ⟨e 1, e 0⟩ₖ ∈ e 5 := by
  simp [boundedHFAuxRecursionWitness, -Defined.eval_iff, rel_mem_iff]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem eval_hfAuxRecursionCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 5) (e : Fin 2 → V) :
    V ⊧/e (hfAuxRecursionCertificateGraph φ) ↔
      ∃ U A B f c D E g C, V ⊧/![e 0, e 1, U, A, B, f, c, D, E, g, C]
        (boundedHFAuxRecursionWitness φ) := by
  simp [hfAuxRecursionCertificateGraph, -Defined.eval_iff]

/-- The local step must certify both its exact native value and closure
under the supplied dependency relation. No arbitrary definable HF step
is inferred to have bounded syntax from an HF-preservation theorem. -/
theorem boundedHFAuxRecursionWitness_sound
    (φ : Semisentence ℒₛₑₜ 5)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hStep : ∀ y p f A C : V, V ⊧/![y, p, f, A, C] φ →
      y = F p f ∧ ∀ q, R q p → q ∈ A)
    {y p U A B f c D E g C : V}
    (h : V ⊧/![y, p, U, A, B, f, c, D, E, g, C] (boundedHFAuxRecursionWitness φ)) :
    p ∈ cumulativeHierarchy (ω : V) ∧ y = rankRecursion F hF p := by
  obtain ⟨hp, hCert, hPair⟩ := (eval_boundedHFAuxRecursionWitness_iff φ _).mp h
  obtain ⟨hDecode, _hTrans, hAU, _hBU, hf, hRows⟩ :=
    (eval_boundedHFAuxRecursionCertificate_iff φ _).mp hCert
  have hAHF : ∀ x ∈ A, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ boundedHFDecodeWitness_mem_support hDecode (hAU x hx)
  have hDomain : domain f = A := domain_eq_of_mem_function hf
  have hGraph : IsLocalRecursionGraph R F f := by
    refine ⟨IsFunction.of_mem hf, ?_, ?_⟩
    · intro x hx q hqx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z, hz, hxz⟩ := exists_of_mem_function hf x hxA
      rw [hDomain]
      exact (hStep z x f A C (hRows x hxA z hz hxz)).2 q hqx
    · intro x hx
      have hxA : x ∈ A := hDomain ▸ hx
      obtain ⟨z, hz, hxz⟩ := exists_of_mem_function hf x hxA
      exact (hStep z x f A C (hRows x hxA z hz hxz)).1 ▸ hxz
  exact ⟨hAHF p hp, hGraph.pair_eq_rankRecursion_on hF
    (fun x hx q hqx ↦ hRank x (hAHF x (hDomain ▸ hx)) q hqx) hLocal hPair⟩

/-- Common local supports are collected only over the actual native
finite graph rows. Proved finite definable choice and support monotonicity
replace any external selection of local certificates. -/
theorem exists_hf_boundedHFAuxRecursionWitness
    (φ : Semisentence ℒₛₑₜ 5)
    (R : V → V → Prop) (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ cumulativeHierarchy (ω : V), ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ p ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF p ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ y p f A C W : V, C ⊆ W → V ⊧/![y, p, f, A, C] φ →
      V ⊧/![y, p, f, A, W] φ)
    (hComplete : ∀ A B f p y : V, f ∈ cumulativeHierarchy (ω : V) →
      f ∈ B ^ A → IsLocalRecursionGraph R F f → p ∈ A → y ∈ B → ⟨p, y⟩ₖ ∈ f →
        ∃ C ∈ cumulativeHierarchy (ω : V), V ⊧/![y, p, f, A, C] φ)
    {p : V} (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ U ∈ cumulativeHierarchy (ω : V), ∃ A ∈ cumulativeHierarchy (ω : V),
      ∃ B ∈ cumulativeHierarchy (ω : V), ∃ f ∈ cumulativeHierarchy (ω : V),
        ∃ c ∈ cumulativeHierarchy (ω : V), ∃ D ∈ cumulativeHierarchy (ω : V),
          ∃ E ∈ cumulativeHierarchy (ω : V), ∃ g ∈ cumulativeHierarchy (ω : V),
            ∃ C ∈ cumulativeHierarchy (ω : V),
              V ⊧/![rankRecursion F hF p, p, U, A, B, f, c, D, E, g, C]
                (boundedHFAuxRecursionWitness φ) := by
  obtain ⟨f, hfHF, hRankGraph, hPair⟩ :=
    exists_hf_rankRecursionGraph_of_values F hF hValues hp
  let A := domain f
  let B := range f
  have hAHF : A ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.domain_mem_cumulativeHierarchy hfHF
  have hBHF : B ∈ cumulativeHierarchy (ω : V) := IsOrdinal.ω.range_mem_cumulativeHierarchy hfHF
  have hDomainHF : ∀ x ∈ domain f, x ∈ cumulativeHierarchy (ω : V) :=
    fun x hx ↦ (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive A hAHF x hx
  have hLocalGraph := hRankGraph.to_local_on
    (fun x hx q hqx ↦ hRank x (hDomainHF x hx) q hqx) hLocal
  have hf : f ∈ B ^ A := isFunction_iff.mp hRankGraph.1
  let P : V → V → Prop := fun z C ↦
    HFAuxRecursionStepAccepted φ (kpair.π₂ z) (kpair.π₁ z) f A C
  have hP : ℒₛₑₜ-relation[V] P := by
    dsimp only [P]
    exact Language.DefinableRel₅.comp (P := HFAuxRecursionStepAccepted φ)
      (Language.DefinableFunction₁.comp (F := kpair.π₂) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction₁.comp (F := kpair.π₁) (Language.DefinableFunction.projection 0))
      (Language.DefinableFunction.const f) (Language.DefinableFunction.const A)
      (Language.DefinableFunction.projection 1)
  have hTotal : ∀ z ∈ f, ∃ C ∈ cumulativeHierarchy (ω : V), P z C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf z hz)
    simpa only [P, HFAuxRecursionStepAccepted, kpair.π₁_kpair, kpair.π₂_kpair] using
      hComplete A B f x y hfHF hf hLocalGraph hx hy hz
  obtain ⟨C, hC, hAccepted⟩ := exists_hf_common_support P hP
    (isFinite_of_mem_cumulativeHierarchy_omega hfHF)
    (fun z _hz S T hST hAccept ↦ hMono _ _ _ _ _ _ hST hAccept) hTotal
  obtain ⟨n, hn, hAn, hBn⟩ :=
    isLimitOrdinal_omega.exists_common_cumulativeHierarchy_stage hAHF hBHF
  let U := cumulativeHierarchy n
  have hU : IsTransitive U := cumulativeHierarchy_isTransitive (IsOrdinal.nat hn)
  have hUHF : U ∈ cumulativeHierarchy (ω : V) :=
    cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega hn
  obtain ⟨c, hc, D, hD, E, hE, g, hg, hDecode⟩ := exists_hf_boundedHFMembershipWitness hUHF
  refine ⟨U, hUHF, A, hAHF, B, hBHF, f, hfHF, c, hc, D, hD, E, hE, g, hg, C, hC, ?_⟩
  apply (eval_boundedHFAuxRecursionWitness_iff φ _).mpr
  refine ⟨mem_domain_of_kpair_mem hPair, ?_, hPair⟩
  apply (eval_boundedHFAuxRecursionCertificate_iff φ _).mpr
  refine ⟨hDecode, hU, hU.transitive A hAn, hU.transitive B hBn, hf, ?_⟩
  intro x _hx y _hy hxy
  have hAcc := hAccepted ⟨x, y⟩ₖ hxy
  simp only [P, HFAuxRecursionStepAccepted, kpair.π₁_kpair, kpair.π₂_kpair] at hAcc
  exact hAcc
end
end FFL.FirstOrder.SetTheory
