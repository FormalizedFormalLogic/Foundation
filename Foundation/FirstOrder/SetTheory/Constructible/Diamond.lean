module

public import Foundation.FirstOrder.SetTheory.Cardinal.Choice
public import Foundation.FirstOrder.SetTheory.Cardinal.Power
public import Foundation.FirstOrder.SetTheory.Club.Basic
public import Foundation.FirstOrder.SetTheory.Club.Normal
public import Foundation.FirstOrder.SetTheory.Constructible.Condensation
public import Foundation.FirstOrder.SetTheory.Constructible.GodelOperations
public import Foundation.FirstOrder.SetTheory.Constructible.Hierarchy
public import Foundation.FirstOrder.SetTheory.Constructible.LocalOrder
public import Foundation.FirstOrder.SetTheory.Constructible.WellOrderGCH
public import Foundation.FirstOrder.SetTheory.Measure.Series
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet

/-!
# Jensen Diamond Principle in L and Relative Consistency

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### BoundedClubFormulas -/

namespace FFL.FirstOrder.SetTheory
section

/-- Membership-bounded limit-point predicate for ordinal subsets. -/
def boundedOrdinalLimitPointGraph {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![δ] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBex δ ⊤ ⋏
      membershipBall δ
        (membershipBex (Rew.bShift A)
          (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift (Rew.bShift δ)] ⋏
            Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

/-- Membership-bounded closed-subset predicate on an ordinal. -/
def boundedClosedInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![α] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBall A (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift α]) ⋏
      membershipBall α
        (boundedOrdinalLimitPointGraph (Rew.bShift A) #0 🡒
          Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift A]))

/-- Membership-bounded unbounded-subset predicate on an ordinal. -/
def boundedUnboundedInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  (Rew.bind ![α] Empty.elim ▹ IsOrdinal.dfn) ⋏
    (membershipBall A (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift α]) ⋏
      membershipBall α
        (membershipBex (Rew.bShift A)
          (Semiformula.rel Language.Set.Rel.mem ![#1, #0])))

/-- Membership-bounded club predicate on an ordinal. -/
def boundedClubInOrdinalGraph {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedClosedInOrdinalGraph A α ⋏ boundedUnboundedInOrdinalGraph A α

def boundedClubInOrdinal : Semisentence ℒₛₑₜ 2 :=
  boundedClubInOrdinalGraph #0 #1

/-- Membership-bounded test for `a ∩ x ≠ y`, avoiding an unbounded intersection graph. -/
def boundedInterNeqGraph {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex a
      (Semiformula.rel Language.Set.Rel.mem ![#0, Rew.bShift x] ⋏
        Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift y]) ⋎
    membershipBex y
      (Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift a] ⋎
        Semiformula.nrel Language.Set.Rel.mem ![#0, Rew.bShift x])

theorem boundedOrdinalLimitPointGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedOrdinalLimitPointGraph A δ) :=
  .and (isOrdinal_membershipBounded.apply ![δ])
    (.and (.bex δ .verum) (.ball δ (.bex _ (.and (.rel _ _) (.rel _ _)))))

theorem boundedClosedInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedClosedInOrdinalGraph A α) :=
  .and (isOrdinal_membershipBounded.apply ![α])
    (.and (.ball A (.rel _ _))
      (.ball α ((boundedOrdinalLimitPointGraph_membershipBounded _ _).imp (.rel _ _))))

theorem boundedUnboundedInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedUnboundedInOrdinalGraph A α) :=
  .and (isOrdinal_membershipBounded.apply ![α])
    (.and (.ball A (.rel _ _)) (.ball α (.bex _ (.rel _ _))))

theorem boundedClubInOrdinalGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedClubInOrdinalGraph A α) :=
  .and (boundedClosedInOrdinalGraph_membershipBounded A α)
    (boundedUnboundedInOrdinalGraph_membershipBounded A α)

theorem boundedClubInOrdinal_membershipBounded :
    IsMembershipBounded boundedClubInOrdinal :=
  boundedClubInOrdinalGraph_membershipBounded #0 #1

theorem boundedInterNeqGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInterNeqGraph a x y) :=
  .or (.bex a (.and (.rel _ _) (.nrel _ _)))
    (.bex y (.or (.nrel _ _) (.nrel _ _)))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_boundedOrdinalLimitPointGraph_iff {ξ : Type*} {n : ℕ}
    (A δ : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedOrdinalLimitPointGraph A δ) ↔
      IsOrdinalLimitPoint (A.val e ε) (δ.val e ε) := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedOrdinalLimitPointGraph A δ) ↔
      IsOrdinal (δ.val e ε) ∧
        (∃ x, x ∈ δ.val e ε) ∧
        ∀ y ∈ δ.val e ε, ∃ x ∈ A.val e ε, x ∈ δ.val e ε ∧ y ∈ x := by
    simp [boundedOrdinalLimitPointGraph, Semiformula.eval_rew, Function.comp_def,
      Empty.eq_elim, Matrix.constant_eq_singleton, Tarski.Structure.rel]
  rw [hEval, IsOrdinalLimitPoint]
  constructor
  · rintro ⟨hδ, ⟨x₀, hx₀⟩, hCof⟩
    refine ⟨hδ, ?_, subset_antisymm ?_ ?_⟩
    · simpa only [zero_def] using ne_empty_iff_isNonempty.mpr ⟨x₀, hx₀⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp hy
      exact hδ.transitive x (mem_inter_iff.mp hx).2 y hyx
    · intro y hy
      obtain ⟨x, hxA, hxδ, hyx⟩ := hCof y hy
      exact mem_sUnion_iff.mpr ⟨x, mem_inter_iff.mpr ⟨hxA, hxδ⟩, hyx⟩
  · rintro ⟨hδ, hNe, hEq⟩
    obtain ⟨x₀, hx₀⟩ := ne_empty_iff_isNonempty.mp (by simpa only [zero_def] using hNe)
    refine ⟨hδ, ⟨x₀, hx₀⟩, ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp (hEq.symm ▸ hy)
    obtain ⟨hxA, hxδ⟩ := mem_inter_iff.mp hx
    exact ⟨x, hxA, hxδ, hyx⟩

theorem eval_boundedClosedInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedClosedInOrdinalGraph A α) ↔
      IsClosedInOrdinal (A.val e ε) (α.val e ε) := by
  simp [boundedClosedInOrdinalGraph, eval_boundedOrdinalLimitPointGraph_iff,
    Semiformula.eval_rew, Function.comp_def, Empty.eq_elim, Matrix.constant_eq_singleton,
    IsClosedInOrdinal, subset_def, Tarski.Structure.rel]

theorem eval_boundedUnboundedInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedUnboundedInOrdinalGraph A α) ↔
      IsUnboundedInOrdinal (A.val e ε) (α.val e ε) := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedUnboundedInOrdinalGraph A α) ↔
      IsOrdinal (α.val e ε) ∧ A.val e ε ⊆ α.val e ε ∧
        ∀ y ∈ α.val e ε, ∃ x ∈ A.val e ε, y ∈ x := by
    simp [boundedUnboundedInOrdinalGraph, Semiformula.eval_rew, Function.comp_def,
      Empty.eq_elim, Matrix.constant_eq_singleton, subset_def, Tarski.Structure.rel]
  rw [hEval, IsUnboundedInOrdinal, IsCofinal]
  constructor
  · rintro ⟨hα, hSub, hCof⟩
    refine ⟨hα, hSub, subset_antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp hy
      exact hα.transitive x (hSub x hx) y hyx
    · intro y hy
      obtain ⟨x, hx, hyx⟩ := hCof y hy
      exact mem_sUnion_iff.mpr ⟨x, hx, hyx⟩
  · rintro ⟨hα, hSub, hEq⟩
    refine ⟨hα, hSub, ?_⟩
    intro y hy
    obtain ⟨x, hx, hyx⟩ := mem_sUnion_iff.mp (hEq.symm ▸ hy)
    exact ⟨x, hx, hyx⟩

theorem eval_boundedClubInOrdinalGraph_iff {ξ : Type*} {n : ℕ}
    (A α : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedClubInOrdinalGraph A α) ↔
      IsClubInOrdinal (A.val e ε) (α.val e ε) := by
  simp [boundedClubInOrdinalGraph, eval_boundedClosedInOrdinalGraph_iff,
    eval_boundedUnboundedInOrdinalGraph_iff, IsClubInOrdinal]

@[simp] theorem eval_boundedClubInOrdinal_iff (e : Fin 2 → V) :
    V ⊧/e boundedClubInOrdinal ↔ IsClubInOrdinal (e 0) (e 1) :=
  eval_boundedClubInOrdinalGraph_iff #0 #1 e Empty.elim

instance boundedClubInOrdinal.defined :
    ℒₛₑₜ-relation[V] IsClubInOrdinal via boundedClubInOrdinal :=
  ⟨eval_boundedClubInOrdinal_iff⟩

theorem eval_boundedInterNeqGraph_iff {ξ : Type*} {n : ℕ}
    (a x y : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInterNeqGraph a x y) ↔
      a.val e ε ∩ x.val e ε ≠ y.val e ε := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedInterNeqGraph a x y) ↔
      (∃ z ∈ a.val e ε, z ∈ x.val e ε ∧ z ∉ y.val e ε) ∨
      (∃ z ∈ y.val e ε, z ∉ a.val e ε ∨ z ∉ x.val e ε) := by
    simp [boundedInterNeqGraph]
    rfl
  rw [hEval]
  constructor
  · rintro (⟨z, hza, hzx, hzy⟩ | ⟨z, hzy, hzn⟩) hEq
    · exact hzy (hEq ▸ mem_inter_iff.mpr ⟨hza, hzx⟩)
    · have hz := mem_inter_iff.mp (hEq.symm ▸ hzy)
      exact hzn.elim (fun h ↦ h hz.1) (fun h ↦ h hz.2)
  · intro hNe
    by_contra hNot
    push Not at hNot
    apply hNe
    apply mem_ext
    intro z
    rw [mem_inter_iff]
    exact ⟨fun ⟨hza, hzx⟩ ↦ hNot.1 z hza hzx, fun hzy ↦ hNot.2 z hzy⟩

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleDiamondCollapse -/

namespace FFL.FirstOrder.SetTheory
section

/-- Bounded injectivity check relative to explicit domain and codomain bounds. -/
private def boundedInjectiveGraph {ξ : Type*} {n : ℕ}
    (f A B : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall A
    (membershipBall (Rew.bShift A)
      (membershipBall (Rew.bShift (Rew.bShift B))
        ((boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #2 #0 ⋏
          boundedPairMemGraph (Rew.bShift (Rew.bShift (Rew.bShift f))) #1 #0) 🡒
          Semiformula.rel Language.Eq.eq ![#2, #1])))

private def boundedInjectionFormula : Semisentence ℒₛₑₜ 3 :=
  boundedFunctionGraph #0 #1 #2 ⋏ boundedInjectiveGraph #0 #1 #2

private theorem boundedInjectiveGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (f A B : Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (boundedInjectiveGraph f A B) :=
  .ball A (.ball _ (.ball _
    ((IsMembershipBounded.and (boundedPairMemGraph_membershipBounded _ _ _)
      (boundedPairMemGraph_membershipBounded _ _ _)).imp (.rel _ _))))

private theorem boundedInjectionFormula_membershipBounded :
    IsMembershipBounded boundedInjectionFormula :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (boundedInjectiveGraph_membershipBounded _ _ _)

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_boundedInjectionFormula_iff (e : Fin 3 → V) :
    V ⊧/e boundedInjectionFormula ↔ e 0 ∈ e 2 ^ e 1 ∧ Injective (e 0) := by
  have hEval : V ⊧/e boundedInjectionFormula ↔
      e 0 ∈ e 2 ^ e 1 ∧
        ∀ x₁ ∈ e 1, ∀ x₂ ∈ e 1, ∀ y ∈ e 2,
          ⟨x₁, y⟩ₖ ∈ e 0 → ⟨x₂, y⟩ₖ ∈ e 0 → x₁ = x₂ := by
    simp [boundedInjectionFormula, boundedInjectiveGraph]
  rw [hEval]
  refine and_congr_right fun hf ↦ ?_
  constructor
  · intro hInj x₁ x₂ y h₁ h₂
    have hm₁ := mem_of_mem_functions hf h₁
    have hm₂ := mem_of_mem_functions hf h₂
    exact hInj x₁ hm₁.1 x₂ hm₂.1 y hm₁.2 h₁ h₂
  · intro hInj x₁ _ x₂ _ y _ h₁ h₂
    exact hInj x₁ x₂ y h₁ h₂


/-- Generalized condensation capture: every constructible subset of a transitive
constructible set of size at most `κ` belongs to `L_{κ⁺}`. -/
theorem HasChoice.constructibleSubset_of_transitive_mem_hartogsStage (hAC : HasChoice V)
    {κ T x : V} (hκ : IsCardinal κ) (hω : (ω : V) ⊆ κ)
    (hT : IsTransitive T) (hTSize : T ≤# κ) (hTC : ∀ t ∈ T, IsConstructible t)
    (hxT : x ⊆ T) (hx : IsConstructible x) :
    x ∈ constructibleHierarchy (hartogs κ) := by
  have hSeed : ∀ t ∈ insert x T, IsConstructible t := by
    intro t ht
    rcases mem_insert.mp ht with rfl | htT
    · exact hx
    · exact hTC t htT
  have hSize : insert x T ≤# κ := hAC.union_cardLE_of_bound hκ hω
    ((IsFinite.singleton x).cardLE_of_omega_subset hω) hTSize
  obtain ⟨δ, H, hδ, _, hElem, hSeedH, hHκ⟩ :=
    exists_small_elementary_constructibleHierarchy_above hAC hκ hω hSeed hSize hκ.1
  obtain ⟨β, hβ, _, he⟩ := hElem.exists_collapse_stage_mem_hartogs hδ hHκ
  apply constructibleHierarchy_subset_of_mem (hartogs_isOrdinal κ) hβ
  rw [← he]
  exact mem_setMembershipCollapse.mpr ⟨x, hSeedH x (mem_insert.mpr (Or.inl rfl)),
    setMembershipCollapseMap_eq_self_of_subset_transitive hT
      (fun t ht ↦ hSeedH t (mem_insert.mpr (Or.inr ht)))
      (hSeedH x (mem_insert.mpr (Or.inl rfl))) hxT⟩

theorem omega_mem_hartogs_omega : (ω : V) ∈ hartogs (ω : V) :=
  self_mem_hartogs_of_isOrdinal IsOrdinal.ω

theorem omega_subset_hartogs_omega : (ω : V) ⊆ hartogs (ω : V) :=
  (hartogs_isOrdinal (ω : V)).transitive _ omega_mem_hartogs_omega

theorem isLimitOrdinal_hartogs_omega : IsLimitOrdinal (hartogs (ω : V)) :=
  isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega

theorem hartogs_omega_mem_omega2 : hartogs (ω : V) ∈ hartogs (hartogs (ω : V)) :=
  self_mem_hartogs_of_isOrdinal (hartogs_isOrdinal (ω : V))

theorem omega_subset_omega2 : (ω : V) ⊆ hartogs (hartogs (ω : V)) :=
  subset_trans omega_subset_hartogs_omega
    ((hartogs_isOrdinal _).transitive _ hartogs_omega_mem_omega2)

theorem isLimitOrdinal_omega2 : IsLimitOrdinal (hartogs (hartogs (ω : V))) :=
  isLimitOrdinal_of_isCardinal_of_ω_subset (hartogs_isCardinal _) omega_subset_omega2

theorem subset_mem_constructibleHierarchy_omega1_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {α x : V}
    (hα : α ∈ hartogs (ω : V)) (hx : x ⊆ α) :
    x ∈ constructibleHierarchy (hartogs (ω : V)) :=
  (hasChoice_of_constructibility hVL).constructibleSubset_of_transitive_mem_hartogsStage
    isCardinal_ω (subset_refl _) ((hartogs_isOrdinal (ω : V)).of_mem hα).toIsTransitive
    (cardLE_of_mem_hartogs hα) (fun t _ ↦ hVL t) hx (hVL x)

theorem subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {x : V}
    (hx : x ⊆ constructibleHierarchy (hartogs (ω : V))) :
    x ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
  let hAC := hasChoice_of_constructibility hVL
  hAC.constructibleSubset_of_transitive_mem_hartogsStage
    (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega
    (constructibleHierarchy_isTransitive (hartogs_isOrdinal (ω : V)))
    (hAC.constructibleHierarchy_cardEQ (hartogs_isCardinal (ω : V)) omega_subset_hartogs_omega).le
    (fun t _ ↦ hVL t) hx (hVL x)

theorem diamondSeq_mem_constructibleHierarchy_omega2_of_constructibility
    (hVL : ∀ x : V, IsConstructible x) {A : V}
    (hA : A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)))
    (hSub : ∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) :
    A ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := by
  apply subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
  intro p hp
  obtain ⟨α, hα, y, _, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hA p hp)
  have hy : y = A ‘ α := (value_eq_of_kpair_mem hA hp).symm
  exact (constructibleHierarchy_limit_godelClosed isLimitOrdinal_hartogs_omega).kpair
    (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) α hα)
    (subset_mem_constructibleHierarchy_omega1_of_constructibility hVL hα (hy ▸ hSub α hα))

/-- Witness reflection into an elementary subset `H ≺ M` for any membership-bounded
matrix when `M` is transitive. -/
theorem IsInternalSetElementarySubset.exists_witness_of_bounded
    {H M : V} (hElem : IsInternalSetElementarySubset H M) (hM : IsTransitive M)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ H)
    (hEx : ∃ w ∈ M, V ⊧/(w :> e) φ) :
    ∃ w ∈ H, V ⊧/(w :> e) φ := by
  have hMEx : evalInSet M e Empty.elim (∃¹ φ) := by
    rw [evalInSet_exs_iff]
    obtain ⟨w, hwM, hw⟩ := hEx
    exact ⟨w, hwM, (hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
      (w :> e) Empty.elim (Fin.cases hwM (fun i ↦ hElem.1 _ (he i))) (fun i ↦ nomatch i)).mpr hw⟩
  obtain ⟨w, hwH, hwHφ⟩ := (evalInSet_exs_iff H e Empty.elim φ).mp
    ((hElem.evalInSet_iff (∃¹ φ) e he).mpr hMEx)
  have hwMφ := (hElem.evalInSet_iff φ (w :> e) (Fin.cases hwH he)).mp hwHφ
  exact ⟨w, hwH, (hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    (w :> e) Empty.elim (Fin.cases (hElem.1 w hwH) (fun i ↦ hElem.1 _ (he i)))
    (fun i ↦ nomatch i)).mp hwMφ⟩

/-- Membership-bounded formulas with parameters in `H` are preserved identically
by the canonical Mostowski collapse of `H ≺ M`. -/
theorem IsInternalSetElementarySubset.collapse_eval_bounded_iff
    {H M : V} (hElem : IsInternalSetElementarySubset H M) (hM : IsTransitive M)
    {n : ℕ} {φ : Semisentence ℒₛₑₜ n} (hφ : IsMembershipBounded φ)
    (e : Fin n → V) (he : ∀ i, e i ∈ H) :
    V ⊧/e φ ↔ V ⊧/(setMembershipCollapseMap H ∘ e) φ := by
  have h1 := hφ.evalInSet_iff (fun a ha b hb ↦ hM.transitive a ha b hb)
    e Empty.elim (fun i ↦ hElem.1 _ (he i)) (fun i ↦ nomatch i)
  have h2 := hElem.collapse_evalInSet_iff hM φ e he
  have hIso := hElem.collapse_isClassMembershipIso hM
  have h3 := hφ.evalInSet_iff
    (fun a ha b hb ↦ (setMembershipCollapse_isTransitive H).transitive a ha b hb)
    (setMembershipCollapseMap H ∘ e) Empty.elim
    (fun i ↦ hIso.mapsTo _ (he i)) (fun i ↦ nomatch i)
  exact h1.symm.trans (h2.trans h3)

section CountableHull

variable (hVL : ∀ x : V, IsConstructible x)
  {H : V}
  (hElem : IsInternalSetElementarySubset H (constructibleHierarchy (hartogs (hartogs (ω : V)))))
  (hωH : (ω : V) ⊆ H)
  (hωMem : (ω : V) ∈ H)

include hElem in
private theorem hull_kpair_mem_of_mem {x y : V}
    (hx : x ∈ H) (hy : y ∈ H) : ⟨x, y⟩ₖ ∈ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hPairM : ⟨x, y⟩ₖ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    (constructibleHierarchy_limit_godelClosed isLimitOrdinal_omega2).kpair
      (hElem.1 x hx) (hElem.1 y hy)
  obtain ⟨p, hpH, hpEq⟩ := hElem.exists_witness_of_bounded hM boundedKPair_membershipBounded
    ![x, y] (Fin.cases hx (Fin.cases hy (fun i ↦ Fin.elim0 i)))
    ⟨⟨x, y⟩ₖ, hPairM, (eval_boundedKPair_iff ![⟨x, y⟩ₖ, x, y]).mpr rfl⟩
  have hEq : p = ⟨x, y⟩ₖ := (eval_boundedKPair_iff ![p, x, y]).mp hpEq
  exact hEq ▸ hpH

include hElem in
theorem hull_kpair_components_mem {p x y : V}
    (hp : p ∈ H) (hEq : p = ⟨x, y⟩ₖ) : x ∈ H ∧ y ∈ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hpM : p ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := hElem.1 p hp
  have hxM : x ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive _ (hM.transitive _ hpM {x} (by simp [hEq, kpair])) x (by simp)
  have hyM : y ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive _ (hM.transitive _ hpM {x, y} (by simp [hEq, kpair])) y (by simp)
  obtain ⟨x', hx'H, hx'Eq⟩ := hElem.exists_witness_of_bounded hM boundedPi1_membershipBounded
    ![p] (Fin.cases hp (fun i ↦ Fin.elim0 i))
    ⟨x, hxM, (eval_boundedPi1_iff ![x, p]).mpr (by simp [hEq])⟩
  obtain ⟨y', hy'H, hy'Eq⟩ := hElem.exists_witness_of_bounded hM boundedPi2_membershipBounded
    ![p] (Fin.cases hp (fun i ↦ Fin.elim0 i))
    ⟨y, hyM, (eval_boundedPi2_iff ![y, p]).mpr (by simp [hEq])⟩
  have h1 : x' = x := by simpa [hEq] using (eval_boundedPi1_iff ![x', p]).mp hx'Eq
  have h2 : y' = y := by simpa [hEq] using (eval_boundedPi2_iff ![y', p]).mp hy'Eq
  exact ⟨h1 ▸ hx'H, h2 ▸ hy'H⟩

include hElem in
theorem hull_collapseMap_kpair {p x y : V}
    (hp : p ∈ H) (hEq : p = ⟨x, y⟩ₖ) :
    setMembershipCollapseMap H p =
      ⟨setMembershipCollapseMap H x, setMembershipCollapseMap H y⟩ₖ := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  obtain ⟨hxH, hyH⟩ := hull_kpair_components_mem hElem hp hEq
  have h := (hElem.collapse_eval_bounded_iff hM boundedKPair_membershipBounded
    ![p, x, y] (Fin.cases hp (Fin.cases hxH (Fin.cases hyH (fun i ↦ Fin.elim0 i))))).mp
      ((eval_boundedKPair_iff ![p, x, y]).mpr hEq)
  have hVec : setMembershipCollapseMap H ∘ ![p, x, y] =
      ![setMembershipCollapseMap H p, setMembershipCollapseMap H x,
        setMembershipCollapseMap H y] := by
    funext i; fin_cases i <;> rfl
  rw [hVec] at h
  exact (eval_boundedKPair_iff _).mp h

include hVL hElem hωH hωMem in
/-- Every countable ordinal in `H` is a subset of `H`, because `H` reflects an
injection `γ → ω` from `L_{ω₂}` and contains all of `ω`. -/
theorem hull_inter_omega1_subset {γ : V} (hγH : γ ∈ H) (hγω₁ : γ ∈ hartogs (ω : V)) :
    γ ⊆ H := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  obtain ⟨f₀, hf₀, hf₀Inj⟩ := cardLE_of_mem_hartogs hγω₁
  have hf₀M : f₀ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) := by
    apply subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
    intro p hp
    obtain ⟨ξ, hξγ, n, hnω, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf₀ p hp)
    exact (constructibleHierarchy_limit_godelClosed isLimitOrdinal_hartogs_omega).kpair
      (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) ξ
        ((hartogs_isOrdinal (ω : V)).transitive γ hγω₁ ξ hξγ))
      (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V)) n
        (omega_subset_hartogs_omega n hnω))
  obtain ⟨f, hfH, hfSpec⟩ := hElem.exists_witness_of_bounded hM
    boundedInjectionFormula_membershipBounded ![γ, (ω : V)]
    (Fin.cases hγH (Fin.cases hωMem (fun i ↦ Fin.elim0 i)))
    ⟨f₀, hf₀M, (eval_boundedInjectionFormula_iff ![f₀, γ, (ω : V)]).mpr ⟨hf₀, hf₀Inj⟩⟩
  obtain ⟨hfFun, hfInj⟩ := (eval_boundedInjectionFormula_iff ![f, γ, (ω : V)]).mp hfSpec
  intro ξ hξγ
  obtain ⟨n, hnω, hRow⟩ := exists_of_mem_function hfFun ξ hξγ
  have hξM : ξ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
    hM.transitive γ (hElem.1 γ hγH) ξ hξγ
  obtain ⟨x, hxH, hxRow⟩ := hElem.exists_witness_of_bounded hM
    (boundedPairMemGraph_membershipBounded (#1 : Semiterm ℒₛₑₜ Empty 3) #0 #2)
    ![f, n] (Fin.cases hfH (Fin.cases (hωH n hnω) (fun i ↦ Fin.elim0 i)))
    ⟨ξ, hξM, (eval_boundedPairMemGraph_iff ![ξ, f, n] Empty.elim #1 #0 #2).mpr hRow⟩
  have hxPair : ⟨x, n⟩ₖ ∈ f :=
    (eval_boundedPairMemGraph_iff ![x, f, n] Empty.elim #1 #0 #2).mp hxRow
  have hxEq : x = ξ := hfInj x ξ n hxPair hRow
  exact hxEq ▸ hxH

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_isOrdinal : IsOrdinal (H ∩ hartogs (ω : V)) := by
  refine { transitive := ?_, trichotomy := ?_ }
  · intro γ hγ ξ hξγ
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγ
    exact mem_inter_iff.mpr
      ⟨hull_inter_omega1_subset hVL hElem hωH hωMem hγH hγω₁ ξ hξγ,
        (hartogs_isOrdinal (ω : V)).transitive γ hγω₁ ξ hξγ⟩
  · intro x hx y hy
    exact (hartogs_isOrdinal (ω : V)).trichotomy
      x (mem_inter_iff.mp hx).2 y (mem_inter_iff.mp hy).2

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_mem_omega1 (hCount : H ≤# (ω : V)) :
    H ∩ hartogs (ω : V) ∈ hartogs (ω : V) :=
  mem_hartogs_of_isOrdinal (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem)
    ((cardLE_of_subset (fun _ hx ↦ (mem_inter_iff.mp hx).1)).trans hCount)

include hVL hElem hωH hωMem in
theorem hull_inter_omega1_isLimitOrdinal : IsLimitOrdinal (H ∩ hartogs (ω : V)) := by
  have hOrd := hull_inter_omega1_isOrdinal hVL hElem hωH hωMem
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  refine ⟨hOrd, ?_, ?_⟩
  · intro hZero
    have h0 : (0 : V) ∈ H ∩ hartogs (ω : V) :=
      mem_inter_iff.mpr ⟨hωH 0 zero_mem_ω, omega_subset_hartogs_omega 0 zero_mem_ω⟩
    rw [hZero, zero_def] at h0
    exact not_mem_empty h0
  · intro γ hγMem
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγMem
    have hSuccω₁ : succ γ ∈ hartogs (ω : V) :=
      isLimitOrdinal_hartogs_omega.succ_mem hγω₁
    have hSuccM : succ γ ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      ordinal_subset_constructibleHierarchy (hartogs_isOrdinal _) _
        ((hartogs_isOrdinal _).transitive _ hartogs_omega_mem_omega2 _ hSuccω₁)
    obtain ⟨y, hyH, hyEq⟩ := hElem.exists_witness_of_bounded hM
      (boundedInsertGraph_membershipBounded (#0 : Semiterm ℒₛₑₜ Empty 2) #1 #1)
      ![γ] (Fin.cases hγH (fun i ↦ Fin.elim0 i))
      ⟨succ γ, hSuccM, (eval_boundedInsertGraph_iff #0 #1 #1 ![succ γ, γ] Empty.elim).mpr rfl⟩
    have hySucc : y = succ γ :=
      (eval_boundedInsertGraph_iff #0 #1 #1 ![y, γ] Empty.elim).mp hyEq
    exact mem_inter_iff.mpr ⟨hySucc ▸ hyH, hSuccω₁⟩

include hVL hElem hωH hωMem in
theorem hull_collapseMap_eq_self_of_mem_inter {ξ : V}
    (hξ : ξ ∈ H ∩ hartogs (ω : V)) :
    setMembershipCollapseMap H ξ = ξ := by
  have hT := (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem).toIsTransitive
  exact transitiveCollapse_eq_self_on_transitive_subclass
    (fun z : V ↦ z ∈ H) (fun z : V ↦ z ∈ H ∩ hartogs (ω : V))
    (by zdef) (by zdef)
    (fun a ha b hb ↦ hT.transitive a ha b hb)
    (fun z hz ↦ (mem_inter_iff.mp hz).1) ξ hξ

include hVL hElem hωH hωMem in
theorem hull_collapseMap_omega1 (hω₁H : hartogs (ω : V) ∈ H) :
    setMembershipCollapseMap H (hartogs (ω : V)) = H ∩ hartogs (ω : V) := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hω₁H, mem_inter_iff]
  constructor
  · rintro ⟨y, hyH, hyω₁, rfl⟩
    rw [hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem (mem_inter_iff.mpr ⟨hyH, hyω₁⟩)]
    exact ⟨hyH, hyω₁⟩
  · rintro ⟨hzH, hzω₁⟩
    exact ⟨z, hzH, hzω₁,
      (hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem
        (mem_inter_iff.mpr ⟨hzH, hzω₁⟩)).symm⟩

include hVL hElem hωH hωMem in
theorem hull_collapseMap_subset_omega1 {Y : V} (hYH : Y ∈ H) (hY : Y ⊆ hartogs (ω : V)) :
    setMembershipCollapseMap H Y = Y ∩ (H ∩ hartogs (ω : V)) := by
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hYH, mem_inter_iff]
  constructor
  · rintro ⟨y, hyH, hyY, rfl⟩
    have hyInter : y ∈ H ∩ hartogs (ω : V) := mem_inter_iff.mpr ⟨hyH, hY y hyY⟩
    rw [hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hyInter]
    exact ⟨hyY, hyInter⟩
  · rintro ⟨hzY, hzInter⟩
    exact ⟨z, (mem_inter_iff.mp hzInter).1, hzY,
      (hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hzInter).symm⟩

include hVL hElem hωH hωMem in
/-- The collapse map restricts an `ω₁`-sequence `A ∈ H` of subsets `A ‘ ξ ⊆ ξ`
to the initial segment `A ↾ (H ∩ ω₁)`. -/
theorem hull_collapseMap_diamondSeq {A : V} (hAH : A ∈ H)
    (hA : A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)))
    (hSub : ∀ ξ ∈ hartogs (ω : V), A ‘ ξ ⊆ ξ) :
    setMembershipCollapseMap H A = A ↾ (H ∩ hartogs (ω : V)) := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hT := (hull_inter_omega1_isOrdinal hVL hElem hωH hωMem).toIsTransitive
  have hTH : H ∩ hartogs (ω : V) ⊆ H := fun _ hx ↦ (mem_inter_iff.mp hx).1
  apply mem_ext
  intro z
  rw [mem_setMembershipCollapseMap hAH]
  constructor
  · rintro ⟨p, hpH, hpA, rfl⟩
    obtain ⟨ξ, hξω₁, y, _, hPair⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hA p hpA)
    obtain ⟨hξH, hyH⟩ := hull_kpair_components_mem hElem hpH hPair
    have hξInter : ξ ∈ H ∩ hartogs (ω : V) := mem_inter_iff.mpr ⟨hξH, hξω₁⟩
    have hySub : y ⊆ H ∩ hartogs (ω : V) := by
      have hyEq : y = A ‘ ξ := (value_eq_of_kpair_mem hA (hPair ▸ hpA)).symm
      intro t ht
      exact hT.transitive ξ hξInter t (hSub ξ hξω₁ t (hyEq ▸ ht))
    rw [hull_collapseMap_kpair hElem hpH hPair,
      hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hξInter,
      setMembershipCollapseMap_eq_self_of_subset_transitive hT hTH hyH hySub]
    exact kpair_mem_restrict_iff.mpr ⟨hPair ▸ hpA, hξInter⟩
  · intro hz
    obtain ⟨ξ, hξInter', y, _, rfl⟩ := mem_prod_iff.mp
      (subset_prod_of_mem_function
        (restrict_mem_function_of_subset hA (fun _ hx ↦ (mem_inter_iff.mp hx).2)) z hz)
    obtain ⟨hRowA, hξInter⟩ := kpair_mem_restrict_iff.mp hz
    obtain ⟨hξH, hξω₁⟩ := mem_inter_iff.mp hξInter
    have hyEq : y = A ‘ ξ := (value_eq_of_kpair_mem hA hRowA).symm
    have hyM : y ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      hM.transitive _ (hM.transitive _ (hM.transitive _ (hElem.1 A hAH) _ hRowA)
        {ξ, y} (by simp [kpair])) y (by simp)
    obtain ⟨y', hy'H, hy'Val⟩ := hElem.exists_witness_of_bounded hM boundedValue_membershipBounded
      ![A, ξ] (Fin.cases hAH (Fin.cases hξH (fun i ↦ Fin.elim0 i)))
      ⟨y, hyM, (eval_boundedValue_iff ![y, A, ξ]).mpr hyEq⟩
    have hyH : y ∈ H := by
      have hEq' : y' = A ‘ ξ := (eval_boundedValue_iff ![y', A, ξ]).mp hy'Val
      exact (hyEq.trans hEq'.symm) ▸ hy'H
    have hpH : ⟨ξ, y⟩ₖ ∈ H := hull_kpair_mem_of_mem hElem hξH hyH
    have hySub : y ⊆ H ∩ hartogs (ω : V) := fun t ht ↦
      hT.transitive ξ hξInter t (hSub ξ hξω₁ t (hyEq ▸ ht))
    refine ⟨⟨ξ, y⟩ₖ, hpH, hRowA, ?_⟩
    rw [hull_collapseMap_kpair hElem hpH rfl,
      hull_collapseMap_eq_self_of_mem_inter hVL hElem hωH hωMem hξInter,
      setMembershipCollapseMap_eq_self_of_subset_transitive hT hTH hyH hySub]

include hVL hElem hωH hωMem in
/-- Every club `C ⊆ ω₁` belonging to the countable hull `H` contains `H ∩ ω₁`. -/
theorem hull_inter_omega1_mem_club (hCount : H ≤# (ω : V))
    {C : V} (hCH : C ∈ H) (hClub : IsClubInOrdinal C (hartogs (ω : V))) :
    H ∩ hartogs (ω : V) ∈ C := by
  have hM := constructibleHierarchy_isTransitive (hartogs_isOrdinal (hartogs (ω : V)))
  have hLim := hull_inter_omega1_isLimitOrdinal hVL hElem hωH hωMem
  have hMemω₁ := hull_inter_omega1_mem_omega1 hVL hElem hωH hωMem hCount
  apply hClub.1.2.2 _ hMemω₁
  refine ⟨hLim.1, hLim.2.1, subset_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_sUnion_iff.mp hx
    exact hLim.1.transitive y (mem_inter_iff.mp hy).2 x hxy
  · intro γ hγ
    obtain ⟨hγH, hγω₁⟩ := mem_inter_iff.mp hγ
    obtain ⟨η, hηC, hγη⟩ := mem_sUnion_iff.mp (hClub.2.2.2.symm ▸ hγω₁)
    have hηM : η ∈ constructibleHierarchy (hartogs (hartogs (ω : V))) :=
      hM.transitive C (hElem.1 C hCH) η hηC
    let φ : Semisentence ℒₛₑₜ 3 :=
      Semiformula.rel Language.Set.Rel.mem ![#0, #1] ⋏
        Semiformula.rel Language.Set.Rel.mem ![#2, #0]
    have hφ : IsMembershipBounded φ := .and (.rel _ _) (.rel _ _)
    obtain ⟨η', hη'H, hη'Spec⟩ := hElem.exists_witness_of_bounded hM hφ ![C, γ]
      (Fin.cases hCH (Fin.cases hγH (fun i ↦ Fin.elim0 i)))
      ⟨η, hηM, by simpa [φ, rel_mem_iff] using And.intro hηC hγη⟩
    have hBoth : η' ∈ C ∧ γ ∈ η' := by simpa [φ, rel_mem_iff] using hη'Spec
    exact mem_sUnion_iff.mpr ⟨η',
      mem_inter_iff.mpr ⟨hBoth.1, mem_inter_iff.mpr ⟨hη'H, hClub.1.2.1 η' hBoth.1⟩⟩,
      hBoth.2⟩

end CountableHull
end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleDiamondFormulas -/

namespace FFL.FirstOrder.SetTheory
section

/-- Membership-bounded disagreement test: every `ξ ∈ c` has some graph row
`⟨ξ, y⟩ₖ ∈ f` with `a ∩ ξ ≠ y`. -/
def boundedDiamondDisagreesGraph {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBall c
    (membershipBex (Rew.bShift f)
      (membershipBex #0
        (membershipBex #0
          (boundedKPairGraph #2 #3 #0 ⋏
            boundedInterNeqGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift a)))) #3 #0))))

/-- Membership-bounded bad-pair graph for an ordinal `γ`, function graph `f`,
and Kuratowski pair `p = ⟨a, c⟩ₖ`. -/
def boundedDiamondBadPairGraph {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0
    (membershipBex (Rew.bShift (Rew.bShift p)) (membershipBex #0
      (boundedKPairGraph (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift p)))) #2 #0 ⋏
        (membershipBall #2
          (Semiformula.rel Language.Set.Rel.mem
            ![#0, Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift γ))))]) ⋏
        (boundedClubInOrdinalGraph #0 (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift γ)))) ⋏
          boundedDiamondDisagreesGraph
            (Rew.bShift (Rew.bShift (Rew.bShift (Rew.bShift f)))) #2 #0))))))

def boundedDiamondBadPairFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDiamondBadPairGraph #0 #1 #2

/-- Local formula expressing that `p` is the `<_L`-least bad pair for `(γ, f)`. -/
def localDiamondLeastBadPairFormula : Semisentence ℒₛₑₜ 3 :=
  boundedDiamondBadPairFormula ⋏
    (∀¹ (boundedDiamondBadPairFormula.subst ![#1, #2, #0] 🡒
      (Semiformula.rel Language.Eq.eq ![#0, #3] ⋎
        localConstructibleLessFormula.subst ![#3, #0])))

theorem boundedDiamondDisagreesGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDiamondDisagreesGraph f a c) :=
  .ball c (.bex _ (.bex #0 (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (boundedInterNeqGraph_membershipBounded _ _ _)))))

theorem boundedDiamondBadPairGraph_membershipBounded {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedDiamondBadPairGraph γ f p) :=
  .bex p (.bex #0 (.bex _ (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _)
      (.and (.ball #2 (.rel _ _))
        (.and (boundedClubInOrdinalGraph_membershipBounded _ _)
          (boundedDiamondDisagreesGraph_membershipBounded _ _ _)))))))

theorem boundedDiamondBadPairFormula_membershipBounded :
    IsMembershipBounded boundedDiamondBadPairFormula :=
  boundedDiamondBadPairGraph_membershipBounded #0 #1 #2

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Relational form of a counterexample pair `(a, c)` to a diamond sequence `f` on `γ`. -/
def IsDiamondBadPairRel (γ f p : V) : Prop :=
  ∃ a c : V, p = ⟨a, c⟩ₖ ∧ a ⊆ γ ∧ IsClubInOrdinal c γ ∧
    ∀ ξ ∈ c, ∃ y : V, ⟨ξ, y⟩ₖ ∈ f ∧ a ∩ ξ ≠ y

/-- Functional form of a counterexample pair `(a, c)` to a diamond sequence `f` on `γ`. -/
def IsDiamondBadPair (γ f p : V) : Prop :=
  ∃ a c : V, p = ⟨a, c⟩ₖ ∧ a ⊆ γ ∧ IsClubInOrdinal c γ ∧
    ∀ ξ ∈ c, a ∩ ξ ≠ f ‘ ξ

instance IsDiamondBadPair.definable : ℒₛₑₜ-relation₃[V] IsDiamondBadPair := by
  unfold IsDiamondBadPair
  zdef

theorem isDiamondBadPairRel_iff_of_function {γ f p : V}
    (hf : IsFunction f) (hdom : domain f = γ) :
    IsDiamondBadPairRel γ f p ↔ IsDiamondBadPair γ f p := by
  unfold IsDiamondBadPairRel IsDiamondBadPair
  refine exists_congr fun a ↦ exists_congr fun c ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hClub ↦
      forall_congr' fun ξ ↦ imp_congr_right fun hξc ↦ ?_
  have hξDom : ξ ∈ domain f := hdom.symm ▸ hClub.1.2.1 ξ hξc
  constructor
  · rintro ⟨y, hRow, hNe⟩
    rw [(hf.value_eq_iff_kpair_mem hξDom).mpr hRow]
    exact hNe
  · intro hNe
    exact ⟨f ‘ ξ, (hf.value_eq_iff_kpair_mem hξDom).mp rfl, hNe⟩

theorem eval_boundedDiamondDisagreesGraph_iff {ξ : Type*} {n : ℕ}
    (f a c : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedDiamondDisagreesGraph f a c) ↔
      ∀ x ∈ c.val e ε, ∃ y : V, ⟨x, y⟩ₖ ∈ f.val e ε ∧ a.val e ε ∩ x ≠ y := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedDiamondDisagreesGraph f a c) ↔
      ∀ x ∈ c.val e ε, ∃ r ∈ f.val e ε, ∃ w ∈ r, ∃ y ∈ w,
        r = ⟨x, y⟩ₖ ∧ a.val e ε ∩ x ≠ y := by
    simp [boundedDiamondDisagreesGraph, eval_boundedKPairGraph_iff, eval_boundedInterNeqGraph_iff]
  rw [hEval]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨r, hr, _, _, y, _, rfl, hNe⟩
    exact ⟨y, hr, hNe⟩
  · rintro ⟨y, hRow, hNe⟩
    exact ⟨⟨x, y⟩ₖ, hRow, {x, y}, by simp [kpair], y, by simp, rfl, hNe⟩

theorem eval_boundedDiamondBadPairGraph_iff {ξ : Type*} {n : ℕ}
    (γ f p : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedDiamondBadPairGraph γ f p) ↔
      IsDiamondBadPairRel (γ.val e ε) (f.val e ε) (p.val e ε) := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedDiamondBadPairGraph γ f p) ↔
      ∃ u ∈ p.val e ε, ∃ a ∈ u, ∃ v ∈ p.val e ε, ∃ c ∈ v,
        p.val e ε = ⟨a, c⟩ₖ ∧ a ⊆ γ.val e ε ∧ IsClubInOrdinal c (γ.val e ε) ∧
          ∀ x ∈ c, ∃ y : V, ⟨x, y⟩ₖ ∈ f.val e ε ∧ a ∩ x ≠ y := by
    simp [boundedDiamondBadPairGraph, eval_boundedKPairGraph_iff,
      eval_boundedClubInOrdinalGraph_iff, eval_boundedDiamondDisagreesGraph_iff, subset_def]
    rfl
  rw [hEval, IsDiamondBadPairRel]
  constructor
  · rintro ⟨_, _, a, _, _, _, c, _, hPair, ha, hClub, hDis⟩
    exact ⟨a, c, hPair, ha, hClub, hDis⟩
  · rintro ⟨a, c, hPair, ha, hClub, hDis⟩
    exact ⟨{a}, by simp [hPair, kpair], a, by simp,
      {a, c}, by simp [hPair, kpair], c, by simp, hPair, ha, hClub, hDis⟩

@[simp] theorem eval_boundedDiamondBadPairFormula_iff (e : Fin 3 → V) :
    V ⊧/e boundedDiamondBadPairFormula ↔ IsDiamondBadPairRel (e 0) (e 1) (e 2) :=
  eval_boundedDiamondBadPairGraph_iff #0 #1 #2 e Empty.elim


/-- The `<_L`-least constructible bad pair for `(γ, f)`. -/
def IsDiamondLeastBadPair (γ f p : V) : Prop :=
  IsConstructible p ∧ IsDiamondBadPair γ f p ∧
    ∀ q : V, IsConstructible q → IsDiamondBadPair γ f q → q = p ∨ constructibleLess p q

instance IsDiamondLeastBadPair.definable : ℒₛₑₜ-relation₃[V] IsDiamondLeastBadPair := by
  unfold IsDiamondLeastBadPair
  zdef

theorem IsDiamondLeastBadPair.unique {γ f p₁ p₂ : V}
    (h₁ : IsDiamondLeastBadPair γ f p₁) (h₂ : IsDiamondLeastBadPair γ f p₂) : p₁ = p₂ := by
  rcases h₁.2.2 p₂ h₂.1 h₂.2.1 with hEq | hLt₁
  · exact hEq.symm
  · rcases h₂.2.2 p₁ h₁.1 h₁.2.1 with hEq | hLt₂
    · exact hEq
    · exact (constructibleLess_asymm hLt₁ hLt₂).elim

theorem exists_isDiamondLeastBadPair {γ f : V}
    (hEx : ∃ p : V, IsConstructible p ∧ IsDiamondBadPair γ f p) :
    ∃ p : V, IsDiamondLeastBadPair γ f p := by
  obtain ⟨p, ⟨hpC, hpBad⟩, hLeast⟩ := exists_constructibleLess_least_definable_subclass
    (fun q : V ↦ IsConstructible q ∧ IsDiamondBadPair γ f q)
    (by zdef) (fun _ h ↦ h.1) hEx
  exact ⟨p, hpC, hpBad, fun q hqC hqBad ↦ hLeast q ⟨hqC, hqBad⟩⟩

theorem evalInSet_boundedDiamondBadPairFormula_iff {M γ f p : V}
    (hM : IsTransitive M) (hγ : γ ∈ M) (hf : f ∈ M) (hp : p ∈ M) :
    evalInSet M ![γ, f, p] Empty.elim boundedDiamondBadPairFormula ↔
      IsDiamondBadPairRel γ f p := by
  have hBound := boundedDiamondBadPairFormula_membershipBounded.evalInSet_iff
    (fun a ha b hb ↦ hM.transitive a ha b hb) ![γ, f, p] Empty.elim
    (Fin.cases hγ (Fin.cases hf (Fin.cases hp (fun i ↦ Fin.elim0 i)))) (fun i ↦ nomatch i)
  exact hBound.trans (eval_boundedDiamondBadPairFormula_iff ![γ, f, p])

/-- In every limit stage `L_δ`, `localDiamondLeastBadPairFormula` checks badness
and `<_L`-minimality among bad pairs in `L_δ`. -/
theorem evalInSet_localDiamondLeastBadPairFormula_limit {δ γ f p : V}
    (hδ : IsLimitOrdinal δ) (hγ : γ ∈ constructibleHierarchy δ)
    (hfM : f ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ)
    (hf : IsFunction f) (hdom : domain f = γ) :
    evalInSet (constructibleHierarchy δ) ![γ, f, p] Empty.elim localDiamondLeastBadPairFormula ↔
      IsDiamondBadPair γ f p ∧
        ∀ q ∈ constructibleHierarchy δ, IsDiamondBadPair γ f q →
          q = p ∨ constructibleLess p q := by
  have hTrans := constructibleHierarchy_isTransitive hδ.1
  rw [localDiamondLeastBadPairFormula, evalInSet_and_iff,
    evalInSet_boundedDiamondBadPairFormula_iff hTrans hγ hfM hp,
    isDiamondBadPairRel_iff_of_function hf hdom]
  refine and_congr_right fun _ ↦ ?_
  rw [evalInSet_all_iff]
  refine forall_congr' fun q ↦ imp_congr_right fun hq ↦ ?_
  let v : Fin 4 → V := q :> ![γ, f, p]
  have hv : ∀ i, v i ∈ constructibleHierarchy δ :=
    Fin.cases hq (Fin.cases hγ (Fin.cases hfM (Fin.cases hp (fun i ↦ Fin.elim0 i))))
  change evalInSet (constructibleHierarchy δ) v Empty.elim
    (boundedDiamondBadPairFormula.subst ![#1, #2, #0] 🡒
      (Semiformula.rel Language.Eq.eq ![#0, #3] ⋎
        localConstructibleLessFormula.subst ![#3, #0])) ↔ _
  rw [Semiformula.imp_eq, evalInSet_or_iff, evalInSet_or_iff, evalInSet_rel_iff]
  have hNotBad : evalInSet (constructibleHierarchy δ) v Empty.elim
      (∼ boundedDiamondBadPairFormula.subst ![#1, #2, #0]) ↔ ¬ IsDiamondBadPair γ f q := by
    have hNeg := (boundedDiamondBadPairFormula_membershipBounded.subst
      (![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4)).neg.evalInSet_iff
      (fun a ha b hb ↦ hTrans.transitive a ha b hb) v Empty.elim hv (fun i ↦ nomatch i)
    rw [hNeg, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
      Semiformula.eval_substs]
    have hEnv : (fun i : Fin 3 ↦
        ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val v Empty.elim) =
        ![γ, f, q] := by
      funext i; fin_cases i <;> rfl
    change ¬ (V ⊧/(fun i : Fin 3 ↦
        ((![#1, #2, #0] : Fin 3 → Semiterm ℒₛₑₜ Empty 4) i).val v Empty.elim)
        boundedDiamondBadPairFormula) ↔ _
    rw [hEnv, eval_boundedDiamondBadPairFormula_iff]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      not_congr (isDiamondBadPairRel_iff_of_function hf hdom)
  have hLess : evalInSet (constructibleHierarchy δ) v Empty.elim
      (localConstructibleLessFormula.subst ![#3, #0]) ↔ constructibleLess p q := by
    rw [evalInSet_closed_subst _ _ _ v hv]
    have hEnv : (fun i : Fin 2 ↦
        ((![#3, #0] : Fin 2 → Semiterm ℒₛₑₜ Empty 4) i).val v Empty.elim) =
        ![p, q] := by
      funext i; fin_cases i <;> rfl
    rw [hEnv]
    exact evalInSet_localConstructibleLessFormula_every_limit hδ ![p, q]
      (Fin.cases hp (Fin.cases hq (fun i ↦ Fin.elim0 i)))
  rw [hNotBad, hLess, ← imp_iff_not_or]
  rfl

/-- Downward transfer: a global `<_L`-least bad pair satisfies the local formula
in every limit stage containing `(γ, f, p)`. -/
theorem evalInSet_localDiamondLeastBadPairFormula_of_isDiamondLeastBadPair {δ γ f p : V}
    (hδ : IsLimitOrdinal δ) (hγ : γ ∈ constructibleHierarchy δ)
    (hfM : f ∈ constructibleHierarchy δ) (hp : p ∈ constructibleHierarchy δ)
    (hf : IsFunction f) (hdom : domain f = γ) (hLeast : IsDiamondLeastBadPair γ f p) :
    evalInSet (constructibleHierarchy δ) ![γ, f, p] Empty.elim localDiamondLeastBadPairFormula :=
  (evalInSet_localDiamondLeastBadPairFormula_limit hδ hγ hfM hp hf hdom).mpr
    ⟨hLeast.2.1, fun q hq hqBad ↦ hLeast.2.2 q ⟨δ, hδ.1, hq⟩ hqBad⟩

/-- Upward absoluteness under `V = L`: because `constructibleWellOrder` is an
end-extension, every `<_L`-predecessor of `p ∈ L_β` already belongs to `L_β`,
so local `<_L`-minimality in `L_β` implies global `<_L`-minimality in `L`. -/
theorem isDiamondLeastBadPair_of_evalInSet_localDiamondLeastBadPairFormula
    {β γ f p : V} (hβ : IsLimitOrdinal β) (hγ : γ ∈ constructibleHierarchy β)
    (hfM : f ∈ constructibleHierarchy β) (hp : p ∈ constructibleHierarchy β)
    (hf : IsFunction f) (hdom : domain f = γ)
    (hLocal : evalInSet (constructibleHierarchy β) ![γ, f, p] Empty.elim
      localDiamondLeastBadPairFormula) :
    IsDiamondLeastBadPair γ f p := by
  obtain ⟨hpBad, hMin⟩ :=
    (evalInSet_localDiamondLeastBadPairFormula_limit hβ hγ hfM hp hf hdom).mp hLocal
  refine ⟨⟨β, hβ.1, hp⟩, hpBad, fun q hqC hqBad ↦ ?_⟩
  rcases constructibleLess_trichotomy ⟨β, hβ.1, hp⟩ hqC with hLt | hEq | hGt
  · exact Or.inr hLt
  · exact Or.inl hEq.symm
  · have hqβ : q ∈ constructibleHierarchy β :=
      ((constructibleLess_predecessor_iff hβ.1 hp).mp hGt).1
    rcases hMin q hqβ hqBad with hEq | hLt
    · exact (constructibleLess_irrefl p (hEq ▸ hGt)).elim
    · exact (constructibleLess_asymm hLt hGt).elim

end
end FFL.FirstOrder.SetTheory

/-! ### Diamond -/

namespace FFL.FirstOrder.SetTheory
section

namespace Axiom

/-- Pure membership-language assertion of Jensen's diamond principle ◇.
The quantified ordinal `θ` is characterized as `ω₁ = hartogs ω`. -/
def diamond : Sentence ℒₛₑₜ := f“∃ θ,
  (!IsOrdinal.dfn θ ∧ ¬ !CardLE.dfn θ !isω ∧
    ∀ ξ, !IsOrdinal.dfn ξ ∧ ¬ !CardLE.dfn ξ !isω → θ ⊆ ξ) ∧
  ∃ A, A ∈ !function.dfn (!power.dfn θ) θ ∧
    (∀ α ∈ θ, !value.dfn A α ⊆ α) ∧
    ∀ X, X ⊆ θ → ∀ C, !boundedClubInOrdinal C θ →
      ∃ α ∈ C, !inter.dfn X α = !value.dfn A α”

end Axiom

def DiamondPrinciple : SetTheory := {Axiom.diamond}
abbrev ZermeloFraenkelDiamond : SetTheory := 𝗭𝗙 ∪ DiamondPrinciple
abbrev ZermeloFraenkelChoiceDiamond : SetTheory := 𝗭𝗙𝗖 ∪ DiamondPrinciple

instance : 𝗭𝗙 ⪯ ZermeloFraenkelDiamond := Entailment.WeakerThan.ofSubset Set.subset_union_left
instance : DiamondPrinciple ⪯ ZermeloFraenkelDiamond :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right
instance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceDiamond :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left
instance : DiamondPrinciple ⪯ ZermeloFraenkelChoiceDiamond :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- An `ω₁`-sequence `A` of subsets `A ‘ α ⊆ α` such that for every `X ⊆ ω₁`,
the set `{α ∈ ω₁ | X ∩ α = A ‘ α}` is stationary in `ω₁`. -/
def IsDiamondSequence (A : V) : Prop :=
  A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
    (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
    ∀ X : V, X ⊆ hartogs (ω : V) →
      IsStationaryInOrdinal {α ∈ hartogs (ω : V) ; X ∩ α = A ‘ α} (hartogs (ω : V))

/-- Jensen's diamond principle ◇. -/
def HasDiamond (V : Type*) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : Prop :=
  ∃ A : V, IsDiamondSequence A

theorem isDiamondSequence_iff_clubs {A : V} :
    IsDiamondSequence A ↔
      A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
        (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
        ∀ X : V, X ⊆ hartogs (ω : V) →
          ∀ C : V, IsClubInOrdinal C (hartogs (ω : V)) →
            ∃ α ∈ C, X ∩ α = A ‘ α := by
  unfold IsDiamondSequence
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
  unfold IsStationaryInOrdinal
  constructor
  · rintro ⟨_, _, hStat⟩ C hC
    obtain ⟨α, hα⟩ := hStat C hC
    obtain ⟨hHit, hαC⟩ := mem_inter_iff.mp hα
    exact ⟨α, hαC, (mem_sep_iff.mp hHit).2⟩
  · intro hHit
    refine ⟨hartogs_isOrdinal (ω : V), sep_subset, fun C hC ↦ ?_⟩
    obtain ⟨α, hαC, hEq⟩ := hHit C hC
    exact ⟨α, mem_inter_iff.mpr ⟨mem_sep_iff.mpr ⟨hC.1.2.1 α hαC, hEq⟩, hαC⟩⟩

instance IsDiamondSequence.definable : ℒₛₑₜ-predicate[V] (IsDiamondSequence (V := V)) := by
  have hd : ℒₛₑₜ-predicate[V] (fun A : V ↦
      A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)) ∧
        (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
        ∀ X : V, X ⊆ hartogs (ω : V) →
          ∀ C : V, IsClubInOrdinal C (hartogs (ω : V)) →
            ∃ α ∈ C, X ∩ α = A ‘ α) := by zdef
  apply hd.of_iff
  intro v
  exact isDiamondSequence_iff_clubs (A := v)

@[simp] lemma models_diamond_iff :
    V↓[ℒₛₑₜ] ⊧ Axiom.diamond ↔ HasDiamond V := by
  have hEval : V↓[ℒₛₑₜ] ⊧ Axiom.diamond ↔
      ∃ θ : V, θ = hartogs (ω : V) ∧
        ∃ A : V, A ∈ (℘ θ) ^ θ ∧
          (∀ α ∈ θ, A ‘ α ⊆ α) ∧
          ∀ X : V, X ⊆ θ → ∀ C : V, IsClubInOrdinal C θ →
            ∃ α ∈ C, X ∩ α = A ‘ α := by
    simp [models_iff, Axiom.diamond, ← hartogs_eq_iff, and_imp]
  rw [hEval, HasDiamond]
  constructor
  · rintro ⟨_, rfl, A, hA⟩
    exact ⟨A, isDiamondSequence_iff_clubs.mpr hA⟩
  · rintro ⟨A, hA⟩
    exact ⟨hartogs (ω : V), rfl, A, isDiamondSequence_iff_clubs.mp hA⟩

@[simp] lemma models_diamondPrinciple_iff :
    V↓[ℒₛₑₜ] ⊧* DiamondPrinciple ↔ HasDiamond V := by
  simp [DiamondPrinciple]

lemma models_zfDiamond_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelDiamond ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 ∧ HasDiamond V := by
  simp only [ZermeloFraenkelDiamond, Semantics.ModelsSet.union_iff, models_diamondPrinciple_iff]

lemma models_zfcDiamond_iff :
    V↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceDiamond ↔ V↓[ℒₛₑₜ] ⊧* 𝗭𝗙𝗖 ∧ HasDiamond V := by
  simp only [ZermeloFraenkelChoiceDiamond, Semantics.ModelsSet.union_iff,
    models_diamondPrinciple_iff]

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleDiamond -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

open Classical in
/-- Jensen's recursive selection step: at a limit ordinal `α = domain r`, if a
constructible counterexample pair `(a, c)` exists for `r` on `α`, select the
first coordinate of the `<_L`-least such pair; otherwise return `α` itself. -/
noncomputable def diamondStep (r : V) : V :=
  if h : IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p then
    kpair.π₁ (Classical.choose h.2)
  else
    domain r

theorem diamondStep_eq_pi1_of_least {r p : V}
    (hLim : IsLimitOrdinal (domain r)) (hLeast : IsDiamondLeastBadPair (domain r) r p) :
    diamondStep r = kpair.π₁ p := by
  have h : IsLimitOrdinal (domain r) ∧ ∃ q : V, IsDiamondLeastBadPair (domain r) r q :=
    ⟨hLim, p, hLeast⟩
  rw [diamondStep, dite_eq_left h]
  exact congrArg kpair.π₁ ((Classical.choose_spec h.2).unique hLeast)

theorem diamondStep_eq_domain_of_not {r : V}
    (hNot : ¬ (IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p)) :
    diamondStep r = domain r := by
  rw [diamondStep, dite_eq_right hNot]

theorem diamondStep_subset_domain (r : V) : diamondStep r ⊆ domain r := by
  by_cases h : IsLimitOrdinal (domain r) ∧ ∃ p : V, IsDiamondLeastBadPair (domain r) r p
  · rw [diamondStep, dite_eq_left h]
    obtain ⟨a, c, hPair, ha, _, _⟩ := (Classical.choose_spec h.2).2.1
    simpa [hPair] using ha
  · rw [diamondStep, dite_eq_right h]

instance diamondStep.definable : ℒₛₑₜ-function₁[V] diamondStep := by
  have hd : ℒₛₑₜ-relation[V] (fun y r : V ↦
      (IsLimitOrdinal (domain r) ∧
        ∃ p : V, IsDiamondLeastBadPair (domain r) r p ∧ y = kpair.π₁ p) ∨
      (¬ (IsLimitOrdinal (domain r) ∧
        ∃ p : V, IsDiamondLeastBadPair (domain r) r p) ∧ y = domain r)) := by
    zdef
  apply hd.of_iff
  intro v
  change v 0 = diamondStep (v 1) ↔ _
  by_cases h : IsLimitOrdinal (domain (v 1)) ∧
      ∃ p : V, IsDiamondLeastBadPair (domain (v 1)) (v 1) p
  · constructor
    · intro hEq
      exact Or.inl ⟨h.1, Classical.choose h.2, Classical.choose_spec h.2,
        by simpa [diamondStep, h] using hEq⟩
    · rintro (⟨_, p, hp, hEq⟩ | ⟨hNot, _⟩)
      · rw [diamondStep_eq_pi1_of_least h.1 hp]
        exact hEq
      · exact (hNot h).elim
  · constructor
    · intro hEq
      exact Or.inr ⟨h, by simpa [diamondStep, h] using hEq⟩
    · rintro (⟨hLim, p, hp, _⟩ | ⟨_, hEq⟩)
      · exact (h ⟨hLim, p, hp⟩).elim
      · rw [diamondStep_eq_domain_of_not h]
        exact hEq

/-- Existence of Jensen's recursively defined `ω₁`-sequence in ZF. -/
theorem exists_constructibleDiamondSequence :
    ∃ A ∈ (℘ (hartogs (ω : V))) ^ (hartogs (ω : V)),
      (∀ α ∈ hartogs (ω : V), A ‘ α ⊆ α) ∧
      ∀ α ∈ hartogs (ω : V), A ‘ α = diamondStep (A ↾ α) := by
  obtain ⟨A, hA, hRec⟩ := exists_exact_bounded_ordinal_recursion diamondStep diamondStep.definable
    (hartogs_isOrdinal (ω : V)) (M := ℘ (hartogs (ω : V))) (by
      intro i hi r hr
      rw [mem_power_iff]
      have hdom : domain r = i := domain_eq_of_mem_function hr
      exact subset_trans (hdom ▸ diamondStep_subset_domain r)
        ((hartogs_isOrdinal (ω : V)).transitive i hi))
  refine ⟨A, hA, ?_, hRec⟩
  intro α hα
  rw [hRec α hα]
  have hRes := restrict_mem_function_of_subset hA ((hartogs_isOrdinal (ω : V)).transitive α hα)
  have hdom : domain (A ↾ α) = α := domain_eq_of_mem_function hRes
  simpa only [hdom] using diamondStep_subset_domain (A ↾ α)

/-- Jensen's theorem: `V = L` implies `◇`. Choice is obtained from `V = L`, not assumed. -/
theorem hasDiamond_of_constructibility (hVL : ∀ x : V, IsConstructible x) : HasDiamond V := by
  let hAC := hasChoice_of_constructibility hVL
  obtain ⟨A, hA, hASub, hARec⟩ := exists_constructibleDiamondSequence (V := V)
  refine ⟨A, isDiamondSequence_iff_clubs.mpr ⟨hA, hASub, ?_⟩⟩
  by_contra hNot
  push Not at hNot
  obtain ⟨X₁, hX₁ω₁, C₁, hClub₁, hBad₁⟩ := hNot
  have hExBad : ∃ p : V, IsConstructible p ∧ IsDiamondBadPair (hartogs (ω : V)) A p :=
    ⟨⟨X₁, C₁⟩ₖ, hVL _, X₁, C₁, rfl, hX₁ω₁, hClub₁, hBad₁⟩
  obtain ⟨p₀, hp₀Least⟩ := exists_isDiamondLeastBadPair hExBad
  obtain ⟨X, C, hp₀Eq, hXω₁, hClub, hDis⟩ := hp₀Least.2.1
  -- Show `ω, ω₁, A, p₀` all belong to `L_{ω₂}`.
  let ω₁ : V := hartogs (ω : V)
  let ω₂ : V := hartogs ω₁
  let M : V := constructibleHierarchy ω₂
  have hM : IsTransitive M := constructibleHierarchy_isTransitive (hartogs_isOrdinal ω₁)
  have hωM : (ω : V) ∈ M :=
    ordinal_subset_constructibleHierarchy (hartogs_isOrdinal ω₁) (ω : V)
      ((hartogs_isOrdinal ω₁).transitive ω₁ hartogs_omega_mem_omega2 (ω : V)
        omega_mem_hartogs_omega)
  have hω₁M : ω₁ ∈ M :=
    ordinal_subset_constructibleHierarchy (hartogs_isOrdinal ω₁) ω₁ hartogs_omega_mem_omega2
  have hAM : A ∈ M :=
    diamondSeq_mem_constructibleHierarchy_omega2_of_constructibility hVL hA hASub
  have hXM : X ∈ M :=
    subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
      (subset_trans hXω₁ (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V))))
  have hCM : C ∈ M :=
    subset_constructibleHierarchy_omega1_mem_omega2_of_constructibility hVL
      (subset_trans hClub.1.2.1
        (ordinal_subset_constructibleHierarchy (hartogs_isOrdinal (ω : V))))
  have hp₀M : p₀ ∈ M := hp₀Eq.symm ▸
    (constructibleHierarchy_limit_godelClosed isLimitOrdinal_omega2).kpair hXM hCM
  -- Build a countable elementary submodel `H ≺ L_{ω₂}` containing `ω ∪ {ω, ω₁, A, p₀}`.
  let S : V := insert (ω : V) (insert ω₁ (insert A (insert p₀ (ω : V))))
  have hSM : S ⊆ M := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact hωM
    rcases mem_insert.mp ht with rfl | ht
    · exact hω₁M
    rcases mem_insert.mp ht with rfl | ht
    · exact hAM
    rcases mem_insert.mp ht with rfl | ht
    · exact hp₀M
    exact hM.transitive (ω : V) hωM t ht
  have hSCount : S ≤# (ω : V) := by
    have h1 : insert p₀ (ω : V) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton p₀).cardLE_of_omega_subset (subset_refl _)) (CardLE.refl _)
    have h2 : insert A (insert p₀ (ω : V)) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton A).cardLE_of_omega_subset (subset_refl _)) h1
    have h3 : insert ω₁ (insert A (insert p₀ (ω : V))) ≤# (ω : V) :=
      hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
        ((IsFinite.singleton ω₁).cardLE_of_omega_subset (subset_refl _)) h2
    exact hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _)
      ((IsFinite.singleton (ω : V)).cardLE_of_omega_subset (subset_refl _)) h3
  obtain ⟨H, hSH, hHBound, hElem⟩ := exists_internalSet_small_elementary_subset hAC hSM
  have hHCount : H ≤# (ω : V) :=
    hHBound.trans (hAC.union_cardLE_of_bound isCardinal_ω (subset_refl _) hSCount (CardLE.refl _))
  have hωMem : (ω : V) ∈ H := hSH _ (mem_insert.mpr (Or.inl rfl))
  have hω₁H : ω₁ ∈ H := hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))
  have hAH : A ∈ H :=
    hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))))
  have hp₀H : p₀ ∈ H :=
    hSH _ (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl rfl))))))))
  have hωH : (ω : V) ⊆ H := fun n hn ↦
    hSH n (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr
      (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr hn))))))))
  -- Condense `H` to `L_β` for a countable limit ordinal `β < ω₁`.
  obtain ⟨β, _, hβ, hCol⟩ := hElem.exists_collapse_stage_mem_hartogs isLimitOrdinal_omega2 hHCount
  let α : V := H ∩ ω₁
  have hαMem : α ∈ ω₁ := hull_inter_omega1_mem_omega1 hVL hElem hωH hωMem hHCount
  have hαLim : IsLimitOrdinal α := hull_inter_omega1_isLimitOrdinal hVL hElem hωH hωMem
  obtain ⟨hXH, hCH⟩ := hull_kpair_components_mem hElem hp₀H hp₀Eq
  have hαC : α ∈ C := hull_inter_omega1_mem_club hVL hElem hωH hωMem hHCount hCH hClub
  have hColω₁ : setMembershipCollapseMap H ω₁ = α :=
    hull_collapseMap_omega1 hVL hElem hωH hωMem hω₁H
  have hColA : setMembershipCollapseMap H A = A ↾ α :=
    hull_collapseMap_diamondSeq hVL hElem hωH hωMem hAH hA hASub
  have hColp₀ : setMembershipCollapseMap H p₀ = ⟨X ∩ α, C ∩ α⟩ₖ := by
    rw [hull_collapseMap_kpair hElem hp₀H hp₀Eq,
      hull_collapseMap_subset_omega1 hVL hElem hωH hωMem hXH hXω₁,
      hull_collapseMap_subset_omega1 hVL hElem hωH hωMem hCH hClub.1.2.1]
  -- Transfer the least-bad-pair formula from `L_{ω₂}` to `L_β`.
  have hLocalM : evalInSet M ![ω₁, A, p₀] Empty.elim localDiamondLeastBadPairFormula :=
    evalInSet_localDiamondLeastBadPairFormula_of_isDiamondLeastBadPair
      isLimitOrdinal_omega2 hω₁M hAM hp₀M (IsFunction.of_mem hA) (domain_eq_of_mem_function hA)
      hp₀Least
  have hLocalCol := (hElem.collapse_evalInSet_iff hM localDiamondLeastBadPairFormula
    ![ω₁, A, p₀] (Fin.cases hω₁H (Fin.cases hAH (Fin.cases hp₀H (fun i ↦ Fin.elim0 i))))).mp
      hLocalM
  have hVec : setMembershipCollapseMap H ∘ ![ω₁, A, p₀] = ![α, A ↾ α, ⟨X ∩ α, C ∩ α⟩ₖ] := by
    funext i
    fin_cases i
    · exact hColω₁
    · exact hColA
    · exact hColp₀
  rw [hCol, hVec] at hLocalCol
  -- Lift local minimality in `L_β` to global `<_L`-minimality at `α`.
  have hαβ : α ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨ω₁, hω₁H, hColω₁⟩
  have hResβ : A ↾ α ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨A, hAH, hColA⟩
  have hBarβ : ⟨X ∩ α, C ∩ α⟩ₖ ∈ constructibleHierarchy β :=
    hCol ▸ mem_setMembershipCollapse.mpr ⟨p₀, hp₀H, hColp₀⟩
  have hResFun : A ↾ α ∈ (℘ ω₁) ^ α :=
    restrict_mem_function_of_subset hA ((hartogs_isOrdinal (ω : V)).transitive α hαMem)
  have hLeastα : IsDiamondLeastBadPair α (A ↾ α) ⟨X ∩ α, C ∩ α⟩ₖ :=
    isDiamondLeastBadPair_of_evalInSet_localDiamondLeastBadPairFormula
      hβ hαβ hResβ hBarβ (IsFunction.of_mem hResFun) (domain_eq_of_mem_function hResFun)
      hLocalCol
  -- By the recursive definition of `A` at the limit ordinal `α`, `A ‘ α = X ∩ α`,
  -- contradicting `α ∈ C` and `∀ ξ ∈ C, X ∩ ξ ≠ A ‘ ξ`.
  have hdomRes : domain (A ↾ α) = α := domain_eq_of_mem_function hResFun
  have hHit : A ‘ α = X ∩ α := by
    rw [hARec α hαMem]
    have hStep := diamondStep_eq_pi1_of_least (r := A ↾ α) (p := ⟨X ∩ α, C ∩ α⟩ₖ)
      (by rwa [hdomRes]) (by rwa [hdomRes])
    simpa using hStep
  exact hDis α hαC hHit.symm

section ConstructibleModel
attribute [local instance] constructible_modelsZermelo constructible_modelsZF

/-- Jensen's diamond principle holds inside `L`. -/
theorem constructible_hasDiamond : HasDiamond (Constructible V) :=
  hasDiamond_of_constructibility constructible_isInternallyConstructible

theorem constructible_modelsZFCDiamond :
    (Constructible V)↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceDiamond :=
  models_zfcDiamond_iff.mpr ⟨constructible_modelsZFC, constructible_hasDiamond⟩

end ConstructibleModel

/-- The unrelativized first-order implication `ZF ⊢ V = L → ◇`. -/
theorem zf_proves_constructibility_implies_diamond :
    𝗭𝗙 ⊢ axiomOfConstructibility 🡒 Axiom.diamond := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  exact (Semantics.Imp.models_imply ..).mpr fun hVL ↦
    models_diamond_iff.mpr
      (hasDiamond_of_constructibility (eval_axiomOfConstructibility.mp hVL))

/-- The first-order assertion of `◇` with all its quantifiers relativized to `L`. -/
theorem zf_proves_constructible_diamond :
    𝗭𝗙 ⊢ relativizeToPredicate isConstructibleFormula Axiom.diamond := by
  apply provable_of_models.{0} 𝗭𝗙
  intro M _ _ _
  let : (Constructible M)↓[ℒₛₑₜ] ⊧* 𝗭 := constructible_modelsZermelo
  let : (Constructible M)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := constructible_modelsZF
  exact (models_constructibleRelativization_iff _).mpr
    (models_diamond_iff.mpr constructible_hasDiamond)

end
end FFL.FirstOrder.SetTheory

/-! ### ConstructibleDiamondConsistency -/

namespace FFL.FirstOrder.SetTheory
section

/-- External relative consistency: from a model obtained by completeness for
ZF, its constructible class supplies a model of ZFC + ◇. -/
theorem consistent_zfcDiamond_of_consistent_zf (hZF : Entailment.Consistent 𝗭𝗙) :
    Entailment.Consistent ZermeloFraenkelChoiceDiamond := by
  apply consistent_of_native_set_model_transfer hZF
  intro V _ _ hV
  let : (Constructible V)↓[ℒₛₑₜ] ⊧* ZermeloFraenkelChoiceDiamond := constructible_modelsZFCDiamond
  exact consistent_of_model ZermeloFraenkelChoiceDiamond (Constructible V)

theorem consistent_zf_iff_zfcDiamond :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent ZermeloFraenkelChoiceDiamond :=
  ⟨consistent_zfcDiamond_of_consistent_zf, fun h ↦
    (h.of_le (inferInstance : 𝗭𝗙𝗖 ⪯ ZermeloFraenkelChoiceDiamond)).of_le inferInstance⟩

theorem zfDiamond_subset_zfcDiamond :
    ZermeloFraenkelDiamond ⊆ ZermeloFraenkelChoiceDiamond :=
  Set.union_subset_union_left _ Set.subset_union_left

/-- ◇ can be adjoined to ZF without adjoining Choice as an axiom. -/
theorem consistent_zf_iff_zfDiamond :
    Entailment.Consistent 𝗭𝗙 ↔ Entailment.Consistent ZermeloFraenkelDiamond :=
  ⟨fun h ↦ (consistent_zfcDiamond_of_consistent_zf h).of_le
    (Entailment.WeakerThan.ofSubset zfDiamond_subset_zfcDiamond), fun h ↦ h.of_le inferInstance⟩

/-- Relative consistency in the usual ZFC formulation. -/
theorem consistent_zfc_iff_zfcDiamond :
    Entailment.Consistent 𝗭𝗙𝗖 ↔ Entailment.Consistent ZermeloFraenkelChoiceDiamond :=
  consistent_zf_iff_zfc.symm.trans consistent_zf_iff_zfcDiamond

end
end FFL.FirstOrder.SetTheory
