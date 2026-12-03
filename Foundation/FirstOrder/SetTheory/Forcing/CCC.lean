module

public import Foundation.FirstOrder.SetTheory.Forcing.Separative
public import Foundation.FirstOrder.SetTheory.Partition.DeltaSystem

/-!
# Countable Chain Condition for Forcing Partial Orders

The countable chain condition (c.c.c.) on forcing partial orders and verification that
Cohen forcing `Fn(I, 2)` is c.c.c. via the Δ-system lemma.

## References

- [Jec03, Chapters 14–15]
- [Sch14, Chapter 4]
-/

@[expose] public section

namespace FFL.FirstOrder.SetTheory

/-! ### Countable Chain Condition (c.c.c.) for Partial Orders and Finite Partial Functions

We define poset antichains (`IsPosetAntichainOn`), the countable chain condition (`IsPosetCCC`),
reverse-inclusion ordering (`reverseInclusionOrder`), and finite partial function posets
(`finitePartialFunctions X Y`), and prove in `ZFC` (`HasChoice V`):

1. `finite_function_cardLE_omega`: if `IsFinite D` and `Y ≤# ω`, then `Y ^ D ≤# ω`.
2. `isPosetCCC_of_finitePartialFunctions_to_countable`: every set `P` of finite-domain functions
   taking values in a countable set `Y ≤# ω`, ordered by reverse inclusion and closed under
   compatible unions (`∀ f ∈ P, ∀ g ∈ P, IsFunction (f ∪ g) → f ∪ g ∈ P`), satisfies `IsPosetCCC`
   (via `exists_uncountable_deltaSystem`).
3. `finitePartialFunctions_isPosetCCC`: `finitePartialFunctions X Y` with `Y ≤# ω` satisfies
   `IsPosetCCC`. -/

section PureZ
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭]

/-- An antichain in a partial order `(P, R)`: a subset `A ⊆ P` whose distinct elements have no
common lower bound in `(P, R)`. -/
def IsPosetAntichainOn (A P R : V) : Prop :=
  A ⊆ P ∧ ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ IsCompatibleIn P R p q

/-- The countable chain condition (c.c.c.) for `(P, R)`: every antichain in `(P, R)` is at most
countable (`A ≤# ω`). -/
def IsPosetCCC (P R : V) : Prop :=
  ∀ A : V, IsPosetAntichainOn A P R → A ≤# (ω : V)

/-- Reverse inclusion order on `P`: `⟨q, p⟩ₖ ∈ reverseInclusionOrder P ↔ q ∈ P ∧ p ∈ P ∧ p ⊆ q`. -/
noncomputable def reverseInclusionOrder (P : V) : V :=
  {p ∈ P ×ˢ P ; kpair.π₂ p ⊆ kpair.π₁ p}

@[simp] theorem kpair_mem_reverseInclusionOrder_iff {P q p : V} :
    ⟨q, p⟩ₖ ∈ reverseInclusionOrder P ↔ q ∈ P ∧ p ∈ P ∧ p ⊆ q := by
  simp [reverseInclusionOrder, and_assoc]

theorem reverseInclusionOrder_isPartialOrderOn (P : V) :
    IsPartialOrderOn (reverseInclusionOrder P) P := by
  refine ⟨sep_subset, ?_, ?_, ?_⟩
  · intro x hx
    exact kpair_mem_reverseInclusionOrder_iff.mpr ⟨hx, hx, subset_refl x⟩
  · intro x _ y _ hxy hyx
    exact subset_antisymm (kpair_mem_reverseInclusionOrder_iff.mp hyx).2.2
      (kpair_mem_reverseInclusionOrder_iff.mp hxy).2.2
  · intro x hx y _ z hz hxy hyz
    exact kpair_mem_reverseInclusionOrder_iff.mpr ⟨hx, hz,
      subset_trans (kpair_mem_reverseInclusionOrder_iff.mp hyz).2.2
        (kpair_mem_reverseInclusionOrder_iff.mp hxy).2.2⟩

/-- The set of all finite-domain partial functions from `X` into `Y`. -/
noncomputable def finitePartialFunctions (X Y : V) : V :=
  {f ∈ ℘ (X ×ˢ Y) ; IsFunction f ∧ IsFinite (domain f)}

theorem mem_finitePartialFunctions_iff {X Y f : V} :
    f ∈ finitePartialFunctions X Y ↔
      IsFunction f ∧ IsFinite (domain f) ∧ domain f ⊆ X ∧ range f ⊆ Y := by
  simp only [finitePartialFunctions, mem_sep_iff, mem_power_iff]
  constructor
  · rintro ⟨hSub, hFun, hFin⟩
    exact ⟨hFun, hFin, domain_subset_of_subset_prod hSub, range_subset_of_subset_prod hSub⟩
  · rintro ⟨hFun, hFin, hDom, hRan⟩
    refine ⟨?_, hFun, hFin⟩
    intro p hp
    have hMem : f ∈ range f ^ domain f := IsFunction.mem_function f
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp ((mem_function_iff.mp hMem).1 p hp)
    exact kpair_mem_iff.mpr ⟨hDom x hx, hRan y hy⟩

theorem empty_mem_finitePartialFunctions (X Y : V) :
    (∅ : V) ∈ finitePartialFunctions X Y := by
  rw [mem_finitePartialFunctions_iff]
  have hFun : IsFunction (∅ : V) := ⟨∅, ∅, by
    apply mem_function.intro
    · intro p hp; exact (not_mem_empty hp).elim
    · intro x hx; exact (not_mem_empty hx).elim⟩
  have hDom : domain (∅ : V) = ∅ := by
    ext t
    simp only [mem_domain_iff, not_mem_empty, iff_false, not_exists]
    intro y hy; exact hy
  have hRan : range (∅ : V) = ∅ := by
    ext y
    simp only [mem_range_iff, not_mem_empty, iff_false, not_exists]
    intro t ht; exact ht
  refine ⟨hFun, ?_, by rw [hDom]; exact empty_subset X, by rw [hRan]; exact empty_subset Y⟩
  rw [hDom]
  exact ⟨0, zero_mem_ω, CardEQ.refl _⟩

theorem domain_union_eq {f g : V} : domain (f ∪ g) = domain f ∪ domain g := by
  ext t
  simp only [mem_domain_iff, mem_union_iff]
  constructor
  · rintro ⟨y, hyf | hyg⟩
    · exact Or.inl ⟨y, hyf⟩
    · exact Or.inr ⟨y, hyg⟩
  · rintro (⟨y, hyf⟩ | ⟨y, hyg⟩)
    · exact ⟨y, Or.inl hyf⟩
    · exact ⟨y, Or.inr hyg⟩

theorem range_union_eq {f g : V} : range (f ∪ g) = range f ∪ range g := by
  ext y
  simp only [mem_range_iff, mem_union_iff]
  constructor
  · rintro ⟨t, htf | htg⟩
    · exact Or.inl ⟨t, htf⟩
    · exact Or.inr ⟨t, htg⟩
  · rintro (⟨t, htf⟩ | ⟨t, htg⟩)
    · exact ⟨t, Or.inl htf⟩
    · exact ⟨t, Or.inr htg⟩

/-- Two functions that agree on the intersection of their domains have a function as their union. -/
theorem isFunction_union_of_restrict_eq {f g : V}
    (hf : IsFunction f) (hg : IsFunction g)
    (hAgree : f ↾ (domain f ∩ domain g) = g ↾ (domain f ∩ domain g)) :
    IsFunction (f ∪ g) := by
  refine ⟨domain f ∪ domain g, range f ∪ range g, mem_function.intro ?_ ?_⟩
  · intro p hp
    rcases mem_union_iff.mp hp with hpf | hpg
    · obtain ⟨x, hx, y, hy, rfl⟩ :=
        mem_prod_iff.mp ((mem_function_iff.mp hf.mem_function).1 p hpf)
      exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inl hx), mem_union_iff.mpr (Or.inl hy)⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ :=
        mem_prod_iff.mp ((mem_function_iff.mp hg.mem_function).1 p hpg)
      exact kpair_mem_iff.mpr ⟨mem_union_iff.mpr (Or.inr hx), mem_union_iff.mpr (Or.inr hy)⟩
  · intro x hx
    rcases mem_union_iff.mp hx with hxf | hxg
    · obtain ⟨y, _, hxy⟩ := exists_of_mem_function hf.mem_function x hxf
      refine ExistsUnique.intro y (mem_union_iff.mpr (Or.inl hxy)) ?_
      intro y' hy'
      rcases mem_union_iff.mp hy' with hy'f | hy'g
      · exact IsFunction.unique (hf := hf) hy'f hxy
      · have hxInter : x ∈ domain f ∩ domain g :=
          mem_inter_iff.mpr ⟨hxf, mem_domain_of_kpair_mem hy'g⟩
        have hInR : ⟨x, y'⟩ₖ ∈ f ↾ (domain f ∩ domain g) := by
          rw [hAgree]
          exact kpair_mem_restrict_iff.mpr ⟨hy'g, hxInter⟩
        exact IsFunction.unique (hf := hf) (kpair_mem_restrict_iff.mp hInR).1 hxy
    · obtain ⟨y, _, hxy⟩ := exists_of_mem_function hg.mem_function x hxg
      refine ExistsUnique.intro y (mem_union_iff.mpr (Or.inr hxy)) ?_
      intro y' hy'
      rcases mem_union_iff.mp hy' with hy'f | hy'g
      · have hxInter : x ∈ domain f ∩ domain g :=
          mem_inter_iff.mpr ⟨mem_domain_of_kpair_mem hy'f, hxg⟩
        have hInR : ⟨x, y'⟩ₖ ∈ g ↾ (domain f ∩ domain g) := by
          rw [← hAgree]
          exact kpair_mem_restrict_iff.mpr ⟨hy'f, hxInter⟩
        exact IsFunction.unique (hf := hg) (kpair_mem_restrict_iff.mp hInR).1 hxy
      · exact IsFunction.unique (hf := hg) hy'g hxy

/-- The elements of `A` having a prescribed domain `D`. -/
noncomputable def domainSlice (A D : V) : V := {f ∈ A ; domain f = D}

@[simp] theorem mem_domainSlice {f A D : V} :
    f ∈ domainSlice A D ↔ f ∈ A ∧ domain f = D := mem_sep_iff

instance domainSlice.definable : ℒₛₑₜ-function₂[V] domainSlice := by
  have hd : ℒₛₑₜ-relation₃[V] (fun B A D ↦ ∀ f, f ∈ B ↔ f ∈ A ∧ domain f = D) := by definability
  apply hd.of_iff
  intro v
  change v 0 = domainSlice (v 1) (v 2) ↔ _
  simp only [mem_ext_iff, mem_domainSlice]

/-- The elements of `A` whose restriction to `r` equals `h`. -/
noncomputable def restrictSlice (A r h : V) : V := {f ∈ A ; f ↾ r = h}

@[simp] theorem mem_restrictSlice {f A r h : V} :
    f ∈ restrictSlice A r h ↔ f ∈ A ∧ f ↾ r = h := mem_sep_iff

instance restrictSlice.definable : ℒₛₑₜ-function₃[V] restrictSlice := by
  have hd : ℒₛₑₜ-relation₄[V] (fun B A r h ↦ ∀ f, f ∈ B ↔ f ∈ A ∧ f ↾ r = h) := by definability
  apply hd.of_iff
  intro v
  change v 0 = restrictSlice (v 1) (v 2) (v 3) ↔ _
  simp only [mem_ext_iff, mem_restrictSlice]

end PureZ

section FiniteFunctionsCountableAndCCC
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- If `f` and `g` are in `finitePartialFunctions X Y` and `f ∪ g` is a function, then
`f ∪ g ∈ finitePartialFunctions X Y`. -/
theorem union_mem_finitePartialFunctions {X Y f g : V}
    (hf : f ∈ finitePartialFunctions X Y) (hg : g ∈ finitePartialFunctions X Y)
    (hFun : IsFunction (f ∪ g)) :
    f ∪ g ∈ finitePartialFunctions X Y := by
  obtain ⟨_, hFinF, hDomF, hRanF⟩ := mem_finitePartialFunctions_iff.mp hf
  obtain ⟨_, hFinG, hDomG, hRanG⟩ := mem_finitePartialFunctions_iff.mp hg
  rw [mem_finitePartialFunctions_iff, domain_union_eq, range_union_eq]
  refine ⟨hFun, IsFinite.union hFinF hFinG,
    fun x hx ↦ (mem_union_iff.mp hx).elim (hDomF x) (hDomG x),
    fun y hy ↦ (mem_union_iff.mp hy).elim (hRanF y) (hRanG y)⟩

/-- A finite power of a countable set is countable (pure `ZF`). -/
theorem finite_function_cardLE_omega {D Y : V} (hD : IsFinite D) (hY : Y ≤# (ω : V)) :
    Y ^ D ≤# (ω : V) := by
  have hProdOmega : ((ω : V) ×ˢ (ω : V)) ≋ (ω : V) :=
    prod_cardEQ_self_of_isCardinal_of_ω_subset isCardinal_ω (subset_refl _)
  have hStep : ∀ A : V, IsFinite A → Y ^ A ≤# (ω : V) := by
    apply finiteSet_induction (P := fun A : V ↦ Y ^ A ≤# (ω : V)) (by definability)
    · have hEmpty : Y ^ (∅ : V) ⊆ ({∅} : V) := by
        intro f hf
        apply mem_singleton_iff.mpr
        apply subset_empty_iff_eq_empty.mp
        intro p hp
        obtain ⟨x, hx, _, _, _⟩ := mem_prod_iff.mp ((mem_function_iff.mp hf).1 p hp)
        exact (not_mem_empty hx).elim
      exact (cardLE_of_subset hEmpty).trans
        ((IsFinite.singleton (∅ : V)).cardLE_of_omega_subset (subset_refl _))
    · intro x A ih
      -- Inject `Y ^ (insert x A)` into `(Y ^ A) ×ˢ Y` via `f ↦ ⟨f ↾ A, f ‘ x⟩ₖ`.
      have hResMem : ∀ f ∈ Y ^ insert x A, ⟨f ↾ A, f ‘ x⟩ₖ ∈ (Y ^ A) ×ˢ Y := by
        intro f hf
        have hSub : A ⊆ insert x A := fun a ha ↦ mem_insert.mpr (Or.inr ha)
        have hfx : f ‘ x ∈ Y :=
          range_subset_of_mem_function hf _ (value_mem_range hf (mem_insert.mpr (Or.inl rfl)))
        have hRes : f ↾ A ∈ Y ^ A := by
          apply mem_function.intro
          · intro p hp
            obtain ⟨hpf, a, ha, b, rfl⟩ := mem_restrict_iff.mp hp
            exact kpair_mem_iff.mpr ⟨ha, (mem_of_mem_functions hf hpf).2⟩
          · intro a ha
            obtain ⟨b, _, hab⟩ := exists_of_mem_function hf a (hSub a ha)
            refine ExistsUnique.intro b (kpair_mem_restrict_iff.mpr ⟨hab, ha⟩) ?_
            intro b' hb'
            exact IsFunction.unique (hf := ⟨insert x A, Y, hf⟩)
              (kpair_mem_restrict_iff.mp hb').1 hab
        exact kpair_mem_iff.mpr ⟨hRes, hfx⟩
      obtain ⟨Φ, hΦ, hΦGraph⟩ := graph_exists_mem_function_of_definableFunction
        (Y ^ insert x A) ((Y ^ A) ×ˢ Y) (fun f ↦ ⟨f ↾ A, f ‘ x⟩ₖ) (by definability) hResMem
      have hInj : Y ^ insert x A ≤# (Y ^ A) ×ˢ Y := by
        refine ⟨Φ, hΦ, ?_⟩
        intro f₁ f₂ q h₁ h₂
        have hf₁ := (mem_of_mem_functions hΦ h₁).1
        have hf₂ := (mem_of_mem_functions hΦ h₂).1
        have hEq := ((hΦGraph f₁ hf₁ q).mp h₁).symm.trans ((hΦGraph f₂ hf₂ q).mp h₂)
        obtain ⟨hResEq, hValEq⟩ := kpair_inj hEq
        apply function_ext hf₁ hf₂
        intro a ha b _ hab
        rcases mem_insert.mp ha with rfl | haA
        · have hb1 : f₁ ‘ a = b := value_eq_of_kpair_mem hf₁ hab
          have hb2 : f₂ ‘ a = b := hValEq.symm.trans hb1
          obtain ⟨b₂, _, hab₂⟩ := exists_of_mem_function hf₂ a (mem_insert.mpr (Or.inl rfl))
          have : b₂ = b := (value_eq_of_kpair_mem hf₂ hab₂).symm.trans hb2
          exact this ▸ hab₂
        · have hIn1 : ⟨a, b⟩ₖ ∈ f₁ ↾ A := kpair_mem_restrict_iff.mpr ⟨hab, haA⟩
          rw [hResEq] at hIn1
          exact (kpair_mem_restrict_iff.mp hIn1).1
      exact hInj.trans ((CardLE.prod ih hY).trans hProdOmega.le)
  exact hStep D hD

/-- **General c.c.c. Theorem for Finite Partial Functions (via $\Delta$-System Lemma)**:
any set `P` of functions with finite domains and values in a countable set `Y ≤# ω`, ordered by
reverse inclusion and closed under compatible unions, satisfies the countable chain condition. -/
theorem isPosetCCC_of_finitePartialFunctions_to_countable
    (hAC : HasChoice V) {P Y : V}
    (hY : Y ≤# (ω : V))
    (hP : ∀ f ∈ P, IsFunction f ∧ IsFinite (domain f) ∧ range f ⊆ Y)
    (hUnion : ∀ f ∈ P, ∀ g ∈ P, IsFunction (f ∪ g) → f ∪ g ∈ P) :
    IsPosetCCC P (reverseInclusionOrder P) := by
  intro A hAnti
  by_contra hAUn
  have hAP : A ⊆ P := hAnti.1
  -- Collect all domains of elements of `A`.
  let Doms : V := repl domain (by definability) A
  have hMemDoms {D : V} : D ∈ Doms ↔ ∃ f ∈ A, D = domain f := repl_spec (by definability)
  have hDomsFin : ∀ D ∈ Doms, IsFinite D := by
    intro D hD
    obtain ⟨f, hfA, rfl⟩ := hMemDoms.mp hD
    exact (hP f (hAP f hfA)).2.1
  -- Helper: functions in `A` with fixed domain `D` form a subset of `Y ^ D`, hence countable.
  have hFiberCountable (D : V) (hDFin : IsFinite D) : domainSlice A D ≤# (ω : V) := by
    have hSub : domainSlice A D ⊆ Y ^ D := by
      intro f hf
      obtain ⟨hfA, hDomEq⟩ := mem_domainSlice.mp hf
      obtain ⟨hFun, _, hRan⟩ := hP f (hAP f hfA)
      exact hDomEq ▸ mem_function_of_mem_function_of_subset hFun.mem_function hRan
    exact (cardLE_of_subset hSub).trans (finite_function_cardLE_omega hDFin hY)
  -- `Doms` must be uncountable.
  have hDomsUn : ¬ Doms ≤# (ω : V) := by
    intro hDomsC
    obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction Doms (℘ A)
      (domainSlice A) (by definability)
      (fun D _ ↦ mem_power_iff.mpr (fun f hf ↦ (mem_domainSlice.mp hf).1))
    apply hAUn
    apply hAC.countable_of_indexed_cover hDomsC he
    · intro D hD
      rw [value_eq_of_kpair_mem he ((heg D hD _).mpr rfl)]
      exact hFiberCountable D (hDomsFin D hD)
    · intro f hfA
      have hDf : domain f ∈ Doms := hMemDoms.mpr ⟨f, hfA, rfl⟩
      exact mem_sUnion_iff.mpr ⟨domainSlice A (domain f),
        mem_range_of_kpair_mem ((heg (domain f) hDf _).mpr rfl),
        mem_domainSlice.mpr ⟨hfA, rfl⟩⟩
  -- Apply the uncountable Δ-system lemma to `Doms`.
  obtain ⟨H, r, hHDoms, hHUn, hDelta⟩ := exists_uncountable_deltaSystem hAC hDomsFin hDomsUn
  -- Every member of `H` contains `r`, and `r` is finite.
  have hHHasTwo : ∀ a ∈ H, ∃ b ∈ H, a ≠ b := by
    intro a haH
    by_contra hOnly
    push Not at hOnly
    have hSub : H ⊆ ({a} : V) := fun b hb ↦ mem_singleton_iff.mpr (hOnly b hb).symm
    exact hHUn ((cardLE_of_subset hSub).trans
      ((IsFinite.singleton a).cardLE_of_omega_subset (subset_refl _)))
  have hrSub : ∀ a ∈ H, r ⊆ a := by
    intro a haH
    obtain ⟨b, hbH, hab⟩ := hHHasTwo a haH
    rw [← hDelta a haH b hbH hab]
    exact fun z hz ↦ (mem_inter_iff.mp hz).1
  have hHNe : IsNonempty H := by
    by_contra hEmpty
    have hEq : H = ∅ := by
      ext x; simp only [not_mem_empty, iff_false]; exact fun hx ↦ hEmpty ⟨x, hx⟩
    exact hHUn (hEq ▸ ⟨∅, mem_function.intro (fun _ hp ↦ (not_mem_empty hp).elim)
      (fun _ hx ↦ (not_mem_empty hx).elim), fun _ _ _ h _ ↦ (not_mem_empty h).elim⟩)
  have hrFin : IsFinite r := by
    obtain ⟨a, haH⟩ := hHNe
    exact (hDomsFin a (hHDoms a haH)).of_subset (hrSub a haH)
  -- Restrict `A` to functions whose domain lies in `H`.
  let A' : V := {f ∈ A ; domain f ∈ H}
  have hA'Un : ¬ A' ≤# (ω : V) := by
    intro hA'C
    obtain ⟨dMap, hdMap, hdGraph⟩ := graph_exists_mem_function_of_definableFunction A' H
      domain (by definability) (fun f hf ↦ (mem_sep_iff.mp hf).2)
    have hOnto : H ⊆ range dMap := by
      intro D hDH
      obtain ⟨f, hfA, rfl⟩ := hMemDoms.mp (hHDoms D hDH)
      exact mem_range_of_kpair_mem ((hdGraph f (mem_sep_iff.mpr ⟨hfA, hDH⟩) _).mpr rfl)
    exact hHUn ((cardLE_of_subset hOnto).trans
      (range_cardLE_omega_of_mem_function_of_cardLE_omega hdMap hA'C))
  -- For every `f ∈ A'`, `f ↾ r ∈ Y ^ r`.
  have hResInYr : ∀ f ∈ A', f ↾ r ∈ Y ^ r := by
    intro f hf
    obtain ⟨hfA, hfH⟩ := mem_sep_iff.mp hf
    obtain ⟨hFun, _, hRan⟩ := hP f (hAP f hfA)
    have hSubDom : r ⊆ domain f := hrSub (domain f) hfH
    have hfMem := mem_function_of_mem_function_of_subset hFun.mem_function hRan
    apply mem_function.intro
    · intro p hp
      obtain ⟨hpf, a, har, b, rfl⟩ := mem_restrict_iff.mp hp
      exact kpair_mem_iff.mpr ⟨har, (mem_of_mem_functions hfMem hpf).2⟩
    · intro a har
      obtain ⟨b, _, hab⟩ := exists_of_mem_function hfMem a (hSubDom a har)
      refine ExistsUnique.intro b (kpair_mem_restrict_iff.mpr ⟨hab, har⟩) ?_
      intro b' hb'
      exact IsFunction.unique (hf := hFun) (kpair_mem_restrict_iff.mp hb').1 hab
  -- Since `Y ^ r` is countable, some restriction `h ∈ Y ^ r` occurs uncountably often in `A'`.
  have hYrC : Y ^ r ≤# (ω : V) := finite_function_cardLE_omega hrFin hY
  have hExistsH : ∃ h ∈ Y ^ r, ¬ restrictSlice A' r h ≤# (ω : V) := by
    by_contra hAllC
    push Not at hAllC
    obtain ⟨e, he, heg⟩ := graph_exists_mem_function_of_definableFunction (Y ^ r) (℘ A')
      (restrictSlice A' r) (by definability)
      (fun h _ ↦ mem_power_iff.mpr (fun f hf ↦ (mem_restrictSlice.mp hf).1))
    apply hA'Un
    apply hAC.countable_of_indexed_cover hYrC he
    · intro h hh
      rw [value_eq_of_kpair_mem he ((heg h hh _).mpr rfl)]
      exact hAllC h hh
    · intro f hfA'
      exact mem_sUnion_iff.mpr ⟨restrictSlice A' r (f ↾ r),
        mem_range_of_kpair_mem ((heg (f ↾ r) (hResInYr f hfA') _).mpr rfl),
        mem_restrictSlice.mpr ⟨hfA', rfl⟩⟩
  obtain ⟨h, _, hSliceUn⟩ := hExistsH
  let A'' : V := restrictSlice A' r h
  -- Pick `f₁ ∈ A''` and then `f₂ ∈ A''` with `domain f₂ ≠ domain f₁`.
  have hA''Ne : IsNonempty A'' := by
    by_contra hEmpty
    have hEq : A'' = ∅ := by
      ext x; simp only [not_mem_empty, iff_false]; exact fun hx ↦ hEmpty ⟨x, hx⟩
    exact hSliceUn (show A'' ≤# (ω : V) by
      rw [hEq]
      exact ⟨∅, mem_function.intro (fun _ hp ↦ (not_mem_empty hp).elim)
        (fun _ hx ↦ (not_mem_empty hx).elim), fun _ _ _ h' _ ↦ (not_mem_empty h').elim⟩)
  obtain ⟨f₁, hf₁⟩ := hA''Ne
  obtain ⟨hf₁A', hf₁Res⟩ := mem_restrictSlice.mp hf₁
  obtain ⟨hf₁A, hf₁H⟩ := mem_sep_iff.mp hf₁A'
  have hSameDomC : domainSlice A'' (domain f₁) ≤# (ω : V) := by
    have hSub : domainSlice A'' (domain f₁) ⊆ domainSlice A (domain f₁) := by
      intro g hg
      obtain ⟨hgA'', hEqD⟩ := mem_domainSlice.mp hg
      exact mem_domainSlice.mpr ⟨(mem_sep_iff.mp (mem_restrictSlice.mp hgA'').1).1, hEqD⟩
    exact (cardLE_of_subset hSub).trans
      (hFiberCountable (domain f₁) (hDomsFin (domain f₁) (hHDoms _ hf₁H)))
  have hExistsF₂ : ∃ f₂ ∈ A'', domain f₂ ≠ domain f₁ := by
    by_contra hAllSame
    push Not at hAllSame
    have hSub : A'' ⊆ domainSlice A'' (domain f₁) :=
      fun g hg ↦ mem_domainSlice.mpr ⟨hg, hAllSame g hg⟩
    exact hSliceUn ((cardLE_of_subset hSub).trans hSameDomC)
  obtain ⟨f₂, hf₂, hDomNe⟩ := hExistsF₂
  obtain ⟨hf₂A', hf₂Res⟩ := mem_restrictSlice.mp hf₂
  obtain ⟨hf₂A, hf₂H⟩ := mem_sep_iff.mp hf₂A'
  have hfNe : f₁ ≠ f₂ := fun hEq ↦ hDomNe (congrArg domain hEq.symm)
  -- Since `domain f₁ ∩ domain f₂ = r` and `f₁ ↾ r = h = f₂ ↾ r`, `f₁ ∪ f₂` is a function in `P`.
  have hInterEq : domain f₁ ∩ domain f₂ = r := hDelta (domain f₁) hf₁H (domain f₂) hf₂H hDomNe.symm
  have hUnionFun : IsFunction (f₁ ∪ f₂) :=
    isFunction_union_of_restrict_eq (hP f₁ (hAP f₁ hf₁A)).1 (hP f₂ (hAP f₂ hf₂A)).1
      (by rw [hInterEq, hf₁Res, hf₂Res])
  have hUnionP : f₁ ∪ f₂ ∈ P := hUnion f₁ (hAP f₁ hf₁A) f₂ (hAP f₂ hf₂A) hUnionFun
  have hComp : IsCompatibleIn P (reverseInclusionOrder P) f₁ f₂ :=
    ⟨f₁ ∪ f₂, hUnionP,
      kpair_mem_reverseInclusionOrder_iff.mpr ⟨hUnionP, hAP f₁ hf₁A, subset_union_left f₁ f₂⟩,
      kpair_mem_reverseInclusionOrder_iff.mpr ⟨hUnionP, hAP f₂ hf₂A, subset_union_right f₁ f₂⟩⟩
  exact hAnti.2 f₁ hf₁A f₂ hf₂A hfNe hComp

/-- Every finite partial function poset `finitePartialFunctions X Y` into a countable set `Y ≤# ω`
satisfies the countable chain condition under `HasChoice V`. -/
theorem finitePartialFunctions_isPosetCCC (hAC : HasChoice V) {X Y : V} (hY : Y ≤# (ω : V)) :
    IsPosetCCC (finitePartialFunctions X Y) (reverseInclusionOrder (finitePartialFunctions X Y)) :=
  isPosetCCC_of_finitePartialFunctions_to_countable hAC hY
    (fun f hf ↦ by
      obtain ⟨hFun, hFin, _, hRan⟩ := mem_finitePartialFunctions_iff.mp hf
      exact ⟨hFun, hFin, hRan⟩)
    (fun _ hf _ hg hFun ↦ union_mem_finitePartialFunctions hf hg hFun)

end FiniteFunctionsCountableAndCCC

end FFL.FirstOrder.SetTheory
