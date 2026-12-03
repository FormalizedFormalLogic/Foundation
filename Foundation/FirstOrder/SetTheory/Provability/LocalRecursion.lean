module

public import Foundation.FirstOrder.SetTheory.Descriptive.Basic
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.HFNames
public import Foundation.FirstOrder.SetTheory.Provability.ProofCore
public import Foundation.FirstOrder.SetTheory.Provability.Substitution
public import Foundation.FirstOrder.SetTheory.Provability.SyntacticOps
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Bounded Local Recursion Certificates

## References

- [Jec03, Chapters 12–13]
- [Sch14, Chapter 1]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### FiniteIterationCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
/-- A bounded finite-iteration checker. The supplied step matrix has
arguments next, parameter, current, local-certificate. The global bound U
contains both trace values and each local certificate, not a full
omega-indexed history. Arguments: y, Y, a, k, h, K, U. -/
def boundedFiniteIterationWitness (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 7 :=
  boundedNaturalGraph #3 ⋏ (boundedInsertGraph #5 #3 #3 ⋏
    (boundedFunctionGraph #4 #5 #6 ⋏
      (membershipBex #5 (boundedNumeralGraph 0 #0 ⋏ boundedValueGraph #3 #5 #0) ⋏
        (boundedValueGraph #0 #4 #3 ⋏
          membershipBall #3 (membershipBex #6 (boundedInsertGraph #0 #1 #1 ⋏
            membershipBex #8 (boundedValueGraph #0 #7 #2 ⋏
              membershipBex #9 (boundedValueGraph #0 #8 #2 ⋏
                membershipBex #10 (φ.subst ![#1, #6, #2, #0])))))))))

theorem boundedFiniteIterationWitness_membershipBounded {φ : Semisentence ℒₛₑₜ 4}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedFiniteIterationWitness φ) :=
  .and (boundedNaturalGraph_membershipBounded _)
    (.and (boundedInsertGraph_membershipBounded _ _ _)
      (.and (boundedFunctionGraph_membershipBounded _ _ _)
        (.and (.bex #5 (.and (boundedNumeralGraph_membershipBounded _ _)
            (boundedValueGraph_membershipBounded _ _ _)))
          (.and (boundedValueGraph_membershipBounded _ _ _)
            (.ball #3 (.bex #6 (.and (boundedInsertGraph_membershipBounded _ _ _)
              (.bex #8 (.and (boundedValueGraph_membershipBounded _ _ _)
                (.bex #9 (.and (boundedValueGraph_membershipBounded _ _ _)
                  (.bex #10 (hφ.subst _)))))))))))))

/-- The leading three existential quantifiers are not membership bounds. -/
def finiteIterationCertificateGraph (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 4 :=
  ∃¹ ∃¹ ∃¹ (boundedFiniteIterationWitness φ).subst ![#3, #4, #5, #6, #2, #1, #0]

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Fixed-formula acceptance is a native definable relation, even in a
nonstandard model. It is not external truth for arbitrary native codes. -/
def FiniteIterationStepAccepted (φ : Semisentence ℒₛₑₜ 4) (y Y x c : V) : Prop :=
  V ⊧/![y, Y, x, c] φ

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem FiniteIterationStepAccepted.defined (φ : Semisentence ℒₛₑₜ 4) :
    ℒₛₑₜ-relation₄[V] (FiniteIterationStepAccepted φ : V → V → V → V → Prop) via φ :=
  ⟨fun (e : Fin 4 → V) ↦ by
    have he : ![e 0, e 1, e 2, e 3] = e :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)))))
    simp only [FiniteIterationStepAccepted, he]⟩

instance FiniteIterationStepAccepted.definable (φ : Semisentence ℒₛₑₜ 4) :
    ℒₛₑₜ-relation₄[V] (FiniteIterationStepAccepted φ : V → V → V → V → Prop) :=
  (FiniteIterationStepAccepted.defined φ).to_definable

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem val_comp_vecCons {ξ : Type*} {n l : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (v : Fin l → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (t :> v) = (t.val e ε :> Semiterm.val e ε ∘ v) := by
  funext i
  cases i using Fin.cases <;> rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem val_comp_vecEmpty {ξ : Type*} {n : ℕ} (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val e ε ∘ (![] : Fin 0 → Semiterm ℒₛₑₜ ξ n) = ![] :=
  Subsingleton.elim _ _

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem rel_mem_iff (a b : V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem ![a, b] ↔ a ∈ b := Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem rel_eq_iff (a b : V) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.eq ![a, b] ↔ a = b := Iff.rfl

private theorem zero_mem_succ_natural {k : V} (hk : k ∈ (ω : V)) : (0 : V) ∈ succ k := by
  have := IsOrdinal.nat hk
  have h : (∅ : V) ∈ succ k := IsOrdinal.empty_mem_iff_nonempty.mpr ⟨k, mem_succ_self k⟩
  simpa only [zero_def] using h

private theorem succ_mem_succ_natural {k i : V} (hk : k ∈ (ω : V)) (hi : i ∈ k) :
    succ i ∈ succ k := by
  have hOrdK := IsOrdinal.nat hk
  have hOrdI := hOrdK.of_mem hi
  have hSub : succ i ⊆ k := fun x hx ↦
    (mem_succ_iff.mp hx).elim (fun h ↦ h ▸ hi) (fun h ↦ hOrdK.transitive _ hi _ h)
  exact mem_succ_iff.mpr (IsOrdinal.subset_iff.mp hSub)

theorem eval_boundedFiniteIterationWitness_iff (φ : Semisentence ℒₛₑₜ 4) (e : Fin 7 → V) :
    V ⊧/e (boundedFiniteIterationWitness φ) ↔
      e 3 ∈ (ω : V) ∧ e 5 = succ (e 3) ∧ e 4 ∈ e 6 ^ e 5 ∧
        e 2 = (e 4) ‘ (0 : V) ∧ e 0 = (e 4) ‘ (e 3) ∧
          ∀ i ∈ e 3, ∃ c ∈ e 6,
            V ⊧/![(e 4) ‘ (succ i), e 1, (e 4) ‘ i, c] φ := by
  have hRaw : V ⊧/e (boundedFiniteIterationWitness φ) ↔
      e 3 ∈ (ω : V) ∧ e 5 = succ (e 3) ∧ e 4 ∈ e 6 ^ e 5 ∧
        (∃ z ∈ e 5, z = (0 : V) ∧ e 2 = (e 4) ‘ z) ∧ e 0 = (e 4) ‘ (e 3) ∧
          ∀ i ∈ e 3, ∃ j ∈ e 5, j = succ i ∧
            ∃ x ∈ e 6, x = (e 4) ‘ i ∧ ∃ z ∈ e 6, z = (e 4) ‘ j ∧
              ∃ c ∈ e 6, V ⊧/![z, e 1, x, c] φ := by
    simp [boundedFiniteIterationWitness, eval_boundedNaturalGraph_iff,
      eval_boundedInsertGraph_iff, eval_boundedFunctionGraph_iff,
      eval_boundedNumeralGraph_iff, eval_boundedValueGraph_iff, SetTheory.succ]
  rw [hRaw]
  constructor
  · rintro ⟨hk, hK, hf, ⟨z, _hz, rfl, h0⟩, hy, hSteps⟩
    refine ⟨hk, hK, hf, h0, hy, ?_⟩
    intro i hi
    obtain ⟨j, _hj, rfl, x, _hx, rfl, z, _hz, rfl, c, hc, hStep⟩ := hSteps i hi
    exact ⟨c, hc, hStep⟩
  · rintro ⟨hk, hK, hf, h0, hy, hSteps⟩
    have hValue (i : V) (hi : i ∈ e 5) : (e 4) ‘ i ∈ e 6 :=
      range_subset_of_mem_function hf _ (value_mem_range hf hi)
    refine ⟨hk, hK, hf, ⟨0, hK.symm ▸ zero_mem_succ_natural hk, rfl, h0⟩, hy, ?_⟩
    intro i hi
    have hiK : i ∈ e 5 := hK.symm ▸ mem_succ_iff.mpr (Or.inr hi)
    have hsK : succ i ∈ e 5 := hK.symm ▸ succ_mem_succ_natural hk hi
    obtain ⟨c, hc, hStep⟩ := hSteps i hi
    exact ⟨succ i, hsK, rfl, (e 4) ‘ i, hValue i hiK, rfl,
      (e 4) ‘ (succ i), hValue _ hsK, rfl, c, hc, hStep⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem eval_finiteIterationCertificateGraph_iff
    (φ : Semisentence ℒₛₑₜ 4) (e : Fin 4 → V) :
    V ⊧/e (finiteIterationCertificateGraph φ) ↔
      ∃ h K U, V ⊧/![e 0, e 1, e 2, e 3, h, K, U] (boundedFiniteIterationWitness φ) := by
  simp [finiteIterationCertificateGraph]

/-- Native natural induction checks every requested index, including
internally nonstandard finite indices. No external list of states is used. -/
theorem boundedFiniteIterationWitness_sound
    (φ : Semisentence ℒₛₑₜ 4) (F : V → V → V) (Y : V)
    (hStep : ∀ y Y x c : V, V ⊧/![y, Y, x, c] φ → y = F Y x)
    (G : V → V) (hG : ℒₛₑₜ-function₁[V] G)
    {a y k h K U : V} (hZero : G (0 : V) = a)
    (hSucc : ∀ i ∈ (ω : V), G (succ i) = F Y (G i))
    (hAccept : V ⊧/![y, Y, a, k, h, K, U] (boundedFiniteIterationWitness φ)) :
    k ∈ (ω : V) ∧ y = G k := by
  have := hG
  have hSem : k ∈ (ω : V) ∧ K = succ k ∧ h ∈ U ^ K ∧
      a = h ‘ (0 : V) ∧ y = h ‘ k ∧
        ∀ i ∈ k, ∃ c ∈ U, V ⊧/![h ‘ (succ i), Y, h ‘ i, c] φ :=
    (eval_boundedFiniteIterationWitness_iff φ _).mp hAccept
  obtain ⟨hk, hK, hf, h0, hy, hRows⟩ := hSem
  have hKOrd : IsOrdinal K := hK.symm ▸ IsOrdinal.succ (h := IsOrdinal.nat hk)
  have hAll : ∀ i ∈ (ω : V), i ∈ K → h ‘ i = G i := by
    apply naturalNumber_induction (P := fun i ↦ i ∈ K → h ‘ i = G i) (by zdef)
    · intro _hi
      exact h0.symm.trans hZero.symm
    · intro i hi ih hsK
      have hiK := hKOrd.transitive _ hsK i (mem_succ_self i)
      have hik : i ∈ k := by
        have hs : succ i ∈ succ k := hK ▸ hsK
        rcases mem_succ_iff.mp hs with he | hs
        · exact he ▸ mem_succ_self i
        · exact (IsOrdinal.nat hk).transitive _ hs i (mem_succ_self i)
      obtain ⟨c, _hc, hc⟩ := hRows i hik
      have he := hStep _ Y _ c hc
      rw [ih hiK] at he
      exact he.trans (hSucc i hi).symm
  exact ⟨hk, hy.trans (hAll k hk (hK.symm ▸ mem_succ_self k))⟩

/-- Enlarging the global support preserves acceptance: only trace values
and local certificate containers, not the meaning of a step, depend on U. -/
theorem boundedFiniteIterationWitness_mono_support
    (φ : Semisentence ℒₛₑₜ 4) {y Y a k h K U W : V} (hUW : U ⊆ W)
    (hAccept : V ⊧/![y, Y, a, k, h, K, U] (boundedFiniteIterationWitness φ)) :
    V ⊧/![y, Y, a, k, h, K, W] (boundedFiniteIterationWitness φ) := by
  have hSem : k ∈ (ω : V) ∧ K = succ k ∧ h ∈ U ^ K ∧
      a = h ‘ (0 : V) ∧ y = h ‘ k ∧
        ∀ i ∈ k, ∃ c ∈ U, V ⊧/![h ‘ (succ i), Y, h ‘ i, c] φ :=
    (eval_boundedFiniteIterationWitness_iff φ _).mp hAccept
  obtain ⟨hk, hK, hf, h0, hy, hRows⟩ := hSem
  apply (eval_boundedFiniteIterationWitness_iff φ _).mpr
  refine ⟨hk, hK, mem_function_of_mem_function_of_subset hf hUW, h0, hy, ?_⟩
  intro i hi
  obtain ⟨c, hc, hStep⟩ := hRows i hi
  exact ⟨c, hUW c hc, hStep⟩

private theorem reference_step_relation_definable
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) :
    ℒₛₑₜ-relation[V] (fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c) := by
  have := hG
  exact Language.DefinableRel₄.comp (P := FiniteIterationStepAccepted φ)
    (Language.DefinableFunction₁.comp (F := G)
      (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 0)))
    (Language.DefinableFunction.const Y)
    (Language.DefinableFunction₁.comp (F := G) (Language.DefinableFunction.projection 0))
    (Language.DefinableFunction.projection 1)

/-- A canonical trace on succ k works once all required local
certificates lie in one supplied set. Its support also includes its
range, so no total bound on G outside the finite trace is required. -/
theorem boundedFiniteIterationWitness_of_certificate_bound
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G) {k C : V} (hk : k ∈ (ω : V))
    (hCert : ∀ i ∈ k, ∃ c ∈ C, V ⊧/![G (succ i), Y, G i, c] φ) :
    let h := classFunctionRestriction G hG (succ k)
    V ⊧/![G k, Y, G (0 : V), k, h, succ k, range h ∪ C] (boundedFiniteIterationWitness φ) := by
  let h := classFunctionRestriction G hG (succ k)
  have hf : h ∈ range h ^ succ k := by
    simpa only [h, domain_classFunctionRestriction] using
      (classFunctionRestriction.isFunction G hG (succ k)).mem_function
  have hv (i : V) (hi : i ∈ succ k) : h ‘ i = G i :=
    value_eq_of_kpair_mem hf (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)
  have hfU : h ∈ (range h ∪ C) ^ succ k :=
    mem_function_of_mem_function_of_subset hf (fun z hz ↦ mem_union_iff.mpr (Or.inl hz))
  apply (eval_boundedFiniteIterationWitness_iff φ _).mpr
  change k ∈ (ω : V) ∧ succ k = succ k ∧ h ∈ (range h ∪ C) ^ succ k ∧
    G (0 : V) = h ‘ (0 : V) ∧ G k = h ‘ k ∧
      ∀ i ∈ k, ∃ c ∈ range h ∪ C, V ⊧/![h ‘ (succ i), Y, h ‘ i, c] φ
  refine ⟨hk, rfl, hfU, (hv _ (zero_mem_succ_natural hk)).symm,
    (hv _ (mem_succ_self k)).symm, ?_⟩
  intro i hi
  obtain ⟨c, hc, hStep⟩ := hCert i hi
  refine ⟨c, mem_union_iff.mpr (Or.inr hc), ?_⟩
  rw [hv _ (succ_mem_succ_natural hk hi), hv _ (mem_succ_iff.mpr (Or.inr hi))]
  exact hStep

/-- Collection bounds local witnesses for an arbitrary native reference
sequence. This is a set-existence result, not a finite/HF claim. -/
theorem exists_boundedFiniteIterationWitness
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G)
    (hStep : ∀ i ∈ (ω : V), ∃ c, V ⊧/![G (succ i), Y, G i, c] φ)
    {k : V} (hk : k ∈ (ω : V)) :
    ∃ h K U, V ⊧/![G k, Y, G (0 : V), k, h, K, U] (boundedFiniteIterationWitness φ) := by
  have := hG
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := reference_step_relation_definable φ Y G hG
  obtain ⟨C, hC⟩ := collection_of_total P hP
    (fun i hi ↦ hStep i (IsOrdinal.ω.transitive _ hk i hi))
  exact ⟨classFunctionRestriction G hG (succ k), succ k,
    range (classFunctionRestriction G hG (succ k)) ∪ C,
    boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk hC⟩

/-- Internally finite witness selection in ZF gives a finite HF support
when the requested states and each local certificate are HF. This does
not assume countable choice or enumerate native naturals externally. -/
theorem exists_hf_boundedFiniteIterationWitness
    (φ : Semisentence ℒₛₑₜ 4) (Y : V) (G : V → V)
    (hG : ℒₛₑₜ-function₁[V] G)
    (hValues : ∀ i ∈ (ω : V), G i ∈ cumulativeHierarchy (ω : V))
    (hStep : ∀ i ∈ (ω : V), ∃ c ∈ cumulativeHierarchy (ω : V),
      V ⊧/![G (succ i), Y, G i, c] φ)
    {k : V} (hk : k ∈ (ω : V)) :
    ∃ h ∈ cumulativeHierarchy (ω : V), ∃ K ∈ cumulativeHierarchy (ω : V),
      ∃ U ∈ cumulativeHierarchy (ω : V),
        V ⊧/![G k, Y, G (0 : V), k, h, K, U] (boundedFiniteIterationWitness φ) := by
  have := hG
  let P : V → V → Prop := fun i c ↦ FiniteIterationStepAccepted φ (G (succ i)) Y (G i) c
  have hP : ℒₛₑₜ-relation[V] P := reference_step_relation_definable φ Y G hG
  obtain ⟨f, hf, hfP⟩ := exists_function_on_finite_of_definableRelation
    (IsFinite.of_mem_ω hk) hP (fun i hi ↦ hStep i (IsOrdinal.ω.transitive _ hk i hi))
  have hRangeF : range f ∈ cumulativeHierarchy (ω : V) := by
    apply (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    · simpa only [domain_eq_of_mem_function hf] using IsFinite.of_mem_ω hk
    · intro i hi
      have hik : i ∈ k := (domain_eq_of_mem_function hf) ▸ hi
      exact range_subset_of_mem_function hf _ (value_mem_range hf hik)
  let h := classFunctionRestriction G hG (succ k)
  have hKHF : succ k ∈ cumulativeHierarchy (ω : V) :=
    mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hk)
  have hhHF : h ∈ cumulativeHierarchy (ω : V) :=
    classFunctionRestriction_mem_cumulativeHierarchy_omega G hG hKHF
      (fun i hi ↦ hValues i (IsOrdinal.ω.transitive _ (ω_succ_closed hk) i hi))
  have hUHF : range h ∪ range f ∈ cumulativeHierarchy (ω : V) :=
    isLimitOrdinal_omega.union_mem_cumulativeHierarchy
      (IsOrdinal.ω.range_mem_cumulativeHierarchy hhHF) hRangeF
  refine ⟨h, hhHF, succ k, hKHF, range h ∪ range f, hUHF, ?_⟩
  apply boundedFiniteIterationWitness_of_certificate_bound φ Y G hG hk
  intro i hi
  exact ⟨f ‘ i, value_mem_range hf hi, hfP i hi⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetFiniteFreeActions -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The index action is independent of the target syntax context. -/
noncomputable def internalSetFiniteFreeIndex (shift : Bool) (i : V) : V :=
  if shift then succ i else i

instance internalSetFiniteFreeIndex.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeIndex shift : V → V) := by
  cases shift
  · change ℒₛₑₜ-function₁[V] (fun i : V ↦ i)
    zdef
  · change ℒₛₑₜ-function₁[V] (succ : V → V)
    zdef

noncomputable def internalSetFiniteFreeValue (shift : Bool) (i : V) : V :=
  internalSetFvar (internalSetFiniteFreeIndex shift i)

instance internalSetFiniteFreeValue.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeValue shift : V → V) :=
  Language.DefinableFunction₁.comp (F := internalSetFvar)
    (internalSetFiniteFreeIndex.definable shift)

/-- A finite-source free action. Its source may be any native set; its
HF theorem below uses native finiteness, not an external enumeration. -/
noncomputable def internalSetFiniteFreeMap (shift : Bool) (K : V) : V :=
  classFunctionRestriction (internalSetFiniteFreeValue shift)
    (internalSetFiniteFreeValue.definable shift) K

noncomputable def internalSetFiniteFreeIdentityMap (K : V) : V := internalSetFiniteFreeMap false K
noncomputable def internalSetFiniteFreeShiftMap (K : V) : V := internalSetFiniteFreeMap true K

instance internalSetFiniteFreeMap.definable (shift : Bool) :
    ℒₛₑₜ-function₁[V] (internalSetFiniteFreeMap shift : V → V) :=
  classFunctionRestriction.definable (internalSetFiniteFreeValue shift)
    (internalSetFiniteFreeValue.definable shift)

theorem mem_internalSetFiniteFreeMap {shift : Bool} {K p : V} :
    p ∈ internalSetFiniteFreeMap shift K ↔
      ∃ i ∈ K, p = ⟨i, internalSetFvar (internalSetFiniteFreeIndex shift i)⟩ₖ :=
  mem_classFunctionRestriction

@[simp] theorem kpair_mem_internalSetFiniteFreeMap {shift : Bool} {K i t : V} :
    ⟨i, t⟩ₖ ∈ internalSetFiniteFreeMap shift K ↔
      i ∈ K ∧ t = internalSetFvar (internalSetFiniteFreeIndex shift i) :=
  kpair_mem_classFunctionRestriction

instance internalSetFiniteFreeMap.isFunction (shift : Bool) (K : V) :
    IsFunction (internalSetFiniteFreeMap shift K) := classFunctionRestriction.isFunction _ _ _

@[simp] theorem internalSetFiniteFreeMap_domain (shift : Bool) (K : V) :
    domain (internalSetFiniteFreeMap shift K) = K := domain_classFunctionRestriction _ _ _

theorem internalSetFiniteFreeMap_value {shift : Bool} {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeMap shift K) ‘ i =
      internalSetFvar (internalSetFiniteFreeIndex shift i) :=
  value_eq_of_kpair_mem (IsFunction.mem_function _)
    (kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi, rfl⟩)

theorem internalSetFiniteFreeMap_mem_function {shift : Bool} {K L n : V}
    (hn : n ∈ (ω : V)) (hKL : ∀ i ∈ K, internalSetFiniteFreeIndex shift i ∈ L) :
    internalSetFiniteFreeMap shift K ∈ internalSetTerms L n ^ K := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
    exact kpair_mem_iff.mpr ⟨hi, mem_internalSetTerms.mpr
      (isInternalSetTerm_fvar_iff.mpr ⟨hn, hKL i hi⟩)⟩
  · intro i hi
    exact ⟨internalSetFvar (internalSetFiniteFreeIndex shift i),
      kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi, rfl⟩,
      fun t ht ↦ (kpair_mem_internalSetFiniteFreeMap.mp ht).2⟩

theorem internalSetFiniteFreeIdentityMap_mem_function {K L n : V}
    (hn : n ∈ (ω : V)) (hKL : K ⊆ L) :
    internalSetFiniteFreeIdentityMap K ∈ internalSetTerms L n ^ K :=
  internalSetFiniteFreeMap_mem_function hn hKL

theorem internalSetFiniteFreeShiftMap_mem_function {K n : V}
    (hK : K ∈ (ω : V)) (hn : n ∈ (ω : V)) :
    internalSetFiniteFreeShiftMap K ∈ internalSetTerms (succ K) n ^ K := by
  apply internalSetFiniteFreeMap_mem_function hn
  intro i hi
  exact succ_mem_succ_natural hK hi

theorem internalSetFiniteFreeIdentityMap_value {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeIdentityMap K) ‘ i = internalSetFvar i :=
  internalSetFiniteFreeMap_value hi

theorem internalSetFiniteFreeShiftMap_value {K i : V} (hi : i ∈ K) :
    (internalSetFiniteFreeShiftMap K) ‘ i = internalSetFvar (succ i) :=
  internalSetFiniteFreeMap_value hi

theorem internalSetFiniteFreeIdentityMap_agrees {K i : V}
    (hK : K ∈ (ω : V)) (hi : i ∈ K) :
    (internalSetFiniteFreeIdentityMap K) ‘ i = (internalSetFreeIdentityMap : V) ‘ i := by
  rw [internalSetFiniteFreeIdentityMap_value hi,
    internalSetFreeIdentityMap_value (IsOrdinal.ω.transitive K hK i hi)]

theorem internalSetFiniteFreeShiftMap_agrees {K i : V}
    (hK : K ∈ (ω : V)) (hi : i ∈ K) :
    (internalSetFiniteFreeShiftMap K) ‘ i = (internalSetFreeShiftMap : V) ‘ i := by
  rw [internalSetFiniteFreeShiftMap_value hi,
    internalSetFreeShiftMap_value (IsOrdinal.ω.transitive K hK i hi)]

theorem internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega {K : V}
    (shift : Bool) (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeMap shift K ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _
    (mem_cumulativeHierarchy_omega_of_mem_omega hK)
  intro i hi
  apply internalSetFvar_mem_cumulativeHierarchy_omega
  have hiω := IsOrdinal.ω.transitive K hK i hi
  cases shift
  · exact mem_cumulativeHierarchy_omega_of_mem_omega hiω
  · exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hiω)

theorem internalSetFiniteFreeIdentityMap_mem_cumulativeHierarchy_omega {K : V}
    (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeIdentityMap K ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega false hK

theorem internalSetFiniteFreeShiftMap_mem_cumulativeHierarchy_omega {K : V}
    (hK : K ∈ (ω : V)) :
    internalSetFiniteFreeShiftMap K ∈ cumulativeHierarchy (ω : V) :=
  internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega true hK

/-- The singleton bound action is typed in any supplied native free context. -/
theorem internalSetBoundSingletonMap_mem_function_of_term {L t : V}
    (ht : IsInternalSetTerm L (0 : V) t) :
    internalSetBoundSingletonMap t ∈ internalSetTerms L (0 : V) ^ (1 : V) := by
  apply mem_function.intro
  · intro p hp
    have he : p = ⟨(0 : V), t⟩ₖ := mem_singleton_iff.mp hp
    subst p
    exact kpair_mem_iff.mpr ⟨by simp [one_def, zero_def], mem_internalSetTerms.mpr ht⟩
  · intro i hi
    have hi0 : i = (0 : V) := by simpa only [one_def, mem_singleton_iff] using hi
    subst i
    exact ⟨t, kpair_mem_internalSetBoundSingletonMap.mpr ⟨rfl, rfl⟩,
      fun u hu ↦ (kpair_mem_internalSetBoundSingletonMap.mp hu).2⟩

theorem internalSetBoundSingletonMap_mem_cumulativeHierarchy_omega {t : V}
    (ht : t ∈ cumulativeHierarchy (ω : V)) :
    internalSetBoundSingletonMap t ∈ cumulativeHierarchy (ω : V) := by
  exact isLimitOrdinal_omega.doubleton_mem_cumulativeHierarchy
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω) ht)
    (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω) ht)

/-- Finite-source versions deliberately keep every seed component HF. -/
noncomputable def internalSetFiniteSyntacticShift (K p : V) : V :=
  internalSetSubst (succ K) 0 ∅ (internalSetFiniteFreeShiftMap K) p

noncomputable def internalSetFiniteSyntacticFree (K p : V) : V :=
  internalSetSubst (succ K) 0 (internalSetBoundSingletonMap (internalSetFvar (0 : V)))
    (internalSetFiniteFreeShiftMap K) p

noncomputable def internalSetFiniteSyntacticSubst (K t p : V) : V :=
  internalSetSubst K 0 (internalSetBoundSingletonMap t) (internalSetFiniteFreeIdentityMap K) p

/-- The exact packed finite-action seed, with no omega-sized component. -/
noncomputable def internalSetFiniteFreeActionSeed (shift : Bool) (K b : V) : V :=
  ⟨(if shift then succ K else K),
    ⟨(0 : V), ⟨b, internalSetFiniteFreeMap shift K⟩ₖ⟩ₖ⟩ₖ

theorem internalSetFiniteFreeActionSeed_mem_cumulativeHierarchy_omega
    (shift : Bool) {K b : V} (hK : K ∈ (ω : V))
    (hb : b ∈ cumulativeHierarchy (ω : V)) :
    internalSetFiniteFreeActionSeed shift K b ∈ cumulativeHierarchy (ω : V) := by
  have hKHF := mem_cumulativeHierarchy_omega_of_mem_omega hK
  apply isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
  · cases shift
    · exact hKHF
    · exact isLimitOrdinal_omega.insert_mem_cumulativeHierarchy hKHF hKHF
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega zero_mem_ω)
      (isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy hb
        (internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega shift hK))

theorem IsInternalSetFormula.finiteSyntacticShift {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (0 : V) p) :
    IsInternalSetFormula (succ K) (0 : V) (internalSetFiniteSyntacticShift K p) :=
  hp.subst zero_mem_ω (IsInternalAssignment.empty (internalSetTerms (succ K) (0 : V))).2
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)

theorem IsInternalSetFormula.finiteSyntacticFree {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) :
    IsInternalSetFormula (succ K) (0 : V) (internalSetFiniteSyntacticFree K p) := by
  apply hp.subst zero_mem_ω _ (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
  apply internalSetBoundSingletonMap_mem_function_of_term
  exact isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, by
    have := IsOrdinal.nat hK
    have hZero : (∅ : V) ∈ succ K :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨K, mem_succ_self K⟩
    simpa only [zero_def] using hZero⟩

theorem IsInternalSetFormula.finiteSyntacticSubst {K t p : V} (_hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) (ht : IsInternalSetTerm K (0 : V) t) :
    IsInternalSetFormula K (0 : V) (internalSetFiniteSyntacticSubst K t p) :=
  hp.subst zero_mem_ω (internalSetBoundSingletonMap_mem_function_of_term ht)
    (internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (subset_refl K))

/-- Restricting the free action to a sufficient finite source context
does not change the native result, including under native binders. -/
theorem internalSetFiniteSyntacticShift_eq {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (0 : V) p) :
    internalSetFiniteSyntacticShift K p = internalSetSyntacticShift p := by
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (IsInternalAssignment.empty (internalSetTerms (succ K) (0 : V))).2
    (IsInternalAssignment.empty (internalSetTerms (ω : V) (0 : V))).2
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
    internalSetFreeShiftMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeShiftMap_agrees hK hi

theorem internalSetFiniteSyntacticFree_eq {K p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) :
    internalSetFiniteSyntacticFree K p = internalSetSyntacticFree p := by
  have hZero : (0 : V) ∈ succ K := by
    have := IsOrdinal.nat hK
    have he : (∅ : V) ∈ succ K :=
      IsOrdinal.empty_mem_iff_nonempty.mpr ⟨K, mem_succ_self K⟩
    simpa only [zero_def] using he
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function_of_term
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, hZero⟩))
    (internalSetBoundSingletonMap_mem_function
      (isInternalSetTerm_fvar_iff.mpr ⟨zero_mem_ω, zero_mem_ω⟩))
    (internalSetFiniteFreeShiftMap_mem_function hK zero_mem_ω)
    internalSetFreeShiftMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeShiftMap_agrees hK hi

theorem internalSetFiniteSyntacticSubst_eq {K t p : V} (hK : K ∈ (ω : V))
    (hp : IsInternalSetFormula K (1 : V) p) (ht : IsInternalSetTerm K (0 : V) t) :
    internalSetFiniteSyntacticSubst K t p = internalSetSyntacticSubst t p := by
  apply internalSetSubst_eq_of_agree hp zero_mem_ω zero_mem_ω
    (internalSetBoundSingletonMap_mem_function_of_term ht)
    (internalSetBoundSingletonMap_mem_function (ht.mono_free (IsOrdinal.ω.transitive K hK)))
    (internalSetFiniteFreeIdentityMap_mem_function zero_mem_ω (subset_refl K))
    internalSetFreeIdentityMap_mem_function (subset_refl K) (IsOrdinal.ω.transitive K hK)
  · intro i _hi
    rfl
  · exact fun i hi ↦ internalSetFiniteFreeIdentityMap_agrees hK hi

/-- A shifted index witness, when needed, is bounded by explicit support. -/
def boundedInternalSetFiniteFreeValueGraph (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  if shift then membershipBex C
    (boundedInsertGraph #0 (Rew.bShift i) (Rew.bShift i) ⋏
      boundedTaggedKPairGraph 1 (Rew.bShift t) #0)
  else boundedTaggedKPairGraph 1 t i

theorem boundedInternalSetFiniteFreeValueGraph_membershipBounded (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteFreeValueGraph shift t i C) := by
  cases shift
  · exact boundedTaggedKPairGraph_membershipBounded _ _ _
  · exact .bex C (.and (boundedInsertGraph_membershipBounded _ _ _)
      (boundedTaggedKPairGraph_membershipBounded _ _ _))

/-- Complete finite-source map verification: neither junk rows nor missing
rows are allowed. The Boolean selects a fixed syntax, not a native bound. -/
def boundedInternalSetFiniteFreeMapGraph (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) : Semiformula ℒₛₑₜ ξ n :=
  boundedFunctionGraph f K C ⋏
    membershipBall K (membershipBall (Rew.bShift C)
      (boundedPairMemGraph (Rew.bShift (Rew.bShift f)) #1 #0 🡒
        boundedInternalSetFiniteFreeValueGraph shift #0 #1 (Rew.bShift (Rew.bShift C))))

theorem boundedInternalSetFiniteFreeMapGraph_membershipBounded (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedInternalSetFiniteFreeMapGraph shift f K C) :=
  .and (boundedFunctionGraph_membershipBounded _ _ _)
    (.ball K (.ball _ ((boundedPairMemGraph_membershipBounded _ _ _).imp
      (boundedInternalSetFiniteFreeValueGraph_membershipBounded _ _ _ _))))

theorem eval_boundedInternalSetFiniteFreeValueGraph_iff (shift : Bool)
    (t i C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetFiniteFreeValueGraph shift t i C) ↔
      (if shift then succ (i.val e ε) ∈ C.val e ε else True) ∧
        t.val e ε = internalSetFvar (internalSetFiniteFreeIndex shift (i.val e ε)) := by
  cases shift <;> simp [boundedInternalSetFiniteFreeValueGraph,
    eval_boundedInsertGraph_iff, eval_boundedTaggedKPairGraph_iff,
    internalSetFiniteFreeIndex, internalSetFvar, SetTheory.succ]

theorem eval_boundedInternalSetFiniteFreeMapGraph_iff (shift : Bool)
    (f K C : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval e ε (boundedInternalSetFiniteFreeMapGraph shift f K C) ↔
      f.val e ε = internalSetFiniteFreeMap shift (K.val e ε) ∧
        ∀ i ∈ K.val e ε,
          internalSetFvar (internalSetFiniteFreeIndex shift i) ∈ C.val e ε ∧
            (if shift then succ i ∈ C.val e ε else True) := by
  have hRaw : Semiformula.Eval e ε (boundedInternalSetFiniteFreeMapGraph shift f K C) ↔
      f.val e ε ∈ C.val e ε ^ K.val e ε ∧
        ∀ i ∈ K.val e ε, ∀ t ∈ C.val e ε,
          ⟨i, t⟩ₖ ∈ f.val e ε →
            (if shift then succ i ∈ C.val e ε else True) ∧
              t = internalSetFvar (internalSetFiniteFreeIndex shift i) := by
    simp [boundedInternalSetFiniteFreeMapGraph, eval_boundedFunctionGraph_iff,
      eval_boundedInternalSetFiniteFreeValueGraph_iff]
  rw [hRaw]
  constructor
  · rintro ⟨hf, hEach⟩
    have hValues (i : V) (hi : i ∈ K.val e ε) :
        (f.val e ε) ‘ i = internalSetFvar (internalSetFiniteFreeIndex shift i) ∧
          internalSetFvar (internalSetFiniteFreeIndex shift i) ∈ C.val e ε ∧
            (if shift then succ i ∈ C.val e ε else True) := by
      obtain ⟨t, ht, _hUnique⟩ := exists_unique_of_mem_function hf i hi
      have htC : t ∈ C.val e ε :=
        (kpair_mem_iff.mp (subset_prod_of_mem_function hf _ ht)).2
      obtain ⟨hs, he⟩ := hEach i hi t htC ht
      exact ⟨(value_eq_of_kpair_mem hf ht).trans he, he ▸ htC, hs⟩
    refine ⟨?_, fun i hi ↦ (hValues i hi).2⟩
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro hp
      obtain ⟨i, hi, t, _ht, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function hf p hp)
      exact kpair_mem_internalSetFiniteFreeMap.mpr
        ⟨hi, (value_eq_of_kpair_mem hf hp).symm.trans (hValues i hi).1⟩
    · intro hp
      obtain ⟨i, hi, rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
      rw [← (hValues i hi).1]
      obtain ⟨t, ht, _hUnique⟩ := exists_unique_of_mem_function hf i hi
      simpa only [value_eq_of_kpair_mem hf ht] using ht
  · rintro ⟨hEq, hBounds⟩
    rw [hEq]
    constructor
    · apply mem_function.intro
      · intro p hp
        obtain ⟨i, hi, rfl⟩ := mem_internalSetFiniteFreeMap.mp hp
        exact kpair_mem_iff.mpr ⟨hi, (hBounds i hi).1⟩
      · intro i hi
        exact ⟨internalSetFvar (internalSetFiniteFreeIndex shift i),
          kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi, rfl⟩,
          fun t ht ↦ (kpair_mem_internalSetFiniteFreeMap.mp ht).2⟩
    · intro i hi t _ht hp
      exact ⟨(hBounds i hi).2, (kpair_mem_internalSetFiniteFreeMap.mp hp).2⟩

theorem boundedInternalSetFiniteFreeMapGraph_mono_support (shift : Bool)
    {f K C D : V} (hCD : C ⊆ D)
    (h : V ⊧/![f, K, C] (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2)) :
    V ⊧/![f, K, D] (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2) := by
  have hSem := (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mp h
  apply (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mpr
  refine ⟨hSem.1, ?_⟩
  intro i hi
  refine ⟨hCD _ (hSem.2 i hi).1, ?_⟩
  cases shift
  · trivial
  · exact hCD _ (hSem.2 i hi).2

theorem exists_hf_boundedInternalSetFiniteFreeMapGraph (shift : Bool) {K : V}
    (hK : K ∈ (ω : V)) :
    ∃ C ∈ cumulativeHierarchy (ω : V),
      V ⊧/![internalSetFiniteFreeMap shift K, K, C]
        (boundedInternalSetFiniteFreeMapGraph shift #0 #1 #2) := by
  let I := classFunctionRestriction (internalSetFiniteFreeIndex shift)
    (internalSetFiniteFreeIndex.definable shift) K
  have hI : I ∈ cumulativeHierarchy (ω : V) := by
    apply classFunctionRestriction_mem_cumulativeHierarchy_omega _ _
      (mem_cumulativeHierarchy_omega_of_mem_omega hK)
    intro i hi
    have hiω := IsOrdinal.ω.transitive K hK i hi
    cases shift
    · exact mem_cumulativeHierarchy_omega_of_mem_omega hiω
    · exact mem_cumulativeHierarchy_omega_of_mem_omega (ω_succ_closed hiω)
  let C := range (internalSetFiniteFreeMap shift K) ∪ range I
  refine ⟨C, isLimitOrdinal_omega.union_mem_cumulativeHierarchy
    (IsOrdinal.ω.range_mem_cumulativeHierarchy
      (internalSetFiniteFreeMap_mem_cumulativeHierarchy_omega shift hK))
    (IsOrdinal.ω.range_mem_cumulativeHierarchy hI), ?_⟩
  apply (eval_boundedInternalSetFiniteFreeMapGraph_iff shift #0 #1 #2 _ Empty.elim).mpr
  refine ⟨rfl, ?_⟩
  intro i hi
  refine ⟨mem_union_iff.mpr (.inl (mem_range_of_kpair_mem
    (kpair_mem_internalSetFiniteFreeMap.mpr ⟨hi, rfl⟩))), ?_⟩
  cases shift
  · trivial
  · exact mem_union_iff.mpr (.inr (mem_range_of_kpair_mem
      (kpair_mem_classFunctionRestriction.mpr ⟨hi, rfl⟩)))
end
end FFL.FirstOrder.SetTheory

/-! ### NativeFiniteCertificateBounds -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-! These are native finite set-existence results for a supplied definable
relation. They neither classify its defining formula as bounded nor turn
its truth into a proof. Native finite indices need not be externally
standard, and their elements need not themselves be HF. -/

/-- HF witnesses for a native finite definable family have a common HF
membership bound. Only the index set's native finiteness is needed; the
selected graph need not be HF when its indices are not HF. -/
theorem exists_hf_certificate_bound (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D : V} (hD : IsFinite D)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ B ∈ cumulativeHierarchy (ω : V), ∀ i ∈ D, ∃ c ∈ B, P i c := by
  obtain ⟨f, hf, hValues⟩ := exists_function_on_finite_of_definableRelation hD hP hTotal
  have hRange : range f ∈ cumulativeHierarchy (ω : V) := by
    apply (IsFunction.of_mem hf).range_mem_cumulativeHierarchy_of_finite_domain isLimitOrdinal_omega
    · simpa only [domain_eq_of_mem_function hf] using hD
    · intro i hi
      have hiD : i ∈ D := domain_eq_of_mem_function hf ▸ hi
      exact range_subset_of_mem_function hf _ (value_mem_range hf hiD)
  refine ⟨range f, hRange, ?_⟩
  intro i hi
  exact ⟨f ‘ i, value_mem_range hf hi, hValues i hi⟩

/-- When certificate sets can be enlarged by inclusion, the union of a
finite HF witness bound is one HF support accepted at every index. No
family of witnesses or external enumeration is chosen. -/
theorem exists_hf_common_support (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D : V} (hD : IsFinite D)
    (hMono : ∀ i ∈ D, ∀ C E : V, C ⊆ E → P i C → P i E)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ C ∈ cumulativeHierarchy (ω : V), ∀ i ∈ D, P i C := by
  obtain ⟨B, hB, hBound⟩ := exists_hf_certificate_bound P hP hD hTotal
  refine ⟨⋃ˢ B, IsOrdinal.ω.sUnion_mem_cumulativeHierarchy hB, ?_⟩
  intro i hi
  obtain ⟨c, hc, hAccepted⟩ := hBound i hi
  apply hMono i hi c (⋃ˢ B) ?_ hAccepted
  intro x hx
  exact mem_sUnion_iff.mpr ⟨c, hc, hx⟩

/-- The common HF support may additionally contain a supplied HF seed
set by inclusion. The relation's monotonicity remains explicit. -/
theorem exists_hf_common_support_extending (P : V → V → Prop)
    (hP : ℒₛₑₜ-relation[V] P) {D S : V} (hD : IsFinite D)
    (hS : S ∈ cumulativeHierarchy (ω : V))
    (hMono : ∀ i ∈ D, ∀ C E : V, C ⊆ E → P i C → P i E)
    (hTotal : ∀ i ∈ D, ∃ c ∈ cumulativeHierarchy (ω : V), P i c) :
    ∃ C ∈ cumulativeHierarchy (ω : V), S ⊆ C ∧ ∀ i ∈ D, P i C := by
  obtain ⟨C, hC, hAccepted⟩ := exists_hf_common_support P hP hD hMono hTotal
  refine ⟨S ∪ C, isLimitOrdinal_omega.union_mem_cumulativeHierarchy hS hC, ?_, ?_⟩
  · intro x hx
    exact mem_union_iff.mpr (Or.inl hx)
  · intro i hi
    apply hMono i hi C (S ∪ C) ?_ (hAccepted i hi)
    intro x hx
    exact mem_union_iff.mpr (Or.inr hx)
end
end FFL.FirstOrder.SetTheory

/-! ### RankRecursionHF -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Rank recursion preserves hereditary finiteness when its step does.
The exact history is a native function on V(rank x), which is itself HF
at an HF argument. Its values are HF by native rank induction, including
at internally nonstandard finite ranks. No external recursion is used. -/
theorem rankRecursion_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hStep : ∀ x ∈ cumulativeHierarchy (ω : V), ∀ h ∈ cumulativeHierarchy (ω : V),
      F x h ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    rankRecursion F hF x ∈ cumulativeHierarchy (ω : V) := by
  have hAll : ∀ x : V, True → x ∈ cumulativeHierarchy (ω : V) →
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V) := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun x ↦ x ∈ cumulativeHierarchy (ω : V) →
        rankRecursion F hF x ∈ cumulativeHierarchy (ω : V)) (by zdef)
    intro x _ ih hx
    have hDom := cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx)
    have hHistory := classFunctionRestriction_mem_cumulativeHierarchy_omega
      (rankRecursion F hF) (rankRecursion.definable F hF) hDom (by
        intro y hy
        have hyHF := (cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive
          _ hDom y hy
        exact ih y trivial ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal x)).mp hy) hyHF)
    rw [rankRecursion_eq F hF x]
    exact hStep x hx _ hHistory
  exact hAll x trivial hx

/-- Any HF restriction of a rank-recursive solution with HF values is an
actual HF function graph, whether or not its domain is rank-closed. -/
theorem rankRecursion_restriction_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {A : V} (hA : A ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A ∈
      cumulativeHierarchy (ω : V) :=
  classFunctionRestriction_mem_cumulativeHierarchy_omega (rankRecursion F hF)
    (rankRecursion.definable F hF) hA
    (fun x hx ↦ hValues x ((cumulativeHierarchy_isTransitive IsOrdinal.ω).transitive _ hA x hx))

theorem rankRecursion_history_mem_cumulativeHierarchy_omega (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank x)) ∈ cumulativeHierarchy (ω : V) :=
  rankRecursion_restriction_mem_cumulativeHierarchy_omega F hF hValues
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx))

/-- The canonical stage through succ(rank x) is an HF computation
certificate. A prior HF bound on the solution values suffices; no closure
assumption on the raw totalized step is needed for this conclusion. -/
theorem exists_hf_rankRecursionGraph_of_values (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧
      ⟨x, rankRecursion F hF x⟩ₖ ∈ f := by
  refine ⟨classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
    (cumulativeHierarchy (succ (rank x))), ?_,
    rankRecursion_stage_isRankRecursionGraph F hF x, rankRecursion_stage_pair F hF x⟩
  exact rankRecursion_restriction_mem_cumulativeHierarchy_omega F hF hValues
    (cumulativeHierarchy_mem_cumulativeHierarchy_omega_of_mem_omega
      (ω_succ_closed (rank_mem_omega_of_mem_cumulativeHierarchy_omega hx)))

/-- Stepwise HF preservation supplies an HF certificate at every HF input.
The certificate is an internal set, not an external list of computations. -/
theorem exists_hf_rankRecursionGraph (F : V → V → V)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hStep : ∀ x ∈ cumulativeHierarchy (ω : V), ∀ h ∈ cumulativeHierarchy (ω : V),
      F x h ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧
      ⟨x, rankRecursion F hF x⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values F hF
    (fun _ hy ↦ rankRecursion_mem_cumulativeHierarchy_omega F hF hStep hy) hx

/-- Restricting certificate witnesses to HF preserves the exact graph at
HF inputs. This is not a syntactic boundedness or proof-production claim. -/
theorem rankRecursion_eq_iff_hf (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = rankRecursion F hF x ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_hf_rankRecursionGraph_of_values F hF hValues hx
  · rintro ⟨f, _hf, hGraph, hxy⟩
    exact (rankRecursion_eq_iff F hF x y).mpr ⟨f, hGraph, hxy⟩
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetNegationHF -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The total negation step preserves hereditary finiteness even on
malformed input codes and nonfunctional histories. Total lookups stay HF
without requiring their indices to belong to the history domain. -/
theorem internalSetNegStep_mem_cumulativeHierarchy_omega {p h : V}
    (hp : p ∈ cumulativeHierarchy (ω : V))
    (hh : h ∈ cumulativeHierarchy (ω : V)) :
    internalSetNegStep p h ∈ cumulativeHierarchy (ω : V) := by
  classical
  have hPayload := IsOrdinal.ω.kpair_snd_mem_cumulativeHierarchy hp
  have hValue (x : V) : h ‘ x ∈ cumulativeHierarchy (ω : V) :=
    IsOrdinal.ω.value_mem_cumulativeHierarchy hh x
  unfold internalSetNegStep
  split_ifs
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 1)) hPayload
  · exact isLimitOrdinal_omega.kpair_mem_cumulativeHierarchy
      (mem_cumulativeHierarchy_omega_of_mem_omega (ofNat_mem_ω 0)) hPayload
  · exact internalSetFalsum_mem_cumulativeHierarchy_omega
  · exact internalSetVerum_mem_cumulativeHierarchy_omega
  · exact internalSetOr_mem_cumulativeHierarchy_omega (hValue _) (hValue _)
  · exact internalSetAnd_mem_cumulativeHierarchy_omega (hValue _) (hValue _)
  · exact internalSetExs_mem_cumulativeHierarchy_omega (hValue _)
  · exact internalSetAll_mem_cumulativeHierarchy_omega (hValue _)
  · exact isLimitOrdinal_omega.empty_mem_cumulativeHierarchy

/-- HF preservation is native rank induction through the actual total
negation computation, not external induction on a quoted formula. -/
theorem internalSetNeg_mem_cumulativeHierarchy_omega {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    internalSetNeg p ∈ cumulativeHierarchy (ω : V) :=
  rankRecursion_mem_cumulativeHierarchy_omega internalSetNegStep internalSetNegStep.definable
    (fun _ hx _ hh ↦ internalSetNegStep_mem_cumulativeHierarchy_omega hx hh) hp

/-- The original negation graph admits an actual HF computation
certificate at every HF input, including malformed codes. -/
theorem exists_hf_internalSetNeg_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
      ⟨p, internalSetNeg p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetNegStep internalSetNegStep.definable
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx) hp

theorem internalSetNeg_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetNeg p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
        ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetNegStep internalSetNegStep.definable
    (fun _ hx ↦ internalSetNeg_mem_cumulativeHierarchy_omega hx) hp y

/-- This is an exact finite-witness replacement for the existing fixed
graph at HF arguments. The certificate-checking formula is not thereby
declared syntactically bounded, and no native derivation is produced. -/
theorem eval_internalSetNeg_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetNeg.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetNegStep f ∧
        ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetNeg_eq_iff_hf_certificate hp y
end
end FFL.FirstOrder.SetTheory

/-! ### LocalRecursionCertificates -/

namespace FFL.FirstOrder.SetTheory
section
/-- A fixed local-recursion verifier built from a predecessor relation
and an output-first step graph. The verifier itself contains no rank or
hierarchy construction. No syntactic boundedness is asserted here. -/
def IsLocalRecursionGraph.dfn (ρ : Semisentence ℒₛₑₜ 2)
    (φ : Semisentence ℒₛₑₜ 3) : Semisentence ℒₛₑₜ 1 := f“f.
  !IsFunction.dfn f ∧
    (∀ p ∈ !domain.dfn f, ∀ q, !ρ q p → q ∈ !domain.dfn f) ∧
    ∀ p ∈ !domain.dfn f, !kpair.dfn p (!φ p f) ∈ f”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The step reads only the specified predecessor values of a function
graph. It may otherwise depend on the current native input. -/
def IsPredecessorLocal (R : V → V → Prop) (F : V → V → V) : Prop :=
  ∀ p f g, IsFunction f → IsFunction g →
    (∀ q, R q p → f ‘ q = g ‘ q) → F p f = F p g

/-- A native function graph is closed under its actual dependencies and
obeys the recurrence on the entire graph. Rank appears only in the later
correctness assumptions, not in this certificate predicate. -/
def IsLocalRecursionGraph (R : V → V → Prop) (F : V → V → V) (f : V) : Prop :=
  IsFunction f ∧
    (∀ p ∈ domain f, ∀ q, R q p → q ∈ domain f) ∧
    ∀ p ∈ domain f, ⟨p, F p f⟩ₖ ∈ f

instance IsLocalRecursionGraph.defined (R : V → V → Prop) (F : V → V → V)
    (ρ : Semisentence ℒₛₑₜ 2) (φ : Semisentence ℒₛₑₜ 3)
    [hR : ℒₛₑₜ-relation[V] R via ρ] [hF : ℒₛₑₜ-function₂[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsLocalRecursionGraph R F) via IsLocalRecursionGraph.dfn ρ φ :=
  ⟨fun v ↦ by simp [IsLocalRecursionGraph.dfn, IsLocalRecursionGraph]⟩

instance IsLocalRecursionGraph.definable (R : V → V → Prop) (F : V → V → V)
    [hR : ℒₛₑₜ-relation[V] R] [hF : ℒₛₑₜ-function₂[V] F] :
    ℒₛₑₜ-predicate[V] (IsLocalRecursionGraph R F) := by
  unfold IsLocalRecursionGraph
  zdef

/-- Rank closure of the certificate domain implies ordinary membership
transitivity. No definability or locality assumption on the step is needed. -/
theorem IsRankRecursionGraph.domain_isTransitive
    {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f) :
    IsTransitive (domain f) := by
  refine ⟨?_⟩
  intro p hp q hq
  exact hf.2.1 p hp q
    ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (rank_lt_of_mem hq))

/-- Every locally certified lookup agrees with the unchanged global
rank-recursive solution. The proof uses native definable rank induction,
not external well-foundedness or standardness of the certificate. -/
theorem IsLocalRecursionGraph.value_eq_rankRecursion
    {R : V → V → Prop} {F : V → V → V} {f p : V}
    (hf : IsLocalRecursionGraph R F f)
    (hR : ℒₛₑₜ-relation[V] R) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hp : p ∈ domain f) : f ‘ p = rankRecursion F hF p := by
  have := hR
  have := hF
  have hAll : ∀ p : V, True → ∀ f, IsLocalRecursionGraph R F f →
      p ∈ domain f → f ‘ p = rankRecursion F hF p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ ∀ f, IsLocalRecursionGraph R F f →
        p ∈ domain f → f ‘ p = rankRecursion F hF p) (by zdef)
    intro p _ ih f hf hp
    let history := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank p))
    have hAgree : F p f = F p history := by
      apply hLocal p f history hf.1 (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      exact (ih q trivial (hRank q p hqp) f hf (hf.2.1 p hp q hqp)).trans
        (rankRecursion_history_value F hF (hRank q p hqp)).symm
    calc
      f ‘ p = F p f := value_eq_of_kpair_mem hf.1.mem_function (hf.2.2 p hp)
      _ = F p history := hAgree
      _ = rankRecursion F hF p := (rankRecursion_eq F hF p).symm
  exact hAll p trivial f hf hp

theorem IsLocalRecursionGraph.pair_eq_rankRecursion
    {R : V → V → Prop} {F : V → V → V} {f p y : V}
    (hf : IsLocalRecursionGraph R F f)
    (hR : ℒₛₑₜ-relation[V] R) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hpy : ⟨p, y⟩ₖ ∈ f) : y = rankRecursion F hF p :=
  (value_eq_of_kpair_mem hf.1.mem_function hpy).symm.trans
    (hf.value_eq_rankRecursion hR hF hRank hLocal (mem_domain_of_kpair_mem hpy))

/-- A rank-closed certificate is also a local certificate whenever the
step reads only rank-decreasing dependencies. The local verifier forgets
the stronger rank-closure information rather than checking rank itself. -/
theorem IsRankRecursionGraph.to_local
    {R : V → V → Prop} {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F) :
    IsLocalRecursionGraph R F f := by
  have := hf.1
  refine ⟨hf.1, ?_, ?_⟩
  · intro p hp q hqp
    exact hf.2.1 p hp q
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank q p hqp))
  · intro p hp
    have hAgree : F p f = F p (f ↾ (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ hf.1 (IsFunction.restrict _ _)
      intro q hqp
      have hq : q ∈ cumulativeHierarchy (rank p) :=
        (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank q p hqp)
      obtain ⟨y, hqy⟩ := mem_domain_iff.mp (hf.2.1 p hp q hq)
      exact (value_eq_of_kpair_mem hf.1.mem_function hqy).trans
        (value_eq_of_kpair_mem (IsFunction.restrict f (cumulativeHierarchy (rank p))).mem_function
          (kpair_mem_restrict_iff.mpr ⟨hqy, hq⟩)).symm
    rw [hAgree]
    exact hf.2.2 p hp

/-- The actual solution may be restricted to a sparse dependency-closed
domain. Unlike a rank certificate, this domain need not contain unrelated
objects of lower rank. -/
theorem rankRecursion_restriction_isLocalRecursionGraph (R : V → V → Prop)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (A : V) (hA : ∀ p ∈ A, ∀ q, R q p → q ∈ A) :
    IsLocalRecursionGraph R F
      (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A) := by
  let f := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF) A
  refine ⟨classFunctionRestriction.isFunction _ _ _, ?_, ?_⟩
  · simpa only [domain_classFunctionRestriction] using hA
  · intro p hp
    have hpA : p ∈ A := by simpa only [domain_classFunctionRestriction] using hp
    have hAgree : F p f = F p
        (classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
          (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ (classFunctionRestriction.isFunction _ _ _)
        (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      have hValue : f ‘ q = rankRecursion F hF q :=
        value_eq_of_kpair_mem (IsFunction.mem_function f)
          (kpair_mem_classFunctionRestriction.mpr ⟨hA p hpA q hqp, rfl⟩)
      exact hValue.trans (rankRecursion_history_value F hF (hRank q p hqp)).symm
    apply kpair_mem_classFunctionRestriction.mpr
    exact ⟨hpA, hAgree.trans (rankRecursion_eq F hF p).symm⟩

theorem exists_localRecursionGraph (R : V → V → Prop) (F : V → V → V)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hF : ℒₛₑₜ-function₂[V] F) (x : V) :
    ∃ f, IsLocalRecursionGraph R F f ∧ ⟨x, rankRecursion F hF x⟩ₖ ∈ f :=
  ⟨_, (rankRecursion_stage_isRankRecursionGraph F hF x).to_local hRank hLocal,
    rankRecursion_stage_pair F hF x⟩

theorem rankRecursion_eq_iff_local (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F) (x y : V) :
    y = rankRecursion F hF x ↔ ∃ f, IsLocalRecursionGraph R F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_localRecursionGraph R F hRank hLocal hF x
  · rintro ⟨f, hf, hxy⟩
    exact hf.pair_eq_rankRecursion hR hF hRank hLocal hxy

/-- HF inputs and HF solution values supply actual HF local certificates.
This statement does not require the raw total step to preserve HF for
every malformed history, and makes no syntactic boundedness claim. -/
theorem exists_hf_localRecursionGraph_of_values (R : V → V → Prop) (F : V → V → V)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hF : ℒₛₑₜ-function₂[V] F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsLocalRecursionGraph R F f ∧
      ⟨x, rankRecursion F hF x⟩ₖ ∈ f := by
  obtain ⟨f, hfHF, hf, hxg⟩ := exists_hf_rankRecursionGraph_of_values F hF hValues hx
  exact ⟨f, hfHF, hf.to_local hRank hLocal, hxg⟩

theorem rankRecursion_eq_iff_hf_local (R : V → V → Prop) (hR : ℒₛₑₜ-relation[V] R)
    (F : V → V → V) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ q p, R q p → rank q ∈ rank p) (hLocal : IsPredecessorLocal R F)
    (hValues : ∀ x ∈ cumulativeHierarchy (ω : V),
      rankRecursion F hF x ∈ cumulativeHierarchy (ω : V))
    {x : V} (hx : x ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = rankRecursion F hF x ↔
      ∃ f ∈ cumulativeHierarchy (ω : V), IsLocalRecursionGraph R F f ∧ ⟨x, y⟩ₖ ∈ f := by
  constructor
  · rintro rfl
    exact exists_hf_localRecursionGraph_of_values R F hRank hLocal hF hValues hx
  · rintro ⟨f, _hfHF, hf, hxy⟩
    exact hf.pair_eq_rankRecursion hR hF hRank hLocal hxy
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetSyntaxHFCertificates -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Raw total name compilers return HF formula codes, even when their
input is not a valid presentation. This does not identify names with
the values of malformed raw inputs. -/
theorem internalSetCodeName_mem_cumulativeHierarchy_omega (p : V) :
    internalSetCodeName p ∈ cumulativeHierarchy (ω : V) :=
  (internalSetCodeName_formula p).mem_cumulativeHierarchy_omega_of_free_codes
    (fun _ h ↦ (not_mem_empty h).elim)

theorem internalSetHFName_mem_cumulativeHierarchy_omega (c : V) :
    internalSetHFName c ∈ cumulativeHierarchy (ω : V) :=
  (internalSetHFName_formula c).mem_cumulativeHierarchy_omega_of_free_codes
    (fun _ h ↦ (not_mem_empty h).elim)

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetHFDecode_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFDecodeStep f ∧
      ⟨p, internalSetHFDecode p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFDecode_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetHFDecodeStep f ∧ ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFDecode.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetHFDecodeStep f ∧ ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetHFDecode_eq_iff_hf_certificate hp y

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetHFName_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetHFNameStep f ∧
      ⟨p, internalSetHFName p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetHFNameStep internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFName_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetHFNameStep f ∧ ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetHFNameStep internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetHFName_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetHFNameStep f ∧ ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetHFName_eq_iff_hf_certificate hp y

/-- An HF native input has an actual HF computation graph for the
unchanged rank-recursive operation. No external trace is substituted. -/
theorem exists_hf_internalSetCodeName_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V), IsRankRecursionGraph internalSetCodeNameStep f ∧
      ⟨p, internalSetCodeName p⟩ₖ ∈ f :=
  exists_hf_rankRecursionGraph_of_values internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun x _hx ↦ internalSetCodeName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetCodeName_eq_iff_hf_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetCodeName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetCodeNameStep f ∧ ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf internalSetCodeNameStep internalSetCodeNameStep.definable
    (fun x _hx ↦ internalSetCodeName_mem_cumulativeHierarchy_omega x) hp y

/-- Exact HF-witness replacement for the existing fixed graph at HF
inputs. This does not assert that the verifier is bounded syntax, or
that evaluation of the graph produces a native proof. -/
theorem eval_internalSetCodeName_dfn_iff_hf_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetCodeName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsRankRecursionGraph internalSetCodeNameStep f ∧ ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetCodeName_eq_iff_hf_certificate hp y
end
end FFL.FirstOrder.SetTheory

/-! ### IndexedLocalRecursionCertificates -/

namespace FFL.FirstOrder.SetTheory
section
/-- A local two-level verifier. Its first coordinate is the recursive node;
the second is an arbitrary index and is not required to decrease. -/
def IsIndexedLocalRecursionGraph.dfn (ρ : Semisentence ℒₛₑₜ 4)
    (φ : Semisentence ℒₛₑₜ 4) : Semisentence ℒₛₑₜ 1 := f“h.
  !IsFunction.dfn h ∧ ∀ p ∈ !domain.dfn h,
    !IsFunction.dfn (!value.dfn h p) ∧ ∀ k ∈ !domain.dfn (!value.dfn h p),
      (∀ q l, !ρ q l p k →
        q ∈ !domain.dfn h ∧ l ∈ !domain.dfn (!value.dfn h q)) ∧
      !kpair.dfn k (!φ p h k) ∈ !value.dfn h p”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Locality involves only the node/index pairs actually read by a step.
No functionhood of the supplied raw histories is assumed. -/
def IsIndexedPredecessorLocal (R : V → V → V → V → Prop)
    (F : V → V → V → V) : Prop :=
  ∀ p k h g, (∀ q l, R q l p k → (h ‘ q) ‘ l = (g ‘ q) ‘ l) →
    F p h k = F p g k

/-- A sparse history is a function of nodes whose values are functions of
indices. Only stored node/index pairs must be dependency-closed and obey
the recurrence. No rank or hierarchy occurs in this predicate. -/
def IsIndexedLocalRecursionGraph (R : V → V → V → V → Prop)
    (F : V → V → V → V) (h : V) : Prop :=
  IsFunction h ∧ ∀ p ∈ domain h, IsFunction (h ‘ p) ∧
    ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → q ∈ domain h ∧ l ∈ domain (h ‘ q)) ∧
      ⟨k, F p h k⟩ₖ ∈ h ‘ p

instance IsIndexedLocalRecursionGraph.defined
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (ρ : Semisentence ℒₛₑₜ 4) (φ : Semisentence ℒₛₑₜ 4)
    [hR : ℒₛₑₜ-relation₄[V] R via ρ] [hF : ℒₛₑₜ-function₃[V] F via φ] :
    ℒₛₑₜ-predicate[V] (IsIndexedLocalRecursionGraph R F)
      via IsIndexedLocalRecursionGraph.dfn ρ φ :=
  ⟨fun v ↦ by simp [IsIndexedLocalRecursionGraph.dfn, IsIndexedLocalRecursionGraph]⟩

instance IsIndexedLocalRecursionGraph.definable
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    [hR : ℒₛₑₜ-relation₄[V] R] [hF : ℒₛₑₜ-function₃[V] F] :
    ℒₛₑₜ-predicate[V] (IsIndexedLocalRecursionGraph R F) := by
  unfold IsIndexedLocalRecursionGraph
  zdef

/-- Native rank induction is on the first coordinate alone, while its
induction predicate quantifies over every stored index. Rank decrease and
the reference recurrence need hold only at actual certificate nodes. -/
theorem IsIndexedLocalRecursionGraph.value_eq
    {R : V → V → V → V → Prop} {F : V → V → V → V} {h p k : V}
    (hh : IsIndexedLocalRecursionGraph R F h)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G)
    (hRank : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p), ∀ q l,
      R q l p k → rank q ∈ rank p)
    (hRec : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hp : p ∈ domain h) (hk : k ∈ domain (h ‘ p)) :
    (h ‘ p) ‘ k = G p k := by
  have := hG
  have hAll : ∀ p : V, True → p ∈ domain h →
      ∀ k ∈ domain (h ‘ p), (h ‘ p) ‘ k = G p k := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ domain h → ∀ k ∈ domain (h ‘ p), (h ‘ p) ‘ k = G p k)
      (by zdef)
    intro p _ ih hp k hk
    have hAgree : ∀ q l, R q l p k → (h ‘ q) ‘ l = G q l := by
      intro q l hRead
      obtain ⟨hq, hl⟩ := (hh.2 p hp).2 k hk |>.1 q l hRead
      exact ih q trivial (hRank p hp k hk q l hRead) hq l hl
    exact (value_eq_of_kpair_mem (hh.2 p hp).1.mem_function
      ((hh.2 p hp).2 k hk).2).trans (hRec p hp k hk hAgree).symm
  exact hAll p trivial hp k hk

/-- Requested results occur as genuine outer and inner graph rows, not
only as values of a totalized lookup at possibly absent arguments. -/
theorem IsIndexedLocalRecursionGraph.row_pair_eq
    {R : V → V → V → V → Prop} {F : V → V → V → V} {h p k r y : V}
    (hh : IsIndexedLocalRecursionGraph R F h)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G)
    (hRank : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p), ∀ q l,
      R q l p k → rank q ∈ rank p)
    (hRec : ∀ p ∈ domain h, ∀ k ∈ domain (h ‘ p),
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hpr : ⟨p, r⟩ₖ ∈ h) (hky : ⟨k, y⟩ₖ ∈ r) : y = G p k := by
  have hp := mem_domain_of_kpair_mem hpr
  have hr : h ‘ p = r := value_eq_of_kpair_mem hh.1.mem_function hpr
  have hky' : ⟨k, y⟩ₖ ∈ h ‘ p := hr.symm ▸ hky
  exact (value_eq_of_kpair_mem (hh.2 p hp).1.mem_function hky').symm.trans
    (hh.value_eq G hG hRank hRec hp (mem_domain_of_kpair_mem hky'))

/-- The indices requested of a node by an arbitrary native relation D.
Junk elements of D do not create requested pairs. -/
noncomputable def indexedLocalRecursionFiber (D p : V) : V := {k ∈ range D ; ⟨p, k⟩ₖ ∈ D}

instance indexedLocalRecursionFiber.definable :
    ℒₛₑₜ-function₂[V] (indexedLocalRecursionFiber : V → V → V) := by
  have he : (fun z D p : V ↦ z = indexedLocalRecursionFiber D p) =
      (fun z D p : V ↦ ∀ k, k ∈ z ↔ k ∈ range D ∧ ⟨p, k⟩ₖ ∈ D) := by
    funext z D p
    exact propext (by simp only [mem_ext_iff, indexedLocalRecursionFiber, mem_sep_iff])
  change ℒₛₑₜ-relation₃[V] (fun z D p : V ↦ z = indexedLocalRecursionFiber D p)
  rw [he]
  zdef

@[simp] theorem mem_indexedLocalRecursionFiber {D p k : V} :
    k ∈ indexedLocalRecursionFiber D p ↔ ⟨p, k⟩ₖ ∈ D := by
  simp only [indexedLocalRecursionFiber, mem_sep_iff]
  exact ⟨And.right, fun h ↦ ⟨mem_range_of_kpair_mem h, h⟩⟩

/-- A requested row of a definable two-argument reference function. -/
noncomputable def indexedLocalRecursionRow (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D p : V) : V :=
  classFunctionRestriction (G p) (by have := hG; zdef)
    (indexedLocalRecursionFiber D p)

@[simp] theorem mem_indexedLocalRecursionRow {G : V → V → V}
    {hG : ℒₛₑₜ-function₂[V] G} {D p z : V} :
    z ∈ indexedLocalRecursionRow G hG D p ↔
      ∃ k, ⟨p, k⟩ₖ ∈ D ∧ z = ⟨k, G p k⟩ₖ := by
  simp [indexedLocalRecursionRow, mem_classFunctionRestriction]

instance indexedLocalRecursionRow.definable (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) :
    ℒₛₑₜ-function₂[V] (indexedLocalRecursionRow G hG) := by
  have := hG
  have he : (fun r D p : V ↦ r = indexedLocalRecursionRow G hG D p) =
      (fun r D p : V ↦ ∀ z, z ∈ r ↔
        ∃ k, ⟨p, k⟩ₖ ∈ D ∧ z = ⟨k, G p k⟩ₖ) := by
    funext r D p
    exact propext (by simp only [mem_ext_iff, mem_indexedLocalRecursionRow])
  change ℒₛₑₜ-relation₃[V] (fun r D p : V ↦ r = indexedLocalRecursionRow G hG D p)
  rw [he]
  zdef

/-- The actual reference values restricted to precisely the requested
node/index relation. The outer domain is domain D and each inner domain is
the corresponding fiber; no complete omega-indexed table is collected. -/
noncomputable def indexedLocalRecursionRestriction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) : V :=
  classFunctionRestriction (indexedLocalRecursionRow G hG D)
    (by have := indexedLocalRecursionRow.definable G hG; zdef) (domain D)

theorem indexedLocalRecursionRestriction_isFunction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) :
    IsFunction (indexedLocalRecursionRestriction G hG D) :=
  classFunctionRestriction.isFunction _ _ _

@[simp] theorem indexedLocalRecursionRestriction_domain (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) (D : V) :
    domain (indexedLocalRecursionRestriction G hG D) = domain D :=
  domain_classFunctionRestriction _ _ _

theorem indexedLocalRecursionRestriction_row (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    (indexedLocalRecursionRestriction G hG D) ‘ p = indexedLocalRecursionRow G hG D p :=
  value_eq_of_kpair_mem (indexedLocalRecursionRestriction_isFunction G hG D).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨hp, rfl⟩)

theorem indexedLocalRecursionRestriction_row_isFunction (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    IsFunction ((indexedLocalRecursionRestriction G hG D) ‘ p) := by
  rw [indexedLocalRecursionRestriction_row G hG hp]
  exact classFunctionRestriction.isFunction _ _ _

theorem indexedLocalRecursionRestriction_row_domain (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p : V} (hp : p ∈ domain D) :
    domain ((indexedLocalRecursionRestriction G hG D) ‘ p) = indexedLocalRecursionFiber D p := by
  rw [indexedLocalRecursionRestriction_row G hG hp]
  exact domain_classFunctionRestriction _ _ _

theorem indexedLocalRecursionRestriction_value (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p k : V} (hpk : ⟨p, k⟩ₖ ∈ D) :
    ((indexedLocalRecursionRestriction G hG D) ‘ p) ‘ k = G p k := by
  rw [indexedLocalRecursionRestriction_row G hG (mem_domain_of_kpair_mem hpk)]
  exact value_eq_of_kpair_mem (classFunctionRestriction.isFunction _ _ _).mem_function
    (kpair_mem_classFunctionRestriction.mpr ⟨mem_indexedLocalRecursionFiber.mpr hpk, rfl⟩)

theorem indexedLocalRecursionRestriction_pair (G : V → V → V)
    (hG : ℒₛₑₜ-function₂[V] G) {D p k : V} (hpk : ⟨p, k⟩ₖ ∈ D) :
    ∃ r, ⟨p, r⟩ₖ ∈ indexedLocalRecursionRestriction G hG D ∧ ⟨k, G p k⟩ₖ ∈ r := by
  refine ⟨indexedLocalRecursionRow G hG D p, ?_, ?_⟩
  · exact kpair_mem_classFunctionRestriction.mpr ⟨mem_domain_of_kpair_mem hpk, rfl⟩
  · exact kpair_mem_classFunctionRestriction.mpr ⟨mem_indexedLocalRecursionFiber.mpr hpk, rfl⟩

/-- Any supplied dependency-closed requested domain yields a genuine
two-level certificate. Closure is a property of pairs, not packed rank. -/
theorem indexedLocalRecursionRestriction_isGraph
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) (D : V)
    (hClosed : ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ q l, R q l p k → ⟨q, l⟩ₖ ∈ D)
    (hRec : ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ h,
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k) :
    IsIndexedLocalRecursionGraph R F (indexedLocalRecursionRestriction G hG D) := by
  let h := indexedLocalRecursionRestriction G hG D
  refine ⟨indexedLocalRecursionRestriction_isFunction G hG D, ?_⟩
  intro p hp
  have hpD : p ∈ domain D := by simpa only [h, indexedLocalRecursionRestriction_domain] using hp
  refine ⟨indexedLocalRecursionRestriction_row_isFunction G hG hpD, ?_⟩
  intro k hk
  have hpk : ⟨p, k⟩ₖ ∈ D := mem_indexedLocalRecursionFiber.mp
    (indexedLocalRecursionRestriction_row_domain G hG hpD ▸ hk)
  refine ⟨?_, ?_⟩
  · intro q l hRead
    have hql := hClosed p k hpk q l hRead
    refine ⟨?_, ?_⟩
    · simpa only [h, indexedLocalRecursionRestriction_domain] using mem_domain_of_kpair_mem hql
    · rw [indexedLocalRecursionRestriction_row_domain G hG (mem_domain_of_kpair_mem hql)]
      exact mem_indexedLocalRecursionFiber.mpr hql
  · have hAgree : ∀ q l, R q l p k → (h ‘ q) ‘ l = G q l :=
      fun q l hRead ↦ indexedLocalRecursionRestriction_value G hG (hClosed p k hpk q l hRead)
    have hValue := hRec p k hpk h hAgree
    rw [indexedLocalRecursionRestriction_row G hG hpD]
    exact kpair_mem_classFunctionRestriction.mpr
      ⟨mem_indexedLocalRecursionFiber.mpr hpk, hValue.symm⟩

/-- Pointwise HF values on an HF requested pair relation give an HF
nested history. Native finite-domain bounds supply both row graphs and
the outer graph, without selecting witnesses or enumerating the domain. -/
theorem indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) {D : V}
    (hD : D ∈ cumulativeHierarchy (ω : V))
    (hValues : ∀ p k, ⟨p, k⟩ₖ ∈ D → G p k ∈ cumulativeHierarchy (ω : V)) :
    indexedLocalRecursionRestriction G hG D ∈ cumulativeHierarchy (ω : V) := by
  apply classFunctionRestriction_mem_cumulativeHierarchy_omega
  · exact IsOrdinal.ω.domain_mem_cumulativeHierarchy hD
  · intro p _hp
    apply classFunctionRestriction_mem_cumulativeHierarchy_omega
    · exact isLimitOrdinal_omega.mem_cumulativeHierarchy_of_subset
        (IsOrdinal.ω.range_mem_cumulativeHierarchy hD) sep_subset
    · intro k hk
      exact hValues p k (mem_indexedLocalRecursionFiber.mp hk)

/-- HF extraction is conditional only on a supplied HF dependency-closed
pair domain and pointwise HF values there. Its requested result is stored
as actual outer and inner graph rows. -/
theorem exists_hf_indexedLocalRecursionGraph
    (R : V → V → V → V → Prop) (F : V → V → V → V)
    (G : V → V → V) (hG : ℒₛₑₜ-function₂[V] G) {D p k : V}
    (hD : D ∈ cumulativeHierarchy (ω : V))
    (hClosed : ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ q l, R q l p k → ⟨q, l⟩ₖ ∈ D)
    (hRec : ∀ p k, ⟨p, k⟩ₖ ∈ D → ∀ h,
      (∀ q l, R q l p k → (h ‘ q) ‘ l = G q l) → G p k = F p h k)
    (hValues : ∀ p k, ⟨p, k⟩ₖ ∈ D → G p k ∈ cumulativeHierarchy (ω : V))
    (hpk : ⟨p, k⟩ₖ ∈ D) :
    ∃ h ∈ cumulativeHierarchy (ω : V), IsIndexedLocalRecursionGraph R F h ∧
      ∃ r, ⟨p, r⟩ₖ ∈ h ∧ ⟨k, G p k⟩ₖ ∈ r :=
  ⟨_, indexedLocalRecursionRestriction_mem_cumulativeHierarchy_omega G hG hD hValues,
    indexedLocalRecursionRestriction_isGraph R F G hG D hClosed hRec,
    indexedLocalRecursionRestriction_pair G hG hpk⟩
end
end FFL.FirstOrder.SetTheory

/-! ### LocalRecursionOnSupport -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Local certificate soundness needs decreasing ranks only at nodes in
the supplied graph's domain. No global rank decrease, definability of R,
external well-foundedness or standardness of the support is assumed. -/
theorem IsLocalRecursionGraph.value_eq_rankRecursion_on
    {R : V → V → Prop} {F : V → V → V} {f p : V}
    (hf : IsLocalRecursionGraph R F f) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) (hp : p ∈ domain f) :
    f ‘ p = rankRecursion F hF p := by
  have hAll : ∀ p : V, True → p ∈ domain f → f ‘ p = rankRecursion F hF p := by
    apply classRelation_induction (fun _ : V ↦ True) rankPrecedes
      rankTrueClass_definable rankPrecedes.definable rankPrecedes_isWellFoundedClassRelation
      (fun p ↦ p ∈ domain f → f ‘ p = rankRecursion F hF p) (by zdef)
    intro p _ ih hp
    let history := classFunctionRestriction (rankRecursion F hF) (rankRecursion.definable F hF)
      (cumulativeHierarchy (rank p))
    have hAgree : F p f = F p history := by
      apply hLocal p f history hf.1 (classFunctionRestriction.isFunction _ _ _)
      intro q hqp
      exact (ih q trivial (hRank p hp q hqp) (hf.2.1 p hp q hqp)).trans
        (rankRecursion_history_value F hF (hRank p hp q hqp)).symm
    calc
      f ‘ p = F p f := value_eq_of_kpair_mem hf.1.mem_function (hf.2.2 p hp)
      _ = F p history := hAgree
      _ = rankRecursion F hF p := (rankRecursion_eq F hF p).symm
  exact hAll p trivial hp

theorem IsLocalRecursionGraph.pair_eq_rankRecursion_on
    {R : V → V → Prop} {F : V → V → V} {f p y : V}
    (hf : IsLocalRecursionGraph R F f) (hF : ℒₛₑₜ-function₂[V] F)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) (hpy : ⟨p, y⟩ₖ ∈ f) :
    y = rankRecursion F hF p :=
  (value_eq_of_kpair_mem hf.1.mem_function hpy).symm.trans
    (hf.value_eq_rankRecursion_on hF hRank hLocal (mem_domain_of_kpair_mem hpy))

/-- Converting a rank certificate to a local one likewise needs rank
decrease only at the actual certificate nodes. This supports raw programs
whose reads decrease on HF inputs but not on arbitrary infinite sets. -/
theorem IsRankRecursionGraph.to_local_on
    {R : V → V → Prop} {F : V → V → V} {f : V} (hf : IsRankRecursionGraph F f)
    (hRank : ∀ p ∈ domain f, ∀ q, R q p → rank q ∈ rank p)
    (hLocal : IsPredecessorLocal R F) : IsLocalRecursionGraph R F f := by
  have := hf.1
  refine ⟨hf.1, ?_, ?_⟩
  · intro p hp q hqp
    exact hf.2.1 p hp q
      ((mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank p hp q hqp))
  · intro p hp
    have hAgree : F p f = F p (f ↾ (cumulativeHierarchy (rank p))) := by
      apply hLocal p f _ hf.1 (IsFunction.restrict _ _)
      intro q hqp
      have hq : q ∈ cumulativeHierarchy (rank p) :=
        (mem_cumulativeHierarchy_iff_rank_lt (rank_isOrdinal p)).mpr (hRank p hp q hqp)
      obtain ⟨y, hqy⟩ := mem_domain_iff.mp (hf.2.1 p hp q hq)
      exact (value_eq_of_kpair_mem hf.1.mem_function hqy).trans
        (value_eq_of_kpair_mem (IsFunction.restrict f (cumulativeHierarchy (rank p))).mem_function
          (kpair_mem_restrict_iff.mpr ⟨hqy, hq⟩)).symm
    rw [hAgree]
    exact hf.2.2 p hp
end
end FFL.FirstOrder.SetTheory

/-! ### InternalSetPairRecursion -/

namespace FFL.FirstOrder.SetTheory
section
/-- The two immediate components of an actual Kuratowski pair. Nonpair
raw inputs have no children. This relation is not a syntax recognizer. -/
def internalSetPairChild.dfn : Semisentence ℒₛₑₜ 2 := f“q p.
  ∃ a b, !kpair.dfn p a b ∧ (q = a ∨ q = b)”

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def internalSetPairChild (q p : V) : Prop :=
  ∃ a b, p = ⟨a, b⟩ₖ ∧ (q = a ∨ q = b)

instance internalSetPairChild.defined :
    ℒₛₑₜ-relation[V] internalSetPairChild via internalSetPairChild.dfn :=
  ⟨fun v ↦ by simp [internalSetPairChild.dfn, internalSetPairChild]⟩

instance internalSetPairChild.definable : ℒₛₑₜ-relation[V] internalSetPairChild :=
  internalSetPairChild.defined.to_definable

@[simp] theorem internalSetPairChild_kpair_left (a b : V) :
    internalSetPairChild a ⟨a, b⟩ₖ := ⟨a, b, rfl, Or.inl rfl⟩

@[simp] theorem internalSetPairChild_kpair_right (a b : V) :
    internalSetPairChild b ⟨a, b⟩ₖ := ⟨a, b, rfl, Or.inr rfl⟩

@[simp] theorem internalSetPairChild_kpair_iff {q a b : V} :
    internalSetPairChild q ⟨a, b⟩ₖ ↔ q = a ∨ q = b := by
  constructor
  · rintro ⟨x, y, h, hq⟩
    obtain ⟨rfl, rfl⟩ := kpair_iff.mp h
    exact hq
  · intro h
    exact ⟨a, b, rfl, h⟩

theorem not_internalSetPairChild_of_not_pair {q p : V} (hp : ¬ IsKPair p) :
    ¬ internalSetPairChild q p := by
  rintro ⟨a, b, hpab, _⟩
  exact hp ⟨a, b, hpab⟩

theorem internalSetPairChild_rank_lt {q p : V} (h : internalSetPairChild q p) :
    rank q ∈ rank p := by
  obtain ⟨a, b, rfl, h⟩ := h
  rcases h with hqa | hqb
  · rw [hqa]
    exact rank_lt_kpair_left a b
  · rw [hqb]
    exact rank_lt_kpair_right a b

/-- The decoder step inspects history only at its actual pair children.
The histories are arbitrary raw sets; functionhood is not required. -/
theorem internalSetHFDecodeStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetPairChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetHFDecodeStep p h₁ = internalSetHFDecodeStep p h₂ := by
  classical
  by_cases hp : IsKPair p
  · obtain ⟨a, b, rfl⟩ := hp
    simp only [internalSetHFDecodeStep, isKPair_kpair, ite_true,
      kpair.π₁_kpair, kpair.π₂_kpair]
    rw [hAgree a (internalSetPairChild_kpair_left a b),
      hAgree b (internalSetPairChild_kpair_right a b)]
  · simp [internalSetHFDecodeStep, hp]

/-- The insertion-name compiler has the same local dependency relation,
including the unchanged empty-name default on every nonpair raw input. -/
theorem internalSetHFNameStep_local {p h₁ h₂ : V}
    (hAgree : ∀ q, internalSetPairChild q p → h₁ ‘ q = h₂ ‘ q) :
    internalSetHFNameStep p h₁ = internalSetHFNameStep p h₂ := by
  classical
  by_cases hp : IsKPair p
  · obtain ⟨a, b, rfl⟩ := hp
    simp only [internalSetHFNameStep, isKPair_kpair, ite_true,
      kpair.π₁_kpair, kpair.π₂_kpair]
    rw [hAgree a (internalSetPairChild_kpair_left a b),
      hAgree b (internalSetPairChild_kpair_right a b)]
  · simp [internalSetHFNameStep, hp]

theorem internalSetHFDecodeStep_isPredecessorLocal :
    IsPredecessorLocal internalSetPairChild (internalSetHFDecodeStep : V → V → V) := by
  intro p f g _ _ hAgree
  exact internalSetHFDecodeStep_local hAgree

theorem internalSetHFNameStep_isPredecessorLocal :
    IsPredecessorLocal internalSetPairChild (internalSetHFNameStep : V → V → V) := by
  intro p f g _ _ hAgree
  exact internalSetHFNameStep_local hAgree

/-- At HF inputs an HF local graph suffices: its domain need only be
closed under the two actual pair children, not all lower-rank sets. -/
theorem exists_hf_internalSetHFDecode_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V),
      IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧
      ⟨p, internalSetHFDecode p⟩ₖ ∈ f :=
  exists_hf_localRecursionGraph_of_values internalSetPairChild internalSetHFDecodeStep
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFDecodeStep_isPredecessorLocal internalSetHFDecodeStep.definable
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFDecode_eq_iff_hf_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFDecode p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧ ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf_local internalSetPairChild internalSetPairChild.definable
    internalSetHFDecodeStep internalSetHFDecodeStep.definable
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFDecodeStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFDecode_mem_cumulativeHierarchy_omega x) hp y

/-- This bridges the original fixed graph to a rank-free local graph
predicate. It does not yet assert membership-bounded syntax. -/
theorem eval_internalSetHFDecode_dfn_iff_hf_local_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFDecode.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFDecodeStep f ∧ ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetHFDecode_eq_iff_hf_local_certificate hp y

theorem exists_hf_internalSetHFName_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    ∃ f ∈ cumulativeHierarchy (ω : V),
      IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧
      ⟨p, internalSetHFName p⟩ₖ ∈ f :=
  exists_hf_localRecursionGraph_of_values internalSetPairChild internalSetHFNameStep
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFNameStep_isPredecessorLocal internalSetHFNameStep.definable
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp

theorem internalSetHFName_eq_iff_hf_local_certificate {p : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) (y : V) :
    y = internalSetHFName p ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧ ⟨p, y⟩ₖ ∈ f :=
  rankRecursion_eq_iff_hf_local internalSetPairChild internalSetPairChild.definable
    internalSetHFNameStep internalSetHFNameStep.definable
    (fun _ _ h ↦ internalSetPairChild_rank_lt h)
    internalSetHFNameStep_isPredecessorLocal
    (fun x _hx ↦ internalSetHFName_mem_cumulativeHierarchy_omega x) hp y

theorem eval_internalSetHFName_dfn_iff_hf_local_certificate {p y : V}
    (hp : p ∈ cumulativeHierarchy (ω : V)) :
    V ⊧/![y, p] internalSetHFName.dfn ↔
      ∃ f ∈ cumulativeHierarchy (ω : V),
        IsLocalRecursionGraph internalSetPairChild internalSetHFNameStep f ∧ ⟨p, y⟩ₖ ∈ f := by
  simpa using internalSetHFName_eq_iff_hf_local_certificate hp y
end
end FFL.FirstOrder.SetTheory
