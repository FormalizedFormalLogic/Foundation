module

public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Functions
public import Foundation.FirstOrder.Arithmetic.TA.Basic

/-!
# Induction and least number schemata of Arithmetic

The plain schemata are taken over prenex formulas `ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n`, the `⁺` ones
over the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ n`.

## References

- [HP98, §I.2(a), I.2.3]
- [Bus98, p. 85]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Bounding (HierarchySymbol)
open scoped FFL.FirstOrder.Arithmetic

variable {Γ : Polarity} {n m : ℕ}

section axioms

/-! ### Axiom formulas -/

variable {L : Language} [L.ORing] {ξ : Type*} [DecidableEq ξ]

def succInd {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  “!φ 0 → (∀ x, !φ x → !φ (x + 1)) → ∀ x, !φ x”

def orderInd {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  “(∀ x, (∀ y < x, !φ y) → !φ x) → ∀ x, !φ x”

def leastNumber {ξ} (φ : Semiformula L ξ 1) : Formula L ξ :=
  “(∃ x, !φ x) → ∃ z, !φ z ∧ ∀ x < z, ¬!φ x”

def collectionAxiom {ξ} (φ : Semiformula L ξ 2) : Formula L ξ :=
  “∀ a, (∀ x < a, ∃ y, !φ x y) → ∃ b, ∀ x < a, ∃ y < b, !φ x y”

/-! ### Induction schemata -/

variable (L)

def InductionScheme (Γ : Semiformula L ℕ 1 → Prop) : Theory L :=
  { ψ | ∃ φ : Semiformula L ℕ 1, Γ φ ∧ ψ = .univCl (succInd φ) }

abbrev IOpen : ArithmeticTheory := 𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ Semiformula.Open

notation "𝗜𝗢𝗽𝗲𝗻" => IOpen

abbrev InductionOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n)

prefix:max "𝗜𝗡𝗗 " => InductionOnPrenexHierarchy

abbrev ISigma (n : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗 𝚺 n

prefix:max "𝗜𝚺" => ISigma

notation "𝗜𝚺₀" => ISigma 0

notation "𝗜𝚺₁" => ISigma 1

abbrev IPi (n : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗 𝚷 n

prefix:max "𝗜𝚷" => IPi

notation "𝗜𝚷₀" => IPi 0

notation "𝗜𝚷₁" => IPi 1

/-- The induction scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ n`, i.e. Buss's `IΓ_n⁺`. -/
abbrev InductionOnHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ n)

prefix:max "𝗜𝗡𝗗⁺ " => InductionOnHierarchy

abbrev IBroadSigma (n : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗⁺ 𝚺 n

prefix:max "𝗜𝚺⁺" => IBroadSigma

notation "𝗜𝚺⁺₀" => IBroadSigma 0

notation "𝗜𝚺⁺₁" => IBroadSigma 1

abbrev IBroadPi (n : ℕ) : ArithmeticTheory := 𝗜𝗡𝗗⁺ 𝚷 n

prefix:max "𝗜𝚷⁺" => IBroadPi

notation "𝗜𝚷⁺₀" => IBroadPi 0

notation "𝗜𝚷⁺₁" => IBroadPi 1

abbrev Peano : ArithmeticTheory := 𝗣𝗔⁻ ∪ InductionScheme ℒₒᵣ fun _ ↦ True

notation "𝗣𝗔" => Peano

variable {L}

/-! ### Least number schemata -/

def LeastNumberScheme (Γ : ArithmeticSemiformula ℕ 1 → Prop) : ArithmeticTheory :=
  { ψ | ∃ φ : ArithmeticSemiformula ℕ 1, Γ φ ∧ ψ = .univCl (leastNumber φ) }

abbrev LeastNumberOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n)

prefix:max "𝗟 " => LeastNumberOnPrenexHierarchy

abbrev LSigma (n : ℕ) : ArithmeticTheory := 𝗟 𝚺 n

prefix:max "𝗟𝚺" => LSigma

abbrev LPi (n : ℕ) : ArithmeticTheory := 𝗟 𝚷 n

prefix:max "𝗟𝚷" => LPi

/-- The least number scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ n`. -/
abbrev LeastNumberOnHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗣𝗔⁻ ∪ LeastNumberScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n)

prefix:max "𝗟⁺ " => LeastNumberOnHierarchy

abbrev LBroadSigma (n : ℕ) : ArithmeticTheory := 𝗟⁺ 𝚺 n

prefix:max "𝗟𝚺⁺" => LBroadSigma

abbrev LBroadPi (n : ℕ) : ArithmeticTheory := 𝗟⁺ 𝚷 n

prefix:max "𝗟𝚷⁺" => LBroadPi

/-! ### Collection schemata -/

def CollectionScheme (Γ : ArithmeticSemiformula ℕ 2 → Prop) : Set ArithmeticSentence :=
  { ψ | ∃ φ : ArithmeticSemiformula ℕ 2, Γ φ ∧ ψ = .univCl (collectionAxiom φ) }

abbrev CollectionOnPrenexHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n)

prefix:max "𝗕 " => CollectionOnPrenexHierarchy

abbrev BSigma (n : ℕ) : ArithmeticTheory := 𝗕 𝚺 n

prefix:max "𝗕𝚺" => BSigma

notation "𝗕𝚺₁" => BSigma 1

abbrev BPi (n : ℕ) : ArithmeticTheory := 𝗕 𝚷 n

prefix:max "𝗕𝚷" => BPi

/-- The collection scheme for the broad hierarchy `ℬ[<, ℒₒᵣ].Hierarchy Γ n`, i.e. Buss's `BΓ_n⁺`. -/
abbrev CollectionOnHierarchy (Γ : Polarity) (n : ℕ) : ArithmeticTheory :=
  𝗜𝚺₀ ∪ CollectionScheme (ℬ[<, ℒₒᵣ].Hierarchy Γ n)

prefix:max "𝗕⁺ " => CollectionOnHierarchy

/-! ### Induction scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma InductionScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 1}, C φ → C' φ) :
    InductionScheme ℒₒᵣ C ⊆ InductionScheme ℒₒᵣ C' := by
  intro _; simp only [InductionScheme, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  rintro φ hp rfl; exact ⟨φ, h hp, rfl⟩

lemma mem_InductionScheme_of_mem {φ : ArithmeticSemiformula ℕ 1} (hp : C φ) :
    .univCl (succInd φ) ∈ InductionScheme ℒₒᵣ C := by
  simpa [InductionScheme] using ⟨φ, hp, rfl⟩

lemma mem_IOpen_of_qfree {φ : ArithmeticSemiformula ℕ 1} (hp : φ.Open) :
    .univCl (succInd φ) ∈ InductionScheme ℒₒᵣ Semiformula.Open := by
  exact ⟨φ, hp, rfl⟩

lemma InductionOnHierarchy_subset_mono (h : n ≤ m) : 𝗜𝗡𝗗⁺ Γ n ⊆ 𝗜𝗡𝗗⁺ Γ m :=
  Set.union_subset_union_right _ (InductionScheme_subset (fun H ↦ H.mono h))

lemma InductionOnHierarchy_weakerThan_of_le (h : n ≤ m) : 𝗜𝗡𝗗⁺ Γ n ⪯ 𝗜𝗡𝗗⁺ Γ m :=
  Entailment.WeakerThan.ofSubset (InductionOnHierarchy_subset_mono h)

lemma InductionOnPrenexHierarchy_subset_InductionOnHierarchy : 𝗜𝗡𝗗 Γ n ⊆ 𝗜𝗡𝗗⁺ Γ n :=
  Set.union_subset_union_right _ (InductionScheme_subset (·.hierarchy))

lemma InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero (Γ Γ' : Polarity) :
    𝗜𝗡𝗗 Γ 0 = 𝗜𝗡𝗗⁺ Γ' 0 :=
  Set.Subset.antisymm
    (Set.union_subset_union_right _
      (InductionScheme_subset fun H ↦ (Bounding.PrenexHierarchy.zero_iff.mp H).of_zero))
    (Set.union_subset_union_right _
      (InductionScheme_subset fun H ↦ Bounding.PrenexHierarchy.zero_iff.mpr H.of_zero))

lemma ISigmaZero_subset_IBroadSigma : 𝗜𝚺₀ ⊆ 𝗜𝚺⁺ n :=
  Set.union_subset_union_right _
    (InductionScheme_subset fun H ↦ (Bounding.PrenexHierarchy.zero_iff.mp H).of_zero)

end

/-! ### Least number scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma LeastNumberScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 1}, C φ → C' φ) :
    LeastNumberScheme C ⊆ LeastNumberScheme C' := by
  intro _; simp only [LeastNumberScheme, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  rintro φ hφ rfl; exact ⟨φ, h hφ, rfl⟩

lemma mem_LeastNumberScheme_of_mem {φ : ArithmeticSemiformula ℕ 1} (hφ : C φ) :
    .univCl (leastNumber φ) ∈ LeastNumberScheme C := ⟨φ, hφ, rfl⟩

lemma LeastNumberOnHierarchy_subset_mono (h : n ≤ m) : 𝗟⁺ Γ n ⊆ 𝗟⁺ Γ m :=
  Set.union_subset_union_right _ (LeastNumberScheme_subset (fun H ↦ H.mono h))

lemma LeastNumberOnHierarchy_weakerThan_of_le (h : n ≤ m) : 𝗟⁺ Γ n ⪯ 𝗟⁺ Γ m :=
  Entailment.WeakerThan.ofSubset (LeastNumberOnHierarchy_subset_mono h)

lemma LeastNumberOnPrenexHierarchy_subset_LeastNumberOnHierarchy : 𝗟 Γ n ⊆ 𝗟⁺ Γ n :=
  Set.union_subset_union_right _ (LeastNumberScheme_subset (·.hierarchy))

end

/-! ### Collection scheme lemmas -/

section

variable {C C' : ArithmeticSemiformula ℕ 2 → Prop}

lemma CollectionScheme_subset (h : ∀ {φ : ArithmeticSemiformula ℕ 2}, C φ → C' φ) :
    CollectionScheme C ⊆ CollectionScheme C' := by
  intro _; simp only [CollectionScheme, Set.mem_ofPred_eq, forall_exists_index, and_imp]
  rintro φ hφ rfl; exact ⟨φ, h hφ, rfl⟩

lemma mem_CollectionScheme_of_mem {φ : ArithmeticSemiformula ℕ 2} (hφ : C φ) :
    .univCl (collectionAxiom φ) ∈ CollectionScheme C := ⟨φ, hφ, rfl⟩

variable {Γ : Polarity}

lemma CollectionOnPrenexHierarchy_subset_CollectionOnHierarchy : 𝗕 Γ n ⊆ 𝗕⁺ Γ n :=
  Set.union_subset_union_right _ (CollectionScheme_subset (·.hierarchy))

end

/-! ### Relations between the theories -/

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗡𝗗 Γ n :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗡𝗗⁺ Γ n :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝗢𝗽𝗲𝗻 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝗡𝗗⁺ Γ n :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset Bounding.Hierarchy.of_open

instance InductionOnPrenexHierarchy_weakerThan_InductionOnHierarchy (Γ : Polarity) (n : ℕ) :
    𝗜𝗡𝗗 Γ n ⪯ 𝗜𝗡𝗗⁺ Γ n :=
  Entailment.WeakerThan.ofSubset InductionOnPrenexHierarchy_subset_InductionOnHierarchy

instance : 𝗜𝚺⁺₀ ⪯ 𝗜𝚺⁺₁ := InductionOnHierarchy_weakerThan_of_le (by decide)

instance : 𝗜𝚺₀ ⪯ 𝗜𝚺⁺ n :=
  Entailment.WeakerThan.ofSubset ISigmaZero_subset_IBroadSigma

instance : 𝗜𝗡𝗗 Γ n ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset (by intros; trivial)

instance : 𝗜𝗡𝗗⁺ Γ n ⪯ 𝗣𝗔 :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union_right _ <|
    InductionScheme_subset (by intros; trivial)

instance : 𝗣𝗔⁻ ⪯ 𝗜𝗢𝗽𝗲𝗻 := inferInstance

instance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔 :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (Γ : Polarity) (n : ℕ) : 𝗣𝗔⁻ ⪯ 𝗟 Γ n :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗟 Γ n :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

instance (Γ : Polarity) (n : ℕ) : 𝗣𝗔⁻ ⪯ 𝗟⁺ Γ n :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗟⁺ Γ n :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗣𝗔⁻) inferInstance

instance LeastNumberOnPrenexHierarchy_weakerThan_LeastNumberOnHierarchy (Γ : Polarity) (n : ℕ) :
    𝗟 Γ n ⪯ 𝗟⁺ Γ n :=
  Entailment.WeakerThan.ofSubset LeastNumberOnPrenexHierarchy_subset_LeastNumberOnHierarchy

instance (Γ : Polarity) (n : ℕ) : 𝗜𝚺₀ ⪯ 𝗕 Γ n :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance (Γ : Polarity) (n : ℕ) : 𝗘𝗤 ℒₒᵣ ⪯ 𝗕 Γ n :=
  have : 𝗘𝗤 ℒₒᵣ ⪯ 𝗜𝚺₀ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance CollectionOnPrenexHierarchy_weakerThan_CollectionOnHierarchy (Γ : Polarity) (n : ℕ) :
    𝗕 Γ n ⪯ 𝗕⁺ Γ n :=
  Entailment.WeakerThan.ofSubset CollectionOnPrenexHierarchy_subset_CollectionOnHierarchy

-- This is stated as a `lemma`, not an `instance`, since `n` does not occur in the conclusion
-- `𝗘𝗤 ℒₒᵣ ⪯ T`, so instance search cannot infer it.
lemma eq_weakerThan_of_BSigma {T : ArithmeticTheory} [𝗕𝚺n ⪯ T] : 𝗘𝗤 ℒₒᵣ ⪯ T :=
  Entailment.WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₒᵣ ⪯ 𝗕𝚺 n) ‹𝗕𝚺 n ⪯ T›

end axioms

section models

variable {V : Type*} [ORingStructure V]

namespace InductionScheme

variable {C : ArithmeticSemiformula ℕ 1 → Prop} [V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C]

@[elab_as_elim]
lemma succ_induction {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1, C φ ∧ ∀ x, P x ↔ φ.Eval ![x] e) :
    P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x := by
  rcases hP with ⟨e, φ, hφ, hp⟩
  have : V↓[ℒₒᵣ] ⊧ .univCl (succInd φ) :=
    Theory.models (T := InductionScheme _ C) V (by simpa using mem_InductionScheme_of_mem hφ)
  have h : ∀ v : ℕ → V, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ x, φ.Eval ![x] v := by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs,
      Matrix.constant_eq_singleton] using this
  simpa [←hp] using h e

end InductionScheme

namespace InductionOnPrenexHierarchy

/-! ### Induction over prenex formulas -/

variable (Γ : Polarity) (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n]

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n) :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n := inferInstance
  models_of_subtheory this

@[elab_as_elim]
lemma succ_induction {P : V → Prop}
    (hP : ∃ e : ℕ → V, ∃ φ : ArithmeticSemiformula ℕ 1,
      ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n φ ∧ ∀ x, P x ↔ φ.Eval ![x] e)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionScheme.succ_induction (C := ℬ[<, ℒₒᵣ].PrenexHierarchy Γ n) hP zero succ

end InductionOnPrenexHierarchy

section

variable {C C' : ArithmeticSemiformula ℕ 1 → Prop}

lemma InductionScheme.models_of_exists_eval_iff [V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 1 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, H⟩ := h φ hφ
  have : V↓[ℒₒᵣ] ⊧ .univCl (succInd ψ) :=
    Theory.models (T := InductionScheme _ C') V (mem_InductionScheme_of_mem hψ)
  simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs, H] using this

lemma InductionScheme.models_of_succ_induction
    (h : ∀ φ, C φ → ∀ v : ℕ → V, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
      ∀ a, φ.Eval ![a] v) :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ C := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs] using h φ hφ

lemma models_InductionOnPrenexHierarchy_of_succ_induction (Γ : Polarity) (s : ℕ)
    [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (h : ∀ φ, ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s φ → ∀ v : ℕ → V, φ.Eval ![0] v →
      (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) → ∀ a, φ.Eval ![a] v) :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ s :=
  Semantics.ModelsSet.union_iff.mpr ⟨inferInstance, InductionScheme.models_of_succ_induction h⟩

lemma models_ISigmaZero_of_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]
    (h : ∀ φ, ℬ[<, ℒₒᵣ].Closure φ → ∀ v : ℕ → V, φ.Eval ![0] v →
      (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) → ∀ a, φ.Eval ![a] v) :
    V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  models_InductionOnPrenexHierarchy_of_succ_induction 𝚺 0
    fun φ hφ ↦ h φ (Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ)

lemma LeastNumberScheme.models_of_exists_eval_iff [V↓[ℒₒᵣ] ⊧* LeastNumberScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 1 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* LeastNumberScheme C := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, H⟩ := h φ hφ
  have : V↓[ℒₒᵣ] ⊧ .univCl (leastNumber ψ) :=
    Theory.models (T := LeastNumberScheme C') V (mem_LeastNumberScheme_of_mem hψ)
  simpa [models_iff, Semiformula.eval_univCl, leastNumber, Semiformula.eval_substs, H] using this

end

lemma CollectionScheme.models_of_exists_eval_iff {C C' : ArithmeticSemiformula ℕ 2 → Prop}
    [V↓[ℒₒᵣ] ⊧* CollectionScheme C']
    (h : ∀ φ, C φ → ∃ ψ, C' ψ ∧
      ∀ (e : Fin 2 → V) (f : ℕ → V), Semiformula.Eval e f φ ↔ Semiformula.Eval e f ψ) :
    V↓[ℒₒᵣ] ⊧* CollectionScheme C := by
  apply Semantics.modelsSet_iff.mpr
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨ψ, hψ, H⟩ := h φ hφ
  have : V↓[ℒₒᵣ] ⊧ .univCl (collectionAxiom ψ) :=
    Theory.models (T := CollectionScheme C') V (mem_CollectionScheme_of_mem hψ)
  simpa [models_iff, Semiformula.eval_univCl, collectionAxiom, Semiformula.eval_ballLT,
    Semiformula.eval_bexsLT, Semiformula.eval_substs, H] using this

/-! ### Monotonicity of the prenex schemata in models -/

section

variable {Γ Γ' : Polarity}

lemma models_InductionOnPrenexHierarchy_of_le (hs : n ≤ m) [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ m] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_InductionOnPrenexHierarchy_of_lt (hs : n < m) [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ' m] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_lt Γ' hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_ISigmaZero_of_models_InductionOnPrenexHierarchy (V : Type*) [ORingStructure V]
    (Γ : Polarity) (n : ℕ) [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (Bounding.PrenexHierarchy.exists_eval_iff_of_deltaZero
        (Bounding.PrenexHierarchy.zero_iff.mp hφ) Γ n).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_IOpen_of_models_InductionOnPrenexHierarchy [h : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n] :
    V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 :=
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    InductionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (Bounding.PrenexHierarchy.exists_eval_iff_of_deltaZero (ℬ := ℬ[<, ℒₒᵣ])
        (Bounding.Hierarchy.of_open hφ) Γ n).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_LeastNumberOnPrenexHierarchy_of_le (hs : n ≤ m) [h : V↓[ℒₒᵣ] ⊧* 𝗟 Γ m] :
    V↓[ℒₒᵣ] ⊧* 𝗟 Γ n :=
  have : V↓[ℒₒᵣ] ⊧* LeastNumberScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ m) :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    LeastNumberScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_CollectionOnPrenexHierarchy_of_le (hs : n ≤ m) [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ m] :
    V↓[ℒₒᵣ] ⊧* 𝗕 Γ n :=
  have : V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ m) :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_le hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

lemma models_CollectionOnPrenexHierarchy_of_lt (hs : n < m) [h : V↓[ℒₒᵣ] ⊧* 𝗕 Γ' m] :
    V↓[ℒₒᵣ] ⊧* 𝗕 Γ n :=
  have : V↓[ℒₒᵣ] ⊧* CollectionScheme (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' m) :=
    models_of_ss h Set.subset_union_right
  Semantics.ModelsSet.union_iff.mpr ⟨models_of_ss h Set.subset_union_left,
    CollectionScheme.models_of_exists_eval_iff fun _ hφ ↦
      (hφ.exists_eval_iff_of_lt Γ' hs).imp fun _ h ↦ ⟨h.1, h.2 V⟩⟩

end

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₀ :=
  models_of_ss inferInstance (InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺).ge

namespace InductionOnHierarchy

/-! ### Induction over the broad hierarchy -/

section

variable (Γ : Polarity) (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n]

instance : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ n) :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := inferInstance
  models_of_subtheory this

lemma succ_induction {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  InductionScheme.succ_induction (P := P) (C := ℬ[<, ℒₒᵣ].Hierarchy Γ n) (by
    rcases hP with ⟨φ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨φ.val.enumerateFVar, (Rew.rewriteMap φ.val.idxOfFVar) ▹ φ.val, by simp,
      by intro x; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩)
    zero succ

lemma order_induction {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  suffices ∀ x, ∀ y < x, P y by
    intro x; exact this (x + 1) x (by simp only [lt_add_iff_pos_right, lt_one_iff_eq_zero])
  intro x; induction x using succ_induction
  · exact Γ
  · exact n
  · suffices Γᴬ_[n].DefinablePred fun x ↦ ∀ y < x, P y by exact this
    exact HierarchySymbol.Definable.arithmetic_ball_blt
      (by simp) (hP.retraction ![0])
  case zero => simp
  case succ x IH =>
    intro y hxy
    rcases show y < x ∨ y = x from lt_or_eq_of_le (le_iff_lt_succ.mpr hxy) with (lt | rfl)
    · exact IH y lt
    · exact ind y IH
  case inst => infer_instance

instance models_InductionScheme_alt :
    V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ.alt n) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n)
  have neg_succ_induction {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
      (nzero : ¬P 0) (nsucc : ∀ x, ¬P x → ¬P (x + 1)) : ∀ x, ¬P x := by
    by_contra A
    have : ∃ x, P x := by simpa using A
    rcases this with ⟨a, ha⟩
    have : ∀ x ≤ a, P (a - x) := by
      intro x; induction x using succ_induction
      · exact Γ
      · exact n
      · suffices Γᴬ_[n].DefinablePred fun x ↦ x ≤ a → P (a - x) by exact this
        apply HierarchySymbol.Definable.imp
        · apply HierarchySymbol.Definable.arithmetic_bounded_comp₂
            (by definability) (by definability)
        · apply HierarchySymbol.Definable.arithmetic_bounded_comp₁ (by definability)
      case zero =>
        intro _; simpa using ha
      case succ x IH =>
        intro hx
        have : P (a - x) := IH (le_of_add_le_left hx)
        exact (not_imp_not.mp <| nsucc (a - (x + 1))) (by
          rw [←Arithmetic.sub_sub, sub_add_self_of_le]
          · exact this
          · exact le_tsub_of_add_le_left hx)
      case inst => infer_instance
    have : P 0 := by simpa using this a (by rfl)
    contradiction
  suffices
      ∀ (φ : ArithmeticSemiformula ℕ 1), ℬ[<, ℒₒᵣ].Hierarchy Γ.alt n φ →
      ∀ (f : ℕ → V),
        φ.Eval ![0] f →
        (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
        ∀ x, φ.Eval ![x] f by
    simp only [InductionScheme]
    apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_rew_q,
        Semiformula.eval_substs, Function.comp, Matrix.constant_eq_singleton]
    using this φ hφ
  intro φ hp v
  simpa using
    neg_succ_induction (P := fun x ↦ ¬φ.Eval ![x] v)
      (.mkPolarity (∼(Rew.rewriteMap v ▹ φ)) (by simpa using hp)
      (by intro x; simp [←Matrix.fun_eq_vec_one, Semiformula.eval_rewriteMap]))

instance models_alt : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ.alt n := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  simp only [InductionOnHierarchy, Semantics.ModelsSet.union_iff]
  constructor <;> infer_instance

lemma least_number {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := inferInstance
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory this
  by_contra A
  have A : ∀ z, P z → ∃ w < z, P w := by simpa using A
  have : ∀ z, ∀ w < z, ¬P w := by
    intro z
    induction z using succ_induction
    · exact Γ.alt
    · exact n
    · suffices Γ.altᴬ_[n].DefinablePred fun z ↦ ∀ w < z, ¬P w by exact this
      apply HierarchySymbol.Definable.arithmetic_ball_blt (by definability)
      apply HierarchySymbol.Definable.not
      apply HierarchySymbol.Definable.arithmetic_bounded_comp₁
        (hP := by simpa using hP) (by definability)
    case zero => simp
    case succ x IH =>
      intro w hx hw
      rcases le_iff_lt_or_eq.mp (lt_succ_iff_le.mp hx) with (hx | rfl)
      · exact IH w hx hw
      · have : ∃ v < w, P v := A w hw
        rcases this with ⟨v, hvw, hv⟩
        exact IH v hvw hv
    case inst => infer_instance
  exact this (x + 1) x (by simp) h

end

section

variable (Γ : SigmaPiDelta) (n : ℕ) [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 n]

lemma succ_induction_sigma {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  match Γ with
  | 𝚺 => succ_induction 𝚺 n hP zero succ
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 n := models_alt 𝚺 n
    succ_induction 𝚷 n hP zero succ
  | 𝚫 => succ_induction 𝚺 n hP.of_delta zero succ

lemma order_induction_sigma {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  match Γ with
  | 𝚺 => order_induction 𝚺 n hP ind
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 n := models_alt 𝚺 n
    order_induction 𝚷 n hP ind
  | 𝚫 => order_induction 𝚺 n hP.of_delta ind

lemma least_number_sigma {P : V → Prop} (hP : Γᴬ_[n].DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z :=
  match Γ with
  | 𝚺 => least_number 𝚺 n hP h
  | 𝚷 =>
    haveI : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 n := models_alt 𝚺 n
    least_number 𝚷 n hP h
  | 𝚫 => least_number 𝚺 n hP.of_delta h

end

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚺 n] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := by
  rcases Γ
  · infer_instance
  · exact models_alt 𝚺 n

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ 𝚷 n] : V↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := by
  rcases Γ
  · exact models_alt 𝚷 n
  · infer_instance

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  models_of_ss inferInstance (ISigmaZero_subset_IBroadSigma (n := 1))

end InductionOnHierarchy

@[elab_as_elim] lemma ISigma0.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 0 hP zero succ

@[elab_as_elim] lemma ISigma1.sigma1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚺 1 hP zero succ

@[elab_as_elim] lemma ISigma1.pi1_succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction 𝚷 1 hP zero succ

@[elab_as_elim] lemma ISigma0.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
    {P : V → Prop} (hP : 𝚺ᴬ₀.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 0 hP ind

@[elab_as_elim] lemma ISigma1.sigma1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚺ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚺 1 hP ind

@[elab_as_elim] lemma ISigma1.pi1_order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁]
    {P : V → Prop} (hP : 𝚷ᴬ₁.DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction 𝚷 1 hP ind

lemma ISigma0.least_number [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] {P : V → Prop}
    (hP : 𝚺ᴬ₀.DefinablePred P)
    {x} (h : P x) : ∃ y, P y ∧ ∀ z < y, ¬P z :=
  InductionOnHierarchy.least_number 𝚺 0 hP h

@[elab_as_elim] lemma ISigma1.succ_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
    {P : V → Prop} (hP : Γᴬ_[1].DefinablePred P)
    (zero : P 0) (succ : ∀ x, P x → P (x + 1)) : ∀ x, P x :=
  InductionOnHierarchy.succ_induction_sigma Γ 1 hP zero succ

@[elab_as_elim] lemma ISigma1.order_induction [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺₁] (Γ)
    {P : V → Prop} (hP : Γᴬ_[1].DefinablePred P)
    (ind : ∀ x, (∀ y < x, P y) → P x) : ∀ x, P x :=
  InductionOnHierarchy.order_induction_sigma Γ 1 hP ind

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  have : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 := inferInstance
  models_of_subtheory this

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : V↓[ℒₒᵣ] ⊧* 𝗜𝗢𝗽𝗲𝗻 :=
  models_IOpen_of_models_InductionOnPrenexHierarchy (Γ := 𝚺) (n := 0)

instance [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ :=
  models_InductionOnPrenexHierarchy_of_le (show 0 ≤ 1 by simp)

-- This is stated as a `lemma`, not an `instance`, since `n` does not occur in the conclusion
-- `V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻`, so instance search cannot infer it.
lemma mod_paMinus_of_ISigma {n} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺n] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  models_of_ss (U := 𝗜𝚺 n) inferInstance Set.subset_union_left

-- This is stated as a `lemma`, not an `instance`, since `n` does not occur in the conclusion
-- `V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻`, so instance search cannot infer it.
lemma mod_paMinus_of_IBroadSigma {n} [V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺n] : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ :=
  models_of_ss (U := 𝗜𝚺⁺ n) inferInstance Set.subset_union_left

instance [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  models_of_subtheory this

instance [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] : V↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ n :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  models_of_subtheory this

end models

/-! ### Monotonicity of the prenex schemata -/

section

variable {Γ Γ' : Polarity}

lemma InductionOnPrenexHierarchy_weakerThan_of_le (h : n ≤ m) : 𝗜𝗡𝗗 Γ n ⪯ 𝗜𝗡𝗗 Γ m :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_InductionOnPrenexHierarchy_of_le h

lemma InductionOnPrenexHierarchy_weakerThan_of_lt (h : n < m) : 𝗜𝗡𝗗 Γ n ⪯ 𝗜𝗡𝗗 Γ' m :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_InductionOnPrenexHierarchy_of_lt (Γ' := Γ') h

lemma LeastNumberOnPrenexHierarchy_weakerThan_of_le (h : n ≤ m) : 𝗟 Γ n ⪯ 𝗟 Γ m :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_LeastNumberOnPrenexHierarchy_of_le h

lemma CollectionOnPrenexHierarchy_weakerThan_of_le (h : n ≤ m) : 𝗕 Γ n ⪯ 𝗕 Γ m :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_CollectionOnPrenexHierarchy_of_le h

lemma CollectionOnPrenexHierarchy_weakerThan_of_lt (h : n < m) : 𝗕 Γ n ⪯ 𝗕 Γ' m :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦ models_CollectionOnPrenexHierarchy_of_lt (Γ' := Γ') h

lemma CollectionOnPrenexHierarchy_zero_eq (Γ Γ' : Polarity) : 𝗕 Γ 0 = 𝗕 Γ' 0 := by
  have : ℬ[<, ℒₒᵣ].PrenexHierarchy (ξ := ℕ) (n := 2) Γ 0 = ℬ[<, ℒₒᵣ].PrenexHierarchy Γ' 0 :=
    funext fun _ ↦ propext <|
      Bounding.PrenexHierarchy.zero_iff_bounded.trans Bounding.PrenexHierarchy.zero_iff_bounded.symm
  simp [CollectionOnPrenexHierarchy, this]

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝗡𝗗 Γ n :=
  weakerThan_of_models.{0} _ _ fun _ _ _ ↦
    models_IOpen_of_models_InductionOnPrenexHierarchy (Γ := Γ) (n := n)

instance : 𝗜𝗢𝗽𝗲𝗻 ⪯ 𝗜𝚺₀ := inferInstance

instance : 𝗜𝚺₀ ⪯ 𝗜𝚺₁ := InductionOnPrenexHierarchy_weakerThan_of_le (by decide)

instance : 𝗜𝚺⁺₀ ⪯ 𝗜𝚺 n :=
  (Entailment.WeakerThan.ofSubset
    (InductionOnPrenexHierarchy_zero_eq_InductionOnHierarchy_zero 𝚺 𝚺).ge).trans
    (InductionOnPrenexHierarchy_weakerThan_of_le (Nat.zero_le n))

end

lemma models_succInd (φ : ArithmeticSemiformula ℕ 1) : ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := by
  suffices
    ∀ f : ℕ → ℕ,
    φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) → ∀ x, φ.Eval ![x] f by
    simpa [Semiformula.eval_univCl, succInd, models_iff, Matrix.constant_eq_singleton,
        Semiformula.eval_substs]
  intro e hzero hsucc x; induction x with
  | zero => exact hzero
  | succ x ih => exact hsucc x ih

instance models_ISigma (Γ n) : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗 Γ n := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Semantics.ModelsSet.union_iff, PeanoMinus.models_PeanoMinus,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, _, hψ⟩ => hψ ▸ this φ)

instance models_IBroadSigma (Γ n) : ℕ↓[ℒₒᵣ] ⊧* 𝗜𝗡𝗗⁺ Γ n := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Semantics.ModelsSet.union_iff, PeanoMinus.models_PeanoMinus,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, _, hψ⟩ => hψ ▸ this φ)

instance models_Peano : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  have : ∀ φ, ℕ↓[ℒₒᵣ] ⊧ (succInd φ).univCl := models_succInd
  simp only [Peano, Semantics.ModelsSet.union_iff, PeanoMinus.models_PeanoMinus,
    true_and, InductionScheme]
  exact Semantics.ModelsSet.setOf_iff.mpr (fun ψ ⟨φ, hψ⟩ => hψ ▸ this φ)

instance sigmaOneSound_IBroadSigmaOne : 𝗜𝚺⁺₁.SoundOnHierarchy 𝚺 1 := inferInstance

instance sigmaOneSound_Peano : 𝗣𝗔.SoundOnHierarchy 𝚺 1 := inferInstance

instance : Entailment.Consistent (𝗜𝗡𝗗 Γ n) := (𝗜𝗡𝗗 Γ n).consistent_of_sound (Eq ⊥) rfl

instance : Entailment.Consistent (𝗜𝗡𝗗⁺ Γ n) := (𝗜𝗡𝗗⁺ Γ n).consistent_of_sound (Eq ⊥) rfl

instance : Entailment.Consistent 𝗣𝗔 := 𝗣𝗔.consistent_of_sound (Eq ⊥) rfl

instance : 𝗣𝗔 ⪯ 𝗧𝗔 := inferInstance

instance (T : ArithmeticTheory) [𝗣𝗔⁻ ⪯ T] : 𝗥₀ ⪯ T :=
  have : 𝗥₀ ⪯ 𝗣𝗔⁻ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺₀ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺₀ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺₁ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗜𝚺⁺₁ ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗜𝚺⁺₁ := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T : ArithmeticTheory) [𝗣𝗔 ⪯ T] : 𝗣𝗔⁻ ⪯ T :=
  have : 𝗣𝗔⁻ ⪯ 𝗣𝗔 := inferInstance
  Entailment.WeakerThan.trans this inferInstance

instance (T U : ArithmeticTheory) [𝗜𝚺₁ ⪯ T] : 𝗜𝚺₁ ⪯ T ∪ U :=
  Entailment.WeakerThan.trans (inferInstance : 𝗜𝚺₁ ⪯ T) inferInstance

end FFL.FirstOrder.Arithmetic
