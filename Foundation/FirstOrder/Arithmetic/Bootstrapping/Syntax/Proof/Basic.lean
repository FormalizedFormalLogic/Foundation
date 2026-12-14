module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Derivation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Theory proofs in arithmetic

A proof code pairs a multiset of axioms with an LK derivation. The public predicate
`Proof` requires a sentence, matching `Theory.Proof` in `Foundation.FirstOrder.LK.Basic`.
`FormulaProof` also covers open premises of quantifier rules.

The pairing and the definability witnesses here are specific to Foundation's coding
of multisets and derivations.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {T U : Theory L} [T.Δ₁] [U.Δ₁]

lemma FirstOrder.Sentence.quote_isSentence (σ : Sentence L) :
    FirstOrder.Arithmetic.Bootstrapping.IsSentence L (⌜σ⌝ : V) := by
  constructor
  · exact Sentence.quote_isSemiformula₀ σ
  · rw [Sentence.quote_def, ← Semiformula.quote_shift]
    simp

namespace FirstOrder.Arithmetic.Bootstrapping

/-! ### Axiom multisets -/

variable (T)

def IsAxiomMultiset (a : V) : Prop :=
  IsSentenceMultiset L a ∧ ∀ p ∈ domain a, p ∈ T.Δ₁Class

noncomputable def isAxiomMultiset : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “a. !(isSentenceMultiset L).sigma a ∧ ∃ d <⁺ 2 * a, !domainDef d a ∧
    ∀ p ∈' d, !T.Δ₁ch.sigma p”)
  (.mkPi “a. !(isSentenceMultiset L).pi a ∧ ∀ d <⁺ 2 * a, !domainDef d a →
    ∀ p ∈' d, !T.Δ₁ch.pi p”)

variable {T}

namespace IsAxiomMultiset

instance defined : 𝚫ᴬ₁-Predicate[V] IsAxiomMultiset T via isAxiomMultiset T := .mk
  ⟨fun v ↦ by simp [isAxiomMultiset, forall_le_domain_iff],
   fun v ↦ by simp [isAxiomMultiset, IsAxiomMultiset]⟩

instance definable : 𝚫ᴬ₁-Predicate[V] IsAxiomMultiset T := defined.to_definable

instance definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Predicate[V] IsAxiomMultiset T :=
  .of_deltaOne definable

variable {a b p : V}

lemma isSentenceMultiset (h : IsAxiomMultiset T a) : IsSentenceMultiset L a := h.1

lemma isFormulaMultiset (h : IsAxiomMultiset T a) : IsFormulaMultiset L a :=
  h.1.isFormulaMultiset

lemma isMultiset (h : IsAxiomMultiset T a) : IsMultiset a := h.1.1

lemma mem (h : IsAxiomMultiset T a) (hp : p ∈ domain a) : p ∈ T.Δ₁Class := h.2 p hp

@[simp] lemma empty : IsAxiomMultiset T (∅ : V) :=
  ⟨IsSentenceMultiset.empty, fun _ hp ↦ by simp at hp⟩

lemma singleton (hs : IsSentence L p) (hT : p ∈ T.Δ₁Class) :
    IsAxiomMultiset T (⦃p⦄ₘ : V) :=
  ⟨IsSentenceMultiset.singleton_iff.mpr hs, fun q hq ↦ by
    simpa [show q = p by simpa using hq] using hT⟩

lemma union (ha : IsAxiomMultiset T a) (hb : IsAxiomMultiset T b) :
    IsAxiomMultiset T (a +ₘ b) :=
  ⟨ha.1.union hb.1, fun p hp ↦ by
    rcases (by simpa using hp : p ∈ domain a ∨ p ∈ domain b) with h | h
    · exact ha.2 p h
    · exact hb.2 p h⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (ha : IsAxiomMultiset T a) :
    IsAxiomMultiset U a :=
  ⟨ha.1, fun p hp ↦ h (ha.2 p hp)⟩

end IsAxiomMultiset

/-! ### Theory proofs and provability predicate -/

variable (T)

def FormulaProof (p φ : V) : Prop :=
  IsAxiomMultiset T (π₁ p) ∧ DerivationOf L (π₂ p) (⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p))

def FormulaProvable (φ : V) : Prop := ∃ p, FormulaProof T p φ

def Proof (p φ : V) : Prop := IsSentence L φ ∧ FormulaProof T p φ

def Provable (φ : V) : Prop := ∃ p, Proof T p φ

noncomputable def formulaProof : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “p φ. ∃ a <⁺ p, !pi₁Def a p ∧ ∃ d <⁺ p, !pi₂Def d p ∧
    !(isAxiomMultiset T).sigma a ∧ ∃ na, !(multisetNegGraph L) na a ∧
    ∃ s, !multisetAddSingletonDef s na φ ∧ !(derivationOf L).sigma d s”)
  (.mkPi “p φ. ∀ a <⁺ p, !pi₁Def a p → ∀ d <⁺ p, !pi₂Def d p →
    !(isAxiomMultiset T).pi a ∧ ∀ na, !(multisetNegGraph L) na a →
    ∀ s, !multisetAddSingletonDef s na φ → !(derivationOf L).pi d s”)

noncomputable def proof : 𝚫ᴬ₁.Semisentence 2 := .mkDelta
  (.mkSigma “p φ. !(isSentence L).sigma φ ∧ !(formulaProof T).sigma p φ”)
  (.mkPi “p φ. !(isSentence L).pi φ ∧ !(formulaProof T).pi p φ”)

noncomputable def provable : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “φ. ∃ p, !(proof T).sigma p φ”

noncomputable abbrev provabilityPred (σ : Sentence L) : ArithmeticSentence :=
  (provable T).val/[⌜σ⌝]

noncomputable def provabilityPred' (σ : Sentence L) : 𝚺ᴬ₁.Sentence := .mkSigma
  “!(provable T) !!(⌜σ⌝)”

-- Proving this by `rfl` overflows memory on Lean v4.33.1.
@[simp] lemma provabilityPred'_val (σ : Sentence L) :
    (provabilityPred' T σ).val = provabilityPred T σ := by
  unfold provabilityPred' provabilityPred
  simp only [Bounding.HierarchySymbol.Semiformula.val_mkSigma]

variable {T}

section definability

variable {a φ p : V} {P : V → Prop}

private lemma multisetNeg_union_comm (ha : IsAxiomMultiset T a) :
    multisetNeg L a +ₘ ⦃φ⦄ₘ = ⦃φ⦄ₘ +ₘ multisetNeg L a :=
  IsMultiset.union_comm ha.isFormulaMultiset.multisetNeg.1 (IsMultiset.singleton_isMultiset φ)

private lemma forall_le_pi₁_iff :
    (∀ a ≤ p, a = π₁ p → P a) ↔ P (π₁ p) :=
  ⟨fun H ↦ H (π₁ p) (by simp) rfl, fun h _ _ ha ↦ ha ▸ h⟩

private lemma forall_le_pi₂_iff :
    (∀ d ≤ p, d = π₂ p → P d) ↔ P (π₂ p) :=
  ⟨fun H ↦ H (π₂ p) (by simp) rfl, fun h _ _ hd ↦ hd ▸ h⟩

instance FormulaProof.defined : 𝚫ᴬ₁-Relation[V] FormulaProof T via formulaProof T := .mk
  ⟨fun v ↦ by simp [formulaProof, forall_le_pi₁_iff, forall_le_pi₂_iff],
   fun v ↦ by
    suffices (IsAxiomMultiset T (π₁ (v 0)) ∧
        DerivationOf L (π₂ (v 0)) (multisetNeg L (π₁ (v 0)) +ₘ ⦃v 1⦄ₘ)) ↔
        FormulaProof T (v 0) (v 1) by
      simpa [formulaProof] using this
    exact and_congr_right fun hax ↦ by rw [multisetNeg_union_comm hax]⟩

instance FormulaProof.definable : 𝚫ᴬ₁-Relation[V] FormulaProof T :=
  FormulaProof.defined.to_definable

instance FormulaProof.definable' {Γ : Polarity} {m : ℕ} :
    Γᴬ_[m + 1]-Relation[V] FormulaProof T :=
  FormulaProof.definable.of_deltaOne

instance FormulaProvable.definable : 𝚺ᴬ₁-Predicate[V] FormulaProvable T := by
  unfold FormulaProvable
  definability

instance FormulaProvable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] FormulaProvable T :=
  FormulaProvable.definable

instance Proof.defined : 𝚫ᴬ₁-Relation[V] Proof T via proof T := .mk
  ⟨fun v ↦ by simp [proof], fun v ↦ by simp [proof, Proof]⟩

instance Proof.definable : 𝚫ᴬ₁-Relation[V] Proof T := Proof.defined.to_definable

instance Proof.definable' {Γ : Polarity} {m : ℕ} : Γᴬ_[m + 1]-Relation[V] Proof T :=
  Proof.definable.of_deltaOne

instance Provable.defined : 𝚺ᴬ₁-Predicate[V] Provable T via provable T :=
  .mk fun v ↦ by simp [provable, Provable]

instance Provable.definable : 𝚺ᴬ₁-Predicate[V] Provable T := Provable.defined.to_definable

/-- instance for definability tactic -/
instance Provable.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] Provable T := Provable.definable

end definability

variable {p d φ ψ : V}

namespace FormulaProof

lemma isAxiomMultiset (h : FormulaProof T p φ) : IsAxiomMultiset T (π₁ p) := h.1

lemma derivationOf (h : FormulaProof T p φ) :
    DerivationOf L (π₂ p) (⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p)) := h.2

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (hp : FormulaProof T p φ) :
    FormulaProof U p φ :=
  ⟨hp.1.of_ss h, hp.2⟩

lemma ofDerivation (hd : DerivationOf L d ⦃φ⦄ₘ) : FormulaProof T ⟪∅, d⟫ φ :=
  ⟨by simp, by simpa [IsMultiset.union_empty (IsMultiset.singleton_isMultiset φ)] using hd⟩

end FormulaProof

namespace Proof

lemma isSentence (h : Proof T p φ) : IsSentence L φ := h.1

lemma isFormula (h : Proof T p φ) : IsFormula L φ := h.isSentence.isFormula

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (hp : Proof T p φ) : Proof U p φ :=
  ⟨hp.1, hp.2.of_ss h⟩

lemma ofDerivation (hs : IsSentence L φ) (hd : DerivationOf L d ⦃φ⦄ₘ) : Proof T ⟪∅, d⟫ φ :=
  ⟨hs, FormulaProof.ofDerivation hd⟩

lemma unique (hφ : Proof T p φ) (hψ : Proof T p ψ) : φ = ψ := by
  have heq : ⦃φ⦄ₘ +ₘ multisetNeg L (π₁ p) = ⦃ψ⦄ₘ +ₘ multisetNeg L (π₁ p) :=
    hφ.2.derivationOf.1.symm.trans hψ.2.derivationOf.1
  have hcount : IsMultiset.count (⦃φ⦄ₘ : V) φ + IsMultiset.count (multisetNeg L (π₁ p)) φ =
      IsMultiset.count (⦃ψ⦄ₘ : V) φ + IsMultiset.count (multisetNeg L (π₁ p)) φ := by
    simpa only [IsMultiset.count_union] using congrArg (IsMultiset.count · φ) heq
  have h1 : (if φ = ψ then (1 : V) else 0) = 1 := by
    simpa [IsMultiset.count_singleton] using (add_right_cancel hcount).symm
  by_contra hne
  simp [hne] at h1

end Proof

namespace Provable

lemma isSentence : Provable T φ → IsSentence L φ := fun ⟨_, hp⟩ ↦ hp.isSentence

lemma isFormula (h : Provable T φ) : IsFormula L φ := h.isSentence.isFormula

lemma formulaProvable : Provable T φ → FormulaProvable T φ := fun ⟨p, hp⟩ ↦ ⟨p, hp.2⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) : Provable T φ → Provable U φ :=
  fun ⟨p, hp⟩ ↦ ⟨p, hp.of_ss h⟩

lemma ofDerivable (hs : IsSentence L φ) (h : Derivable L ⦃φ⦄ₘ) : Provable T φ := by
  obtain ⟨d, hd⟩ := h
  exact ⟨⟪∅, d⟫, Proof.ofDerivation hs hd⟩

lemma byAxm (hs : IsSentence L φ) (hT : φ ∈ T.Δ₁Class) : Provable T φ := by
  obtain ⟨d, hd⟩ := Derivable.eta hs.isFormula
  exact ⟨⟪⦃φ⦄ₘ, d⟫, hs, by simpa using IsAxiomMultiset.singleton hs hT, by simpa using hd⟩

end Provable

lemma FormulaProvable.provable (hs : IsSentence L φ) : FormulaProvable T φ → Provable T φ :=
  fun ⟨p, hp⟩ ↦ ⟨p, hs, hp⟩

end FirstOrder.Arithmetic.Bootstrapping

end FFL
