module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Derivation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory

/-!
# Derivable sequents and theory proofs in arithmetic

A proof code pairs a multiset of axioms with an LK derivation. The public predicate
`Proof` requires a sentence, matching `Theory.Proof` in `Foundation.FirstOrder.LK.Basic`.
`FormulaProof` also covers open premises of quantifier rules.

The pairing and the definability witnesses here are specific to Foundation's coding
of multisets and derivations.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Derivable sequents -/

namespace Derivable

variable {s k r v Γ Δ p q t : V}

lemma isFormulaMultiset (h : Derivable L s) : IsFormulaMultiset L s := by
  obtain ⟨_, hd⟩ := h; exact hd.isFormulaMultiset

lemma identity (hr : L.IsRel k r) (hv : IsTermVec L k v) :
    Derivable L (⦃^rel k r v⦄ₘ +ₘ ⦃^nrel k r v⦄ₘ) :=
  ⟨idRule k r v, by simp, Derivation.idRule hr hv⟩

lemma cut (hΓ : IsMultiset Γ) (hΔ : IsMultiset Δ)
    (h₁ : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (h₂ : Derivable L (Δ +ₘ ⦃neg L p⦄ₘ)) :
    Derivable L (Γ +ₘ Δ) := by
  obtain ⟨d₁, hd₁⟩ := h₁; obtain ⟨d₂, hd₂⟩ := h₂
  exact ⟨cutRule Γ Δ p d₁ d₂, by simp, Derivation.cutRule hΓ hΔ hd₁ hd₂⟩

lemma contraction (hΓ : IsMultiset Γ)
    (h : Derivable L ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨contractionRule Γ p d, by simp, Derivation.contractionRule hΓ hd⟩

lemma wk (hp : IsFormula L p) (h : Derivable L Γ) :
    Derivable L (Γ +ₘ ⦃p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨wkRule Γ p d, by simp, Derivation.wkRule hp hd⟩

lemma verum : Derivable L (⦃^⊤⦄ₘ : V) :=
  ⟨verumRule, by simp, Derivation.verumRule⟩

lemma or (hΓ : IsMultiset Γ) (h : Derivable L ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p ^⋎ q⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨orRule Γ p q d, by simp, Derivation.orRule hΓ hd⟩

lemma and (hΓ : IsMultiset Γ)
    (hp : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (hq : Derivable L (Γ +ₘ ⦃q⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃p ^⋏ q⦄ₘ) := by
  obtain ⟨dp, hdp⟩ := hp; obtain ⟨dq, hdq⟩ := hq
  exact ⟨andRule Γ p q dp dq, by simp, Derivation.andRule hΓ hdp hdq⟩

lemma all (hΓ : IsFormulaMultiset L Γ) (hp : IsSemiformula L 1 p)
    (h : Derivable L (multisetShift L Γ +ₘ ⦃free L p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃^∀ p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨allRule Γ p d, by simp, Derivation.allRule hΓ hp hd⟩

lemma exs (hΓ : IsMultiset Γ) (hp : IsSemiformula L 1 p) (ht : IsTerm L t)
    (h : Derivable L (Γ +ₘ ⦃substs1 L t p⦄ₘ)) :
    Derivable L (Γ +ₘ ⦃^∃ p⦄ₘ) := by
  obtain ⟨d, hd⟩ := h
  exact ⟨exsRule Γ p t d, by simp, Derivation.exsRule hΓ hp ht hd⟩

lemma wkMany (hΔ : IsFormulaMultiset L Δ) (h : Derivable L Γ) :
    Derivable L (Γ +ₘ Δ) := by
  have hΓ : IsMultiset Γ := h.isFormulaMultiset.1
  have hmain : ∀ Δ, IsMultiset Δ → IsFormulaMultiset L Δ → Derivable L (Γ +ₘ Δ) := by
    apply IsMultiset.induction (Γ := 𝚺)
      (P := fun Δ ↦ IsFormulaMultiset L Δ → Derivable L (Γ +ₘ Δ))
    · definability
    · intro _; simpa [IsMultiset.union_empty hΓ] using h
    · intro x s hs ih hxs
      have hxs' := (IsFormulaMultiset.union_iff hs (IsMultiset.singleton_isMultiset x)).mp hxs
      have hx : IsFormula L x := IsFormulaMultiset.singleton_iff.mp hxs'.2
      have hstep := wk hx (ih hxs'.1)
      rwa [IsMultiset.union_assoc hΓ hs (IsMultiset.singleton_isMultiset x)] at hstep
  exact hmain Δ hΔ.1 hΔ

lemma tensor (hΓ : IsFormulaMultiset L Γ) (hΔ : IsFormulaMultiset L Δ)
    (hp : Derivable L (Γ +ₘ ⦃p⦄ₘ)) (hq : Derivable L (Δ +ₘ ⦃q⦄ₘ)) :
    Derivable L ((Γ +ₘ Δ) +ₘ ⦃p ^⋏ q⦄ₘ) := by
  have hp' : Derivable L ((Γ +ₘ Δ) +ₘ ⦃p⦄ₘ) := by
    have := wkMany hΔ hp
    rwa [IsMultiset.union_right_comm hΓ.1 (IsMultiset.singleton_isMultiset p) hΔ.1] at this
  have hq' : Derivable L ((Γ +ₘ Δ) +ₘ ⦃q⦄ₘ) := by
    have := wkMany hΓ hq
    rw [IsMultiset.union_right_comm hΔ.1 (IsMultiset.singleton_isMultiset q) hΓ.1,
      IsMultiset.union_comm hΔ.1 hΓ.1] at this
    exact this
  exact and (IsMultiset.union_isMultiset hΓ.1 hΔ.1) hp' hq'

private lemma swap (h : Derivable L (⦃p⦄ₘ +ₘ ⦃q⦄ₘ)) : Derivable L (⦃q⦄ₘ +ₘ ⦃p⦄ₘ) := by
  rwa [IsMultiset.union_comm (IsMultiset.singleton_isMultiset _)
    (IsMultiset.singleton_isMultiset _)]

variable {a b : V} in
private lemma and_or (hp : IsFormula L p) (hq : IsFormula L q)
    (h₁ : Derivable L (⦃p⦄ₘ +ₘ ⦃a⦄ₘ)) (h₂ : Derivable L (⦃q⦄ₘ +ₘ ⦃b⦄ₘ)) :
    Derivable L (⦃a ^⋏ b⦄ₘ +ₘ ⦃p ^⋎ q⦄ₘ) := by
  have h := tensor (IsFormulaMultiset.singleton hp) (IsFormulaMultiset.singleton hq) h₁ h₂
  apply or (IsMultiset.singleton_isMultiset _)
  rwa [IsMultiset.union_comm (IsMultiset.union_isMultiset (IsMultiset.singleton_isMultiset _)
    (IsMultiset.singleton_isMultiset _)) (IsMultiset.singleton_isMultiset _),
    ← IsMultiset.union_assoc (IsMultiset.singleton_isMultiset _)
      (IsMultiset.singleton_isMultiset _) (IsMultiset.singleton_isMultiset _)] at h

private lemma exs_all (hp : IsSemiformula L 1 p) (hq : IsSemiformula L 1 q)
    (h : Derivable L (⦃free L p⦄ₘ +ₘ ⦃free L q⦄ₘ)) :
    Derivable L (⦃^∃ q⦄ₘ +ₘ ⦃^∀ p⦄ₘ) := by
  apply all (IsFormulaMultiset.singleton (by simp [hq])) hp
  rw [multisetShift_singleton, shift_exs hq.isUFormula]
  exact swap (exs (t := ^&0) (IsMultiset.singleton_isMultiset _) hq.shift (by simp) h)

private lemma neg_free (hp : IsSemiformula L 1 p) : neg L (free L p) = free L (neg L p) := by
  simp only [free, substs1]
  rw [← substs_neg (m := 0) hp.shift (by simp), shift_neg hp]

lemma eta (hp : IsFormula L p) : Derivable L (⦃p⦄ₘ +ₘ ⦃neg L p⦄ₘ) := by
  induction hp using IsFormula.sigma1_structural_induction with
  | definable => definability
  | rel k r v hr hv =>
    simpa [neg_rel hr hv.isUTerm] using identity hr hv
  | nrel k r v hr hv =>
    simpa [neg_nrel hr hv.isUTerm] using swap (identity hr hv)
  | verum => simpa using wk (L := L) (p := ^⊥) (V := V) (by simp) verum
  | falsum => simpa using swap (wk (L := L) (p := ^⊥) (V := V) (by simp) verum)
  | and p q hp hq ihp ihq =>
    simpa [neg_and hp.isUFormula hq.isUFormula] using and_or hp.neg hq.neg (swap ihp) (swap ihq)
  | or p q hp hq ihp ihq =>
    simpa [neg_or hp.isUFormula hq.isUFormula] using swap (and_or hp hq ihp ihq)
  | all p hp ih =>
    rw [neg_free hp] at ih
    simpa [neg_all hp.isUFormula] using swap (exs_all hp hp.neg ih)
  | exs p hp ih =>
    rw [neg_free hp] at ih
    simpa [neg_ex hp.isUFormula] using exs_all hp.neg hp (swap ih)

lemma contra (hΔ : IsFormulaMultiset L Δ) (hsub : domain Γ ⊆ domain Δ)
    (h : Derivable L Γ) : Derivable L Δ := by
  by_contra hnot
  have hmain : ∀ s, IsMultiset s → domain s ⊆ domain Δ → ¬Derivable L (s +ₘ Δ) := by
    apply IsMultiset.induction (Γ := 𝚷)
      (P := fun s ↦ domain s ⊆ domain Δ → ¬Derivable L (s +ₘ Δ))
    · definability
    · intro _ hd
      exact hnot (by simpa [IsMultiset.empty_union hΔ.1] using hd)
    · intro x s hs ih hsub hd
      have hx : x ∈ domain Δ := hsub (by simp)
      have hr : IsMultiset (IsMultiset.eraseOne Δ x) := IsMultiset.eraseOne_isMultiset hΔ.1
      have he : s +ₘ Δ = (s +ₘ IsMultiset.eraseOne Δ x) +ₘ ⦃x⦄ₘ := by
        rw [IsMultiset.union_assoc hs hr (IsMultiset.singleton_isMultiset x),
          IsMultiset.eraseOne_union_singleton hΔ.1 hx]
      apply ih (fun _ hy ↦ hsub (by simp [hy]))
      rw [IsMultiset.union_right_comm hs (IsMultiset.singleton_isMultiset x) hΔ.1, he] at hd
      rw [he]
      exact contraction (IsMultiset.union_isMultiset hs hr) hd
  exact hmain Γ h.isFormulaMultiset.1 hsub (wkMany hΔ h)

section

variable {m d : V}

private lemma shiftAt_singleton (hΓ : IsFormulaMultiset L Γ) (hp : IsFormula L p)
    (h : ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k (Γ +ₘ ⦃p⦄ₘ))) :
    Derivable L (multisetShiftAt L m Γ +ₘ ⦃shiftAt L m p⦄ₘ) := by
  simpa [multisetShiftAt_union_singleton hΓ hp] using h m (by simp)

private lemma shiftAt_pair (hΓ : IsFormulaMultiset L Γ) (hp : IsFormula L p) (hq : IsFormula L q)
    (h : ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k ((Γ +ₘ ⦃p⦄ₘ) +ₘ ⦃q⦄ₘ))) :
    Derivable L ((multisetShiftAt L m Γ +ₘ ⦃shiftAt L m p⦄ₘ) +ₘ ⦃shiftAt L m q⦄ₘ) := by
  simpa [multisetShiftAt_union_singleton hΓ hp] using
    shiftAt_singleton (hΓ.union (IsFormulaMultiset.singleton hp)) hq h

private lemma shiftAt_step (hd : Derivation L d)
    (ih : ∀ e < d, Derivation L e → ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k (fstIdx e))) :
    Derivable L (multisetShiftAt L m (fstIdx d)) := by
  apply hd.inductionStep (P := fun _ s ↦ Derivable L (multisetShiftAt L m s))
    (Q := fun _ s ↦ ∀ k ≤ m + 1, Derivable L (multisetShiftAt L k s)) ih
  · intro k r v hr hv
    rw [multisetShiftAt_union_singleton (IsFormulaMultiset.singleton
      (IsSemiformula.rel.mpr ⟨hr, hv⟩)) (IsSemiformula.nrel.mpr ⟨hr, hv⟩)]
    simpa [hr, hv.isUTerm] using identity hr (hv.termShiftAtVec (m := m))
  · intro Γ Δ p _ _ hΓ hΔ hp h₁ h₂
    rw [multisetShiftAt_union hΓ hΔ]
    exact cut hΓ.multisetShiftAt.1 hΔ.multisetShiftAt.1 (shiftAt_singleton hΓ hp h₁)
      (by simpa [shiftAt_neg hp.isUFormula] using shiftAt_singleton hΔ hp.neg h₂)
  · intro Γ p _ hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ hp]
    exact contraction hΓ.multisetShiftAt.1 (shiftAt_pair hΓ hp hp h)
  · intro Γ p _ hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ hp]
    exact wk hp.shiftAt (h m (by simp))
  · simpa using (verum (L := L) (V := V))
  · intro Γ p q _ hΓ hp hq h
    rw [multisetShiftAt_union_singleton hΓ (IsSemiformula.or.mpr ⟨hp, hq⟩),
      shiftAt_or hp.isUFormula hq.isUFormula]
    exact or hΓ.multisetShiftAt.1 (shiftAt_pair hΓ hp hq h)
  · intro Γ p q _ _ hΓ hp hq h₁ h₂
    rw [multisetShiftAt_union_singleton hΓ (IsSemiformula.and.mpr ⟨hp, hq⟩),
      shiftAt_and hp.isUFormula hq.isUFormula]
    exact and hΓ.multisetShiftAt.1 (shiftAt_singleton hΓ hp h₁) (shiftAt_singleton hΓ hq h₂)
  · intro Γ p _ hΓ hp h
    rw [multisetShiftAt_union_singleton hΓ (by simp [hp]), shiftAt_all hp.isUFormula]
    apply all hΓ.multisetShiftAt hp.shiftAt
    simpa [multisetShiftAt_union_singleton hΓ.multisetShift hp.free,
      multisetShiftAt_succ_multisetShift hΓ, shiftAt_succ_free hp] using h (m + 1) le_rfl
  · intro Γ p t _ hΓ hp ht h
    rw [multisetShiftAt_union_singleton hΓ (by simp [hp]), shiftAt_exs hp.isUFormula]
    apply exs hΓ.multisetShiftAt.1 hp.shiftAt ht.termShiftAt
    simpa [shiftAt_substs1 hp ht] using shiftAt_singleton hΓ (hp.substs1 ht) h

lemma shiftAt (h : Derivable L s) (m₀ : V) :
    Derivable L (multisetShiftAt L m₀ s) := by
  obtain ⟨d₀, rfl, hd₀⟩ := h
  let M := m₀ + d₀
  have hmain : ∀ d, ∀ m ≤ M, m + d ≤ M → Derivation L d →
      Derivable L (multisetShiftAt L m (fstIdx d)) := by
    intro d
    apply InductionOnHierarchy.order_induction_sigma 𝚺 1
      (P := fun e ↦ ∀ m ≤ M, m + e ≤ M → Derivation L e →
        Derivable L (multisetShiftAt L m (fstIdx e))) ?_ ?_ d
    · apply Bounding.HierarchySymbol.Definable.arithmetic_ball_le (by definability)
      apply Bounding.HierarchySymbol.Definable.imp (by definability)
      apply Bounding.HierarchySymbol.Definable.imp (by definability)
      definability
    intro d ih m _ hmd hd
    apply shiftAt_step (m := m) hd
    intro e he hd' k hk
    have hke : k + e ≤ M := calc
      k + e ≤ (m + 1) + e := add_le_add hk le_rfl
      _ = m + (e + 1) := by rw [add_assoc, add_comm 1 e]
      _ ≤ m + d := add_le_add le_rfl (succ_le_iff_lt.mpr he)
      _ ≤ M := hmd
    exact ih e he k (le_trans (by simp) hke) hke hd'
  exact hmain d₀ m₀ (by simp [M]) le_rfl hd₀

end

lemma shift (h : Derivable L s) : Derivable L (multisetShift L s) := by
  simpa [multisetShiftAt_zero h.isFormulaMultiset] using Derivable.shiftAt h 0

end Derivable

variable {T U : Theory L} [T.Δ₁] [U.Δ₁]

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
  ⟨fun v ↦ by simp [isAxiomMultiset, forall_le_eq_iff],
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
  ⟨IsSentenceMultiset.singleton_iff.mpr hs, IsMultiset.forall_mem_domain_singleton hT⟩

lemma union (ha : IsAxiomMultiset T a) (hb : IsAxiomMultiset T b) :
    IsAxiomMultiset T (a +ₘ b) :=
  ⟨ha.1.union hb.1, IsMultiset.forall_mem_domain_union ha.2 hb.2⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (ha : IsAxiomMultiset T a) :
    IsAxiomMultiset U a :=
  ⟨ha.1, fun p hp ↦ h (ha.2 p hp)⟩

end IsAxiomMultiset

/-! ### Theory proofs and provability predicate -/

variable (T)

def FormulaProof (p φ : V) : Prop :=
  IsAxiomMultiset T (π₁ p) ∧ DerivationOf L (π₂ p) (multisetNeg L (π₁ p) +ₘ ⦃φ⦄ₘ)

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

instance FormulaProof.defined : 𝚫ᴬ₁-Relation[V] FormulaProof T via formulaProof T := .mk
  ⟨fun v ↦ by simp [formulaProof, forall_le_eq_iff],
   fun v ↦ by simp [formulaProof, FormulaProof]⟩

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
    DerivationOf L (π₂ p) (multisetNeg L (π₁ p) +ₘ ⦃φ⦄ₘ) := h.2

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (hp : FormulaProof T p φ) :
    FormulaProof U p φ :=
  ⟨hp.1.of_ss h, hp.2⟩

lemma ofDerivation (hd : DerivationOf L d ⦃φ⦄ₘ) : FormulaProof T ⟪∅, d⟫ φ :=
  ⟨by simp, by simpa using hd⟩

end FormulaProof

namespace Proof

lemma isAxiomMultiset (h : Proof T p φ) : IsAxiomMultiset T (π₁ p) := h.2.isAxiomMultiset

lemma derivationOf (h : Proof T p φ) :
    DerivationOf L (π₂ p) (multisetNeg L (π₁ p) +ₘ ⦃φ⦄ₘ) := h.2.derivationOf

lemma isSentence (h : Proof T p φ) : IsSentence L φ := h.1

lemma isFormula (h : Proof T p φ) : IsFormula L φ := h.isSentence.isFormula

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) (hp : Proof T p φ) : Proof U p φ :=
  ⟨hp.1, hp.2.of_ss h⟩

lemma ofDerivation (hs : IsSentence L φ) (hd : DerivationOf L d ⦃φ⦄ₘ) : Proof T ⟪∅, d⟫ φ :=
  ⟨hs, FormulaProof.ofDerivation hd⟩

lemma unique (hφ : Proof T p φ) (hψ : Proof T p ψ) : φ = ψ := by
  have h := congrArg (IsMultiset.count · φ) (hφ.derivationOf.1.symm.trans hψ.derivationOf.1)
  by_contra hne
  simp [IsMultiset.count_singleton, hne] at h

end Proof

namespace Provable

lemma isSentence : Provable T φ → IsSentence L φ := fun ⟨_, hp⟩ ↦ hp.isSentence

lemma isFormula (h : Provable T φ) : IsFormula L φ := h.isSentence.isFormula

lemma formulaProvable : Provable T φ → FormulaProvable T φ := fun ⟨p, hp⟩ ↦ ⟨p, hp.2⟩

lemma of_ss (h : T.Δ₁Class (V := V) ⊆ U.Δ₁Class) : Provable T φ → Provable U φ :=
  fun ⟨p, hp⟩ ↦ ⟨p, hp.of_ss h⟩

lemma exists_proof_ge (h : Provable T φ) (a : V) : ∃ d, a ≤ d ∧ Proof T d φ := by
  obtain ⟨p, hp⟩ := h
  let Γ := multisetNeg L (π₁ p)
  have hΓ : IsMultiset Γ := hp.isAxiomMultiset.isFormulaMultiset.multisetNeg.isMultiset
  have hmain : ∃ d, a ≤ d ∧ DerivationOf L d (Γ +ₘ ⦃φ⦄ₘ) := by
    induction a using ISigma1.sigma1_succ_induction
    · definability
    case zero => exact ⟨π₂ p, by simp, hp.derivationOf⟩
    case succ a ih =>
      obtain ⟨d, had, hd⟩ := ih
      let e := wkRule (Γ +ₘ ⦃φ⦄ₘ) φ d
      have he : DerivationOf L e ((Γ +ₘ ⦃φ⦄ₘ) +ₘ ⦃φ⦄ₘ) :=
        ⟨by simp [e], Derivation.wkRule hp.isFormula hd⟩
      have hde : d < e := d_lt_wkRule _ _ _
      exact ⟨contractionRule Γ φ e, succ_le_iff_lt.mpr
        (had.trans_lt (hde.trans (d_lt_contractionRule _ _ _))), by simp,
        Derivation.contractionRule hΓ he⟩
  obtain ⟨d, had, hd⟩ := hmain
  exact ⟨⟪π₁ p, d⟫, had.trans (le_pair_right _ _), hp.isSentence,
    by simpa using hp.isAxiomMultiset, by simpa [Γ] using hd⟩

lemma ofDerivable (hs : IsSentence L φ) (h : Derivable L ⦃φ⦄ₘ) : Provable T φ := by
  obtain ⟨d, hd⟩ := h
  exact ⟨⟪∅, d⟫, Proof.ofDerivation hs hd⟩

lemma byAxm (hs : IsSentence L φ) (hT : φ ∈ T.Δ₁Class) : Provable T φ := by
  obtain ⟨d, hd⟩ := Derivable.eta hs.isFormula.neg
  exact ⟨⟪⦃φ⦄ₘ, d⟫, hs, by simpa using IsAxiomMultiset.singleton hs hT, by
    simpa [hs.isFormula.isUFormula.neg_neg] using hd⟩

end Provable

lemma FormulaProvable.provable (hs : IsSentence L φ) : FormulaProvable T φ → Provable T φ :=
  fun ⟨p, hp⟩ ↦ ⟨p, hs, hp⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping
