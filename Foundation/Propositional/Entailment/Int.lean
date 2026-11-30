module
public import Foundation.Propositional.Entailment.Minimal

@[expose] public section

namespace FFL.Axioms

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F]
variable (φ ψ χ : F)

protected abbrev EFQ := ⊥ 🡒 φ

end FFL.Axioms

namespace FFL.Entailment

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
variable {𝓢 : S} {φ ψ χ : F}

class HasAxiomEFQ (𝓢 : S) where
  efq {φ : F} : 𝓢 ⊢ Axioms.EFQ φ
export HasAxiomEFQ (efq)

attribute [simp] efq

@[grind ⇒] lemma of_O [ModusPonens 𝓢] [Entailment.HasAxiomEFQ 𝓢] (b : 𝓢 ⊢ ⊥) : 𝓢 ⊢ φ := efq ⨀ b

lemma unprovable_bot [ModusPonens 𝓢] [HasAxiomEFQ 𝓢] [Consistent 𝓢] : 𝓢 ⊬ ⊥ := fun h ↦
  have ⟨_, hφ⟩ := Consistent.exists_unprovable ‹_›; hφ (of_O h)

instance [(𝓢 : S) → ModusPonens 𝓢] [(𝓢 : S) → HasAxiomEFQ 𝓢] : DeductiveExplosion S :=
  ⟨fun b _ ↦ efq ⨀ b⟩

section

variable [Entailment.Minimal 𝓢]

namespace FiniteContext

instance [Entailment.HasAxiomEFQ 𝓢] (Γ : FiniteContext F 𝓢) : HasAxiomEFQ Γ := ⟨of efq⟩

instance [Entailment.HasAxiomEFQ 𝓢] : DeductiveExplosion (FiniteContext F 𝓢) := inferInstance

end FiniteContext

namespace Context

instance [Entailment.HasAxiomEFQ 𝓢] (Γ : Context F 𝓢) : HasAxiomEFQ Γ := ⟨of efq⟩

instance [Entailment.HasAxiomEFQ 𝓢] : DeductiveExplosion (FiniteContext F 𝓢) := inferInstance

end Context

end

end FFL.Entailment

namespace FFL.Entailment

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F] [DecidableEq F]
         {S : Type*} [Entailment S F]
         {𝓢 : S}
         {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ ξ : F}
         {Γ Δ : List F}

protected class Int (𝓢 : S) extends Entailment.Minimal 𝓢, Entailment.HasAxiomEFQ 𝓢

variable [Entailment.Int 𝓢]

namespace FiniteContext
instance (Γ : FiniteContext F 𝓢) : Entailment.Int Γ where
end FiniteContext

namespace Context
instance (Γ : Context F 𝓢) : Entailment.Int Γ where
end Context

open NegationEquiv
open FiniteContext
open List

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma efq_of_mem_either (h₁ : φ ∈ Γ) (h₂ : ∼φ ∈ Γ) : Γ ⊢[𝓢] ψ :=
  of_O <| bot_of_mem_either h₁ h₂

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CNC : 𝓢 ⊢ ∼φ 🡒 φ 🡒 ψ :=
  deduct' <| deduct <| efq_of_mem_either (φ := φ) (by simp) (by simp)

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCN : 𝓢 ⊢ φ 🡒 ∼φ 🡒 ψ :=
  deduct' <| deduct <| efq_of_mem_either (φ := φ) (by simp) (by simp)

omit [DecidableEq F] in
lemma C_of_N (h : 𝓢 ⊢ ∼φ) : 𝓢 ⊢ φ 🡒 ψ := C_trans (CO_of_N h) efq

omit [DecidableEq F] in
lemma CN_of_ (h : 𝓢 ⊢ φ) : 𝓢 ⊢ ∼φ 🡒 ψ := CCN ⨀ h

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CANC : 𝓢 ⊢ (∼φ ⋎ ψ) 🡒 (φ 🡒 ψ) := left_A_intro CNC implyK

omit [DecidableEq F] in
open scoped Classical in
lemma C_of_AN (b : 𝓢 ⊢ ∼φ ⋎ ψ) : 𝓢 ⊢ φ 🡒 ψ := CANC ⨀ b

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNNNNNNC : 𝓢 ⊢ (∼∼φ 🡒 ∼∼ψ) 🡒 ∼∼(φ 🡒 ψ) := by
  apply deduct';
  apply N_of_CO;
  apply deduct;
  have d₁ : [∼(φ 🡒 ψ), ∼∼φ 🡒 ∼∼ψ] ⊢[𝓢] ∼∼φ ⋏ ∼ψ := KNN_of_NA <| contra CANC ⨀ by_axm₀
  exact CO_of_N (by_axm₁ ⨀ K_left d₁) ⨀ K_right d₁

omit [DecidableEq F] in
open scoped Classical in
lemma NNC_of_CNNNN (b : 𝓢 ⊢ ∼∼φ 🡒 ∼∼ψ) : 𝓢 ⊢ ∼∼(φ 🡒 ψ) := CCNNNNNNC ⨀ b

section Conjunction

end Conjunction

section disjunction

variable {ι : Type*}

omit [DecidableEq F] in
theorem left_Disj_intro (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ Γ.disj 🡒 φ :=
  match Γ with
  |     [] => efq
  | ψ :: Γ => left_A_intro (b ψ (by simp)) <| left_Disj_intro Γ fun ψ h ↦ b ψ (by simp [h])

omit [DecidableEq F] in
lemma left_Disj₂_intro (Γ : List F) (b : (ψ : F) → ψ ∈ Γ → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ ⋁Γ 🡒 φ :=
  match Γ with
  |     [] => efq
  |    [ψ] => b _ (by simp)
  | ψ :: χ :: Γ => left_A_intro (b ψ (by simp)) <| left_Disj₂_intro _ fun ψ h ↦ b ψ (by simp [h])

omit [DecidableEq F] in
open scoped Classical in
lemma left_Disj'_intro (l : List ι) (ψ : ι → F) (b : ∀ i ∈ l, 𝓢 ⊢ ψ i 🡒 φ) : 𝓢 ⊢ l.disj' ψ 🡒 φ :=
  left_Disj₂_intro _ fun χ h ↦
    let ⟨i, hi, e⟩ := l.chooseX (ψ · = χ) (by simpa using h)
    e ▸ b i hi

lemma left_Fdisj_intro (s : Finset F) (b : (ψ : F) → ψ ∈ s → 𝓢 ⊢ ψ 🡒 φ) : 𝓢 ⊢ s.disj 🡒 φ :=
  left_Disj₂_intro _ fun ψ h ↦ b ψ (by simpa using h)

omit [DecidableEq F] in
open scoped Classical in
lemma left_Fdisj'_intro (s : Finset ι) (ψ : ι → F) (b : ∀ i ∈ s, 𝓢 ⊢ ψ i 🡒 φ) :
    𝓢 ⊢ (⩖ i ∈ s, ψ i) 🡒 φ :=
  left_Disj'_intro _ _ (by simpa)

omit [DecidableEq F] in
open scoped Classical in
lemma left_Udisj_intro [Fintype ι] (ψ : ι → F) (b : (i : ι) → 𝓢 ⊢ ψ i 🡒 φ) :
    𝓢 ⊢ (⩖ i, ψ i) 🡒 φ :=
  left_Fdisj'_intro _ _ (by simpa)

omit [DecidableEq F] in
lemma CDisj₂Disj₂_of_subset {Γ Δ : List F} (h : ∀ φ ∈ Γ, φ ∈ Δ) : 𝓢 ⊢ ⋁Γ 🡒 ⋁Δ :=
  left_Disj₂_intro _ fun ψ hψ ↦ right_Disj₂_intro _ (h ψ hψ)

omit [DecidableEq F] in
lemma EDisj₂AppendADisj₂Disj₂ : 𝓢 ⊢ ⋁(Γ ++ Δ) 🡘 ⋁Γ ⋎ ⋁Δ :=
  E_intro
    (left_Disj₂_intro _ fun _ h ↦ (mem_append.mp h).elim
      (right_A_intro_left <| right_Disj₂_intro _ ·) (right_A_intro_right <| right_Disj₂_intro _ ·))
    (left_A_intro (CDisj₂Disj₂_of_subset fun _ ↦ mem_append_left _)
      (CDisj₂Disj₂_of_subset fun _ ↦ mem_append_right _))

omit [DecidableEq F] in
lemma Disj₂Append_iff_ADisj₂Disj₂ : 𝓢 ⊢ ⋁(Γ ++ Δ) ↔ 𝓢 ⊢ ⋁Γ ⋎ ⋁Δ := iff_of_E EDisj₂AppendADisj₂Disj₂

omit [DecidableEq F] in
lemma CDisj₂_iff_CADisj₂ : 𝓢 ⊢ φ 🡒 ⋁(ψ :: Γ) ↔ 𝓢 ⊢ φ 🡒 ψ ⋎ ⋁Γ := by
  induction Γ with
  | nil =>
    simp only [disj₂_singleton, disj₂_nil];
    constructor;
    · intro h; exact C_trans h or₁;
    · intro h; exact C_trans h <| left_A_intro C_id efq;
  | cons ψ ih => simp;

@[simp]
lemma CDisj₂ADisj₂Remove : 𝓢 ⊢ ⋁Γ 🡒 φ ⋎ ⋁(Γ.remove φ) :=
  left_Disj₂_intro _ fun ψ hψ ↦
    if e : ψ = φ then e ▸ or₁
    else right_A_intro_right <| right_Disj₂_intro _ <| List.mem_remove_iff.mpr ⟨hψ, e⟩

omit [DecidableEq F] in
lemma left_Disj₂_intro' (hd : ∀ ψ ∈ Γ, ψ = φ) : 𝓢 ⊢ ⋁Γ 🡒 φ :=
  left_Disj₂_intro _ fun ψ hψ ↦ hd ψ hψ ▸ C_id

omit [DecidableEq F] in
lemma of_Disj₂_of_mem_eq (hd : ∀ ψ ∈ Γ, ψ = φ) (h : 𝓢 ⊢ ⋁Γ) : 𝓢 ⊢ φ := (left_Disj₂_intro' hd) ⨀ h

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CDisj₂FDisj {Γ : Finset F} : 𝓢 ⊢ ⋁Γ.toList 🡒 Γ.disj :=
  left_Disj₂_intro _ fun _ hψ ↦ right_Fdisj_intro _ (by simpa using hψ)

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CFDisjDisj₂ {Γ : Finset F} : 𝓢 ⊢ Γ.disj 🡒 ⋁Γ.toList :=
  left_Fdisj_intro _ fun _ hψ ↦ right_Disj₂_intro _ (by simpa)

omit [DecidableEq F] in
open scoped Classical in
lemma CFDisjFDisj_of_subset {Γ Δ : Finset F} (h : Γ ⊆ Δ) : 𝓢 ⊢ Γ.disj 🡒 Δ.disj :=
  left_Fdisj_intro _ fun _ hψ ↦ right_Fdisj_intro _ (h hψ)

lemma EDisj₂FDisj {Γ : List F} : 𝓢 ⊢ ⋁Γ 🡘 Γ.toFinset.disj :=
  E_intro (left_Disj₂_intro _ fun _ h ↦ right_Fdisj_intro _ (by simpa using h))
    (left_Fdisj_intro _ fun _ h ↦ right_Disj₂_intro _ (by simpa using h))

lemma EDisj₂FDisj_doubleton : 𝓢 ⊢ ⋁[φ, ψ] 🡘 Finset.disj {φ, ψ} := by
  convert EDisj₂FDisj (𝓢 := 𝓢) (Γ := [φ, ψ]);
  simp;

lemma EConj₂FConj_doubleton : 𝓢 ⊢ ⋁[φ, ψ] ↔ 𝓢 ⊢ Finset.disj {φ, ψ} :=
  iff_of_E EDisj₂FDisj_doubleton

@[simp]
lemma CAFDisjinsertFDisj {Γ : Finset F} : 𝓢 ⊢ φ ⋎ Γ.disj 🡒 (insert φ Γ).disj :=
  left_A_intro (right_Fdisj_intro _ (by simp)) (CFDisjFDisj_of_subset (by simp))

@[simp]
lemma CinsertFDisjAFDisj {Γ : Finset F} : 𝓢 ⊢ (insert φ Γ).disj 🡒 φ ⋎ Γ.disj :=
  left_Fdisj_intro _ fun _ hψ ↦ (Finset.mem_insert.mp hψ).elim
    (· ▸ or₁) (right_A_intro_right <| right_Fdisj_intro _ ·)

@[simp] lemma CAFdisjFdisjUnion {Γ Δ : Finset F} : 𝓢 ⊢ Γ.disj ⋎ Δ.disj 🡒 (Γ ∪ Δ).disj :=
  left_A_intro (CFDisjFDisj_of_subset (by simp)) (CFDisjFDisj_of_subset (by simp))

@[simp]
lemma CFdisjUnionAFdisj {Γ Δ : Finset F} : 𝓢 ⊢ (Γ ∪ Δ).disj 🡒 Γ.disj ⋎ Δ.disj :=
  left_Fdisj_intro _ fun _ hψ ↦ (Finset.mem_union.mp hψ).elim
    (right_A_intro_left <| right_Fdisj_intro _ ·) (right_A_intro_right <| right_Fdisj_intro _ ·)

lemma left_Fdisj_intro' {Γ : Finset _} (hd : ∀ ψ ∈ Γ, ψ = φ) : 𝓢 ⊢ Γ.disj 🡒 φ :=
  left_Fdisj_intro _ fun ψ hψ ↦ hd ψ hψ ▸ C_id

end disjunction

section

variable {Γ Δ : Finset F}

lemma CFConjFDisj_of_A (hφψ : φ ⋎ ψ ∈ Γ) (hφ : φ ∈ Δ) (hψ : ψ ∈ Δ) : 𝓢 ⊢ Γ.conj 🡒 Δ.disj :=
  C_trans (left_Fconj_intro hφψ) (left_A_intro (right_Fdisj_intro _ hφ) (right_Fdisj_intro _ hψ))

end

section

omit [DecidableEq F] in
/-- List version of `CNAKNN` -/
@[simp]
lemma CNDisj₁Conj₂ : 𝓢 ⊢ ∼⋁Γ 🡒 ⋀(Γ.map (∼·)) := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, List.disj₂_cons_nonempty, List.map_cons,
      List.map_eq_nil_iff, List.conj₂_cons_nonempty];
    exact C_trans CNAKNN (CKK_of_C' ih)

/-- Finset version of `CNAKNN` -/
@[simp]
lemma CNFdisjFconj {Γ : Finset F} : 𝓢 ⊢ ∼Γ.disj 🡒 (Γ.image (∼·)).conj :=
  C_replace (contra CDisj₂FDisj)
    (CConj₂Conj₂_of_provable fun _ hφ ↦ FiniteContext.by_axm (by simpa using hφ))
    (CNDisj₁Conj₂ (Γ := Γ.toList))

omit [DecidableEq F] in
/-- Finset version of `CKNNNA` -/
@[simp]
lemma CConj₂NNDisj₂ : 𝓢 ⊢ ⋀Γ.map (∼·) 🡒 ∼⋁Γ := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp;
  | hsingle => simp;
  | hcons φ Γ hΓ ih =>
    simp_all only [ne_eq, not_false_eq_true, List.disj₂_cons_nonempty, List.map_cons,
      List.map_eq_nil_iff, List.conj₂_cons_nonempty];
    exact C_trans (CKK_of_C' ih) CKNNNA

/-- Finset version of `CKNNNA` -/
@[simp]
lemma CFconjNNFconj {Γ : Finset F} : 𝓢 ⊢ (Γ.image (∼·)).conj 🡒 ∼Γ.disj :=
  C_replace (CConj₂Conj₂_of_provable fun _ hφ ↦ FiniteContext.by_axm (by simpa using hφ))
    (contra CFDisjDisj₂) (CConj₂NNDisj₂ (Γ := Γ.toList))

end

section consistency

omit [DecidableEq F] in
lemma inconsistent_of_provable_of_unprovable {φ : F}
    (hp : 𝓢 ⊢ φ) (hn : 𝓢 ⊢ ∼φ) : Inconsistent 𝓢 := fun _ ↦ of_O (neg_mdp hn hp)

end consistency

end FFL.Entailment

end
