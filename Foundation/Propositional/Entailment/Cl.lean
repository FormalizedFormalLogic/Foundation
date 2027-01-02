module
public import Foundation.Propositional.Entailment.Int

@[expose] public section

namespace FFL.Axioms

variable {F : Type*} [LogicalConnective F]
variable (φ : F)

protected abbrev DNE := ∼∼φ 🡒 φ

protected abbrev LEM := φ ⋎ ∼φ

end FFL.Axioms

namespace FFL.Entailment

variable {F : Type*} [LogicalConnective F] [LogicalNeutral F] [DecidableEq F]
         {S : Type*} [Entailment S F]
         {𝓢 : S}
         {φ φ₁ φ₂ ψ ψ₁ ψ₂ χ ξ : F}
         {Γ Δ : List F}

/-- Classical logic. -/
protected class Cl (𝓢 : S) extends Entailment.Minimal 𝓢 where
  dne {φ : F} : 𝓢 ⊢ Axioms.DNE φ
export Entailment.Cl (dne)

attribute [simp, grind .] dne

variable [Entailment.Cl 𝓢]

instance (Γ : FiniteContext F 𝓢) : Entailment.Cl Γ where
  dne := FiniteContext.of dne

instance (Γ : Context F 𝓢) : Entailment.Cl Γ where
  dne := Context.of dne

omit [DecidableEq F] in
lemma of_NN (b : 𝓢 ⊢ ∼∼φ) : 𝓢 ⊢ φ := dne ⨀ b

omit [DecidableEq F] in
@[simp, grind =] lemma NN_iff : 𝓢 ⊢ ∼∼φ ↔ 𝓢 ⊢ φ := ⟨of_NN, dni'⟩

open FiniteContext
open List

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma dn : 𝓢 ⊢ φ 🡘 ∼∼φ := E_intro dni dne

omit [DecidableEq F] in
open scoped Classical in
lemma A_of_ANNNN (d : 𝓢 ⊢ ∼∼φ ⋎ ∼∼ψ) : 𝓢 ⊢ φ ⋎ ψ :=
  of_C_of_C_of_A (C_trans dne orInst₁) (C_trans dne orInst₂) d

omit [DecidableEq F] in
open scoped Classical in
lemma CN_of_CN_left (b : 𝓢 ⊢ ∼φ 🡒 ψ) : 𝓢 ⊢ ∼ψ 🡒 φ := C_trans (contra b) dne

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNCN' : 𝓢 ⊢ (∼φ 🡒 ψ) 🡒 (∼ψ 🡒 φ) := deduct' <| CN_of_CN_left FiniteContext.id

omit [DecidableEq F] in
open scoped Classical in
lemma C_of_CNN (b : 𝓢 ⊢ ∼φ 🡒 ∼ψ) : 𝓢 ⊢ ψ 🡒 φ := C_trans dni (CN_of_CN_left b)

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CCNNC : 𝓢 ⊢ (∼φ 🡒 ∼ψ) 🡒 (ψ 🡒 φ) := deduct' <| C_of_CNN FiniteContext.id

omit [DecidableEq F] in
open scoped Classical in
lemma EN_of_EN_right (h : 𝓢 ⊢ φ 🡘 ∼ψ) : 𝓢 ⊢ ∼φ 🡘 ψ :=
  E_intro (CN_of_CN_left <| K_right h) (CN_of_CN_right <| K_left h)

omit [DecidableEq F] in
open scoped Classical in
lemma EN_of_EN_left (h : 𝓢 ⊢ ∼φ 🡘 ψ) : 𝓢 ⊢ φ 🡘 ∼ψ := E_symm <| EN_of_EN_right <| E_symm h

omit [DecidableEq F] in
open scoped Classical in
lemma ECCOO : 𝓢 ⊢ φ 🡘 ((φ 🡒 ⊥) 🡒 ⊥) := E_trans dn ENNCCOO

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma CNKANN : 𝓢 ⊢ ∼(φ ⋏ ψ) 🡒 (∼φ ⋎ ∼ψ) :=
  CN_of_CN_left <| C_trans CNAKNN (CKK_of_C_of_C dne dne)

omit [DecidableEq F] in
open scoped Classical in
lemma ANN_of_NK (b : 𝓢 ⊢ ∼(φ ⋏ ψ)) : 𝓢 ⊢ ∼φ ⋎ ∼ψ := CNKANN ⨀ b

omit [DecidableEq F] in
open scoped Classical in
lemma AN_of_C (d : 𝓢 ⊢ φ 🡒 ψ) : 𝓢 ⊢ ∼φ ⋎ ψ := by
  apply of_NN;
  apply N_of_CO;
  apply deduct';
  have d₁ : [∼(∼φ ⋎ ψ)] ⊢[𝓢] ∼∼φ ⋏ ∼ψ := KNN_of_NA FiniteContext.id;
  exact CO_of_N (K_left d₁) ⨀ (of (contra d) ⨀ K_right d₁)

omit [DecidableEq F] in
open scoped Classical in
lemma CCAN : 𝓢 ⊢ (φ 🡒 ψ) 🡒 (∼φ ⋎ ψ) := deduct' <| AN_of_C FiniteContext.id

omit [DecidableEq F] in
open scoped Classical in
instance : Entailment.Int 𝓢 where
  efq := C_of_CNN <| C_trans (K_left neg_equiv) <| C_trans (C_swap implyK) (K_right neg_equiv)

omit [DecidableEq F] in
open scoped Classical in
@[simp, grind .] lemma lem : 𝓢 ⊢ Axioms.LEM φ := A_of_ANNNN <| AN_of_C dni

omit [DecidableEq F] in
open scoped Classical in
lemma CNC_of_C_of_CN (hpq : 𝓢 ⊢ φ 🡒 ψ) (hpnr : 𝓢 ⊢ φ 🡒 ∼ξ) : 𝓢 ⊢ φ 🡒 ∼(ψ 🡒 ξ) :=
  deduct' <| (contra <| CCAN) ⨀
    (NA_of_KNN <| K_intro (dni' <| of' hpq ⨀ FiniteContext.by_axm)
      (of' hpnr ⨀ FiniteContext.by_axm))

omit [DecidableEq F] in
open scoped Classical in
theorem of_A_of_N (b : 𝓢 ⊢ φ ⋎ ψ) (d : 𝓢 ⊢ ∼φ) : 𝓢 ⊢ ψ := A_cases (C_of_CNN (dhyp d)) (C_id) b

omit [DecidableEq F] in
open scoped Classical in
theorem ECAN : 𝓢 ⊢ (φ 🡒 ψ) 🡘 (∼φ ⋎ ψ) := E_intro CCAN (deduct' (A_cases CNC implyK by_axm₀))

section

omit [DecidableEq F] in
open scoped Classical in
@[simp]
lemma CNDisj₂NConj₂ {Γ : List F} : 𝓢 ⊢ ∼⋁(Γ.map (∼·)) 🡒 ⋀Γ := by
  induction Γ using List.induction_with_singleton with
  | hcons φ Γ hΓ ih =>
    simpa [hΓ] using C_trans (contra <| CAA_of_C_right dne) <|
      C_trans CNAKNN (CKK_of_C_of_C dne (C_trans dne ih))
  | _ => simp

lemma CNFdisj₂NFconj₂ {Γ : Finset F} : 𝓢 ⊢ ∼(Γ.image (∼·)).disj 🡒 Γ.conj :=
  C_replace (contra <| left_Disj₂_intro _ fun _ hψ ↦ right_Fdisj_intro _ (by simpa using hψ))
    CConj₂FConj (CNDisj₂NConj₂ (Γ := Γ.toList))

end

section consistency

omit [Entailment.Cl 𝓢]

variable [AdjunctiveSet F S] [Axiomatized S] [Deduction S] [∀ 𝓢 : S, Entailment.Cl 𝓢]

omit [DecidableEq F] in
open scoped Classical in
lemma provable_iff_inconsistent_adjoin {φ : F} :
    𝓢 ⊢ φ ↔ Inconsistent (adjoin (∼φ) 𝓢) := by
  constructor
  · intro h
    apply inconsistent_of_provable_of_unprovable (φ := φ)
    · exact Axiomatized.to_adjoin h
    · exact Axiomatized.adjoin _ _
  · intro h
    exact of_NN <| N_of_CO <| Deduction.ofInsert (h _)

omit [DecidableEq F] in
open scoped Classical in
lemma unprovable_iff_consistent_adjoin {φ : F} :
    𝓢 ⊬ φ ↔ Consistent (adjoin (∼φ) 𝓢) := by
  simpa using provable_iff_inconsistent_adjoin.not

end consistency

section

omit [DecidableEq F] in
open scoped Classical in
@[simp] lemma peirce : 𝓢 ⊢ ((φ 🡒 ψ) 🡒 φ) 🡒 φ :=
  of_C_of_C_of_A implyK (deduct' <| deduct <| by_axm₀ ⨀ (of CNC ⨀ by_axm₁)) lem

end

section

variable {G T : Type*} [Entailment T G] [LogicalConnective G] [LogicalNeutral G] {𝓣 : T}

abbrev Cl.ofEquiv (𝓢 : S) [Entailment.Cl 𝓢] (𝓣 : T) (f : G →ˡᶜ F) (e : ∀ φ, 𝓢 ⊢ f φ ↔ 𝓣 ⊢ φ) :
    Entailment.Cl 𝓣 where
  mdp {φ ψ} dpq dp := (e ψ).mp <| (by simpa using (e (φ 🡒 ψ)).mpr dpq) ⨀ (e φ).mpr dp
  neg_equiv := (e _).mp (by simp)
  verum := (e _).mp (by simp)
  implyK := (e _).mp (by simp)
  implyS := (e _).mp (by simp)
  andElim₁ := (e _).mp (by simp)
  andElim₂ := (e _).mp (by simp)
  andInst := (e _).mp (by simp)
  orInst₁ := (e _).mp (by simp)
  orInst₂ := (e _).mp (by simp)
  orElim := (e _).mp (by simp)
  dne := (e _).mp (by simp)

end

section

variable {S F : Type*} [LogicalConnective F] [LogicalNeutral F] [Entailment S F]
         {𝓢 : S} [Entailment.Int 𝓢]

open FiniteContext

/-- Intuitionistic logic with the law of excluded middle is classical. -/
lemma Cl.of_lem (lem : ∀ φ : F, 𝓢 ⊢ Axioms.LEM φ) : Entailment.Cl 𝓢 where
  dne := deduct' <| of_C_of_C_of_A C_id (deduct <| of_O <| CO_of_N by_axm₁ ⨀ by_axm₀) (of (lem _))

end

end FFL.Entailment

end
