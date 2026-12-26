module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Hierarchy
public import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Numerations and r.e. presentations of arithmetic theories

The induction schemata over all formulas, over `ℬ[<, ℒₒᵣ].Hierarchy Γ s` and over the
prenex classes are numerated by `𝚺₁`-formulas, hence so are `𝗣𝗔`, `𝗜𝗡𝗗⁺ Γ s` (in particular
`𝗜𝚺⁺ n`) and `𝗜𝗡𝗗 Γ s`; `𝗣𝗔` and `𝗜𝗡𝗗⁺ Γ s` are also recursively enumerable.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic

open FFL.FirstOrder.Theory Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable instance PeanoMinus.sigma1_presentation : (𝗣𝗔⁻ : ArithmeticTheory).Presentation 𝚺 1 :=
  Theory.Presentation.ofFinite _ PeanoMinus.finite

/-! ## The code of `succInd` as a function of the code of its body -/

section succInd

/-- The code of the substitution vector `![t]`. -/
def substCode {k : ℕ} (t : ArithmeticSemiterm ℕ k) : ℕ :=
  Matrix.vecToNat fun i ↦ Encodable.encode (![t] i)

lemma substCode_eq {k : ℕ} (t : ArithmeticSemiterm ℕ k) :
    substCode t = SemitermVec.val (![⌜t⌝] : SemitermVec ℕ ℒₒᵣ 1 k) := by
  rw [substCode, ← natCast_nat (Matrix.vecToNat _), ← Semiterm.quote_eq_encode' (V := ℕ) ![t]];
  congr 1;
  funext i;
  simp [Matrix.cons_val_fin_one];

noncomputable def indBodyVal (k : V) : V :=
  imp ℒₒᵣ (subst ℒₒᵣ ↑(substCode (‘0’ : ArithmeticSemiterm ℕ 0)) k)
    (imp ℒₒᵣ (qqAll (imp ℒₒᵣ k (subst ℒₒᵣ ↑(substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1)) k)))
      (qqAll k))

lemma indBodyVal_quote (γ : ArithmeticSemiproposition 1) :
    indBodyVal (⌜γ⌝ : ℕ) = (⌜succInd γ⌝ : ℕ) := by
  have e : (⌜succInd γ⌝ : Bootstrapping.Semiformula ℕ ℒₒᵣ 0) =
      ⌜γ ⇜ ![(‘0’ : ArithmeticSemiterm ℕ 0)]⌝
        🡒 ((∀¹ (⌜γ⌝ 🡒 ⌜γ ⇜ ![(‘#0 + 1’ : ArithmeticSemiterm ℕ 1)]⌝)) 🡒 ∀¹ ⌜γ⌝) := by
    unfold succInd;
    rw [show γ ⇜ (![#0] : Fin 1 → ArithmeticSemiterm ℕ 1) = γ by simp];
    simp;
  change _ = (⌜succInd γ⌝ : Bootstrapping.Semiformula ℕ ℒₒᵣ 0).val;
  rw [e];
  simp [indBodyVal, substCode_eq, Matrix.constant_eq_singleton];
  rfl;

noncomputable def indBodyValGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y k.
    ∃ a, !(substsGraph ℒₒᵣ) a ↑(substCode (‘0’ : ArithmeticSemiterm ℕ 0)) k ∧
    ∃ s1, !(substsGraph ℒₒᵣ) s1 ↑(substCode (‘#0 + 1’ : ArithmeticSemiterm ℕ 1)) k ∧
    ∃ i1, !(impGraph ℒₒᵣ) i1 k s1 ∧
    ∃ qa1, !qqAllDef qa1 i1 ∧
    ∃ qak, !qqAllDef qak k ∧
    ∃ i2, !(impGraph ℒₒᵣ) i2 qa1 qak ∧
    !(impGraph ℒₒᵣ) y a i2”

instance indBodyVal.defined : 𝚺ᴬ₁-Function₁ (indBodyVal : V → V) via indBodyValGraph :=
  .mk fun v ↦ by simp [indBodyValGraph, numeral_eq_natCast, indBodyVal]

end succInd

/-! ## Recognizing the induction schema on codes -/

section InductionR

/-- `InductionR S p` holds when `p` codes `∀¹* β` for a formula `β` such that `β`, with its bound
variables replaced by free ones, is `succInd ψ` for some `ψ` with `S ⌜ψ⌝`. -/
def InductionR (S : V → Prop) (p : V) : Prop :=
  ∃ b K, p = qqAlls b (bv ℒₒᵣ b) ∧ IsUFormula ℒₒᵣ b ∧ IsSemiformula ℒₒᵣ 1 K ∧ S K ∧
    subst ℒₒᵣ (fvarVec (bv ℒₒᵣ b)) b = indBodyVal K

noncomputable def chInd (cond : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. ∃ b K m, !(bvGraph ℒₒᵣ) m b ∧ !qqAllsDef p b m ∧ !(isUFormula ℒₒᵣ).sigma b ∧
    !(isSemiformula ℒₒᵣ).sigma 1 K ∧ !cond K ∧
    ∃ fv, !fvarVecDef fv m ∧ ∃ s, !(substsGraph ℒₒᵣ) s fv b ∧ !indBodyValGraph s K”

instance InductionR.defined {S : V → Prop} {cond : 𝚺ᴬ₁.Semisentence 1}
    [hcond : 𝚺ᴬ₁-Predicate[V] S via cond] :
    𝚺ᴬ₁-Predicate[V] (InductionR S : V → Prop) via chInd cond := .mk fun v ↦ by
  simp [chInd, InductionR, Bounding.HierarchySymbol.Semiformula.val_sigma]

lemma InductionR.mono {S S' : V → Prop} (hS : ∀ K, S K → S' K) {p : V} :
    InductionR S p → InductionR S' p :=
  fun ⟨b, K, hp, hb, hK, hKS, h⟩ ↦ ⟨b, K, hp, hb, hK, hS K hKS, h⟩

private lemma allClosure_eq_univCl' {m : ℕ} (β : ArithmeticSemiproposition m)
    (hfree : β.freeVariables = ∅) (hbv : bv ℒₒᵣ (⌜β⌝ : ℕ) = m) :
    (∀¹* β : ArithmeticSemiproposition 0)
      = (β ⇜ fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ)).univCl' := by
  obtain ⟨χ, hχ⟩ : ∃ χ, β ⇜ (fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ)) = χ := ⟨_, rfl⟩;
  rw [hχ];
  have hcodeβ : (⌜(Rew.fixitr 0 m ▹ χ : ArithmeticSemiproposition (0 + m))⌝ : ℕ) = ⌜β⌝ := by
    have : (Rew.fixitr 0 m ▹ χ : ArithmeticSemiproposition (0 + m))
        = Rew.castLE (Nat.le_add_left m 0) ▹ β := by
      rw [← hχ, ← TransitiveRewriting.comp_app];
      apply Semiformula.rew_eq_of_funEqOn;
      · intro x; simp [Rew.comp_app, Rew.fixitr_fvar, Fin.ext_iff];
      · intro x hx; simp [Semiformula.FVar?, hfree] at hx;
    rw [this, Semiformula.quote_castLE];
  have hfvle : χ.fvSup ≤ m := by
    by_contra! h;
    have hx := Semiformula.fvar?_fvSup_pred χ (by omega);
    rw [← hχ] at hx;
    rcases Semiformula.fvar?_rew hx with (⟨i, hi⟩ | ⟨z, hz, -⟩);
    · have : χ.fvSup - 1 = i := by
        simpa [hχ, Rew.subst_bvar, Semiterm.FVar?, Semiterm.freeVariables_fvar] using hi;
      omega;
    · simp [Semiformula.FVar?, hfree] at hz;
  have hcode : (⌜(Rew.fixitr 0 m ▹ χ : ArithmeticSemiproposition (0 + m))⌝ : ℕ)
      = ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : ArithmeticSemiproposition (0 + χ.fvSup))⌝ := by
    have : (Rew.fixitr 0 m ▹ χ : ArithmeticSemiproposition (0 + m))
        = Rew.castLE (by omega : 0 + χ.fvSup ≤ 0 + m) ▹ (Rew.fixitr 0 χ.fvSup ▹ χ) := by
      rw [← TransitiveRewriting.comp_app];
      apply Semiformula.rew_eq_of_funEqOn₀;
      intro x hx;
      have := Semiformula.lt_fvSup_of_fvar? hx;
      simp [Rew.comp_app, Rew.fixitr_fvar, this, show x < m by omega];
    rw [this, Semiformula.quote_castLE];
  have hm : m = χ.fvSup := by rw [← hbv, ← hcodeβ, hcode]; exact bv_quote_fixitr χ;
  apply (Semiformula.quote_inj_iff (V := ℕ)).mp;
  rw [quote_allClosure, Semiformula.univCl', quote_allClosure, ← hcodeβ, hcode, hm];
  simp;

lemma inductionR_quote_iff {S : ℕ → Prop} {C : ArithmeticSemiproposition 1 → Prop}
    (hS : ∀ γ, S (⌜γ⌝ : ℕ) ↔ C γ) (σ : ArithmeticSentence) :
    InductionR S (⌜σ⌝ : ℕ) ↔ σ ∈ InductionScheme ℒₒᵣ C := by
  constructor;
  · rintro ⟨b, K, hp, hU, hK, hKS, hsubst⟩;
    obtain ⟨γ, rfl⟩ := IsSemiformula.sound hK;
    obtain ⟨m, hbv⟩ : ∃ m, bv ℒₒᵣ b = m := ⟨_, rfl⟩;
    obtain ⟨β, rfl⟩ := IsSemiformula.sound (hbv ▸ hU.isSemiformula);
    rw [hbv] at hp hsubst;
    have hβγ : β ⇜ (fun i : Fin m ↦ (&↑i : SyntacticTerm ℒₒᵣ)) = succInd γ :=
      (Semiformula.quote_inj_iff (V := ℕ)).mp <| by
        simpa [hsubst, indBodyVal_quote] using (subst_fvarVec_quote' (V := ℕ) β).symm;
    have hσ : (σ : ArithmeticProposition) = ∀¹* β := (Semiformula.quote_inj_iff (V := ℕ)).mp <| by
      rw [← Sentence.quote_def, hp];
      simp [quote_allClosure];
    have hfree : β.freeVariables = ∅ := by
      simpa using (congrArg Semiformula.freeVariables hσ).symm;
    use γ, (hS γ).mp hKS;
    apply (Semiformula.coe_inj _ _).mp;
    simp [hσ, allClosure_eq_univCl' β hfree hbv, hβγ];
  · rintro ⟨ψ, hψ, rfl⟩;
    set χ := succInd ψ;
    have hbv : bv ℒₒᵣ (⌜(Rew.fixitr 0 χ.fvSup ▹ χ : ArithmeticSemiproposition (0 + χ.fvSup))⌝ : ℕ)
        = (0 + χ.fvSup : ℕ) := (bv_quote_fixitr χ).trans (zero_add _).symm;
    rw [Sentence.quote_def, Semiformula.coe_univCl_eq_univCl', quote_univCl', natCast_nat];
    use ⌜(Rew.fixitr 0 χ.fvSup ▹ χ : ArithmeticSemiproposition (0 + χ.fvSup))⌝, ⌜ψ⌝;
    rw [hbv];
    and_intros;
    · rfl;
    · exact (Semiformula.quote_isSemiformula _).isUFormula;
    · simp;
    · exact (hS ψ).mpr hψ;
    · simpa [quote_subst_fvar_fixitr, indBodyVal_quote]
        using subst_fvarVec_quote' (V := ℕ) (Rew.fixitr 0 χ.fvSup ▹ χ);

end InductionR

/-! ## Numerations and r.e. presentations -/

section presentation

noncomputable abbrev InductionScheme.sigma1_presentation_of {C : ArithmeticSemiproposition 1 → Prop}
    {S : ℕ → Prop} (cond : 𝚺ᴬ₁.Semisentence 1) [𝚺ᴬ₁-Predicate S via cond]
    (hC : ∀ γ, S ⌜γ⌝ ↔ C γ) : (InductionScheme ℒₒᵣ C).Presentation 𝚺 1 where
  prenex := (chInd cond).sigma_prop.alternatingPrenex.toPrenex
  mem_iff σ := by
    simpa [models_iff, Bounding.Hierarchy.models_alternatingPrenex,
      -Bounding.AlternatingPrenex.val_sigmaInv]
      using inductionR_quote_iff hC σ

private lemma InductionScheme.mem_axiomClass_sigma1_presentation_of
    {C : ArithmeticSemiproposition 1 → Prop} {S : ℕ → Prop} {S' : V → Prop}
    (cond : 𝚺ᴬ₁.Semisentence 1) [𝚺ᴬ₁-Predicate S via cond] [𝚺ᴬ₁-Predicate S' via cond]
    (hC : ∀ γ, S ⌜γ⌝ ↔ C γ) {p : V} :
    letI := InductionScheme.sigma1_presentation_of cond hC
    p ∈ (InductionScheme ℒₒᵣ C).axiomClass ↔ InductionR S' p := by
  let := InductionScheme.sigma1_presentation_of cond hC;
  have e : Presentation.alternatingPrenex (InductionScheme ℒₒᵣ C) =
      (chInd cond).sigma_prop.alternatingPrenex :=
    Bounding.AlternatingPrenex.toAlternatingPrenex_toPrenex _ _;
  change V ⊧/![p] (Presentation.alternatingPrenex (InductionScheme ℒₒᵣ C)).val ↔ _;
  rw [e];
  exact (models_iff_of_provable_iff
    ((chInd cond).sigma_prop.provable_alternatingPrenex 𝗜𝚺₁) V ![p]).symm.trans <|
    InductionR.defined.df ![p]

instance : 𝚺ᴬ₁-Predicate[V] (fun _ ↦ True) via ⊤ := .mk fun _ ↦ by simp

instance IsHierarchy.defined_sigma (Γ : Polarity) (s : ℕ) :
    𝚺ᴬ₁-Predicate[V] IsHierarchy Γ s via (isHierarchy Γ s).sigma := .mk fun _ ↦ by
  simp [Bounding.HierarchySymbol.Semiformula.val_sigma]

instance IsPrenexHierarchy.defined_sigma (Γ : Polarity) (s : ℕ) :
    𝚺ᴬ₁-Predicate[V] IsPrenexHierarchy Γ s via (isPrenexHierarchy Γ s).sigma := .mk fun _ ↦ by
  simp [Bounding.HierarchySymbol.Semiformula.val_sigma]

noncomputable instance InductionScheme.sigma1_presentation_univ :
    (InductionScheme ℒₒᵣ fun _ ↦ True).Presentation 𝚺 1 :=
  InductionScheme.sigma1_presentation_of (S := fun _ ↦ True) ⊤ fun _ ↦ Iff.rfl

noncomputable instance InductionScheme.sigma1_presentation_hierarchy (Γ : Polarity) (s : ℕ) :
    (InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ s)).Presentation 𝚺 1 :=
  InductionScheme.sigma1_presentation_of (isHierarchy Γ s).sigma isHierarchy_quote_iff_s

noncomputable instance InductionScheme.sigma1_presentation_prenexHierarchy (Γ : Polarity) (s : ℕ) :
    (InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s)).Presentation 𝚺 1 :=
  InductionScheme.sigma1_presentation_of (isPrenexHierarchy Γ s).sigma isPrenexHierarchy_quote_iff_s

variable {Γ : Polarity} {s : ℕ} {p : V}

lemma Peano.mem_axiomClass_iff :
    p ∈ 𝗣𝗔.axiomClass ↔ p ∈ 𝗣𝗔⁻.axiomClass ∨ InductionR (fun _ ↦ True) p :=
  mem_axiomClass_union.trans <| .or .rfl <|
    InductionScheme.mem_axiomClass_sigma1_presentation_of (S := fun _ ↦ True)
      ⊤ fun _ ↦ Iff.rfl

lemma InductionOnHierarchy.mem_axiomClass_iff :
    p ∈ (𝗜𝗡𝗗⁺ Γ s).axiomClass ↔ p ∈ 𝗣𝗔⁻.axiomClass ∨ InductionR (IsHierarchy Γ s) p :=
  mem_axiomClass_union.trans <| .or .rfl <|
    InductionScheme.mem_axiomClass_sigma1_presentation_of
      (isHierarchy Γ s).sigma isHierarchy_quote_iff_s

lemma InductionOnPrenexHierarchy.mem_axiomClass_iff :
    p ∈ (𝗜𝗡𝗗 Γ s).axiomClass ↔ p ∈ 𝗣𝗔⁻.axiomClass ∨ InductionR (IsPrenexHierarchy Γ s) p :=
  mem_axiomClass_union.trans <| .or .rfl <|
    InductionScheme.mem_axiomClass_sigma1_presentation_of
      (isPrenexHierarchy Γ s).sigma isPrenexHierarchy_quote_iff_s

lemma _root_.FFL.FirstOrder.Theory.RE.of_sigma1_presentation (T : ArithmeticTheory)
    [T.Presentation 𝚺 1] : T.RE := ⟨by
  have h : REPred (· ∈ T.axiomClass (V := ℕ)) := rePred_iff_sigma1.mpr axiomClass.definable
  exact (h.comp Computable.encode).of_eq fun σ ↦ by simp [← Sentence.quote_eq_encode_nat]⟩

lemma _root_.FFL.FirstOrder.Theory.RE.range_subst_numeral (φ : ArithmeticSemisentence 1) :
    Theory.RE (Set.range fun n : ℕ ↦ (φ/[↑n] : ArithmeticSentence)) := ⟨by
  have h₁ : REPred fun x : ℕ ↦ ∃ n, subst ℒₒᵣ ?[Arithmetic.numeral n] ⌜φ⌝ = x :=
    rePred_iff_sigma1.mpr (by definability)
  have h₂ (n : ℕ) : subst ℒₒᵣ ?[Arithmetic.numeral n] ⌜φ⌝ = ⌜(φ/[↑n] : ArithmeticSentence)⌝ := by
    simp [Sentence.quote_def, Semiformula.quote_def, Rewriting.emb_subst_eq_subst_coe₁]
  exact (h₁.comp Computable.encode).of_eq fun σ ↦ by simp [h₂, ← Sentence.quote_eq_encode_nat]⟩

instance : (InductionScheme ℒₒᵣ fun _ ↦ True).RE := .of_sigma1_presentation _

instance (Γ : Polarity) (s : ℕ) : (InductionScheme ℒₒᵣ (ℬ[<, ℒₒᵣ].Hierarchy Γ s)).RE :=
  .of_sigma1_presentation _

instance : 𝗣𝗔.RE := .of_sigma1_presentation _

instance (Γ : Polarity) (s : ℕ) : (𝗜𝗡𝗗⁺ Γ s).RE := .of_sigma1_presentation _

end presentation

end FFL.FirstOrder.Arithmetic
