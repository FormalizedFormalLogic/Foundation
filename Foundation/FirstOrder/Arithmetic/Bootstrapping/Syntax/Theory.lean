module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.Vorspiel.Computability

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- The axioms of `T` are defined in `ℕ` by the `Γ`-prenex formula `prenex T Γ s` of level `s`. -/
class Presentation (T : Theory L) (Γ : Polarity) (s : ℕ) where
  prenex (T Γ s) : ℬ[<, ℒₒᵣ].Prenex Γ s Empty 1
  mem_iff : ∀ σ : Sentence L, ℕ↓[ℒₒᵣ] ⊧ prenex.val/[⌜σ⌝] ↔ σ ∈ T

variable [L.Primcodable]

class RE (T : Theory L) : Prop where
  re : REPred (· ∈ T)

protected class Primrec (T : Theory L) : Prop where
  primrec : PrimrecPred (· ∈ T)

instance {T : Theory L} [T.Primrec] : T.RE :=
  ⟨Theory.Primrec.primrec.computablePred.to_re⟩

namespace RE

variable {T U : Theory L}

omit [L.LORDefinable] in
lemma add (hT : T.RE) (hU : U.RE) : (T ∪ U).RE :=
  ⟨(REPred.or hT.re hU.re).of_eq fun _ ↦ Iff.rfl⟩

variable [L.DecidableEq]

omit [L.LORDefinable] in
lemma ofFinite (hT : Set.Finite T) : T.RE := by
  constructor;
  simpa using show REPred (· ∈ hT.toFinset) by
    induction hT.toFinset using Finset.induction_on with
    | empty => exact (REPred.const False).of_eq fun _ ↦ by simp
    | @insert σ s _ ih =>
      exact ((PrimrecPred.computablePred
        (Primrec.eq.comp Primrec.id (Primrec.const σ))).to_re.or ih).of_eq fun _ ↦ by simp

end RE

end FFL.FirstOrder.Theory

namespace FFL.FirstOrder.Theory

open FFL.FirstOrder.Arithmetic

variable {L : Language} [L.Encodable]
variable {T U : Theory L} {σ : Sentence L}

section

variable {V : Type*} [ORingStructure V]

def axiomClass (T : Theory L) [T.Presentation 𝚺 1] : Set V :=
  {p | V ⊧/![p] (Presentation.prenex T 𝚺 1).val}

def isAxiomWitness (T : Theory L) [T.Presentation 𝚺 1] : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Presentation.prenex T 𝚺 1).matrix.val

def IsAxiomWitness (T : Theory L) [T.Presentation 𝚺 1] (w p : V) : Prop :=
  V ⊧/![w, p] T.isAxiomWitness.val

variable [T.Presentation 𝚺 1]

instance axiomClass.defined :
    𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) via
      .mkSigma (Presentation.prenex T 𝚺 1).val Bounding.Prenex.val_hierarchy :=
  .mk fun v ↦ by simp [axiomClass, ← Matrix.fun_eq_vec_one]

instance axiomClass.definable : 𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) :=
  axiomClass.defined.to_definable

/-- instance for definability tactic -/
instance axiomClass.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] (· ∈ T.axiomClass) :=
  axiomClass.definable

instance IsAxiomWitness.defined : 𝚺ᴬ₀-Relation[V] T.IsAxiomWitness via T.isAxiomWitness :=
  .mk fun v ↦ by simp [IsAxiomWitness, ← Matrix.fun_eq_vec_two]

instance IsAxiomWitness.definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] T.IsAxiomWitness :=
  .of_zero IsAxiomWitness.defined.to_definable

lemma mem_axiomClass_iff {p : V} : p ∈ T.axiomClass ↔ ∃ w, T.IsAxiomWitness w p := by
  simp [axiomClass, IsAxiomWitness, isAxiomWitness, Bounding.Prenex.val]

variable [L.LORDefinable]

@[simp] lemma quote_mem_axiomClass_iff : (⌜σ⌝ : ℕ) ∈ T.axiomClass ↔ σ ∈ T := by
  simpa [axiomClass, models_iff, -Bounding.Prenex.val_sigmaInv] using
    Presentation.mem_iff (T := T) (Γ := 𝚺) (s := 1) σ

lemma exists_isAxiomWitness (h : σ ∈ T) : ∃ w : ℕ, T.IsAxiomWitness w ⌜σ⌝ :=
  mem_axiomClass_iff.mp (quote_mem_axiomClass_iff.mpr h)

noncomputable def axiomWitness (σ : Sentence L) (h : σ ∈ T) : ℕ :=
  (exists_isAxiomWitness h).choose

end

section

variable [T.Presentation 𝚺 1] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma isAxiomWitness_natCast_iff {w p : ℕ} :
    T.IsAxiomWitness (w : V) (p : V) ↔ T.IsAxiomWitness w p := by
  simpa using (Defined.sigmaZero_absolute V (R := fun v ↦ T.IsAxiomWitness (v 0) (v 1))
    (R' := fun v ↦ T.IsAxiomWitness (v 0) (v 1)) IsAxiomWitness.defined IsAxiomWitness.defined
    ![w, p]).symm

end

section

variable [L.LORDefinable] [T.Presentation 𝚺 1] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma isAxiomWitness_axiomWitness (h : σ ∈ T) :
    T.IsAxiomWitness (axiomWitness σ h : V) ⌜σ⌝ := by
  simpa [axiomWitness, Sentence.coe_quote_eq_quote] using
    isAxiomWitness_natCast_iff (V := V).mpr (exists_isAxiomWitness h).choose_spec

lemma quote_mem_axiomClass (h : σ ∈ T) : (⌜σ⌝ : V) ∈ T.axiomClass :=
  mem_axiomClass_iff.mpr ⟨_, isAxiomWitness_axiomWitness h⟩

lemma exists_mem_quote_eq_of_isAxiomWitness_natCast {w m : ℕ} (hm : L.IsSentence (m : V))
    (hw : T.IsAxiomWitness (w : V) m) : ∃ σ ∈ T, (⌜σ⌝ : ℕ) = m := by
  obtain ⟨σ, rfl⟩ := Language.IsSemisentence.sound_natCast (n := 0) (by simpa using hm)
  exact ⟨σ, quote_mem_axiomClass_iff.mp <| mem_axiomClass_iff.mpr
    ⟨w, isAxiomWitness_natCast_iff.mp hw⟩, rfl⟩

end

namespace Presentation

variable [L.LORDefinable]

section

variable {Γ : Polarity} {s : ℕ}

abbrev ofEq (dT : T.Presentation Γ s) (h : T = U) : U.Presentation Γ s where
  prenex := prenex T Γ s
  mem_iff := by rcases h; exact dT.mem_iff

instance empty : (∅ : Theory L).Presentation Γ s where
  prenex := .falsum
  mem_iff σ := by simp [models_iff, Bounding.Prenex.models_falsum, -Bounding.Prenex.val_sigmaInv]

abbrev singleton (φ : Sentence L) : Theory.Presentation {φ} Γ s where
  prenex := .ofΔ₀ ⟨“x. x = ↑(Encodable.encode φ)”,
    (Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp (by simp)⟩ Γ s
  mem_iff σ := by simp [models_iff, Bounding.Prenex.models_ofΔ₀, Sentence.quote_eq_encode]

instance (φ : Sentence L) : Theory.Presentation {φ} Γ s := singleton φ

end

abbrev add (dT : T.Presentation 𝚺 1) (dU : U.Presentation 𝚺 1) : (T ∪ U).Presentation 𝚺 1 where
  prenex := prenex T 𝚺 1 ⋎ prenex U 𝚺 1
  mem_iff σ := by
    have hT := dT.mem_iff σ;
    have hU := dU.mem_iff σ;
    simp_all [models_iff, Bounding.Prenex.or_succ_sigma, Bounding.Prenex.val,
      Bounding.Prenex.sigma, Bounding.Prenex.sigmaInv, exists_or]

instance [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] : (T ∪ U).Presentation 𝚺 1 :=
  add inferInstance inferInstance

abbrev ofList (l : List (Sentence L)) : Theory.Presentation {φ | φ ∈ l} 𝚺 1 :=
  match l with
  |     [] => empty.ofEq (by ext; simp)
  | φ :: l => ((singleton φ).add (ofList l)).ofEq (by ext; simp)

noncomputable abbrev ofFinite (T : Theory L) (h : Set.Finite T) : T.Presentation 𝚺 1 :=
  (ofList h.toFinset.toList).ofEq (by ext; simp)

instance insert {φ : Sentence L} [d : T.Presentation 𝚺 1] : (insert φ T).Presentation 𝚺 1 :=
  (d.add (singleton φ)).ofEq (by ext; simp)

noncomputable abbrev ofSigmaOne (φ : 𝚺ᴬ₁.Semisentence 1)
    (h : ∀ σ : Sentence L, ℕ ⊧/![⌜σ⌝] φ.val ↔ σ ∈ T) : T.Presentation 𝚺 1 where
  prenex := φ.sigma_prop.prenex
  mem_iff σ := by
    simpa [models_iff, Bounding.Hierarchy.prenex, -Bounding.Prenex.val_sigmaInv] using
      ((Bounding.Prenex.models_exists_prenex (Γ' := 𝚺) φ.sigma_prop).choose_spec
        ℕ ![⌜σ⌝] Empty.elim).symm.trans (h σ)

end Presentation

section

variable {V : Type*} [ORingStructure V]

@[simp] lemma mem_axiomClass_union [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] {p : V} :
    p ∈ (T ∪ U).axiomClass ↔ p ∈ T.axiomClass ∨ p ∈ U.axiomClass := by
  change V ⊧/![p] (Presentation.prenex T 𝚺 1 ⋎ Presentation.prenex U 𝚺 1).val ↔ _;
  simp [Bounding.Prenex.or_succ_sigma, Bounding.Prenex.val, Bounding.Prenex.sigma,
    Bounding.Prenex.sigmaInv, exists_or, axiomClass]

variable [L.LORDefinable]

@[simp] lemma axiomClass_empty : (∅ : Theory L).axiomClass = (∅ : Set V) := by
  ext p;
  exact iff_of_false (Bounding.Prenex.models_falsum ![p]).mp id

@[simp] lemma not_isAxiomWitness_empty {w p : V} :
    ¬(∅ : Theory L).IsAxiomWitness w p := fun h ↦ by
  simpa using mem_axiomClass_iff.mpr ⟨w, h⟩

end

end FFL.FirstOrder.Theory
