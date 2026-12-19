module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.Vorspiel.Computability

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- A `𝚺₁`-formula defining the codes of the axioms of `T` in `ℕ`. -/
class Numeration (T : Theory L) where
  τ : 𝚺ᴬ₁.Semisentence 1
  mem_iff : ∀ σ : Sentence L, ℕ ⊧/![⌜σ⌝] τ.val ↔ σ ∈ T

abbrev numeration (T : Theory L) [T.Numeration] : 𝚺ᴬ₁.Semisentence 1 := Numeration.τ T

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

variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T U : Theory L} {σ : Sentence L}

section

variable {V : Type*} [ORingStructure V]

def axiomClass (T : Theory L) [T.Numeration] : Set V := {p | V ⊧/![p] T.numeration.val}

noncomputable def axiomMatrix (T : Theory L) [T.Numeration] : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (ISigma1.exists_matrix_provable T.numeration.sigma_prop).choose.val

def IsAxiomWitness (T : Theory L) [T.Numeration] (w p : V) : Prop :=
  V ⊧/![w, p] T.axiomMatrix.val

variable [T.Numeration]

instance axiomClass.defined : 𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) via T.numeration :=
  .mk fun v ↦ by simp [axiomClass, ← Matrix.fun_eq_vec_one]

instance axiomClass.definable : 𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) :=
  axiomClass.defined.to_definable

/-- instance for definability tactic -/
instance axiomClass.definable' : 𝚺ᴬ_[0 + 1]-Predicate[V] (· ∈ T.axiomClass) :=
  axiomClass.definable

instance IsAxiomWitness.defined : 𝚺ᴬ₀-Relation[V] T.IsAxiomWitness via T.axiomMatrix :=
  .mk fun v ↦ by simp [IsAxiomWitness, ← Matrix.fun_eq_vec_two]

instance IsAxiomWitness.definable (ℌ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) :
    ℌ-Relation[V] T.IsAxiomWitness :=
  .of_zero IsAxiomWitness.defined.to_definable

end

section

variable [T.Numeration] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma mem_axiomClass_iff {p : V} : p ∈ T.axiomClass ↔ ∃ w, T.IsAxiomWitness w p :=
  (models_iff_of_provable_iff
    (ISigma1.exists_matrix_provable T.numeration.sigma_prop).choose_spec V ![p]).trans
    Semiformula.eval_ex

lemma isAxiomWitness_natCast_iff {w p : ℕ} :
    T.IsAxiomWitness (w : V) (p : V) ↔ T.IsAxiomWitness w p := by
  simpa using (Defined.sigmaZero_absolute V (R := fun v ↦ T.IsAxiomWitness (v 0) (v 1))
    (R' := fun v ↦ T.IsAxiomWitness (v 0) (v 1)) IsAxiomWitness.defined IsAxiomWitness.defined
    ![w, p]).symm

@[simp] lemma quote_mem_axiomClass_iff : (⌜σ⌝ : ℕ) ∈ T.axiomClass ↔ σ ∈ T :=
  Numeration.mem_iff σ

lemma exists_isAxiomWitness (h : σ ∈ T) : ∃ w : ℕ, T.IsAxiomWitness w ⌜σ⌝ :=
  mem_axiomClass_iff.mp (quote_mem_axiomClass_iff.mpr h)

noncomputable def axiomWitness (σ : Sentence L) (h : σ ∈ T) : ℕ :=
  (exists_isAxiomWitness h).choose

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

namespace Numeration

abbrev add (dT : T.Numeration) (dU : U.Numeration) : (T ∪ U).Numeration where
  τ := T.numeration ⋎ U.numeration
  mem_iff σ := by simp

instance [T.Numeration] [U.Numeration] : (T ∪ U).Numeration := add inferInstance inferInstance

abbrev ofEq (dT : T.Numeration) (h : T = U) : U.Numeration where
  τ := dT.τ
  mem_iff := by rcases h; exact dT.mem_iff

instance empty : Numeration (∅ : Theory L) where
  τ := ⊥
  mem_iff σ := by simp

abbrev singleton (φ : Sentence L) : Numeration {φ} where
  τ := .mkSigma “x. x = ↑(Encodable.encode φ)”
  mem_iff σ := by simp [Sentence.quote_eq_encode]

abbrev ofList (l : List (Sentence L)) : Numeration {φ | φ ∈ l} :=
  match l with
  |     [] => empty.ofEq (by ext; simp)
  | φ :: l => ((singleton φ).add (ofList l)).ofEq (by ext; simp)

noncomputable abbrev ofFinite (T : Theory L) (h : Set.Finite T) : T.Numeration :=
  (ofList h.toFinset.toList).ofEq (by ext; simp)

instance (φ : Sentence L) : Numeration {φ} := singleton φ

instance insert {φ : Sentence L} [d : T.Numeration] : (insert φ T).Numeration :=
  (d.add (singleton φ)).ofEq (by ext; simp)

end Numeration

section

variable {V : Type*} [ORingStructure V]

@[simp] lemma mem_axiomClass_union [T.Numeration] [U.Numeration] {p : V} :
    p ∈ (T ∪ U).axiomClass ↔ p ∈ T.axiomClass ∨ p ∈ U.axiomClass := by
  change V ⊧/![p] (T.numeration ⋎ U.numeration).val ↔ _;
  simp

@[simp] lemma axiomClass_empty : (∅ : Theory L).axiomClass = (∅ : Set V) := by
  ext p;
  change V ⊧/![p] (⊥ : 𝚺ᴬ₁.Semisentence 1).val ↔ _;
  simp

@[simp] lemma not_isAxiomWitness_empty [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {w p : V} :
    ¬(∅ : Theory L).IsAxiomWitness w p := fun h ↦ by
  simpa using mem_axiomClass_iff.mpr ⟨w, h⟩

end

end FFL.FirstOrder.Theory
