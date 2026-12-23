module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables
public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.Vorspiel.Computability

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- The axioms of `T` are defined in `ℕ` by the `Γ`-formula `T.numeration Γ`. -/
class DefinableOn (T : Theory L) (Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) where
  numeration (T Γ) : Γ.Semisentence 1
  mem_iff : ∀ σ : Sentence L, ℕ ⊧/![⌜σ⌝] numeration.val ↔ σ ∈ T

@[inherit_doc] notation Γ "-Definable " T => DefinableOn T Γ

export DefinableOn (numeration)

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

def axiomClass (T : Theory L) [𝚺ᴬ₁-Definable T] : Set V := {p | V ⊧/![p] (T.numeration 𝚺ᴬ₁).val}

noncomputable def isAxiomWitness (T : Theory L) [𝚺ᴬ₁-Definable T] : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (ISigma1.exists_matrix_provable (T.numeration 𝚺ᴬ₁).sigma_prop).choose.val

def IsAxiomWitness (T : Theory L) [𝚺ᴬ₁-Definable T] (w p : V) : Prop :=
  V ⊧/![w, p] T.isAxiomWitness.val

variable [𝚺ᴬ₁-Definable T]

instance axiomClass.defined : 𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) via T.numeration 𝚺ᴬ₁ :=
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

end

section

variable [𝚺ᴬ₁-Definable T] {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma mem_axiomClass_iff {p : V} : p ∈ T.axiomClass ↔ ∃ w, T.IsAxiomWitness w p :=
  (models_iff_of_provable_iff
    (ISigma1.exists_matrix_provable (T.numeration 𝚺ᴬ₁).sigma_prop).choose_spec V ![p]).trans
    Semiformula.eval_ex

lemma isAxiomWitness_natCast_iff {w p : ℕ} :
    T.IsAxiomWitness (w : V) (p : V) ↔ T.IsAxiomWitness w p := by
  simpa using (Defined.sigmaZero_absolute V (R := fun v ↦ T.IsAxiomWitness (v 0) (v 1))
    (R' := fun v ↦ T.IsAxiomWitness (v 0) (v 1)) IsAxiomWitness.defined IsAxiomWitness.defined
    ![w, p]).symm

@[simp] lemma quote_mem_axiomClass_iff : (⌜σ⌝ : ℕ) ∈ T.axiomClass ↔ σ ∈ T :=
  DefinableOn.mem_iff σ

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

namespace DefinableOn

variable {Γ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]}

abbrev add (dT : Γ-Definable T) (dU : Γ-Definable U) : Γ-Definable (T ∪ U) where
  numeration := T.numeration Γ ⋎ U.numeration Γ
  mem_iff σ := by simp [dT.mem_iff, dU.mem_iff]

instance [Γ-Definable T] [Γ-Definable U] : Γ-Definable (T ∪ U) := add inferInstance inferInstance

abbrev ofEq (dT : Γ-Definable T) (h : T = U) : Γ-Definable U where
  numeration := T.numeration Γ
  mem_iff := by rcases h; exact dT.mem_iff

instance empty : Γ-Definable (∅ : Theory L) where
  numeration := ⊥
  mem_iff σ := by simp

abbrev singleton (φ : Sentence L) : Γ-Definable {φ} where
  numeration := .ofZero (.mkSigma “x. x = ↑(Encodable.encode φ)” : 𝚺ᴬ₀.Semisentence 1) Γ
  mem_iff σ := by simp [Sentence.quote_eq_encode]

abbrev ofList (l : List (Sentence L)) : Γ-Definable {φ | φ ∈ l} :=
  match l with
  |     [] => empty.ofEq (by ext; simp)
  | φ :: l => ((singleton φ).add (ofList l)).ofEq (by ext; simp)

noncomputable abbrev ofFinite (T : Theory L) (h : Set.Finite T) : Γ-Definable T :=
  (ofList h.toFinset.toList).ofEq (by ext; simp)

instance (φ : Sentence L) : Γ-Definable {φ} := singleton φ

instance insert {φ : Sentence L} [d : Γ-Definable T] : Γ-Definable (insert φ T) :=
  (d.add (singleton φ)).ofEq (by ext; simp)

end DefinableOn

section

variable {V : Type*} [ORingStructure V]

@[simp] lemma mem_axiomClass_union [𝚺ᴬ₁-Definable T] [𝚺ᴬ₁-Definable U] {p : V} :
    p ∈ (T ∪ U).axiomClass ↔ p ∈ T.axiomClass ∨ p ∈ U.axiomClass := by
  change V ⊧/![p] (T.numeration 𝚺ᴬ₁ ⋎ U.numeration 𝚺ᴬ₁).val ↔ _;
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
