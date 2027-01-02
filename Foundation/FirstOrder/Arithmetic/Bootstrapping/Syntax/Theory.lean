module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.FreeVariables
public import Foundation.FirstOrder.Arithmetic.Prenex
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.Vorspiel.Computability

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
namespace FFL.FirstOrder.Theory

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-- The axioms of `T` are defined in `ℕ` by the `Γ`-prenex formula `formula T` of level `s`. -/
class Presentation (T : Theory L) (Γ : outParam Polarity) (s : outParam ℕ) where
  formula (T) : ArithmeticSemisentence 1
  prenexHierarchy (T) : ℬ[<, ℒₒᵣ].PrenexHierarchy Γ s formula
  mem_iff : ∀ σ : Sentence L, ℕ↓[ℒₒᵣ] ⊧ formula/[⌜σ⌝] ↔ σ ∈ T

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

namespace Presentation

/-- The presentation of `T` with its block of quantifiers contracted to a single one. -/
noncomputable def alternatingPrenex (T : Theory L) [T.Presentation 𝚺 1] :
    ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 1 Empty 1 :=
  (Bounding.prenexHierarchy_iff_exists_prenex.mp
    (prenexHierarchy T)).choose.toAlternatingPrenex ⟨_, rfl⟩

variable [T.Presentation 𝚺 1]

lemma models_alternatingPrenex {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗕𝚺1]
    (e : Fin 1 → V) : V ⊧/e (alternatingPrenex T).val ↔ V ⊧/e (formula T) := by
  have h := Bounding.prenexHierarchy_iff_exists_prenex.mp (prenexHierarchy T);
  exact (Bounding.Prenex.models_toAlternatingPrenex
    (directedCollection_of_models_CollectionOnPrenexHierarchy V 𝚺 1) h.choose e).trans <| by
    rw [← h.choose_spec];

lemma alternatingPrenex_eq {φ : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 1 Empty 1}
    (h : formula T = φ.val) (hφ : ∀ χ, φ.matrix.val ≠ ∃¹ χ) : alternatingPrenex T = φ :=
  Bounding.Prenex.toAlternatingPrenex_eq_of_val_eq
    ((Bounding.prenexHierarchy_iff_exists_prenex.mp
      (prenexHierarchy T)).choose_spec.symm.trans h) hφ

end Presentation

section

variable {V : Type*} [ORingStructure V]

def axiomClass (T : Theory L) [T.Presentation 𝚺 1] : Set V :=
  {p | V ⊧/![p] (Presentation.alternatingPrenex T).val}

noncomputable def isAxiomWitness (T : Theory L) [T.Presentation 𝚺 1] : 𝚺ᴬ₀.Semisentence 2 :=
  .mkSigma (Presentation.alternatingPrenex T).matrix.val

def IsAxiomWitness (T : Theory L) [T.Presentation 𝚺 1] (w p : V) : Prop :=
  V ⊧/![w, p] T.isAxiomWitness.val

variable [T.Presentation 𝚺 1]

instance axiomClass.defined :
    𝚺ᴬ₁-Predicate[V] (· ∈ T.axiomClass) via
      .mkSigma (Presentation.alternatingPrenex T).val
        Bounding.AlternatingPrenex.val_hierarchy :=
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
  simp [axiomClass, IsAxiomWitness, isAxiomWitness, Bounding.AlternatingPrenex.val,
    -Bounding.AlternatingPrenex.val_sigmaInv]

variable [L.LORDefinable]

@[simp] lemma quote_mem_axiomClass_iff : (⌜σ⌝ : ℕ) ∈ T.axiomClass ↔ σ ∈ T :=
  (Presentation.models_alternatingPrenex ![⌜σ⌝]).trans <| by
    simpa using Presentation.mem_iff (T := T) σ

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
  simpa [axiomWitness] using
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

noncomputable abbrev add (dT : T.Presentation 𝚺 1) (dU : U.Presentation 𝚺 1) :
    (T ∪ U).Presentation 𝚺 1 where
  formula := ((alternatingPrenex T).or ⟨_, rfl⟩ (alternatingPrenex U)).val
  prenexHierarchy := Bounding.AlternatingPrenex.val_prenexHierarchy
  mem_iff σ := by
    have h := directedCollection_of_models_CollectionOnPrenexHierarchy ℕ 𝚺 1;
    simpa [Bounding.AlternatingPrenex.models_or h, models_alternatingPrenex,
      -Bounding.AlternatingPrenex.val_sigmaInv]
      using or_congr (dT.mem_iff σ) (dU.mem_iff σ)

noncomputable instance [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] : (T ∪ U).Presentation 𝚺 1 :=
  add inferInstance inferInstance

variable [L.LORDefinable]

abbrev ofEq {Γ : Polarity} {s : ℕ} (dT : T.Presentation Γ s) (h : T = U) :
    U.Presentation Γ s where
  formula := dT.formula
  prenexHierarchy := dT.prenexHierarchy
  mem_iff := by rcases h; exact dT.mem_iff

instance empty : (∅ : Theory L).Presentation 𝚺 1 where
  formula := (Bounding.AlternatingPrenex.falsum : ℬ[<, ℒₒᵣ].AlternatingPrenex 𝚺 1 Empty 1).val
  prenexHierarchy := Bounding.AlternatingPrenex.val_prenexHierarchy
  mem_iff σ := by
    simp [Bounding.AlternatingPrenex.models_falsum,
      -Bounding.AlternatingPrenex.val_sigmaInv]

abbrev singleton (φ : Sentence L) : Theory.Presentation {φ} 𝚺 1 where
  formula := (Bounding.AlternatingPrenex.ofΔ₀ ⟨“x. x = ↑(Encodable.encode φ)”,
    (Bounding.Hierarchy.zero_iff_bounded (Γ := 𝚺)).mp (by simp)⟩ 𝚺 1).val
  prenexHierarchy := Bounding.AlternatingPrenex.val_prenexHierarchy
  mem_iff σ := by
    simp [Bounding.AlternatingPrenex.models_ofΔ₀, Sentence.quote_eq_encode,
      -Bounding.AlternatingPrenex.val_sigmaInv]

instance (φ : Sentence L) : Theory.Presentation {φ} 𝚺 1 := singleton φ

noncomputable abbrev ofList (l : List (Sentence L)) : Theory.Presentation {φ | φ ∈ l} 𝚺 1 :=
  match l with
  |     [] => empty.ofEq (by ext; simp)
  | φ :: l => ((singleton φ).add (ofList l)).ofEq (by ext; simp)

noncomputable abbrev ofFinite (T : Theory L) (h : Set.Finite T) : T.Presentation 𝚺 1 :=
  (ofList h.toFinset.toList).ofEq (by ext; simp)

noncomputable instance insert {φ : Sentence L} [d : T.Presentation 𝚺 1] :
    (insert φ T).Presentation 𝚺 1 :=
  (d.add (singleton φ)).ofEq (by ext; simp)

end Presentation

section

variable {V : Type*} [ORingStructure V]

@[simp] lemma mem_axiomClass_union [T.Presentation 𝚺 1] [U.Presentation 𝚺 1] {p : V} :
    p ∈ (T ∪ U).axiomClass ↔ p ∈ T.axiomClass ∨ p ∈ U.axiomClass := by
  have h : Bounding.DirectedCollection (ℬ := ℬ[<, ℒₒᵣ]) ⟨_, rfl⟩ V 0 :=
    ⟨fun h ↦ by omega, fun _ h ↦ by omega⟩;
  have e : Presentation.alternatingPrenex (T ∪ U) =
      (Presentation.alternatingPrenex T).or ⟨_, rfl⟩ (Presentation.alternatingPrenex U) :=
    Presentation.alternatingPrenex_eq rfl <| by
      simp [Bounding.AlternatingPrenex.or, Bounding.AlternatingPrenex.sigma];
  simp [axiomClass, e, Bounding.AlternatingPrenex.models_or_sigma h,
    -Bounding.AlternatingPrenex.val_sigmaInv]

variable [L.LORDefinable]

@[simp] lemma axiomClass_empty : (∅ : Theory L).axiomClass = (∅ : Set V) := by
  ext p;
  have e : Presentation.alternatingPrenex (∅ : Theory L) = .falsum :=
    Presentation.alternatingPrenex_eq rfl fun _ ↦ nofun;
  simp [axiomClass, e, Bounding.AlternatingPrenex.models_falsum,
    -Bounding.AlternatingPrenex.val_sigmaInv]

@[simp] lemma not_isAxiomWitness_empty {w p : V} :
    ¬(∅ : Theory L).IsAxiomWitness w p := fun h ↦ by
  simpa using mem_axiomClass_iff.mpr ⟨w, h⟩

end

end FFL.FirstOrder.Theory
