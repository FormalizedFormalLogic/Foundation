module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Typed
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Iteration

/-!
# Typed internal $\mathbf{LK}$ derivations and theory proofs

These types package Foundation's arithmetic codes with their well-formedness proofs.
The interface is specific to this formalization. In particular, `TProof` allows the open
premises used by universal introduction.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open scoped FFL.FirstOrder.Arithmetic.IsMultiset

namespace FFL

open FirstOrder Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

namespace FirstOrder.Arithmetic.Bootstrapping

section typed_theory

abbrev tmem (φ : Formula V L) (T : Theory L) [T.Δ₁] : Prop := φ.val ∈ T.Δ₁Class

scoped infix:50 " ∈' " => tmem

end typed_theory

section typed_sequent

variable (V L)

structure Sequent where
  val : V
  val_formulaMultiset : IsFormulaMultiset L val

attribute [simp] Sequent.val_formulaMultiset

variable {V L}

instance : Zero (Sequent V L) := ⟨⟨∅, IsFormulaMultiset.empty⟩⟩

instance : EmptyCollection (Sequent V L) := ⟨0⟩

noncomputable instance : Singleton (Formula V L) (Sequent V L) :=
  ⟨fun φ ↦ ⟨⦃φ.val⦄ₘ, IsFormulaMultiset.singleton φ.isSemiformula⟩⟩

noncomputable instance : Add (Sequent V L) :=
  ⟨fun Γ Δ ↦ ⟨Γ.val +ₘ Δ.val, Γ.val_formulaMultiset.union Δ.val_formulaMultiset⟩⟩

instance : Membership (Formula V L) (Sequent V L) := ⟨fun Γ φ ↦ φ.val ∈ domain Γ.val⟩

namespace Sequent

variable {Γ Δ Ξ : Sequent V L} {φ ψ : Formula V L}

lemma mem_iff : φ ∈ Γ ↔ φ.val ∈ domain Γ.val := Iff.rfl

@[simp] lemma val_zero : (0 : Sequent V L).val = ∅ := rfl

@[simp] lemma val_empty : (∅ : Sequent V L).val = ∅ := rfl

@[simp] lemma val_singleton (φ : Formula V L) : ({φ} : Sequent V L).val = ⦃φ.val⦄ₘ := rfl

@[simp] lemma val_add (Γ Δ : Sequent V L) : (Γ + Δ).val = Γ.val +ₘ Δ.val := rfl

@[simp] lemma not_mem_zero (φ : Formula V L) : φ ∉ (0 : Sequent V L) := by simp [mem_iff]

@[simp] lemma not_mem_empty (φ : Formula V L) : φ ∉ (∅ : Sequent V L) := by simp [mem_iff]

@[simp] lemma mem_singleton_iff : φ ∈ ({ψ} : Sequent V L) ↔ φ = ψ := by
  simp [mem_iff, Semiformula.val_inj]

@[simp] lemma mem_add_iff : φ ∈ Γ + Δ ↔ φ ∈ Γ ∨ φ ∈ Δ := by simp [mem_iff]

lemma ext' (h : Γ.val = Δ.val) : Γ = Δ := by rcases Γ; rcases Δ; simpa using h

lemma add_comm (Γ Δ : Sequent V L) : Γ + Δ = Δ + Γ :=
  ext' (IsMultiset.union_comm Γ.val_formulaMultiset.1 Δ.val_formulaMultiset.1)

lemma add_assoc (Γ Δ Ξ : Sequent V L) : (Γ + Δ) + Ξ = Γ + (Δ + Ξ) :=
  ext' (IsMultiset.union_assoc
    Γ.val_formulaMultiset.1 Δ.val_formulaMultiset.1 Ξ.val_formulaMultiset.1)

@[simp] lemma add_zero (Γ : Sequent V L) : Γ + 0 = Γ :=
  ext' (IsMultiset.union_empty Γ.val_formulaMultiset.1)

@[simp] lemma zero_add (Γ : Sequent V L) : 0 + Γ = Γ :=
  ext' (IsMultiset.empty_union Γ.val_formulaMultiset.1)

noncomputable def shift (Γ : Sequent V L) : Sequent V L :=
  ⟨multisetShift L Γ.val, Γ.val_formulaMultiset.multisetShift⟩

@[simp] lemma val_shift (Γ : Sequent V L) : Γ.shift.val = multisetShift L Γ.val := rfl

@[simp] lemma shift_zero : (0 : Sequent V L).shift = 0 := ext' (by simp [shift])

@[simp] lemma shift_singleton (φ : Formula V L) : ({φ} : Sequent V L).shift = {φ.shift} :=
  ext' (by simp [shift, Semiformula.shift])

@[simp] lemma shift_add (Γ Δ : Sequent V L) : (Γ + Δ).shift = Γ.shift + Δ.shift :=
  ext' (multisetShift_union Γ.val_formulaMultiset Δ.val_formulaMultiset)

noncomputable def neg (Γ : Sequent V L) : Sequent V L :=
  ⟨multisetNeg L Γ.val, Γ.val_formulaMultiset.multisetNeg⟩

@[simp] lemma val_neg (Γ : Sequent V L) : Γ.neg.val = multisetNeg L Γ.val := rfl

@[simp] lemma neg_zero : (0 : Sequent V L).neg = 0 := ext' (by simp [neg])

@[simp] lemma neg_singleton (φ : Formula V L) : ({φ} : Sequent V L).neg = {∼φ} :=
  ext' (by simp [neg, Semiformula.val_neg])

@[simp] lemma neg_add (Γ Δ : Sequent V L) : (Γ + Δ).neg = Γ.neg + Δ.neg :=
  ext' (multisetNeg_union Γ.val_formulaMultiset Δ.val_formulaMultiset)

end Sequent

end typed_sequent

section typed_derivation

structure TDerivation (Γ : Sequent V L) where
  val : V
  derivationOf : DerivationOf L val Γ.val

attribute [simp] TDerivation.derivationOf

noncomputable def _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.Derivable.toTDerivation
    (Γ : Sequent V L) (h : Derivable L Γ.val) : TDerivation Γ :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

variable {Γ : Sequent V L}

lemma TDerivation.toDerivable (d : TDerivation Γ) : Derivable L Γ.val :=
  ⟨d.val, d.derivationOf⟩

namespace TDerivation

variable {Δ : Sequent V L} {φ ψ : Formula V L} {k : ℕ}

protected noncomputable def cast (e : Γ = Δ) (d : TDerivation Γ) : TDerivation Δ := e ▸ d

@[simp] lemma cast_val (e : Γ = Δ) (d : TDerivation Γ) : (d.cast e).val = d.val := by
  subst e; rfl

noncomputable def identity (r : L.Rel k) (v : TermVec V L k) :
    TDerivation ({Semiformula.rel r v} + {Semiformula.nrel r v}) :=
  ⟨idRule ↑k ⌜r⌝ v.val, by simp [Semiformula.rel, Semiformula.nrel],
    Derivation.idRule (by simp) v.isSemitermVec⟩

@[simp] lemma identity_val (r : L.Rel k) (v : TermVec V L k) :
    (identity r v).val = idRule ↑k ⌜r⌝ v.val := rfl

noncomputable def cut (d₁ : TDerivation (Γ + {φ})) (d₂ : TDerivation (Δ + {∼φ})) :
    TDerivation (Γ + Δ) :=
  ⟨cutRule Γ.val Δ.val φ.val d₁.val d₂.val, by simp,
    Derivation.cutRule Γ.val_formulaMultiset.1 Δ.val_formulaMultiset.1
      d₁.derivationOf (by simpa [Semiformula.val_neg] using d₂.derivationOf)⟩

@[simp] lemma cut_val (d₁ : TDerivation (Γ + {φ})) (d₂ : TDerivation (Δ + {∼φ})) :
    (cut d₁ d₂).val = cutRule Γ.val Δ.val φ.val d₁.val d₂.val := rfl

noncomputable def contraction (d : TDerivation ((Γ + {φ}) + {φ})) : TDerivation (Γ + {φ}) :=
  ⟨contractionRule Γ.val φ.val d.val, by simp,
    Derivation.contractionRule Γ.val_formulaMultiset.1 d.derivationOf⟩

@[simp] lemma contraction_val (d : TDerivation ((Γ + {φ}) + {φ})) :
    (contraction d).val = contractionRule Γ.val φ.val d.val := rfl

noncomputable def weakening (φ : Formula V L) (d : TDerivation Γ) : TDerivation (Γ + {φ}) :=
  ⟨wkRule Γ.val φ.val d.val, by simp, Derivation.wkRule φ.isSemiformula d.derivationOf⟩

@[simp] lemma weakening_val (φ : Formula V L) (d : TDerivation Γ) :
    (weakening φ d).val = wkRule Γ.val φ.val d.val := rfl

noncomputable def verum : TDerivation ({⊤} : Sequent V L) :=
  ⟨verumRule, by simp, Derivation.verumRule⟩

@[simp] lemma verum_val : (verum (V := V) (L := L)).val = verumRule := rfl

noncomputable def or (d : TDerivation ((Γ + {φ}) + {ψ})) : TDerivation (Γ + {φ ⋎ ψ}) :=
  ⟨orRule Γ.val φ.val ψ.val d.val, by simp,
    Derivation.orRule Γ.val_formulaMultiset.1 d.derivationOf⟩

@[simp] lemma or_val (d : TDerivation ((Γ + {φ}) + {ψ})) :
    (or d).val = orRule Γ.val φ.val ψ.val d.val := rfl

noncomputable def and (dp : TDerivation (Γ + {φ})) (dq : TDerivation (Γ + {ψ})) :
    TDerivation (Γ + {φ ⋏ ψ}) :=
  ⟨andRule Γ.val φ.val ψ.val dp.val dq.val, by simp,
    Derivation.andRule Γ.val_formulaMultiset.1 dp.derivationOf dq.derivationOf⟩

@[simp] lemma and_val (dp : TDerivation (Γ + {φ})) (dq : TDerivation (Γ + {ψ})) :
    (and dp dq).val = andRule Γ.val φ.val ψ.val dp.val dq.val := rfl

section

variable {φ : Semiformula V L 1}

noncomputable def all (d : TDerivation (Γ.shift + {φ.free})) :
    TDerivation (Γ + {∀¹ φ}) :=
  ⟨allRule Γ.val φ.val d.val, by simp,
    Derivation.allRule Γ.val_formulaMultiset (by simp)
      (by simpa [Sequent.val_shift, Semiformula.free_val] using d.derivationOf)⟩

@[simp] lemma all_val (d : TDerivation (Γ.shift + {φ.free})) :
    (all d).val = allRule Γ.val φ.val d.val := rfl

noncomputable def exs (t : Term V L)
    (d : TDerivation (Γ + {φ.subst ![t]})) : TDerivation (Γ + {∃¹ φ}) :=
  ⟨exsRule Γ.val φ.val t.val d.val, by simp,
    Derivation.exsRule Γ.val_formulaMultiset.1 (by simp) t.isSemiterm
      (by simpa [Semiformula.val_substs, substs1] using d.derivationOf)⟩

@[simp] lemma exs_val (t : Term V L)
    (d : TDerivation (Γ + {φ.subst ![t]})) :
    (exs t d).val = exsRule Γ.val φ.val t.val d.val := rfl

end

noncomputable def eta (φ : Formula V L) : TDerivation ({φ} + {∼φ}) :=
  Derivable.toTDerivation _ (by simpa [Semiformula.val_neg] using Derivable.eta φ.isSemiformula)

noncomputable def wkMany (Δ : Sequent V L) (d : TDerivation Γ) : TDerivation (Γ + Δ) :=
  Derivable.toTDerivation _ (Derivable.wkMany Δ.val_formulaMultiset d.toDerivable)

noncomputable def contra (d : TDerivation Γ) (h : ∀ φ : Formula V L, φ ∈ Γ → φ ∈ Δ) :
    TDerivation Δ :=
  Derivable.toTDerivation _ <| Derivable.contra Δ.val_formulaMultiset (fun p hp ↦ by
    have hfp : IsFormula L p := Γ.val_formulaMultiset.2 p hp
    exact h ⟨p, hfp⟩ hp) d.toDerivable

noncomputable def shift (d : TDerivation Γ) : TDerivation Γ.shift :=
  Derivable.toTDerivation _ (Derivable.shift d.toDerivable)

noncomputable def em (φ : Formula V L) (h : φ ∈ Γ := by simp) (hn : ∼φ ∈ Γ := by simp) :
    TDerivation Γ :=
  (eta φ).contra fun ψ hψ ↦ by
    rcases Sequent.mem_add_iff.mp hψ with hψ | hψ
    · rwa [Sequent.mem_singleton_iff.mp hψ]
    · rwa [Sequent.mem_singleton_iff.mp hψ]

noncomputable def verum' (h : ⊤ ∈ Γ := by simp) : TDerivation Γ :=
  verum.contra fun ψ hψ ↦ by rwa [Sequent.mem_singleton_iff.mp hψ]

noncomputable def orRule (φ ψ : Formula V L) (h : φ ⋎ ψ ∈ Γ := by simp)
    (d : TDerivation (Γ + {φ} + {ψ})) : TDerivation Γ :=
  (or d).contra fun χ hχ ↦ by
    simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ
    rcases hχ with hχ | rfl
    · exact hχ
    · exact h

noncomputable def andRule (φ ψ : Formula V L) (h : φ ⋏ ψ ∈ Γ := by simp)
    (dp : TDerivation (Γ + {φ})) (dq : TDerivation (Γ + {ψ})) : TDerivation Γ :=
  (and dp dq).contra fun χ hχ ↦ by
    simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ
    rcases hχ with hχ | rfl
    · exact hχ
    · exact h

noncomputable def orInv (d : TDerivation (Γ + {φ ⋎ ψ})) : TDerivation ((Γ + {φ}) + {ψ}) := by
  have h1 : TDerivation (((Γ + {φ}) + {ψ}) + {φ ⋎ ψ}) :=
    d.contra fun χ hχ ↦ by simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ ⊢; tauto
  have h2 : TDerivation (((Γ + {φ}) + {ψ}) + {∼(φ ⋎ ψ)}) := by
    simp only [LogicalConnective.DeMorgan.or]
    exact and (em φ) (em ψ)
  exact (cut h1 h2).contra fun χ hχ ↦ by
    simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ ⊢; tauto

variable {φ : Semiformula V L 1} in
noncomputable def specialize (d : TDerivation (Γ + {∀¹ φ})) (t : Term V L) :
    TDerivation (Γ + {φ.subst ![t]}) := by
  have h2 : TDerivation ({φ.subst ![t]} + {∼(∀¹ φ)}) := by
    rw [Semiformula.neg_all]
    exact exs t ((eta (φ.subst ![t])).cast (by simp))
  exact cut d h2

end TDerivation

/-! ### Typed internal theory proofs -/

/-- Auxiliary theories for the typed internal proof. -/
structure InternalTheory (V : Type*) (L : Language) [L.Encodable] [L.LORDefinable] where
  theory : Theory L
  Δ₁ : theory.Δ₁

instance : CoeOut (InternalTheory V L) (Theory L) := ⟨InternalTheory.theory⟩

instance (T : InternalTheory V L) : T.theory.Δ₁ := T.Δ₁

variable (V)

def _root_.FFL.FirstOrder.Theory.internalize (T : Theory L) [T.Δ₁] : InternalTheory V L :=
  ⟨T, inferInstance⟩

variable {V}

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
@[simp] lemma internalize_theory (T : Theory L) [T.Δ₁] : (T.internalize V).theory = T := rfl

structure TProof (T : InternalTheory V L) (φ : Formula V L) where
  val : V
  proof : FormulaProof T.theory val φ.val

attribute [simp] TProof.proof

scoped infix:45 " ⊢! " => TProof

instance : Entailment (InternalTheory V L) (Formula V L) := ⟨fun T φ ↦ Nonempty (T ⊢! φ)⟩

instance : HasSubset (InternalTheory V L) :=
  ⟨fun T U ↦ T.theory.Δ₁Class (V := V) ⊆ U.theory.Δ₁Class⟩

variable {T U : InternalTheory V L}

section

variable {σ : Formula V L}

lemma TProvable.iff_provable : T ⊢ σ ↔ FormulaProvable T.theory σ.val :=
  ⟨fun ⟨b⟩ ↦ ⟨b.val, b.proof⟩, fun ⟨p, hp⟩ ↦ ⟨⟨p, hp⟩⟩⟩

alias ⟨toFormulaProvable,
  _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.FormulaProvable.toTProvable⟩ :=
  TProvable.iff_provable

variable {T : Theory L} [T.Δ₁] {φ : Proposition L}

lemma tprovable_iff_provable :
    T.internalize V ⊢ σ ↔ FormulaProvable T σ.val := TProvable.iff_provable

lemma tprovable_tquote_iff_provable_quote :
    T.internalize V ⊢ ⌜φ⌝ ↔ FormulaProvable T (⌜φ⌝ : V) := TProvable.iff_provable

end

section

variable {T : Theory L} [T.Δ₁] {σ : Sentence L}

lemma tprovable_tquote_iff_provable_quote_sentence :
    T.internalize V ⊢ ⌜σ⌝ ↔ Provable T (⌜σ⌝ : V) :=
  TProvable.iff_provable.trans
    ⟨FormulaProvable.provable (Sentence.quote_isSentence σ), Provable.formulaProvable⟩

end

namespace TProof

variable {T U : InternalTheory V L} {φ ψ : Formula V L}

noncomputable def axiomsSequent (b : T ⊢! φ) : Sequent V L :=
  ⟨π₁ b.val, b.proof.isAxiomMultiset.isFormulaMultiset⟩

noncomputable def derivation (b : T ⊢! φ) : TDerivation (b.axiomsSequent.neg + {φ}) :=
  ⟨π₂ b.val, by
    simpa [axiomsSequent, Sequent.val_add, Sequent.val_neg, Sequent.val_singleton,
      IsMultiset.union_comm b.proof.isAxiomMultiset.isFormulaMultiset.multisetNeg.1
        (IsMultiset.singleton_isMultiset φ.val)] using b.proof.derivationOf⟩

variable {a : Sequent V L} in
noncomputable def mkOfAxioms (ha : IsAxiomMultiset T.theory a.val)
    (d : TDerivation (a.neg + {φ})) : T ⊢! φ :=
  ⟨⟪a.val, d.val⟫, by simpa using ha, by
    simpa [Sequent.val_add, Sequent.val_neg, Sequent.val_singleton,
      IsMultiset.union_comm ha.isFormulaMultiset.multisetNeg.1
        (IsMultiset.singleton_isMultiset φ.val)] using d.derivationOf⟩

noncomputable def ofDerivation (d : TDerivation {φ}) : T ⊢! φ :=
  ⟨⟪∅, d.val⟫, FormulaProof.ofDerivation d.derivationOf⟩

noncomputable def byAxm (hs : IsSentence L φ.val) (h : φ ∈' T.theory) :
    T ⊢! φ :=
  mkOfAxioms (a := {φ}) (IsAxiomMultiset.singleton hs h)
    ((TDerivation.eta φ).cast (by simp [Sequent.add_comm]))

def ofSubset (h : T ⊆ U) (b : T ⊢! φ) : U ⊢! φ :=
  ⟨b.val, b.proof.of_ss h⟩

lemma of_subset (h : T ⊆ U) : T ⊢ φ → U ⊢ φ := Nonempty.map (ofSubset h)

/-- Condition D2 -/
noncomputable def modusPonens (d : T ⊢! φ 🡒 ψ) (b : T ⊢! φ) : T ⊢! ψ := by
  have ha : IsAxiomMultiset T.theory (d.axiomsSequent + b.axiomsSequent).val :=
    d.proof.isAxiomMultiset.union b.proof.isAxiomMultiset
  have h1 : TDerivation ((d.axiomsSequent.neg + {ψ}) + {φ 🡒 ψ}) :=
    d.derivation.contra fun χ hχ ↦ by
      simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ ⊢
      exact hχ.imp_left Or.inl
  have h2 : TDerivation ((b.axiomsSequent.neg + {ψ}) + {∼(φ 🡒 ψ)}) := by
    simp only [Semiformula.imp_def, LogicalConnective.DeMorgan.or, LogicalNeutral.DeMorgan.neg]
    exact TDerivation.and
      (b.derivation.contra fun χ hχ ↦ by
        simp only [Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ ⊢
        exact hχ.imp_left Or.inl)
      (TDerivation.em ψ)
  have hc : TDerivation ((d.axiomsSequent + b.axiomsSequent).neg + {ψ}) :=
    (TDerivation.cut h1 h2).contra fun χ hχ ↦ by
      simp only [Sequent.neg_add, Sequent.mem_add_iff, Sequent.mem_singleton_iff] at hχ ⊢
      exact hχ.elim (Or.imp_left Or.inl) (Or.imp_left Or.inr)
  exact mkOfAxioms (a := d.axiomsSequent + b.axiomsSequent) ha hc

instance : Entailment.ModusPonens T := ⟨fun ⟨d⟩ ⟨b⟩ ↦ ⟨modusPonens d b⟩⟩

instance : Entailment.NegationEquiv T where
  neg_equiv {φ} := ⟨ofDerivation <| by
    suffices TDerivation {(φ ⋎ (∼φ ⋎ ⊥)) ⋏ ((φ ⋏ ⊤) ⋎ ∼φ)} by
      simpa [Axioms.NegEquiv, FFL.LogicalConnective.iff, Semiformula.imp_def] using this
    apply TDerivation.andRule (φ ⋎ (∼φ ⋎ ⊥)) ((φ ⋏ ⊤) ⋎ ∼φ)
    · apply TDerivation.orRule φ (∼φ ⋎ ⊥)
      apply TDerivation.orRule (∼φ) ⊥
      exact TDerivation.em φ
    · apply TDerivation.orRule (φ ⋏ ⊤) (∼φ)
      apply TDerivation.andRule φ ⊤
      · exact TDerivation.em φ
      · exact TDerivation.verum'⟩

instance : Entailment.Minimal T where
  verum := ⟨ofDerivation TDerivation.verum⟩
  implyK {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {∼φ ⋎ (∼ψ ⋎ φ)} by
      simpa [Axioms.ImplyK, Semiformula.imp_def] using this
    apply TDerivation.orRule (∼φ) (∼ψ ⋎ φ)
    apply TDerivation.orRule (∼ψ) φ
    exact TDerivation.em φ⟩
  implyS {φ ψ r} := ⟨ofDerivation <| by
    suffices TDerivation {∼(∼φ ⋎ (∼ψ ⋎ r)) ⋎ (∼(∼φ ⋎ ψ) ⋎ (∼φ ⋎ r))} by
      simpa [Axioms.ImplyS, Semiformula.imp_def] using this
    simp only [LogicalConnective.DeMorgan.or, LogicalNeutral.DeMorgan.neg]
    apply TDerivation.orRule (φ ⋏ (ψ ⋏ ∼r)) ((φ ⋏ ∼ψ) ⋎ (∼φ ⋎ r))
    apply TDerivation.orRule (φ ⋏ ∼ψ) (∼φ ⋎ r)
    apply TDerivation.orRule (∼φ) r
    apply TDerivation.andRule φ (ψ ⋏ ∼r)
    · exact TDerivation.em φ
    · apply TDerivation.andRule ψ (∼r)
      · apply TDerivation.andRule φ (∼ψ)
        · exact TDerivation.em φ
        · exact TDerivation.em ψ
      · exact TDerivation.em r⟩
  and₁ {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {(∼φ ⋎ ∼ψ) ⋎ φ} by
      simpa [Axioms.AndElim₁, Semiformula.imp_def, LogicalConnective.DeMorgan.and] using this
    apply TDerivation.orRule (∼φ ⋎ ∼ψ) φ
    apply TDerivation.orRule (∼φ) (∼ψ)
    exact TDerivation.em φ⟩
  and₂ {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {(∼φ ⋎ ∼ψ) ⋎ ψ} by
      simpa [Axioms.AndElim₂, Semiformula.imp_def, LogicalConnective.DeMorgan.and] using this
    apply TDerivation.orRule (∼φ ⋎ ∼ψ) ψ
    apply TDerivation.orRule (∼φ) (∼ψ)
    exact TDerivation.em ψ⟩
  and₃ {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {∼φ ⋎ (∼ψ ⋎ (φ ⋏ ψ))} by
      simpa [Axioms.AndInst, Semiformula.imp_def] using this
    apply TDerivation.orRule (∼φ) (∼ψ ⋎ (φ ⋏ ψ))
    apply TDerivation.orRule (∼ψ) (φ ⋏ ψ)
    apply TDerivation.andRule φ ψ
    · exact TDerivation.em φ
    · exact TDerivation.em ψ⟩
  or₁ {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {∼φ ⋎ (φ ⋎ ψ)} by
      simpa [Axioms.OrInst₁, Semiformula.imp_def] using this
    apply TDerivation.orRule (∼φ) (φ ⋎ ψ)
    apply TDerivation.orRule φ ψ
    exact TDerivation.em φ⟩
  or₂ {φ ψ} := ⟨ofDerivation <| by
    suffices TDerivation {∼ψ ⋎ (φ ⋎ ψ)} by
      simpa [Axioms.OrInst₂, Semiformula.imp_def] using this
    apply TDerivation.orRule (∼ψ) (φ ⋎ ψ)
    apply TDerivation.orRule φ ψ
    exact TDerivation.em ψ⟩
  or₃ {φ ψ r} := ⟨ofDerivation <| by
    suffices TDerivation {(φ ⋏ ∼r) ⋎ ((ψ ⋏ ∼r) ⋎ ((∼φ ⋏ ∼ψ) ⋎ r))} by
      simpa [Axioms.OrElim, Semiformula.imp_def] using this
    apply TDerivation.orRule (φ ⋏ ∼r) ((ψ ⋏ ∼r) ⋎ ((∼φ ⋏ ∼ψ) ⋎ r))
    apply TDerivation.orRule (ψ ⋏ ∼r) ((∼φ ⋏ ∼ψ) ⋎ r)
    apply TDerivation.orRule (∼φ ⋏ ∼ψ) r
    apply TDerivation.andRule (∼φ) (∼ψ)
    · apply TDerivation.andRule φ (∼r)
      · exact TDerivation.em φ
      · exact TDerivation.em r
    · apply TDerivation.andRule ψ (∼r)
      · exact TDerivation.em ψ
      · exact TDerivation.em r⟩

instance : Entailment.Cl T where
  dne {φ} := ⟨ofDerivation <| by
    suffices TDerivation {∼φ ⋎ φ} by
      simpa [Axioms.DNE, Semiformula.imp_def] using this
    apply TDerivation.orRule (∼φ) φ
    exact TDerivation.em φ⟩

noncomputable def exsIntro (φ : Semiformula V L 1) (t : Term V L) (b : T ⊢! φ.subst ![t]) :
    T ⊢! ∃¹ φ :=
  mkOfAxioms (a := b.axiomsSequent) b.proof.isAxiomMultiset (TDerivation.exs t b.derivation)

lemma ex_intro! (φ : Semiformula V L 1) (t : Term V L) (b : T ⊢ φ.subst ![t]) : T ⊢ ∃¹ φ :=
  Nonempty.map (exsIntro _ t) b

section

variable {φ : Semiformula V L 1}

noncomputable def specialize (b : T ⊢! ∀¹ φ) (t : Term V L) :
    T ⊢! φ.subst ![t] :=
  mkOfAxioms (a := b.axiomsSequent) b.proof.isAxiomMultiset (TDerivation.specialize b.derivation t)

lemma specialize! (b : T ⊢ ∀¹ φ) (t : Term V L) : T ⊢ φ.subst ![t] :=
  Nonempty.map (specialize · t) b

end

section

variable {φ : Semiformula V L 2}

noncomputable def specialize₂ (b : T ⊢! ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢! φ.subst ![t, u] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![u]) φ := by simpa using specialize b u
  simpa [Semiformula.substs_substs] using specialize this t

lemma specialize₂! (b : T ⊢ ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢ φ.subst ![t, u] := Nonempty.map (specialize₂ · t u) b

end

section

variable {φ : Semiformula V L 3}

noncomputable def specialize₃ (b : T ⊢! ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ : Term V L) :
    T ⊢! φ.subst ![t₁, t₂, t₃] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![t₂, t₃]) φ := by
    simpa using specialize₂ b t₂ t₃
  simpa [Semiformula.substs_substs] using specialize this t₁

lemma specialize₃! (b : T ⊢ ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ : Term V L) :
    T ⊢ φ.subst ![t₁, t₂, t₃] := Nonempty.map (specialize₃ · t₁ t₂ t₃) b

end

section

variable {φ : Semiformula V L 4}

noncomputable def specialize₄ (b : T ⊢! ∀¹ ∀¹ ∀¹ ∀¹ φ)
    (t₁ t₂ t₃ t₄ : Term V L) : T ⊢! φ.subst ![t₁, t₂, t₃, t₄] := by
  have : T ⊢! ∀¹ Semiformula.subst (SemitermVec.q ![t₂, t₃, t₄]) φ := by
    simpa using specialize₃ b t₂ t₃ t₄
  simpa [Semiformula.substs_substs] using specialize this t₁

lemma specialize₄! (b : T ⊢ ∀¹ ∀¹ ∀¹ ∀¹ φ) (t₁ t₂ t₃ t₄ : Term V L) :
    T ⊢ φ.subst ![t₁, t₂, t₃, t₄] := Nonempty.map (specialize₄ · t₁ t₂ t₃ t₄) b

end

private lemma axiomsSequent_neg_shift (b : T ⊢! φ) :
    b.axiomsSequent.neg.shift = b.axiomsSequent.neg :=
  Sequent.ext' b.proof.isAxiomMultiset.isSentenceMultiset.multisetShift_multisetNeg

noncomputable def shift (d : T ⊢! φ) : T ⊢! φ.shift :=
  mkOfAxioms (a := d.axiomsSequent) d.proof.isAxiomMultiset <|
    d.derivation.shift.cast (by simp [axiomsSequent_neg_shift])

lemma shift! (d : T ⊢ φ) : T ⊢ φ.shift := Nonempty.map shift d

section

variable {φ : Semiformula V L 1}

noncomputable def all (dp : T ⊢! φ.free) : T ⊢! ∀¹ φ :=
  mkOfAxioms (a := dp.axiomsSequent) dp.proof.isAxiomMultiset <|
    TDerivation.all (dp.derivation.cast (by simp [axiomsSequent_neg_shift]))

lemma all! (dp : T ⊢ φ.free) : T ⊢ ∀¹ φ := Nonempty.map all dp

noncomputable def specialize_shift (b : T ⊢! ∀¹ φ) (t : Term V L) :
    T ⊢! φ.shift.subst ![t] := by
  have : T ⊢! ∀¹ φ.shift := by simpa using shift b
  exact specialize this t

end

section

variable {φ : Semiformula V L 2}

noncomputable def all₂
    (d : T ⊢! φ.shift.shift.subst ![Semiterm.fvar 0, Semiterm.fvar 1]) : T ⊢! ∀¹ ∀¹ φ := by
  apply all
  suffices T ⊢! ∀¹ Semiformula.subst ![Semiterm.bvar 0, Semiterm.fvar 0] φ.shift by
    simpa [Semiformula.free, SemitermVec.q, Semiformula.shift_substs, Semiformula.substs_substs]
  apply all
  simpa [Semiformula.free, SemitermVec.q, Semiformula.shift_substs, Semiformula.substs_substs]

lemma all₂!
    (d : T ⊢ φ.shift.shift.subst ![Semiterm.fvar 0, Semiterm.fvar 1]) : T ⊢ ∀¹ ∀¹ φ :=
  Nonempty.map all₂ d

noncomputable def specialize₂_shift (b : T ⊢! ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢! φ.shift.shift.subst ![t, u] := by
  have : T ⊢! ∀¹ ∀¹ φ.shift.shift := by simpa using shift (shift b)
  exact specialize₂ this t u

lemma specialize₂_shift! (b : T ⊢ ∀¹ ∀¹ φ) (t u : Term V L) :
    T ⊢ φ.shift.shift.subst ![t, u] := Nonempty.map (specialize₂_shift · t u) b

end

section

variable {C : Formula V L} {Γ : List (Formula V L)} {φ ψ : Semiformula V L 1}

noncomputable def generalizeAux
    (dp : T ⊢! C.shift 🡒 φ.free) : T ⊢! C 🡒 ∀¹ φ := by
  have d0 : TDerivation ((dp.axiomsSequent.neg + {∼C.shift}) + {φ.free}) :=
    TDerivation.orInv (by simpa [Semiformula.imp_def] using dp.derivation)
  have d1 : TDerivation ((dp.axiomsSequent.neg + {∼C}).shift + {φ.free}) :=
    d0.cast (by simp [axiomsSequent_neg_shift])
  have d2 : TDerivation ((dp.axiomsSequent.neg + {∼C}) + {∀¹ φ}) := TDerivation.all d1
  have d3 : TDerivation (dp.axiomsSequent.neg + {∼C ⋎ (∀¹ φ)}) := TDerivation.or d2
  exact mkOfAxioms (a := dp.axiomsSequent) dp.proof.isAxiomMultiset
    (by simpa [Semiformula.imp_def] using d3)

lemma conj_shift (Γ : List (Formula V L)) : (⋀Γ).shift = ⋀(Γ.map .shift) := by
  induction Γ using List.induction_with_singleton
  case hnil => simp
  case hsingle => simp [List.conj₂]
  case hcons φ ps hps ih => simp [hps, ih]

lemma generalize! (d : Γ.map .shift ⊢[T] φ.free) : Γ ⊢[T] ∀¹ φ := by
  obtain ⟨b⟩ := Entailment.FiniteContext.provable_iff.mp d
  exact Entailment.FiniteContext.provable_iff.mpr ⟨generalizeAux (by simpa [conj_shift] using b)⟩

noncomputable def specializeWithCtxAux
    (d : T ⊢! C 🡒 ∀¹ φ) (t : Term V L) : T ⊢! C 🡒 φ.subst ![t] := by
  have d0 : TDerivation ((d.axiomsSequent.neg + {∼C}) + {∀¹ φ}) :=
    TDerivation.orInv (by simpa [Semiformula.imp_def] using d.derivation)
  have d1 : TDerivation ((d.axiomsSequent.neg + {∼C}) + {φ.subst ![t]}) :=
    TDerivation.specialize d0 t
  have d2 : TDerivation (d.axiomsSequent.neg + {∼C ⋎ φ.subst ![t]}) := TDerivation.or d1
  exact mkOfAxioms (a := d.axiomsSequent) d.proof.isAxiomMultiset
    (by simpa [Semiformula.imp_def] using d2)

lemma specialize_with_ctx! (d : Γ ⊢[T] ∀¹ φ) (t) :
    Γ ⊢[T] φ.subst ![t] :=
  Nonempty.map (specializeWithCtxAux · t) d

open Entailment.FiniteContext

open Classical in
theorem all_imp_all! (d : Γ.map .shift ⊢[T] φ.free 🡒 ψ.free) :
    Γ ⊢[T] ∀¹ φ 🡒 ∀¹ ψ := by
  apply deduct
  apply generalize!
  suffices ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] ψ.free by simpa
  have hφ : ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] φ.free := by
    apply specialize_with_ctx!
    apply by_axm₀
  have h : ((∀¹ φ.shift) :: Γ.map Semiformula.shift) ⊢[T] φ.free 🡒 ψ.free :=
    Entailment.FiniteContext.weakening (by simp) d
  exact h ⨀ hφ

open Classical in
theorem exs_imp_exs! (d : Γ.map .shift ⊢[T] φ.free 🡒 ψ.free) :
    Γ ⊢[T] ∃¹ φ 🡒 ∃¹ ψ := by
  apply Entailment.C_of_CNN
  suffices Γ ⊢[T] ∀¹ ∼ψ 🡒 ∀¹ ∼φ by simpa
  apply all_imp_all!
  apply Entailment.C_of_CNN
  simpa [Semiformula.free] using d

open Classical in
noncomputable def exs (t) (dp : T ⊢! φ.subst ![t]) : T ⊢! ∃¹ φ :=
  exsIntro φ t dp

open Classical in
lemma exs! (t) (dp : T ⊢ φ.subst ![t]) : T ⊢ ∃¹ φ := Nonempty.map (exs t) dp

end

section iter

variable (A : InternalTheory V ℒₒᵣ) {m : ℕ} {i z : V}

open Bootstrapping.Arithmetic

open _root_.FFL.FirstOrder.Entailment

open Classical in
lemma substItrDisj_right
    (w : TermVec V ℒₒᵣ m) (φ : Semiformula V ℒₒᵣ (m + 1)) (hi : i < z) :
    A ⊢ φ.subst (𝕹 i :> w) 🡒 φ.substItrDisj w z := by
  have hmain : ∀ k, i < k →
      FormulaProvable A.theory (imp ℒₒᵣ (φ.subst (𝕹 i :> w)).val (^⋁ substItr w.val φ.val k)) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero => intro h; simp at h
    case succ k ih =>
      intro hk
      have hstep : A ⊢ φ.subst (𝕹 i :> w) 🡒 φ.substItrDisj w (k + 1) := by
        rw [Semiformula.substItrDisj_succ]
        rcases eq_or_lt_of_le (lt_succ_iff_le.mp hk) with rfl | hlt
        · exact Entailment.or₁
        · exact Entailment.C_trans
            (FormulaProvable.toTProvable (by simpa [Semiformula.imp_def, imp] using ih hlt))
            Entailment.or₂
      simpa [TProvable.iff_provable, Semiformula.imp_def, imp] using hstep
  exact FormulaProvable.toTProvable (by simpa [Semiformula.imp_def, imp] using hmain z hi)

variable {ψ : Formula V ℒₒᵣ} {w : TermVec V ℒₒᵣ m} {φ : Semiformula V ℒₒᵣ (m + 1)}

open Classical in
lemma substItrDisj_right_intro
    (hi : i < z) (h : A ⊢ ψ 🡒 φ.subst (𝕹 i :> w)) :
    A ⊢ ψ 🡒 φ.substItrDisj w z :=
  Entailment.C_trans h (substItrDisj_right A w φ hi)

open Classical in
lemma substItrConj_right_intro
    (h : ∀ i < z, A ⊢ ψ 🡒 φ.subst (𝕹 i :> w)) :
    A ⊢ ψ 🡒 φ.substItrConj w z := by
  have hmain : ∀ k, k ≤ z →
      FormulaProvable A.theory (imp ℒₒᵣ ψ.val (^⋀ substItr w.val φ.val k)) := by
    intro k
    induction k using ISigma1.sigma1_succ_induction
    · definability
    case zero =>
      intro _
      have : A ⊢ ψ 🡒 ⊤ := Entailment.C_of_conseq Entailment.verum
      simpa [TProvable.iff_provable, Semiformula.imp_def, imp] using this
    case succ k ih =>
      intro hk
      have hlt : k < z := succ_le_iff_lt.mp hk
      have h1 : A ⊢ ψ 🡒 φ.substItrConj w k :=
        FormulaProvable.toTProvable
          (by simpa [Semiformula.imp_def, imp] using ih (le_trans le_self_add hk))
      have h2 : A ⊢ ψ 🡒 φ.subst (𝕹 k :> w) := h k hlt
      have h3 : A ⊢ ψ 🡒 φ.substItrConj w (k + 1) := by
        rw [Semiformula.substItrConj_succ]
        exact Entailment.CK_of_C_of_C h2 h1
      simpa [TProvable.iff_provable, Semiformula.imp_def, imp] using h3
  exact FormulaProvable.toTProvable (by simpa [Semiformula.imp_def, imp] using hmain z (by rfl))

open Classical in
lemma substItrDisj_left_intro
    (h : ∀ i < z, A ⊢ φ.subst (𝕹 i :> w) 🡒 ψ) :
    A ⊢ φ.substItrDisj w z 🡒 ψ := by
  apply Entailment.C_of_CNN
  simp only [Semiformula.substItrDisj_neg]
  apply substItrConj_right_intro
  intro i hi
  apply Entailment.C_of_CNN
  simpa using h i hi

end iter

end TProof

end typed_derivation

end FirstOrder.Arithmetic.Bootstrapping

end FFL
