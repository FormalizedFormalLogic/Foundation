module

public import Foundation.ProvabilityLogic.Logic
public import Foundation.ProvabilityLogic.Letterless
public import Foundation.FirstOrder.Incompleteness.ProvabilityAbstraction.Height

/-!
# Arithmetical interpretations
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open FirstOrder FirstOrder.ProvabilityAbstraction Formula

variable {α : Type*} {L : Language} [L.ReferenceableBy L] {T₀ T : Theory L}

structure Realization (α : Type*) (L : Language) where
  val : α → Sentence L

namespace Formula

@[simp, grind]
def interpret (f : Realization α L) (𝔅 : Provability T₀ T) : Formula α → Sentence L
  | #a    => f.val a
  | ⊥     => ⊥
  | A 🡒 B => A.interpret f 𝔅 🡒 B.interpret f 𝔅
  | □A    => 𝔅 (A.interpret f 𝔅)

-- `T` and `[T.Presentation 𝚺 1]` are bound after `f` so that the coercion below can be
-- `standardInterpret` itself: routing it through a lambda leaves a beta-redex in every statement
-- written as `f T A`.
noncomputable abbrev standardInterpret (f : Realization α ℒₒᵣ)
    (T : ArithmeticTheory) [T.Presentation 𝚺 1] : Formula α → Sentence ℒₒᵣ :=
  interpret f T.standardProvability

/-- `f T A` is the standard interpretation `A.standardInterpret f T`. -/
noncomputable instance : CoeFun (Realization α ℒₒᵣ)
    (fun _ ↦ (T : ArithmeticTheory) → [T.Presentation 𝚺 1] → Formula α → Sentence ℒₒᵣ) :=
  ⟨standardInterpret⟩

variable {f : Realization α L} {𝔅 : Provability T₀ T} {A : Formula α}

@[simp, grind =]
lemma interpret_boxItr {n : ℕ} : (□^[n]A).interpret f 𝔅 = 𝔅^[n] (A.interpret f 𝔅) := by
  induction n with
  | zero => rfl;
  | succ n ih => simp [ih, Function.iterate_succ_apply'];

lemma interpret_subst {β : Type*} {s : Substitution β α} {A : Formula β} :
    (A⟦s⟧).interpret f 𝔅 = A.interpret ⟨fun a ↦ (s a).interpret f 𝔅⟩ 𝔅 := by
  induction A <;> simp_all;

lemma interpret_congr_atoms [DecidableEq α] {f₁ f₂ : Realization α L}
    (h : ∀ a ∈ A.atoms, f₁.val a = f₂.val a) : A.interpret f₁ 𝔅 = A.interpret f₂ 𝔅 := by
  induction A <;> simp_all;

open Entailment in
/-- The implication step of the main lemmas on Solovay sentences. -/
lemma interpret_imp_of {U : Theory L} {φ : Sentence L} {p q : Prop} {B C : Formula α}
    (hB : (p → U ⊢ φ 🡒 B.interpret f 𝔅) ∧ (¬p → U ⊢ φ 🡒 ∼B.interpret f 𝔅))
    (hC : (q → U ⊢ φ 🡒 C.interpret f 𝔅) ∧ (¬q → U ⊢ φ 🡒 ∼C.interpret f 𝔅)) :
    ((p → q) → U ⊢ φ 🡒 (B 🡒 C).interpret f 𝔅) ∧
      (¬(p → q) → U ⊢ φ 🡒 ∼(B 🡒 C).interpret f 𝔅) := by
  and_intros;
  · intro h;
    by_cases hp : p;
    · exact C_trans (hC.1 (h hp)) implyK;
    · exact C_trans (hB.2 hp) CNC;
  · intro h;
    exact CNC_of_C_of_CN (hB.1 (not_imp.mp h).1) (hC.2 (not_imp.mp h).2);

end Formula

namespace LetterlessFormula

variable {A : LetterlessFormula} {f : Realization α L} {𝔅 : Provability T₀ T}

lemma interpret_lift :
    (↑A : Formula α).interpret f 𝔅 = A.interpret ⟨Empty.elim⟩ 𝔅 := by
  induction A with
  | atom a => exact a.elim;
  | _ => simp_all [lift];

end LetterlessFormula

section

variable {T : ArithmeticTheory} [T.Presentation 𝚺 1] [𝗜𝚺₁ ⪯ T] {n : ℕ}

lemma models_alpha_iff (f : Realization α ℒₒᵣ) : ℕ↓[ℒₒᵣ] ⊧ f T (alpha n) ↔ T.height ≠ n := by
  suffices T.height ≤ n → ℕ↓[ℒₒᵣ] ⊧ T.standardProvability^[n] ⊥ ↔ T.height ≠ n by
    simpa only [alpha, standardInterpret, interpret, interpret_boxItr, Semantics.Imp.models_imply,
      Arithmetic.models_boxBot_iff];
  rcases n with _ | n;
  · cases T.height using ENat.recTopCoe <;> simp [ENat.natCast_le_natCast, ENat.natCast_inj];
  · rw [Arithmetic.models_boxBot_iff];
    cases T.height using ENat.recTopCoe <;> simp [ENat.natCast_le_natCast, ENat.natCast_inj];
    omega;

end

def _root_.FFL.FirstOrder.ArithmeticTheory.provabilityLogicRelativeTo
    (T U : ArithmeticTheory) [T.Presentation 𝚺 1] : Logic α :=
  { A | ∀ f : Realization α ℒₒᵣ, U ⊢ f T A }

abbrev _root_.FFL.FirstOrder.ArithmeticTheory.provabilityLogic
    (T : ArithmeticTheory) [T.Presentation 𝚺 1] : Logic α :=
  T.provabilityLogicRelativeTo T

section

variable {T U V : ArithmeticTheory} [T.Presentation 𝚺 1] {A B : Formula α}

lemma provabilityLogic_weakerThan_of_weakerThan [U ⪯ V] :
    T.provabilityLogicRelativeTo U (α := α) ⪯ T.provabilityLogicRelativeTo V :=
  ⟨fun _ hA f ↦ Entailment.WeakerThan.pbl (hA f)⟩

lemma provabilityLogic_mdp
    (h₁ : (A 🡒 B) ∈ T.provabilityLogicRelativeTo U)
    (h₂ : A ∈ T.provabilityLogicRelativeTo U) :
    B ∈ T.provabilityLogicRelativeTo U :=
  fun f ↦ h₁ f ⨀ h₂ f

lemma provabilityLogic_subst {s : Substitution α α}
    (h : A ∈ T.provabilityLogicRelativeTo U) :
    A⟦s⟧ ∈ T.provabilityLogicRelativeTo U :=
  fun f ↦ by simpa [interpret_subst] using h ⟨fun a ↦ f T (s a)⟩

end

section conj

open Entailment

variable {𝔅 : Provability T₀ T} {f : Realization α L} {Γ : List (Formula α)}

lemma interpret_conj_left {B : Formula α} (hB : B ∈ Γ) :
    T ⊢ (⋀Γ).interpret f 𝔅 🡒 B.interpret f 𝔅 := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp at hB;
  | hsingle a => simp_all
  | hcons C Γ hΓ ih =>
    rw [List.conj₂_cons_nonempty hΓ];
    simp only [interpret];
    rcases List.mem_cons.mp hB with rfl | hB;
    · cl_prover;
    · cl_prover [ih hB];

lemma interpret_conj_right {φ : Sentence L} (h : ∀ B ∈ Γ, T ⊢ φ 🡒 B.interpret f 𝔅) :
    T ⊢ φ 🡒 (⋀Γ).interpret f 𝔅 := by
  induction Γ using List.induction_with_singleton with
  | hnil => simp only [List.conj₂_nil, interpret]; cl_prover;
  | hsingle a => exact h a (List.mem_singleton_self a);
  | hcons C Γ hΓ ih =>
    rw [List.conj₂_cons_nonempty hΓ];
    simp only [interpret];
    cl_prover [ih fun B hB ↦ h B (List.mem_cons_of_mem _ hB), h C List.mem_cons_self];

end conj

section

variable [T₀ ⪯ T] {𝔅 : Provability T₀ T} [𝔅.Ext]

open Entailment in
lemma Formula.interpret_iff_of_atoms [DecidableEq α] {f₁ f₂ : Realization α L} {A : Formula α}
    (h : ∀ a ∈ A.atoms, T₀ ⊢ f₁.val a 🡘 f₂.val a) :
    T₀ ⊢ A.interpret f₁ 𝔅 🡘 A.interpret f₂ 𝔅 := by
  induction A with
  | atom a => exact h a (by simp);
  | falsum => exact E_id;
  | imp A B ihA ihB =>
    replace ihA := ihA fun a ha ↦ h a (by simp [ha]);
    replace ihB := ihB fun a ha ↦ h a (by simp [ha]);
    dsimp only [interpret];
    cl_prover [ihA, ihB];
  | box A ih => exact 𝔅.ext' (ih h);

end

/-! ### Realizations in a class of sentences -/

/-- A realization sending every atom into `Γ`. -/
structure RealizationOn (α : Type*) (Γ : ArithmeticSentence → Prop) extends Realization α ℒₒᵣ where
  mem : ∀ a, Γ (val a)

abbrev Sigma1Realization (α : Type*) := RealizationOn α (ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1)

/-- The formulas whose interpretations by realizations in `Γ` are all provable in `U`. -/
def _root_.FFL.FirstOrder.ArithmeticTheory.provabilityLogicRelativeToOn
    (T U : ArithmeticTheory) [T.Presentation 𝚺 1] (Γ : ArithmeticSentence → Prop) : Logic α :=
  { A | ∀ f : RealizationOn α Γ, U ⊢ f.toRealization T A }

abbrev _root_.FFL.FirstOrder.ArithmeticTheory.provabilityLogicOn
    (T : ArithmeticTheory) [T.Presentation 𝚺 1] (Γ : ArithmeticSentence → Prop) : Logic α :=
  T.provabilityLogicRelativeToOn T Γ

section

variable {T U : ArithmeticTheory} [T.Presentation 𝚺 1] {Γ₁ Γ₂ : ArithmeticSentence → Prop}

lemma provabilityLogicRelativeToOn_true :
    T.provabilityLogicRelativeToOn U (fun _ ↦ True) = T.provabilityLogicRelativeTo U (α := α) :=
  Set.ext fun _ ↦ ⟨fun h f ↦ h ⟨f, fun _ ↦ trivial⟩, fun h f ↦ h f.toRealization⟩

lemma provabilityLogicRelativeToOn_weakerThan_of_imp (h : ∀ σ, Γ₁ σ → Γ₂ σ) :
    T.provabilityLogicRelativeToOn U Γ₂ (α := α) ⪯ T.provabilityLogicRelativeToOn U Γ₁ :=
  ⟨fun _ hA f ↦ hA ⟨f.toRealization, fun a ↦ h _ (f.mem a)⟩⟩

end

end FFL.ProvabilityLogic

end
