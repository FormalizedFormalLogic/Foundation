module

public import Foundation.FirstOrder.Arithmetic.HFS.Peano
public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.Z.Basic
public import Foundation.FirstOrder.SetTheory.ZF.Basic
public import Foundation.FirstOrder.LK.Interpretation

/-!
# Ackermann translation of set theory into arithmetic

## References

- [KW07, Sections 3 and 7]
-/

@[expose] public section

namespace FFL.FirstOrder

namespace SetTheory

/-- The infinity sentence used in BST. -/
def Axiom.infinity : SetTheorySentence :=
  “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧
    (∀ x ∈ I, ∀ x', !isSucc x' x → x' ∈ I)”

lemma infinity_mem_basicSetTheory : Axiom.infinity ∈ 𝗕𝗦𝗧 := IsBasicSetTheoryAxiom.infinity

/-- BST with the infinity axiom removed. -/
def BasicSetTheoryMinusInfinity : SetTheory := 𝗕𝗦𝗧 \ {Axiom.infinity}

lemma basicSetTheoryMinusInfinity_subset : BasicSetTheoryMinusInfinity ⊆ 𝗕𝗦𝗧 :=
  Set.sdiff_subset

instance : 𝗘𝗤 ℒₛₑₜ ⪯ BasicSetTheoryMinusInfinity :=
  Entailment.WeakerThan.ofSubset fun φ h ↦ by
    use IsBasicSetTheoryAxiom.equality φ h
    cases h with
    | refl => simp [Axiom.infinity, Theory.Eq.refl]
    | symm => simp [Axiom.infinity, Theory.Eq.symm]
    | trans => simp [Axiom.infinity, Theory.Eq.trans]
    | funcExt f => exact Empty.elim f
    | relExt r =>
      cases r <;> simp [Axiom.infinity, Theory.Eq.relExt, allClosure]

/-- BST with infinity replaced by its negation. -/
def FiniteBasicSetTheory : SetTheory := BasicSetTheoryMinusInfinity ∪ {∼Axiom.infinity}

instance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheory :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheory :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ BasicSetTheoryMinusInfinity) inferInstance

/-- BST with negated infinity and choice. -/
def FiniteBasicSetTheoryChoice : SetTheory := FiniteBasicSetTheory ∪ 𝗔𝗖

instance : FiniteBasicSetTheory ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗔𝗖 ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

instance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.trans
    (inferInstance : BasicSetTheoryMinusInfinity ⪯ FiniteBasicSetTheory) inferInstance

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheoryChoice :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheory) inferInstance

/-- ZF with infinity replaced by its negation. -/
def FiniteZermeloFraenkel : SetTheory := (𝗭𝗙 \ {Axiom.infinity}) ∪ {∼Axiom.infinity}

/-- ZFC with infinity replaced by its negation. -/
def FiniteZermeloFraenkelChoice : SetTheory := FiniteZermeloFraenkel ∪ 𝗔𝗖

lemma finiteZermeloFraenkelChoice_eq :
    FiniteZermeloFraenkelChoice = (𝗭𝗙𝗖 \ {Axiom.infinity}) ∪ {∼Axiom.infinity} := by
  have h : Axiom.choice ≠ Axiom.infinity := by simp [Axiom.choice, Axiom.infinity]
  ext φ
  simp only [FiniteZermeloFraenkelChoice, FiniteZermeloFraenkel, ZermeloFraenkelChoice,
    AxiomOfChoice, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  grind

instance : FiniteBasicSetTheory ⪯ FiniteZermeloFraenkel :=
  Entailment.WeakerThan.ofSubset <| Set.union_subset_union
    (Set.sdiff_subset_sdiff_left fun _ h ↦ Or.inl (Or.inl h)) (Set.Subset.refl _)

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteZermeloFraenkel :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteBasicSetTheory) inferInstance

instance : FiniteZermeloFraenkel ⪯ FiniteZermeloFraenkelChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_left

instance : 𝗔𝗖 ⪯ FiniteZermeloFraenkelChoice :=
  Entailment.WeakerThan.ofSubset Set.subset_union_right

instance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteZermeloFraenkelChoice :=
  Entailment.WeakerThan.trans
    (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ FiniteZermeloFraenkel) inferInstance

end SetTheory

namespace Arithmetic

open scoped FFL.FirstOrder.Arithmetic

/-- Ackermann's translation, using the binary membership relation of HFS. -/
def ackermannTranslation : DirectTranslation 𝗜𝚺₁ ℒₛₑₜ where
  domain := ⟨“x. ⊤”⟩
  rel
    | .eq => ⟨“x y. x = y”⟩
    | .mem => ⟨bitDef.val⟩
  func f := Empty.elim f
  domain_nonempty := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val]
  func_defined f := Empty.elim f
  preserve_eq := complete.{0} _ _ fun M _ _ ↦ by
    simp [models_iff, Semiformula.Operator.val, Semiformula.Operator.Eq.sentence_eq]

namespace ackermannTranslation

@[simp] lemma domain_eq : ackermannTranslation.domain = ⟨“x. ⊤”⟩ := rfl

@[simp] lemma rel_eq : ackermannTranslation.rel Language.Set.Rel.eq = ⟨“x y. x = y”⟩ := rfl

@[simp] lemma rel_mem : ackermannTranslation.rel Language.Set.Rel.mem = ⟨bitDef.val⟩ := rfl

variable {M : Type*} [ORingStructure M]

@[simp] lemma dom (x : M) : ackermannTranslation.Dom x := by
  simp [DirectTranslation.Dom, Semiformula.Operator.val]

/-- The interpreted domain is equivalent to the underlying arithmetic model. -/
def modelEquiv : ackermannTranslation.Model M ≃ M where
  toFun x := x.val
  invFun x := ⟨x, dom x⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

variable [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

instance : Membership (ackermannTranslation.Model M) (ackermannTranslation.Model M) :=
  ⟨fun y x ↦ (x : M) ∈ (y : M)⟩

@[simp] lemma mem_iff {x y : ackermannTranslation.Model M} :
    x ∈ y ↔ (x : M) ∈ (y : M) := Iff.rfl

lemma rel_mem_iff (v : Fin 2 → ackermannTranslation.Model M) :
    Tarski.Structure.rel (L := ℒₛₑₜ) Language.Set.Rel.mem v ↔
      (v 0 : M) ∈ (v 1 : M) := by
  simp [DirectTranslation.Model.rel_iff, Semiformula.Operator.val,
    Matrix.fun_eq_vec_two (v := fun i ↦ (v i : M))]

instance : Tarski.Structure.Mem ℒₛₑₜ (ackermannTranslation.Model M) where
  mem x y := rel_mem_iff ![x, y]

variable {k : ℕ} {v : Fin k → ackermannTranslation.Model M} {w : Fin k → M}

private lemma rel_modelEquiv (r : (ℒₛₑₜ).Rel k)
    (h : ∀ i, modelEquiv (v i) = w i) :
    Tarski.Structure.rel (L := ℒₛₑₜ) r v ↔ Tarski.Structure.rel (L := ℒₛₑₜ) r w := by
  cases r with
  | eq =>
    change ((v 0 : M) = (v 1 : M)) ↔ w 0 = w 1
    simp [← h 0, ← h 1, modelEquiv]
  | mem =>
    change (⟨bitDef.val⟩ : Semiformula.Operator ℒₒᵣ 2).val
      (fun i ↦ (v i : M)) ↔ w 0 ∈ w 1
    simp [Semiformula.Operator.val, ← h 0, ← h 1, modelEquiv,
      Matrix.fun_eq_vec_two (v := fun i ↦ (v i : M))]

instance : ackermannTranslation.Model M ≡ₑ[ℒₛₑₜ] M :=
  Tarski.Structure.ElementaryEquiv.of_equiv modelEquiv
    (fun {_} r {v₁ v₂} h ↦ rel_modelEquiv (v := v₁) (w := v₂) r h) (fun f ↦ Empty.elim f)

variable {ξ : Type*} {n : ℕ}

/-- The translation preserves evaluation, including all free parameters. -/
lemma eval_translate_iff (φ : SetTheorySemiformula ξ n) (e : Fin n → M) (ε : ξ → M) :
    (ackermannTranslation.translate φ).Eval e ε ↔ φ.Eval e ε := by
  have h₁ := DirectTranslation.Model.eval_translate_iff (π := ackermannTranslation)
    (φ := φ) (e := fun i ↦ modelEquiv.symm (e i)) (ε := fun i ↦ modelEquiv.symm (ε i))
  have h₂ := Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv
    (s₁ := DirectTranslation.Model.struc ackermannTranslation M)
    (s₂ := SetTheory.standardStructure M) modelEquiv
    (f₁ := fun i ↦ modelEquiv.symm (ε i)) (f₂ := ε)
    (b₁ := fun i ↦ modelEquiv.symm (e i)) (b₂ := e)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun {_} r {v₁ v₂} h ↦ rel_modelEquiv (v := v₁) (w := v₂) r h) (fun f ↦ Empty.elim f) φ
  exact h₁.trans h₂

/-- Each set-theoretic formula with fixed parameters defines an arithmetic relation. -/
lemma eval_definable (φ : SetTheorySemiformula ξ n) (ε : ξ → M) :
    (ℒₒᵣ).Definable (fun e : Fin n → M ↦ φ.Eval e ε) := ⟨⟨
  Rew.rewriteMap ε ▹ ackermannTranslation.translate φ,
  by intro e; simpa [IsDefinedByWithParam, Semiformula.eval_rewriteMap] using
    eval_translate_iff φ e ε⟩⟩

/-- Translating a sentence agrees with its HFS semantics on the arithmetic model. -/
lemma models_translate_iff (σ : SetTheorySentence) :
    M↓[ℒₒᵣ] ⊧ ackermannTranslation.translate σ ↔
      M↓[ℒₛₑₜ] ⊧ σ := by
  have h₁ := DirectTranslation.Model.translate_iff (π := ackermannTranslation) (M := M)
    (σ := σ)
  have h₂ := Tarski.Structure.ElementaryEquiv.models
    (L := ℒₛₑₜ) (M₁ := ackermannTranslation.Model M) (M₂ := M) (φ := σ)
  exact h₁.trans h₂

open SetTheory
open scoped FFL.FirstOrder.Bounding

lemma power_set_exists (a : M) : ∃ p : M, ∀ z, z ∈ p ↔ z ⊆ a := by
  have h : 𝚺ᴬ₁-Predicate fun z : M ↦ z ⊆ a := by definability
  exact (finite_comprehension₁! h
    ⟨a + 1, fun z hz ↦ lt_of_le_of_lt (le_of_subset hz) (by simp)⟩).exists

variable {a : M}

lemma foundation (ha : ∃ x, x ∈ a) : ∃ y ∈ a, ∀ z ∈ a, z ∉ y := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy, h⟩ := ISigma0.least_number (P := fun y : M ↦ y ∈ a) (by definability) hx
  exact ⟨y, hy, fun z hz hzy ↦ h z (lt_of_mem hzy) hz⟩

lemma not_infinity : M↓[ℒₛₑₜ] ⊧ ∼Axiom.infinity := by
  suffices ¬∃ I : M, (∀ e, (∀ y, y ∉ e) → e ∈ I) ∧
      (∀ x ∈ I, ∀ y, (∀ z, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I) by
    simpa [models_iff, Axiom.infinity, SetTheory.IsEmpty, val_isSucc_iff, imp_iff_not_or]
  rintro ⟨I, h₀, hs⟩
  have h₁ : (0 : M) ∈ I := h₀ 0 (by simp)
  have h₂ : log I ∈ I := log_mem_of_pos (pos_of_nonempty h₁)
  have h₃ : insert (log I) (log I) ∈ I := hs _ h₂ _ (by simp)
  exact not_lt_of_ge (le_log_of_mem h₃) (lt_of_mem (mem_insert (log I) (log I)))

/-- Every pairwise disjoint family of nonempty HFS codes has a choice set.

- [KW07, Section 8]
-/
lemma choice (A : M) (hne : ∀ X ∈ A, ∃ x, x ∈ X)
    (hdisj : ∀ X ∈ A, ∀ Y ∈ A, (∃ z, z ∈ X ∧ z ∈ Y) → X = Y) :
    ∃ C : M, ∀ X ∈ A, ∃! x, x ∈ C ∧ x ∈ X := by
  have h : 𝚺ᴬ₁-Predicate fun x : M ↦ ∃ X ∈ A, x ∈ X ∧ ∀ y ∈ X, y ≤ x := by
    definability
  obtain ⟨C, hC⟩ := (finite_comprehension₁! h ⟨A, by
    rintro x ⟨X, hX, hx, _⟩
    exact lt_trans (lt_of_mem hx) (lt_of_mem hX)⟩).exists
  use C
  intro X hX
  obtain ⟨x, hx⟩ := hne X hX
  have h₁ : log X ∈ X := log_mem_of_pos (pos_of_nonempty hx)
  have h₂ : log X ∈ C := (hC _).mpr ⟨X, hX, h₁, fun _ hy ↦ le_log_of_mem hy⟩
  apply ExistsUnique.intro (log X) ⟨h₂, h₁⟩
  rintro y ⟨hyC, hyX⟩
  obtain ⟨Y, hY, hyY, hmax⟩ := (hC y).mp hyC
  have h₃ : X = Y := hdisj X hX Y hY ⟨y, hyX, hyY⟩
  exact le_antisymm (le_log_of_mem hyX) (hmax _ (h₃ ▸ h₁))

instance models_basicSetTheoryMinusInfinity : M↓[ℒₛₑₜ] ⊧* BasicSetTheoryMinusInfinity := ⟨by
  rintro φ ⟨hφ, hn⟩
  cases hφ with
  | equality φ h =>
    exact models_theory_iff.mp (Tarski.Structure.Eq.models_eqAxiom' ℒₛₑₜ M) φ h
  | empty_set =>
    simpa [models_iff, SetTheory.IsEmpty] using
      (show ∃ e : M, ∀ y, y ∉ e from ⟨0, by simp⟩)
  | extensionality =>
    simpa [models_iff] using (show ∀ a b : M, a = b ↔ ∀ z, z ∈ a ↔ z ∈ b from
      fun _ _ ↦ ⟨by rintro rfl; simp, mem_ext⟩)
  | pairing =>
    simpa [models_iff] using (show ∀ a b : M, ∃ p : M, ∀ z, z ∈ p ↔ z = a ∨ z = b from
      fun a b ↦ ⟨{a, b}, by simp⟩)
  | union =>
    simpa [models_iff] using (show ∀ a : M, ∃ u : M, ∀ z, z ∈ u ↔ ∃ w ∈ a, z ∈ w from
      fun a ↦ ⟨sUnion a, by simp⟩)
  | power_set =>
    simpa [models_iff, SetTheory.subset_def, subset_iff] using (power_set_exists (M := M))
  | infinity => exact (hn rfl).elim
  | foundation =>
    simpa [models_iff, isNonempty_def] using (fun (a : M) ↦ foundation (a := a))⟩

instance models_finiteBasicSetTheory : M↓[ℒₛₑₜ] ⊧* FiniteBasicSetTheory := ⟨by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact Theory.models M BasicSetTheoryMinusInfinity hφ
  · rcases hφ with rfl
    exact not_infinity⟩

instance models_finiteBasicSetTheoryChoice : M↓[ℒₛₑₜ] ⊧* FiniteBasicSetTheoryChoice := ⟨by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact Theory.models M FiniteBasicSetTheory hφ
  · rcases hφ with rfl
    simpa [models_iff, Axiom.choice, isNonempty_def] using (choice (M := M))⟩

end ackermannTranslation

/-- The Ackermann interpretation of finite basic set theory with choice in `IΣ₁`.

- [KW07, Sections 3, 7 and 8]
-/
instance ackermannInterpretation : 𝗜𝚺₁ ⊳ SetTheory.FiniteBasicSetTheoryChoice where
  trln := ackermannTranslation
  interpret_theory φ hφ := complete.{0} _ _ fun M _ _ ↦
    (ackermannTranslation.models_translate_iff φ).mpr
      (Theory.models M SetTheory.FiniteBasicSetTheoryChoice hφ)

/-- The same Ackermann translation with PA as its source theory. -/
def peanoAckermannTranslation : DirectTranslation 𝗣𝗔 ℒₛₑₜ where
  domain := ackermannTranslation.domain
  rel := ackermannTranslation.rel
  func := ackermannTranslation.func
  domain_nonempty := Entailment.weakening inferInstance ackermannTranslation.domain_nonempty
  func_defined f := Empty.elim f
  preserve_eq := Entailment.weakening inferInstance ackermannTranslation.preserve_eq

section

variable {ξ : Type*} {n : ℕ}

@[simp] lemma peanoAckermannTranslation_translate (φ : SetTheorySemiformula ξ n) :
    peanoAckermannTranslation.translate φ = ackermannTranslation.translate φ := by
  have h₁ {n : ℕ} (t : SetTheorySemiterm ξ n) :
      peanoAckermannTranslation.varEqual t = ackermannTranslation.varEqual t := by
    cases t with
    | bvar => rfl
    | fvar => rfl
    | func f => exact Empty.elim f
  have h₂ {n k : ℕ} (r : (ℒₛₑₜ).Rel k)
      (v : Fin k → SetTheorySemiterm ξ n) :
      peanoAckermannTranslation.translateRel r v = ackermannTranslation.translateRel r v := by
    simp only [DirectTranslation.translateRel, h₁]
    rfl
  change peanoAckermannTranslation.translateAux φ = ackermannTranslation.translateAux φ
  have h₃ : peanoAckermannTranslation.domain = ackermannTranslation.domain := rfl
  induction φ using Semiformula.rec' <;>
    simp_all [DirectTranslation.translateAux,
      DirectTranslation.fal, DirectTranslation.exs]

end

namespace peanoAckermannTranslation

open SetTheory

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

instance models_separation : M↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣 := ⟨by
  rintro _ ⟨φ⟩
  suffices ∀ ε : ℕ → M, ∀ a : M, ∃ b : M,
      ∀ z, z ∈ b ↔ z ∈ a ∧ φ.Eval ![z] ε by
    simpa [models_iff, Axiom.separationSchema, Matrix.constant_eq_singleton]
  intro ε a
  have h₁ : ℒₒᵣ-predicate fun z : M ↦ φ.Eval ![z] ε :=
    (ackermannTranslation.eval_definable φ ε).of_iff fun v ↦ by
      simp only [← Matrix.fun_eq_vec_one (v := v)]
  have h₂ : ℒₒᵣ-predicate fun z : M ↦ z ∈ a := ⟨“x. x ∈ &a”, by intro v; simp⟩
  exact (Peano.finite_comprehension (h₂.and h₁)
    ⟨a, fun _ h ↦ lt_of_mem h.1⟩).exists⟩

instance models_replacement : M↓[ℒₛₑₜ] ⊧* 𝗥𝗘𝗣𝗟 := ⟨by
  rintro _ ⟨φ⟩
  suffices ∀ ε : ℕ → M, (∀ x, ∃! y, φ.Eval ![x, y] ε) →
      ∀ a : M, ∃ b : M, ∀ y, y ∈ b ↔ ∃ x ∈ a, φ.Eval ![x, y] ε by
    simpa [models_iff, Axiom.replacementSchema, Matrix.constant_eq_singleton]
  intro ε h a
  have hR : ℒₒᵣ-relation fun x y : M ↦ φ.Eval ![x, y] ε :=
    (ackermannTranslation.eval_definable φ ε).of_iff fun v ↦ by
      simp only [← Matrix.fun_eq_vec_two (v := v)]
  exact (Peano.replacement hR h a).exists⟩

instance models_finiteZermeloFraenkel : M↓[ℒₛₑₜ] ⊧* FiniteZermeloFraenkel := ⟨by
  intro φ hφ
  rcases hφ with ⟨hφ, hn⟩ | hφ
  · rcases hφ with (hφ | hφ) | hφ
    · exact Theory.models M BasicSetTheoryMinusInfinity ⟨hφ, hn⟩
    · exact Theory.models M 𝗦𝗘𝗣 hφ
    · exact Theory.models M 𝗥𝗘𝗣𝗟 hφ
  · rcases hφ with rfl
    exact ackermannTranslation.not_infinity⟩

instance models_finiteZermeloFraenkelChoice : M↓[ℒₛₑₜ] ⊧* FiniteZermeloFraenkelChoice := ⟨by
  intro φ hφ
  rcases hφ with hφ | hφ
  · exact Theory.models M FiniteZermeloFraenkel hφ
  · exact Theory.models M FiniteBasicSetTheoryChoice (Or.inr hφ)⟩

end peanoAckermannTranslation

/-- PA directly interprets ZFC with infinity replaced by its negation.

- [KW07, Sections 3 and 7]
-/
instance peanoAckermannInterpretation : 𝗣𝗔 ⊳ SetTheory.FiniteZermeloFraenkelChoice where
  trln := peanoAckermannTranslation
  interpret_theory φ hφ := complete.{0} _ _ fun M _ _ ↦ by
    simpa using (ackermannTranslation.models_translate_iff φ).mpr
      (Theory.models M SetTheory.FiniteZermeloFraenkelChoice hφ)

end Arithmetic

end FFL.FirstOrder
