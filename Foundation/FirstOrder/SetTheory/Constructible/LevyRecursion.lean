module

public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion

/-!
# Lévy Uniform Closure, Absoluteness, and Recursion

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### LevyFormulaClassification -/

namespace FFL.FirstOrder.SetTheory
section

/-- Uniform semantic equivalence over ZF models. The two formulas have
the same free names and the same bound-variable context. In contrast to
model-relative zdef, no defining formula may depend on the model. -/
def ZFFormulaEquivalent.{u, v} {ξ : Type u} {k : ℕ} (φ ψ : Semiformula ℒₛₑₜ ξ k) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ (v : Fin k → V) (ε : ξ → V),
      Semiformula.Eval (M := V) v ε φ ↔ Semiformula.Eval (M := V) v ε ψ

universe u v w
variable {ξ : Type u} {ζ : Type w} {k l : ℕ}

namespace ZFFormulaEquivalent
theorem refl (φ : Semiformula ℒₛₑₜ ξ k) : ZFFormulaEquivalent.{u, v} φ φ :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

theorem symm {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) : ZFFormulaEquivalent.{u, v} ψ φ :=
  fun V _ _ _ v ε ↦ (h V v ε).symm

theorem trans {φ ψ χ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) (g : ZFFormulaEquivalent.{u, v} ψ χ) :
    ZFFormulaEquivalent.{u, v} φ χ :=
  fun V _ _ _ v ε ↦ (h V v ε).trans (g V v ε)

theorem neg {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) : ZFFormulaEquivalent.{u, v} (∼ φ) (∼ ψ) := by
  intro V _ _ _ v ε
  simpa using not_congr (h V v ε)

theorem rew {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) (σ : Rew ℒₛₑₜ ξ k ζ l) :
    ZFFormulaEquivalent.{w, v} (σ ▹ φ) (σ ▹ ψ) := by
  intro V _ _ _ v ε
  simp only [Semiformula.eval_rew]
  exact h V _ _

theorem exs {φ ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) : ZFFormulaEquivalent.{u, v} (∃¹ φ) (∃¹ ψ) := by
  intro V _ _ _ v ε
  simpa only [Semiformula.eval_ex] using exists_congr (fun x ↦ h V (x :> v) ε)

theorem all {φ ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (h : ZFFormulaEquivalent.{u, v} φ ψ) : ZFFormulaEquivalent.{u, v} (∀¹ φ) (∀¹ ψ) := by
  intro V _ _ _ v ε
  simpa only [Semiformula.eval_all] using forall_congr' (fun x ↦ h V (x :> v) ε)
end ZFFormulaEquivalent

/-- Classification of an external formula by a single strict normal
form valid uniformly in all ZF models. This is deliberately stronger
than model-relative LevyDefinable. -/
def IsLevyFormula (Γ : Polarity) (s : ℕ) (φ : Semiformula ℒₛₑₜ ξ k) : Prop :=
  ∃ ψ, IsLevyNormal Γ s ψ ∧ ZFFormulaEquivalent.{u, v} φ ψ

namespace IsLevyFormula
theorem of_normal {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyNormal Γ s φ) : IsLevyFormula.{u, v} Γ s φ :=
  ⟨φ, hφ, ZFFormulaEquivalent.refl φ⟩

theorem of_bounded (Γ : Polarity) {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsMembershipBounded φ) : IsLevyFormula.{u, v} Γ 0 φ :=
  of_normal (.bounded Γ hφ)

theorem neg {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) : IsLevyFormula.{u, v} Γ.alt s (∼ φ) := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  exact ⟨∼ ψ, hψ.neg, hEq.neg⟩

theorem rew {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (σ : Rew ℒₛₑₜ ξ k ζ l) :
    IsLevyFormula.{w, v} Γ s (σ ▹ φ) := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  exact ⟨σ ▹ ψ, hψ.rew σ, hEq.rew σ⟩

theorem sigma {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚷 s φ) : IsLevyFormula.{u, v} 𝚺 (s + 1) (∃¹ φ) := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  exact ⟨∃¹ ψ, hψ.sigma, hEq.exs⟩

theorem pi {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 s φ) : IsLevyFormula.{u, v} 𝚷 (s + 1) (∀¹ φ) := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  exact ⟨∀¹ ψ, hψ.pi, hEq.all⟩

/-- Uniform classification gives the expected model-relative definition,
without introducing new free names into the uniform normal form. -/
theorem definable {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (ε : ξ → V) :
    LevyDefinable Γ s (fun v ↦ Semiformula.Eval (M := V) v ε φ) := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  refine ⟨Rew.rewriteMap ε ▹ ψ, hψ.rew (Rew.rewriteMap ε), ?_⟩
  intro v
  simpa only [Semiformula.eval_rewriteMap, Function.comp_def, id_eq] using hEq V v ε

end IsLevyFormula
end
end FFL.FirstOrder.SetTheory

/-! ### LevySetOperationGraphs -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def levyBoundedInter : Semisentence ℒₛₑₜ 3 :=
  membershipBall #0
    (.rel Language.Set.Rel.mem ![#0, #2] ⋏ .rel Language.Set.Rel.mem ![#0, #3]) ⋏
  membershipBall #1
    (.rel Language.Set.Rel.mem ![#0, #3] 🡒 .rel Language.Set.Rel.mem ![#0, #1])

private theorem levyBoundedInter_bounded : IsMembershipBounded levyBoundedInter :=
  .and (.ball #0 (.and (.rel _ _) (.rel _ _)))
    (.ball #1 ((IsMembershipBounded.rel _ _).imp (.rel _ _)))

private theorem levyBoundedInter_eval (e : Fin 3 → V) :
    Semiformula.Eval (M := V) e Empty.elim levyBoundedInter ↔ e 0 = e 1 ∩ e 2 := by
  have hEval : Semiformula.Eval (M := V) e Empty.elim levyBoundedInter ↔
      (∀ x ∈ e 0, x ∈ e 1 ∧ x ∈ e 2) ∧
        ∀ x ∈ e 1, x ∈ e 2 → x ∈ e 0 := by
    simp only [levyBoundedInter, LogicalConnective.HomClass.map_and]
    rw [eval_membershipBall, eval_membershipBall]
    simp [Semiformula.eval_rel, rel_mem_iff]
  rw [hEval]
  constructor
  · rintro ⟨hLeft, hRight⟩
    apply mem_ext_iff.mpr
    intro x
    simp only [mem_inter_iff]
    exact ⟨hLeft x, fun h ↦ hRight x h.1 h.2⟩
  · intro h
    rw [h]
    exact ⟨fun _ hx ↦ mem_inter_iff.mp hx, fun _ hx hy ↦ mem_inter_iff.mpr ⟨hx, hy⟩⟩

namespace LevyDefinable

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem of_bounded_definition {k : ℕ} (Γ : Polarity) (s : ℕ)
    (φ : Semisentence ℒₛₑₜ k) (hφ : IsMembershipBounded φ)
    (P : (Fin k → V) → Prop)
    (hP : ∀ e, Semiformula.Eval (M := V) e Empty.elim φ ↔ P e) :
    LevyDefinable Γ s P :=
  ((LevyDefinable.of_bounded (Γ := Γ) hφ Empty.elim).of_iff hP).of_zero

omit [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
/-- The ordinal predicate has a literal bounded definition. -/
theorem isOrdinal (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 1 → V ↦ IsOrdinal (e 0)) :=
  of_bounded_definition Γ s IsOrdinal.dfn isOrdinal_membershipBounded _
    (fun e ↦ IsOrdinal.defined.iff e)

/-- Membership in a supplied function space has a literal bounded graph. -/
theorem functionMembership (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 ∈ e 2 ^ e 1) :=
  of_bounded_definition Γ s boundedFunction boundedFunction_membershipBounded _
    (fun e ↦ eval_boundedFunction_iff e)

/-- The complete domain of any raw relation has a bounded graph. -/
theorem domainGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 2 → V ↦ e 0 = FFL.FirstOrder.SetTheory.domain (e 1)) :=
  of_bounded_definition Γ s boundedDomain boundedDomain_membershipBounded _
    (fun e ↦ eval_boundedDomainGraph_iff #0 #1 e Empty.elim)

/-- The complete range of any raw relation has a bounded graph. -/
theorem rangeGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 2 → V ↦ e 0 = range (e 1)) :=
  of_bounded_definition Γ s boundedRange boundedRange_membershipBounded _
    (fun e ↦ eval_boundedRangeGraph_iff #0 #1 e Empty.elim)

/-- The repository's total relation-value operation has a bounded graph,
without assuming that its input relation is functional. -/
theorem valueGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = value (e 1) (e 2)) :=
  of_bounded_definition Γ s boundedValue boundedValue_membershipBounded _
    (fun e ↦ eval_boundedValueGraph_iff #0 #1 #2 e Empty.elim)

/-- The Cartesian product operation has a bounded graph. -/
theorem prodGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = e 1 ×ˢ e 2) :=
  of_bounded_definition Γ s boundedProd boundedProd_membershipBounded _
    (fun e ↦ eval_boundedProdGraph_iff #0 #1 #2 e Empty.elim)

/-- Binary intersection has a bounded graph. -/
theorem interGraph (Γ : Polarity) (s : ℕ) :
    LevyDefinable Γ s (fun e : Fin 3 → V ↦ e 0 = e 1 ∩ e 2) :=
  of_bounded_definition Γ s levyBoundedInter levyBoundedInter_bounded _ levyBoundedInter_eval

/-- Restriction is Sigma-definable at every positive level. The proof uses
its exact definition on arbitrary raw relations, not only functions. -/
theorem restrictGraph (s : ℕ) :
    IsSigmaDefinable (s + 1) (fun e : Fin 3 → V ↦ e 0 = (e 1) ↾ (e 2)) := by
  have hRange : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 0 = range (e 1)) :=
    (rangeGraph 𝚺 (s + 1)).reindex ![0, 1]
  have hProd : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 0 = e 2 ×ˢ range (e 1)) := by
    let G : Fin 2 → (Fin 2 → V) → V :=
      ![fun e ↦ e 1, fun e ↦ range (e 0)]
    have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
      intro i
      refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
      · exact LevyDefinable.equal 𝚺 (s + 1) 0 2
      · exact hRange
    simpa [G] using
      LevyDefinable.function_substitution (F := fun e : Fin 2 → V ↦ e 0 ×ˢ e 1)
        (prodGraph 𝚺 (s + 1)) hG
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![fun e ↦ e 0, fun e ↦ e 1 ×ˢ range (e 0)]
  have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
    · exact LevyDefinable.equal 𝚺 (s + 1) 0 1
    · exact hProd
  simpa [G, restrict] using
    LevyDefinable.function_substitution (F := fun e : Fin 2 → V ↦ e 0 ∩ e 1)
      (interGraph 𝚺 (s + 1)) hG

end LevyDefinable
end
end FFL.FirstOrder.SetTheory

/-! ### LevyUniformCollection -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {k : ℕ}

private theorem formula_twoPrefix_definable {V : Type v} [SetStructure V]
    {ξ : Type u} (ψ : Semiformula ℒₛₑₜ ξ (k + 2))
    (e : Fin k → V) (ε : ξ → V) :
    ℒₛₑₜ-relation[V] (fun x y ↦ Semiformula.Eval (M := V) (y :> x :> e) ε ψ) := by
  have hR : Language.Definable ℒₛₑₜ
      (fun w : Fin (k + 2) → V ↦ Semiformula.Eval (M := V) w ε ψ) := by
    refine ⟨Rew.rewriteMap ε ▹ ψ, ?_⟩
    intro w
    simp only [Semiformula.eval_rewriteMap, id_eq]
  let f : Fin (k + 2) → (Fin 2 → V) → V :=
    Fin.cases (fun w ↦ w 1) (Fin.cases (fun w ↦ w 0) (fun i _ ↦ e i))
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · exact Language.DefinableFunction.projection 1
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (e l)
  apply (hR.substitution hf).of_iff
  intro w
  apply iff_of_eq
  change Semiformula.Eval (M := V) (w 1 :> w 0 :> e) ε ψ =
    Semiformula.Eval (M := V) (fun j ↦ f j w) ε ψ
  have he : (w 1 :> w 0 :> e) = (fun j ↦ f j w) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [he]

/-- Collection normalizes a bounded universal of a positive Sigma
formula uniformly across all ZF models. The normal form is chosen before
the model and its assignments, and keeps precisely the original names. -/
theorem levyUniformSigmaSuccessor_ball {ξ : Type u} {s : ℕ}
    (hBall : ∀ {ζ : Type u} {l : ℕ} {φ : Semiformula ℒₛₑₜ ζ (l + 1)},
      IsLevyFormula.{u, v} 𝚷 s φ → ∀ t : Semiterm ℒₛₑₜ ζ l,
        IsLevyFormula.{u, v} 𝚷 s (membershipBall t φ))
    (hBex : ∀ {ζ : Type u} {l : ℕ} {φ : Semiformula ℒₛₑₜ ζ (l + 1)},
      IsLevyFormula.{u, v} 𝚷 s φ → ∀ t : Semiterm ℒₛₑₜ ζ l,
        IsLevyFormula.{u, v} 𝚷 s (membershipBex t φ))
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)} (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (membershipBall t φ) := by
  obtain ⟨_, hψ, hEq⟩ := hφ
  cases hψ with
  | @sigma s k ψ hψ =>
    let dropB : Fin (k + 2) → Semiterm ℒₛₑₜ ξ (k + 3) :=
      Fin.cases #0 (Fin.cases #1 (fun j ↦ #(j.succ.succ.succ)))
    let χ : Semiformula ℒₛₑₜ ξ (k + 3) := ψ.subst dropB
    have hχ : IsLevyFormula.{u, v} 𝚷 s χ :=
      (IsLevyFormula.of_normal hψ).rew (Rew.subst dropB)
    let matrix : Semiformula ℒₛₑₜ ξ (k + 1) :=
      membershipBall (Rew.bShift t) (membershipBex #1 χ)
    have hMatrix : IsLevyFormula.{u, v} 𝚷 s matrix :=
      hBall (hBex hχ #1) (Rew.bShift t)
    have hOriginal : ZFFormulaEquivalent.{u, v} (membershipBall t φ) (∃¹ matrix) := by
      intro V _ _ _ e ε
      have hBody (x : V) : Semiformula.Eval (M := V) (x :> e) ε φ ↔
          ∃ y : V, Semiformula.Eval (M := V) (y :> x :> e) ε ψ := by
        simpa only [Semiformula.eval_ex] using hEq V (x :> e) ε
      have hSub (B x y : V) : Semiformula.Eval (M := V) (y :> x :> B :> e) ε χ ↔
          Semiformula.Eval (M := V) (y :> x :> e) ε ψ := by
        change Semiformula.Eval (M := V) (y :> x :> B :> e) ε (ψ.subst dropB) ↔ _
        rw [Semiformula.eval_substs]
        have he : Semiterm.val (y :> x :> B :> e) ε ∘ dropB = (y :> x :> e) := by
          funext j
          exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) j
        rw [he]
      have hMatrixEval (B : V) : Semiformula.Eval (M := V) (B :> e) ε matrix ↔
          ∀ x ∈ t.val e ε, ∃ y ∈ B, Semiformula.Eval (M := V) (y :> x :> e) ε ψ := by
        simp only [matrix, eval_membershipBall, eval_membershipBex,
          Semiterm.val_bShift, Semiterm.val_bvar, hSub]
        rfl
      simp only [eval_membershipBall, Semiformula.eval_ex, hMatrixEval]
      rw [← collection_exists_iff
        (fun x y ↦ Semiformula.Eval (M := V) (y :> x :> e) ε ψ)
        (formula_twoPrefix_definable ψ e ε) (t.val e ε)]
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hBody x))
    obtain ⟨ρ, hρ, hMatrixEq⟩ := hMatrix
    exact ⟨∃¹ ρ, hρ.sigma, hOriginal.trans hMatrixEq.exs⟩

end
end FFL.FirstOrder.SetTheory

/-! ### LevyOrdinalRecursion -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem ordinalRecursionHistory_iff (F : V → V) (α f : V) :
    (∃ B : V, f ∈ B ^ α ∧
      ∀ β ∈ α, value f β = F (f ↾ β)) ↔
        IsOrdinal.IsRecursionFunctionGraph F α f := by
  constructor
  · rintro ⟨B, hf, hStep⟩
    let : IsFunction f := IsFunction.of_mem hf
    have hDom := domain_eq_of_mem_function hf
    refine ⟨inferInstance, hDom, ?_⟩
    intro β hβ
    refine ⟨F (f ↾ β), ?_, rfl⟩
    exact (IsFunction.value_eq_iff_kpair_mem (hDom.symm ▸ hβ)).mp (hStep β hβ)
  · rintro ⟨hf, hDom, hStep⟩
    let : IsFunction f := hf
    have hMem : f ∈ range f ^ α := by
      simpa only [hDom] using IsFunction.mem_function f
    refine ⟨range f, hMem, ?_⟩
    intro β hβ
    obtain ⟨z, hz, hF⟩ := hStep β hβ
    exact (value_eq_of_kpair_mem hMem hz).trans hF

namespace LevyDefinable

/-- A recursion history has the same positive Sigma complexity as its
step graph. The certificate existentially supplies a range bound, and its
stage equations are quantified only over the supplied history domain. -/
theorem ordinalRecursionHistory {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsRecursionFunctionGraph F (e 1) (e 0)) := by
  let G : Fin 2 → (Fin 2 → V) → V :=
    ![fun e ↦ value (e 1) (e 0), fun e ↦ (e 1) ↾ (e 0)]
  have hG : ∀ i, IsSigmaDefinable (s + 1) (fun e ↦ e 0 = G i (e ·.succ)) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun z ↦ Fin.elim0 z) j) i
    · exact (valueGraph 𝚺 (s + 1)).reindex ![0, 2, 1]
    · exact (restrictGraph s).reindex ![0, 2, 1]
  have hStage : IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ value (e 1) (e 0) = F ((e 1) ↾ (e 0))) := by
    simpa [G] using hF.substitution hG
  have hAll : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦
        ∀ β ∈ e 2, value (e 1) β = F ((e 1) ↾ β)) := by
    simpa using
      (hStage.reindex (![0, 2] : Fin 2 → Fin 4)).ball (2 : Fin 3)
  have hFunction : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 1 ∈ e 0 ^ e 2) :=
    (functionMembership 𝚺 (s + 1)).reindex ![1, 2, 0]
  have hExists := (hFunction.and hAll).exs
  exact hExists.of_iff (fun e ↦ ordinalRecursionHistory_iff F (e 1) (e 0))

/-- Evaluating the step on a certified earlier graph adds only one
existential history witness, so it preserves the positive Sigma level. -/
theorem ordinalRecursionValue {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValueOfFunction F (e 1) (e 0)) := by
  have hHistory : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ IsOrdinal.IsRecursionFunctionGraph F (e 2) (e 0)) :=
    hF.ordinalRecursionHistory.reindex ![0, 2]
  have hStep : IsSigmaDefinable (s + 1)
      (fun e : Fin 3 → V ↦ e 1 = F (e 0)) :=
    hF.reindex ![1, 0]
  exact (hHistory.and hStep).exs.of_iff (fun _ ↦ Iff.rfl)

/-- The ordinal-guarded recursion-value graph has the same positive Sigma
complexity as the step graph. No claim is made about the arbitrary default
of the totalized recursion function on nonordinals. -/
theorem ordinalRecursionGraph {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1)) := by
  have hOrd : IsSigmaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal (e 1)) :=
    (LevyDefinable.isOrdinal 𝚺 (s + 1)).reindex (fun _ ↦ 1)
  apply (hOrd.and hF.ordinalRecursionValue).of_iff
  intro e
  constructor
  · rintro ⟨hα, hValue⟩
    exact ⟨hα, (IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F hF.to_definable hα).mp hValue⟩
  · rintro ⟨hα, hValue⟩
    exact ⟨hα, (IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F hF.to_definable hα).mpr hValue⟩

/-- The domain of ordinal recursion is the bounded ordinal predicate.
Consequently a positive Sigma step yields a Delta graph for the recursion. -/
theorem ordinalRecursionGraph_delta {s : ℕ} {F : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun e : Fin 2 → V ↦ e 0 = F (e 1))) :
    IsDeltaDefinable (s + 1)
      (fun e : Fin 2 → V ↦ IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1)) := by
  have hDomain : IsPiDefinable (s + 1)
      (fun e : Fin 1 → V ↦ ∃ y, IsOrdinal.IsTransfiniteRecursionValue F y (e 0)) :=
    (LevyDefinable.isOrdinal 𝚷 (s + 1)).of_iff (fun _ ↦ by
      simp [IsOrdinal.IsTransfiniteRecursionValue])
  exact LevyDefinable.partialGraph_isDelta_of_domain
    (R := fun e y ↦ IsOrdinal.IsTransfiniteRecursionValue F y (e 0))
    hF.ordinalRecursionGraph hDomain (fun _ _ _ hy hz ↦ hy.2.trans hz.2.symm)

end LevyDefinable
end
end FFL.FirstOrder.SetTheory

/-! ### LevyUniformClosure -/

namespace FFL.FirstOrder.SetTheory
section
universe u v
variable {ξ : Type u} {k l : ℕ}

namespace IsLevyFormula

/-- Transport a uniform classification along a uniform equivalence. -/
theorem of_equivalent {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (h : ZFFormulaEquivalent.{u, v} φ ψ) :
    IsLevyFormula.{u, v} Γ s ψ := by
  obtain ⟨χ, hχ, hφχ⟩ := hφ
  exact ⟨χ, hχ, h.symm.trans hφχ⟩

theorem raise {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) : IsLevyFormula.{u, v} Γ.alt (s + 1) φ := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  cases Γ
  · refine ⟨∀¹ (Rew.bShift ▹ ψ), hψ.bShift.pi, ?_⟩
    intro V _ _ _ e ε
    simpa only [Semiformula.eval_all, Semiformula.eval_bShift, forall_const] using hEq V e ε
  · refine ⟨∃¹ (Rew.bShift ▹ ψ), hψ.bShift.sigma, ?_⟩
    intro V _ _ _ e ε
    simpa only [Semiformula.eval_ex, Semiformula.eval_bShift, exists_const] using hEq V e ε

theorem of_zero {Γ Δ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ 0 φ) : IsLevyFormula.{u, v} Δ s φ := by
  induction s generalizing Δ with
  | zero =>
    obtain ⟨ψ, hψ, hEq⟩ := hφ
    exact ⟨ψ, .bounded Δ (IsLevyNormal.zero_iff.mp hψ), hEq⟩
  | succ s ih =>
    simpa using (ih (Δ := Δ.alt)).raise

theorem equal (Γ : Polarity) (s : ℕ) (t r : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} Γ s (.rel Language.Set.Rel.eq ![t, r]) :=
  (of_bounded Γ (.rel _ _)).of_zero

theorem mem (Γ : Polarity) (s : ℕ) (t r : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} Γ s (.rel Language.Set.Rel.mem ![t, r]) :=
  (of_bounded Γ (.rel _ _)).of_zero

theorem sigma_succ_iff {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u, v} 𝚺 (s + 1) φ ↔
      ∃ ψ : Semiformula ℒₛₑₜ ξ (k + 1),
        IsLevyNormal 𝚷 s ψ ∧ ZFFormulaEquivalent.{u, v} φ (∃¹ ψ) := by
  constructor
  · rintro ⟨_, hψ, hEq⟩
    cases hψ with
    | sigma hψ => exact ⟨_, hψ, hEq⟩
  · rintro ⟨ψ, hψ, hEq⟩
    exact ⟨∃¹ ψ, hψ.sigma, hEq⟩

theorem pi_succ_iff {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u, v} 𝚷 (s + 1) φ ↔
      ∃ ψ : Semiformula ℒₛₑₜ ξ (k + 1),
        IsLevyNormal 𝚺 s ψ ∧ ZFFormulaEquivalent.{u, v} φ (∀¹ ψ) := by
  constructor
  · rintro ⟨_, hψ, hEq⟩
    cases hψ with
    | pi hψ => exact ⟨_, hψ, hEq⟩
  · rintro ⟨ψ, hψ, hEq⟩
    exact ⟨∀¹ ψ, hψ.pi, hEq⟩

theorem neg_iff {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ k} :
    IsLevyFormula.{u, v} Γ s (∼ φ) ↔ IsLevyFormula.{u, v} Γ.alt s φ := by
  constructor
  · intro h
    simpa using h.neg
  · intro h
    simpa using h.neg

end IsLevyFormula

/-- Closure of a uniform formula class, quantified over all free-name
types in its syntax universe. It is a proved property, not a syntax rule. -/
structure UniformLevyClosureAt (Γ : Polarity) (s : ℕ) : Prop where
  conj : ∀ {ξ : Type u} {k} {φ ψ : Semiformula ℒₛₑₜ ξ k},
    IsLevyFormula.{u, v} Γ s φ → IsLevyFormula.{u, v} Γ s ψ →
      IsLevyFormula.{u, v} Γ s (φ ⋏ ψ)
  disj : ∀ {ξ : Type u} {k} {φ ψ : Semiformula ℒₛₑₜ ξ k},
    IsLevyFormula.{u, v} Γ s φ → IsLevyFormula.{u, v} Γ s ψ →
      IsLevyFormula.{u, v} Γ s (φ ⋎ ψ)
  ball : ∀ {ξ : Type u} {k} {φ : Semiformula ℒₛₑₜ ξ (k + 1)},
    IsLevyFormula.{u, v} Γ s φ → ∀ t : Semiterm ℒₛₑₜ ξ k,
      IsLevyFormula.{u, v} Γ s (membershipBall t φ)
  bex : ∀ {ξ : Type u} {k} {φ : Semiformula ℒₛₑₜ ξ (k + 1)},
    IsLevyFormula.{u, v} Γ s φ → ∀ t : Semiterm ℒₛₑₜ ξ k,
      IsLevyFormula.{u, v} Γ s (membershipBex t φ)

theorem UniformLevyClosureAt.dual {Γ : Polarity} {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} Γ s) : UniformLevyClosureAt.{u, v} Γ.alt s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ξ k φ ψ hφ hψ
    have hφN : IsLevyFormula.{u, v} Γ s (∼ φ) := by simpa using hφ.neg
    have hψN : IsLevyFormula.{u, v} Γ s (∼ ψ) := by simpa using hψ.neg
    simpa using (C.disj hφN hψN).neg
  · intro ξ k φ ψ hφ hψ
    have hφN : IsLevyFormula.{u, v} Γ s (∼ φ) := by simpa using hφ.neg
    have hψN : IsLevyFormula.{u, v} Γ s (∼ ψ) := by simpa using hψ.neg
    simpa using (C.conj hφN hψN).neg
  · intro ξ k φ hφ t
    have hφN : IsLevyFormula.{u, v} Γ s (∼ φ) := by simpa using hφ.neg
    simpa [membershipBex, membershipBall] using (C.bex hφN t).neg
  · intro ξ k φ hφ t
    have hφN : IsLevyFormula.{u, v} Γ s (∼ φ) := by simpa using hφ.neg
    simpa [membershipBex, membershipBall] using (C.ball hφN t).neg

theorem uniformLevyClosure_zero (Γ : Polarity) : UniformLevyClosureAt.{u, v} Γ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ξ k φ ψ ⟨χ, hχ, hφχ⟩ ⟨θ, hθ, hψθ⟩
    refine ⟨χ ⋏ θ, .bounded Γ ((IsLevyNormal.zero_iff.mp hχ).and
      (IsLevyNormal.zero_iff.mp hθ)), ?_⟩
    intro V _ _ _ e ε
    exact and_congr (hφχ V e ε) (hψθ V e ε)
  · rintro ξ k φ ψ ⟨χ, hχ, hφχ⟩ ⟨θ, hθ, hψθ⟩
    refine ⟨χ ⋎ θ, .bounded Γ ((IsLevyNormal.zero_iff.mp hχ).or
      (IsLevyNormal.zero_iff.mp hθ)), ?_⟩
    intro V _ _ _ e ε
    exact or_congr (hφχ V e ε) (hψθ V e ε)
  · rintro ξ k φ ⟨χ, hχ, hφχ⟩ t
    refine ⟨membershipBall t χ, .bounded Γ (.ball t (IsLevyNormal.zero_iff.mp hχ)), ?_⟩
    intro V _ _ _ e ε
    simp only [eval_membershipBall]
    exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hφχ V (x :> e) ε))
  · rintro ξ k φ ⟨χ, hχ, hφχ⟩ t
    refine ⟨membershipBex t χ, .bounded Γ (.bex t (IsLevyNormal.zero_iff.mp hχ)), ?_⟩
    intro V _ _ _ e ε
    simp only [eval_membershipBex]
    exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ hφχ V (x :> e) ε))

/-- The components of a pair are decoded only by membership-bounded
quantifiers, uniformly for every opaque body in the given class. -/
theorem UniformLevyClosureAt.pairComponents {Γ : Polarity} {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} Γ s)
    (p : Semiterm ℒₛₑₜ ξ k) {φ : Semiformula ℒₛₑₜ ξ (k + 2)}
    (hφ : IsLevyFormula.{u, v} Γ s φ) :
    IsLevyFormula.{u, v} Γ s (boundedPairComponents p φ) := by
  have hBody : IsLevyFormula.{u, v} Γ s (pairComponentBody φ) := by
    unfold pairComponentBody
    exact hφ.rew (Rew.subst _)
  have hGraph : IsLevyFormula.{u, v} Γ s
      (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0) :=
    (IsLevyFormula.of_bounded Γ (boundedKPairGraph_membershipBounded _ _ _)).of_zero
  exact C.bex (C.bex (C.bex (C.bex (C.conj hGraph hBody) #0)
    (boundedLiftTerm 2 p)) #0) p

/-- Two unrestricted witnesses are replaced by their Kuratowski pair.
No closure is added to the normal-form grammar. -/
theorem UniformLevyClosureAt.pairExists {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} 𝚷 s)
    {φ : Semiformula ℒₛₑₜ ξ (k + 2)} (hφ : IsLevyFormula.{u, v} 𝚷 s φ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (∃¹ (∃¹ φ)) := by
  let ψ : Semiformula ℒₛₑₜ ξ (k + 3) :=
    φ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ))))
  have hψ : IsLevyFormula.{u, v} 𝚷 s ψ :=
    hφ.rew (Rew.subst _)
  apply (C.pairComponents #0 hψ).sigma.of_equivalent
  intro V _ _ _ e ε
  have hBody (x y p : V) :
      Semiformula.Eval (M := V) (x :> y :> p :> e) ε ψ ↔
        Semiformula.Eval (M := V) (x :> y :> e) ε φ := by
    dsimp only [ψ]
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε φ)
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  simp only [Semiformula.eval_ex, eval_boundedPairComponents, Semiterm.val_bvar,
    Matrix.cons_val_zero, hBody]
  constructor
  · rintro ⟨p, x, y, _hPair, hφ⟩
    exact ⟨y, x, hφ⟩
  · rintro ⟨y, x, hφ⟩
    exact ⟨⟨x, y⟩ₖ, x, y, rfl, hφ⟩

private theorem uniformSigmaSucc_conj {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} 𝚷 s)
    {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u, v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (φ ⋏ ψ) := by
  obtain ⟨χ, hχ, hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  obtain ⟨θ, hθ, hψθ⟩ := IsLevyFormula.sigma_succ_iff.mp hψ
  let χ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    χ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))
  let θ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    θ.subst (Fin.cases #1 (fun i ↦ #(i.succ.succ)))
  have hχ' : IsLevyFormula.{u, v} 𝚷 s χ' := (IsLevyFormula.of_normal hχ).rew (Rew.subst _)
  have hθ' : IsLevyFormula.{u, v} 𝚷 s θ' := (IsLevyFormula.of_normal hθ).rew (Rew.subst _)
  apply (C.pairExists (C.conj hχ' hθ')).of_equivalent
  intro V _ _ _ e ε
  have hχEval (x y : V) :
      Semiformula.Eval (M := V) (x :> y :> e) ε χ' ↔
        Semiformula.Eval (M := V) (x :> e) ε χ := by
    dsimp only [χ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε χ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hθEval (x y : V) :
      Semiformula.Eval (M := V) (x :> y :> e) ε θ' ↔
        Semiformula.Eval (M := V) (y :> e) ε θ := by
    dsimp only [θ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε θ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (∃ y x, Semiformula.Eval (M := V) (x :> y :> e) ε χ' ∧
    Semiformula.Eval (M := V) (x :> y :> e) ε θ') ↔ _
  rw [LogicalConnective.HomClass.map_and, hφχ V e ε, hψθ V e ε]
  simp only [Semiformula.eval_ex, hχEval, hθEval]
  constructor
  · rintro ⟨y, x, hx, hy⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨y, x, hx, hy⟩

private theorem uniformSigmaSucc_disj {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} 𝚷 s)
    {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u, v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (φ ⋎ ψ) := by
  obtain ⟨χ, hχ, hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  obtain ⟨θ, hθ, hψθ⟩ := IsLevyFormula.sigma_succ_iff.mp hψ
  let χ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    χ.subst (Fin.cases #0 (fun i ↦ #(i.succ.succ)))
  let θ' : Semiformula ℒₛₑₜ ξ (k + 2) :=
    θ.subst (Fin.cases #1 (fun i ↦ #(i.succ.succ)))
  have hχ' : IsLevyFormula.{u, v} 𝚷 s χ' := (IsLevyFormula.of_normal hχ).rew (Rew.subst _)
  have hθ' : IsLevyFormula.{u, v} 𝚷 s θ' := (IsLevyFormula.of_normal hθ).rew (Rew.subst _)
  apply (C.pairExists (C.disj hχ' hθ')).of_equivalent
  intro V _ _ _ e ε
  have hχEval (x y : V) :
      Semiformula.Eval (M := V) (x :> y :> e) ε χ' ↔
        Semiformula.Eval (M := V) (x :> e) ε χ := by
    dsimp only [χ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε χ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hθEval (x y : V) :
      Semiformula.Eval (M := V) (x :> y :> e) ε θ' ↔
        Semiformula.Eval (M := V) (y :> e) ε θ := by
    dsimp only [θ']
    rw [Semiformula.eval_substs]
    apply iff_of_eq
    apply congrArg (fun w ↦ Semiformula.Eval (M := V) w ε θ)
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  change (∃ y x, Semiformula.Eval (M := V) (x :> y :> e) ε χ' ∨
    Semiformula.Eval (M := V) (x :> y :> e) ε θ') ↔ _
  rw [LogicalConnective.HomClass.map_or, hφχ V e ε, hψθ V e ε]
  simp only [Semiformula.eval_ex, hχEval, hθEval, exists_or, exists_const]
  rfl

private theorem uniformSigmaSucc_bex {s : ℕ}
    (C : UniformLevyClosureAt.{u, v} 𝚷 s)
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (membershipBex t φ) := by
  obtain ⟨χ, hχ, hφχ⟩ := IsLevyFormula.sigma_succ_iff.mp hφ
  have hMem : IsLevyFormula.{u, v} 𝚷 s
      (.rel Language.Set.Rel.mem ![#1, boundedLiftTerm 2 t]) :=
    IsLevyFormula.mem 𝚷 s _ _
  apply (C.pairExists (C.conj hMem (IsLevyFormula.of_normal hχ))).of_equivalent
  intro V _ _ _ e ε
  have hLift (y x : V) :
      (boundedLiftTerm 2 t).val (y :> x :> e) ε = t.val e ε :=
    eval_boundedLiftTerm 2 ![y, x] e ε t
  have hMemEval (y x : V) :
      Semiformula.Eval (M := V) (y :> x :> e) ε
        (.rel Language.Set.Rel.mem ![#1, boundedLiftTerm 2 t]) ↔ x ∈ t.val e ε := by
    change x ∈ (boundedLiftTerm 2 t).val (y :> x :> e) ε ↔ x ∈ t.val e ε
    rw [hLift]
  simp only [Semiformula.eval_ex, LogicalConnective.HomClass.map_and, hMemEval,
    eval_membershipBex]
  constructor
  · rintro ⟨x, y, hx, hχ⟩
    exact ⟨x, hx, (hφχ V (x :> e) ε).mpr ⟨y, hχ⟩⟩
  · rintro ⟨x, hx, hφ⟩
    obtain ⟨y, hy⟩ := (hφχ V (x :> e) ε).mp hφ
    exact ⟨x, y, hx, hy⟩

/-- Every level of the uniform Levy hierarchy is closed under finite
connectives and membership-bounded quantification. Normal forms are
chosen once, before the model or parameter assignment is given. -/
theorem uniformLevyClosure (Γ : Polarity) (s : ℕ) :
    UniformLevyClosureAt.{u, v} Γ s := by
  induction s generalizing Γ with
  | zero => exact uniformLevyClosure_zero Γ
  | succ s ih =>
    have C := ih 𝚷
    have hSigma : UniformLevyClosureAt.{u, v} 𝚺 (s + 1) :=
      ⟨uniformSigmaSucc_conj C, uniformSigmaSucc_disj C,
        levyUniformSigmaSuccessor_ball C.ball C.bex, uniformSigmaSucc_bex C⟩
    cases Γ
    · exact hSigma
    · exact hSigma.dual

namespace IsLevyFormula

theorem «and» {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (hψ : IsLevyFormula.{u, v} Γ s ψ) :
    IsLevyFormula.{u, v} Γ s (φ ⋏ ψ) := (uniformLevyClosure Γ s).conj hφ hψ

theorem «or» {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (hψ : IsLevyFormula.{u, v} Γ s ψ) :
    IsLevyFormula.{u, v} Γ s (φ ⋎ ψ) := (uniformLevyClosure Γ s).disj hφ hψ

theorem ball {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} Γ s (membershipBall t φ) :=
  (uniformLevyClosure Γ s).ball hφ t

theorem bex {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} Γ s φ) (t : Semiterm ℒₛₑₜ ξ k) :
    IsLevyFormula.{u, v} Γ s (membershipBex t φ) :=
  (uniformLevyClosure Γ s).bex hφ t

theorem exs {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (∃¹ φ) := by
  obtain ⟨χ, hχ, hφχ⟩ := sigma_succ_iff.mp hφ
  apply ((uniformLevyClosure 𝚷 s).pairExists (of_normal hχ)).of_equivalent
  intro V _ _ _ e ε
  change (∃ x y, Semiformula.Eval (M := V) (y :> x :> e) ε χ) ↔ _
  constructor
  · rintro ⟨x, y, hχ⟩
    exact ⟨x, (hφχ V (x :> e) ε).mpr ⟨y, hχ⟩⟩
  · rintro ⟨x, hφ⟩
    obtain ⟨y, hy⟩ := (hφχ V (x :> e) ε).mp hφ
    exact ⟨x, y, hy⟩

theorem all {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚷 (s + 1) φ) :
    IsLevyFormula.{u, v} 𝚷 (s + 1) (∀¹ φ) := by
  simpa using hφ.neg.exs.neg

theorem imp {Γ : Polarity} {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} Γ.alt s φ) (hψ : IsLevyFormula.{u, v} Γ s ψ) :
    IsLevyFormula.{u, v} Γ s (φ 🡒 ψ) := by
  have hφN : IsLevyFormula.{u, v} Γ s (∼ φ) := by simpa using hφ.neg
  exact hφN.or hψ

end IsLevyFormula
end
end FFL.FirstOrder.SetTheory

/-! ### LevyAbsoluteness -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {k : ℕ}

private theorem levySubtypeCons {V : Type v} {U : Set V}
    (e : Fin k → U) (x : U) :
    (fun i ↦ ((x :> e) i).val) = (x.val :> fun i ↦ (e i).val) := by
  funext i
  exact Fin.cases rfl (fun _ ↦ rfl) i

namespace IsLevyNormal

/-- A literal Sigma-one normal form is upward absolute from any
transitive induced membership class. Neither class need model ZF. -/
theorem sigma_one_upward {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k} (hφ : IsLevyNormal 𝚺 1 φ)
    (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Eval (M := U) e ε φ →
      Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  cases hφ with
  | sigma hψ =>
    intro h
    obtain ⟨x, hx⟩ := Semiformula.eval_ex.mp h
    apply Semiformula.eval_ex.mpr
    refine ⟨x.val, ?_⟩
    have hxV := ((IsLevyNormal.zero_iff.mp hψ).eval_subtype_iff hU (x :> e) ε).mp hx
    simpa only [levySubtypeCons] using hxV

/-- A literal Pi-one normal form is downward absolute to any
transitive induced membership class, without model or choice hypotheses. -/
theorem pi_one_downward {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k} (hφ : IsLevyNormal 𝚷 1 φ)
    (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ →
      Semiformula.Eval (M := U) e ε φ := by
  cases hφ with
  | pi hψ =>
    intro h
    apply Semiformula.eval_all.mpr
    intro x
    apply ((IsLevyNormal.zero_iff.mp hψ).eval_subtype_iff hU (x :> e) ε).mpr
    simpa only [levySubtypeCons] using Semiformula.eval_all.mp h x.val

end IsLevyNormal

/-- A bounded matrix also gives full existential absoluteness over a
transitive class whenever that particular existential has a witness in
the class if it has any ambient witness. This does not require the class
to model ZF and does not choose witnesses simultaneously for a family. -/
theorem IsMembershipBounded.exists_absolute_of_witness_closed
    {V : Type v} [SetStructure V] {U : Set V}
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {ψ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hψ : IsMembershipBounded ψ) (e : Fin k → U) (ε : ξ → U)
    (hClosed : (∃ x : V, Semiformula.Eval (M := V) (x :> fun i ↦ (e i).val) (fun i ↦ (ε i).val) ψ) →
      ∃ x ∈ U, Semiformula.Eval (M := V) (x :> fun i ↦ (e i).val) (fun i ↦ (ε i).val) ψ) :
    Semiformula.Eval (M := U) e ε (∃¹ ψ) ↔
      Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) (∃¹ ψ) := by
  constructor
  · exact (IsLevyNormal.sigma (.bounded 𝚷 hψ)).sigma_one_upward hU e ε
  · intro h
    obtain ⟨x, hxU, hx⟩ := hClosed (Semiformula.eval_ex.mp h)
    apply Semiformula.eval_ex.mpr
    refine ⟨⟨x, hxU⟩, ?_⟩
    apply (hψ.eval_subtype_iff hU ((⟨x, hxU⟩ : U) :> e) ε).mpr
    simpa only [levySubtypeCons] using hx

namespace IsLevyFormula

/-- Sigma-one formulas classified by uniform ZF equivalence transfer
upward when both induced structures are ZF models. The model hypothesis
on the transitive class cannot be dropped for this classification. -/
theorem sigma_one_upward {V : Type v} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} 𝚺 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Eval (M := U) e ε φ →
      Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  intro h
  exact (hEq V _ _).mpr
    (hψ.sigma_one_upward hU e ε ((hEq U e ε).mp h))

/-- The corresponding downward transfer for uniformly Pi-one formulas
also requires the normal-form equivalence in both ZF structures. -/
theorem pi_one_downward {V : Type v} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsLevyFormula.{u, v} 𝚷 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ →
      Semiformula.Eval (M := U) e ε φ := by
  obtain ⟨ψ, hψ, hEq⟩ := hφ
  intro h
  exact (hEq U e ε).mpr
    (hψ.pi_one_downward hU e ε ((hEq V _ _).mp h))

/-- Delta-one absoluteness between a ZF model and a transitive induced
ZF submodel. This does not assert absoluteness over arbitrary L stages
or arbitrary transitive sets, which need not satisfy ZF. -/
theorem delta_one_absolute {V : Type v} [SetStructure V] [Nonempty V]
    [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {U : Set V} [Nonempty U]
    [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    {ξ : Type u} {φ : Semiformula ℒₛₑₜ ξ k}
    (hSigma : IsLevyFormula.{u, v} 𝚺 1 φ)
    (hPi : IsLevyFormula.{u, v} 𝚷 1 φ) (e : Fin k → U) (ε : ξ → U) :
    Semiformula.Eval (M := U) e ε φ ↔
      Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val) φ :=
  ⟨hSigma.sigma_one_upward hU e ε, hPi.pi_one_downward hU e ε⟩

end IsLevyFormula
end
end FFL.FirstOrder.SetTheory

/-! ### LevyUniformFunctionClosure -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {k l : ℕ}

/-- The graph formula is single-valued, uniformly in every ZF model and
every assignment of its original parameters. Its output is variable zero. -/
def ZFFormulaSingleValued (φ : Semiformula ℒₛₑₜ ξ (k + 1)) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ (e : Fin k → V) (ε : ξ → V) (y z : V),
      Semiformula.Eval (M := V) (y :> e) ε φ →
      Semiformula.Eval (M := V) (z :> e) ε φ → y = z

/-- Totality of a graph formula, uniformly across ZF models and assignments. -/
def ZFFormulaTotal (φ : Semiformula ℒₛₑₜ ξ (k + 1)) : Prop :=
  ∀ (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ (e : Fin k → V) (ε : ξ → V),
      ∃ y : V, Semiformula.Eval (M := V) (y :> e) ε φ

namespace IsLevyFormula

/-- The domain of a positive Sigma graph has the same uniform Sigma
classification. This is unrestricted projection, not bounded projection. -/
theorem domain {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (∃¹ φ) :=
  hφ.exs

/-- Composition of two binary graph formulas is uniformly Sigma at the
same positive level. The witness is the intermediate function value. -/
theorem composeGraph {s : ℕ} {φ ψ : Semiformula ℒₛₑₜ ξ 2}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u, v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1)
      ((∃¹ (φ.subst ![#0, #2] ⋏ ψ.subst ![#1, #0])) : Semiformula ℒₛₑₜ ξ 2) :=
  ((hφ.rew (Rew.subst ![#0, #2])).and
    (hψ.rew (Rew.subst ![#1, #0]))).exs

/-- Pulling a unary Sigma predicate back through a Sigma graph preserves
its positive level, uniformly and without adding free names. For partial
graphs this formula asserts both existence and the predicate of the value. -/
theorem predicate_preimage {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)} {ψ : Semiformula ℒₛₑₜ ξ 1}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hψ : IsLevyFormula.{u, v} 𝚺 (s + 1) ψ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1)
      (∃¹ (φ ⋏ ψ.subst (fun _ ↦ #0))) :=
  (hφ.and (hψ.rew (Rew.subst (fun _ ↦ #0)))).exs

/-- A uniformly single-valued Sigma graph with a uniformly Pi domain
has a uniformly Pi graph. The same normal form works in every model. -/
theorem partialGraph_isPi_of_domain {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hDomain : IsLevyFormula.{u, v} 𝚷 (s + 1) (∃¹ φ))
    (hUnique : ZFFormulaSingleValued.{u, v} φ) :
    IsLevyFormula.{u, v} 𝚷 (s + 1) φ := by
  let dropCandidate : Fin (k + 1) → Semiterm ℒₛₑₜ ξ (k + 2) :=
    Fin.cases #0 (fun i ↦ #(i.succ.succ))
  let χ : Semiformula ℒₛₑₜ ξ (k + 2) := φ.subst dropCandidate
  have hχ : IsLevyFormula.{u, v} 𝚺 (s + 1) χ :=
    hφ.rew (Rew.subst dropCandidate)
  have hEq : IsLevyFormula.{u, v} 𝚷 (s + 1)
      (.rel Language.Set.Rel.eq ![#0, #1] : Semiformula ℒₛₑₜ ξ (k + 2)) :=
    IsLevyFormula.equal 𝚷 (s + 1) #0 #1
  have hCandidate : IsLevyFormula.{u, v} 𝚷 (s + 1)
      ((Rew.bShift ▹ (∃¹ φ)) ⋏
        (∀¹ (χ 🡒 .rel Language.Set.Rel.eq ![#0, #1]))) :=
    (hDomain.rew Rew.bShift).and (IsLevyFormula.imp (Γ := 𝚷) hχ hEq).all
  apply hCandidate.of_equivalent
  intro V _ _ _ e ε
  have hSub (z : V) :
      Semiformula.Eval (M := V) (z :> e) ε χ ↔
        Semiformula.Eval (M := V) (z :> (e ·.succ)) ε φ := by
    change Semiformula.Eval (M := V) (z :> e) ε (φ.subst dropCandidate) ↔ _
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (z :> e) ε ∘ dropCandidate = (z :> (e ·.succ)) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [he]
  have hEqEval (z : V) :
      Semiformula.Eval (M := V) (z :> e) ε
        (.rel Language.Set.Rel.eq ![#0, #1] : Semiformula ℒₛₑₜ ξ (k + 2)) ↔ z = e 0 := by
    simp [Semiformula.eval_rel, rel_eq_iff]
  simp only [LogicalConnective.HomClass.map_and, Semiformula.eval_bShift',
    Semiformula.eval_ex, Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply, hSub, hEqEval]
  change ((∃ z, Semiformula.Eval (M := V) (z :> (e ·.succ)) ε φ) ∧
    ∀ z, Semiformula.Eval (M := V) (z :> (e ·.succ)) ε φ → z = e 0) ↔
      Semiformula.Eval (M := V) e ε φ
  have he : (e 0 :> (e ·.succ)) = e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    rw [h z hz, he] at hz
    exact hz
  · intro h
    have h' : Semiformula.Eval (M := V) (e 0 :> (e ·.succ)) ε φ := he.symm ▸ h
    exact ⟨⟨e 0, h'⟩, fun z hz ↦ hUnique V (e ·.succ) ε z (e 0) hz h'⟩

/-- Both uniform classifications of the graph follow from its Sigma
classification, single-valuedness, and the Pi half of its domain. -/
theorem partialGraph_isDelta_of_domain {s : ℕ}
    {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hDomain : IsLevyFormula.{u, v} 𝚷 (s + 1) (∃¹ φ))
    (hUnique : ZFFormulaSingleValued.{u, v} φ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) φ ∧ IsLevyFormula.{u, v} 𝚷 (s + 1) φ :=
  ⟨hφ, hφ.partialGraph_isPi_of_domain hDomain hUnique⟩

/-- A uniformly total single-valued graph with a positive Sigma
classification has both classifications, with no separate domain premise. -/
theorem graph_isDelta {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ (k + 1)}
    (hφ : IsLevyFormula.{u, v} 𝚺 (s + 1) φ)
    (hUnique : ZFFormulaSingleValued.{u, v} φ)
    (hTotal : ZFFormulaTotal.{u, v} φ) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) φ ∧ IsLevyFormula.{u, v} 𝚷 (s + 1) φ := by
  have hTrue : IsLevyFormula.{u, v} 𝚷 (s + 1)
      (⊤ : Semiformula ℒₛₑₜ ξ k) :=
    (IsLevyFormula.of_bounded 𝚷 IsMembershipBounded.verum).of_zero
  have hDomain : IsLevyFormula.{u, v} 𝚷 (s + 1) (∃¹ φ) := by
    apply hTrue.of_equivalent
    intro V _ _ _ e ε
    change True ↔ ∃ y : V, Semiformula.Eval (M := V) (y :> e) ε φ
    exact ⟨fun _ ↦ hTotal V e ε, fun _ ↦ trivial⟩
  exact hφ.partialGraph_isDelta_of_domain hDomain hUnique

end IsLevyFormula

end
end FFL.FirstOrder.SetTheory

/-! ### LevyUniformOrdinalRecursion -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {k l : ℕ}

/-- One local recursion equation, with input order (stage, history).
Only the two displayed operation values are unrestricted witnesses. -/
def levyRecursionStageFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ (∃¹ (boundedValueGraph #1 #3 #2 ⋏
    (boundedRestrictionGraph #0 #3 #2 ⋏ step.subst ![#1, #0])))

/-- A history certificate with input order (history, ordinal).
The range bound makes native functionhood intrinsically bounded. -/
def levyRecursionHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ (boundedFunctionGraph #1 #2 #0 ⋏
    membershipBall #2 ((levyRecursionStageFormula step).subst ![#0, #2]))

/-- Apply the step to a certified earlier graph, with output-first order. -/
def levyRecursionValueFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ ((levyRecursionHistoryFormula step).subst ![#0, #2] ⋏ step.subst ![#1, #0])

/-- The recursion graph is guarded by its ordinal domain. -/
def levyOrdinalRecursionFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 2 :=
  (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
    IsOrdinal.dfn) ⋏ levyRecursionValueFormula step

namespace IsLevyFormula

theorem ordinalRecursionStage {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyRecursionStageFormula step) := by
  have hValue : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedValueGraph #1 #3 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedValueGraph_membershipBounded _ _ _)).of_zero
  have hRestrict : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedRestrictionGraph #0 #3 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRestrictionGraph_membershipBounded _ _ _)).of_zero
  exact (hValue.and (hRestrict.and (hStep.rew (Rew.subst ![#1, #0])))).exs.exs

theorem ordinalRecursionHistory {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyRecursionHistoryFormula step) := by
  have hFunction : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedFunctionGraph #1 #2 #0 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedFunctionGraph_membershipBounded _ _ _)).of_zero
  exact (hFunction.and
    ((hStep.ordinalRecursionStage.rew (Rew.subst ![#0, #2])).ball #2)).exs

theorem ordinalRecursionValue {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyRecursionValueFormula step) :=
  ((hStep.ordinalRecursionHistory.rew (Rew.subst ![#0, #2])).and
    (hStep.rew (Rew.subst ![#1, #0]))).exs

/-- A single ordinal-recursion formula has the same positive Sigma
classification as the step, uniformly over all models and assignments. -/
theorem ordinalRecursionGraph {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyOrdinalRecursionFormula step) := by
  have hOrd : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
        IsOrdinal.dfn) :=
    (IsLevyFormula.of_bounded 𝚺 (isOrdinal_membershipBounded.rew _)).of_zero
  exact hOrd.and hStep.ordinalRecursionValue

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [SetStructure V] [Nonempty V] in
private theorem twoPrefix_eq (e : Fin 2 → V) : ![e 0, e 1] = e := by
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun z ↦ Fin.elim0 z) j) i

theorem eval_levyRecursionStageFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyRecursionStageFormula step) ↔
      value (e 1) (e 0) = F ((e 1) ↾ (e 0)) := by
  have hValue (z r : V) :
      Semiformula.Eval (M := V) (r :> z :> e) ε
        (boundedValueGraph #1 #3 #2) ↔ z = value (e 1) (e 0) :=
    eval_boundedValueGraph_iff #1 #3 #2 (r :> z :> e) ε
  have hRestrict (z r : V) :
      Semiformula.Eval (M := V) (r :> z :> e) ε
        (boundedRestrictionGraph #0 #3 #2) ↔ r = (e 1) ↾ (e 0) :=
    eval_boundedRestrictionGraph_iff #0 #3 #2 (r :> z :> e) ε
  have hStep' (z r : V) :
      Semiformula.Eval (M := V) (r :> z :> e) ε (step.subst ![#1, #0]) ↔ z = F r := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (r :> z :> e) ε ∘
        (![#1, #0] : Fin 2 → Semiterm ℒₛₑₜ ξ 4) = ![z, r] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact hStep ![z, r]
  simp only [levyRecursionStageFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hValue, hRestrict, hStep']
  simp

theorem eval_levyRecursionHistoryFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyRecursionHistoryFormula step) ↔
      IsOrdinal.IsRecursionFunctionGraph F (e 1) (e 0) := by
  have hFunction (B : V) :
      Semiformula.Eval (M := V) (B :> e) ε (boundedFunctionGraph #1 #2 #0) ↔
        e 0 ∈ B ^ e 1 :=
    eval_boundedFunctionGraph_iff (B :> e) ε #1 #2 #0
  have hStage (B β : V) :
      Semiformula.Eval (M := V) (β :> B :> e) ε
        ((levyRecursionStageFormula step).subst ![#0, #2]) ↔
          value (e 0) β = F ((e 0) ↾ β) := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (β :> B :> e) ε ∘
        (![#0, #2] : Fin 2 → Semiterm ℒₛₑₜ ξ 4) = ![β, e 0] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact eval_levyRecursionStageFormula step F ε hStep ![β, e 0]
  have hHistory : Semiformula.Eval (M := V) e ε (levyRecursionHistoryFormula step) ↔
      ∃ B : V, e 0 ∈ B ^ e 1 ∧
        ∀ β ∈ e 1, value (e 0) β = F ((e 0) ↾ β) := by
    simp only [levyRecursionHistoryFormula, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, hFunction, eval_membershipBall,
      Semiterm.val_bvar, hStage]
    rfl
  exact hHistory.trans (ordinalRecursionHistory_iff F (e 1) (e 0))

theorem eval_levyRecursionValueFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyRecursionValueFormula step) ↔
      IsOrdinal.IsTransfiniteRecursionValueOfFunction F (e 1) (e 0) := by
  have hHistory (f : V) :
      Semiformula.Eval (M := V) (f :> e) ε
        ((levyRecursionHistoryFormula step).subst ![#0, #2]) ↔
          IsOrdinal.IsRecursionFunctionGraph F (e 1) f := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (f :> e) ε ∘
        (![#0, #2] : Fin 2 → Semiterm ℒₛₑₜ ξ 3) = ![f, e 1] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact eval_levyRecursionHistoryFormula step F ε hStep ![f, e 1]
  have hValue (f : V) :
      Semiformula.Eval (M := V) (f :> e) ε (step.subst ![#1, #0]) ↔ e 0 = F f := by
    rw [Semiformula.eval_substs]
    have he : Semiterm.val (f :> e) ε ∘
        (![#1, #0] : Fin 2 → Semiterm ℒₛₑₜ ξ 3) = ![e 0, f] := by
      funext i
      exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun q ↦ Fin.elim0 q) j) i
    rw [he]
    exact hStep ![e 0, f]
  simp only [levyRecursionValueFormula, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, hHistory, hValue,
    IsOrdinal.IsTransfiniteRecursionValueOfFunction]
  rfl


omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem step_definable (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1)) :
    ℒₛₑₜ-function₁[V] F := by
  refine ⟨Rew.rewriteMap ε ▹ step, ?_⟩
  intro e
  rw [Semiformula.eval_rewriteMap]
  exact hStep e

/-- Exact semantics of the uniform recursion formula, including its
ordinal guard and excluding the default branch on nonordinals. -/
theorem eval_levyOrdinalRecursionFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyOrdinalRecursionFormula step) ↔
      IsOrdinal.IsTransfiniteRecursionValue F (e 0) (e 1) := by
  have hOrd : Semiformula.Eval (M := V) e ε
      (Rew.map (fun _ : Fin 1 ↦ (1 : Fin 2)) (Empty.elim : Empty → ξ) ▹
        IsOrdinal.dfn) ↔ IsOrdinal (e 1) := by
    rw [Semiformula.eval_map]
    have hε : ε ∘ (Empty.elim : Empty → ξ) = Empty.elim := by
      funext i
      exact Empty.elim i
    rw [hε]
    exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) (fun _ : Fin 1 ↦ e 1)
  rw [levyOrdinalRecursionFormula, LogicalConnective.HomClass.map_and, hOrd,
    eval_levyRecursionValueFormula step F ε hStep e]
  exact and_congr_right (fun hα ↦
    IsOrdinal.isTransfiniteRecursionValueOfFunction_iff_eq_transfiniteRecursionValueFn
      F (step_definable step F ε hStep) hα)

end Semantics


/-- Unique total graph formulas determine a meta-level function in each
model. This choice is used only in the semantic proof, not as an object-level
choice axiom or to choose the uniform normal form. -/
private theorem uniform_step_function (step : Semiformula ℒₛₑₜ ξ 2)
    (hUnique : ZFFormulaSingleValued.{u, v} step)
    (hTotal : ZFFormulaTotal.{u, v} step)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun r ↦ Classical.choose (hTotal V ![r] ε)
  have hF (r : V) : Semiformula.Eval (M := V) (F r :> ![r]) ε step :=
    Classical.choose_spec (hTotal V ![r] ε)
  refine ⟨F, ?_⟩
  intro e
  have he : (e 0 :> ![e 1]) = e := twoPrefix_eq e
  constructor
  · intro h
    have h' : Semiformula.Eval (M := V) (e 0 :> ![e 1]) ε step := he.symm ▸ h
    exact hUnique V ![e 1] ε (e 0) (F (e 1)) h' (hF (e 1))
  · intro h
    have h' : Semiformula.Eval (M := V) (e 0 :> ![e 1]) ε step := h.symm ▸ hF (e 1)
    exact he ▸ h'

namespace IsLevyFormula

/-- A uniformly total single-valued positive Sigma step has a uniformly
Delta ordinal-recursion graph. The domain normal form is just the bounded
ordinal predicate, and every normal-form witness keeps the original names. -/
theorem ordinalRecursionGraph_delta {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step)
    (hUnique : ZFFormulaSingleValued.{u, v} step)
    (hTotal : ZFFormulaTotal.{u, v} step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyOrdinalRecursionFormula step) ∧
      IsLevyFormula.{u, v} 𝚷 (s + 1) (levyOrdinalRecursionFormula step) := by
  have hOrdinal : IsLevyFormula.{u, v} 𝚷 (s + 1)
      (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → ξ) ▹ IsOrdinal.dfn) :=
    (IsLevyFormula.of_bounded 𝚷 (isOrdinal_membershipBounded.rew _)).of_zero
  have hDomain : IsLevyFormula.{u, v} 𝚷 (s + 1)
      (∃¹ (levyOrdinalRecursionFormula step)) := by
    apply hOrdinal.of_equivalent
    intro V _ _ _ e ε
    obtain ⟨F, hF⟩ := uniform_step_function step hUnique hTotal V ε
    have hOrd : Semiformula.Eval (M := V) e ε
        (Rew.map (id : Fin 1 → Fin 1) (Empty.elim : Empty → ξ) ▹ IsOrdinal.dfn) ↔
          IsOrdinal (e 0) := by
      rw [Semiformula.eval_map]
      have hε : ε ∘ (Empty.elim : Empty → ξ) = Empty.elim := by
        funext i
        exact Empty.elim i
      rw [hε]
      exact Defined.eval_iff (M := V) (φ := IsOrdinal.dfn) e
    have hEval (y : V) :
        Semiformula.Eval (M := V) (y :> e) ε (levyOrdinalRecursionFormula step) ↔
          IsOrdinal (e 0) ∧ y = IsOrdinal.transfiniteRecursionValueFn F (e 0) :=
      eval_levyOrdinalRecursionFormula step F ε hF (y :> e)
    rw [hOrd, Semiformula.eval_ex]
    simp only [hEval]
    constructor
    · intro h
      exact ⟨IsOrdinal.transfiniteRecursionValueFn F (e 0), h, rfl⟩
    · rintro ⟨_, h, _⟩
      exact h
  have hGraphUnique : ZFFormulaSingleValued.{u, v} (levyOrdinalRecursionFormula step) := by
    intro V _ _ _ e ε y z hy hz
    obtain ⟨F, hF⟩ := uniform_step_function step hUnique hTotal V ε
    have hy' := (eval_levyOrdinalRecursionFormula step F ε hF (y :> e)).mp hy
    have hz' := (eval_levyOrdinalRecursionFormula step F ε hF (z :> e)).mp hz
    exact hy'.2.trans hz'.2.symm
  exact hStep.ordinalRecursionGraph.partialGraph_isDelta_of_domain hDomain hGraphUnique

end IsLevyFormula

end
end FFL.FirstOrder.SetTheory

/-! ### LevyRecursionAbsoluteness -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {k l : ℕ}
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {U : Set V} [Nonempty U] [U↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace IsLevyFormula

/-- A total single-valued uniformly Sigma-one step yields an absolute
ordinal-recursion formula between transitive induced ZF models. Neither an
arbitrary transitive set nor an arbitrary constructible stage is assumed
to satisfy the required model hypotheses. -/
theorem ordinalRecursion_absolute {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u, v} step)
    (hTotal : ZFFormulaTotal.{u, v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (e : Fin 2 → U) (ε : ξ → U) :
    Semiformula.Eval (M := U) e ε (levyOrdinalRecursionFormula step) ↔
      Semiformula.Eval (M := V) (fun i ↦ (e i).val) (fun i ↦ (ε i).val)
        (levyOrdinalRecursionFormula step) := by
  have hDelta := hStep.ordinalRecursionGraph_delta hUnique hTotal
  exact hDelta.1.delta_one_absolute hU hDelta.2 e ε

/-- Exact step semantics in the two models turns formula absoluteness
into absoluteness of their ordinal-guarded recursive-value graphs. -/
theorem ordinalRecursion_graph_absolute {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u, v} step)
    (hTotal : ZFFormulaTotal.{u, v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (Fsmall : U → U) (Fbig : V → V) (ε : ξ → U)
    (hSmall : ∀ e, Semiformula.Eval (M := U) e ε step ↔ e 0 = Fsmall (e 1))
    (hBig : ∀ e, Semiformula.Eval (M := V) e (fun i ↦ (ε i).val) step ↔
      e 0 = Fbig (e 1)) (y α : U) :
    IsOrdinal.IsTransfiniteRecursionValue Fsmall y α ↔
      IsOrdinal.IsTransfiniteRecursionValue Fbig y.val α.val := by
  have hAbs := hStep.ordinalRecursion_absolute hUnique hTotal hU ![y, α] ε
  have hSmallEval :=
    eval_levyOrdinalRecursionFormula step Fsmall ε hSmall ![y, α]
  have hBigEval :=
    eval_levyOrdinalRecursionFormula step Fbig (fun i ↦ (ε i).val) hBig
      (fun i ↦ (![y, α] i).val)
  exact hSmallEval.symm.trans (hAbs.trans hBigEval)

/-- At an ordinal in the transitive ZF submodel, both recursions have
the same actual value after applying the inclusion of the submodel. -/
theorem ordinalRecursion_values_agree {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 1 step)
    (hUnique : ZFFormulaSingleValued.{u, v} step)
    (hTotal : ZFFormulaTotal.{u, v} step)
    (hU : ∀ a ∈ U, ∀ b ∈ a, b ∈ U)
    (Fsmall : U → U) (Fbig : V → V) (ε : ξ → U)
    (hSmall : ∀ e, Semiformula.Eval (M := U) e ε step ↔ e 0 = Fsmall (e 1))
    (hBig : ∀ e, Semiformula.Eval (M := V) e (fun i ↦ (ε i).val) step ↔
      e 0 = Fbig (e 1)) (α : U) (hα : IsOrdinal α.val) :
    (IsOrdinal.transfiniteRecursionValueFn Fsmall α).val =
      IsOrdinal.transfiniteRecursionValueFn Fbig α.val := by
  have hαSmall : IsOrdinal α := (isOrdinal_subtype_iff hU α).mpr hα
  have hValue : IsOrdinal.IsTransfiniteRecursionValue Fsmall
      (IsOrdinal.transfiniteRecursionValueFn Fsmall α) α := ⟨hαSmall, rfl⟩
  exact ((hStep.ordinalRecursion_graph_absolute hUnique hTotal hU
    Fsmall Fbig ε hSmall hBig _ α).mp hValue).2

end IsLevyFormula
end
end FFL.FirstOrder.SetTheory

/-! ### LevySuccessorLimitRecursion -/

namespace FFL.FirstOrder.SetTheory
section

universe u v
variable {ξ : Type u} {k l : ℕ}

/-- The successor branch only searches inside the domain: every predecessor
of a successor set belongs to that successor, even for nonordinal inputs. -/
def levySuccLimitSuccessorFormula (step : Semiformula ℒₛₑₜ ξ 2) :
    Semiformula ℒₛₑₜ ξ 3 :=
  membershipBex #2 (boundedInsertGraph #3 #0 #0 ⋏
    (∃¹ (boundedValueGraph #0 #3 #1 ⋏ step.subst ![#2, #0])))

/-- The three branches have input order (output, history, domain). All
structural tests are literal bounded formulas; only operation values are
unrestricted witnesses. -/
def levySuccLimitBodyFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 3 :=
  (membershipBall #2 ⊥ ⋏ initial.subst ![#0]) ⋎
    (levySuccLimitSuccessorFormula step ⋎
      ((∼ membershipBall #2 ⊥) ⋏
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) ⋏
          (∃¹ (boundedRangeGraph #0 #2 ⋏ boundedSUnionGraph #1 #0)))))

/-- A fixed graph formula for successor/limit recursion steps. It makes no
assumption that the supplied history is functional or has ordinal domain. -/
def levySuccLimitStepFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ (boundedDomainGraph #0 #2 ⋏
    (levySuccLimitBodyFormula initial step).subst ![#1, #2, #0])

namespace IsLevyFormula

theorem succLimitSuccessor {s : ℕ} {step : Semiformula ℒₛₑₜ ξ 2}
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levySuccLimitSuccessorFormula step) := by
  have hSucc : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedInsertGraph #3 #0 #0 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedInsertGraph_membershipBounded _ _ _)).of_zero
  have hValue : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedValueGraph #0 #3 #1 : Semiformula ℒₛₑₜ ξ 5) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedValueGraph_membershipBounded _ _ _)).of_zero
  exact (hSucc.and (hValue.and (hStep.rew (Rew.subst ![#2, #0]))).exs).bex #2

theorem succLimitBody {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u, v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levySuccLimitBodyFormula initial step) := by
  have hEmpty : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2 .falsum)).of_zero
  have hNonempty : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (∼ membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 ((IsMembershipBounded.ball #2 .falsum).neg)).of_zero
  have hNoSucc : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) :
        Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2
      ((boundedInsertGraph_membershipBounded _ _ _).neg))).of_zero
  have hRange : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedRangeGraph #0 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  have hUnion : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedSUnionGraph #1 #0 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedSUnionGraph_membershipBounded _ _)).of_zero
  exact (hEmpty.and (hInitial.rew (Rew.subst ![#0]))).or
    (hStep.succLimitSuccessor.or
      (hNonempty.and (hNoSucc.and (hRange.and hUnion).exs)))

/-- Successor/limit step formation preserves every positive uniform Sigma
level. This is independent of the eventual ordinal recursion. -/
theorem succLimitStep {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u, v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levySuccLimitStepFormula initial step) := by
  have hDomain : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedDomainGraph #0 #2 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDomainGraph_membershipBounded _ _)).of_zero
  exact (hDomain.and
    ((hInitial.succLimitBody hStep).rew (Rew.subst ![#1, #2, #0]))).exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem eval_substitutedStep {n : ℕ} (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (t r : Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) :
    Semiformula.Eval (M := V) e ε (step.subst ![t, r]) ↔
      t.val e ε = F (r.val e ε) := by
  rw [Semiformula.eval_substs, hStep]
  rfl

theorem eval_levySuccLimitSuccessorFormula (step : Semiformula ℒₛₑₜ ξ 2)
    (F : V → V) (ε : ξ → V)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 3 → V) :
    Semiformula.Eval (M := V) e ε (levySuccLimitSuccessorFormula step) ↔
      ∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β) := by
  simp only [levySuccLimitSuccessorFormula, eval_membershipBex,
    LogicalConnective.HomClass.map_and, eval_boundedInsertGraph_iff,
    Semiformula.eval_ex, eval_boundedValueGraph_iff,
    eval_substitutedStep step F ε hStep, Semiterm.val_bvar,
    Matrix.cons_val_zero]
  change (∃ β ∈ e 2, e 2 = insert β β ∧
    ∃ z, z = value (e 1) β ∧ e 0 = F z) ↔ _
  simp only [SetTheory.succ, exists_eq_left]

theorem eval_levySuccLimitBodyFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Eval (M := V) e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 3 → V) :
    Semiformula.Eval (M := V) e ε (levySuccLimitBodyFormula initial step) ↔
      (e 2 = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (e 2 ≠ ∅ ∧ (∀ β ∈ e 2, e 2 ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
  have hInit : Semiformula.Eval (M := V) e ε (initial.subst ![#0]) ↔ e 0 = a := by
    rw [Semiformula.eval_substs, hInitial]
    rfl
  simp only [levySuccLimitBodyFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    eval_membershipBall, hInit, eval_levySuccLimitSuccessorFormula step F ε hStep,
    eval_boundedInsertGraph_iff, Semiformula.eval_ex, eval_boundedRangeGraph_iff,
    eval_boundedSUnionGraph_iff, Semiterm.val_bvar, Matrix.cons_val_zero,
    ]
  change ((∀ x ∈ e 2, False) ∧ e 0 = a) ∨
    (∃ β ∈ e 2, e 2 = insert β β ∧ e 0 = F (value (e 1) β)) ∨
    ((¬ ∀ x ∈ e 2, False) ∧ (∀ β ∈ e 2, ¬ e 2 = insert β β) ∧
      ∃ B, B = range (e 1) ∧ e 0 = ⋃ˢ B) ↔ _
  have hEmpty : (∀ x ∈ e 2, False) ↔ e 2 = ∅ := isEmpty_iff_eq_empty
  simp only [hEmpty, SetTheory.succ, exists_eq_left]

/-- Exact agreement with the existing total successor/limit step, including
raw malformed histories. No default recursion value is classified here. -/
theorem eval_levySuccLimitStepFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Eval (M := V) e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levySuccLimitStepFormula initial step) ↔
      e 0 = IsOrdinal.SuccLimitRecursionStep a F (e 1) := by
  have hBody (D : V) :
      Semiformula.Eval (M := V) (D :> e) ε
        ((levySuccLimitBodyFormula initial step).subst ![#1, #2, #0]) ↔
        (D = ∅ ∧ e 0 = a) ∨
          (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)) := by
    rw [Semiformula.eval_substs]
    exact eval_levySuccLimitBodyFormula initial step a F ε hInitial hStep _
  have hRaw : Semiformula.Eval (M := V) e ε (levySuccLimitStepFormula initial step) ↔
      (domain (e 1) = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧
          (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = ⋃ˢ range (e 1)) := by
    simp only [levySuccLimitStepFormula, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, eval_boundedDomainGraph_iff,
      Semiterm.val_bvar, Matrix.cons_val_zero, hBody]
    change (∃ D, D = domain (e 1) ∧
      ((D = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = ⋃ˢ range (e 1)))) ↔ _
    simp only [exists_eq_left]
  rw [hRaw, IsOrdinal.succLimitRecursionStep_eq_iff]
  have hBound (β : V) (h : domain (e 1) = succ β) : β ∈ domain (e 1) :=
    h.symm ▸ mem_succ_self β
  constructor
  · rintro (h | ⟨β, _hb, hβ, hy⟩ | ⟨hne, hAll, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hβ, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β hβ ↦ hAll β (hBound β hβ) hβ, hy⟩)
  · rintro (h | ⟨β, hβ, hy⟩ | ⟨hne, hAll, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hBound β hβ, hβ, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β _hb ↦ hAll β, hy⟩)

end Semantics

namespace IsOrdinal
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Changing a successor operation away from the actual earlier values
does not change a successor/limit hierarchy on ordinal inputs. This lets
complexity proofs totalize a typed operation without changing the original
hierarchy or its unsupported defaults off the ordinals. -/
theorem succLimit_values_eq_of_step_agrees (a : V) (F G : V → V)
    (hF : ℒₛₑₜ-function₁[V] F) (hG : ℒₛₑₜ-function₁[V] G)
    (hAgree : ∀ β, IsOrdinal β →
      G (transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β) =
        F (transfiniteRecursionValueFn (SuccLimitRecursionStep a F) β))
    {α : V} (hα : IsOrdinal α) :
    transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
      transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α := by
  have hValuesF := transfiniteRecursionValueFn_definable _
    (succLimitRecursionStep_definable a F hF)
  have hValuesG := transfiniteRecursionValueFn_definable _
    (succLimitRecursionStep_definable a G hG)
  have hP : ℒₛₑₜ-predicate[V] (fun α ↦
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α) :=
    Language.DefinableRel.comp (P := Eq) hValuesG hValuesF
  have hAll : ∀ α : Ordinal V,
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α.val =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α.val := by
    apply transfinite_induction (P := fun α ↦
      transfiniteRecursionValueFn (SuccLimitRecursionStep a G) α =
        transfiniteRecursionValueFn (SuccLimitRecursionStep a F) α) hP
    intro α ih
    by_cases hz : α.val = 0
    · rw [hz, succLimitRecursionStep_zero_transfiniteRecursionValueFn a G hG,
        succLimitRecursionStep_zero_transfiniteRecursionValueFn a F hF]
    by_cases hs : ∃ β, α.val = succ β
    · obtain ⟨β, he⟩ := hs
      have hb : β ∈ α.val := he.symm ▸ mem_succ_self β
      have hβ := α.ordinal.of_mem hb
      rw [he, succLimitRecursionStep_successor_transfiniteRecursionValueFn a G hG hβ,
        succLimitRecursionStep_successor_transfiniteRecursionValueFn a F hF hβ,
        ih ⟨β, hβ⟩ (Ordinal.lt_def.mpr hb), hAgree β hβ]
    · have hl : IsLimitOrdinal α.val :=
        ⟨α.ordinal, zero_def (V := V) ▸ hz, fun x hx ↦ by
          let := α.ordinal.of_mem hx
          rcases IsOrdinal.subset_iff.mp (Ordinal.subset_succ_iff.mpr hx) with h | h
          · exact (hs ⟨x, h.symm⟩).elim
          · exact h⟩
      apply mem_ext
      intro x
      rw [mem_succLimitRecursionValue_limit a G hG hl,
        mem_succLimitRecursionValue_limit a F hF hl]
      constructor
      · rintro ⟨β, hb, hx⟩
        exact ⟨β, hb, (ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)) ▸ hx⟩
      · rintro ⟨β, hb, hx⟩
        exact ⟨β, hb, (ih ⟨β, α.ordinal.of_mem hb⟩ (Ordinal.lt_def.mpr hb)).symm ▸ hx⟩
  exact hAll ⟨α, hα⟩

end IsOrdinal
end
end FFL.FirstOrder.SetTheory

/-! ### LevyGeneralSuccLimitRecursion -/

namespace FFL.FirstOrder.SetTheory
section
universe u v
variable {ξ : Type u} {k l : ℕ}

/-- Three raw recursion branches with input order (output, history, domain).
The successor and its negation search only inside the supplied domain.
The limit operation receives the actual range of the history. -/
def levyGeneralSuccLimitBodyFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step limit : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 3 :=
  (membershipBall #2 ⊥ ⋏ initial.subst ![#0]) ⋎
    (levySuccLimitSuccessorFormula step ⋎
      ((∼ membershipBall #2 ⊥) ⋏
        (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) ⋏
          (∃¹ (boundedRangeGraph #0 #2 ⋏ limit.subst ![#1, #0])))))

/-- A fixed graph constructor for the actual total raw general
successor/limit step. No ordinal or function-validity guard is added. -/
def levyGeneralSuccLimitStepFormula (initial : Semiformula ℒₛₑₜ ξ 1)
    (step limit : Semiformula ℒₛₑₜ ξ 2) : Semiformula ℒₛₑₜ ξ 2 :=
  ∃¹ (boundedDomainGraph #0 #2 ⋏
    (levyGeneralSuccLimitBodyFormula initial step limit).subst ![#1, #2, #0])

namespace IsLevyFormula

/-- Arbitrary limit operations preserve the same positive uniform Sigma
level, just as successor operations do. All branch tests remain bounded. -/
theorem generalSuccLimitBody {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u, v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u, v} 𝚺 (s + 1) limit) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyGeneralSuccLimitBodyFormula initial step limit) := by
  have hEmpty : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2 .falsum)).of_zero
  have hNonempty : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (∼ membershipBall #2 ⊥ : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 ((IsMembershipBounded.ball #2 .falsum).neg)).of_zero
  have hNoSucc : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (membershipBall #2 (∼ boundedInsertGraph #3 #0 #0) :
        Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (.ball #2
      ((boundedInsertGraph_membershipBounded _ _ _).neg))).of_zero
  have hRange : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedRangeGraph #0 #2 : Semiformula ℒₛₑₜ ξ 4) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedRangeGraph_membershipBounded _ _)).of_zero
  exact (hEmpty.and (hInitial.rew (Rew.subst ![#0]))).or
    (hStep.succLimitSuccessor.or
      (hNonempty.and (hNoSucc.and
        (hRange.and (hLimit.rew (Rew.subst ![#1, #0]))).exs)))

/-- A single formula, with the original free names, defines the general
raw step at every positive Sigma level of its three component graphs. -/
theorem generalSuccLimitStep {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u, v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u, v} 𝚺 (s + 1) limit) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) := by
  have hDomain : IsLevyFormula.{u, v} 𝚺 (s + 1)
      (boundedDomainGraph #0 #2 : Semiformula ℒₛₑₜ ξ 3) :=
    (IsLevyFormula.of_bounded 𝚺 (boundedDomainGraph_membershipBounded _ _)).of_zero
  exact (hDomain.and
    ((hInitial.generalSuccLimitBody hStep hLimit).rew (Rew.subst ![#1, #2, #0]))).exs

end IsLevyFormula

section Semantics
variable {V : Type v} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Exact body semantics on arbitrary histories and domain candidates. -/
theorem eval_levyGeneralSuccLimitBodyFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F H : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Eval (M := V) e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (hLimit : ∀ e, Semiformula.Eval (M := V) e ε limit ↔ e 0 = H (e 1))
    (e : Fin 3 → V) :
    Semiformula.Eval (M := V) e ε (levyGeneralSuccLimitBodyFormula initial step limit) ↔
      (e 2 = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ e 2, e 2 = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (e 2 ≠ ∅ ∧ (∀ β ∈ e 2, e 2 ≠ succ β) ∧
          e 0 = H (range (e 1))) := by
  have hInit : Semiformula.Eval (M := V) e ε (initial.subst ![#0]) ↔ e 0 = a := by
    rw [Semiformula.eval_substs, hInitial]
    rfl
  have hLim (B : V) :
      Semiformula.Eval (M := V) (B :> e) ε (limit.subst ![#1, #0]) ↔ e 0 = H B := by
    rw [Semiformula.eval_substs, hLimit]
    rfl
  simp only [levyGeneralSuccLimitBodyFormula, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
    eval_membershipBall, hInit, eval_levySuccLimitSuccessorFormula step F ε hStep,
    eval_boundedInsertGraph_iff, Semiformula.eval_ex, eval_boundedRangeGraph_iff,
    Semiterm.val_bvar, Matrix.cons_val_zero, hLim]
  change ((∀ x ∈ e 2, False) ∧ e 0 = a) ∨
    (∃ β ∈ e 2, e 2 = insert β β ∧ e 0 = F (value (e 1) β)) ∨
    ((¬ ∀ x ∈ e 2, False) ∧ (∀ β ∈ e 2, ¬ e 2 = insert β β) ∧
      ∃ B, B = range (e 1) ∧ e 0 = H B) ↔ _
  have hEmpty : (∀ x ∈ e 2, False) ↔ e 2 = ∅ := isEmpty_iff_eq_empty
  simp only [hEmpty, SetTheory.succ, exists_eq_left]

/-- Exact ambient semantics of the fixed graph, on all raw histories.
Bounding the predecessor test loses nothing: if D = succ β, then β ∈ D.
The proof uses Zermelo alone, hence also holds in every native ZF model. -/
theorem eval_levyGeneralSuccLimitStepFormula
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (a : V) (F H : V → V) (ε : ξ → V)
    (hInitial : ∀ e, Semiformula.Eval (M := V) e ε initial ↔ e 0 = a)
    (hStep : ∀ e, Semiformula.Eval (M := V) e ε step ↔ e 0 = F (e 1))
    (hLimit : ∀ e, Semiformula.Eval (M := V) e ε limit ↔ e 0 = H (e 1))
    (e : Fin 2 → V) :
    Semiformula.Eval (M := V) e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
      e 0 = generalSuccLimitStep a F H (e 1) := by
  have hBody (D : V) :
      Semiformula.Eval (M := V) (D :> e) ε
        ((levyGeneralSuccLimitBodyFormula initial step limit).subst ![#1, #2, #0]) ↔
        (D = ∅ ∧ e 0 = a) ∨
          (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
          (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = H (range (e 1))) := by
    rw [Semiformula.eval_substs]
    exact eval_levyGeneralSuccLimitBodyFormula initial step limit a F H ε hInitial hStep hLimit _
  have hRaw : Semiformula.Eval (M := V) e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
      (domain (e 1) = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ domain (e 1), domain (e 1) = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (domain (e 1) ≠ ∅ ∧
          (∀ β ∈ domain (e 1), domain (e 1) ≠ succ β) ∧
          e 0 = H (range (e 1))) := by
    simp only [levyGeneralSuccLimitStepFormula, Semiformula.eval_ex,
      LogicalConnective.HomClass.map_and, eval_boundedDomainGraph_iff,
      Semiterm.val_bvar, Matrix.cons_val_zero, hBody]
    change (∃ D, D = domain (e 1) ∧
      ((D = ∅ ∧ e 0 = a) ∨
        (∃ β ∈ D, D = succ β ∧ e 0 = F (value (e 1) β)) ∨
        (D ≠ ∅ ∧ (∀ β ∈ D, D ≠ succ β) ∧ e 0 = H (range (e 1))))) ↔ _
    simp only [exists_eq_left]
  rw [hRaw, generalSuccLimitStep_eq_iff]
  have hBound (β : V) (h : domain (e 1) = succ β) : β ∈ domain (e 1) :=
    h.symm ▸ mem_succ_self β
  constructor
  · rintro (h | ⟨β, _hb, hβ, hy⟩ | ⟨hne, hAll, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hβ, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β hβ ↦ hAll β (hBound β hβ) hβ, hy⟩)
  · rintro (h | ⟨β, hβ, hy⟩ | ⟨hne, hAll, hy⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨β, hBound β hβ, hβ, hy⟩)
    · exact Or.inr (Or.inr ⟨hne, fun β _hb ↦ hAll β, hy⟩)

end Semantics

/-- Uniformly total single-valued component graphs determine a raw step
function in each model. This is only metatheoretic choice of semantic
functions, never an object-level choice axiom or a new syntactic parameter. -/
private theorem generalUniformUnaryFunction (φ : Semiformula ℒₛₑₜ ξ 2)
    (hφ : ZFFormulaSingleValued.{u, v} φ ∧ ZFFormulaTotal.{u, v} φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ F : V → V, ∀ e, Semiformula.Eval (M := V) e ε φ ↔ e 0 = F (e 1) := by
  classical
  let F : V → V := fun r ↦ Classical.choose (hφ.2 V ![r] ε)
  have hF (r : V) : Semiformula.Eval (M := V) (F r :> ![r]) ε φ :=
    Classical.choose_spec (hφ.2 V ![r] ε)
  refine ⟨F, ?_⟩
  intro e
  have he : (e 0 :> ![e 1]) = e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i
  constructor
  · intro h
    exact hφ.1 V ![e 1] ε (e 0) (F (e 1)) (he.symm ▸ h) (hF (e 1))
  · intro h
    exact he ▸ (h.symm ▸ hF (e 1))

private theorem generalUniformInitialValue (φ : Semiformula ℒₛₑₜ ξ 1)
    (hφ : ZFFormulaSingleValued.{u, v} φ ∧ ZFFormulaTotal.{u, v} φ)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ a : V, ∀ e, Semiformula.Eval (M := V) e ε φ ↔ e 0 = a := by
  obtain ⟨a, ha⟩ := hφ.2 V ![] ε
  refine ⟨a, ?_⟩
  intro e
  have he : (e 0 :> ![]) = e := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  constructor
  · intro h
    exact hφ.1 V ![] ε (e 0) a (he.symm ▸ h) ha
  · intro h
    exact he ▸ (h.symm ▸ ha)

private theorem generalUniformRawStep
    (initial : Semiformula ℒₛₑₜ ξ 1) (step limit : Semiformula ℒₛₑₜ ξ 2)
    (hInitial : ZFFormulaSingleValued.{u, v} initial ∧ ZFFormulaTotal.{u, v} initial)
    (hStep : ZFFormulaSingleValued.{u, v} step ∧ ZFFormulaTotal.{u, v} step)
    (hLimit : ZFFormulaSingleValued.{u, v} limit ∧ ZFFormulaTotal.{u, v} limit)
    (V : Type v) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (ε : ξ → V) :
    ∃ G : V → V, ∀ e,
      Semiformula.Eval (M := V) e ε (levyGeneralSuccLimitStepFormula initial step limit) ↔
        e 0 = G (e 1) := by
  obtain ⟨a, ha⟩ := generalUniformInitialValue initial hInitial V ε
  obtain ⟨F, hF⟩ := generalUniformUnaryFunction step hStep V ε
  obtain ⟨H, hH⟩ := generalUniformUnaryFunction limit hLimit V ε
  exact ⟨generalSuccLimitStep a F H,
    eval_levyGeneralSuccLimitStepFormula initial step limit a F H ε ha hF hH⟩

/-- Total single-valued component graphs give a total single-valued raw
general recursion-step graph, uniformly over all native ZF models. -/
theorem levyGeneralSuccLimitStepFormula_functional
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : ZFFormulaSingleValued.{u, v} initial ∧ ZFFormulaTotal.{u, v} initial)
    (hStep : ZFFormulaSingleValued.{u, v} step ∧ ZFFormulaTotal.{u, v} step)
    (hLimit : ZFFormulaSingleValued.{u, v} limit ∧ ZFFormulaTotal.{u, v} limit) :
    ZFFormulaSingleValued.{u, v} (levyGeneralSuccLimitStepFormula initial step limit) ∧
      ZFFormulaTotal.{u, v} (levyGeneralSuccLimitStepFormula initial step limit) := by
  constructor
  · intro V _ _ _ e ε y z hy hz
    obtain ⟨G, hG⟩ := generalUniformRawStep initial step limit hInitial hStep hLimit V ε
    exact ((hG (y :> e)).mp hy).trans ((hG (z :> e)).mp hz).symm
  · intro V _ _ _ e ε
    obtain ⟨G, hG⟩ := generalUniformRawStep initial step limit hInitial hStep hLimit V ε
    exact ⟨G (e 0), (hG (G (e 0) :> e)).mpr rfl⟩

namespace IsLevyFormula

/-- The raw step graph is uniformly Delta at the same positive level when
the three supplied graphs are uniformly total and single-valued. -/
theorem generalSuccLimitStep_delta {s : ℕ}
    {initial : Semiformula ℒₛₑₜ ξ 1} {step limit : Semiformula ℒₛₑₜ ξ 2}
    (hInitial : IsLevyFormula.{u, v} 𝚺 (s + 1) initial)
    (hStep : IsLevyFormula.{u, v} 𝚺 (s + 1) step)
    (hLimit : IsLevyFormula.{u, v} 𝚺 (s + 1) limit)
    (hInitialFunction : ZFFormulaSingleValued.{u, v} initial ∧ ZFFormulaTotal.{u, v} initial)
    (hStepFunction : ZFFormulaSingleValued.{u, v} step ∧ ZFFormulaTotal.{u, v} step)
    (hLimitFunction : ZFFormulaSingleValued.{u, v} limit ∧ ZFFormulaTotal.{u, v} limit) :
    IsLevyFormula.{u, v} 𝚺 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) ∧
      IsLevyFormula.{u, v} 𝚷 (s + 1) (levyGeneralSuccLimitStepFormula initial step limit) := by
  have hFunction := levyGeneralSuccLimitStepFormula_functional
    hInitialFunction hStepFunction hLimitFunction
  exact (hInitial.generalSuccLimitStep hStep hLimit).graph_isDelta hFunction.1 hFunction.2

end IsLevyFormula

end
end FFL.FirstOrder.SetTheory
