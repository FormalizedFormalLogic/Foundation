module

public import Foundation.FirstOrder.SetTheory.Constructible.OrderBasics
public import Foundation.FirstOrder.SetTheory.Model.Basic
public import Foundation.FirstOrder.SetTheory.Model.BoundedSet
public import Foundation.FirstOrder.SetTheory.Provability.Evaluation
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy
public import Foundation.Syntax.Predicate.Quantifier

/-!
# Lévy Hierarchy and Bounded Operations

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 1]
-/

@[expose] public section

/-! ### LevyHierarchy -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ ζ : Type*} {n m : ℕ}

/-- Strict alternating normal forms for the Levy hierarchy. Each positive
stage has exactly one unrestricted quantifier over the opposite preceding
stage. Finite blocks and closure properties are not constructors of this
predicate: they require normalization in the underlying set theory. -/
inductive IsLevyNormal {ξ : Type*} : Polarity → ℕ → {n : ℕ} → Semiformula ℒₛₑₜ ξ n → Prop
  | bounded (Γ : Polarity) {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} :
      IsMembershipBounded φ → IsLevyNormal Γ 0 φ
  | sigma {s n} {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsLevyNormal 𝚷 s φ → IsLevyNormal 𝚺 (s + 1) (∃¹ φ)
  | pi {s n} {φ : Semiformula ℒₛₑₜ ξ (n + 1)} :
      IsLevyNormal 𝚺 s φ → IsLevyNormal 𝚷 (s + 1) (∀¹ φ)

namespace IsLevyNormal

theorem zero_iff {Γ : Polarity} {φ : Semiformula ℒₛₑₜ ξ n} :
    IsLevyNormal Γ 0 φ ↔ IsMembershipBounded φ := by
  constructor
  · intro h
    cases h with
    | bounded _ h => exact h
  · exact .bounded Γ

theorem neg {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) : IsLevyNormal Γ.alt s (∼ φ) := by
  induction hφ with
  | bounded Γ hφ => exact .bounded Γ.alt hφ.neg
  | sigma _ ih => exact .pi ih
  | pi _ ih => exact .sigma ih

theorem neg_iff {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n} :
    IsLevyNormal Γ s (∼ φ) ↔ IsLevyNormal Γ.alt s φ := by
  constructor
  · intro h
    simpa using h.neg
  · intro h
    simpa using h.neg

/-- Every term rewriting preserves the strict normal form and its level. -/
theorem rew {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) (σ : Rew ℒₛₑₜ ξ n ζ m) :
    IsLevyNormal Γ s (σ ▹ φ) := by
  induction hφ generalizing m with
  | bounded Γ hφ => exact .bounded Γ (hφ.rew σ)
  | sigma _ ih => simpa using (ih σ.q).sigma
  | pi _ ih => simpa using (ih σ.q).pi

theorem subst {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) (v : Fin n → Semiterm ℒₛₑₜ ξ m) :
    IsLevyNormal Γ s (φ.subst v) := hφ.rew (Rew.subst v)

theorem bShift {Γ : Polarity} {s : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsLevyNormal Γ s φ) : IsLevyNormal Γ s (Rew.bShift ▹ φ) :=
  hφ.rew Rew.bShift

end IsLevyNormal

end
end FFL.FirstOrder.SetTheory

/-! ### MembershipBoundedCarrierElimination -/

namespace FFL.FirstOrder.SetTheory
section

/-- Erase the distinguished free carrier name. `none` in the result
marks that carrier; every ordinary term is retained over the smaller
free-name type. The pure set language has no function symbols. -/
def eraseCarrierTerm {ξ : Type*} {n : ℕ} :
    Semiterm ℒₛₑₜ (Option ξ) n → Option (Semiterm ℒₛₑₜ ξ n)
  | .bvar i => some (.bvar i)
  | .fvar none => none
  | .fvar (some i) => some (.fvar i)
  | .func f _ => Empty.elim f

/-- Literal carrier-free atomic syntax. Ordinary variables range over
members of the transitive carrier, so membership in the carrier is true
and equality with, or membership of, the carrier is false. -/
def carrierEliminationAtom {ξ : Type*} {n : ℕ}
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    Semiformula ℒₛₑₜ ξ n :=
  match r, u, v with
  | .eq, none, none => ⊤
  | .eq, none, some _ => ⊥
  | .eq, some _, none => ⊥
  | .eq, some u, some v => .rel .eq ![u, v]
  | .mem, none, none => ⊥
  | .mem, none, some _ => ⊥
  | .mem, some _, none => ⊤
  | .mem, some u, some v => .rel .mem ![u, v]

variable {V : Type*} [SetStructure V]

private def erasedCarrierValue {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) : Option (Semiterm ℒₛₑₜ ξ n) → V
  | none => A
  | some t => t.val e ε

private theorem erasedCarrierValue_term {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ (Option ξ) n) :
    erasedCarrierValue A e ε (eraseCarrierTerm t) =
      t.val e (setRelativizedAssignment A ε) := by
  cases t with
  | bvar i => rfl
  | fvar i => cases i <;> rfl
  | func f _ => exact Empty.elim f

private theorem ordinaryTerm_value_mem {ξ : Type*} {n : ℕ}
    {A : V} (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (t : Semiterm ℒₛₑₜ ξ n) :
    t.val e ε ∈ A := by
  cases t with
  | bvar i => exact he i
  | fvar i => exact hε i
  | func f _ => exact Empty.elim f

private theorem eval_carrierAtom_neg {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (r : Language.Set.Rel 2)
    (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    evalInSet A e ε (∼ carrierEliminationAtom r u v) ↔
      ¬ evalInSet A e ε (carrierEliminationAtom r u v) := by
  cases r <;> cases u <;> cases v <;>
    simp [carrierEliminationAtom, evalInSet, Semiformula.relativizeToSet,
      Semiformula.eval_nrel, Semiformula.eval_rel]

private theorem evalInSet_carrierBall {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (membershipBall t ψ) ↔
      ∀ x ∈ A, x ∈ t.val e ε → evalInSet A (x :> e) ε ψ := by
  simp only [membershipBall, evalInSet_all_iff, evalInSet_or_iff, evalInSet_nrel_iff]
  simp [Semiformula.eval_nrel, rel_mem_iff, Semiterm.val_bShift,
    ← imp_iff_not_or]

private theorem evalInSet_carrierBex {ξ : Type*} {n : ℕ}
    (A : V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    evalInSet A e ε (membershipBex t ψ) ↔
      ∃ x ∈ A, x ∈ t.val e ε ∧ evalInSet A (x :> e) ε ψ := by
  simp only [membershipBex, evalInSet_exs_iff, evalInSet_and_iff, evalInSet_rel_iff]
  simp [Semiformula.eval_rel, rel_mem_iff, Semiterm.val_bShift]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_carrierAtom_values {ξ : Type*} {n : ℕ}
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (r : Language.Set.Rel 2)
    (u v : Option (Semiterm ℒₛₑₜ ξ n)) :
    evalInSet A e ε (carrierEliminationAtom r u v) ↔
      Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r
        ![erasedCarrierValue A e ε u, erasedCarrierValue A e ε v] := by
  cases r with
  | eq =>
    cases u with
    | none =>
      cases v with
      | none => exact iff_of_true True.intro rfl
      | some v =>
        change False ↔ A = v.val e ε
        constructor
        · exact False.elim
        · intro h
          have hv := ordinaryTerm_value_mem e ε he hε v
          rw [← h] at hv
          exact mem_irrefl A hv
    | some u =>
      cases v with
      | none =>
        change False ↔ u.val e ε = A
        constructor
        · exact False.elim
        · intro h
          have hu := ordinaryTerm_value_mem e ε he hε u
          rw [h] at hu
          exact mem_irrefl A hu
      | some v => exact evalInSet_rel_iff A e ε .eq ![u, v]
  | mem =>
    cases u with
    | none =>
      cases v with
      | none => exact iff_of_false id (mem_irrefl A)
      | some v =>
        change False ↔ A ∈ v.val e ε
        constructor
        · exact False.elim
        · intro h
          exact mem_irrefl A (hA.transitive _ (ordinaryTerm_value_mem e ε he hε v) A h)
    | some u =>
      cases v with
      | none => exact iff_of_true True.intro (ordinaryTerm_value_mem e ε he hε u)
      | some v => exact evalInSet_rel_iff A e ε .mem ![u, v]

/-- Every carrier/ordinary combination is evaluated exactly by the
literal carrier-free atomic formula, including repeated variables. -/
theorem eval_carrierEliminationAtom {ξ : Type*} {n : ℕ}
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) (r : Language.Set.Rel 2)
    (v : Fin 2 → Semiterm ℒₛₑₜ (Option ξ) n) :
    evalInSet A e ε (carrierEliminationAtom r (eraseCarrierTerm (v 0)) (eraseCarrierTerm (v 1))) ↔
      Semiformula.Eval (M := V) e (setRelativizedAssignment A ε) (.rel r v) := by
  rw [eval_carrierAtom_values hA e ε he hε,
    erasedCarrierValue_term, erasedCarrierValue_term, Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg (Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r)
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

private def eraseCarrierTermAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) : Semiterm ℒₛₑₜ α n → Option (Semiterm ℒₛₑₜ ξ n)
  | .bvar i => some (.bvar i)
  | .fvar i => (σ i).map Semiterm.fvar
  | .func f _ => Empty.elim f

omit [Nonempty V] in
private theorem erasedCarrierValue_termAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) (A : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ α n) :
    erasedCarrierValue A e ε (eraseCarrierTermAlong σ t) =
      t.val e (setRelativizedAssignment A ε ∘ σ) := by
  cases t with
  | bvar i => rfl
  | fvar i => cases h : σ i <;> simp [eraseCarrierTermAlong, h, erasedCarrierValue,
      Function.comp_def, setRelativizedAssignment]
  | func f _ => exact Empty.elim f

private theorem eval_carrierEliminationAtomAlong {α ξ : Type*} {n : ℕ}
    (σ : α → Option ξ) {A : V} (hA : IsTransitive A)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A)
    (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ α n) :
    evalInSet A e ε (carrierEliminationAtom r
      (eraseCarrierTermAlong σ (v 0)) (eraseCarrierTermAlong σ (v 1))) ↔
      Semiformula.Eval (M := V) e (setRelativizedAssignment A ε ∘ σ) (.rel r v) := by
  rw [eval_carrierAtom_values hA e ε he hε,
    erasedCarrierValue_termAlong, erasedCarrierValue_termAlong, Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg (Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r)
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ Fin.elim0 k) j) i

private theorem exists_carrierEliminationAlong {α ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ α n} (hφ : IsMembershipBounded φ) :
    ∀ (σ : α → Option ξ),
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, ∀ (A : V), IsTransitive A →
      ∀ (e : Fin n → V) (ε : ξ → V), (∀ i, e i ∈ A) → (∀ i, ε i ∈ A) →
        (Semiformula.Eval (M := V) e (setRelativizedAssignment A ε ∘ σ) φ ↔
          evalInSet A e ε ψ) := by
  induction hφ with
  | verum => intro σ; exact ⟨⊤, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | falsum => intro σ; exact ⟨⊥, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | rel r v =>
    intro σ
    cases r with
    | eq => exact ⟨_, fun _ hA e ε he hε ↦
      (eval_carrierEliminationAtomAlong σ hA e ε he hε .eq v).symm⟩
    | mem => exact ⟨_, fun _ hA e ε he hε ↦
      (eval_carrierEliminationAtomAlong σ hA e ε he hε .mem v).symm⟩
  | nrel r v =>
    intro σ
    cases r with
    | eq =>
      refine ⟨∼ carrierEliminationAtom .eq (eraseCarrierTermAlong σ (v 0)) (eraseCarrierTermAlong
        σ (v 1)), ?_⟩
      intro A hA e ε he hε
      rw [eval_carrierAtom_neg]
      exact not_congr (eval_carrierEliminationAtomAlong σ hA e ε he hε .eq v).symm
    | mem =>
      refine ⟨∼ carrierEliminationAtom .mem (eraseCarrierTermAlong σ (v 0))
        (eraseCarrierTermAlong σ (v 1)), ?_⟩
      intro A hA e ε he hε
      rw [eval_carrierAtom_neg]
      exact not_congr (eval_carrierEliminationAtomAlong σ hA e ε he hε .mem v).symm
  | and _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨ψ, hψ⟩ := ih₁ σ
    obtain ⟨χ, hχ⟩ := ih₂ σ
    exact ⟨ψ ⋏ χ, fun A hA e ε he hε ↦ and_congr (hψ A hA e ε he hε) (hχ A hA e ε he hε)⟩
  | or _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨ψ, hψ⟩ := ih₁ σ
    obtain ⟨χ, hχ⟩ := ih₂ σ
    exact ⟨ψ ⋎ χ, fun A hA e ε he hε ↦ or_congr (hψ A hA e ε he hε) (hχ A hA e ε he hε)⟩
  | @ball n t φ _ ih =>
    intro σ
    obtain ⟨ψ, hψ⟩ := ih σ
    cases ht : eraseCarrierTermAlong σ t with
    | none =>
      refine ⟨∀¹ ψ, ?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBall, evalInSet_all_iff]
      have hTerm : t.val e ((setRelativizedAssignment A ε ∘ σ)) = A := by
        rw [← erasedCarrierValue_termAlong σ A e ε t, ht]
        rfl
      rw [hTerm]
      exact forall_congr' (fun x ↦ forall_congr' (fun hx ↦ hψ A hA (x :> e) ε (Fin.cases hx he) hε))
    | some u =>
      refine ⟨membershipBall u ψ, ?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBall, evalInSet_carrierBall]
      have hTerm : t.val e ((setRelativizedAssignment A ε ∘ σ)) = u.val e ε := by
        rw [← erasedCarrierValue_termAlong σ A e ε t, ht]
        rfl
      rw [hTerm]
      constructor
      · intro h x hxA hxu
        exact (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mp (h x hxu)
      · intro h x hxu
        have hxA := hA.transitive _ (ordinaryTerm_value_mem e ε he hε u) x hxu
        exact (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mpr (h x hxA hxu)
  | @bex n t φ _ ih =>
    intro σ
    obtain ⟨ψ, hψ⟩ := ih σ
    cases ht : eraseCarrierTermAlong σ t with
    | none =>
      refine ⟨∃¹ ψ, ?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBex, evalInSet_exs_iff]
      have hTerm : t.val e ((setRelativizedAssignment A ε ∘ σ)) = A := by
        rw [← erasedCarrierValue_termAlong σ A e ε t, ht]
        rfl
      rw [hTerm]
      exact exists_congr (fun x ↦ and_congr_right (fun hx ↦
        hψ A hA (x :> e) ε (Fin.cases hx he) hε))
    | some u =>
      refine ⟨membershipBex u ψ, ?_⟩
      intro A hA e ε he hε
      rw [eval_membershipBex, evalInSet_carrierBex]
      have hTerm : t.val e ((setRelativizedAssignment A ε ∘ σ)) = u.val e ε := by
        rw [← erasedCarrierValue_termAlong σ A e ε t, ht]
        rfl
      rw [hTerm]
      constructor
      · rintro ⟨x, hxu, hx⟩
        have hxA := hA.transitive _ (ordinaryTerm_value_mem e ε he hε u) x hxu
        exact ⟨x, hxA, hxu, (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mp hx⟩
      · rintro ⟨x, hxA, hxu, hx⟩
        exact ⟨x, hxu, (hψ A hA (x :> e) ε (Fin.cases hxA he) hε).mpr hx⟩

/-- Remove every occurrence of the extra free carrier name from a
bounded formula. The resulting formula has free-name type ξ, not Option ξ.
Bounds by the carrier become unrestricted quantifiers in its induced
structure; ordinary bounds remain membership-bounded. Empty carriers
are permitted and no nonemptiness premise on A is used. -/
theorem IsMembershipBounded.exists_carrierElimination {ξ : Type*} {n : ℕ}
    {φ : Semiformula ℒₛₑₜ (Option ξ) n} (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ n, ∀ (A : V), IsTransitive A →
      ∀ (e : Fin n → V) (ε : ξ → V), (∀ i, e i ∈ A) → (∀ i, ε i ∈ A) →
        (Semiformula.Eval (M := V) e (setRelativizedAssignment A ε) φ ↔ evalInSet A e ε ψ) := by
  simpa only [Function.comp_id] using exists_carrierEliminationAlong (V := V) hφ id

/-- A selected carrier-free target formula, uniform in the transitive
carrier. The only choice here selects external syntax from the proved
existence theorem; it is not an axiom of choice inside the set model. -/
noncomputable def membershipBoundedCarrierElimination {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ (Option ξ) n) (hφ : IsMembershipBounded φ) :
    Semiformula ℒₛₑₜ ξ n :=
  Classical.choose (hφ.exists_carrierElimination (V := V))

theorem eval_membershipBoundedCarrierElimination {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ (Option ξ) n) (hφ : IsMembershipBounded φ)
    {A : V} (hA : IsTransitive A) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ A) (hε : ∀ i, ε i ∈ A) :
    Semiformula.Eval (M := V) e (setRelativizedAssignment A ε) φ ↔
      evalInSet A e ε (membershipBoundedCarrierElimination (V := V) φ hφ) :=
  Classical.choose_spec (hφ.exists_carrierElimination (V := V)) A hA e ε he hε

end
end FFL.FirstOrder.SetTheory

/-! ### MembershipBoundedFunctionCertificates -/

namespace FFL.FirstOrder.SetTheory
section

/-- Prepend a finite tuple without identifying it with an internal set.
The recursive arity n+k makes elimination of one fresh parameter literal. -/
def boundedPrefixEnvironment {W : Type*} {n : ℕ} :
    (k : ℕ) → (Fin k → W) → (Fin n → W) → (Fin (n + k) → W)
  | 0, _, e => e
  | k + 1, v, e => v 0 :> boundedPrefixEnvironment k (fun i ↦ v i.succ) e

def boundedLiftTerm {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Semiterm ℒₛₑₜ ξ n → Semiterm ℒₛₑₜ ξ (n + k)
  | 0, t => t
  | k + 1, t => Rew.bShift (boundedLiftTerm k t)

def boundedPrefixTerm {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Fin k → Semiterm ℒₛₑₜ ξ (n + k)
  | 0, i => Fin.elim0 i
  | k + 1, i => Fin.cases #0 (fun j ↦ Rew.bShift (boundedPrefixTerm k j)) i

/-- Add parameters after the distinguished variable zero, not before it. -/
def boundedLiftBody {ξ : Type*} {n : ℕ} :
    (k : ℕ) → Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ (n + k + 1)
  | 0, φ => φ
  | k + 1, φ => Rew.bShift.q ▹ boundedLiftBody k φ

theorem boundedLiftBody_membershipBounded {ξ : Type*} {n : ℕ}
    (k : ℕ) {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedLiftBody k φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih => exact ih.rew Rew.bShift.q

variable {V : Type*} [SetStructure V]

theorem eval_boundedLiftTerm {ξ : Type*} {n : ℕ} (k : ℕ)
    (v : Fin k → V) (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ ξ n) :
    (boundedLiftTerm k t).val (boundedPrefixEnvironment k v e) ε = t.val e ε := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa only [boundedLiftTerm, boundedPrefixEnvironment, Semiterm.val_bShift] using
      ih (fun i ↦ v i.succ)

theorem eval_boundedPrefixTerm {ξ : Type*} {n : ℕ} (k : ℕ)
    (v : Fin k → V) (e : Fin n → V) (ε : ξ → V) (i : Fin k) :
    (boundedPrefixTerm (ξ := ξ) (n := n) k i).val (boundedPrefixEnvironment k v e) ε = v i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rfl
    · simpa only [boundedPrefixTerm, Fin.cases_succ, boundedPrefixEnvironment,
        Semiterm.val_bShift] using ih (fun i ↦ v i.succ) j

theorem eval_boundedLiftBody {ξ : Type*} {n : ℕ} (k : ℕ)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) (z : V) (v : Fin k → V)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) (z :> boundedPrefixEnvironment k v e) ε (boundedLiftBody k φ) ↔
      Semiformula.Eval (M := V) (z :> e) ε φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Semiformula.Eval (M := V) (z :> v 0 :> boundedPrefixEnvironment k (fun i ↦ v i.succ) e) ε
      (Rew.bShift.q ▹ boundedLiftBody k φ) ↔ _
    rw [Semiformula.eval_rew_q]
    simpa only [Function.comp_def, Rew.bShift_bvar, Rew.bShift_fvar,
      Semiterm.val_bvar, Semiterm.val_fvar, Matrix.cons_val_succ] using ih (fun i ↦ v i.succ)

/-- A genuine bounded operation-elimination certificate. The data is an
actual syntax transformer for arbitrary bounded bodies and arbitrary free
parameters. A merely bounded graph of F does not supply this certificate.
In particular no unbounded existential intermediate values are inserted. -/
structure MembershipBoundedFunctionCertificate (ξ : Type*) {k : ℕ}
    (F : (Fin k → V) → V) where
  transform : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
    Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n
  bounded : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      IsMembershipBounded (transform t φ)
  eval : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
    ∀ (e : Fin n → V) (ε : ξ → V),
      Semiformula.Eval (M := V) e ε (transform t φ) ↔
        Semiformula.Eval (M := V) (F (fun i ↦ (t i).val e ε) :> e) ε φ

def MembershipBoundedFunctionCertificate.projection (ξ : Type*) {k : ℕ} (i : Fin k) :
    MembershipBoundedFunctionCertificate (V := V) ξ (fun v : Fin k → V ↦ v i) where
  transform t φ := φ.subst (t i :> Semiterm.bvar)
  bounded t φ hφ := hφ.subst (t i :> Semiterm.bvar)
  eval t φ _hφ e ε := by
    rw [Semiformula.eval_substs]
    have hv : Semiterm.val e ε ∘ (t i :> Semiterm.bvar) = ((t i).val e ε :> e) := by
      funext j
      exact Fin.cases rfl (fun _ ↦ rfl) j
    rw [hv]

/-- Eliminate a finite family of operation values by syntax transformers,
one fresh parameter at a time. No graph-existence quantifier is introduced. -/
def boundedEliminateFunctionValues {ξ : Type*} {l n : ℕ} :
    {k : ℕ} → (G : Fin k → (Fin l → V) → V) →
    (∀ i, MembershipBoundedFunctionCertificate ξ (G i)) →
    (Fin l → Semiterm ℒₛₑₜ ξ n) → Semiformula ℒₛₑₜ ξ (n + k) → Semiformula ℒₛₑₜ ξ n
  | 0, _G, _C, _t, φ => φ
  | k + 1, G, C, t, φ =>
    boundedEliminateFunctionValues (fun i ↦ G i.succ) (fun i ↦ C i.succ) t
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)

theorem boundedEliminateFunctionValues_membershipBounded {ξ : Type*} {l n k : ℕ}
    (G : Fin k → (Fin l → V) → V)
    (C : ∀ i, MembershipBoundedFunctionCertificate ξ (G i))
    (t : Fin l → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + k))
    (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (boundedEliminateFunctionValues G C t φ) := by
  induction k with
  | zero => exact hφ
  | succ k ih =>
    exact ih (fun i ↦ G i.succ) (fun i ↦ C i.succ)
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)
      ((C 0).bounded _ φ hφ)

theorem eval_boundedEliminateFunctionValues {ξ : Type*} {l n k : ℕ}
    (G : Fin k → (Fin l → V) → V)
    (C : ∀ i, MembershipBoundedFunctionCertificate ξ (G i))
    (t : Fin l → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + k))
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedEliminateFunctionValues G C t φ) ↔
      Semiformula.Eval (M := V)
        (boundedPrefixEnvironment k (fun i ↦ G i (fun j ↦ (t j).val e ε)) e) ε φ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Semiformula.Eval (M := V) e ε
      (boundedEliminateFunctionValues (fun i ↦ G i.succ) (fun i ↦ C i.succ) t
        ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)) ↔ _
    rw [ih (fun i ↦ G i.succ) (fun i ↦ C i.succ)
      ((C 0).transform (fun j ↦ boundedLiftTerm k (t j)) φ)
      ((C 0).bounded _ φ hφ)]
    rw [(C 0).eval (n := n + k) (fun j ↦ boundedLiftTerm k (t j)) φ hφ
      (boundedPrefixEnvironment k (fun i ↦ G i.succ (fun j ↦ (t j).val e ε)) e) ε]
    have hv : (fun j ↦ (boundedLiftTerm k (t j)).val (boundedPrefixEnvironment k (fun i ↦
      G i.succ (fun j ↦ (t j).val e ε)) e) ε) =
        (fun j ↦ (t j).val e ε) := by
      funext j
      exact eval_boundedLiftTerm k _ e ε (t j)
    rw [hv]
    rfl

/-- Arbitrary finite simultaneous composition preserves genuine bounded
operation elimination. Intermediate values are substituted away, never
bound by unbounded existential graph calls. -/
def MembershipBoundedFunctionCertificate.comp {ξ : Type*} {k l : ℕ}
    {F : (Fin k → V) → V} {G : Fin k → (Fin l → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F)
    (D : ∀ i, MembershipBoundedFunctionCertificate ξ (G i)) :
    MembershipBoundedFunctionCertificate ξ (fun v ↦ F (fun i ↦ G i v)) where
  transform t φ := boundedEliminateFunctionValues G D t
    (C.transform (boundedPrefixTerm k) (boundedLiftBody k φ))
  bounded t φ hφ := boundedEliminateFunctionValues_membershipBounded G D t _
    (C.bounded _ _ (boundedLiftBody_membershipBounded k hφ))
  eval t φ hφ e ε := by
    rw [eval_boundedEliminateFunctionValues G D t _
      (C.bounded _ _ (boundedLiftBody_membershipBounded k hφ))]
    rw [C.eval _ _ (boundedLiftBody_membershipBounded k hφ)]
    have hv : (fun i ↦ (boundedPrefixTerm (ξ := ξ) (n :=
      _) k i).val (boundedPrefixEnvironment k (fun i ↦ G i (fun j ↦ (t j).val e ε)) e) ε) =
        (fun i ↦ G i (fun j ↦ (t j).val e ε)) := by
      funext i
      exact eval_boundedPrefixTerm k _ e ε i
    rw [hv]
    exact eval_boundedLiftBody k φ _ _ e ε

def MembershipBoundedFunctionCertificate.congr {ξ : Type*} {k : ℕ}
    {F G : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (h : ∀ v, F v = G v) : MembershipBoundedFunctionCertificate ξ G where
  transform := C.transform
  bounded := C.bounded
  eval t φ hφ e ε := by
    simpa only [h] using C.eval t φ hφ e ε

def MembershipBoundedFunctionCertificate.graph {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Eq.eq ![Rew.bShift z, #0])

theorem MembershipBoundedFunctionCertificate.graph_membershipBounded {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (C.graph z t) := C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_graph {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (C.graph z t) ↔
      z.val e ε = F (fun i ↦ (t i).val e ε) := by
  rw [graph, C.eval t _ (.rel _ _)]
  change (Rew.bShift z).val
    (F (fun i ↦ (t i).val e ε) :> e) ε = F (fun i ↦ (t i).val e ε) ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.memRight {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Set.Rel.mem ![Rew.bShift z, #0])

theorem MembershipBoundedFunctionCertificate.memRight_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (C.memRight z t) :=
  C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_memRight {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (C.memRight z t) ↔
      z.val e ε ∈ F (fun i ↦ (t i).val e ε) := by
  rw [memRight, C.eval t _ (.rel _ _)]
  change (Rew.bShift z).val
    (F (fun i ↦ (t i).val e ε) :> e) ε ∈ F (fun i ↦ (t i).val e ε) ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.memLeft {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (.rel Language.Set.Rel.mem ![#0, Rew.bShift z])

theorem MembershipBoundedFunctionCertificate.memLeft_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) : IsMembershipBounded (C.memLeft z t) :=
  C.bounded t _ (.rel _ _)

theorem MembershipBoundedFunctionCertificate.eval_memLeft {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (C.memLeft z t) ↔
      F (fun i ↦ (t i).val e ε) ∈ z.val e ε := by
  rw [memLeft, C.eval t _ (.rel _ _)]
  change F (fun i ↦ (t i).val e ε) ∈ (Rew.bShift z).val
    (F (fun i ↦ (t i).val e ε) :> e) ε ↔ _
  rw [Semiterm.val_bShift]

def MembershipBoundedFunctionCertificate.ball {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (membershipBall #0 (boundedLiftBody 1 φ))

theorem MembershipBoundedFunctionCertificate.ball_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (C.ball t φ) :=
  C.bounded t _ (.ball #0 (boundedLiftBody_membershipBounded 1 hφ))

theorem MembershipBoundedFunctionCertificate.eval_ball {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (C.ball t φ) ↔
      ∀ z ∈ F (fun i ↦ (t i).val e ε), Semiformula.Eval (M := V) (z :> e) ε φ := by
  rw [ball, C.eval t _ (.ball #0 (boundedLiftBody_membershipBounded 1 hφ)), eval_membershipBall]
  change (∀ z ∈ F (fun i ↦ (t i).val e ε),
    Semiformula.Eval (M := V) (z :> F (fun i ↦ (t i).val e ε) :> e) ε
      (boundedLiftBody 1 φ)) ↔ _
  apply forall_congr'
  intro z
  apply imp_congr_right
  intro _hz
  exact eval_boundedLiftBody 1 φ z ![F (fun i ↦ (t i).val e ε)] e ε

def MembershipBoundedFunctionCertificate.bex {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := C.transform t (membershipBex #0 (boundedLiftBody 1 φ))

theorem MembershipBoundedFunctionCertificate.bex_membershipBounded
    {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}
    (C : MembershipBoundedFunctionCertificate ξ F) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    {φ : Semiformula ℒₛₑₜ ξ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (C.bex t φ) :=
  C.bounded t _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ))

theorem MembershipBoundedFunctionCertificate.eval_bex {ξ : Type*} {k n : ℕ}
    {F : (Fin k → V) → V} (C : MembershipBoundedFunctionCertificate ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (C.bex t φ) ↔
      ∃ z ∈ F (fun i ↦ (t i).val e ε), Semiformula.Eval (M := V) (z :> e) ε φ := by
  rw [bex, C.eval t _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ)), eval_membershipBex]
  change (∃ z ∈ F (fun i ↦ (t i).val e ε),
    Semiformula.Eval (M := V) (z :> F (fun i ↦ (t i).val e ε) :> e) ε
      (boundedLiftBody 1 φ)) ↔ _
  apply exists_congr
  intro z
  apply and_congr_right
  intro _hz
  exact eval_boundedLiftBody 1 φ z ![F (fun i ↦ (t i).val e ε)] e ε

end
end FFL.FirstOrder.SetTheory

/-! ### MembershipBoundedParameterCapture -/

namespace FFL.FirstOrder.SetTheory
section

/-- Finite parameter capture preserves the literal bounded fragment.
The positive bound arity supplies an unused fallback term when erasing
free names which do not occur; no extra quantifiers are inserted. -/
theorem IsMembershipBounded.captureParameters {n : ℕ}
    {φ : Semiproposition ℒₛₑₜ (n + 1)} (hφ : IsMembershipBounded φ) :
    IsMembershipBounded (Semiformula.captureParameters φ) := by
  let ψ := Rew.fixitr (n + 1) φ.fvSup ▹ φ
  have hψ : IsMembershipBounded ψ := hφ.rew (Rew.fixitr (n + 1) φ.fvSup)
  have hFree : ψ.freeVariables = ∅ := Semiformula.captureParameters_no_free φ
  have hPos : 0 < n + 1 + φ.fvSup := by omega
  let σ : Rew ℒₛₑₜ ℕ (n + 1 + φ.fvSup) Empty (n + 1 + φ.fvSup) :=
    Rew.bind Semiterm.bvar (fun _ ↦ #⟨0, hPos⟩)
  have hComp : σ.comp Rew.emb = Rew.id := by
    apply Rew.ext
    · intro i
      simp [σ, Rew.comp_app]
    · intro i
      exact Empty.elim i
  have hErase : σ ▹ ψ = ψ.toEmpty hFree := by
    conv_lhs => rw [← Semiformula.emb_toEmpty ψ hFree]
    rw [← TransitiveRewriting.comp_app, hComp]
    simp
  have hBounded := hψ.rew σ
  rw [hErase] at hBounded
  exact hBounded.rew (Rew.map (Fin.cast (Nat.add_comm (n + 1) φ.fvSup)) Empty.elim)

end
end FFL.FirstOrder.SetTheory

/-! ### MembershipBoundedSetRelativization -/

namespace FFL.FirstOrder.Semiformula
section

/-- Relativizing every quantifier to the distinguished carrier parameter
produces literal membership-bounded syntax. The original formula need
not be bounded, and no set-theoretic axioms are required. -/
theorem relativizeToSet_membershipBounded {ξ : Type*} {n : ℕ}
    (φ : Semiformula ℒₛₑₜ ξ n) :
    SetTheory.IsMembershipBounded φ.relativizeToSet := by
  induction φ with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r _
  | nrel r v => exact .nrel r _
  | and φ ψ ihφ ihψ => exact .and ihφ ihψ
  | or φ ψ ihφ ihψ => exact .or ihφ ihψ
  | all φ ih =>
    change SetTheory.IsMembershipBounded (SetTheory.membershipBall (&none) φ.relativizeToSet)
    exact .ball (&none) ih
  | exs φ ih =>
    change SetTheory.IsMembershipBounded (SetTheory.membershipBex (&none) φ.relativizeToSet)
    exact .bex (&none) ih

end
end FFL.FirstOrder.Semiformula

/-! ### LevyDefinability -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] {ξ : Type*} {k l : ℕ}

/-- The external Levy hierarchy up to equivalence in a fixed structure V,
with finitely many parameters from V allowed in its defining formula.
The witness is an actual strict alternating normal form. This is not an
internal truth predicate or a classification of arbitrary native codes. -/
def LevyDefinable (Γ : Polarity) (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  ∃ φ : Semiformula ℒₛₑₜ V k,
    IsLevyNormal Γ s φ ∧ ∀ v, P v ↔ Semiformula.Eval (M := V) v id φ

abbrev IsSigmaDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  LevyDefinable 𝚺 s P

abbrev IsPiDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  LevyDefinable 𝚷 s P

abbrev IsDeltaDefinable (s : ℕ) (P : (Fin k → V) → Prop) : Prop :=
  IsSigmaDefinable s P ∧ IsPiDefinable s P

namespace LevyDefinable

theorem of_iff {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (h : ∀ v, P v ↔ Q v) : LevyDefinable Γ s Q := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  exact ⟨φ, hφ, fun v ↦ (h v).symm.trans (hPφ v)⟩

theorem reindex {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (σ : Fin k → Fin l) :
    LevyDefinable Γ s (fun v : Fin l → V ↦ P (fun i ↦ v (σ i))) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨Rew.map σ id ▹ φ, hφ.rew (Rew.map σ id), ?_⟩
  intro v
  rw [Semiformula.eval_map, Function.comp_id]
  exact hPφ (fun i ↦ v (σ i))

/-- Substitution of actual set-language terms, including parameter terms,
preserves the class without adding unrestricted quantifiers. -/
theorem term_substitution {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (t : Fin k → Semiterm ℒₛₑₜ V l) :
    LevyDefinable Γ s
      (fun v : Fin l → V ↦ P (fun i ↦ (t i).val v id)) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨φ.subst t, hφ.subst t, ?_⟩
  intro v
  simpa only [Semiformula.eval_substs, Function.comp_def] using hPφ (fun i ↦ (t i).val v id)

theorem not {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : LevyDefinable Γ.alt s (fun v ↦ ¬ P v) := by
  obtain ⟨φ, hφ, hPφ⟩ := hP
  refine ⟨∼ φ, hφ.neg, ?_⟩
  intro v
  simpa using not_congr (hPφ v)

theorem zero_iff {Γ Δ : Polarity} {P : (Fin k → V) → Prop} :
    LevyDefinable Γ 0 P ↔ LevyDefinable Δ 0 P := by
  constructor <;> rintro ⟨φ, hφ, hPφ⟩
  · exact ⟨φ, .bounded Δ (IsLevyNormal.zero_iff.mp hφ), hPφ⟩
  · exact ⟨φ, .bounded Γ (IsLevyNormal.zero_iff.mp hφ), hPφ⟩

/-- A literal bounded formula with any fixed assignment of its free names
defines a level-zero predicate; free names are replaced by V-parameters. -/
theorem of_bounded {Γ : Polarity} {φ : Semiformula ℒₛₑₜ ξ k}
    (hφ : IsMembershipBounded φ) (ε : ξ → V) :
    LevyDefinable Γ 0 (fun v ↦ Semiformula.Eval (M := V) v ε φ) := by
  refine ⟨Rew.rewriteMap ε ▹ φ, .bounded Γ (hφ.rew (Rew.rewriteMap ε)), ?_⟩
  intro v
  simp only [Semiformula.eval_rewriteMap, id_eq]

theorem to_definable {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : Language.Definable ℒₛₑₜ P := by
  obtain ⟨φ, _, hPφ⟩ := hP
  exact ⟨φ, fun v ↦ (hPφ v).symm⟩

theorem «exists» {s : ℕ} {R : (Fin (k + 1) → V) → Prop}
    (hR : IsPiDefinable s R) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x, R (x :> v)) := by
  obtain ⟨φ, hφ, hRφ⟩ := hR
  refine ⟨∃¹ φ, hφ.sigma, ?_⟩
  intro v
  simpa only [Semiformula.eval_ex] using exists_congr (fun x ↦ hRφ (x :> v))

theorem «forall» {s : ℕ} {R : (Fin (k + 1) → V) → Prop}
    (hR : IsSigmaDefinable s R) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x, R (x :> v)) := by
  obtain ⟨φ, hφ, hRφ⟩ := hR
  refine ⟨∀¹ φ, hφ.pi, ?_⟩
  intro v
  simpa only [Semiformula.eval_all] using forall_congr' (fun x ↦ hRφ (x :> v))

/-- Every positive Sigma definition has one genuine existential witness
over a Pi definition at the previous level. -/
theorem sigma_succ_iff {s : ℕ} {P : (Fin k → V) → Prop} :
    IsSigmaDefinable (s + 1) P ↔
      ∃ R : (Fin (k + 1) → V) → Prop, IsPiDefinable s R ∧
        ∀ v, P v ↔ ∃ x, R (x :> v) := by
  constructor
  · rintro ⟨_, hφ, hPφ⟩
    cases hφ with
    | sigma hφ =>
      refine ⟨fun w ↦ Semiformula.Eval (M := V) w id _, ⟨_, hφ, fun _ ↦ Iff.rfl⟩, ?_⟩
      intro v
      simpa only [Semiformula.eval_ex] using hPφ v
  · rintro ⟨R, hR, hPR⟩
    exact hR.exists.of_iff (fun v ↦ (hPR v).symm)

/-- The dual decomposition for positive Pi definitions. -/
theorem pi_succ_iff {s : ℕ} {P : (Fin k → V) → Prop} :
    IsPiDefinable (s + 1) P ↔
      ∃ R : (Fin (k + 1) → V) → Prop, IsSigmaDefinable s R ∧
        ∀ v, P v ↔ ∀ x, R (x :> v) := by
  constructor
  · rintro ⟨_, hφ, hPφ⟩
    cases hφ with
    | pi hφ =>
      refine ⟨fun w ↦ Semiformula.Eval (M := V) w id _, ⟨_, hφ, fun _ ↦ Iff.rfl⟩, ?_⟩
      intro v
      simpa only [Semiformula.eval_all] using hPφ v
  · rintro ⟨R, hR, hPR⟩
    exact hR.forall.of_iff (fun v ↦ (hPR v).symm)

end LevyDefinable

end
end FFL.FirstOrder.SetTheory

/-! ### MembershipBoundedOperationPresentation -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V]

/-- Bounded membership and bounded element enumeration are the primitive
data needed to eliminate an operation from arbitrary bounded formulas.
This is stronger than merely supplying a bounded graph. -/
structure MembershipBoundedOperationPresentation (ξ : Type*) {k : ℕ}
    (F : (Fin k → V) → V) where
  mem : {n : ℕ} → Semiterm ℒₛₑₜ ξ n →
    (Fin k → Semiterm ℒₛₑₜ ξ n) → Semiformula ℒₛₑₜ ξ n
  mem_bounded : ∀ {n : ℕ} (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n), IsMembershipBounded (mem z t)
  eval_mem : ∀ {n : ℕ} (z : Semiterm ℒₛₑₜ ξ n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (e : Fin n → V) (ε : ξ → V),
    Semiformula.Eval (M := V) e ε (mem z t) ↔
      z.val e ε ∈ F (fun i ↦ (t i).val e ε)
  bex : {n : ℕ} → (Fin k → Semiterm ℒₛₑₜ ξ n) →
    Semiformula ℒₛₑₜ ξ (n + 1) → Semiformula ℒₛₑₜ ξ n
  bex_bounded : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
      IsMembershipBounded (bex t φ)
  eval_bex : ∀ {n : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)), IsMembershipBounded φ →
    ∀ (e : Fin n → V) (ε : ξ → V),
      Semiformula.Eval (M := V) e ε (bex t φ) ↔
        ∃ z ∈ F (fun i ↦ (t i).val e ε), Semiformula.Eval (M := V) (z :> e) ε φ

namespace MembershipBoundedOperationPresentation
variable {ξ : Type*} {k n : ℕ} {F : (Fin k → V) → V}

def ball (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1)) :
    Semiformula ℒₛₑₜ ξ n := ∼ P.bex t (∼ φ)

theorem ball_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (P.ball t φ) :=
  (P.bex_bounded t (∼ φ) hφ.neg).neg

theorem eval_ball (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (hφ : IsMembershipBounded φ) (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (P.ball t φ) ↔
      ∀ z ∈ F (fun i ↦ (t i).val e ε), Semiformula.Eval (M := V) (z :> e) ε φ := by
  classical
  simp [ball, P.eval_bex t (∼ φ) hφ.neg]

def graph (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (P.mem #0 (fun i ↦ Rew.bShift (t i))) ⋏
    ∼ P.bex t (.nrel Language.Set.Rel.mem ![#0, Rew.bShift z])

theorem graph_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (P.graph z t) :=
  .and (.ball z (P.mem_bounded #0 _)) (P.bex_bounded t _ (.nrel _ _)).neg

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem eval_graph (P : MembershipBoundedOperationPresentation ξ F)
    (z : Semiterm ℒₛₑₜ ξ n) (t : Fin k → Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (P.graph z t) ↔
      z.val e ε = F (fun i ↦ (t i).val e ε) := by
  classical
  have hNrel (x : V) : Semiformula.Eval (M := V) (x :> e) ε
      (.nrel Language.Set.Rel.mem ![#0, Rew.bShift z]) ↔ x ∉ z.val e ε := by
    simp [Semiformula.eval_nrel, rel_mem_iff]
  have hEval : Semiformula.Eval (M := V) e ε (P.graph z t) ↔
      (∀ x ∈ z.val e ε, x ∈ F (fun i ↦ (t i).val e ε)) ∧
      ¬ ∃ x ∈ F (fun i ↦ (t i).val e ε), x ∉ z.val e ε := by
    simp only [graph, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.neg_eq, eval_membershipBall,
      P.eval_bex t _ (.nrel _ _), P.eval_mem, hNrel,
      Semiterm.val_bvar, Semiterm.val_bShift, Matrix.cons_val_zero]
  rw [hEval, mem_ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩ x
    exact ⟨h₁ x, fun hx ↦ by_contra (fun hnx ↦ h₂ ⟨x, hx, hnx⟩)⟩
  · intro h
    exact ⟨fun x hx ↦ (h x).mp hx, fun ⟨x, hx, hnx⟩ ↦ hnx ((h x).mpr hx)⟩

end MembershipBoundedOperationPresentation

private def partialSetTerm {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) :
    Semiterm ℒₛₑₜ α n → Option (Semiterm ℒₛₑₜ ξ m)
  | .bvar i => b i
  | .fvar i => f i
  | .func r _ => Empty.elim r

private def partialSetValue {ξ : Type*} {m : ℕ} (a : V)
    (e : Fin m → V) (ε : ξ → V) : Option (Semiterm ℒₛₑₜ ξ m) → V
  | none => a
  | some t => t.val e ε

private theorem eval_partialSetTerm {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (a : V)
    (e : Fin m → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ α n) :
    partialSetValue a e ε (partialSetTerm b f t) =
      t.val (fun i ↦ partialSetValue a e ε (b i))
        (fun i ↦ partialSetValue a e ε (f i)) := by
  cases t with
  | bvar i => rfl
  | fvar i => rfl
  | func r _ => exact Empty.elim r

private theorem partialSetValue_shift {ξ : Type*} {m : ℕ} (a x : V)
    (e : Fin m → V) (ε : ξ → V) (q : Option (Semiterm ℒₛₑₜ ξ m)) :
    partialSetValue a (x :> e) ε (q.map Rew.bShift) = partialSetValue a e ε q := by
  cases q with
  | none => rfl
  | some t => exact Semiterm.val_bShift x t

private def partialSetEnvironment {ι ξ : Type*} {m : ℕ} (a : V)
    (b : ι → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) : ι → V :=
  fun i ↦ partialSetValue a e ε (b i)

private theorem eval_partialSetTerm_environment {α ξ : Type*} {n m : ℕ}
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (a : V)
    (e : Fin m → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜ α n) :
    partialSetValue a e ε (partialSetTerm b f t) =
      t.val (partialSetEnvironment a b e ε) (partialSetEnvironment a f e ε) :=
  eval_partialSetTerm b f a e ε t

private theorem partialSetEnvironment_shift {ι ξ : Type*} {m : ℕ} (a x : V)
    (b : ι → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    partialSetEnvironment a (fun i ↦ (b i).map Rew.bShift) (x :> e) ε =
      partialSetEnvironment a b e ε := by
  funext i
  exact partialSetValue_shift a x e ε (b i)

private theorem partialSetEnvironment_cons {ξ : Type*} {n m : ℕ} (a x : V)
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    partialSetEnvironment a (some #0 :> fun i ↦ (b i).map Rew.bShift) (x :> e) ε =
      x :> partialSetEnvironment a b e ε := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp only [partialSetEnvironment, Matrix.cons_val_zero, partialSetValue, Semiterm.val_bvar]
  · exact partialSetValue_shift a x e ε (b j)

namespace MembershipBoundedOperationPresentation
variable {ξ : Type*} {k m : ℕ} {F : (Fin k → V) → V}

private def partialAtom (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) : Semiformula ℒₛₑₜ ξ m :=
  match r, u, v with
  | .eq, none, none => ⊤
  | .eq, some u, some v => .rel .eq ![u, v]
  | .eq, some u, none => P.graph u t
  | .eq, none, some v => P.graph v t
  | .mem, none, none => ⊥
  | .mem, some u, some v => .rel .mem ![u, v]
  | .mem, some u, none => P.mem u t
  | .mem, none, some v => membershipBex v (P.graph #0 (fun i ↦ Rew.bShift (t i)))

private theorem partialAtom_bounded (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) : IsMembershipBounded (P.partialAtom r u v t) := by
  cases r <;> cases u <;> cases v
  · exact .verum
  · exact P.graph_bounded _ _
  · exact P.graph_bounded _ _
  · exact .rel _ _
  · exact .falsum
  · exact .bex _ (P.graph_bounded _ _)
  · exact P.mem_bounded _ _
  · exact .rel _ _

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem eval_partialAtom (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (u v : Option (Semiterm ℒₛₑₜ ξ m))
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (P.partialAtom r u v t) ↔
      Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r
        ![partialSetValue (F (fun i ↦ (t i).val e ε)) e ε u,
          partialSetValue (F (fun i ↦ (t i).val e ε)) e ε v] := by
  cases r <;> cases u <;> cases v
  · simp [partialAtom, partialSetValue, rel_eq_iff]
  · rw [partialAtom, P.eval_graph]
    exact eq_comm
  · exact P.eval_graph _ _ e ε
  · rfl
  · change False ↔ F (fun i ↦ (t i).val e ε) ∈ F (fun i ↦ (t i).val e ε)
    exact ⟨False.elim, fun h ↦ (ne_of_mem h) rfl⟩
  · simp only [partialAtom, eval_membershipBex, P.eval_graph,
      Semiterm.val_bvar, Semiterm.val_bShift, Matrix.cons_val_zero]
    change (∃ z ∈ _, z = F (fun i ↦ (t i).val e ε)) ↔ _
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro h
      exact ⟨_, h, rfl⟩
  · exact P.eval_mem _ _ e ε
  · rfl

private theorem eval_partialRel {α : Type*} {n : ℕ}
    (P : MembershipBoundedOperationPresentation ξ F)
    (r : Language.Set.Rel 2) (v : Fin 2 → Semiterm ℒₛₑₜ α n)
    (t : Fin k → Semiterm ℒₛₑₜ ξ m)
    (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
    (f : α → Option (Semiterm ℒₛₑₜ ξ m)) (e : Fin m → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε
      (P.partialAtom r (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t) ↔
    Semiformula.Eval (M := V) (partialSetEnvironment (F (fun i ↦ (t i).val e ε)) b e ε)
      (partialSetEnvironment (F (fun i ↦ (t i).val e ε)) f e ε) (.rel r v) := by
  rw [P.eval_partialAtom, Semiformula.eval_rel]
  apply iff_of_eq
  apply congrArg (Tarski.Structure.rel (L := ℒₛₑₜ) (M := V) r)
  funext i
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) j) i
  · exact eval_partialSetTerm b f _ e ε (v 0)
  · exact eval_partialSetTerm b f _ e ε (v 1)

/-- A partial rewriting may substitute the operation value for any
number of source variables, while substituting ordinary terms for the
others. Binder steps shift only the ordinary terms, never bind an
unbounded intermediate operation value. -/
private theorem exists_partial_elimination {α : Type*} {n : ℕ}
    (P : MembershipBoundedOperationPresentation ξ F)
    {φ : Semiformula ℒₛₑₜ α n} (hφ : IsMembershipBounded φ) :
    ∀ {m : ℕ} (t : Fin k → Semiterm ℒₛₑₜ ξ m)
      (b : Fin n → Option (Semiterm ℒₛₑₜ ξ m))
      (f : α → Option (Semiterm ℒₛₑₜ ξ m)),
    ∃ ψ : Semiformula ℒₛₑₜ ξ m, IsMembershipBounded ψ ∧
      ∀ (e : Fin m → V) (ε : ξ → V), Semiformula.Eval (M := V) e ε ψ ↔
        Semiformula.Eval (M := V) (partialSetEnvironment (F (fun i ↦ (t i).val e ε)) b e ε)
          (partialSetEnvironment (F (fun i ↦ (t i).val e ε)) f e ε) φ := by
  induction hφ with
  | verum =>
    intro m t b f
    exact ⟨⊤, .verum, fun _ _ ↦ Iff.rfl⟩
  | falsum =>
    intro m t b f
    exact ⟨⊥, .falsum, fun _ _ ↦ Iff.rfl⟩
  | rel r v =>
    intro m t b f
    cases r with
    | eq =>
      exact ⟨_, P.partialAtom_bounded .eq _ _ t, P.eval_partialRel .eq v t b f⟩
    | mem =>
      exact ⟨_, P.partialAtom_bounded .mem _ _ t, P.eval_partialRel .mem v t b f⟩
  | nrel r v =>
    intro m t b f
    cases r with
    | eq =>
      refine ⟨∼ P.partialAtom .eq (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t,
        (P.partialAtom_bounded .eq _ _ t).neg, ?_⟩
      intro e ε
      simpa using not_congr (P.eval_partialRel .eq v t b f e ε)
    | mem =>
      refine ⟨∼ P.partialAtom .mem (partialSetTerm b f (v 0)) (partialSetTerm b f (v 1)) t,
        (P.partialAtom_bounded .mem _ _ t).neg, ?_⟩
      intro e ε
      simpa using not_congr (P.eval_partialRel .mem v t b f e ε)
  | and _ _ ih₁ ih₂ =>
    intro m t b f
    obtain ⟨ψ, hψ, heψ⟩ := ih₁ t b f
    obtain ⟨χ, hχ, heχ⟩ := ih₂ t b f
    exact ⟨ψ ⋏ χ, .and hψ hχ, fun e ε ↦ and_congr (heψ e ε) (heχ e ε)⟩
  | or _ _ ih₁ ih₂ =>
    intro m t b f
    obtain ⟨ψ, hψ, heψ⟩ := ih₁ t b f
    obtain ⟨χ, hχ, heχ⟩ := ih₂ t b f
    exact ⟨ψ ⋎ χ, .or hψ hχ, fun e ε ↦ or_congr (heψ e ε) (heχ e ε)⟩
  | ball u _ ih =>
    intro m t b f
    obtain ⟨ψ, hψ, heψ⟩ := ih (fun i ↦ Rew.bShift (t i))
      (some #0 :> fun i ↦ (b i).map Rew.bShift) (fun i ↦ (f i).map Rew.bShift)
    have heBody (e : Fin m → V) (ε : ξ → V) (x : V) := heψ (x :> e) ε
    simp only [Semiterm.val_bShift, partialSetEnvironment_cons,
      partialSetEnvironment_shift] at heBody
    cases hU : partialSetTerm b f u with
    | none =>
      refine ⟨P.ball t ψ, P.ball_bounded t ψ hψ, ?_⟩
      intro e ε
      rw [P.eval_ball t ψ hψ, eval_membershipBall,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).val e ε)) e ε u, hU]
      change (∀ x ∈ _, _) ↔ (∀ x ∈ _, _)
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ heBody e ε x))
    | some v =>
      refine ⟨membershipBall v ψ, .ball v hψ, ?_⟩
      intro e ε
      rw [eval_membershipBall, eval_membershipBall,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).val e ε)) e ε u, hU]
      exact forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ heBody e ε x))
  | bex u _ ih =>
    intro m t b f
    obtain ⟨ψ, hψ, heψ⟩ := ih (fun i ↦ Rew.bShift (t i))
      (some #0 :> fun i ↦ (b i).map Rew.bShift) (fun i ↦ (f i).map Rew.bShift)
    have heBody (e : Fin m → V) (ε : ξ → V) (x : V) := heψ (x :> e) ε
    simp only [Semiterm.val_bShift, partialSetEnvironment_cons,
      partialSetEnvironment_shift] at heBody
    cases hU : partialSetTerm b f u with
    | none =>
      refine ⟨P.bex t ψ, P.bex_bounded t ψ hψ, ?_⟩
      intro e ε
      rw [P.eval_bex t ψ hψ, eval_membershipBex,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).val e ε)) e ε u, hU]
      change (∃ x ∈ _, _) ↔ (∃ x ∈ _, _)
      exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ heBody e ε x))
    | some v =>
      refine ⟨membershipBex v ψ, .bex v hψ, ?_⟩
      intro e ε
      rw [eval_membershipBex, eval_membershipBex,
        ← eval_partialSetTerm_environment b f (F (fun i ↦ (t i).val e ε)) e ε u, hU]
      exact exists_congr (fun x ↦ and_congr_right (fun _ ↦ heBody e ε x))

theorem exists_transform (P : MembershipBoundedOperationPresentation ξ F)
    (t : Fin k → Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜ ξ (m + 1))
    (hφ : IsMembershipBounded φ) :
    ∃ ψ : Semiformula ℒₛₑₜ ξ m, IsMembershipBounded ψ ∧
      ∀ (e : Fin m → V) (ε : ξ → V), Semiformula.Eval (M := V) e ε ψ ↔
        Semiformula.Eval (M := V) (F (fun i ↦ (t i).val e ε) :> e) ε φ := by
  obtain ⟨ψ, hψ, hEval⟩ := P.exists_partial_elimination hφ t
    (none :> fun i ↦ some (.bvar i)) (fun i ↦ some (.fvar i))
  refine ⟨ψ, hψ, ?_⟩
  intro e ε
  have hb : partialSetEnvironment (F (fun i ↦ (t i).val e ε))
      (none :> fun i ↦ some (Semiterm.bvar i)) e ε =
      F (fun i ↦ (t i).val e ε) :> e := by
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hf : partialSetEnvironment (F (fun i ↦ (t i).val e ε))
      (fun i ↦ some (Semiterm.fvar i)) e ε = ε := rfl
  simpa only [hb, hf] using hEval e ε

/-- Bounded membership plus bounded enumeration yields a full syntax
eliminator for the operation, including nested quantification over its
value and occurrences on either side of membership or equality. -/
noncomputable def certificate (P : MembershipBoundedOperationPresentation ξ F) :
    MembershipBoundedFunctionCertificate ξ F where
  transform t φ := by
    classical
    exact if hφ : IsMembershipBounded φ then
      Classical.choose (exists_transform P t φ hφ) else ⊤
  bounded t φ hφ := by
    classical
    simpa only [dite_eq_left hφ] using
      (Classical.choose_spec (exists_transform P t φ hφ)).1
  eval t φ hφ e ε := by
    classical
    simpa only [dite_eq_left hφ] using
      (Classical.choose_spec (exists_transform P t φ hφ)).2 e ε

end MembershipBoundedOperationPresentation
end
end FFL.FirstOrder.SetTheory

/-! ### LevyCollectionNormalization -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {k : ℕ}

/-- Collection packages all existential witnesses over a bounded domain
into one set. This equivalence does not require a choice function. -/
theorem collection_exists_iff (R : V → V → Prop)
    (hR : ℒₛₑₜ-relation[V] R) (A : V) :
    (∀ x ∈ A, ∃ y : V, R x y) ↔
      ∃ B : V, ∀ x ∈ A, ∃ y ∈ B, R x y := by
  constructor
  · exact collection_of_total R hR
  · rintro ⟨B, hB⟩ x hx
    obtain ⟨y, _, hy⟩ := hB x hx
    exact ⟨y, hy⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem definable_witness_relation {R : (Fin (k + 2) → V) → Prop}
    (hR : Language.Definable ℒₛₑₜ R) (v : Fin k → V) :
    ℒₛₑₜ-relation[V] (fun x y ↦ R (y :> x :> v)) := by
  let f : Fin (k + 2) → (Fin 2 → V) → V :=
    Fin.cases (fun w ↦ w 1) (Fin.cases (fun w ↦ w 0) (fun i _ ↦ v i))
  have hf : ∀ i, Language.DefinableFunction ℒₛₑₜ (f i) := by
    intro i
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun l ↦ ?_) j) i
    · exact Language.DefinableFunction.projection 1
    · exact Language.DefinableFunction.projection 0
    · exact Language.DefinableFunction.const (v l)
  apply (hR.substitution hf).of_iff
  intro w
  apply iff_of_eq
  change R (w 1 :> w 0 :> v) = R (fun j ↦ f j w)
  apply congrArg R
  funext i
  exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i

/-- The Collection step in Levy normalization. Assuming bounded closure
at the preceding Pi level, bounded universal quantification preserves a
positive Sigma level. All input arities and all witnesses are arbitrary;
no choice of one witness for each member of the bounded domain is made. -/
theorem levySigmaSuccessor_ball {s : ℕ}
    (hBall : ∀ {l : ℕ} {P : (Fin (l + 1) → V) → Prop},
      IsPiDefinable s P → ∀ i : Fin l,
        IsPiDefinable s (fun v : Fin l → V ↦ ∀ x ∈ v i, P (x :> v)))
    (hBex : ∀ {l : ℕ} {P : (Fin (l + 1) → V) → Prop},
      IsPiDefinable s P → ∀ i : Fin l,
        IsPiDefinable s (fun v : Fin l → V ↦ ∃ x ∈ v i, P (x :> v)))
    {P : (Fin (k + 1) → V) → Prop} (hP : IsSigmaDefinable (s + 1) P)
    (i : Fin k) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x ∈ v i, P (x :> v)) := by
  obtain ⟨R, hR, hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  let S : (Fin (k + 3) → V) → Prop :=
    fun w ↦ R (w 0 :> w 1 :> fun j ↦ w j.succ.succ.succ)
  have hS : IsPiDefinable s S := by
    apply (hR.reindex (Fin.cases 0 (Fin.cases 1 (fun j ↦ j.succ.succ.succ)))).of_iff
    intro w
    apply iff_of_eq
    congr 1
    funext j
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) j
  have hMatrix := hBall (hBex hS (1 : Fin (k + 2))) i.succ
  have hNormal : IsSigmaDefinable (s + 1)
      (fun v : Fin k → V ↦ ∃ B : V, ∀ x ∈ v i,
        ∃ y ∈ B, R (y :> x :> v)) := by
    exact hMatrix.exists
  apply hNormal.of_iff
  intro v
  rw [← collection_exists_iff (fun x y ↦ R (y :> x :> v))
    (definable_witness_relation hR.to_definable v) (v i)]
  constructor
  · intro h x hx
    exact (hPR (x :> v)).mpr (h x hx)
  · intro h x hx
    exact (hPR (x :> v)).mp (h x hx)

end
end FFL.FirstOrder.SetTheory

/-! ### LevyDefinabilityLifting -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] {k : ℕ}
namespace LevyDefinable

/-- A dummy quantifier raises a definition into the opposite next level. -/
theorem raise {Γ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) : LevyDefinable Γ.alt (s + 1) P := by
  have h := hP.reindex (Fin.succ : Fin k → Fin (k + 1))
  cases Γ
  · exact h.forall.of_iff (fun v ↦ by simp)
  · exact h.exists.of_iff (fun v ↦ by simp)

/-- Every bounded definition belongs to either class at every level. -/
theorem of_zero {Γ Δ : Polarity} {s : ℕ} {P : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ 0 P) : LevyDefinable Δ s P := by
  induction s generalizing Δ with
  | zero => exact zero_iff.mp hP
  | succ s ih =>
    have h := (ih (Δ := Δ.alt)).raise
    simpa using h

theorem verum (Γ : Polarity) (s k : ℕ) :
    LevyDefinable Γ s (fun _ : Fin k → V ↦ True) := by
  have h : LevyDefinable Γ 0 (fun _ : Fin k → V ↦ True) :=
    ⟨⊤, .bounded Γ .verum, fun _ ↦ by simp⟩
  exact h.of_zero

theorem falsum (Γ : Polarity) (s k : ℕ) :
    LevyDefinable Γ s (fun _ : Fin k → V ↦ False) := by
  have h : LevyDefinable Γ 0 (fun _ : Fin k → V ↦ False) :=
    ⟨⊥, .bounded Γ .falsum, fun _ ↦ by simp⟩
  exact h.of_zero

theorem equal (Γ : Polarity) (s : ℕ) (i j : Fin k) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ v i = v j) := by
  have h : LevyDefinable Γ 0 (fun v : Fin k → V ↦ v i = v j) :=
    ⟨.rel Language.Set.Rel.eq ![#i, #j], .bounded Γ (.rel _ _), fun _ ↦
      by simp [Semiformula.eval_rel, rel_eq_iff]⟩
  exact h.of_zero

theorem mem (Γ : Polarity) (s : ℕ) (i j : Fin k) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ v i ∈ v j) := by
  have h : LevyDefinable Γ 0 (fun v : Fin k → V ↦ v i ∈ v j) :=
    ⟨.rel Language.Set.Rel.mem ![#i, #j], .bounded Γ (.rel _ _), fun _ ↦
      by simp [Semiformula.eval_rel, rel_mem_iff]⟩
  exact h.of_zero

end LevyDefinable
end
end FFL.FirstOrder.SetTheory

/-! ### GodelBasicOperationPresentations -/

namespace FFL.FirstOrder.SetTheory
section

def boundedInstantiateBody {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n)
    (φ : Semiformula ℒₛₑₜ ξ (n + 1)) : Semiformula ℒₛₑₜ ξ n :=
  φ.subst (t :> Semiterm.bvar)

theorem boundedInstantiateBody_membershipBounded {ξ : Type*} {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) {φ : Semiformula ℒₛₑₜ ξ (n + 1)}
    (hφ : IsMembershipBounded φ) : IsMembershipBounded (boundedInstantiateBody t φ) :=
  hφ.subst _

variable {V : Type*} [SetStructure V]

theorem eval_boundedInstantiateBody {ξ : Type*} {n : ℕ}
    (t : Semiterm ℒₛₑₜ ξ n) (φ : Semiformula ℒₛₑₜ ξ (n + 1))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedInstantiateBody t φ) ↔
      Semiformula.Eval (M := V) (t.val e ε :> e) ε φ := by
  rw [boundedInstantiateBody, Semiformula.eval_substs]
  have hv : Semiterm.val e ε ∘ (t :> Semiterm.bvar) = (t.val e ε :> e) := by
    funext j
    exact Fin.cases rfl (fun _ ↦ rfl) j
  rw [hv]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pairing enumerates its two actual elements, without a graph witness. -/
noncomputable def godelDoubletonPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ doubleton (v 0) (v 1)) where
  mem z t := (.rel Language.Eq.eq ![z, t 0]) ⋎ (.rel Language.Eq.eq ![z, t 1])
  mem_bounded _ _ := .or (.rel _ _) (.rel _ _)
  eval_mem z t e ε := by
    change (z.val e ε = (t 0).val e ε ∨ z.val e ε = (t 1).val e ε) ↔ _
    exact mem_doubleton_iff.symm
  bex t φ := boundedInstantiateBody (t 0) φ ⋎ boundedInstantiateBody (t 1) φ
  bex_bounded t φ hφ := .or (boundedInstantiateBody_membershipBounded _ hφ)
    (boundedInstantiateBody_membershipBounded _ hφ)
  eval_bex t φ _hφ e ε := by
    change (Semiformula.Eval (M := V) e ε (boundedInstantiateBody (t 0) φ) ∨
      Semiformula.Eval (M := V) e ε (boundedInstantiateBody (t 1) φ)) ↔ _
    rw [eval_boundedInstantiateBody, eval_boundedInstantiateBody]
    constructor
    · intro h
      exact h.elim
        (fun h ↦ ⟨_, mem_doubleton_iff.mpr (.inl rfl), h⟩)
        (fun h ↦ ⟨_, mem_doubleton_iff.mpr (.inr rfl), h⟩)
    · rintro ⟨z, hz, h⟩
      rcases mem_doubleton_iff.mp hz with he | he
      · subst z; exact .inl h
      · subst z; exact .inr h

noncomputable def godelDiffPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 \ v 1) where
  mem z t := (.rel Language.Set.Rel.mem ![z, t 0]) ⋏ (.nrel Language.Set.Rel.mem ![z, t 1])
  mem_bounded _ _ := .and (.rel _ _) (.nrel _ _)
  eval_mem z t e ε := by
    change (z.val e ε ∈ (t 0).val e ε ∧ z.val e ε ∉ (t 1).val e ε) ↔ _
    exact mem_sdiff_iff.symm
  bex t φ := membershipBex (t 0) (φ ⋏ (.nrel Language.Set.Rel.mem ![#0, Rew.bShift (t 1)]))
  bex_bounded t φ hφ := .bex _ (.and hφ (.nrel _ _))
  eval_bex t φ _hφ e ε := by
    have hAtom (z : V) : Semiformula.Eval (M := V) (z :> e) ε
        (.nrel Language.Set.Rel.mem ![#0, Rew.bShift (t 1)]) ↔ z ∉ (t 1).val e ε := by
      simp [Semiformula.eval_nrel, rel_mem_iff]
    simp only [eval_membershipBex, LogicalConnective.HomClass.map_and, hAtom, mem_sdiff_iff]
    change (∃ z, z ∈ (t 0).val e ε ∧
      (Semiformula.Eval (M := V) (z :> e) ε φ ∧ z ∉ (t 1).val e ε)) ↔ _
    exact ⟨fun ⟨z, hz, hφ, hNot⟩ ↦ ⟨z, ⟨hz, hNot⟩, hφ⟩,
      fun ⟨z, ⟨hz, hNot⟩, hφ⟩ ↦ ⟨z, hz, hφ, hNot⟩⟩

noncomputable def godelInterPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 2 → V ↦ v 0 ∩ v 1) where
  mem z t := (.rel Language.Set.Rel.mem ![z, t 0]) ⋏ (.rel Language.Set.Rel.mem ![z, t 1])
  mem_bounded _ _ := .and (.rel _ _) (.rel _ _)
  eval_mem z t e ε := by
    change (z.val e ε ∈ (t 0).val e ε ∧ z.val e ε ∈ (t 1).val e ε) ↔ _
    exact mem_inter_iff.symm
  bex t φ := membershipBex (t 0) (φ ⋏ (.rel Language.Set.Rel.mem ![#0, Rew.bShift (t 1)]))
  bex_bounded t φ hφ := .bex _ (.and hφ (.rel _ _))
  eval_bex t φ _hφ e ε := by
    have hAtom (z : V) : Semiformula.Eval (M := V) (z :> e) ε
        (.rel Language.Set.Rel.mem ![#0, Rew.bShift (t 1)]) ↔ z ∈ (t 1).val e ε := by
      simp [Semiformula.eval_rel, rel_mem_iff]
    simp only [eval_membershipBex, LogicalConnective.HomClass.map_and, hAtom, mem_inter_iff]
    change (∃ z, z ∈ (t 0).val e ε ∧
      (Semiformula.Eval (M := V) (z :> e) ε φ ∧ z ∈ (t 1).val e ε)) ↔ _
    exact ⟨fun ⟨z, hz, hφ, hIn⟩ ↦ ⟨z, ⟨hz, hIn⟩, hφ⟩,
      fun ⟨z, ⟨hz, hIn⟩, hφ⟩ ↦ ⟨z, hz, hφ, hIn⟩⟩

noncomputable def godelSUnionPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ ⋃ˢ (v 0)) where
  mem z t := boundedSUnionMem z (t 0)
  mem_bounded z t := boundedSUnionMem_membershipBounded z (t 0)
  eval_mem z t e ε := eval_boundedSUnionMem_iff z (t 0) e ε
  bex t φ := membershipBex (t 0) (membershipBex #0 (boundedLiftBody 1 φ))
  bex_bounded t φ hφ := .bex _ (.bex #0 (boundedLiftBody_membershipBounded 1 hφ))
  eval_bex t φ _hφ e ε := by
    have hBody (v z : V) :
        Semiformula.Eval (M := V) (z :> v :> e) ε (boundedLiftBody 1 φ) ↔
          Semiformula.Eval (M := V) (z :> e) ε φ :=
      eval_boundedLiftBody 1 φ z ![v] e ε
    simp only [eval_membershipBex, Semiterm.val_bvar, Matrix.cons_val_zero, hBody]
    change (∃ v ∈ (t 0).val e ε, ∃ z ∈ v, Semiformula.Eval (M := V) (z :> e) ε φ) ↔ _
    exact ⟨fun ⟨v, hv, z, hz, hφ⟩ ↦ ⟨z, mem_sUnion_iff.mpr ⟨v, hv, hz⟩, hφ⟩,
      fun ⟨z, hz, hφ⟩ ↦ by obtain ⟨v, hv, hzv⟩ := mem_sUnion_iff.mp hz; exact ⟨v, hv, z, hzv, hφ⟩⟩

/-- A domain element is enumerated through an actual row and one of
its members. The bounded membership test discards malformed rows. -/
noncomputable def godelDomainPresentation (ξ : Type*) :
    MembershipBoundedOperationPresentation (V := V) ξ
      (fun v : Fin 1 → V ↦ domain (v 0)) where
  mem z t := boundedDomainMemGraph z (t 0)
  mem_bounded z t := boundedDomainMemGraph_membershipBounded z (t 0)
  eval_mem z t e ε := eval_boundedDomainMemGraph_iff z (t 0) e ε
  bex t φ := membershipBex (t 0) (membershipBex #0 (membershipBex #0
    (boundedDomainMemGraph #0 (boundedLiftTerm 3 (t 0)) ⋏ boundedLiftBody 2 φ)))
  bex_bounded t φ hφ := .bex _ (.bex #0 (.bex #0
    (.and (boundedDomainMemGraph_membershipBounded _ _) (boundedLiftBody_membershipBounded 2 hφ))))
  eval_bex t φ _hφ e ε := by
    have hMem (p u x : V) : Semiformula.Eval (M := V) (x :> u :> p :> e) ε
        (boundedDomainMemGraph #0 (boundedLiftTerm 3 (t 0))) ↔
          x ∈ domain ((t 0).val e ε) := by
      rw [eval_boundedDomainMemGraph_iff]
      have hLift : (boundedLiftTerm 3 (t 0)).val (x :> u :> p :> e) ε =
          (t 0).val e ε := eval_boundedLiftTerm 3 ![x, u, p] e ε (t 0)
      rw [hLift]
      rfl
    have hBody (p u x : V) :
        Semiformula.Eval (M := V) (x :> u :> p :> e) ε (boundedLiftBody 2 φ) ↔
          Semiformula.Eval (M := V) (x :> e) ε φ := eval_boundedLiftBody 2 φ x ![u, p] e ε
    simp only [eval_membershipBex, LogicalConnective.HomClass.map_and,
      Semiterm.val_bvar, Matrix.cons_val_zero, hMem, hBody]
    change (∃ p ∈ (t 0).val e ε, ∃ u ∈ p, ∃ x ∈ u,
      x ∈ domain ((t 0).val e ε) ∧ Semiformula.Eval (M := V) (x :> e) ε φ) ↔ _
    constructor
    · rintro ⟨_p, _hp, _u, _hu, x, _hx, hDom, hφ⟩
      exact ⟨x, hDom, hφ⟩
    · rintro ⟨x, hDom, hφ⟩
      obtain ⟨y, hxy⟩ := mem_domain_iff.mp hDom
      refine ⟨⟨x, y⟩ₖ, hxy, doubleton x y, ?_, x, by simp, hDom, hφ⟩
      simp [kpair, ← pair_eq_doubleton]

end
end FFL.FirstOrder.SetTheory

/-! ### BoundedPairEnumeration -/

namespace FFL.FirstOrder.SetTheory
section

def pairComponentBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ (n + 4) :=
  ψ.subst (Fin.cases #2 (Fin.cases #0 (fun i ↦ #(i.succ.succ.succ.succ))))

/-- Enumerate both components of an actual Kuratowski pair. Every
witness is bounded by a member of the input; the bounded graph check
rejects arbitrary inputs which are not pairs. The body sees (x, y, old). -/
def boundedPairComponents {ξ : Type*} {n : ℕ} (p : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex p (membershipBex #0 (membershipBex (boundedLiftTerm 2 p)
    (membershipBex #0 (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0 ⋏ pairComponentBody ψ))))

theorem boundedPairComponents_membershipBounded {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) {ψ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hψ : IsMembershipBounded ψ) : IsMembershipBounded (boundedPairComponents p ψ) :=
  .bex p (.bex #0 (.bex _ (.bex #0
    (.and (boundedKPairGraph_membershipBounded _ _ _) (hψ.subst _)))))

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] in
private theorem eval_pairComponentBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V)
    (u x v y : V) :
    Semiformula.Eval (M := V) (y :> v :> x :> u :> e) ε (pairComponentBody ψ) ↔
      Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
  rw [pairComponentBody, Semiformula.eval_substs]
  have hValues : Semiterm.val (y :> v :> x :> u :> e) ε ∘
      (Fin.cases #2 (Fin.cases #0 (fun j ↦ #(j.succ.succ.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 4)) =
      (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [hValues]

theorem eval_boundedPairComponents {ξ : Type*} {n : ℕ}
    (p : Semiterm ℒₛₑₜ ξ n) (ψ : Semiformula ℒₛₑₜ ξ (n + 2))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedPairComponents p ψ) ↔
      ∃ x y : V, p.val e ε = ⟨x, y⟩ₖ ∧ Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
  have hLift2 (u x : V) :
      (boundedLiftTerm 2 p).val (x :> u :> e) ε = p.val e ε :=
    eval_boundedLiftTerm 2 ![x, u] e ε p
  have hGraph (u x v y : V) : Semiformula.Eval (M := V) (y :> v :> x :> u :> e) ε
      (boundedKPairGraph (boundedLiftTerm 4 p) #2 #0) ↔ p.val e ε = ⟨x, y⟩ₖ := by
    rw [eval_boundedKPairGraph_iff]
    have h : (boundedLiftTerm 4 p).val (y :> v :> x :> u :> e) ε = p.val e ε :=
      eval_boundedLiftTerm 4 ![y, v, x, u] e ε p
    rw [h]
    rfl
  have hBody := eval_pairComponentBody ψ e ε
  simp only [boundedPairComponents, eval_membershipBex, LogicalConnective.HomClass.map_and,
    Semiterm.val_bvar, Matrix.cons_val_zero, hLift2, hGraph, hBody]
  constructor
  · rintro ⟨u, _hu, x, _hx, v, _hv, y, _hy, hPair, hψ⟩
    exact ⟨x, y, hPair, hψ⟩
  · rintro ⟨x, y, hPair, hψ⟩
    have hMember : doubleton x y ∈ p.val e ε := by
      rw [hPair]
      simp [kpair, ← pair_eq_doubleton]
    exact ⟨doubleton x y, hMember, x, by simp, doubleton x y, hMember, y, by simp, hPair, hψ⟩

def pairRowBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ (n + 3) :=
  ψ.subst (Fin.cases #0 (Fin.cases #1 (fun i ↦ #(i.succ.succ.succ))))

/-- Bounded enumeration of the actual pair rows of an arbitrary raw
relation. The original body remains opaque and receives just (x, y, old). -/
def boundedPairRows {ξ : Type*} {n : ℕ} (R : Semiterm ℒₛₑₜ ξ n)
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) : Semiformula ℒₛₑₜ ξ n :=
  membershipBex R (boundedPairComponents #0 (pairRowBody ψ))

theorem boundedPairRows_membershipBounded {ξ : Type*} {n : ℕ}
    (R : Semiterm ℒₛₑₜ ξ n) {ψ : Semiformula ℒₛₑₜ ξ (n + 2)}
    (hψ : IsMembershipBounded ψ) : IsMembershipBounded (boundedPairRows R ψ) :=
  .bex R (boundedPairComponents_membershipBounded #0 (hψ.subst _))

omit [Nonempty V] in
private theorem eval_pairRowBody {ξ : Type*} {n : ℕ}
    (ψ : Semiformula ℒₛₑₜ ξ (n + 2)) (e : Fin n → V) (ε : ξ → V)
    (p x y : V) :
    Semiformula.Eval (M := V) (x :> y :> p :> e) ε (pairRowBody ψ) ↔
      Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
  rw [pairRowBody, Semiformula.eval_substs]
  have hValues : Semiterm.val (x :> y :> p :> e) ε ∘
      (Fin.cases #0 (Fin.cases #1 (fun j ↦ #(j.succ.succ.succ))) :
        Fin (n + 2) → Semiterm ℒₛₑₜ ξ (n + 3)) =
      (x :> y :> e) := by
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [hValues]

theorem eval_boundedPairRows {ξ : Type*} {n : ℕ}
    (R : Semiterm ℒₛₑₜ ξ n) (ψ : Semiformula ℒₛₑₜ ξ (n + 2))
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedPairRows R ψ) ↔
      ∃ x y : V, ⟨x, y⟩ₖ ∈ R.val e ε ∧ Semiformula.Eval (M := V) (x :> y :> e) ε ψ := by
  have hBody := eval_pairRowBody ψ e ε
  simp only [boundedPairRows, eval_membershipBex, eval_boundedPairComponents,
    Semiterm.val_bvar, Matrix.cons_val_zero, hBody]
  constructor
  · rintro ⟨p, hp, x, y, rfl, hψ⟩
    exact ⟨x, y, hp, hψ⟩
  · rintro ⟨x, y, hxy, hψ⟩
    exact ⟨⟨x, y⟩ₖ, hxy, x, y, rfl, hψ⟩

end
end FFL.FirstOrder.SetTheory

/-! ### BoundedSetRestriction -/

namespace FFL.FirstOrder.SetTheory
section
variable {ξ : Type*} {n : ℕ}

def boundedRestrictionRow (p R A : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  .rel Language.Set.Rel.mem ![p, R] ⋏
    boundedPairComponents p (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 A])

private theorem boundedRestrictionRow_bounded (p R A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRestrictionRow p R A) :=
  .and (.rel _ _) (boundedPairComponents_membershipBounded p (.rel _ _))

/-- A literal bounded graph of restriction on arbitrary raw relations.
The row test explicitly excludes malformed rows, just as restrict does. -/
def boundedRestrictionGraph (z R A : Semiterm ℒₛₑₜ ξ n) :
    Semiformula ℒₛₑₜ ξ n :=
  membershipBall z (boundedRestrictionRow #0 (Rew.bShift R) (Rew.bShift A)) ⋏
    membershipBall R
      (boundedRestrictionRow #0 (Rew.bShift R) (Rew.bShift A) 🡒
        .rel Language.Set.Rel.mem ![#0, Rew.bShift z])

theorem boundedRestrictionGraph_membershipBounded (z R A : Semiterm ℒₛₑₜ ξ n) :
    IsMembershipBounded (boundedRestrictionGraph z R A) :=
  .and (.ball z (boundedRestrictionRow_bounded _ _ _))
    (.ball R ((boundedRestrictionRow_bounded _ _ _).imp (.rel _ _)))

def boundedRestriction : Semisentence ℒₛₑₜ 3 := boundedRestrictionGraph #0 #1 #2

theorem boundedRestriction_membershipBounded : IsMembershipBounded boundedRestriction :=
  boundedRestrictionGraph_membershipBounded _ _ _

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem boundedRestrictionRow_eval (p R A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedRestrictionRow p R A) ↔
      p.val e ε ∈ (R.val e ε) ↾ (A.val e ε) := by
  have hMem : Semiformula.Eval (M := V) e ε (.rel Language.Set.Rel.mem ![p, R]) ↔
      p.val e ε ∈ R.val e ε := by
    simp [Semiformula.eval_rel, rel_mem_iff]
  have hBody (x y : V) :
      Semiformula.Eval (M := V) (x :> y :> e) ε
        (.rel Language.Set.Rel.mem ![#0, boundedLiftTerm 2 A]) ↔
          x ∈ A.val e ε := by
    rw [Semiformula.eval_rel]
    change x ∈ (boundedLiftTerm 2 A).val (x :> y :> e) ε ↔ _
    have hLift : (boundedLiftTerm 2 A).val (x :> y :> e) ε = A.val e ε :=
      eval_boundedLiftTerm 2 ![x, y] e ε A
    rw [hLift]
  simp only [boundedRestrictionRow, LogicalConnective.HomClass.map_and, hMem,
    eval_boundedPairComponents, hBody]
  rw [mem_restrict_iff]
  constructor
  · rintro ⟨hp, x, y, he, hx⟩
    exact ⟨hp, x, hx, y, he⟩
  · rintro ⟨hp, x, hx, y, he⟩
    exact ⟨hp, x, y, he, hx⟩

theorem eval_boundedRestrictionGraph_iff (z R A : Semiterm ℒₛₑₜ ξ n)
    (e : Fin n → V) (ε : ξ → V) :
    Semiformula.Eval (M := V) e ε (boundedRestrictionGraph z R A) ↔
      z.val e ε = (R.val e ε) ↾ (A.val e ε) := by
  have hEval : Semiformula.Eval (M := V) e ε (boundedRestrictionGraph z R A) ↔
      (∀ p ∈ z.val e ε, p ∈ (R.val e ε) ↾ (A.val e ε)) ∧
        ∀ p ∈ R.val e ε,
          p ∈ (R.val e ε) ↾ (A.val e ε) → p ∈ z.val e ε := by
    simp only [boundedRestrictionGraph, LogicalConnective.HomClass.map_and,
      eval_membershipBall, LogicalConnective.HomClass.map_imply, boundedRestrictionRow_eval,
      Semiterm.val_bShift, Semiterm.val_bvar, Matrix.cons_val_zero]
    simp [Semiformula.eval_rel, rel_mem_iff]
  rw [hEval]
  constructor
  · rintro ⟨hLeft, hRight⟩
    apply mem_ext_iff.mpr
    intro p
    exact ⟨hLeft p, fun hp ↦ hRight p (restrict_subset _ _ p hp) hp⟩
  · intro h
    rw [h]
    exact ⟨fun _ hp ↦ hp, fun _ _ hp ↦ hp⟩

@[simp] theorem eval_boundedRestriction_iff (e : Fin 3 → V) :
    V ⊧/e boundedRestriction ↔ e 0 = (e 1) ↾ (e 2) :=
  eval_boundedRestrictionGraph_iff #0 #1 #2 e Empty.elim

end
end FFL.FirstOrder.SetTheory

/-! ### LevyClosure -/

namespace FFL.FirstOrder.SetTheory
section
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {k : ℕ}

/-- Closure at one level is a proved property, not a constructor of the
strict alternating hierarchy. -/
structure LevyClosureAt (Γ : Polarity) (s : ℕ) : Prop where
  conj : ∀ {k} {P Q : (Fin k → V) → Prop}, LevyDefinable Γ s P →
    LevyDefinable Γ s Q → LevyDefinable Γ s (fun v ↦ P v ∧ Q v)
  disj : ∀ {k} {P Q : (Fin k → V) → Prop}, LevyDefinable Γ s P →
    LevyDefinable Γ s Q → LevyDefinable Γ s (fun v ↦ P v ∨ Q v)
  ball : ∀ {k} {P : (Fin (k + 1) → V) → Prop}, LevyDefinable Γ s P →
    ∀ i : Fin k, LevyDefinable Γ s (fun v ↦ ∀ x ∈ v i, P (x :> v))
  bex : ∀ {k} {P : (Fin (k + 1) → V) → Prop}, LevyDefinable Γ s P →
    ∀ i : Fin k, LevyDefinable Γ s (fun v ↦ ∃ x ∈ v i, P (x :> v))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem LevyClosureAt.dual {Γ : Polarity} {s : ℕ}
    (C : LevyClosureAt (V := V) Γ s) : LevyClosureAt (V := V) Γ.alt s := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k P Q hP hQ
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    have hQN : LevyDefinable Γ s (fun v ↦ ¬ Q v) := by simpa using hQ.not
    exact (C.disj hPN hQN).not.of_iff (fun v ↦ by simp)
  · intro k P Q hP hQ
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    have hQN : LevyDefinable Γ s (fun v ↦ ¬ Q v) := by simpa using hQ.not
    exact (C.conj hPN hQN).not.of_iff (fun v ↦ by
      constructor
      · intro h
        by_cases hp : P v
        · exact Or.inl hp
        · exact Or.inr (by by_contra hq; exact h ⟨hp, hq⟩)
      · rintro (hp | hq) ⟨hnp, hnq⟩
        · exact hnp hp
        · exact hnq hq)
  · intro k P hP i
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    exact (C.bex hPN i).not.of_iff (fun v ↦ by simp)
  · intro k P hP i
    have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
    exact (C.ball hPN i).not.of_iff (fun v ↦ by simp)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem levyClosure_zero (Γ : Polarity) : LevyClosureAt (V := V) Γ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro k P Q ⟨φ, hφ, hP⟩ ⟨ψ, hψ, hQ⟩
    have hφ := IsLevyNormal.zero_iff.mp hφ
    have hψ := IsLevyNormal.zero_iff.mp hψ
    exact ⟨φ ⋏ ψ, .bounded Γ (hφ.and hψ), fun v ↦
      by simp only [LogicalConnective.HomClass.map_and];exact and_congr (hP v) (hQ v)⟩
  · rintro k P Q ⟨φ, hφ, hP⟩ ⟨ψ, hψ, hQ⟩
    have hφ := IsLevyNormal.zero_iff.mp hφ
    have hψ := IsLevyNormal.zero_iff.mp hψ
    exact ⟨φ ⋎ ψ, .bounded Γ (hφ.or hψ), fun v ↦
      by simp only [LogicalConnective.HomClass.map_or];exact or_congr (hP v) (hQ v)⟩
  · rintro k P ⟨φ, hφ, hP⟩ i
    refine ⟨membershipBall #i φ, .bounded Γ (.ball #i (IsLevyNormal.zero_iff.mp hφ)), ?_⟩
    intro v
    simpa only [eval_membershipBall, Semiterm.val_bvar] using
      forall_congr' (fun x ↦ imp_congr_right (fun _ ↦ hP (x :> v)))
  · rintro k P ⟨φ, hφ, hP⟩ i
    refine ⟨membershipBex #i φ, .bounded Γ (.bex #i (IsLevyNormal.zero_iff.mp hφ)), ?_⟩
    intro v
    simpa only [eval_membershipBex, Semiterm.val_bvar] using
      exists_congr (fun x ↦ and_congr_right (fun _ ↦ hP (x :> v)))

/-- Bounded decoding of a Kuratowski witness. This is where two
unrestricted existential witnesses can be represented by one. -/
theorem LevyClosureAt.pairComponents {Γ : Polarity} {s : ℕ}
    (C : LevyClosureAt (V := V) Γ s) {Q : (Fin (k + 2) → V) → Prop}
    (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v : Fin (k + 1) → V ↦
      ∃ x y, v 0 = ⟨x, y⟩ₖ ∧ Q (x :> y :> fun i ↦ v i.succ)) := by
  have hBody : LevyDefinable Γ s (fun w : Fin (k + 5) → V ↦
      Q (w 2 :> w 0 :> fun i ↦ w i.succ.succ.succ.succ.succ)) := by
    apply (hQ.reindex (Fin.cases 2 (Fin.cases 0 (fun i ↦ i.succ.succ.succ.succ.succ)))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg Q
    funext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have hGraph : LevyDefinable Γ s (fun w : Fin (k + 5) → V ↦ w 4 = ⟨w 2, w 0⟩ₖ) := by
    apply ((LevyDefinable.of_bounded (Γ := Γ)
      (boundedKPairGraph_membershipBounded (#4 : Semiterm ℒₛₑₜ V (k + 5)) #2 #0) id).of_zero
        (Δ := Γ) (s := s)).of_iff
    intro w
    rw [eval_boundedKPairGraph_iff]
    rfl
  have h := C.bex (C.bex (C.bex (C.bex (C.conj hGraph hBody) (0 : Fin (k + 4)))
      (2 : Fin (k + 3))) (0 : Fin (k + 2))) (0 : Fin (k + 1))
  apply h.of_iff
  intro w
  change (∃ u ∈ w 0, ∃ x ∈ u, ∃ v ∈ w 0, ∃ y ∈ v,
      w 0 = ⟨x, y⟩ₖ ∧ Q (x :> y :> fun i ↦ w i.succ)) ↔ _
  constructor
  · rintro ⟨u, _hu, x, _hx, v, _hv, y, _hy, hPair, hQ⟩
    exact ⟨x, y, hPair, hQ⟩
  · rintro ⟨x, y, hPair, hQ⟩
    have hMember : doubleton x y ∈ w 0 := by
      rw [hPair]
      simp [kpair, ← pair_eq_doubleton]
    exact ⟨doubleton x y, hMember, x, by simp, doubleton x y, hMember, y, by simp, hPair, hQ⟩

theorem LevyClosureAt.pairExists {s : ℕ}
    (C : LevyClosureAt (V := V) 𝚷 s) {Q : (Fin (k + 2) → V) → Prop}
    (hQ : IsPiDefinable s Q) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x y, Q (x :> y :> v)) := by
  apply (C.pairComponents hQ).exists.of_iff
  intro v
  constructor
  · rintro ⟨p, x, y, _hPair, hQ⟩
    exact ⟨x, y, hQ⟩
  · rintro ⟨x, y, hQ⟩
    exact ⟨⟨x, y⟩ₖ, x, y, rfl, hQ⟩

private theorem sigmaSucc_conj {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P Q : (Fin k → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) (hQ : IsSigmaDefinable (s + 1) Q) :
    IsSigmaDefinable (s + 1) (fun v ↦ P v ∧ Q v) := by
  obtain ⟨R, hR, hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  obtain ⟨S, hS, hQS⟩ := LevyDefinable.sigma_succ_iff.mp hQ
  have hR' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ R (w 0 :> fun i ↦ w i.succ.succ)) := by
    apply (hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg R
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  have hS' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ S (w 1 :> fun i ↦ w i.succ.succ)) := by
    apply (hS.reindex (Fin.cases 1 (fun i ↦ i.succ.succ))).of_iff
    intro w
    apply iff_of_eq
    apply congrArg S
    funext i
    exact Fin.cases rfl (fun _ ↦ rfl) i
  apply (C.pairExists (C.conj hR' hS')).of_iff
  intro v
  change (∃ x y, R (x :> v) ∧ S (y :> v)) ↔ P v ∧ Q v
  rw [hPR, hQS]
  constructor
  · rintro ⟨x, y, hx, hy⟩; exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩; exact ⟨x, y, hx, hy⟩

private theorem sigmaSucc_disj {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P Q : (Fin k → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) (hQ : IsSigmaDefinable (s + 1) Q) :
    IsSigmaDefinable (s + 1) (fun v ↦ P v ∨ Q v) := by
  obtain ⟨R, hR, hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  obtain ⟨S, hS, hQS⟩ := LevyDefinable.sigma_succ_iff.mp hQ
  have hR' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ R (w 0 :> fun i ↦ w i.succ.succ)) := by
    apply (hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))).of_iff
    intro w; apply iff_of_eq; apply congrArg R; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  have hS' : IsPiDefinable s (fun w : Fin (k + 2) → V ↦ S (w 1 :> fun i ↦ w i.succ.succ)) := by
    apply (hS.reindex (Fin.cases 1 (fun i ↦ i.succ.succ))).of_iff
    intro w; apply iff_of_eq; apply congrArg S; funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  apply (C.pairExists (C.disj hR' hS')).of_iff
  intro v
  change (∃ x y, R (x :> v) ∨ S (y :> v)) ↔ P v ∨ Q v
  rw [hPR, hQS]
  simp only [exists_or, exists_const]

private theorem sigmaSucc_bex {s : ℕ} (C : LevyClosureAt (V := V) 𝚷 s)
    {P : (Fin (k + 1) → V) → Prop} (hP : IsSigmaDefinable (s + 1) P) (i : Fin k) :
    IsSigmaDefinable (s + 1) (fun v ↦ ∃ x ∈ v i, P (x :> v)) := by
  obtain ⟨R, hR, hPR⟩ := LevyDefinable.sigma_succ_iff.mp hP
  have hMem := LevyDefinable.mem (V := V) 𝚷 s (1 : Fin (k + 2)) i.succ.succ
  apply (C.pairExists (C.conj hMem hR)).of_iff
  intro v
  change (∃ y x, x ∈ v i ∧ R (y :> x :> v)) ↔ ∃ x ∈ v i, P (x :> v)
  constructor
  · rintro ⟨y, x, hx, hR⟩; exact ⟨x, hx, (hPR _).mpr ⟨y, hR⟩⟩
  · rintro ⟨x, hx, hP⟩
    obtain ⟨y, hy⟩ := (hPR _).mp hP
    exact ⟨y, x, hx, hy⟩

theorem levyClosure (Γ : Polarity) (s : ℕ) : LevyClosureAt (V := V) Γ s := by
  induction s generalizing Γ with
  | zero => exact levyClosure_zero Γ
  | succ s ih =>
    have C := ih 𝚷
    have hSigma : LevyClosureAt (V := V) 𝚺 (s + 1) :=
      ⟨sigmaSucc_conj C, sigmaSucc_disj C, levySigmaSuccessor_ball C.ball C.bex, sigmaSucc_bex C⟩
    cases Γ
    · exact hSigma
    · exact hSigma.dual

namespace LevyDefinable
theorem «and» {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v ∧ Q v) := (levyClosure Γ s).conj hP hQ

theorem «or» {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v ∨ Q v) := (levyClosure Γ s).disj hP hQ

theorem ball {Γ : Polarity} {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : LevyDefinable Γ s P) (i : Fin k) :
    LevyDefinable Γ s (fun v ↦ ∀ x ∈ v i, P (x :> v)) := (levyClosure Γ s).ball hP i

theorem bex {Γ : Polarity} {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : LevyDefinable Γ s P) (i : Fin k) :
    LevyDefinable Γ s (fun v ↦ ∃ x ∈ v i, P (x :> v)) := (levyClosure Γ s).bex hP i

/-- Unrestricted existential closure starts at Sigma-one, not Delta-zero. -/
theorem exs {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : IsSigmaDefinable (s + 1) P) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ x, P (x :> v)) := by
  obtain ⟨R, hR, hPR⟩ := sigma_succ_iff.mp hP
  apply ((levyClosure 𝚷 s).pairExists hR).of_iff
  intro v
  change (∃ y x, R (y :> x :> v)) ↔ ∃ x, P (x :> v)
  constructor
  · rintro ⟨y, x, hR⟩; exact ⟨x, (hPR _).mpr ⟨y, hR⟩⟩
  · rintro ⟨x, hP⟩
    obtain ⟨y, hy⟩ := (hPR _).mp hP
    exact ⟨y, x, hy⟩

theorem all {s : ℕ} {P : (Fin (k + 1) → V) → Prop}
    (hP : IsPiDefinable (s + 1) P) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∀ x, P (x :> v)) := by
  classical
  exact hP.not.exs.not.of_iff (fun v ↦ by simp)

theorem imp {Γ : Polarity} {s : ℕ} {P Q : (Fin k → V) → Prop}
    (hP : LevyDefinable Γ.alt s P) (hQ : LevyDefinable Γ s Q) :
    LevyDefinable Γ s (fun v ↦ P v → Q v) := by
  have hPN : LevyDefinable Γ s (fun v ↦ ¬ P v) := by simpa using hP.not
  exact (hPN.or hQ).of_iff (fun v ↦ by
    classical
    constructor
    · rintro (hn | hq) hp
      · exact False.elim (hn hp)
      · exact hq
    · intro h
      by_cases hp : P v
      · exact Or.inr (h hp)
      · exact Or.inl hp)

end LevyDefinable
end
end FFL.FirstOrder.SetTheory

/-! ### LevyFunctionClosure -/

namespace FFL.FirstOrder.SetTheory
section

variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace LevyDefinable

/-- Existential projection of a positive Sigma relation defines its domain.
No single-valuedness or totality is required. -/
theorem domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y) := by
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using hR.exs

/-- A single-valued Sigma relation with a Pi domain is also Pi. The Sigma
classification of its domain already follows from `domain`. -/
theorem partialGraph_isPi_of_domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y))
    (hUnique : ∀ v y z, R v y → R v z → y = z) :
    IsPiDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)) := by
  have hR' : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦ R (fun i ↦ w i.succ.succ) (w 0)) :=
    hR.reindex (Fin.cases 0 (fun i ↦ i.succ.succ))
  have hEq : IsPiDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦ w 0 = w 1) :=
    LevyDefinable.equal 𝚷 (s + 1) 0 1
  have hImp : IsPiDefinable (s + 1)
      (fun w : Fin (k + 2) → V ↦
        R (fun i ↦ w i.succ.succ) (w 0) → w 0 = w 1) :=
    (hR'.not.or hEq).of_iff (fun _ ↦ imp_iff_not_or.symm)
  have hAll := hImp.all
  have hDomain := hD.reindex (fun i ↦ i.succ)
  apply (hDomain.and hAll).of_iff
  intro w
  change ((∃ z, R (w ·.succ) z) ∧
    ∀ z, R (w ·.succ) z → z = w 0) ↔ R (w ·.succ) (w 0)
  constructor
  · rintro ⟨⟨z, hz⟩, h⟩
    exact h z hz ▸ hz
  · intro h
    exact ⟨⟨w 0, h⟩, fun z hz ↦ hUnique _ _ _ hz h⟩

/-- A partial Sigma function whose domain is Delta has a Delta graph.
Only the Pi half of the domain hypothesis is needed. -/
theorem partialGraph_isDelta_of_domain {s k : ℕ} {R : (Fin k → V) → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y))
    (hUnique : ∀ v y z, R v y → R v z → y = z) :
    IsDeltaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)) :=
  ⟨hR, hR.partialGraph_isPi_of_domain hD hUnique⟩

/-- Relational composition preserves positive Sigma complexity, including
for partial graphs. This statement does not require single-valuedness. -/
theorem composeGraph {s : ℕ} {R S : V → V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ R (w 1) (w 0)))
    (hS : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ S (w 1) (w 0))) :
    IsSigmaDefinable (s + 1)
      (fun w : Fin 2 → V ↦ ∃ y, R (w 1) y ∧ S y (w 0)) := by
  have hR' : IsSigmaDefinable (s + 1)
      (fun w : Fin 3 → V ↦ R (w 2) (w 0)) := by
    simpa using hR.reindex ![0, 2]
  have hS' : IsSigmaDefinable (s + 1)
      (fun w : Fin 3 → V ↦ S (w 0) (w 1)) := by
    simpa using hS.reindex ![1, 0]
  simpa using (hR'.and hS').exs

/-- Existential pullback of a Sigma predicate through a Sigma relation
preserves its positive level. For a partial function it includes precisely
the inputs in its domain whose value satisfies the predicate. -/
theorem predicate_preimage {s k : ℕ} {R : (Fin k → V) → V → Prop} {P : V → Prop}
    (hR : IsSigmaDefinable (s + 1) (fun w ↦ R (w ·.succ) (w 0)))
    (hP : IsSigmaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, R v y ∧ P y) := by
  have hP' : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ P (w 0)) :=
    hP.reindex (fun _ ↦ 0)
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ] using (hR.and hP').exs

/-- A total function with a positive Sigma graph has a Delta graph. Unlike
a partial function, it needs no additional domain-complexity assumption. -/
theorem graph_isDelta {s k : ℕ} {F : (Fin k → V) → V}
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsDeltaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ)) := by
  have hD : IsPiDefinable (s + 1) (fun v : Fin k → V ↦ ∃ y, y = F v) :=
    (LevyDefinable.verum 𝚷 (s + 1) k).of_iff (fun _ ↦ by simp)
  exact hF.partialGraph_isDelta_of_domain hD (fun _ _ _ hy hz ↦ hy.trans hz.symm)

/-- Composition of total unary functions with positive Sigma graphs has
a graph at the same Sigma level. -/
theorem function_comp {s : ℕ} {F G : V → V}
    (hF : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = F (w 1)))
    (hG : IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = G (w 1))) :
    IsSigmaDefinable (s + 1) (fun w : Fin 2 → V ↦ w 0 = F (G (w 1))) :=
  (LevyDefinable.composeGraph (R := fun x y ↦ y = G x)
    (S := fun y z ↦ z = F y) hG hF).of_iff (fun _ ↦ by simp)

/-- Substituting a total Sigma-definable function into a Sigma predicate
preserves its positive level, with any finite input arity. -/
theorem predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsSigmaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) :=
  (LevyDefinable.predicate_preimage (R := fun v y ↦ y = F v) hF hP).of_iff
    (fun _ ↦ by simp)

/-- The dual substitution theorem uses totality, so no existential
domain condition is introduced in the resulting Pi predicate. -/
theorem pi_predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsPiDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsPiDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) := by
  have hP' : IsPiDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ P (w 0)) :=
    hP.reindex (fun _ ↦ 0)
  have hImp : IsPiDefinable (s + 1)
      (fun w : Fin (k + 1) → V ↦ w 0 = F (w ·.succ) → P (w 0)) :=
    (hF.not.or hP').of_iff (fun _ ↦ imp_iff_not_or.symm)
  exact hImp.all.of_iff (fun _ ↦ by simp)

/-- Delta predicates are closed under substitution of total functions
with positive Sigma graphs. -/
theorem delta_predicate_comp {s k : ℕ} {F : (Fin k → V) → V} {P : V → Prop}
    (hP : IsDeltaDefinable (s + 1) (fun w : Fin 1 → V ↦ P (w 0)))
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ))) :
    IsDeltaDefinable (s + 1) (fun v : Fin k → V ↦ P (F v)) :=
  ⟨hP.1.predicate_comp hF, hP.2.pi_predicate_comp hF⟩


/-- Finite conjunction at one level, used for simultaneous graph substitution. -/
private theorem finite_all {Γ : Polarity} {s k l : ℕ}
    {R : Fin l → (Fin k → V) → Prop}
    (hR : ∀ i, LevyDefinable Γ s (R i)) :
    LevyDefinable Γ s (fun v : Fin k → V ↦ ∀ i, R i v) := by
  induction l with
  | zero =>
    exact (LevyDefinable.verum Γ s k).of_iff (fun _ ↦ by simp)
  | succ l ih =>
    have hTail := ih (R := fun i ↦ R i.succ) (fun i ↦ hR i.succ)
    exact ((hR 0).and hTail).of_iff (fun _ ↦ by simp only [Fin.forall_fin_succ])

/-- A finite tuple of unrestricted witnesses is still a positive Sigma
definition. Each of the finitely many existential projections is normalized
by `exs`, without set-theoretic choice. -/
private theorem sigma_existsVector {s k l : ℕ}
    {P : (Fin k → V) → (Fin l → V) → Prop}
    (hP : IsSigmaDefinable (s + 1)
      (fun w : Fin (k + l) → V ↦
        P (fun i ↦ w (i.castAdd l)) (fun j ↦ w (j.natAdd k)))) :
    IsSigmaDefinable (s + 1) (fun v : Fin k → V ↦ ∃ ys, P v ys) := by
  induction l generalizing k with
  | zero => simpa [Matrix.empty_eq] using hP
  | succ l ih =>
    suffices h : IsSigmaDefinable (s + 1)
        (fun v : Fin k → V ↦ ∃ y, ∃ ys : Fin l → V, P v (y :> ys)) by
      apply h.of_iff
      intro v
      constructor
      · rintro ⟨y, ys, h⟩
        exact ⟨y :> ys, h⟩
      · rintro ⟨ys, h⟩
        exact ⟨ys 0, (ys ·.succ), by simpa using h⟩
    apply LevyDefinable.exs
      (P := fun w : Fin (k + 1) → V ↦ ∃ ys : Fin l → V, P (w ·.succ) (w 0 :> ys))
    apply ih (P := fun w ys ↦ P (w ·.succ) (w 0 :> ys))
    let σ : Fin (k + (l + 1)) → Fin (k + 1 + l) :=
      Matrix.vecAppend rfl (fun i ↦ i.succ.castAdd l)
        (Fin.castAdd l 0 :> fun j ↦ j.natAdd (k + 1))
    apply (hP.reindex σ).of_iff
    intro v
    apply iff_of_eq
    congr
    · funext i
      apply congrArg v
      apply Fin.ext
      simp [σ, Matrix.vecAppend_eq_ite]
    · funext i
      cases i using Fin.cases with
      | zero =>
        simp only [Matrix.cons_val_zero]
        apply congrArg v
        apply Fin.ext
        simp [σ, Matrix.vecAppend_eq_ite]
      | succ i =>
        simp only [Matrix.cons_val_succ]
        apply congrArg v
        apply Fin.ext
        simp [σ, Matrix.vecAppend_eq_ite]

private theorem sigma_substitution {s k l : ℕ}
    {P : (Fin k → V) → Prop} {F : Fin k → (Fin l → V) → V}
    (hP : IsSigmaDefinable (s + 1) P)
    (hF : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F i (w ·.succ))) :
    IsSigmaDefinable (s + 1) (fun v : Fin l → V ↦ P (fun i ↦ F i v)) := by
  have hGraphs : IsSigmaDefinable (s + 1)
      (fun w : Fin (l + k) → V ↦
        ∀ i : Fin k, w (i.natAdd l) = F i (fun j ↦ w (j.castAdd k))) := by
    apply finite_all
    intro i
    exact (hF i).reindex (i.natAdd l :> fun j ↦ j.castAdd k)
  have hBody := hGraphs.and (hP.reindex (Fin.natAdd l))
  have hExists : IsSigmaDefinable (s + 1)
      (fun v : Fin l → V ↦ ∃ ys : Fin k → V,
        (∀ i, ys i = F i v) ∧ P ys) :=
    sigma_existsVector (P := fun v ys ↦ (∀ i, ys i = F i v) ∧ P ys) hBody
  apply hExists.of_iff
  intro v
  constructor
  · rintro ⟨ys, hys, hP⟩
    have hEq : ys = fun i ↦ F i v := funext hys
    exact hEq ▸ hP
  · intro hP
    exact ⟨(fun i ↦ F i v), (fun _ ↦ rfl), hP⟩

/-- Simultaneous substitution of finitely many total Sigma-definable
functions preserves either positive polarity at the same level. -/
theorem substitution {Γ : Polarity} {s k l : ℕ}
    {P : (Fin k → V) → Prop} {F : Fin k → (Fin l → V) → V}
    (hP : LevyDefinable Γ (s + 1) P)
    (hF : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F i (w ·.succ))) :
    LevyDefinable Γ (s + 1) (fun v : Fin l → V ↦ P (fun i ↦ F i v)) := by
  cases Γ with
  | sigma => exact sigma_substitution hP hF
  | pi =>
    exact (sigma_substitution hP.not hF).not.of_iff (fun _ ↦ Classical.not_not)

/-- Simultaneous composition of a finite-arity function and finitely many
total functions with positive Sigma graphs stays at the same level. -/
theorem function_substitution {s k l : ℕ} {F : (Fin k → V) → V}
    {G : Fin k → (Fin l → V) → V}
    (hF : IsSigmaDefinable (s + 1) (fun w ↦ w 0 = F (w ·.succ)))
    (hG : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = G i (w ·.succ))) :
    IsSigmaDefinable (s + 1)
      (fun v : Fin (l + 1) → V ↦ v 0 = F (fun i ↦ G i (v ·.succ))) := by
  let H : Fin (k + 1) → (Fin (l + 1) → V) → V :=
    Fin.cases (fun v ↦ v 0) (fun i v ↦ G i (v ·.succ))
  have hH : ∀ i, IsSigmaDefinable (s + 1) (fun w ↦ w 0 = H i (w ·.succ)) := by
    intro i
    cases i using Fin.cases with
    | zero =>
      exact LevyDefinable.equal 𝚺 (s + 1) 0 1
    | succ i =>
      exact (hG i).reindex (Fin.cases 0 (fun j ↦ j.succ.succ))
  simpa only [H, Fin.cases_zero, Fin.cases_succ] using hF.substitution hH

end LevyDefinable

end
end FFL.FirstOrder.SetTheory
