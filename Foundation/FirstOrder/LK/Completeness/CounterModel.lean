module

public import Foundation.FirstOrder.Tarski.BoundingCollection
public import Foundation.FirstOrder.Syntax.Classical.Coding
public import Foundation.FirstOrder.LK.Completeness.CanonicalModel
public import Foundation.FirstOrder.LK.Completeness.CountableSublanguage
public import Foundation.FirstOrder.Tarski.Ultraproduct
public import Foundation.FirstOrder.LK.Eq
public import Foundation.FirstOrder.Tarski.Model
public import Foundation.Vorspiel.Order.Dense
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Encodable.Basic

/-! # Completeness theorem -/

@[expose] public section
set_option autoImplicit true

/-! ### Generic filters -/

namespace FFL.FirstOrder.LK.Derivation.Canonical

open scoped FFL.FirstOrder.Derivation.Canonical

open Order

variable {K : Language}

local notation "ℙ" => ConsistentSequent K

def decidablePoints (φ : Proposition K) : DenseSet ℙ where
  set := {p | p ⊩ᶜ φ ∨ p ⊩ᶜ ∼φ}
  is_dense := by
    classical
    intro p
    have : p ⊩ᶜ φ ⋎ ∼φ := IsWeaklyForced.complete.mpr Entailment.lem p
    have : ∀ q ≤ p, ∃ r ≤ q, r ⊩ᶜ φ ∨ r ⊩ᶜ ∼φ := by simpa using this
    simpa using this p (by rfl)

@[simp] lemma mem_decidablePoints_def (p : ℙ) (φ : Proposition K) :
    p ∈ decidablePoints φ ↔ p ⊩ᶜ φ ∨ p ⊩ᶜ ∼φ := by rfl

def henkinPoints (φ : Semiproposition K 1) : DenseSet ℙ where
  set := {p | ∀ q ≤ p, q ⊩ᶜ ∃¹ φ → ∃ t, q ⊩ᶜ φ/[t]}
  is_dense := by
    classical
    intro p
    suffices ∃ q ≤ p, ∀ q_1 ≤ q, (∀ q ≤ q_1, ∃ r ≤ q, ∃ t, r ⊩ᶜ φ/[t]) → ∃ t, q_1 ⊩ᶜ φ/[t] by
      simpa only [IsWeaklyForced.exs, Set.mem_ofPred_eq]
    have : p ⊩ᶜ (∃¹ φ) ⋎ (∀¹ ∼φ) := IsWeaklyForced.complete.mpr Entailment.lem p
    have : ∀ q ≤ p, ∃ r ≤ q,
        (∀ q ≤ r, ∃ r ≤ q, ∃ t, r ⊩ᶜ φ/[t]) ∨ (∀ t, ∀ q ≤ r, ¬q ⊩ᶜ φ/[t]) := by simpa using this
    rcases this p (by rfl) with ⟨q, hqp, (h | h)⟩
    · rcases h q (by rfl) with ⟨r, hrq, t, ht⟩
      refine ⟨r, le_trans hrq hqp, fun s hsr _ ↦ ⟨t, IsWeaklyForced.monotone hsr ht⟩⟩
    · refine ⟨q, hqp, ?_⟩
      intro r hrq hA
      rcases hA r (by rfl) with ⟨s, hsr, u, hu⟩
      have : ¬s ⊩ᶜ φ/[u] := h u s (le_trans hsr hrq)
      contradiction

@[simp] lemma mem_henkinPoints_def (p : ℙ) (φ : Semiproposition K 1) :
    p ∈ henkinPoints φ ↔ ∀ q ≤ p, q ⊩ᶜ ∃¹ φ → ∃ t, q ⊩ᶜ φ/[t] := by rfl

abbrev denseSets : Set (DenseSet ℙ) := Set.range decidablePoints ∪ Set.range henkinPoints

variable [K.Encodable]

theorem exists_genericFilter (p : ℙ) :
    ∃ G : PFilter ℙ, G.IsGeneric denseSets ∧ p ∈ G :=
  PFilter.exists_genericFilter_of_countable denseSets
    (Set.countable_union.mpr
      ⟨Set.countable_range decidablePoints, Set.countable_range henkinPoints⟩) p

noncomputable def genericFilter (p : ℙ) : PFilter ℙ := Classical.choose (exists_genericFilter p)

instance genericFilter_isGeneric (p : ℙ) : (genericFilter p).IsGeneric denseSets :=
  Classical.choose_spec (exists_genericFilter p) |>.1

@[simp] lemma mem_genericFilter (p : ℙ) : p ∈ genericFilter p :=
  Classical.choose_spec (exists_genericFilter p) |>.2

def GenericForces (p : ℙ) (φ : Proposition K) : Prop := ∃ q ∈ genericFilter p, q ⊩ᶜ φ

local infix: 60 " ⊫ " => GenericForces

lemma GenericForces.em (p : ℙ) (φ : Proposition K) : p ⊫ φ ∨ p ⊫ ∼φ := by
  have : ∃ q ∈ genericFilter p, q ∈ decidablePoints φ :=
    (genericFilter_isGeneric p).isGeneric (decidablePoints φ) (by simp)
  rcases this with ⟨q, hqG, hq⟩
  have : q ⊩ᶜ φ ∨ q ⊩ᶜ ∼φ := by simpa using hq
  rcases this with (em | em)
  · left; refine ⟨q, hqG, em⟩
  · right; refine ⟨q, hqG, em⟩

@[simp] lemma GenericForces.neg {p : ℙ} {φ : Proposition K} : p ⊫ ∼φ ↔ ¬p ⊫ φ := by
  suffices p ⊫ ∼φ → p ⊫ φ → False by
    have := GenericForces.em p φ
    grind
  rintro ⟨q₀, hG₀, h₀⟩
  rintro ⟨q₁, hG₁, h₁⟩
  rcases (genericFilter p).directed _ hG₀ _ hG₁ with ⟨r, hG, hr₀, hr₁⟩
  have : r ⊩ᶜ φ := h₁.monotone hr₁
  have : ¬r ⊩ᶜ φ := IsWeaklyForced.not.mp h₀ r (by assumption)
  contradiction

@[simp] lemma GenericForces.verum (p : ℙ) : p ⊫ ⊤ :=
  ⟨p, by simp⟩

@[simp] lemma GenericForces.not_falsum (p : ℙ) : ¬p ⊫ ⊥ := by
  rintro ⟨q, hq⟩; simp_all

@[simp] lemma GenericForces.nrel {p : ℙ} : p ⊫ .nrel R v ↔ ¬p ⊫ .rel R v := calc
  p ⊫ .nrel R v ↔ p ⊫ ∼(.rel R v) := by simp
  _         ↔ ¬p ⊫ .rel R v := by rw [GenericForces.neg]

lemma GenericForces.henkin {p : ℙ} {φ : Semiproposition K 1} : p ⊫ ∃¹ φ → ∃ t, p ⊫ φ/[t] := by
  have : ∃ q ∈ genericFilter p, ∀ r ≤ q, r ⊩ᶜ ∃¹ φ → ∃ t, r ⊩ᶜ φ/[t] :=
    (genericFilter_isGeneric p).isGeneric (henkinPoints φ) (by simp)
  rcases this with ⟨q, hqG, H⟩
  rintro ⟨r, hrG, hr⟩
  rcases (genericFilter p).directed _ hqG _ hrG with ⟨z, hGz, hzq, hzr⟩
  have : ∃ t, z ⊩ᶜ φ/[t] := H z hzq (hr.monotone hzr)
  rcases this with ⟨t, hzt⟩
  refine ⟨t, ⟨z, hGz, hzt⟩⟩

@[simp] lemma GenericForces.exs {p : ℙ} : p ⊫ ∃¹ φ ↔ ∃ t, p ⊫ φ/[t] := by
  constructor
  · exact GenericForces.henkin
  · rintro ⟨t, q, hqG, h⟩
    refine ⟨q, hqG, ?_⟩
    suffices ∀ r ≤ q, ∃ s ≤ r, ∃ t, s ⊩ᶜ φ/[t] by simpa
    intro r hrq
    refine ⟨r, by simp, t, h.monotone hrq⟩

@[simp] lemma GenericForces.fal {p : ℙ} : p ⊫ ∀¹ φ ↔ ∀ t, p ⊫ φ/[t] := calc
  p ⊫ ∀¹ φ ↔ p ⊫ ∼(∃¹ ∼φ) := by simp
  _         ↔ ¬p ⊫ ∃¹ ∼φ := by rw [GenericForces.neg]
  _         ↔ ∀ t, p ⊫ φ/[t] := by simp [GenericForces.exs]

@[simp] lemma GenericForces.and {p : ℙ} {φ ψ : Proposition K} : p ⊫ φ ⋏ ψ ↔ p ⊫ φ ∧ p ⊫ ψ := by
  constructor
  · rintro ⟨q, hqG, hq⟩
    have : q ⊩ᶜ φ ∧ q ⊩ᶜ ψ := by simpa using hq
    rcases this with ⟨hφ, hψ⟩
    exact ⟨⟨q, hqG, hφ⟩, ⟨q, hqG, hψ⟩⟩
  · rintro ⟨⟨q₁, hG₁, h₁⟩, ⟨q₂, hG₂, h₂⟩⟩
    rcases (genericFilter p).directed _ hG₁ _ hG₂ with ⟨r, hGr, hr₁, hr₂⟩
    refine ⟨r, hGr, ?_⟩
    have : r ⊩ᶜ φ := h₁.monotone hr₁
    have : r ⊩ᶜ ψ := h₂.monotone hr₂
    simp_all

@[simp] lemma GenericForces.or {p : ℙ} {φ ψ : Proposition K} : p ⊫ φ ⋎ ψ ↔ p ⊫ φ ∨ p ⊫ ψ := calc
  p ⊫ φ ⋎ ψ ↔ p ⊫ ∼(∼φ ⋏ ∼ψ) := by simp
  _         ↔ ¬p ⊫ ∼φ ⋏ ∼ψ := by rw [GenericForces.neg]
  _         ↔ p ⊫ φ ∨ p ⊫ ψ := by simp; tauto

abbrev termModelOf (p : ℙ) : Tarski.Structure K (Term K ℕ) where
  func _ f v := .func f v
  rel _ R v := p ⊫ .rel R v

@[simp] lemma termModel_func_def (f : K.Func k) (v : Fin k → (Term K ℕ)) :
    (termModelOf p).func f v = Semiterm.func f v := rfl

@[simp] lemma termModel_rel_def (R : K.Rel k) (v) :
    (termModelOf p).rel R v ↔ p ⊫ .rel R v := by rfl

@[simp] lemma termModel_val_eq (t : Semiterm K ξ n) (fv : ξ → (Term K ℕ))
    (bv : Fin n → (Term K ℕ)) :
    t.val (s := termModelOf p) bv fv = Rew.bind bv fv t := by
  induction t <;> simp [*, Function.comp_def]

lemma forcing_lemma (φ : Semiformula K ξ n) {fv : ξ → (Term K ℕ)} {bv : Fin n → (Term K ℕ)} :
    φ.Eval (s := termModelOf p) bv fv ↔ p ⊫ Rew.bind bv fv ▹ φ :=
  have e (t : Term K ℕ) (φ : Semiformula K ξ (n + 1)) :
      ((Rew.bind bv fv).q ▹ φ)/[t] = Rew.bind (t :> bv) fv ▹ φ := by
    unfold Rewriting.subst; rw [←TransitiveRewriting.comp_app]
    congr; ext x
    · cases x using Fin.cases <;> simp [Rew.comp_app]
    · simp [Rew.comp_app]
  match φ with
  | .rel R v | .nrel R v => by simp [Function.comp_def]
  | ⊤ | ⊥ => by simp
  | φ ⋏ ψ | φ ⋎ ψ => by simp [forcing_lemma φ, forcing_lemma ψ]
  | ∀¹ φ | ∃¹ φ => by simp [e, forcing_lemma φ]

lemma refl (φ : Proposition K) (h : 𝐋𝐊¹ ⊬ ∼φ) :
    φ.Evalf (s := termModelOf (ConsistentSequent.ofUnprovable φ h)) (&·) :=
  (forcing_lemma φ).mpr
    ⟨ConsistentSequent.ofUnprovable φ h, by simp, by simpa using IsWeaklyForced.refl φ h⟩

end LK.Derivation.Canonical

/-! ### Completeness theorem -/

namespace LK

open LK.Derivation.Canonical

variable {L : Language}

lemma satisfiable_of_irrefutable (σ : Sentence L) (h : 𝐋𝐊¹ ⊬ ∼(σ : Proposition L)) :
    Satisfiable {σ} := by
  classical
  let K := σ.sublanguage
  let π : Sentence K := σ.toSubLanguageSelf
  have : 𝐋𝐊¹ ⊬ ∼(π : Proposition K) := fun h ↦ by
    have : 𝐋𝐊¹ ⊢ ∼(σ : Proposition L) := by
      simpa [Semiformula.lMap_emb, π] using LK.Proof.lMap L.unsub h
    contradiction
  have : Satisfiable {π} :=
    ⟨⟨_, inferInstance, termModelOf (ConsistentSequent.ofUnprovable π (by simpa using this))⟩, by
      simpa [models_iff] using refl (π : Proposition K) (by simpa using this)⟩
  simpa [Theory.lMap, π] using satisfiable_lMap L.unsub this

end LK

namespace Theory

open FFL.Entailment

variable {L : Language.{u}} {T : Theory L}

/-- Completeness theorem (I) -/
theorem small_satisfiable_of_consistent :
    Consistent T → Satisfiable T := fun consistent ↦ compact.mpr fun u hu ↦ by
  let σ := ⋀u.toList
  have : T ⊢ σ := Conj₂_intro fun φ hφ ↦ by_axm <| hu (by simpa using hφ)
  have : 𝐋𝐊¹ ⊬ ∼(σ : Proposition L) := fun h ↦
    have : T ⊢ ∼σ := Theory.Proof.of_LK_provable (φ := ∼σ) (by simpa using h)
    have : T ⊢ ⊥ := neg_mdp this (by assumption)
    consistent_iff_unprovable_bot.mp consistent this
  have : Satisfiable {σ} := LK.satisfiable_of_irrefutable σ this
  simpa [σ] using this

lemma satisfiable_iff_consistent :
    Semantics.Satisfiable (Tarski.Struc.{max u w} L) T ↔ Consistent T := by
  constructor
  · exact consistent_of_satisfiable
  · intro h
    let ⟨M, _, _, h⟩ := satisfiable_iff.mp (small_satisfiable_of_consistent h)
    exact satisfiable_iff.mpr
      ⟨ULift.{w} M, inferInstance, inferInstance, ((uLift_elementaryEquiv L M).modelsTheory).mpr h⟩

/-- Completeness theorem (II) -/
theorem Proof.complete :
    T ⊨[Tarski.Struc.{max u w} L] φ → T ⊢ φ := by
  classical
  contrapose
  intro h
  have : Consistent (insert (∼φ) T) := unprovable_iff_consistent_adjoin.mp h
  have : Semantics.Satisfiable (Tarski.Struc.{max u w} L) (insert (∼φ) T) :=
    satisfiable_iff_consistent.mpr this
  rcases this with ⟨⟨M, i, s⟩, hM⟩
  have : ¬M↓[L] ⊧ φ ∧ M↓[L] ⊧* T := by simpa using hM
  simpa [consequence_iff] using ⟨M, i.some, s, this.2, this.1⟩

theorem Proof.small_complete : T ⊨ φ → T ⊢ φ := Proof.complete

theorem Proof.complete_iff : T ⊨ φ ↔ T ⊢ φ := ⟨fun h ↦ Proof.complete h, Proof.sound⟩

instance Proof.isComplete (T : Theory L) :
    Complete T (Semantics.models (Tarski.Struc.{max u w} L) T) := ⟨Proof.complete⟩

lemma satisfiable_iff_satisfiable :
    Semantics.Satisfiable (Tarski.Struc.{max u w} L) T ↔ Satisfiable T := by
  simp [satisfiable_iff_consistent.{u, w}, satisfiable_iff_consistent.{u, u}]

lemma consequence_iff_consequence : T ⊨[Tarski.Struc.{max u w} L] φ ↔ T ⊨ φ := by
  simp [consequence_iff_unsatisfiable, satisfiable_iff_satisfiable.{u, w}]

end Theory

/-! ### Corollaries -/

namespace ModelsTheory

variable {L : Language.{u}} (M : Type w) [Nonempty M] [Tarski.Structure L M] (T U V : Theory L)

lemma of_provably_subtheory [le : T ⪯ U] (h : M↓[L] ⊧* U) : M↓[L] ⊧* T := ⟨fun φ hφ ↦
  have : U ⊢ φ := le.pbl (Entailment.by_axm hφ)
  consequence_iff'.{u, w}.mp (Theory.Proof.sound this) M⟩

lemma of_add_left [M↓[L] ⊧* T ∪ U] : M↓[L] ⊧* T :=
  models_of_ss inferInstance (show T ⊆ T ∪ U from by simp)

lemma of_add_right [M↓[L] ⊧* T ∪ U] : M↓[L] ⊧* U :=
  models_of_ss inferInstance (show U ⊆ T ∪ U from by simp)

end ModelsTheory

/-- With collection of level `s`, every `ℬ.Hierarchy Γ s` formula is equivalent to a prenex formula
of the same level.

- [HP98] -/
theorem Bounding.exists_prenex_of_hierarchy {L : Language.{u}} {ℬ : Bounding L} {Γ : Polarity}
    {s n : ℕ} (T : Theory L) [ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s) ⪯ T]
    {φ : Semisentence L n} (h : ℬ.Hierarchy Γ s φ) :
    ∃ φ' : ℬ.Prenex Empty Γ s n, T ⊢ ∀¹* (φ 🡘 φ'.val) := by
  obtain ⟨φ', H⟩ := Prenex.exists_eval_iff_of_hierarchy h;
  use φ';
  apply Theory.Proof.small_complete;
  apply consequence_iff.mpr;
  intro M _ _ _;
  have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚺 s) :=
    ModelsTheory.of_provably_subtheory M _ T ‹_›;
  simpa [models_iff] using fun e ↦ H M e Empty.elim;

/-- Prenex normal form theorem: every formula is equivalent in pure logic to a prenex formula with
a quantifier-free matrix. -/
theorem LK.exists_prenex {L : Language.{u}} {n : ℕ} (φ : Semisentence L n) (Γ : Polarity) :
    ∃ s, ∃ φ' : ℬ[L].Prenex Empty Γ s n,
      𝐋𝐊¹ ⊢ ((∀¹* (φ 🡘 φ'.val) : Sentence L) : Proposition L) := by
  obtain ⟨s, h⟩ := Bounding.Hierarchy.exists_hierarchy (ℬ := ℬ[L]) φ Γ;
  have : ℬ[L].CollectionScheme (ℬ[L].PrenexHierarchy 𝚺 s) ⪯ (∅ : Theory L) := by simp;
  exact ⟨s, (Bounding.exists_prenex_of_hierarchy ∅ h).imp fun _ ↦
    Theory.Proof.empty_provable_iff_eprovable.mp⟩;

/-- - [HP98] -/
theorem Bounding.exists_alternatingPrenex_of_hierarchy {L : Language.{u}}
    {ℬ : Bounding L} {Γ : Polarity} {s n : ℕ} (T : Theory L) [ℬ.DirectedScheme ⪯ T]
    [ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 s) ⪯ T] (R : ℬ) {φ : Semisentence L n}
    (h : ℬ.Hierarchy Γ (s + 1) φ) :
    ∃ φ' : ℬ.AlternatingPrenex Γ (s + 1) Empty n, T ⊢ ∀¹* (φ 🡘 φ'.val) := by
  obtain ⟨φ', H⟩ := AlternatingPrenex.exists_eval_iff_of_hierarchy R h;
  use φ';
  apply Theory.Proof.small_complete;
  apply consequence_iff.mpr;
  intro M _ _ _;
  have : M↓[L] ⊧* ℬ.DirectedScheme := ModelsTheory.of_provably_subtheory M _ T ‹_›;
  have : M↓[L] ⊧* ℬ.CollectionScheme (ℬ.PrenexHierarchy 𝚷 s) :=
    ModelsTheory.of_provably_subtheory M _ T ‹_›;
  simpa [models_iff] using fun e ↦ H M (directedCollection_of_models R) e Empty.elim;

variable {L : Language.{u}} [L.Eq] {T : Theory L} [𝗘𝗤 L ⪯ T]

lemma Theory.Proof.complete_on_eq_models
    (φ : Sentence L)
    (H : ∀ (M : Type (max u v))
      [Nonempty M]
      [Tarski.Structure L M] [Tarski.Structure.Eq L M]
      [M↓[L] ⊧* T],
      M↓[L] ⊧ φ) :
    T ⊢ φ :=
  have : T ⊨ φ := Theory.consequence_iff_consequence.mp <| consequence_iff_eq.mpr fun M _ _ _ hT ↦
    letI : (Tarski.Structure.Model L M)↓[L] ⊧* T :=
      Tarski.Structure.ElementaryEquiv.modelsTheory.mp hT
    Tarski.Structure.ElementaryEquiv.models.mpr (H (Tarski.Structure.Model L M))
  Theory.Proof.complete this

end FFL.FirstOrder
