module

public import Foundation.FirstOrder.Tarski.Basic
public import Foundation.FirstOrder.Syntax.Classical.Symbols
public import Mathlib.Logic.Equiv.List

@[expose] public section
set_option autoImplicit true
namespace FFL

namespace FirstOrder

universe u v w u₀ u₁ u₂

variable {L : Language.{u}}

/-! ### Finite sublanguage -/

namespace Language

def sublanguage (L : Language) (pFunc : ∀ k, L.Func k → Prop) (pRel : ∀ k, L.Rel k → Prop) :
    Language where
  Func k := Subtype (pFunc k)
  Rel k := Subtype (pRel k)

section sublanguage

variable (L)

variable {pf : (k : ℕ) → L.Func k → Prop} {pr : (k : ℕ) → L.Rel k → Prop}

def unsub : sublanguage L pf pr →ᵥ L where
  func := Subtype.val
  rel  := Subtype.val

@[simp] lemma unsub_onFunc :
    L.unsub.func φ = φ.val := rfl

@[simp] lemma unsub_onRel :
    L.unsub.rel φ = φ.val := rfl

end sublanguage

end Language

namespace Semiterm

open Language

def toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) : ∀ t : Semiterm L ξ n,
    (∀ k f, ⟨k, f⟩ ∈ t.symbols → pf k f) → Semiterm (sublanguage L pf pr) ξ n
  |                    #x, _ => #x
  |                    &x, _ => &x
  | func (arity := k) f v, h => func ⟨f, h k f (by simp)⟩
      (fun i ↦ toSublanguage pf pr (v i) (fun k' f' h' => h k' f' (lang_func_ss f v i h')))

@[simp] lemma lMap_toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop)
  (t : Semiterm L ξ n) (h : ∀ k f, ⟨k, f⟩ ∈ t.symbols → pf k f) :
    (t.toSublanguage pf pr h).lMap L.unsub = t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func f v ih => exact congrArg (Semiterm.func f) (funext fun i ↦ ih i _)

end Semiterm

namespace Semiformula

def toSublanguage (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) {n} :
    (φ : Semiformula L ξ n) →
    (∀ k f, ⟨k, f⟩ ∈ φ.functionSymbols → pf k f) →
    (∀ k r, ⟨k, r⟩ ∈ φ.relationSymbols → pr k r) →
    Semiformula (L.sublanguage pf pr) ξ n
  |  rel r v, hf, hr =>
      rel ⟨r, hr _ r (by simp [relationSymbols])⟩
        fun i ↦ (v i).toSublanguage pf pr fun k f h ↦ hf k f (functionSymbols_rel_ss r v i h)
  | nrel r v, hf, hr =>
      nrel ⟨r, hr _ r (by simp [relationSymbols])⟩
        fun i ↦ (v i).toSublanguage pf pr fun k f h ↦ hf k f (functionSymbols_rel_ss r v i h)
  |        ⊤,  _,  _ => ⊤
  |        ⊥,  _,  _ => ⊥
  |    φ ⋏ ψ,  hf, hr =>
      toSublanguage pf pr φ (fun k f h ↦ hf k f (Multiset.mem_add.mpr (.inl h)))
          (fun k r h ↦ hr k r (Multiset.mem_add.mpr (.inl h))) ⋏
      toSublanguage pf pr ψ (fun k f h ↦ hf k f (Multiset.mem_add.mpr (.inr h)))
          (fun k r h ↦ hr k r (Multiset.mem_add.mpr (.inr h)))
  |    φ ⋎ ψ, hf, hr =>
      toSublanguage pf pr φ (fun k f h ↦ hf k f (Multiset.mem_add.mpr (.inl h)))
          (fun k r h ↦ hr k r (Multiset.mem_add.mpr (.inl h))) ⋎
      toSublanguage pf pr ψ (fun k f h ↦ hf k f (Multiset.mem_add.mpr (.inr h)))
          (fun k r h ↦ hr k r (Multiset.mem_add.mpr (.inr h)))
  |     ∀¹ φ, hf, hr => ∀¹ toSublanguage pf pr φ hf hr
  |     ∃¹ φ, hf, hr => ∃¹ toSublanguage pf pr φ hf hr

@[simp] lemma lMap_toSublanguage
  (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) {n} (φ : Semiformula L ξ n)
  (hf : ∀ k f, ⟨k, f⟩ ∈ φ.functionSymbols → pf k f)
  (hr : ∀ k r, ⟨k, r⟩ ∈ φ.relationSymbols → pr k r) :
    lMap L.unsub (φ.toSublanguage pf pr hf hr) = φ := by
  induction φ using rec' with
  | hverum => rfl
  | hfalsum => rfl
  | hrel r v =>
    exact congrArg (Semiformula.rel r) (funext fun i ↦ Semiterm.lMap_toSublanguage _ _ _ _)
  | hnrel r v =>
    exact congrArg (Semiformula.nrel r) (funext fun i ↦ Semiterm.lMap_toSublanguage _ _ _ _)
  | hand φ ψ ihφ ihψ => simp [*, toSublanguage]
  | hor φ ψ ihφ ihψ => simp [*, toSublanguage]
  | hall φ ih => exact congrArg Semiformula.all (ih hf hr)
  | hexs φ ih => exact congrArg Semiformula.exs (ih hf hr)

variable (φ : Semiformula L ξ n)

/-- A language consists of the function and relation symbols appearing in a given finite set of
formulas. -/
abbrev sublanguage : Language :=
  Language.sublanguage L (fun k f ↦ ⟨k, f⟩ ∈ φ.functionSymbols)
    (fun k r ↦ ⟨k, r⟩ ∈ φ.relationSymbols)

variable [L.DecidableEq]

noncomputable instance (k) : Fintype (φ.sublanguage.Func k) :=
  Fintype.subtype
    (φ.functionSymbols.toFinset.preimage (⟨k, ·⟩)
      (Set.injOn_of_injective sigma_mk_injective)) (by simp)

noncomputable instance (k) : Fintype (φ.sublanguage.Rel k) :=
  Fintype.subtype
    (φ.relationSymbols.toFinset.preimage (⟨k, ·⟩)
      (Set.injOn_of_injective sigma_mk_injective)) (by simp)

noncomputable instance : φ.sublanguage.Encodable where
  func _ := Fintype.toEncodable _
  rel  _ := Fintype.toEncodable _

omit [L.DecidableEq] in
def toSubLanguageSelf (φ : Semiformula L ξ n) : Semiformula φ.sublanguage ξ n :=
  φ.toSublanguage _ _ (fun _ _ ↦ id) (fun _ _ ↦ id)

omit [L.DecidableEq] in
@[simp] lemma lMap_toSubLanguage {φ : Semiformula L ξ n} :
    φ.toSubLanguageSelf.lMap L.unsub = φ :=
  lMap_toSublanguage _ _ _ _ _

end Semiformula

/-! ### Tarski.Structure induced by an injective language homomorphism -/

namespace Language

class Hom.Injective (Φ : L₁ →ᵥ L₂) : Prop where
  func : ∀ k, Function.Injective (Φ.func : L₁.Func k → L₂.Func k)
  rel  : ∀ k, Function.Injective (Φ.rel  : L₁.Rel k → L₂.Rel k)

instance unsub_injective (pf : ∀ k, L.Func k → Prop) (pr : ∀ k, L.Rel k → Prop) :
    (L.unsub : L.sublanguage pf pr →ᵥ L).Injective :=
  ⟨fun _ ↦ Subtype.val_injective, fun _ ↦ Subtype.val_injective⟩

/-- An amalgam of `L₁` and `L₂` over their common part `inter`. -/
structure Amalgam (L₁ : Language.{u₁}) (L₂ : Language.{u₂}) where
  inter : Language.{u₀}
  union : Language.{w}
  pull₁ : inter →ᵥ L₁
  pull₂ : inter →ᵥ L₂
  push₁ : L₁ →ᵥ union
  push₂ : L₂ →ᵥ union
  [push₁_injective : push₁.Injective]
  [push₂_injective : push₂.Injective]
  func_eq_iff {k : ℕ} (f₁ : L₁.Func k) (f₂ : L₂.Func k) :
    push₁.func f₁ = push₂.func f₂ ↔ ∃ f, pull₁.func f = f₁ ∧ pull₂.func f = f₂
  rel_eq_iff {k : ℕ} (r₁ : L₁.Rel k) (r₂ : L₂.Rel k) :
    push₁.rel r₁ = push₂.rel r₂ ↔ ∃ r, pull₁.rel r = r₁ ∧ pull₂.rel r = r₂

namespace Amalgam

attribute [instance] push₁_injective push₂_injective

variable {L₁ : Language.{u₁}} {L₂ : Language.{u₂}} (A : L₁.Amalgam L₂)

lemma comm_sq : A.push₁.comp A.pull₁ = A.push₂.comp A.pull₂ := by
  ext k x
  · exact (A.func_eq_iff _ _).mpr ⟨x, rfl, rfl⟩
  · exact (A.rel_eq_iff _ _).mpr ⟨x, rfl, rfl⟩

open Classical in
/-- Two copies of `L` glued along the image of `Φ`. -/
noncomputable def double {L₀ : Language.{u₀}} (Φ : L₀ →ᵥ L) : L.Amalgam L where
  inter := L₀
  union := L.add L
  pull₁ := Φ
  pull₂ := Φ
  push₁ := .add₁ L L
  push₂.func f := if f ∈ Set.range Φ.func then .inl f else .inr f
  push₂.rel r := if r ∈ Set.range Φ.rel then .inl r else .inr r
  push₁_injective := ⟨fun _ ↦ Sum.inl_injective, fun _ ↦ Sum.inl_injective⟩
  push₂_injective := ⟨fun _ _ _ _ ↦ by grind, fun _ _ _ _ ↦ by grind⟩
  func_eq_iff f₁ f₂ := by simp only [Hom.func_add₁]; grind
  rel_eq_iff r₁ r₂ := by simp only [Hom.rel_add₁]; grind

end Amalgam

end Language

namespace Tarski.Structure

noncomputable abbrev extendStructure (Φ : L₁ →ᵥ L₂) {M : Type*} [Nonempty M]
    (s : Tarski.Structure L₁ M) : Tarski.Structure L₂ M where
  func {k} f₂ v := Classical.epsilon (∃ f₁ : L₁.Func k, Φ.func f₁ = f₂ ∧ · = s.func f₁ v)
  rel {k} r₂ v := ∃ r₁ : L₁.Rel k, Φ.rel r₁ = r₂ ∧ s.rel r₁ v

namespace extendStructure

variable {M : Type*} [Nonempty M] (s₁ : Tarski.Structure L₁ M)

protected lemma func
    (Φ : L₁ →ᵥ L₂) [hΦ : Φ.Injective]
    (f₁ : L₁.Func k) (v : Fin k → M) :
    (s₁.extendStructure Φ).func (Φ.func f₁) v = s₁.func f₁ v := by
  have : ∃ y, ∃ f₁' : L₁.Func k, Φ.func f₁' = Φ.func f₁ ∧ y = s₁.func f₁' v :=
    ⟨s₁.func f₁ v, f₁, rfl, rfl⟩
  rcases Classical.epsilon_spec this with ⟨f', f'eq, h⟩
  rcases hΦ.func k f'eq with rfl; exact h

protected lemma rel
    (Φ : L₁ →ᵥ L₂) [hΦ : Φ.Injective]
    (r₁ : L₁.Rel k) (v : Fin k → M) :
    (s₁.extendStructure Φ).rel (Φ.rel r₁) v ↔ s₁.rel r₁ v := by
  refine ⟨by intros h; rcases h with ⟨r₁', bv, h⟩; rcases hΦ.rel k bv with rfl; exact h,
    by intros h; refine ⟨r₁, rfl, h⟩⟩

lemma val_lMap
    (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    (bv : Fin n → M) (fv : ξ → M)
    (t : Semiterm L₁ ξ n) :
    (t.lMap Φ).val (s := s₁.extendStructure Φ) bv fv = t.val bv fv := by
  induction t
  case func k f v ih =>
    simpa [ih, Function.comp_def] using extendStructure.func s₁ Φ f fun i ↦ (v i).val bv fv
  case _ => simp [*]
  case _ => simp [*]

open Semiformula

lemma eval_lMap (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    (bv : Fin n → M) (fv : ξ → M)
    {φ : Semiformula L₁ ξ n} :
    (lMap Φ φ).Eval (s := s₁.extendStructure Φ) bv fv ↔ φ.Eval bv fv := by
  induction φ using Semiformula.rec'
  case hrel k r v =>
    simp only [Semiformula.lMap_rel, eval_rel, val_lMap s₁ Φ bv fv, Function.comp_def]
    exact extendStructure.rel s₁ Φ r (fun i ↦ (v i).val bv fv)
  case hnrel k r v =>
    simp only [lMap_nrel, eval_nrel, val_lMap s₁ Φ bv fv, Function.comp_def]
    simpa [not_iff_not] using
      extendStructure.rel s₁ Φ r (fun i ↦ (v i).val bv fv)
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]
  case _ => simp [*]

lemma models_lMap (Φ : L₁ →ᵥ L₂) [Φ.Injective] (φ : Sentence L₁) :
    (s₁.extendStructure Φ).toStruc ⊧ φ.lMap Φ ↔ s₁.toStruc ⊧ φ := by
  simp [Semantics.Models, eval_lMap s₁ Φ]

end extendStructure

end Tarski.Structure

section lMap

lemma lMap_models_lMap_iff {L₁ : Language.{u}} {L₂ : Language.{v}} (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    {T : Theory L₁} {φ : Sentence L₁} :
    T.lMap Φ ⊨[Tarski.Struc.{w, v} L₂] φ.lMap Φ ↔ T ⊨[Tarski.Struc.{w, u} L₁] φ := by
  constructor
  · intro h s₁ hs₁
    refine (Tarski.Structure.extendStructure.models_lMap s₁.struc Φ φ).mp <| h ?_
    suffices ∀ σ ∈ T, (Tarski.Structure.extendStructure Φ s₁.struc).toStruc ⊧ σ.lMap Φ by
      simpa [Semantics.modelsSet_iff, Theory.lMap, Semantics.models]
    intro σ hσ
    exact (Tarski.Structure.extendStructure.models_lMap s₁.struc Φ σ).mpr (hs₁.models _ hσ)
  · exact lMap_models_lMap

lemma satisfiable_lMap {L₁ : Language.{u}} {L₂ : Language.{v}} (Φ : L₁ →ᵥ L₂) [Φ.Injective]
    {T : Theory L₁} (s : Semantics.Satisfiable (Tarski.Struc.{w, u} L₁) T) :
    Semantics.Satisfiable (Tarski.Struc.{w, v} L₂) (T.lMap Φ) := by
  rcases s with ⟨⟨M, i, s⟩, hM⟩
  exact ⟨⟨M, i, s.extendStructure Φ⟩, by
    have : ∀ φ ∈ T, (Tarski.Structure.extendStructure Φ s).toStruc ⊧ φ.lMap Φ :=
      fun φ hφ ↦ (Tarski.Structure.extendStructure.models_lMap s Φ φ).mpr (hM.models _ hφ)
    simpa [Theory.lMap] using this⟩

end lMap

end FirstOrder

end FFL
