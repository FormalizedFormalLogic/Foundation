module

public import Foundation.FirstOrder.SetTheory.Basic.Model
public import Foundation.FirstOrder.SetTheory.Definability.Definable

/-!
# Bounded definability in a bounding hierarchy

These routine closure properties adapt the arithmetic bounded-definability API to
subset-bounded functions with bounded membership predicates.
-/

@[expose] public section

namespace FFL.FirstOrder

open scoped FFL.FirstOrder.SetTheory

variable {V : Type*} [SetStructure V]

namespace SetTheory

variable {k l : ℕ}

class Bounded (f : (Fin k → V) → V) : Prop where
  bounded : ∃ t : SetTheorySemiterm V k, ∀ v, f v ⊆ t.val v id

abbrev Bounded₁ (f : V → V) : Prop :=
  Bounded (fun v : Fin 1 → V ↦ f (v 0))

abbrev Bounded₂ (f : V → V → V) : Prop :=
  Bounded (fun v : Fin 2 → V ↦ f (v 0) (v 1))

abbrev Bounded₃ (f : V → V → V → V) : Prop :=
  Bounded (fun v : Fin 3 → V ↦ f (v 0) (v 1) (v 2))

namespace Bounded

@[simp] lemma var (i : Fin k) : Bounded (fun v : Fin k → V ↦ v i) :=
  ⟨#i, by simp⟩

@[simp] lemma const (c : V) : Bounded (fun _ : Fin k → V ↦ c) :=
  ⟨&c, by simp⟩

lemma retraction {f : (Fin k → V) → V} (hf : Bounded f) (e : Fin k → Fin l) :
    Bounded (fun v ↦ f (fun i ↦ v (e i))) := by
  obtain ⟨t, ht⟩ := hf.bounded
  exact ⟨Rew.subst (fun i ↦ #(e i)) t,
    by intro v; simpa [Semiterm.val_substs, Function.comp_def] using ht (fun i ↦ v (e i))⟩

lemma comp {f : (Fin l → V) → V} {g : Fin l → (Fin k → V) → V}
    (hf : Bounded f) (hg : ∀ i, Bounded (g i)) :
    Bounded (fun v ↦ f (g · v)) := by
  obtain ⟨t, ht⟩ := hf.bounded
  cases t with
  | bvar i =>
    obtain ⟨s, hs⟩ := (hg i).bounded
    exact ⟨s, fun v ↦ subset_trans (ht (g · v)) (hs v)⟩
  | fvar c => exact ⟨&c, fun v ↦ by simpa using ht (g · v)⟩
  | func r ts => exact r.elim

end Bounded

def DefinableBoundedFunction {k} (f : (Fin k → V) → V) :=
  Bounded f ∧ 𝚺ᴸ₀.ExtDefinableFunction f

abbrev DefinableBoundedFunction₁ (f : V → V) : Prop :=
  DefinableBoundedFunction (k := 1) (fun v => f (v 0))

abbrev DefinableBoundedFunction₂ (f : V → V → V) : Prop :=
  DefinableBoundedFunction (k := 2) (fun v => f (v 0) (v 1))

abbrev DefinableBoundedFunction₃ (f : V → V → V → V) : Prop :=
  DefinableBoundedFunction (k := 3) (fun v => f (v 0) (v 1) (v 2))

lemma DefinableBoundedFunction.bounded {f : (Fin k → V) → V} (h : DefinableBoundedFunction f) :
    Bounded f := h.1

lemma DefinableBoundedFunction₁.bounded {f : V → V} (h : DefinableBoundedFunction₁ f) :
    Bounded₁ f := h.1

lemma DefinableBoundedFunction₂.bounded {f : V → V → V} (h : DefinableBoundedFunction₂ f) :
    Bounded₂ f := h.1

lemma DefinableBoundedFunction₃.bounded {f : V → V → V → V} (h : DefinableBoundedFunction₃ f) :
    Bounded₃ f := h.1

variable {ℌ : ℬ[∈, ℒₛₑₜ].HierarchySymbol}

lemma DefinableBoundedFunction.definable {f : (Fin k → V) → V} (h : DefinableBoundedFunction f) :
    ℌ.ExtDefinableFunction f := .of_zero h.2

lemma DefinableBoundedFunction₁.definable {f : V → V} (h : DefinableBoundedFunction₁ f) :
    ℌ.ExtDefinableFunction (fun v : Fin 1 → V ↦ f (v 0)) := .of_zero h.2

lemma DefinableBoundedFunction₂.definable {f : V → V → V} (h : DefinableBoundedFunction₂ f) :
    ℌ.ExtDefinableFunction (fun v : Fin 2 → V ↦ f (v 0) (v 1)) := .of_zero h.2

lemma DefinableBoundedFunction₃.definable {f : V → V → V → V} (h : DefinableBoundedFunction₃ f) :
    ℌ.ExtDefinableFunction (fun v : Fin 3 → V ↦ f (v 0) (v 1) (v 2)) := .of_zero h.2

namespace DefinableBoundedFunction

@[simp, definability] lemma var (i : Fin k) :
    DefinableBoundedFunction (fun v : Fin k → V ↦ v i) :=
  ⟨Bounded.var i, inferInstance⟩

@[simp, definability] lemma const (c : V) :
    DefinableBoundedFunction (fun _ : Fin k → V ↦ c) :=
  ⟨Bounded.const c,
    ⟨.mkSigma “#0 ∈ &c” (.of_open (by simp)), by intro v; simp⟩⟩

lemma retraction {f : (Fin k → V) → V} (hf : DefinableBoundedFunction f)
    (e : Fin k → Fin l) : DefinableBoundedFunction (fun v ↦ f (fun i ↦ v (e i))) :=
  ⟨hf.1.retraction e, hf.2.retraction e⟩

lemma cons {n} {f : Fin n → (Fin k → V) → V}
    (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ∀ i, DefinableBoundedFunction (((· 0) :> fun j w ↦ f j (w ·.succ)) i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact var 0
  | succ i => exact retraction (hf i) Fin.succ

lemma term {n} (t : SetTheorySemiterm V n) {f : Fin n → (Fin k → V) → V}
    (hf : ∀ i, DefinableBoundedFunction (f i)) :
    DefinableBoundedFunction (fun v ↦ t.val (f · v) id) := by
  cases t with
  | bvar i => exact hf i
  | fvar c => exact const c
  | func r ts => exact r.elim

end DefinableBoundedFunction

end SetTheory

namespace Bounding.HierarchySymbol

open SetTheory

variable {ℌ : ℬ[∈, ℒₛₑₜ].HierarchySymbol}

namespace Definable

lemma lévy_ball_mem {k} {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∀ x ∈ f v, P v x := by
  obtain ⟨t, hi⟩ := hf.1.bounded
  have h₁ : ℌ.Definable fun v ↦ ∀ x ∈ t.val v id, x ∈ f v → P v x := by
    simpa using (Definable.imp (.of_zero hf.2) h).lévy_ball t
  exact h₁.of_iff fun v ↦ by
    constructor
    · intro h x _ hx; exact h x hx
    · intro h x hx; exact h x (hi v x hx) hx

lemma lévy_bexs_mem {k} {P : (Fin k → V) → V → Prop} {f : (Fin k → V) → V}
    (hf : DefinableBoundedFunction f) (h : ℌ.Definable fun w ↦ P (w ·.succ) (w 0)) :
    ℌ.Definable fun v ↦ ∃ x ∈ f v, P v x := by
  obtain ⟨t, hi⟩ := hf.1.bounded
  have h₁ : ℌ.Definable fun v ↦ ∃ x ∈ t.val v id, x ∈ f v ∧ P v x := by
    simpa using (Definable.and (.of_zero hf.2) h).lévy_bexs t
  exact h₁.of_iff fun v ↦ by
    constructor
    · rintro ⟨x, hx, hP⟩; exact ⟨x, hi v x hx, hx, hP⟩
    · rintro ⟨x, _, hx, hP⟩; exact ⟨x, hx, hP⟩

end Definable

end Bounding.HierarchySymbol

end FFL.FirstOrder
