module

public import Foundation.FirstOrder.SetTheory.BST.BST
public import Foundation.FirstOrder.SetTheory.Definability.Bounded

/-!
# Bounded definability over basic set theory

These closure properties use extensionality to turn bounded membership predicates into
definable graphs and to substitute bounded functions into formulas.
-/

@[expose] public section

namespace FFL.FirstOrder

variable {V : Type*} [SetStructure V]

namespace Bounding.HierarchySymbol

open SetTheory

variable {ℌ : ℬ[∈, ℒₛₑₜ].HierarchySymbol}

namespace ExtDefinableFunction

lemma toDefinableFunction [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]
    {k} {f : (Fin k → V) → V} (h : 𝚺ᴸ₀.ExtDefinableFunction f)
    (t : SetTheorySemiterm V k) (hb : ∀ v, f v ⊆ t.val v id) :
    𝚺ᴸ₀.DefinableFunction f := by
  have h₁ : 𝚺ᴸ₀.Definable fun w : Fin (k + 2) → V ↦
      w 0 ∈ f (fun j ↦ w j.succ.succ) :=
    Definable.retraction h (0 :> fun j ↦ j.succ.succ)
  have h₂ : 𝚺ᴸ₀.Definable fun w : Fin (k + 2) → V ↦ w 0 ∈ w 1 :=
    Definable.retraction (DefinableRel.mem (ℌ := 𝚺ᴸ₀)) ![0, 1]
  have h₃ := Definable.lévy_ball (P := fun v x ↦ x ∈ f (v ·.succ)) h₁
    (#0 : SetTheorySemiterm V (k + 1))
  have h₄ := Definable.lévy_ball (P := fun v x ↦ x ∈ f (v ·.succ) → x ∈ v 0)
    (h₁.of_zero.imp h₂) (Rew.bShift t)
  apply (h₃.and h₄).of_iff
  intro v
  simp only [Semiterm.val_bvar, Semiterm.val_bShift']
  constructor
  · intro hv
    simp [hv]
  · intro hv
    apply SetTheory.mem_ext
    intro x
    exact ⟨hv.1 x, fun hx ↦ hv.2 x (hb _ x hx) hx⟩

end ExtDefinableFunction

lemma _root_.FFL.FirstOrder.SetTheory.DefinableBoundedFunction.toDefinableFunction
    [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]
    {k} {f : (Fin k → V) → V} (hf : DefinableBoundedFunction f) :
    𝚺ᴸ₀.DefinableFunction f := by
  obtain ⟨t, ht⟩ := hf.1.bounded
  exact hf.2.toDefinableFunction t ht

namespace Definable

variable {k n : ℕ}
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]

private lemma bounded_rel {a : ℕ} (r : (ℒₛₑₜ).Rel a)
    (ts : Fin a → SetTheorySemiterm V n)
    {f : Fin n → (Fin k → V) → V} (hf : ∀ i, DefinableBoundedFunction (f i)) :
    𝚺ᴸ₀.Definable fun v ↦ (Semiformula.rel r ts).Eval (f · v) id := by
  have h_eq {f g : (Fin k → V) → V}
      (hf : DefinableBoundedFunction f) (hg : DefinableBoundedFunction g) :
      𝚺ᴸ₀.Definable fun v ↦ f v = g v :=
    ((lévy_ball_mem (ℌ := 𝚺ᴸ₀) hf (P := fun v x ↦ x ∈ g v) hg.2).and
      (lévy_ball_mem (ℌ := 𝚺ᴸ₀) hg (P := fun v x ↦ x ∈ f v) hf.2)).of_iff
      fun _ ↦ subset_antisymm_iff.symm
  have h_mem {f g : (Fin k → V) → V}
      (hf : DefinableBoundedFunction f) (hg : DefinableBoundedFunction g) :
      𝚺ᴸ₀.Definable fun v ↦ f v ∈ g v :=
    (lévy_bexs_mem (ℌ := 𝚺ᴸ₀) hg (P := fun v x ↦ x = f v)
      hf.toDefinableFunction).of_iff fun _ ↦ by simp
  cases r with
  | eq =>
    exact h_eq (DefinableBoundedFunction.term (ts 0) hf)
      (DefinableBoundedFunction.term (ts 1) hf)
  | mem =>
    exact h_mem (DefinableBoundedFunction.term (ts 0) hf)
      (DefinableBoundedFunction.term (ts 1) hf)

private lemma zero_substitution_closure {n} {φ : SetTheorySemiformula V n}
    (hφ : ℬ[∈, ℒₛₑₜ].Closure φ) {f : Fin n → (Fin k → V) → V}
    (hf : ∀ i, DefinableBoundedFunction (f i)) :
    𝚺ᴸ₀.Definable fun v ↦ φ.Eval (f · v) id := by
  have h_eval_cons {n k} (φ : SetTheorySemiformula V (n + 1))
      (f : Fin n → (Fin k → V) → V) (v : Fin (k + 1) → V) :
      φ.Eval (((· 0) :> fun j w ↦ f j (w ·.succ)) · v) id =
        φ.Eval (v 0 :> fun i ↦ f i (v ·.succ)) id := by
    apply congrArg (fun e ↦ φ.Eval e id)
    ext i
    cases i using Fin.cases <;> rfl
  induction hφ generalizing k with
  | verum | falsum => simp
  | rel r ts => exact bounded_rel r ts hf
  | nrel r ts =>
    simpa using (bounded_rel r ts hf).notSigma.of_zero (ℌ := 𝚺ᴸ₀)
  | and _ _ ihp ihq => exact (ihp hf).and (ihq hf)
  | or _ _ ihp ihq => exact (ihp hf).or (ihq hf)
  | @ball n₁ R φ t hR ht hφ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    simpa using lévy_ball_mem (ℌ := 𝚺ᴸ₀)
      (DefinableBoundedFunction.term (k := k) (n := n₁) t (f := f) hf)
      (P := fun v x ↦ φ.Eval (x :> fun i ↦ f i v) id)
      ((ih (DefinableBoundedFunction.cons hf)).of_iff fun v ↦
        iff_of_eq (h_eval_cons φ f v).symm)
  | @bexs n₁ R φ t hR ht hφ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    simpa using lévy_bexs_mem (ℌ := 𝚺ᴸ₀)
      (DefinableBoundedFunction.term (k := k) (n := n₁) t (f := f) hf)
      (P := fun v x ↦ φ.Eval (x :> fun i ↦ f i v) id)
      ((ih (DefinableBoundedFunction.cons hf)).of_iff fun v ↦
        iff_of_eq (h_eval_cons φ f v).symm)

variable {P : (Fin k → V) → Prop}

lemma lévy_bounded_substitution {l} {f : Fin k → (Fin l → V) → V}
    (hP : ℌ.Definable P) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.Definable fun z ↦ P (f · z) := by
  obtain ⟨Γ, m⟩ := ℌ
  cases m with
  | zero =>
    have hP₀ : 𝚺ᴸ₀.Definable P := .of_zero hP
    obtain ⟨φ, hφ⟩ := hP₀
    exact .of_zero <| (zero_substitution_closure
      (Hierarchy.zero_iff_bounded.mp φ.sigma_prop) hf).of_iff fun v ↦ hφ.iff.symm
  | succ m => exact hP.substitution fun i ↦ .of_zero (hf i).toDefinableFunction

lemma lévy_bounded_comp₁ {k} {P : V → Prop} {f : (Fin k → V) → V}
    [hP : ℌ.DefinablePred P]
    (hf : DefinableBoundedFunction f) :
    ℌ.Definable fun v ↦ P (f v) :=
  hP.lévy_bounded_substitution (f := ![f]) (by simp [*])

lemma lévy_bounded_comp₂ {k} {R : V → V → Prop} {f₁ f₂ : (Fin k → V) → V}
    [hR : ℌ.DefinableRel R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) :=
  hR.lévy_bounded_substitution (f := ![f₁, f₂])
    (by simp [Fin.forall_fin_succ, *])

lemma lévy_bounded_comp₃ {k} {R : V → V → V → Prop}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    [hR : ℌ.DefinableRel₃ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) :=
  hR.lévy_bounded_substitution (f := ![f₁, f₂, f₃])
    (by simp [Fin.forall_fin_succ, *])

lemma lévy_bounded_comp₄ {k} {R : V → V → V → V → Prop}
    {f₁ f₂ f₃ f₄ : (Fin k → V) → V} [hR : ℌ.DefinableRel₄ R]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) (hf₄ : DefinableBoundedFunction f₄) :
    ℌ.Definable fun v ↦ R (f₁ v) (f₂ v) (f₃ v) (f₄ v) :=
  hR.lévy_bounded_substitution (f := ![f₁, f₂, f₃, f₄])
    (by simp [Fin.forall_fin_succ, *])

lemma lévy_bounded_substitution_mem {l}
    {F : (Fin k → V) → V} {g : (Fin l → V) → V} {f : Fin k → (Fin l → V) → V}
    (hF : ℌ.ExtDefinableFunction F) (hg : DefinableBoundedFunction g)
    (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.Definable fun v : Fin l → V ↦ g v ∈ F (f · v) := by
  have h₁ : ∀ i, DefinableBoundedFunction ((g :> f) i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact hg
    | succ i => exact hf i
  simpa [ExtDefinableFunction] using hF.lévy_bounded_substitution (f := g :> f) h₁

lemma lévy_bounded_comp₀_mem {k} {C : V} {g : (Fin k → V) → V}
    [hC : ℌ.ExtDefinableFunction₀ C]
    (hg : DefinableBoundedFunction g) :
    ℌ.Definable fun v ↦ g v ∈ C := by
  simpa [ExtDefinableFunction₀, ExtDefinableFunction] using
    lévy_bounded_substitution_mem (ℌ := ℌ) (F := fun _ : Fin 0 → V ↦ C)
      (g := g) (f := fun i ↦ i.elim0) hC hg (by intro i; exact i.elim0)

lemma lévy_bounded_comp₁_mem {k} {F : V → V} {g f : (Fin k → V) → V}
    [hF : ℌ.ExtDefinableFunction₁ F]
    (hg : DefinableBoundedFunction g) (hf : DefinableBoundedFunction f) :
    ℌ.Definable fun v ↦ g v ∈ F (f v) := by
  simpa [ExtDefinableFunction₁, ExtDefinableFunction] using
    lévy_bounded_substitution_mem (ℌ := ℌ) (F := fun v : Fin 1 → V ↦ F (v 0))
      (g := g) (f := ![f]) hF hg (by simp [*])

lemma lévy_bounded_comp₂_mem {k} {F : V → V → V} {g f₁ f₂ : (Fin k → V) → V}
    [hF : ℌ.ExtDefinableFunction₂ F]
    (hg : DefinableBoundedFunction g) (hf₁ : DefinableBoundedFunction f₁)
    (hf₂ : DefinableBoundedFunction f₂) :
    ℌ.Definable fun v ↦ g v ∈ F (f₁ v) (f₂ v) := by
  simpa [ExtDefinableFunction₂, ExtDefinableFunction] using
    lévy_bounded_substitution_mem (ℌ := ℌ)
      (F := fun v : Fin 2 → V ↦ F (v 0) (v 1)) (g := g) (f := ![f₁, f₂])
      hF hg (by simp [Fin.forall_fin_succ, *])

lemma lévy_bounded_comp₃_mem {k} {F : V → V → V → V} {g f₁ f₂ f₃ : (Fin k → V) → V}
    [hF : ℌ.ExtDefinableFunction₃ F]
    (hg : DefinableBoundedFunction g) (hf₁ : DefinableBoundedFunction f₁)
    (hf₂ : DefinableBoundedFunction f₂) (hf₃ : DefinableBoundedFunction f₃) :
    ℌ.Definable fun v ↦ g v ∈ F (f₁ v) (f₂ v) (f₃ v) := by
  simpa [ExtDefinableFunction₃, ExtDefinableFunction] using
    lévy_bounded_substitution_mem (ℌ := ℌ)
      (F := fun v : Fin 3 → V ↦ F (v 0) (v 1) (v 2)) (g := g)
      (f := ![f₁, f₂, f₃]) hF hg (by simp [Fin.forall_fin_succ, *])

end Definable

variable {k l : ℕ}
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]

lemma DefinableFunction.lévy_bounded_comp {k} {F : (Fin l → V) → V}
    {f : Fin l → (Fin k → V) → V}
    (hF : ℌ.DefinableFunction F) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.DefinableFunction (fun v ↦ F (f · v)) := by
  simpa using
    hF.lévy_bounded_substitution
      (f := (· 0) :> fun i w ↦ f i (w ·.succ)) (DefinableBoundedFunction.cons hf)

lemma DefinableFunction₁.lévy_bounded_comp {k} {F : V → V} {f : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₁ F) (hf : DefinableBoundedFunction f) :
    ℌ.DefinableFunction (fun v ↦ F (f v)) :=
  DefinableFunction.lévy_bounded_comp hF (f := ![f]) (by simp [*])

lemma DefinableFunction₂.lévy_bounded_comp {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₂ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    ℌ.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableFunction.lévy_bounded_comp hF (f := ![f₁, f₂])
    (by simp [Fin.forall_fin_succ, *])

lemma DefinableFunction₃.lévy_bounded_comp {k} {F : V → V → V → V}
    {f₁ f₂ f₃ : (Fin k → V) → V}
    (hF : ℌ.DefinableFunction₃ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    ℌ.DefinableFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableFunction.lévy_bounded_comp hF (f := ![f₁, f₂, f₃])
    (by simp [Fin.forall_fin_succ, *])

lemma ExtDefinableFunction.lévy_bounded_comp {F : (Fin l → V) → V}
    {f : Fin l → (Fin k → V) → V}
    (hF : ℌ.ExtDefinableFunction F) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    ℌ.ExtDefinableFunction (fun v ↦ F (f · v)) := by
  simpa using
    hF.lévy_bounded_substitution
      (f := (· 0) :> fun i w ↦ f i (w ·.succ)) (DefinableBoundedFunction.cons hf)

end Bounding.HierarchySymbol

namespace SetTheory

open Bounding.HierarchySymbol

variable {k : ℕ}
variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧]

lemma DefinableBoundedFunction.comp {l} {F : (Fin l → V) → V}
    {f : Fin l → (Fin k → V) → V}
    (hF : DefinableBoundedFunction F) (hf : ∀ i, DefinableBoundedFunction (f i)) :
    DefinableBoundedFunction (fun v ↦ F (f · v)) :=
  ⟨hF.1.comp (fun i ↦ (hf i).1), hF.2.lévy_bounded_comp hf⟩

lemma DefinableBoundedFunction₁.comp {k} {F : V → V} {f : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₁ F) (hf : DefinableBoundedFunction f) :
    DefinableBoundedFunction (fun v ↦ F (f v)) := by
  have hs : ∀ i, DefinableBoundedFunction (![f] i) := by simp [hf]
  exact DefinableBoundedFunction.comp hF hs

lemma DefinableBoundedFunction₂.comp {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₂ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v)) := by
  have hs : ∀ i, DefinableBoundedFunction (![f₁, f₂] i) := by
    simp [Fin.forall_fin_succ, hf₁, hf₂]
  exact DefinableBoundedFunction.comp hF hs

lemma DefinableBoundedFunction₃.comp {k} {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    (hF : DefinableBoundedFunction₃ F)
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) := by
  have hs : ∀ i, DefinableBoundedFunction (![f₁, f₂, f₃] i) := by
    simp [Fin.forall_fin_succ, hf₁, hf₂, hf₃]
  exact DefinableBoundedFunction.comp hF hs

lemma DefinableBoundedFunction.comp₁ {k} {F : V → V} {f : (Fin k → V) → V}
    [hFb : Bounded₁ F] [hFd : 𝚺ᴸ₀.ExtDefinableFunction₁ F]
    (hf : DefinableBoundedFunction f) :
    DefinableBoundedFunction (fun v ↦ F (f v)) := DefinableBoundedFunction₁.comp ⟨hFb, hFd⟩ hf

lemma DefinableBoundedFunction.comp₂ {k} {F : V → V → V} {f₁ f₂ : (Fin k → V) → V}
    [hFb : Bounded₂ F] [hFd : 𝚺ᴸ₀.ExtDefinableFunction₂ F]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v)) :=
  DefinableBoundedFunction₂.comp ⟨hFb, hFd⟩ hf₁ hf₂

lemma DefinableBoundedFunction.comp₃ {k} {F : V → V → V → V} {f₁ f₂ f₃ : (Fin k → V) → V}
    [hFb : Bounded₃ F] [hFd : 𝚺ᴸ₀.ExtDefinableFunction₃ F]
    (hf₁ : DefinableBoundedFunction f₁) (hf₂ : DefinableBoundedFunction f₂)
    (hf₃ : DefinableBoundedFunction f₃) :
    DefinableBoundedFunction (fun v ↦ F (f₁ v) (f₂ v) (f₃ v)) :=
  DefinableBoundedFunction₃.comp ⟨hFb, hFd⟩ hf₁ hf₂ hf₃

section

attribute [aesop 4 (rule_sets := [Definability]) safe]
  Definable.lévy_bounded_comp₀_mem
  Definable.lévy_bounded_comp₁_mem
  Definable.lévy_bounded_comp₂_mem
  Definable.lévy_bounded_comp₃_mem

attribute [aesop 5 (rule_sets := [Definability]) safe]
  DefinableBoundedFunction.comp₁
  DefinableBoundedFunction.comp₂
  DefinableBoundedFunction.comp₃

attribute [aesop 6 (rule_sets := [Definability]) safe]
  Definable.lévy_bounded_comp₁
  Definable.lévy_bounded_comp₂
  Definable.lévy_bounded_comp₃
  Definable.lévy_bounded_comp₄

attribute [aesop 8 (rule_sets := [Definability]) safe]
  Definable.lévy_ball_mem
  Definable.lévy_bexs_mem

section test

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] in
example (c : V) : DefinableBoundedFunction (fun _ : Fin 0 → V ↦ c) := by definability

example : DefinableBoundedFunction₂ (fun x _ : V ↦ x) := by definability

example {f : V → V} [h : 𝚺ᴸ₀.ExtDefinableFunction₁ f] :
    𝚺ᴸ₀.DefinableRel (fun x y : V ↦ ∃ z ∈ x, x ∈ y ↔ z ∈ f x) := by
  have h₁ : 𝚫ᴸ₀.Definable fun w : Fin 3 → V ↦ w 1 ∈ w 2 := Definable.lévy_mem 1 2
  have h₂ : 𝚫ᴸ₀.Definable fun w : Fin 3 → V ↦ w 0 ∈ f (w 1) :=
    (Definable.of_zero h).retraction ![0, 1]
  have h₃ : 𝚺ᴸ₀.Definable fun w : Fin 3 → V ↦ w 1 ∈ w 2 ↔ w 0 ∈ f (w 1) :=
    .biconditional h₁ h₂
  simpa using (Definable.lévy_bexsCons h₃ (#0 : SetTheorySemiterm V 2))

example {ex : V → V} [h : 𝚫ᴸ₁.DefinableFunction₁ ex] :
    𝚺ᴸ₁.DefinableRel (fun x y : V ↦ ∃ z, x ∈ y ↔ ex (ex (ex (ex x))) = z) := by
  definability

example {ex : V → V} [h : 𝚺ᴸ₁.DefinableFunction₁ ex] :
    𝚺ᴸ₁.DefinableRel (fun x y : V ↦ ∀ z ∈ ex y, x ∈ y ↔ ex (ex x) = z) := by
  definability

end test

end

end SetTheory

end FFL.FirstOrder
