module

public import Mathlib.Order.PFilter
public import Mathlib.Data.Set.Countable

@[expose] public section

namespace DirectedOn

variable {α : Type*} {r : α → α → Prop}

private lemma vector_le {n : ℕ} (tr : IsTrans α r) {s : Set α} (hs : s.Nonempty)
    (h : DirectedOn r s) (v : Fin n → α) (hv : ∀ i, v i ∈ s) :
    ∃ z ∈ s, ∀ i, r (v i) z :=
  match n with
  | 0     => by
    obtain ⟨x, hx⟩ := hs
    exact ⟨x, hx, finZeroElim⟩
  | n + 1 => by
    obtain ⟨x, hx, hr⟩ := h.vector_le tr hs (fun i ↦ v i.succ) fun i ↦ hv i.succ
    obtain ⟨z, hz, hrxz, hrz⟩ := h x hx (v 0) (hv 0)
    exact ⟨z, hz, Fin.cases hrz fun i ↦ tr.trans _ _ _ (hr i) hrxz⟩

lemma fintype_colimit {ι : Type*} [Finite ι] (tr : IsTrans α r)
    {s : Set α} (hs : s.Nonempty) (h : DirectedOn r s) (v : ι → α) (hv : ∀ i, v i ∈ s) :
    ∃ z ∈ s, ∀ i, r (v i) z := by
  have : Fintype ι := Fintype.ofFinite ι
  let f : Fin (Fintype.card ι) → α := fun x ↦ v ((Fintype.equivFin ι).symm x)
  obtain ⟨z, hzs, hz⟩ := vector_le tr hs h f (by simp [f, hv])
  exact ⟨z, hzs, fun i ↦ by simpa [f] using hz ((Fintype.equivFin ι) i)⟩

end DirectedOn

namespace Order

variable {α : Type*} [Preorder α]

/-! ### Compatibility and incompatibility -/

def IsCompatiblePair (a b : α) : Prop := ∃ c, c ≤ a ∧ c ≤ b

scoped infix:50 " ‖ " => IsCompatiblePair

@[simp, refl] protected lemma IsCompatiblePair.refl (a : α) : a ‖ a := ⟨a, by simp⟩

@[symm] protected lemma IsCompatiblePair.symm_iff {a b : α} : a ‖ b ↔ b ‖ a := by
  constructor <;> exact fun ⟨c, h₁, h₂⟩ ↦ ⟨c, h₂, h₁⟩

alias ⟨IsCompatiblePair.symm, _⟩ := IsCompatiblePair.symm_iff

@[grind <-] lemma IsCompatiblePair.of_le {a b : α} (h : a ≤ b) : a ‖ b := ⟨a, by simp [h]⟩

def IsIncompatiblePair (a b : α) : Prop := ¬(a ‖ b)

scoped infix:50 " ⟂ " => IsIncompatiblePair

lemma isIncompatiblePair_iff {a b : α} : a ⟂ b ↔ ∀ c ≤ a, ¬c ≤ b := by
  simp [IsIncompatiblePair, IsCompatiblePair]

@[simp] lemma IsIncompatiblePair.antirefl (a : α) : ¬(a ⟂ a) := by simp [IsIncompatiblePair]

lemma IsIncompatiblePair.symm_iff {a b : α} : a ⟂ b ↔ b ⟂ a := by
  contrapose; simpa [IsIncompatiblePair] using IsCompatiblePair.symm_iff

alias ⟨IsIncompatiblePair.symm, _⟩ := IsIncompatiblePair.symm_iff

lemma IsIncompatiblePair.lower {a a' b b' : α} (h : a ⟂ b) (ha'a : a' ≤ a) (hb'b : b' ≤ b) :
    a' ⟂ b' := by
  rintro ⟨c, hca, hcb⟩
  exact h ⟨c, le_trans hca ha'a, le_trans hcb hb'b⟩

@[simp, grind =] lemma not_isCompatiblePair_iff_isIncompatiblePair {a b : α} :
    ¬(a ‖ b) ↔ a ⟂ b := Iff.rfl

@[simp, grind =] lemma not_isIncompatiblePair_iff_isCompatiblePair {a b : α} :
    ¬(a ⟂ b) ↔ a ‖ b := by
  simp [IsIncompatiblePair, IsCompatiblePair]

/-! ### Density -/

def IsDense (s : Set α) : Prop := ∀ p, ∃ q ≤ p, q ∈ s

def IsDenseBelow (s : Set α) (a : α) : Prop := ∀ p ≤ a, ∃ q ≤ p, q ∈ s

variable (α)

@[ext] structure DenseSet where
  set : Set α
  is_dense : IsDense set

variable {α}

namespace DenseSet

instance : SetLike (DenseSet α) α where
  coe s := s.set
  coe_injective s t e := by ext; simp_all

noncomputable def choose (d : DenseSet α) (a : α) : α := (d.is_dense a).choose

@[simp] lemma choose_le (d : DenseSet α) (a : α) : d.choose a ≤ a := (d.is_dense a).choose_spec.1

@[simp] lemma choose_mem (d : DenseSet α) (a : α) : d.choose a ∈ d := (d.is_dense a).choose_spec.2

end DenseSet

namespace PFilter

def ofDescendingChain (s : ℕ → α) (hs : ∀ i j, i ≤ j → s i ≥ s j) : PFilter α :=
  IsPFilter.toPFilter <| Order.IsPFilter.of_def (F := {x | ∃ i, s i ≤ x})
    ⟨s 0, 0, by rfl⟩
    (by rintro x₁ ⟨i₁, h₁⟩ x₂ ⟨i₂, h₂⟩
        wlog hi : i₁ ≤ i₂
        · rcases this s hs x₂ i₂ h₂ x₁ i₁ h₁ (Nat.le_of_not_ge hi) with ⟨z, hz⟩
          exact ⟨z, hz.1, hz.2.2, hz.2.1⟩
        exact ⟨s i₂, ⟨i₂, by rfl⟩, le_trans (hs i₁ i₂ hi) h₁, by simp [h₂]⟩)
    (by rintro x y hxy ⟨i, hix⟩
        exact ⟨i, le_trans hix hxy⟩)

@[simp] lemma mem_descendingChain_iff (s : ℕ → α) (hs : ∀ i j, i ≤ j → s i ≥ s j) (x : α) :
    x ∈ ofDescendingChain s hs ↔ ∃ i, s i ≤ x := Iff.rfl

class IsGeneric (F : PFilter α) (𝓓 : Set (DenseSet α)) where
  isGeneric : ∀ d ∈ 𝓓, ∃ a ∈ F, a ∈ d

@[simp] instance IsGeneric.empty (F : PFilter α) : F.IsGeneric ∅ := ⟨by simp⟩

theorem exists_genericFilter_of_countable
    (𝓓 : Set (DenseSet α)) (ctb : Set.Countable 𝓓) (a : α) :
    ∃ G : PFilter α, G.IsGeneric 𝓓 ∧ a ∈ G := by
  rcases 𝓓.eq_empty_or_nonempty with emp | emp
  · exact ⟨principal a, by simp [emp], by simp⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → 𝓓, Function.Surjective D := ctb.exists_surjective emp
  let s (n : ℕ) : α := n.rec a fun i ↦ (D i).val.choose
  have hs : ∀ i j, i ≤ j → s i ≥ s j := fun i j hij ↦
    Nat.rel_of_forall_rel_succ_of_le (f := s) (· ≥ ·) (by simp [s]) hij
  use ofDescendingChain s hs
  constructor
  · constructor
    intro d hd
    obtain ⟨i, hi⟩ := hD ⟨d, hd⟩
    exact ⟨s (i + 1), ⟨i + 1, le_rfl⟩, by simp [s, hi]⟩
  · exact ⟨0, le_rfl⟩

end PFilter

end Order
