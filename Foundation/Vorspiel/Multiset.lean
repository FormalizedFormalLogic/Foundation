module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.Group.Multiset

@[expose] public section

namespace Multiset

variable {α β : Type*}

/-- Function to avoid reducing `{a} + s` to `a ::ₘ s` -/
def atom (a : α) : Multiset α := {a}

/-- `⦃x, y, z, ...⦄` notation for `kpair` -/
syntax "⦃" term,* "⦄" : term

macro_rules
  | `(⦃$terms:term,*, $term:term⦄) => `(⦃$terms,*⦄ + atom $term)
  | `(⦃$term:term⦄) => `(atom $term)
  | `(⦃⦄) => `(0)

@[app_unexpander atom]
meta def pairUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $term) => `(⦃$term⦄)
  | _ => throw ()

@[simp] lemma atom_ne_zero (a : α) : ⦃a⦄ ≠ 0 := by simp [atom]

@[simp] lemma zero_ne_atom (a : α) : 0 ≠ ⦃a⦄ := by simp [atom]

lemma atom_eq_singleton (a : α) : ⦃a⦄ = {a} := rfl

@[simp] lemma sum_eq_zero_iff {ι : Type*} [Fintype ι] {f : ι → Multiset α} :
    (∑ i, f i) = 0 ↔ ∀ i, f i = 0 := by
  constructor
  · intro h i
    apply eq_zero_iff_forall_notMem.mpr
    intro a ha
    have : a ∈ ∑ j, f j := mem_sum.mpr ⟨i, Finset.mem_univ i, ha⟩
    simp [h] at this
  · intro h
    simp [h]

@[simp] lemma add_eq_zero_iff {s t : Multiset α} : s + t = 0 ↔ s = 0 ∧ t = 0 := by
  constructor
  · intro h
    exact ⟨le_zero.mp <| h ▸ le_add_right s t, le_zero.mp <| h ▸ le_add_left t s⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma add_atom_eq_cons (a : α) (s : Multiset α) : s + ⦃a⦄ = a ::ₘ s :=
  (add_comm s ⦃a⦄).trans (singleton_add a s)

@[simp] lemma mem_atom_iff {a b : α} : a ∈ ⦃b⦄ ↔ a = b := by simp [atom_eq_singleton]

@[simp] lemma atom_le_iff {a : α} {s : Multiset α} : ⦃a⦄ ≤ s ↔ a ∈ s := by simp [atom_eq_singleton]

@[simp] lemma atom_subset_iff {a : α} {s : Multiset α} : ⦃a⦄ ⊆ s ↔ a ∈ s := by
  simp [atom_eq_singleton]

@[simp] lemma map_atom (f : α → β) (a : α) : ⦃a⦄.map f = ⦃f a⦄ := by
  simp [atom_eq_singleton]

/-- Universal membership over a sum splits into the two summands. This is a routine
property of multiset membership. -/
@[simp] lemma forall_mem_add {p : α → Prop} {s t : Multiset α} :
    (∀ a ∈ s + t, p a) ↔ (∀ a ∈ s, p a) ∧ ∀ a ∈ t, p a := by
  simp only [mem_add, or_imp, forall_and]

/-- Universal membership over an atom reduces to its unique member. This is a routine
property of multiset membership. -/
@[simp] lemma forall_mem_atom {p : α → Prop} {a : α} : (∀ b ∈ ⦃a⦄, p b) ↔ p a := by
  simp only [mem_atom_iff, forall_eq]

/-- After filtering out `a`, adjoining `f a` recovers every mapped member.
This is a routine technical property of multiset membership. -/
lemma add_map_subset_map_filter_add_atom [DecidableEq α]
    (s : Multiset α) (t : Multiset β) (f : α → β) (a : α) :
    t + s.map f ⊆ (s.filter (· ≠ a)).map f + ⦃f a⦄ + t := by
  intro b hb
  rcases mem_add.mp hb with hb | hb
  · exact mem_add.mpr (Or.inr hb)
  · obtain ⟨c, hc, rfl⟩ := mem_map.mp hb
    by_cases h : c = a
    · subst c
      exact mem_add.mpr <| Or.inl <| mem_add.mpr <| Or.inr <| by simp
    · exact mem_add.mpr <| Or.inl <| mem_add.mpr <| Or.inl <|
        mem_map.mpr ⟨c, mem_filter.mpr ⟨hc, h⟩, rfl⟩

lemma map_subset_iff {s₁ s₂ : Multiset α} (f : α → β) (hf : Function.Injective f) :
    map f s₁ ⊆ map f s₂ ↔ s₁ ⊆ s₂ := by
  constructor
  · intro h a ha
    obtain ⟨a', ha', heq⟩ : ∃ a' ∈ s₂, f a' = f a := by simpa using h (mem_map_of_mem f ha)
    exact hf heq ▸ ha'
  · exact map_subset_map

inductive Traversal {α : Type*} : Multiset α → Type _ where
  | zero : Traversal 0
  | succ {s : Multiset α} (a : α) : Traversal s → Traversal (s + ⦃a⦄)

namespace Traversal

def cast {s t : Multiset α} (h : s = t) : Traversal s → Traversal t := fun t ↦ h ▸ t

def atom (a : α) : Traversal ⦃a⦄ := zero.succ a

def add {s₁ s₂ : Multiset α} (t₁ : Traversal s₁) (t₂ : Traversal s₂) : Traversal (s₁ + s₂) :=
  match t₂ with
  |     zero => t₁.cast (by simp)
  | succ a t => (add t₁ t).succ a |>.cast (by abel)

def sum : {k : ℕ} → {s : Fin k → Multiset α} → ((i : Fin k) → Traversal (s i)) →
    Traversal (∑ i, s i)
  |     0, _, _ => zero.cast (by simp)
  | _ + 1, s, t => ((t 0).add (sum fun i ↦ t i.succ)).cast (Fin.sum_univ_succ s).symm

def toList {s : Multiset α} : Traversal s → List α
  |     zero => []
  | succ a t => a :: t.toList

lemma toList_cast {s t : Multiset α} (h : s = t) (u : Traversal s) :
    (u.cast h).toList = u.toList := by
  cases h
  rfl

@[simp] lemma coe_toList {s : Multiset α} (t : Traversal s) : (t.toList : Multiset α) = s :=
  match t with
  |     zero => rfl
  | succ a t => by
    simp [toList, coe_toList t, add_atom_eq_cons, ←Multiset.cons_coe]

@[simp] lemma mem_toList {s : Multiset α} (t : Traversal s) {a : α} : a ∈ t.toList ↔ a ∈ s := by
  rw [← mem_coe, coe_toList]

def ofList : (l : List α) → Traversal (l : Multiset α)
  |     [] => zero
  | a :: t => (ofList t).succ a |>.cast (by simp [add_atom_eq_cons, ←Multiset.cons_coe])

lemma toList_ofList (l : List α) : (ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (cast _ (succ a (ofList l))).toList = _
    rw [toList_cast]
    exact congrArg (List.cons a) ih

private lemma cast_cast {s t u : Multiset α} (d : Traversal s) (h : s = t) (h' : t = u) :
    (d.cast h).cast h' = d.cast (h.trans h') := by
  cases h
  cases h'
  rfl

private lemma cast_succ {s t : Multiset α} (d : Traversal s) (a : α) (h : s = t) :
    (d.succ a).cast (congrArg (· + ⦃a⦄) h) = (d.cast h).succ a := by
  cases h
  rfl

-- Unfold traversal indices when transporting the list reconstruction.
set_option backward.isDefEq.respectTransparency false in
lemma ofList_toList {s : Multiset α} (t : Traversal s) :
    (ofList t.toList).cast (by simp) = t := by
  induction t with
  | zero => rfl
  | succ a t ih =>
    simp only [toList, ofList]
    rw [cast_cast]
    exact (cast_succ (ofList t.toList) a t.coe_toList).trans (congrArg (succ a) ih)

def equiv {s : Multiset α} : Traversal s ≃ {l : List α // (l : Multiset α) = s} where
  toFun t := ⟨t.toList, by simp⟩
  invFun l := ofList l.val |>.cast (by simp [l.property])
  left_inv t := ofList_toList t
  right_inv s := Subtype.ext <| by simp [toList_cast, toList_ofList]

/-- Construct a traversal after applying a function to every element. -/
def map (f : α → β) {s : Multiset α} (t : Traversal s) : Traversal (s.map f) :=
  (ofList (t.toList.map f)).cast (by
    simpa only [Multiset.map_coe] using congrArg (Multiset.map f) t.coe_toList)

/-- Construct a traversal of the elements satisfying a decidable predicate. -/
def filter (p : α → Prop) [DecidablePred p] {s : Multiset α} (t : Traversal s) :
    Traversal (s.filter p) :=
  (ofList (t.toList.filter p)).cast (by
    simpa only [Multiset.filter_coe] using congrArg (Multiset.filter p) t.coe_toList)

/-- Construct a traversal of the defined values of a partial function. -/
def filterMap (f : α → Option β) {s : Multiset α} (t : Traversal s) : Traversal (s.filterMap f) :=
  (ofList (t.toList.filterMap f)).cast (by
    simpa only [Multiset.filterMap_coe] using congrArg (Multiset.filterMap f) t.coe_toList)

/-- Construct a traversal after removing one occurrence of an element. -/
def erase [DecidableEq α] (a : α) {s : Multiset α} (t : Traversal s) :
    Traversal (s.erase a) :=
  (ofList (t.toList.erase a)).cast (by
    simpa only [Multiset.coe_erase] using congrArg (fun u ↦ u.erase a) t.coe_toList)

/-- Remove the distinguished occurrence from a traversal of an adjoined atom. -/
def remove [DecidableEq α] {a : α} {s : Multiset α}
    (t : Traversal (s + ⦃a⦄)) : Traversal s :=
  (erase a t).cast (by
    rw [atom_eq_singleton, erase_add_right_pos s (mem_singleton_self a), erase_singleton, add_zero])

/-- Constructively extract a preimage from a mapped traversal. -/
def getPreimage [DecidableEq β] {f : α → β} {s : Multiset α}
    (t : Traversal s) {b : β} (h : b ∈ s.map f) :
    {a : α // a ∈ s ∧ f a = b} := by
  have hex : ∃ a ∈ t.toList, f a = b :=
    mem_map.mp (show b ∈ Multiset.map f (t.toList : Multiset α) by rwa [t.coe_toList])
  let w := List.chooseX (fun a ↦ f a = b) t.toList hex
  exact ⟨w.val, (congrArg (w.val ∈ ·) t.coe_toList).mp (mem_coe.mpr w.property.1), w.property.2⟩

noncomputable instance inhabited {s : Multiset α} : Inhabited (Traversal s) :=
  ⟨ofList (s.toList) |>.cast (by simp)⟩

end Traversal

end Multiset
