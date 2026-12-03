module

public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.SetTheory.Constructible.ElementaryCollapse
public import Foundation.FirstOrder.SetTheory.Constructible.LevyCore
public import Foundation.FirstOrder.SetTheory.Provability.LocalRecursion
public import Foundation.FirstOrder.SetTheory.Regularity.Hierarchy

/-!
# Set Language Expanded with Unary Predicate and Relations

## References

- [Jec03, Chapter 13]
- [Sch14, Chapter 2]
-/

@[expose] public section

local macro "zdef" : tactic =>
  `(tactic| aesop (config := { terminal := true, useDefaultSimpSet := false })
    (rule_sets := [Definability]))

/-! ### SetLanguageWithRelations -/

namespace FFL.FirstOrder.Language
section

/-- Expand the pure membership language by a family of relation symbols.
There are no new functions, hence every term remains a variable. -/
@[reducible] def setWithRelations (E : ℕ → Type) : Language where
  Func := Language.Set.Func
  Rel n := Language.Set.Rel n ⊕ E n

instance (E : ℕ → Type) : (setWithRelations E).Relational := ⟨fun _ ↦
  inferInstanceAs (IsEmpty Empty)⟩

instance (E : ℕ → Type) [∀ n, DecidableEq (E n)] : (setWithRelations E).DecidableEq :=
  ⟨fun _ ↦ inferInstanceAs (DecidableEq Empty), fun n ↦
    inferInstanceAs (DecidableEq (Set.Rel n ⊕ E n))⟩

instance (E : ℕ → Type) [∀ n, Encodable (E n)] : (setWithRelations E).Encodable :=
  ⟨fun _ ↦ inferInstanceAs (Encodable Empty), fun n ↦ inferInstanceAs (Encodable (Set.Rel n ⊕ E n))⟩

instance (E : ℕ → Type) : (setWithRelations E).Eq := ⟨Sum.inl Set.Rel.eq⟩
instance (E : ℕ → Type) : (setWithRelations E).Mem := ⟨Sum.inl Set.Rel.mem⟩

/-- The pure-language inclusion does not relabel variables. -/
def toSetWithRelations (E : ℕ → Type) : ℒₛₑₜ →ᵥ setWithRelations E :=
  ⟨id, Sum.inl⟩

/-- One distinguished predicate of arity r; empty at all other arities. -/
abbrev SingleSetRelation (r n : ℕ) := PLift (r = n)

def singleSetRelationSymbol (r : ℕ) : (setWithRelations (SingleSetRelation r)).Rel r :=
  Sum.inr ⟨rfl⟩

end
end FFL.FirstOrder.Language

/-! ### SetExpansionCollection -/

namespace FFL.FirstOrder.SetTheory
section
variable {E : ℕ → Type} {V : Type*} [SetStructure V] [Nonempty V]
local notation "L" => Language.setWithRelations E

omit [Nonempty V] in
/-- Transfer a pure definition, with its actual parameters unchanged, to
an expansion whose reduct is the given membership structure. -/
theorem definable_in_setExpansion [s : Tarski.Structure L V]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    {k : ℕ} {P : (Fin k → V) → Prop} (h : Language.Definable ℒₛₑₜ P) : Language.Definable L P := by
  obtain ⟨φ, hφ⟩ := h.definable
  refine ⟨φ.lMap (Language.toSetWithRelations E), fun e ↦ ?_⟩
  rw [Semiformula.eval_lMap, hred]
  exact hφ e

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A class of ordinals has a least member as soon as its traces on
ordinal successors are sets. It need not be definable in the pure language. -/
theorem exists_least_ordinal_of_set_traces (P : V → Prop)
    (hsep : ∀ β : V, IsOrdinal β → ∃ B : V, ∀ ξ : V, ξ ∈ B ↔ ξ ∈ succ β ∧ P ξ)
    (hex : ∃ α : V, IsOrdinal α ∧ P α) :
    ∃ α : V, IsOrdinal α ∧ P α ∧ ∀ ξ : V, IsOrdinal ξ → P ξ → α ⊆ ξ := by
  obtain ⟨β, hβ, hP⟩ := hex
  obtain ⟨B, hB⟩ := hsep β hβ
  have hβB := (hB β).mpr ⟨mem_succ_self _, hP⟩
  obtain ⟨α, ⟨hα, hαB⟩, hMin⟩ := exists_mem_minimal_of_definable
    (fun ξ : V ↦ IsOrdinal ξ ∧ ξ ∈ B)
    (IsOrdinal.definable.and ⟨“#0 ∈ &B”, fun _ ↦ Iff.rfl⟩) ⟨β, hβ, hβB⟩
  have hle : ∀ ξ : V, IsOrdinal ξ → ξ ∈ B → α ⊆ ξ := by
    intro ξ hξ hξB
    let := hα
    let := hξ
    rcases IsOrdinal.subset_or_supset (α := α) (β := ξ) with h | h
    · exact h
    · by_cases hEq : ξ = α
      · exact hEq ▸ subset_refl α
      · exact (hMin ξ (IsOrdinal.mem_of_ssubset ⟨h, hEq⟩) ⟨hξ, hξB⟩).elim
  refine ⟨α, hα, ((hB α).mp hαB).2, fun ξ hξ hx ↦ ?_⟩
  let := hβ
  let := hξ
  rcases IsOrdinal.subset_or_supset (α := β) (β := ξ) with h | h
  · exact subset_trans (hle β hβ hβB) h
  · exact hle ξ hξ ((hB ξ).mpr ⟨mem_succ_iff.mpr (IsOrdinal.subset_iff.mp h), hx⟩)

/-- Collection for classes definable in an expanded language. The two
schema operations below are for the expansion, not for all external predicates.
No zdef of the new symbols in the reduct, nor any choice, is needed. -/
theorem collection_rank_bound_in_setExpansion [s : Tarski.Structure L V] [Tarski.Structure.Eq L V]
    (hred : s.lMap (Language.toSetWithRelations E) = standardStructure V)
    (sepE : ∀ (P : V → Prop), (L-predicate[V] P) → ∀ A : V,
      ∃ B : V, ∀ x : V, x ∈ B ↔ x ∈ A ∧ P x)
    (repE : ∀ (Q : V → V → Prop), (L-relation[V] Q) → (∀ x, ∃! y, Q x y) →
      ∀ A : V, ∃ B : V, ∀ y : V, y ∈ B ↔ ∃ x ∈ A, Q x y)
    (R : V → V → Prop) (hR : L-relation[V] R) (A : V) :
    ∃ γ : V, IsOrdinal γ ∧ ∀ x ∈ A, (∃ y : V, R x y) → ∃ y ∈ cumulativeHierarchy γ, R x y := by
  let := hR
  let : L-function₁[V] rank := definable_in_setExpansion hred rank.definable
  let : L-predicate[V] IsOrdinal := definable_in_setExpansion hred (by infer_instance)
  let : L-relation[V] (fun a b : V ↦ a ⊆ b) := definable_in_setExpansion hred (by zdef)
  let W (x α : V) := ∃ y : V, R x y ∧ rank y = α
  have hW : L-relation[V] W := by unfold W; zdef
  let Q (x α : V) := IsOrdinal α ∧ ((W x α ∧ ∀ β : V, IsOrdinal β → W x β → α ⊆ β) ∨
    ((¬ ∃ y : V, R x y) ∧ α = (∅ : V)))
  have hQ : L-relation[V] Q := by unfold Q; zdef
  have hleast (x : V) (hx : ∃ y : V, R x y) :=
    exists_least_ordinal_of_set_traces (W x) (fun β _ ↦ sepE (W x) (by zdef) (succ β))
      (let ⟨y, hy⟩ := hx; ⟨rank y, rank_isOrdinal y, y, hy, rfl⟩)
  have hfun (x : V) : ∃! α : V, Q x α := by
    by_cases hx : ∃ y : V, R x y
    · obtain ⟨α, ho, hw, hl⟩ := hleast x hx
      refine ⟨α, ⟨ho, .inl ⟨hw, hl⟩⟩, fun β hb ↦ ?_⟩
      rcases hb.2 with ⟨hbW, hbL⟩ | ⟨hn, _⟩
      · exact subset_antisymm (hbL α ho hw) (hl β hb.1 hbW)
      · exact (hn hx).elim
    · refine ⟨∅, ⟨by infer_instance, .inr ⟨hx, rfl⟩⟩, fun β hb ↦ ?_⟩
      rcases hb.2 with ⟨⟨y, hy, _⟩, _⟩ | ⟨_, he⟩
      · exact (hx ⟨y, hy⟩).elim
      · exact he
  obtain ⟨S, hS⟩ := repE Q hQ hfun A
  have hOrd : IsOrdinal (⋃ˢ S) := IsOrdinal.sUnion (fun α ha ↦ by
    obtain ⟨x, _, h⟩ := (hS α).mp ha
    exact h.1)
  refine ⟨succ (⋃ˢ S), hOrd.succ, fun x hA hx ↦ ?_⟩
  obtain ⟨α, ho, hw, hl⟩ := hleast x hx
  have hmem := (hS α).mpr ⟨x, hA, ho, .inl ⟨hw, hl⟩⟩
  obtain ⟨y, hy, hr⟩ := hw
  refine ⟨y, ?_, hy⟩
  rw [cumulativeHierarchy_succ hOrd, mem_power_iff, subset_cumulativeHierarchy_iff_rank_le hOrd, hr]
  exact subset_sUnion_of_mem hmem

end
end FFL.FirstOrder.SetTheory

/-! ### SetLanguageWithPred -/

namespace FFL.FirstOrder.SetTheory
section

/-- The first-order language of set theory expanded by one unary predicate symbol
intended to interpret membership in a distinguished parameter set `A`. -/
abbrev ℒₛₑₜP : Language := Language.setWithRelations (Language.SingleSetRelation 1)

/-- The distinguished unary predicate symbol of `ℒₛₑₜP`. -/
def setPredRel : (ℒₛₑₜP).Rel 1 := Language.singleSetRelationSymbol 1

/-- The pure-set inclusion `ℒₛₑₜ →ᵥ ℒₛₑₜP`. -/
def toSetPred : ℒₛₑₜ →ᵥ ℒₛₑₜP := Language.toSetWithRelations (Language.SingleSetRelation 1)

/-- Forget the expanded language on a term (both languages are purely relational). -/
def forgetPredTerm {ξ : Type*} {n : ℕ} : Semiterm ℒₛₑₜP ξ n → Semiterm ℒₛₑₜ ξ n
  | #i => #i
  | &a => &a
  | .func f _ => Empty.elim f

@[simp] theorem forgetPredTerm_bvar {ξ : Type*} {n : ℕ} (i : Fin n) :
    forgetPredTerm (#i : Semiterm ℒₛₑₜP ξ n) = #i := rfl

@[simp] theorem forgetPredTerm_fvar {ξ : Type*} {n : ℕ} (a : ξ) :
    forgetPredTerm (&a : Semiterm ℒₛₑₜP ξ n) = &a := rfl

@[simp] theorem forgetPredTerm_lMap {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜ ξ n) :
    forgetPredTerm (Semiterm.lMap toSetPred t) = t := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

/-- Universal membership-bounded quantification in `ℒₛₑₜP`. -/
def predMembershipBall {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 1)) : Semiformula ℒₛₑₜP ξ n :=
  ∀¹ (Semiformula.nrel (Sum.inl Language.Set.Rel.mem) ![#0, Rew.bShift t] ⋎ φ)

/-- Existential membership-bounded quantification in `ℒₛₑₜP`. -/
def predMembershipBex {ξ : Type*} {n : ℕ} (t : Semiterm ℒₛₑₜP ξ n)
    (φ : Semiformula ℒₛₑₜP ξ (n + 1)) : Semiformula ℒₛₑₜP ξ n :=
  ∃¹ (Semiformula.rel (Sum.inl Language.Set.Rel.mem) ![#0, Rew.bShift t] ⋏ φ)

@[simp] theorem rew_predMembershipBall {ξ ζ : Type*} {n m : ℕ}
    (σ : Rew ℒₛₑₜP ξ n ζ m) (t : Semiterm ℒₛₑₜP ξ n) (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    σ ▹ predMembershipBall t φ = predMembershipBall (σ t) (σ.q ▹ φ) := by
  simp [predMembershipBall]

@[simp] theorem rew_predMembershipBex {ξ ζ : Type*} {n m : ℕ}
    (σ : Rew ℒₛₑₜP ξ n ζ m) (t : Semiterm ℒₛₑₜP ξ n) (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    σ ▹ predMembershipBex t φ = predMembershipBex (σ t) (σ.q ▹ φ) := by
  simp [predMembershipBex]

/-- The membership-bounded (`Δ₀`) fragment of `ℒₛₑₜP`. -/
inductive IsPredMembershipBounded {ξ : Type*} : {n : ℕ} → Semiformula ℒₛₑₜP ξ n → Prop
  | verum {n : ℕ} : IsPredMembershipBounded (⊤ : Semiformula ℒₛₑₜP ξ n)
  | falsum {n : ℕ} : IsPredMembershipBounded (⊥ : Semiformula ℒₛₑₜP ξ n)
  | rel {n k : ℕ} (r : (ℒₛₑₜP).Rel k) (v : Fin k → Semiterm ℒₛₑₜP ξ n) :
      IsPredMembershipBounded (.rel r v)
  | nrel {n k : ℕ} (r : (ℒₛₑₜP).Rel k) (v : Fin k → Semiterm ℒₛₑₜP ξ n) :
      IsPredMembershipBounded (.nrel r v)
  | and {n : ℕ} {φ ψ : Semiformula ℒₛₑₜP ξ n} :
      IsPredMembershipBounded φ → IsPredMembershipBounded ψ → IsPredMembershipBounded (φ ⋏ ψ)
  | or {n : ℕ} {φ ψ : Semiformula ℒₛₑₜP ξ n} :
      IsPredMembershipBounded φ → IsPredMembershipBounded ψ → IsPredMembershipBounded (φ ⋎ ψ)
  | ball {n : ℕ} (t : Semiterm ℒₛₑₜP ξ n) {φ : Semiformula ℒₛₑₜP ξ (n + 1)} :
      IsPredMembershipBounded φ → IsPredMembershipBounded (predMembershipBall t φ)
  | bex {n : ℕ} (t : Semiterm ℒₛₑₜP ξ n) {φ : Semiformula ℒₛₑₜP ξ (n + 1)} :
      IsPredMembershipBounded φ → IsPredMembershipBounded (predMembershipBex t φ)

namespace IsPredMembershipBounded

theorem neg {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜP ξ n}
    (h : IsPredMembershipBounded φ) : IsPredMembershipBounded (∼ φ) := by
  induction h with
  | verum => exact .falsum
  | falsum => exact .verum
  | rel r v => exact .nrel r v
  | nrel r v => exact .rel r v
  | and _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | ball t _ ih => exact .bex t ih
  | bex t _ ih => exact .ball t ih

theorem imp {ξ : Type*} {n : ℕ} {φ ψ : Semiformula ℒₛₑₜP ξ n}
    (hφ : IsPredMembershipBounded φ) (hψ : IsPredMembershipBounded ψ) :
    IsPredMembershipBounded (φ 🡒 ψ) := .or hφ.neg hψ

theorem iff {ξ : Type*} {n : ℕ} {φ ψ : Semiformula ℒₛₑₜP ξ n}
    (hφ : IsPredMembershipBounded φ) (hψ : IsPredMembershipBounded ψ) :
    IsPredMembershipBounded (φ 🡘 ψ) := .and (hφ.imp hψ) (hψ.imp hφ)

theorem rew {ξ ζ : Type*} {n m : ℕ} {φ : Semiformula ℒₛₑₜP ξ n}
    (hφ : IsPredMembershipBounded φ) (σ : Rew ℒₛₑₜP ξ n ζ m) :
    IsPredMembershipBounded (σ ▹ φ) := by
  induction hφ generalizing m with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel r (σ ∘ v)
  | nrel r v => exact .nrel r (σ ∘ v)
  | and _ _ ihφ ihψ => exact .and (ihφ σ) (ihψ σ)
  | or _ _ ihφ ihψ => exact .or (ihφ σ) (ihψ σ)
  | ball t _ ih =>
    rw [rew_predMembershipBall]
    exact .ball (σ t) (ih σ.q)
  | bex t _ ih =>
    rw [rew_predMembershipBex]
    exact .bex (σ t) (ih σ.q)

theorem subst {ξ : Type*} {n m : ℕ} {φ : Semiformula ℒₛₑₜP ξ n}
    (hφ : IsPredMembershipBounded φ) (v : Fin n → Semiterm ℒₛₑₜP ξ m) :
    IsPredMembershipBounded (φ.subst v) := hφ.rew (Rew.subst v)

theorem bShift {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜP ξ n}
    (hφ : IsPredMembershipBounded φ) : IsPredMembershipBounded (Rew.bShift ▹ φ) :=
  hφ.rew Rew.bShift

theorem apply {ξ : Type*} {k n : ℕ} {φ : Semisentence ℒₛₑₜP k}
    (hφ : IsPredMembershipBounded φ) (v : Fin k → Semiterm ℒₛₑₜP ξ n) :
    IsPredMembershipBounded ((Rew.bind v Empty.elim) ▹ φ) :=
  hφ.rew (Rew.bind v Empty.elim)

end IsPredMembershipBounded

theorem IsMembershipBounded.lMap_toSetPred {ξ : Type*} {n : ℕ} {φ : Semiformula ℒₛₑₜ ξ n}
    (hφ : IsMembershipBounded φ) :
    IsPredMembershipBounded (Semiformula.lMap toSetPred φ) := by
  induction hφ with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel r v => exact .rel (toSetPred.rel r) (fun i ↦ Semiterm.lMap toSetPred (v i))
  | nrel r v => exact .nrel (toSetPred.rel r) (fun i ↦ Semiterm.lMap toSetPred (v i))
  | and _ _ ihφ ihψ => exact .and ihφ ihψ
  | or _ _ ihφ ihψ => exact .or ihφ ihψ
  | @ball _ t ψ _ ih =>
    have hEq : Semiformula.lMap toSetPred (membershipBall t ψ) =
        predMembershipBall (Semiterm.lMap toSetPred t) (Semiformula.lMap toSetPred ψ) := by
      simp [membershipBall, predMembershipBall, toSetPred, Language.toSetWithRelations,
        Semiterm.lMap_bShift]
    rw [hEq]
    exact .ball _ ih
  | @bex _ t ψ _ ih =>
    have hEq : Semiformula.lMap toSetPred (membershipBex t ψ) =
        predMembershipBex (Semiterm.lMap toSetPred t) (Semiformula.lMap toSetPred ψ) := by
      simp [membershipBex, predMembershipBex, toSetPred, Language.toSetWithRelations,
        Semiterm.lMap_bShift]
    rw [hEq]
    exact .bex _ ih

/-- Strict alternating Lévy normal form for `ℒₛₑₜP`. In particular,
`IsPredLevyNormal 𝚷 2 σ` means `σ` has the form `∀¹ ∃¹ φ` with `φ` bounded (`Δ₀`). -/
inductive IsPredLevyNormal {ξ : Type*} : Polarity → ℕ → {n : ℕ} → Semiformula ℒₛₑₜP ξ n → Prop
  | bounded (Γ : Polarity) {n : ℕ} {φ : Semiformula ℒₛₑₜP ξ n} :
      IsPredMembershipBounded φ → IsPredLevyNormal Γ 0 φ
  | sigma {s n : ℕ} {φ : Semiformula ℒₛₑₜP ξ (n + 1)} :
      IsPredLevyNormal 𝚷 s φ → IsPredLevyNormal 𝚺 (s + 1) (∃¹ φ)
  | pi {s n : ℕ} {φ : Semiformula ℒₛₑₜP ξ (n + 1)} :
      IsPredLevyNormal 𝚺 s φ → IsPredLevyNormal 𝚷 (s + 1) (∀¹ φ)

/-- Lift a term of `ℒₛₑₜP` to `ℒₛₑₜ` along a bound-variable reindexing `f : Fin n → Fin m`. -/
def liftPredTerm {ξ : Type*} {n m : ℕ} (f : Fin n → Fin m) :
    Semiterm ℒₛₑₜP ξ n → Semiterm ℒₛₑₜ ξ m
  | #i => #(f i)
  | &a => &a
  | .func fn _ => Empty.elim fn

/-- Translate an `ℒₛₑₜP`-formula to a pure `ℒₛₑₜ`-formula where bound variables are
reindexed by `f : Fin n → Fin m` and the unary predicate `P(t)` is replaced by `t ∈ p`
with unguarded quantifiers (exact when `p = A ∩ M ∈ M`). -/
def translatePredToSetUnrestricted {ξ : Type*} : {n m : ℕ} →
    (Fin n → Fin m) → Semiterm ℒₛₑₜ ξ m → Semiformula ℒₛₑₜP ξ n → Semiformula ℒₛₑₜ ξ m
  | _, _, _, _, ⊤ => ⊤
  | _, _, _, _, ⊥ => ⊥
  | _, _, f, _, .rel (Sum.inl r) v => .rel r (fun i ↦ liftPredTerm f (v i))
  | _, _, f, p, .rel (Sum.inr ⟨rfl⟩) v =>
      .rel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]
  | _, _, f, _, .nrel (Sum.inl r) v => .nrel r (fun i ↦ liftPredTerm f (v i))
  | _, _, f, p, .nrel (Sum.inr ⟨rfl⟩) v =>
      .nrel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]
  | _, _, f, p, φ ⋏ ψ =>
      translatePredToSetUnrestricted f p φ ⋏ translatePredToSetUnrestricted f p ψ
  | _, _, f, p, φ ⋎ ψ =>
      translatePredToSetUnrestricted f p φ ⋎ translatePredToSetUnrestricted f p ψ
  | _, _, f, p, ∀¹ φ =>
      ∀¹ translatePredToSetUnrestricted (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ
  | _, _, f, p, ∃¹ φ =>
      ∃¹ translatePredToSetUnrestricted (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ

/-- Translate an `ℒₛₑₜP`-formula to a pure `ℒₛₑₜ`-formula where bound variables are
reindexed by `f : Fin n → Fin m`, `P(t)` is replaced by `t ∈ p`, and quantifiers are
restricted to elements different from `p` (exact on `M ∪ {p}` when `p = A ∩ M ∉ M`). -/
def translatePredToSetGuarded {ξ : Type*} : {n m : ℕ} →
    (Fin n → Fin m) → Semiterm ℒₛₑₜ ξ m → Semiformula ℒₛₑₜP ξ n → Semiformula ℒₛₑₜ ξ m
  | _, _, _, _, ⊤ => ⊤
  | _, _, _, _, ⊥ => ⊥
  | _, _, f, _, .rel (Sum.inl r) v => .rel r (fun i ↦ liftPredTerm f (v i))
  | _, _, f, p, .rel (Sum.inr ⟨rfl⟩) v =>
      .rel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]
  | _, _, f, _, .nrel (Sum.inl r) v => .nrel r (fun i ↦ liftPredTerm f (v i))
  | _, _, f, p, .nrel (Sum.inr ⟨rfl⟩) v =>
      .nrel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]
  | _, _, f, p, φ ⋏ ψ =>
      translatePredToSetGuarded f p φ ⋏ translatePredToSetGuarded f p ψ
  | _, _, f, p, φ ⋎ ψ =>
      translatePredToSetGuarded f p φ ⋎ translatePredToSetGuarded f p ψ
  | _, _, f, p, ∀¹ φ =>
      ∀¹ (.rel Language.Set.Rel.eq ![#0, Rew.bShift p] ⋎
        translatePredToSetGuarded (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ)
  | _, _, f, p, ∃¹ φ =>
      ∃¹ (.nrel Language.Set.Rel.eq ![#0, Rew.bShift p] ⋏
        translatePredToSetGuarded (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ)

/-- Map a pure set term under an assignment of bound variables into `Option (Fin m)`
(where `none` stands for the adjoined point `s` and `some j` stands for `#j` in `M`). -/
def mapAdjoinedTerm {ξ : Type*} {n m : ℕ}
    (mapB : Fin n → Option (Fin m)) (isSF : ξ → Bool) :
    Semiterm ℒₛₑₜ ξ n → Option (Semiterm ℒₛₑₜP ξ m)
  | #i => (mapB i).map (fun j ↦ #j)
  | &a => if isSF a then none else some (&a)
  | .func f _ => Empty.elim f

/-- Helper eliminating an adjoined point `s` from an atomic `ℒₛₑₜ`-relation. -/
def eliminateAdjoinedRel {ξ : Type*} {n m k : ℕ}
    (mapB : Fin n → Option (Fin m)) (isSF : ξ → Bool) :
    (ℒₛₑₜ).Rel k → (Fin k → Semiterm ℒₛₑₜ ξ n) → Semiformula ℒₛₑₜP ξ m
  | Language.Set.Rel.eq, v =>
      match mapAdjoinedTerm mapB isSF (v 0), mapAdjoinedTerm mapB isSF (v 1) with
      | none, none => ⊤
      | none, some _ => ⊥
      | some _, none => ⊥
      | some t₀, some t₁ => .rel (Sum.inl Language.Set.Rel.eq) ![t₀, t₁]
  | Language.Set.Rel.mem, v =>
      match mapAdjoinedTerm mapB isSF (v 0), mapAdjoinedTerm mapB isSF (v 1) with
      | none, _ => ⊥
      | some t₀, none => .rel setPredRel ![t₀]
      | some t₀, some t₁ => .rel (Sum.inl Language.Set.Rel.mem) ![t₀, t₁]

/-- Eliminate one adjoined point `s = A ∩ M ∉ M` from an `ℒₛₑₜ`-formula over `M ∪ {s}`,
yielding an equivalent `ℒₛₑₜP`-formula over `(M, ∈, A ∩ M)`. Variables mapped to `none`
stand for `s`; variables mapped to `some j` map to `#j` ranging over `M`. -/
def eliminateAdjoinedPoint {ξ : Type*} : {n m : ℕ} →
    (Fin n → Option (Fin m)) → (ξ → Bool) → Semiformula ℒₛₑₜ ξ n → Semiformula ℒₛₑₜP ξ m
  | _, _, _, _, ⊤ => ⊤
  | _, _, _, _, ⊥ => ⊥
  | _, _, mapB, isSF, .rel r v => eliminateAdjoinedRel mapB isSF r v
  | _, _, mapB, isSF, .nrel r v => ∼ (eliminateAdjoinedRel mapB isSF r v)
  | _, _, mapB, isSF, φ ⋏ ψ =>
      eliminateAdjoinedPoint mapB isSF φ ⋏ eliminateAdjoinedPoint mapB isSF ψ
  | _, _, mapB, isSF, φ ⋎ ψ =>
      eliminateAdjoinedPoint mapB isSF φ ⋎ eliminateAdjoinedPoint mapB isSF ψ
  | _, _, mapB, isSF, ∀¹ φ =>
      eliminateAdjoinedPoint (Fin.cons none mapB) isSF φ ⋏
        (∀¹ (eliminateAdjoinedPoint (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) isSF φ))
  | _, _, mapB, isSF, ∃¹ φ =>
      eliminateAdjoinedPoint (Fin.cons none mapB) isSF φ ⋎
        (∃¹ (eliminateAdjoinedPoint (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) isSF φ))

section Semantics

variable {V : Type*} [SetStructure V]

/-- The ambient `ℒₛₑₜP`-structure on `V` interpreting the unary predicate as `x ∈ A`. -/
@[instance_reducible] def setWithPredStructure (A : V) : Tarski.Structure ℒₛₑₜP V where
  func := fun {_} f ↦ Empty.elim f
  rel := fun {k} r v ↦
    match k, r with
    | _, Sum.inl Language.Set.Rel.eq => v 0 = v 1
    | _, Sum.inl Language.Set.Rel.mem => v 0 ∈ v 1
    | _, Sum.inr ⟨rfl⟩ => v 0 ∈ A

/-- Ambient evaluation of an `ℒₛₑₜP`-formula with predicate `x ∈ A`. -/
def evalAmbientWithPred {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ n) : Prop :=
  Semiformula.Eval (s := setWithPredStructure A) e ε φ

/-- Relativized evaluation of an `ℒₛₑₜP`-formula over the set `(M, ∈, A ∩ M)`. -/
def evalInSetWithPred {ξ : Type*} : {n : ℕ} → (M A : V) →
    (Fin n → V) → (ξ → V) → Semiformula ℒₛₑₜP ξ n → Prop
  | _, _, _, _, _, ⊤ => True
  | _, _, _, _, _, ⊥ => False
  | _, _, A, e, ε, .rel r v =>
      (setWithPredStructure A).rel r
        (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (v i))
  | _, _, A, e, ε, .nrel r v =>
      ¬ (setWithPredStructure A).rel r
        (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (v i))
  | _, M, A, e, ε, φ ⋏ ψ =>
      evalInSetWithPred M A e ε φ ∧ evalInSetWithPred M A e ε ψ
  | _, M, A, e, ε, φ ⋎ ψ =>
      evalInSetWithPred M A e ε φ ∨ evalInSetWithPred M A e ε ψ
  | _, M, A, e, ε, ∀¹ φ => ∀ x ∈ M, evalInSetWithPred M A (x :> e) ε φ
  | _, M, A, e, ε, ∃¹ φ => ∃ x ∈ M, evalInSetWithPred M A (x :> e) ε φ

/-- Sentence satisfaction in the set structure `(M, ∈, A ∩ M)`. -/
def setWithPredModelsSentence (M A : V) (σ : Sentence ℒₛₑₜP) : Prop :=
  evalInSetWithPred M A ![] Empty.elim σ

theorem predTerm_val_eq_forget {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜP ξ n) :
    Semiterm.val (s := setWithPredStructure A) e ε t =
      (forgetPredTerm t).val e ε := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

theorem predTerm_val_lMap {ξ : Type*} {n : ℕ} (A : V) (e : Fin n → V) (ε : ξ → V)
    (t : Semiterm ℒₛₑₜ ξ n) :
    Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred t) =
      t.val e ε := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

theorem predTerm_val_mem {ξ : Type*} {n : ℕ} {M A : V} (t : Semiterm ℒₛₑₜP ξ n)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    Semiterm.val (s := setWithPredStructure A) e ε t ∈ M := by
  cases t with
  | bvar i => exact he i
  | fvar a => exact hε a
  | func f _ => exact Empty.elim f

theorem predTerm_val_map {ξ : Type*} {n : ℕ} (A B : V) (F : V → V)
    (t : Semiterm ℒₛₑₜP ξ n) (e : Fin n → V) (ε : ξ → V) :
    Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) t =
      F (Semiterm.val (s := setWithPredStructure A) e ε t) := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func f _ => exact Empty.elim f

theorem liftPredTerm_val {ξ : Type*} {n m : ℕ} (A : V) (f : Fin n → Fin m)
    (e : Fin m → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) :
    (liftPredTerm f t).val e ε =
      Semiterm.val (s := setWithPredStructure A) (e ∘ f) ε t := by
  cases t with
  | bvar _ => rfl
  | fvar _ => rfl
  | func fn _ => exact Empty.elim fn

@[simp] theorem evalInSetWithPred_verum {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSetWithPred M A e ε ⊤ ↔ True := Iff.rfl

@[simp] theorem evalInSetWithPred_falsum {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V) :
    evalInSetWithPred M A e ε ⊥ ↔ False := Iff.rfl

@[simp] theorem evalInSetWithPred_and {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (φ ⋏ ψ) ↔
      evalInSetWithPred M A e ε φ ∧ evalInSetWithPred M A e ε ψ := Iff.rfl

@[simp] theorem evalInSetWithPred_or {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (φ ⋎ ψ) ↔
      evalInSetWithPred M A e ε φ ∨ evalInSetWithPred M A e ε ψ := Iff.rfl

@[simp] theorem evalInSetWithPred_all {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    evalInSetWithPred M A e ε (∀¹ φ) ↔
      ∀ x ∈ M, evalInSetWithPred M A (x :> e) ε φ := Iff.rfl

@[simp] theorem evalInSetWithPred_exs {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    evalInSetWithPred M A e ε (∃¹ φ) ↔
      ∃ x ∈ M, evalInSetWithPred M A (x :> e) ε φ := Iff.rfl

@[simp] theorem evalInSetWithPred_neg {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (∼ φ) ↔ ¬ evalInSetWithPred M A e ε φ := by
  induction φ with
  | verum => exact iff_of_false False.elim (fun h ↦ h trivial)
  | falsum => exact iff_of_true trivial False.elim
  | rel r v => rfl
  | nrel r v =>
    change (setWithPredStructure A).rel r _ ↔ ¬ ¬ (setWithPredStructure A).rel r _
    exact not_not.symm
  | and φ ψ ihφ ihψ =>
    change (evalInSetWithPred M A e ε (∼ φ) ∨ evalInSetWithPred M A e ε (∼ ψ)) ↔
      ¬ (evalInSetWithPred M A e ε φ ∧ evalInSetWithPred M A e ε ψ)
    rw [ihφ e, ihψ e, not_and_or]
  | or φ ψ ihφ ihψ =>
    change (evalInSetWithPred M A e ε (∼ φ) ∧ evalInSetWithPred M A e ε (∼ ψ)) ↔
      ¬ (evalInSetWithPred M A e ε φ ∨ evalInSetWithPred M A e ε ψ)
    rw [ihφ e, ihψ e, not_or]
  | all φ ih =>
    change (∃ x ∈ M, evalInSetWithPred M A (x :> e) ε (∼ φ)) ↔
      ¬ (∀ x ∈ M, evalInSetWithPred M A (x :> e) ε φ)
    simp only [ih, not_forall, exists_prop]
  | exs φ ih =>
    change (∀ x ∈ M, evalInSetWithPred M A (x :> e) ε (∼ φ)) ↔
      ¬ (∃ x ∈ M, evalInSetWithPred M A (x :> e) ε φ)
    simp only [ih, not_exists, not_and]

@[simp] theorem evalInSetWithPred_imp {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (φ 🡒 ψ) ↔
      (evalInSetWithPred M A e ε φ → evalInSetWithPred M A e ε ψ) := by
  rw [Semiformula.imp_eq, evalInSetWithPred_or, evalInSetWithPred_neg, imp_iff_not_or]

@[simp] theorem evalInSetWithPred_iff {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V) (ε : ξ → V)
    (φ ψ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (φ 🡘 ψ) ↔
      (evalInSetWithPred M A e ε φ ↔ evalInSetWithPred M A e ε ψ) := by
  rw [Semiformula.iff_eq, evalInSetWithPred_and, evalInSetWithPred_or, evalInSetWithPred_or,
    evalInSetWithPred_neg, evalInSetWithPred_neg, ← imp_iff_not_or, ← imp_iff_not_or,
    ← iff_iff_implies_and_implies]

@[simp] theorem evalInSetWithPred_rel_eq {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (.rel (Sum.inl Language.Set.Rel.eq) ![t, u]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t =
        Semiterm.val (s := setWithPredStructure A) e ε u := Iff.rfl

@[simp] theorem evalInSetWithPred_rel_mem {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V)
    (ε : ξ → V) (t u : Semiterm ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (.rel (Sum.inl Language.Set.Rel.mem) ![t, u]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t ∈
        Semiterm.val (s := setWithPredStructure A) e ε u := Iff.rfl

@[simp] theorem evalInSetWithPred_rel_pred {ξ : Type*} {n : ℕ} (M A : V) (e : Fin n → V)
    (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (.rel setPredRel ![t]) ↔
      Semiterm.val (s := setWithPredStructure A) e ε t ∈ A := Iff.rfl

@[simp] theorem evalAmbientWithPred_predMembershipBall {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    evalAmbientWithPred A e ε (predMembershipBall t φ) ↔
      ∀ x ∈ Semiterm.val (s := setWithPredStructure A) e ε t,
        evalAmbientWithPred A (x :> e) ε φ := by
  have hRel (x y : V) :
      @Tarski.Structure.rel _ _ (setWithPredStructure A) 2 (Sum.inl .mem) ![x, y] ↔ x ∈ y := Iff.rfl
  simp [evalAmbientWithPred, predMembershipBall, Semiformula.eval_all, Semiformula.eval_nrel,
    hRel, Semiterm.val_bShift, ← imp_iff_not_or]

@[simp] theorem evalAmbientWithPred_predMembershipBex {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) (t : Semiterm ℒₛₑₜP ξ n) (φ : Semiformula ℒₛₑₜP ξ (n + 1)) :
    evalAmbientWithPred A e ε (predMembershipBex t φ) ↔
      ∃ x ∈ Semiterm.val (s := setWithPredStructure A) e ε t,
        evalAmbientWithPred A (x :> e) ε φ := by
  have hRel (x y : V) :
      @Tarski.Structure.rel _ _ (setWithPredStructure A) 2 (Sum.inl .mem) ![x, y] ↔ x ∈ y := Iff.rfl
  simp [evalAmbientWithPred, predMembershipBex, Semiformula.eval_ex, Semiformula.eval_rel,
    hRel, Semiterm.val_bShift]

@[simp] theorem evalAmbientWithPred_lMap {ξ : Type*} {n : ℕ} (A : V)
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    evalAmbientWithPred A e ε (Semiformula.lMap toSetPred φ) ↔
      Semiformula.Eval (M := V) e ε φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | eq =>
      change Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) =
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        (v 0).val e ε = (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
    | mem =>
      change Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) ∈
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        (v 0).val e ε ∈ (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
  | nrel r v =>
    cases r with
    | eq =>
      change ¬ Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) =
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        ¬ (v 0).val e ε = (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
    | mem =>
      change ¬ Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) ∈
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        ¬ (v 0).val e ε ∈ (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
  | and _ _ ihφ ihψ =>
    exact and_congr (ihφ e) (ihψ e)
  | or _ _ ihφ ihψ =>
    exact or_congr (ihφ e) (ihψ e)
  | all _ ih =>
    exact forall_congr' fun x ↦ ih (x :> e)
  | exs _ ih =>
    exact exists_congr fun x ↦ ih (x :> e)

@[simp] theorem evalInSetWithPred_lMap {ξ : Type*} {n : ℕ} (M A : V)
    (e : Fin n → V) (ε : ξ → V) (φ : Semiformula ℒₛₑₜ ξ n) :
    evalInSetWithPred M A e ε (Semiformula.lMap toSetPred φ) ↔
      evalInSet M e ε φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    rw [evalInSet_rel_iff]
    cases r with
    | eq =>
      change Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) =
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        (v 0).val e ε = (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
    | mem =>
      change Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) ∈
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        (v 0).val e ε ∈ (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
  | nrel r v =>
    rw [evalInSet_nrel_iff]
    cases r with
    | eq =>
      change ¬ Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) =
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        ¬ (v 0).val e ε = (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
    | mem =>
      change ¬ Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 0)) ∈
          Semiterm.val (s := setWithPredStructure A) e ε (Semiterm.lMap toSetPred (v 1)) ↔
        ¬ (v 0).val e ε ∈ (v 1).val e ε
      rw [predTerm_val_lMap, predTerm_val_lMap]
  | and φ ψ ihφ ihψ =>
    change (evalInSetWithPred M A e ε (Semiformula.lMap toSetPred φ) ∧
        evalInSetWithPred M A e ε (Semiformula.lMap toSetPred ψ)) ↔
      evalInSet M e ε (φ ⋏ ψ)
    rw [evalInSet_and_iff]
    exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ =>
    change (evalInSetWithPred M A e ε (Semiformula.lMap toSetPred φ) ∨
        evalInSetWithPred M A e ε (Semiformula.lMap toSetPred ψ)) ↔
      evalInSet M e ε (φ ⋎ ψ)
    rw [evalInSet_or_iff]
    exact or_congr (ihφ e) (ihψ e)
  | all φ ih =>
    change (∀ x ∈ M, evalInSetWithPred M A (x :> e) ε (Semiformula.lMap toSetPred φ)) ↔
      evalInSet M e ε (∀¹ φ)
    rw [evalInSet_all_iff]
    exact forall₂_congr fun x _ ↦ ih (x :> e)
  | exs φ ih =>
    change (∃ x ∈ M, evalInSetWithPred M A (x :> e) ε (Semiformula.lMap toSetPred φ)) ↔
      evalInSet M e ε (∃¹ φ)
    rw [evalInSet_exs_iff]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ ih (x :> e)

theorem evalInSetWithPred_rew {ξ ζ : Type*} {n m : ℕ} (M A : V)
    (σ : Rew ℒₛₑₜP ξ n ζ m) (e : Fin m → V) (ε : ζ → V) (φ : Semiformula ℒₛₑₜP ξ n) :
    evalInSetWithPred M A e ε (σ ▹ φ) ↔
      evalInSetWithPred M A
        (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #i))
        (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) φ := by
  induction φ generalizing m with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    simp only [Semiformula.rew_rel, evalInSetWithPred]
    have hval : (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ (v i))) =
        (fun i ↦ Semiterm.val (s := setWithPredStructure A)
          (fun j ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #j))
          (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) (v i)) := by
      funext i
      exact Semiterm.val_rew σ (v i)
    rw [hval]
  | nrel r v =>
    simp only [Semiformula.rew_nrel, evalInSetWithPred]
    have hval : (fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ (v i))) =
        (fun i ↦ Semiterm.val (s := setWithPredStructure A)
          (fun j ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #j))
          (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) (v i)) := by
      funext i
      exact Semiterm.val_rew σ (v i)
    rw [hval]
  | and _ _ ihφ ihψ =>
    exact and_congr (ihφ σ e) (ihψ σ e)
  | or _ _ ihφ ihψ =>
    exact or_congr (ihφ σ e) (ihψ σ e)
  | all φ ih =>
    change (∀ x ∈ M, evalInSetWithPred M A (x :> e) ε (σ.q ▹ φ)) ↔
      ∀ x ∈ M, evalInSetWithPred M A
        (x :> fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #i))
        (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) φ
    refine forall₂_congr fun x _ ↦ ?_
    rw [ih σ.q (x :> e)]
    have he : (fun i ↦ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (σ.q #i)) =
        (x :> fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Rew.q, Semiterm.val_bShift]
    have hε : (fun a ↦ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (σ.q &a)) =
        (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) := by
      funext a
      simp [Rew.q_fvar, Semiterm.val_bShift]
    rw [he, hε]
  | exs φ ih =>
    change (∃ x ∈ M, evalInSetWithPred M A (x :> e) ε (σ.q ▹ φ)) ↔
      ∃ x ∈ M, evalInSetWithPred M A
        (x :> fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #i))
        (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) φ
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [ih σ.q (x :> e)]
    have he : (fun i ↦ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (σ.q #i)) =
        (x :> fun i ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ #i)) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => simp [Rew.q, Semiterm.val_bShift]
    have hε : (fun a ↦ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (σ.q &a)) =
        (fun a ↦ Semiterm.val (s := setWithPredStructure A) e ε (σ &a)) := by
      funext a
      simp [Rew.q_fvar, Semiterm.val_bShift]
    rw [he, hε]

/-- Evaluation in `(M, ∈, A ∩ M)` depends on `A` only through `A ∩ M`. -/
theorem evalInSetWithPred_congr {ξ : Type*} {n : ℕ} {M A A' : V}
    (hTrace : ∀ x ∈ M, x ∈ A ↔ x ∈ A')
    (φ : Semiformula ℒₛₑₜP ξ n) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    evalInSetWithPred M A e ε φ ↔ evalInSetWithPred M A' e ε φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          Semiterm.val (s := setWithPredStructure A') e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A') e ε (v 1)
        simp only [predTerm_val_eq_forget]
      | mem =>
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          Semiterm.val (s := setWithPredStructure A') e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A') e ε (v 1)
        simp only [predTerm_val_eq_forget]
    | inr p =>
      cases p with
      | up h =>
        subst h
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈ A ↔
          Semiterm.val (s := setWithPredStructure A') e ε (v 0) ∈ A'
        have h0 : Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A') e ε (v 0) := by
          rw [predTerm_val_eq_forget, predTerm_val_eq_forget]
        rw [← h0]
        exact hTrace _ (predTerm_val_mem (v 0) e ε he hε)
  | nrel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          ¬ Semiterm.val (s := setWithPredStructure A') e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A') e ε (v 1)
        simp only [predTerm_val_eq_forget]
      | mem =>
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          ¬ Semiterm.val (s := setWithPredStructure A') e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A') e ε (v 1)
        simp only [predTerm_val_eq_forget]
    | inr p =>
      cases p with
      | up h =>
        subst h
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈ A ↔
          ¬ Semiterm.val (s := setWithPredStructure A') e ε (v 0) ∈ A'
        have h0 : Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A') e ε (v 0) := by
          rw [predTerm_val_eq_forget, predTerm_val_eq_forget]
        rw [← h0]
        exact not_congr (hTrace _ (predTerm_val_mem (v 0) e ε he hε))
  | and _ _ ihφ ihψ => exact and_congr (ihφ e he) (ihψ e he)
  | or _ _ ihφ ihψ => exact or_congr (ihφ e he) (ihψ e he)
  | all _ ih =>
    exact forall₂_congr fun x hx ↦ ih (x :> e) (fun i ↦ Fin.cases hx he i)
  | exs _ ih =>
    exact exists_congr fun x ↦ and_congr_right fun hx ↦ ih (x :> e) (fun i ↦ Fin.cases hx he i)

/-- `Δ₀`-absoluteness for `ℒₛₑₜP` over any transitive set `M`: bounded formulas with
parameters in `M` have the same truth value in `(M, ∈, A ∩ M)` and in `(V, ∈, A)`. -/
theorem IsPredMembershipBounded.evalInSetWithPred_iff {ξ : Type*} {n : ℕ} {M A : V}
    (hM : IsTransitive M) {φ : Semiformula ℒₛₑₜP ξ n} (hφ : IsPredMembershipBounded φ)
    (e : Fin n → V) (ε : ξ → V) (he : ∀ i, e i ∈ M) (hε : ∀ a, ε a ∈ M) :
    evalInSetWithPred M A e ε φ ↔ evalAmbientWithPred A e ε φ := by
  induction hφ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and _ _ ihφ ihψ => exact and_congr (ihφ e he) (ihψ e he)
  | or _ _ ihφ ihψ => exact or_congr (ihφ e he) (ihψ e he)
  | @ball _ t ψ _ ih =>
    rw [evalAmbientWithPred_predMembershipBall]
    change (∀ x ∈ M,
      ¬ x ∈ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (Rew.bShift t) ∨
        evalInSetWithPred M A (x :> e) ε ψ) ↔
      ∀ x ∈ Semiterm.val (s := setWithPredStructure A) e ε t,
        evalAmbientWithPred A (x :> e) ε ψ
    have htM : Semiterm.val (s := setWithPredStructure A) e ε t ∈ M :=
      predTerm_val_mem t e ε he hε
    constructor
    · intro h x hx
      have hxM : x ∈ M := hM.transitive _ htM x hx
      rcases h x hxM with hNot | hBody
      · exact False.elim (hNot (by simpa [Semiterm.val_bShift] using hx))
      · exact (ih (x :> e) (fun i ↦ Fin.cases hxM he i)).mp hBody
    · intro h x hxM
      by_cases hx : x ∈ Semiterm.val (s := setWithPredStructure A) e ε t
      · exact Or.inr ((ih (x :> e) (fun i ↦ Fin.cases hxM he i)).mpr (h x hx))
      · exact Or.inl (by simpa [Semiterm.val_bShift] using hx)
  | @bex _ t ψ _ ih =>
    rw [evalAmbientWithPred_predMembershipBex]
    change (∃ x ∈ M,
      x ∈ Semiterm.val (s := setWithPredStructure A) (x :> e) ε (Rew.bShift t) ∧
        evalInSetWithPred M A (x :> e) ε ψ) ↔
      ∃ x ∈ Semiterm.val (s := setWithPredStructure A) e ε t,
        evalAmbientWithPred A (x :> e) ε ψ
    have htM : Semiterm.val (s := setWithPredStructure A) e ε t ∈ M :=
      predTerm_val_mem t e ε he hε
    constructor
    · rintro ⟨x, hxM, hx, hBody⟩
      have hx' : x ∈ Semiterm.val (s := setWithPredStructure A) e ε t := by
        simpa [Semiterm.val_bShift] using hx
      exact ⟨x, hx', (ih (x :> e) (fun i ↦ Fin.cases hxM he i)).mp hBody⟩
    · rintro ⟨x, hx, hBody⟩
      have hxM : x ∈ M := hM.transitive _ htM x hx
      refine ⟨x, hxM, ?_, (ih (x :> e) (fun i ↦ Fin.cases hxM he i)).mpr hBody⟩
      simpa [Semiterm.val_bShift] using hx

/-- A membership isomorphism that also preserves membership in the distinguished
predicate preserves every `ℒₛₑₜP`-formula. -/
theorem IsClassMembershipIso.evalInSetWithPred_iff {ξ : Type*} {n : ℕ}
    {X Y A B : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (hPred : ∀ x ∈ X, x ∈ A ↔ F x ∈ B)
    (φ : Semiformula ℒₛₑₜP ξ n) (e : Fin n → V) (ε : ξ → V)
    (he : ∀ i, e i ∈ X) (hε : ∀ a, ε a ∈ X) :
    evalInSetWithPred X A e ε φ ↔ evalInSetWithPred Y B (F ∘ e) (F ∘ ε) φ := by
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) =
            Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 1)
        simp only [predTerm_val_map A B F]
        exact ⟨congrArg F, hF.injective _ (predTerm_val_mem (v 0) e ε he hε)
          _ (predTerm_val_mem (v 1) e ε he hε)⟩
      | mem =>
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) ∈
            Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 1)
        simp only [predTerm_val_map A B F]
        exact hF.mem_iff _ (predTerm_val_mem (v 0) e ε he hε)
          _ (predTerm_val_mem (v 1) e ε he hε)
    | inr p =>
      cases p with
      | up h =>
        subst h
        change Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈ A ↔
          Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) ∈ B
        simp only [predTerm_val_map A B F]
        exact hPred _ (predTerm_val_mem (v 0) e ε he hε)
  | nrel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) =
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          ¬ Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) =
            Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 1)
        simp only [predTerm_val_map A B F]
        exact not_congr ⟨congrArg F, hF.injective _ (predTerm_val_mem (v 0) e ε he hε)
          _ (predTerm_val_mem (v 1) e ε he hε)⟩
      | mem =>
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈
            Semiterm.val (s := setWithPredStructure A) e ε (v 1) ↔
          ¬ Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) ∈
            Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 1)
        simp only [predTerm_val_map A B F]
        exact not_congr (hF.mem_iff _ (predTerm_val_mem (v 0) e ε he hε)
          _ (predTerm_val_mem (v 1) e ε he hε))
    | inr p =>
      cases p with
      | up h =>
        subst h
        change ¬ Semiterm.val (s := setWithPredStructure A) e ε (v 0) ∈ A ↔
          ¬ Semiterm.val (s := setWithPredStructure B) (F ∘ e) (F ∘ ε) (v 0) ∈ B
        simp only [predTerm_val_map A B F]
        exact not_congr (hPred _ (predTerm_val_mem (v 0) e ε he hε))
  | and _ _ ihφ ihψ => exact and_congr (ihφ e he) (ihψ e he)
  | or _ _ ihφ ihψ => exact or_congr (ihφ e he) (ihψ e he)
  | all φ ih =>
    change (∀ x ∈ X, evalInSetWithPred X A (x :> e) ε φ) ↔
      ∀ y ∈ Y, evalInSetWithPred Y B (y :> F ∘ e) (F ∘ ε) φ
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := hF.onto y hy
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp (h x hx)
    · intro h x hx
      apply (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr
      simpa only [Matrix.comp_vecCons''] using h (F x) (hF.mapsTo x hx)
  | exs φ ih =>
    change (∃ x ∈ X, evalInSetWithPred X A (x :> e) ε φ) ↔
      ∃ y ∈ Y, evalInSetWithPred Y B (y :> F ∘ e) (F ∘ ε) φ
    constructor
    · rintro ⟨x, hx, hφ⟩
      refine ⟨F x, hF.mapsTo x hx, ?_⟩
      simpa only [Matrix.comp_vecCons''] using
        (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mp hφ
    · rintro ⟨y, hy, hφ⟩
      obtain ⟨x, hx, rfl⟩ := hF.onto y hy
      refine ⟨x, hx, (ih (x :> e) (fun i ↦ Fin.cases hx he i)).mpr ?_⟩
      simpa only [Matrix.comp_vecCons''] using hφ

theorem IsClassMembershipIso.setWithPredModelsSentence_iff
    {X Y A B : V} {F : V → V}
    (hF : IsClassMembershipIso (fun x : V ↦ x ∈ X) (fun x y : V ↦ x ∈ y)
      (fun y : V ↦ y ∈ Y) F)
    (hPred : ∀ x ∈ X, x ∈ A ↔ F x ∈ B) (σ : Sentence ℒₛₑₜP) :
    setWithPredModelsSentence X A σ ↔ setWithPredModelsSentence Y B σ := by
  simpa only [setWithPredModelsSentence, Matrix.empty_eq, Empty.eq_elim] using
    hF.evalInSetWithPred_iff hPred σ ![] Empty.elim (fun i ↦ Fin.elim0 i) (fun a ↦ nomatch a)

/-- Soundness of the unguarded translation when `p` evaluates to a set `s` whose
intersection with `M` matches `A ∩ M`. -/
theorem evalInSet_translatePredToSetUnrestricted {ξ : Type*} {n m : ℕ}
    {M A : V} (f : Fin n → Fin m) (p : Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜP ξ n)
    (e : Fin m → V) (ε : ξ → V)
    (hp : ∀ x ∈ M, x ∈ p.val e ε ↔ x ∈ A)
    (he : ∀ i, e (f i) ∈ M) (hε : ∀ a, ε a ∈ M) :
    evalInSet M e ε (translatePredToSetUnrestricted f p φ) ↔
      evalInSetWithPred M A (e ∘ f) ε φ := by
  induction φ generalizing m with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change evalInSet M e ε (.rel Language.Set.Rel.eq (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε = (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
      | mem =>
        change evalInSet M e ε (.rel Language.Set.Rel.mem (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε ∈ (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
    | inr q =>
      cases q with
      | up h =>
        subst h
        change evalInSet M e ε (.rel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε ∈ p.val e ε ↔
          Semiterm.val (s := setWithPredStructure A) (e ∘ f) ε (v 0) ∈ A
        rw [liftPredTerm_val A]
        exact hp _ (predTerm_val_mem (v 0) (e ∘ f) ε he hε)
  | nrel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change evalInSet M e ε (.nrel Language.Set.Rel.eq (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε = (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
      | mem =>
        change evalInSet M e ε (.nrel Language.Set.Rel.mem (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε ∈ (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
    | inr q =>
      cases q with
      | up h =>
        subst h
        change evalInSet M e ε (.nrel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε ∈ p.val e ε ↔
          ¬ Semiterm.val (s := setWithPredStructure A) (e ∘ f) ε (v 0) ∈ A
        rw [liftPredTerm_val A]
        exact not_congr (hp _ (predTerm_val_mem (v 0) (e ∘ f) ε he hε))
  | and φ ψ ihφ ihψ =>
    change evalInSet M e ε
        (translatePredToSetUnrestricted f p φ ⋏ translatePredToSetUnrestricted f p ψ) ↔
      (evalInSetWithPred M A (e ∘ f) ε φ ∧ evalInSetWithPred M A (e ∘ f) ε ψ)
    rw [evalInSet_and_iff]
    exact and_congr (ihφ f p e hp he) (ihψ f p e hp he)
  | or φ ψ ihφ ihψ =>
    change evalInSet M e ε
        (translatePredToSetUnrestricted f p φ ⋎ translatePredToSetUnrestricted f p ψ) ↔
      (evalInSetWithPred M A (e ∘ f) ε φ ∨ evalInSetWithPred M A (e ∘ f) ε ψ)
    rw [evalInSet_or_iff]
    exact or_congr (ihφ f p e hp he) (ihψ f p e hp he)
  | all φ ih =>
    change evalInSet M e ε
        (∀¹ translatePredToSetUnrestricted (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ) ↔
      ∀ x ∈ M, evalInSetWithPred M A (x :> e ∘ f) ε φ
    rw [evalInSet_all_iff]
    refine forall₂_congr fun x hx ↦ ?_
    have hComp : ((x :> e) ∘ Fin.cons 0 (fun i ↦ (f i).succ)) = (x :> e ∘ f) := by
      funext i; cases i using Fin.cases <;> rfl
    simpa only [hComp] using ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
      (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
      (fun i ↦ Fin.cases hx he i)
  | exs φ ih =>
    change evalInSet M e ε
        (∃¹ translatePredToSetUnrestricted (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ) ↔
      ∃ x ∈ M, evalInSetWithPred M A (x :> e ∘ f) ε φ
    rw [evalInSet_exs_iff]
    refine exists_congr fun x ↦ and_congr_right fun hx ↦ ?_
    have hComp : ((x :> e) ∘ Fin.cons 0 (fun i ↦ (f i).succ)) = (x :> e ∘ f) := by
      funext i; cases i using Fin.cases <;> rfl
    simpa only [hComp] using ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
      (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
      (fun i ↦ Fin.cases hx he i)

/-- Soundness of the guarded translation over `N` when `M = {x ∈ N | x ≠ s}` and `p`
evaluates to `s`, with `x ∈ s ↔ x ∈ A` on `M`. -/
theorem evalInSet_translatePredToSetGuarded {ξ : Type*} {n m : ℕ}
    {N M A : V} (f : Fin n → Fin m) (p : Semiterm ℒₛₑₜ ξ m) (φ : Semiformula ℒₛₑₜP ξ n)
    (e : Fin m → V) (ε : ξ → V)
    (hMN : ∀ x, x ∈ M ↔ x ∈ N ∧ x ≠ p.val e ε)
    (hp : ∀ x ∈ M, x ∈ p.val e ε ↔ x ∈ A)
    (he : ∀ i, e (f i) ∈ M) (hε : ∀ a, ε a ∈ M) :
    evalInSet N e ε (translatePredToSetGuarded f p φ) ↔
      evalInSetWithPred M A (e ∘ f) ε φ := by
  induction φ generalizing m with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change evalInSet N e ε (.rel Language.Set.Rel.eq (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε = (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
      | mem =>
        change evalInSet N e ε (.rel Language.Set.Rel.mem (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε ∈ (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
    | inr q =>
      cases q with
      | up h =>
        subst h
        change evalInSet N e ε (.rel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]) ↔ _
        rw [evalInSet_rel_iff]
        change (liftPredTerm f (v 0)).val e ε ∈ p.val e ε ↔
          Semiterm.val (s := setWithPredStructure A) (e ∘ f) ε (v 0) ∈ A
        rw [liftPredTerm_val A]
        exact hp _ (predTerm_val_mem (v 0) (e ∘ f) ε he hε)
  | nrel r v =>
    cases r with
    | inl r =>
      cases r with
      | eq =>
        change evalInSet N e ε (.nrel Language.Set.Rel.eq (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε = (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
      | mem =>
        change evalInSet N e ε (.nrel Language.Set.Rel.mem (fun i ↦ liftPredTerm f (v i))) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε ∈ (liftPredTerm f (v 1)).val e ε ↔ _
        rw [liftPredTerm_val A, liftPredTerm_val A]; rfl
    | inr q =>
      cases q with
      | up h =>
        subst h
        change evalInSet N e ε (.nrel Language.Set.Rel.mem ![liftPredTerm f (v 0), p]) ↔ _
        rw [evalInSet_nrel_iff]
        change ¬ (liftPredTerm f (v 0)).val e ε ∈ p.val e ε ↔
          ¬ Semiterm.val (s := setWithPredStructure A) (e ∘ f) ε (v 0) ∈ A
        rw [liftPredTerm_val A]
        exact not_congr (hp _ (predTerm_val_mem (v 0) (e ∘ f) ε he hε))
  | and φ ψ ihφ ihψ =>
    change evalInSet N e ε
        (translatePredToSetGuarded f p φ ⋏ translatePredToSetGuarded f p ψ) ↔
      (evalInSetWithPred M A (e ∘ f) ε φ ∧ evalInSetWithPred M A (e ∘ f) ε ψ)
    rw [evalInSet_and_iff]
    exact and_congr (ihφ f p e hMN hp he) (ihψ f p e hMN hp he)
  | or φ ψ ihφ ihψ =>
    change evalInSet N e ε
        (translatePredToSetGuarded f p φ ⋎ translatePredToSetGuarded f p ψ) ↔
      (evalInSetWithPred M A (e ∘ f) ε φ ∨ evalInSetWithPred M A (e ∘ f) ε ψ)
    rw [evalInSet_or_iff]
    exact or_congr (ihφ f p e hMN hp he) (ihψ f p e hMN hp he)
  | all φ ih =>
    change evalInSet N e ε
        (∀¹ (.rel Language.Set.Rel.eq ![#0, Rew.bShift p] ⋎
          translatePredToSetGuarded (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ)) ↔
      ∀ x ∈ M, evalInSetWithPred M A (x :> e ∘ f) ε φ
    rw [evalInSet_all_iff]
    have hComp (x : V) : ((x :> e) ∘ Fin.cons 0 (fun i ↦ (f i).succ)) = (x :> e ∘ f) := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · intro h x hxM
      obtain ⟨hxN, hxNe⟩ := (hMN x).mp hxM
      rcases (evalInSet_or_iff _ _ _ _ _).mp (h x hxN) with hEq | hBody
      · rw [evalInSet_rel_iff] at hEq
        have hEq' : x = p.val e ε := by
          simpa [rel_eq_iff, Semiterm.val_bShift] using hEq
        exact False.elim (hxNe hEq')
      · rw [← hComp x]
        exact (ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
          (by intro z; simpa [Semiterm.val_bShift] using hMN z)
          (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
          (fun i ↦ Fin.cases hxM he i)).mp hBody
    · intro h x hxN
      rw [evalInSet_or_iff]
      by_cases hxEq : x = p.val e ε
      · left
        rw [evalInSet_rel_iff]
        simpa [rel_eq_iff, Semiterm.val_bShift] using hxEq
      · right
        have hxM : x ∈ M := (hMN x).mpr ⟨hxN, hxEq⟩
        apply (ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
          (by intro z; simpa [Semiterm.val_bShift] using hMN z)
          (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
          (fun i ↦ Fin.cases hxM he i)).mpr
        simpa only [hComp x] using h x hxM
  | exs φ ih =>
    change evalInSet N e ε
        (∃¹ (.nrel Language.Set.Rel.eq ![#0, Rew.bShift p] ⋏
          translatePredToSetGuarded (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) φ)) ↔
      ∃ x ∈ M, evalInSetWithPred M A (x :> e ∘ f) ε φ
    rw [evalInSet_exs_iff]
    have hComp (x : V) : ((x :> e) ∘ Fin.cons 0 (fun i ↦ (f i).succ)) = (x :> e ∘ f) := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x, hxN, hBody⟩
      obtain ⟨hNe, hφ⟩ := (evalInSet_and_iff _ _ _ _ _).mp hBody
      rw [evalInSet_nrel_iff] at hNe
      have hxNe : x ≠ p.val e ε := by
        simpa [rel_eq_iff, Semiterm.val_bShift] using hNe
      have hxM : x ∈ M := (hMN x).mpr ⟨hxN, hxNe⟩
      refine ⟨x, hxM, ?_⟩
      rw [← hComp x]
      exact (ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
        (by intro z; simpa [Semiterm.val_bShift] using hMN z)
        (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
        (fun i ↦ Fin.cases hxM he i)).mp hφ
    · rintro ⟨x, hxM, hφ⟩
      obtain ⟨hxN, hxNe⟩ := (hMN x).mp hxM
      refine ⟨x, hxN, (evalInSet_and_iff _ _ _ _ _).mpr ⟨?_, ?_⟩⟩
      · rw [evalInSet_nrel_iff]
        simpa [rel_eq_iff, Semiterm.val_bShift] using hxNe
      · apply (ih (Fin.cons 0 (fun i ↦ (f i).succ)) (Rew.bShift p) (x :> e)
          (by intro z; simpa [Semiterm.val_bShift] using hMN z)
          (by intro z hz; simpa [Semiterm.val_bShift] using hp z hz)
          (fun i ↦ Fin.cases hxM he i)).mpr
        simpa only [hComp x] using hφ

/-- Elimination of an adjoined point `s = A ∩ M ∉ M` from `N = M ∪ {s}` over a
transitive carrier `M` (under Foundation `s ∉ s`). -/
theorem evalInSet_eliminateAdjoinedPoint {ξ : Type*} {n m : ℕ}
    {M A s N : V} (hM : IsTransitive M)
    (hIrrefl : s ∉ s) (hsNotMem : s ∉ M)
    (hN : ∀ x, x ∈ N ↔ x ∈ M ∨ x = s)
    (hsSpec : ∀ x ∈ M, x ∈ s ↔ x ∈ A)
    (mapB : Fin n → Option (Fin m)) (isSF : ξ → Bool)
    (φ : Semiformula ℒₛₑₜ ξ n)
    (e : Fin n → V) (eM : Fin m → V) (ε εM : ξ → V)
    (he : ∀ i, match mapB i with
      | none => e i = s
      | some j => e i ∈ M ∧ eM j = e i)
    (hε : ∀ a, match isSF a with
      | true => ε a = s
      | false => ε a ∈ M ∧ εM a = ε a) :
    evalInSet N e ε φ ↔
      evalInSetWithPred M A eM εM (eliminateAdjoinedPoint mapB isSF φ) := by
  induction φ generalizing m with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    have hTerm (t : Semiterm ℒₛₑₜ ξ _) :
        match mapAdjoinedTerm mapB isSF t with
        | none => t.val e ε = s
        | some t' =>
            t.val e ε ∈ M ∧
              Semiterm.val (s := setWithPredStructure A) eM εM t' = t.val e ε := by
      cases t with
      | bvar i =>
        have hi := he i
        cases hmi : mapB i with
        | none => simpa [mapAdjoinedTerm, hmi] using hi
        | some j => simpa [mapAdjoinedTerm, hmi] using hi
      | fvar a =>
        have ha := hε a
        cases hfa : isSF a with
        | true => simpa [mapAdjoinedTerm, hfa] using ha
        | false => simpa [mapAdjoinedTerm, hfa] using ha
      | func f _ => exact Empty.elim f
    rw [evalInSet_rel_iff]
    cases r with
    | eq =>
      change (v 0).val e ε = (v 1).val e ε ↔ _
      simp only [eliminateAdjoinedPoint, eliminateAdjoinedRel]
      have h0 := hTerm (v 0)
      have h1 := hTerm (v 1)
      cases hm0 : mapAdjoinedTerm mapB isSF (v 0) <;>
        cases hm1 : mapAdjoinedTerm mapB isSF (v 1)
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0, h1]
        exact iff_of_true rfl trivial
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0]
        exact iff_of_false (fun h ↦ hsNotMem (h.symm ▸ h1.1)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h1]
        exact iff_of_false (fun h ↦ hsNotMem (h ▸ h0.1)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        simp only [evalInSetWithPred_rel_eq, h0.2, h1.2]
    | mem =>
      change (v 0).val e ε ∈ (v 1).val e ε ↔ _
      simp only [eliminateAdjoinedPoint, eliminateAdjoinedRel]
      have h0 := hTerm (v 0)
      have h1 := hTerm (v 1)
      cases hm0 : mapAdjoinedTerm mapB isSF (v 0) <;>
        cases hm1 : mapAdjoinedTerm mapB isSF (v 1)
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0, h1]
        exact iff_of_false hIrrefl False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0]
        exact iff_of_false (fun h ↦ hsNotMem (hM.transitive _ h1.1 s h)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h1, evalInSetWithPred_rel_pred, h0.2]
        exact hsSpec _ h0.1
      · rw [hm0] at h0; rw [hm1] at h1
        simp only [evalInSetWithPred_rel_mem, h0.2, h1.2]
  | nrel r v =>
    change evalInSet N e ε (.nrel r v) ↔
      evalInSetWithPred M A eM εM (∼ eliminateAdjoinedRel mapB isSF r v)
    rw [evalInSetWithPred_neg, evalInSet_nrel_iff]
    have hTerm (t : Semiterm ℒₛₑₜ ξ _) :
        match mapAdjoinedTerm mapB isSF t with
        | none => t.val e ε = s
        | some t' =>
            t.val e ε ∈ M ∧
              Semiterm.val (s := setWithPredStructure A) eM εM t' = t.val e ε := by
      cases t with
      | bvar i =>
        have hi := he i
        cases hmi : mapB i with
        | none => simpa [mapAdjoinedTerm, hmi] using hi
        | some j => simpa [mapAdjoinedTerm, hmi] using hi
      | fvar a =>
        have ha := hε a
        cases hfa : isSF a with
        | true => simpa [mapAdjoinedTerm, hfa] using ha
        | false => simpa [mapAdjoinedTerm, hfa] using ha
      | func f _ => exact Empty.elim f
    apply not_congr
    cases r with
    | eq =>
      change (v 0).val e ε = (v 1).val e ε ↔ _
      simp only [eliminateAdjoinedRel]
      have h0 := hTerm (v 0)
      have h1 := hTerm (v 1)
      cases hm0 : mapAdjoinedTerm mapB isSF (v 0) <;>
        cases hm1 : mapAdjoinedTerm mapB isSF (v 1)
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0, h1]
        exact iff_of_true rfl trivial
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0]
        exact iff_of_false (fun h ↦ hsNotMem (h.symm ▸ h1.1)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h1]
        exact iff_of_false (fun h ↦ hsNotMem (h ▸ h0.1)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        simp only [evalInSetWithPred_rel_eq, h0.2, h1.2]
    | mem =>
      change (v 0).val e ε ∈ (v 1).val e ε ↔ _
      simp only [eliminateAdjoinedRel]
      have h0 := hTerm (v 0)
      have h1 := hTerm (v 1)
      cases hm0 : mapAdjoinedTerm mapB isSF (v 0) <;>
        cases hm1 : mapAdjoinedTerm mapB isSF (v 1)
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0, h1]
        exact iff_of_false hIrrefl False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h0]
        exact iff_of_false (fun h ↦ hsNotMem (hM.transitive _ h1.1 s h)) False.elim
      · rw [hm0] at h0; rw [hm1] at h1
        rw [h1, evalInSetWithPred_rel_pred, h0.2]
        exact hsSpec _ h0.1
      · rw [hm0] at h0; rw [hm1] at h1
        simp only [evalInSetWithPred_rel_mem, h0.2, h1.2]
  | and φ ψ ihφ ihψ =>
    change evalInSet N e ε (φ ⋏ ψ) ↔
      (evalInSetWithPred M A eM εM (eliminateAdjoinedPoint mapB isSF φ) ∧
        evalInSetWithPred M A eM εM (eliminateAdjoinedPoint mapB isSF ψ))
    rw [evalInSet_and_iff]
    exact and_congr (ihφ mapB e eM he) (ihψ mapB e eM he)
  | or φ ψ ihφ ihψ =>
    change evalInSet N e ε (φ ⋎ ψ) ↔
      (evalInSetWithPred M A eM εM (eliminateAdjoinedPoint mapB isSF φ) ∨
        evalInSetWithPred M A eM εM (eliminateAdjoinedPoint mapB isSF ψ))
    rw [evalInSet_or_iff]
    exact or_congr (ihφ mapB e eM he) (ihψ mapB e eM he)
  | all φ ih =>
    change evalInSet N e ε (∀¹ φ) ↔
      (evalInSetWithPred M A eM εM (eliminateAdjoinedPoint (Fin.cons none mapB) isSF φ) ∧
        ∀ x ∈ M, evalInSetWithPred M A (x :> eM) εM
          (eliminateAdjoinedPoint (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) isSF φ))
    rw [evalInSet_all_iff]
    have hAtS := ih (Fin.cons none mapB) (s :> e) eM (by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact he i)
    have hAtM (x : V) (hx : x ∈ M) :=
      ih (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) (x :> e) (x :> eM) (by
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨hx, rfl⟩
        | succ i =>
          have hi := he i
          cases hmi : mapB i with
          | none => simpa [hmi] using hi
          | some j => simpa [hmi] using hi)
    constructor
    · intro h
      refine ⟨hAtS.mp (h s ((hN s).mpr (Or.inr rfl))), fun x hx ↦
        (hAtM x hx).mp (h x ((hN x).mpr (Or.inl hx)))⟩
    · rintro ⟨hS, hMAll⟩ x hxN
      rcases (hN x).mp hxN with hxM | rfl
      · exact (hAtM x hxM).mpr (hMAll x hxM)
      · exact hAtS.mpr hS
  | exs φ ih =>
    change evalInSet N e ε (∃¹ φ) ↔
      (evalInSetWithPred M A eM εM (eliminateAdjoinedPoint (Fin.cons none mapB) isSF φ) ∨
        ∃ x ∈ M, evalInSetWithPred M A (x :> eM) εM
          (eliminateAdjoinedPoint (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) isSF φ))
    rw [evalInSet_exs_iff]
    have hAtS := ih (Fin.cons none mapB) (s :> e) eM (by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => exact he i)
    have hAtM (x : V) (hx : x ∈ M) :=
      ih (Fin.cons (some 0) (fun i ↦ (mapB i).map Fin.succ)) (x :> e) (x :> eM) (by
        intro i
        cases i using Fin.cases with
        | zero => exact ⟨hx, rfl⟩
        | succ i =>
          have hi := he i
          cases hmi : mapB i with
          | none => simpa [hmi] using hi
          | some j => simpa [hmi] using hi)
    constructor
    · rintro ⟨x, hxN, hBody⟩
      rcases (hN x).mp hxN with hxM | rfl
      · exact Or.inr ⟨x, hxM, (hAtM x hxM).mp hBody⟩
      · exact Or.inl (hAtS.mp hBody)
    · rintro (hS | ⟨x, hxM, hBody⟩)
      · exact ⟨s, (hN s).mpr (Or.inr rfl), hAtS.mpr hS⟩
      · exact ⟨x, (hN x).mpr (Or.inl hxM), (hAtM x hxM).mpr hBody⟩

/-- Elementarity for the predicate-expanded structure `(H, ∈, A ∩ H) ≺ (M, ∈, A ∩ M)`. -/
def IsPredElementarySubset (H M A : V) : Prop :=
  H ⊆ M ∧ ∀ {n : ℕ} (φ : Semisentence ℒₛₑₜP n) (e : Fin n → V),
    (∀ i, e i ∈ H) →
    (evalInSetWithPred H A e Empty.elim φ ↔ evalInSetWithPred M A e Empty.elim φ)

theorem IsPredElementarySubset.evalInSet_iff {H M A : V}
    (hH : IsPredElementarySubset H M A) {n : ℕ} (φ : Semisentence ℒₛₑₜ n)
    (e : Fin n → V) (he : ∀ i, e i ∈ H) :
    evalInSet H e Empty.elim φ ↔ evalInSet M e Empty.elim φ := by
  simpa only [evalInSetWithPred_lMap] using hH.2 (Semiformula.lMap toSetPred φ) e he

theorem IsPredElementarySubset.setWithPredModelsSentence_iff {H M A : V}
    (hH : IsPredElementarySubset H M A) (σ : Sentence ℒₛₑₜP) :
    setWithPredModelsSentence H A σ ↔ setWithPredModelsSentence M A σ :=
  hH.2 σ ![] (fun i ↦ Fin.elim0 i)

section ZF

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Every `ℒₛₑₜP`-elementary subset of a transitive set is extensional. -/
theorem IsPredElementarySubset.isExtensional {H M A : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) :
    IsExtensionalClass (fun x : V ↦ x ∈ H) := by
  intro x hx y hy hEq
  let φ : Semisentence ℒₛₑₜ 2 := ∀¹
    ((.rel Language.Set.Rel.mem ![#0, #1]) 🡘 (.rel Language.Set.Rel.mem ![#0, #2]))
  have hTest (B : V) : evalInSet B ![x, y] Empty.elim φ ↔
      ∀ z ∈ B, (z ∈ x ↔ z ∈ y) := by
    simp [φ, Semiformula.iff_eq, evalInSet_all_iff, evalInSet_and_iff, evalInSet_or_iff,
      evalInSet_rel_iff, evalInSet_nrel_iff, Semiformula.eval_rel,
      Semiformula.eval_nrel, rel_mem_iff, ← imp_iff_not_or,
      ← iff_iff_implies_and_implies]
  have hEqM : ∀ z ∈ M, (z ∈ x ↔ z ∈ y) := (hTest M).mp
    ((hH.evalInSet_iff φ ![x, y] (fun i ↦
      Fin.cases hx (fun j ↦ Fin.cases hy (fun k ↦ Fin.elim0 k) j) i)).mp
        ((hTest H).mpr hEq))
  apply mem_ext
  intro z
  exact ⟨fun hz ↦ (hEqM z (hM.transitive x (hH.1 x hx) z hz)).mp hz,
    fun hz ↦ (hEqM z (hM.transitive y (hH.1 y hy) z hz)).mpr hz⟩

/-- The collapsed image `π''(A ∩ H)` of the predicate trace under the Mostowski
collapse map `π = setMembershipCollapseMap H`. -/
noncomputable def collapsePredImage (H A : V) : V :=
  range (classFunctionRestriction (setMembershipCollapseMap H)
    (setMembershipCollapseMap.definable H) (A ∩ H))

@[simp] theorem mem_collapsePredImage {H A y : V} :
    y ∈ collapsePredImage H A ↔ ∃ x ∈ A ∩ H, setMembershipCollapseMap H x = y := by
  simp only [collapsePredImage, mem_range_iff, kpair_mem_classFunctionRestriction, eq_comm]

theorem collapsePredImage_subset_collapse (H A : V) :
    collapsePredImage H A ⊆ setMembershipCollapse H := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_collapsePredImage.mp hy
  exact mem_setMembershipCollapse.mpr ⟨x, (mem_inter_iff.mp hx).2, rfl⟩

theorem mem_collapsePredImage_iff_of_extensional {H A x : V}
    (hExt : IsExtensionalClass (fun z : V ↦ z ∈ H)) (hx : x ∈ H) :
    setMembershipCollapseMap H x ∈ collapsePredImage H A ↔ x ∈ A := by
  have hIso := setMembershipCollapse_isClassMembershipIso H hExt
  rw [mem_collapsePredImage]
  constructor
  · rintro ⟨x', hx', hEq⟩
    obtain ⟨hx'A, hx'H⟩ := mem_inter_iff.mp hx'
    have hxEq : x' = x := hIso.injective x' hx'H x hx hEq
    exact hxEq ▸ hx'A
  · intro hxA
    exact ⟨x, mem_inter_iff.mpr ⟨hxA, hx⟩, rfl⟩

/-- The canonical collapse of an `ℒₛₑₜP`-elementary subset `H ≺ (M, ∈, A ∩ M)`
preserves every `ℒₛₑₜP`-formula, sending the predicate `A` to `collapsePredImage H A`. -/
theorem IsPredElementarySubset.collapse_evalInSetWithPred_iff {H M A : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M)
    {n : ℕ} (φ : Semisentence ℒₛₑₜP n) (e : Fin n → V) (he : ∀ i, e i ∈ H) :
    evalInSetWithPred M A e Empty.elim φ ↔
      evalInSetWithPred (setMembershipCollapse H) (collapsePredImage H A)
        (setMembershipCollapseMap H ∘ e) Empty.elim φ := by
  have hExt := hH.isExtensional hM
  have hIso := setMembershipCollapse_isClassMembershipIso H hExt
  have hPred : ∀ x ∈ H, x ∈ A ↔ setMembershipCollapseMap H x ∈ collapsePredImage H A :=
    fun x hx ↦ (mem_collapsePredImage_iff_of_extensional hExt hx).symm
  simpa only [Empty.eq_elim] using
    (hH.2 φ e he).symm.trans (hIso.evalInSetWithPred_iff hPred φ e Empty.elim he (fun a ↦
      nomatch a))

theorem IsPredElementarySubset.collapse_setWithPredModelsSentence_iff {H M A : V}
    (hH : IsPredElementarySubset H M A) (hM : IsTransitive M) (σ : Sentence ℒₛₑₜP) :
    setWithPredModelsSentence M A σ ↔
      setWithPredModelsSentence (setMembershipCollapse H) (collapsePredImage H A) σ := by
  simpa only [setWithPredModelsSentence, Matrix.empty_eq] using
    hH.collapse_evalInSetWithPred_iff hM σ ![] (fun i ↦ Fin.elim0 i)

/-- The collapse map is the identity on any transitive subset `T ⊆ H`. -/
theorem setMembershipCollapseMap_eq_self_of_transitive_subset {H T x : V}
    (hT : IsTransitive T) (hTH : T ⊆ H) (hx : x ∈ T) :
    setMembershipCollapseMap H x = x :=
  transitiveCollapse_eq_self_on_transitive_subclass
    (fun z : V ↦ z ∈ H) (fun z : V ↦ z ∈ T) (by zdef) (by zdef)
    (fun a ha b hb ↦ hT.transitive a ha b hb) (fun z hz ↦ hTH z hz) x hx

/-- Whenever `A ⊆ T ⊆ H` for a transitive set `T`, the collapse fixes `A` pointwise
so `collapsePredImage H A = A`. -/
theorem collapsePredImage_eq_self_of_transitive_subset {H T A : V}
    (hT : IsTransitive T) (hTH : T ⊆ H) (hAT : A ⊆ T) :
    collapsePredImage H A = A := by
  apply mem_ext
  intro y
  rw [mem_collapsePredImage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxA : x ∈ A := (mem_inter_iff.mp hx).1
    rwa [setMembershipCollapseMap_eq_self_of_transitive_subset hT hTH (hAT x hxA)]
  · intro hyA
    exact ⟨y, mem_inter_iff.mpr ⟨hyA, hTH y (hAT y hyA)⟩,
      setMembershipCollapseMap_eq_self_of_transitive_subset hT hTH (hAT y hyA)⟩

/-- Any pure-`ℒₛₑₜ` elementary subset `Hplus ≺ M ∪ {A ∩ M}` containing `A ∩ M` restricts
to an `ℒₛₑₜP`-elementary subset `Hplus ∩ M ≺ (M, ∈, A ∩ M)`. -/
theorem IsInternalSetElementarySubset.isPredElementarySubset_inter {Hplus M A : V}
    (hHplus : IsInternalSetElementarySubset Hplus (M ∪ ({A ∩ M} : V)))
    (hs : A ∩ M ∈ Hplus) :
    IsPredElementarySubset (Hplus ∩ M) M A := by
  refine ⟨fun x hx ↦ (mem_inter_iff.mp hx).2, ?_⟩
  intro n φ e he
  have hsSpec : ∀ x ∈ M, x ∈ A ∩ M ↔ x ∈ A := fun x hx ↦
    ⟨fun h ↦ (mem_inter_iff.mp h).1, fun h ↦ mem_inter_iff.mpr ⟨h, hx⟩⟩
  have heM : ∀ i, e i ∈ M := fun i ↦ (mem_inter_iff.mp (he i)).2
  have heHplus : ∀ i, e i ∈ Hplus := fun i ↦ (mem_inter_iff.mp (he i)).1
  have heWithS : ∀ i : Fin (n + 1), ((A ∩ M) :> e) i ∈ Hplus :=
    fun i ↦ Fin.cases hs heHplus i
  have hComp : (((A ∩ M) :> e) ∘ Fin.succ) = e := by
    funext i; rfl
  by_cases hsM : A ∩ M ∈ M
  · have hNM : M ∪ ({A ∩ M} : V) = M := by
      apply mem_ext; intro x
      rw [mem_union_iff, mem_singleton_iff]
      exact ⟨fun h ↦ h.elim id (fun hx ↦ hx ▸ hsM), Or.inl⟩
    have hHM : Hplus ∩ M = Hplus := by
      apply mem_ext; intro x
      rw [mem_inter_iff]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hNM ▸ hHplus.1 x hx⟩⟩
    rw [hHM]
    have hHplusM : Hplus ⊆ M := hNM ▸ hHplus.1
    let ψ : Semisentence ℒₛₑₜ (n + 1) :=
      translatePredToSetUnrestricted Fin.succ #0 φ
    have hLeft : evalInSet Hplus ((A ∩ M) :> e) Empty.elim ψ ↔
        evalInSetWithPred Hplus A e Empty.elim φ := by
      simpa only [hComp] using evalInSet_translatePredToSetUnrestricted Fin.succ #0 φ
        ((A ∩ M) :> e) Empty.elim (fun x hx ↦ hsSpec x (hHplusM x hx)) heHplus (fun a ↦ nomatch a)
    have hRight : evalInSet (M ∪ ({A ∩ M} : V)) ((A ∩ M) :> e) Empty.elim ψ ↔
        evalInSetWithPred M A e Empty.elim φ := by
      rw [hNM]
      simpa only [hComp] using evalInSet_translatePredToSetUnrestricted Fin.succ #0 φ
        ((A ∩ M) :> e) Empty.elim hsSpec heM (fun a ↦ nomatch a)
    exact hLeft.symm.trans ((hHplus.evalInSet_iff ψ ((A ∩ M) :> e) heWithS).trans hRight)
  · let ψ : Semisentence ℒₛₑₜ (n + 1) :=
      translatePredToSetGuarded Fin.succ #0 φ
    have hHSpec : ∀ x, x ∈ Hplus ∩ M ↔ x ∈ Hplus ∧ x ≠ A ∩ M := by
      intro x
      rw [mem_inter_iff]
      constructor
      · rintro ⟨hxHplus, hxM⟩
        exact ⟨hxHplus, fun hEq ↦ hsM (hEq ▸ hxM)⟩
      · rintro ⟨hxHplus, hxNe⟩
        rcases mem_union_iff.mp (hHplus.1 x hxHplus) with hxM | hxS
        · exact ⟨hxHplus, hxM⟩
        · exact False.elim (hxNe (mem_singleton_iff.mp hxS))
    have hMSpec : ∀ x, x ∈ M ↔ x ∈ M ∪ ({A ∩ M} : V) ∧ x ≠ A ∩ M := by
      intro x
      rw [mem_union_iff, mem_singleton_iff]
      constructor
      · intro hxM
        exact ⟨Or.inl hxM, fun hEq ↦ hsM (hEq ▸ hxM)⟩
      · rintro ⟨hxM | hxEq, hxNe⟩
        · exact hxM
        · exact False.elim (hxNe hxEq)
    have hLeft : evalInSet Hplus ((A ∩ M) :> e) Empty.elim ψ ↔
        evalInSetWithPred (Hplus ∩ M) A e Empty.elim φ := by
      simpa only [hComp] using evalInSet_translatePredToSetGuarded Fin.succ #0 φ
        ((A ∩ M) :> e) Empty.elim hHSpec
        (fun x hx ↦ hsSpec x (mem_inter_iff.mp hx).2) he (fun a ↦ nomatch a)
    have hRight : evalInSet (M ∪ ({A ∩ M} : V)) ((A ∩ M) :> e) Empty.elim ψ ↔
        evalInSetWithPred M A e Empty.elim φ := by
      simpa only [hComp] using evalInSet_translatePredToSetGuarded Fin.succ #0 φ
        ((A ∩ M) :> e) Empty.elim hMSpec hsSpec heM (fun a ↦ nomatch a)
    exact hLeft.symm.trans ((hHplus.evalInSet_iff ψ ((A ∩ M) :> e) heWithS).trans hRight)

/-- Small `ℒₛₑₜP`-elementary hull theorem: under Choice, any subset `X ⊆ M` of size
at most an infinite cardinal `κ` extends to an `ℒₛₑₜP`-elementary subset
`H ≺ (M, ∈, A ∩ M)` with `H ≤# κ`. -/
theorem exists_small_predElementary_subset (hAC : HasChoice V) {M A X κ : V}
    (hXM : X ⊆ M) (hκ : IsCardinal κ) (hωκ : (ω : V) ⊆ κ) (hXκ : X ≤# κ) :
    ∃ H, X ⊆ H ∧ H ≤# κ ∧ IsPredElementarySubset H M A := by
  let N := M ∪ ({A ∩ M} : V)
  let X' := insert (A ∩ M) X
  have hX'N : X' ⊆ N := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hxX
    · exact mem_union_iff.mpr (Or.inr (mem_singleton_iff.mpr rfl))
    · exact mem_union_iff.mpr (Or.inl (hXM x hxX))
  obtain ⟨Hplus, hX'Hplus, hHplusSize, hHplusElem⟩ :=
    exists_internalSet_small_elementary_subset hAC hX'N
  have hsHplus : A ∩ M ∈ Hplus := hX'Hplus (A ∩ M) (mem_insert.mpr (Or.inl rfl))
  have hX'κ : X' ≤# κ := hAC.union_cardLE_of_bound hκ hωκ
    ((IsFinite.singleton (A ∩ M)).cardLE_of_omega_subset hωκ) hXκ
  have hBound : X' ∪ (ω : V) ≤# κ :=
    hAC.union_cardLE_of_bound hκ hωκ hX'κ (cardLE_of_subset hωκ)
  refine ⟨Hplus ∩ M, ?_, (cardLE_of_subset (fun x hx ↦ (mem_inter_iff.mp hx).1)).trans
      (hHplusSize.trans hBound), hHplusElem.isPredElementarySubset_inter hsHplus⟩
  intro x hx
  exact mem_inter_iff.mpr ⟨hX'Hplus x (mem_insert.mpr (Or.inr hx)), hXM x hx⟩

end ZF

end Semantics

end
end FFL.FirstOrder.SetTheory
