module

public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
public import Foundation.FirstOrder.Incompleteness.Consistency
public import Foundation.ProvabilityLogic.Arithmetic.SolovaySentences

/-!
# Modified Solovay sentences

Solovay sentences for the root extension of a strong reflexive countermodel of `A` in which the
toll of the gate into the reflexive world `u` is a witness of a `𝚺₁` sentence `σ`, and the
reflection principle for `σ` that they yield.

## References

- [Bek90, §6 Lemma 1, Lemma 1.7, Lemma 1.8, Lemma 2, Theorem 2]
- [AB05, Lemma 51, Lemma 53]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL

open Entailment

namespace ProvabilityLogic.Kripke

open Model Model.World

/-- A rooted countermodel of `A` with an `A`-reflexive world `u` whose only predecessor is the
root.

- [Bek90, §6 Theorem 2]
-/
structure StrongReflexiveCountermodel (κ : Type*) [Nonempty κ] {α : Type*} [DecidableEq α]
    (A : Formula α) extends RootedModel κ α where
  root_not_forces : root ⊮ A
  u : toModel.World
  root_rel_u : root ≺ u
  isReflexiveOf_u : u.IsReflexiveOf A.subfmls.prebox
  eq_root_of_rel_u : ∀ z : toModel.World, z ≺ u → z = root

end ProvabilityLogic.Kripke

noncomputable section

namespace FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences

open ProvabilityLogic Kripke Model

section comparison

variable {V : Type*} [ORingStructure V]

/-- A witness of `P` appears no later than any witness of `Q`. -/
def WitnessLE (P Q : V → Prop) : Prop := ∃ w, P w ∧ ∀ v < w, ¬Q v

/-- A witness of `P` appears strictly before any witness of `Q`. -/
def WitnessLT (P Q : V → Prop) : Prop := ∃ w, P w ∧ ∀ v ≤ w, ¬Q v

def cmpLE (P : 𝚺ᴬ₁.Semisentence 2) (Q : 𝚷ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a b. ∃ w, !P.val w a ∧ ∀ v < w, ¬!Q.val v b”

def cmpLT (P : 𝚺ᴬ₁.Semisentence 2) (Q : 𝚷ᴬ₁.Semisentence 2) :
    𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “a b. ∃ w, !P.val w a ∧ ∀ v <⁺ w, ¬!Q.val v b”

@[simp] lemma val_cmpLE {P : 𝚺ᴬ₁.Semisentence 2} {Q : 𝚷ᴬ₁.Semisentence 2} {a b : V} :
    V ⊧/![a, b] (cmpLE P Q).val ↔
      WitnessLE (fun w ↦ V ⊧/![w, a] P.val) (fun w ↦ V ⊧/![w, b] Q.val) := by
  simp [cmpLE, WitnessLE];

@[simp] lemma val_cmpLT [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {P : 𝚺ᴬ₁.Semisentence 2} {Q : 𝚷ᴬ₁.Semisentence 2} {a b : V} :
    V ⊧/![a, b] (cmpLT P Q).val ↔
      WitnessLT (fun w ↦ V ⊧/![w, a] P.val) (fun w ↦ V ⊧/![w, b] Q.val) := by
  simp [cmpLT, WitnessLT, Semiformula.ballLTSucc, lt_succ_iff_le];

lemma exists_cheapest [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {ι : Type*} [Finite ι] (P : ι → V → Prop)
    (hP : ∀ i, 𝚺ᴬ₁-Predicate (P i)) (o : ι → ℕ) (h : ∃ i w, P i w) :
    ∃ j, (∀ i, o i < o j → WitnessLT (P j) (P i)) ∧ ∀ i, o j ≤ o i → WitnessLE (P j) (P i) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨i₀, w₀, h₀⟩ := h;
  obtain ⟨w, ⟨i₁, h₁⟩, hw⟩ : ∃ w, (∃ i, P i w) ∧ ∀ v < w, ¬∃ i, P i v :=
    InductionOnHierarchy.least_number_sigma 𝚺 1
      (Bounding.HierarchySymbol.Definable.fintype_exs hP)
      ⟨i₀, h₀⟩;
  obtain ⟨j, hj, hmin⟩ := (InvImage.wf o wellFounded_lt).has_min {i | P i w} ⟨i₁, h₁⟩;
  use j;
  and_intros;
  · intro i hi;
    use w, hj;
    intro v hv hv';
    rcases hv.lt_or_eq with hlt | rfl;
    · exact hw v hlt ⟨i, hv'⟩;
    · exact hmin i hv' hi;
  · exact fun i _ ↦ ⟨w, hj, fun v hv hv' ↦ hw v hv ⟨i, hv'⟩⟩;

end comparison

variable {κ α : Type*} [Nonempty κ] [DecidableEq α] {A : ProvabilityLogic.Formula α}
  (T : ArithmeticTheory) [T.Presentation 𝚺 1] (M : StrongReflexiveCountermodel κ A)
  [Fintype M.World]
  (σ : ArithmeticSentence) (θ : ℬ[<, ℒₒᵣ].Semisentence 1)

section stx

open Classical in
/-- The targets of the transitions from `x`. -/
def next (x : M.extendRoot.World) : Finset M.extendRoot.World :=
  {z | (x ≺ z ∧ z ≠ some M.u) ∨ (x = some M.root ∧ z = some M.u)}

variable {M} in
@[simp] lemma mem_next {x z : M.extendRoot.World} :
    z ∈ next M x ↔ (x ≺ z ∧ z ≠ some M.u) ∨ (x = some M.root ∧ z = some M.u) := by
  simp [next];

variable {M} in
lemma rel_of_mem_next {x z : M.extendRoot.World} (h : z ∈ next M x) : x ≺ z := by
  rcases mem_next.mp h with h | ⟨rfl, rfl⟩;
  · exact h.1;
  · exact M.root_rel_u;

open Classical in
/-- A total order on the worlds of `M.extendRoot` in which `u` is the largest; it breaks ties
between equally cheap tolls. -/
def ord (z : M.extendRoot.World) : ℕ :=
  if z = some M.u then Fintype.card M.extendRoot.World else Fintype.equivFin _ z

variable {M} in
lemma ord_injective : Function.Injective (ord M) := by
  intro a b h;
  unfold ord at h;
  split_ifs at h with ha hb hb;
  · exact ha.trans hb.symm;
  · exact absurd h (Fintype.equivFin _ b).isLt.ne';
  · exact absurd h (Fintype.equivFin _ a).isLt.ne;
  · exact (Fintype.equivFin _).injective (Fin.val_injective h);

def prfNegSigma : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w e. ∃ n, !(negGraph ℒₒᵣ) n e ∧ !(proof T).sigma w n”

def prfNegPi : 𝚷ᴬ₁.Semisentence 2 := .mkPi
  “w e. ∀ n, !(negGraph ℒₒᵣ) n e → !(proof T).pi w n”

open Classical in
/-- The tolls of the gate into `z`. -/
def tollSigma (z : M.extendRoot.World) : 𝚺ᴬ₁.Semisentence 2 :=
  if z = some M.u then .mkSigma “w e. !θ.val w” else prfNegSigma T

open Classical in
def tollPi (z : M.extendRoot.World) : 𝚷ᴬ₁.Semisentence 2 :=
  if z = some M.u then .mkPi “w e. !θ.val w” else prfNegPi T

variable {n : ℕ} (t : M.extendRoot.World → ArithmeticSemiterm Empty n)

def moveAux (x y : M.extendRoot.World) : ArithmeticSemisentence n :=
  (⩕ z ∈ {z ∈ next M x | ord M z < ord M y},
    (cmpLT (tollSigma T M θ y) (tollPi T M θ z)).val/[t y, t z]) ⋏
  (⩕ z ∈ {z ∈ next M x | ord M y ≤ ord M z},
    (cmpLE (tollSigma T M θ y) (tollPi T M θ z)).val/[t y, t z])

def chainAux : List M.extendRoot.World → ArithmeticSemisentence n
  |          [] => ⊥
  |         [_] => ⊤
  | y :: x :: ε => chainAux (x :: ε) ⋏ moveAux T M θ t x y

open Classical in
def notPayableAux (z : M.extendRoot.World) : ArithmeticSemisentence n :=
  if z = some M.u then Rew.embSubsts ![] ▹ ∼σ else T.consistentWith.val/[t z]

section rew

variable {n' : ℕ} (w : Fin n → ArithmeticSemiterm Empty n')

lemma rew_chainAux (ε : List M.extendRoot.World) :
    Rew.subst w ▹ chainAux T M θ t ε = chainAux T M θ (fun z ↦ Rew.subst w (t z)) ε := by
  match ε with
  |          [] => simp [chainAux];
  |         [_] => simp [chainAux];
  | _ :: x :: ε =>
    simp [chainAux, moveAux, rew_chainAux (x :: ε), Finset.map_conj', Function.comp_def,
      ← TransitiveRewriting.comp_app, Rew.subst_comp_subst, Matrix.comp_vecCons',
      Matrix.constant_eq_singleton];

omit [Fintype M.World] in
lemma rew_notPayableAux (z : M.extendRoot.World) :
    Rew.subst w ▹ notPayableAux T M σ t z = notPayableAux T M σ (fun z ↦ Rew.subst w (t z)) z := by
  unfold notPayableAux;
  split_ifs <;> simp [← TransitiveRewriting.comp_app, Rew.subst_comp_embSubsts,
    Rew.subst_comp_subst, Matrix.empty_eq];

end rew

/-- The sequences from the root `none` to `x` along the transitions, listed from `x`. -/
abbrev EChain (x : M.extendRoot.World) :=
  {ε : List M.extendRoot.World // ε.ChainI (fun a b ↦ a ∈ next M b) x none}

variable [M.IsGL]

instance (x : M.extendRoot.World) : Finite (EChain M x) := by
  have mono {a b : M.extendRoot.World} {l : List M.extendRoot.World}
      (h : l.ChainI (fun a b ↦ a ∈ next M b) a b) : l.ChainI (fun a b ↦ b ≺ a) a b := by
    induction h with
    | singleton => exact .singleton _;
    | cons hR _ ih => exact .cons (rel_of_mem_next hR) ih;
  exact Finite.of_injective _
    (Subtype.impEmbedding _ _ fun _ ↦ mono).injective;

def HAux (x : M.extendRoot.World) : ArithmeticSemisentence n :=
  haveI := Fintype.ofFinite (EChain M x);
  ⩖ ε : EChain M x, chainAux T M θ t ε

def deltaAux (x : M.extendRoot.World) : ArithmeticSemisentence n :=
  HAux T M θ t x ⋏ ⩕ z ∈ next M x, notPayableAux T M σ t z

/-- The modified Solovay sentence `Λ x`: the traveler's final stop is `x`.

- [Bek90, §6 Theorem 2]
-/
def _root_.FFL.FirstOrder.Theory.modifiedSolovay (x : M.extendRoot.World) : ArithmeticSentence :=
  exclusiveMultifixedpoint
    (fun j ↦ deltaAux T M σ θ (fun z ↦ #(Fintype.equivFin _ z)) ((Fintype.equivFin _).symm j))
    (Fintype.equivFin _ x)

abbrev move (x y : M.extendRoot.World) : ArithmeticSentence :=
  moveAux T M θ (fun z ↦ ⌜T.modifiedSolovay M σ θ z⌝) x y

abbrev chain (ε : List M.extendRoot.World) : ArithmeticSentence :=
  chainAux T M θ (fun z ↦ ⌜T.modifiedSolovay M σ θ z⌝) ε

abbrev H (x : M.extendRoot.World) : ArithmeticSentence :=
  HAux T M θ (fun z ↦ ⌜T.modifiedSolovay M σ θ z⌝) x

abbrev notPayable (z : M.extendRoot.World) : ArithmeticSentence :=
  notPayableAux T M σ (fun z ↦ ⌜T.modifiedSolovay M σ θ z⌝) z

lemma H_sigma_one (x : M.extendRoot.World) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (H T M σ θ x) := by
  have h (ε : List M.extendRoot.World) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (chain T M σ θ ε) := by
    induction ε with
    | nil => simp [chainAux];
    | cons y ε ih => rcases ε with _ | ⟨x, ε⟩ <;> simp_all [chainAux, moveAux];
  simp [HAux, h];

lemma modifiedSolovay_diag (x : M.extendRoot.World) :
    𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ x 🡘 H T M σ θ x ⋏ ⩕ z ∈ next M x, notPayable T M σ θ z := by
  have : 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ x 🡘
      (Rew.subst fun j ↦ ⌜T.modifiedSolovay M σ θ ((Fintype.equivFin _).symm j)⌝) ▹
        deltaAux T M σ θ (fun z ↦ #(Fintype.equivFin _ z)) x := by
    simpa [Theory.modifiedSolovay] using! exclusiveMultidiagonal (i := Fintype.equivFin _ x)
      (fun j ↦ deltaAux T M σ θ (fun z ↦ #(Fintype.equivFin _ z)) ((Fintype.equivFin _).symm j));
  simpa [deltaAux, HAux, Finset.map_conj', Finset.map_udisj, Function.comp_def, rew_chainAux,
    rew_notPayableAux] using! this;

end stx

section model

variable [M.IsGL] (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

open Classical in
/-- `w` is a toll of the gate into `z`. -/
def Toll (z : M.extendRoot.World) (w : V) : Prop :=
  if z = some M.u then V ⊧/![w] θ.val else Proof T w ⌜∼T.modifiedSolovay M σ θ z⌝

open Classical in
/-- The gate into `z` is payable. -/
def Payable (z : M.extendRoot.World) : Prop :=
  if z = some M.u then V ⊧/![] σ else Provable T (⌜∼T.modifiedSolovay M σ θ z⌝ : V)

/-- The traveler at `x` moves to `y`. -/
def Move (x y : M.extendRoot.World) : Prop :=
  y ∈ next M x ∧
    (∀ z ∈ next M x, ord M z < ord M y → WitnessLT (Toll T M σ θ V y) (Toll T M σ θ V z)) ∧
    (∀ z ∈ next M x, ord M y ≤ ord M z → WitnessLE (Toll T M σ θ V y) (Toll T M σ θ V z))

/-- The traveler reaches `x`. -/
abbrev Reach (x : M.extendRoot.World) : Prop := Relation.ReflTransGen (Move T M σ θ V) none x

/-- The traveler's final stop is `x`. -/
def _root_.FFL.FirstOrder.Theory.ModifiedSolovay (x : M.extendRoot.World) : Prop :=
  Reach T M σ θ V x ∧ ∀ z ∈ next M x, ¬Payable T M σ θ V z

variable {T M σ θ V} {x y z : M.extendRoot.World}

@[simp] lemma val_tollSigma {w : V} :
    V ⊧/![w, ⌜T.modifiedSolovay M σ θ z⌝] (tollSigma T M θ z).val ↔ Toll T M σ θ V z w := by
  unfold tollSigma Toll;
  split_ifs <;> simp [prfNegSigma, Sentence.quote_def, Semiformula.quote_def];

@[simp] lemma val_tollPi {w : V} :
    V ⊧/![w, ⌜T.modifiedSolovay M σ θ z⌝] (tollPi T M θ z).val ↔ Toll T M σ θ V z w := by
  unfold tollPi Toll;
  split_ifs <;> simp [prfNegPi, Sentence.quote_def, Semiformula.quote_def];

@[simp] lemma val_move :
    V ⊧/![] (move T M σ θ x y) ↔
      (∀ z ∈ next M x, ord M z < ord M y → WitnessLT (Toll T M σ θ V y) (Toll T M σ θ V z)) ∧
      (∀ z ∈ next M x, ord M y ≤ ord M z → WitnessLE (Toll T M σ θ V y) (Toll T M σ θ V z)) := by
  simp [moveAux];

@[simp] lemma val_H : V ⊧/![] (H T M σ θ x) ↔ Reach T M σ θ V x := by
  suffices (∃ ε : EChain M x, V ⊧/![] (chain T M σ θ ε.val)) ↔ Reach T M σ θ V x by
    simpa [HAux] using this;
  constructor;
  · rintro ⟨⟨ε, hε⟩, hc⟩;
    generalize hn : (none : M.extendRoot.World) = r at hε;
    induction hε with
    | singleton => exact hn ▸ .refl;
    | @cons a b _ _ hR hC ih =>
      obtain ⟨l, rfl⟩ := hC.tail_exists;
      have : V ⊧/![] (chain T M σ θ (b :: l)) ∧ V ⊧/![] (move T M σ θ b a) := by
        simpa [-val_move, chainAux] using hc;
      exact .tail (ih hn this.1) ⟨hR, by simpa using this.2⟩;
  · intro h;
    induction h with
    | refl => exact ⟨⟨[none], .singleton _⟩, by simp [chainAux]⟩;
    | tail _ hs ih =>
      obtain ⟨⟨ε, hε⟩, hc⟩ := ih;
      obtain ⟨l, rfl⟩ := hε.tail_exists;
      exact ⟨⟨_, hε.cons hs.1⟩, by simpa [-val_move, chainAux] using ⟨hc, by simpa using hs.2⟩⟩;

@[simp] lemma val_modifiedSolovay :
    V ⊧/![] (T.modifiedSolovay M σ θ x) ↔ T.ModifiedSolovay M σ θ V x := by
  have hn (z : M.extendRoot.World) : V ⊧/![] (notPayable T M σ θ z) ↔ ¬Payable T M σ θ V z := by
    unfold notPayable notPayableAux Payable;
    split_ifs <;> simp [Theory.ConsistentWith.quote_iff];
  simpa [models_iff, hn, Theory.ModifiedSolovay] using
    consequence_iff.mp (Theory.Proof.sound (modifiedSolovay_diag T M σ θ x)) V inferInstance

lemma payable_iff_exists_toll (hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val) :
    Payable T M σ θ V z ↔ ∃ w, Toll T M σ θ V z w := by
  unfold Payable Toll;
  split_ifs;
  exacts [hθσ, .rfl];

lemma Move.exists_toll (h : Move T M σ θ V x y) : ∃ w, Toll T M σ θ V y w :=
  let ⟨w, hw, _⟩ := h.2.2 y h.1 le_rfl; ⟨w, hw⟩

lemma Move.unique {y₁ y₂ : M.extendRoot.World} (h₁ : Move T M σ θ V x y₁)
    (h₂ : Move T M σ θ V x y₂) : y₁ = y₂ := by
  wlog hlt : ord M y₁ < ord M y₂ generalizing y₁ y₂;
  · rcases (not_lt.mp hlt).lt_or_eq with hlt | heq;
    · exact (this h₂ h₁ hlt).symm;
    · exact ord_injective heq.symm;
  exfalso;
  obtain ⟨w₁, hw₁, hy₂⟩ := h₁.2.2 y₂ h₂.1 hlt.le;
  obtain ⟨w₂, hw₂, hy₁⟩ := h₂.2.1 y₁ h₁.1 hlt;
  rcases lt_or_ge w₂ w₁ with hw | hw;
  · exact hy₂ w₂ hw hw₂;
  · exact hy₁ w₁ hw hw₁;

lemma Reach.provable (hx : x ≠ none) (hu : x ≠ some M.u) (h : Reach T M σ θ V x) :
    Provable T (⌜∼T.modifiedSolovay M σ θ x⌝ : V) := by
  rcases h.cases_tail with rfl | ⟨_, _, hs⟩;
  · contradiction;
  · obtain ⟨w, hw⟩ := hs.exists_toll;
    exact ⟨w, by simpa [Toll, hu] using hw⟩;

lemma Reach.models_sigma (hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val)
    (h : Reach T M σ θ V (some M.u)) : V ⊧/![] σ := by
  rcases h.cases_tail with h | ⟨_, _, hs⟩;
  · cases h;
  · obtain ⟨w, hw⟩ := hs.exists_toll;
    exact hθσ.mpr ⟨w, by simpa [Toll] using hw⟩;

lemma Reach.disjunction (hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val) (h : Reach T M σ θ V x) :
    T.ModifiedSolovay M σ θ V x ∨ ∃ y, x ≺ y ∧ T.ModifiedSolovay M σ θ V y := by
  induction x using (IsConverseWellFounded.cwf (rel := M.extendRoot.Rel)).induction with
  | h x ih =>
    by_cases hx : T.ModifiedSolovay M σ θ V x;
    · simp [hx];
    right;
    obtain ⟨z, hz, hzp⟩ : ∃ z ∈ next M x, Payable T M σ θ V z := by
      simpa [Theory.ModifiedSolovay, h] using hx;
    obtain ⟨⟨y, hy⟩, hy₁, hy₂⟩ := exists_cheapest (ι := {z // z ∈ next M x})
      (fun z ↦ Toll T M σ θ V z.val)
      (fun z ↦ FFL.FirstOrder.Bounding.HierarchySymbol.Defined.to_definable
        (.mkSigma ((tollSigma T M θ z.val).val/[#0, ⌜T.modifiedSolovay M σ θ z.val⌝]))
        (.mk fun v ↦ by simp))
      (fun z ↦ ord M z.val) ⟨⟨z, hz⟩, (payable_iff_exists_toll hθσ).mp hzp⟩;
    have hs : Move T M σ θ V x y := ⟨hy, fun z hz ↦ hy₁ ⟨z, hz⟩, fun z hz ↦ hy₂ ⟨z, hz⟩⟩;
    rcases ih y (rel_of_mem_next hy) (h.tail hs) with hy' | ⟨w, hyw, hw⟩;
    · exact ⟨y, rel_of_mem_next hy, hy'⟩;
    · exact ⟨w, IsTrans.trans _ _ _ (rel_of_mem_next hy) hyw, hw⟩;

lemma ModifiedSolovay.exclusive (hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val) (ne : x ≠ y) :
    T.ModifiedSolovay M σ θ V x → ¬T.ModifiedSolovay M σ θ V y := by
  rintro ⟨hx, hxt⟩;
  by_contra hy;
  obtain ⟨hy, hyt⟩ := hy;
  have key {a b : M.extendRoot.World} (hab : Relation.ReflTransGen (Move T M σ θ V) a b)
      (ne : a ≠ b) (ha : ∀ z ∈ next M a, ¬Payable T M σ θ V z) : False := by
    obtain ⟨c, hac, _⟩ := hab.cases_head.resolve_left ne;
    exact ha c hac.1 ((payable_iff_exists_toll hθσ).mpr hac.exists_toll);
  have U : Relator.RightUnique (Move T M σ θ V) := fun _ _ _ ↦ Move.unique;
  rcases Relation.ReflTransGen.total_of_right_unique U hx hy with h | h;
  · exact key h ne hxt;
  · exact key h ne.symm hyt;

lemma ModifiedSolovay.consistent (hxy : x ≺ y) (hy : y ≠ some M.u)
    (h : T.ModifiedSolovay M σ θ V x) : ¬Provable T (⌜∼T.modifiedSolovay M σ θ y⌝ : V) := by
  simpa [Payable, hy] using h.2 y (by simp [hxy, hy]);

lemma disjunctive (hθσ : V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val) :
    ∃ x, T.ModifiedSolovay M σ θ V x := by
  rcases Reach.disjunction (M := M) (T := T) hθσ .refl with h | ⟨_, _, h⟩ <;>
    exact ⟨_, h⟩;

end model

section

open Model.World RootedModel

variable {M σ θ} [M.IsGL]

lemma provable_modifiedSolovay_imp_consistent {i j : M.extendRoot.World} (hij : i ≺ j)
    (hj : j ≠ some M.u) :
    𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 T.standardProvability.dia (T.modifiedSolovay M σ θ j) :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def] using! ModifiedSolovay.consistent hij hj

variable (M σ θ) in
open Classical in
def _root_.FFL.FirstOrder.Theory.modifiedSolovayRealization : Realization α ℒₒᵣ :=
  ⟨fun a ↦ ⩖ i ∈ { i : M.extendRoot.World | i ⊩ #a }, T.modifiedSolovay M σ θ i⟩

variable (M σ θ) in
lemma provable_provable_sigma_imp [𝗜𝚺₁ ⪯ T] :
    𝗜𝚺₁ ⊢ T.standardProvability σ 🡒 ∼T.modifiedSolovay M σ θ none := by
  have h₁ : 𝗜𝚺₁ ⊢ σ 🡒 ∼T.modifiedSolovay M σ θ (some M.root) :=
    complete _ _ fun (V : Type) _ _ ↦ by
      simpa [models_iff] using fun (hσ : V ⊧/![] σ) (h : T.ModifiedSolovay M σ θ V _) ↦
        h.2 (some M.u) (by simp) (by simpa [Payable] using hσ);
  have h₂ : 𝗜𝚺₁ ⊢ T.standardProvability σ 🡒 T.standardProvability (∼T.modifiedSolovay M σ θ _) :=
    T.standardProvability.mono' h₁;
  have h₃ : 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ none 🡒
      ∼T.standardProvability (∼T.modifiedSolovay M σ θ (some M.root)) :=
    complete _ _ fun (V : Type) _ _ ↦ by
      simpa [models_iff, standardProvability_def] using! fun h ↦
        ModifiedSolovay.consistent (x := none) (y := some M.root) trivial
          ((Option.some_injective _).ne (ne_of_irrefl M.root_rel_u)) h;
  cl_prover [h₂, h₃];

variable (hθ : 𝗜𝚺₁ ⊢ σ 🡘 ∃¹ θ.val)
include hθ

private lemma models_sigma_iff (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    V ⊧/![] σ ↔ ∃ w, V ⊧/![w] θ.val := by
  simpa [models_iff] using consequence_iff.mp (Theory.Proof.sound hθ) V inferInstance

lemma provable_modifiedSolovay_imp_not_modifiedSolovay {i j : M.extendRoot.World} (ne : i ≠ j) :
    𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 ∼T.modifiedSolovay M σ θ j :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using! ModifiedSolovay.exclusive (models_sigma_iff hθ V) ne

variable (M) in
lemma provable_disjunction_modifiedSolovay : 𝗜𝚺₁ ⊢ ⩖ i, T.modifiedSolovay M σ θ i :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using! disjunctive (models_sigma_iff hθ V)

variable (M) in
lemma provable_neg_sigma_imp : 𝗜𝚺₁ ⊢ ∼σ 🡒 ∼T.modifiedSolovay M σ θ (some M.u) :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff] using fun (hσ : ¬V ⊧/![] σ) (h : T.ModifiedSolovay M σ θ V (some M.u)) ↦
      hσ (h.1.models_sigma (models_sigma_iff hθ V))

variable [𝗜𝚺₁ ⪯ T]

open Classical in
lemma ModifiedSolovay.provable_disjunction {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {x : M.extendRoot.World} (h : T.ModifiedSolovay M σ θ V x) :
    Provable T (⌜T.modifiedSolovay M σ θ x ⋎
      ⩖ y ∈ {y : M.extendRoot.World | x ≺ y}, T.modifiedSolovay M σ θ y⌝ : V) := by
  have h₁ : T.internalize V ⊢ ⌜H T M σ θ x 🡒 T.modifiedSolovay M σ θ x ⋎
      ⩖ y ∈ {y : M.extendRoot.World | x ≺ y}, T.modifiedSolovay M σ θ y⌝ :=
    internal_provable_of_outer_provable <| WeakerThan.pbl (𝓢 := 𝗜𝚺₁) <|
      complete _ _ fun (V : Type) _ _ ↦ by
        simpa [models_iff] using! Reach.disjunction (models_sigma_iff hθ V);
  have h₂ : T.internalize V ⊢ ⌜H T M σ θ x⌝ :=
    Bootstrapping.Arithmetic.sigma_one_provable_of_models T (H_sigma_one T M σ θ x)
      (by simpa [models_iff] using! h.1);
  exact tprovable_tquote_iff_provable_quote.mp ((by simpa using! h₁) ⨀ h₂);

open Classical in
lemma ModifiedSolovay.box_disjunction {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {x : M.extendRoot.World} (hx : x ≠ none) (hu : x ≠ some M.u)
    (h : T.ModifiedSolovay M σ θ V x) :
    Provable T (⌜⩖ y ∈ {y : M.extendRoot.World | x ≺ y}, T.modifiedSolovay M σ θ y⌝ : V) := by
  have h₁ := tprovable_tquote_iff_provable_quote.mpr
    (ModifiedSolovay.provable_disjunction T hθ h);
  have h₂ : T.internalize V ⊢ ∼⌜T.modifiedSolovay M σ θ x⌝ := by
    simpa using! tprovable_tquote_iff_provable_quote.mpr (Reach.provable hx hu h.1);
  exact tprovable_tquote_iff_provable_quote.mp (of_A_of_N (by simpa using! h₁) h₂);

open Classical in
lemma provable_modifiedSolovay_imp_box_disjunction {i : M.extendRoot.World}
    (hi : i ≠ none) (hu : i ≠ some M.u) :
    𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒
      T.standardProvability (⩖ j ∈ { j : M.extendRoot.World | i ≺ j }, T.modifiedSolovay M σ θ j) :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def] using! ModifiedSolovay.box_disjunction T hθ hi hu

variable (M) in
open Classical in
lemma provable_modifiedSolovay_u_imp_box :
    𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ (some M.u) 🡒 T.standardProvability
      (T.modifiedSolovay M σ θ (some M.u) ⋎
        ⩖ j ∈ { j : M.extendRoot.World | some M.u ≺ j }, T.modifiedSolovay M σ θ j) :=
  complete _ _ fun (V : Type) _ _ ↦ by
    simpa [models_iff, standardProvability_def] using! ModifiedSolovay.provable_disjunction T hθ

variable {i : M.extendRoot.World}

private lemma mainlemma_aux (hi : i ≠ none) {B : ProvabilityLogic.Formula α}
    (hB : B ∈ A.subfmls) :
    (i ⊩ B → 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 T.modifiedSolovayRealization M σ θ T B) ∧
    (i ⊮ B → 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 ∼T.modifiedSolovayRealization M σ θ T B) := by
  classical
  induction B generalizing i with
  | falsum => simp [Formula.standardInterpret, Formula.interpret];
  | atom a =>
    constructor;
    · exact fun h ↦ right_Fdisj'_intro _ _ (by simpa using h);
    · exact fun h ↦ CN_of_CN_right <| left_Fdisj'_intro _ _ fun j hj ↦
        provable_modifiedSolovay_imp_not_modifiedSolovay T hθ <| by
          rintro rfl;
          simp_all;
  | imp B C ihB ihC =>
    exact Formula.interpret_imp_of (ihB hi (Formula.subfmls_trans hB (by grind)))
      (ihC hi (Formula.subfmls_trans hB (by grind)));
  | box B ih =>
    replace ih := fun {j} (hj : j ≠ none) ↦ ih hj (Formula.subfmls_trans hB (by grind));
    have hne {j : M.extendRoot.World} (Rij : i ≺ j) : j ≠ none := by rintro rfl; simp_all;
    have hu : some M.u ⊩ □B → some M.u ⊩ B :=
      fun h ↦ extendRoot.forces_some.mpr <|
        M.isReflexiveOf_u B (FormulaFinset.mem_prebox.mpr hB) (extendRoot.forces_some.mp h);
    constructor;
    · intro h;
      have h₁ : 𝗜𝚺₁ ⊢ (⩖ j ∈ { j : M.extendRoot.World | i ≺ j }, T.modifiedSolovay M σ θ j) 🡒
          T.modifiedSolovayRealization M σ θ T B :=
        left_Fdisj'_intro _ _ fun j hj ↦ (ih (hne (by simpa using hj))).1 (h j (by simpa using hj));
      rcases eq_or_ne i (some M.u) with rfl | hiu;
      · exact C_trans (provable_modifiedSolovay_u_imp_box T M hθ) <|
          T.standardProvability.mono' <| left_A_intro ((ih hi).1 (hu h)) h₁;
      · exact C_trans (provable_modifiedSolovay_imp_box_disjunction T hθ hi hiu) <|
          T.standardProvability.mono' h₁;
    · intro h;
      obtain ⟨j, Rij, hj⟩ := not_forces_box.mp h;
      obtain ⟨y, ⟨Riy, hy⟩, hymax⟩ :=
        M.extendRoot.terminalOf { y | i ≺ y ∧ y ⊮ B } ⟨j, Rij, hj⟩;
      have hyu : y ≠ some M.u := by
        rintro rfl;
        exact hy <| hu fun z Ryz ↦ of_not_not fun hz ↦
          hymax z ⟨IsTrans.trans _ _ _ Riy Ryz, hz⟩ Ryz;
      exact C_trans (provable_modifiedSolovay_imp_consistent T Riy hyu) <| contra <|
        T.standardProvability.mono' <| CN_of_CN_right <| (ih (hne Riy)).2 hy;

/-- - [Bek90, §6 Lemma 2]
- [AB05, Lemma 53]
-/
theorem mainlemma (hi : i ≠ none) {B : ProvabilityLogic.Formula α} (hB : B ∈ A.subfmls) :
    i ⊩ B → 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 T.modifiedSolovayRealization M σ θ T B :=
  (mainlemma_aux T hθ hi hB).1

/-- - [Bek90, §6 Lemma 2]
- [AB05, Lemma 53]
-/
theorem mainlemma_neg (hi : i ≠ none) {B : ProvabilityLogic.Formula α} (hB : B ∈ A.subfmls) :
    i ⊮ B → 𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ i 🡒 ∼T.modifiedSolovayRealization M σ θ T B :=
  (mainlemma_aux T hθ hi hB).2

/-- - [Bek90, §6 Theorem 2]
- [AB05, Lemma 51]
-/
theorem reflection :
    𝗜𝚺₁ ⊢ T.standardProvability.conItr M.height 🡒 T.modifiedSolovayRealization M σ θ T A 🡒
      T.standardProvability σ 🡒 σ := by
  classical
  have h₁ {z : M.World} (hr : z ≠ M.root) (hu : z ≠ M.u) :
      𝗜𝚺₁ ⊢ T.modifiedSolovay M σ θ (some z) 🡒 T.standardProvability^[z.rank + 1] ⊥ := by
    induction z using WellFounded.induction IsConverseWellFounded.cwf (r := flip M.Rel) with
    | h z ih =>
      suffices 𝗜𝚺₁ ⊢ (⩖ j ∈ { j : M.extendRoot.World | some z ≺ j }, T.modifiedSolovay M σ θ j) 🡒
          T.standardProvability^[z.rank] ⊥ by
        simpa only [Function.iterate_succ_apply'] using
          C_trans (provable_modifiedSolovay_imp_box_disjunction T hθ (by simp) (by simpa using hu))
            (T.standardProvability.mono' this);
      apply left_Fdisj'_intro;
      rintro (_ | y) hy;
      · simp at hy;
      · replace hy : z ≺ y := by simpa using hy;
        exact C_trans (ih y hy (by rintro rfl; exact not_rel_root hy)
          (by rintro rfl; exact hr <| M.eq_root_of_rel_u z hy)) <|
          T.standardProvability.provable_boxItr_bot_mono <| rank_lt_of_rel hy;
  have h₂ : 𝗜𝚺₁ ⊢ (⩖ j, T.modifiedSolovay M σ θ j) 🡒 ∼T.standardProvability^[M.height] ⊥ 🡒
      T.standardProvability σ 🡒 ∼σ 🡒 T.modifiedSolovay M σ θ (some M.root) := by
    apply left_Udisj_intro;
    rintro (_ | z);
    · cl_prover [provable_provable_sigma_imp T M σ θ];
    rcases eq_or_ne z M.root with rfl | hr;
    · cl_prover;
    rcases eq_or_ne z M.u with rfl | hu;
    · cl_prover [provable_neg_sigma_imp T M hθ];
    cl_prover [C_trans (h₁ hr hu) <| T.standardProvability.provable_boxItr_bot_mono <|
      rank_lt_height <| M.root_rel z hr];
  have h₃ : 𝗜𝚺₁ ⊢ T.standardProvability.conItr M.height 🡒 T.standardProvability σ 🡒 ∼σ 🡒
      T.modifiedSolovay M σ θ (some M.root) :=
    h₂ ⨀ provable_disjunction_modifiedSolovay T M hθ;
  cl_prover [h₃, mainlemma_neg T hθ (Option.some_ne_none M.root) Formula.mem_subfmls_self <|
    extendRoot.forces_some.not.mpr M.root_not_forces];

end

end FirstOrder.Arithmetic.Bootstrapping.ModifiedSolovaySentences

end

end FFL

end
