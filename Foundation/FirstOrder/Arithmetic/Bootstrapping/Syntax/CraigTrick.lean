module

public import Foundation.FirstOrder.Arithmetic.ISigma1.Prenex
public import Foundation.FirstOrder.Arithmetic.R0.Representation
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Theory
public import Foundation.FirstOrder.Syntax.Classical.Padding
public import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-!
# Craig's trick

Every recursively enumerable theory has a primitive recursive axiomatization, its Craig companion.
Also, the theorems of an r.e. theory form an r.e. set.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Semiformula

open Encodable

variable {L : Language} {ξ : Type*} {n : ℕ}

lemma weight_succ (k : ℕ) :
    (weight (k + 1) : Semiformula L ξ n) = ⊤ ⋏ weight k := by
  simp [weight, List.replicate_succ];

variable [L.Encodable] [Encodable ξ]

lemma encode_weight_succ (k : ℕ) :
    encode (weight (k + 1) : Semiformula L ξ n) =
      Nat.pair 4 (Nat.pair (encode (⊤ : Semiformula L ξ n))
        (encode (weight k : Semiformula L ξ n))) + 1 := by
  rw [weight_succ]; rfl;

private lemma left_lt_pair4 (a b : ℕ) : a < Nat.pair 4 (Nat.pair a b) + 1 := by
  have := Nat.left_le_pair a b;
  have := Nat.right_le_pair 4 (Nat.pair a b);
  omega;

private lemma right_lt_pair4 (a b : ℕ) : b < Nat.pair 4 (Nat.pair a b) + 1 := by
  have := Nat.right_le_pair a b;
  have := Nat.right_le_pair 4 (Nat.pair a b);
  omega;

lemma le_encode_weight (k : ℕ) :
    k ≤ encode (weight k : Semiformula L ξ n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [encode_weight_succ];
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (right_lt_pair4 _ _));

lemma encode_padding (φ : Semiformula L ξ n) (k : ℕ) :
    encode (φ.padding k) =
      Nat.pair 4 (Nat.pair (encode φ) (encode (weight k : Semiformula L ξ n))) + 1 := rfl

lemma encode_lt_encode_padding (φ : Semiformula L ξ n) (k : ℕ) :
    encode φ < encode (φ.padding k) := by
  simp only [encode_padding]; exact left_lt_pair4 _ _;

lemma lt_encode_padding (φ : Semiformula L ξ n) (k : ℕ) :
    k < encode (φ.padding k) := by
  simp only [encode_padding];
  exact lt_of_le_of_lt (le_encode_weight (L := L) (ξ := ξ) (n := n) k) (right_lt_pair4 _ _);

lemma primrec_encode_weight :
    Primrec fun k : ℕ ↦ encode (weight k : Semiformula L ξ n) := by
  have step : Primrec₂ fun _ r : ℕ ↦
      Nat.pair 4 (Nat.pair (encode (⊤ : Semiformula L ξ n)) r) + 1 := by primrec;
  refine (Primrec.nat_rec₁ (encode (⊤ : Semiformula L ξ n)) step).of_eq ?_;
  intro k;
  induction k with
  | zero => simp [weight]
  | succ k ih => simp [encode_weight_succ, ih]

omit [Encodable ξ] in
@[primrec]
lemma primrec_weight [L.Primcodable] [Primcodable ξ] {α : Type*} [Primcodable α] {k : α → ℕ}
    (hk : Primrec k) : Primrec fun a ↦ (weight (k a) : Semiformula L ξ n) :=
  Primrec.encode_iff.mp <| primrec_encode_weight.comp hk

end FFL.FirstOrder.Semiformula

namespace FFL.FirstOrder.Theory

open FFL.FirstOrder.Arithmetic

variable {L : Language} [L.Encodable]

section
variable [L.Primcodable]

-- `[T.RE]` is spelled out instead of taken from a `variable`: the body does not use it, so Lean
-- would drop it from the signature and let the Craig companion be built for an arbitrary theory.
noncomputable def reCh (T : Theory L) [T.RE] : 𝚺ᴬ₁.Semisentence 1 :=
  .mkSigma (codeOfREPred (· ∈ Encodable.encode '' T)) <| by simp [codeOfREPred, codeOfPartrec']

variable (T : Theory L) [T.RE]

@[simp, grind .]
lemma rePred_codes_of_RE : REPred (· ∈ Encodable.encode '' T) :=
  ((Theory.RE.re.comp Computable.snd).and (PrimrecPred.computablePred
    (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) Primrec.fst)).to_re).projection.of_eq
    fun _ ↦ Iff.rfl

variable [L.LORDefinable]

lemma mem_of_reCh (σ : Sentence L) (h : ℕ ⊧/![⌜σ⌝] T.reCh.val) : σ ∈ T := by
  rcases (Set.mem_image ..).mp ((codeOfREPred_spec (rePred_codes_of_RE T)).mp h) with ⟨ρ, hρ, hρσ⟩;
  rwa [Encodable.encode_inj.mp (hρσ.trans (Sentence.quote_eq_encode_nat σ))] at hρ;

lemma reCh_of_mem (σ : Sentence L) (hσ : σ ∈ T) : ℕ ⊧/![⌜σ⌝] T.reCh.val :=
  (codeOfREPred_spec (rePred_codes_of_RE T)).mpr
    ((Set.mem_image ..).mpr ⟨σ, hσ, by simp [Sentence.quote_def, Semiformula.quote_eq_encode_nat]⟩)

noncomputable abbrev RE.numerable : 𝚺ᴬ₁-Numerable T where
  numeration := T.reCh
  mem_iff σ := ⟨T.mem_of_reCh σ, T.reCh_of_mem σ⟩

def craig : Theory L :=
  letI := RE.numerable T
  { φ | ∃ (σ : Sentence L) (s : ℕ), T.IsAxiomWitness s ⌜σ⌝ ∧ φ = σ.padding s}

end

attribute [local instance] RE.numerable

open Arithmetic.Bootstrapping FFL.Entailment Encodable

variable [L.LORDefinable] [L.Primcodable] {T : Theory L} [T.RE]

lemma mem_craig_codes_iff (n : ℕ) :
    n ∈ Encodable.encode '' T.craig ↔
      ∃ s < n, ∃ m < n, (decode₂ (Sentence L) m).isSome ∧
        n = Nat.pair 4 (Nat.pair m
          (encode (Semiformula.weight s : Sentence L))) + 1 ∧
        T.IsAxiomWitness s m := by
  constructor
  · rintro ⟨φ, ⟨σ, s, hs, rfl⟩, rfl⟩;
    use s, Semiformula.lt_encode_padding σ s, encode σ, Semiformula.encode_lt_encode_padding σ s;
    and_intros;
    · simp;
    · exact (Semiformula.encode_padding σ s).symm;
    · simpa [Sentence.quote_def, Semiformula.quote_eq_encode] using hs;
  · rintro ⟨s, _, m, _, hm, hn, hT⟩;
    obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hm;
    have hσm : encode σ = m := decode₂_eq_some.mp hσ;
    use σ.padding s;
    and_intros;
    · use σ, s;
      and_intros;
      · simpa [Sentence.quote_def, Semiformula.quote_eq_encode, hσm] using hT;
      · rfl;
    · exact (Semiformula.encode_padding σ s).trans <| by simpa [hσm] using hn.symm;

@[primrec]
lemma primrecPred_isAxiomWitness {α : Type*} [Primcodable α] {s m : α → ℕ}
    (hs : Primrec s) (hm : Primrec m) :
    PrimrecPred fun a ↦ T.IsAxiomWitness (s a) (m a) :=
  ((Arithmetic.delta0_primrec Empty.elim T.axiomMatrix.sigma_prop).comp
    (by primrec : Primrec fun a ↦ (s a ::ᵥ m a ::ᵥ List.Vector.nil : List.Vector ℕ 2))).of_eq
    fun a ↦ by simp [List.Vector.cons_get]

lemma primrecPred_craig_codes : PrimrecPred (· ∈ Encodable.encode '' T.craig) :=
  PrimrecPred.of_eq (by primrec) fun n ↦ (mem_craig_codes_iff n).symm

instance : T.craig.Primrec :=
  ⟨((primrecPred_craig_codes (T := T)).comp Primrec.encode).of_eq fun _ ↦ by simp⟩

/-- The theorems of an r.e. theory form an r.e. set. -/
lemma rePred_theory : REPred (· ∈ T.theory) := by
  have : REPred fun n : ℕ ↦ Provable T n := Arithmetic.rePred_iff_sigma1.mpr (by definability);
  exact (this.comp Computable.encode).of_eq fun σ ↦ by simp [← Sentence.quote_eq_encode_nat];

variable [L.DecidableEq]

instance : T.craig ⪯ T := WeakerThan.ofAxm! <| by
  rintro σ ⟨ρ, s, hρ, rfl⟩;
  exact mdp (C_of_E_mpr (Entailment.padding_iff ρ s))
    (by_axm (Theory.quote_mem_axiomClass_iff.mp (Theory.mem_axiomClass_iff.mpr ⟨s, hρ⟩)))

instance : T ⪯ T.craig := WeakerThan.ofAxm! <| by
  intro σ hσ;
  obtain ⟨s, hs⟩ := exists_isAxiomWitness (T := T) hσ
  have : σ.padding s ∈ T.craig := ⟨σ, s, hs, rfl⟩
  exact mdp (C_of_E_mp (Entailment.padding_iff σ s)) (by_axm this)

instance : T ≊ T.craig :=
  Equiv.antisymm_iff.mpr ⟨inferInstance, inferInstance⟩

instance [Consistent T] : Consistent T.craig :=
  Consistent.of_le inferInstance (inferInstance : T.craig ⪯ T)

end FFL.FirstOrder.Theory
