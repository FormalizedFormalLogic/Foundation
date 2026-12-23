module

public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Typed
public import Foundation.FirstOrder.LK.Simplified

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable]

variable {T : Theory L} [T.Presentation 𝚺 1]

namespace LK2.Derivation

variable (V)

noncomputable def Sequent.quote (Γ : Finset (Proposition L)) : V := ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V)

noncomputable instance : GödelQuote (Finset (Proposition L)) V := ⟨Sequent.quote V⟩

omit [L.DecidableEq] in
lemma Sequent.quote_def (Γ : Finset (Proposition L)) : ⌜Γ⌝ = ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V) := rfl

variable {V}

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_empty : (⌜(∅ : Finset (Proposition L))⌝ : V) = ∅ := by
  simp [Sequent.quote_def, emptyset_def]

@[simp] lemma Sequent.mem_quote_iff {Γ : Finset (Proposition L)} {φ} :
    ⌜φ⌝ ∈ (⌜Γ⌝ : V) ↔ φ ∈ Γ := by
  induction Γ using Finset.induction generalizing φ
  case empty => simp [Sequent.quote_def]
  case insert a Γ ha ih =>
    have : Exp.exp ⌜a⌝ + ∑ φ ∈ Γ, Exp.exp (⌜φ⌝ : V) = insert (⌜a⌝ : V) (⌜Γ⌝ : V) := by
      suffices ∑ φ ∈ Γ, Exp.exp ⌜φ⌝ = ⌜Γ⌝ by
        simpa [insert, bitInsert, (not_iff_not.mpr ih.symm).mp ha, add_comm]
      rw [Sequent.quote_def]
    simp only [quote_def, ha, not_false_eq_true, Finset.sum_insert, Finset.mem_insert]
    rw [this]
    simp [←ih]

lemma Sequent.quote_inj {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : V) = ⌜Δ⌝ → Γ = Δ := fun h ↦ by
  ext φ; rw [←Sequent.mem_quote_iff (V := V), h]; simp

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_singleton [L.DecidableEq] (φ : Proposition L) :
    (⌜({φ} : Finset (Proposition L))⌝ : V) = {⌜φ⌝} := by simp [Sequent.quote_def]; rfl

omit [L.DecidableEq] in
@[simp] lemma Sequent.quote_insert [L.DecidableEq] (Γ : Finset (Proposition L)) (φ) :
    (⌜(insert φ Γ)⌝ : V) = insert ⌜φ⌝ ⌜Γ⌝ := by
  by_cases hp : φ ∈ Γ
  · simp [Sequent.mem_quote_iff, hp, insert_eq_self_of_mem]
  · have : (⌜insert φ Γ⌝ : V) = Exp.exp ⌜φ⌝ + ⌜Γ⌝ := by simp [Sequent.quote_def, hp]
    simp [Sequent.mem_quote_iff, this, insert_eq, bitInsert, hp, add_comm]

omit [L.DecidableEq] in
lemma Sequent.mem_quote [L.DecidableEq] {x : V} {Γ : Finset (Proposition L)}
    (hx : x ∈ (⌜Γ⌝ : V)) : ∃ φ ∈ Γ, x = ⌜φ⌝ := by
  induction Γ using Finset.induction
  case empty => simp at hx
  case insert a Γ _ ih =>
    have : x = ⌜a⌝ ∨ x ∈ (⌜Γ⌝ : V) := by simpa using hx
    rcases this with (rfl | hx)
    · exact ⟨a, by simp⟩
    · rcases ih hx with ⟨p, hx, rfl⟩
      exact ⟨p, by simp [*]⟩

lemma Sequent.mem_quote_iff' {x : V} {Γ : Finset (Proposition L)} :
    x ∈ (⌜Γ⌝ : V) ↔ (∃ φ ∈ Γ, x = ⌜φ⌝) := by
  constructor
  · intro h; exact Sequent.mem_quote h
  · rintro ⟨p, hp, rfl⟩; simp [Sequent.mem_quote_iff, hp]

@[simp] lemma Sequent.quote_subset_quote {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : V) ⊆ ⌜Δ⌝ ↔ Γ ⊆ Δ :=
  ⟨fun h _ hp ↦
    Sequent.mem_quote_iff.mp <| h <| Sequent.mem_quote_iff.mpr hp,
    fun h x hx ↦ by rcases Sequent.mem_quote hx with ⟨φ, hφ, rfl⟩; simp [h hφ]⟩

lemma setShift_quote (Γ : Finset (Proposition L)) :
    setShift L (⌜Γ⌝ : V) = ⌜Finset.image Rewriting.shift Γ⌝ := by
  apply mem_ext
  intro x; simp only [mem_setShift_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Sequent.mem_quote hx with ⟨p, _, rfl⟩
    rw [←Semiformula.quote_shift, Sequent.mem_quote_iff]
    simpa using ⟨p, by simpa [Sequent.mem_quote_iff] using hx, rfl⟩
  · intro hx
    rcases Sequent.mem_quote hx with ⟨p', hp', rfl⟩
    rcases by simpa using hp' with ⟨p, hp, rfl⟩
    exact ⟨⌜p⌝, by simpa [Sequent.mem_quote_iff] using hp, by simp [Semiformula.quote_def]⟩

@[simp] lemma formulaSet_quote_finset (Γ : Finset (Proposition L)) :
    IsFormulaSet L (⌜Γ⌝ : V) := by
  intro x hx
  rcases LK2.Derivation.Sequent.mem_quote hx with ⟨p, _, rfl⟩;
  simp [Semiformula.quote_def]

noncomputable instance : GödelQuote (Finset (Proposition L)) (Bootstrapping.Sequent V L) :=
  ⟨fun Γ ↦ ⟨⌜Γ⌝, by simp⟩⟩

@[simp] lemma Sequent.typed_quote_val (Γ : Finset (Proposition L)) :
    (⌜Γ⌝ : Bootstrapping.Sequent V L).val = ⌜Γ⌝ := rfl

@[simp] lemma Sequent.quote_mem_quote {φ : Proposition L} {Γ : Finset (Proposition L)} :
    ⌜φ⌝ ∈ (⌜Γ⌝ : Bootstrapping.Sequent V L) ↔ φ ∈ Γ := by
  simp [Bootstrapping.Sequent.mem_iff, ←Semiformula.quote_def]

@[simp] lemma Sequent.typed_quote_insert (Γ : Finset (Proposition L)) (φ) :
    (⌜insert φ Γ⌝ : Bootstrapping.Sequent V L) = insert ⌜φ⌝ ⌜Γ⌝ := by
  ext; simp [Bootstrapping.Sequent.mem_iff, Semiformula.quote_def]

@[simp] lemma Sequent.typed_quote_empty :
    (⌜(∅ : Finset (Proposition L))⌝ : Bootstrapping.Sequent V L) = ∅ := rfl

@[simp] lemma Sequent.typed_quote_singleton (φ : Proposition L) :
    (⌜({φ} : Finset (Proposition L))⌝ : Bootstrapping.Sequent V L) = {⌜φ⌝} := by
  rw [show ({φ} : Finset (Proposition L)) = insert φ ∅ by simp]
  rw [Sequent.typed_quote_insert];
  simp [Sequent.insert_empty_eq_singleton]

@[simp] lemma setShift_typed_quote (Γ : Finset (Proposition L)) :
    (⌜Finset.image Rewriting.shift Γ⌝ : Bootstrapping.Sequent V L) =
      (⌜Γ⌝ : Bootstrapping.Sequent V L).shift := by
  apply Sequent.ext'
  simp [←setShift_quote]; rfl

lemma Sequent.typed_quote_inj {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : Bootstrapping.Sequent V L) = ⌜Δ⌝ → Γ = Δ := fun h ↦ by
  have : (⌜Γ⌝ : V) = ⌜Δ⌝ := by simpa using congr_arg Sequent.val h
  exact quote_inj this

lemma Sequent.coe_eq (Γ : Finset (Proposition L)) : (↑(⌜Γ⌝ : ℕ) : V) = ⌜Γ⌝ := by
  induction Γ using Finset.induction
  · simp
  case insert φ s h ih =>
    simp [insert_absolute, ih, Semiformula.coe_quote_eq_quote]

@[simp] lemma Sequent.typed_quote_subset_typed_quote {Γ Δ : Finset (Proposition L)} :
    (⌜Γ⌝ : Bootstrapping.Sequent V L) ⊆ ⌜Δ⌝ ↔ Γ ⊆ Δ := Sequent.quote_subset_quote

lemma isFormulaSet_sound {s : ℕ} : IsFormulaSet L s → ∃ S : Finset (Proposition L), ⌜S⌝ = s := by
  intro h
  have : ∀ x, ∃ φ : Proposition L, x ∈ s → ⌜φ⌝ = x := by
    intro x;
    by_cases hx : x ∈ s
    · simpa [hx] using (h x hx).sound
    · simp [hx]
  choose ps hps using this
  exact ⟨(s.bitIndices.map ps).toFinset, by
    apply mem_ext
    intro x
    constructor
    · intro h
      rcases LK2.Derivation.Sequent.mem_quote h with ⟨p, hp, rfl⟩
      rcases by simpa using hp with ⟨x, hx, rfl⟩
      have hxs : x ∈ s := mem_iff_mem_bitIndices.mpr (Nat.mem_bitIndices.mpr hx)
      simpa [hps x hxs] using hxs
    · intro h
      rw [←hps x h]
      simpa [LK2.Derivation.Sequent.mem_quote_iff] using
        ⟨x, Nat.mem_bitIndices.mp (mem_iff_mem_bitIndices.mp h), rfl⟩⟩

variable (V)

noncomputable def typedQuote {Γ : Finset (Proposition L)} : T ⟹₂ Γ → T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝
  |   closed Δ φ h hn =>
    TDerivation.em ⌜φ⌝ (by simpa) (by simpa using! Sequent.quote_mem_quote.mpr hn)
  |       axm φ hT hΓ =>
    TDerivation.byAxm ⌜φ⌝ (Theory.axiomWitness φ hT : V) (by simp [← Sentence.quote_eq])
      (by simpa using! Theory.isAxiomWitness_axiomWitness hT)
      (by simpa using! Sequent.quote_mem_quote.mpr hΓ)
  |           verum h => TDerivation.verum (by simpa using! Sequent.quote_mem_quote.mpr h)
  |       and (φ := φ) (ψ := ψ) h bp bq =>
    TDerivation.and' (show ⌜φ⌝ ⋏ ⌜ψ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h)
      (bp.typedQuote.cast (by simp)) (bq.typedQuote.cast (by simp))
  |            or (φ := φ) (ψ := ψ) h b =>
    TDerivation.or' (show ⌜φ⌝ ⋎ ⌜ψ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) <|
      b.typedQuote.cast (by simp)
  |           all (φ := φ) h d =>
    TDerivation.all' (show ∀¹ ⌜φ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) <|
      d.typedQuote.cast (by simp)
  |          exs (φ := φ) h t d =>
    TDerivation.exs' (show ∃¹ ⌜φ⌝ ∈ ⌜Γ⌝ by simpa using! Sequent.quote_mem_quote.mpr h) ⌜t⌝ <|
      d.typedQuote.cast (by simp [Matrix.constant_eq_singleton])
  |           wk d ss => TDerivation.wk d.typedQuote (by simpa)
  |           shift d => (TDerivation.shift d.typedQuote).cast (by simp)
  | cut (φ := φ) d dn =>
    TDerivation.cut (φ := ⌜φ⌝) (d.typedQuote.cast (by simp)) (dn.typedQuote.cast (by simp))

noncomputable instance (Γ : Finset (Proposition L)) :
    GödelQuote (T ⟹₂ Γ) (T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝) := ⟨typedQuote V⟩

noncomputable instance (Γ : Finset (Proposition L)) : GödelQuote (T ⟹₂ Γ) V :=
  ⟨fun d ↦ (⌜d⌝ : T.internalize V ⊢!ᵈᵉʳ ⌜Γ⌝).val⟩

lemma quote_cast {Γ Δ : Finset (Proposition L)} (d : T ⟹₂ Γ) (h : Γ = Δ) :
    (⌜LK2.Derivation.cast d h⌝ : V) = ⌜d⌝ := by subst h; rfl

lemma quote_def {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) :
    (⌜d⌝ : V) = (typedQuote V d).val := rfl

section

attribute [local simp] Semiformula.quote_def Semiterm.quote_def Sentence.quote_eq

variable {Γ Δ : Finset (Proposition L)} {φ ψ : Proposition L}

lemma quote_closed (h : φ ∈ Γ) (hn : ∼φ ∈ Γ) :
    (⌜closed (T := T) Γ φ h hn⌝ : V) = axL ⌜Γ⌝ ⌜φ⌝ := by
  simp [quote_def, typedQuote]

lemma quote_axm (σ : Sentence L) (hT : σ ∈ T) (hΓ : (σ : Proposition L) ∈ Γ) :
    (⌜axm (Γ := Γ) σ hT hΓ⌝ : V) = Bootstrapping.axm ⌜Γ⌝ ⌜σ⌝ (Theory.axiomWitness σ hT : V) := by
  simp [quote_def, typedQuote]

lemma quote_verum (h : ⊤ ∈ Γ) : (⌜verum (T := T) h⌝ : V) = verumIntro ⌜Γ⌝ := by
  simp [quote_def, typedQuote]

lemma quote_and (h : φ ⋏ ψ ∈ Γ) (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert ψ Γ) :
    (⌜and h d₁ d₂⌝ : V) = andIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

lemma quote_or (h : φ ⋎ ψ ∈ Γ) (d : T ⟹₂ insert φ (insert ψ Γ)) :
    (⌜or h d⌝ : V) = orIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_all {φ : Semiproposition L 1} (h : ∀¹ φ ∈ Γ)
    (d : T ⟹₂ insert (Rewriting.free φ) (Γ.image Rewriting.shift)) :
    (⌜all h d⌝ : V) = allIntro ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_exs {φ : Semiproposition L 1} (h : ∃¹ φ ∈ Γ) (t : SyntacticTerm L)
    (d : T ⟹₂ insert (φ/[t]) Γ) :
    (⌜exs h t d⌝ : V) = exsIntro ⌜Γ⌝ ⌜φ⌝ ⌜t⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_wk (d : T ⟹₂ Δ) (ss : Δ ⊆ Γ) : (⌜wk d ss⌝ : V) = wkRule ⌜Γ⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote]

lemma quote_shift (d : T ⟹₂ Γ) :
    (⌜shift d⌝ : V) = shiftRule ⌜Γ.image Rewriting.shift⌝ ⌜d⌝ := by
  simp [quote_def, typedQuote, ←setShift_typed_quote]

lemma quote_cut (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert (∼φ) Γ) :
    (⌜cut d₁ d₂⌝ : V) = cutRule ⌜Γ⌝ ⌜φ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def, typedQuote]

end

set_option backward.isDefEq.respectTransparency false in
lemma coe_typedQuote_val_eq {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) :
    ↑(d.typedQuote ℕ).val = (d.typedQuote V).val :=
  match d with
  |   closed Δ φ h hn => by
    simp [typedQuote, axL, nat_cast_pair, Sequent.coe_eq, Semiformula.coe_quote_eq_quote']
  |       axm φ hT _ => by
    simpa [typedQuote, Bootstrapping.axm, nat_cast_pair, Sequent.coe_eq] using!
      Sentence.coe_quote_eq_quote (V := V) φ
  |           verum h => by
    simp [typedQuote, Bootstrapping.verumIntro, nat_cast_pair, Sequent.coe_eq]
  |       and h b₁ b₂ => by
    simp [typedQuote, Bootstrapping.andIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b₁.coe_typedQuote_val_eq, b₂.coe_typedQuote_val_eq]
  |            or h b => by
    simp [typedQuote, Bootstrapping.orIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b.coe_typedQuote_val_eq]
  |           all h b => by
    simp [typedQuote, Bootstrapping.allIntro, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b.coe_typedQuote_val_eq]
  |          exs h t b => by
    simp [typedQuote, Bootstrapping.exsIntro, nat_cast_pair, Sequent.coe_eq,
      Semiterm.coe_quote_eq_quote', Semiformula.coe_quote_eq_quote',
      b.coe_typedQuote_val_eq]
  |           wk b ss => by
    simp [typedQuote, Bootstrapping.wkRule, nat_cast_pair, Sequent.coe_eq, b.coe_typedQuote_val_eq]
  |           shift b => by
    simp [typedQuote, Bootstrapping.shiftRule, nat_cast_pair, Sequent.coe_eq,
      b.coe_typedQuote_val_eq, ←setShift_typed_quote]
  |       cut b₁ b₂ => by
    simp [typedQuote, Bootstrapping.cutRule, nat_cast_pair, Sequent.coe_eq,
      Semiformula.coe_quote_eq_quote', b₁.coe_typedQuote_val_eq, b₂.coe_typedQuote_val_eq]

lemma coe_quote_eq {Γ : Finset (Proposition L)} (d : T ⟹₂ Γ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ :=
  coe_typedQuote_val_eq V d

end LK2.Derivation

noncomputable instance (Γ : LK.Sequent L) : GödelQuote (⊢ᴸᴷ¹ Γ) V :=
  ⟨fun b ↦ ⌜LK.Derivation.toDerivation2 (∅ : Theory L) b⌝⟩

noncomputable instance (φ : Sentence L) : GödelQuote (T.Proof φ) V := ⟨fun b ↦
  ⌜b.toProof2⌝⟩

lemma quote_derivation_def {Γ : LK.Sequent L} (b : ⊢ᴸᴷ¹ Γ) :
    (⌜b⌝ : V) = ⌜LK.Derivation.toDerivation2 (∅ : Theory L) b⌝ := rfl

lemma quote_proof_def {φ : Sentence L} (b : T.Proof φ) : (⌜b⌝ : V) = ⌜b.toProof2⌝ := rfl

@[simp] lemma derivation_of_quote_derivation {Γ : LK.Sequent L} (b : ⊢ᴸᴷ¹ Γ) :
    DerivationOf T (⌜b⌝ : V) ⌜Γ.toFinset⌝ := by
  let x := LK2.Derivation.typedQuote V (LK.Derivation.toDerivation2 (∅ : Theory L) b)
  suffices DerivationOf T x.val ⌜Γ.toFinset⌝ from this
  exact ⟨x.derivationOf.1, x.derivationOf.2.of_ss fun _ _ hw ↦
    (Theory.not_isAxiomWitness_empty hw).elim⟩

@[simp] lemma proof_of_quote_proof2 {φ : Sentence L} (d : T ⊢₂! (φ : Proposition L)) :
    Proof T (⌜d⌝ : V) ⌜φ⌝ := by
  let x := LK2.Derivation.typedQuote V d
  suffices Proof T x.val ⌜φ⌝ from this
  simpa using! x.derivationOf

@[simp] lemma proof_of_quote_proof {φ : Sentence L} (b : T.Proof φ) : Proof T (⌜b⌝ : V) ⌜φ⌝ :=
  proof_of_quote_proof2 b.toProof2

lemma coe_quote_proof_eq {φ : Sentence L} (d : T.Proof φ) : (↑(⌜d⌝ : ℕ) : V) = ⌜d⌝ := by
  simp [quote_proof_def, LK2.Derivation.coe_quote_eq]

namespace Arithmetic.Bootstrapping

open LK2.Derivation

lemma Derivation.sound {d : ℕ} (h : Derivation T d) : ∃ Γ, ⌜Γ⌝ = fstIdx d ∧ T ⟹₂! Γ := by
  induction d using Nat.strongRec
  case ind d ih =>
  rcases h.case with ⟨hs, H⟩
  rcases isFormulaSet_sound hs with ⟨Γ, hΓ⟩
  refine ⟨Γ, hΓ, ?_⟩
  rcases H with (⟨s, φ, rfl, hφ, hnp⟩ | ⟨s, rfl, hv⟩ |
    ⟨s, φ, ψ, dp, dq, rfl, hpq, ⟨hφ, hdφ⟩, ⟨hψ, hdq⟩⟩ | ⟨s, φ, ψ, d, rfl, hpq, ⟨h, hd⟩⟩ |
    ⟨s, φ, d, rfl, hps, hd, dd⟩ | ⟨s, φ, t, d, rfl, hps, ht, hd, dd⟩ |
    ⟨s, d, rfl, hs, dd⟩ | ⟨s, d, rfl, rfl, dd⟩ |
    ⟨s, φ, d₁, d₂, rfl, ⟨h₁, dd₁⟩, ⟨h₂, dd₂⟩⟩ | ⟨s, φ, w, rfl, hs, hφ, hw⟩)
  · rcases (hs φ (by simp [hφ])).sound with ⟨φ, rfl⟩
    refine ⟨LK2.Derivation.closed Γ φ
      (by simp [←Sequent.mem_quote_iff (V := ℕ), hΓ, hφ])
      (by simpa [←Sequent.mem_quote_iff (V := ℕ), hΓ, Semiformula.quote_def] using hnp)⟩
  · refine ⟨LK2.Derivation.verum (by simp [←Sequent.mem_quote_iff (V := ℕ), hΓ, hv])⟩
  · have fpq : IsFormula L φ ∧ IsFormula L ψ := by simpa using hs (φ ^⋏ ψ) (by simp [hpq])
    rcases by simpa using hΓ
    rcases fpq.1.sound with ⟨φ, rfl⟩
    rcases fpq.2.sound with ⟨ψ, rfl⟩
    rcases ih dp (by simp) hdφ with ⟨Γφ, hΓφ, ⟨bφ⟩⟩
    rcases ih dq (by simp) hdq with ⟨Γψ, hΓψ, ⟨bψ⟩⟩
    refine ⟨LK2.Derivation.and (φ := φ) (ψ := ψ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), hpq])
      (bφ.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΓφ, hφ]))
      (bψ.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΓψ, hψ]))⟩
  · have fpq : IsFormula L φ ∧ IsFormula L ψ := by simpa using hs (φ ^⋎ ψ) (by simp [hpq])
    rcases by simpa using hΓ
    rcases fpq.1.sound with ⟨φ, rfl⟩
    rcases fpq.2.sound with ⟨ψ, rfl⟩
    rcases ih d (by simp) hd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.or (φ := φ) (ψ := ψ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_or, hpq])
      (b.cast <| Sequent.quote_inj (V := ℕ) (by simp [hΔ, h]))⟩
  · rcases by simpa using hΓ
    have : IsSemiformula L 1 φ := by simpa using hs (^∀ φ) (by simp [hps])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.all (φ := φ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_all, hps])
      (b.cast <| Sequent.quote_inj (V := ℕ) <| by
        simp [hΔ, hd, setShift_quote, Semiformula.quote_def])⟩
  · rcases by simpa using hΓ
    have : IsSemiformula L 1 φ := by simpa using hs (^∃ φ) (by simp [hps])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ht.sound with ⟨t, rfl⟩
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.exs (φ := φ)
      (by simp [←Sequent.mem_quote_iff (V := ℕ), Semiformula.quote_ex, hps]) t
      (b.cast <| Sequent.quote_inj (V := ℕ) <| by
        simp [hΔ, hd, substs1, Matrix.constant_eq_singleton, Semiformula.quote_def,
          Semiterm.quote_def])⟩
  · rcases by simpa using hΓ
    rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    refine ⟨LK2.Derivation.wk (Δ := Δ) b
      ((Sequent.quote_subset_quote (V := ℕ)).mp <| by simp [hΔ, hs])⟩
  · rcases ih d (by simp) dd with ⟨Δ, hΔ, ⟨b⟩⟩
    have : Γ = Finset.image Rewriting.shift Δ :=
      Sequent.quote_inj <| by simpa [←hΔ, setShift_quote] using hΓ
    rcases this
    refine ⟨LK2.Derivation.shift b⟩
  · rcases by simpa using hΓ
    have : IsFormula L φ := dd₁.isFormulaSet φ (by simp [h₁])
    rcases this.sound with ⟨φ, rfl⟩
    rcases ih d₁ (by simp) dd₁ with ⟨Δ₁, hΔ₁, ⟨b₁⟩⟩
    have : Δ₁ = (φ ⫽ Γ) := Sequent.quote_inj (V := ℕ) <| by simp [hΔ₁, h₁]
    rcases this
    rcases ih d₂ (by simp) dd₂ with ⟨Δ₂, hΔ₂, ⟨b₂⟩⟩
    have : Δ₂ = (∼φ ⫽ Γ) := Sequent.quote_inj (V := ℕ) <| by simp [hΔ₂, h₂, Semiformula.quote_def]
    rcases this
    refine ⟨LK2.Derivation.cut b₁ b₂⟩
  · rcases by simpa using hΓ
    rcases Language.IsSemisentence.sound hφ with ⟨σ, rfl⟩
    exact ⟨LK2.Derivation.axm σ
      (Theory.quote_mem_axiomClass_iff.mp (Theory.mem_axiomClass_iff.mpr ⟨w, hw⟩))
      (Sequent.mem_quote_iff.mp hs)⟩

noncomputable def Provable.sound2 {φ : Proposition L} (h : Provable T (⌜φ⌝ : ℕ)) : T ⊢₂! φ := by
  let d := Classical.choose h
  have hd : Proof T d (⌜φ⌝ : ℕ) := Classical.choose_spec h
  let Γ := Classical.choose hd.2.sound
  have hΓ := Classical.choose_spec hd.2.sound
  rcases hΓ with ⟨e, b⟩
  have hΓ : Γ = {φ} := Sequent.quote_inj (V := ℕ) <| by
    rw [e, hd.1]
    simp
  exact LK2.Derivation.cast (Classical.choice b) hΓ

lemma Provable.sound {φ : Sentence L} (h : Provable T (⌜φ⌝ : ℕ)) : T ⊢ φ :=
  provable_iff_derivable2.mpr ⟨Provable.sound2 (by simpa using! h)⟩

end Arithmetic.Bootstrapping

end FFL.FirstOrder
