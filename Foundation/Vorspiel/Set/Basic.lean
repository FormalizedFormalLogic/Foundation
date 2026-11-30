module

public import Mathlib.Data.Set.Countable
public import Mathlib.Tactic.TautoSet
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Order.Filter.Ultrafilter.Defs

@[expose]
public section

namespace Set

variable {α : Type*} {s t : Set α} {a b : α}

/-
  Thanks to @plp127

  https://leanprover.zulipchat.com/#narrow/channel/217875-Is-there-code-for-X.3F/topic/ascending.2Fdecending.20lemmata.20related.20.60Set.60.20and.20.60Finset.60/near/539292838
-/
lemma infinitely_finset_approximate (count : s.Countable) (inf : s.Infinite) (ha : a ∈ s) :
  ∃ f : ℕ → Finset α, ((f 0) = {a}) ∧ (∀ i, f i ⊂ f (i + 1)) ∧ (∀ i, ↑(f i) ⊆ s) ∧
    (∀ b ∈ s, ∃ i, b ∈ f i) := by
  let X' := s \ {a}
  have count' : Countable X' := (count.mono Set.sdiff_subset).to_subtype
  have inf' : Infinite X' := (inf.sdiff (Set.finite_singleton a)).to_subtype
  obtain ⟨eq⟩ : Nonempty (Nat ≃ X') := nonempty_equiv_of_countable
  refine ⟨
    fun n => Finset.cons a ((Finset.range n).map
    (eq.toEmbedding.trans (Function.Embedding.subtype _))) ?_, ?_, ?_, ?_, ?_
  ⟩
  · suffices ∀ x < n, ¬↑(eq x) = a by simpa
    exact fun x _ ↦ (eq x).prop.right
  · rfl
  · simp [Finset.ssubset_def]
  · suffices ∀ (i : ℕ), Set.Iio i ⊆ (fun a ↦ ↑(eq a)) ⁻¹' s by simpa [Set.insert_subset_iff, ha]
    exact fun i x _ ↦ (eq x).prop.left
  · intro b hb
    by_cases hba : b = a
    · exact ⟨0, by simp [hba]⟩
    · use eq.symm ⟨b, hb, hba⟩ + 1
      apply Finset.mem_cons_of_mem
      suffices ∃ a_1 < eq.symm ⟨b, _⟩ + 1, ↑(eq _) = b by simpa
      exact ⟨eq.symm ⟨b, hb, hba⟩, by simp⟩

lemma subset_mem_chain_of_finite (c : Set (Set α)) (hc : Set.Nonempty c)
    (hchain : IsChain (· ⊆ ·) c) {s} (hfin : Set.Finite s) : s ⊆ ⋃₀ c → ∃ t ∈ c, s ⊆ t := by
  induction s, hfin using Set.Finite.induction_on with
  | empty =>
    obtain ⟨t, ht⟩ := hc
    exact fun _ ↦ ⟨t, ht, empty_subset t⟩
  | @insert a s _ _ ih =>
    intro h
    obtain ⟨t, htc, ht⟩ := ih ((subset_insert a s).trans h)
    obtain ⟨u, huc, hu⟩ : ∃ u ∈ c, a ∈ u := by simpa using h (mem_insert a s)
    obtain ⟨z, hzc, htz, huz⟩ := hchain.directedOn t htc u huc
    exact ⟨z, hzc, insert_subset (huz hu) (ht.trans htz)⟩

end Set

end
