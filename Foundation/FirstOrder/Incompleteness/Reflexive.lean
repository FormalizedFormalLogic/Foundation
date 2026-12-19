module

public import Foundation.FirstOrder.Incompleteness.Second
public import Foundation.FirstOrder.LK.FiniteModel

/-!
# Reflexive theories

A theory is reflexive if it proves the consistency of each of its finite subtheories, and
essentially reflexive if every extension of it is reflexive. A consistent reflexive extension of
`𝗜𝚺₁` is not finitely axiomatizable.

## References

- [Lin97]
- [HP98]
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic

open FFL.Entailment

namespace FFL.FirstOrder

def ArithmeticTheory.Reflexive (T : ArithmeticTheory) : Prop :=
  ∀ U, U ⊆ T → (U_fin : U.Finite) →
    let _ : 𝚺ᴬ₁-Numerable U := Theory.NumerableOn.ofFinite _ U_fin
    T ⊢ U.consistent.val

def ArithmeticTheory.EssentiallyReflexive (T : ArithmeticTheory) : Prop :=
  ∀ U : ArithmeticTheory, T ⊆ U → U.Reflexive

lemma ArithmeticTheory.EssentiallyReflexive.reflexive {T : ArithmeticTheory}
    (h : T.EssentiallyReflexive) : T.Reflexive :=
  h T Set.Subset.rfl

namespace Arithmetic

variable {T : ArithmeticTheory}

theorem not_finiteAxiomatizable_of_reflexive [𝗜𝚺₁ ⪯ T] [Consistent T] (h : T.Reflexive) :
    ¬FiniteAxiomatizable T := by
  by_contra hfa
  obtain ⟨F, hFT, hfin, hequiv⟩ := Theory.finiteAxiomatizable_iff_exists_finite_subset.mp hfa
  let : 𝚺ᴬ₁-Numerable F := Theory.NumerableOn.ofFinite F hfin
  have : 𝗜𝚺₁ ⪯ F := WeakerThan.trans inferInstance hequiv.le
  have : Consistent F := Consistent.of_le inferInstance hequiv.symm.le
  exact consistent_unprovable F (hequiv.le.wk <| h F hFT hfin)

end Arithmetic

end FFL.FirstOrder
