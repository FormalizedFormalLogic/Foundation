module

public import Foundation.ProvabilityLogic.GLV.Basic

/-!
# The logic `SV`

## References

- [Boo94]
-/

@[expose] public section

namespace FFL.ProvabilityLogic

open Entailment

abbrev Logic.SV {α : Type*} : Logic α := 𝐆𝐋𝐕.sumMdp {□A 🡒 A | A}

notation "𝐒𝐕" => Logic.SV

namespace Logic.SV

variable {α : Type*} {A : Formula α}

lemma of_GLV (h : 𝐆𝐋𝐕 ⊢ A) : 𝐒𝐕 ⊢ A := sumMdp.mem₁ h

lemma axiomT : 𝐒𝐕 ⊢ □A 🡒 A := sumMdp.mem₂ ⟨A, rfl⟩

lemma of_GLV_rflSubfmls [DecidableEq α] (h : 𝐆𝐋𝐕 ⊢ A.rflSubfmls.conj 🡒 A) : 𝐒𝐕 ⊢ A :=
  of_GLV h ⨀ FConj_iff_forall_provable.mpr (by simp [Formula.rflSubfmls, axiomT])

instance : (𝐆𝐋𝐕 : Logic α) ⪯ 𝐒𝐕 := ⟨fun _ ↦ of_GLV⟩

instance : (𝐆𝐋𝐕 : Logic α) ⪱ 𝐒𝐕 := .of_unprovable_provable GLV.not_axiomP axiomT

instance : (𝐒 : Logic α) ⪯ 𝐒𝐕 := by
  classical
  exact ⟨fun _ h ↦ of_GLV_rflSubfmls (GLV.of_GL (S.iff_provable_GL.mp h))⟩

instance [Nonempty α] : (𝐒 : Logic α) ⪱ 𝐒𝐕 :=
  .of_unprovable_provable S.not_axiomPersistence
    (of_GLV (GLV.axiomPersistence (Classical.arbitrary α)))

end Logic.SV

end FFL.ProvabilityLogic

end
