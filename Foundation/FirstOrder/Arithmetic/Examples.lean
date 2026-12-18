module

public import Foundation.FirstOrder.Arithmetic.Collection.Equiv
public import Foundation.FirstOrder.Arithmetic.IDelta.Basic
public import Foundation.FirstOrder.Arithmetic.LeastNumber.Basic
public import Foundation.FirstOrder.Arithmetic.Induction.Equiv

/-!
# Relations between fragments at concrete indices

The relations between the fragments are stated for every index, which leaves the theory zoo —
whose vertices are closed theories — with nothing to draw. These are their instances at the first
few indices.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

instance : 𝗕𝚺 1 ⪯ 𝗜𝚺 1 := BSigma_weakerThan_ISigma (s := 0)

instance : 𝗕𝚺 2 ⪯ 𝗜𝚺 2 := BSigma_weakerThan_ISigma (s := 1)

instance : 𝗕𝚺 0 ≊ 𝗕𝚺 1 := by
  rw [show 𝗕𝚺 0 = 𝗕𝚷 0 from CollectionOnPrenexHierarchy_zero_eq 𝚺 𝚷]
  exact (BSigma_succ_equiv_BPi (s := 0)).symm

instance : 𝗕𝚺 1 ≊ 𝗕𝚷 0 := BSigma_succ_equiv_BPi (s := 0)

instance : 𝗕𝚺 2 ≊ 𝗕𝚷 1 := BSigma_succ_equiv_BPi (s := 1)

instance : 𝗜𝚺₀ ≊ 𝗜𝚺⁺₀ := InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚺 0

instance : 𝗜𝚺 1 ≊ 𝗜𝚷 1 := InductionOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy 𝚺 𝚷 1

instance : 𝗜𝚺 1 ≊ 𝗜𝚺⁺ 1 := InductionOnPrenexHierarchy_equiv_InductionOnHierarchy 𝚺 1

instance : 𝗜𝚺 2 ≊ 𝗜𝚷 2 := InductionOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy 𝚺 𝚷 2

instance : 𝗟𝚺 1 ≊ 𝗜𝚺 1 := LeastNumberOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy 𝚺 𝚺 1

instance : 𝗟𝚷 1 ≊ 𝗜𝚺 1 := LeastNumberOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy 𝚷 𝚺 1

instance : 𝗟𝚺 2 ≊ 𝗜𝚺 2 := LeastNumberOnPrenexHierarchy_equiv_InductionOnPrenexHierarchy 𝚺 𝚺 2

instance : 𝗜𝚺 1 ⪯ 𝗜𝚺 2 := InductionOnPrenexHierarchy_weakerThan_of_le (by decide)

instance : 𝗜𝚺 0 ⪯ 𝗕𝚺 1 := ISigma_weakerThan_BSigma_succ (s := 0)

instance : 𝗜𝚺 1 ⪯ 𝗕𝚺 2 := ISigma_weakerThan_BSigma_succ (s := 1)

instance : 𝗜𝚺₀ ⪯ 𝗜𝚫₁ := ISigma_weakerThan_IDelta_succ 0

instance : 𝗜𝚺 1 ⪯ 𝗜𝚫 2 := ISigma_weakerThan_IDelta_succ 1

instance : 𝗜𝚫₁ ⪯ 𝗕𝚺 1 := IDelta_weakerThan_BSigma 0

instance : 𝗜𝚫 2 ⪯ 𝗕𝚺 2 := IDelta_weakerThan_BSigma 1

instance : 𝗜𝚺 2 ⪯ 𝗣𝗔 := inferInstance

end FFL.FirstOrder.Arithmetic
