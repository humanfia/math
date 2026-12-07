-- Same-obligation helper from session x0180, commit 2dbbd39.
import Submission.Obl.hs304_rational_homology_whitehead_injective.Algebra
import Submission.Lib.HS304HomotopyMaps

/-! # The kernel criterion for the canonical induced homotopy map -/

namespace Submission.Obl.hs304_rational_homology_whitehead_injective

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The precise algebraic reduction for the induced map appearing in o055. -/
theorem rational_inducedMap_injective_iff (m : ℕ) (x : X) (f : ContinuousMap X Y) :
    Function.Injective (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ)
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1) x f).toAdditive.toIntLinearMap) ↔
    ∀ a : HomotopyGroup.Pi (m + 2) X x,
      Submission.Lib.HS304HomotopyMaps.inducedMapHom (m + 1) x f a = 1 →
        IsOfFinOrder a := by
  rw [rational_tensor_map_injective_iff_kernel_torsion]
  constructor
  · intro h a ha
    exact (isOfFinAddOrder_ofMul_iff (x := a)).mp (h (Additive.ofMul a) ha)
  · intro h a ha
    exact (isOfFinAddOrder_ofMul_iff (x := a.toMul)).mpr (h a.toMul ha)

end Submission.Obl.hs304_rational_homology_whitehead_injective
