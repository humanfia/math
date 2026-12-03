-- Copied for o258 from this LOT tree, obligation o252 (hs304_reduced_stage_chain),
-- branch x1223 (sessions x1223/x1298 and, for the files it merged, x1218), file
-- Submission/Obl/hs304_reduced_stage_chain/ReducedTransport.lean; only the namespace is renamed.
import Submission.Obl.hs304_hemisphere_two_region_base.PointLocalization

set_option autoImplicit false

namespace Submission.Obl.hs304_hemisphere_two_region_base

open Submission.Lib.HS304CharacterLattice

noncomputable section

universe u

/-- An integral equivalence commuting with an augmentation restricts to
an equivalence of the literal kernels. -/
def augmentationKernelEquiv {A B P : Type u}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup P]
    (a : A →+ P) (b : B →+ P) (e : A ≃+ B) (h : ∀ x, b (e x) = a x) :
    a.ker ≃+ b.ker where
  toFun x := ⟨e x.val, (h x.val).trans x.property⟩
  invFun y := ⟨e.symm y.val, by
    change a (e.symm y.val) = 0
    rw [← h, e.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

/-- Natural integral presentation changes preserve the original compatible
augmentation kernels, and retain the actual reduced comparison map. -/
def ComparisonEquiv.reduce {c d : Comparison.{u}} (e : ComparisonEquiv c d)
    {P : Type u} [AddCommGroup P] (a : c.target →+ P) (b : d.target →+ P)
    (ha : ∀ x, b (e.targetEquiv x) = a x) :
    ComparisonEquiv (reducedComparison c a) (reducedComparison d b) where
  sourceEquiv := augmentationKernelEquiv (a.comp c.map) (b.comp d.map) e.sourceEquiv (by
    intro x
    change b (d.map (e.sourceEquiv x)) = a (c.map x)
    rw [e.comm]
    exact ha (c.map x))
  targetEquiv := augmentationKernelEquiv a b e.targetEquiv ha
  comm x := Subtype.ext (e.comm x.val)

end
end Submission.Obl.hs304_hemisphere_two_region_base
