-- Adapted from this LOT tree, o154/9d7b3c7 at 9d7b3c7, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/AxialGermSign.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PositivePole
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.ArcParameter
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.AffineGermSign

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Filter LeanEval.KnotTheory
open scoped Topology

/-- The affine germ of a homeomorphism has positive determinant if it
fixes the marked axis and the homeomorphism has an identity germ at the
other mark. Only the affine germ itself must preserve the axis. -/
theorem positive_axial_affine_germ (a b : R3) (ne : a ≠ b)
    (k : R3 ≃ₜ R3) (A : R3 ≃ᵃ[ℝ] R3) (Aa : A a = a) (Ab : A b = b)
    (near : ⇑k =ᶠ[𝓝 a] A) (last : ⇑k =ᶠ[𝓝 b] id) : 0 < A.linear.toLinearMap.det := by
  let E := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toLinearEquiv.toAffineEquiv
  let w : CubicalVolume.E := ![0,1,0]
  have nz : (0 : CubicalVolume.E) ≠ w := fun h => zero_ne_one (congrFun h 1)
  obtain ⟨V,Va,Vb⟩ := affine_align_endpoints _ _ a b (E.injective.ne nz) ne
  apply CubicalVolume.positive_of_affine_extension a b (E.trans V) Va (w := w) Vb
    (by funext i; fin_cases i <;> simp [CubicalVolume.reflect,w]) _ k A Aa Ab near last
  intro D Da Db pos
  obtain ⟨u,_,_,ua,ub⟩ := positive_pole_extension a b ne D Da Db pos
  exact ⟨u,ua,ub⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
