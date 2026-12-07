import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.CoordRegularityE
import Submission.Obl.SphereFlow__ThreeD__type_one_roundness.Christoffel

/-!
# The geodesic field is `-Γ(v, v)`

x0270's `CoordRegularityE.geodesicField G u v` (characterized by
`G u A z = ½ dG(z)(v,v) - dG(v)(v,z)`) is `-christoffel G u v v` wherever `G u` is positive
definite, so the Euler–Lagrange equation of the energy is the geodesic equation
`y'' = -Γ(y)(y', y')` used for parallel transport.
-/

set_option maxSynthPendingDepth 4

namespace Submission.Obl.SphereFlow__ThreeD__type_one_roundness

namespace ParallelTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem geodesicField_eq_neg_christoffel {G : E → E →L[ℝ] E →L[ℝ] ℝ} {u : E}
    (hpos : ∀ v, v ≠ 0 → 0 < G u v v) (v : E) :
    CoordRegularityE.geodesicField G u v = -christoffel G u v v := by
  have key : ∀ z, G u (CoordRegularityE.geodesicField G u v) z =
      G u (-christoffel G u v v) z := by
    intro z
    rw [CoordRegularityE.geodesicField_spec G hpos, map_neg, ContinuousLinearMap.neg_apply,
      christoffel_spec hpos]
    simp only [christoffelLower, lowerOf_apply]
    ring
  by_contra hne
  have hX : CoordRegularityE.geodesicField G u v - -christoffel G u v v ≠ 0 :=
    sub_ne_zero.mpr hne
  have h0 : G u (CoordRegularityE.geodesicField G u v - -christoffel G u v v)
      (CoordRegularityE.geodesicField G u v - -christoffel G u v v) = 0 := by
    rw [(G u).map_sub, ContinuousLinearMap.sub_apply, key, sub_self]
  exact (hpos _ hX).ne' h0

end ParallelTransport

end Submission.Obl.SphereFlow__ThreeD__type_one_roundness
