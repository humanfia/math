import Submission.Obl.Configuration__tetrahedronIntegralProduct.Comparison.ClutchedComparison
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.Integrability
import Submission.Obl.Configuration__tetrahedronIntegralProduct.JoinPropagator
import Submission.Obl.Configuration__tetrahedronIntegralProduct.PasteIntegral

namespace Submission.Obl.Configuration__tetrahedronIntegralProduct

open Submission.Lib Submission.Lib.TetrahedronIntegral

/-- A cylinder comparison suffices for arbitrary specified forms on the three loops.
The product of based loop classes traverses the right factor first. -/
theorem integral_product_of_cylinder_comparison
    (compare : ∀ {p q : SmoothLoop} (u : Propagator p) (v : Propagator q)
      (H : ClutchingCylinder.SmoothFamily p q), ClutchingCylinder.Extension H u v →
      u.integral = v.integral)
    {p q c : SmoothLoop} (u : Propagator p) (v : Propagator q) (w : Propagator c)
    (hc : c.loopClass = p.loopClass * q.loopClass) :
    w.integral = u.integral + v.integral := by
  have hb : c.loopClass = (joinLoop q p).loopClass := hc.trans (joinLoop_class q p).symm
  obtain ⟨H,⟨η⟩⟩ := Comparison.ClutchedComparison.cylinder_of_loopClass hb w (joinPropagator v u)
  calc
    w.integral = (joinPropagator v u).integral := compare w _ H η
    _ = v.integral + u.integral := integral_splice v u (Sectors.integrableOn_configurations (joinPropagator v u))
    _ = u.integral + v.integral := add_comm _ _

end Submission.Obl.Configuration__tetrahedronIntegralProduct
