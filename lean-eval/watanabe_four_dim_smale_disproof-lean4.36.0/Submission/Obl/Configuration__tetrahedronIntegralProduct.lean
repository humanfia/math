import Mathlib
import Submission.Lib.TetrahedronIntegral
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Product
import Submission.Obl.Configuration__tetrahedronIntegralProduct.Sectors.EndCover

/-! # Additivity of the tetrahedron integral on the framed loop group -/

open Submission.Obl.Configuration__tetrahedronIntegralProduct in
theorem Submission.Configuration.tetrahedronIntegralProduct : ∀ (p q c : Submission.Lib.TetrahedronIntegral.SmoothLoop) (u : Submission.Lib.TetrahedronIntegral.Propagator p) (v : Submission.Lib.TetrahedronIntegral.Propagator q) (w : Submission.Lib.TetrahedronIntegral.Propagator c), Submission.Lib.TetrahedronIntegral.SmoothLoop.loopClass c = Submission.Lib.TetrahedronIntegral.SmoothLoop.loopClass p * Submission.Lib.TetrahedronIntegral.SmoothLoop.loopClass q → Submission.Lib.TetrahedronIntegral.Propagator.integral w = Submission.Lib.TetrahedronIntegral.Propagator.integral u + Submission.Lib.TetrahedronIntegral.Propagator.integral v := by
  intro p q c u v w hc
  exact integral_product_of_cylinder_comparison
    (fun _ _ H η ↦ Sectors.cylinder_integrals_equal H η) u v w hc
