import Submission.P2M.Context_39efb9a5eb67499787ebc07937447de2
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_strong_leaf_certificate
import Submission.Theorems.Thm_Geometry_Equichordal_mem_of_tendsto_iterate_of_fixed_line_fibre
import Submission.Theorems.Thm_Geometry_Equichordal_boundary_eventually_pi_eq
                                                                         
                                                                                   
                                                                  

open LeanEval.Geometry.Equichordal Geometry.Equichordal
open Filter Topology Set

theorem _root_.P2M_Sol_dd8c7a336cb648c9b66e07308c346a0d.solution
    (D : FixedLineHornData) (R : HornRetraction D)
    (C : Set Plane) (hclosed : IsClosed C)
    (hcircle : Nonempty (C ≃ₜ Circle))
    (p : Plane) (x : ℂ) (hp : p ∈ C)
    (hpaxis : complexifyPoint p = (x,0))
    (hxreal : x.im = 0) (hxinner : x.re ∈ D.inner)
    (hrealInvariant : ∀ q ∈ C, complexifyPoint q ∈ R.horn →
      ∃ q' ∈ C, D.T (complexifyPoint q) = complexifyPoint q' ∧
        complexifyPoint q' ∈ R.horn)
    (haxisUnique : C ∩ complexifyPoint ⁻¹'
      (R.horn ∩ ({z | z.2 = 0} : Set AffinePoint)) = {p}) :
    ∀ᶠ q in 𝓝 p, q ∈ C ↔
      Tendsto (fun n : ℕ => (D.T^[n]) (complexifyPoint q)) atTop (𝓝 (x, 0)) := by
  obtain ⟨A, _, hreal⟩ := boundary_strong_leaf_certificate D R C hclosed hcircle
    p x hp hpaxis hxreal hxinner hrealInvariant haxisUnique
  have hrecognition := mem_of_tendsto_iterate_of_fixed_line_fibre D R C p x hpaxis A hreal
  have hpi := boundary_eventually_pi_eq D R C hclosed p x hpaxis hxreal hxinner
    hrealInvariant haxisUnique
  rw [eventually_nhdsWithin_iff] at hpi
  have hx : (x.re : ℂ) = x := Complex.ext rfl (by simpa using hxreal.symm)
  have hpHorn := R.inner_axis_subset x.re hxinner
  rw [hx, ← hpaxis] at hpHorn
  have hc : Continuous complexifyPoint := by
    unfold complexifyPoint
    fun_prop
  have hhorn : ∀ᶠ q in 𝓝 p, complexifyPoint q ∈ R.horn :=
    hc.continuousAt.eventually (R.horn_open.mem_nhds hpHorn)
  filter_upwards [hrecognition, hpi, hhorn] with q hrecognition hpi hhorn
  constructor
  · intro hq
    simpa only [hpi hq] using R.iterate_limit _ hhorn
  · exact hrecognition hhorn

