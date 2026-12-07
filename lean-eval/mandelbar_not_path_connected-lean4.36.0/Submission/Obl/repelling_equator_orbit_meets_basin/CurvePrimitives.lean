import Submission.Port.RealIrreducible
import Submission.Obl.repelling_equator_orbit_meets_basin.SmoothCurves
import Submission.LeanPool.RiemannMappingTheorem.HasSqrt

open Complex Set Filter Topology Function Metric MeasureTheory

namespace Submission.Obl.repelling_equator_orbit_meets_basin

lemma flatCurve_integral_eq_of_loop_integrals_zero
    {D : Set ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f D)
    (hloop : ∀ a : ℂ, ∀ p : FlatCurve D a a, p.integral f = 0)
    {a b : ℂ} (p q : FlatCurve D a b) : p.integral f = q.integral f := by
  have h := hloop a (p.trans q.symm)
  rw [FlatCurve.integral_trans _ _ hf, FlatCurve.integral_symm] at h
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h)

/-- Vanishing integrals of smooth closed curves give a global primitive on a domain. -/
lemma hasPrimitives_of_flatCurve_integrals_zero {D : Set ℂ}
    (hD : IsOpen D) (hc : IsConnected D)
    (hloop : ∀ f : ℂ → ℂ, DifferentiableOn ℂ f D →
      ∀ a : ℂ, ∀ p : FlatCurve D a a, p.integral f = 0) : hasPrimitives D := by
  classical
  intro f hf
  obtain ⟨a, ha⟩ := hc.nonempty
  let p (b : ℂ) (hb : b ∈ D) : FlatCurve D a b :=
    Classical.choice (exists_flatCurve hD hc.isPreconnected ha hb)
  let G : ℂ → ℂ := fun b => if hb : b ∈ D then (p b hb).integral f else 0
  have hG (b : ℂ) (hb : b ∈ D) : G b = (p b hb).integral f := dite_eq_left hb
  have hderiv : ∀ x ∈ D, HasDerivAt G (f x) x := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hD x hx
    obtain ⟨g, hg⟩ := (hf.mono hsub).isExactOn_ball
    have heq : G =ᶠ[𝓝 x] (fun y => g y - g x + G x) := by
      filter_upwards [ball_mem_nhds x hr] with y hy
      let q : FlatCurve (ball x r) x y := FlatCurve.segment (mem_ball_self hr) hy subset_rfl
      have hxy := flatCurve_integral_eq_of_loop_integrals_zero hf.continuousOn (hloop f hf)
        ((p x hx).trans (q.mono hsub)) (p y (hsub hy))
      rw [FlatCurve.integral_trans _ _ hf.continuousOn] at hxy
      have hq : (q.mono hsub).integral f = g y - g x :=
        q.integral_of_primitive (hf.continuousOn.mono hsub) hg
      rw [hq, ← hG x hx, ← hG y (hsub hy)] at hxy
      exact hxy.symm.trans (add_comm _ _)
    exact (((hg x (mem_ball_self hr)).sub_const (g x)).add_const (G x)).congr_of_eventuallyEq heq
  exact ⟨G, fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt,
    fun x hx => (hderiv x hx).deriv⟩

end Submission.Obl.repelling_equator_orbit_meets_basin
