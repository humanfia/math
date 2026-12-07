import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.ScalarLength
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.Midpoint

open Bundle Set Filter MeasureTheory Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
  [IsRiemannianManifold I M]

/-- A local scalar potential bounds the distance from below whenever its increase is less
than the radius on which its differential is controlled. Nearly shortest curves then stay
inside that radius automatically. -/
theorem local_potential_le_dist
    {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 1 f U)
    (hdf : ∀ z ∈ U, ∀ v : TangentSpace I z, ‖mvfderiv I f z v‖ ≤ ‖v‖)
    (x y : M) {r : ℝ} (hball : Metric.ball x r ⊆ U) (hgap : f y - f x ≤ r) :
    f y - f x ≤ dist x y := by
  by_contra h
  have hlt : dist x y < f y - f x := lt_of_not_ge h
  have hpos : 0 < f y - f x := lt_of_le_of_lt dist_nonneg hlt
  have hbound : riemannianEDist I x y < ENNReal.ofReal (f y - f x) := by
    rw [← IsRiemannianManifold.out, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
  obtain ⟨σ, hσ0, hσ1, hσ, hlen, _⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hbound (a := 0) (b := 1) zero_lt_one
  have himage : MapsTo σ (Icc (0 : ℝ) 1) U := by
    intro t ht
    have hd : riemannianEDist I x (σ t) < ENNReal.ofReal (f y - f x) :=
      (riemannianEDist_le_pathELength hσ.contMDiffOn hσ0 rfl ht.1).trans_lt
        ((pathELength_mono le_rfl ht.2).trans_lt hlen)
    rw [← IsRiemannianManifold.out, edist_dist] at hd
    have hd' := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hd
    apply hball
    simpa only [Metric.mem_ball, dist_comm] using hd'.trans_le hgap
  have hcomp := norm_scalar_sub_le_length hU hf hdf zero_le_one hσ.contMDiffOn himage
  rw [hσ0, hσ1, Real.norm_eq_abs, abs_of_pos hpos] at hcomp
  rw [pathELength_eq_ofReal_integral zero_le_one hσ.contMDiffOn] at hlen
  have hshort := (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlen
  exact (not_lt_of_ge hcomp) hshort

end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
