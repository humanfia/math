-- Adapted from this LOT tree, o154/x0408 at f8aa8bb, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/ShellSurface.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.PolarShell
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RayMesh

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis

open Set Metric Filter Geometry LeanEval.KnotTheory
open scoped Topology
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Lib.RelativeDiskApproximation (polyhedral_neighborhood)

/-- A fixed finite physical mesh has two marked polar boundary intervals in
the interior of a shell. The surface has a plane chart off those intervals
and agrees with the original angular half-plane near the intervals. -/
theorem marked_shell_surface (h : R3 ≃ₜ R3) (neg : PLAt h (axialPoint (-1))) (pos : PLAt h (axialPoint 1)) :
    ∃ (d s : ℝ) (K J : SimplicialComplex ℝ R3),
      d ∈ Ioo 0 1 ∧ K.faces.Finite ∧ J ≤ K ∧
      ∀ x ∈ radialShell d,
        (h x ∈ J.space ↔ x ∈ range axialPoint) ∧
        (x ∈ range axialPoint → ∀ᶠ z in 𝓝 x,
          (h z ∈ K.space ↔ rayHeight s (axisNormal z) = 0 ∧ 0 ≤ (axisNormal z).im) ∧
          (h z ∈ J.space ↔ z ∈ range axialPoint)) ∧
        (h x ∈ K.space → x ∉ range axialPoint →
          ∃ (G : R3 ≃ₜ R3) (L : R3 →ᵃ[ℝ] ℝ) (v : R3), AffineCharts G ∧ G (h x) = h x ∧
            L (h x) = 0 ∧ L.linear v = 1 ∧ ∀ᶠ y in 𝓝 (h x), G y ∈ K.space ↔ L y = 0) := by
  obtain ⟨d,s,q,bd,cq,Fq,mark,plane⟩ := polar_shell_ray h neg pos
  obtain ⟨D,cD,cut,inside,_⟩ := polyhedral_neighborhood ((radialShell_compact d).image h.continuous)
    isOpen_univ (subset_univ _)
  obtain ⟨K,J,cK,sub,ks,js⟩ := angular_ray_mesh cD.isBounded cut s q cq Fq
  refine ⟨d,s,K,J,bd,cK,sub,fun x hx => ?_⟩
  have din : h x ∈ interior D := inside (mem_image_of_mem h hx)
  have cap : ∀ᶠ y in 𝓝 (h x), y ∈ D := mem_interior_iff_mem_nhds.mp din
  obtain ⟨zero,germ⟩ := mark x hx
  refine ⟨?_,fun on => ?_,fun hit off => ?_⟩
  · rw [js,mem_inter_iff]
    exact ⟨fun hp => zero.mp hp.2,fun hp => ⟨interior_subset din,zero.mpr hp⟩⟩
  · have nearby := (germ on).comp_tendsto (h.continuous.tendsto x)
    filter_upwards [nearby,(h.continuous.tendsto x).eventually cap] with z ez dz
    change q (h z) = axisNormal (h.symm (h z)) at ez
    rw [h.symm_apply_apply] at ez
    simp only [ks,js,mem_inter_iff,mem_ofPred_eq,ez,dz,true_and,axisNormal_zero_iff]
  · rw [ks] at hit
    have ray : rayHeight s (q (h x)) = 0 := hit.2.1
    have nz : q (h x) ≠ 0 := fun e => off (zero.mp e)
    have im : 0 < (q (h x)).im := by
      apply lt_of_le_of_ne hit.2.2
      intro eq
      apply nz
      apply Complex.ext _ eq.symm
      change (q (h x)).re+s*(q (h x)).im = 0 at ray
      simpa [← eq] using ray
    obtain ⟨G,L,v,cG,gx,Lx,Lv,eg⟩ := plane _ nz ray
    have tg : Tendsto G (𝓝 (h x)) (𝓝 (h x)) := by
      have t := G.continuous.tendsto (h x)
      rwa [gx] at t
    have imPos : ∀ᶠ y in 𝓝 (h x), 0 < (q y).im :=
      (isOpen_lt continuous_const (Complex.continuous_im.comp cq)).mem_nhds im
    refine ⟨G,L,v,cG,gx,Lx,Lv,?_⟩
    filter_upwards [eg,tg.eventually cap,tg.eventually imPos] with y ey dy py
    change rayHeight s (q (G y)) = L y at ey
    simp only [ks,mem_inter_iff,mem_ofPred_eq,ey,dy,py.le,and_true,true_and]

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis
