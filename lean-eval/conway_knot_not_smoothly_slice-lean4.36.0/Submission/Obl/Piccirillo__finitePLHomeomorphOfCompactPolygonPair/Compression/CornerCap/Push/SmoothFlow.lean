-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Push/SmoothFlow.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.FlowShift
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push.NativeFlow

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
section

open Set Topology Manifold
open scoped ContDiff

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.smoothInvariantFlowShift, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothFlow.lean:11-23, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- A smooth time shift constant on each orbit is a diffeomorphism. -/
def smoothInvariantFlowShift
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace F M]
    (G : Flow ℝ M)
    (hG : ContMDiff ((𝓘(ℝ, F)).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, F)) ∞
      (fun p : M × ℝ => G p.2 p.1))
    (τ : M → ℝ) (hτ : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, ℝ)) ∞ τ)
    (hinv : ∀ t x, τ (G t x) = τ x) :
    Diffeomorph (𝓘(ℝ, F)) (𝓘(ℝ, F)) M M ∞ where
  toEquiv := (invariantFlowShift G τ hτ.continuous hinv).toEquiv
  contMDiff_toFun := hG.comp (contMDiff_id.prodMk hτ)
  contMDiff_invFun := hG.comp (contMDiff_id.prodMk hτ.neg)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.flow_height_le_positive_time, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothFlow.lean:25-46, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- A height with speed in `[0,1]` increases by at most the positive part
of elapsed time. This also controls negative orbitwise time shifts. -/
theorem flow_height_le_positive_time
    {X : Type*} [TopologicalSpace X] (G : Flow ℝ X) {b D : X → ℝ}
    (hder : ∀ x t, HasDerivAt (fun s : ℝ => b (G s x)) (D (G t x)) t)
    (hbound : ∀ x, D x ∈ Icc 0 1) (x : X) (t : ℝ) :
    b (G t x) ≤ b x + max t 0 := by
  have hm : Monotone (fun s : ℝ => b (G s x)) :=
    monotone_of_deriv_nonneg (fun s => (hder x s).differentiableAt)
      (fun s => by rw [(hder x s).deriv]; exact (hbound _).1)
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => b (G u x) - u) (D (G s x) - 1) s :=
    (hder x s).sub (hasDerivAt_id s)
  have ha : Antitone (fun s : ℝ => b (G s x) - s) :=
    antitone_of_deriv_nonpos (fun s => (hd s).differentiableAt)
      (fun s => by rw [(hd s).deriv]; exact sub_nonpos.mpr (hbound _).2)
  rcases le_total 0 t with ht | ht
  · have h := ha ht
    change b (G t x) - t ≤ b (G 0 x) - 0 at h
    rw [G.map_zero_apply, sub_zero] at h
    rw [max_eq_left ht]
    linarith
  · simpa only [G.map_zero_apply, max_eq_right ht, add_zero] using hm ht

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin.native_flow_eq_of_field_eq_along, obligation o363, Submission/Obl/hs_corner_boundary_disk_relative_neat_pushin/SmoothFlow.lean:48-71, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_corner_boundary_disk_relative_neat_pushin | open Set Topology Manifold | open scoped ContDiff
/-- Flows of fields agreeing along a compact time interval agree there. -/
theorem native_flow_eq_of_field_eq_along
    {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [TopologicalSpace M] [ChartedSpace F M] [IsManifold (𝓘(ℝ, F)) ∞ M] [T2Space M]
    {v w : (x : M) → TangentSpace (𝓘(ℝ, F)) x}
    (hv : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, v x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hw : ContMDiff (𝓘(ℝ, F)) (𝓘(ℝ, F).tangent) 1
      (fun x => (⟨x, w x⟩ : TangentBundle (𝓘(ℝ, F)) M)))
    (hvc : IsCompact (closure {x | v x ≠ 0}))
    (hwc : IsCompact (closure {x | w x ≠ 0}))
    {r : ℝ} (hr : 0 < r) (x : M)
    (heq : ∀ t : ℝ, |t| < r →
      w (NativeFlow.toFlow hv hvc t x) = v (NativeFlow.toFlow hv hvc t x))
    {t : ℝ} (ht : |t| < r) :
    NativeFlow.toFlow hw hwc t x = NativeFlow.toFlow hv hvc t x := by
  apply isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (t₀ := 0) (a := -r) (b := r) ⟨neg_lt_zero.mpr hr, hr⟩ hw
    ((NativeFlow.isMIntegralCurve_toFlow hw hwc x).isMIntegralCurveOn _) ?_ ?_
    (abs_lt.mp ht)
  · intro u hu
    rw [heq u (abs_lt.mpr hu)]
    exact (NativeFlow.isMIntegralCurve_toFlow hv hvc x u).hasMFDerivWithinAt
  · simp only [Flow.map_zero_apply]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Push
