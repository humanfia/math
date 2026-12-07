import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.GraphContinuation

open Set Filter Function Topology Metric
open scoped ContDiff Manifold

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

/-- A local conjugacy at a common fixed point conjugates every iterate
as a germ. -/
theorem iterate_conjugacy_germ {F G E : ℂ → ℂ} {z : ℂ}
    (hF : Continuous F) (hfix : F z = z)
    (he : ∀ᶠ w in 𝓝 z, E (F w) = G (E w)) (n : ℕ) :
    ∀ᶠ w in 𝓝 z, E (F^[n] w) = G^[n] (E w) := by
  induction n with
  | zero => exact Filter.Eventually.of_forall (fun _ => rfl)
  | succ n ih =>
    have hnfix : F^[n] z = z := (show IsFixedPt F z from hfix).iterate n
    have hn : Tendsto (F^[n]) (𝓝 z) (𝓝 z) := by
      simpa only [hnfix] using (hF.iterate n).continuousAt.tendsto (x := z)
    filter_upwards [ih, hn.eventually he] with w hw hFw
    simpa only [iterate_succ_apply', hw] using hFw

/-- Every forward-image germ at the marked fixed point is the initial
graph germ. Openness of the first return map removes its parameterization. -/
theorem GraphContinuationData.pointOf_eq_zero (D : GraphContinuationData)
    (hfix : D.F D.point = D.point) (hopen : IsOpenMap D.F)
    (he : ∀ᶠ w in 𝓝 D.point, D.E (D.F w) = D.G (D.E w)) (n : ℕ) :
    D.pointOf n D.point D.point_mem = D.pointOf 0 D.point D.point_mem := by
  have hnfix : D.F^[n] D.point = D.point := (show IsFixedPt D.F D.point from hfix).iterate n
  have heq := iterate_conjugacy_germ D.differentiable_F.continuous hfix he n
  have he0 : D.E (D.F^[n] D.point) = D.G^[n] (D.E D.point) :=
    Filter.EventuallyEq.eq_of_nhds heq
  have hon : IsOpenMap (D.F^[n]) := by
    clear hnfix heq he0
    induction n with
    | zero => intro U hU; simpa using hU
    | succ n ih =>
      rw [iterate_succ']
      exact hopen.comp ih
  have hpairs : (fun w => (D.F^[n] w, D.G^[n] (D.E w))) =ᶠ[𝓝 D.point]
      (fun w => (w, D.E w)) ∘ (D.F^[n]) := by
    filter_upwards [heq] with w hw
    exact Prod.ext rfl hw.symm
  have hdata : D.datum n D.point = D.datum 0 D.point := by
    apply Prod.ext
    · change (D.F^[n] D.point, D.G^[n] (D.E D.point)) = (D.point, D.E D.point)
      exact Prod.ext hnfix (he0.symm.trans (congrArg D.E hnfix))
    · change Filter.map (fun w => (D.F^[n] w, D.G^[n] (D.E w))) (𝓝 D.point) =
        Filter.map (fun w => (w, D.E w)) (𝓝 D.point)
      rw [Filter.map_congr hpairs, ← Filter.map_map,
        hon.map_nhds_eq ((D.differentiable_F.iterate n).continuous.continuousAt), hnfix]
  apply Subtype.ext
  apply Subtype.ext
  change ((D.family n).lift D.point).val = ((D.family 0).lift D.point).val
  rw [D.family_lift_val n D.point_mem, D.family_lift_val 0 D.point_mem]
  exact hdata

theorem GraphContinuationData.isConnected_surface (D : GraphContinuationData)
    (hconn : IsConnected D.domain) (hfix : D.F D.point = D.point) (hopen : IsOpenMap D.F)
    (he : ∀ᶠ w in 𝓝 D.point, D.E (D.F w) = D.G (D.E w)) :
    IsConnected (D.surface : Set PowerCurveGerm) := by
  apply pairSurface_isConnected D.family (fun _ => hconn)
    (g := (D.pointOf 0 D.point D.point_mem).val)
  intro n
  refine ⟨D.point, D.point_mem, ?_⟩
  exact congrArg Subtype.val (D.pointOf_eq_zero hfix hopen he n)

theorem GraphContinuationData.shift_fixes_point (D : GraphContinuationData)
    (hfix : D.F D.point = D.point) (hopen : IsOpenMap D.F)
    (he : ∀ᶠ w in 𝓝 D.point, D.E (D.F w) = D.G (D.E w)) :
    D.shift (D.pointOf 0 D.point D.point_mem) = D.pointOf 0 D.point D.point_mem := by
  rw [D.shift_pointOf]
  exact D.pointOf_eq_zero hfix hopen he 1

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
