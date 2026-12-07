-- Adapted from LOT o069/x0162, 9ead201, Submission/Obl/Surgery__normalizeFramedTorusPeriod/MarkVector.lean.
import Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.MarkedFrame

namespace Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark

open Submission.Lib TetrahedronIntegral ClutchingCylinder FramedTorusCharts
open Surgery__cutTorusClutchingPeriod Surgery__cutTorusClutchingPeriod.Panels
open Configuration__tetrahedronIntegralProduct.Comparison Configuration__tetrahedronIntegralProduct.Sectors
open Configuration__existsClutchingPropagator (pull_eq_of_value)
open Set Function Filter Topology NormedSpace
open scoped ContDiff Manifold

noncomputable section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def linear (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) (z : Pairs) : Mat :=
  (adjusted C (k z,z.2.1,center e z)).comp (back e z)
def pairVector (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) (z : Pairs) : E :=
  linear C e k z (diff e z)
def polarVector (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) (w : Polars) : E :=
  linear C e k (realize w) (sec e w)
abbrev angular (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) := ang (polarVector C e k)

theorem smooth_linear (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (linear C e k) :=
  ((smooth_adjusted C).comp (hk.prodMk ((contDiff_fst.comp contDiff_snd).prodMk (smooth_center e)))).clm_comp (smooth_back e)
theorem smooth_pairVector (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (pairVector C e k) := (smooth_linear C e hk).clm_apply (smooth_diff e)
theorem smooth_polarVector (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (polarVector C e k) := ((smooth_linear C e hk).comp smooth_realize).clm_apply (smooth_sec e)

theorem regular (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) {w : Polars}
    (hq : w.2.1 ∈ square) (hu : w.2.2.2.2 ≠ 0) : FamilyInterpolation.Regular (angular C e k) w := by
  have hi : Injective (linear C e k (realize w)) := (bijective_adjusted C _ hq _).1.comp
    (DiskCoordinates.d (e.map w.2.1.2).symm (mid e (realize w))).injective
  apply FamilyInterpolation.regular_angular (smooth_polarVector C e hk).contDiffAt
  intro h
  exact PairCollision.secant_ne_zero (e.map w.2.1.2) _ _ hu (hi (h.trans (linear C e k _).map_zero.symm))

theorem pos_scale {r : X → ℝ} {v : X → E} {x : X} (hr : DifferentiableAt ℝ r x)
    (hv : DifferentiableAt ℝ v x) (hp : 0 < r x) : ang (fun w ↦ r w • v w) x = ang v x := by
  by_cases hn : v x = 0
  · ext w; simp [ang,pull,DiskAngular.normalizedAngular,DiskAngular.angular,hn]
  · exact normalizedAngular_pull_pos_smul hr hv hp hn

theorem pair_scale (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) :
    pairVector C e k = fun z ↦ ‖z.2.2.2-z.2.2.1‖ • polarVector C e k (CylinderExchange.coordinates z) := by
  funext z
  rw [polarVector,show realize (CylinderExchange.coordinates z) = z from congrFun realize_coords z,← map_smul,sec_on_pair]
  rfl

theorem on_pair (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k) {z : Pairs} (hd : Good z) :
    pairForm (angular C e k) z = ang (pairVector C e k) z := by
  have hc := (CylinderExchange.smooth_coords hd).differentiableAt (by simp)
  change pull CylinderExchange.coordinates (ang _) z = _
  rw [test_ang _ hc (smooth_polarVector C e hk),pair_scale]
  apply Eq.symm
  exact pos_scale (r := fun w : Pairs ↦ ‖w.2.2.2-w.2.2.1‖) (v := polarVector C e k ∘ CylinderExchange.coordinates)
    ((by fun_prop : DifferentiableAt ℝ (fun w : Pairs ↦ w.2.2.2-w.2.2.1) z).norm ℝ (sub_ne_zero.mpr hd.symm))
    (((smooth_polarVector C e hk).differentiable (by simp) _).comp _ hc) (norm_pos_iff.mpr (sub_ne_zero.mpr hd.symm))

theorem test (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k)
    {f : X → Pairs} {x : X} (hf : DifferentiableAt ℝ f x) (hd : Good (f x)) :
    pull f (pairForm (angular C e k)) x = ang (pairVector C e k ∘ f) x :=
  (pull_eq_of_value _ (on_pair C e hk hd)).trans (test_ang _ hf (smooth_pairVector C e hk))

theorem collision_scale (C : Chart) (e : DiskCoordinates ℝ) (k : Pairs → ℝ) :
    applied (frameWith C k) = fun z ↦ ‖z.2.2.2‖ • polarVector C e k (CylinderExchange.collisionMap z) := by
  funext z
  have hc : center e (diag z) = z.2.2.1 := by simp [center,mid,diag]
  rw [polarVector,show realize (CylinderExchange.collisionMap z) = diag z from congrFun realize_collision z]
  simp only [linear,ContinuousLinearMap.comp_apply,hc]
  have hb : back e (diag z) (sec e (CylinderExchange.collisionMap z)) = normalize z.2.2.2 := by
    simp only [back,mid,diag,midpoint_self,sec,CylinderExchange.collisionMap,PairCollision.secant_zero,ContinuousLinearEquiv.coe_coe]
    exact
      back_forward (e.map z.2.1.2) z.2.2.1 (normalize z.2.2.2)
  rw [hb,← map_smul,norm_smul_normalize]
  rfl

theorem collision (C : Chart) (e : DiskCoordinates ℝ) {k : Pairs → ℝ} (hk : ContDiff ℝ ∞ k)
    {z : Pairs} (hu : z.2.2.2 ≠ 0) :
    pull CylinderExchange.collisionMap (angular C e k) z = ang (applied (frameWith C k)) z := by
  have hc := (FamilyDirections.smooth_collisionMap hu).differentiableAt (by simp)
  rw [angular,test_ang _ hc (smooth_polarVector C e hk),collision_scale C e k]
  exact (pos_scale (r := fun w : Pairs ↦ ‖w.2.2.2‖) (v := polarVector C e k ∘ CylinderExchange.collisionMap)
    ((by fun_prop : DifferentiableAt ℝ (fun w : Pairs ↦ w.2.2.2) z).norm ℝ hu)
    (((smooth_polarVector C e hk).differentiable (by simp) _).comp _ hc) (norm_pos_iff.mpr hu)).symm

end
end Submission.Obl.Surgery__localizedTetrahedronTori.Normalization.Mark
