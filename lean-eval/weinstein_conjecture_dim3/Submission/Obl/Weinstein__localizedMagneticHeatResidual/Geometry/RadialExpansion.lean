-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/RadialExpansion.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/RadialExpansion.lean.
import Submission.Lib.RadialGauge

/-! # First-order expansion of a connection in centered radial gauge -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.RadialGauge Submission.Lib.MonopoleVortices
open Set MeasureTheory Metric
open scoped Interval ContDiff Topology

noncomputable section

set_option maxSynthPendingDepth 3

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

abbrev Covector (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] ℝ
abbrev BilinearForm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] := V →L[ℝ] Covector V

/-- The local radial representative of a connection in terms of its curvature. -/
def radialForm (F : V → BilinearForm V) (x : V) : Covector V :=
  ∫ t in (0:ℝ)..1, t • F (t • x) x

private theorem radial_mem {s : Set V} (hs : Convex ℝ s) (h0 : 0 ∈ s) {x : V} (hx : x ∈ s)
    {t : ℝ} (ht : t ∈ [[(0:ℝ),1]]) : t • x ∈ s := by
  simpa [AffineMap.lineMap_apply_module] using hs.lineMap_mem h0 hx (by simpa only [uIcc_of_le zero_le_one] using ht)

private theorem radial_integrand_continuous {F : V → BilinearForm V} {s : Set V}
    (hs : Convex ℝ s) (h0 : 0 ∈ s) (hc : ContinuousOn F s) {x : V} (hx : x ∈ s) :
    ContinuousOn (fun t : ℝ ↦ t • F (t • x) x) [[(0:ℝ),1]] :=
  continuousOn_id.smul ((hc.comp (continuous_id.smul continuous_const).continuousOn
    (fun _ ht ↦ radial_mem hs h0 hx ht)).clm_apply continuousOn_const)

/-- The representative is obtained by the ordinary radial gauge change on the potential. -/
theorem radialForm_eq_residual {F : V → BilinearForm V} {s : Set V} (hs : Convex ℝ s)
    (ho : IsOpen s) (h0 : 0 ∈ s) {A : V → Covector V} (hA : ContDiffOn ℝ ∞ A s)
    (hF : ∀ x ∈ s, ∀ v w, curv A x v w = F x v w) (hc : ContinuousOn F s)
    {x : V} (hx : x ∈ s) : radialForm F x = A x - fderiv ℝ (lineIntegral A 0) x := by
  ext v
  have h := sub_fderiv_lineIntegral_eq ho hs hA h0 hx v
  unfold radialForm
  rw [ContinuousLinearMap.intervalIntegral_apply (radial_integrand_continuous hs h0 hc hx).intervalIntegrable,
    sub_apply, h]
  apply intervalIntegral.integral_congr
  intro t ht
  simp only [chord, sub_zero, add_zero, smul_apply, smul_eq_mul]
  rw [hF _ (radial_mem hs h0 hx ht)]

/-- Differentiate the chord integral. At the center its derivative is half
the curvature and therefore has zero trace whenever the curvature is skew. -/
theorem fderiv_radialForm {F : V → BilinearForm V} {s : Set V} (hs : Convex ℝ s)
    (ho : IsOpen s) (h0 : 0 ∈ s) (hF : ContDiffOn ℝ 1 F s) {x : V} (hx : x ∈ s) :
    fderiv ℝ (radialForm F) x = ∫ t in (0:ℝ)..1,
      t • (F (t • x) + t • (fderiv ℝ F (t • x)).flip x) := by
  let f (x : V) (t : ℝ) := t • F (t • x) x
  have hprod : ContDiffOn ℝ 1 f.uncurry (s ×ˢ [[(0:ℝ),1]]) := by
    have hm : MapsTo (fun q : V × ℝ ↦ q.2 • q.1) (s ×ˢ [[(0:ℝ),1]]) s :=
      fun q hq ↦ radial_mem hs h0 hq.1 hq.2
    exact contDiff_snd.contDiffOn.smul
      ((hF.comp (contDiff_snd.smul contDiff_fst).contDiffOn
        hm).clm_apply contDiff_fst.contDiffOn)
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (ho.mem_nhds hx) hprod).fderiv
  change fderiv ℝ (radialForm F) x = _ at h
  rw [h]
  apply intervalIntegral.integral_congr
  intro t ht
  have htF := ((hF _ (radial_mem hs h0 hx ht)).contDiffAt
    (ho.mem_nhds (radial_mem hs h0 hx ht))).differentiableAt one_ne_zero
  have hd := (((htF.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)).clm_apply
    (hasFDerivAt_id x)).const_smul t).fderiv
  change fderiv ℝ (fun x ↦ t • (F (t • x)) x) x = _ at hd ⊢
  rw [hd]
  ext v w
  simp [ContinuousLinearMap.flip_apply, smul_add]

/-- Bounds used when squaring the local Dirac operator on a radial Gaussian.
The scalar potential vanishes in the radial direction. Its derivative has
a skew leading term, with an error controlled by the first derivative of curvature. -/
theorem radialForm_estimates {F : V → BilinearForm V} {s : Set V} (hs : Convex ℝ s)
    (ho : IsOpen s) (h0 : 0 ∈ s) (hF : ContDiffOn ℝ 1 F s)
    (halt : ∀ x ∈ s, ∀ v, F x v v = 0)
    {B L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ x ∈ s, ‖F x‖ ≤ B) (hl : ∀ x ∈ s, ‖fderiv ℝ F x‖ ≤ L)
    {x : V} (hx : x ∈ s) :
    radialForm F x x = 0 ∧ ‖radialForm F x‖ ≤ B * ‖x‖ / 2 ∧
      ‖fderiv ℝ (radialForm F) x - (1/2:ℝ) • F 0‖ ≤ L*‖x‖ := by
  have hInt := radial_integrand_continuous hs h0 hF.continuousOn hx
  have htmem := fun t (ht : t ∈ [[(0:ℝ),1]]) ↦ radial_mem hs h0 hx ht
  have hd (w) (hw : w ∈ s) := ((hF w hw).contDiffAt (ho.mem_nhds hw)).differentiableAt one_ne_zero
  have hLips (w) (hw : w ∈ s) : ‖F w - F 0‖ ≤ L*‖w‖ := by
    simpa using hs.norm_image_sub_le_of_norm_fderiv_le hd hl h0 hw
  refine ⟨?_,?_,?_⟩
  · unfold radialForm
    rw [ContinuousLinearMap.intervalIntegral_apply hInt.intervalIntegrable]
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 1) (μ := volume)]
    apply intervalIntegral.integral_congr
    intro t ht
    simp [halt _ (htmem t ht) x]
  · calc
      _ ≤ ∫ t in (0:ℝ)..1, t * (B*‖x‖) := by
        apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
          ((continuous_id.mul continuous_const).intervalIntegrable ..)
        filter_upwards with t ht
        rw [norm_smul, Real.norm_of_nonneg ht.1.le]
        exact mul_le_mul_of_nonneg_left (((F _).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hb _ (htmem t (by simpa [uIcc_of_le zero_le_one] using
            (Ioc_subset_Icc_self ht)))) (norm_nonneg x))) ht.1.le
      _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; ring
  · have hconst : (∫ t in (0:ℝ)..1, t • F 0) = (1/2:ℝ) • F 0 := by
      rw [intervalIntegral.integral_smul_const (fun t : ℝ ↦ t) (F 0),integral_id]
      norm_num
    rw [fderiv_radialForm hs ho h0 hF hx, ← hconst]
    have hderCont := (hF.fderiv_of_isOpen ho (m := 0) (by simp)).continuousOn
    have hp : ContinuousOn (fun t : ℝ ↦ t • x) [[(0:ℝ),1]] :=
      (continuous_id.smul continuous_const).continuousOn
    have hf := hF.continuousOn.comp hp htmem
    have hdf := hderCont.comp hp htmem
    have hflip := ((ContinuousLinearMap.flipₗᵢ ℝ V V (Covector V)).continuous.comp_continuousOn
      hdf).clm_apply (continuousOn_const (c := x))
    have hInt₁ := (continuousOn_id.smul (hf.add (continuousOn_id.smul hflip))).intervalIntegrable
      (μ := volume)
    change IntervalIntegrable (fun t : ℝ ↦ t • (F (t • x) + t • (fderiv ℝ F (t • x)).flip x))
      volume 0 1 at hInt₁
    have hi0 : IntervalIntegrable (fun t : ℝ ↦ t • F 0) volume 0 1 :=
      (continuous_id.smul continuous_const).intervalIntegrable ..
    rw [← intervalIntegral.integral_sub hInt₁ hi0]
    calc
      _ ≤ ∫ t in (0:ℝ)..1, t * (2*(L*‖x‖)) := by
        apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one _
          ((continuous_id.mul continuous_const).intervalIntegrable ..)
        filter_upwards with t ht
        have hu : t ∈ [[(0:ℝ),1]] := by simpa [uIcc_of_le zero_le_one] using (Ioc_subset_Icc_self ht)
        have htn : ‖t‖ ≤ 1 := by rw [Real.norm_of_nonneg ht.1.le]; exact ht.2
        have hm : ‖t • x‖ ≤ ‖x‖ := by
          rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) htn
        have h₁ := (hLips _ (htmem t hu)).trans (mul_le_mul_of_nonneg_left hm hL)
        let d := (fderiv ℝ F (t • x)).flip x
        have h₂ : ‖t • d‖ ≤ L*‖x‖ := calc
          _ ≤ ‖d‖ := by rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) htn
          _ ≤ ‖(fderiv ℝ F (t • x)).flip‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ _ := by rw [ContinuousLinearMap.opNorm_flip]; gcongr; exact hl _ (htmem t hu)
        change ‖t • (F (t•x) + t • d) - t • F 0‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.1.le,
          show F (t•x)+t•d-F 0 = (F (t•x)-F 0)+t•d by abel]
        apply mul_le_mul_of_nonneg_left _ ht.1.le
        linarith only [norm_add_le (F (t•x)-F 0) (t•d), h₁,h₂]
      _ = _ := by rw [intervalIntegral.integral_mul_const,integral_id]; ring

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
