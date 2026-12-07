-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/BandSampling.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.ChartGaugeGradient
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.CoverIntegration

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandSampling

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open SpectralBands HessianGradient ChartGaugeGradient MeasureTheory Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def mass (v : M → Variation) (x : M) := fiberPair (v x) (v x)

def kinetic (f : Frame I M) (P : OneForm I (M := M)) (v : M → Variation) (x : M) :=
  gradientSquare fun j => nabla f P j v x

theorem mass_continuous {v : M → Variation} (h : Continuous v) : Continuous (mass v) :=
  (fiberPair.continuous.comp h).clm_apply h

omit [FiniteDimensional ℝ E] in
theorem kinetic_continuous (f : Frame I M) (P : OneForm I (M := M)) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) : Continuous (kinetic f P v) := by
  unfold kinetic gradientSquare
  exact continuous_finsetSum Finset.univ fun j _ =>
    (fiberPair.continuous.comp (nabla_smooth f P hv j).continuous).clm_apply (nabla_smooth f P hv j).continuous

omit [FiniteDimensional ℝ E] in
theorem kinetic_nonneg (f : Frame I M) (P : OneForm I (M := M)) (v : M → Variation) (x : M) :
    0 ≤ kinetic f P v x := by
  unfold kinetic gradientSquare
  exact Finset.sum_nonneg fun _ _ => fiberPair_nonneg _

variable {c : BoxCover I M}

theorem cell_in_wide (n : ℕ) [NeZero n] (j : BoxGrid.Index n) :
    BoxGrid.cell n j ⊆ wideBox :=
  (BoxGrid.cell_subset n j).trans (closedBall_subset_ball (by norm_num))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem chart_gauged_smooth {e : OpenPartialHomeomorph BoxSpace M} (he : SmoothChart I e)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) {χ : BoxSpace → ℝ} (hχ : ContDiffOn ℝ ∞ χ wideBox) :
    ContDiffOn ℝ ∞ (gauged χ (v ∘ e)) wideBox :=
  gauged_smooth hχ (fun p hp => ((hv _).comp p (he p (ball_subset_closedBall hp)).2.1).contDiffAt.contDiffWithinAt)

omit [FiniteDimensional ℝ E] in
/-- A zero sample on a single cell gives a mass bound in terms of the covariant
energy and the residual gauge potential, with constants uniform in the test variation. -/
theorem cell_estimate (f : Frame I M) (P : OneForm I (M := M)) {e : OpenPartialHomeomorph BoxSpace M}
    (he : SmoothChart I e) {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hb : ∀ j p, p ∈ wideBox → ‖chartForm I e (f.covec j) p‖ ≤ B)
    (n : ℕ) [NeZero n] (j : BoxGrid.Index n) {χ : BoxSpace → ℝ} (hχ : ContDiffOn ℝ ∞ χ wideBox)
    (hA : ∀ p ∈ BoxGrid.cell n j, ‖chartForm I e P p - fderiv ℝ χ p‖ ≤ η)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v)
    (hm : (∫ p in BoxGrid.cell n j, gauged χ (v ∘ e) p) = 0) :
    (∫ p in BoxGrid.cell n j, mass v (e p)) ≤ CellEnergy.constant * (BoxGrid.scale/n)^2 *
      ∫ p in BoxGrid.cell n j, 18*B^2*kinetic f P v (e p) + 2*η^2*mass v (e p) := by
  let K := BoxGrid.cell n j
  let V := gauged χ (v ∘ e)
  have hK := BoxGrid.cell_compact n j
  have hw := cell_in_wide n j
  have hV := chart_gauged_smooth he hv hχ
  have hcell := CellEnergy.variation_poincare hK (BoxGrid.cell_convex n j) (BoxGrid.cell_subset n j)
    (hV.of_le (by simp)) hm (fun x hx y hy => BoxGrid.cell_diameter n j hx hy)
  have hid (p : BoxSpace) : fiberPair (V p) (V p) = mass v (e p) := turn_metric (rotor_norm _ _) _
  change (∫ p in K, fiberPair (V p) (V p)) ≤ _ at hcell
  simp_rw [hid] at hcell
  apply hcell.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg CellEnergy.constant_nonneg (sq_nonneg _))
  have hD : ContinuousOn (fderiv ℝ V) K := (hV.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hw
  have hec : ContinuousOn e K := e.continuousOn.mono fun p hp => (he p (ball_subset_closedBall (hw hp))).1
  have hg : ContinuousOn (fun p => kinetic f P v (e p)) K := (kinetic_continuous f P hv).comp_continuousOn hec
  have hm₀ : ContinuousOn (fun p => mass v (e p)) K := (mass_continuous hv.continuous).comp_continuousOn hec
  apply integral_mono_ae ((hD.norm.fun_pow 2).integrableOn_compact hK)
    (((continuousOn_const.mul hg).add (continuousOn_const.mul hm₀)).integrableOn_compact hK)
  apply ae_restrict_of_forall_mem hK.measurableSet
  intro p hp
  exact coordinate_deriv_bound f P (he p (ball_subset_closedBall (hw hp))).2.1 hv
    ((hχ p (hw hp)).contDiffAt (isOpen_ball.mem_nhds (hw hp)) |>.differentiableAt (by simp))
    hB (fun m => hb m p (hw hp)) hη (hA p hp)

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] {a : OneForm I (M := M)} (g : Background a c) [BackgroundData g]

/-- Vanishing means in all cells force a global mass estimate whose loss is quadratic
in the mesh diameter. The constants depend only on the geometry and the cover. -/
theorem sampling_estimate : ∃ T ≥ (1:ℝ), ∀ (P : OneForm I (M := M)) (n : ℕ) [NeZero n]
    (χ : Fin c.size → BoxGrid.Index n → BoxSpace → ℝ) (η : ℝ), 0 ≤ η →
    (∀ i j, ContDiffOn ℝ ∞ (χ i j) wideBox) →
    (∀ i j p, p ∈ BoxGrid.cell n j → ‖chartForm I (c.chart i) P p - fderiv ℝ (χ i j) p‖ ≤ η) →
    ∀ v : M → Variation, ContMDiff I 𝓘(ℝ,Variation) ∞ v →
    (∀ i j, (∫ p in BoxGrid.cell n j, gauged (χ i j) (v ∘ c.chart i) p) = 0) →
    l2Pair g v v ≤ T*(BoxGrid.scale/n)^2*((∫ x, kinetic g.frame P v x ∂g.vol) + η^2*l2Pair g v v) := by
  obtain ⟨B,hB,hcov⟩ := cover_covectors c g.frame (fun i j => BackgroundData.chartSmooth (g := g) i (g.frame.covec j))
  obtain ⟨J,hJ,hcomp⟩ := BackgroundData.comparison (g := g)
  let T := J^2*CellEnergy.constant*(18*B^2+2)
  refine ⟨max 1 T,le_max_left ..,?_⟩
  intro P n hn χ η hη hχ hA v hv hm
  let D := kinetic g.frame P v
  let W := mass v
  let Z := fun x => 18*B^2*D x + 2*η^2*W x
  let ρ := BoxGrid.scale/n
  have hD := kinetic_continuous g.frame P hv
  have hW := mass_continuous hv.continuous
  have hZ : Continuous Z := (continuous_const.mul hD).add (continuous_const.mul hW)
  have hW₀ (x) : 0 ≤ W x := fiberPair_nonneg _
  have hD₀ (x) : 0 ≤ D x := kinetic_nonneg ..
  have hZ₀ (x) : 0 ≤ Z x := by dsimp only [Z]; have := hW₀ x; have := hD₀ x; positivity
  have hloc (i : Fin c.size) : (∫ p in unitBall, W (c.chart i p)) ≤
      CellEnergy.constant*ρ^2*(∫ p in unitBall, Z (c.chart i p)) := by
    rw [BoxGrid.integral_cells n (CoverIntegration.chart_integrable i hW),BoxGrid.integral_cells n (CoverIntegration.chart_integrable i hZ),Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => cell_estimate g.frame P (c.smooth i) (zero_le_one.trans hB) hη
      (fun k p hp => hcov i k p (ball_subset_closedBall hp)) n j (hχ i j) (hA i j) hv (hm i j)
  have hglob := (hcomp W hW hW₀).1
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hloc i
  rw [← Finset.mul_sum] at hsum
  have hcom := (hcomp Z hZ hZ₀).2
  have hJ₀ := zero_le_one.trans hJ
  have hc := CellEnergy.constant_nonneg
  let _ := BackgroundData.finite (g := g)
  have hiD := hD.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hiW := hW.integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hZi : (∫ x, Z x ∂g.vol) = 18*B^2*(∫ x, D x ∂g.vol)+2*η^2*(∫ x, W x ∂g.vol) := by
    unfold Z
    rw [integral_add (hiD.const_mul _) (hiW.const_mul _),integral_const_mul,integral_const_mul]
  have hG := integral_nonneg (μ := g.vol) hD₀
  have hV := integral_nonneg (μ := g.vol) hW₀
  let G := ∫ x, D x ∂g.vol
  let V := ∫ x, W x ∂g.vol
  have hF : 18*B^2*G+2*η^2*V ≤ (18*B^2+2)*(G+η^2*V) := by
    nlinarith only [show 0 ≤ G from hG, mul_nonneg (mul_nonneg (sq_nonneg B) (sq_nonneg η)) (show 0 ≤ V from hV)]
  change V ≤ max 1 T*ρ^2*(G+η^2*V)
  calc
    V ≤ J*(CellEnergy.constant*ρ^2*(J*(∫ x, Z x ∂g.vol))) :=
      hglob.trans (mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_left hcom (by positivity))) hJ₀)
    _ = (J^2*CellEnergy.constant*ρ^2)*(18*B^2*G+2*η^2*V) := by rw [hZi]; dsimp only [G,V]; ring
    _ ≤ (J^2*CellEnergy.constant*ρ^2)*((18*B^2+2)*(G+η^2*V)) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = T*ρ^2*(G+η^2*V) := by dsimp only [T]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 T) (sq_nonneg _))
      (add_nonneg hG (mul_nonneg (sq_nonneg _) hV))

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandSampling
