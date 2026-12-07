import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.DiracCounting

namespace Submission.Obl.Weinstein__boundedCurvatureGaussianCount.CurvatureBand

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole
open Submission.Lib.MonopoleVortices
open Real SpectralBands HessianGradient BandSampling ChartGaugeGradient MeasureTheory Set Metric
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [BackgroundData g]

local instance : ∀ x : M, ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) := fun _ =>
  inferInstanceAs (ContinuousAdd (E →L[ℝ] ℝ))

omit [CompactSpace M] [BorelSpace M] in
/-- A curvature bound alone supplies compatible gauge estimates for all the cells. -/
theorem curvature_gauges :
    ∃ A ≥ (1:ℝ), ∀ (P : OneForm I (M := M)) (F : TwoForm I (M := M)), IsExteriorDerivative I P F →
      ∀ Q ≥ (0:ℝ), (∀ x j, |g.frame.magnetic F x j| ≤ Q) →
      ∀ (n : ℕ) [NeZero n] (i : Fin c.size) (j : BoxGrid.Index n),
      ∃ χ : BoxSpace → ℝ, ContDiffOn ℝ ∞ χ wideBox ∧ ∀ p ∈ BoxGrid.cell n j,
        ‖chartForm I (c.chart i) P p - fderiv ℝ χ p‖ ≤ A*Q*(BoxGrid.scale/n) := by
  obtain ⟨B,hB,hb⟩ := cover_covectors c g.frame fun i j => BackgroundData.chartSmooth (g := g) i (g.frame.covec j)
  let A := 6*B^2
  have hA : 1 ≤ A := by dsimp [A]; nlinarith only [hB,sq_nonneg (B-1)]
  refine ⟨A,hA,?_⟩
  intro P F hF Q hQ hmag n hn i j
  let K := BoxGrid.cell n j
  let e := c.chart i
  have hk := cell_in_wide n j
  by_cases hne : K.Nonempty
  · obtain ⟨o,ho⟩ := hne
    have hs : ContDiffOn ℝ ∞ (chartForm I e P) wideBox := fun p hp =>
      (BackgroundData.chartSmooth (g := g) i P p (ball_subset_closedBall hp)).contDiffWithinAt
    have hcurv (p : BoxSpace) (hp : p ∈ wideBox) (v w : BoxSpace) :
        |curv (chartForm I e P) p v w| ≤ A*Q*‖v‖*‖w‖ :=
      coordinate_curvature_bound g.frame hF (zero_le_one.trans hB) (fun k => hb i k p (ball_subset_closedBall hp))
        (hmag (e p)) (BackgroundData.chartCurvature (g := g) i hF p hp) v w
    have hC := mul_nonneg (zero_le_one.trans hA) hQ
    obtain ⟨χ,hχ,_,hres⟩ := Submission.Lib.RadialGauge.exists_radialGauge isOpen_ball (convex_ball _ _)
      hs (hk ho) hC hcurv
    refine ⟨χ,hχ,fun p hp => ?_⟩
    have h := mul_le_mul_of_nonneg_left (BoxGrid.cell_diameter n j ho hp) hC
    exact (hres p (hk hp)).2.2.trans (by linarith only [h,mul_nonneg hC (norm_nonneg (p-o))])
  · exact ⟨0,contDiffOn_const,fun p hp => (hne ⟨p,hp⟩).elim⟩

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
private theorem correction_bound (f : Frame I M) : ∃ J ≥ (1:ℝ), ∀ x v, ‖hessianFrameTerm f x v‖ ≤ J*‖v‖ := by
  obtain ⟨J,hJ⟩ := (isCompact_univ.prod (isCompact_closedBall (0:Variation) 1)).exists_bound_of_continuousOn
    (continuous_frameTerm f).continuousOn
  refine ⟨max 1 J,le_max_left ..,?_⟩
  intro x v
  have hv : ‖v‖ • (‖v‖⁻¹ • v) = v := by by_cases h : v = 0 <;> simp [h,smul_smul,norm_ne_zero_iff.mpr]
  have hn : ‖v‖⁻¹ • v ∈ closedBall (0:Variation) 1 := by by_cases h : v = 0 <;> simp [h,norm_smul,norm_ne_zero_iff.mpr]
  have h := (hJ (x,‖v‖⁻¹ • v) ⟨mem_univ _,hn⟩).trans (le_max_right 1 J)
  calc
    _ = ‖‖v‖ • hessianFrameTerm f x (‖v‖⁻¹ • v)‖ := by rw [← frameTerm_smul,hv]
    _ ≤ _ := by rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),mul_comm]; exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

variable [I.Boundaryless]

/-- Polynomial counting for a purely abelian connection of arbitrary curvature
bounded by Br. Neither the connection nor its curvature need solve a monopole equation. -/
theorem band_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ C ≥ (1:ℝ), ∀ (r : ℝ) (P : OneForm I (M := M)) (F : TwoForm I (M := M)),
      1 ≤ r → IsExteriorDerivative I P F → (∀ x j, |g.frame.magnetic F x j| ≤ B*r) →
      ∀ t ∈ Icc (0:ℝ) 1, ∀ Λ (J : Set ℝ), (∀ e ∈ J, |e| ≤ Λ) →
      FiniteDimensional ℝ (band g r ⟨P,F,0⟩ t J) ∧
      (Module.finrank ℝ (band g r ⟨P,F,0⟩ t J):ℝ) ≤ C*(r+Λ^2)*sqrt (r+Λ^2) := by
  let _ := BackgroundData.finite (g := g)
  obtain ⟨C,hC,hkin⟩ := covariant_energy_estimate g
  obtain ⟨A,hA,hgauges⟩ := curvature_gauges g
  obtain ⟨L,hL,hframe⟩ := correction_bound g.frame
  let Z := 2*‖fiberPair‖
  let G := 2*Z*(1+L^2)+C*(1+B)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hG : 1 ≤ G := by
    dsimp only [G]
    nlinarith only [hC,mul_nonneg (zero_le_one.trans hC) hB,mul_nonneg hZ (add_nonneg zero_le_one (sq_nonneg L))]
  obtain ⟨K,hK,hcount⟩ := BandCounting.dimension_of_estimates g G (max 1 (A*B)) hG (le_max_left ..)
  refine ⟨K,hK,?_⟩
  intro r P F hr hF hmag t ht Λ J hJ
  let u : Configuration I M := ⟨P,F,0⟩
  let R := r+Λ^2
  have hr₀ := zero_le_one.trans hr
  have hrR : r ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hΛR : Λ^2 ≤ R := le_add_of_nonneg_left hr₀
  have hR := hr.trans hrR
  have htF := exterior_smul hF t
  have htmag (x : M) (j : Fin 3) : |g.frame.magnetic (t•F) x j| ≤ B*r := by
    change |t*g.frame.magnetic F x j| ≤ _
    rw [abs_mul,abs_of_nonneg ht.1]
    simpa only [one_mul] using mul_le_mul ht.2 (hmag x j) (abs_nonneg _) zero_le_one
  have hcurv (x : M) : ‖fun i : Fin 3 => (t•F : TwoForm I (M := M)) x (g.frame.vec i x) (g.frame.vec (i+1) x)‖ ≤ B*r := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB hr₀)).mpr
    intro i
    fin_cases i
    · exact htmag x 2
    · exact htmag x 0
    · exact htmag x 1
  apply hcount R hR r u t J (t•P)
  · intro v hv
    have hvs := band_smooth g r u t hv
    let V₀ := l2Pair g v v
    have h₀ : 0 ≤ V₀ := integral_nonneg fun _ => fiberPair_nonneg _
    let D := fun x => principal (fun i => nabla g.frame (t•P) i v x)
    let H₀ := hessian g r u t v
    have hpc (x : M) : H₀ x = D x + hessianFrameTerm g.frame x (v x) := by
      simpa only [u,H₀,D,Pi.zero_apply,smul_zero,map_zero,zero_apply,add_zero] using
        hessian_principal_expansion g r u t hvs x
    have hz (x : M) : ‖D x-H₀ x‖ ≤ L*sqrt 1*‖v x‖ := by rw [hpc,sub_add_cancel_left,norm_neg,sqrt_one,mul_one]; exact hframe x _
    have hd (x : M) : fiberPair (D x) (D x) ≤ Z*(mass H₀ x + L^2*mass v x) := by
      simpa only [Z,mass,mul_one] using shifted_metric_bound L 1 (zero_le_one.trans hL) zero_le_one (D x) (H₀ x) (v x) (hz x)
    have hiH := (mass_continuous (band_continuous g (hessian_preserves_band g r u t hv))).integrable_of_hasCompactSupport
      (μ := g.vol) (.of_compactSpace _)
    have hiV := (mass_continuous hvs.continuous).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
    have hprincipal : (∫ x, fiberPair (D x) (D x) ∂g.vol) ≤ Z*(Λ^2+L^2)*V₀ := by
      have hh := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => fiberPair_nonneg (D x)))
        ((hiH.add (hiV.const_mul (L^2))).const_mul Z) (Filter.Eventually.of_forall hd)
      simp only [Pi.add_apply] at hh
      rw [integral_const_mul,integral_add hiH (hiV.const_mul _),integral_const_mul] at hh
      refine hh.trans ?_
      calc
        _ ≤ Z*(Λ^2*V₀+L^2*V₀) := mul_le_mul_of_nonneg_left (add_le_add_left (band_energy_bound g r u t hJ hv) _) hZ
        _ = _ := by ring
    have h₁ := hkin (t•P) (t•F) htF (B*r) (mul_nonneg hB hr₀) hcurv v hvs
    calc
      _ ≤ 2*(∫ x, fiberPair (D x) (D x) ∂g.vol) + C*(1+B*r)*V₀ := h₁
      _ ≤ 2*(Z*(Λ^2+L^2)*V₀) + C*(1+B*r)*V₀ := by linarith only [hprincipal]
      _ ≤ _ := by
        have h₂ : Λ^2+L^2 ≤ (1+L^2)*R := by nlinarith only [hΛR,mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hR)]
        have h₃ : 1+B*r ≤ (1+B)*R := by linarith only [hR,mul_le_mul_of_nonneg_left hrR hB]
        dsimp only [G]
        nlinarith only [mul_nonneg (mul_nonneg hZ h₀) (sub_nonneg.mpr h₂),
          mul_nonneg (mul_nonneg (zero_le_one.trans hC) h₀) (sub_nonneg.mpr h₃)]
  · intro n hn i j
    obtain ⟨χ,hχ,hres⟩ := hgauges (t•P) (t•F) htF (B*r) (mul_nonneg hB hr₀) htmag n i j
    refine ⟨χ,hχ,fun p hp => (hres p hp).trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg BoxGrid.scale_nonneg (Nat.cast_nonneg _)))⟩
    calc
      A*(B*r) = (A*B)*r := (mul_assoc ..).symm
      _ ≤ max 1 (A*B)*R := mul_le_mul (le_max_right ..) hrR hr₀ (zero_le_one.trans (le_max_left ..))

end
end Submission.Obl.Weinstein__boundedCurvatureGaussianCount.CurvatureBand
