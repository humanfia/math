-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/DiracCounting.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.BandCounting

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.DiracCounting

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.MonopoleVortices Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open HessianGradient SpectralBands BandSampling BandCounting MeasureTheory Set
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c)

omit [FiniteDimensional ℝ E] in
theorem hessian_spinor_difference (r : ℝ) (u w : Configuration I M) (t : ℝ)
    (hP : w.potential = u.potential) {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    hessian g r u t v x - hessian g r w t v x =
      spinorMassForm (t • Real.sqrt (2*r) • (u.spinor x-w.spinor x)) (v x) := by
  simp only [hessian_principal_expansion g r u t hv,hessian_principal_expansion g r w t hv,hP,
    smul_sub,map_sub,sub_apply]
  abel

omit [FiniteDimensional ℝ E] in
private theorem mass_difference_bound {r t S : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {u w : Configuration I M} (hP : w.potential = u.potential) (hs : ∀ x, ‖u.spinor x-w.spinor x‖ ≤ S)
    {v : M → Variation} (hv : ContMDiff I 𝓘(ℝ,Variation) ∞ v) (x : M) :
    ‖hessian g r u t v x - hessian g r w t v x‖ ≤ (2*‖spinorMassForm‖*S)*Real.sqrt r*‖v x‖ := by
  rw [hessian_spinor_difference g r u w t hP hv x]
  let s := t • Real.sqrt (2*r) • (u.spinor x-w.spinor x)
  have hS := (norm_nonneg _).trans (hs x)
  have hroot : Real.sqrt (2*r) ≤ 2 * Real.sqrt r := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩) (Real.sqrt_nonneg _)
  have hsn : ‖s‖ ≤ 2*Real.sqrt r*S := by
    simp only [s,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa only [one_mul] using mul_le_mul ht.2 (mul_le_mul hroot (hs x) (norm_nonneg _) (by positivity)) (by positivity) zero_le_one
  calc
    _ ≤ ‖spinorMassForm s‖*‖v x‖ := (spinorMassForm s).le_opNorm _
    _ ≤ (‖spinorMassForm‖*(2*Real.sqrt r*S))*‖v x‖ :=
      mul_le_mul_of_nonneg_right ((spinorMassForm.le_opNorm _).trans (mul_le_mul_of_nonneg_left hsn (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

variable [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless] [BackgroundData g]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem quadratic_integral {z q v : M → Variation} (hz : Continuous z) (hv : Continuous v)
    (Z B : ℝ) (h : ∀ x, mass q x ≤ Z*(mass z x+B*mass v x)) :
    l2Pair g q q ≤ Z*(l2Pair g z z+B*l2Pair g v v) := by
  let _ := BackgroundData.finite (g := g)
  have hi₁ := (mass_continuous hz).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  have hi₂ := (mass_continuous hv).integrable_of_hasCompactSupport (μ := g.vol) (.of_compactSpace _)
  calc
    l2Pair g q q ≤ ∫ x, Z*(mass z x+B*mass v x) ∂g.vol :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => fiberPair_nonneg (q x)))
        ((hi₁.add (hi₂.const_mul B)).const_mul Z) (Filter.Eventually.of_forall h)
    _ = _ := by rw [integral_const_mul,integral_add hi₁ (hi₂.const_mul _),integral_const_mul]; rfl

/-- The Weyl upper bound for arbitrary spectral windows and bounded spinor perturbations.
It includes the zero-spinor, purely abelian Dirac path for a monopole potential. -/
theorem band_dimension (h : OneForm I (M := M)) (L S : ℝ) (hL : 1 ≤ L) (hS : 0 ≤ S) :
    ∃ C ≥ (1:ℝ), ∀ r (u : Configuration I M) t, 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ (w : Configuration I M), w.potential = u.potential →
      (∀ x, ‖u.spinor x-w.spinor x‖ ≤ S) → ∀ (Λ : ℝ) (J : Set ℝ), (∀ e ∈ J, |e| ≤ Λ) →
      FiniteDimensional ℝ (band g r w t J) ∧
        (Module.finrank ℝ (band g r w t J) : ℝ) ≤ C*(r+Λ^2)*Real.sqrt (r+Λ^2) := by
  let _ := BackgroundData.finite (g := g)
  obtain ⟨T,hT,hen⟩ := hessian_energy_estimate g h L hL
  obtain ⟨A,hA,hgauges⟩ := ChartGaugeGradient.cell_gauges g h L hL
  let U := 2*‖spinorMassForm‖*S
  let Z := 2*‖fiberPair‖
  let G := T*(Z*(1+U^2)+1)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hG : 1 ≤ G := by
    dsimp only [G]
    nlinarith only [hT,mul_nonneg (zero_le_one.trans hT) (mul_nonneg hZ (add_nonneg zero_le_one (sq_nonneg U)))]
  obtain ⟨C,hC,hcount⟩ := dimension_of_estimates g G A hG hA
  refine ⟨C,hC,?_⟩
  intro r u t hr ht hu hp w hwP hs Λ J hJ
  let R := r+Λ^2
  have hr₀ := zero_le_one.trans hr
  have hrR : r ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have hΛR : Λ^2 ≤ R := le_add_of_nonneg_left hr₀
  apply hcount R (hr.trans hrR) r w t J (t•u.potential)
  · intro v hv
    have hvs := band_smooth g r w t hv
    let V := l2Pair g v v
    let hv₀ : 0 ≤ V := integral_nonneg fun x => fiberPair_nonneg _
    let z := hessian g r w t v
    have hzc : Continuous z := band_continuous g (hessian_preserves_band g r w t hv)
    have hi : l2Pair g (hessian g r u t v) (hessian g r u t v) ≤ Z*(l2Pair g z z + U^2*r*V) :=
      quadratic_integral g hzc hvs.continuous Z (U^2*r) fun x =>
        shifted_metric_bound U r hU hr₀ (hessian g r u t v x) (z x) (v x)
          (mass_difference_bound g ht hwP hs hvs x)
    have hb := band_energy_bound g r w t hJ hv
    have he : l2Pair g (hessian g r u t v) (hessian g r u t v) ≤ Z*((1+U^2)*R)*V := by
      calc
        _ ≤ _ := hi
        _ ≤ Z*(R*V+U^2*R*V) := by
          apply mul_le_mul_of_nonneg_left _ hZ
          exact add_le_add (hb.trans (mul_le_mul_of_nonneg_right hΛR hv₀))
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrR (sq_nonneg _)) hv₀)
        _ = _ := by ring
    calc
      _ ≤ _ := hen r u t hr ht hu hp v hvs
      _ ≤ T*(Z*((1+U^2)*R)*V+R*V) := mul_le_mul_of_nonneg_left (add_le_add he (mul_le_mul_of_nonneg_right hrR hv₀)) (zero_le_one.trans hT)
      _ = _ := by dsimp only [G]; ring
  · intro n hn i j
    obtain ⟨χ,hχ,hres⟩ := hgauges r u t hr ht hu hp n i j
    exact ⟨χ,hχ,fun p hp => (hres p hp).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrR (zero_le_one.trans hA)) (div_nonneg BoxGrid.scale_nonneg (Nat.cast_nonneg n)))⟩

/-- Removing the spinor keeps the same connection in the Dirac block. -/
def abelian (u : Configuration I M) : Configuration I M := {u with spinor := 0}

theorem abelian_band_dimension (h : OneForm I (M := M)) (L : ℝ) (hL : 1 ≤ L) :
    ∃ C ≥ (1:ℝ), ∀ r (u : Configuration I M) t, 1 ≤ r → t ∈ Icc (0:ℝ) 1 →
      Solves g h r u → Pointwise g L r u → ∀ (Λ : ℝ) (J : Set ℝ), (∀ e ∈ J, |e| ≤ Λ) →
      FiniteDimensional ℝ (band g r (abelian u) t J) ∧
        (Module.finrank ℝ (band g r (abelian u) t J) : ℝ) ≤ C*(r+Λ^2)*Real.sqrt (r+Λ^2) := by
  obtain ⟨C,hC,hcount⟩ := band_dimension g h L (2+2*L) hL (by linarith)
  exact ⟨C,hC,fun r u t hr ht hu hp => hcount r u t hr ht hu hp (abelian u) rfl
    (fun x => by simpa only [abelian,Pi.zero_apply,sub_zero] using pointwise_spinor_norm g hL hr hp x)⟩

end
end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.DiracCounting
