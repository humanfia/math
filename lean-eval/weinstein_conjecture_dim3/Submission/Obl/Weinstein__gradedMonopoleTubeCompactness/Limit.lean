import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.Reducible
import Submission.Obl.Weinstein__gradedMonopoleTubeCompactness.TubeCover
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # Exclusion of reducible limits of convergent graded solutions -/

noncomputable section
namespace Submission.Obl.Weinstein__gradedMonopoleTubeCompactness

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleVortices Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorFrame
open Submission.Obl.Weinstein__framedPrimitivePairing (continuous_frame_component
  continuous_frame_magnetic framed_volume_finite spinor_length_identities framePair_continuous)
open Submission.Obl.Weinstein__hessianSpectralWindows (frameExterior frameExterior_derivative
  frame_magnetic_of_exterior)
open Set Filter MeasureTheory Metric
open scoped Manifold ContDiff Topology

private def momentBilinear (j : Fin 3) : Spinor →L[ℝ] Spinor →L[ℝ] ℝ :=
  spinPair.comp (((-Complex.I) • cliffL j).restrictScalars ℝ)

private theorem moment_eq (j : Fin 3) :
    moment j = fun z => momentBilinear j z z := by
  funext z
  unfold moment
  rw [← spinPair_value]
  congr 1
  exact congrArg (fun v => spinPair ((-Complex.I) • v)) (cliffL_apply j z).symm

private theorem smooth_moment (j : Fin 3) : ContDiff ℝ ∞ (moment j) := by
  rw [moment_eq]
  exact (momentBilinear j).contDiff.clm_apply contDiff_id

private theorem fderiv_moment_zero (j : Fin 3) : fderiv ℝ (moment j) 0 = 0 := by
  rw [moment_eq]
  change fderiv ℝ (fun z => momentBilinear j z (id z)) 0 = _
  rw [fderiv_clm_apply (momentBilinear j).differentiableAt differentiableAt_id]
  simp

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

private abbrev Fields (M : Type*) [TopologicalSpace M] := C(M,(Fin 3 → ℝ) × Spinor)

omit [T2Space M] in
/-- On solutions the magnetic field is a polynomial in the spinor and the coupling.
Consequently the charge is continuous under uniform convergence of just the two
coefficients measured by the tubes. -/
theorem charge_tendsto {s : ℕ → ℝ} {r : ℝ} {h : OneForm I (M := M)}
    {u : Configuration I M} (hu : Solves g h r u) (w : ℕ → Configuration I M)
    (hw : ∀ n, Solves g h (s n) (w n)) (hs : Tendsto s atTop (𝓝 r))
    (hc : Tendsto (fun n => fieldMap g (w n) (hw n).1.continuous) atTop
      (𝓝 (fieldMap g u hu.1.continuous))) :
    Tendsto (fun n => charge g h (w n)) atTop (𝓝 (charge g h u)) := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let b (x : M) := g.frame.components h x
  let d (x : M) := g.frame.curl (g.frame.components h) x
  let D (z : ℝ × Fields M) (x : M) := ∑ j,
    ((z.2 x).1 j - 2 * b x j) *
      (z.1 * (moment j (z.2 x).2 - g.frame.components a x j) + d x j)
  have hd (j : Fin 3) : Continuous (fun x => d x j) := by
    simpa only [d, ← frame_magnetic_of_exterior _ (frameExterior_derivative g.frame h)] using
      continuous_frame_magnetic g (frameExterior g.frame h) j
  have hD : Continuous D.uncurry := by
    apply continuous_finsetSum
    intro j _
    have he : Continuous (fun z : (ℝ × Fields M) × M => z.1.2 z.2) :=
      continuous_fst.snd.eval continuous_snd
    have h₁ := (continuous_frame_component g h j).comp (continuous_snd (X := ℝ × Fields M))
    have h₂ := (continuous_frame_component g a j).comp (continuous_snd (X := ℝ × Fields M))
    have h₃ := (hd j).comp (continuous_snd (X := ℝ × Fields M))
    exact (((continuous_apply j).comp he.fst).sub (continuous_const.mul h₁)).mul
      ((continuous_fst.fst.mul (((smooth_moment j).continuous.comp he.snd).sub h₂)).add h₃)
  have hInt : Continuous (fun z => ∫ x, D z x ∂g.vol) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := g.vol) isCompact_univ
      hD.continuousOn (by simp))
  have hval {s : ℝ} {v : Configuration I M} (hv : Solves g h s v) :
      (∫ x, D (s,fieldMap g v hv.1.continuous) x ∂g.vol) = charge g h v := by
    have hI (P : OneForm I (M := M)) : Integrable (fun x => ∑ j, g.frame.components P x j *
        g.frame.magnetic v.curvature x j) g.vol := (framePair_continuous g.frame P v.curvature)
      |>.integrable_of_hasCompactSupport (μ := g.vol) (HasCompactSupport.of_compactSpace _)
    rw [charge, pairing, pairing, ← integral_const_mul, ← integral_sub (hI _) ((hI _).const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    change (∑ j, (g.frame.components v.potential x j - 2 * b x j) *
      (s * (moment j (v.spinor x) - g.frame.components a x j) + d x j)) = _
    simp only [d, ← hv.2.2.2, b, sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [← hval hu]
  exact (hInt.continuousAt.tendsto.comp (hs.prodMk_nhds hc)).congr (fun n => hval (hw n))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [BorelSpace M] in
/-- Uniform convergence of the spinor to zero suffices for the unit-constant
pointwise test at couplings near a fixed positive parameter. -/
theorem pointwise_near_zero {s : ℕ → ℝ} {r : ℝ} (hr : 1 < r) (hs : Tendsto s atTop (𝓝 r))
    (w : ℕ → Configuration I M) (hz : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x, ‖(w n).spinor x‖ < ε) :
    ∀ᶠ n in atTop, Pointwise g 1 (s n) (w n) := by
  let ε := 1/(2*(r+1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : ε ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) (by linarith : 2 ≤ 2*(r+1)))
  have hid : 2*ε = 1/(r+1) := by dsimp [ε]; field_simp
  filter_upwards [hz ε hε, hs.eventually_const_lt hr, hs.eventually_lt_const
    (lt_add_one r)] with n hn hl hh
  intro x
  have hlen := (spinor_length_identities g (w n) x).1
  have hp := spinPair_bound ((w n).spinor x) ((w n).spinor x)
  rw [spinPair_value] at hp
  have hab : alpha g (w n) x ^ 2 + beta g (w n) x ^ 2 ≤ 2*ε^2 := calc
    _ ≤ |realPair ((w n).spinor x) ((w n).spinor x)| := hlen.trans_le (le_abs_self _)
    _ ≤ 2*ε^2 := hp.trans (by nlinarith [sq_le_sq₀ (norm_nonneg _) hε.le |>.mpr (hn x).le])
  have hε2 : 2*ε^2 ≤ (1/(r+1))^2 := by rw [← hid]; nlinarith [sq_nonneg ε]
  have hrn : 0 < s n := zero_lt_one.trans hl
  constructor
  · have hα : alpha g (w n) x ≤ 1 := by
      nlinarith [sq_nonneg (beta g (w n) x), mul_nonneg (sub_nonneg.mpr hsmall) hε.le]
    exact hα.trans (le_add_of_nonneg_right (by positivity))
  · have hle := one_div_le_one_div_of_le hrn hh.le
    have hb : beta g (w n) x ^ 2 ≤ 1/(s n)^2 := calc
      _ ≤ 2*ε^2 := by linarith [sq_nonneg (alpha g (w n) x)]
      _ ≤ (1/(r+1))^2 := hε2
      _ ≤ (1/(s n))^2 := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
      _ = _ := by ring
    exact hb.trans (le_add_of_nonneg_left (by positivity))

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Bounded first chart derivatives of the spinor and uniform decay of its length
force the first chart derivatives of every quadratic moment to tend to zero. -/
theorem moment_test_near_zero {s : ℕ → ℝ} {r : ℝ} (hr : 1 < r) (hs : Tendsto s atTop (𝓝 r))
    (w : ℕ → Configuration I M) (hw : ∀ n, ContMDiff I 𝓘(ℝ,Spinor) ∞ (w n).spinor)
    (hz : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ x, ‖(w n).spinor x‖ < ε)
    (C : ℝ) (hC : ∀ᶠ n in atTop, ∀ i x, x ∈ box →
      ‖fderiv ℝ ((w n).spinor ∘ c.chart i) x‖ ≤ C) :
    ∀ᶠ n in atTop, ∀ (i : Fin c.size) (j : Fin 3) x, x ∈ box → ∀ v : BoxSpace,
      |fderiv ℝ (fun y => moment j ((w n).spinor (c.chart i y))) x v| ≤ Real.sqrt (s n)*‖v‖ := by
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left ..)
  have hder (j : Fin 3) : ∀ᶠ z in 𝓝 (0:Spinor), ‖fderiv ℝ (moment j) z‖ < D⁻¹ := by
    have hf := ((smooth_moment j).continuous_fderiv (by simp)).norm.continuousAt (x := (0:Spinor))
    apply hf.eventually_lt_const
    simp [fderiv_moment_zero, hD]
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (eventually_all.mpr hder)
  filter_upwards [hz ε hε, hC, hs.eventually_const_lt hr] with n hn hB hsn i j x hx v
  have hc := (c.smooth i x (Submission.Obl.Weinstein__smallCurvaturePrimitive.box_in_double hx)).2.1
  have hf := ((hw n _).comp x hc).contDiffAt.differentiableAt (by simp)
  have he' := he (show (w n).spinor (c.chart i x) ∈ ball 0 ε by simpa using hn _) j
  change ‖fderiv ℝ (moment j ∘ ((w n).spinor ∘ c.chart i)) x v‖ ≤ _
  rw [fderiv_comp x ((smooth_moment j).differentiable (by simp) _) hf]
  apply ((fderiv ℝ (moment j) _).le_opNorm _).trans
  apply (mul_le_mul he'.le ((fderiv ℝ _ x).le_opNorm _) (norm_nonneg _) (inv_pos.mpr hD).le).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  calc
    _ ≤ D⁻¹ * D := mul_le_mul_of_nonneg_left ((hB i x hx).trans (le_max_right ..)) (by positivity)
    _ = 1 := inv_mul_cancel₀ hD.ne'
    _ ≤ Real.sqrt (s n) := Real.one_le_sqrt.mpr hsn.le


/-- The subquadratic charge hypothesis used for the compactness theorem. -/
abbrev ChargeBound (h : OneForm I (M := M)) (d : ℤ) (T K p : ℝ) :=
  ∀ (s : ℝ) (w : Configuration I M), T ≤ s → 1 ≤ s → Solves g h s w →
    Pointwise g 1 s w → HasGrading g s w d →
    (∀ (i : Fin c.size) (j : Fin 3) x, x ∈ box → ∀ v : BoxSpace,
      |fderiv ℝ (fun y => moment j (w.spinor (c.chart i y))) x v| ≤ Real.sqrt s * ‖v‖) →
    |charge g h w| ≤ K * s ^ p

omit [T2Space M] in
/-- A graded limit is irreducible wherever the reducible charge exceeds the
subquadratic bound. The proof never requires continuity of the grading at the limit. -/
theorem irreducible_limit (h : OneForm I (M := M)) {d : ℤ} {T K p r : ℝ}
    (hr : 1 < r) (hT : T < r) (hbound : ChargeBound g h d T K p)
    (hex : ∀ u, Solves g h r u → u.spinor = 0 → K * r ^ p < |charge g h u|)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 r)) (w : ℕ → Configuration I M)
    (hw : ∀ n, Solves g h (s n) (w n)) (hd : ∀ n, HasGrading g (s n) (w n) d)
    {u : Configuration I M} (hu : Solves g h r u)
    (hc : Tendsto (fun n => fieldMap g (w n) (hw n).1.continuous) atTop
      (𝓝 (fieldMap g u hu.1.continuous)))
    (hC : ∃ C : ℝ, ∀ᶠ n in atTop, ∀ i x, x ∈ box →
      ‖fderiv ℝ ((w n).spinor ∘ c.chart i) x‖ ≤ C) : IrreducibleAt g h r u := by
  refine ⟨hu,fun hzero => ?_⟩
  have hz (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ x, ‖(w n).spinor x‖ < ε := by
    filter_upwards [hc.eventually (ball_mem_nhds _ hε)] with n hn x
    have ht := (inTube_iff g _ _ hε).mpr hn x
    simpa [hzero] using ht.2
  obtain ⟨C,hC⟩ := hC
  have hb : ∀ᶠ n in atTop, |charge g h (w n)| ≤ K * s n ^ p := by
    filter_upwards [hs.eventually_const_lt hr, hs.eventually_const_lt hT,
      pointwise_near_zero g hr hs w hz,
      moment_test_near_zero (c := c) hr hs w (fun n => (hw n).1) hz C hC] with n hn hnT hP hM
    exact hbound (s n) (w n) hnT.le hn.le (hw n) hP (hd n) hM
  have hq := (charge_tendsto g hu w hw hs hc).abs
  have hpos : 0 < r := zero_lt_one.trans hr
  have hpow := ((Real.continuousAt_rpow_const r p (Or.inl hpos.ne')).tendsto.comp hs).const_mul K
  exact (hex u hu hzero).not_ge (le_of_tendsto_of_tendsto hq hpow hb)

end Submission.Obl.Weinstein__gradedMonopoleTubeCompactness
