-- Adapted from this LOT tree, o022/x0084 at b94b5d9, Submission/Obl/Weinstein__abelianDiracGradingAsymptotic/HeatColumns/ColumnInitial.lean.
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.CutoffColumn
import Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry.GaussianInitial

/-! # The delta initial value of a cutoff physical spin column -/

noncomputable section
namespace Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry

open Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Trace
open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock Submission.Lib.RadialGauge
open Submission.Obl.Weinstein__smallCurvaturePrimitive Submission.Obl.Weinstein__framedPrimitivePairing
open Set Metric Filter MeasureTheory NavierStokesR3.Comparison
open scoped ContDiff Topology Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

def columnProfile (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
    (P : OneForm I (M := M)) (κ : HeatSpace → ℝ) (p : BoxSpace) (v : Spinor)
    (ξ : M → Spinor) (z : HeatSpace) : ℝ :=
  let e := c.chart i
  let q := chartPlace f e p z
  let phase := inverseRadialPhase (lineIntegral (pullOne I e P) p) q
  κ z * normalDensity c f i p z * spinPair (phase • v) (ξ (e q))

variable (c : BoxCover I M) (f : Frame I M) (i : Fin c.size)
  (P : OneForm I (M := M)) (κ : ContDiffBump (0:HeatSpace)) {p : BoxSpace}

theorem columnProfile_continuous (hp : p ∈ box)
    (hs : MapsTo (chartPlace f (c.chart i) p) (tsupport ⇑κ) box)
    (v : Spinor) {ξ : M → Spinor} (hξ : Continuous ξ) :
    Continuous (columnProfile c f i P κ p v ξ) := by
  let e := c.chart i
  let q := chartPlace f e p
  have hq : Continuous q := continuous_const.add (centerFrameMap f e p).continuous
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ tsupport ⇑κ
  · have hbox := hs hz
    have hd := ((frame_boxDensity_continuousOn f (c.smooth i)).mono
      (show box ⊆ closedBall 0 2 from box_in_double)).continuousAt (box_open.mem_nhds hbox)
    have hdens : ContinuousAt (normalDensity c f i p) z :=
      (hd.comp hq.continuousAt).div_const _
    have hmap : ContinuousAt (fun y : HeatSpace ↦ (p,q y)) z := continuousAt_const.prodMk hq.continuousAt
    have hphase := (centered_phase_smoothAt (c.smooth i) P hp hbox).continuousAt.comp (f := fun y : HeatSpace ↦ (p,q y)) hmap
    change ContinuousAt (fun y ↦ inverseRadialPhase (lineIntegral (pullOne I e P) p) (q y)) z at hphase
    have hv : ContinuousAt (fun y ↦ inverseRadialPhase (lineIntegral (pullOne I e P) p)
        (q y) • v) z := hphase.smul continuousAt_const
    have hchart := ((c.smooth i (q z) (box_in_double hbox)).2.1.continuousAt.comp hq.continuousAt)
    exact ((κ.continuous.continuousAt.mul hdens).mul
      ((spinPair.continuous.continuousAt.comp hv).clm_apply (hξ.continuousAt.comp hchart)))
  · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    change κ y = 0 at hy
    simp [columnProfile,hy]

omit [FiniteDimensional ℝ E] in
theorem columnProfile_compact (v : Spinor) (ξ : M → Spinor) :
    HasCompactSupport (columnProfile c f i P κ p v ξ) :=
  κ.hasCompactSupport.mono (fun z hz ↦ by
    by_contra h
    have h0 : κ z = 0 := not_ne_iff.mp h
    exact hz (by simp [columnProfile,h0]))

omit [FiniteDimensional ℝ E] in
theorem columnProfile_zero (hp : p ∈ box) (v : Spinor) (ξ : M → Spinor) :
    columnProfile c f i P κ p v ξ 0 = realPair v (ξ (c.chart i p)) := by
  simp [columnProfile,chartPlace,normalDensity_one c f i hp,κ.one_of_mem_closedBall
    (mem_closedBall_self κ.rIn_pos.le), inverseRadialPhase,lineIntegral,spinPair_value]

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def testedColumn (i : Fin c.size) (P : OneForm I (M := M)) (F : TwoForm I (M := M))
    (κ : HeatSpace → ℝ) (p : BoxSpace) (v : Spinor) (ξ : M → Spinor) (t : ℝ) : ℝ :=
  ∫ x, realPair (cutoffKernel g.frame (c.chart i) P F κ t p x v) (ξ x) ∂g.vol

theorem testedColumn_integral (i : Fin c.size) (F : TwoForm I (M := M))
    (hp : p ∈ box) (hs : MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box)
    (v : Spinor) {ξ : M → Spinor} (hξ : Continuous ξ) {t : ℝ} (ht : 0 < t) :
    let A := columnProfile c g.frame i P κ p
    let w := spinCliffImag (g.frame.magnetic F (c.chart i p)) v
    testedColumn g i P F κ p v ξ t = (∫ z, heatKernel t z * A v ξ z) +
      t * ∫ z, heatKernel t z * A w ξ z := by
  let e := c.chart i
  let f := g.frame
  let K := cutoffKernel f e P F κ t p
  let h (x : M) := spinPair (K x v) (ξ x)
  let q := chartPlace f e p
  let A := columnProfile c f i P κ p
  let w := spinCliffImag (f.magnetic F (e p)) v
  have hK := (cutoffKernel_smooth f (c.smooth i) P F κ ht hp hs).continuous
  have hc : Continuous h := (spinPair.continuous.comp (hK.clm_apply continuous_const)).clm_apply hξ
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  have hi : Integrable h g.vol := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz (x) (hx : x ∉ e '' box) : h x = 0 := by
    change spinPair ((extendBox e _ x : SpinEnd) v) (ξ x) = _
    rw [extendBox,indicator_of_notMem hx]
    simp
  have heq := physical_normal_integral g i hp hi hz
  let L (z : HeatSpace) := heatKernel t z*A v ξ z + t*(heatKernel t z*A w ξ z)
  have hpoint (z : HeatSpace) (hbox : q z ∈ box) :
      normalDensity c f i p z • h (e (q z)) = L z := by
    have hKv : K (e (q z)) v = κ z • physicalColumn f e P F p v t z := by
      change (extendBox e (boxSpinKernel f e P F κ t p) (e (q z))) v = _
      rw [extendBox_eq (c.smooth i) _ hbox]
      exact boxSpinKernel_centered f (c.smooth i) P F κ t hp z v
    change normalDensity c f i p z • spinPair (K _ v) (ξ _) = _
    rw [hKv]
    simp only [physicalColumn,trialColumn,magneticAmplitude,add_apply,smul_apply,
      ContinuousLinearMap.id_apply,inverseRadialPhase,centered_lineIntegral, smul_add, map_add,
      map_smul,smul_eq_mul,L,A,columnProfile,w]
    rw [smul_comm (Complex.exp _) (heatKernel t z),smul_comm (Complex.exp _) (heatKernel t z),
      smul_comm (Complex.exp _) t]
    simp only [map_smul,smul_apply,smul_eq_mul]
    ring
  have hLout (z : HeatSpace) (hz : z ∉ normalPoint c f i p ⁻¹' box) : L z = 0 := by
    have hκ := image_eq_zero_of_notMem_tsupport (show z ∉ tsupport ⇑κ from fun h ↦ hz (hs h))
    simp [L,A,columnProfile,hκ]
  have hL : (∫ x, h x ∂g.vol) = ∫ z, L z := by
    rw [← heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hLout]
    apply setIntegral_congr_fun ((box_open.preimage (continuous_const.add (toBox c f i p).continuous)).measurableSet)
    exact hpoint
  have hI (s : Spinor) : Integrable (fun z ↦ heatKernel t z*A s ξ z) :=
    ((contDiff_heatKernel t).continuous.mul (columnProfile_continuous c f i P κ hp hs s hξ)).integrable_of_hasCompactSupport
      ((columnProfile_compact c f i P κ (p := p) s ξ).mul_left)
  change (∫ x, realPair (K x v) (ξ x) ∂g.vol) = _
  simp only [← spinPair_value]
  exact hL.trans ((integral_add (hI v) ((hI w).const_mul t)).trans (by rw [integral_const_mul]))

/-- A scalar Gaussian average is bounded by the uniform bound of its integrand. -/
private theorem gaussian_test_bound {t : ℝ} {h : HeatSpace → ℝ} {M : ℝ}
    (hh : Integrable (fun z ↦ heatKernel t z * h z)) (hbound : ∀ z, |h z| ≤ M) (ht : 0 < t) :
    |∫ z, heatKernel t z*h z| ≤ M := by
  let d z := heatKernel t z * h z
  have hn := norm_integral_le_integral_norm (μ := volume) d
  simp only [Real.norm_eq_abs] at hn
  have hg := (gaussian_integrable ht).mul_const M
  calc
    _ ≤ ∫ z, |d z| := hn
    _ ≤ ∫ z, heatKernel t z*M := integral_mono hh.abs hg fun z ↦ by
      dsimp [d]
      rw [abs_mul,abs_of_nonneg (heatKernel_nonneg ht.le z)]
      exact mul_le_mul_of_nonneg_left (hbound z) (heatKernel_nonneg ht.le z)
    _ = M := by rw [integral_mul_const,gaussian_integral ht,one_mul]

/-- Uniform domination of the tested initial condition over every chart and
center. The constant may depend on the fixed curvature and the test spinor. -/
theorem testedColumn_uniform_bound (F : TwoForm I (M := M)) {ξ : M → Spinor}
    (hξ : Continuous ξ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin c.size) (p : BoxSpace), p ∈ box →
      ∀ (P : OneForm I (M := M)) (κ : ContDiffBump (0:HeatSpace)),
      MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box →
      ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ v : Spinor, |testedColumn g i P F κ p v ξ t| ≤ C*‖v‖ := by
  let f := g.frame
  obtain ⟨S,hS⟩ := isCompact_univ.exists_bound_of_continuousOn hξ.continuousOn
  have hc : Continuous (fun x ↦ spinCliffImag (f.magnetic F x)) :=
    (cliffPotentialMap.continuous.comp (continuous_pi fun j ↦ (frame_magnetic_smooth f F j).continuous)).congr
      fun _ ↦ cliffPotentialMap_apply _
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  choose l u hl hb using fun i ↦ frame_boxDensity_bounds f (c.smooth i)
  obtain ⟨D,hD⟩ := Finite.bddAbove_range (fun i ↦ u i/l i)
  let A := 2 * max D 0 * max S 0
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A*(1+max B 0), by positivity,?_⟩
  intro i p hp P κ hs t ht ht₁ v
  let b := f.magnetic F (c.chart i p)
  let profile (w : Spinor) := columnProfile c f i P κ p w ξ
  have hprof (w : Spinor) (z : HeatSpace) : |profile w z| ≤ A*‖w‖ := by
    by_cases hz : z ∈ tsupport ⇑κ
    · let q := chartPlace f (c.chart i) p z
      let d := f.boxDensity (c.chart i)
      let phase := inverseRadialPhase (lineIntegral (pullOne I (c.chart i) P) p) q
      have hq : q ∈ box := hs hz
      have hd₁ := hb i p hp
      have hd₂ := hb i q hq
      have hpd : 0 < d p := (hl i).trans_le hd₁.1
      have hqd : 0 < d q := (hl i).trans_le hd₂.1
      have hds : d q / d p ≤ max D 0 :=
        (calc
          _ ≤ u i / l i := div_le_div₀ (hqd.le.trans hd₂.2) hd₂.2 (hl i) hd₁.1
          _ ≤ D := hD (mem_range_self i)).trans (le_max_left ..)
      have hpair := spinPair_bound (phase • w) (ξ (c.chart i q))
      rw [norm_smul,inverseRadialPhase_norm,one_mul] at hpair
      change |κ z * (d q / d p) * spinPair (phase • w) (ξ (c.chart i q))| ≤ _
      rw [abs_mul,abs_mul,abs_of_nonneg κ.nonneg,abs_of_nonneg (div_nonneg hqd.le hpd.le)]
      calc
        _ ≤ (1*(max D 0)) * (2*‖w‖*(max S 0)) := by
          gcongr
          · exact κ.le_one
          · exact hpair.trans (mul_le_mul_of_nonneg_left
              ((hS _ (mem_univ _)).trans (le_max_left ..)) (by positivity))
        _ = _ := by dsimp [A]; ring
    · simp only [profile,columnProfile,image_eq_zero_of_notMem_tsupport hz,zero_mul,abs_zero]
      positivity
  have htest (w : Spinor) : |∫ z, heatKernel t z*profile w z| ≤ A*‖w‖ := by
    have hi := ((contDiff_heatKernel t).continuous.mul
      (columnProfile_continuous c f i P κ hp hs w hξ)).integrable_of_hasCompactSupport
        ((columnProfile_compact c f i P κ (p := p) w ξ).mul_left) (μ := volume)
    exact gaussian_test_bound hi (hprof w) ht
  have hw : ‖spinCliffImag b v‖ ≤ max B 0*‖v‖ := ((spinCliffImag b).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hB _ (mem_univ _)).trans (le_max_left ..)) (norm_nonneg _))
  rw [testedColumn_integral P κ g i F hp hs v hξ ht]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos ht]
  calc
    _ ≤ A*‖v‖ + 1*(A*(max B 0*‖v‖)) := add_le_add (htest v)
      (mul_le_mul ht₁ ((htest _).trans (mul_le_mul_of_nonneg_left hw hA)) (abs_nonneg _) zero_le_one)
    _ = _ := by ring

/-- Testing a physical column against a continuous spinor converges to
evaluation at the center in the original spin frame. -/
theorem testedColumn_initial (i : Fin c.size) (F : TwoForm I (M := M)) (hp : p ∈ box)
    (hs : MapsTo (chartPlace g.frame (c.chart i) p) (tsupport ⇑κ) box)
    (v : Spinor) {ξ : M → Spinor} (hξ : Continuous ξ) :
    Tendsto (testedColumn g i P F κ p v ξ) (𝓝[>] 0) (𝓝 (realPair v (ξ (c.chart i p)))) := by
  let A := columnProfile c g.frame i P κ p
  let w := spinCliffImag (g.frame.magnetic F (c.chart i p)) v
  have h (s : Spinor) : Tendsto (fun t ↦ ∫ z, heatKernel t z*A s ξ z) (𝓝[>] 0)
      (𝓝 (realPair s (ξ (c.chart i p)))) := by
    have hc := columnProfile_continuous c g.frame i P κ hp hs s hξ
    obtain ⟨B,hB⟩ := (columnProfile_compact c g.frame i P κ s ξ).exists_bound_of_continuous hc
    rw [← columnProfile_zero c g.frame i P κ hp s ξ]
    apply gaussian_initial hc.aestronglyMeasurable hc.continuousAt
    exact hB
  have hlim := (h v).add (tendsto_id.mono_left nhdsWithin_le_nhds |>.mul (h w))
  simp only [zero_mul,add_zero] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (testedColumn_integral P κ g i F hp hs v hξ ht).symm

end Submission.Obl.Weinstein__abelianInsertedHeatCoefficient.Geometry
