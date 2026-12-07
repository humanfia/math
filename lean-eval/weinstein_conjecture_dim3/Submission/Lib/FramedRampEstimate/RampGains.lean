-- Adapted from: here:o019
import Submission.Lib.FramedFloerTransport
import Submission.Lib.FramedRampEstimate.CylinderJet
import Submission.Lib.FramedRampEstimate.CylinderMaximum

/-! Common filtration bounds for the smooth temporal-gauge ramps used by the
rational Floer spectral levels. -/

noncomputable section
namespace Submission.Lib.FramedRampEstimate

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.FramedFloerTransport
open Submission.Lib.SpinorFrame Submission.Lib.FramedExterior
open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology Interval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def formOfComponents (f : Frame I M) (b : M → Fin 3 → ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (fun x => b x j)) : OneForm I (M := M) :=
  ⟨fun x => ∑ j, b x j • f.covec j x, ContMDiff.sum_section fun j _ =>
    (hb j).smul_section (f.covec j).contMDiff⟩

private theorem components_of_form (f : Frame I M) (b : M → Fin 3 → ℝ) (hb) :
    f.components (formOfComponents f b hb) = b := by
  funext x j
  change (∑ k, b x k • f.covec k x) (f.vec j x) = b x j
  simp [sum_apply, smul_apply, f.dual, mul_ite]

omit [IsManifold I ∞ M] in
private theorem time_slice {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : ℝ × M → V} (hu : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞ u) (s : ℝ) (x : M) :
    HasDerivAt (fun z => u (z,x)) (deriv (fun z => u (z,x)) s) s :=
  (hu.comp (contMDiff_id.prodMk contMDiff_const) |>.contDiff.differentiable (by simp) s).hasDerivAt

private theorem smooth_component {X V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace K] [TopologicalSpace X] [ChartedSpace K X] {J : ModelWithCorners ℝ V K}
    {u : X → Fin 3 → ℝ} (hu : ContMDiff J 𝓘(ℝ, Fin 3 → ℝ) ∞ u) (j : Fin 3) :
    ContMDiff J 𝓘(ℝ) ∞ (fun x => u x j) :=
  (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff.contMDiff.comp hu

variable [FiniteDimensional ℝ E] [I.Boundaryless] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- A smooth solution expressed in time-dependent frame coefficients supplies
all the temporal and spatial jets in the cylinder estimate. -/
private theorem trajectory_of_components {h : OneForm I (M := M)} {dh : TwoForm I (M := M)}
    (hh : IsExteriorDerivative I h dh) (ρ : ℝ → ℝ) (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor)
    (hB : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, Spinor) ∞ Φ)
    (hconn : ∀ t x j, deriv (fun s => B (s,x) j) t = -g.frame.curl (fun y => B (t,y)) x j +
      moment j (Φ (t,x)) / 2 - ρ t * g.frame.components a x j + g.frame.curl (g.frame.components h) x j)
    (hspin : ∀ t x, deriv (fun s => Φ (s,x)) t = -g.frame.dirac (fun y => B (t,y)) (fun y => Φ (t,y)) x) :
    ∃ V : ContinuationTrajectory g dh ρ, (∀ t, (V.field t).spinor = fun y => Φ (t,y)) ∧
      ∀ t, g.frame.components (V.field t).potential = fun y => B (t,y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let b (t : ℝ) (y : M) := B (t,y)
  have hbs (t : ℝ) : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (b t) := hB.comp (contMDiff_const.prodMk contMDiff_id)
  let P (t : ℝ) := formOfComponents g.frame (b t) (smooth_component (hbs t))
  have hP (t : ℝ) : g.frame.components (P t) = b t := components_of_form ..
  let U (t : ℝ) : Configuration I M := ⟨P t, frameExteriorDerivative g.frame (P t), fun y => Φ (t,y)⟩
  have hcurv (t : ℝ) : IsExteriorDerivative I (U t).potential (U t).curvature :=
    isExteriorDerivative_frame g.frame (P t)
  let vel (z : ℝ × M) := deriv (fun s => Φ (s,z.2)) z.1
  have hv := smooth_time_derivative Φ hΦ
  refine ⟨⟨U, fun t x => vel (t,x), hΦ.continuous,
    fun _ => hΦ.comp (contMDiff_const.prodMk contMDiff_id), hcurv, time_slice hΦ, ?_, ?_, ?_⟩,
    fun _ => rfl, hP⟩
  · intro t x j
    exact hasDerivAt_frame_deriv_time g.frame j Φ vel hΦ (fun _ => hv.comp (contMDiff_const.prodMk contMDiff_id))
      (time_slice hΦ) t x
  · intro t x
    change vel (t,x) = -g.frame.dirac (g.frame.components (P t)) _ x
    rw [hP]; exact hspin t x
  · intro t x j
    change HasDerivAt (fun s => g.frame.components (P s) x j) _ t
    simp_rw [hP]
    apply (time_slice (smooth_component hB j) t x).congr_deriv
    rw [hconn, magneticResidual, magnetic_eq_curl g.frame (hcurv t), magnetic_eq_curl g.frame hh]
    change _ = -(g.frame.curl (g.frame.components (P t)) x j - _ + _ - _)
    rw [hP]
    dsimp only [U, b]
    ring

variable [CompactSpace M] [T2Space M] [BorelSpace M] [IsFiniteMeasure g.vol]

/-- A compact interval of parameters admits a common quadratic-linear upper
bound for every smooth ramp gain. Its coefficients are independent of the
trajectory and its individual spinor bound. -/
theorem ramp_gain_bound (h : OneForm I (M := M)) (L : ℝ) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p q v : ℝ}, |p| ≤ L → |q| ≤ L → v ∈ rampGains g h p q →
      v ≤ g.vol.real univ / 4 * |p-q|^2 + K * |p-q| := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let dh := frameExteriorDerivative g.frame h
  have hh : IsExteriorDerivative I h dh := isExteriorDerivative_frame g.frame h
  obtain ⟨C,hC,hbound⟩ := entire_trajectory_spinor_bound g h
  let K := g.vol.real univ * (2*L + C/2) + |pairing g a dh|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro p q v hp hq hv
  obtain ⟨ρ,B,Φ,hρ,_,_,hscale,hB,hΦ,hBnd,hconn,hspin,rfl⟩ := hv
  obtain ⟨V,hVs,hVb⟩ := trajectory_of_components g hh ρ B Φ hB hΦ hconn hspin
  have hr (t : ℝ) : |ρ t| ≤ L := by
    have h := (hscale t).1
    rw [uIcc] at h
    exact abs_le.mpr ⟨(le_min (abs_le.mp hp).1 (abs_le.mp hq).1).trans h.1,
      h.2.trans (max_le (abs_le.mp hp).2 (abs_le.mp hq).2)⟩
  have hlen := hbound hh V L hr (by simpa only [hVs] using hBnd.imp fun K h t x => h (t,x))
  let dt (z : ℝ × M) (j : Fin 3) := deriv (fun s => B (s,z.2) j) z.1
  let magnetic (z : ℝ × M) := g.frame.curl (fun y => B (z.1,y)) z.2
  let G (t : ℝ) (x : M) := -(∑ j, dt (t,x) j ^ 2) +
    deriv ρ t / 2 * ∑ j, g.frame.components a x j * magnetic (t,x) j
  let A (t : ℝ) := ∫ x, G t x ∂g.vol
  have hdt (j : Fin 3) : Continuous (fun z => dt z j) :=
    (smooth_time_derivative _ (smooth_component hB j)).continuous
  have hmom (j : Fin 3) : Continuous (moment j) := by
    unfold moment realPair
    simp_rw [← cliffL_apply]
    fun_prop
  have hm (j : Fin 3) : Continuous (fun z => magnetic z j) := by
    have h₁ := (hdt j).neg.add (((hmom j).comp hΦ.continuous).div_const 2)
    have h₂ := (hρ.continuous.comp continuous_fst).mul ((component_continuous g a j).comp continuous_snd)
    apply ((h₁.sub h₂).add ((magnetic_continuous g dh j).comp continuous_snd)).congr
    intro z
    change -dt z j + moment j (Φ z) / 2 - ρ z.1 * g.frame.components a z.2 j + g.frame.magnetic dh z.2 j = _
    rw [magnetic_eq_curl g.frame hh]
    dsimp only [dt, magnetic]
    rw [hconn]
    ring
  have hR : Continuous (fun z : ℝ × M => ∑ j, dt z j ^ 2) :=
    continuous_finsetSum _ fun j _ => (hdt j).pow 2
  have hc : Continuous (fun z : ℝ × M => ∑ j, g.frame.components a z.2 j * magnetic z j) :=
    continuous_finsetSum _ fun j _ => ((component_continuous g a j).comp continuous_snd).mul (hm j)
  have hG : Continuous (Function.uncurry G) := hR.neg.add
    (((hρ.continuous_deriv (by simp)).comp continuous_fst).div_const 2 |>.mul hc)
  have hA : Continuous A := by
    simpa only [A, Measure.restrict_univ] using
      (continuous_parametric_integral_of_continuous (μ := g.vol) (f := G) hG isCompact_univ)
  let D := |p-q|
  let W := g.vol.real univ / 4 * D ^ 2 + K * D
  have hpoint (t : ℝ) : A t ≤ W := by
    have hmag (x : M) (j : Fin 3) : g.frame.magnetic (V.field t).curvature x j = magnetic (t,x) j := by
      rw [magnetic_eq_curl g.frame (V.curvature t), hVb]
    have hd (x : M) (j : Fin 3) : dt (t,x) j =
        -magneticResidual g dh (ρ t) (V.field t) (V.field t).spinor x j := by
      dsimp only [dt]
      rw [hconn, magneticResidual, hmag, hVs, magnetic_eq_curl g.frame hh]
      dsimp only [magnetic]
      ring
    have hint {f : ℝ × M → ℝ} (hg : Continuous f) :
        Integrable (fun x : M => f (t,x)) g.vol :=
      (hg.comp (show Continuous (fun x : M => (t,x)) from continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have he : A t = -(∫ x, ∑ j, magneticResidual g dh (ρ t) (V.field t) (V.field t).spinor x j^2 ∂g.vol) -
        deriv ρ t / 2 * energy g 0 (V.field t) := by
      change (∫ x, -(∑ j, dt (t,x) j^2) + deriv ρ t/2 * _ ∂g.vol) = _
      rw [integral_add (f := fun x => -(∑ j, dt (t,x) j^2)) (g := fun x => deriv ρ t/2 *
        (∑ j, g.frame.components a x j * magnetic (t,x) j)) (hint hR).neg ((hint hc).const_mul _),
        integral_neg, integral_const_mul]
      simp_rw [hd, neg_sq]
      delta energy pairing
      simp only [hmag, zero_sub]
      ring
    rw [he]
    have hrate := continuation_rate_le g dh (ρ t) (deriv ρ t) (V.field t) (V.field t).spinor
      (V.smooth t).continuous (hlen t)
    have hd₂ : (deriv ρ t)^2 ≤ (2*D)^2 := by
      rw [← sq_abs (deriv ρ t)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hscale t).2 2
    have habs : |deriv ρ t| ≤ 2 * D := (hscale t).2
    have hdhalf : |deriv ρ t|/2 ≤ D := by linarith
    have hv : (deriv ρ t)/2 * pairing g a dh ≤ D * |pairing g a dh| := calc
      _ ≤ |(deriv ρ t)/2 * pairing g a dh| := le_abs_self _
      _ ≤ _ := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact mul_le_mul_of_nonneg_right hdhalf (abs_nonneg _)
    have hw : |deriv ρ t|/2 * ((2*L+C)/2+|ρ t|) ≤ D * (2*L+C/2) := by
      apply mul_le_mul hdhalf (by linarith [hr t]) (by positivity) (abs_nonneg _)
    have hvol : 0 ≤ g.vol.real univ := by positivity
    dsimp only [K,W]
    apply hrate.trans
    nlinarith only [mul_le_mul_of_nonneg_left hd₂ hvol, mul_le_mul_of_nonneg_left hw hvol, hv]
  change (∫ t in (0:ℝ)..1, A t) ≤ W
  calc
    _ ≤ ∫ _ in (0:ℝ)..1, W := intervalIntegral.integral_mono_on (by norm_num)
      (hA.intervalIntegrable 0 1) intervalIntegrable_const (fun t _ => hpoint t)
    _ = W := by simp

/-- Near each parameter, every ramp between two nearby endpoints has
arbitrarily small upper gain, uniformly over all the trajectories. -/
theorem ramp_gains_near (h : OneForm I (M := M)) (r η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : ℝ, |p-r| < δ → |q-r| < δ →
      ∀ v ∈ rampGains g h p q, v < η := by
  obtain ⟨K,_,hk⟩ := ramp_gain_bound g h (|r|+1) (by positivity)
  let W (z : ℝ × ℝ) := g.vol.real univ / 4 * |z.1-z.2|^2 + K * |z.1-z.2|
  have hc : Continuous W := by dsimp only [W]; fun_prop
  have hn : ∀ᶠ z in 𝓝 (r,r), W z < η :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa [W] using hη)
  obtain ⟨δ,hδ,hw⟩ := Metric.eventually_nhds_iff.mp hn
  refine ⟨min 1 δ, lt_min (by norm_num) hδ, ?_⟩
  intro p q hp hq v hv
  have hb (z : ℝ) (hz : |z-r| < min 1 δ) : |z| ≤ |r|+1 := by
    linarith only [abs_sub_abs_le_abs_sub z r, hz.trans_le (min_le_left ..)]
  apply (hk (hb p hp) (hb q hq) hv).trans_lt
  apply hw (y := (p,q))
  simpa [Prod.dist_eq,Real.dist_eq] using max_lt (hp.trans_le (min_le_right ..)) (hq.trans_le (min_le_right ..))

end Submission.Lib.FramedRampEstimate
