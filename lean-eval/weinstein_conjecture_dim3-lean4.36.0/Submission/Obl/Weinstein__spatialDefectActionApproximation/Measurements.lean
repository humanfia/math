import Submission.Lib.FiniteMorseApproximation.Measurements
import Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow.SpatialGauge
import Submission.Obl.Weinstein__stationaryWindowActionConcentration.Representatives

/-! # The magnetic and Dirac measurements in Coulomb gauge -/

noncomputable section

namespace Submission.Obl.Weinstein__spatialDefectActionApproximation

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FiniteMorseApproximation Submission.Lib.MonopoleCurve
open Submission.Lib.MonopoleActionArcs
open Submission.Obl.Weinstein__hessianSpectralWindows
open Submission.Obl.Weinstein__stationaryWindowActionConcentration
open Submission.Obl.Weinstein__boundedCoulombGauge.CoulombGauge
open Submission.Obl.Weinstein__perturbedRampUpperLimit.ReferenceFlow
open MeasureTheory Set
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (h : OneForm I (M := M))

def diracRow (u : Configuration I M) := g.frame.dirac (g.frame.components u.potential) u.spinor

def magneticRow (r : ℝ) (u : Configuration I M) (x : M) (j : Fin 3) : ℝ :=
  g.frame.magnetic u.curvature x j - r * (moment j (u.spinor x) - g.frame.components a x j) -
    g.frame.curl (g.frame.components h) x j

def defectDensity (r : ℝ) (u : Configuration I M) (x : M) : ℝ :=
  ‖diracRow g u x‖^2 + ∑ j, magneticRow g h r u x j ^ 2

structure Measured (r K ε : ℝ) (u : Configuration I M) : Prop where
  smooth : ContMDiff I 𝓘(ℝ, Spinor) ∞ u.spinor
  exterior : IsExteriorDerivative I u.potential u.curvature
  spin : ∀ x, realPair (u.spinor x) (u.spinor x) ≤ K
  defect : (∫ x, defectDensity g h r u x ∂g.vol) ≤ ε

def relativeConnection (u : Configuration I M) (x : M) : Fin 3 → ℝ :=
  g.frame.components u.potential x - g.frame.components h x

omit [FiniteDimensional ℝ E] in
theorem relative_smooth (u : Configuration I M) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (relativeConnection g h u) :=
  contMDiff_pi_module_iff.mpr fun j =>
    (Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)).sub
      (Submission.Lib.ReebFlow.contMDiff_oneForm_apply h (g.frame.vec j))

theorem curl_relative {u : Configuration I M} (hu : IsExteriorDerivative I u.potential u.curvature)
    (x : M) (j : Fin 3) : g.frame.curl (relativeConnection g h u) x j =
      g.frame.magnetic u.curvature x j - g.frame.curl (g.frame.components h) x j := by
  have eq : relativeConnection g h u = g.frame.components (u.potential + (-1:ℝ) • h) := by
    funext y k
    change u.potential y _ - h y _ = u.potential y _ + (-1:ℝ) * h y _
    ring
  rw [eq, curl_add_smul, ← frame_magnetic_curl g.frame hu]
  ring

theorem Measured.continuous_density {r K ε : ℝ} {u : Configuration I M}
    (hu : Measured g h r K ε u) : Continuous (defectDensity g h r u) := by
  have cD := (ContactSpinConnection.dirac_smooth g.frame
    (fun j => Submission.Lib.ReebFlow.contMDiff_oneForm_apply u.potential (g.frame.vec j)) hu.smooth).continuous
  apply (cD.norm.pow 2).add
  apply continuous_finsetSum
  intro j _
  apply Continuous.pow
  have cM : Continuous (fun x => moment j (u.spinor x)) := by
    have cs := hu.smooth.continuous
    have cc := ((Submission.Lib.SpinorFrame.cliffL j).continuous.comp cs).const_smul (-Complex.I)
    change Continuous (fun x => realPair ((-Complex.I) • cliff j (u.spinor x)) (u.spinor x))
    simp_rw [← Submission.Lib.SpinorFrame.cliffL_apply, realPair]
    exact Complex.continuous_re.comp ((cc.fst.star.mul cs.fst).add (cc.snd.star.mul cs.snd))
  unfold magneticRow
  simp_rw [frame_magnetic_curl g.frame hu.exterior]
  exact ((ChartAxes.smooth_curl g.frame u.potential j).continuous.sub
    (continuous_const.mul (cM.sub
      (Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)).continuous))).sub
    (ChartAxes.smooth_curl g.frame h j).continuous

theorem Measured.gauge {r K ε : ℝ} {u : Configuration I M} (hu : Measured g h r K ε u)
    [I.Boundaryless] {q : M → ℂ} (hq : ContMDiff I 𝓘(ℝ, ℂ) ∞ q)
    (hq1 : ∀ x, q x * star (q x) = 1) : Measured g h r K ε (gaugeChange hq u) := by
  have hnorm (x : M) : ‖q x‖ = 1 := by
    have e := congrArg norm (hq1 x)
    rw [norm_mul, norm_star, norm_one] at e
    nlinarith only [e, norm_nonneg (q x)]
  have dir (x : M) : ‖diracRow g (gaugeChange hq u) x‖ = ‖diracRow g u x‖ := by
    change ‖g.frame.dirac (fun y j => g.frame.components u.potential y j +
      g.frame.components (phaseConnection hq) y j) (fun y => q y • u.spinor y) x‖ = _
    rw [dirac_phase g.frame (g.frame.components (phaseConnection hq)) (g.frame.components u.potential) hq hu.smooth
      (fun j y => unit_phase_derivative hq hq1 y (g.frame.vec j y)), norm_smul, hnorm, one_mul]
    rfl
  have mag (x : M) (j : Fin 3) :
      magneticRow g h r (gaugeChange hq u) x j = magneticRow g h r u x j := by
    simp only [magneticRow, gaugeChange, moment_unit_phase (hq1 x)]
  refine ⟨((ContinuousLinearMap.lsmul ℝ ℂ (E := Spinor)).contDiff.contMDiff.comp hq).clm_apply hu.smooth,
    exterior_add_phaseConnection hq hq1 hu.exterior,
    fun x => (realPair_unit_phase (hq1 x) _ _).le.trans (hu.spin x), ?_⟩
  simpa only [defectDensity, dir, mag] using! hu.defect

variable [T2Space M] [CompactSpace M] [BorelSpace M] [I.Boundaryless]
local instance : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__framedPrimitivePairing.framed_volume_finite g

/-- The measured magnetic row bounds the curvature of the connection relative to the perturbation. -/
theorem curvature_bound (r K : ℝ) :
    ∃ R ≥ (0:ℝ), ∀ {u : Configuration I M} {ε : ℝ}, Measured g h r K ε u → ε ≤ 1 →
      formEnergy g (g.frame.curl (relativeConnection g h u)) ≤ R^2 := by
  let B := |r| * (|K|+1)
  let C := 2 + g.vol.real univ * (6*B^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, ?_⟩
  intro u ε hu hε
  rw [Real.sq_sqrt hC]
  let P := defectDensity g h r u
  have hP : Integrable P g.vol :=
    (Measured.continuous_density g h hu).integrable_of_hasCompactSupport (.of_compactSpace _)
  have point (x : M) : (∑ j, g.frame.curl (relativeConnection g h u) x j ^ 2) ≤
      2 * P x + 6*B^2 := by
    have step (j : Fin 3) : g.frame.curl (relativeConnection g h u) x j ^ 2 ≤
        2 * magneticRow g h r u x j ^ 2 + 2 * B^2 := by
      let F := r * (moment j (u.spinor x) - g.frame.components a x j)
      have force : |F| ≤ B := by
        change |r * _| ≤ B
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          ((abs_moment_le _ _).trans ((hu.spin x).trans (le_abs_self _))) (abs_contact_component g x j)))
          (abs_nonneg r)
      have eq : g.frame.curl (relativeConnection g h u) x j = magneticRow g h r u x j + F := by
        rw [curl_relative g h hu.exterior]
        unfold magneticRow F
        ring
      rw [eq]
      nlinarith only [sq_nonneg (magneticRow g h r u x j - F),
        sq_le_sq.mpr (force.trans (le_abs_self B))]
    have all := Finset.sum_le_sum (s := Finset.univ) fun j _ => step j
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at all
    dsimp only [P, defectDensity]
    linarith only [all, sq_nonneg ‖diracRow g u x‖]
  have H := integral_mono_of_nonneg (μ := g.vol)
    (.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg (g.frame.curl (relativeConnection g h u) x j))
    ((hP.const_mul 2).add (integrable_const (6*B^2))) (.of_forall point)
  change (∫ x, _ ∂g.vol) ≤ ∫ x, 2 * P x + 6*B^2 ∂g.vol at H
  rw [integral_add (hP.const_mul 2) (integrable_const _), integral_const_mul, integral_const, smul_eq_mul] at H
  have hmass : 2 * (∫ x, P x ∂g.vol) ≤ 2 :=
    mul_le_of_le_one_right (by norm_num) (hu.defect.trans hε)
  exact H.trans (add_le_add_left hmass _)

variable [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)]

/-- A single action-preserving unitary gauge gives a uniformly bounded Coulomb representative.
Both one-sided grading allowances and the integrated defect survive the transformation. -/
theorem representatives (r K : ℝ) : ∃ C : ℝ, ∀ {n : ℕ} {d : ℤ} {b : ℝ},
    b ∈ spatialValues g h r d K n →
    ∃ u : Configuration I M, Measured g h r K (accuracy n) u ∧ WindowLabel g r d (accuracy n) u ∧
      b = criticalValue g h r u ∧ (∀ x, g.frame.divergence (relativeConnection g h u) x = 0) ∧
      formEnergy g (relativeConnection g h u) ≤ C := by
  obtain ⟨R,hR,curv⟩ := curvature_bound g h r K
  obtain ⟨C,_,normalize⟩ := SpatialGauge.normalize g R hR
  refine ⟨C, ?_⟩
  rintro n d _ ⟨u,j,hs,he,hK,hdef,hj,lo,hi,rfl⟩
  have hu : Measured g h r K (accuracy n) u := ⟨hs,he,hK,hdef⟩
  have hε : accuracy n ≤ 1 :=
    (div_le_one (by positivity : (0:ℝ) < n+1)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
  obtain ⟨p,q,_,hq,h1,dq,_,hdiv,hbd⟩ :=
    normalize _ (relative_smooth g h u) (curv hu hε)
  have shift (x : M) (i : Fin 3) : g.frame.components (phaseConnection hq) x i = p x i := by
    have ne : q x ≠ 0 := fun hn => by simpa [hn] using h1 x
    have eq := (unit_phase_derivative hq h1 x (g.frame.vec i x)).symm.trans (dq i x)
    change -(Complex.I * (g.frame.components (phaseConnection hq) x i : ℂ)) * q x =
      -(Complex.I * (p x i : ℂ)) * q x at eq
    exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (neg_injective (mul_right_cancel₀ ne eq)))
  let w := gaugeChange hq u
  have rel : relativeConnection g h w = fun y => relativeConnection g h u y + p y := by
    funext y i
    change g.frame.components u.potential y i + g.frame.components (phaseConnection hq) y i -
      g.frame.components h y i = (g.frame.components u.potential y i - g.frame.components h y i) + p y i
    rw [shift]
    abel
  refine ⟨w, Measured.gauge g h hu hq h1, WindowLabel.gauge g hs ⟨j,hj,lo,hi⟩ hq h1, ?_, by rwa [rel], by rwa [rel]⟩
  unfold criticalValue
  rw [show w = gaugeChange hq u from rfl, charge_gaugeChange g hq h1 h u he]
  rfl

end Submission.Obl.Weinstein__spatialDefectActionApproximation
