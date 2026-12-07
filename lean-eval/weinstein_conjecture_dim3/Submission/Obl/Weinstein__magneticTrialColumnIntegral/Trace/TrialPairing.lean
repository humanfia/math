-- Adapted from this LOT tree, o047/x0095 at 8e8414f, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Trace/TrialPairing.lean.
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace.TrialIntegral
import Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry.WeightedKernel

/-! # The normalized trace of the trial columns and the curvature pairing -/

noncomputable section

namespace Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.FramedWeitzenbock
open Submission.Lib.MonopoleVortices
open Submission.Obl.Weinstein__magneticTrialColumnIntegral.Geometry
open Submission.Obl.Weinstein__framedPrimitivePairing
open MeasureTheory Set Metric Real
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

def chartTrialTrace (l : ChartCutoffs c g.frame) (Q : OneForm I (M := M))
    (G : TwoForm I (M := M)) (P : OneForm I (M := M)) (W : ℝ) : ℝ :=
  (sqrt π)⁻¹ * W⁻¹ * ∑ i, ∫ x, ∫ y, matrixInsertion (l.kernel i Q G (1/(2*W^2)) x y)
    (g.frame.components P x) ∂g.vol ∂g.vol

/-- Sum the local columns over the source using the squared partition. The bound is the
Gaussian width times a uniform bound for the insertion paired with the magnetic field. -/
theorem chartTrialTrace_error (l : ChartCutoffs c g.frame) :
    ∃ C ≥ (0:ℝ), ∀ (Q : OneForm I (M := M)) (G : TwoForm I (M := M))
      (P : OneForm I (M := M)) {W A : ℝ}, 0 < W → 0 ≤ A →
      (∀ x, |∑ j, g.frame.components P x j * g.frame.magnetic G x j| ≤ A) →
      |chartTrialTrace g l Q G P W - (2*π^2)⁻¹ * pairing g P G| ≤ C * W⁻¹ * A := by
  obtain ⟨C,hC,hraw⟩ := cutoff_matrix_integral g l.κ
  let d := (2*π^2)⁻¹
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let : IsFiniteMeasure g.vol := Submission.Obl.Weinstein__hessianSpectralWindows.framed_volume_finite g
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine ⟨d*C*g.vol.real univ, by positivity, ?_⟩
  intro Q G P W A hW hA hflux
  let t := 1/(2*W^2)
  let n := (sqrt π)⁻¹*W⁻¹
  let α := (8*π*t)^(-(3/2 : ℝ))
  let F x := ∑ j, g.frame.components P x j * g.frame.magnetic G x j
  let line (i : Fin c.size) x := ∫ y, matrixInsertion (l.kernel i Q G t x y)
    (g.frame.components P x) ∂g.vol
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : 0 ≤ n := by dsimp [n]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have he : n*(8*t*α)=d := realSpin_heat_coefficient hW
  have hrow (i : Fin c.size) (x : M) :
      |n*line i x - (l.χ i x)^2*(d*F x)| ≤ (l.χ i x)^2*(d*C*sqrt t*A) := by
    let p := (c.chart i).symm x
    let K := cutoffKernel g.frame (c.chart i) Q G l.κ t p
    let v := ∫ y, matrixInsertion (K y) (g.frame.components P x) ∂g.vol
    have heq : line i x = (l.χ i x)^2*v := by
      change (∫ y, matrixInsertion (l.χ i x • K y) (g.frame.components P x) ∂g.vol) = _
      simp_rw [matrixInsertion_smul,integral_const_mul]
      rfl
    rw [heq]
    by_cases hx : l.χ i x = 0
    · simp [hx]
    obtain ⟨hp,hpx⟩ := l.center_in_box i (subset_tsupport _ (Function.mem_support.mpr hx))
    have hr := hraw i p (l.small_box hp)
      (fun z hz => l.large_box (l.room i p (mem_ball_zero_iff.mp hp).le hz)) Q G
      (g.frame.components P x) ht
    dsimp only at hr
    change |v - (8*t*∑ j, g.frame.components P x j*g.frame.magnetic G (c.chart i p) j)*α| ≤ _ at hr
    change c.chart i p = x at hpx
    rw [hpx] at hr
    change |v - (8*t*F x)*α| ≤ |8*t*F x| * (C*sqrt t*α) at hr
    have hr' := mul_le_mul_of_nonneg_left hr (mul_nonneg hn (sq_nonneg (l.χ i x)))
    rw [abs_mul (8*t) _,abs_of_nonneg (by positivity : 0 ≤ 8*t)] at hr'
    calc
      _ = (n*(l.χ i x)^2)* |v - (8*t*F x)*α| := by
        rw [← abs_of_nonneg (mul_nonneg hn (sq_nonneg (l.χ i x))), ← abs_mul, ← he]
        congr 1
        ring
      _ ≤ _ := hr'
      _ = (l.χ i x)^2*(d*C*sqrt t*|F x|) := by rw [← he]; ring
      _ ≤ _ := by gcongr; exact hflux x
  have hsum (x : M) : |(∑ i, n*line i x) - d*F x| ≤ d*C*sqrt t*A := by
    calc
      _ = |∑ i, (n*line i x - (l.χ i x)^2*(d*F x))| := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, l.weights_one,one_mul]
      _ ≤ ∑ i, |n*line i x - (l.χ i x)^2*(d*F x)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ _ := Finset.sum_le_sum fun i _ => hrow i x
      _ = _ := by rw [← Finset.sum_mul,l.weights_one,one_mul]
  have hI (i : Fin c.size) : Integrable (line i) g.vol := by
    have hk : Continuous (fun z : M × M => l.kernel i Q G t z.1 z.2) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (l.kernel_smoothAt i Q G ht z.1 z.2).continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)
    have hb : Continuous (fun z : M × M => g.frame.components P z.1) :=
      (continuous_pi fun j => continuous_frame_component g P j).comp continuous_fst
    exact ((continuous_matrixInsertion.comp (hk.prodMk hb)).integrable_of_hasCompactSupport
      (μ := g.vol.prod g.vol) (.of_compactSpace _)).integral_prod_left
  have hF : Integrable F g.vol :=
    (continuous_finsetSum _ fun j _ => (continuous_frame_component g P j).mul
      (continuous_frame_magnetic g G j)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hbound := norm_integral_le_of_norm_le_const (μ := g.vol)
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hsum x))
  rw [Real.norm_eq_abs,integral_sub (integrable_finsetSum _ fun i _ => (hI i).const_mul n)
    (hF.const_mul d),integral_finsetSum _ (fun i _ => (hI i).const_mul n)] at hbound
  simp_rw [integral_const_mul] at hbound
  rw [← Finset.mul_sum] at hbound
  have hsqrt : sqrt t ≤ W⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.mpr hW.le)]
    apply Real.sqrt_le_sqrt
    dsimp [t]
    field_simp
    norm_num
  calc
    _ ≤ d*C*sqrt t*A*g.vol.real univ := hbound
    _ ≤ d*C*W⁻¹*A*g.vol.real univ := by gcongr
    _ = _ := by ring

end Submission.Obl.Weinstein__magneticTrialColumnIntegral.Trace
