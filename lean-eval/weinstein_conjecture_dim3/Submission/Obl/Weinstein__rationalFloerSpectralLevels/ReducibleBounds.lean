import Submission.Lib.FramedWeitzenbock.SpinorJet
import Submission.Obl.Weinstein__framedPrimitivePairing.Stokes
import Submission.Obl.Weinstein__framedPrimitivePairing.FramedVolume
import Submission.Obl.Weinstein__hessianSpectralWindows.ExteriorForm
import Submission.Obl.Weinstein__hessianSpectralWindows.ChartGaugeGradient
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence

/-! Uniform geometric inputs to the abelian grading asymptotic on the reducible locus. -/

noncomputable section

namespace Submission.Obl.Weinstein__rationalFloerSpectralLevels

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.MonopoleVortices
open Submission.Lib.FramedWeitzenbock
open Submission.Obl.Weinstein__smallCurvaturePrimitive
open Submission.Obl.Weinstein__framedPrimitivePairing
open Submission.Obl.Weinstein__hessianSpectralWindows
  (frame_magnetic_curl framed_volume_open_pos
    frameExterior frameExterior_derivative)
open MeasureTheory Metric Set Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

private theorem family_bound {ι X Y : Type*} [Finite ι] [TopologicalSpace X]
    [NormedAddCommGroup Y] {s : Set X} (hs : IsCompact s)
    (f : ι → X → Y) (hf : ∀ i, ContinuousOn (f i) s) :
    ∃ C ≥ (0:ℝ), ∀ i x, x ∈ s → ‖f i x‖ ≤ C := by
  choose B hB using fun i => hs.exists_bound_of_continuousOn (hf i)
  obtain ⟨C, hC⟩ := Finite.bddAbove_range B
  exact ⟨max 0 C, le_max_left .., fun i x hx =>
    (hB i x hx).trans ((hC (mem_range_self i)).trans (le_max_right ..))⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

omit [FiniteDimensional ℝ E] in
private theorem unit_coeff (x : M) (j : Fin 3) : |g.frame.components a x j| ≤ 1 := by
  apply abs_le_of_sq_le_sq _ zero_le_one
  have hb := Finset.single_le_sum (f := fun j => (g.frame.components a x j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  simpa only [one_pow, g.unit] using hb

omit [FiniteDimensional ℝ E] in
private theorem reducible_magnetic (h : OneForm I (M := M)) {r : ℝ} {u : Configuration I M}
    (hu : Solves g h r u) (hz : u.spinor = 0) (x : M) (j : Fin 3) :
    g.frame.magnetic u.curvature x j =
      g.frame.curl (g.frame.components h) x j - r*g.frame.components a x j := by
  rw [hu.2.2.2, hz]
  have hzero : moment j 0 = 0 := by simp [moment,realPair]
  simp only [Pi.zero_apply,hzero,zero_sub,mul_neg]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace M] in
theorem chart_C1_bound {ι : Type*} [Finite ι] (c : BoxCover I M) (v : ι → M → ℝ)
    (hv : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (v j)) :
    ∃ C ≥ (0:ℝ), ∀ i j p, p ∈ box → ‖fderiv ℝ (fun y => v j (c.chart i y)) p‖ ≤ C := by
  let D (ij : Fin c.size × ι) := fderiv ℝ (fun y => v ij.2 (c.chart ij.1 y))
  obtain ⟨C,hC,hD⟩ := family_bound (isCompact_closedBall (0:BoxSpace) 2) D (by
    intro ij p hp
    exact (((hv ij.2 _).comp p (c.smooth ij.1 p hp).2.1).contDiffAt.continuousAt_fderiv
      (by simp)).continuousWithinAt)
  exact ⟨C,hC,fun i j p hp => hD (i,j) p (box_in_double hp)⟩

variable [CompactSpace M]

/-- Along every reducible, the magnetic field and its first chart derivatives
grow at most linearly. The estimate is uniform in the flat part of the potential. -/
theorem reducible_magnetic_bounds (h : OneForm I (M := M)) :
    ∃ B J : ℝ, 0 ≤ B ∧ 0 ≤ J ∧ ∀ (r : ℝ) (u : Configuration I M), 1 ≤ r →
      Solves g h r u → u.spinor = 0 →
      (∀ x j, |g.frame.magnetic u.curvature x j| ≤ B*r) ∧
      ∀ i j x, x ∈ box → ‖fderiv ℝ (fun y => g.frame.magnetic u.curvature (c.chart i y) j) x‖ ≤ J*r := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let v (j : Fin 3) (x : M) := g.frame.curl (g.frame.components h) x j
  let n (j : Fin 3) (x : M) := g.frame.components a x j
  have hv j : ContMDiff I 𝓘(ℝ) ∞ (v j) := smooth_frame_curl g.frame h j
  have hn j : ContMDiff I 𝓘(ℝ) ∞ (n j) := Submission.Lib.ReebFlow.contMDiff_oneForm_apply a (g.frame.vec j)
  obtain ⟨B,hB,hvB⟩ := family_bound isCompact_univ v (fun j => (hv j).continuous.continuousOn)
  obtain ⟨C,hC,hCv⟩ := chart_C1_bound c v hv
  obtain ⟨J,hJ,hJn⟩ := chart_C1_bound c n hn
  refine ⟨B+1,C+J,by positivity,by positivity,?_⟩
  intro r u hr hu hz
  have hr0 := zero_le_one.trans hr
  constructor
  · intro x j
    rw [reducible_magnetic g h hu hz]
    calc
      _ ≤ |v j x| + |r*n j x| := abs_sub ..
      _ ≤ B + r*1 := by
        rw [abs_mul,abs_of_nonneg hr0]
        exact add_le_add (hvB j x (mem_univ _)) (mul_le_mul_of_nonneg_left (unit_coeff g x j) hr0)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hr hB]
  · intro i j x hx
    have hd := (c.smooth i x (box_in_double hx)).2.1
    have hv' : DifferentiableAt ℝ (fun y => v j (c.chart i y)) x := ((hv j _).comp x hd).contDiffAt.differentiableAt (by simp)
    have hn' : DifferentiableAt ℝ (fun y => n j (c.chart i y)) x := ((hn j _).comp x hd).contDiffAt.differentiableAt (by simp)
    simp_rw [reducible_magnetic g h hu hz]
    change ‖fderiv ℝ (fun y => v j (c.chart i y) - r * n j (c.chart i y)) x‖ ≤ _
    rw [fderiv_fun_sub hv' (hn'.const_mul r), fderiv_const_mul hn']
    calc
      _ ≤ _ := norm_sub_le ..
      _ ≤ C + r*J := by
        rw [norm_smul,Real.norm_of_nonneg hr0]
        exact add_le_add (hCv i j x hx) (mul_le_mul_of_nonneg_left (hJn i j x hx) hr0)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hr hC]


variable [T2Space M] [BorelSpace M]

omit [CompactSpace M] [T2Space M] in
theorem framed_volume_pos [Nonempty M] : 0 < g.vol.real univ := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let : g.vol.IsOpenPosMeasure := framed_volume_open_pos g
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos g.vol univ_nonempty).ne' (measure_ne_top _ _)

/-- The curvature equation at a reducible and Stokes give an exact quadratic
pairing, independently of the flat part of the potential. -/
theorem reducible_pairing_eq (h : OneForm I (M := M)) {da : TwoForm I (M := M)}
    (ha : IsExteriorDerivative I a da) {r : ℝ} {u : Configuration I M}
    (hu : Solves g h r u) (hz : u.spinor = 0) :
    let dh := frameExterior g.frame h
    pairing g u.potential u.curvature =
      r^2/2*g.vol.real univ - r*pairing g a dh + pairing g h dh := by
  let : IsFiniteMeasure g.vol := framed_volume_finite g
  let dh := frameExterior g.frame h
  have hh : IsExteriorDerivative I h dh := frameExterior_derivative g.frame h
  have hmag (x : M) (j : Fin 3) :
      g.frame.magnetic u.curvature x j = g.frame.magnetic dh x j -
        r/2 * g.frame.magnetic da x j := by
    rw [reducible_magnetic g h hu hz, frame_magnetic_curl _ hh, frame_magnetic_curl _ ha, g.adapted]
    ring
  have split (P : OneForm I (M := M)) : pairing g P u.curvature =
      pairing g P dh - r/2 * pairing g P da := by
    have hint (F : TwoForm I (M := M)) : Integrable (fun x =>
        ∑ j, g.frame.components P x j * g.frame.magnetic F x j) g.vol :=
      (framePair_continuous g.frame P F).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold pairing
    rw [← integral_const_mul, ← integral_sub (hint dh) ((hint da).const_mul (r/2))]
    apply integral_congr_ae (ae_of_all _ _)
    intro x
    simp only [hmag, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hvol : pairing g a da = g.vol.real univ * 2 := by
    have hpt (x : M) : ∑ j, g.frame.components a x j * g.frame.magnetic da x j = 2 := by
      simp_rw [frame_magnetic_curl _ ha, g.adapted]
      calc
        _ = ∑ j, 2*(g.frame.components a x j)^2 := Finset.sum_congr rfl fun j _ => by ring
        _ = 2 := by rw [← Finset.mul_sum,g.unit,mul_one]
    simp only [pairing,hpt,integral_const,smul_eq_mul]
  change pairing g u.potential u.curvature = _
  rw [split, framed_stokes g hu.2.1 hh, framed_stokes g hu.2.1 ha, split, split,
    framed_stokes g hh ha, hvol]
  dsimp only [dh]
  ring

end Submission.Obl.Weinstein__rationalFloerSpectralLevels
