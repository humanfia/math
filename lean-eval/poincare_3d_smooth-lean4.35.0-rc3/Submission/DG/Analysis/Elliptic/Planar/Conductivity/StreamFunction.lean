-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Planar/StreamFunction.lean, DifferentialGeometry/Topology/Continuous/PiecewiseBoundary.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Supersolution.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/AffineDirichlet.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/AffineBoundary.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Coefficients.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/StreamFunction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Piecewise
import Submission.DG.Analysis.Elliptic.Euclidean.WeakFormulation
import Submission.DG.External.DeGiorgi.WeakFormulation.ExistenceTheory
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Elliptic.Euclidean.Barrier.Exponential
import Submission.DG.Analysis.Elliptic.Euclidean.WeakMaximumPrinciple
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroTrace.Composition
import Submission.DG.External.DeGiorgi.Localization
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Submission.DG.Analysis.Complex.Beltrami.LinearParts
import Submission.DG.Analysis.Elliptic.Coefficients
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Sobolev.Nirenberg.H2Regularity.Defs

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/StreamFunction.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

def planarFluxForm (F : V → V) (x : V) : V →L[ℝ] ℝ :=
  -(F x 1) • EuclideanSpace.proj 0 + F x 0 • EuclideanSpace.proj 1

theorem exists_stream_function_of_hasWeakDiv_zero
    {Ω : Set V} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω) {F : V → V}
    (hF : ContDiffOn ℝ ∞ F Ω) (hdiv : DeGiorgi.HasWeakDiv 0 F Ω) :
    ∃ s : V → ℝ, ContDiffOn ℝ ∞ s Ω ∧
      ∀ x ∈ Ω, HasFDerivAt s (planarFluxForm F x) x := by
  have hFc (i : Fin 2) : ContDiffOn ℝ ∞ (fun x => F x i) Ω :=
    (contDiff_piLp_apply (p := 2) (i := i)).comp_contDiffOn hF
  have hω : ContDiffOn ℝ ∞ (planarFluxForm F) Ω :=
    ((hFc 1).neg.smul_const (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)).add
      ((hFc 0).smul_const (EuclideanSpace.proj 1 : V →L[ℝ] ℝ))
  have hD := hdiv.sum_fderiv_eq_zero hΩ (hF.of_le (by norm_cast))
  have hsymmetric : ∀ a ∈ Ω, ∀ x y,
      fderiv ℝ (planarFluxForm F) a x y = fderiv ℝ (planarFluxForm F) a y x := by
    intro a ha x y
    have h0 := ((hFc 0).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds ha)
    have h1 := ((hFc 1).differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds ha)
    have hd := (h1.hasFDerivAt.neg.smul_const (EuclideanSpace.proj 0 : V →L[ℝ] ℝ)).add
      (h0.hasFDerivAt.smul_const (EuclideanSpace.proj 1 : V →L[ℝ] ℝ))
    have hdd := hd.fderiv
    change fderiv ℝ (planarFluxForm F) a = _ at hdd
    rw [hdd]
    have hex (v : V) : v = v 0 • EuclideanSpace.single 0 1 +
        v 1 • EuclideanSpace.single 1 1 := by
      ext i
      fin_cases i <;> simp
    have hde := hD a ha
    simp only [Fin.sum_univ_two] at hde
    change -(fderiv ℝ (fun z => F z 1) a x) * y 0 +
      (fderiv ℝ (fun z => F z 0) a x) * y 1 =
      -(fderiv ℝ (fun z => F z 1) a y) * x 0 +
      (fderiv ℝ (fun z => F z 0) a y) * x 1
    have hlin (L : V →L[ℝ] ℝ) (v : V) :
        L v = v 0 * L (EuclideanSpace.single 0 1) +
          v 1 * L (EuclideanSpace.single 1 1) := by
      conv_lhs => rw [hex v]
      simp only [map_add, map_smul, smul_eq_mul]
    rw [hlin (fderiv ℝ (fun z => F z 1) a) x,
      hlin (fderiv ℝ (fun z => F z 0) a) x,
      hlin (fderiv ℝ (fun z => F z 1) a) y,
      hlin (fderiv ℝ (fun z => F z 0) a) y]
    have he : fderiv ℝ (fun z => F z 1) a (EuclideanSpace.single 1 1) =
        -(fderiv ℝ (fun z => F z 0) a (EuclideanSpace.single 0 1)) := by linarith
    rw [he]
    ring
  obtain ⟨s, hs⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hΩ
    (hω.differentiableOn (by simp)) hsymmetric
  refine ⟨s, (contDiffOn_infty_iff_fderiv_of_isOpen hΩ).mpr ⟨?_, ?_⟩, hs⟩
  · exact fun x hx => (hs x hx).differentiableAt.differentiableWithinAt
  · exact hω.congr (fun x hx => (hs x hx).fderiv)

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_stream_function_extension_of_hasWeakDiv_zero
    {Ω S : Set V} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    (hS : IsOpen S) (hcS : IsPreconnected S) (hSΩ : S ⊆ Ω)
    {a : V} (ha : a ∈ S) {F : V → V} (hF : ContDiffOn ℝ ∞ F Ω)
    (hdiv : DeGiorgi.HasWeakDiv 0 F Ω) {s₀ : V → ℝ}
    (hs₀ : ∀ x ∈ S, HasFDerivAt s₀ (planarFluxForm F x) x) :
    ∃ s : V → ℝ, ContDiffOn ℝ ∞ s Ω ∧ EqOn s s₀ S ∧
      ∀ x ∈ Ω, HasFDerivAt s (planarFluxForm F x) x := by
  obtain ⟨s, hs, hds⟩ := exists_stream_function_of_hasWeakDiv_zero hΩ hc hF hdiv
  let t := fun x => s x + (s₀ a - s a)
  have ht : ContDiffOn ℝ ∞ t Ω := hs.add contDiffOn_const
  have hdt : ∀ x ∈ Ω, HasFDerivAt t (planarFluxForm F x) x :=
    fun x hx => (hds x hx).add_const _
  refine ⟨t, ht, ?_, hdt⟩
  apply hS.eqOn_of_fderiv_eq hcS
    ((ht.differentiableOn (by simp)).mono hSΩ)
    (fun x hx => (hs₀ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hdt x (hSΩ hx)).fderiv.trans (hs₀ x hx).fderiv.symm) ha
  dsimp only [t]
  ring

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/StreamFunction.lean ======

-- ====== begin DifferentialGeometry/Topology/Continuous/PiecewiseBoundary.lean ======
section


section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis

open scoped Classical in
theorem continuousOn_piecewise_of_norm_sub_le_boundary_vanishing
    {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y]
    {Ω : Set X} (hΩ : IsOpen Ω) {u f : X → Y} {b : X → ℝ}
    (hu : ContinuousOn u Ω) (hf : ContinuousOn f (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hb0 : ∀ x ∈ frontier Ω, b x = 0)
    (hbound : ∀ x ∈ Ω, ‖u x - f x‖ ≤ b x) :
    ContinuousOn (Ω.piecewise u f) (closure Ω) := by
  classical
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · have heq : Ω.piecewise u f =ᶠ[𝓝 x] u :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Ω from hΩ.mem_nhds hxΩ).mono (fun y hy => piecewise_eq_of_mem Ω u f hy)
    exact ((hu x hxΩ).continuousAt (hΩ.mem_nhds hxΩ)).continuousWithinAt.congr_of_eventuallyEq
      (heq.filter_mono inf_le_left) heq.self_of_nhds
  · have hxf : x ∈ frontier Ω := ⟨hx, by simpa only [hΩ.interior_eq] using hxΩ⟩
    have ht : Tendsto b (𝓝[closure Ω] x) (𝓝 0) := by
      have hh := hb x hx
      change Tendsto b (𝓝[closure Ω] x) (𝓝 (b x)) at hh
      rwa [hb0 x hxf] at hh
    have hzero : Tendsto (fun y => Ω.piecewise u f y - f y)
        (𝓝[closure Ω] x) (𝓝 0) := by
      apply squeeze_zero_norm' _ ht
      filter_upwards [self_mem_nhdsWithin] with y hy
      by_cases hyΩ : y ∈ Ω
      · rw [piecewise_eq_of_mem Ω u f hyΩ]
        exact hbound y hyΩ
      · rw [piecewise_eq_of_notMem Ω u f hyΩ, sub_self, norm_zero]
        have hyf : y ∈ frontier Ω := ⟨hy, by simpa only [hΩ.interior_eq] using hyΩ⟩
        rw [hb0 y hyf]
    have hh := hzero.add (hf x hx)
    change Tendsto (Ω.piecewise u f) (𝓝[closure Ω] x) (𝓝 (Ω.piecewise u f x))
    rw [piecewise_eq_of_notMem Ω u f hxΩ]
    simpa only [sub_add_cancel, zero_add] using hh

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/Continuous/PiecewiseBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Supersolution.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory

namespace DeGiorgi

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem isSupersolution_of_hasWeakDiv_nonpos
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff d Ω} {u g : V → ℝ}
    (hu : MemW1pWitness 2 u Ω) (hg : MemLp g 2 (volume.restrict Ω))
    (hdiv : HasWeakDiv g (fun x => matMulE (A.a x) (hu.weakGrad x)) Ω)
    (hg0 : ∀ᵐ x ∂volume.restrict Ω, g x ≤ 0) : IsSupersolution A u := by
  have hweak := (bilinFormOfCoeff_eq_integral_iff_hasWeakDiv hΩ hu hg.neg).mpr
    (by simpa only [Pi.neg_apply, neg_neg] using hdiv)
  refine ⟨hu.memW1p, ?_⟩
  intro hw φ hφ0 hφ hφpos
  rw [bilinFormOfCoeff_eq_left hΩ A hw hu hφ, hweak φ hφ0 hφ]
  exact integral_nonneg_of_ae (hg0.mono fun x hx => mul_nonneg (neg_nonneg.mpr hx) (hφpos x))

end DeGiorgi

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem isSupersolution_on_ball_of_divergence_nonpos
    {N : Set V} (hN : IsOpen N) {c : V} {R : ℝ} (hball : Metric.closedBall c R ⊆ N)
    (A : EllipticCoeff d (Metric.ball c R)) (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) N)
    (hAa : EqOn A.a a (Metric.ball c R)) {u : V → ℝ} (hu : ContDiffOn ℝ 2 u N)
    (hdiv : ∀ x ∈ Metric.ball c R,
      (∑ i, fderiv ℝ (fun y => matMulE (a y) (smoothGradField u y) i) x
        (EuclideanSpace.single i 1)) ≤ 0) : IsSupersolution A u := by
  let F := fun x => matMulE (a x) (smoothGradField u x)
  let g := fun x => ∑ i, fderiv ℝ (fun y => F y i) x (EuclideanSpace.single i 1)
  have hF (i : Fin d) : ContDiffOn ℝ 1 (fun x => F x i) N := by
    change ContDiffOn ℝ 1 (fun x => ∑ j,
      a x i j * fderiv ℝ u x (EuclideanSpace.single j 1)) N
    apply ContDiffOn.sum
    intro j _
    exact (ha i j).mul ((hu.fderiv_of_isOpen hN (by norm_num)).clm_apply contDiffOn_const)
  have hgc : ContinuousOn g (Metric.closedBall c R) := by
    apply (continuousOn_finsetSum _ (fun i _ =>
      ((hF i).continuousOn_fderiv_of_isOpen hN le_rfl).clm_apply continuousOn_const)).mono hball
  have hgLp : MemLp g 2 (volume.restrict (Metric.ball c R)) := by
    let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hgc
    apply MemLp.of_bound
      ((hgc.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet) C
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hC x (Metric.ball_subset_closedBall hx)
  obtain ⟨hw, hgrad⟩ := exists_memW1pWitness_of_contDiffOn_closedBall hN
    (hu.of_le (by norm_num)) hball 2
  have hdivF : HasWeakDiv g F (Metric.ball c R) := hasWeakDiv_of_contDiffOn Metric.isOpen_ball
    (fun i => (hF i).mono (Metric.ball_subset_closedBall.trans hball))
  have hflux : F =ᵐ[volume.restrict (Metric.ball c R)]
      (fun x => matMulE (A.a x) (hw.weakGrad x)) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    have hgx : hw.weakGrad x = smoothGradField u x := by ext j; exact hgrad x j
    change matMulE (a x) (smoothGradField u x) = _
    rw [hAa hx, hgx]
  exact isSupersolution_of_hasWeakDiv_nonpos Metric.isOpen_ball hw hgLp
    (hdivF.congr_ae EventuallyEq.rfl hflux)
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono (fun x hx => hdiv x hx))

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Supersolution.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/AffineDirichlet.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis
open Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
private theorem flux_affine_add_barrier
    (a : V → Matrix (Fin d) (Fin d) ℝ) (R k σ C : ℝ) (j : Fin d) (x : V) (i : Fin d) :
    DeGiorgi.matMulE (a x) (DeGiorgi.smoothGradField
      (fun y => σ * y j + C * exponentialBallBarrier R k y) x) i =
      σ * a x i j + C * DeGiorgi.matMulE (a x)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) x) i := by
  have hj : ContDiff ℝ ∞ (fun y : V => y j) := contDiff_piLp_apply 2
  rw [DeGiorgi.smoothGradField_add (contDiff_const.mul hj)
    (contDiff_const.mul (contDiff_exponentialBallBarrier R k)),
    DeGiorgi.smoothGradField_smul, DeGiorgi.smoothGradField_smul]
  have hgj : DeGiorgi.smoothGradField (fun y : V => y j) x = EuclideanSpace.single j 1 := by
    ext l
    change fderiv ℝ (fun y : V => y j) x (EuclideanSpace.single l 1) = _
    have he := (EuclideanSpace.proj j : V →L[ℝ] ℝ).fderiv (x := x)
    rw [← EuclideanSpace.coe_proj ℝ, he]
    simp [eq_comm]
  change DeGiorgi.matMulE (a x)
    (σ • DeGiorgi.smoothGradField (fun y : V => y j) x +
      C • DeGiorgi.smoothGradField (exponentialBallBarrier R k) x) i = _
  rw [hgj]
  simp only [DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  simp [PiLp.single_apply, Finset.mul_sum, mul_left_comm, mul_comm]

theorem exists_affine_exponential_supersolutions
    (B : SmoothEllipticBilinearForm d (univ : Set V)) {R : ℝ} (hR : 0 < R)
    (A : DeGiorgi.EllipticCoeff d (Metric.ball (0 : V) R))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      DeGiorgi.MemW01p 2 (exponentialBallBarrier (d := d) R k) (Metric.ball (0 : V) R) ∧
      ∀ σ : ℝ, |σ| ≤ 1 → DeGiorgi.IsSupersolution A
        (fun x => σ * x j + C * exponentialBallBarrier R k x) := by
  obtain ⟨k, hk, hbar⟩ := exists_exponentialBallBarrier_divergence_le_neg_one B R
  let D (x : V) := ∑ i, fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)
  have hDc : Continuous D := continuous_finsetSum _ (fun i _ =>
    ((B.smooth_a i j).continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hDc.continuousOn
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨k, C, hk, hC, memW01p_exponentialBallBarrier hR hk.le, ?_⟩
  intro σ hσ
  have hj : ContDiff ℝ ∞ (fun y : V => y j) := contDiff_piLp_apply 2
  have hU : ContDiff ℝ ∞ (fun x : V => σ * x j + C * exponentialBallBarrier R k x) :=
    (contDiff_const.mul hj).add
      (contDiff_const.mul (contDiff_exponentialBallBarrier (d := d) R k))
  apply DeGiorgi.isSupersolution_on_ball_of_divergence_nonpos isOpen_univ
    (subset_univ _) A B.a (fun i l => (B.smooth_a i l).contDiffOn.of_le (by norm_cast)) hAB
    (hU.contDiffOn.of_le (by norm_cast))
  intro x hx
  have hflux (i : Fin d) := funext (fun y => flux_affine_add_barrier B.a R k σ C j y i)
  have hFG (i : Fin d) : DifferentiableAt ℝ
      (fun y => DeGiorgi.matMulE (B.a y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x := by
    have hgc (l : Fin d) : ContDiff ℝ 1
        (fun y => DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) := by
      exact ((contDiff_exponentialBallBarrier R k).fderiv_right
        (by norm_cast)).clm_apply contDiff_const
    have hfc : ContDiff ℝ 1 (fun y => ∑ l, B.a y i l *
        DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) :=
      ContDiff.sum (fun l _ => ((B.smooth_a i l).of_le (by norm_cast)).mul (hgc l))
    exact hfc.differentiable one_ne_zero x
  have hder (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y) (DeGiorgi.smoothGradField
        (fun z => σ * z j + C * exponentialBallBarrier R k z) y) i) x
        (EuclideanSpace.single i 1) =
      σ * fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1) +
        C * fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
          (EuclideanSpace.single i 1) := by
    rw [hflux i]
    have hh := (((B.smooth_a i j).differentiable (by simp) x).hasFDerivAt.const_mul σ).add
      ((hFG i).hasFDerivAt.const_mul C)
    have he := hh.fderiv
    change fderiv ℝ (fun y : V => σ * B.a y i j + C *
      DeGiorgi.matMulE (B.a y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x = _ at he
    rw [he]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hder, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hDx : |D x| ≤ max M 0 := (hM x (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)
  have hsD : σ * D x ≤ max M 0 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul hσ hDx (abs_nonneg _) (by positivity)).trans_eq (one_mul _)))
  have hb := hbar x (Metric.ball_subset_closedBall hx)
  have hCb := mul_le_mul_of_nonneg_left hb hC.le
  change σ * D x + _ ≤ 0
  dsimp only [C] at hCb
  linarith

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_ae_affine_dirichlet_barrier_bound
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R)) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R),
        |u x - x j| ≤ C * exponentialBallBarrier R k x := by
  obtain ⟨k, C, hk, hC, hb0, hsuper⟩ := exists_affine_exponential_supersolutions B hR A hAB j
  have hplus : IsSupersolution A (fun x => x j + C * exponentialBallBarrier R k x) := by
    simpa only [one_mul] using hsuper 1 (by norm_num)
  have hminus : IsSupersolution A (fun x => -x j + C * exponentialBallBarrier R k x) := by
    simpa only [neg_one_mul] using hsuper (-1) (by norm_num)
  have htplus : MemH01 (fun x => u x - (x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply (ht.sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have htminus : MemH01 (fun x => -u x - (-x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply ((ht.smul (-1)).sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have hup := hu.1.ae_le_of_memH01_sub hd Metric.isOpen_ball Metric.isBounded_ball hplus htplus
  have hlo := (hu.2.neg_ball hR).ae_le_of_memH01_sub hd Metric.isOpen_ball
    Metric.isBounded_ball hminus htminus
  refine ⟨k, C, hk, hC, ?_⟩
  filter_upwards [hup, hlo] with x hx hy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem IsSolution.exists_affine_dirichlet_barrier_bound_of_continuousOn
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u v : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ x ∈ Metric.ball (0 : V) R,
      |v x - x j| ≤ C * exponentialBallBarrier R k x := by
  obtain ⟨k, C, hk, hC, hb⟩ := hu.exists_ae_affine_dirichlet_barrier_bound hd hR B hAB j ht
  let F := fun x => max (|v x - x j| - C * exponentialBallBarrier R k x) 0
  have hFa : F =ᵐ[volume.restrict (Metric.ball (0 : V) R)] 0 := by
    filter_upwards [hb, huv] with x hx he
    change max (|v x - x j| - C * exponentialBallBarrier R k x) 0 = 0
    rw [← he]
    exact max_eq_right (sub_nonpos.mpr hx)
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hFc : ContinuousOn F (Metric.ball (0 : V) R) :=
    (((hv.sub hj.continuousOn).abs).sub
      (continuousOn_const.mul (contDiff_exponentialBallBarrier R k).continuous.continuousOn)).sup
      continuousOn_const
  have hFe := Measure.eqOn_open_of_ae_eq hFa Metric.isOpen_ball hFc continuousOn_const
  refine ⟨k, C, hk, hC, ?_⟩
  intro x hx
  exact sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq (hFe hx)))

end DeGiorgi

end

end

section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis

open Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_affine_exponential_supersolutions_on_subballs
    (B : SmoothEllipticBilinearForm d (univ : Set V)) (R₀ : ℝ) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (A : DeGiorgi.EllipticCoeff d (Metric.ball (0 : V) R)),
      EqOn A.a B.a (Metric.ball (0 : V) R) →
      DeGiorgi.MemW01p 2 (exponentialBallBarrier (d := d) R k) (Metric.ball (0 : V) R) ∧
      ∀ σ : ℝ, |σ| ≤ 1 → DeGiorgi.IsSupersolution A
        (fun x => σ * x j + C * exponentialBallBarrier R k x) := by
  obtain ⟨k, hk, hbar⟩ := exists_exponentialBallBarrier_divergence_le_neg_one B R₀
  let D (x : V) := ∑ i, fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1)
  have hDc : Continuous D := continuous_finsetSum _ (fun i _ =>
    ((B.smooth_a i j).continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R₀).exists_bound_of_continuousOn hDc.continuousOn
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨k, C, hk, hC, ?_⟩
  intro R hR hRR A hAB
  refine ⟨memW01p_exponentialBallBarrier hR hk.le, ?_⟩
  intro σ hσ
  have hj : ContDiff ℝ ∞ (fun y : V => y j) := contDiff_piLp_apply 2
  have hU : ContDiff ℝ ∞ (fun x : V => σ * x j + C * exponentialBallBarrier R k x) :=
    (contDiff_const.mul hj).add
      (contDiff_const.mul (contDiff_exponentialBallBarrier (d := d) R k))
  apply DeGiorgi.isSupersolution_on_ball_of_divergence_nonpos isOpen_univ
    (subset_univ _) A B.a (fun i l => (B.smooth_a i l).contDiffOn.of_le (by norm_cast)) hAB
    (hU.contDiffOn.of_le (by norm_cast))
  intro x hx
  have hflux (i : Fin d) := funext (fun y => flux_affine_add_barrier B.a R k σ C j y i)
  have hFG (i : Fin d) : DifferentiableAt ℝ
      (fun y => DeGiorgi.matMulE (B.a y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x := by
    have hgc (l : Fin d) : ContDiff ℝ 1
        (fun y => DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) := by
      exact ((contDiff_exponentialBallBarrier R k).fderiv_right
        (by norm_cast)).clm_apply contDiff_const
    have hfc : ContDiff ℝ 1 (fun y => ∑ l, B.a y i l *
        DeGiorgi.smoothGradField (exponentialBallBarrier R k) y l) :=
      ContDiff.sum (fun l _ => ((B.smooth_a i l).of_le (by norm_cast)).mul (hgc l))
    exact hfc.differentiable one_ne_zero x
  have hder (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y) (DeGiorgi.smoothGradField
        (fun z => σ * z j + C * exponentialBallBarrier R k z) y) i) x
        (EuclideanSpace.single i 1) =
      σ * fderiv ℝ (fun y => B.a y i j) x (EuclideanSpace.single i 1) +
        C * fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
          (EuclideanSpace.single i 1) := by
    rw [hflux i]
    have hh := (((B.smooth_a i j).differentiable (by simp) x).hasFDerivAt.const_mul σ).add
      ((hFG i).hasFDerivAt.const_mul C)
    have he := hh.fderiv
    change fderiv ℝ (fun y : V => σ * B.a y i j + C *
      DeGiorgi.matMulE (B.a y)
        (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x = _ at he
    rw [he]
    simp only [add_apply, smul_apply, smul_eq_mul]
  simp_rw [hder, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hxR₀ : x ∈ Metric.closedBall (0 : V) R₀ :=
    Metric.closedBall_subset_closedBall hRR (Metric.ball_subset_closedBall hx)
  have hDx : |D x| ≤ max M 0 := (hM x hxR₀).trans (le_max_left _ _)
  have hsD : σ * D x ≤ max M 0 :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      ((mul_le_mul hσ hDx (abs_nonneg _) (by positivity)).trans_eq (one_mul _)))
  have hb := hbar x hxR₀
  have hderRadius :
      (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R k) y) i) x
        (EuclideanSpace.single i 1)) =
      (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (B.a y)
          (DeGiorgi.smoothGradField (exponentialBallBarrier R₀ k) y) i) x
        (EuclideanSpace.single i 1)) := by
    rw [divergence_exponentialBallBarrier R k B.a x
      (fun i l => (B.smooth_a i l).differentiable (by simp) x),
      divergence_exponentialBallBarrier R₀ k B.a x
        (fun i l => (B.smooth_a i l).differentiable (by simp) x)]
  rw [← hderRadius] at hb
  have hCb := mul_le_mul_of_nonneg_left hb hC.le
  change σ * D x + _ ≤ 0
  dsimp only [C] at hCb
  linarith

omit [NeZero d] in
theorem exponentialBallBarrier_le_mul_radius_sq
    {R R₀ k : ℝ} (hR : 0 ≤ R) (hRR : R ≤ R₀) (hk : 0 ≤ k) (x : V) :
    exponentialBallBarrier R k x ≤ k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by
  have hR₀ : 0 ≤ R₀ := hR.trans hRR
  have ha : 0 ≤ k * R ^ 2 := mul_nonneg hk (sq_nonneg R)
  have hb : 1 ≤ Real.exp (k * ‖x‖ ^ 2) := Real.one_le_exp (by positivity)
  have hA : Real.exp (k * R ^ 2) ≤ Real.exp (k * R₀ ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hR hR₀).mpr hRR) hk)
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(k * R ^ 2)))
    (le_of_lt (Real.exp_pos (k * R ^ 2)))
  rw [← Real.exp_add] at ht
  have hmul := mul_le_mul_of_nonneg_left hA ha
  simp only [add_neg_cancel, Real.exp_zero] at ht
  dsimp only [exponentialBallBarrier]
  nlinarith only [ht, hb, hmul]

end DifferentialGeometry.Analysis

namespace DeGiorgi

open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_affine_dirichlet_barrier_bound_on_subballs
    (hd : 2 ≤ d) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (R₀ : ℝ) (j : Fin d) :
    ∃ k C : ℝ, 0 < k ∧ 0 < C ∧ ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (A : EllipticCoeff d (Metric.ball (0 : V) R)) (u v : V → ℝ),
      IsSolution A u → EqOn A.a B.a (Metric.ball (0 : V) R) →
      MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R) →
      ContinuousOn v (Metric.ball (0 : V) R) →
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v →
      ∀ x ∈ Metric.ball (0 : V) R,
        |v x - x j| ≤ C * exponentialBallBarrier R k x ∧
        C * exponentialBallBarrier R k x ≤ C * k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by
  obtain ⟨k, C, hk, hC, hsuperAll⟩ :=
    exists_affine_exponential_supersolutions_on_subballs B R₀ j
  refine ⟨k, C, hk, hC, ?_⟩
  intro R hR hRR A u v hu hAB ht hv huv
  obtain ⟨hb0, hsuper⟩ := hsuperAll R hR hRR A hAB
  have hplus : IsSupersolution A (fun x => x j + C * exponentialBallBarrier R k x) := by
    simpa only [one_mul] using hsuper 1 (by norm_num)
  have hminus : IsSupersolution A (fun x => -x j + C * exponentialBallBarrier R k x) := by
    simpa only [neg_one_mul] using hsuper (-1) (by norm_num)
  have htplus : MemH01 (fun x => u x - (x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply (ht.sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have htminus : MemH01 (fun x => -u x - (-x j + C * exponentialBallBarrier R k x))
      (Metric.ball (0 : V) R) := by
    apply ((ht.smul (-1)).sub (hb0.smul C)).congr
    filter_upwards with x
    ring
  have hup := hu.1.ae_le_of_memH01_sub hd Metric.isOpen_ball Metric.isBounded_ball hplus htplus
  have hlo := (hu.2.neg_ball hR).ae_le_of_memH01_sub hd Metric.isOpen_ball
    Metric.isBounded_ball hminus htminus
  have hb : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) R),
      |u x - x j| ≤ C * exponentialBallBarrier R k x := by
    filter_upwards [hup, hlo] with x hx hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let F := fun x => max (|v x - x j| - C * exponentialBallBarrier R k x) 0
  have hFa : F =ᵐ[volume.restrict (Metric.ball (0 : V) R)] 0 := by
    filter_upwards [hb, huv] with x hx he
    change max (|v x - x j| - C * exponentialBallBarrier R k x) 0 = 0
    rw [← he]
    exact max_eq_right (sub_nonpos.mpr hx)
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hFc : ContinuousOn F (Metric.ball (0 : V) R) :=
    (((hv.sub hj.continuousOn).abs).sub
      (continuousOn_const.mul (contDiff_exponentialBallBarrier R k).continuous.continuousOn)).sup
      continuousOn_const
  have hFe := Measure.eqOn_open_of_ae_eq hFa Metric.isOpen_ball hFc continuousOn_const
  intro x hx
  refine ⟨sub_nonpos.mp ((le_max_left _ _).trans (le_of_eq (hFe hx))), ?_⟩
  calc
    C * exponentialBallBarrier R k x ≤
        C * (k * Real.exp (k * R₀ ^ 2) * R ^ 2) :=
      mul_le_mul_of_nonneg_left (exponentialBallBarrier_le_mul_radius_sq hR.le hRR hk.le x) hC.le
    _ = C * k * Real.exp (k * R₀ ^ 2) * R ^ 2 := by ring

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Barrier/AffineDirichlet.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/AffineBoundary.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem IsSolution.exists_continuous_closedBall_representative_of_coordinate_trace
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R)) :
    ∃ v : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball (0 : V) R) ∧
      ContinuousOn v (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v ∧
      ∀ x ∈ Metric.sphere (0 : V) R, v x = x j := by
  classical
  obtain ⟨v, hv, huv⟩ := hu.exists_contDiffOn_ae_eq Metric.isOpen_ball B hAB
  obtain ⟨k, C, hk, _, hbound⟩ :=
    hu.exists_affine_dirichlet_barrier_bound_of_continuousOn hd hR B hAB j ht hv.continuousOn huv
  let w := (Metric.ball (0 : V) R).piecewise v (fun x => x j)
  have heq : EqOn w v (Metric.ball (0 : V) R) := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hj : Continuous (fun x : V => x j) := (EuclideanSpace.proj j : V →L[ℝ] ℝ).continuous
  have hwc : ContinuousOn w (Metric.closedBall (0 : V) R) := by
    have hb : Continuous (fun x : V => C * exponentialBallBarrier R k x) :=
      continuous_const.mul (contDiff_exponentialBallBarrier R k).continuous
    have hh := continuousOn_piecewise_of_norm_sub_le_boundary_vanishing
      Metric.isOpen_ball hv.continuousOn hj.continuousOn hb.continuousOn
      (fun x hx => by
        have hs : x ∈ Metric.sphere (0 : V) R := by
          simpa only [frontier_ball (0 : V) (ne_of_gt hR)] using hx
        rw [exponentialBallBarrier_eq_zero hs, mul_zero])
      (fun x hx => by simpa only [Real.norm_eq_abs] using hbound x hx)
    simpa only [closure_ball (0 : V) (ne_of_gt hR)] using hh
  refine ⟨w, hv.congr heq, hwc, huv.trans ?_, ?_⟩
  · filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact (heq hx).symm
  · intro x hx
    apply piecewise_eq_of_notMem
    exact Metric.sphere_disjoint_ball.notMem_of_mem_left hx

theorem IsSolution.exists_continuous_boundary_extension_of_representative
    (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R)
    {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin d)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    {S : Set V} (hS : IsOpen S) (hSR : S ⊆ Metric.ball (0 : V) R)
    {v : V → ℝ} (hv : ContinuousOn v S) (huv : u =ᵐ[volume.restrict S] v) :
    ∃ w : V → ℝ, ContDiffOn ℝ ∞ w (Metric.ball (0 : V) R) ∧
      ContinuousOn w (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] w ∧ EqOn w v S ∧
      ∀ x ∈ Metric.sphere (0 : V) R, w x = x j := by
  obtain ⟨w, hws, hwc, huw, hwbd⟩ :=
    hu.exists_continuous_closedBall_representative_of_coordinate_trace hd hR B hAB j ht
  have huwS : u =ᵐ[volume.restrict S] w :=
    huw.filter_mono (MeasureTheory.ae_mono (Measure.restrict_mono hSR le_rfl))
  exact ⟨w, hws, hwc, huw,
    Measure.eqOn_open_of_ae_eq (huwS.symm.trans huv) hS (hws.continuousOn.mono hSR) hv, hwbd⟩

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/Dirichlet/AffineBoundary.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Coefficients.lean ======
section


section

noncomputable section
open Set Matrix
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis

def planarConductivity (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (a * b - c ^ 2))⁻¹ • !![b, -c; -c, a]

theorem planarConductivity_posDef {a b c : ℝ} (ha : 0 < a) (hd : 0 < a * b - c ^ 2) :
    (planarConductivity a b c).PosDef := by
  have hs : 0 < Real.sqrt (a * b - c ^ 2) := Real.sqrt_pos.mpr hd
  have hab : 0 < b := by nlinarith [sq_nonneg c]
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  refine ⟨?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [planarConductivity, Matrix.transpose_apply]
  · intro v hv
    have hquad : 0 < b * v 0 ^ 2 - 2 * c * v 0 * v 1 + a * v 1 ^ 2 := by
      have hsum : a * (b * v 0 ^ 2 - 2 * c * v 0 * v 1 + a * v 1 ^ 2) =
          (a * b - c ^ 2) * v 0 ^ 2 + (a * v 1 - c * v 0) ^ 2 := by ring
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          ext i
          fin_cases i <;> simp [h0, h1]
        simp only [h0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, sub_zero, zero_add]
        exact mul_pos ha (sq_pos_of_ne_zero h1)
      · have hp := mul_pos hd (sq_pos_of_ne_zero h0)
        nlinarith [sq_nonneg (a * v 1 - c * v 0)]
    have hp := mul_pos (inv_pos.mpr hs) hquad
    convert hp using 1
    simp [planarConductivity, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring

theorem planarConductivity_eq_sqrt_det_smul_inv {a b c : ℝ}
    (hd : 0 < a * b - c ^ 2) :
    planarConductivity a b c = Real.sqrt (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).det •
      (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ := by
  have hs : Real.sqrt (a * b - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hs2 := Real.sq_sqrt hd.le
  have hmat : (!![a, c; c, b] : Matrix (Fin 2) (Fin 2) ℝ).det = a * b - c ^ 2 := by
    simp [Matrix.det_fin_two, pow_two]
  rw [Matrix.inv_def, hmat, Matrix.adjugate_fin_two]
  simp only [Ring.inverse_eq_inv', smul_smul]
  have hcoef : Real.sqrt (a * b - c ^ 2) * (a * b - c ^ 2)⁻¹ =
      (Real.sqrt (a * b - c ^ 2))⁻¹ := by
    apply (mul_right_cancel₀ hs)
    rw [inv_mul_cancel₀ hs]
    have hh : Real.sqrt (a * b - c ^ 2) * (a * b - c ^ 2)⁻¹ *
        Real.sqrt (a * b - c ^ 2) = (Real.sqrt (a * b - c ^ 2)) ^ 2 * (a * b - c ^ 2)⁻¹ := by ring
    rw [hh, hs2, mul_inv_cancel₀ hd.ne']
  rw [hcoef]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planarConductivity]

theorem contDiffOn_planarConductivity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {a b c : X → ℝ}
    {n : ℕ∞ω} (ha : ContDiffOn ℝ n a s) (hb : ContDiffOn ℝ n b s)
    (hc : ContDiffOn ℝ n c s) (hd : ∀ x ∈ s, 0 < a x * b x - c x ^ 2) (i j : Fin 2) :
    ContDiffOn ℝ n (fun x => planarConductivity (a x) (b x) (c x) i j) s := by
  have hh := ((ha.mul hb).sub (hc.pow 2)).sqrt (fun x hx => (hd x hx).ne')
  have hi := hh.inv (fun x hx => (Real.sqrt_pos.mpr (hd x hx)).ne')
  fin_cases i <;> fin_cases j
  · change ContDiffOn ℝ n (fun x => (Real.sqrt (a x * b x - c x ^ 2))⁻¹ * b x) s
    exact hi.mul hb
  · change ContDiffOn ℝ n (fun x => (Real.sqrt (a x * b x - c x ^ 2))⁻¹ * (-c x)) s
    exact hi.mul hc.neg
  · change ContDiffOn ℝ n (fun x => (Real.sqrt (a x * b x - c x ^ 2))⁻¹ * (-c x)) s
    exact hi.mul hc.neg
  · change ContDiffOn ℝ n (fun x => (Real.sqrt (a x * b x - c x ^ 2))⁻¹ * a x) s
    exact hi.mul ha

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem det_planarConductivity {a b c : ℝ} (hdet : 0 < a * b - c ^ 2) :
    (planarConductivity a b c).det = 1 := by
  have hs : Real.sqrt (a * b - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hdet).ne'
  have hs2 := Real.sq_sqrt hdet.le
  simp only [planarConductivity, Matrix.det_fin_two]
  change (Real.sqrt (a * b - c ^ 2))⁻¹ * b * ((Real.sqrt (a * b - c ^ 2))⁻¹ * a) -
    (Real.sqrt (a * b - c ^ 2))⁻¹ * (-c) * ((Real.sqrt (a * b - c ^ 2))⁻¹ * (-c)) = 1
  field_simp [hs]
  nlinarith

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/Coefficients.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/StreamFunction.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.exists_smooth_representative_stream_function
    {Ω : Set V} (hΩ : IsOpen Ω) {A : EllipticCoeff 2 Ω} {u : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hcoeff : EqOn A.a B.a Ω) {c : V} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall c r ⊆ Ω) :
    ∃ v s : V → ℝ, ContDiffOn ℝ ∞ v (Metric.ball c r) ∧
      ContDiffOn ℝ ∞ s (Metric.ball c r) ∧
      u =ᵐ[volume.restrict (Metric.ball c r)] v ∧
      HasWeakDiv 0 (fun x => matMulE (A.a x) (smoothGradField v x)) (Metric.ball c r) ∧
      ∀ x ∈ Metric.ball c r,
        HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x := by
  obtain ⟨v, hv, huv, hdiv⟩ := hu.exists_smooth_representative_hasWeakDiv hΩ B hcoeff hr hsub
  have hflux : ContDiffOn ℝ ∞ (fun x => matMulE (A.a x) (smoothGradField v x))
      (Metric.ball c r) := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    change ContDiffOn ℝ ∞ (fun x => ∑ j, A.a x i j *
      fderiv ℝ v x (EuclideanSpace.single j 1)) (Metric.ball c r)
    apply ContDiffOn.sum
    intro j _
    have hc : ContDiffOn ℝ ∞ (fun x => A.a x i j) (Metric.ball c r) :=
      (B.smooth_a i j).contDiffOn.congr (fun x hx =>
        congrFun (congrFun (hcoeff (hsub (Metric.ball_subset_closedBall hx))) i) j)
    exact hc.mul
      ((hv.fderiv_of_isOpen Metric.isOpen_ball (by simp)).clm_apply contDiffOn_const)
  obtain ⟨s, hs, hds⟩ := exists_stream_function_of_hasWeakDiv_zero Metric.isOpen_ball
    (convex_ball c r) hflux hdiv
  exact ⟨v, s, hv, hs, huv, hdiv, hds⟩

end DeGiorgi

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

theorem beltrami_eq_of_conductivity_conjugate
    {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (L : ℂ →L[ℝ] ℂ)
    (hx : (L 1).im = -((planarConductivity a b c).mulVec ![(L 1).re, (L Complex.I).re]) 1)
    (hy : (L Complex.I).im =
      ((planarConductivity a b c).mulVec ![(L 1).re, (L Complex.I).re]) 0) :
    complexAntilinearPart L = beltramiCoefficient a b c * complexLinearPart L := by
  have hb : 0 < b := by nlinarith [sq_nonneg c]
  have hd := Real.sqrt_pos.mpr hdet
  have hd2 := Real.sq_sqrt hdet.le
  have ht : 0 < a + b + 2 * Real.sqrt (a * b - c ^ 2) := by positivity
  have hx' : (L 1).im = (c * (L 1).re - a * (L Complex.I).re) /
      Real.sqrt (a * b - c ^ 2) := by
    rw [hx]
    simp [planarConductivity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  have hy' : (L Complex.I).im = (b * (L 1).re - c * (L Complex.I).re) /
      Real.sqrt (a * b - c ^ 2) := by
    rw [hy]
    simp [planarConductivity, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv]
    ring
  have he : (a + b + 2 * Real.sqrt (a * b - c ^ 2) : ℂ) * complexAntilinearPart L =
      ((a - b : ℝ) + (2 * c : ℝ) * Complex.I) * complexLinearPart L := by
    apply Complex.ext <;>
      simp [complexAntilinearPart, complexLinearPart, Complex.mul_re, Complex.mul_im, hx', hy'] <;>
      field_simp [hd.ne']
    · linear_combination 2 * (L 1).re * hd2
    · linear_combination 2 * (L Complex.I).re * hd2
  have htC : (a + b + 2 * Real.sqrt (a * b - c ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast ht.ne'
  apply (mul_left_cancel₀ htC)
  rw [he]
  simp only [beltramiCoefficient, div_eq_mul_inv, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [htC]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem beltrami_fderiv_of_conductivity_stream
    {v s : V → ℝ} {z : ℂ} {a b c : ℝ}
    (ha : 0 < a) (hdet : 0 < a * b - c ^ 2)
    (hv : DifferentiableAt ℝ v (Complex.orthonormalBasisOneI.repr z))
    (hs : HasFDerivAt s
      (planarFluxForm (fun x => DeGiorgi.matMulE (planarConductivity a b c)
        (DeGiorgi.smoothGradField v x)) (Complex.orthonormalBasisOneI.repr z))
      (Complex.orthonormalBasisOneI.repr z)) :
    complexAntilinearPart (fderiv ℝ (fun w =>
      (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
        (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) =
      beltramiCoefficient a b c * complexLinearPart (fderiv ℝ (fun w =>
        (v (Complex.orthonormalBasisOneI.repr w) : ℂ) +
          (s (Complex.orthonormalBasisOneI.repr w) : ℂ) * Complex.I) z) := by
  let e := Complex.orthonormalBasisOneI.repr
  have he := e.toContinuousLinearEquiv.hasFDerivAt (x := z)
  have hU := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hv.hasFDerivAt).comp z he
  have hS := (Complex.ofRealCLM.hasFDerivAt.comp (e z) hs).comp z he
  have hW := (hU.add (hS.mul_const Complex.I)).fderiv
  change fderiv ℝ (fun w => (v (e w) : ℂ) + (s (e w) : ℂ) * Complex.I) z = _ at hW
  have he0 : e 1 = EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [e]
  have he1 : e Complex.I = EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [e]
  apply beltrami_eq_of_conductivity_conjugate ha hdet
  · rw [hW]
    simp [ContinuousLinearMap.comp_apply, planarFluxForm,
      e, DeGiorgi.matMulE_apply, DeGiorgi.smoothGradField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]
  · rw [hW]
    simp [ContinuousLinearMap.comp_apply, planarFluxForm,
      e, DeGiorgi.matMulE_apply, DeGiorgi.smoothGradField, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Complex.real_smul, ← he0, ← he1]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DifferentialGeometry.Analysis
open Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_smooth_stream_of_smooth_representative
    {Ω : Set V} (hΩ : IsOpen Ω) (hc : Convex ℝ Ω)
    {A : DeGiorgi.EllipticCoeff 2 Ω} {u v : V → ℝ} (hu : DeGiorgi.IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V)) (hAB : EqOn A.a B.a Ω)
    (hv : ContDiffOn ℝ ∞ v Ω) (huv : u =ᵐ[volume.restrict Ω] v) :
    ∃ s : V → ℝ, ContDiffOn ℝ ∞ s Ω ∧ ∀ x ∈ Ω,
      HasFDerivAt s (planarFluxForm (fun y => DeGiorgi.matMulE (A.a y)
        (DeGiorgi.smoothGradField v y)) x) x := by
  have hflux := DeGiorgi.contDiffOn_matMulE_smoothGradField (n := ∞) hΩ
    (fun i j => (B.smooth_a i j).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) j))
    (by simpa only [ENat.coe_top_add_one] using hv)
  exact exists_stream_function_of_hasWeakDiv_zero hΩ hc hflux
    (hu.hasWeakDiv_smooth_representative hΩ (hv.of_le (by norm_cast)) huv)

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace DeGiorgi
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.exists_dirichlet_stream_boundary_extension
    {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v s : V → ℝ} (hu : IsSolution A u)
    (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R)) (j : Fin 2)
    (ht : MemH01 (fun x => u x - x j) (Metric.ball (0 : V) R))
    (hv : ContinuousOn v (Metric.ball (0 : V) r))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) r)] v)
    (hs : ∀ x ∈ Metric.ball (0 : V) r,
      HasFDerivAt s (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v y)) x) x) :
    ∃ v₁ s₁ : V → ℝ, ContDiffOn ℝ ∞ v₁ (Metric.ball (0 : V) R) ∧
      ContDiffOn ℝ ∞ s₁ (Metric.ball (0 : V) R) ∧
      ContinuousOn v₁ (Metric.closedBall (0 : V) R) ∧
      u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v₁ ∧
      EqOn v₁ v (Metric.ball (0 : V) r) ∧ EqOn s₁ s (Metric.ball (0 : V) r) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, v₁ x = x j) ∧
      ∀ x ∈ Metric.ball (0 : V) R,
        HasFDerivAt s₁ (planarFluxForm (fun y => matMulE (A.a y) (smoothGradField v₁ y)) x) x := by
  have hR : 0 < R := hr.trans_le hrR
  have hsub : Metric.ball (0 : V) r ⊆ Metric.ball (0 : V) R := Metric.ball_subset_ball hrR
  obtain ⟨v₁, hv₁, hvc, huv₁, heq, hvbd⟩ :=
    hu.exists_continuous_boundary_extension_of_representative (by norm_num) hR B hAB j ht
      Metric.isOpen_ball hsub hv huv
  let F := fun x => matMulE (A.a x) (smoothGradField v₁ x)
  have hF := contDiffOn_matMulE_smoothGradField (n := ∞) Metric.isOpen_ball
    (fun i l => (B.smooth_a i l).contDiffOn.congr
      (fun x hx => congrFun (congrFun (hAB hx) i) l))
    (by simpa only [ENat.coe_top_add_one] using hv₁)
  have hFs : ∀ x ∈ Metric.ball (0 : V) r, HasFDerivAt s (planarFluxForm F x) x := by
    intro x hx
    have hnear : v₁ =ᶠ[𝓝 x] v :=
      (show ∀ᶠ y in 𝓝 x, y ∈ Metric.ball (0 : V) r from Metric.isOpen_ball.mem_nhds hx).mono
        (fun y hy => heq hy)
    have hgrad : smoothGradField v₁ x = smoothGradField v x := by
      ext l
      exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single l 1)) hnear.fderiv_eq
    have hh := hs x hx
    simpa only [planarFluxForm, F, hgrad] using hh
  obtain ⟨s₁, hs₁, hseq, hds₁⟩ := exists_stream_function_extension_of_hasWeakDiv_zero
    Metric.isOpen_ball (convex_ball (0 : V) R) Metric.isOpen_ball
    (convex_ball (0 : V) r).isPreconnected hsub (Metric.mem_ball_self hr) hF
    (hu.hasWeakDiv_smooth_representative Metric.isOpen_ball (hv₁.of_le (by norm_cast)) huv₁) hFs
  exact ⟨v₁, s₁, hv₁, hs₁, hvc, huv₁, heq, hseq, hvbd, hds₁⟩

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/StreamFunction.lean ======
