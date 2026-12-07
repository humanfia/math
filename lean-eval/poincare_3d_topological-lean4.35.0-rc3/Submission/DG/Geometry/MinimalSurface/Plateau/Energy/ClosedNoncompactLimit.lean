-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Euclidean/System/QuadraticRegularity.lean, DifferentialGeometry/Geometry/HarmonicMap/ChartEquation.lean, DifferentialGeometry/Geometry/Metric/Pullback/ConvexBounds.lean, DifferentialGeometry/Geometry/HarmonicMap/ChartRegularity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactHarmonicMap.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ClosedNoncompactLimit.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Elliptic.Euclidean.SemilinearRegularity
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Divergence.Local
import Submission.DG.Analysis.Schauder.Holder.QuadraticSource
import Submission.DG.Analysis.Schauder.Holder.Localization
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Classical
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Affine
import Submission.DG.Geometry.HarmonicMap.WeakEquation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Submission.DG.Geometry.Metric.CompactSourceEllipticity
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Submission.DG.Analysis.Sobolev.Euclidean.MetricEnergy.GradientRegularity
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.Locality
import Submission.DG.Analysis.Sobolev.Euclidean.MetricEnergy.FirstVariation
import Submission.DG.Topology.Manifold.EuclideanBoundaryCoordinates
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ChartMinimality
import Submission.DG.Geometry.HarmonicMap.ChartTension
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.NoncompactContinuousRepresentative
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.NoncompactLimit
import Submission.DG.Geometry.MinimalSurface.Plateau.Boundary.Compactness
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.NoncompactClosedDiskExtension
import Submission.DG.Topology.Manifold.ContMDiff.OpenSubtype
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/System/QuadraticRegularity.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_contDiffOn_two_of_quadratic_weak_system
    {z : V → F} {R : ℝ} (hR : 0 < R)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hz1 : ContDiffOn ℝ 1 z (ball (0 : V) R))
    {G : ι → V → V} (hGeq : ∀ i, G i =ᵐ[volume.restrict (ball (0 : V) R)] (hz i).weakGrad)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hHolder : ∀ i, ∀ x ∈ ball (0 : V) R, ∀ y ∈ ball (0 : V) R,
      ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ (α : ℝ))
    {U : Set F} (hU : IsOpen U) (hzU : MapsTo z (ball (0 : V) R) U)
    (A : ι → ι → ι → F → ℝ) (hA : ∀ k i j, ContDiffOn ℝ 1 (A k i j) U)
    (hdiv : ∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin d, ∑ i, ∑ l,
      A k i l (z x) * (hz i).weakGrad x j * (hz l).weakGrad x j))
        (hz k).weakGrad (ball (0 : V) R)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ 2 z (ball (0 : V) r) ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 z) (ball (0 : V) r) := by
  classical
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hclosed : closedBall (0 : V) ρ ⊆ ball 0 R := closedBall_subset_ball hρR
  have hball : ball (0 : V) ρ ⊆ ball 0 R := ball_subset_closedBall.trans hclosed
  obtain ⟨Kz, hzH⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
    (isCompact_closedBall (0 : V) ρ) (convex_closedBall _ _) (hz1.mono hclosed) hα1.le
  have hzH' : HolderOnWith Kz α z (closedBall (0 : V) ρ) := HolderWith.restrict_iff.mp hzH
  let CG (i : ι) : ℝ≥0 := ⟨C i, hC i⟩
  have hGH (i : ι) (j : Fin d) : HolderOnWith (CG i) α (fun x => G i x j)
      (closedBall (0 : V) ρ) := by
    intro x hx y hy
    rw [edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
    have hcoe : (CG i : ℝ≥0∞) = ENNReal.ofReal (C i) := ENNReal.ofReal_coe_nnreal.symm
    rw [hcoe, ← ENNReal.ofReal_mul (hC i)]
    apply ENNReal.ofReal_le_ofReal
    have hn := PiLp.norm_apply_le (G i x - G i y) j
    simpa only [Real.dist_eq, dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      hn.trans (hHolder i x (hclosed hx) y (hclosed hy))
  let Fk (k : ι) (x : V) := -(∑ j : Fin d, ∑ i, ∑ l,
    A k i l (z x) * G i x j * G l x j)
  have hFH (k : ι) : ∃ K : ℝ≥0, HolderOnWith K α (Fk k) (closedBall (0 : V) ρ) := by
    obtain ⟨K, hK⟩ := exists_holderOnWith_quadratic_sum_of_contDiffOn_coefficients
      (isCompact_closedBall (0 : V) ρ) hU hα hzH' (hzU.mono_left hclosed) (hA k) hGH
    refine ⟨K, ?_⟩
    intro x hx y hy
    simpa only [Fk, edist_neg_neg] using hK x hx y hy
  choose KF hKF using hFH
  have hFLp (k : ι) : MemLp (Fk k) 2 (volume.restrict (ball (0 : V) ρ)) := by
    let : IsFiniteMeasure (volume.restrict (ball (0 : V) ρ)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have hc := (hKF k).continuousOn hα
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : V) ρ).exists_bound_of_continuousOn hc
    apply MemLp.of_bound
      ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) B
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hB x (ball_subset_closedBall hx)
  let hzρ (i : ι) := (hz i).restrict isOpen_ball hball
  have hGρ (i : ι) : G i =ᵐ[volume.restrict (ball (0 : V) ρ)] (hzρ i).weakGrad :=
    ae_restrict_of_ae_restrict_of_subset hball (hGeq i)
  have hdivF (k : ι) : DeGiorgi.HasWeakDiv (Fk k) (hzρ k).weakGrad (ball (0 : V) ρ) := by
    apply ((hdiv k).restrict hball).congr_ae _ EventuallyEq.rfl
    filter_upwards [ae_all_iff.mpr hGρ] with x hx
    simp only [Fk, hx]
    rfl
  have hzHs (k : ι) : ∃ K : ℝ≥0, HolderOnWith K α (fun x => z x k) (closedBall (0 : V) ρ) := by
    have hzk : ContDiffOn ℝ 1 (fun x => z x k) (closedBall (0 : V) ρ) :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn (hz1.mono hclosed)
    obtain ⟨K, hK⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
      (isCompact_closedBall (0 : V) ρ) (convex_closedBall _ _) hzk hα1.le
    exact ⟨K, HolderWith.restrict_iff.mp hK⟩
  choose Ku hKu using hzHs
  have hsub : closedBall (0 : V) (ρ / 2) ⊆ ball 0 ρ := closedBall_subset_ball (half_lt_self hρ)
  have hsubc : closedBall (0 : V) (ρ / 2) ⊆ closedBall 0 ρ := hsub.trans ball_subset_closedBall
  have hresult (k : ι) : ∃ K : ℝ≥0, ContDiffOn ℝ 2 (fun x => z x k) (ball (0 : V) (ρ / 4)) ∧
      HolderOnWith K α (iteratedFDeriv ℝ 2 (fun x => z x k)) (ball (0 : V) (ρ / 4)) := by
    have h := exists_holder_iteratedFDeriv_two_of_holder_weak_laplacian_on_ball
      isOpen_ball (hzρ k) (hFLp k) (hdivF k) (hGρ k) (half_pos hρ) hsub hα hα1
      ((hKu k).mono hsubc) ((hKF k).mono hsubc) (fun j => (hGH k j).mono hsubc)
    simpa only [show ρ / 2 / 2 = ρ / 4 by ring] using h
  choose K hK2 hKH using hresult
  have hz2 : ContDiffOn ℝ 2 z (ball (0 : V) (ρ / 4)) := contDiffOn_piLp' 2 hK2
  obtain ⟨KH, hHess⟩ := exists_holderOnWith_iteratedFDeriv_of_components isOpen_ball hz2
    (fun k => ⟨K k, hKH k⟩)
  exact ⟨ρ / 4, by positivity, by dsimp only [ρ]; linarith, hz2, KH, hHess⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end

section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Analysis.Schauder
open scoped Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem contDiffOn_quadratic_firstJet_source
    {U : Set F} (A : ι → ι → ι → F → ℝ)
    (hA : ∀ k i j, ContDiffOn ℝ ∞ (A k i j) U) :
    ContDiffOn ℝ ∞ (fun q : V × F × (V →L[ℝ] F) =>
      (WithLp.toLp 2 (fun k => -(∑ j : Fin d, ∑ i, ∑ l,
        A k i l q.2.1 * (q.2.2 (EuclideanSpace.single j 1)) i *
          (q.2.2 (EuclideanSpace.single j 1)) l)) : F)) (univ ×ˢ U ×ˢ univ) := by
  apply contDiffOn_piLp' 2
  intro k
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro j hj
  apply ContDiffOn.sum
  intro i hi
  apply ContDiffOn.sum
  intro l hl
  have hcoeff : ContDiffOn ℝ ∞ (fun q : V × F × (V →L[ℝ] F) => A k i l q.2.1)
      (univ ×ˢ U ×ˢ univ) :=
    (hA k i l).comp (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _))
      (fun q hq => hq.2.1)
  have hcol (a : ι) : ContDiff ℝ ∞ (fun q : V × F × (V →L[ℝ] F) =>
      (q.2.2 (EuclideanSpace.single j 1)) a) :=
    (contDiff_piLp_apply (p := 2) (i := a)).comp
      ((contDiff_snd.comp contDiff_snd).clm_apply contDiff_const)
  exact (hcoeff.mul (hcol i).contDiffOn).mul (hcol l).contDiffOn

theorem exists_contDiffOn_of_quadratic_weak_system
    {z : V → F} {R : ℝ} (hR : 0 < R)
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hz1 : ContDiffOn ℝ 1 z (ball (0 : V) R))
    {G : ι → V → V} (hGeq : ∀ i, G i =ᵐ[volume.restrict (ball (0 : V) R)] (hz i).weakGrad)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i)
    (hHolder : ∀ i, ∀ x ∈ ball (0 : V) R, ∀ y ∈ ball (0 : V) R,
      ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ (α : ℝ))
    {U : Set F} (hU : IsOpen U) (hzU : MapsTo z (ball (0 : V) R) U)
    (A : ι → ι → ι → F → ℝ) (hA : ∀ k i j, ContDiffOn ℝ ∞ (A k i j) U)
    (hdiv : ∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin d, ∑ i, ∑ l,
      A k i l (z x) * (hz i).weakGrad x j * (hz l).weakGrad x j))
        (hz k).weakGrad (ball (0 : V) R)) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ ∞ z (ball (0 : V) r) := by
  obtain ⟨r₀, hr₀, hr₀R, hz2, K, hHess⟩ := exists_contDiffOn_two_of_quadratic_weak_system
    hR hz hz1 hGeq hα hα1 C hC hHolder hU hzU A (fun k i j => (hA k i j).of_le (by simp)) hdiv
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hrr₀ : r < r₀ := half_lt_self hr₀
  have hrR : r < R := hrr₀.trans hr₀R
  have hsub : ball (0 : V) r ⊆ ball 0 R := ball_subset_ball hrR.le
  have hsub₀ : ball (0 : V) r ⊆ ball 0 r₀ := ball_subset_ball hrr₀.le
  let S (q : V × F × (V →L[ℝ] F)) : F := WithLp.toLp 2 (fun k => -(∑ j : Fin d,
    ∑ i, ∑ l, A k i l q.2.1 * (q.2.2 (EuclideanSpace.single j 1)) i *
      (q.2.2 (EuclideanSpace.single j 1)) l))
  let T : Set (V × F × (V →L[ℝ] F)) := univ ×ˢ U ×ˢ univ
  have hT : IsOpen T := isOpen_univ.prod (hU.prod isOpen_univ)
  have hzT : MapsTo (fun x => (x, z x, fderiv ℝ z x)) (ball (0 : V) r) T :=
    fun x hx => ⟨mem_univ _, hzU (hsub hx), mem_univ _⟩
  have hpartial (k : ι) : (hz k).weakGrad =ᵐ[volume.restrict (ball (0 : V) r)]
      DeGiorgi.smoothGradField (fun x => z x k) := by
    have hzk : ContDiffOn ℝ 1 (fun x => z x k) (ball (0 : V) R) :=
      (contDiff_piLp_apply (p := 2) (i := k)).comp_contDiffOn hz1
    exact (hz k).weakGrad_ae_eq_smoothGradField_on_ball (by norm_num) isOpen_ball hzk
      (closedBall_subset_ball hrR)
  have hcolumn (k : ι) (x : V) (hx : x ∈ ball (0 : V) r) (j : Fin d) :
      DeGiorgi.smoothGradField (fun y => z y k) x j =
        (fderiv ℝ z x (EuclideanSpace.single j 1)) k := by
    let L : F →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) k
    have hd := L.hasFDerivAt.comp x
      ((hz1.contDiffAt (isOpen_ball.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ (L ∘ z) x (EuclideanSpace.single j 1) = _
    rw [hd.fderiv]
    rfl
  have hdivS (k : ι) : DeGiorgi.HasWeakDiv (fun x => S (x, z x, fderiv ℝ z x) k)
      (DeGiorgi.smoothGradField (fun x => z x k)) (ball (0 : V) r) := by
    apply ((hdiv k).restrict hsub).congr_ae _ (hpartial k)
    filter_upwards [ae_all_iff.mpr hpartial, ae_restrict_mem measurableSet_ball] with x hx hxB
    change -(∑ j : Fin d, ∑ i, ∑ l,
      A k i l (z x) * (hz i).weakGrad x j * (hz l).weakGrad x j) = S (x, z x, fderiv ℝ z x) k
    simp only [S, hx, hcolumn _ x hxB]
  refine ⟨r, hr, hrR, ?_⟩
  exact contDiffOn_of_semilinear_weak_laplacian (hz2.mono hsub₀) hα hα1 (hHess.mono hsub₀)
    hT hzT (contDiffOn_quadratic_firstJet_source A hA) hdivS

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/System/QuadraticRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/ChartEquation.lean ======
section


section

noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

theorem exists_weak_chart_equation_of_centered_metric_variation
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (y₀ : F)
    {c : V} {r : ℝ} {z : V → F}
    (hzc : ContinuousOn z (Metric.closedBall c r))
    (hzmap : MapsTo (fun x => z x + y₀) (Metric.closedBall c r)
      (chartTargetEuclid (I := 𝓘(ℝ, E)) p))
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (Metric.ball c r))
    (hEL :
      let Ψc : F → M := fun y =>
        (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + y₀))
      let Bc := pullbackMetricCoefficients g Ψc
      ∀ φ : V → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball c r →
        (∫ x in Metric.ball c r, ∑ j : Fin 2,
          ((fderiv ℝ Bc (z x) (φ x))
              (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j) +
            2 * Bc (z x) (DeGiorgi.weakGradientColumn hz x j)
              (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0) :
    ∃ hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => (z x + y₀) i) (Metric.ball c r),
      (∀ i, (hw i).weakGrad = (hz i).weakGrad) ∧
      (∀ k, IntegrableOn (fun x => ∑ j : Fin 2, ∑ a, ∑ b,
        chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x + y₀)) *
          (DeGiorgi.weakGradientColumn hz x j) a *
          (DeGiorgi.weakGradientColumn hz x j) b) (Metric.ball c r)) ∧
      ∀ k (ζ : V → ℝ), ContDiff ℝ ∞ ζ → tsupport ζ ⊆ Metric.ball c r →
        (∫ x in Metric.ball c r, ∑ j : Fin 2,
          (DeGiorgi.weakGradientColumn hz x j) k *
            fderiv ℝ ζ x (EuclideanSpace.single j 1)) =
          ∫ x in Metric.ball c r, ζ x * (∑ j : Fin 2, ∑ a, ∑ b,
            chartChristoffel g p a b k ((toEuclidean (E := E)).symm (z x + y₀)) *
              (DeGiorgi.weakGradientColumn hz x j) a *
              (DeGiorgi.weakGradientColumn hz x j) b) := by
  let U := chartTargetEuclid (I := 𝓘(ℝ, E)) p
  let Ψ : F → M := fun y =>
    (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)
  let Ψc : F → M := fun y => Ψ (y + y₀)
  let B := pullbackMetricCoefficients g Ψ
  let Bc := pullbackMetricCoefficients g Ψc
  have hU : IsOpen U := chartTargetEuclid_isOpen p
  have hΨ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ Ψ U := contMDiffOn_chart_symm p
  have hcoeff (y : F) (hy : y + y₀ ∈ U) : Bc y = B (y + y₀) := by
    ext ξ η
    have h := pullbackMetricCoefficients_fderiv_of_eventuallyEq
      (f := fun q : F => q + y₀) (ψ := Ψ) (r := Ψc) (x := y) g
      (by fun_prop) ((hΨ.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (Eventually.of_forall fun _ => rfl) ξ η
    simpa only [fderiv_add_const, fderiv_fun_id, ContinuousLinearMap.id_apply] using h.symm
  have hder (x : V) (hx : x ∈ Metric.ball c r) :
      fderiv ℝ Bc (z x) = fderiv ℝ B (z x + y₀) := by
    have hnear : Bc =ᶠ[𝓝 (z x)] (fun y => B (y + y₀)) := by
      filter_upwards [((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (hzmap (Metric.ball_subset_closedBall hx))))] with y hy
      exact hcoeff y hy
    rw [hnear.fderiv_eq]
    exact fderiv_comp_add_right (𝕜 := ℝ) (f := B) (x := z x) y₀
  let : IsFiniteMeasure (volume.restrict (Metric.ball c r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hw, hgrad⟩ :=
    Analysis.Sobolev.Euclidean.exists_memW1pWitness_add_const Metric.isOpen_ball hz y₀
  have hcolumns (x : V) (j : Fin 2) :
      DeGiorgi.weakGradientColumn hw x j = DeGiorgi.weakGradientColumn hz x j := by
    unfold DeGiorgi.weakGradientColumn
    simp only [hgrad]
  have hELw : ∀ φ : V → F, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball c r →
      (∫ x in Metric.ball c r, ∑ j : Fin 2,
        ((fderiv ℝ B (z x + y₀) (φ x))
            (DeGiorgi.weakGradientColumn hw x j) (DeGiorgi.weakGradientColumn hw x j) +
          2 * B (z x + y₀) (DeGiorgi.weakGradientColumn hw x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
    intro φ hφ hφsupp
    have h := hEL φ hφ hφsupp
    change (∫ x in Metric.ball c r, ∑ j : Fin 2,
      ((fderiv ℝ Bc (z x) (φ x))
          (DeGiorgi.weakGradientColumn hz x j) (DeGiorgi.weakGradientColumn hz x j) +
        2 * Bc (z x) (DeGiorgi.weakGradientColumn hz x j)
          (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 at h
    refine (integral_congr_ae ?_).trans h
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [hcolumns, hder x hx, hcoeff (z x) (hzmap (Metric.ball_subset_closedBall hx))]
  have hwc : ContinuousOn (fun x => z x + y₀) (Metric.closedBall c r) :=
    hzc.add continuousOn_const
  refine ⟨hw, hgrad, ?_, ?_⟩
  · intro k
    simpa only [hcolumns] using
      integrable_christoffel_weakGradientColumn_sum g p hwc hzmap hw k
  · intro k ζ hζ hζsupp
    simpa only [hcolumns] using
      integral_weak_chart_gradient_test_eq_integral_christoffel g p hwc hzmap hw hELw k hζ hζsupp

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/ChartEquation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/ConvexBounds.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.Geometry

variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_pullback_metric_bounds_on_convex_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞) (L : F ≃L[ℝ] E)
    {K : Set F} (hK : IsCompact K) (hKconv : Convex ℝ K) (hKsource : MapsTo L K Φ.source) :
    let ψ := fun y => Φ (L y)
    let B := pullbackMetricCoefficients g ψ
    ∃ lam : ℝ, ∃ C : ℝ≥0, 0 < lam ∧
      (∀ y ∈ K, ∀ ξ, lam * ‖ξ‖ ^ 2 ≤ B y ξ ξ) ∧ LipschitzOnWith C B K := by
  let ψ := fun y => Φ (L y)
  let U := L ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage L.continuous
  have hψ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ U :=
    Φ.contMDiffOn_toFun.comp L.contDiff.contMDiff.contMDiffOn (fun _ hy => hy)
  have hinj (y : F) (hy : y ∈ K) : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ψ y) := by
    have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ψ y :=
      (L.toDiffeomorph.isLocalDiffeomorph y).comp 𝓘(ℝ, E) M
        (Φ.isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (hKsource hy))
    exact (hlocal.mfderivToContinuousLinearEquiv (by simp)).injective
  obtain ⟨lam, _, hlam, _, hbound⟩ := exists_compact_source_metric_ellipticity g hU
    (hψ.of_le (by simp)) hK hKsource hinj
  have hB := (contDiffOn_pullback_metric_coefficients g hU hψ).mono hKsource
  obtain ⟨C, hC⟩ := hB.exists_lipschitzOnWith (by simp) hKconv hK
  exact ⟨lam, C, hlam, fun y hy ξ => (hbound y hy ξ).1, hC⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/ConvexBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/ChartRegularity.lean ======
section


section

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_contDiffOn_one_of_chart_metric_minimality
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hKsource : MapsTo L.symm (closedBall (0 : EuclideanSpace ℝ (Fin m)) a) Φ.source)
    {z : V → EuclideanSpace ℝ (Fin m)}
    (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R)) (hz0 : z 0 = 0)
    (hzrange : MapsTo z (ball (0 : V) R) (closedBall (0 : EuclideanSpace ℝ (Fin m)) a))
    (hmin : let ψ := fun y => Φ (L.symm y)
      ∀ s : ℝ, 0 < s → s < R → ∀ q : V → EuclideanSpace ℝ (Fin m),
        ∀ hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball (0 : V) s),
        (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball (0 : V) s)) →
        (∀ᵐ x ∂volume.restrict (ball (0 : V) s), q x ∈ closedBall 0 a) →
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : V) s,
          pullbackMetricCoefficients g ψ (z x)
            (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
          (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : V) s,
            pullbackMetricCoefficients g ψ (q x)
              (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ 1 z (ball (0 : V) r) ∧
      ∃ (G : Fin m → V → V) (C : Fin m → ℝ),
        (∀ i, 0 ≤ C i) ∧
        (∀ i, G i =ᵐ[volume.restrict (ball (0 : V) r)] (hz i).weakGrad) ∧
        (∀ i, ∀ x ∈ ball (0 : V) r, HasFDerivAt (fun y => z y i) (innerSL ℝ (G i x)) x) ∧
        ∀ i, ∀ x ∈ ball (0 : V) r, ∀ y ∈ ball (0 : V) r,
          ‖G i x - G i y‖ ≤ C i * ‖x - y‖ ^ ((1 : ℝ) / 8) := by
  let ψ := fun y => Φ (L.symm y)
  let B := pullbackMetricCoefficients g ψ
  have hK := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) a
  obtain ⟨lam, C, hlam, hcoerce, hBLip⟩ := exists_pullback_metric_bounds_on_convex_chart
    g Φ L.symm hK (convex_closedBall 0 a) hKsource
  have hzK : ∀ᵐ x ∂volume.restrict (ball (0 : V) R), z x ∈ closedBall 0 a := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hzrange hx
  exact exists_contDiffOn_one_of_continuous_metric_minimizer hR ha hz hzc hz0 B hBLip
    (fun y _ v w => g.symm _ _ _) hlam hcoerce
    (fun c s hs hcs q hq hqz hqK =>
      quadratic_weakGrad_energy_le_on_subball_of_concentric_minimality
        hz hK hzK B hBLip.continuousOn hmin hs hcs q hq hqz hqK)

end DifferentialGeometry.Geometry

end

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_centered_chart_of_local_minimality
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p : M) (y₀ : H)
    (Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E M ∞)
    (hΦ : ∀ y : H, Φ ((toEuclidean (E := E)).symm y) =
      (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + y₀)))
    {R a : ℝ} (hR : 0 < R) (ha : 0 < a)
    (hKsource : MapsTo (toEuclidean (E := E)).symm (closedBall (0 : H) a) Φ.source)
    {z : V → H} (hz : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => z x i) (ball (0 : V) R))
    (hzc : ContinuousOn z (ball (0 : V) R)) (hz0 : z 0 = 0)
    (hzrange : MapsTo z (ball (0 : V) R) (ball (0 : H) a))
    (hmap : MapsTo (fun x => z x + y₀) (ball (0 : V) R)
      (chartTargetEuclid (I := 𝓘(ℝ, E)) p))
    (hmin : let ψ := fun y => Φ ((toEuclidean (E := E)).symm y)
      ∀ s : ℝ, 0 < s → s < R → ∀ q : V → H,
        ∀ hq : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => q x i) (ball (0 : V) s),
        (∀ i, DeGiorgi.MemW01p 2 (fun x => q x i - z x i) (ball (0 : V) s)) →
        (∀ᵐ x ∂volume.restrict (ball (0 : V) s), q x ∈ closedBall (0 : H) a) →
        (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : V) s,
          pullbackMetricCoefficients g ψ (z x)
            (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hz i).weakGrad x j))) ≤
          (1 / 2 : ℝ) * (∑ j : Fin 2, ∫ x in ball (0 : V) s,
            pullbackMetricCoefficients g ψ (q x)
              (WithLp.toLp 2 (fun i => (hq i).weakGrad x j))
              (WithLp.toLp 2 (fun i => (hq i).weakGrad x j)))) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ContDiffOn ℝ ∞ z (ball (0 : V) r) ∧
      (∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
        chartChristoffel g p i l k ((toEuclidean (E := E)).symm (z x + y₀)) *
          (hz i).weakGrad x j * (hz l).weakGrad x j)) (hz k).weakGrad (ball (0 : V) r)) := by
  let ψ : H → M := fun y => Φ ((toEuclidean (E := E)).symm y)
  let Ψc : H → M := fun y =>
    (extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm (y + y₀))
  have hψeq : ψ = Ψc := funext hΦ
  let U := (toEuclidean (E := E)).symm ⁻¹' Φ.source
  have hU : IsOpen U := Φ.open_source.preimage (toEuclidean (E := E)).symm.continuous
  have hψ : ContMDiffOn 𝓘(ℝ, H) 𝓘(ℝ, E) ∞ ψ U :=
    Φ.contMDiffOn_toFun.comp (toEuclidean (E := E)).symm.contDiff.contMDiff.contMDiffOn
      (fun _ hy => hy)
  let B := pullbackMetricCoefficients g ψ
  have hB : ContDiffOn ℝ 1 B U :=
    (contDiffOn_pullback_metric_coefficients g hU hψ).of_le (by simp)
  obtain ⟨r₀, hr₀, hr₀R, hz1, G, C, hC, hG, _, hHolder⟩ :=
    exists_contDiffOn_one_of_chart_metric_minimality g Φ (toEuclidean (E := E)) hR ha
      hKsource hz hzc hz0 (fun x hx => ball_subset_closedBall (hzrange hx)) hmin
  let s := r₀ / 2
  have hs : 0 < s := half_pos hr₀
  have hsr₀ : s < r₀ := half_lt_self hr₀
  have hsR : s < R := hsr₀.trans hr₀R
  have hclosed : closedBall (0 : V) s ⊆ ball 0 R := closedBall_subset_ball hsR
  have hsub : ball (0 : V) s ⊆ ball 0 R := ball_subset_ball hsR.le
  have hsub₀ : ball (0 : V) s ⊆ ball 0 r₀ := ball_subset_ball hsr₀.le
  let hzs (i : Fin (Module.finrank ℝ E)) := (hz i).restrict isOpen_ball hsub
  have hEL : ∀ φ : V → H, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball (0 : V) s →
      (∫ x in ball (0 : V) s, ∑ j : Fin 2,
        ((fderiv ℝ (pullbackMetricCoefficients g Ψc) (z x) (φ x))
            (DeGiorgi.weakGradientColumn hzs x j) (DeGiorgi.weakGradientColumn hzs x j) +
          2 * pullbackMetricCoefficients g Ψc (z x) (DeGiorgi.weakGradientColumn hzs x j)
            (fderiv ℝ φ x (EuclideanSpace.single j 1)))) = 0 := by
    intro φ hφ hφsupp
    have h := Analysis.Sobolev.integral_metric_energy_variation_eq_zero_of_ball_minimality
      hz hzc hzrange hU hKsource B hB (fun y _ v w => g.symm _ _ _)
      hmin hs hsR hφ hφsupp
    simpa only [B, hψeq, hzs, DeGiorgi.MemW1pWitness.restrict, DeGiorgi.weakGradientColumn] using h
  obtain ⟨_, _, _, hPDE⟩ := exists_weak_chart_equation_of_centered_metric_variation g p y₀
    (hzc.mono hclosed) (hmap.mono_left hclosed) hzs hEL
  let A (k i l : Fin (Module.finrank ℝ E)) (y : H) :=
    chartChristoffel g p i l k ((toEuclidean (E := E)).symm (y + y₀))
  let W := (fun y : H => y + y₀) ⁻¹' chartTargetEuclid (I := 𝓘(ℝ, E)) p
  have hW : IsOpen W := (chartTargetEuclid_isOpen p).preimage (continuous_id.add continuous_const)
  have hA (k i l : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞ (A k i l) W := by
    have hh := chartChristoffel_contDiffOn_interior g p i l k
    have ht : ContDiffOn ℝ ∞ (chartChristoffel g p i l k) (extChartAt 𝓘(ℝ, E) p).target := by
      simpa only [(isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).interior_eq] using hh
    exact ht.comp ((toEuclidean (E := E)).symm.contDiff.comp
      (contDiff_id.add contDiff_const)).contDiffOn
      (fun y hy => toEuclidean_symm_mem_target hy)
  have hdiv (k : Fin (Module.finrank ℝ E)) : DeGiorgi.HasWeakDiv
      (fun x => -(∑ j : Fin 2, ∑ i, ∑ l, A k i l (z x) *
        (hzs i).weakGrad x j * (hzs l).weakGrad x j)) (hzs k).weakGrad (ball (0 : V) s) := by
    intro φ hφ hφc hφsupp
    have h := hPDE k φ hφ hφsupp
    simp only [neg_mul, integral_neg, neg_neg]
    simpa only [DeGiorgi.weakGradientColumn, PiLp.toLp_apply, mul_comm, A] using h
  have hGeq (i : Fin (Module.finrank ℝ E)) :
      G i =ᵐ[volume.restrict (ball (0 : V) s)] (hzs i).weakGrad :=
    ae_restrict_of_ae_restrict_of_subset hsub₀ (hG i)
  obtain ⟨r, hr, hrs, hzsm⟩ := exists_contDiffOn_of_quadratic_weak_system hs hzs
    (hz1.mono hsub₀) hGeq (by norm_num : (0 : ℝ≥0) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ≥0) < 1) C hC
    (fun i x hx y hy => by
      norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      exact hHolder i x (hsub₀ hx) y (hsub₀ hy))
    hW (hmap.mono_left hsub) A hA hdiv
  refine ⟨r, hr, hrs.trans hsR, hzsm, ?_⟩
  intro k
  exact (hdiv k).restrict (ball_subset_ball hrs.le)

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/ChartRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactHarmonicMap.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]
local notation "D" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_canonical_chart_of_continuous_component_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M)))
    (b : D) (hb : ‖b‖ < 1) :
    let e := Complex.orthonormalBasisOneI.repr.symm
    let p : M := V (e b)
    let w : D → H := fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (V (e (b + x)) : M))
    ∃ r : ℝ, 0 < r ∧ ‖b‖ + r < 1 ∧
      MapsTo (fun x => (V (e (b + x)) : M)) (ball (0 : D) r) (extChartAt 𝓘(ℝ, E) p).source ∧
      ContDiffOn ℝ ∞ w (ball (0 : D) r) ∧
      ∃ hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : D) r),
        ∀ k, DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
          chartChristoffel g p i l k ((toEuclidean (E := E)).symm (w x)) *
            (hw i).weakGrad x j * (hw l).weakGrad x j)) (hw k).weakGrad (ball (0 : D) r) := by
  classical
  let e := Complex.orthonormalBasisOneI.repr.symm
  let p : M := V (e b)
  let c := extChartAtPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  let L := toEuclidean (E := E)
  let y₀ : H := L (c p)
  let T := translateDiffeomorph (c p)
  let Φ := T.toPartialDiffeomorph.trans c.symm
  have hc : p ∈ c.source := mem_extChartAt_source p
  have hT0 : T 0 = c p := by change (0 : E) + c p = c p; exact zero_add _
  have hΦsource : (0 : E) ∈ Φ.source := by
    refine ⟨mem_univ _, ?_⟩
    change T 0 ∈ c.target
    rw [hT0]
    exact c.toOpenPartialHomeomorph.map_source hc
  have hΦcenter : Φ 0 = p := by
    change c.symm (T 0) = p
    rw [hT0]
    exact c.toOpenPartialHomeomorph.left_inv hc
  have hΦeq (y : H) : Φ (L.symm y) = (extChartAt 𝓘(ℝ, E) p).symm (L.symm (y + y₀)) := by
    change c.symm (L.symm y + c p) = c.symm (L.symm (y + L (c p)))
    rw [map_add, L.symm_apply_apply]
  obtain ⟨a, R, ha, hR, hbR, hKsource, hzrange, hz, hminz⟩ :=
    exists_local_chart_minimality_in_centered_chart_of_component_limit
      g L γ u hu hmin V hV hae b hb Φ hΦsource hΦcenter
  let z : D → H := fun x => L (Φ.symm (V (e (b + x)) : M))
  let w : D → H := fun x => L (extChartAt 𝓘(ℝ, E) p (V (e (b + x)) : M))
  have hwz (x : D) : w x = z x + y₀ := by
    change L (c (V (e (b + x)) : M)) =
      L ((c (V (e (b + x)) : M)) + -(c p)) + L (c p)
    rw [L.map_add, L.map_neg]
    abel
  have hz0 : z 0 = 0 := by
    have hi : Φ.symm (Φ 0) = 0 := Φ.toOpenPartialHomeomorph.left_inv hΦsource
    change L (Φ.symm (V (e (b + 0)) : M)) = 0
    rw [add_zero]
    change L (Φ.symm p) = 0
    rw [← hΦcenter, hi, map_zero]
  have hmap (x) (hx : x ∈ ball (0 : D) R) : e (b + x) ∈ ball (0 : ℂ) 1 := by
    apply mem_ball_zero_iff.mpr
    rw [e.norm_map]
    have hn := norm_add_le b x
    have hxnorm := mem_ball_zero_iff.mp hx
    linarith
  have hUc : ContinuousOn (fun x => (V (e (b + x)) : M)) (ball (0 : D) R) :=
    continuous_subtype_val.comp_continuousOn
      (hV.comp (e.continuous.comp (continuous_const.add continuous_id)).continuousOn hmap)
  have hnear : {x : D | (V (e (b + x)) : M) ∈ c.source} ∈ 𝓝 0 := by
    have hh := (hUc.continuousAt (ball_mem_nhds _ hR)).preimage_mem_nhds
      (c.open_source.mem_nhds (by simpa only [add_zero] using hc))
    exact hh
  obtain ⟨r₀, hr₀, hr₀map⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let R₁ := min r₀ (R / 2)
  have hR₁ : 0 < R₁ := lt_min hr₀ (half_pos hR)
  have hR₁R : R₁ < R := (min_le_right _ _).trans_lt (half_lt_self hR)
  have hsub : ball (0 : D) R₁ ⊆ ball 0 R := ball_subset_ball hR₁R.le
  have hsource (x) (hx : x ∈ ball (0 : D) R₁) : (V (e (b + x)) : M) ∈ c.source :=
    hr₀map (closedBall_subset_closedBall (min_le_left _ _) (ball_subset_closedBall hx))
  have htarget (x) (hx : x ∈ ball (0 : D) R₁) : (V (e (b + x)) : M) ∈ Φ.target := by
    change (V (e (b + x)) : M) ∈
      c.symm.toOpenPartialHomeomorph.symm.symm.target ∩
        c.symm.toOpenPartialHomeomorph.symm.symm.symm ⁻¹' T.toPartialDiffeomorph.target
    exact ⟨hsource x hx, mem_univ _⟩
  have hzc : ContinuousOn z (ball (0 : D) R₁) :=
    L.continuous.comp_continuousOn (Φ.contMDiffOn_invFun.continuousOn.comp
      (hUc.mono hsub) htarget)
  have hwmap (x) (hx : x ∈ ball (0 : D) R₁) : z x + y₀ ∈ chartTargetEuclid (I := 𝓘(ℝ, E)) p := by
    rw [← hwz x]
    exact ⟨_, c.toOpenPartialHomeomorph.map_source (hsource x hx), rfl⟩
  let hz₁ (i : Fin (Module.finrank ℝ E)) := (hz i).restrict isOpen_ball hsub
  obtain ⟨r, hr, hrR₁, hzsm, hdiv⟩ := exists_smooth_centered_chart_of_local_minimality g p y₀ Φ hΦeq
    hR₁ ha hKsource hz₁ hzc hz0 (hzrange.mono_left hsub) hwmap
    (fun s hs hsR q hq hqz hqK => hminz s hs (hsR.trans hR₁R) q hq hqz hqK)
  have hrr : ball (0 : D) r ⊆ ball 0 R₁ := ball_subset_ball hrR₁.le
  let hzr (i : Fin (Module.finrank ℝ E)) := (hz₁ i).restrict isOpen_ball hrr
  let : IsFiniteMeasure (volume.restrict (ball (0 : D) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨hw₀, hgrad⟩ := exists_memW1pWitness_add_const isOpen_ball hzr y₀
  have heq : (fun x => z x + y₀) = w := funext fun x => (hwz x).symm
  let hw (i : Fin (Module.finrank ℝ E)) := (hw₀ i).congr
    (Eventually.of_forall fun x => congrArg (fun y : H => y i) (congrFun heq x))
  have hwsm : ContDiffOn ℝ ∞ w (ball (0 : D) r) := by
    rw [← heq]
    exact hzsm.add contDiffOn_const
  refine ⟨r, hr, by linarith, fun x hx => hsource x (hrr hx), hwsm, hw, ?_⟩
  intro k
  have hg (i : Fin (Module.finrank ℝ E)) : (hw i).weakGrad = (hz₁ i).weakGrad := hgrad i
  change DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
    chartChristoffel g p i l k (L.symm (w x)) *
      (hw i).weakGrad x j * (hw l).weakGrad x j)) (hw k).weakGrad (ball (0 : D) r)
  have hdiv' : DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
    chartChristoffel g p i l k (L.symm (z x + y₀)) *
      (hz₁ i).weakGrad x j * (hz₁ l).weakGrad x j)) (hz₁ k).weakGrad (ball (0 : D) r) := hdiv k
  simpa only [hg, hwz] using hdiv'

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem contMDiffOn_of_continuous_component_minimizing_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M))) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun y => (V y : M)) (ball (0 : ℂ) 1) := by
  intro y hy
  let e := Complex.orthonormalBasisOneI.repr.symm
  let b := e.symm y
  have hb : ‖b‖ < 1 := by
    simpa only [b, e.symm.norm_map] using mem_ball_zero_iff.mp hy
  obtain ⟨r, hr, _, _, hw, _⟩ :=
    exists_smooth_canonical_chart_of_continuous_component_limit g γ u hu hmin V hV hae b hb
  let p : M := V y
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (V (e (b + x)) : M))
  have hw0 : ContDiffAt ℝ ∞ w 0 := by
    have h := hw.contDiffAt (ball_mem_nhds _ hr)
    change ContDiffAt ℝ ∞ (fun x => toEuclidean
      (extChartAt 𝓘(ℝ, E) (V (e b) : M) (V (e (b + x)) : M))) 0 at h
    have he : e b = y := e.apply_symm_apply y
    rw [he] at h
    exact h
  let a : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => e.symm z - b
  have ha : ContDiffAt ℝ ∞ a y :=
    (e.symm.contDiff.sub contDiff_const).contDiffAt
  have hay : a y = 0 := sub_self _
  have hcomp : ContDiffAt ℝ ∞ (w ∘ a) y :=
    (hay.symm ▸ hw0).comp y ha
  have hfun : w ∘ a = fun z => toEuclidean (extChartAt 𝓘(ℝ, E) p (V z : M)) := by
    funext z
    simp only [Function.comp_apply, w, a, add_sub_cancel, e.apply_symm_apply]
  rw [hfun] at hcomp
  have hchart : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (extChartAt 𝓘(ℝ, E) p ∘ fun z => (V z : M)) y := by
    have h := (toEuclidean (E := E)).symm.contDiff.contDiffAt.comp y hcomp
    have heq : ((toEuclidean (E := E)).symm ∘
        fun z => toEuclidean (extChartAt 𝓘(ℝ, E) p (V z : M))) =
        extChartAt 𝓘(ℝ, E) p ∘ fun z => (V z : M) := by
      funext z
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rw [heq] at h
    exact h.contMDiffAt
  have hcont : ContinuousAt (fun z => (V z : M)) y :=
    continuous_subtype_val.continuousAt.comp (hV.continuousAt (isOpen_ball.mem_nhds hy))
  exact (contMDiffAt_iff_target.mpr ⟨hcont, hchart⟩).contMDiffWithinAt

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem diskMapTension_eq_zero_of_continuous_component_minimizing_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hV : ContinuousOn V (ball (0 : ℂ) 1))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M))) :
    ∀ y ∈ ball (0 : ℂ) 1, diskMapTension g (fun x => (V x : M)) y = 0 := by
  have hsm := contMDiffOn_of_continuous_component_minimizing_limit g γ u hu hmin V hV hae
  intro y hy
  let e := Complex.orthonormalBasisOneI.repr.symm
  let b := e.symm y
  have hb : ‖b‖ < 1 := by
    simpa only [b, e.symm.norm_map] using mem_ball_zero_iff.mp hy
  obtain ⟨r, hr, _, hsource, hwsm, hw, hPDE⟩ :=
    exists_smooth_canonical_chart_of_continuous_component_limit g γ u hu hmin V hV hae b hb
  have hU : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 (fun x => (V x : M)) y :=
    (hsm.contMDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_cast)
  have heq (x : EuclideanSpace ℝ (Fin 2)) : e (b + x) = y + e x := by
    rw [map_add]
    change e (e.symm y) + e x = y + e x
    rw [e.apply_symm_apply]
  have heby : e b = y := e.apply_symm_apply y
  let p : M := V y
  have hsrc : MapsTo (fun x : EuclideanSpace ℝ (Fin 2) => (V (y + e x) : M))
      (ball (0 : EuclideanSpace ℝ (Fin 2)) r) (extChartAt 𝓘(ℝ, E) p).source := by
    intro x hx
    have h : (V (e (b + x)) : M) ∈ (extChartAt 𝓘(ℝ, E) (V (e b) : M)).source := hsource hx
    simpa only [heby, heq, p] using h
  have hwsm' : ContDiffOn ℝ 2
      (fun x : EuclideanSpace ℝ (Fin 2) => toEuclidean
        (extChartAt 𝓘(ℝ, E) p (V (y + e x) : M))) (ball 0 r) := by
    have h : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) => toEuclidean
      (extChartAt 𝓘(ℝ, E) (V (e b) : M) (V (e (b + x)) : M))) (ball 0 r) :=
      hwsm.of_le (by norm_cast)
    simpa only [heby, heq, p] using h
  have hfun (i : Fin (Module.finrank ℝ E)) :
      (fun x : EuclideanSpace ℝ (Fin 2) => toEuclidean
        (extChartAt 𝓘(ℝ, E) (V (e b) : M) (V (e (b + x)) : M)) i) =ᵐ[
          volume.restrict (ball (0 : EuclideanSpace ℝ (Fin 2)) r)]
        (fun x => toEuclidean (extChartAt 𝓘(ℝ, E) p (V (y + e x) : M)) i) := by
    filter_upwards [] with x
    rw [heby, heq]
  let hw' (i : Fin (Module.finrank ℝ E)) := (hw i).congr (hfun i)
  apply diskMapTension_eq_zero_of_shifted_chart_weak_divergence g hU hr hsrc hwsm' hw'
  intro k
  have h : DeGiorgi.HasWeakDiv (fun x => -(∑ j : Fin 2, ∑ i, ∑ l,
      chartChristoffel g (V (e b) : M) i l k ((toEuclidean (E := E)).symm
        (toEuclidean (extChartAt 𝓘(ℝ, E) (V (e b) : M) (V (e (b + x)) : M)))) *
        (hw i).weakGrad x j * (hw l).weakGrad x j)) (hw k).weakGrad
          (ball (0 : EuclideanSpace ℝ (Fin 2)) r) := hPDE k
  simpa only [heby, heq, p, hw', DeGiorgi.MemW1pWitness.congr] using h

end DifferentialGeometry.Geometry

end

end

section

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_smooth_harmonic_component_limit_of_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (v : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))
    (hae : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (v y : M))) :
    ∃ V : ℂ → connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0),
      V =ᵐ[volume.restrict (ball (0 : ℂ) 1)] v ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (fun y => (V y : M)) (ball (0 : ℂ) 1) ∧
      ∀ y ∈ ball (0 : ℂ) 1, diskMapTension g (fun x => (V x : M)) y = 0 := by
  obtain ⟨V, hV, hVae⟩ := exists_continuous_component_representative_of_minimizing_sequence
    g hg hregular γ u hu hmin v hae
  have haeV : ∀ᵐ y ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) y) atTop (𝓝 (V y : M)) := by
    filter_upwards [hae, hVae] with y hy hyeq
    rwa [hyeq]
  exact ⟨V, hVae, contMDiffOn_of_continuous_component_minimizing_limit g γ u hu hmin V hV haeV,
    diskMapTension_eq_zero_of_continuous_component_minimizing_limit g γ u hu hmin V hV haeV⟩

end DifferentialGeometry.Geometry

end

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/NoncompactHarmonicMap.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ClosedNoncompactLimit.lean ======
section


noncomputable section

open Set Filter MeasureTheory Metric
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_closed_disk_harmonic_minimizing_limit_energy_le_inf
    {m : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    let b := sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
      weaklyMonotoneDiskCompetitors g γ)
    let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
    ∃ (u : ℕ → C(closedDisk, M)) (v : ℂ → C)
      (q : C(closedDisk, C)) (τ : C(loopCircle, loopCircle)),
      (∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop (𝓝 b) ∧
      (∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
        Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z : M))) ∧
      v =ᵐ[volume.restrict (ball (0 : ℂ) 1)] diskExtension q ∧
      IsWeaklyMonotoneOnce τ ∧ τ 0 = 0 ∧
      τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) ∧
      diskTrace q = (loopInComponent γ).comp τ ∧ DiskSmoothInterior (E := E) q ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        diskMapTension g (diskExtension (Subtype.val ∘ q)) z = 0) ∧
      IntegrableOn (diskMapEnergyDensity g (diskExtension (Subtype.val ∘ q)))
        (closedBall (0 : ℂ) 1) ∧ riemannianDiskEnergy g (Subtype.val ∘ q) ≤ b := by
  classical
  obtain ⟨u₀, hu₀, hanti₀, hmin₀, σ₀, htrace₀, hσ₀, h00, h01, h02,
      φ, v, hφ, _, _, _, _, _, hae, henergy⟩ :=
    exists_normalized_minimizing_component_ae_limit_energy_bound g hg L γ hfinite
  let u₁ := u₀ ∘ φ
  let σ₁ := σ₀ ∘ φ
  have hu₁ (n : ℕ) : u₁ n ∈ weaklyMonotoneDiskCompetitors g γ := hu₀ (φ n)
  have hmin₁ := hmin₀.comp hφ.tendsto_atTop
  obtain ⟨τ, ψ, hψ, hτ, hτ0, hτ1, hτ2, _, hboundary⟩ :=
    exists_subseq_tendsto_diskTrace_of_normalized_energy_bound g γ hγ.embedding u₁
      (fun n => (hu₁ n).2) (fun n => hanti₀ (Nat.zero_le (φ n))) σ₁
      (fun n => hσ₀ (φ n)) (fun n => htrace₀ (φ n))
      (fun n => h00 (φ n)) (fun n => h01 (φ n)) (fun n => h02 (φ n))
  let u := u₁ ∘ ψ
  let σ := σ₁ ∘ ψ
  have hu (n : ℕ) : u n ∈ weaklyMonotoneDiskCompetitors g γ := hu₁ (ψ n)
  have hmin := hmin₁.comp hψ.tendsto_atTop
  have hae' : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (v z : M)) :=
    hae.mono fun z hz => hz.comp hψ.tendsto_atTop
  obtain ⟨V, hVae, hVs, hVharm⟩ :=
    exists_smooth_harmonic_component_limit_of_minimizing_sequence
      g hg hregular γ u hu hmin v hae'
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  have hVsC : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ V (ball (0 : ℂ) 1) :=
    (DifferentialGeometry.Manifold.contMDiffOn_subtypeVal_comp_iff C V _).mp hVs
  have haeV : ∀ᵐ z ∂volume.restrict (ball (0 : ℂ) 1),
      Tendsto (fun n => diskExtension (u n) z) atTop (𝓝 (V z : M)) := by
    filter_upwards [hae', hVae] with z hz hVz
    rwa [hVz]
  have hσ (n : ℕ) : IsWeaklyMonotoneOnce (σ n) := hσ₀ (φ (ψ n))
  have ht (n : ℕ) : diskTrace (u n) = γ.comp (σ n) := htrace₀ (φ (ψ n))
  have hlift (n : ℕ) := (hσ n).exists_monotone_lift_of_three_fixed_points
    (a := 1 / 3) (b := 2 / 3) (by norm_num) (by norm_num) (by norm_num)
    (h00 (φ (ψ n))) (h01 (φ (ψ n))) (h02 (φ (ψ n)))
  choose ζ₀ hζ₀ hζlift hζmono hζinc hζ0 hζ1 hζ2 using hlift
  let ζ (n : ℕ) : CircleDeg1Lift := ⟨⟨ζ₀ n, hζmono n⟩, hζinc n⟩
  have hζ (n : ℕ) : Continuous (ζ n) := hζ₀ n
  have hζtrace (n : ℕ) (t : ℝ) :
      u n (diskBoundary (t : loopCircle)) = γ ((ζ n t : ℝ) : loopCircle) := by
    have hh := congrArg (fun w : freeLoop M => w (t : loopCircle)) (ht n)
    change u n (diskBoundary (t : loopCircle)) = γ (σ n (t : loopCircle)) at hh
    exact hh.trans (congrArg γ (hζlift n t).symm)
  have hthird (n : ℕ) : ζ n (1 / 3 : ℝ) = ζ n 0 + 1 / 3 := by
    change ζ₀ n (1 / 3) = ζ₀ n 0 + 1 / 3
    rw [hζ0 n, hζ1 n, zero_add]
  have htwothird (n : ℕ) : ζ n (2 / 3 : ℝ) = ζ n 0 + 2 / 3 := by
    change ζ₀ n (2 / 3) = ζ₀ n 0 + 2 / 3
    rw [hζ0 n, hζ2 n, zero_add]
  let η : C(loopCircle, C) := (loopInComponent γ).comp τ
  have hboundary' (θ : loopCircle) :
      Tendsto (fun n => u n (diskBoundary θ)) atTop (𝓝 (η θ : M)) :=
    ((continuous_eval_const θ).tendsto _).comp hboundary
  obtain ⟨q, hq, hqtrace, _, _⟩ :=
    exists_closed_disk_component_limit_with_trace_of_minimizing_sequence
      g hg hregular γ hγ u hu hmin ζ hζ hζtrace hthird htwothird V
      hVsC.continuousOn haeV η hboundary'
  have hqV (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : diskExtension q z = V z :=
    (diskExtension_coe q ⟨z, ball_subset_closedBall hz⟩).trans (hq z hz)
  have hqsm : DiskSmoothInterior (E := E) q :=
    hVsC.congr (fun z hz => hqV z hz)
  have hvq : v =ᵐ[volume.restrict (ball (0 : ℂ) 1)] diskExtension q := by
    filter_upwards [hVae, ae_restrict_mem measurableSet_ball] with z hz hzB
    exact hz.symm.trans (hqV z hzB).symm
  obtain ⟨hfiniteq, hle⟩ := henergy q (hqsm.of_le (by simp)) hvq
  have hqh (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
      diskMapTension g (diskExtension (Subtype.val ∘ q)) z = 0 := by
    have hgerm : diskExtension (Subtype.val ∘ q) =ᶠ[𝓝 z] (fun z => (V z : M)) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact congrArg Subtype.val (hqV y hy)
    exact (diskMapTension_congr_of_eventuallyEq g hgerm).trans (hVharm z hz)
  exact ⟨u, v, q, τ, hu, hmin, hae', hvq, hτ, hτ0, hτ1, hτ2, hqtrace,
    hqsm, hqh, hfiniteq, hle⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/ClosedNoncompactLimit.lean ======
