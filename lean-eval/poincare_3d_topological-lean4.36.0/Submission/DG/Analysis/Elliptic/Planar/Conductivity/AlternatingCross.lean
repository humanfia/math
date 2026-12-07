-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceOperator.lean, DifferentialGeometry/Topology/MetricSpace/ClosedBallRelativeDomain.lean, DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceMaximumPrinciple.lean, DifferentialGeometry/Topology/PlanarJordan/AlternatingCross.lean, DifferentialGeometry/Topology/PlanarJordan/DiskAlternatingCross.lean, DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/AlternatingCross.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Calculus.SecondDerivative.Minimum
import Submission.DG.Analysis.Elliptic.Euclidean.ScalarOperator.Basic
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests
import Submission.DG.Analysis.Elliptic.Euclidean.Regularity.SmoothRepresentative
import Submission.DG.External.DeGiorgi.EllipticCoefficients
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Constructions
import Submission.DG.Analysis.Elliptic.Euclidean.Barrier.Exponential
import Submission.DG.External.DeGiorgi.Localization
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Submission.DG.External.Schoenflies.SimpleArc
import Submission.DG.External.Schoenflies.Subarc
import Submission.DG.External.Schoenflies.Concatenate
import Submission.DG.Topology.PlanarJordan.LocalSides
import Submission.DG.External.Schoenflies.JordanClosed
import Submission.DG.Topology.LevelSet.Disk.StrictLevels

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceOperator.lean ======
section


section

noncomputable section
open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis
open Parabolic.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem second_fderiv_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x) (v : V) :
    fderiv ℝ (fderiv ℝ u) x v v ≤ 0 := by
  have hh := secondDirectional_nonneg_of_localMin hu.neg hm.neg v
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (fun q => fderiv ℝ u q v) x v = fderiv ℝ (fderiv ℝ u) x v v := by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have hfn : (fun q => fderiv ℝ (fun y => -u y) q v) =
      fun q => -(fderiv ℝ u q v) := by
    funext q
    rw [fderiv_fun_neg]
    rfl
  rw [hfn, fderiv_fun_neg] at hh
  change 0 ≤ -(fderiv ℝ (fun q => fderiv ℝ u q v) x v) at hh
  rw [he] at hh
  linarith

theorem matrixLap_fderiv_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) :
    matrixLap A (fderiv ℝ (fderiv ℝ u) x) ≤ 0 := by
  let H := fderiv ℝ (fderiv ℝ u) x
  have hε (ε : ℝ) (hε : 0 < ε) : matrixLap (A + ε • 1) H ≤ 0 := by
    have hp : (A + ε • 1).PosDef :=
      Matrix.PosDef.posSemidef_add hA (Matrix.PosDef.one.smul hε)
    rw [← spd_factorLap (A + ε • 1) hp]
    exact Finset.sum_nonpos (fun _ _ => second_fderiv_nonpos_of_localMax hu hm _)
  have heq (ε : ℝ) : matrixLap (A + ε • 1) H = matrixLap A H + ε * matrixLap 1 H := by
    simp only [matrixLap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  by_contra hn
  have hp : 0 < matrixLap A H := lt_of_not_ge hn
  let ε := matrixLap A H / (2 * (|matrixLap 1 H| + 1))
  have hεp : 0 < ε := div_pos hp (by positivity)
  have hh := hε ε hεp
  rw [heq] at hh
  have he : ε * (2 * (|matrixLap 1 H| + 1)) = matrixLap A H :=
    div_mul_cancel₀ _ (by positivity)
  have hab := abs_le.mp (le_refl |matrixLap 1 H|)
  have hb := mul_le_mul_of_nonneg_left hab.1 hεp.le
  nlinarith

theorem divergence_nonpos_of_localMax
    {u : V → ℝ} {x : V} (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMax u x)
    (a : V → Matrix (Fin d) (Fin d) ℝ)
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x) (hpos : (a x).PosSemidef) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x
      (EuclideanSpace.single i 1)) ≤ 0 := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG (j : Fin d) : DifferentiableAt ℝ
      (fun y => DeGiorgi.smoothGradField u y j) x :=
    hd.clm_apply (differentiableAt_const _)
  have hGx (j : Fin d) : DeGiorgi.smoothGradField u x j = 0 := by
    change fderiv ℝ u x (EuclideanSpace.single j 1) = 0
    rw [hm.fderiv_eq_zero, zero_apply]
  have hDG (i j : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.smoothGradField u y j) x (EuclideanSpace.single i 1) =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x _ = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have hpart (i j : Fin d) :
      fderiv ℝ (fun y => a y i j * DeGiorgi.smoothGradField u y j) x
        (EuclideanSpace.single i 1) = a x i j *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hh := ((ha i j).hasFDerivAt.mul (hG j).hasFDerivAt).fderiv
    change fderiv ℝ (fun y : V => a y i j * DeGiorgi.smoothGradField u y j) x = _ at hh
    rw [hh]
    simp only [add_apply, smul_apply, smul_eq_mul, hGx, zero_mul, add_zero, hDG]
  have heq : (∑ i, fderiv ℝ
      (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1)) = matrixLap (a x) (fderiv ℝ (fderiv ℝ u) x) := by
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (fun y => ∑ j, a y i j * DeGiorgi.smoothGradField u y j) x
      (EuclideanSpace.single i 1) = _
    have hh := HasFDerivAt.fun_sum (u := Finset.univ)
      (fun j _ => ((ha i j).mul (hG j)).hasFDerivAt)
    have hh' := hh.fderiv
    change fderiv ℝ (fun y : V => ∑ j, a y i j * DeGiorgi.smoothGradField u y j) x = _ at hh'
    rw [hh']
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have hfun : ((fun y : V => a y i j) * (fun y => DeGiorgi.smoothGradField u y j)) =
        (fun y => a y i j * DeGiorgi.smoothGradField u y j) := by funext y; rfl
    rw [hfun, hpart]
    simp only [EuclideanSpace.basisFun_apply, smul_eq_mul]
  rw [heq]
  exact matrixLap_fderiv_nonpos_of_localMax hu hm (a x) hpos

end DifferentialGeometry.Analysis

end

end

section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem flux_differentiableAt
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u : V → ℝ} {x : V}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (i : Fin d) :
    DifferentiableAt ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x := by
  change DifferentiableAt ℝ (fun y => ∑ j, a y i j *
    fderiv ℝ u y (EuclideanSpace.single j 1)) x
  exact DifferentiableAt.fun_sum (fun j _ => (ha i j).mul
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)))

theorem divergence_matMulE_smoothGradField_add_smul
    {a : V → Matrix (Fin d) (Fin d) ℝ} {u v : V → ℝ} {x : V}
    (ha : ∀ i j, DifferentiableAt ℝ (fun y => a y i j) x)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (c : ℝ) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) x (EuclideanSpace.single i 1)) =
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField u y) i) x (EuclideanSpace.single i 1)) +
    c * (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
      (DeGiorgi.smoothGradField v y) i) x (EuclideanSpace.single i 1)) := by
  have hnear : ∀ᶠ y in 𝓝 x, DeGiorgi.smoothGradField (fun z => u z + c * v z) y =
      DeGiorgi.smoothGradField u y + c • DeGiorgi.smoothGradField v y := by
    filter_upwards [hu.eventually (by norm_num), hv.eventually (by norm_num)] with y hyu hyv
    ext j
    change fderiv ℝ (fun z => u z + c * v z) y (EuclideanSpace.single j 1) = _
    have hh := ((hyu.differentiableAt (by norm_num)).hasFDerivAt.add
      ((hyv.differentiableAt (by norm_num)).hasFDerivAt.const_mul c)).fderiv
    change fderiv ℝ (fun z => u z + c * v z) y = _ at hh
    rw [hh]
    rfl
  have hpart (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (a y)
        (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) x =
      fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i) x +
        c • fderiv ℝ (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField v y) i) x := by
    have hf : (fun y => DeGiorgi.matMulE (a y)
        (DeGiorgi.smoothGradField (fun z => u z + c * v z) y) i) =ᶠ[𝓝 x]
        (fun y => DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField u y) i +
          c * DeGiorgi.matMulE (a y) (DeGiorgi.smoothGradField v y) i) := by
      filter_upwards [hnear] with y hy
      rw [hy]
      simp only [DeGiorgi.matMulE_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hf.fderiv_eq]
    have hh := ((flux_differentiableAt ha hu i).hasFDerivAt.add
      ((flux_differentiableAt ha hv i).hasFDerivAt.const_mul c)).fderiv
    exact hh
  simp_rw [hpart, add_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]

end DifferentialGeometry.Analysis

end

end

section

noncomputable section

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem divergence_matMulE_smoothGradField_eq_scalarEllipticOperator
    (A : V → Matrix (Fin d) (Fin d) ℝ) {u : V → ℝ} {x : V}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hu : ContDiffAt ℝ 2 u x) :
    (∑ i, fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField u y) i) x
      (EuclideanSpace.single i 1)) =
      scalarEllipticOperator A
        (fun y j => ∑ i, fderiv ℝ (fun z => A z i j) y (EuclideanSpace.single i 1)) u x := by
  have hD : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hG (j : Fin d) : DifferentiableAt ℝ
      (fun y => fderiv ℝ u y (EuclideanSpace.single j 1)) x :=
    hD.clm_apply (differentiableAt_const _)
  have hflux (i : Fin d) :
      fderiv ℝ (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1) =
        ∑ j, (fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) *
          fderiv ℝ u x (EuclideanSpace.single j 1) +
          A x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
    change fderiv ℝ (fun y => ∑ j, A y i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1) = _
    rw [fderiv_fun_sum (fun j _ => (hA i j).fun_mul (hG j))]
    simp only [sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [fderiv_fun_mul (hA i j) (hG j),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simp only [add_apply, smul_apply, smul_eq_mul, fderiv_const_apply,
      ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    ring
  simp_rw [hflux]
  simp only [scalarEllipticOperator, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j =>
    fderiv ℝ (fun y => A y i j) x (EuclideanSpace.single i 1) *
      fderiv ℝ u x (EuclideanSpace.single j 1))]
  ring

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceOperator.lean ======

-- ====== begin DifferentialGeometry/Topology/MetricSpace/ClosedBallRelativeDomain.lean ======
section


section

noncomputable section
open Set

namespace DifferentialGeometry.Analysis

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem isOpen_image_of_relatively_open_closedBall
    {R : ℝ} {S : Set (Metric.closedBall (0 : V) R)} (hS : IsOpen S)
    (hsub : ∀ x ∈ S, (x : V) ∈ Metric.ball (0 : V) R) :
    IsOpen (Subtype.val '' S : Set V) := by
  obtain ⟨U, hU, hUeq⟩ := hS.image_val
  have heq : (Subtype.val '' S : Set V) = U ∩ Metric.ball (0 : V) R := by
    apply Subset.antisymm
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨(hUeq ▸ mem_image_of_mem Subtype.val hy).1, hsub y hy⟩
    · intro x hx
      rw [hUeq]
      exact ⟨hx.1, Metric.ball_subset_closedBall hx.2⟩
  rw [heq]
  exact hU.inter Metric.isOpen_ball

theorem mem_frontier_relative_of_mem_frontier_image_closedBall
    {R : ℝ} {S : Set (Metric.closedBall (0 : V) R)} (hS : IsOpen S)
    (hsub : ∀ x ∈ S, (x : V) ∈ Metric.ball (0 : V) R)
    {x : V} (hx : x ∈ frontier (Subtype.val '' S : Set V)) :
    ∃ hxR : x ∈ Metric.closedBall (0 : V) R,
      (⟨x, hxR⟩ : Metric.closedBall (0 : V) R) ∈ frontier S := by
  have hcl : closure (Subtype.val '' S : Set V) ⊆ Metric.closedBall (0 : V) R :=
    closure_minimal (by rintro x ⟨y, _, rfl⟩; exact y.property) Metric.isClosed_closedBall
  have hxR := hcl hx.1
  refine ⟨hxR, ?_, ?_⟩
  · exact closure_subtype.mpr hx.1
  · rw [hS.interior_eq]
    intro hxS
    apply hx.2
    rw [(isOpen_image_of_relatively_open_closedBall hS hsub).interior_eq]
    exact mem_image_of_mem Subtype.val hxS

end DifferentialGeometry.Analysis

end

end
end
-- ====== end DifferentialGeometry/Topology/MetricSpace/ClosedBallRelativeDomain.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceMaximumPrinciple.lean ======
section


section

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis
open Sobolev.NirenbergEuclidean

variable {d : ℕ} [NeZero d]
local notation "V" => EuclideanSpace ℝ (Fin d)

omit [NeZero d] in
theorem le_of_divergence_matMulE_smoothGradField_pos_of_le_frontier
    {u : V → ℝ} {S : Set V} {a : ℝ} (hS : IsCompact (closure S))
    (hu : ContinuousOn u (closure S)) (hd : ∀ x ∈ interior S, ContDiffAt ℝ 2 u x)
    (A : V → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ x ∈ interior S, ∀ i j, DifferentiableAt ℝ (fun y => A y i j) x)
    (hpos : ∀ x ∈ interior S, (A x).PosSemidef)
    (hdiv : ∀ x ∈ interior S, 0 < ∑ i, fderiv ℝ
      (fun y => DeGiorgi.matMulE (A y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1))
    (hbd : ∀ x ∈ frontier S, u x ≤ a) : ∀ x ∈ closure S, u x ≤ a := by
  intro x hx
  obtain ⟨y, hy, hm⟩ := hS.exists_isMaxOn ⟨x, hx⟩ hu
  have hny : y ∉ interior S := by
    intro hyi
    have hlocal := hm.isLocalMax (mem_of_superset (isOpen_interior.mem_nhds hyi)
      (interior_subset.trans subset_closure))
    exact (not_lt_of_ge (divergence_nonpos_of_localMax (hd y hyi) hlocal A (hA y hyi)
      (hpos y hyi))) (hdiv y hyi)
  exact (hm hx).trans (hbd y ⟨hy, hny⟩)

theorem le_of_divergence_matMulE_smoothGradField_nonneg_of_le_frontier
    (B : SmoothEllipticBilinearForm d (univ : Set V)) {R : ℝ} (hR : 0 ≤ R)
    {u : V → ℝ} {S : Set V} (hS : closure S ⊆ Metric.closedBall (0 : V) R)
    (hu : ContinuousOn u (closure S)) (hd : ∀ x ∈ interior S, ContDiffAt ℝ 2 u x)
    (hdiv : ∀ x ∈ interior S, 0 ≤ ∑ i, fderiv ℝ
      (fun y => DeGiorgi.matMulE (B.a y) (DeGiorgi.smoothGradField u y) i) x
        (EuclideanSpace.single i 1))
    {a : ℝ} (hbd : ∀ x ∈ frontier S, u x ≤ a) : ∀ x ∈ closure S, u x ≤ a := by
  have hSc : IsCompact (closure S) :=
    (isCompact_closedBall (0 : V) R).of_isClosed_subset isClosed_closure hS
  obtain ⟨k, hk, hb⟩ := exists_exponentialBallBarrier_divergence_le_neg_one B R
  let b := exponentialBallBarrier (d := d) R k
  have hbc : ContDiff ℝ ∞ b := contDiff_exponentialBallBarrier R k
  intro x hx
  have hbpos : 0 ≤ b x := exponentialBallBarrier_nonneg hR hk.le (hS hx)
  have hε : ∀ ε : ℝ, 0 < ε → u x + -ε * b x ≤ a := by
    intro ε hε
    apply le_of_divergence_matMulE_smoothGradField_pos_of_le_frontier
      (u := fun y => u y + -ε * b y) hSc
      (hu.add (continuousOn_const.mul hbc.continuous.continuousOn))
      (fun y hy => (hd y hy).add (contDiffAt_const.mul (hbc.contDiffAt.of_le (by norm_cast))))
      B.a (fun y _ i j => (B.smooth_a i j).differentiable (by simp) y)
      (fun y _ => (B.posDef (mem_univ y)).posSemidef) ?_ ?_ x hx
    · intro y hy
      rw [divergence_matMulE_smoothGradField_add_smul
        (fun i j => (B.smooth_a i j).differentiable (by simp) y) (hd y hy)
        (hbc.contDiffAt.of_le (by norm_cast))]
      have hp := hdiv y hy
      have hneg := hb y (hS (subset_closure (interior_subset hy)))
      have hh := mul_le_mul_of_nonneg_left hneg hε.le
      nlinarith
    · intro y hy
      have hby : 0 ≤ b y := exponentialBallBarrier_nonneg hR hk.le (hS hy.1)
      have hh := hbd y hy
      nlinarith
  by_contra hn
  have hgap : 0 < u x - a := sub_pos.mpr (lt_of_not_ge hn)
  have ht := hε ((u x - a) / (2 * (b x + 1))) (div_pos hgap (by positivity))
  have he : (u x - a) / (2 * (b x + 1)) * (2 * (b x + 1)) = u x - a :=
    div_mul_cancel₀ _ (by positivity)
  have hp : 0 < (u x - a) / (2 * (b x + 1)) := div_pos hgap (by positivity)
  nlinarith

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

theorem IsSolution.le_on_relatively_open_closedBall_of_le_frontier
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u v : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hv : ContDiffOn ℝ 2 v (Metric.ball (0 : V) R))
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    {S : Set (Metric.closedBall (0 : V) R)} (hS : IsOpen S)
    (hsub : ∀ x ∈ S, (x : V) ∈ Metric.ball (0 : V) R)
    {a : ℝ} (hbd : ∀ x ∈ frontier S, v x ≤ a) : ∀ x ∈ S, v x ≤ a := by
  let T : Set V := Subtype.val '' S
  have hT : IsOpen T := isOpen_image_of_relatively_open_closedBall hS hsub
  have hTR : T ⊆ Metric.ball (0 : V) R := by rintro x ⟨y, hy, rfl⟩; exact hsub y hy
  have hcl : closure T ⊆ Metric.closedBall (0 : V) R :=
    closure_minimal (hTR.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hdiv := hu.divergence_smooth_representative_eq_zero Metric.isOpen_ball B hAB hv huv
  have hmax := le_of_divergence_matMulE_smoothGradField_nonneg_of_le_frontier B hR.le hcl
    (hc.mono hcl)
    (fun x hx => (hv x (hTR (interior_subset hx))).contDiffAt
      (Metric.isOpen_ball.mem_nhds (hTR (interior_subset hx))))
    (fun x hx => le_of_eq (hdiv x (hTR (interior_subset hx))).symm)
    (fun x hx => by
      obtain ⟨hxR, hxf⟩ := mem_frontier_relative_of_mem_frontier_image_closedBall hS hsub hx
      exact hbd ⟨x, hxR⟩ hxf)
  intro x hx
  exact hmax x (subset_closure (mem_image_of_mem Subtype.val hx))

theorem IsSolution.le_on_relatively_open_closedBall_of_frontier_le
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff d (Metric.ball (0 : V) R)} {u v : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm d (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hv : ContDiffOn ℝ 2 v (Metric.ball (0 : V) R))
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    {S : Set (Metric.closedBall (0 : V) R)} (hS : IsOpen S)
    (hsub : ∀ x ∈ S, (x : V) ∈ Metric.ball (0 : V) R)
    {a : ℝ} (hbd : ∀ x ∈ frontier S, a ≤ v x) : ∀ x ∈ S, a ≤ v x := by
  have hh := (hu.neg_ball hR).le_on_relatively_open_closedBall_of_le_frontier hR B hAB
    hv.neg hc.neg (huv.fun_comp Neg.neg) hS hsub
    (a := -a) (fun x hx => neg_le_neg (hbd x hx))
  intro x hx
  exact neg_le_neg_iff.mp (hh x hx)

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Euclidean/DivergenceMaximumPrinciple.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/AlternatingCross.lean ======
section


section

set_option autoImplicit false

open Set

namespace DifferentialGeometry.Topology

theorem exists_contact_interval_avoiding_closed_sets
    {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc (0 : ℝ) 1)) {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B)
    (hdisj : Disjoint (γ '' Icc (0 : ℝ) 1 ∩ A) B)
    (h0 : γ 0 ∈ A) (h1 : γ 1 ∈ B) :
    ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ t ≤ 1 ∧ γ s ∈ A ∧ γ t ∈ B ∧
      ∀ r ∈ Ioo s t, γ r ∉ A ∪ B := by
  let T := Icc (0 : ℝ) 1 ∩ γ ⁻¹' B
  have hT : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hγ.preimage_isClosed_of_isClosed isClosed_Icc hB) inter_subset_left
  have h1T : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_rfl⟩, h1⟩
  obtain ⟨t, ht, hmin⟩ := hT.exists_isMinOn ⟨1, h1T⟩ continuousOn_id
  let S := Icc (0 : ℝ) t ∩ γ ⁻¹' A
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    ((hγ.mono (Icc_subset_Icc le_rfl ht.1.2)).preimage_isClosed_of_isClosed isClosed_Icc hA)
    inter_subset_left
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1.1⟩, h0⟩
  obtain ⟨s, hs, hmax⟩ := hS.exists_isMaxOn ⟨0, h0S⟩ continuousOn_id
  have hst : s < t := by
    apply lt_of_le_of_ne hs.1.2
    intro h
    apply disjoint_left.mp hdisj ⟨⟨s, ⟨hs.1.1, hs.1.2.trans ht.1.2⟩, rfl⟩, hs.2⟩
    exact h.symm ▸ ht.2
  refine ⟨s, t, hs.1.1, hst, ht.1.2, hs.2, ht.2, ?_⟩
  intro r hr
  rintro (hrA | hrB)
  · have hrS : r ∈ S := ⟨⟨hs.1.1.trans hr.1.le, hr.2.le⟩, hrA⟩
    exact (not_le_of_gt hr.1) (hmax hrS)
  · have hrT : r ∈ T := ⟨⟨hs.1.1.trans hr.1.le, hr.2.le.trans ht.1.2⟩, hrB⟩
    exact (not_le_of_gt hr.2) (hmin hrT)

end DifferentialGeometry.Topology

end

section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem exists_jordan_curve_of_connected_punctured_spine
    {P : Set Plane} (hP : IsOpen P) (hPc : IsPreconnected P)
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane) {ε : ℝ} (hε : 0 < ε)
    (hsource : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source)
    (hcenter : e (0, 0) ∉ P)
    (hspine : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → e (t, 0) ∈ P) :
    ∃ C : Set Plane, Schoenflies.IsJordanCurve C ∧ C ⊆ P ∪ {e (0, 0)} ∧
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ Icc a b ⊆ Icc (-ε) ε ∧
        ∃ A : Set Plane, IsCompact A ∧ e (0, 0) ∉ A ∧
          C = A ∪ (fun t : ℝ => e (t, 0)) '' Icc a b := by
  let L : ℝ → Plane := fun t => e (t, 0)
  have hline (t : ℝ) (ht : t ∈ Icc (-ε) ε) : (t, (0 : ℝ)) ∈ e.source :=
    hsource ⟨ht, by constructor <;> linarith⟩
  have hLc : ContinuousOn L (Icc (-ε) ε) :=
    e.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hline
  have hLi : InjOn L (Icc (-ε) ε) := by
    intro s hs t ht heq
    exact congrArg Prod.fst (e.injOn (hline s hs) (hline t ht) heq)
  have hleft : L (-ε) ∈ P := hspine _ ⟨le_rfl, by linarith⟩ (by linarith)
  have hright : L ε ∈ P := hspine _ ⟨by linarith, le_rfl⟩ hε.ne'
  have hneq : L (-ε) ≠ L ε := by
    intro h
    have heq := hLi ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ h
    linarith
  obtain ⟨A₀, hA₀P, _, hA₀⟩ := Schoenflies.exists_simple_arc_of_isPreconnected
    hP hPc hleft hright hneq
  obtain ⟨γ, hγc, hγi, hγA, hγ0, hγ1⟩ := hA₀
  have hγP (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ P :=
    hA₀P (hγA ▸ mem_image_of_mem γ ht)
  let Aleft := L '' Icc (-ε) 0
  let Aright := L '' Icc 0 ε
  have hleftSub : Icc (-ε) (0 : ℝ) ⊆ Icc (-ε) ε := Icc_subset_Icc le_rfl hε.le
  have hrightSub : Icc (0 : ℝ) ε ⊆ Icc (-ε) ε := Icc_subset_Icc (by linarith) le_rfl
  have hAcl : IsClosed Aleft :=
    (isCompact_Icc.image_of_continuousOn (hLc.mono hleftSub)).isClosed
  have hAcr : IsClosed Aright :=
    (isCompact_Icc.image_of_continuousOn (hLc.mono hrightSub)).isClosed
  have hdisj : Disjoint (γ '' Icc (0 : ℝ) 1 ∩ Aleft) Aright := by
    apply disjoint_left.mpr
    rintro x ⟨⟨t, ht, htx⟩, a, ha, hax⟩ ⟨b, hb, hbx⟩
    have hab := hLi (hleftSub ha) (hrightSub hb) (hax.trans hbx.symm)
    have ha0 : a = 0 := by linarith [ha.2, hb.1]
    apply hcenter
    have hxP : x ∈ P := htx ▸ hγP t ht
    simpa only [← hax, ha0, L] using hxP
  have hγ0l : γ 0 ∈ Aleft := ⟨-ε, ⟨le_rfl, by linarith⟩, hγ0.symm⟩
  have hγ1r : γ 1 ∈ Aright := ⟨ε, ⟨hε.le, le_rfl⟩, hγ1.symm⟩
  obtain ⟨s, t, hs0, hst, ht1, hsA, htA, havoid⟩ :=
    DifferentialGeometry.Topology.exists_contact_interval_avoiding_closed_sets
      hγc hAcl hAcr hdisj hγ0l hγ1r
  obtain ⟨a, ha, has⟩ := hsA
  obtain ⟨b, hb, hbt⟩ := htA
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs0, hst.le.trans ht1⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.trans hst.le, ht1⟩
  have ha0 : a < 0 := lt_of_le_of_ne ha.2 (by
    intro h
    apply hcenter
    simpa only [← has, h, L] using hγP s hsI)
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 (by
    intro h
    apply hcenter
    simpa only [← hbt, ← h, L] using hγP t htI)
  have hab : a < b := ha0.trans hb0
  have habSub : Icc a b ⊆ Icc (-ε) ε := Icc_subset_Icc ha.1 hb.2
  let A := γ '' Icc s t
  let B := L '' Icc a b
  have hA : Schoenflies.IsArcBetween A (L a) (L b) := by
    have h := Schoenflies.isArcBetween_subarc_of_injOn_I hγc hγi hsI htI hst.ne
    rw [uIcc_of_le hst.le] at h
    simpa only [has, hbt] using h
  have hB : Schoenflies.IsArcBetween B (L a) (L b) := by
    let f := Schoenflies.subarc L a b
    have hLc' : ContinuousOn L (Icc a b) := hLc.mono habSub
    have hf : ContinuousOn f (Icc (0 : ℝ) 1) := by
      apply hLc'.comp (Schoenflies.continuous_reparam).continuousOn
      simpa only [uIcc_of_le hab.le] using Schoenflies.mapsTo_reparam (a := a) (b := b)
    have hfi : InjOn f (Icc (0 : ℝ) 1) :=
      Schoenflies.injOn_subarc (hLi.mono (by simpa only [uIcc_of_le hab.le] using habSub)) hab.ne
    refine ⟨f, hf, hfi, ?_, ?_, ?_⟩
    · rw [Schoenflies.subarc_image, uIcc_of_le hab.le]
    · simp only [f, Schoenflies.subarc, Schoenflies.reparam, zero_mul, add_zero]
    · simp only [f, Schoenflies.subarc, Schoenflies.reparam, one_mul, add_sub_cancel]
  have hmeet : ∀ x ∈ A, x ∈ B → x = L a ∨ x = L b := by
    rintro x ⟨r, hr, hrx⟩ ⟨q, hq, hqx⟩
    by_cases hrs : r = s
    · exact Or.inl (hrx.symm.trans (hrs ▸ has.symm))
    by_cases hrt : r = t
    · exact Or.inr (hrx.symm.trans (hrt ▸ hbt.symm))
    have hr' : r ∈ Ioo s t := ⟨lt_of_le_of_ne hr.1 (Ne.symm hrs), lt_of_le_of_ne hr.2 hrt⟩
    apply False.elim
    apply havoid r hr'
    have hqfull := habSub hq
    by_cases hq0 : q ≤ 0
    · exact Or.inl ⟨q, ⟨hqfull.1, hq0⟩, hqx.trans hrx.symm⟩
    · exact Or.inr ⟨q, ⟨(lt_of_not_ge hq0).le, hqfull.2⟩, hqx.trans hrx.symm⟩
  have hJ := Schoenflies.IsJordanCurve.of_two_arcs hA hB.reverse hmeet
  refine ⟨A ∪ B, hJ, ?_, a, b, ha0, hb0, habSub, A, hA.isArc.isCompact, ?_, rfl⟩
  · intro x hx
    rcases hx with ⟨r, hr, rfl⟩ | ⟨q, hq, rfl⟩
    · exact Or.inl (hγP r ⟨hs0.trans hr.1, hr.2.trans ht1⟩)
    · by_cases hq0 : q = 0
      · exact Or.inr (by simpa only [hq0, L] using mem_singleton (e (0, 0)))
      · exact Or.inl (hspine q (habSub hq) hq0)
  · rintro ⟨r, hr, heq⟩
    exact hcenter (heq ▸ hγP r ⟨hs0.trans hr.1, hr.2.trans ht1⟩)

end DifferentialGeometry.Topology.PlanarJordan

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem exists_cross_box_of_arc_union_spine
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane) {ε a b : ℝ} (hε : 0 < ε)
    (hsource : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source)
    (ha : a < 0) (hb : 0 < b) (hab : Icc a b ⊆ Icc (-ε) ε)
    {A : Set Plane} (hA : IsCompact A) (h0 : e (0, 0) ∉ A) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
      (Ioo (-δ) δ ×ˢ Ioo (-δ) δ ⊆ e.source) ∧
      ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ,
        e p ∈ A ∪ (fun t : ℝ => e (t, 0)) '' Icc a b ↔ p.2 = 0 := by
  have h0source : (0 : ℝ × ℝ) ∈ e.source :=
    hsource (show ((0 : ℝ), (0 : ℝ)) ∈ Icc (-ε) ε ×ˢ Icc (-ε) ε from
      ⟨by constructor <;> linarith, by constructor <;> linarith⟩)
  have hc : ContinuousAt e (0 : ℝ × ℝ) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds h0source)
  have hnear : e ⁻¹' Aᶜ ∈ 𝓝 (0 : ℝ × ℝ) :=
    hc.preimage_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds h0)
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min (min η ε) (min (-a) b) / 2
  have hδ : 0 < δ := half_pos (lt_min (lt_min hη hε) (lt_min (neg_pos.mpr ha) hb))
  have hδη : δ < η := (half_lt_self (lt_min (lt_min hη hε)
    (lt_min (neg_pos.mpr ha) hb))).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ < ε := (half_lt_self (lt_min (lt_min hη hε)
    (lt_min (neg_pos.mpr ha) hb))).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδa : δ < -a := (half_lt_self (lt_min (lt_min hη hε)
    (lt_min (neg_pos.mpr ha) hb))).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδb : δ < b := (half_lt_self (lt_min (lt_min hη hε)
    (lt_min (neg_pos.mpr ha) hb))).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hbox : Ioo (-δ) δ ×ˢ Ioo (-δ) δ ⊆ e.source := by
    intro p hp
    apply hsource
    constructor <;> constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  refine ⟨δ, hδ, hδε, hbox, ?_⟩
  intro p hp
  have hpη : p ∈ ball (0 : ℝ × ℝ) η := by
    rw [mem_ball, Prod.dist_eq]
    change max (dist p.1 0) (dist p.2 0) < η
    rw [dist_zero_right, dist_zero_right, max_lt_iff]
    constructor <;> rw [Real.norm_eq_abs, abs_lt] <;>
      constructor <;> linarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  have hpA : e p ∉ A := hηsub hpη
  constructor
  · rintro (hpA' | ⟨t, ht, hte⟩)
    · exact (hpA hpA').elim
    · have htS : (t, (0 : ℝ)) ∈ e.source :=
        hsource ⟨hab ht, by constructor <;> linarith⟩
      exact (congrArg Prod.snd (e.injOn htS (hbox hp) hte)).symm
  · intro hp0
    apply Or.inr
    refine ⟨p.1, ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, ?_⟩
    have he : (p.1, (0 : ℝ)) = p := Prod.ext rfl hp0.symm
    exact congrArg e he

end DifferentialGeometry.Topology.PlanarJordan

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem not_disjoint_preconnected_regions_of_local_cross
    {P N : Set Plane} (hP : IsOpen P) (hPc : IsPreconnected P) (hNc : IsPreconnected N)
    (hPN : Disjoint P N)
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane) {ε : ℝ} (hε : 0 < ε)
    (hsource : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source)
    (hcenterP : e (0, 0) ∉ P) (hcenterN : e (0, 0) ∉ N)
    (hspine : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → e (t, 0) ∈ P)
    (hvertical : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → e (0, t) ∈ N) : False := by
  obtain ⟨C, hC, hCP, a, b, ha, hb, hab, A, hA, hA0, hCA⟩ :=
    exists_jordan_curve_of_connected_punctured_spine hP hPc e hε hsource hcenterP hspine
  obtain ⟨δ, hδ, hδε, hbox, hcurve⟩ :=
    exists_cross_box_of_arc_union_spine e hε hsource ha hb hab hA hA0
  have hsep := Schoenflies.jordan_curve_theorem hC
  have hcurve' : ∀ p ∈ Ioo (-δ) δ ×ˢ Ioo (-δ) δ, e p ∈ C ↔ p.2 = 0 := by
    rw [hCA]
    exact hcurve
  have hsplit := flowBox_halves_in_opposite_regions
    hsep.isOpen_inside hsep.isOpen_outside Schoenflies.disjoint_inside_outside
    (Schoenflies.inside_union_outside C) hsep.frontier_inside hsep.frontier_outside
    e (by linarith : -δ < δ) hδ hbox hcurve'
  have hNcomp : N ⊆ Cᶜ := by
    intro x hx hxC
    rcases hCP hxC with hxP | hx0
    · exact disjoint_left.mp hPN hxP hx
    · have heq := mem_singleton_iff.mp hx0
      exact hcenterN (heq ▸ hx)
  have hNcover : N ⊆ Schoenflies.inside C ∪ Schoenflies.outside C := by
    rw [Schoenflies.inside_union_outside]
    exact hNcomp
  have hNsides := hNc.subset_or_subset hsep.isOpen_inside hsep.isOpen_outside
    Schoenflies.disjoint_inside_outside hNcover
  have hNpos : e (0, δ / 2) ∈ N := hvertical _
    ⟨by linarith, by linarith⟩ (by linarith)
  have hNneg : e (0, -(δ / 2)) ∈ N := hvertical _
    ⟨by linarith, by linarith⟩ (by linarith)
  have hpos : e (0, δ / 2) ∈ e '' (Ioo (-δ) δ ×ˢ Ioo (0 : ℝ) δ) :=
    ⟨(0, δ / 2), ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩, rfl⟩
  have hneg : e (0, -(δ / 2)) ∈ e '' (Ioo (-δ) δ ×ˢ Ioo (-δ) (0 : ℝ)) :=
    ⟨(0, -(δ / 2)), ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩, rfl⟩
  rcases hsplit with ⟨hpi, hno⟩ | ⟨hpo, hni⟩ <;> rcases hNsides with hNi | hNo
  · exact disjoint_left.mp Schoenflies.disjoint_inside_outside (hNi hNneg) (hno hneg)
  · exact disjoint_left.mp Schoenflies.disjoint_inside_outside (hpi hpos) (hNo hNpos)
  · exact disjoint_left.mp Schoenflies.disjoint_inside_outside (hNi hNpos) (hpo hpos)
  · exact disjoint_left.mp Schoenflies.disjoint_inside_outside (hni hneg) (hNo hNneg)

end DifferentialGeometry.Topology.PlanarJordan

end

end

section

set_option autoImplicit false
noncomputable section

open Set

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem not_alternating_cross_of_preconnected_strict_levels
    {D : Set Plane} (hD : IsOpen D) {u : Plane → ℝ} (hu : ContinuousOn u D) {c : ℝ}
    (hpos : IsPreconnected {x | x ∈ D ∧ c < u x})
    (hneg : IsPreconnected {x | x ∈ D ∧ u x < c})
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane) {ε : ℝ} (hε : 0 < ε)
    (hsource : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source)
    (himage : MapsTo e (Icc (-ε) ε ×ˢ Icc (-ε) ε) D)
    (hcenter : u (e (0, 0)) = c)
    (hpositive : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → c < u (e (t, 0)))
    (hnegative : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → u (e (0, t)) < c) : False := by
  let P := {x | x ∈ D ∧ c < u x}
  let N := {x | x ∈ D ∧ u x < c}
  have hP : IsOpen P := by
    have h := hu.isOpen_inter_preimage hD (isOpen_Ioi : IsOpen (Ioi c))
    exact h
  have hPN : Disjoint P N := disjoint_left.mpr fun x hx hy => (not_lt_of_gt hx.2) hy.2
  apply not_disjoint_preconnected_regions_of_local_cross hP hpos hneg hPN e hε hsource
  · intro h
    exact (lt_irrefl c) (hcenter ▸ h.2)
  · intro h
    exact (lt_irrefl c) (hcenter ▸ h.2)
  · intro t ht hne
    exact ⟨himage ⟨ht, by constructor <;> linarith⟩, hpositive t ht hne⟩
  · intro t ht hne
    exact ⟨himage ⟨by constructor <;> linarith, ht⟩, hnegative t ht hne⟩

end DifferentialGeometry.Topology.PlanarJordan

end

end
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/AlternatingCross.lean ======

-- ====== begin DifferentialGeometry/Topology/PlanarJordan/DiskAlternatingCross.lean ======
section


section

set_option autoImplicit false
noncomputable section

open Set Metric

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem not_alternating_cross_of_disk_maximum_minimum_principle
    {R : ℝ} (hR : 0 < R) {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, u x = x 0)
    (hmax : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, u x ≤ c) → ∀ x ∈ Ω, u x ≤ c)
    (hmin : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, c ≤ u x) → ∀ x ∈ Ω, c ≤ u x)
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane) {ε : ℝ} (hε : 0 < ε)
    (hsource : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source)
    (himage : MapsTo e (Icc (-ε) ε ×ˢ Icc (-ε) ε) (ball (0 : Plane) R))
    (hpositive : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → u (e (0, 0)) < u (e (t, 0)))
    (hnegative : ∀ t ∈ Icc (-ε) ε, t ≠ 0 → u (e (0, t)) < u (e (0, 0))) : False := by
  have hpos := DifferentialGeometry.Topology.isPreconnected_ball_superlevel_of_maximum_principle
    hR hu hboundary hmax (u (e (0, 0)))
  have hneg := DifferentialGeometry.Topology.isPreconnected_ball_sublevel_of_minimum_principle
    hR hu hboundary hmin (u (e (0, 0)))
  exact not_alternating_cross_of_preconnected_strict_levels isOpen_ball
    (hu.mono ball_subset_closedBall) hpos hneg e hε hsource himage rfl hpositive hnegative

end DifferentialGeometry.Topology.PlanarJordan

end

end

section

set_option autoImplicit false
noncomputable section

open Set Metric Filter
open scoped Topology

namespace DifferentialGeometry.Topology.PlanarJordan

local notation "Plane" => Schoenflies.Plane

theorem exists_closed_cross_box_in_source_and_open_image
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ e.source) {D : Set Plane} (hD : IsOpen D)
    (himage : e (0, 0) ∈ D) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ η ∧
      Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ e.source ∧ MapsTo e (Icc (-ε) ε ×ˢ Icc (-ε) ε) D := by
  have he : ContinuousAt e (0 : ℝ × ℝ) := e.continuousOn.continuousAt (e.open_source.mem_nhds h0)
  have hnb : e.source ∩ e ⁻¹' D ∈ 𝓝 (0 : ℝ × ℝ) :=
    inter_mem (e.open_source.mem_nhds h0) (he.preimage_mem_nhds (hD.mem_nhds himage))
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnb
  let ε := min r η
  have hε : 0 < ε := lt_min hr hη
  have hbox : Icc (-ε) ε ×ˢ Icc (-ε) ε ⊆ closedBall (0 : ℝ × ℝ) r := by
    intro p hp
    rw [mem_closedBall, Prod.dist_eq]
    change max (dist p.1 0) (dist p.2 0) ≤ r
    rw [dist_zero_right, dist_zero_right, max_le_iff]
    exact ⟨(abs_le.mpr hp.1).trans (min_le_left _ _),
      (abs_le.mpr hp.2).trans (min_le_left _ _)⟩
  exact ⟨ε, hε, min_le_right _ _, fun p hp => (hrsub (hbox hp)).1,
    fun p hp => (hrsub (hbox hp)).2⟩

theorem not_local_alternating_cross_of_disk_maximum_minimum_principle
    {R : ℝ} (hR : 0 < R) {u : Plane → ℝ}
    (hu : ContinuousOn u (closedBall (0 : Plane) R))
    (hboundary : ∀ x ∈ sphere (0 : Plane) R, u x = x 0)
    (hmax : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, u x ≤ c) → ∀ x ∈ Ω, u x ≤ c)
    (hmin : ∀ Ω : Set (closedBall (0 : Plane) R), IsOpen Ω → IsCompact (closure Ω) →
      Ω ⊆ {x | ‖(x : Plane)‖ = R}ᶜ → ∀ c : ℝ,
        (∀ x ∈ frontier Ω, c ≤ u x) → ∀ x ∈ Ω, c ≤ u x)
    (e : OpenPartialHomeomorph (ℝ × ℝ) Plane)
    (hsource : ((0 : ℝ), (0 : ℝ)) ∈ e.source) (hcenter : e (0, 0) ∈ ball (0 : Plane) R)
    {η : ℝ} (hη : 0 < η)
    (hpositive : ∀ t : ℝ, 0 < |t| → |t| < η → u (e (0, 0)) < u (e (t, 0)))
    (hnegative : ∀ t : ℝ, 0 < |t| → |t| < η → u (e (0, t)) < u (e (0, 0))) : False := by
  obtain ⟨ε, hε, hεη, hbox, hmap⟩ := exists_closed_cross_box_in_source_and_open_image
    e hsource isOpen_ball hcenter (half_pos hη)
  apply not_alternating_cross_of_disk_maximum_minimum_principle hR hu hboundary hmax hmin
    e hε hbox hmap
  · intro t ht ht0
    exact hpositive t (abs_pos.mpr ht0) ((abs_le.mpr ht).trans_lt (hεη.trans_lt (half_lt_self hη)))
  · intro t ht ht0
    exact hnegative t (abs_pos.mpr ht0) ((abs_le.mpr ht).trans_lt (hεη.trans_lt (half_lt_self hη)))

end DifferentialGeometry.Topology.PlanarJordan

end

end
end
-- ====== end DifferentialGeometry/Topology/PlanarJordan/DiskAlternatingCross.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/AlternatingCross.lean ======
section


section

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.NirenbergEuclidean
open DifferentialGeometry.Topology.PlanarJordan

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem IsSolution.not_local_alternating_cross_of_coordinate_boundary
    {R : ℝ} (hR : 0 < R) {A : EllipticCoeff 2 (Metric.ball (0 : V) R)} {u v : V → ℝ}
    (hu : IsSolution A u) (B : SmoothEllipticBilinearForm 2 (univ : Set V))
    (hAB : EqOn A.a B.a (Metric.ball (0 : V) R))
    (hv : ContDiffOn ℝ 2 v (Metric.ball (0 : V) R))
    (hc : ContinuousOn v (Metric.closedBall (0 : V) R))
    (huv : u =ᵐ[volume.restrict (Metric.ball (0 : V) R)] v)
    (hbd : ∀ x ∈ Metric.sphere (0 : V) R, v x = x 0)
    (e : OpenPartialHomeomorph (ℝ × ℝ) V)
    (he : (0 : ℝ × ℝ) ∈ e.source) (heR : e (0, 0) ∈ Metric.ball (0 : V) R)
    {η : ℝ} (hη : 0 < η)
    (hpositive : ∀ t : ℝ, 0 < |t| → |t| < η → v (e (0, 0)) < v (e (t, 0)))
    (hnegative : ∀ t : ℝ, 0 < |t| → |t| < η → v (e (0, t)) < v (e (0, 0))) : False := by
  apply not_local_alternating_cross_of_disk_maximum_minimum_principle hR hc hbd
    (fun S hS _ hsub a hfront => ?_) (fun S hS _ hsub a hfront => ?_)
    e he heR hη hpositive hnegative
  · apply hu.le_on_relatively_open_closedBall_of_le_frontier hR B hAB hv hc huv hS
      (fun x hx => ?_) hfront
    have hne : ‖(x : V)‖ ≠ R := hsub hx
    have hle : ‖(x : V)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    simpa using lt_of_le_of_ne hle hne
  · apply hu.le_on_relatively_open_closedBall_of_frontier_le hR B hAB hv hc huv hS
      (fun x hx => ?_) hfront
    have hne : ‖(x : V)‖ ≠ R := hsub hx
    have hle : ‖(x : V)‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    simpa using lt_of_le_of_ne hle hne

end DeGiorgi

end

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/Planar/Conductivity/AlternatingCross.lean ======
