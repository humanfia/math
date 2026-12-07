-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Integral/TruncatedBallPower.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Gradient/LocalLowerSemicontinuity.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryConvergence.lean, DifferentialGeometry/Geometry/HarmonicMap/WeakGradientGlobal.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryPower.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ClosedDiskExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Submission.DG.Analysis.Asymptotics.GeometricDecay
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Submission.DG.Analysis.Sobolev.Euclidean.Gradient.QuadraticLowerSemicontinuity
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Mathlib.Topology.Compactness.Lindelof
import Submission.DG.Geometry.HarmonicMap.WeakGradientBound
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.BoundaryEnergy
import Submission.DG.Analysis.Asymptotics.LimsupDecay
import Submission.DG.Analysis.Integration.Integral.IsometricDerivative
import Submission.DG.Geometry.MinimalSurface.Plateau.Regularity.InteriorEnergy
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.TruncatedCampanato
import Submission.DG.Analysis.Sobolev.Euclidean.WitnessCongruence
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.EmbeddedSequence
import Submission.DG.Analysis.Sobolev.Euclidean.Trace.BoundaryApproach
import Submission.DG.Analysis.Integration.Measure.ContinuousRepresentative
import Submission.DG.Topology.LoopSpace.PolarAnnulus

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Integral/TruncatedBallPower.lean ======
section


noncomputable section

open Set Metric Filter MeasureTheory

namespace DifferentialGeometry.Analysis

private theorem dist_normalize_of_norm_le_one
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x : V} (hx : x ≠ 0) (hx1 : ‖x‖ ≤ 1) :
    dist x (NormedSpace.normalize x) = 1 - ‖x‖ := by
  have he : x - NormedSpace.normalize x = (‖x‖ - 1) • NormedSpace.normalize x := by
    rw [sub_smul, one_smul, NormedSpace.norm_smul_normalize]
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, NormedSpace.norm_normalize hx,
    mul_one, abs_of_nonpos (by linarith)]
  ring

theorem exists_uniform_cap_power_bound_of_boundary_bound_of_half_contraction
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] {μ : Measure V} {f : V → ℝ}
    (hfi : IntegrableOn f (ball (0 : V) 1) μ)
    (hf0 : ∀ᵐ z ∂μ.restrict (ball (0 : V) 1), 0 ≤ f z)
    {β Kb δb δi θ : ℝ} (hβ : 0 < β) (hKb : 0 ≤ Kb)
    (hδb : 0 < δb) (hδi : 0 < δi) (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hboundary : ∀ c ∈ sphere (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δb →
      (∫ z in ball (0 : V) 1 ∩ ball c s, f z ∂μ) ≤ Kb * s ^ β)
    (hstep : ∀ (x : V) (s : ℝ), 0 < s → s ≤ δi → ‖x‖ + s < 1 →
      (∫ z in ball x (s / 2), f z ∂μ) ≤ θ * ∫ z in ball x s, f z ∂μ) :
    ∃ p δ K : ℝ, 0 < p ∧ p ≤ β ∧ p ≤ 2 ∧ 0 < δ ∧ δ ≤ 1 / 8 ∧ 0 ≤ K ∧
      ∀ x ∈ closedBall (0 : V) 1, ∀ s : ℝ, 0 < s → s ≤ δ →
        (∫ z in ball (0 : V) 1 ∩ ball x s, f z ∂μ) ≤ K * s ^ p := by
  obtain ⟨α, hα, hα1, hpower⟩ := exists_power_bound_of_half_contraction hθ hθ1
  let pI : ℝ := 2 * α
  have hpI : 0 < pI := mul_pos (by norm_num) hα
  let p := min β pI
  have hp : 0 < p := lt_min hβ hpI
  have hpβ : p ≤ β := min_le_left _ _
  have hppI : p ≤ pI := min_le_right _ _
  have hp2 : p ≤ 2 := hppI.trans (by dsimp only [pI]; linarith)
  let δ := min δi (min (δb / 4) (1 / 8))
  have hδ : 0 < δ := lt_min hδi (lt_min (by positivity) (by norm_num))
  have hδi' : δ ≤ δi := min_le_left _ _
  have hδb' : δ ≤ δb / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ8 : δ ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  let M := ∫ z in ball (0 : V) 1, f z ∂μ
  have hM : 0 ≤ M := integral_nonneg_of_ae hf0
  let Kb' := Kb * (3 : ℝ) ^ β
  have hKb' : 0 ≤ Kb' := mul_nonneg hKb (Real.rpow_nonneg (by norm_num) β)
  let M₀ := Kb' + M / δ ^ p
  have hM₀ : 0 ≤ M₀ := add_nonneg hKb' (div_nonneg hM (Real.rpow_nonneg hδ.le p))
  have hKM : Kb' ≤ M₀ := le_add_of_nonneg_right (by positivity)
  let K := (1 + (2 : ℝ) ^ pI) * M₀
  have hK : 0 ≤ K := mul_nonneg (by positivity) hM₀
  have hM₀K : M₀ ≤ K := by
    dsimp only [K]
    nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) pI) hM₀]
  have hmono {S T : Set V} (hST : S ⊆ T) (hTD : T ⊆ ball (0 : V) 1) :
      (∫ z in S, f z ∂μ) ≤ ∫ z in T, f z ∂μ :=
    setIntegral_mono_set (hfi.mono_set hTD)
      (hf0.filter_mono (ae_mono (Measure.restrict_mono hTD le_rfl)))
      (Eventually.of_forall hST)
  have hnear (x : V) (hx : x ∈ closedBall (0 : V) 1)
      (s : ℝ) (hs : 0 < s) (hsδ : s ≤ δ) (hclose : 1 - ‖x‖ ≤ 2 * s) :
      (∫ z in ball (0 : V) 1 ∩ ball x s, f z ∂μ) ≤ Kb' * s ^ p := by
    have hx1 : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hx0 : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hclose
      linarith [hδ8]
    let c := NormedSpace.normalize x
    have hc : c ∈ sphere (0 : V) 1 := by
      rw [mem_sphere, dist_zero_right]
      exact NormedSpace.norm_normalize hx0
    have hxc : dist x c = 1 - ‖x‖ := dist_normalize_of_norm_le_one hx0 hx1
    have hcap : ball (0 : V) 1 ∩ ball x s ⊆ ball (0 : V) 1 ∩ ball c (3 * s) := by
      intro z hz
      refine ⟨hz.1, ?_⟩
      have hdist := dist_triangle z x c
      rw [hxc] at hdist
      change dist z c < 3 * s
      have hzx : dist z x < s := hz.2
      linarith
    have h3s : 3 * s ≤ δb := by linarith [hδb']
    have hβp : s ^ β ≤ s ^ p :=
      Real.rpow_le_rpow_of_exponent_ge hs (by linarith [hδ8]) hpβ
    calc
      (∫ z in ball (0 : V) 1 ∩ ball x s, f z ∂μ) ≤
          ∫ z in ball (0 : V) 1 ∩ ball c (3 * s), f z ∂μ := hmono hcap inter_subset_left
      _ ≤ Kb * (3 * s) ^ β := hboundary c hc (3 * s) (by positivity) h3s
      _ = Kb' * s ^ β := by
        rw [Real.mul_rpow (by norm_num) hs.le]
        dsimp only [Kb']
        ring
      _ ≤ Kb' * s ^ p := mul_le_mul_of_nonneg_left hβp hKb'
  refine ⟨p, δ, K, hp, hpβ, hp2, hδ, hδ8, hK, ?_⟩
  intro x hx s hs hsδ
  by_cases hclose : 1 - ‖x‖ ≤ 2 * s
  · exact (hnear x hx s hs hsδ hclose).trans
      (mul_le_mul_of_nonneg_right (hKM.trans hM₀K) (Real.rpow_nonneg hs.le p))
  have hd : 0 < 1 - ‖x‖ := by linarith
  let R := min δ ((1 - ‖x‖) / 2)
  have hR : 0 < R := lt_min hδ (by linarith)
  have hRδ : R ≤ δ := min_le_left _ _
  have hRd : R ≤ (1 - ‖x‖) / 2 := min_le_right _ _
  have hsR : s ≤ R := le_min hsδ (by linarith)
  have hxR : ‖x‖ + R < 1 := by linarith
  have hball {t : ℝ} (ht : t ≤ R) : ball x t ⊆ ball (0 : V) 1 :=
    ball_subset_ball' (by rw [dist_zero_right]; linarith)
  have hbase : (∫ z in ball x R, f z ∂μ) ≤ M₀ * R ^ p := by
    by_cases hdist : 1 - ‖x‖ ≤ 2 * δ
    · have hReq : R = (1 - ‖x‖) / 2 := min_eq_right (by linarith)
      have hn := hnear x hx R hR hRδ (by rw [hReq]; linarith)
      rw [inter_eq_right.mpr (hball le_rfl)] at hn
      exact hn.trans (mul_le_mul_of_nonneg_right hKM (Real.rpow_nonneg hR.le p))
    · have hReq : R = δ := min_eq_left (by linarith)
      have hm : (∫ z in ball x R, f z ∂μ) ≤ M := hmono (hball le_rfl) Subset.rfl
      apply hm.trans
      rw [hReq]
      calc
        M = (M / δ ^ p) * δ ^ p := by
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ p).ne']
        _ ≤ M₀ * δ ^ p :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hKb')
            (Real.rpow_nonneg hδ.le p)
  let Energy : ℝ → ℝ := fun t => ∫ z in ball x t, f z ∂μ
  have hmonotone : MonotoneOn Energy (Ioc (0 : ℝ) R) := by
    intro a ha b hb hab
    exact hmono (ball_subset_ball hab) (hball hb.2)
  have hrec (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) R) : Energy (t / 2) ≤ θ * Energy t :=
    hstep x t ht.1 (ht.2.trans (hRδ.trans hδi')) (by linarith [ht.2])
  have hpow := hpower Energy R (M₀ * R ^ p) hR
    (mul_nonneg hM₀ (Real.rpow_nonneg hR.le p)) hbase hmonotone hrec s ⟨hs, hsR⟩
  have hratio : (s / R) ^ pI ≤ (s / R) ^ p :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hs hR) ((div_le_one hR).mpr hsR) hppI
  have hscaled : ((2 : ℝ) ^ pI * (M₀ * R ^ p) / R ^ pI) * s ^ pI ≤
      ((2 : ℝ) ^ pI * M₀) * s ^ p := by
    calc
      _ = ((2 : ℝ) ^ pI * M₀ * R ^ p) * (s / R) ^ pI := by
        rw [Real.div_rpow hs.le hR.le]
        ring
      _ ≤ ((2 : ℝ) ^ pI * M₀ * R ^ p) * (s / R) ^ p :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = ((2 : ℝ) ^ pI * M₀) * s ^ p := by
        rw [Real.div_rpow hs.le hR.le]
        field_simp [(Real.rpow_pos_of_pos hR p).ne']
  have hfactor : (2 : ℝ) ^ pI * M₀ ≤ K := by
    dsimp only [K]
    nlinarith
  rw [inter_eq_right.mpr (hball hsR)]
  exact (hpow.trans hscaled).trans
    (mul_le_mul_of_nonneg_right hfactor (Real.rpow_nonneg hs.le p))

end DifferentialGeometry.Analysis

end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Integral/TruncatedBallPower.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Gradient/LocalLowerSemicontinuity.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {ι : Type*} [Fintype ι]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "F" => EuclideanSpace ℝ ι

theorem integral_sum_norm_sq_weak_gradient_le_liminf_on_subset
    {Ω S : Set E} (hS : MeasurableSet S) (hSΩ : S ⊆ Ω)
    (f : ℕ → E → F) (v : E → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2 (fun x => f n x i) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω)
    (K : ℕ → ℝ≥0) (hf : ∀ n, LipschitzWith (K n) (f n))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict Ω]
      (fun x => fderiv ℝ (fun y => f n y i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp E 2 (volume.restrict Ω)),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z))) :
    (∫ x in S, ∑ j : Fin d, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad x j)‖ ^ 2) ≤
      liminf (fun n => ∫ x in S, ∑ j : Fin d,
        ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) atTop := by
  classical
  let B : E → F →L[ℝ] F →L[ℝ] ℝ := S.indicator (fun _ => innerSL ℝ)
  have hm : AEStronglyMeasurable B (volume.restrict Ω) :=
    aestronglyMeasurable_const.indicator hS
  have hb : ∀ᵐ x ∂volume.restrict Ω, ‖B x‖ ≤ (1 : ℝ) := by
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · simpa only [B, indicator_of_mem hx] using
        (show ‖(innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ)‖ ≤ 1 from norm_innerSL_le ℝ)
    · rw [show B x = 0 by simp only [B, indicator_of_notMem hx]]
      rw [ContinuousLinearMap.opNorm_zero]
      exact zero_le_one
  have hp : ∀ᵐ x ∂volume.restrict Ω, ∀ z : F, 0 ≤ B x z z := by
    filter_upwards [] with x
    intro z
    by_cases hx : x ∈ S
    · rw [show B x = (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) by
        simp only [B, indicator_of_mem hx]]
      change 0 ≤ inner ℝ z z
      exact real_inner_self_nonneg
    · simp only [B, indicator_of_notMem hx, zero_apply, le_refl]
  have heq (w : E → F) :
      (∫ x in Ω, B x (w x) (w x)) = ∫ x in S, ‖w x‖ ^ 2 := by
    have hi : (fun x => B x (w x) (w x)) = S.indicator (fun x => ‖w x‖ ^ 2) := by
      funext x
      by_cases hx : x ∈ S
      · rw [show B x = (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ) by
          simp only [B, indicator_of_mem hx], indicator_of_mem hx]
        change inner ℝ (w x) (w x) = ‖w x‖ ^ 2
        exact real_inner_self_eq_norm_sq _
      · simp only [B, indicator_of_notMem hx, zero_apply]
    rw [hi, setIntegral_indicator hS, inter_eq_right.mpr hSΩ]
  have hbase := sum_integral_quadratic_gradient_column_le_liminf_of_tendsto_inner
    f v hs hv K hf hrep hweak (fun _ => B) B (fun _ => hm) 1 (fun _ => hb)
    (Eventually.of_forall fun _ => tendsto_const_nhds) (fun _ => hp)
  simp_rw [heq] at hbase
  obtain ⟨A, A₀, hA, hA₀, _⟩ := exists_lp_gradient_columns_of_tendsto_inner
    f v hs hv K hf hrep hweak
  have hvi (j : Fin d) : Integrable (fun x =>
      ‖WithLp.toLp 2 (fun i => (hv i).weakGrad x j)‖ ^ 2) (volume.restrict S) := by
    have hmem : MemLp (fun x => WithLp.toLp 2 (fun i => (hv i).weakGrad x j))
        2 (volume.restrict Ω) := (Lp.memLp (A₀ j)).ae_eq (hA₀ j)
    exact (hmem.mono_measure (Measure.restrict_mono_set volume hSΩ)).norm.integrable_sq
  have hfi (n : ℕ) (j : Fin d) : Integrable (fun x =>
      ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) (volume.restrict S) := by
    have hmem : MemLp (fun x => fderiv ℝ (f n) x (EuclideanSpace.single j 1))
        2 (volume.restrict Ω) := (Lp.memLp (A j n)).ae_eq (hA j n)
    exact (hmem.mono_measure (Measure.restrict_mono_set volume hSΩ)).norm.integrable_sq
  have hvsum : (∫ x in S, ∑ j : Fin d,
      ‖WithLp.toLp 2 (fun i => (hv i).weakGrad x j)‖ ^ 2) =
        ∑ j : Fin d, ∫ x in S, ‖WithLp.toLp 2 (fun i => (hv i).weakGrad x j)‖ ^ 2 :=
    integral_finsetSum Finset.univ (fun j _ => hvi j)
  have hfsum (n : ℕ) : (∫ x in S, ∑ j : Fin d,
      ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) =
        ∑ j : Fin d, ∫ x in S, ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2 :=
    integral_finsetSum Finset.univ (fun j _ => hfi n j)
  simpa only [hvsum, hfsum] using hbase

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Gradient/LocalLowerSemicontinuity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryConvergence.lean ======
section


noncomputable section

open Filter ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

theorem tendstoUniformly_diskExtension_boundary_of_tendsto_diskTrace
    {ι A F : Type*} [UniformSpace F] {l : Filter ι}
    {u : ι → C(closedDisk, F)} {η : C(loopCircle, F)}
    (h : Tendsto (fun n => diskTrace (u n)) l (𝓝 η)) (c : A → Circle) :
    TendstoUniformly (fun n x => diskExtension (u n) (c x : ℂ))
      (fun x => η ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (c x))) l := by
  have hu := ContinuousMap.tendsto_iff_tendstoUniformly.mp h
  let θ : A → loopCircle := fun x =>
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (c x)
  have hb (x : A) : (diskBoundary (θ x) : ℂ) = (c x : ℂ) := by
    change (AddCircle.toCircle (θ x) : ℂ) = (c x : ℂ)
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact congrArg (fun z : Circle => (z : ℂ))
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply (c x))
  have hfun : (fun n x => diskExtension (u n) (c x : ℂ)) =
      fun n x => diskTrace (u n) (θ x) := by
    funext n x
    rw [← hb x, diskExtension_coe]
    rfl
  rw [hfun]
  exact hu.comp θ

end DifferentialGeometry.Geometry

end

noncomputable section

open Filter ContinuousMap Set
open scoped Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Topology

private def semicirclePoint (upper : Bool) (x : Icc (-1 : ℝ) 1) : Circle :=
  ⟨⟨x, if upper then Real.sqrt (1 - (x : ℝ) ^ 2) else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
      else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)‖ = 1
    have hsq : 0 ≤ 1 - (x : ℝ) ^ 2 := by nlinarith [x.property.1, x.property.2]
    have he : (‖(⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
        else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)‖) ^ 2 = 1 := by
      rw [Complex.sq_norm]
      simp only [Complex.normSq_apply]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul_neg] <;>
        nlinarith [Real.sq_sqrt hsq]
    nlinarith [norm_nonneg (⟨(x : ℝ), if upper then Real.sqrt (1 - (x : ℝ) ^ 2)
      else -Real.sqrt (1 - (x : ℝ) ^ 2)⟩ : ℂ)]⟩

private def semicirclePointExtension (upper : Bool) (x : ℝ) : Circle :=
  semicirclePoint upper (projIcc (-1) 1 (by norm_num) x)

def semicircleBoundaryParameter (upper : Bool) (x : ℝ) : loopCircle :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
    (semicirclePointExtension upper x)

theorem tendstoUniformlyOn_diskExtension_semicircle_of_tendsto_diskTrace
    {ι F : Type*} [UniformSpace F] {l : Filter ι}
    {u : ι → C(closedDisk, F)} {η : C(loopCircle, F)}
    (h : Tendsto (fun n => diskTrace (u n)) l (𝓝 η)) (upper : Bool) :
    TendstoUniformlyOn
      (fun n x => diskExtension (u n)
        (⟨x, if upper then Real.sqrt (1 - x ^ 2) else -Real.sqrt (1 - x ^ 2)⟩ : ℂ))
      (fun x => η (semicircleBoundaryParameter upper x)) l (Icc (-1 : ℝ) 1) := by
  have ht := (tendstoUniformly_diskExtension_boundary_of_tendsto_diskTrace h
    (semicirclePointExtension upper)).tendstoUniformlyOn (s := Icc (-1 : ℝ) 1)
  apply ht.congr
  apply Eventually.of_forall
  intro n x hx
  have he : (semicirclePointExtension upper x : ℂ) =
      (⟨x, if upper then Real.sqrt (1 - x ^ 2) else -Real.sqrt (1 - x ^ 2)⟩ : ℂ) := by
    dsimp only [semicirclePointExtension]
    rw [projIcc_of_mem _ hx]
    rfl
  exact congrArg (diskExtension (u n)) he

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Trace/BoundaryConvergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/WeakGradientGlobal.lean ======
section


noncomputable section

open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {ι : Type*} [Fintype ι]

theorem exists_weak_gradient_norm_sq_le_pullback_metric
    (g : SmoothRiemannianMetric I M) {Φ : M → EuclideanSpace ℝ ι}
    (hΦ : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ ι) ∞ Φ)
    {r : EuclideanSpace ℝ ι → M} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ ι) I ∞ r U)
    (hΦU : range Φ ⊆ U) (hleft : Function.LeftInverse r Φ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))),
      IsOpen Ω → ∀ (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
        (hf : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => f x i) Ω),
      (∀ᵐ x ∂volume.restrict Ω, f x ∈ range Φ) →
      ∀ᵐ x ∂volume.restrict Ω, ∀ j : Fin d,
        ‖(WithLp.toLp 2 (fun i => (hf i).weakGrad x j) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
          (C : ℝ) ^ 2 * pullbackMetricCoefficients g r (f x)
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j))
            (WithLp.toLp 2 (fun i => (hf i).weakGrad x j)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_weak_gradient_norm_sq_le_pullback_metric_on_ball
    g hΦ hU hr hΦU hleft
  refine ⟨C, hC, ?_⟩
  intro d Ω hΩ f hf hfK
  have hball : ∀ x : Ω, ∃ a : ℝ, 0 < a ∧
      Metric.closedBall (x : EuclideanSpace ℝ (Fin d)) a ⊆ Ω := by
    intro x
    obtain ⟨a, ha, haΩ⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds x.property)
    exact ⟨a / 2, half_pos ha,
      (Metric.closedBall_subset_ball (half_lt_self ha)).trans haΩ⟩
  choose a ha haΩ using hball
  let V : Ω → Set (EuclideanSpace ℝ (Fin d)) := fun x => Metric.ball x (a x)
  have hV : ∀ x, IsOpen (V x) := fun _ => Metric.isOpen_ball
  have hcover : Ω ⊆ ⋃ x : Ω, V x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (ha ⟨x, hx⟩)⟩
  obtain ⟨T, hT, hTcover⟩ :=
    (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover V hV hcover
  apply ae_all_iff.mpr
  intro j
  have hlocal : ∀ x : Ω, ∀ᵐ y ∂volume.restrict (V x),
      ‖(WithLp.toLp 2 (fun i => (hf i).weakGrad y j) : EuclideanSpace ℝ ι)‖ ^ 2 ≤
        (C : ℝ) ^ 2 * pullbackMetricCoefficients g r (f y)
          (WithLp.toLp 2 (fun i => (hf i).weakGrad y j))
          (WithLp.toLp 2 (fun i => (hf i).weakGrad y j)) :=
    fun x => hbound d Ω hΩ f hf hfK x (a x) (haΩ x) j
  exact ae_restrict_of_ae_restrict_of_subset hTcover
    ((ae_restrict_biUnion_iff V hT _).mpr fun x _ => hlocal x)

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/WeakGradientGlobal.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryPower.lean ======
section


noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

private theorem le_mul_limsup_of_le_liminf
    {a b : ℕ → ℝ} {x C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (hbb : IsBoundedUnder (· ≤ ·) atTop b)
    (hle : ∀ n, a n ≤ C * b n) (hx : x ≤ liminf a atTop) :
    x ≤ C * limsup b atTop := by
  have halow : IsBoundedUnder (· ≥ ·) atTop a :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall ha)
  have hblow : IsBoundedUnder (· ≥ ·) atTop b :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall hb)
  have hcbb : IsBoundedUnder (· ≤ ·) atTop (fun n => C * b n) := by
    obtain ⟨D, hD⟩ := hbb
    refine ⟨C * D, ?_⟩
    change ∀ᶠ n in atTop, C * b n ≤ C * D
    change ∀ᶠ n in atTop, b n ≤ D at hD
    exact hD.mono fun n hn => mul_le_mul_of_nonneg_left hn hC
  have habb : IsBoundedUnder (· ≤ ·) atTop a := by
    obtain ⟨D, hD⟩ := hcbb
    refine ⟨D, ?_⟩
    change ∀ᶠ n in atTop, a n ≤ D
    change ∀ᶠ n in atTop, C * b n ≤ D at hD
    exact hD.mono fun n hn => (hle n).trans hn
  have hmul := (show Monotone (fun t : ℝ => C * t) from
    fun s t hst => mul_le_mul_of_nonneg_left hst hC).map_limsup_of_continuousAt b
      (continuous_const.mul continuous_id).continuousAt hbb hblow.isCoboundedUnder_le
  exact hx.trans ((liminf_le_limsup habb halow).trans
    ((limsup_le_limsup (Eventually.of_forall hle) halow.isCoboundedUnder_le hcbb).trans_eq
      hmul.symm))


local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem exists_uniform_boundary_weak_gradient_power_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (ball (0 : V) 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict (ball (0 : V) 1)]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (ball (0 : V) 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z))) :
    ∃ α C R₀ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧ 0 < R₀ ∧
      ∀ c ∈ sphere (0 : V) 1, ∀ s ∈ Ioc (0 : ℝ) R₀,
        (∫ x in ball (0 : V) 1 ∩ ball c s,
          ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hw i).weakGrad x j)‖ ^ 2) ≤ C * s ^ (2 * α) := by
  obtain ⟨δ, θ, B, hδ, _, hθ, hθ1, hB, hdec⟩ := exists_uniform_boundary_energy_dyadic_decay
    g hΦ hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
      u hu hmin ψ hψ htrace hthird htwothird
  obtain ⟨CΦ, _, hEmb⟩ := exists_integral_norm_fderiv_comp_diskExtension_sq_le_on_subsets g hΦ
  choose Ku hKu using fun n => (hu n).2
  have hnonneg (n : ℕ) (z : ℂ) : 0 ≤ diskMapEnergyDensity g (diskExtension (u n)) z := by
    unfold diskMapEnergyDensity
    exact div_nonneg (add_nonneg (metric_inner_self_nonneg g _ _)
      (metric_inner_self_nonneg g _ _)) (by norm_num)
  let e := Complex.orthonormalBasisOneI.repr.symm
  let f (n : ℕ) : V → F := (Φ ∘ diskExtension (u n)) ∘ e
  let G (x : V) := ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hw i).weakGrad x j)‖ ^ 2
  let H : ℝ := 8 * (CΦ : ℝ) ^ 2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hf (n : ℕ) : LipschitzWith (CΦ * Ku n) (f n) := by
    simpa only [mul_one] using ((hEmb (u n) (Ku n) (hKu n)).1.comp e.isometry.lipschitzWith)
  have hG0 (x : V) : 0 ≤ G x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hGi : IntegrableOn G (ball (0 : V) 1) := by
    apply integrable_finsetSum
    intro j _
    have hj : MemLp (fun x => WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        2 (volume.restrict (ball (0 : V) 1)) :=
      MemLp.of_eval_piLp fun i => (hw i).weakGrad_component_memLp j
    exact hj.norm.integrable_sq
  have htotalBound : IsBoundedUnder (· ≤ ·) atTop (fun n => riemannianDiskEnergy g (u n)) :=
    hmin.isBoundedUnder_le
  let Q (c : V) (s : ℝ) := ball (0 : V) 1 ∩ ball c s
  let SC (c : V) (s : ℝ) := ball (0 : ℂ) 1 ∩ ball (e c) s
  let CC (c : V) (s : ℝ) := closedBall (e c) s ∩ closedBall (0 : ℂ) 1
  have hsubset (c : V) (s : ℝ) : SC c s ⊆ CC c s := by
    intro z hz
    exact ⟨ball_subset_closedBall hz.2, ball_subset_closedBall hz.1⟩
  have hcolumnbound (n : ℕ) (c : V) (s : ℝ) :
      (∫ x in Q c s, ∑ j : Fin 2, ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) ≤
        H * ∫ z in CC c s, diskMapEnergyDensity g (diskExtension (u n)) z := by
    have hNormI := (hf n).integrableOn_norm_fderiv_sq
      (μ := volume) ((measure_mono (show Q c s ⊆ closedBall (0 : V) 1 from
        fun _ hx => ball_subset_closedBall hx.1)).trans_lt
          (isCompact_closedBall _ _).measure_lt_top).ne
    have hpt (x : V) :
        (∑ j : Fin 2, ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) ≤
        2 * ‖fderiv ℝ (f n) x‖ ^ 2 := by
      have hj (j : Fin 2) :
          ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ≤ ‖fderiv ℝ (f n) x‖ := by
        simpa only [PiLp.norm_single, norm_one, mul_one] using
          (fderiv ℝ (f n) x).le_opNorm (EuclideanSpace.single j 1)
      rw [Fin.sum_univ_two]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hj 0) 2,
        pow_le_pow_left₀ (norm_nonneg _) (hj 1) 2]
    have hcolumnsI : IntegrableOn
        (fun x => ∑ j : Fin 2, ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2) (Q c s) := by
      apply (hNormI.const_mul 2).mono'
        ((Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_fderiv_apply_const ℝ (f n) _).norm.pow_const 2).aestronglyMeasurable)
      exact Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact hpt x
    have hi₁ := integral_mono_ae hcolumnsI (hNormI.const_mul 2) (Eventually.of_forall hpt)
    rw [integral_const_mul] at hi₁
    have hpre : e ⁻¹' SC c s = Q c s := by
      ext x
      simp only [SC, Q, mem_preimage, mem_inter_iff, mem_ball, dist_zero_right,
        e.norm_map, e.dist_map]
    have htransport : (∫ x in Q c s, ‖fderiv ℝ (f n) x‖ ^ 2) =
        ∫ z in SC c s, ‖fderiv ℝ (Φ ∘ diskExtension (u n)) z‖ ^ 2 := by
      simp only [f, e.norm_fderiv_comp]
      have h := e.measurePreserving.setIntegral_preimage_emb e.toMeasurableEquiv.measurableEmbedding
        (fun z => ‖fderiv ℝ (Φ ∘ diskExtension (u n)) z‖ ^ 2) (SC c s)
      simpa only [hpre] using h
    obtain ⟨_, hiE, hbound⟩ := (hEmb (u n) (Ku n) (hKu n)).2 (SC c s)
      (fun _ hz => ball_subset_closedBall hz.1)
    have hmono := setIntegral_mono_set
      ((integrable_diskMapEnergyDensity g (hKu n)).mono_set inter_subset_right)
      (Eventually.of_forall fun z => hnonneg n z)
      (Eventually.of_forall (hsubset c s))
    rw [htransport] at hi₁
    apply hi₁.trans ((mul_le_mul_of_nonneg_left hbound (by norm_num)).trans ?_)
    have hmul := mul_le_mul_of_nonneg_left hmono hH
    change 2 * (4 * (CΦ : ℝ) ^ 2 * _) ≤ H * _
    calc
      _ = H * (∫ z in SC c s, diskMapEnergyDensity g (diskExtension (u n)) z) := by
        dsimp only [H]
        ring
      _ ≤ _ := hmul
  have hdyadic (c : V) (hc : c ∈ sphere (0 : V) 1) (k : ℕ) :
      (∫ x in Q c (δ / (2 : ℝ) ^ k), G x) ≤ θ ^ k * (H * B) := by
    let s := δ / (2 : ℝ) ^ k
    let a (n : ℕ) := ∫ x in Q c s, ∑ j : Fin 2,
      ‖fderiv ℝ (f n) x (EuclideanSpace.single j 1)‖ ^ 2
    let b (n : ℕ) := ∫ z in CC c s, diskMapEnergyDensity g (diskExtension (u n)) z
    have ha0 (n : ℕ) : 0 ≤ a n := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb0 (n : ℕ) : 0 ≤ b n := integral_nonneg fun z => hnonneg n z
    have hbBound : IsBoundedUnder (· ≤ ·) atTop b := by
      obtain ⟨A, hA⟩ := htotalBound
      refine ⟨A, ?_⟩
      change ∀ᶠ n in atTop, b n ≤ A
      change ∀ᶠ n in atTop, riemannianDiskEnergy g (u n) ≤ A at hA
      filter_upwards [hA] with n hn
      exact (setIntegral_mono_set (integrable_diskMapEnergyDensity g (hKu n))
        (Eventually.of_forall fun z => hnonneg n z)
        (Eventually.of_forall inter_subset_right)).trans hn
    have hlsc := Sobolev.Euclidean.integral_sum_norm_sq_weak_gradient_le_liminf_on_subset
      (S := Q c s)
      (measurableSet_ball.inter measurableSet_ball) inter_subset_left f w hs hw
      (fun n => CΦ * Ku n) hf hrep hweak
    have hlim := le_mul_limsup_of_le_liminf hH ha0 hb0 hbBound
      (fun n => hcolumnbound n c s) hlsc
    have hec : e c ∈ sphere (0 : ℂ) 1 := by
      simpa only [mem_sphere, dist_zero_right, e.norm_map] using hc
    exact hlim.trans ((mul_le_mul_of_nonneg_left (hdec (e c) hec k) hH).trans_eq (by ring))
  let energy (c : sphere (0 : V) 1) (s : ℝ) := ∫ x in Q c s, G x
  have hmono (c : sphere (0 : V) 1) : MonotoneOn (energy c) (Ioc (0 : ℝ) δ) := by
    intro s hs t ht hst
    apply setIntegral_mono_set (hGi.mono_set inter_subset_left)
      (Eventually.of_forall hG0)
    exact Eventually.of_forall (inter_subset_inter_right _ (ball_subset_ball hst))
  obtain ⟨α, C, hα, hα1, hC, hpower⟩ := exists_radius_power_bound_of_dyadic_decay energy
    hδ hθ hθ1 (mul_nonneg hH hB) hmono (fun c k => hdyadic c c.property k)
  exact ⟨α, C, δ, hα, hα1, hC, hδ, fun c hc s hs => hpower ⟨c, hc⟩ s hs⟩

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem exists_uniform_weak_gradient_power_bound_on_truncated_balls
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (ball (0 : V) 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict (ball (0 : V) 1)]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (ball (0 : V) 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (ball (0 : V) 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z))) :
    ∃ α C R₀ : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 ≤ C ∧ 0 < R₀ ∧ R₀ ≤ 1 ∧
      ∀ c ∈ closedBall (0 : V) 1, ∀ s ∈ Ioc (0 : ℝ) R₀,
        (∫ x in ball (0 : V) 1 ∩ ball c s,
          ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hw i).weakGrad x j)‖ ^ 2) ≤ C * s ^ (2 * α) := by
  obtain ⟨αb, Cb, Rb, hαb, _, hCb, hRb, hb⟩ :=
    exists_uniform_boundary_weak_gradient_power_bound
      g (hΦ.of_le (by simp)) hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
      u hu hmin ψ hψ htrace hthird htwothird w hs hw hrep hweak
  obtain ⟨δi, θ, hδi, _, hθ, hθ1, hstep, _⟩ :=
    exists_dyadic_weak_energy_decay_on_interior_balls_of_minimizing_sequence
      g hΦ hN hr hΦN hleft u hu hmin hs w hw hrep hL2 hae hweak
  let A := pullbackMetricCoefficients g r
  let G (x : V) := ∑ j : Fin 2, ‖WithLp.toLp 2 (fun i => (hw i).weakGrad x j)‖ ^ 2
  let e (x : V) := ∑ j : Fin 2, A (w x)
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
    (WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
  have hK : IsCompact (range Φ) := isCompact_range hΦ.continuous
  have hwK : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1), w x ∈ range Φ :=
    hae.mono fun x hx => hK.isClosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hA : ContinuousOn A (range Φ) :=
    (contDiffOn_pullback_metric_coefficients g hN hr).continuousOn.mono hΦN
  have hei : IntegrableOn e (ball (0 : V) 1) :=
    integrable_sum_quadratic_weakGrad hw hK A hA hwK
  have he0 (x : V) : 0 ≤ e x :=
    Finset.sum_nonneg fun j _ => metric_inner_self_nonneg g (r (w x)) _
  have hGi : IntegrableOn G (ball (0 : V) 1) := by
    apply integrable_finsetSum
    intro j _
    have hj : MemLp (fun x => WithLp.toLp 2 (fun i => (hw i).weakGrad x j))
        2 (volume.restrict (ball (0 : V) 1)) :=
      MemLp.of_eval_piLp fun i => (hw i).weakGrad_component_memLp j
    exact hj.norm.integrable_sq
  obtain ⟨A₀, hA₀⟩ := hK.bddAbove_image
    ((@continuous_norm (F →L[ℝ] F →L[ℝ] ℝ) inferInstance).comp_continuousOn hA)
  let L := max A₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have heG : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1), e x ≤ L * G x := by
    filter_upwards [hwK] with x hx
    have hAx : ‖A (w x)‖ ≤ L := (hA₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    dsimp only [e, G]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let X : F := WithLp.toLp 2 (fun i => (hw i).weakGrad x j)
    calc
      A (w x) X X ≤ ‖A (w x) X X‖ := le_abs_self _
      _ ≤ ‖A (w x)‖ * ‖X‖ * ‖X‖ := (A (w x)).le_opNorm₂ X X
      _ ≤ L * ‖X‖ ^ 2 := by nlinarith [sq_nonneg ‖X‖]
  have heBoundary (c : V) (hc : c ∈ sphere (0 : V) 1)
      (s : ℝ) (hs0 : 0 < s) (hsR : s ≤ Rb) :
      (∫ x in ball (0 : V) 1 ∩ ball c s, e x) ≤ (L * Cb) * s ^ (2 * αb) := by
    have hcompare : (∫ x in ball (0 : V) 1 ∩ ball c s, e x) ≤
        L * ∫ x in ball (0 : V) 1 ∩ ball c s, G x := by
      rw [← integral_const_mul]
      exact integral_mono_ae (hei.mono_set inter_subset_left)
        ((hGi.mono_set inter_subset_left).const_mul L)
        (ae_restrict_of_ae_restrict_of_subset inter_subset_left heG)
    exact hcompare.trans ((mul_le_mul_of_nonneg_left (hb c hc s ⟨hs0, hsR⟩) hL).trans_eq
      (by ring))
  obtain ⟨p, δ, K, hp, _, hp2, hδ, hδ8, hK0, hpower⟩ :=
    exists_uniform_cap_power_bound_of_boundary_bound_of_half_contraction hei
      (Eventually.of_forall he0) (mul_pos (by norm_num) hαb) (mul_nonneg hL hCb)
      hRb hδi hθ hθ1 heBoundary hstep
  obtain ⟨CΦ, _, hcoercive⟩ := exists_weak_gradient_norm_sq_le_pullback_metric
    g hΦ hN hr hΦN hleft
  have hGe : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1), G x ≤ (CΦ : ℝ) ^ 2 * e x := by
    filter_upwards [hcoercive 2 (ball (0 : V) 1) isOpen_ball w hw hwK] with x hx
    dsimp only [G, e]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hx j
  refine ⟨p / 2, (CΦ : ℝ) ^ 2 * K, δ, half_pos hp, by linarith,
    mul_nonneg (sq_nonneg _) hK0, hδ, by linarith, ?_⟩
  intro c hc s hs
  have hcompare : (∫ x in ball (0 : V) 1 ∩ ball c s, G x) ≤
      (CΦ : ℝ) ^ 2 * ∫ x in ball (0 : V) 1 ∩ ball c s, e x := by
    rw [← integral_const_mul]
    exact integral_mono_ae (hGi.mono_set inter_subset_left)
      ((hei.mono_set inter_subset_left).const_mul _)
      (ae_restrict_of_ae_restrict_of_subset inter_subset_left hGe)
  have h := hcompare.trans (mul_le_mul_of_nonneg_left (hpower c hc s hs.1 hs.2) (sq_nonneg _))
  have hpE : 2 * (p / 2) = p := by ring
  simpa only [hpE, mul_assoc] using h

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/BoundaryPower.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ClosedDiskExtension.lean ======
section


noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem uniformContinuousOn_representative_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (ball (0 : V) 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict (ball (0 : V) 1)]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (ball (0 : V) 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (ball (0 : V) 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hvc : ContinuousOn v (ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (ball (0 : V) 1)] w) :
    UniformContinuousOn v (ball (0 : V) 1) := by
  obtain ⟨α, C, R₀, hα, _, _, hR₀, _, hpower⟩ :=
    exists_uniform_weak_gradient_power_bound_on_truncated_balls
      g hΦ hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
      u hu hmin ψ hψ htrace hthird htwothird w hs hw hrep hL2 hae hweak
  let hv (i : ι) : DeGiorgi.MemW1pWitness 2 (fun x => v x i) (ball (0 : V) 1) :=
    (hw i).congr (hvw.symm.mono fun x hx => congrArg (fun z : F => z i) hx)
  exact Sobolev.Euclidean.uniformContinuousOn_of_weak_gradient_power_bound_on_truncated_balls
    (C := C) hv hvc hα hR₀ (fun x hx s hs hsR => hpower x hx s ⟨hs, hsR⟩)

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Filter MeasureTheory ContinuousMap
open DifferentialGeometry.Topology
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

theorem exists_closed_disk_extension_of_uniformContinuousOn_embedded_limit
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) 1 r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    {γ : freeLoop M} (u : ℕ → C(closedDisk, M))
    (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (v : V → F) (hv : UniformContinuousOn v (Metric.ball (0 : V) 1))
    (hae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (v x)))
    (τ : C(loopCircle, loopCircle))
    (htrace : Tendsto (fun n => diskTrace (u n)) atTop (𝓝 (γ.comp τ))) :
    ∃ (q : C(closedDisk, M)) (qF : C(closedDisk, F)),
      (∀ z, Φ (q z) = qF z) ∧
      (∀ z (hz : z ∈ Metric.ball (0 : ℂ) 1),
        qF ⟨z, Metric.ball_subset_closedBall hz⟩ = v (Complex.orthonormalBasisOneI.repr z) ∧
        q ⟨z, Metric.ball_subset_closedBall hz⟩ = r (v (Complex.orthonormalBasisOneI.repr z))) ∧
      diskTrace q = γ.comp τ := by
  obtain ⟨Ku, _, B, _, hLip, _, _, _, _, henergy, _, _, _⟩ :=
    exists_embedded_minimizing_sequence_bounds g hΦ hN hr hΦN hleft u hu hmin
  have hΦclosed : IsClosed (range Φ) := (isCompact_range hΦ.continuous).isClosed
  have hvKae : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : V) 1), v x ∈ range Φ :=
    hae.mono fun x hx => hΦclosed.mem_of_tendsto hx
      (Eventually.of_forall fun n => mem_range_self _)
  have hvK : MapsTo v (Metric.ball (0 : V) 1) (range Φ) :=
    MeasureTheory.ContinuousOn.mapsTo_of_ae_mem_closed volume Metric.isOpen_ball
      hΦclosed hv.continuousOn hvKae
  let e := Complex.orthonormalBasisOneI.repr
  let vc : ℂ → F := v ∘ e
  let θ : ℂ → loopCircle := fun z =>
    (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm (radialDirection z)
  let η : ℂ → F := fun z => Φ (γ (τ (θ z)))
  have hemap : MapsTo e (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : V) 1) := by
    intro z hz
    simpa only [Metric.mem_ball, dist_zero_right, e.norm_map] using hz
  have hvc : UniformContinuousOn vc (Metric.ball (0 : ℂ) 1) :=
    hv.comp e.isometry.uniformContinuous.uniformContinuousOn hemap
  have haeC : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) 1),
      Tendsto (fun n => Φ (diskExtension (u n) z)) atTop (𝓝 (vc z)) := by
    have hq := e.measurePreserving.quasiMeasurePreserving.restrict hemap
    have hh := hq.ae hae
    simpa only [e, vc, Function.comp_apply, LinearIsometryEquiv.symm_apply_apply] using hh
  let P : C(M, F) := ⟨Φ, hΦ.continuous⟩
  have htr : Tendsto (fun n => diskTrace (P.comp (u n))) atTop
      (𝓝 (P.comp (γ.comp τ))) := ((continuous_postcomp P).tendsto (γ.comp τ)).comp htrace
  have hboundary (z : ℂ) (hz : ‖z‖ = 1) :
      Tendsto (fun n => Φ (diskExtension (u n) z)) atTop (𝓝 (η z)) := by
    let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have hc : radialDirection z = c := radialDirection_unit c
    have hh := tendstoUniformly_diskExtension_boundary_of_tendsto_diskTrace htr
      (fun _ : Unit => c)
    have hpoint := hh.tendsto_at ()
    change Tendsto (fun n => Φ (u n (diskRetraction z))) atTop
      (𝓝 (Φ (γ (τ ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm c))))) at hpoint
    simpa only [diskExtension, η, θ, hc, Function.comp_apply] using hpoint
  have hη : ContinuousOn η (Metric.sphere (0 : ℂ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hrad : Continuous (fun z : Metric.sphere (0 : ℂ) 1 => radialDirection z) := by
      have hc : Continuous (fun z : Metric.sphere (0 : ℂ) 1 =>
          (⟨(z : ℂ), z.property⟩ : Circle)) := continuous_subtype_val.subtype_mk _
      have heq : (fun z : Metric.sphere (0 : ℂ) 1 => radialDirection z) =
          (fun z : Metric.sphere (0 : ℂ) 1 => (⟨(z : ℂ), z.property⟩ : Circle)) := by
        funext z
        exact radialDirection_unit ⟨z, z.property⟩
      rw [heq]
      exact hc
    exact hΦ.continuous.comp (γ.continuous.comp (τ.continuous.comp
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous.comp hrad)))
  obtain ⟨qF, _, hqFv, hqFη, hqFK⟩ :=
    Analysis.exists_continuous_disk_extension_of_lipschitz_sequence_energy_bound
      (fun n => Φ ∘ diskExtension (u n)) vc η Ku hLip hvc haeC hboundary hη henergy
  have hqrange : range qF ⊆ range Φ :=
    hqFK (range Φ) (isCompact_range hΦ.continuous).isClosed (hvK.comp hemap)
  have hrc : ContinuousOn r (range Φ) := hr.continuousOn.mono hΦN
  let q : C(closedDisk, M) :=
    ⟨r ∘ qF, hrc.comp_continuous qF.continuous (fun z => hqrange (mem_range_self z))⟩
  have hΦq (z : closedDisk) : Φ (q z) = qF z := by
    obtain ⟨m, hm⟩ := hqrange (mem_range_self z)
    change Φ (r (qF z)) = qF z
    rw [← hm, hleft]
  refine ⟨q, qF, hΦq, ?_, ?_⟩
  · intro z hz
    refine ⟨hqFv z hz, ?_⟩
    change r (qF ⟨z, Metric.ball_subset_closedBall hz⟩) = _
    rw [hqFv z hz]
    rfl
  · ext t
    have hz : (diskBoundary t : ℂ) ∈ Metric.sphere (0 : ℂ) 1 :=
      (AddCircle.toCircle t).property
    have hval := hqFη (diskBoundary t : ℂ) hz
    have hθ : θ (diskBoundary t : ℂ) = t := by
      rw [show (diskBoundary t : ℂ) = (AddCircle.toCircle t : ℂ) by rfl]
      dsimp only [θ]
      rw [radialDirection_unit, ← AddCircle.homeomorphCircle_apply one_ne_zero,
        Homeomorph.symm_apply_apply]
    change r (qF (diskBoundary t)) = γ (τ t)
    have hval' : qF (diskBoundary t) = η (diskBoundary t : ℂ) := hval
    rw [hval']
    dsimp only [η]
    rw [hθ, hleft]

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold Set Metric Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace DifferentialGeometry.Geometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]

local notation "F" => EuclideanSpace ℝ ι

theorem exists_closed_disk_extension_of_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Φ : M → F}
    (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ Φ)
    {r : F → M} {N : Set F} (hN : IsOpen N)
    (hr : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ r N)
    (hΦN : range Φ ⊆ N) (hleft : Function.LeftInverse r Φ)
    (γ : freeLoop M) {KΓ J : ℝ≥0}
    (hΓ : LipschitzWith KΓ (fun t : ℝ => Φ (γ (t : loopCircle))))
    (hInv : AntilipschitzWith J (fun θ : loopCircle => Φ (γ θ)))
    {U : Set F} {η : ℝ} (hη : 0 < η)
    (hηU : ∀ p ∈ range Φ, closedBall p η ⊆ U)
    (T : F → F) (LT : ℝ≥0) (hT : Differentiable ℝ T)
    (hLT : ∀ y, ‖fderiv ℝ T y‖ ≤ LT) (hmap : MapsTo T U (range Φ))
    (hfix : ∀ y ∈ range Φ, T y = y)
    (u : ℕ → C(closedDisk, M)) (hu : ∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ)
    (hmin : Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
      (𝓝 (sInf ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ))))
    (ψ : ℕ → CircleDeg1Lift) (hψ : ∀ n, Continuous (ψ n))
    (htrace : ∀ n (t : ℝ), u n (diskBoundary (t : loopCircle)) = γ ((ψ n t : ℝ) : loopCircle))
    (hthird : ∀ n, ψ n (1 / 3 : ℝ) = ψ n 0 + 1 / 3)
    (htwothird : ∀ n, ψ n (2 / 3 : ℝ) = ψ n 0 + 2 / 3)
    (w : V → F)
    (hs : ∀ n i, DeGiorgi.MemW1pWitness 2
      (fun x => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) i)
      (ball (0 : V) 1))
    (hw : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => w x i) (ball (0 : V) 1))
    (hrep : ∀ n i j, (fun x => (hs n i).weakGrad x j) =ᵐ[volume.restrict (ball (0 : V) 1)]
      (fun x => fderiv ℝ (fun y => Φ (diskExtension (u n)
        (Complex.orthonormalBasisOneI.repr.symm y)) i) x (EuclideanSpace.single j 1)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x =>
      Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)) - w x)
      2 (volume.restrict (ball (0 : V) 1))) atTop (𝓝 0))
    (hae : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (w x)))
    (hweak : ∀ i (z : Lp V 2 (volume.restrict (ball (0 : V) 1))),
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness (hs n i)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hw i)) z)))
    (v : V → F) (hvc : ContinuousOn v (ball (0 : V) 1))
    (hvw : v =ᵐ[volume.restrict (ball (0 : V) 1)] w)
    (τ : C(loopCircle, loopCircle))
    (htraceLimit : Tendsto (fun n => diskTrace (u n)) atTop (𝓝 (γ.comp τ))) :
    ∃ (q : C(closedDisk, M)) (qF : C(closedDisk, F)),
      (∀ z, Φ (q z) = qF z) ∧
      (∀ z (hz : z ∈ ball (0 : ℂ) 1),
        qF ⟨z, ball_subset_closedBall hz⟩ = v (Complex.orthonormalBasisOneI.repr z) ∧
        q ⟨z, ball_subset_closedBall hz⟩ = r (v (Complex.orthonormalBasisOneI.repr z))) ∧
      diskTrace q = γ.comp τ := by
  have huc := uniformContinuousOn_representative_of_disk_energy_minimizing_sequence
    g hΦ hN hr hΦN hleft γ hΓ hInv hη hηU T LT hT hLT hmap hfix
    u hu hmin ψ hψ htrace hthird htwothird w hs hw hrep hL2 hae hweak v hvc hvw
  have haev : ∀ᵐ x ∂volume.restrict (ball (0 : V) 1),
      Tendsto (fun n => Φ (diskExtension (u n) (Complex.orthonormalBasisOneI.repr.symm x)))
        atTop (𝓝 (v x)) := by
    filter_upwards [hae, hvw] with x hx hxv
    rwa [hxv]
  exact exists_closed_disk_extension_of_uniformContinuousOn_embedded_limit
    g (hΦ.of_le (by simp)) hN (hr.of_le (by simp)) hΦN hleft u hu hmin v huc haev τ htraceLimit

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Regularity/ClosedDiskExtension.lean ======
