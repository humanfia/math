-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Local.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Classical.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Tools.Mollification.WeakDerivative
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.Basic
import Submission.DG.External.DeGiorgi.SobolevSpace.Witnesses
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative
import Submission.DG.External.DeGiorgi.WeakFormulation.SmoothTests

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Local.lean ======
section


noncomputable section

open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Convolution Pointwise BigOperators

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem convolution_fderiv_eq_convolution_weakPartial_of_support
    {u g : E → ℝ} {i : Fin d} {Ω : Set E}
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω)
    {φ : E → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) (x : E)
    (hsupport : ∀ y, x - y ∈ tsupport φ → y ∈ Ω) :
    ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  classical
  let T : Homeomorph E E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ : E → ℝ := φ ∘ T
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    let h : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      hφ_smooth.comp (contDiff_const.add contDiff_id.neg)
    exact h
  have hψ_compact : HasCompactSupport ψ := by
    simpa [ψ, T, Function.comp] using hφ_compact.comp_homeomorph T
  have hψsupport : tsupport ψ ⊆ Ω := by
    intro y hy
    apply hsupport y
    have hm := tsupport_comp_subset_preimage φ T.continuous hy
    simpa [T, sub_eq_add_neg] using hm
  have key := hweak ψ hψ_smooth hψ_compact hψsupport
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have hraw :=
      (hφ_smooth.differentiable
        (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
          ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg)
    have heq : ψ = φ ∘ ((fun _ : E => x) + -id) := by
      funext y
      simp [ψ, T]
    rw [← heq] at hraw
    rw [hraw.fderiv]
    simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have hkey' :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      have hleft : (∫ t in Ω, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1)) =
          ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        have hn : t ∉ tsupport ψ := fun h => ht (hψsupport h)
        rw [fderiv_of_notMem_tsupport ℝ hn]
        simp
      have hright : (∫ t in Ω, g t * ψ t) = ∫ t, g t * ψ t := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hψsupport h))]
        simp
      simpa only [hleft, hright] using key
    have hderiv_int :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm

theorem mollifyEps_partial_eq_mollifyEps_weakPartial_of_closedBall_subset
    {ε : ℝ} (hε : 0 < ε)
    {u g : E → ℝ} {j : Fin d} {Ω : Set E}
    (hu_local : LocallyIntegrable u (volume : Measure E))
    (hweak : DeGiorgi.HasWeakPartialDeriv (d := d) j g u Ω) (x : E)
    (hball : closedBall x ε ⊆ Ω) :
    (fderiv ℝ (mollifyEps (d := d) hε u) x)
        (EuclideanSpace.single j 1) =
      mollifyEps (d := d) hε g x := by
  classical
  have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) (mollifierEps (d := d) hε) :=
    mollifierEps_smooth hε
  have hη_C1 : ContDiff ℝ 1 (mollifierEps (d := d) hε) :=
    hη_smooth.of_le (by norm_cast)
  have hη_compact : HasCompactSupport (mollifierEps (d := d) hε) :=
    mollifierEps_compactSupport hε
  have hderiv : HasFDerivAt
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        mollifierEps (d := d) hε)
      ((u ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompR E,
        (volume : Measure E)] fderiv ℝ (mollifierEps (d := d) hε)) x) x :=
    hη_compact.hasFDerivAt_convolution_right
      (L := ContinuousLinearMap.lsmul ℝ ℝ) hu_local hη_C1 x
  have hpartial_uη :
      (fderiv ℝ (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        mollifierEps (d := d) hε) x) (EuclideanSpace.single j 1) =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        (fun y => (fderiv ℝ (mollifierEps (d := d) hε) y)
          (EuclideanSpace.single j 1))) x := by
    rw [hderiv.fderiv]
    exact convolution_precompR_apply (𝕜 := ℝ)
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hu_local (hη_compact.fderiv ℝ)
      (hη_smooth.continuous_fderiv (by simp)) x
        (EuclideanSpace.single j 1)
  have hcomm : mollifyEps (d := d) hε u =
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        mollifierEps (d := d) hε) := by
    funext y
    exact mollifyEps_eq_convolution_swap hε u y
  rw [hcomm]
  rw [hpartial_uη]
  have h_swap_convergence : ∀ y : E,
      (u ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)]
        (fun z => (fderiv ℝ (mollifierEps (d := d) hε) z)
          (EuclideanSpace.single j 1))) y =
      ((fun z => (fderiv ℝ (mollifierEps (d := d) hε) z)
          (EuclideanSpace.single j 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure E)] u) y := by
    intro y
    rw [convolution_lsmul, convolution_lsmul_swap]
    refine integral_congr_ae ?_
    filter_upwards with t
    rw [smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h_swap_convergence x]
  have hη_smooth' : ContDiff ℝ (⊤ : ℕ∞) (mollifierEps (d := d) hε) :=
    mollifierEps_smooth hε
  have h_ibp :=
    convolution_fderiv_eq_convolution_weakPartial_of_support
      (d := d) (i := j) (g := g) (u := u) hweak hη_smooth' hη_compact x (fun y hy => by
      apply hball
      rw [mem_closedBall, dist_eq_norm]
      have h := mollifierEps_tsupport_subset_closedBall_eps hε hy
      rw [mem_closedBall, dist_zero_right] at h
      simpa only [norm_sub_rev] using h)
  rw [h_ibp]
  rfl


theorem mollifyEps_second_partial_eq_mollifyEps_weakPartial_on
    {ε : ℝ} (hε : 0 < ε)
    {u du d2u : E → ℝ} {i j : Fin d} {Ω Ω' : Set E}
    (hu : LocallyIntegrable u volume) (hdu : LocallyIntegrable du volume)
    (hfirst : DeGiorgi.HasWeakPartialDeriv i du u Ω)
    (hsecond : DeGiorgi.HasWeakPartialDeriv j d2u du Ω)
    (hΩ' : IsOpen Ω') (hball : ∀ x ∈ Ω', closedBall x ε ⊆ Ω)
    {x : E} (hx : x ∈ Ω') :
    fderiv ℝ (fun y => fderiv ℝ (mollifyEps hε u) y
      (EuclideanSpace.single i 1)) x (EuclideanSpace.single j 1) =
        mollifyEps hε d2u x := by
  have heq : (fun y => fderiv ℝ (mollifyEps hε u) y
      (EuclideanSpace.single i 1)) =ᶠ[𝓝 x] mollifyEps hε du := by
    filter_upwards [hΩ'.mem_nhds hx] with y hy
    exact mollifyEps_partial_eq_mollifyEps_weakPartial_of_closedBall_subset
      hε hu hfirst y (hball y hy)
  rw [heq.fderiv_eq]
  exact mollifyEps_partial_eq_mollifyEps_weakPartial_of_closedBall_subset
    hε hdu hsecond x (hball x hx)

theorem mollifyEps_eq_of_ae_eq_on
    {ε : ℝ} (hε : 0 < ε) {f g : E → ℝ} {Ω : Set E}
    (hΩ : MeasurableSet Ω) (hfg : f =ᵐ[volume.restrict Ω] g)
    (x : E) (hball : closedBall x ε ⊆ Ω) :
    mollifyEps hε f x = mollifyEps hε g x := by
  rw [mollifyEps_eq_convolution_swap, mollifyEps_eq_convolution_swap,
    convolution_lsmul, convolution_lsmul]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hΩ).mp hfg] with y hy
  by_cases hyΩ : y ∈ Ω
  · rw [hy hyΩ]
  · have hzero : mollifierEps hε (x - y) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      apply hyΩ
      apply hball
      have h := mollifierEps_tsupport_subset_closedBall_eps hε hs
      rw [mem_closedBall, dist_eq_norm]
      rw [mem_closedBall, dist_zero_right] at h
      simpa only [norm_sub_rev] using h
    simp only [hzero, smul_eq_mul, mul_zero]

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Local.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Classical.lean ======
section


noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Convolution ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem hasFDerivAt_of_continuous_weak_partials_global
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : Continuous u) (hG : Continuous G)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    {x : V} (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f := fun n => mollifyEps (hε n) u
  let Gε := fun n y => (WithLp.toLp 2 (fun j => mollifyEps (hε n) (fun z => G z j) y) : V)
  let D := fun n y => innerSL ℝ (Gε n y)
  have hcomponent (j : Fin d) : Tendsto
      (fun q : ℕ × V => mollifyEps (hε q.1) (fun z => G z j) q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (G x j)) := by
    have hc : Continuous (fun z => G z j) := (PiLp.continuous_apply 2 _ j).comp hG
    exact ContDiffBump.convolution_tendsto_right
      (φ := fun q : ℕ × V => mollifierBumpEps (hε q.1))
      (hεlim.comp tendsto_fst)
      (Eventually.of_forall fun _ => hc.aestronglyMeasurable)
      (hc.continuousAt.tendsto.comp tendsto_snd) tendsto_snd
  have hGε : Tendsto (fun q : ℕ × V => Gε q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (G x)) := by
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcomponent)
  have hD : TendstoUniformlyOnFilter D (fun y => innerSL ℝ (G y)) atTop (𝓝 x) := by
    rw [tendstoUniformlyOnFilter_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
    have hleft : Tendsto (fun q : ℕ × V => innerSL ℝ (G q.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (innerSL ℝ (G x))) :=
      (innerSL ℝ).continuous.continuousAt.tendsto.comp
      (hG.continuousAt.tendsto.comp tendsto_snd)
    have hright := (innerSL ℝ).continuous.continuousAt.tendsto.comp hGε
    simpa only [D, Function.comp_def, dist_self] using hleft.dist hright
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hderiv : ∀ᶠ q : ℕ × V in atTop ×ˢ 𝓝 x, HasFDerivAt (f q.1) (D q.1 q.2) q.2 := by
    have hn : ∀ᶠ n in atTop, ε n < r / 2 := hεlim.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [hn.prod_mk (Metric.ball_mem_nhds x (half_pos hr))] with q hq
    have hb : closedBall q.2 (ε q.1) ⊆ Ω := by
      apply Subset.trans _ hball
      intro y hy
      exact mem_ball.mpr (by
        linarith [mem_closedBall.mp hy, mem_ball.mp hq.2, dist_triangle y q.2 x])
    have hf := (mollifyEps_contDiff (hε q.1) hu.locallyIntegrable).differentiable
      (by simp) q.2
    have heq : fderiv ℝ (f q.1) q.2 = D q.1 q.2 := by
      apply ContinuousLinearMap.ext
      intro z
      rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z]
      simp only [map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro j hj
      congr 1
      simp only [EuclideanSpace.basisFun_apply]
      change fderiv ℝ (mollifyEps (hε q.1) u) q.2 (EuclideanSpace.single j 1) =
        innerSL ℝ (Gε q.1 q.2) (EuclideanSpace.single j 1)
      rw [mollifyEps_partial_eq_mollifyEps_weakPartial_of_closedBall_subset
        (hε q.1) hu.locallyIntegrable (hweak j) q.2 hb]
      simp only [innerSL_apply_apply, EuclideanSpace.inner_single_right, Gε,
        conj_trivial, one_mul]
    exact heq ▸ hf.hasFDerivAt
  exact hasFDerivAt_of_tendstoUniformlyOnFilter hD hderiv
    (Eventually.of_forall fun y => tendsto_mollifyEps_of_continuous hε hεlim hu y)

theorem hasFDerivAt_of_continuousOn_weak_partials
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) (hG : ContinuousOn G Ω)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    {x : V} (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  let β : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : tsupport β ⊆ Ω := by
    rw [β.tsupport_eq]
    exact (closedBall_subset_ball (by dsimp only [β]; linarith)).trans hball
  let u₁ : V → ℝ := fun y => β y * u y
  let G₁ : V → V := fun y => β y • G y
  have hu₁ : Continuous u₁ :=
    (β.continuous.continuousOn.mul hu).continuous_of_tsupport_subset hΩ
      ((tsupport_mul_subset_left).trans hsupp)
  have hG₁ : Continuous G₁ :=
    (β.continuous.continuousOn.smul hG).continuous_of_tsupport_subset hΩ
      ((tsupport_smul_subset_left _ _).trans hsupp)
  have hsmall : ball x (r / 4) ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have heq (y : V) (hy : y ∈ ball x (r / 4)) : β y = 1 :=
    β.one_of_mem_closedBall (ball_subset_closedBall hy)
  have huAE : u =ᵐ[volume.restrict (ball x (r / 4))] u₁ := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    simp only [u₁, heq y hy, one_mul]
  have hGAE (j : Fin d) : (fun y => G y j) =ᵐ[volume.restrict (ball x (r / 4))]
      (fun y => G₁ y j) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    simp only [G₁, heq y hy, one_smul]
  have hweak₁ (j : Fin d) : DeGiorgi.HasWeakPartialDeriv j (fun y => G₁ y j) u₁
      (ball x (r / 4)) :=
    (DeGiorgi.HasWeakPartialDeriv.restrict isOpen_ball hsmall (hweak j)).congr_ae huAE (hGAE j)
  have hxsmall : x ∈ ball x (r / 4) := mem_ball_self (by positivity)
  have hh := hasFDerivAt_of_continuous_weak_partials_global isOpen_ball hu₁ hG₁ hweak₁ hxsmall
  have hux : u₁ =ᶠ[𝓝 x] u := by
    filter_upwards [ball_mem_nhds x (by positivity : 0 < r / 4)] with y hy
    simp only [u₁, heq y hy, one_mul]
  have hGx : G₁ x = G x := by simp only [G₁, heq x hxsmall, one_smul]
  rw [hGx] at hh
  exact hh.congr_of_eventuallyEq hux.symm

theorem contDiffOn_one_of_continuousOn_weak_partials
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω) (hG : ContinuousOn G Ω)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω) :
    ContDiffOn ℝ 1 u Ω := by
  have hderiv (x : V) (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x :=
    hasFDerivAt_of_continuousOn_weak_partials hΩ hu hG hweak hx
  rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
  refine ⟨fun x hx => (hderiv x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact ((innerSL ℝ).continuous.comp_continuousOn hG).congr fun x hx => (hderiv x hx).fderiv

end DifferentialGeometry.Analysis.Sobolev.Euclidean

namespace DeGiorgi

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem MemW1pWitness.hasFDerivAt_of_continuousOn_weakGrad
    {p : ℝ≥0∞} {u : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : MemW1pWitness p u Ω) (huc : ContinuousOn u Ω)
    {G : V → V} (hGc : ContinuousOn G Ω) (hG : G =ᵐ[volume.restrict Ω] hu.weakGrad)
    {x : V} (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x := by
  apply DifferentialGeometry.Analysis.Sobolev.Euclidean.hasFDerivAt_of_continuousOn_weak_partials
    hΩ huc hGc _ hx
  intro j
  exact (hu.isWeakGrad j).congr_ae Filter.EventuallyEq.rfl
    (hG.symm.mono fun y hy => congrArg (fun a : V => a j) hy)

theorem MemW1pWitness.contDiffOn_one_of_continuousOn_weakGrad
    {p : ℝ≥0∞} {u : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : MemW1pWitness p u Ω) (huc : ContinuousOn u Ω)
    {G : V → V} (hGc : ContinuousOn G Ω) (hG : G =ᵐ[volume.restrict Ω] hu.weakGrad) :
    ContDiffOn ℝ 1 u Ω := by
  apply DifferentialGeometry.Analysis.Sobolev.Euclidean.contDiffOn_one_of_continuousOn_weak_partials
    hΩ huc hGc
  intro j
  exact (hu.isWeakGrad j).congr_ae Filter.EventuallyEq.rfl
    (hG.symm.mono fun y hy => congrArg (fun a : V => a j) hy)

end DeGiorgi

end

noncomputable section
open Set MeasureTheory
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem exists_memW1pWitness_of_contDiffOn_closedBall
    {u : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    {c : V} {R : ℝ} (hball : Metric.closedBall c R ⊆ Ω) (p : ℝ≥0∞) :
    ∃ hw : DeGiorgi.MemW1pWitness p u (Metric.ball c R),
      ∀ x j, hw.weakGrad x j = fderiv ℝ u x (EuclideanSpace.single j 1) := by
  let : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hLp {f : V → ℝ} (hf : ContinuousOn f (Metric.closedBall c R)) :
      MemLp f p (volume.restrict (Metric.ball c R)) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf
    apply MemLp.of_bound ((hf.mono Metric.ball_subset_closedBall).aestronglyMeasurable
      Metric.isOpen_ball.measurableSet) B
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hB x (Metric.ball_subset_closedBall hx)
  let G (x : V) : V := WithLp.toLp 2 fun j => fderiv ℝ u x (EuclideanSpace.single j 1)
  let hw : DeGiorgi.MemW1pWitness p u (Metric.ball c R) :=
    { memLp := hLp (hu.continuousOn.mono hball)
      weakGrad := G
      weakGrad_component_memLp := fun j => hLp
        (((hu.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const).mono hball)
      isWeakGrad := fun j => hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball
        (hu.mono (Metric.ball_subset_closedBall.trans hball)) j }
  exact ⟨hw, fun _ _ => rfl⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ENNReal

namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

theorem MemW1pWitness.weakGrad_ae_eq_smoothGradField_on_ball
    {p : ℝ≥0∞} (hp : 1 ≤ p) {u : V → ℝ} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : MemW1pWitness p u Ω) (hc : ContDiffOn ℝ 1 u Ω)
    {c : V} {R : ℝ} (hball : Metric.closedBall c R ⊆ Ω) :
    hu.weakGrad =ᵐ[volume.restrict (Metric.ball c R)] smoothGradField u := by
  have hsub : Metric.ball c R ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  have hcomp (j : Fin d) : (fun x => hu.weakGrad x j) =ᵐ[
      volume.restrict (Metric.ball c R)] (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) := by
    have hfirst := HasWeakPartialDeriv.restrict Metric.isOpen_ball hsub (hu.isWeakGrad j)
    have hsecond := hasWeakPartialDeriv_of_contDiffOn Metric.isOpen_ball (hc.mono hsub) j
    have hDc : ContinuousOn (fun x => fderiv ℝ u x (EuclideanSpace.single j 1)) Ω :=
      (hc.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
    have hDi : IntegrableOn (fun x => fderiv ℝ u x (EuclideanSpace.single j 1))
        (Metric.ball c R) :=
      ((hDc.mono hball).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall
    exact HasWeakPartialDeriv.ae_eq Metric.isOpen_ball hfirst hsecond
      (((hu.weakGrad_component_memLp j).mono_measure
        (Measure.restrict_mono_set volume hsub)).locallyIntegrable hp) hDi.locallyIntegrable
  filter_upwards [ae_all_iff.mpr hcomp] with x hx
  ext j
  exact hx j

end DeGiorgi

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/WeakDerivative/Classical.lean ======
