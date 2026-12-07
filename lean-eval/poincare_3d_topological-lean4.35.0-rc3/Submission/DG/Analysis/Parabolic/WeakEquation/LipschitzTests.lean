-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/Lp/BoundedLinearPairing.lean, DifferentialGeometry/Topology/LipschitzSupport.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/LocallyLipschitz/CompactSupport.lean, DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Support.lean, DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Holder.lean, DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LipschitzApproximation.lean, DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/NonnegativeApproximation.lean, DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LinearEquivApproximation.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/LipschitzTests.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Normed.Operator.Mul
import Submission.DG.Analysis.Integration.Lp.Bilinear
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Support
import Submission.DG.Analysis.Sobolev.Euclidean.LipschitzW1
import Mathlib.Topology.MetricSpace.Thickening
import Submission.DG.Analysis.Sobolev.Tools.Mollification.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Submission.DG.Analysis.Sobolev.Tools.Mollification.WeakDerivative
import Submission.DG.Analysis.Sobolev.Euclidean.LocallyLipschitz.ChainRule
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/Lp/BoundedLinearPairing.lean ======
section



noncomputable section

namespace MeasureTheory

open Filter
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev.AEStronglyMeasurable
  (clm_apply_of_apply_aestronglyMeasurable)
open scoped Topology

variable {X E F A : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integrable_clm_apply_of_ae_norm_le
    (b : X → E →L[ℝ] F)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M)
    {f : X → E} (hf : Integrable f μ) :
    Integrable (fun x ↦ b x (f x)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ b x (f x)) μ :=
    clm_apply_of_apply_aestronglyMeasurable b hb f hf.aestronglyMeasurable
  refine (hf.norm.const_mul M).mono' hmeas ?_
  filter_upwards [hM] with x hx
  exact ((b x).le_opNorm (f x)).trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem norm_integral_clm_apply_sub_le
    (b : X → E →L[ℝ] F)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M)
    {f g : X → E} (hf : Integrable f μ) (hg : Integrable g μ) :
    ‖(∫ x, b x (f x) ∂μ) - ∫ x, b x (g x) ∂μ‖ ≤
      M * ∫ x, ‖f x - g x‖ ∂μ := by
  rw [← integral_sub (integrable_clm_apply_of_ae_norm_le b hb hM hf)
    (integrable_clm_apply_of_ae_norm_le b hb hM hg)]
  have heq : (fun x ↦ b x (f x) - b x (g x)) =
      fun x ↦ b x (f x - g x) := by
    funext x
    exact ((b x).map_sub (f x) (g x)).symm
  rw [heq]
  calc
    _ ≤ ∫ x, M * ‖f x - g x‖ ∂μ := by
      apply norm_integral_le_of_norm_le ((hf.sub hg).norm.const_mul M)
      filter_upwards [hM] with x hx
      exact ((b x).le_opNorm (f x - g x)).trans
        (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    _ = M * ∫ x, ‖f x - g x‖ ∂μ := integral_const_mul _ _

theorem tendsto_integral_clm_apply_of_tendsto_integral_norm_sub
    {l : Filter A} (b : X → E →L[ℝ] F)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M)
    {f : A → X → E} {g : X → E}
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, b x (f i x) ∂μ) l (𝓝 (∫ x, b x (g x) ∂μ)) := by
  have herr : Tendsto (fun i ↦ (∫ x, b x (f i x) ∂μ) - ∫ x, b x (g x) ∂μ)
      l (𝓝 0) := by
    apply squeeze_zero_norm'
      (hf.mono fun i hi ↦ norm_integral_clm_apply_sub_le b hb hM hi hg)
    simpa only [mul_zero] using hlim.const_mul M
  simpa only [sub_add_cancel, zero_add] using
    herr.add (tendsto_const_nhds (x := ∫ x, b x (g x) ∂μ))

theorem tendsto_integral_clm_apply_of_tendsto_l1
    {l : Filter A} (b : X → E →L[ℝ] F)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M)
    {f : A → Lp E 1 μ} {g : Lp E 1 μ} (hlim : Tendsto f l (𝓝 g)) :
    Tendsto (fun i ↦ ∫ x, b x (f i x) ∂μ) l (𝓝 (∫ x, b x (g x) ∂μ)) := by
  apply tendsto_integral_clm_apply_of_tendsto_integral_norm_sub b hb hM
    (Eventually.of_forall fun i ↦ memLp_one_iff_integrable.mp (Lp.memLp (f i)))
    (memLp_one_iff_integrable.mp (Lp.memLp g))
  have hdist := hlim.dist (tendsto_const_nhds (x := g))
  simp only [dist_self] at hdist
  simp_rw [L1.dist_eq_integral_dist, dist_eq_norm] at hdist
  exact hdist

theorem tendsto_integral_mul_of_tendsto_integral_norm_sub
    {l : Filter A} (c : X → ℝ) (hc : AEStronglyMeasurable c μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, ‖c x‖ ≤ M)
    {f : A → X → ℝ} {g : X → ℝ}
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (hlim : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, c x * f i x ∂μ) l (𝓝 (∫ x, c x * g x ∂μ)) := by
  let b : X → ℝ →L[ℝ] ℝ := fun x ↦ ContinuousLinearMap.lsmul ℝ ℝ (c x)
  have hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ := by
    intro v
    simpa only [b, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hc.mul_const v
  have hB : ∀ᵐ x ∂μ, ‖b x‖ ≤ M := by
    filter_upwards [hM] with x hx
    exact (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℝ) (E := ℝ) (c x)).trans hx
  simpa only [b, ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
    tendsto_integral_clm_apply_of_tendsto_integral_norm_sub b hb hB hf hg hlim

theorem tendsto_integral_clm_apply_add_mul_of_tendsto_integral_norm_sub
    {l : Filter A} (b : X → E →L[ℝ] ℝ) (c : X → ℝ)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    (hc : AEStronglyMeasurable c μ)
    {M N : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M) (hN : ∀ᵐ x ∂μ, ‖c x‖ ≤ N)
    {u : A → X → E} {v : X → E} {f : A → X → ℝ} {g : X → ℝ}
    (hu : ∀ᶠ i in l, Integrable (u i) μ) (hv : Integrable v μ)
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (hulim : Tendsto (fun i ↦ ∫ x, ‖u i x - v x‖ ∂μ) l (𝓝 0))
    (hflim : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, b x (u i x) + c x * f i x ∂μ)
      l (𝓝 (∫ x, b x (v x) + c x * g x ∂μ)) := by
  have hsum :=
    (tendsto_integral_clm_apply_of_tendsto_integral_norm_sub b hb hM hu hv hulim).add
      (tendsto_integral_mul_of_tendsto_integral_norm_sub c hc hN hf hg hflim)
  rw [← integral_add (integrable_clm_apply_of_ae_norm_le b hb hM hv)
    (hg.bdd_mul hc hN)] at hsum
  refine hsum.congr' ?_
  filter_upwards [hu, hf] with i hui hfi
  exact (integral_add (integrable_clm_apply_of_ae_norm_le b hb hM hui)
    (hfi.bdd_mul hc hN)).symm

theorem integral_clm_apply_add_mul_nonneg_of_tendsto_integral_norm_sub
    {l : Filter A} [NeBot l] (b : X → E →L[ℝ] ℝ) (c : X → ℝ)
    (hb : ∀ v, AEStronglyMeasurable (fun x ↦ b x v) μ)
    (hc : AEStronglyMeasurable c μ)
    {M N : ℝ} (hM : ∀ᵐ x ∂μ, ‖b x‖ ≤ M) (hN : ∀ᵐ x ∂μ, ‖c x‖ ≤ N)
    {u : A → X → E} {v : X → E} {f : A → X → ℝ} {g : X → ℝ}
    (hu : ∀ᶠ i in l, Integrable (u i) μ) (hv : Integrable v μ)
    (hf : ∀ᶠ i in l, Integrable (f i) μ) (hg : Integrable g μ)
    (hulim : Tendsto (fun i ↦ ∫ x, ‖u i x - v x‖ ∂μ) l (𝓝 0))
    (hflim : Tendsto (fun i ↦ ∫ x, ‖f i x - g x‖ ∂μ) l (𝓝 0))
    (hnonneg : ∀ᶠ i in l, 0 ≤ ∫ x, b x (u i x) + c x * f i x ∂μ) :
    0 ≤ ∫ x, b x (v x) + c x * g x ∂μ := by
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_integral_clm_apply_add_mul_of_tendsto_integral_norm_sub
      b c hb hc hM hN hu hv hf hg hulim hflim) hnonneg

end MeasureTheory
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/Lp/BoundedLinearPairing.lean ======

-- ====== begin DifferentialGeometry/Topology/LipschitzSupport.lean ======
section



namespace LocallyLipschitzOn

open Filter Set
open scoped Topology

theorem locallyLipschitz_of_tsupport_subset
    {X F : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace F] [Zero F]
    {Ω : Set X} (hΩ : IsOpen Ω) {u : X → F}
    (hu : LocallyLipschitzOn Ω u) (hsupport : tsupport u ⊆ Ω) : LocallyLipschitz u := by
  intro x
  by_cases hx : x ∈ Ω
  · obtain ⟨C, V, hV, hC⟩ := hu hx
    exact ⟨C, V, by simpa only [hΩ.nhdsWithin_eq hx] using hV, hC⟩
  · refine ⟨0, (tsupport u)ᶜ,
      (isClosed_tsupport u).isOpen_compl.mem_nhds (fun h => hx (hsupport h)), ?_⟩
    intro y hy z hz
    rw [image_eq_zero_of_notMem_tsupport hy, image_eq_zero_of_notMem_tsupport hz,
      edist_self]
    exact bot_le

end LocallyLipschitzOn
end
-- ====== end DifferentialGeometry/Topology/LipschitzSupport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/LocallyLipschitz/CompactSupport.lean ======
section



namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

open scoped NNReal

variable {d : ℕ}

theorem exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyLipschitz u) (huc : HasCompactSupport u) :
    ∃ C : ℝ≥0, LipschitzWith C u := by
  obtain ⟨B₀, hB₀⟩ := huc.exists_bound_of_continuous hu.continuous
  let B : ℝ≥0 := ⟨max B₀ 0, le_max_right _ _⟩
  have hB : ∀ x, edist (u x) 0 ≤ B := by
    intro x
    rw [edist_zero_right, enorm_eq_nnnorm, ENNReal.coe_le_coe]
    exact_mod_cast (hB₀ x).trans (le_max_left B₀ 0)
  exact lip_of_local_comp hu huc hB

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/LocallyLipschitz/CompactSupport.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Support.lean ======
section



noncomputable section

namespace DifferentialGeometry.Analysis.Sobolev

open MeasureTheory Metric Set
open scoped Pointwise Convolution

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem mollifyEps_nonneg {ε : ℝ} (hε : 0 < ε)
    {u : E → ℝ} (hu : ∀ x, 0 ≤ u x) (x : E) :
    0 ≤ mollifyEps hε u x := by
  rw [mollifyEps_apply]
  exact integral_nonneg fun y => mul_nonneg (mollifierEps_nonneg hε y) (hu (x - y))

theorem tsupport_mollifyEps_subset_cthickening {ε : ℝ} (hε : 0 < ε) (u : E → ℝ) :
    tsupport (mollifyEps hε u) ⊆ cthickening ε (tsupport u) := by
  apply closure_minimal _ isClosed_cthickening
  have hs : Function.support (mollifyEps hε u) ⊆
      Function.support (mollifierEps hε) + Function.support u :=
    support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ)
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hs hx
  apply mem_cthickening_of_dist_le (y + z) z ε (tsupport u) (subset_closure hz)
  have hyε := mollifierEps_support_subset_closedBall_eps hε hy
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hyε

theorem exists_isCompact_tsupport_mollifyEps_subset
    {u : E → ℝ} (hu : HasCompactSupport u)
    {Ω : Set E} (hΩ : IsOpen Ω) (huΩ : tsupport u ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧
      tsupport u ⊆ K ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ε ≤ δ →
        tsupport (mollifyEps hε u) ⊆ K := by
  obtain ⟨δ, hδ, hδΩ⟩ := hu.exists_cthickening_subset_open hΩ huΩ
  refine ⟨δ, hδ, cthickening δ (tsupport u), hu.cthickening, hδΩ,
    self_subset_cthickening _, ?_⟩
  intro ε hε hεδ
  exact (tsupport_mollifyEps_subset_cthickening hε u).trans
    (cthickening_mono hεδ (tsupport u))

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Support.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Holder.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped Convolution NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

private theorem integrable_mollifier_mul {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y => mollifierEps hε y * f (x - y)) volume := by
  exact ((mollifierEps_continuous hε).mul
    (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      ((mollifierEps_compactSupport hε).mul_right)

theorem le_mollifyEps_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, c ≤ f x) (x : EuclideanSpace ℝ (Fin d)) :
    c ≤ mollifyEps hε f x := by
  calc
    c = ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]
    _ ≤ mollifyEps hε f x := by
      rw [mollifyEps_apply]
      exact integral_mono ((mollifierEps_integrable hε).mul_const c)
        (integrable_mollifier_mul hε hf x) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))

theorem mollifyEps_le_of_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) {c : ℝ}
    (hc : ∀ x, f x ≤ c) (x : EuclideanSpace ℝ (Fin d)) :
    mollifyEps hε f x ≤ c := by
  calc
    mollifyEps hε f x ≤ ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * c := by
      rw [mollifyEps_apply]
      exact integral_mono (integrable_mollifier_mul hε hf x)
        ((mollifierEps_integrable hε).mul_const c) (fun y =>
          mul_le_mul_of_nonneg_left (hc _) (mollifierEps_nonneg hε y))
    _ = c := by rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]

private theorem norm_mollifyEps_sub_le {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f)
    {x y : EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hC : ∀ z, ‖f (x - z) - f (y - z)‖ ≤ C) :
    ‖mollifyEps hε f x - mollifyEps hε f y‖ ≤ C := by
  rw [mollifyEps_apply, mollifyEps_apply,
    ← integral_sub (integrable_mollifier_mul hε hf x) (integrable_mollifier_mul hε hf y)]
  calc
    ‖∫ z, mollifierEps hε z * f (x - z) - mollifierEps hε z * f (y - z)‖ ≤
        ∫ z, mollifierEps hε z * C := by
      apply norm_integral_le_of_norm_le ((mollifierEps_integrable hε).mul_const C)
      filter_upwards with z
      rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (mollifierEps_nonneg hε z)]
      exact mul_le_mul_of_nonneg_left (hC z) (mollifierEps_nonneg hε z)
    _ = C := by rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]

theorem holderWith_mollifyEps {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) :
    HolderWith K α (mollifyEps hε f) := by
  intro x y
  have hnorm : dist (mollifyEps hε f x) (mollifyEps hε f y) ≤
      (K : ℝ) * dist x y ^ (α : ℝ) := by
    rw [dist_eq_norm]
    apply norm_mollifyEps_sub_le hε (hf.continuous hα)
    intro z
    simpa only [← dist_eq_norm, dist_sub_right] using hf.dist_le (x - z) (y - z)
  rw [edist_dist, edist_dist]
  calc
    ENNReal.ofReal (dist (mollifyEps hε f x) (mollifyEps hε f y)) ≤
        ENNReal.ofReal ((K : ℝ) * dist x y ^ (α : ℝ)) := ENNReal.ofReal_le_ofReal hnorm
    _ = _ := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]

theorem norm_mollifyEps_sub_le_of_holderWith {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {K α : ℝ≥0}
    (hα : 0 < α) (hf : HolderWith K α f) (x : EuclideanSpace ℝ (Fin d)) :
    ‖mollifyEps hε f x - f x‖ ≤ (K : ℝ) * ε ^ (α : ℝ) := by
  have hc : (∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y * f x) = f x := by
    rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]
  rw [mollifyEps_apply, ← hc,
    ← integral_sub (integrable_mollifier_mul hε (hf.continuous hα) x)
      ((mollifierEps_integrable hε).mul_const (f x))]
  calc
    ‖∫ y, mollifierEps hε y * f (x - y) - mollifierEps hε y * f x‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin d), mollifierEps hε y *
        ((K : ℝ) * ε ^ (α : ℝ)) := by
      apply norm_integral_le_of_norm_le
        ((mollifierEps_integrable hε).mul_const ((K : ℝ) * ε ^ (α : ℝ)))
      filter_upwards with y
      by_cases hy : mollifierEps hε y = 0
      · simp only [hy, zero_mul, sub_self, norm_zero, le_refl]
      · have hynorm : ‖y‖ ≤ ε := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using
            mollifierEps_support_subset_closedBall_eps hε hy
        have hdist : dist (x - y) x ≤ ε := by
          simpa [dist_eq_norm] using hynorm
        have hbound : ‖f (x - y) - f x‖ ≤ (K : ℝ) * ε ^ (α : ℝ) := by
          simpa only [← dist_eq_norm] using hf.dist_le_of_le hdist
        rw [← mul_sub, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg (mollifierEps_nonneg hε y)]
        exact mul_le_mul_of_nonneg_left hbound (mollifierEps_nonneg hε y)
    _ = _ := by rw [integral_mul_const, mollifierEps_integral_eq_one, one_mul]

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/Holder.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LipschitzApproximation.lean ======
section



noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem lipschitzWith_mollifyEps {ε : ℝ} (hε : 0 < ε)
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    LipschitzWith C (mollifyEps hε u) :=
  holderWith_one.mp (holderWith_mollifyEps hε zero_lt_one hu.holderWith)

theorem ae_tendsto_partial_mollifyEps_of_lipschitzWith
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε l (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (i : Fin d) :
    ∀ᵐ x ∂volume, Tendsto
      (fun n => fderiv ℝ (mollifyEps (hε n) u) x (EuclideanSpace.single i 1))
      l (𝓝 (fderiv ℝ u x (EuclideanSpace.single i 1))) := by
  let g : E → ℝ := fun x => fderiv ℝ u x (EuclideanSpace.single i 1)
  have hg : LocallyIntegrable g volume := by
    apply (memLp_top_of_bound
      (measurable_fderiv_apply_const ℝ u (EuclideanSpace.single i 1)).aestronglyMeasurable
      ((C : ℝ) * ‖EuclideanSpace.single i (1 : ℝ)‖) ?_).locallyIntegrable le_top
    filter_upwards with x
    exact ((fderiv ℝ u x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))
  have hweak := Euclidean.hasWeakPartialDeriv_fderiv_of_lipschitzOnWith
    isOpen_univ hu.lipschitzOnWith i
  filter_upwards [ae_tendsto_mollifyEps_of_locallyIntegrable hε hεlim hg] with x hx
  simpa only [mollifyEps_partial_eq_mollifyEps_weakPartial
    _ hu.continuous.locallyIntegrable hweak, g] using hx

theorem tendsto_integral_norm_mollifyEps_sub_of_lipschitzWith
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s : Set E} [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ x in s, ‖mollifyEps (hε n) u x - u x‖)
      atTop (𝓝 0) := by
  have hlim : ∀ x, Tendsto (fun n => mollifyEps (hε n) u x - u x) atTop (𝓝 0) := by
    intro x
    simpa only [sub_self] using
      (tendsto_mollifyEps_of_continuous hε hεlim hu.continuous x).sub
        (tendsto_const_nhds (x := u x))
  have hsmall : ∀ᶠ n in atTop, ε n ≤ 1 :=
    (hεlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ hn => hn.le
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict s,
      ‖‖mollifyEps (hε n) u x - u x‖‖ ≤ (C : ℝ) := by
    filter_upwards [hsmall] with n hn
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hb := norm_mollifyEps_sub_le_of_holderWith (hε n) zero_lt_one hu.holderWith x
    simp only [NNReal.coe_one, Real.rpow_one] at hb
    exact hb.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hn C.coe_nonneg)
  have hnormlim : ∀ᵐ x ∂volume.restrict s,
      Tendsto (fun n => ‖mollifyEps (hε n) u x - u x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards with x
    simpa only [norm_zero] using (hlim x).norm
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict s) (fun _ : E => (C : ℝ))
    (F := fun n x => ‖mollifyEps (hε n) u x - u x‖) (f := fun _ => (0 : ℝ))
    (Eventually.of_forall fun n =>
      ((mollifyEps_continuous (hε n) hu.continuous.locallyIntegrable).sub
        hu.continuous).norm.aestronglyMeasurable) hbound (integrable_const _) hnormlim

theorem ae_tendsto_fderiv_mollifyEps_of_lipschitzWith
    {ι : Type*} {l : Filter ι} {ε : ι → ℝ}
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε l (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    ∀ᵐ x ∂volume, Tendsto (fun n => fderiv ℝ (mollifyEps (hε n) u) x)
      l (𝓝 (fderiv ℝ u x)) := by
  let e₁ : E ≃L[ℝ] Fin d → ℝ := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
  let e : (E →L[ℝ] ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (e₁.arrowCongr (1 : ℝ ≃L[ℝ] ℝ)).trans (ContinuousLinearEquiv.piRing (Fin d))
  filter_upwards [ae_all_iff.mpr
    (fun i => ae_tendsto_partial_mollifyEps_of_lipschitzWith hε hεlim hu i)] with x hx
  have he : Tendsto (fun n => e (fderiv ℝ (mollifyEps (hε n) u) x))
      l (𝓝 (e (fderiv ℝ u x))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    exact hx i
  simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
    (e.symm.continuous.tendsto (e (fderiv ℝ u x))).comp he

theorem tendsto_integral_norm_fderiv_mollifyEps_sub_of_lipschitzWith
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u)
    {s : Set E} [IsFiniteMeasure (volume.restrict s)] :
    Tendsto (fun n => ∫ x in s, ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖)
      atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun x => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖)
      (volume.restrict s) :=
    ((measurable_fderiv ℝ _).sub (measurable_fderiv ℝ _)).norm.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ x ∂volume.restrict s,
      ‖‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖‖ ≤ 2 * (C : ℝ) := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (by
      have h₁ := norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mollifyEps (hε n) hu)
        (x₀ := x)
      have h₂ := norm_fderiv_le_of_lipschitz ℝ hu (x₀ := x)
      linarith only [h₁, h₂])
  have hlim : ∀ᵐ x ∂volume.restrict s, Tendsto
      (fun n => ‖fderiv ℝ (mollifyEps (hε n) u) x - fderiv ℝ u x‖) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_mono Measure.restrict_le_self
      (ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hu)] with x hx
    simpa only [sub_self, norm_zero] using (hx.sub (tendsto_const_nhds (x := fderiv ℝ u x))).norm
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (μ := volume.restrict s) (fun _ : E => 2 * (C : ℝ))
    hmeas (integrable_const _) hbound hlim

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LipschitzApproximation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/NonnegativeApproximation.lean ======
section



noncomputable section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

private theorem integrable_fderiv_of_lipschitzWith_hasCompactSupport
    {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (huc : HasCompactSupport u) :
    Integrable (fderiv ℝ u) volume := by
  have hbound : Integrable ((tsupport u).indicator (fun _ : E => (C : ℝ))) volume :=
    (integrableOn_const huc.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport u).measurableSet
  refine hbound.mono' (measurable_fderiv ℝ u).aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ tsupport u
  · rw [Set.indicator_of_mem hx]
    exact norm_fderiv_le_of_lipschitz ℝ hu
  · rw [Set.indicator_of_notMem hx, fderiv_of_notMem_tsupport ℝ hx, norm_zero]

theorem exists_nonneg_smooth_compactSupport_approx_of_locallyLipschitz
    {u : E → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hunonneg : ∀ x, 0 ≤ u x) {Ω : Set E} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      Integrable u volume ∧ Integrable (fderiv ℝ u) volume ∧
      ∃ v : ℕ → E → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ Integrable (v n) volume ∧ Integrable (fderiv ℝ (v n)) volume) ∧
        Tendsto (fun n => ∫ x, ‖v n x - u x‖) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Euclidean.exists_lipschitzWith_of_locallyLipschitz_hasCompactSupport hu huc
  obtain ⟨δ, hδ, K, hK, hKΩ, huK, hmollK⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset huc hΩ hsupport
  let ε : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεδ (n : ℕ) : ε n ≤ δ := by
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n] : 1 ≤ (n : ℝ) + 1)
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  let v : ℕ → E → ℝ := fun n => mollifyEps (hε n) u
  have hvK (n : ℕ) : tsupport (v n) ⊆ K := hmollK (ε n) (hε n) (hεδ n)
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
  refine ⟨K, hK, hKΩ, huK, hu.continuous.integrable_of_hasCompactSupport huc,
    integrable_fderiv_of_lipschitzWith_hasCompactSupport hC huc, v, ?_, ?_, ?_⟩
  · intro n
    have hvsmooth := mollifyEps_contDiff (hε n) hu.continuous.locallyIntegrable
    have hvc := mollifyEps_hasCompactSupport (hε n) huc
    exact ⟨hvsmooth, hvK n, mollifyEps_nonneg (hε n) hunonneg,
      hvsmooth.continuous.integrable_of_hasCompactSupport hvc,
      integrable_fderiv_of_lipschitzWith_hasCompactSupport
        (lipschitzWith_mollifyEps (hε n) hC) hvc⟩
  · have hlim := tendsto_integral_norm_mollifyEps_sub_of_lipschitzWith
      (s := K) hε hεlim hC
    apply hlim.congr
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hux : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (huK h))
    have hvx : v n x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hvK n h))
    simp only [v] at hvx
    simp only [hux, hvx, sub_self, norm_zero]
  · have hlim := tendsto_integral_norm_fderiv_mollifyEps_sub_of_lipschitzWith
      (s := K) hε hεlim hC
    apply hlim.congr
    intro n
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hux := fderiv_of_notMem_tsupport ℝ (fun h => hx (huK h))
    have hvx := fderiv_of_notMem_tsupport ℝ (fun h => hx (hvK n h))
    simp only [v] at hvx
    simp only [hux, hvx, sub_self, norm_zero]

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/NonnegativeApproximation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LinearEquivApproximation.lean ======
section



noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_nonneg_smooth_compactSupport_approx_of_measurePreserving
    (e : X ≃L[ℝ] E) (he : MeasurePreserving e μ volume)
    {u : X → ℝ} (hu : LocallyLipschitz u) (huc : HasCompactSupport u)
    (hunonneg : ∀ x, 0 ≤ u x) {Ω : Set X} (hΩ : IsOpen Ω) (hsupport : tsupport u ⊆ Ω) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ Ω ∧ tsupport u ⊆ K ∧
      Integrable u μ ∧ Integrable (fderiv ℝ u) μ ∧
      ∃ v : ℕ → X → ℝ,
        (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
          (∀ x, 0 ≤ v n x) ∧ Integrable (v n) μ ∧ Integrable (fderiv ℝ (v n)) μ) ∧
        Tendsto (fun n => ∫ x, ‖v n x - u x‖ ∂μ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ∂μ) atTop (𝓝 0) := by
  let u' : E → ℝ := u ∘ e.symm
  let Ω' : Set E := e.symm ⁻¹' Ω
  have hemb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hu' : LocallyLipschitz u' := hu.comp e.symm.toContinuousLinearMap.lipschitzWith.locallyLipschitz
  have huc' : HasCompactSupport u' := huc.comp_homeomorph e.symm.toHomeomorph
  have hu'support : tsupport u' ⊆ Ω' :=
    (tsupport_comp_subset_preimage u e.symm.continuous).trans (preimage_mono hsupport)
  obtain ⟨K', hK', hKΩ', hu'K, hu'Int, hdu'Int, v', hv', hlim', hdlim'⟩ :=
    exists_nonneg_smooth_compactSupport_approx_of_locallyLipschitz hu' huc'
      (fun x => hunonneg (e.symm x)) (hΩ.preimage e.symm.continuous) hu'support
  let K : Set X := e ⁻¹' K'
  let v : ℕ → X → ℝ := fun n => v' n ∘ e
  have hu'e : u' ∘ e = u := by funext x; simp only [u', Function.comp_apply, e.symm_apply_apply]
  have hK : IsCompact K := by
    dsimp only [K]
    rw [← e.image_symm_eq_preimage]
    exact hK'.image e.symm.continuous
  have hKΩ : K ⊆ Ω := by
    intro x hx
    have h := hKΩ' hx
    simpa only [Ω', mem_preimage, e.symm_apply_apply] using h
  have huK : tsupport u ⊆ K := by
    rw [← hu'e]
    exact (tsupport_comp_subset_preimage u' e.continuous).trans (preimage_mono hu'K)
  let T : (E →L[ℝ] ℝ) →L[ℝ] X →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ X E ℝ).flip e.toContinuousLinearMap
  have hderiv (f : E → ℝ) (x : X) :
      fderiv ℝ (f ∘ e) x = T (fderiv ℝ f (e x)) := e.comp_right_fderiv
  have hdu (x : X) : fderiv ℝ u x = T (fderiv ℝ u' (e x)) := by
    rw [← hu'e]
    exact hderiv u' x
  have hdInt (f : E → ℝ) (hf : Integrable (fderiv ℝ f) volume) :
      Integrable (fderiv ℝ (f ∘ e)) μ := by
    have h := T.integrable_comp (he.integrable_comp_of_integrable hf)
    rw [show fderiv ℝ (f ∘ e) = (fun x => T (fderiv ℝ f (e x))) by
      funext x
      exact hderiv f x]
    exact h
  have huInt : Integrable u μ := by
    simpa only [hu'e] using he.integrable_comp_of_integrable hu'Int
  have hduInt : Integrable (fderiv ℝ u) μ := by
    simpa only [hu'e] using hdInt u' hdu'Int
  have hv (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (v n) ∧ tsupport (v n) ⊆ K ∧
      (∀ x, 0 ≤ v n x) ∧ Integrable (v n) μ ∧ Integrable (fderiv ℝ (v n)) μ := by
    refine ⟨(hv' n).1.comp e.contDiff, ?_, (fun x => (hv' n).2.2.1 (e x)),
      he.integrable_comp_of_integrable (hv' n).2.2.2.1, hdInt (v' n) (hv' n).2.2.2.2⟩
    exact (tsupport_comp_subset_preimage (v' n) e.continuous).trans
      (preimage_mono (hv' n).2.1)
  refine ⟨K, hK, hKΩ, huK, huInt, hduInt, v, hv, ?_, ?_⟩
  · have heq (n : ℕ) : (∫ x, ‖v n x - u x‖ ∂μ) = ∫ y, ‖v' n y - u' y‖ := by
      simpa only [v, Function.comp_apply, u', e.symm_apply_apply] using
        he.integral_comp hemb (fun y => ‖v' n y - u' y‖)
    simpa only [heq] using hlim'
  · have hbound (n : ℕ) :
        (∫ x, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ∂μ) ≤
          ‖T‖ * ∫ y, ‖fderiv ℝ (v' n) y - fderiv ℝ u' y‖ := by
      calc
        _ ≤ ∫ x, ‖T‖ * ‖fderiv ℝ (v' n) (e x) - fderiv ℝ u' (e x)‖ ∂μ := by
          apply integral_mono ((hv n).2.2.2.2.sub hduInt).norm
            ((he.integrable_comp_of_integrable
              (((hv' n).2.2.2.2.sub hdu'Int).norm)).const_mul ‖T‖)
          intro x
          change ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ≤
            ‖T‖ * ‖fderiv ℝ (v' n) (e x) - fderiv ℝ u' (e x)‖
          rw [hdu, show fderiv ℝ (v n) x = T (fderiv ℝ (v' n) (e x)) from hderiv _ x,
            ← T.map_sub]
          exact T.le_opNorm _
        _ = _ := by
          rw [integral_const_mul]
          exact congrArg (fun r => ‖T‖ * r)
            (he.integral_comp hemb (fun y => ‖fderiv ℝ (v' n) y - fderiv ℝ u' y‖))
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) hbound
    simpa only [mul_zero] using hdlim'.const_mul ‖T‖

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Tools/Mollification/LinearEquivApproximation.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/LipschitzTests.lean ======
section



noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace DifferentialGeometry.Analysis

variable {d : ℕ}

theorem integrable_and_integral_fderiv_add_mul_nonneg_of_smooth_tests_of_measurePreserving
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (e : X ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (he : MeasurePreserving e μ volume)
    {Ω : Set X} (hΩ : IsOpen Ω)
    (b : X → (X →L[ℝ] ℝ) →L[ℝ] ℝ) (c : X → ℝ)
    (hb : ∀ v, AEStronglyMeasurable (fun x => b x v) (μ.restrict Ω))
    (hc : AEStronglyMeasurable c (μ.restrict Ω))
    (hbound : ∀ K : Set X, IsCompact K → K ⊆ Ω → ∃ M N : ℝ,
      (∀ᵐ x ∂μ.restrict K, ‖b x‖ ≤ M) ∧
      (∀ᵐ x ∂μ.restrict K, ‖c x‖ ≤ N))
    (hweak : ∀ φ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
        0 ≤ ∫ x, b x (fderiv ℝ φ x) + c x * φ x ∂μ)
    {u : X → ℝ} (hu : LocallyLipschitzOn Ω u) (huc : HasCompactSupport u)
    (husupport : tsupport u ⊆ Ω) (hunonneg : ∀ x, 0 ≤ u x) :
    Integrable (fun x => b x (fderiv ℝ u x) + c x * u x) μ ∧
      0 ≤ ∫ x, b x (fderiv ℝ u x) + c x * u x ∂μ := by
  obtain ⟨K, hK, hKΩ, huK, huInt, hduInt, v, hv, hlim, hdlim⟩ :=
    Sobolev.exists_nonneg_smooth_compactSupport_approx_of_measurePreserving e he
      (hu.locallyLipschitz_of_tsupport_subset hΩ husupport) huc hunonneg hΩ husupport
  obtain ⟨M, N, hM, hN⟩ := hbound K hK hKΩ
  have hbK (w : X →L[ℝ] ℝ) : AEStronglyMeasurable (fun x => b x w) (μ.restrict K) :=
    (hb w).mono_measure (Measure.restrict_mono hKΩ le_rfl)
  have hcK : AEStronglyMeasurable c (μ.restrict K) :=
    hc.mono_measure (Measure.restrict_mono hKΩ le_rfl)
  have hzero {f : X → ℝ} (hfK : tsupport f ⊆ K) (x : X) (hx : x ∉ K) :
      b x (fderiv ℝ f x) + c x * f x = 0 := by
    have hxs : x ∉ tsupport f := fun h => hx (hfK h)
    rw [fderiv_of_notMem_tsupport ℝ hxs, image_eq_zero_of_notMem_tsupport hxs,
      map_zero, mul_zero, add_zero]
  have hrestrict {f : X → ℝ} (hfK : tsupport f ⊆ K) :
      (∫ x in K, b x (fderiv ℝ f x) + c x * f x ∂μ) =
        ∫ x, b x (fderiv ℝ f x) + c x * f x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hfK)
  have huIntK : Integrable u (μ.restrict K) := huInt.mono_measure Measure.restrict_le_self
  have hduIntK : Integrable (fderiv ℝ u) (μ.restrict K) :=
    hduInt.mono_measure Measure.restrict_le_self
  have hresIntK : Integrable (fun x => b x (fderiv ℝ u x) + c x * u x)
      (μ.restrict K) :=
    (integrable_clm_apply_of_ae_norm_le b hbK hM hduIntK).add (huIntK.bdd_mul hcK hN)
  have hresInt : Integrable (fun x => b x (fderiv ℝ u x) + c x * u x) μ :=
    (integrableOn_iff_integrable_of_support_subset
      (Function.support_subset_iff'.mpr (hzero huK))).mp hresIntK
  have hvInt (n : ℕ) : Integrable (v n) (μ.restrict K) :=
    (hv n).2.2.2.1.mono_measure Measure.restrict_le_self
  have hdvInt (n : ℕ) : Integrable (fderiv ℝ (v n)) (μ.restrict K) :=
    (hv n).2.2.2.2.mono_measure Measure.restrict_le_self
  have hlimK : Tendsto (fun n => ∫ x in K, ‖v n x - u x‖ ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hlim
    intro n
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) (((hv n).2.2.2.1.sub huInt).norm)
  have hdlimK : Tendsto
      (fun n => ∫ x in K, ‖fderiv ℝ (v n) x - fderiv ℝ u x‖ ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => norm_nonneg _) _ hdlim
    intro n
    exact integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => norm_nonneg _) (((hv n).2.2.2.2.sub hduInt).norm)
  have hnonneg : ∀ᶠ n in atTop, 0 ≤ ∫ x in K, b x (fderiv ℝ (v n) x) + c x * v n x ∂μ := by
    apply Eventually.of_forall
    intro n
    rw [hrestrict (hv n).2.1]
    exact hweak (v n) (hv n).1 (hK.of_isClosed_subset (isClosed_tsupport _) (hv n).2.1)
      ((hv n).2.1.trans hKΩ) (hv n).2.2.1
  refine ⟨hresInt, ?_⟩
  rw [← hrestrict huK]
  exact integral_clm_apply_add_mul_nonneg_of_tendsto_integral_norm_sub b c hbK hcK hM hN
    (Eventually.of_forall hdvInt) hduIntK (Eventually.of_forall hvInt) huIntK
    hdlimK hlimK hnonneg

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integrable_and_integral_fderiv_add_mul_nonneg_of_smooth_tests
    {Ω : Set E} (hΩ : IsOpen Ω)
    (b : E → (E →L[ℝ] ℝ) →L[ℝ] ℝ) (c : E → ℝ)
    (hb : ∀ v, AEStronglyMeasurable (fun x => b x v) (volume.restrict Ω))
    (hc : AEStronglyMeasurable c (volume.restrict Ω))
    (hbound : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ M N : ℝ,
      (∀ᵐ x ∂volume.restrict K, ‖b x‖ ≤ M) ∧
      (∀ᵐ x ∂volume.restrict K, ‖c x‖ ≤ N))
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
        0 ≤ ∫ x, b x (fderiv ℝ φ x) + c x * φ x)
    {u : E → ℝ} (hu : LocallyLipschitzOn Ω u) (huc : HasCompactSupport u)
    (husupport : tsupport u ⊆ Ω) (hunonneg : ∀ x, 0 ≤ u x) :
    Integrable (fun x => b x (fderiv ℝ u x) + c x * u x) volume ∧
      0 ≤ ∫ x, b x (fderiv ℝ u x) + c x * u x := by
  exact integrable_and_integral_fderiv_add_mul_nonneg_of_smooth_tests_of_measurePreserving
    (ContinuousLinearEquiv.refl ℝ E) (MeasurePreserving.id volume) hΩ b c hb hc hbound
    hweak hu huc husupport hunonneg

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]

private local instance : NormedSpace ℝ Y := inferInstance

theorem integrable_and_integral_fderiv_add_mul_nonneg_on_prod_of_smooth_tests
    {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
    (b : (ℝ × Y) → ((ℝ × Y) →L[ℝ] ℝ) →L[ℝ] ℝ) (c : (ℝ × Y) → ℝ)
    (hb : ∀ v, AEStronglyMeasurable (fun x => b x v) ((volume.prod volume).restrict Ω))
    (hc : AEStronglyMeasurable c ((volume.prod volume).restrict Ω))
    (hbound : ∀ K : Set (ℝ × Y), IsCompact K → K ⊆ Ω → ∃ M N : ℝ,
      (∀ᵐ x ∂(volume.prod volume).restrict K, ‖b x‖ ≤ M) ∧
      (∀ᵐ x ∂(volume.prod volume).restrict K, ‖c x‖ ≤ N))
    (hweak : ∀ φ : (ℝ × Y) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∀ x, 0 ≤ φ x) →
        0 ≤ ∫ x, b x (fderiv ℝ φ x) + c x * φ x ∂volume.prod volume)
    {u : (ℝ × Y) → ℝ} (hu : LocallyLipschitzOn Ω u) (huc : HasCompactSupport u)
    (husupport : tsupport u ⊆ Ω) (hunonneg : ∀ x, 0 ≤ u x) :
    Integrable (fun x => b x (fderiv ℝ u x) + c x * u x) (volume.prod volume) ∧
      0 ≤ ∫ x, b x (fderiv ℝ u x) + c x * u x ∂volume.prod volume := by
  let e₁ : (ℝ × Y) ≃L[ℝ] WithLp 2 (ℝ × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Y).symm
  let basis := stdOrthonormalBasis ℝ (WithLp 2 (ℝ × Y))
  let e := e₁.trans basis.repr.toContinuousLinearEquiv
  have he : MeasurePreserving e (volume.prod volume) volume :=
    basis.measurePreserving_repr.comp (WithLp.volume_preserving_toLp ℝ Y)
  exact integrable_and_integral_fderiv_add_mul_nonneg_of_smooth_tests_of_measurePreserving
    e he hΩ b c hb hc hbound hweak hu huc husupport hunonneg

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/LipschitzTests.lean ======
