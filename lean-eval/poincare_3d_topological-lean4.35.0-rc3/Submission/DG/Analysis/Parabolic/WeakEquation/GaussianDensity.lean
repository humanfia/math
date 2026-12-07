-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianDerivative.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianSpatialDerivative.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/WeightedFlux.lean, DifferentialGeometry/Analysis/Parabolic/WeakEquation/GaussianDensity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.LocallyLipschitz.ChainRule
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.SpatialLp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring
import Submission.DG.Analysis.Parabolic.WeakEquation.GaussianCoordinates
import Submission.DG.Analysis.Calculus.GaussianNormalization
import Submission.DG.Analysis.Sobolev.Euclidean.WeakDerivative.WeightedSpatialLp
import Submission.DG.Analysis.Parabolic.Dirichlet.LocalCoefficients
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Formula

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianDerivative.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem hasWeakPartialDeriv_exp_neg_add_const_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (c : ℝ) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => -Real.exp (-f x + c) * fderiv ℝ f x (EuclideanSpace.single i 1))
      (fun x => Real.exp (-f x + c)) Ω := by
  simpa only [Pi.smul_apply, smul_eq_mul, Real.exp_add, mul_neg, neg_mul,
    mul_assoc, mul_comm, mul_left_comm] using
      (hasWeakPartialDeriv_exp_neg_of_locallyLipschitzOn hΩ hΩc hf i).const_smul
        (Real.exp c)

theorem memLp_exp_neg_add_const_mul_fderiv_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (c : ℝ) (p : ℝ≥0∞) (i : Fin d) :
    MemLp (fun x => -Real.exp (-f x + c) * fderiv ℝ f x (EuclideanSpace.single i 1))
      p (volume.restrict Ω) := by
  simpa only [Real.exp_add, mul_neg, neg_mul, mul_assoc, mul_comm, mul_left_comm] using
    (memLp_exp_neg_mul_fderiv_of_locallyLipschitzOn hΩ hΩc hf p i).const_mul
      (Real.exp c)

theorem fderiv_exp_neg_add_const_ae_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f) (c : ℝ) (i : Fin d) :
    (fun x => fderiv ℝ (fun y => Real.exp (-f y + c)) x (EuclideanSpace.single i 1))
      =ᵐ[volume.restrict Ω]
        (fun x => -Real.exp (-f x + c) * fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  obtain ⟨C, hC⟩ := hf.exists_lipschitzOnWith_of_compact hΩc
  filter_upwards [ae_restrict_mem hΩ.measurableSet,
    (hC.mono subset_closure).ae_differentiableWithinAt (μ := volume) hΩ.measurableSet]
      with x hx hdx
  have hd : DifferentiableAt ℝ f x := hdx.differentiableAt (hΩ.mem_nhds hx)
  simpa only [Pi.neg_apply, smul_apply, neg_apply, smul_eq_mul, mul_neg, neg_mul] using
    congrArg (fun L : E →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      (hd.hasFDerivAt.neg.add_const c).exp.fderiv

theorem hasWeakPartialDeriv_exp_gaussian_normalization_of_locallyLipschitzOn
    {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : E → ℝ} (hf : LocallyLipschitzOn (closure Ω) f)
    (n : ℕ) (t : ℝ) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i
      (fun x => -Real.exp (-f x - (n : ℝ) / 2 * Real.log t -
        (n : ℝ) / 2 * Real.log (4 * Real.pi)) * fderiv ℝ f x (EuclideanSpace.single i 1))
      (fun x => Real.exp (-f x - (n : ℝ) / 2 * Real.log t -
        (n : ℝ) / 2 * Real.log (4 * Real.pi))) Ω := by
  simpa only [sub_eq_add_neg, add_assoc, neg_div, neg_mul] using
    hasWeakPartialDeriv_exp_neg_add_const_of_locallyLipschitzOn hΩ hΩc hf
      (-(n : ℝ) / 2 * Real.log t - (n : ℝ) / 2 * Real.log (4 * Real.pi)) i

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianSpatialDerivative.lean ======
section


noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

private theorem ae_eq_of_ae_ae_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {f g : X × Y → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hfg : ∀ᵐ x ∂μ, (fun y => f (x, y)) =ᵐ[ν] fun y => g (x, y)) :
    f =ᵐ[μ.prod ν] g := by
  have hmk : hf.mk f =ᵐ[μ.prod ν] hg.mk g := by
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun q => hf.mk f q = hg.mk g q)
      (hf.stronglyMeasurable_mk.measurableSet_eq_fun hg.stronglyMeasurable_mk)).2
    filter_upwards [Measure.ae_ae_of_ae_prod hf.ae_eq_mk,
      Measure.ae_ae_of_ae_prod hg.ae_eq_mk, hfg] with x hfx hgx hfgx
    filter_upwards [hfx, hgx, hfgx] with y hyf hyg hye
    exact hyf.symm.trans (hye.trans hyg)
  exact hf.ae_eq_mk.trans (hmk.trans hg.ae_eq_mk.symm)

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem spatial_fderiv_exp_neg_add_ae_of_locallyLipschitzOn
    {a b : ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : ℝ × E → ℝ} (hf : LocallyLipschitzOn (Icc a b ×ˢ closure Ω) f)
    {c : ℝ → ℝ} (hc : LocallyLipschitzOn (Icc a b) c) (i : Fin d) :
    let u := fun q : ℝ × E => Real.exp (-f q + c q.1)
    (fun q : ℝ × E => fderiv ℝ (fun x => u (q.1, x)) q.2
      (EuclideanSpace.single i 1))
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)]
        fun q => -u q * fderiv ℝ (fun x => f (q.1, x)) q.2
          (EuclideanSpace.single i 1) := by
  intro u
  let S := Icc a b ×ˢ closure Ω
  let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
  obtain ⟨C, hC⟩ := hc.exists_lipschitzOnWith_of_compact isCompact_Icc
  have hp : LipschitzOnWith 1 (Prod.fst : ℝ × E → ℝ) S :=
    LipschitzWith.prod_fst.lipschitzOnWith
  have hcp : LipschitzOnWith C (fun q : ℝ × E => c q.1) S := by
    simpa only [mul_one, Function.comp_def] using hC.comp hp (fun _ hq => hq.1)
  have hcl : LocallyLipschitzOn S (fun q : ℝ × E => c q.1) := by
    intro q hq
    exact ⟨C, S, self_mem_nhdsWithin, hcp⟩
  have hu : LocallyLipschitzOn S u := by
    apply locallyLipschitzOn_iff_restrict.mpr
    exact (Real.contDiff_exp : ContDiff ℝ 1 Real.exp).locallyLipschitz.comp
      (hf.neg.add hcl).restrict
  have hum : AEStronglyMeasurable u ν := by
    have htop : MemLp u ∞ ν := by
      change MemLp u ∞ ((volume.restrict (Icc a b)).prod (volume.restrict Ω))
      rw [Measure.prod_restrict]
      exact hu.continuousOn.memLp_top_of_subset_isCompact (isCompact_Icc.prod hΩc)
        (measurableSet_Icc.prod hΩ.measurableSet) (prod_mono Subset.rfl subset_closure)
    exact htop.aestronglyMeasurable
  have hdu := (memLp_spatial_fderiv_of_locallyLipschitzOn hΩ hΩc hu 2 i).aestronglyMeasurable
  have hdf := (memLp_spatial_fderiv_of_locallyLipschitzOn hΩ hΩc hf 2 i).aestronglyMeasurable
  apply ae_eq_of_ae_ae_eq hdu (hum.neg.mul hdf)
  obtain ⟨D, hD⟩ := hf.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod hΩc)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hfl : LipschitzOnWith D (fun x : E => f (t, x)) (closure Ω) := by
    simpa only [mul_one, Function.comp_def] using
      hD.comp (LipschitzWith.prodMk_left t).lipschitzOnWith (fun _ hx => ⟨ht, hx⟩)
  have hfs : LocallyLipschitzOn (closure Ω) (fun x : E => f (t, x)) := by
    intro x hx
    exact ⟨D, closure Ω, self_mem_nhdsWithin, hfl⟩
  exact fderiv_exp_neg_add_const_ae_of_locallyLipschitzOn hΩ hΩc hfs (c t) i

theorem spatial_fderiv_exp_gaussian_normalization_ae_of_locallyLipschitzOn
    {a b : ℝ} (ha : 0 < a) {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    {f : ℝ × E → ℝ} (hf : LocallyLipschitzOn (Icc a b ×ˢ closure Ω) f)
    (n : ℝ) (i : Fin d) :
    let u := fun q : ℝ × E => Real.exp (-f q - n / 2 * Real.log q.1 -
      n / 2 * Real.log (4 * Real.pi))
    (fun q : ℝ × E => fderiv ℝ (fun x => u (q.1, x)) q.2
      (EuclideanSpace.single i 1))
      =ᵐ[(volume.restrict (Icc a b)).prod (volume.restrict Ω)]
        fun q => -u q * fderiv ℝ (fun x => f (q.1, x)) q.2
          (EuclideanSpace.single i 1) := by
  have hc : LocallyLipschitzOn (Icc a b)
      (fun t : ℝ => -n / 2 * Real.log t - n / 2 * Real.log (4 * Real.pi)) := by
    intro t ht
    have ht0 : 0 < t := ha.trans_le ht.1
    have hd : ContDiffAt ℝ 1
        (fun t : ℝ => -n / 2 * Real.log t - n / 2 * Real.log (4 * Real.pi)) t :=
      (contDiffAt_const.mul (Real.contDiffAt_log.mpr ht0.ne')).sub contDiffAt_const
    obtain ⟨C, V, hV, hLip⟩ := hd.exists_lipschitzOnWith
    exact ⟨C, V, mem_nhdsWithin_of_mem_nhds hV, hLip⟩
  simpa only [sub_eq_add_neg, neg_div, neg_mul, add_assoc] using
    spatial_fderiv_exp_neg_add_ae_of_locallyLipschitzOn hΩ hΩc hf hc i

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/GaussianSpatialDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/WeightedFlux.lean ======
section


open MeasureTheory
open scoped BigOperators

namespace DifferentialGeometry.Analysis.Parabolic

theorem integral_weighted_flux_eq_of_residual_eq_zero
    {α ι : Type*} [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    {u w timeDerivative : α → ℝ} {A : α → ι → ι → ℝ}
    {du df testGradient : ι → α → ℝ}
    (hgradient : ∀ᵐ p ∂μ, ∀ i, du i p = -u p * df i p)
    (htime : Integrable (fun p => w p * u p * timeDerivative p) μ)
    (hflux : ∀ j, Integrable
      (fun p => (∑ i, w p * A p i j * du i p) * testGradient j p) μ)
    (hresidual : (∫ p, w p * u p *
      (timeDerivative p + ∑ j, ∑ i, A p i j * df i p * testGradient j p) ∂μ) = 0) :
    (∫ p, w p * u p * timeDerivative p ∂μ) =
      ∑ j, ∫ p, (∑ i, w p * A p i j * du i p) * testGradient j p ∂μ := by
  have hsum : Integrable
      (fun p => ∑ j, (∑ i, w p * A p i j * du i p) * testGradient j p) μ :=
    integrable_finsetSum Finset.univ fun j _ => hflux j
  have hconvert :
      (fun p => w p * u p *
        (timeDerivative p + ∑ j, ∑ i, A p i j * df i p * testGradient j p)) =ᵐ[μ]
      fun p => w p * u p * timeDerivative p -
        ∑ j, (∑ i, w p * A p i j * du i p) * testGradient j p := by
    filter_upwards [hgradient] with p hp
    have hsum_eq :
        (∑ j, (∑ i, w p * A p i j * du i p) * testGradient j p) =
          -(w p * u p * (∑ j, ∑ i, A p i j * df i p * testGradient j p)) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      rw [hp i]
      ring
    rw [hsum_eq]
    ring
  have hzero :
      (∫ p, w p * u p * timeDerivative p -
        ∑ j, (∑ i, w p * A p i j * du i p) * testGradient j p ∂μ) = 0 :=
    (integral_congr_ae hconvert).symm.trans hresidual
  rw [integral_sub htime hsum,
    integral_finsetSum Finset.univ (fun j _ => hflux j)] at hzero
  exact sub_eq_zero.mp hzero

end DifferentialGeometry.Analysis.Parabolic
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/WeightedFlux.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/WeakEquation/GaussianDensity.lean ======
section


noncomputable section

open Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace DifferentialGeometry.Analysis.Parabolic

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [FiniteDimensional ℝ E] in
private theorem deriv_time_slice_eq_fderiv
    {φ : ℝ × V → ℝ} {q : ℝ × V} (hφ : DifferentiableAt ℝ φ q) :
    deriv (fun t => φ (t, q.2)) q.1 = fderiv ℝ φ q (1, 0) := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply] using
    (hφ.hasFDerivAt.comp q.1 (hasFDerivAt_prodMk_left q.1 q.2)).hasDerivAt.deriv

omit [FiniteDimensional ℝ E] in
private theorem fderiv_spatial_slice_eq_fderiv
    {φ : ℝ × V → ℝ} {q : ℝ × V} (hφ : DifferentiableAt ℝ φ q) (v : V) :
    fderiv ℝ (fun y => φ (q.1, y)) q.2 v = fderiv ℝ φ q (0, v) := by
  have heq : fderiv ℝ (fun y => φ (q.1, y)) q.2 =
      (fderiv ℝ φ q).comp (ContinuousLinearMap.inr ℝ ℝ V) :=
    (hφ.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right q.1 q.2)).fderiv
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] using
    congrArg (fun L : V →L[ℝ] ℝ => L v) heq

theorem integral_time_derivative_eq_weighted_flux_of_chartGaussianResidual_eq_zero
    (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    (f u : ℝ × E → ℝ) {Ω : Set V} (hΩ : MeasurableSet Ω)
    (hΩt : Ω ⊆ chartTargetEuclid (I := I) α)
    (a b : ℝ) (φ : ℝ × V → ℝ) (hφ : Differentiable ℝ φ) :
    let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
    let ψ : ℝ × E → ℝ := fun z => φ (z.1, (toEuclidean (E := E)) z.2)
    let fV : ℝ × V → ℝ := fun q => f (q.1, (toEuclidean (E := E)).symm q.2)
    let uV : ℝ × V → ℝ := fun q => u (q.1, (toEuclidean (E := E)).symm q.2)
    (∀ i, (fun q => fderiv ℝ (fun y => uV (q.1, y)) q.2
      (EuclideanSpace.single i 1)) =ᵐ[ν] fun q => -uV q *
        fderiv ℝ (fun y => fV (q.1, y)) q.2 (EuclideanSpace.single i 1)) →
    Integrable (fun q => densityOnEuclid (g q.1) α q.2 * uV q *
      fderiv ℝ φ q (1, 0)) ν →
    (∀ j, Integrable (fun q => (∑ i, weightedInvGramOnEuclid (g q.1) α i j q.2 *
      fderiv ℝ (fun y => uV (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
        fderiv ℝ φ q (0, EuclideanSpace.single j 1)) ν) →
    (∫ z, chartDensity (g z.1) α ((extChartAt I α).symm z.2) * u z *
      (deriv (fun t => ψ (t, z.2)) z.1 +
        chartGradientBilin (g z.1) α ((extChartAt I α).symm z.2)
          (fderiv ℝ (fun y => f (z.1, y)) z.2)
          (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
      ∂(volume.restrict (Ioc a b)).prod
        ((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' Ω))) = 0 →
    (∫ q, densityOnEuclid (g q.1) α q.2 * uV q * fderiv ℝ φ q (1, 0) ∂ν) =
      ∑ j, ∫ q, (∑ i, weightedInvGramOnEuclid (g q.1) α i j q.2 *
        fderiv ℝ (fun y => uV (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := by
  intro ν ψ fV uV hgradient htime hflux hzero
  have hzeroV :=
    (integral_chartGaussianResidual_eq_toEuclidean g α f u Ω a b φ).symm.trans hzero
  have hmem : ∀ᵐ q ∂ν, q.2 ∈ Ω := by
    exact (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × V => q.2 ∈ Ω)
      (hΩ.preimage measurable_snd)).2 (Filter.Eventually.of_forall fun _ =>
        ae_restrict_mem hΩ)
  have hresidual :
      (∫ q, densityOnEuclid (g q.1) α q.2 * uV q *
        (fderiv ℝ φ q (1, 0) + ∑ j, ∑ i, invGramOnEuclid (g q.1) α i j q.2 *
          fderiv ℝ (fun y => fV (q.1, y)) q.2 (EuclideanSpace.single i 1) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1)) ∂ν) = 0 := by
    calc
      _ = ∫ q, densityOnEuclid (g q.1) α q.2 * uV q *
          (deriv (fun t => φ (t, q.2)) q.1 +
            ∑ j, ∑ i, invGramOnEuclid (g q.1) α j i q.2 *
              fderiv ℝ (fun y => fV (q.1, y)) q.2 (EuclideanSpace.single i 1) *
              fderiv ℝ (fun y => φ (q.1, y)) q.2 (EuclideanSpace.single j 1)) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hmem] with q hq
        rw [deriv_time_slice_eq_fderiv (hφ q)]
        congr 2
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        rw [fderiv_spatial_slice_eq_fderiv (hφ q),
          invGramOnEuclid_symm_of_mem (g q.1) α j i (hΩt hq)]
      _ = 0 := hzeroV
  simpa only [weightedInvGramOnEuclid] using
    (integral_weighted_flux_eq_of_residual_eq_zero (μ := ν)
      (u := uV) (w := fun q => densityOnEuclid (g q.1) α q.2)
      (timeDerivative := fun q => fderiv ℝ φ q (1, 0))
      (A := fun q i j => invGramOnEuclid (g q.1) α i j q.2)
      (du := fun i q => fderiv ℝ (fun y => uV (q.1, y)) q.2
        (EuclideanSpace.single i 1))
      (df := fun i q => fderiv ℝ (fun y => fV (q.1, y)) q.2
        (EuclideanSpace.single i 1))
      (testGradient := fun j q => fderiv ℝ φ q (0, EuclideanSpace.single j 1))
      (ae_all_iff.mpr hgradient) htime
      (by simpa only [weightedInvGramOnEuclid] using hflux) hresidual)


theorem exists_lp_weak_equation_exp_gaussian_of_chartResidual_eq_zero
    (D : RealTimeInterval) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) (α : M)
    {a b : ℝ} (ha : 0 < a) (hreg : Icc a b ⊆ D.regular)
    {Ω : Set V} (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hΩt : closure Ω ⊆ chartTargetEuclid (I := I) α)
    (f : ℝ × E → ℝ) (n : ℝ)
    (hf : LocallyLipschitzOn (Icc a b ×ˢ closure Ω)
      (fun q : ℝ × V => f (q.1, (toEuclidean (E := E)).symm q.2))) :
    let ν := (volume.restrict (Icc a b)).prod (volume.restrict Ω)
    let u : ℝ × E → ℝ := fun z => Real.exp (-f z - n / 2 * Real.log z.1 -
      n / 2 * Real.log (4 * Real.pi))
    let uV : ℝ × V → ℝ := fun q => u (q.1, (toEuclidean (E := E)).symm q.2)
    (∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo a b ×ˢ ((toEuclidean (E := E)) ⁻¹' Ω) →
      (∫ z, chartDensity (g z.1) α ((extChartAt I α).symm z.2) * u z *
        (deriv (fun t => ψ (t, z.2)) z.1 +
          chartGradientBilin (g z.1) α ((extChartAt I α).symm z.2)
            (fderiv ℝ (fun y => f (z.1, y)) z.2)
            (fderiv ℝ (fun y => ψ (z.1, y)) z.2))
        ∂(volume.restrict (Ioc a b)).prod
          ((modelHaar (E := E)).restrict ((toEuclidean (E := E)) ⁻¹' Ω))) = 0) →
    ∃ U : Lp ℝ 2 ν, ∃ K : Fin (Module.finrank ℝ E) → Lp ℝ 2 ν,
      (U =ᵐ[ν] uV) ∧
      (∀ i, K i =ᵐ[ν] fun q => fderiv ℝ (fun y => uV (q.1, y)) q.2
        (EuclideanSpace.single i 1)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Icc a b),
        DeGiorgi.HasWeakPartialDeriv i (fun y => K i (t, y)) (fun y => U (t, y)) Ω) ∧
      ∀ φ : ℝ × V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ Ω →
        (∫ q, densityOnEuclid (g q.1) α q.2 * U q * fderiv ℝ φ q (1, 0) ∂ν) =
          ∑ j, ∫ q, (∑ i, weightedInvGramOnEuclid (g q.1) α i j q.2 * K i q) *
            fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := by
  intro ν u uV hresidual
  let fV : ℝ × V → ℝ := fun q => f (q.1, (toEuclidean (E := E)).symm q.2)
  have hu : LocallyLipschitzOn (Icc a b ×ˢ closure Ω) uV :=
    locallyLipschitzOn_exp_gaussian_normalization ha hf n
  have hgradient (i : Fin (Module.finrank ℝ E)) :
      (fun q => fderiv ℝ (fun y => uV (q.1, y)) q.2
        (EuclideanSpace.single i 1)) =ᵐ[ν]
      fun q => -uV q * fderiv ℝ (fun y => fV (q.1, y)) q.2
        (EuclideanSpace.single i 1) :=
    spatial_fderiv_exp_gaussian_normalization_ae_of_locallyLipschitzOn ha hΩ hΩc hf n i
  let G : MetricConnectionFamilyOn (I := I) (M := M) D :=
    { metric := g
      connection := fun t => leviCivitaConnectionOfMetric (g t)
      metricCompatible := fun t => leviCivitaConnectionOfMetric_isMetricCompatible (g t) }
  have hρ : ContinuousOn (fun q : ℝ × V => densityOnEuclid (g q.1) α q.2)
      (Icc a b ×ˢ closure Ω) :=
    (densityOnEuclid_family_continuousOn (G := G) hg hreg α).mono
      (prod_mono Subset.rfl hΩt)
  have hA (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun q : ℝ × V => invGramOnEuclid (g q.1) α i j q.2)
        (Icc a b ×ˢ closure Ω) :=
    (invGramOnEuclid_family_continuousOn (G := G) hg hreg α i j).mono
      (prod_mono Subset.rfl hΩt)
  obtain ⟨U, K, hU, hK, hspatial⟩ :=
    exists_lp_spatial_weak_derivatives_of_locallyLipschitzOn hΩ hΩc hu 2
  refine ⟨U, K, hU, hK, hspatial, ?_⟩
  intro φ hφ hφc hφs
  let T : (ℝ × E) ≃L[ℝ] (ℝ × V) :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (toEuclidean (E := E))
  let ψ : ℝ × E → ℝ := φ ∘ T
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp T.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph T.toHomeomorph
  have hψs : tsupport ψ ⊆ Ioo a b ×ˢ ((toEuclidean (E := E)) ⁻¹' Ω) := by
    intro z hz
    exact hφs (tsupport_comp_subset_preimage φ T.continuous hz)
  obtain ⟨htime, hflux⟩ :=
    integrable_weighted_fderiv_pairings_of_locallyLipschitzOn hΩ hΩc hu hρ hA
      (hφ.of_le (by simp))
  have hweak :=
    integral_time_derivative_eq_weighted_flux_of_chartGaussianResidual_eq_zero g α f u
      hΩ.measurableSet (fun y hy => hΩt (subset_closure hy)) a b φ
      (hφ.differentiable (by simp)) hgradient htime
      (by simpa only [weightedInvGramOnEuclid] using hflux)
      (hresidual ψ hψ hψc hψs)
  calc
    _ = ∫ q, densityOnEuclid (g q.1) α q.2 * uV q * fderiv ℝ φ q (1, 0) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hU] with q hq
      rw [hq]
    _ = ∑ j, ∫ q, (∑ i, weightedInvGramOnEuclid (g q.1) α i j q.2 *
        fderiv ℝ (fun y => uV (q.1, y)) q.2 (EuclideanSpace.single i 1)) *
          fderiv ℝ φ q (0, EuclideanSpace.single j 1) ∂ν := hweak
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hK] with q hq
      simp only [hq]

end DifferentialGeometry.Analysis.Parabolic
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/WeakEquation/GaussianDensity.lean ======
