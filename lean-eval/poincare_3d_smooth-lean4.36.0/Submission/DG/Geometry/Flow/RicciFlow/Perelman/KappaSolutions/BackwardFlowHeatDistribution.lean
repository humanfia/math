-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/HamiltonJacobi/Differentiability.lean, DifferentialGeometry/Analysis/HamiltonJacobi/Stability.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedLengthHeatTestPullback.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHamiltonJacobi.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatTest.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatDistribution.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Viscosity.Differentiability
import Submission.DG.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Submission.DG.Topology.Compactness.ExtremaConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHeatTest
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ReducedLengthHamiltonJacobiPullback
import Submission.DG.Geometry.Operator.Laplacian.Pullback
import Submission.DG.Geometry.Operator.Scaling
import Submission.DG.Geometry.Connection.LeviCivita.Scaling
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Analysis.Calculus.Deriv.Prod
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Metric.UniformTimeJetConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.BackwardFlowSequence
import Submission.DG.Topology.LocallyUniformConvergence
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Lipschitz
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientReducedLengthContinuity
import Submission.DG.Geometry.Operator.Gradient.Coordinates
import Submission.DG.Analysis.Viscosity.Stability
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Potential.Viscosity
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.W.Functional
import Submission.DG.Geometry.Operator.Laplacian.Coordinates
import Submission.DG.Analysis.Parabolic.WeakEquationManifold
import Submission.DG.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Viscosity
import Submission.DG.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/HamiltonJacobi/Differentiability.lean ======
section


open Set Filter MeasureTheory
open scoped Topology

namespace DifferentialGeometry.Analysis.HamiltonJacobi

theorem le_zero_of_upper_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : UpperSemicontinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : LowerSemicontinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    H x (u x) (fderiv ℝ u x) ≤ 0 := by
  by_contra hn
  have hpos : 0 < H x (u x) (fderiv ℝ u x) := lt_of_not_ge hn
  have hJ : ContinuousAt
      (fun q : E × (E →L[ℝ] ℝ) => (q.1, u q.1, q.2)) (x, fderiv ℝ u x) :=
    continuousAt_fst.prodMk ((hd.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
  have hn : ∀ᶠ q : E × (E →L[ℝ] ℝ) in 𝓝 (x, fderiv ℝ u x),
      0 < H q.1 (u q.1) q.2 := hJ (hH 0 hpos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨y, hy, φ, hφ, hm, hp⟩ :=
    Viscosity.exists_smooth_upper_test_near_differentiable_point hΩ hu hx hd hr
  have hj : (y, fderiv ℝ φ y) ∈ Metric.ball (x, fderiv ℝ u x) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hy.1, by simpa only [dist_eq_norm] using hp⟩
  exact (not_lt_of_ge (hsub y hy.2 φ hφ hm)) (hball hj)

theorem nonneg_of_lower_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : LowerSemicontinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : UpperSemicontinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    0 ≤ H x (u x) (fderiv ℝ u x) := by
  by_contra hn
  have hneg : H x (u x) (fderiv ℝ u x) < 0 := lt_of_not_ge hn
  have hJ : ContinuousAt
      (fun q : E × (E →L[ℝ] ℝ) => (q.1, u q.1, q.2)) (x, fderiv ℝ u x) :=
    continuousAt_fst.prodMk ((hd.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd)
  have hn : ∀ᶠ q : E × (E →L[ℝ] ℝ) in 𝓝 (x, fderiv ℝ u x),
      H q.1 (u q.1) q.2 < 0 := hJ (hH 0 hneg)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨y, hy, φ, hφ, hm, hp⟩ :=
    Viscosity.exists_smooth_lower_test_near_differentiable_point hΩ hu hx hd hr
  have hj : (y, fderiv ℝ φ y) ∈ Metric.ball (x, fderiv ℝ u x) r := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hy.1, by simpa only [dist_eq_norm] using hp⟩
  exact (not_lt_of_ge (hsuper y hy.2 φ hφ hm)) (hball hj)

theorem eq_zero_of_tests_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    {x : E} (hx : x ∈ Ω) (hd : DifferentiableAt ℝ u x)
    (hH : ContinuousAt (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (x, u x, fderiv ℝ u x)) :
    H x (u x) (fderiv ℝ u x) = 0 :=
  le_antisymm
    (le_zero_of_upper_tests_of_differentiableAt hΩ hu.upperSemicontinuousOn hsub hx hd
      hH.lowerSemicontinuousAt)
    (nonneg_of_lower_tests_of_differentiableAt hΩ hu.lowerSemicontinuousOn hsuper hx hd
      hH.upperSemicontinuousAt)

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u : E → ℝ} {Ω : Set E} {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}

theorem ae_le_zero_of_upper_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hH : LowerSemicontinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (u x) (fderiv ℝ u x) ≤ 0 := by
  filter_upwards [hu.ae_differentiableAt hΩ, ae_restrict_mem hΩ.measurableSet] with x hd hx
  apply le_zero_of_upper_tests_of_differentiableAt hΩ hu.continuousOn.upperSemicontinuousOn hsub hx hd
  intro a ha
  have h := hH (x, u x, fderiv ℝ u x) ⟨hx, mem_univ _⟩ a ha
  rwa [(hΩ.prod isOpen_univ).nhdsWithin_eq ⟨hx, mem_univ _⟩] at h

theorem ae_nonneg_of_lower_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    (hH : UpperSemicontinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2)
      (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, 0 ≤ H x (u x) (fderiv ℝ u x) := by
  filter_upwards [hu.ae_differentiableAt hΩ, ae_restrict_mem hΩ.measurableSet] with x hd hx
  apply nonneg_of_lower_tests_of_differentiableAt hΩ hu.continuousOn.lowerSemicontinuousOn hsuper hx hd
  intro a ha
  have h := hH (x, u x, fderiv ℝ u x) ⟨hx, mem_univ _⟩ a ha
  rwa [(hΩ.prod isOpen_univ).nhdsWithin_eq ⟨hx, mem_univ _⟩] at h

theorem ae_eq_zero_of_tests_of_locallyLipschitzOn
    (hΩ : IsOpen Ω) (hu : LocallyLipschitzOn Ω u)
    (hsub : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMax (fun z => u z - φ z) y → H y (u y) (fderiv ℝ φ y) ≤ 0)
    (hsuper : ∀ y ∈ Ω, ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
      IsLocalMin (fun z => u z - φ z) y → 0 ≤ H y (u y) (fderiv ℝ φ y))
    (hH : ContinuousOn (fun q : E × ℝ × (E →L[ℝ] ℝ) => H q.1 q.2.1 q.2.2) (Ω ×ˢ univ)) :
    ∀ᵐ x ∂μ.restrict Ω, H x (u x) (fderiv ℝ u x) = 0 := by
  filter_upwards [ae_le_zero_of_upper_tests_of_locallyLipschitzOn hΩ hu hsub hH.lowerSemicontinuousOn,
    ae_nonneg_of_lower_tests_of_locallyLipschitzOn hΩ hu hsuper hH.upperSemicontinuousOn] with x hle hge
  exact le_antisymm hle hge

end

end DifferentialGeometry.Analysis.HamiltonJacobi
end
-- ====== end DifferentialGeometry/Analysis/HamiltonJacobi/Differentiability.lean ======

-- ====== begin DifferentialGeometry/Analysis/HamiltonJacobi/Stability.lean ======
section


set_option autoImplicit false

open Set Filter
open scoped Topology

namespace DifferentialGeometry.Analysis.HamiltonJacobi

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {l : Filter ι} [l.NeBot]
  {U : Set E} {F : ι → E → ℝ} {f : E → ℝ}
  {Hn : ι → E → ℝ → (E →L[ℝ] ℝ) → ℝ} {H : E → ℝ → (E →L[ℝ] ℝ) → ℝ}

theorem upper_test_le_of_tendstoLocallyUniformlyOn
    (hU : IsOpen U) (hF : ∀ᶠ i in l, ContinuousOn (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U)
    (hH : ContinuousOn (fun z : E × ℝ × (E →L[ℝ] ℝ) => H z.1 z.2.1 z.2.2) (U ×ˢ univ))
    (hHconv : TendstoLocallyUniformlyOn
      (fun i (z : E × ℝ × (E →L[ℝ] ℝ)) => Hn i z.1 z.2.1 z.2.2)
      (fun z => H z.1 z.2.1 z.2.2) l (U ×ˢ univ))
    (hsub : ∀ᶠ i in l, ∀ x, x ∈ U → ∀ phi : E → ℝ, ContDiffAt ℝ 1 phi x →
      IsLocalMax (fun y => F i y - phi y) x → Hn i x (F i x) (fderiv ℝ phi x) ≤ 0)
    {x : E} (hx : x ∈ U) (phi : E → ℝ) (hphi : ContDiffAt ℝ 1 phi x)
    (hmax : IsLocalMax (fun y => f y - phi y) x) :
    H x (f x) (fderiv ℝ phi x) ≤ 0 := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hn : ∀ᶠ y in 𝓝 x,
      y ∈ U ∧ f y - phi y ≤ f x - phi x ∧ ContDiffAt ℝ 1 phi y :=
    (show ∀ᶠ y in 𝓝 x, y ∈ U from hU.mem_nhds hx).and
      (hmax.and (hphi.eventually (by norm_num)))
  obtain ⟨r, hr, hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  let K := Metric.closedBall x r
  have hK : IsCompact K := isCompact_closedBall x r
  have hxK : K ∈ 𝓝 x := Metric.closedBall_mem_nhds x hr
  have hKU : K ⊆ U := fun y hy => (hrsub hy).1
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Module.finBasis ℝ E).equivFunL.trans (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin (Module.finrank ℝ E))).symm
  let psi : E → ℝ := fun y => phi y + ‖e (y - x)‖ ^ 2
  have hpen : ContDiff ℝ 1 (fun y : E => ‖e (y - x)‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (e.contDiff.comp (contDiff_id.sub contDiff_const))
  have hpsi (y : E) (hy : y ∈ K) : ContDiffAt ℝ 1 psi y :=
    (hrsub hy).2.2.add hpen.contDiffAt
  have hstrict : ∀ y ∈ K, y ≠ x → f y - psi y < f x - psi x := by
    intro y hy hyx
    have hne : e (y - x) ≠ 0 := by
      intro he
      apply hyx
      exact sub_eq_zero.mp (e.injective (he.trans e.map_zero.symm))
    have hpos : 0 < ‖e (y - x)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hle := (hrsub hy).2.1
    dsimp only [psi]
    simp only [sub_self, map_zero, norm_zero, zero_pow two_ne_zero, add_zero]
    linarith
  have hcompact := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    (hconv.mono hKU)
  have hpsiC : ContinuousOn psi K := fun y hy => (hpsi y hy).continuousAt.continuousWithinAt
  have hconst : TendstoUniformlyOn (fun _ : ι => psi) psi l K := by
    intro V hV
    exact Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hV)
  obtain ⟨z, hz, hzmax, hzlocal⟩ := hK.exists_tendsto_isLocalMax_of_tendstoUniformlyOn hxK
    (hF.mono fun _ hi => (hi.mono hKU).sub hpsiC) hstrict
    (hcompact.sub hconst)
  have hpenD : HasFDerivAt (fun y : E => ‖e (y - x)‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    have heD := e.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
    have hh := (hasStrictFDerivAt_norm_sq (e (x - x))).hasFDerivAt.comp x
      (f := fun y => e (y - x)) heD
    simpa only [Function.comp_def, sub_self, map_zero,
      smul_zero, ContinuousLinearMap.zero_comp] using hh
  have hderiv : fderiv ℝ psi x = fderiv ℝ phi x := by
    have h : HasFDerivAt psi (fderiv ℝ phi x + 0) x :=
      (hphi.differentiableAt (by norm_num)).hasFDerivAt.add hpenD
    simpa only [add_zero] using h.fderiv
  have hgrad : Tendsto (fun i => fderiv ℝ psi (z i)) l (𝓝 (fderiv ℝ phi x)) := by
    rw [← hderiv]
    exact ((hphi.add hpen.contDiffAt).continuousAt_fderiv (by norm_num)).tendsto.comp hz
  have hzU : Tendsto z l (𝓝[U] x) := tendsto_nhdsWithin_iff.mpr
    ⟨hz, hzmax.mono (fun _ hi => hKU hi.1)⟩
  have hf : ContinuousOn f U := hconv.continuousOn hF.frequently
  have hvalue : Tendsto (fun i => F i (z i)) l (𝓝 (f x)) := hconv.tendsto_comp (hf x hx) hx hzU
  have hjets : Tendsto (fun i => (z i, F i (z i), fderiv ℝ psi (z i))) l
      (𝓝[U ×ˢ univ] (x, f x, fderiv ℝ phi x)) := tendsto_nhdsWithin_iff.mpr
    ⟨hz.prodMk_nhds (hvalue.prodMk_nhds hgrad),
      hzmax.mono (fun _ hi => ⟨hKU hi.1, mem_univ _⟩)⟩
  have hlimit := hHconv.tendsto_comp (hH (x, f x, fderiv ℝ phi x) ⟨hx, mem_univ _⟩)
    ⟨hx, mem_univ _⟩ hjets
  apply le_of_tendsto hlimit
  filter_upwards [hzlocal, hsub, hzmax] with i hi hsubi hzi
  exact hsubi (z i) (hKU hzi.1) psi (hpsi _ hzi.1) hi

theorem lower_test_ge_of_tendstoLocallyUniformlyOn
    (hU : IsOpen U) (hF : ∀ᶠ i in l, ContinuousOn (F i) U)
    (hconv : TendstoLocallyUniformlyOn F f l U)
    (hH : ContinuousOn (fun z : E × ℝ × (E →L[ℝ] ℝ) => H z.1 z.2.1 z.2.2) (U ×ˢ univ))
    (hHconv : TendstoLocallyUniformlyOn
      (fun i (z : E × ℝ × (E →L[ℝ] ℝ)) => Hn i z.1 z.2.1 z.2.2)
      (fun z => H z.1 z.2.1 z.2.2) l (U ×ˢ univ))
    (hsuper : ∀ᶠ i in l, ∀ x, x ∈ U → ∀ phi : E → ℝ, ContDiffAt ℝ 1 phi x →
      IsLocalMin (fun y => F i y - phi y) x → 0 ≤ Hn i x (F i x) (fderiv ℝ phi x))
    {x : E} (hx : x ∈ U) (phi : E → ℝ) (hphi : ContDiffAt ℝ 1 phi x)
    (hmin : IsLocalMin (fun y => f y - phi y) x) :
    0 ≤ H x (f x) (fderiv ℝ phi x) := by
  let J : E × ℝ × (E →L[ℝ] ℝ) → E × ℝ × (E →L[ℝ] ℝ) :=
    fun z => (z.1, -z.2.1, -z.2.2)
  have hJ : Continuous J := continuous_fst.prodMk
    ((continuous_fst.comp continuous_snd).neg.prodMk (continuous_snd.comp continuous_snd).neg)
  have hJU : MapsTo J (U ×ˢ univ) (U ×ˢ univ) := fun _ hz => ⟨hz.1, mem_univ _⟩
  have htest : ∀ᶠ i in l, ∀ y, y ∈ U → ∀ psi : E → ℝ, ContDiffAt ℝ 1 psi y →
      IsLocalMax (fun z => -F i z - psi z) y →
        -Hn i y (-(-F i y)) (-fderiv ℝ psi y) ≤ 0 := by
    filter_upwards [hsuper] with i hsuperi
    intro y hy psi hpsi hmax
    have hlocal : IsLocalMin (fun z => F i z - (-psi) z) y := by
      filter_upwards [hmax] with z hz
      dsimp only [Pi.neg_apply]
      linarith
    have h := hsuperi y hy (-psi) hpsi.neg hlocal
    rw [fderiv_neg] at h
    simpa only [neg_neg] using neg_nonpos.mpr h
  have hlocal : IsLocalMax (fun y => -f y - (-phi) y) x := by
    filter_upwards [hmin] with y hy
    dsimp only [Pi.neg_apply]
    linarith
  have h := upper_test_le_of_tendstoLocallyUniformlyOn
    (Hn := fun i y r p => -Hn i y (-r) (-p))
    (H := fun y r p => -H y (-r) (-p)) hU (hF.mono fun _ hi => hi.neg) hconv.neg
    (hH.comp hJ.continuousOn hJU).neg (hHconv.comp J hJU hJ.continuousOn).neg
    htest hx (-phi) hphi.neg hlocal
  simpa only [J, Function.comp_apply, Pi.neg_apply, fderiv_neg, neg_neg, neg_nonpos] using h

end DifferentialGeometry.Analysis.HamiltonJacobi
end
-- ====== end DifferentialGeometry/Analysis/HamiltonJacobi/Stability.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedLengthHeatTestPullback.lean ======
section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  (F : PointedFlowData (I := I) ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [T2Space M] [BoundarylessManifold J M]

theorem ancient_redLength_time_deriv_add_laplacian_lower_test_pullback
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    deriv (fun t => phi (t, x)) theta + laplacian (LeviCivita g) g (fun y => phi (theta, y)) x ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  let psi : ℝ × F.M → ℝ := fun z => phi (z.1 / c, Φ.symm z.2)
  have hleft : Φ.symm (Φ x) = x := Φ.left_inv' hx
  have hcancel : c * theta / c = theta := mul_div_cancel_left₀ theta hc.ne'
  have hinv : ContMDiffAt I J 2 Φ.symm (Φ x) :=
    (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds (Φ.map_source' hx))).of_le (by decide)
  have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) 2
      (fun z : ℝ × F.M => (z.1 / c, Φ.symm z.2)) (c * theta, Φ x) := by
    have hdiv : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2
        (fun z : ℝ × F.M => z.1 / c) (c * theta, Φ x) := by
      simp only [div_eq_mul_inv]
      exact contMDiffAt_fst.mul contMDiffAt_const
    exact hdiv.prodMk (hinv.comp (c * theta, Φ x) contMDiffAt_snd)
  have hpsi : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 2 psi (c * theta, Φ x) := by
    apply ContMDiffAt.comp (c * theta, Φ x) _ hmap
    simpa only [hcancel, hleft] using hphi
  have htend : Tendsto (fun z : ℝ × F.M => (z.1 / c, Φ.symm z.2))
      (𝓝 (c * theta, Φ x)) (𝓝 (theta, x)) := by
    simpa only [hcancel, hleft] using hmap.continuousAt.tendsto
  have hcontact : IsLocalMin (fun z : ℝ × F.M => redLength F.S 0 p z.2 z.1 - psi z)
      (c * theta, Φ x) := by
    have htarget : ∀ᶠ z : ℝ × F.M in 𝓝 (c * theta, Φ x), z.2 ∈ Φ.target :=
      continuous_snd.continuousAt.tendsto.eventually (Φ.open_target.mem_nhds (Φ.map_source' hx))
    filter_upwards [htend.eventually hmin, htarget] with z hz hzt
    have hright : Φ (Φ.symm z.2) = z.2 := Φ.right_inv' hzt
    change redLength F.S 0 p (Φ x) (c * theta) - phi (theta, x) ≤
      redLength F.S 0 p (Φ (Φ.symm z.2)) (c * (z.1 / c)) - phi (z.1 / c, Φ.symm z.2) at hz
    change redLength F.S 0 p (Φ x) (c * theta) - psi (c * theta, Φ x) ≤
      redLength F.S 0 p z.2 z.1 - psi z
    simpa only [psi, hcancel, hleft, hright, mul_div_cancel₀ _ hc.ne'] using hz
  have ht : DifferentiableAt ℝ (fun t => phi (t, x)) theta :=
    (hphi.comp theta (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by norm_num) |>.differentiableAt
  have hdt : deriv (fun t => psi (t, Φ x)) (c * theta) = deriv (fun t => phi (t, x)) theta / c := by
    have hout : HasDerivAt (fun t => phi (t, x)) (deriv (fun t => phi (t, x)) theta) (c * theta / c) :=
      hcancel.symm ▸ ht.hasDerivAt
    simpa only [psi, hleft, Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
      (hout.comp (h := fun a => id a / c) (c * theta) ((hasDerivAt_id (c * theta)).div_const c)).deriv
  have hs : ContMDiffAt J 𝓘(ℝ, ℝ) 2 (fun y => phi (theta, y)) x :=
    hphi.comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hg' : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.base.metric (-(c * theta)))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [hg] with y hy
    intro v w
    rw [scaleMetric_inner]
    exact hy v w
  have hlap := laplacian_comp_symm_eq_of_partialDiffeomorph_inner g
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.base.metric (-(c * theta)))) Φ (x := x) hx hg' hs
  have hspace : ContMDiffAt I 𝓘(ℝ, ℝ) 2 ((fun y => phi (theta, y)) ∘ Φ.symm) (Φ x) := by
    apply ContMDiffAt.comp (Φ x) _ hinv
    simpa only [hleft] using hs
  have hgrad := (gradientFun_contMDiffAt_one (F.S.base.metric (-(c * theta))) hspace).mdifferentiableAt (by norm_num)
  change laplacian (leviCivitaConnectionOfMetric (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.base.metric (-(c * theta)))))
    (scaleMetric c⁻¹ (inv_pos.mpr hc) (F.S.base.metric (-(c * theta)))) _ _ = _ at hlap
  rw [lcConn_scaleMetric, laplacian_scaleMetric _ _ _ _ hgrad, inv_inv] at hlap
  have hn : Module.finrank ℝ E' = Module.finrank ℝ E :=
    ((Φ.isLocalDiffeomorphAt J I ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have hh := ancient_redLength_time_deriv_add_laplacian_lower_test F hF (mul_pos hc htheta) p (Φ x) psi hpsi hcontact
  have hm := mul_le_mul_of_nonneg_left hh hc.le
  rw [hdt] at hm
  simp only [psi, hcancel] at hm
  have hscale : c * (((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / (c * theta)) =
      ((Module.finrank ℝ E : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by field_simp
  rw [mul_add, mul_div_cancel₀ _ hc.ne', hscale] at hm
  rw [hn]
  exact hlap ▸ hm

theorem ancient_redLength_conjugate_heat_lower_test_pullback
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞) {x : M} (hx : x ∈ Φ.source)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (phi : ℝ × M → ℝ)
    (hphi : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2 phi (theta, x))
    (hmin : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi z) (theta, x)) :
    0 ≤ deriv (fun t => phi (t, x)) theta - laplacian (LeviCivita g) g (fun y => phi (theta, y)) x +
      normGradSqFun g (fun y => phi (theta, y)) x - c * F.S.scalar (-(c * theta)) (Φ x) +
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by
  have hheat := ancient_redLength_time_deriv_add_laplacian_lower_test_pullback F hF p Φ hx hc htheta g hg phi hphi hmin
  have hHJ := ancient_redLength_hamilton_jacobi_lower_test_pullback F hF p Φ hx hc htheta g hg.self_of_nhds
    (fun t y => phi (t, y)) (hphi.mdifferentiableAt (by norm_num)) hmin
  have halgebra : ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta +
      2 * (redLength F.S 0 p (Φ x) (c * theta) / (2 * theta)) =
      (Module.finrank ℝ E' : ℝ) / (2 * theta) := by ring
  nlinarith

end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/ReducedLengthHeatTestPullback.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHamiltonJacobi.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology NNReal
universe u uE uH

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem hamilton_jacobi_test_in_chart
    (g : SmoothRiemannianMetric I M) (p : M) {t : ℝ} {x : M}
    (hx : x ∈ (chartAt H p).source)
    (hxint : extChartAt I p x ∈ interior (extChartAt I p).target)
    (phi : ℝ × E → ℝ) (hphi : DifferentiableAt ℝ phi (t, extChartAt I p x)) :
    deriv (fun s => phi (s, extChartAt I p x)) t +
      (1 / 2 : ℝ) * normGradSqFun g (fun y => phi (t, extChartAt I p y)) x =
    fderiv ℝ phi (t, extChartAt I p x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ i : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) g p k i (extChartAt I p x) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E i) *
          fderiv ℝ phi (t, extChartAt I p x) (0, chartModelBasis E k) := by
  have ht := hphi.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (extChartAt I p x)))
  have hs := hphi.hasFDerivAt.comp (extChartAt I p x)
    ((hasFDerivAt_const t (extChartAt I p x)).prodMk (hasFDerivAt_id (extChartAt I p x)))
  have hg := normGradSqFun_comp_extChartAt g p (f := phi ∘ Prod.mk t) hx hxint
  have hdt : deriv (fun s => phi (s, extChartAt I p x)) t =
      fderiv ℝ phi (t, extChartAt I p x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rw [hs.fderiv] at hg
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.id_apply, Function.comp_def] at hg
  rw [hdt, hg]


end Coordinates

private theorem quadratic_hamiltonian_convergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {l : Filter ι} {U : Set (ℝ × E)} (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E)
    {A : ι → (ℝ × E) → κ → κ → ℝ} {a : (ℝ × E) → κ → κ → ℝ}
    {R : ι → (ℝ × E) → ℝ} {r : (ℝ × E) → ℝ}
    (hA : ∀ k j, TendstoLocallyUniformlyOn (fun n x => A n x k j) (fun x => a x k j) l U)
    (hR : TendstoLocallyUniformlyOn R r l U)
    (ha : ∀ k j, ContinuousOn (fun x => a x k j) U) (hr : ContinuousOn r U) :
    ContinuousOn
      (fun z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
        z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          a z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * r z.1 + z.2.1 / (2 * z.1.1)) (U ×ˢ univ) ∧
    TendstoLocallyUniformlyOn
      (fun n (z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ)) =>
        z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          A n z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * R n z.1 + z.2.1 / (2 * z.1.1))
      (fun z => z.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
          a z.1 k j * z.2.2 (0, b j) * z.2.2 (0, b k) -
        (1 / 2 : ℝ) * r z.1 + z.2.1 / (2 * z.1.1)) l (U ×ˢ univ) := by
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ)
  have hAA : TendstoLocallyUniformlyOn A a l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun k => tendstoLocallyUniformlyOn_pi.mpr (hA k)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun k => continuousOn_pi.mpr (ha k)
  have hAZ : TendstoLocallyUniformlyOn (fun n (z : Z) => A n z.1) (fun z => a z.1)
      l (U ×ˢ univ) := hAA.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hRZ : TendstoLocallyUniformlyOn (fun n (z : Z) => R n z.1) (fun z => r z.1)
      l (U ×ˢ univ) := hR.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hId : TendstoLocallyUniformlyOn (fun _ : ι => (id : Z → Z)) id l (U ×ˢ univ) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  let H : ((κ → κ → ℝ) × ℝ) × Z → ℝ := fun w =>
    w.2.2.2 (1, 0) + (1 / 2 : ℝ) * ∑ k, ∑ j,
      w.1.1 k j * w.2.2.2 (0, b j) * w.2.2.2 (0, b k) -
    (1 / 2 : ℝ) * w.1.2 + w.2.2.1 / (2 * w.2.1.1)
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, r z.1), z)) (U ×ˢ univ) :=
    ((haa.comp (s := U ×ˢ univ) continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      (hr.comp continuous_fst.continuousOn (fun _ hz => hz.1))).prodMk continuousOn_id
  have hH (z : Z) (hz : z ∈ U ×ˢ univ) : ContinuousAt H ((a z.1, r z.1), z) := by
    have ht : 2 * z.1.1 ≠ 0 := mul_ne_zero two_ne_zero (hU z.1 hz.1)
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact ⟨fun z hz => (hH z hz).comp_continuousWithinAt
      (f := fun y : Z => ((a y.1, r y.1), y)) (hcoeff z hz),
    ((hAZ.prodMk hRZ).prodMk hId).comp_of_continuousAt hcoeff hH⟩

section Pullback

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_upper_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMax (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) ≤ 0 := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMax (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := ancient_redLength_hamilton_jacobi_upper_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h

private theorem redLength_lower_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : DifferentiableAt ℝ phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    0 ≤ fderiv ℝ phi (theta, extChartAt J a x) (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E'), ∑ i : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a k i (extChartAt J a x) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' i) *
          fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt g x +
      redLength F.S 0 p (Φ x) (c * theta) / (2 * theta) := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E')
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (mdifferentiableAt_prod_module_iff _).mpr ⟨mdifferentiableAt_fst,
      (mdifferentiableAt_extChartAt (I := J) hxa).comp (theta, x) (f := Prod.snd) mdifferentiableAt_snd⟩
  have hphiM : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ)
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.mdifferentiableAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have h := ancient_redLength_hamilton_jacobi_lower_test_of_local_pullback_metric
    F hF p Φ U hU hx hc htheta g hg (fun t y => phi (t, extChartAt J a y)) hphiM htestM
  have hxint : extChartAt J a x ∈ interior (extChartAt J a).target := by
    rw [(isOpen_extChartAt_target (I := J) a).interior_eq]
    exact (extChartAt J a).map_source hxs
  rwa [hamilton_jacobi_test_in_chart g a hxa hxint phi hphi] at h


private theorem redLength_hamilton_jacobi_chart_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Phi : ℕ → PartialDiffeomorph J I M F.M ∞) (a : M)
    {V : Set (ℝ × E')} (hV : IsOpen V)
    (hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt J a).target)
    (G : ℕ → ℝ → SmoothRiemannianMetric J M) (g : ℝ → SmoothRiemannianMetric J M)
    (hG : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens M,
      (extChartAt J a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace J x,
        (G n theta).inner x v w = (c n)⁻¹ * (F.S.base.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv J I (Phi n) x v) (mfderiv J I (Phi n) x w))
    (hA : ∀ k j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a k j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a k j z.2) atTop V)
    (hR : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => metricScalarAt (G n z.1) ((extChartAt J a).symm z.2))
      (fun z => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) atTop V)
    (ha : ∀ k j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a k j z.2) V)
    (hr : ContinuousOn (fun z : ℝ × E' => metricScalarAt (g z.1) ((extChartAt J a).symm z.2)) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
        (P : (ℝ × E') →L[ℝ] ℝ) =>
      P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
      (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => ell y - phi y) z → H g z (ell z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => ell y - phi y) z → 0 ≤ H g z (ell z) (fderiv ℝ phi z)) := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) =>
    P (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
      chartInvGramOnE (I := J) (g z.1) a k j z.2 * P (0, chartModelBasis E' j) * P (0, chartModelBasis E' k) -
    (1 / 2 : ℝ) * metricScalarAt (g z.1) ((extChartAt J a).symm z.2) + r / (2 * z.1)
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  obtain ⟨hH, hHconv⟩ := quadratic_hamiltonian_convergence
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') hA hR ha hr
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, _⟩ := hn
    intro z hz
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hsp : ContinuousAt (fun y : E' => Phi n ((extChartAt J a).symm y)) z.2 :=
      ((Phi n).mdifferentiableAt (by simp) (hsource hxU)).continuousAt.comp
        (continuousAt_extChartAt_symm'' (hVdomain hz).2)
    have hmap : ContinuousAt (fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) z :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk
        (hsp.comp continuous_snd.continuousAt)
    have hp : (c n * z.1, Phi n ((extChartAt J a).symm z.2)) ∈ Ioi 0 ×ˢ univ :=
      ⟨mul_pos (hc n) (hVdomain hz).1, mem_univ _⟩
    exact (((continuousOn_redLength_space_time_of_ancient F hF p).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).comp
        (f := fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) hmap).continuousWithinAt
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 1 phi z →
      (IsLocalMax (fun y => f n y - phi y) z → H (G n) z (f n z) (fderiv ℝ phi z) ≤ 0) ∧
      (IsLocalMin (fun y => f n y - phi y) z → 0 ≤ H (G n) z (f n z) (fderiv ℝ phi z)) := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : DifferentiableAt ℝ phi (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by
      rw [hright, Prod.eta]
      exact hphi.differentiableAt (by norm_num)
    constructor
    · intro hmax
      have hm : IsLocalMax (fun y : ℝ × E' => f n y - phi y)
          (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by simpa only [hright, Prod.eta] using hmax
      have hh := redLength_upper_test_in_chart F hF p (Phi n) U hsource hxU
        (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi hpd hm
      simpa only [hright, Prod.eta] using hh
    · intro hmin
      have hm : IsLocalMin (fun y : ℝ × E' => f n y - phi y)
          (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by simpa only [hright, Prod.eta] using hmin
      have hh := redLength_lower_test_in_chart F hF p (Phi n) U hsource hxU
        (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi hpd hm
      simpa only [hright, Prod.eta] using hh
  dsimp only
  intro z hz phi hphi
  exact ⟨fun hmax => DifferentialGeometry.Analysis.HamiltonJacobi.upper_test_le_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).1) hz phi hphi hmax,
    fun hmin => DifferentialGeometry.Analysis.HamiltonJacobi.lower_test_ge_of_tendstoLocallyUniformlyOn
      (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv (htests.mono fun n hn z hz phi hp => (hn z hz phi hp).2) hz phi hphi hmin⟩


end Pullback

section Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem metricScalar_locally_uniform_of_metric_convergence
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (g : ℕ → ℝ → SmoothRiemannianMetric I M) (R : SmoothRiemannianMetric I M)
    (hconv : ∀ K : Set M, IsCompact K → ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc c b,
        metricDerivNormSupOn K r (g n t) (S.base.metric t) R < epsilon)
    (p : M) :
    TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E) => metricScalarAt (g n z.1) ((extChartAt I p).symm z.2))
      (fun z => metricScalarAt (S.base.metric z.1) ((extChartAt I p).symm z.2)) atTop
      (Ioo c b ×ˢ (extChartAt I p).target) := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) p))).mpr
  intro Q hQt hQ
  have hK : IsCompact (Prod.snd '' Q) := hQ.image continuous_snd
  have hKt : Prod.snd '' Q ⊆ (extChartAt I p).target := by
    rintro y ⟨z, hz, rfl⟩
    exact (hQt hz).2
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  obtain ⟨N, hN⟩ := uniform_metricScalar_jets_of_metric_convergence_on_closed_interval
    S hS hac hcb hslab hreg g R isCompact_Icc Subset.rfl hconv p hK hKt 0
      (epsilon / 2) (half_pos hepsilon)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z hz
  have hh := hN n hn z.1 ⟨(hQt hz).1.1.le, (hQt hz).1.2.le⟩ z.2 ⟨z, hz, rfl⟩
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map] at hh
  rw [dist_comm, dist_eq_norm]
  exact hh.trans_lt (half_lt_self hepsilon)


end Metric

section BackwardFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

omit [NeZero (Module.finrank ℝ E)] in
private theorem backward_solution_chart_coefficients_continuous
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) (a : L.M) :
    (∀ k j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (L.S.base.metric (1 - w.1)) a k j w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) ∧
    ContinuousOn (fun w : ℝ × E => metricScalarAt (L.S.base.metric (1 - w.1)) ((extChartAt I a).symm w.2))
      (Ioi 1 ×ˢ (extChartAt I a).target) := by
  constructor
  · intro k j
    have hh := MetricFamilySmoothOn.chartInvGramOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl a k j
    apply hh.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
    intro w hw
    refine ⟨?_, ?_⟩
    · change 1 - w.1 < 0
      exact sub_neg.mpr hw.1
    · rw [(isOpen_extChartAt_target (I := I) a).interior_eq]
      exact hw.2
  · have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2)
        (Ioi 1 ×ˢ (extChartAt I a).target) :=
      (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => hw.2)
    have hh : ContinuousOn (fun w : ℝ × L.M => metricScalarAt (L.S.base.metric w.1) w.2)
        (Iic 0 ×ˢ univ) := L.isSolution.scalarCont
    have hmap : ContinuousOn (fun w : ℝ × E => (1 - w.1, (extChartAt I a).symm w.2))
        (Ioi 1 ×ˢ (extChartAt I a).target) :=
      (continuous_const.sub continuous_fst).continuousOn.prodMk hxcont
    have hmaps : MapsTo (fun w : ℝ × E => (1 - w.1, (extChartAt I a).symm w.2))
        (Ioi 1 ×ˢ (extChartAt I a).target) (Iic 0 ×ˢ univ) := by
      intro w hw
      refine ⟨?_, mem_univ _⟩
      change 1 - w.1 ≤ 0
      exact sub_nonpos.mpr hw.1.le
    have hresult := hh.comp hmap hmaps
    exact hresult

theorem hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.base.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 1 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    let H := fderiv ℝ phi z (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
          fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      f z / (2 * z.1)
    (IsLocalMax (fun w => f w - phi w) z → H ≤ 0) ∧
      (IsLocalMin (fun w => f w - phi w) z → 0 ≤ H) := by
  obtain ⟨K, ⟨hKn, hK⟩, hKt⟩ := (compact_basis_nhds z.2).mem_iff.mp
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz.2)
  let V := Ioo (1 : ℝ) T ×ˢ interior K
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_interior
  have hzV : z ∈ V := ⟨hz.1, mem_interior_iff_mem_nhds.mpr hKn⟩
  have hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨zero_lt_one.trans hw.1.1, hKt (interior_subset hw.2)⟩
  let G' := fun n theta => G n (1 - theta)
  let g := fun theta => L.S.base.metric (1 - theta)
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  have hcompact : IsCompact ((extChartAt I a).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)
  have hlocal : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens L.M,
      (extChartAt I a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set L.M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G' n theta).inner x v w = (c n)⁻¹ * (F.S.base.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w) := by
    filter_upwards [hG _ hcompact] with n hn
    obtain ⟨U, hU, hKU, hUsrc, hinner⟩ := hn
    refine ⟨⟨U, hU⟩, ?_, hUsrc, ?_⟩
    · rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact hKU ⟨w.2, interior_subset hw.2, rfl⟩
    · intro theta x hx v w
      have htime : c n * ((1 - theta) - 1) = -(c n * theta) := by ring
      simpa only [G', htime] using hinner (1 - theta) x hx v w
  have hinterval : Icc (1 - T) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  have hslab : Icc (-T) 0 ⊆ ancientTimeInterval.carrier := fun _ ht => ht.2
  have hreg : Ioo (-T) 0 ⊆ ancientTimeInterval.regular := fun _ ht => ht.2
  have hleft : -T < 1 - T := by linarith
  have hright : 1 - T < 0 := by linarith
  let P : ℝ × E → ℝ × E := fun w => (1 - w.1, w.2)
  have hP : Continuous P := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hPV : MapsTo P V (Ioo (1 - T) 0 ×ˢ (extChartAt I a).target) := by
    intro w hw
    exact ⟨⟨by dsimp only [P]; linarith only [hw.1.2],
      by dsimp only [P]; linarith only [hw.1.1]⟩, hKt (interior_subset hw.2)⟩
  have hA (k j : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => chartInvGramOnE (I := I) (G' n w.1) a k j w.2)
      (fun w => chartInvGramOnE (I := I) (g w.1) a k j w.2) atTop V :=
    (chartInvGram_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a k j).comp P hPV hP.continuousOn
  have hR : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => metricScalarAt (G' n w.1) ((extChartAt I a).symm w.2))
      (fun w => metricScalarAt (g w.1) ((extChartAt I a).symm w.2)) atTop V :=
    (metricScalar_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a).comp P hPV hP.continuousOn
  have hVcont : V ⊆ Ioi 1 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨hw.1.1, (hVdomain hw).2⟩
  obtain ⟨hga, hgr⟩ := backward_solution_chart_coefficients_continuous L a
  have ha (k j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (g w.1) a k j w.2) V := (hga k j).mono hVcont
  have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2) V :=
    (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => (hVdomain hw).2)
  have hr : ContinuousOn (fun w : ℝ × E => metricScalarAt (g w.1) ((extChartAt I a).symm w.2)) V :=
    hgr.mono hVcont
  have hf : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => redLength F.S 0 p (Phi n ((extChartAt I a).symm w.2)) (c n * w.1)) f atTop V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
    intro Q hQV hQ
    let B : ℝ × E → L.M × Icc (1 : ℝ) T :=
      fun w => ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    have hB : ContinuousOn B V := hxcont.prodMk (continuous_projIcc.comp continuous_fst).continuousOn
    have himage := hQ.image_of_continuousOn (hB.mono hQV)
    have hcQ := Metric.tendstoUniformlyOn_iff.mp (hell (B '' Q) himage)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [hcQ epsilon hepsilon] with n hn
    intro w hw
    have ht : w.1 ∈ Icc (1 : ℝ) T := ⟨(hQV hw).1.1.le, (hQV hw).1.2.le⟩
    have hh := hn (B w) ⟨w, hw, rfl⟩
    simpa only [B, f, projIcc_of_mem hT.le ht] using hh
  exact redLength_hamilton_jacobi_chart_limit F hF p c hc Phi a hV hVdomain
    G' g hlocal hA hR ha hr f hf z hzV phi hphi

theorem backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 1 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    let H := fderiv ℝ phi z (1, 0) + (1 / 2 : ℝ) *
      ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
          fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      f z / (2 * z.1)
    (IsLocalMax (fun w => f w - phi w) z → H ≤ 0) ∧
      (IsLocalMin (fun w => f w - phi w) z → 0 ≤ H) := by
  apply hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.base.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh


theorem backward_flow_reducedLength_limit_hamilton_jacobi_ae_in_chart
    [MeasurableSpace E] [BorelSpace E]
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (a : L.M) (μ : MeasureTheory.Measure (ℝ × E)) [μ.IsAddHaarMeasure] :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    ∀ᵐ z ∂μ.restrict (Ioo 1 T ×ˢ (extChartAt I a).target),
      fderiv ℝ f z (1, 0) + (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ f z (0, chartModelBasis E j) * fderiv ℝ f z (0, chartModelBasis E k) -
        (1 / 2 : ℝ) * metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        f z / (2 * z.1) = 0 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace H L.M
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  let Ω := Ioo (1 : ℝ) T ×ˢ (extChartAt I a).target
  have hΩ : IsOpen Ω := isOpen_Ioo.prod (isOpen_extChartAt_target (I := I) a)
  have hf : LocallyLipschitzOn Ω f :=
    (Geometry.Riemannian.locallyLipschitzOn_comp_extChartAt_symm_of_spacetime_bounds
      (L.S.base.metric 0) L.basepoint hT.le ell hLip a).mono
      (fun _ hz => ⟨mem_univ _, hz.2⟩)
  let HJ : (ℝ × E) → ℝ → ((ℝ × E) →L[ℝ] ℝ) → ℝ := fun z r p =>
    p (1, 0) + (1 / 2 : ℝ) * ∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
      chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
        p (0, chartModelBasis E j) * p (0, chartModelBasis E k) -
      (1 / 2 : ℝ) * metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
      r / (2 * z.1)
  apply DifferentialGeometry.Analysis.HamiltonJacobi.ae_eq_zero_of_tests_of_locallyLipschitzOn
    (H := HJ) hΩ hf
  · intro z hz φ hφ
    exact (backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a hz φ
        (hφ.of_le (by simp)).contDiffAt).1
  · intro z hz φ hφ
    exact (backward_flow_reducedLength_limit_hamilton_jacobi_tests_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a hz φ
        (hφ.of_le (by simp)).contDiffAt).2
  · obtain ⟨hA, hR⟩ := backward_solution_chart_coefficients_continuous L a
    intro z hz
    have hz' : z.1 ∈ Ioi 1 ×ˢ (extChartAt I a).target := ⟨hz.1.1.1, hz.1.2⟩
    have hdom := (isOpen_Ioi.prod (isOpen_extChartAt_target (I := I) a)).mem_nhds hz'
    have hAc (k j : Fin (Module.finrank ℝ E)) : ContinuousAt
        (fun w : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
          chartInvGramOnE (I := I) (L.S.base.metric (1 - w.1.1)) a k j w.1.2) z :=
      ((hA k j z.1 hz').continuousAt hdom).comp continuousAt_fst
    have hRc : ContinuousAt
        (fun w : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) =>
          metricScalarAt (L.S.base.metric (1 - w.1.1)) ((extChartAt I a).symm w.1.2)) z :=
      ((hR z.1 hz').continuousAt hdom).comp continuousAt_fst
    have htime : 2 * z.1.1 ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (zero_lt_one.trans hz.1.1.1))
    apply ContinuousAt.continuousWithinAt
    dsimp only [HJ]
    fun_prop (disch := exact htime)

end BackwardFlow
end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHamiltonJacobi.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatTest.lean ======
section


set_option autoImplicit false
noncomputable section
namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open Filter Set
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology
universe u uE uH

private theorem linear_heat_operator_convergence
    {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]
    {l : Filter ι} {U : Set (ℝ × E)} (hU : ∀ z ∈ U, z.1 ≠ 0) (b : κ → E) (d : ℝ)
    {A : ι → (ℝ × E) → κ → κ → ℝ} {a : (ℝ × E) → κ → κ → ℝ}
    {B : ι → (ℝ × E) → κ → κ → κ → ℝ} {beta : (ℝ × E) → κ → κ → κ → ℝ}
    (hA : ∀ i j, TendstoLocallyUniformlyOn (fun n x => A n x i j) (fun x => a x i j) l U)
    (hB : ∀ i j k, TendstoLocallyUniformlyOn (fun n x => B n x i j k) (fun x => beta x i j k) l U)
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) U)
    (hb : ∀ i j k, ContinuousOn (fun x => beta x i j k) U) :
    ContinuousOn
      (fun z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) (U ×ˢ univ) ∧
    TendstoLocallyUniformlyOn
      (fun n (z : (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)) =>
        (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
          ∑ i, ∑ j, A n z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
            ∑ k, B n z.1 i j k * z.2.2.1 (0, b k)))
      (fun z => (d / 2 - z.2.1) / z.1.1 - z.2.2.1 (1, 0) -
        ∑ i, ∑ j, a z.1 i j * (z.2.2.2 (0, b i) (0, b j) -
          ∑ k, beta z.1 i j k * z.2.2.1 (0, b k))) l (U ×ˢ univ) := by
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ ((ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
  let Z := (ℝ × E) × ℝ × ((ℝ × E) →L[ℝ] ℝ) × ((ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ)
  have hAA : TendstoLocallyUniformlyOn A a l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr (hA i)
  have hBB : TendstoLocallyUniformlyOn B beta l U :=
    tendstoLocallyUniformlyOn_pi.mpr fun i => tendstoLocallyUniformlyOn_pi.mpr fun j => tendstoLocallyUniformlyOn_pi.mpr (hB i j)
  have haa : ContinuousOn a U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr (ha i)
  have hbb : ContinuousOn beta U := continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => continuousOn_pi.mpr (hb i j)
  have hAZ : TendstoLocallyUniformlyOn (fun n (z : Z) => A n z.1) (fun z => a z.1)
      l (U ×ˢ univ) := hAA.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hBZ : TendstoLocallyUniformlyOn (fun n (z : Z) => B n z.1) (fun z => beta z.1)
      l (U ×ˢ univ) := hBB.comp Prod.fst (fun _ hz => hz.1) continuous_fst.continuousOn
  have hId : TendstoLocallyUniformlyOn (fun _ : ι => (id : Z → Z)) id l (U ×ˢ univ) := by
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    intro V hV
    exact Eventually.of_forall fun _ _ _ => refl_mem_uniformity hV
  let H : ((κ → κ → ℝ) × (κ → κ → κ → ℝ)) × Z → ℝ := fun w =>
    (d / 2 - w.2.2.1) / w.2.1.1 - w.2.2.2.1 (1, 0) -
      ∑ i, ∑ j, w.1.1 i j * (w.2.2.2.2 (0, b i) (0, b j) -
        ∑ k, w.1.2 i j k * w.2.2.2.1 (0, b k))
  have hcoeff : ContinuousOn (fun z : Z => ((a z.1, beta z.1), z)) (U ×ˢ univ) :=
    ((haa.comp (s := U ×ˢ univ) continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk
      (hbb.comp continuous_fst.continuousOn (fun _ hz => hz.1))).prodMk continuousOn_id
  have hH (z : Z) (hz : z ∈ U ×ˢ univ) : ContinuousAt H ((a z.1, beta z.1), z) := by
    have ht := hU z.1 hz.1
    dsimp only [H, Z]
    fun_prop (disch := exact ht)
  exact ⟨fun z hz => (hH z hz).comp_continuousWithinAt
      (f := fun y : Z => ((a y.1, beta y.1), y)) (hcoeff z hz),
    ((hAZ.prodMk hBZ).prodMk hId).comp_of_continuousAt hcoeff hH⟩

section Pullback

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
variable (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]

private theorem redLength_heat_lower_test_in_chart
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F)
    (p : F.M) (Φ : PartialDiffeomorph J I M F.M ∞)
    (U : TopologicalSpace.Opens M) (hU : (U : Set M) ⊆ Φ.source) {x : M} (hx : x ∈ U)
    {c theta : ℝ} (hc : 0 < c) (htheta : 0 < theta)
    (g : SmoothRiemannianMetric J M)
    (hg : ∀ y ∈ U, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w))
    (a : M) (hxa : x ∈ (chartAt H' a).source)
    (phi : ℝ × E' → ℝ) (hphi : ContDiffAt ℝ 2 phi (theta, extChartAt J a x))
    (htest : IsLocalMin (fun z : ℝ × E' =>
      redLength F.S 0 p (Φ ((extChartAt J a).symm z.2)) (c * z.1) - phi z)
      (theta, extChartAt J a x)) :
    fderiv ℝ phi (theta, extChartAt J a x) (1, 0) +
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) g a i j (extChartAt J a x) *
          (fderiv ℝ (fderiv ℝ phi) (theta, extChartAt J a x) (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), chartChristoffel (I := J) g a i j k (extChartAt J a x) *
              fderiv ℝ phi (theta, extChartAt J a x) (0, chartModelBasis E' k)) ≤
      ((Module.finrank ℝ E' : ℝ) / 2 - redLength F.S 0 p (Φ x) (c * theta)) / theta := by
  have hxs : x ∈ (extChartAt J a).source := by
    simpa only [extChartAt_source] using hxa
  have hchart : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ × E') 2
      (fun z : ℝ × M => (z.1, extChartAt J a z.2)) (theta, x) :=
    (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst,
      (contMDiffAt_extChartAt' hxa).comp (theta, x) (f := Prod.snd) contMDiffAt_snd⟩
  have hphiM : ContMDiffAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) 2
      (fun z : ℝ × M => phi (z.1, extChartAt J a z.2)) (theta, x) :=
    hphi.contMDiffAt.comp (theta, x) hchart
  have htestM : IsLocalMin (fun z : ℝ × M =>
      redLength F.S 0 p (Φ z.2) (c * z.1) - phi (z.1, extChartAt J a z.2)) (theta, x) := by
    have hsrc : ∀ᶠ z : ℝ × M in 𝓝 (theta, x), z.2 ∈ (extChartAt J a).source :=
      continuous_snd.continuousAt.tendsto.eventually (by
        change (extChartAt J a).source ∈ 𝓝 x
        simpa only [extChartAt_source] using (chartAt H' a).open_source.mem_nhds hxa)
    filter_upwards [hchart.continuousAt.tendsto.eventually htest, hsrc] with z hz hzs
    simpa only [(extChartAt J a).left_inv hzs, (extChartAt J a).left_inv hxs] using hz
  have hlocal : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace J y,
      g.inner y v w = c⁻¹ * (F.S.base.metric (-(c * theta))).inner (Φ y)
        (mfderiv J I Φ y v) (mfderiv J I Φ y w) := by
    filter_upwards [U.isOpen.mem_nhds hx] with y hy
    exact hg y hy
  have hh := ancient_redLength_time_deriv_add_laplacian_lower_test_pullback
    F hF p Φ (hU hx) hc htheta g hlocal (fun z => phi (z.1, extChartAt J a z.2)) hphiM htestM
  have ht := (hphi.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt theta
    ((hasDerivAt_id theta).prodMk (hasDerivAt_const theta (extChartAt J a x)))
  have hdt : deriv (fun t => phi (t, extChartAt J a x)) theta =
      fderiv ℝ phi (theta, extChartAt J a x) (1, 0) := by
    simpa only [Function.comp_def, id_eq] using ht.deriv
  rwa [hdt, laplacian_time_slice_comp_extChartAt g a hxa phi hphi] at hh

private theorem redLength_heat_chart_limit
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (Phi : ℕ → PartialDiffeomorph J I M F.M ∞) (a : M)
    {V : Set (ℝ × E')} (hV : IsOpen V)
    (hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt J a).target)
    (G : ℕ → ℝ → SmoothRiemannianMetric J M) (g : ℝ → SmoothRiemannianMetric J M)
    (hG : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens M,
      (extChartAt J a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace J x,
        (G n theta).inner x v w = (c n)⁻¹ * (F.S.base.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv J I (Phi n) x v) (mfderiv J I (Phi n) x w))
    (hA : ∀ i j : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartInvGramOnE (I := J) (G n z.1) a i j z.2)
      (fun z => chartInvGramOnE (I := J) (g z.1) a i j z.2) atTop V)
    (hB : ∀ i j k : Fin (Module.finrank ℝ E'), TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => chartChristoffel (I := J) (G n z.1) a i j k z.2)
      (fun z => chartChristoffel (I := J) (g z.1) a i j k z.2) atTop V)
    (ha : ∀ i j : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartInvGramOnE (I := J) (g z.1) a i j z.2) V)
    (hb : ∀ i j k : Fin (Module.finrank ℝ E'), ContinuousOn
      (fun z : ℝ × E' => chartChristoffel (I := J) (g z.1) a i j k z.2) V)
    (ell : ℝ × E' → ℝ)
    (hell : TendstoLocallyUniformlyOn
      (fun n (z : ℝ × E') => redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1))
      ell atTop V) :
    ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => ell y - phi y) z →
        fderiv ℝ phi z (1, 0) +
          ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
            chartInvGramOnE (I := J) (g z.1) a i j z.2 *
              (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
                ∑ k : Fin (Module.finrank ℝ E'), chartChristoffel (I := J) (g z.1) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E' k)) ≤
          ((Module.finrank ℝ E' : ℝ) / 2 - ell z) / z.1 := by
  let H := fun (g : ℝ → SmoothRiemannianMetric J M) (z : ℝ × E') (r : ℝ)
      (P : (ℝ × E') →L[ℝ] ℝ) (A : (ℝ × E') →L[ℝ] (ℝ × E') →L[ℝ] ℝ) =>
    ((Module.finrank ℝ E' : ℝ) / 2 - r) / z.1 - P (1, 0) -
      ∑ i : Fin (Module.finrank ℝ E'), ∑ j : Fin (Module.finrank ℝ E'),
        chartInvGramOnE (I := J) (g z.1) a i j z.2 *
          (A (0, chartModelBasis E' i) (0, chartModelBasis E' j) -
            ∑ k : Fin (Module.finrank ℝ E'), chartChristoffel (I := J) (g z.1) a i j k z.2 * P (0, chartModelBasis E' k))
  let f (n : ℕ) (z : ℝ × E') := redLength F.S 0 p (Phi n ((extChartAt J a).symm z.2)) (c n * z.1)
  obtain ⟨hH, hHconv⟩ := linear_heat_operator_convergence
    (fun z hz => (hVdomain hz).1.ne') (chartModelBasis E') (Module.finrank ℝ E') hA hB ha hb
  have hcont : ∀ᶠ n in atTop, ContinuousOn (f n) V := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, _⟩ := hn
    intro z hz
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hsp : ContinuousAt (fun y : E' => Phi n ((extChartAt J a).symm y)) z.2 :=
      ((Phi n).mdifferentiableAt (by simp) (hsource hxU)).continuousAt.comp
        (continuousAt_extChartAt_symm'' (hVdomain hz).2)
    have hmap : ContinuousAt (fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) z :=
      (continuous_const.mul continuous_fst).continuousAt.prodMk
        (hsp.comp continuous_snd.continuousAt)
    have hp : (c n * z.1, Phi n ((extChartAt J a).symm z.2)) ∈ Ioi 0 ×ˢ univ :=
      ⟨mul_pos (hc n) (hVdomain hz).1, mem_univ _⟩
    exact (((continuousOn_redLength_space_time_of_ancient F hF p).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds hp)).comp
        (f := fun y : ℝ × E' => (c n * y.1, Phi n ((extChartAt J a).symm y.2))) hmap).continuousWithinAt
  have htests : ∀ᶠ n in atTop, ∀ z ∈ V, ∀ phi : ℝ × E' → ℝ, ContDiffAt ℝ 2 phi z →
      IsLocalMin (fun y => f n y - phi y) z →
        0 ≤ H (G n) z (f n z) (fderiv ℝ phi z) (fderiv ℝ (fderiv ℝ phi) z) := by
    filter_upwards [hG] with n hn
    obtain ⟨U, himage, hsource, hinner⟩ := hn
    intro z hz phi hphi hmin
    have hxU : (extChartAt J a).symm z.2 ∈ U := himage ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
    have hxs : (extChartAt J a).symm z.2 ∈ (chartAt H' a).source := by
      simpa only [extChartAt_source] using (extChartAt J a).map_target (hVdomain hz).2
    have hright : extChartAt J a ((extChartAt J a).symm z.2) = z.2 :=
      (extChartAt J a).right_inv (hVdomain hz).2
    have hpd : ContDiffAt ℝ 2 phi (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by
      simpa only [hright, Prod.eta] using hphi
    have hm : IsLocalMin (fun y : ℝ × E' => f n y - phi y)
        (z.1, extChartAt J a ((extChartAt J a).symm z.2)) := by simpa only [hright, Prod.eta] using hmin
    have hh := redLength_heat_lower_test_in_chart F hF p (Phi n) U hsource hxU
      (hc n) (hVdomain hz).1 (G n z.1) (hinner z.1) a hxs phi hpd hm
    simp only [hright, Prod.eta] at hh
    exact sub_nonneg.mpr ((le_sub_iff_add_le').mpr hh)
  intro z hz phi hphi hmin
  have hh := DifferentialGeometry.Analysis.Viscosity.lower_test_ge_of_tendstoLocallyUniformlyOn
    (H := H g) (Hn := fun n => H (G n)) hV hcont hell hH hHconv htests hz phi hphi hmin
  exact (le_sub_iff_add_le').mp (sub_nonneg.mp hh)

end Pullback
section BackwardFlow

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

private theorem backward_solution_heat_coefficients_continuous
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval) (a : L.M) :
    (∀ i j : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (L.S.base.metric (1 - w.1)) a i j w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) ∧
    (∀ i j k : Fin (Module.finrank ℝ E), ContinuousOn
      (fun w : ℝ × E => chartChristoffel (I := I) (L.S.base.metric (1 - w.1)) a i j k w.2)
      (Ioi 1 ×ˢ (extChartAt I a).target)) := by
  have hmap : Continuous (fun w : ℝ × E => (1 - w.1, w.2)) :=
    (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hmaps : MapsTo (fun w : ℝ × E => (1 - w.1, w.2))
      (Ioi 1 ×ˢ (extChartAt I a).target) (Iio 0 ×ˢ interior (extChartAt I a).target) := by
    intro w hw
    change 1 - w.1 < 0 ∧ w.2 ∈ interior (extChartAt I a).target
    exact ⟨sub_neg.mpr hw.1, by simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hw.2⟩
  constructor
  · intro i j
    have hh := (MetricFamilySmoothOn.chartInvGramOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl a i j).comp hmap.continuousOn hmaps
    exact hh
  · intro i j k
    have hh := (MetricFamilySmoothOn.chartChristoffelOnE_continuousOn L.isSolution.smoothMetric
      (J := Iio 0) Subset.rfl (uniqueDiffOn_Iio 0) a i j k).comp hmap.continuousOn hmaps
    exact hh

theorem heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.base.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      fderiv ℝ phi z (1, 0) +
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k)) ≤
        ((Module.finrank ℝ E : ℝ) / 2 - f z) / z.1 := by
  obtain ⟨K, ⟨hKn, hK⟩, hKt⟩ := (compact_basis_nhds z.2).mem_iff.mp
    ((isOpen_extChartAt_target (I := I) a).mem_nhds hz.2)
  let V := Ioo (1 : ℝ) T ×ˢ interior K
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_interior
  have hzV : z ∈ V := ⟨hz.1, mem_interior_iff_mem_nhds.mpr hKn⟩
  have hVdomain : V ⊆ Ioi 0 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨zero_lt_one.trans hw.1.1, hKt (interior_subset hw.2)⟩
  let G' := fun n theta => G n (1 - theta)
  let g := fun theta => L.S.base.metric (1 - theta)
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  have hcompact : IsCompact ((extChartAt I a).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm a).mono hKt)
  have hlocal : ∀ᶠ n in atTop, ∃ U : TopologicalSpace.Opens L.M,
      (extChartAt I a).symm '' (Prod.snd '' V) ⊆ U ∧ (U : Set L.M) ⊆ (Phi n).source ∧
      ∀ theta : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
        (G' n theta).inner x v w = (c n)⁻¹ * (F.S.base.metric (-(c n * theta))).inner (Phi n x)
          (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w) := by
    filter_upwards [hG _ hcompact] with n hn
    obtain ⟨U, hU, hKU, hUsrc, hinner⟩ := hn
    refine ⟨⟨U, hU⟩, ?_, hUsrc, ?_⟩
    · rintro x ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      exact hKU ⟨w.2, interior_subset hw.2, rfl⟩
    · intro theta x hx v w
      have htime : c n * ((1 - theta) - 1) = -(c n * theta) := by ring
      simpa only [G', htime] using hinner (1 - theta) x hx v w
  have hinterval : Icc (1 - T) 0 ⊆ Iic (0 : ℝ) := fun _ ht => ht.2
  have hslab : Icc (-T) 0 ⊆ ancientTimeInterval.carrier := fun _ ht => ht.2
  have hreg : Ioo (-T) 0 ⊆ ancientTimeInterval.regular := fun _ ht => ht.2
  have hleft : -T < 1 - T := by linarith
  have hright : 1 - T < 0 := by linarith
  let P : ℝ × E → ℝ × E := fun w => (1 - w.1, w.2)
  have hP : Continuous P := (continuous_const.sub continuous_fst).prodMk continuous_snd
  have hPV : MapsTo P V (Ioo (1 - T) 0 ×ˢ (extChartAt I a).target) := by
    intro w hw
    exact ⟨⟨by dsimp only [P]; linarith only [hw.1.2],
      by dsimp only [P]; linarith only [hw.1.1]⟩, hKt (interior_subset hw.2)⟩
  have hA (k j : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => chartInvGramOnE (I := I) (G' n w.1) a k j w.2)
      (fun w => chartInvGramOnE (I := I) (g w.1) a k j w.2) atTop V :=
    (chartInvGram_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a k j).comp P hPV hP.continuousOn
  have hB (i j k : Fin (Module.finrank ℝ E)) : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => chartChristoffel (I := I) (G' n w.1) a i j k w.2)
      (fun w => chartChristoffel (I := I) (g w.1) a i j k w.2) atTop V :=
    (chartChristoffel_locally_uniform_of_metric_convergence L.S L.isSolution hleft hright
      hslab hreg G R (hmetric (1 - T) 0 hinterval) a i j k).comp P hPV hP.continuousOn
  have hVcont : V ⊆ Ioi 1 ×ˢ (extChartAt I a).target :=
    fun w hw => ⟨hw.1.1, (hVdomain hw).2⟩
  obtain ⟨hga, hgb⟩ := backward_solution_heat_coefficients_continuous L a
  have ha (k j : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => chartInvGramOnE (I := I) (g w.1) a k j w.2) V := (hga k j).mono hVcont
  have hxcont : ContinuousOn (fun w : ℝ × E => (extChartAt I a).symm w.2) V :=
    (continuousOn_extChartAt_symm a).comp continuous_snd.continuousOn (fun _ hw => (hVdomain hw).2)
  have hb (i j k : Fin (Module.finrank ℝ E)) : ContinuousOn
      (fun w : ℝ × E => chartChristoffel (I := I) (g w.1) a i j k w.2) V := (hgb i j k).mono hVcont
  have hf : TendstoLocallyUniformlyOn
      (fun n (w : ℝ × E) => redLength F.S 0 p (Phi n ((extChartAt I a).symm w.2)) (c n * w.1)) f atTop V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
    intro Q hQV hQ
    let B : ℝ × E → L.M × Icc (1 : ℝ) T :=
      fun w => ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    have hB : ContinuousOn B V := hxcont.prodMk (continuous_projIcc.comp continuous_fst).continuousOn
    have himage := hQ.image_of_continuousOn (hB.mono hQV)
    have hcQ := Metric.tendstoUniformlyOn_iff.mp (hell (B '' Q) himage)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro epsilon hepsilon
    filter_upwards [hcQ epsilon hepsilon] with n hn
    intro w hw
    have ht : w.1 ∈ Icc (1 : ℝ) T := ⟨(hQV hw).1.1.le, (hQV hw).1.2.le⟩
    have hh := hn (B w) ⟨w, hw, rfl⟩
    simpa only [B, f, projIcc_of_mem hT.le ht] using hh
  exact redLength_heat_chart_limit F hF p c hc Phi a hV hVdomain
    G' g hlocal hA hB ha hb f hf z hzV phi hphi

theorem backward_flow_reducedLength_limit_heat_lower_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      fderiv ℝ phi z (1, 0) +
        ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k)) ≤
        ((Module.finrank ℝ E : ℝ) / 2 - f z) / z.1 := by
  apply heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.base.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh


variable [NeZero (Module.finrank ℝ E)]

theorem conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.base.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      0 ≤ fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k)) -
        metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        (Module.finrank ℝ E : ℝ) / (2 * z.1) := by
  dsimp only
  intro hmin
  have hheat := heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p c hc L Phi R G hG hmetric hT ell hell a hz phi hphi hmin
  have hHJ := (hamilton_jacobi_tests_of_rescaled_reducedLength_limit_in_chart
    F hF p c hc L Phi R G hG hmetric hT ell hell a hz phi (hphi.of_le (by norm_num))).2 hmin
  dsimp only at hheat hHJ
  have halgebra : ((Module.finrank ℝ E : ℝ) / 2 - ell ((extChartAt I a).symm z.2, projIcc 1 T hT.le z.1)) / z.1 +
      2 * (ell ((extChartAt I a).symm z.2, projIcc 1 T hT.le z.1) / (2 * z.1)) =
      (Module.finrank ℝ E : ℝ) / (2 * z.1) := by ring
  nlinarith

theorem backward_flow_reducedLength_limit_conjugate_heat_lower_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
    IsLocalMin (fun w => f w - phi w) z →
      0 ≤ fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        (∑ k : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a k j z.2 *
            fderiv ℝ phi z (0, chartModelBasis E j) * fderiv ℝ phi z (0, chartModelBasis E k)) -
        metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) +
        (Module.finrank ℝ E : ℝ) / (2 * z.1) := by
  apply conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.base.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh


theorem perelmanDensity_upper_test_of_rescaled_reducedLength_limit_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    (Phi : ℕ → PartialDiffeomorph I I L.M F.M ∞)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (Phi n).source ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (c n)⁻¹ * (F.S.base.metric (c n * (t - 1))).inner (Phi n x)
            (mfderiv I I (Phi n) x v) (mfderiv I I (Phi n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi n w.1) (c n * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) * u z ≤ 0 := by
  let n := Module.finrank ℝ E
  let f := fun w : ℝ × E => ell ((extChartAt I a).symm w.2, projIcc 1 T hT.le w.1)
  let A := fun i j => chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2
  let B := fun i j k => chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2
  let d : E := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (A i j * B i j k) • chartModelBasis E k
  have htime : 0 < z.1 := zero_lt_one.trans hz.1.1
  have hD (P : (ℝ × E) →L[ℝ] ℝ) : P (1, d) = P (1, 0) +
      ∑ i : Fin n, ∑ j : Fin n, A i j * ∑ k : Fin n, B i j k * P (0, chartModelBasis E k) := by
    have heq : ((1 : ℝ), d) = (1, (0 : E)) + (0, d) := by ext <;> simp
    rw [heq, map_add]
    change P (1, 0) + P ((ContinuousLinearMap.inr ℝ ℝ E) d) = _
    simp only [d, map_sum, map_smul, smul_eq_mul, ContinuousLinearMap.inr_apply, Finset.mul_sum, mul_assoc]
  have hop (P : (ℝ × E) →L[ℝ] ℝ) (C : (ℝ × E) →L[ℝ] (ℝ × E) →L[ℝ] ℝ) :
      P (1, d) - (∑ i : Fin n, ∑ j : Fin n, A i j * C (0, chartModelBasis E i) (0, chartModelBasis E j)) =
        P (1, 0) - ∑ i : Fin n, ∑ j : Fin n, A i j *
          (C (0, chartModelBasis E i) (0, chartModelBasis E j) -
            ∑ k : Fin n, B i j k * P (0, chartModelBasis E k)) := by
    rw [hD]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have hquad (P : (ℝ × E) →L[ℝ] ℝ) :
      (∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E i) * P (0, chartModelBasis E j)) =
        ∑ i : Fin n, ∑ j : Fin n, A i j * P (0, chartModelBasis E j) * P (0, chartModelBasis E i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  dsimp only
  intro hmax
  have hh := perelmanDensity_upper_test_of_conjugate_heat_lower_test n f htime d
    (chartModelBasis E) A (metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2))
    (fun psi hpsi hmin => ?_) phi hphi hmax
  · rw [hop] at hh
    exact hh
  · have h := conjugate_heat_lower_test_of_rescaled_reducedLength_limit_in_chart
      F hF p c hc L Phi R G hG hmetric hT ell hell a hz psi hpsi hmin
    rw [hop, hquad]
    exact h

theorem backward_flow_limit_perelmanDensity_upper_test_in_chart
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (a : L.M) {z : ℝ × E} (hz : z ∈ Ioo 1 T ×ˢ (extChartAt I a).target)
    (phi : ℝ × E → ℝ) (hphi : ContDiffAt ℝ 2 phi z) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    IsLocalMax (fun w => u w - phi w) z →
      fderiv ℝ phi z (1, 0) -
        (∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
          chartInvGramOnE (I := I) (L.S.base.metric (1 - z.1)) a i j z.2 *
            (fderiv ℝ (fderiv ℝ phi) z (0, chartModelBasis E i) (0, chartModelBasis E j) -
              ∑ k : Fin (Module.finrank ℝ E),
                chartChristoffel (I := I) (L.S.base.metric (1 - z.1)) a i j k z.2 *
                  fderiv ℝ phi z (0, chartModelBasis E k))) +
        metricScalarAt (L.S.base.metric (1 - z.1)) ((extChartAt I a).symm z.2) * u z ≤ 0 := by
  apply perelmanDensity_upper_test_of_rescaled_reducedLength_limit_in_chart
    F hF p (fun n => tau (subseq n)) (fun n => htau (subseq n)) L Phi.partialDiffeomorph
    R G _ hmetric hT ell hell a hz phi hphi
  intro K hK
  filter_upwards [hG K hK] with n hn
  obtain ⟨U, hU, hKU, hsource, hinner⟩ := hn
  refine ⟨U, hU, hKU, hsource, ?_⟩
  intro t x hx v w
  let e : PartialDiffeomorph I I L.M F.M ∞ := Phi.partialDiffeomorph n
  have hh := hinner t x hx v w
  rw [backwardFlowSequence_metric] at hh
  change (G n t).inner x v w =
    (scaleMetric (tau (subseq n))⁻¹ (inv_pos.mpr (htau (subseq n)))
      (F.S.base.metric (tau (subseq n) * (t - 1)))).inner (e x)
        (mfderiv I I e x v) (mfderiv I I e x w) at hh
  rw [scaleMetric_inner] at hh
  exact hh


end BackwardFlow
end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatTest.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatDistribution.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions

open Filter Set _root_.MeasureTheory
open DifferentialGeometry.CheegerGromovCompactness CanonicalNeighborhood
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped _root_.Manifold ContDiff _root_.Topology NNReal Matrix.Norms.Elementwise

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem backward_flow_limit_perelmanDensity_distribution_le_in_chart
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (a : L.M) (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 1 T ×ˢ (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (I := I) (L.S.base.metric (1 - w.1)) a i j w.2
    let beta := fun w : ℝ × E => fun k : Fin (Module.finrank ℝ E) =>
      ∑ i, ∑ j, A w i j * chartChristoffel (I := I) (L.S.base.metric (1 - w.1)) a i j k w.2;
    -(∑ i, ∑ j, ∫ w, u w * fderiv ℝ (fderiv ℝ (fun z => A z i j * φ z))
        w (0, chartModelBasis E j) (0, chartModelBasis E i) ∂μ) -
      (∫ w, u w * fderiv ℝ φ w (1, 0) ∂μ) -
      (∑ k, ∫ w, u w * fderiv ℝ (fun z => beta z k * φ z) w (0, chartModelBasis E k) ∂μ) +
      (∫ w, (metricScalarAt (L.S.base.metric (1 - w.1)) ((extChartAt I a).symm w.2) * u w) * φ w ∂μ) ≤ 0 := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace H L.M
  have hu := (locallyLipschitzOn_perelmanDensity_in_chart_of_spacetime_bounds
    (L.S.base.metric 0) L.basepoint hT.le ell hLip a (Module.finrank ℝ E)).mono
    (fun z (hz : z ∈ Ioo 1 T ×ˢ interior (extChartAt I a).target) =>
      ⟨zero_lt_one.trans hz.1.1, interior_subset hz.2⟩)
  have htests := fun z (hz : z ∈ Ioo 1 T ×ˢ interior (extChartAt I a).target) =>
    backward_flow_limit_perelmanDensity_upper_test_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a
      ⟨hz.1, interior_subset hz.2⟩
  have hs : tsupport φ ⊆ Ioo 1 T ×ˢ interior (extChartAt I a).target := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hφs
  exact conjugate_heat_distribution_le_in_chart_of_upper_tests L.S L.isSolution 1 isOpen_Ioo
    (fun t ht => sub_neg.mpr ht.1) a hu htests μ hφ hφc hs hφ0

theorem backward_flow_limit_perelmanDensity_weak_le_in_chart
    [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (a : L.M) (μ : Measure (ℝ × E)) [μ.IsAddHaarMeasure]
    {φ : ℝ × E → ℝ} (hφ : LocallyLipschitzOn (Ioo 1 T ×ˢ (extChartAt I a).target) φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo 1 T ×ˢ (extChartAt I a).target) (hφ0 : ∀ x, 0 ≤ φ x) :
    let u := fun w : ℝ × E => perelmanDensity (Module.finrank ℝ E) w.1
      (fun x => ell (x, projIcc 1 T hT.le w.1)) ((extChartAt I a).symm w.2)
    let ρ := fun w : ℝ × E => chartDensityOnE (L.S.base.metric (1 - w.1)) a w.2
    let A := fun w : ℝ × E => fun i j : Fin (Module.finrank ℝ E) =>
      chartInvGramOnE (L.S.base.metric (1 - w.1)) a i j w.2;
    (∑ i, ∑ j, ∫ w, (A w i j * ρ w) * lineDeriv ℝ u w (0, chartModelBasis E j) *
      fderiv ℝ φ w (0, chartModelBasis E i) ∂μ) ≤
        ∫ w, ρ w * u w * fderiv ℝ φ w (1, 0) ∂μ := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace H L.M
  have hu := (locallyLipschitzOn_perelmanDensity_in_chart_of_spacetime_bounds
    (L.S.base.metric 0) L.basepoint hT.le ell hLip a (Module.finrank ℝ E)).mono
    (fun z (hz : z ∈ Ioo 1 T ×ˢ interior (extChartAt I a).target) =>
      ⟨zero_lt_one.trans hz.1.1, interior_subset hz.2⟩)
  have htests := fun z (hz : z ∈ Ioo 1 T ×ˢ interior (extChartAt I a).target) =>
    backward_flow_limit_perelmanDensity_upper_test_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell a
      ⟨hz.1, interior_subset hz.2⟩
  have hs : tsupport φ ⊆ Ioo 1 T ×ˢ interior (extChartAt I a).target := by
    simpa only [(isOpen_extChartAt_target (I := I) a).interior_eq] using hφs
  exact conjugate_heat_weak_le_in_chart_of_upper_tests L.S L.isSolution 1 isOpen_Ioo
    (fun t ht => sub_neg.mpr ht.1) a hu htests μ (hφ.mono (prod_mono Subset.rfl interior_subset)) hφc hs hφ0

theorem backward_flow_limit_perelmanDensity_tensor_weak_le
    (F : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    {kappa : ℝ} (hF : IsAncientKappaSolution kappa F) (p : F.M)
    (tau : ℕ → ℝ) (htau : ∀ n, 0 < tau n) (q : ℕ → F.M)
    (L : PointedFlowData.{u, uE, uH} (I := I) ancientTimeInterval)
    [PreconnectedSpace L.M]
    {subseq : ℕ → ℕ}
    (Phi : PointedCGHMaps (backwardFlowSequence F tau htau q) (L.atTime 0) subseq)
    (R : SmoothRiemannianMetric I L.M) (G : ℕ → ℝ → SmoothRiemannianMetric I L.M)
    (hG : ∀ K : Set L.M, IsCompact K → ∀ᶠ n in atTop,
      ∃ U : Set L.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ Phi.source n ∧
        ∀ t : ℝ, ∀ x ∈ U, ∀ v w : TangentSpace I x,
          (G n t).inner x v w = (((backwardFlowSequence F tau htau q).term (subseq n)).S.base.metric t).inner
            (Phi.map n x) (mfderiv I I (Phi.map n) x v) (mfderiv I I (Phi.map n) x w))
    (hmetric : ∀ a b : ℝ, Icc a b ⊆ Iic 0 → ∀ K : Set L.M, IsCompact K →
      ∀ r : ℕ, ∀ epsilon : ℝ, 0 < epsilon → ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc a b,
        metricDerivNormSupOn K r (G n t) (L.S.base.metric t) R < epsilon)
    {T : ℝ} (hT : 1 < T) (ell : C(L.M × Icc (1 : ℝ) T, ℝ))
    (hell : ∀ Q : Set (L.M × Icc (1 : ℝ) T), IsCompact Q → TendstoUniformlyOn
      (fun n w => redLength F.S 0 p (Phi.map n w.1) (tau (subseq n) * w.2)) ell atTop Q)
    (hLip : ∀ B : ℝ, 0 ≤ B → ∃ K : ℝ≥0,
      ∀ x ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ y ∈ riemannianClosedBallOf (L.S.base.metric 0) L.basepoint B,
      ∀ s t : Icc (1 : ℝ) T, |ell (x, s) - ell (y, t)| ≤
        (K : ℝ) * ((riemannianEDistOf (L.S.base.metric 0) x y).toReal + |(s : ℝ) - t|))
    (χ : C(L.M, ℝ)) (hχc : HasCompactSupport (χ : L.M → ℝ)) (hχ0 : ∀ x, 0 ≤ χ x)
    {C : ℝ≥0} (hχ : ∀ x y, edist (χ x) (χ y) ≤ C * riemannianEDistOf (L.S.base.metric 0) x y)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ Ioo 1 T) (hψ0 : ∀ t, 0 ≤ ψ t) :
    let u := fun t => perelmanDensity (Module.finrank ℝ E) t
      (fun x => ell (x, projIcc 1 T hT.le t))
    let g := fun t => L.S.base.metric (1 - t)
    Integrable (fun t => ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂riemannianVolumeMeasure (I := I) (M := L.M) (g t)) volume ∧
    Integrable (fun t => deriv ψ t * ∫ x, u t x * χ x
      ∂riemannianVolumeMeasure (I := I) (M := L.M) (g t)) volume ∧
    (∫ t, ψ t * ∫ x, (g t).inner x (gradFun (g t) (u t) x) (gradFun (g t) χ x)
      ∂riemannianVolumeMeasure (I := I) (M := L.M) (g t)) ≤
      ∫ t, deriv ψ t * ∫ x, u t x * χ x
        ∂riemannianVolumeMeasure (I := I) (M := L.M) (g t) := by
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace L.M := ChartedSpace.locallyCompactSpace H L.M
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let u : ℝ → C(L.M, ℝ) := fun t =>
    ⟨perelmanDensity (Module.finrank ℝ E) t (fun x => ell (x, projIcc 1 T hT.le t)),
      continuous_const.mul (Real.continuous_exp.comp
        (ell.continuous.comp (continuous_id.prodMk continuous_const)).neg)⟩
  apply Analysis.Parabolic.integral_tensor_test_le_of_chart_weak_le isOpen_Ioo
    (fun t => L.S.base.metric (1 - t)) u
    (fun α => (locallyLipschitzOn_perelmanDensity_in_chart_of_spacetime_bounds
      (L.S.base.metric 0) L.basepoint hT.le ell hLip α (Module.finrank ℝ E)).mono
      (fun _ hw => ⟨zero_lt_one.trans hw.1.1, hw.2⟩))
    (fun α i j => ?_)
    (fun α φ hφ hφc hφs hφ0 => backward_flow_limit_perelmanDensity_weak_le_in_chart
      F hF p tau htau q L Phi R G hG hmetric hT ell hell hLip α
      (volume.prod (modelHaar (E := E))) hφ hφc hφs hφ0)
    (L.S.base.metric 0) χ hχc hχ0 hχ hψ hψc hψs hψ0
  have hmap : ContinuousOn (fun z : ℝ × L.M => (1 - z.1, z.2))
      (Ioo 1 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
  have hmaps : MapsTo (fun z : ℝ × L.M => (1 - z.1, z.2))
      (Ioo 1 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)
      (ancientTimeInterval.carrier ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    fun z hz => ⟨show 1 - z.1 ≤ 0 from sub_nonpos.mpr hz.1.1.le, hz.2⟩
  have hc : ContinuousOn
      ((fun z : ℝ × L.M => chartGramMatrix (L.S.base.metric z.1) α z.2 i j) ∘
        (fun z : ℝ × L.M => (1 - z.1, z.2)))
      (Ioo 1 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    (L.isSolution.smoothMetric.chartGramMatrix_continuousOn_carrier α i j).comp hmap hmaps
  exact hc


end DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/KappaSolutions/BackwardFlowHeatDistribution.lean ======
