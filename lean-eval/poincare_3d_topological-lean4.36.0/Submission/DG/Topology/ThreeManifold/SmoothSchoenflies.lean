-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Morse/Embedding.lean, DifferentialGeometry/Tensor/QuadraticForm/Scaling.lean, DifferentialGeometry/Topology/Morse/ScalarComposition.lean, DifferentialGeometry/Topology/SphereSeparation/OneSaddle.lean, DifferentialGeometry/Topology/ThreeManifold/SmoothSchoenflies.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Topology.Embedding.IntervalExtension
import Submission.DG.Topology.Morse.CriticalFinite
import Submission.DG.Topology.Morse.ExcellentFamily
import Submission.DG.Topology.Order.FiniteSeparation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Submission.DG.Analysis.Schauder.Holder.SecondOrderComposition
import Submission.DG.Topology.Morse.Defs
import Submission.DG.Topology.SphereSeparation.OneSaddleBand
import Submission.DG.Topology.SphereSeparation.OneSaddleCutoffStraightening
import Submission.DG.Topology.SphereSeparation.TwoCriticalPoints
import Submission.DG.Topology.Morse.ConstantGerm
import Submission.DG.Topology.Morse.Naturality
import Submission.DG.Topology.SphereSeparation.CylinderCapSaddles
import Submission.DG.Topology.SphereSeparation.CylinderCapBall

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Morse/Embedding.lean ======
section


open Set Filter
open scoped Topology Manifold ContDiff

namespace Manifold.IsSmoothEmbedding

open DifferentialGeometry.Morse DifferentialGeometry.Topology.Morse

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ M]
  [CompactSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
private theorem eventually_exists_ambient_isotopy_finitePerturbation
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (ℓ : V →L[ℝ] ℝ) {v : V} (hv : ℓ v = 1)
    {n : ℕ} {φ : Fin n → M → ℝ}
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i)) :
    ∀ᶠ p in 𝓝 (0 : Fin n → ℝ), ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × V => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      (fun x => ℓ (Φ 1 (e x))) = finitePerturbation (ℓ ∘ e) φ p := by
  let f : M → ℝ := ℓ ∘ e
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := ℓ.contDiff.contMDiff.comp he.contMDiff
  let F : (Fin n → ℝ) × M → V := fun q =>
    e q.2 + (finitePerturbation f φ q.1 q.2 - f q.2) • v
  have hF : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, V) ∞ F :=
    (he.contMDiff.comp contMDiff_snd).add
      (((contMDiff_joint_finitePerturbation hf hφ).sub
        (hf.comp contMDiff_snd)).smul contMDiff_const)
  have hFzero : (fun x => F (0, x)) = e := by
    ext x
    simp [F, finitePerturbation]
  have hevent := Manifold.eventually_exists_contDiff_ambient_isotopy hF
    (hFzero.symm ▸ he)
  filter_upwards [hevent] with p hp
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦone, _⟩ := hp
  refine ⟨Φ, hΦ, hΦi, hΦzero, funext fun x => ?_⟩
  have hmap : Φ 1 (e x) = F (p, x) := by
    simpa only [congrFun hFzero x] using hΦone x
  rw [hmap]
  simp only [F, map_add, map_smul, hv, smul_eq_mul, mul_one]
  change f x + (finitePerturbation f φ p x - f x) = finitePerturbation f φ p x
  abel

private theorem exists_contDiff_ambient_isotopy_morse_height_of_apply_eq_one
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (ℓ : V →L[ℝ] ℝ) {v : V} (hv : ℓ v = 1) :
    ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × V => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      ∀ x, IsCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x →
        IsNondegenerateCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x := by
  let : T2Space M := he.isEmbedding.t2Space
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (ℓ ∘ e) :=
    ℓ.contDiff.contMDiff.comp he.contMDiff
  obtain ⟨n, φ, hφ, _, hsmall⟩ :=
    exists_arbitrarily_small_relative_nondegenerate_manifold_finitePerturbation
      hf isCompact_univ isOpen_univ (subset_refl univ)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have hevent := eventually_exists_ambient_isotopy_finitePerturbation he ℓ hv
    (fun i => (hφ i).1)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hevent
  obtain ⟨p, hp, hreg⟩ := hsmall ε hε
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦone⟩ :=
    hball (show p ∈ Metric.ball 0 ε by simpa using hp)
  refine ⟨Φ, hΦ, hΦi, hΦzero, ?_⟩
  rw [hΦone]
  intro x hx
  exact isNondegenerateCriticalPointAt_of_bijective_hessian
    (contMDiff_finitePerturbation hf (fun i => (hφ i).1) p)
    BoundarylessManifold.isInteriorPoint hx (hreg x (mem_univ x) hx)

private theorem exists_contDiff_ambient_isotopy_excellent_height_of_morse
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (ℓ : V →L[ℝ] ℝ) {v : V} (hv : ℓ v = 1)
    (hnd : ∀ x, IsCriticalPointAt I (ℓ ∘ e) x →
      IsNondegenerateCriticalPointAt I (ℓ ∘ e) x) :
    ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × V => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      (∀ x, IsCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x →
        IsNondegenerateCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x) ∧
      InjOn (fun y => ℓ (Φ 1 (e y)))
        {x | IsCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x} := by
  let : T2Space M := he.isEmbedding.t2Space
  let f : M → ℝ := ℓ ∘ e
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := ℓ.contDiff.contMDiff.comp he.contMDiff
  have hC : {x | IsCriticalPointAt I f x}.Finite :=
    finite_criticalPoints_of_isCompact hf isCompact_univ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ => mem_univ _) hnd
  obtain ⟨n, c, φ, ε, _, hcC, hφ, hgerm, hε, hcrit⟩ :=
    exists_critical_value_perturbation_family hf hC isOpen_univ (subset_univ _)
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
  have hevent := eventually_exists_ambient_isotopy_finitePerturbation he ℓ hv
    (fun i => (hφ i).1)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hevent
  obtain ⟨p, hp, hinj⟩ := DifferentialGeometry.Topology.exists_small_injective_add
    (fun i => f (c i)) (lt_min hε hδ)
  have hpε : ‖p‖ < ε := hp.trans_le (min_le_left _ _)
  have hpδ : ‖p‖ < δ := hp.trans_le (min_le_right _ _)
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦone⟩ :=
    hball (show p ∈ Metric.ball 0 δ by simpa using hpδ)
  refine ⟨Φ, hΦ, hΦi, hΦzero, ?_, ?_⟩
  · rw [hΦone]
    intro x hx
    have hxC := (Set.ext_iff.mp (hcrit p hpε) x).mp hx
    obtain ⟨i, rfl⟩ := hcC.symm ▸ hxC
    exact (isNondegenerateCriticalPointAt_iff_of_eventuallyEq_add_const
      (hf.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint
      (hgerm i p)).mpr (hnd (c i) ((Set.ext_iff.mp (hcrit p hpε) (c i)).mp hx))
  · rw [hΦone]
    intro x hx y hy hxy
    have hxC := (Set.ext_iff.mp (hcrit p hpε) x).mp hx
    have hyC := (Set.ext_iff.mp (hcrit p hpε) y).mp hy
    obtain ⟨i, rfl⟩ := hcC.symm ▸ hxC
    obtain ⟨j, rfl⟩ := hcC.symm ▸ hyC
    apply congrArg c
    apply hinj
    exact (hgerm i p).eq_of_nhds.symm.trans (hxy.trans (hgerm j p).eq_of_nhds)

theorem exists_contDiff_ambient_isotopy_excellent_height
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ Φ : ℝ → (V ≃ₘ[ℝ] V),
      ContDiff ℝ ∞ (fun q : ℝ × V => Φ q.1 q.2) ∧
      ContDiff ℝ ∞ (fun q : ℝ × V => (Φ q.1).symm q.2) ∧
      Φ 0 = Diffeomorph.refl 𝓘(ℝ, V) V ∞ ∧
      (∀ x, IsCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x →
        IsNondegenerateCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x) ∧
      InjOn (fun y => ℓ (Φ 1 (e y)))
        {x | IsCriticalPointAt I (fun y => ℓ (Φ 1 (e y))) x} := by
  have hnonzero : ∃ w, ℓ w ≠ 0 := by
    by_contra h
    push Not at h
    exact hℓ (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ := hnonzero
  have hv : ℓ ((ℓ w)⁻¹ • w) = 1 := by simp [hw]
  obtain ⟨Φ, hΦ, hΦi, hΦzero, hΦnd⟩ :=
    exists_contDiff_ambient_isotopy_morse_height_of_apply_eq_one he ℓ hv
  obtain ⟨Ψ, hΨ, hΨi, hΨzero, hΨnd, hΨinj⟩ :=
    exists_contDiff_ambient_isotopy_excellent_height_of_morse
      (he.diffeomorph_comp (Φ 1)) ℓ hv hΦnd
  refine ⟨fun t => (Φ t).trans (Ψ t), ?_, ?_, ?_, hΨnd, hΨinj⟩
  · exact hΨ.comp (contDiff_fst.prodMk hΦ)
  · exact hΦi.comp (contDiff_fst.prodMk hΨi)
  · change (Φ 0).trans (Ψ 0) = _
    rw [hΦzero, hΨzero]
    rfl

theorem exists_diffeomorph_excellent_height
    {e : M → V} (he : IsSmoothEmbedding I 𝓘(ℝ, V) ∞ e)
    (ℓ : V →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) :
    ∃ Φ : V ≃ₘ[ℝ] V,
      (∀ x, IsCriticalPointAt I (fun y => ℓ (Φ (e y))) x →
        IsNondegenerateCriticalPointAt I (fun y => ℓ (Φ (e y))) x) ∧
      InjOn (fun y => ℓ (Φ (e y)))
        {x | IsCriticalPointAt I (fun y => ℓ (Φ (e y))) x} := by
  obtain ⟨Φ, _, _, _, hnd, hinj⟩ := he.exists_contDiff_ambient_isotopy_excellent_height ℓ hℓ
  exact ⟨Φ 1, hnd, hinj⟩

end Manifold.IsSmoothEmbedding
end
-- ====== end DifferentialGeometry/Topology/Morse/Embedding.lean ======

-- ====== begin DifferentialGeometry/Tensor/QuadraticForm/Scaling.lean ======
section


namespace QuadraticForm

theorem equivalent_sq_smul {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]
    (Q : QuadraticForm R E) {c : R} (hc : IsUnit c) :
    QuadraticMap.Equivalent (c ^ 2 • Q) Q := by
  refine ⟨{ LinearEquiv.smulOfUnit hc.unit with map_app' := ?_ }⟩
  intro x
  change Q ((hc.unit : R) • x) = c ^ 2 * Q x
  rw [hc.unit_spec, Q.map_smul]
  simp only [smul_eq_mul, pow_two]

theorem equivalent_smul_of_pos {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (Q : QuadraticForm ℝ E) {c : ℝ} (hc : 0 < c) :
    QuadraticMap.Equivalent (c • Q) Q := by
  simpa only [Real.sq_sqrt hc.le] using
    Q.equivalent_sq_smul (isUnit_iff_ne_zero.2 (ne_of_gt (Real.sqrt_pos.2 hc)))

end QuadraticForm
end
-- ====== end DifferentialGeometry/Tensor/QuadraticForm/Scaling.lean ======

-- ====== begin DifferentialGeometry/Topology/Morse/ScalarComposition.lean ======
section


open scoped Manifold

namespace DifferentialGeometry.Topology.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open DifferentialGeometry.Analysis.Schauder in
theorem chartHessianAt_scalar_comp_of_fderiv_eq_zero
    {f : E → ℝ} {φ : ℝ → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x))
    (hcrit : fderiv ℝ f x = 0) :
    chartHessianAt (φ ∘ f) x = deriv φ (f x) • chartHessianAt f x := by
  have h := hessianCurryEquiv_iteratedFDeriv_two_comp hφ hf
  simp only [hessianCurryEquiv_iteratedFDeriv_two_eq_fderiv] at h
  ext v
  change fderiv ℝ (fderiv ℝ (φ ∘ f)) x v v =
    deriv φ (f x) * fderiv ℝ (fderiv ℝ f) x v v
  rw [h]
  simp [c2PullbackHessian, hcrit, fderiv_eq_smul_deriv, mul_comm]

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem isCriticalPointAt_scalar_comp_iff
    {f : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x)
    (hφ : DifferentiableAt ℝ φ (f x)) (hd : deriv φ (f x) ≠ 0) :
    IsCriticalPointAt I (φ ∘ f) x ↔ IsCriticalPointAt I f x := by
  unfold IsCriticalPointAt
  rw [mfderiv_comp x hφ.mdifferentiableAt hf]
  constructor
  · intro h
    have hinj : Function.Injective (fderiv ℝ φ (f x)) := by
      intro s t hst
      simpa only [fderiv_eq_deriv_mul, mul_right_inj' hd] using hst
    ext v
    apply hinj
    have hv := congrArg (fun L : E →L[ℝ] ℝ => L v) h
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (f x) (mfderiv I 𝓘(ℝ, ℝ) f x v) = 0 at hv
    rw [mfderiv_eq_fderiv] at hv
    exact hv.trans (map_zero (fderiv ℝ φ (f x))).symm
  · intro h
    ext v
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (f x) (mfderiv I 𝓘(ℝ, ℝ) f x v) = 0
    rw [h, zero_apply, map_zero]

variable [I.Boundaryless]

theorem chartHessianAt_scalar_comp
    {f : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x))
    (hcrit : IsCriticalPointAt I f x) :
    chartHessianAt (fun z => φ (f ((extChartAt I x).symm z))) (extChartAt I x x) =
      deriv φ (f x) • chartHessianAt (fun z => f ((extChartAt I x).symm z))
        (extChartAt I x x) := by
  classical
  have hchart : ContDiffAt ℝ 2 (fun z => f ((extChartAt I x).symm z))
      (extChartAt I x x) := by
    simpa only [Function.comp_def, I.range_eq_univ, contDiffWithinAt_univ,
      extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp, id_eq]
      using (contMDiffAt_iff.mp hf).2
  have hc : fderiv ℝ (fun z => f ((extChartAt I x).symm z))
      (extChartAt I x x) = 0 := by
    have hmd : MDifferentiableAt I 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by norm_num)
    change (if MDifferentiableAt I 𝓘(ℝ, ℝ) f x then
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ, ℝ) x f) (Set.range I)
        (extChartAt I x x) else (0 : E →L[ℝ] ℝ)) = 0 at hcrit
    rw [ite_eq_left hmd] at hcrit
    simp only [I.range_eq_univ, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at hcrit
    exact hcrit
  simpa only [Function.comp_def, extChartAt_to_inv] using
    chartHessianAt_scalar_comp_of_fderiv_eq_zero hchart
      (by simpa only [extChartAt_to_inv] using hφ) hc

theorem isNondegenerateCriticalPointAt_scalar_comp_iff
    {f : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x))
    (hd : deriv φ (f x) ≠ 0) :
    IsNondegenerateCriticalPointAt I (φ ∘ f) x ↔
      IsNondegenerateCriticalPointAt I f x := by
  have hc := isCriticalPointAt_scalar_comp_iff (hf.mdifferentiableAt (by norm_num))
    (hφ.differentiableAt (by norm_num)) hd
  by_cases hcrit : IsCriticalPointAt I f x
  · simp only [IsNondegenerateCriticalPointAt, hc, hcrit, true_and, Function.comp_apply]
    rw [chartHessianAt_scalar_comp hf hφ hcrit, map_smul]
    simp only [LinearMap.SeparatingLeft, LinearMap.smul_apply, smul_eq_mul,
      mul_eq_zero, hd, false_or]
  · simp only [IsNondegenerateCriticalPointAt, hc, hcrit, false_and]

theorem sigNeg_chartHessianAt_scalar_comp
    {f : M → ℝ} {φ : ℝ → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) (hφ : ContDiffAt ℝ 2 φ (f x))
    (hcrit : IsCriticalPointAt I f x) (hd : 0 < deriv φ (f x)) :
    _root_.sigNeg (chartHessianAt (fun z => φ (f ((extChartAt I x).symm z)))
      (extChartAt I x x)) =
      _root_.sigNeg (chartHessianAt (fun z => f ((extChartAt I x).symm z))
        (extChartAt I x x)) := by
  rw [chartHessianAt_scalar_comp hf hφ hcrit]
  exact (QuadraticForm.equivalent_smul_of_pos _ hd).sigNeg_eq

end DifferentialGeometry.Topology.Morse
end
-- ====== end DifferentialGeometry/Topology/Morse/ScalarComposition.lean ======

-- ====== begin DifferentialGeometry/Topology/SphereSeparation/OneSaddle.lean ======
section


open Set Filter Metric Manifold
open scoped ContDiff Manifold Topology
open DifferentialGeometry.Topology.Morse
namespace DifferentialGeometry.Topology.SphereSeparation

private theorem regular_height_data_of_saddle_removal
    {f g : SphereTwo → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) f x → IsNondegenerateCriticalPointAt (𝓡 2) f x)
    (hinj : InjOn f {x | IsCriticalPointAt (𝓡 2) f x})
    {p : SphereTwo}
    (hunique : ∀ x, IsCriticalPointAt (𝓡 2) f x → sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) x).symm y)) (extChartAt (𝓡 2) x x)) = 1 → x = p)
    (ψ : ℝ ≃ₘ[ℝ] ℝ) (hψd : ∀ t, 0 < deriv ψ t)
    (hremoved : ∀ x, IsCriticalPointAt (𝓡 2) g x → x ≠ p ∧ g =ᶠ[𝓝 x] ψ ∘ f) :
    (∀ x, IsCriticalPointAt (𝓡 2) g x → IsNondegenerateCriticalPointAt (𝓡 2) g x) ∧
      InjOn g {x | IsCriticalPointAt (𝓡 2) g x} ∧
      (∀ x, IsCriticalPointAt (𝓡 2) g x → sigNeg (chartHessianAt
        (fun y => g ((extChartAt (𝓡 2) x).symm y)) (extChartAt (𝓡 2) x x)) ≠ 1) := by
  have hφf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (ψ ∘ f) := ψ.contMDiff.comp hf
  have hcrit {x : SphereTwo} (hx : IsCriticalPointAt (𝓡 2) g x) : IsCriticalPointAt (𝓡 2) f x :=
    (isCriticalPointAt_scalar_comp_iff (hf.mdifferentiableAt (by simp))
      (ψ.contDiff.differentiable (by simp) _) (hψd _).ne').mp
        ((isCriticalPointAt_congr_of_eventuallyEq (hremoved x hx).2).mp hx)
  have hess {x : SphereTwo} (hx : IsCriticalPointAt (𝓡 2) g x) :
      sigNeg (chartHessianAt (fun y => g ((extChartAt (𝓡 2) x).symm y)) (extChartAt (𝓡 2) x x)) =
        sigNeg (chartHessianAt (fun y => f ((extChartAt (𝓡 2) x).symm y)) (extChartAt (𝓡 2) x x)) := by
    have hh := DifferentialGeometry.Morse.chartHessianAt_eq_of_eventuallyEq_add_const
      (I := 𝓡 2) (f := ψ ∘ f) (g := g) BoundarylessManifold.isInteriorPoint (b := 0)
      (by simpa only [add_zero] using (hremoved x hx).2)
    rw [hh]
    exact sigNeg_chartHessianAt_scalar_comp (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt
      (ψ.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (hcrit hx) (hψd _)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hndφ := (isNondegenerateCriticalPointAt_scalar_comp_iff
      (hf.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contMDiffAt (ψ.contDiff.of_le (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).contDiffAt (hψd _).ne').mpr (hnd x (hcrit hx))
    exact (DifferentialGeometry.Morse.isNondegenerateCriticalPointAt_iff_of_eventuallyEq_add_const
      (hφf.mdifferentiableAt (by simp)) BoundarylessManifold.isInteriorPoint (b := 0)
      (by simpa only [add_zero] using (hremoved x hx).2)).mpr hndφ
  · intro x hx y hy hxy
    apply hinj (hcrit hx) (hcrit hy)
    apply ψ.injective
    exact (hremoved x hx).2.eq_of_nhds.symm.trans (hxy.trans (hremoved y hy).2.eq_of_nhds)
  · intro x hx hi
    exact (hremoved x hx).1 (hunique x (hcrit hx) ((hess hx).symm.trans hi))

private theorem exists_diffeomorph_image_sphere_of_one_saddle_graph
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1)
    (hconn : ∀ a : ℝ, IsPreconnected {x | e x 2 < a})
    (B : (ℝ × ℝ) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin 2))
    {β : (ℝ × ℝ) → SphereTwo} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hzero : (0, 0) ∈ U)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ β U)
    {c s : ℝ} (hs : 0 < s)
    (hgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (e (β z)) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2))
    (hβcrit : IsCriticalPointAt (𝓡 2) (fun x => e x 2) (β (0, 0)))
    (hβindex : sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) (β (0, 0))).symm y) 2)
      (extChartAt (𝓡 2) (β (0, 0)) (β (0, 0)))) = 1) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range e := by
  obtain ⟨p, hpmax, hpnd, hpnotmax, σ, hσ, h, hh, hh1, δ, hδ,
    η, hη, Φ, hΦ, hΦi, hΦ0, hγ, hslices, hcoverage,
    r, hr, hab, A, hA, hcap, G, hG, hGi, hCcap, hcontact,
    t₀, hτt₀, ht₀δ, ht₀b, d, ht₀d, hdδ, εcut, hεcut, hεcutt, hεcuth,
    θ, hθ, hθ01, hθ0, hθ1, hθzero, κ, hκin, hκout, hθformula, ν, hν, hνsub,
    H, hH, hHi, hH₀, hHdisk, D, hD, hDlo, hDhi, hregion, hinter,
    T, hT, hTheight, hTbase, hTarc, hwhole, V, hV, hKV, hVreg, hTmodel,
    hrawU, Z, hZ, hZT, hZeq, ρclear, hρclear, hρZ, hρfilledZ,
    ρ, hρ, hrectangle, hmodelRect, hclear, O, hO, g, hg, hgt,
    Wgraph, hWgraph, hWZ, hWO, hactive, hgrapheq,
    Ncollar, hNcollar, hboundaryCollar, hcollarProd, hlowerClearance, hwedge,
    Vside, hVside, hcurveVside, hVsideRect, hside, v₀, hv₀, hv₀t, hwide⟩ :=
    exists_height_preserving_diffeomorph_saddle_cutoff_graph_and_cap_of_one_saddle
      he hnd hinj hone hconn B hU hzero hβ hs hgraph hβcrit hβindex
  have ht₀pos : 0 < t₀ := (half_pos hδ).trans hτt₀
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, δexp, hδexp, hfamily⟩ :=
    hwide (3 * t₀ / 4) (by constructor <;> linarith)
  obtain ⟨_, _, _, Q, ψ, α, hα, hψd, hψhi, hQheight, hQlow, hQhi,
    hQcylinder, hQcap, hQwhole, hQcapall, hQinj, hQinjS, hQinjWhole, htrace, hfull, _⟩ :=
    hfamily (δexp / 2) ⟨half_pos hδexp, half_lt_self hδexp⟩
  obtain ⟨OQ, hOQ, gQ, hgQ, WQ, hWQ, hKWQ, hWQO, hWQeq, hbottom,
    k, hk, hkd, hbound, Acut, hAcutfst, hAcutgraph, hAcutfixed, hremoved⟩ := hfull
  let L := EuclideanSpace.equivProdLast (𝕜 := ℝ) 2
  let Ω : EuclideanThree ≃ₘ[ℝ] EuclideanThree :=
    (((L.toDiffeomorph.trans T).trans Q).trans Acut).trans L.symm.toDiffeomorph
  have hΩheight (x : SphereTwo) : Ω (e x) 2 = (Acut (Q (T (L (e x))))).2 := by
    rfl
  have hcritgerm : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => Ω (e y) 2) x →
      x ≠ β (0, 0) ∧ (fun y => Ω (e y) 2) =ᶠ[𝓝 x] ψ ∘ (fun y => e y 2) := by
    simpa only [hΩheight, L, Function.comp_def] using hremoved
  have hunique : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x → sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) x).symm y) 2) (extChartAt (𝓡 2) x x)) = 1 → x = β (0, 0) := by
    obtain ⟨p₀, hp₀⟩ := ncard_eq_one.mp hone
    intro x hx hi
    have hxp : x = p₀ := hp₀.subset ⟨hx, hi⟩
    have hβp : β (0, 0) = p₀ := hp₀.subset ⟨hβcrit, hβindex⟩
    exact hxp.trans hβp.symm
  have heh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x => e x 2) :=
    (EuclideanSpace.proj 2).contMDiff.comp he.contMDiff
  obtain ⟨hnd', hinj', hno⟩ := regular_height_data_of_saddle_removal
    heh hnd hinj hunique ψ hψd hcritgerm
  obtain ⟨F, hF⟩ := exists_diffeomorph_image_sphere_of_no_saddles (he.diffeomorph_comp Ω) hnd' hinj' hno
  refine ⟨F.trans Ω.symm, ?_⟩
  change (Ω.symm ∘ F) '' sphere 0 1 = range e
  rw [image_comp, hF, ← range_comp]
  have heq : (Ω.symm ∘ Ω ∘ e) = e := by funext x; exact Ω.symm_apply_apply (e x)
  exact congrArg range heq

theorem exists_diffeomorph_image_sphere_of_one_saddle
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun x => e x 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun x => e x 2) x)
    (hinj : InjOn (fun x => e x 2) {x | IsCriticalPointAt (𝓡 2) (fun x => e x 2) x})
    (hone : {p | IsCriticalPointAt (𝓡 2) (fun x => e x 2) p ∧ sigNeg (chartHessianAt
      (fun y => e ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}.ncard = 1) :
    ∃ F : EuclideanThree ≃ₘ[ℝ] EuclideanThree, F '' sphere 0 1 = range e := by
  obtain ⟨D, p, c, s, hs, hcritD, hndD, hinjD, hconnD, hregular, hp, hindex, hcount,
    h, hh, B, β, hβzero, _, _, _, _, _, _, hβopen, _⟩ :=
    exists_diffeomorph_saddle_band_of_one_saddle he hnd hinj hone
  obtain ⟨A, hAheight, _, U, hU, hrect, hβ, _, hgraphD,
    T, _, _, _, hTheight, _, hstraight, _⟩ := hβopen
  let N : EuclideanThree ≃ₘ[ℝ] EuclideanThree := D.trans (T 1)
  have hNheight (x : SphereTwo) : N (e x) 2 = D (e x) 2 := hTheight 1 (D (e x))
  have hNnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => N (e y) 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => N (e y) 2) x := by
    simpa only [hNheight] using hndD
  have hNinj : InjOn (fun x => N (e x) 2) {x | IsCriticalPointAt (𝓡 2) (fun y => N (e y) 2) x} := by
    simpa only [hNheight] using hinjD
  have hNcount : {x | IsCriticalPointAt (𝓡 2) (fun y => N (e y) 2) x ∧ sigNeg (chartHessianAt
      (fun y => N (e ((extChartAt (𝓡 2) x).symm y)) 2) (extChartAt (𝓡 2) x x)) = 1}.ncard = 1 := by
    simpa only [hNheight] using hcount
  have hNconn : ∀ a : ℝ, IsPreconnected {x | N (e x) 2 < a} := by
    simpa only [hNheight] using hconnD
  have hNgraph : ∀ z ∈ U, EuclideanSpace.equivProdLast 2 (N (e (β z))) =
      (B z, c + (1 - z.1 ^ 2) * (z.2 ^ 2 + 2 * s) / 2) := by
    intro z hz
    change (EuclideanSpace.equivProdLast 2) (T 1 (D (e (β z)))) = _
    rw [hstraight z hz, ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨F, hF⟩ := exists_diffeomorph_image_sphere_of_one_saddle_graph (he.diffeomorph_comp N)
    hNnd hNinj hNcount hNconn B hU
    (hrect ⟨⟨by norm_num, by norm_num⟩, neg_nonpos.mpr hh.le, hh.le⟩)
    hβ hs hNgraph
    (by simpa only [Function.comp_def, hNheight, hβzero] using hp)
    (by simpa only [Function.comp_def, hNheight, hβzero] using hindex)
  refine ⟨F.trans N.symm, ?_⟩
  change (N.symm ∘ F) '' sphere 0 1 = range e
  rw [image_comp, hF, ← range_comp]
  have heq : (N.symm ∘ N ∘ e) = e := by funext x; exact N.symm_apply_apply (e x)
  exact congrArg range heq

end DifferentialGeometry.Topology.SphereSeparation
end
-- ====== end DifferentialGeometry/Topology/SphereSeparation/OneSaddle.lean ======

-- ====== begin DifferentialGeometry/Topology/ThreeManifold/SmoothSchoenflies.lean ======
section


open Set Metric Manifold
open scoped ContDiff Manifold
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.SphereSeparation

namespace DifferentialGeometry.Topology.ThreeManifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : ℝ³) 1

private theorem exists_diffeomorph_image_sphere_of_excellent_height
    {e : SphereTwo → EuclideanThree} (he : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e)
    (hnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => e y 2) x →
      IsNondegenerateCriticalPointAt (𝓡 2) (fun y => e y 2) x)
    (hinj : InjOn (fun y => e y 2) {x | IsCriticalPointAt (𝓡 2) (fun y => e y 2) x}) :
    ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range e := by
  classical
  let S (f : SphereTwo → EuclideanThree) : Set SphereTwo :=
    {p | IsCriticalPointAt (𝓡 2) (fun y => f y 2) p ∧ sigNeg (chartHessianAt
      (fun y => f ((extChartAt (𝓡 2) p).symm y) 2) (extChartAt (𝓡 2) p p)) = 1}
  have hfinite (f : SphereTwo → EuclideanThree) (hf : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f)
      (hfnd : ∀ x, IsCriticalPointAt (𝓡 2) (fun y => f y 2) x →
        IsNondegenerateCriticalPointAt (𝓡 2) (fun y => f y 2) x) :
      (criticalPoints (𝓡 2) (fun y => f y 2)).Finite := by
    have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y => f y 2) :=
      (EuclideanSpace.proj 2).contMDiff.comp hf.contMDiff
    exact DifferentialGeometry.Morse.finite_criticalPoints_of_isCompact hh isCompact_univ
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ _ => mem_univ _) hfnd
  suffices hall : ∀ n : ℕ, ∀ f : SphereTwo → EuclideanThree,
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f →
      (∀ x, IsCriticalPointAt (𝓡 2) (fun y => f y 2) x →
        IsNondegenerateCriticalPointAt (𝓡 2) (fun y => f y 2) x) →
      InjOn (fun y => f y 2) {x | IsCriticalPointAt (𝓡 2) (fun y => f y 2) x} →
      (S f).ncard = n → ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range f from
    hall (S e).ncard e he hnd hinj rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hf hfnd hfinj hfn
    have hSf : (S f).Finite := (hfinite f hf hfnd).subset (fun _ hx => hx.1)
    by_cases hn0 : n = 0
    · have hempty : S f = ∅ := (ncard_eq_zero hSf).mp (hfn.trans hn0)
      apply exists_diffeomorph_image_sphere_of_no_saddles hf hfnd hfinj
      intro x hx hi
      exact hempty.subset ⟨hx, hi⟩
    by_cases hn1 : n = 1
    · exact exists_diffeomorph_image_sphere_of_one_saddle hf hfnd hfinj (hfn.trans hn1)
    have hn2 : 2 ≤ (S f).ncard := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := (one_lt_ncard hSf).mp (by omega)
    have hvalues : f p 2 ≠ f q 2 := fun hh => hpq (hfinj hp.1 hq.1 hh)
    have hex : ∃ p ∈ S f, ∃ q ∈ S f, f p 2 < f q 2 := by
      rcases lt_or_gt_of_ne hvalues with hh | hh
      · exact ⟨p, hp, q, hq, hh⟩
      · exact ⟨q, hq, p, hp, hh⟩
    obtain ⟨p, hp, q, hq, hpq⟩ := hex
    obtain ⟨c, ⟨hpc, hcq⟩, hc⟩ := exists_regular_level_between_of_finite_criticalPoints
      (hfinite f hf hfnd) hpq
    have hinner : ∀ m : ℕ, ∀ g : SphereTwo → EuclideanThree,
        IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ g →
        (∀ x, IsCriticalPointAt (𝓡 2) (fun y => g y 2) x →
          IsNondegenerateCriticalPointAt (𝓡 2) (fun y => g y 2) x) →
        InjOn (fun y => g y 2) {x | IsCriticalPointAt (𝓡 2) (fun y => g y 2) x} →
        (S g).ncard = n → Nat.card (ConnectedComponents {x : SphereTwo // g x 2 = c}) = m →
        ∀ p ∈ S g, ∀ q ∈ S g, g p 2 < c → c < g q 2 →
        (∀ x, g x 2 = c → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun y => g y 2) x ≠ 0) →
        ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree, D '' sphere 0 1 = range g := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro g hg hgnd hginj hgn hgm p hp q hq hpc hcq hc
        have hSg : (S g).Finite := (hfinite g hg hgnd).subset (fun _ hx => hx.1)
        obtain ⟨ε, hε, hregular, R, hR, η, Ψ, b, σ, hσ, hη, hb, hbd, hcover, hinter,
          hboundary, hheight, hsphere, χ, fcap, hfcap, _, _, H, hH⟩ :=
          exists_two_morse_cylinderCap_displacements_of_regular_height_between_saddles
            hg hgnd hginj hp hq hpc hcq hc
        have hfill (i : Fin 2) : ∃ D : EuclideanThree ≃ₘ[ℝ] EuclideanThree,
            D '' sphere 0 1 = range (H i 1 ∘ fcap i) := by
          obtain ⟨_, _, _, _, hHi, _, hlevel, hreg, hnd', hinj', _, _, _, _, _, _, hSimage,
            hSle, hretain, _⟩ := hH i
          have hle : (S (H i 1 ∘ fcap i)).ncard ≤ n := hSle.trans_eq hgn
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact ih _ hlt _ (hHi 1) hnd' hinj' rfl
          · have hsame : S (H i 1 ∘ fcap i) = S g :=
              eq_of_subset_of_ncard_le (fun x hx => (hSimage.subset hx).1)
                (hgn.trans heq.symm).le hSg
            have hret := hretain (heq.trans hgn.symm)
            exact ihm _ (by simpa only [Function.comp_def, hgm] using hlevel) _ (hHi 1) hnd' hinj' heq rfl
              p (hsame.symm ▸ hp) q (hsame.symm ▸ hq) hret.1 hret.2.1 hreg
        choose D hD using hfill
        obtain ⟨G, _, hGsphere⟩ := exists_diffeomorph_ball_of_cylinderCap_images hg hb hbd hcover hinter
          Ψ hR hsphere hboundary χ (fun i => (hfcap i).1) (fun i => (hfcap i).2.1)
          (a := fun _ => ε / 2) (fun _ => half_pos hε) (fun _ => half_lt_self hε) hσ
          (fun i => (hfcap i).2.2.1)
          (by
            intro i x hx
            simpa only [ite_mul, mul_div_assoc, neg_mul, neg_div] using (hfcap i).2.2.2.1 x hx)
          (fun i => (hfcap i).2.2.2.2.1)
          (fun i => (hfcap i).2.2.2.2.2.2.2.2.2.2)
          (fun i => H i 1) D hD
        exact ⟨G, hGsphere⟩
    exact hinner _ f hf hfnd hfinj hfn rfl p hp q hq hpc hcq hc

theorem smooth_schoenflies_three
    (e : S² → ℝ³) (he : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ e) :
    ∃ Φ : ℝ³ ≃ₘ[ℝ] ℝ³, Φ '' Metric.sphere (0 : ℝ³) 1 = Set.range e := by
  obtain ⟨A, hnd, hinj⟩ := he.exists_diffeomorph_excellent_height (EuclideanSpace.proj 2) (by
    intro hzero
    have hh := congrArg (fun f : EuclideanThree →L[ℝ] ℝ => f (EuclideanSpace.single 2 1)) hzero
    norm_num at hh)
  obtain ⟨D, hD⟩ := exists_diffeomorph_image_sphere_of_excellent_height (he.diffeomorph_comp A) hnd hinj
  refine ⟨D.trans A.symm, ?_⟩
  change (A.symm ∘ D) '' sphere 0 1 = range e
  rw [image_comp, hD, ← range_comp]
  have heq : (A.symm ∘ A ∘ e) = e := by funext x; exact A.symm_apply_apply (e x)
  exact congrArg range heq

end DifferentialGeometry.Topology.ThreeManifold
end
-- ====== end DifferentialGeometry/Topology/ThreeManifold/SmoothSchoenflies.lean ======
