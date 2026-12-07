-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/ChartBridge.lean, DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/FlatPairing.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/PullbackFlat.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/ForwardFlow.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/ConjugatingDiffeoFamily.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.Manifold
import Submission.DG.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow
import Submission.DG.Analysis.ODE.TimeDependentFlow.VariationalEquation.VariationalFlow
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothInSpace.CovariantIdentity.FlatIdentity
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.DeTurck.PullbackEvaluationChainRule
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
import Submission.DG.Analysis.Spectral.Intrinsic.Garding.Spectrum.EigenCombination
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.ODE.TimeDependentFlow.ChartLocalExistence.UniformExistence
import Submission.DG.Analysis.ODE.TimeDependentFlow.Bijective.UniformBijective
import Submission.DG.Analysis.ODE.TimeDependentFlow.Regularity.IntegralCurveFromJointC1
import Submission.DG.Analysis.ODE.TimeDependentFlow.SmoothDependence.GlobalClosedManifold
import Submission.DG.Analysis.ODE.TimeDependentFlow.BoundaryExtension.SeeleyTimeExtension
import Submission.DG.Analysis.ODE.TimeDependentFlow.BoundaryExtension.ClosedInterval

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/ChartBridge.lean ======
section



namespace DifferentialGeometry.Analysis.ODE

open Set Function Bundle
open scoped Manifold Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem time_dependent_vf_diffeomorph_slice_of_smooth_bijective
    (Φ Ψ : M → M)
    (hΦ_smooth : ContMDiff I I ∞ Φ) (hΨ_smooth : ContMDiff I I ∞ Ψ)
    (hΨΦ : ∀ x : M, Ψ (Φ x) = x) (hΦΨ : ∀ x : M, Φ (Ψ x) = x) :
    ∃ d : M ≃ₘ⟮I, I⟯ M, (∀ x : M, d x = Φ x) ∧ (∀ x : M, d.symm x = Ψ x) := by
  let e : M ≃ M :=
    { toFun := Φ
      invFun := Ψ
      left_inv := fun x => hΨΦ x
      right_inv := fun x => hΦΨ x }
  exact ⟨⟨e, hΦ_smooth, hΨ_smooth⟩, fun _ => rfl, fun _ => rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem time_dependent_vf_hdiffeo_of_smooth_bijective
    (Φ Ψ : ℝ → M → M) (T : ℝ)
    (hΦ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Φ t))
    (hΨ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Ψ t))
    (hΨΦ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x)
    (hΦΨ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x) :
    ∀ t, 0 < t → t < T → ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x := by
  intro t ht htT
  have hmem : t ∈ Set.Ico (0 : ℝ) T := ⟨ht.le, htT⟩
  obtain ⟨d, hd_fwd, _hd_rev⟩ :=
    time_dependent_vf_diffeomorph_slice_of_smooth_bijective
      (Φ t) (Ψ t) (hΦ_smooth t ht htT) (hΨ_smooth t ht htT)
      (fun x => hΨΦ t hmem x) (fun x => hΦΨ t hmem x)
  exact ⟨d, hd_fwd⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
theorem time_dependent_vf_hflow_transported_of_chartLocal
    (X : ℝ → ∀ x : M, TangentSpace I x) (α x : M)
    (hper : ChartLocalPicardData X α)
    (hxU : x ∈ hper.U)
    (Φ : ℝ → M → M)
    (hΦ_repr : ∀ s : ℝ, Φ s x = (chartAt H α).symm
      (I.symm (hper.flow (I ((chartAt H α) x)) s)))
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) hper.T)
    (hconf : (hper.flow (I ((chartAt H α) x))) ⁻¹' (Set.range I) ∈
      𝓝[Set.Icc (0 : ℝ) hper.T] t)
    (htgt_t :
      hper.flow (I ((chartAt H α) x)) t ∈ (extChartAt I α).target) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) (Set.Icc 0 hper.T) t
      ((mfderivWithin 𝓘(ℝ, E) I (extChartAt I α).symm (Set.range I)
          (hper.flow (I ((chartAt H α) x)) t)) ∘L
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (X t (Φ t x)))) := by
  have hcurve : (fun s : ℝ => Φ s x) =
      fun s : ℝ => (chartAt H α).symm
        (I.symm (hper.flow (I ((chartAt H α) x)) s)) := by
    funext s; exact hΦ_repr s
  have hbase : Φ t x =
      (chartAt H α).symm (I.symm (hper.flow (I ((chartAt H α) x)) t)) :=
    hΦ_repr t
  rw [hcurve, hbase]
  exact manifoldFlow_hasMFDerivWithinAt_of_chartLocal X α x hper hxU t ht hconf
    htgt_t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem time_dependent_vf_diffeomorph_family_of_smooth_bijective
    (Φ Ψ : ℝ → M → M) (T : ℝ)
    (hΦ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Φ t))
    (hΨ_smooth : ∀ t, 0 < t → t < T → ContMDiff I I ∞ (Ψ t))
    (hΨΦ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Ψ s (Φ s x) = x)
    (hΦΨ : ∀ s ∈ Set.Ico (0 : ℝ) T, ∀ x : M, Φ s (Ψ s x) = x) :
    ∃ (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)),
      Φ_fam 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t : ℝ, 0 < t → t < T → ∀ x : M, Φ_fam t x = Φ t x) := by
  classical
  have hdiffeo : ∀ t, 0 < t → t < T → ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x :=
    time_dependent_vf_hdiffeo_of_smooth_bijective Φ Ψ T hΦ_smooth hΨ_smooth hΨΦ hΦΨ
  refine ⟨fun t =>
    if h : 0 < t ∧ t < T then (hdiffeo t h.1 h.2).choose else Diffeomorph.refl I M ∞,
    ?_, ?_⟩
  · have h0 : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < T) := by
      rintro ⟨h, _⟩; exact (lt_irrefl 0) h
    simp only [h0, dite_eq_right, not_false_iff]
  · intro t ht htT x
    have hguard : 0 < t ∧ t < T := ⟨ht, htT⟩
    simp only [hguard, dite_eq_left, and_self]
    exact (hdiffeo t ht htT).choose_spec x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem time_dependent_vf_diffeomorph_family_of_hdiffeo
    (Φ : ℝ → M → M) (T : ℝ)
    (hdiffeo : ∀ t, 0 < t → t < T → ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x) :
    ∃ (Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M)),
      Φ_fam 0 = Diffeomorph.refl I M ∞ ∧
      (∀ t : ℝ, 0 < t → t < T → ∀ x : M, Φ_fam t x = Φ t x) := by
  classical
  refine ⟨fun t =>
    if h : 0 < t ∧ t < T then (hdiffeo t h.1 h.2).choose else Diffeomorph.refl I M ∞,
    ?_, ?_⟩
  · have h0 : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < T) := by
      rintro ⟨h, _⟩; exact (lt_irrefl 0) h
    simp only [h0, dite_eq_right, not_false_iff]
  · intro t ht htT x
    have hguard : 0 < t ∧ t < T := ⟨ht, htT⟩
    simp only [hguard, dite_eq_left, and_self]
    exact (hdiffeo t ht htT).choose_spec x

end DifferentialGeometry.Analysis.ODE
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/DiffeomorphismFamily/ChartBridge.lean ======

-- ====== begin DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/FlatPairing.lean ======
section

open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace Analysis
namespace ODE

open Bundle Set
open scoped Manifold Topology ContDiff
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

def negCovariantSlotValue
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v : TangentSpace I x) : E :=
  -(LeviCivita (I := I) g) (X : ∀ y : M, TangentSpace I y) (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v)

def metricTransportResidual
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M) (t : ℝ) (x : M) (v w : TangentSpace I x) : ℝ :=
  g.inner (Φ_fam t x)
      (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
        (chartESectionRepr (I := I) (Φ_fam t x)
          (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
        (mfderiv I I (Φ_fam t : M → M) x v))
      (mfderiv I I (Φ_fam t : M → M) x w)
    + g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
          (chartESectionRepr (I := I) (Φ_fam t x)
            (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
          (mfderiv I I (Φ_fam t : M → M) x w))

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_pairing_hasDerivAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hcorr_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = negCovariantSlotValue (I := I) g X Φ_fam t x v
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hcorr_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = negCovariantSlotValue (I := I) g X Φ_fam t x w
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)) :
    HasDerivAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) t := by
  classical
  set α := Φ_fam t x with hα
  set dΦv : TangentSpace I α := mfderiv I I (Φ_fam t : M → M) x v with hdΦv
  set dΦw : TangentSpace I α := mfderiv I I (Φ_fam t : M → M) x w with hdΦw
  set Vflat : TangentSpace I α := T'v dΦv + P'v v with hVflat
  set Wflat : TangentSpace I α := T'w dΦw + P'w w with hWflat
  set Xα : E := chartESectionRepr (I := I) α (X : ∀ y : M, TangentSpace I y) α with hXα
  set nablaV : TangentSpace I α :=
    (LeviCivita (I := I) g) (X : ∀ y : M, TangentSpace I y) α dΦv with hnablaV
  set nablaW : TangentSpace I α :=
    (LeviCivita (I := I) g) (X : ∀ y : M, TangentSpace I y) α dΦw with hnablaW
  set Cv : TangentSpace I α := christoffelCorrection (I := I) g α α Xα dΦv with hCv
  set Cw : TangentSpace I α := christoffelCorrection (I := I) g α α Xα dΦw with hCw
  have hcorr_v' : Vflat = -nablaV + Cv := by
    rw [hcorr_v]; rfl
  have hcorr_w' : Wflat = -nablaW + Cw := by
    rw [hcorr_w]; rfl
  have h_total :=
    variational_flow_inner_total_derivative (I := I) g Φ_fam t x v w Vflat Wflat hv_flat hw_flat
  have hval :
      g.inner α Vflat dΦw + g.inner α dΦv Wflat
        = -lieDerivMetric (I := I) g X α dΦv dΦw
          + metricTransportResidual (I := I) g X Φ_fam t x v w := by
    have hbil1 : (g.inner α) (-nablaV + Cv)
        = -(g.inner α) nablaV + (g.inner α) Cv := by
      rw [ContinuousLinearMap.map_add (g.inner α) _ _,
        ContinuousLinearMap.map_neg (g.inner α) _]
    have hslot1 : g.inner α Vflat dΦw
        = -g.inner α nablaV dΦw + g.inner α Cv dΦw := by
      rw [hcorr_v', hbil1, add_apply,
        neg_apply]
    have hslot2 : g.inner α dΦv Wflat
        = -g.inner α dΦv nablaW + g.inner α dΦv Cw := by
      rw [hcorr_w', ContinuousLinearMap.map_add (g.inner α dΦv) _ _,
        ContinuousLinearMap.map_neg (g.inner α dΦv) _]
    have hcartan :
        -g.inner α nablaV dΦw + -g.inner α dΦv nablaW
          = -lieDerivMetric (I := I) g X α dΦv dΦw := by
      rw [hnablaV, hnablaW]
      exact (neg_lieDerivMetric_eq_neg_killing_sum (I := I) g X α dΦv dΦw).symm
    have hres : g.inner α Cv dΦw + g.inner α dΦv Cw
        = metricTransportResidual (I := I) g X Φ_fam t x v w := by
      rw [metricTransportResidual, hCv, hCw, hXα]
    rw [hslot1, hslot2, ← hcartan, ← hres]
    ring
  rwa [hval] at h_total

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem variational_flow_flat_pairing_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (T'v P'v T'w P'w : E →L[ℝ] E)
    (hv_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x v T'v P'v)
    (hw_flat : RawVariationalIdentityFlat (I := I) Φ_fam t x w T'w P'w)
    (hcorr_v :
      T'v (mfderiv I I (Φ_fam t : M → M) x v) + P'v v
        = negCovariantSlotValue (I := I) g X Φ_fam t x v
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hcorr_w :
      T'w (mfderiv I I (Φ_fam t : M → M) x w) + P'w w
        = negCovariantSlotValue (I := I) g X Φ_fam t x w
          + christoffelCorrection (I := I) g (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (X : ∀ y : M, TangentSpace I y) (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x w)) :
    HasDerivWithinAt
      (fun s : ℝ => g.inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (-lieDerivMetric (I := I) g X (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + metricTransportResidual (I := I) g X Φ_fam t x v w) (Set.Ici 0) t :=
  (variational_flow_flat_pairing_hasDerivAt (I := I) g X Φ_fam t x v w
    T'v P'v T'w P'w hv_flat hw_flat hcorr_v hcorr_w).hasDerivWithinAt

end ODE
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/ODE/TimeDependentFlow/VariationalEquation/FlatPairing.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/PullbackFlat.lean ======
section

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

open Bundle Set
open scoped Manifold Topology ContDiff

open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hamiltonDeTurck_pullback_isRicciFlow_flat
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (T' P' : ℝ → ∀ x : M, TangentSpace I x → (E →L[ℝ] E))
    (hv_flat : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentityFlat (I := I) Φ_fam t x v (T' t x v) (P' t x v))
    (hcorr : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (deTurckVF (I := I) (g_DT t) g_bg : ∀ y : M, TangentSpace I y)
                (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hbase : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w))
        (-metricTransportResidual (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w) (Set.Ici 0) t)
    (h_total_eval : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      ((-2 : ℝ) * ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) (Set.Ici 0) t := by
  have _h_metric := deTurck_metric_slot_hasDerivWithinAt (I := I)
    g_bg g_DT T hDT_deriv Φ_fam t ht x v w
  have _h_base := hbase t ht x v w
  have _h_push := variational_flow_flat_pairing_hasDerivWithinAt (I := I)
    (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w
    (T' t x v) (P' t x v) (T' t x w) (P' t x w)
    (hv_flat t ht x v) (hv_flat t ht x w) (hcorr t ht x v) (hcorr t ht x w)
  exact deTurck_pullback_eval_value_hasDerivWithinAt (I := I)
    g_bg g_DT Φ_fam t x v w (h_total_eval t ht x v w)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hamiltonDeTurck_pullback_ricciFlow_family_flat
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (T' P' : ℝ → ∀ x : M, TangentSpace I x → (E →L[ℝ] E))
    (hv_flat : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentityFlat (I := I) Φ_fam t x v (T' t x v) (P' t x v))
    (hcorr : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      (T' t x v) (mfderiv I I (Φ_fam t : M → M) x v) + (P' t x v) v
        = negCovariantSlotValue (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v
          + christoffelCorrection (I := I) (g_DT t) (Φ_fam t x) (Φ_fam t x)
              (chartESectionRepr (I := I) (Φ_fam t x)
                (deTurckVF (I := I) (g_DT t) g_bg : ∀ y : M, TangentSpace I y)
                (Φ_fam t x))
              (mfderiv I I (Φ_fam t : M → M) x v))
    (hbase : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT t).inner ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w))
        (-metricTransportResidual (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w) (Set.Ici 0) t)
    (h_total_eval : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t) :
    ∃ g_fam : ℝ → SmoothRiemannianMetric I M,
      (∀ s : ℝ, g_fam s = Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
          ((-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v w) (Set.Ici 0) t := by
  refine ⟨fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s), fun _ => rfl, ?_⟩
  intro t ht x v w
  exact hamiltonDeTurck_pullback_isRicciFlow_flat (I := I)
    g_bg g_DT T hDT_deriv Φ_fam T' P' hv_flat hcorr hbase h_total_eval t ht x v w

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/PullbackFlat.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/ForwardFlow.lean ======
section



open DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [BoundarylessManifold I M] [T2Space M] in
private theorem flow_mfderiv_continuousWithinAt_zero_of_jointSmooth
    (Φ : ℝ → M → M) {lo hi : ℝ} (hlo : lo < 0) (hhi : 0 < hi)
    (hΦsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)
      (Set.Ioo lo hi ×ˢ (Set.univ : Set M)))
    (x : M) (v : TangentSpace I x) :
    ContinuousWithinAt (fun s : ℝ =>
        (⟨Φ s x, mfderiv I I (fun y : M => Φ s y) x v⟩ : TangentBundle I M))
      (Set.Ici (0 : ℝ)) 0 := by
  classical
  set y₀ : M := Φ 0 x with hy₀
  set c : PartialEquiv M E := extChartAt I y₀ with hc
  have hmem0 : ((0 : ℝ), x) ∈ Set.Ioo lo hi ×ˢ (Set.univ : Set M) :=
    ⟨⟨hlo, hhi⟩, Set.mem_univ _⟩
  have hopen : IsOpen (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) := isOpen_Ioo.prod isOpen_univ
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) (0, x) :=
    (hΦsm _ hmem0).contMDiffAt (hopen.mem_nhds hmem0)
  have hg : ContMDiffAt 𝓘(ℝ, ℝ) I 0 (fun _ : ℝ => x) 0 := contMDiffAt_const
  have hP : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E) 0
      (inTangentCoordinates I I (fun _ : ℝ => x) (fun s : ℝ => Φ s x)
        (fun s : ℝ => mfderiv I I (fun y : M => Φ s y) x) 0) 0 :=
    hf.mfderiv (fun s y => Φ s y) (fun _ => x) hg (by norm_num)
  set P : ℝ → E := fun s => inTangentCoordinates I I (fun _ : ℝ => x) (fun s : ℝ => Φ s x)
      (fun s : ℝ => mfderiv I I (fun y : M => Φ s y) x) 0 s v with hP_def
  have hPcont : ContinuousAt P 0 := hP.continuousAt.clm_apply continuousAt_const
  have horbit_cont : ContinuousAt (fun s : ℝ => Φ s x) 0 := by
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun s : ℝ => (s, x)) 0 :=
      contMDiffAt_id.prodMk contMDiffAt_const
    exact (hf.comp 0 hpair).continuousAt
  have hsrc_nhds : (fun s : ℝ => Φ s x) ⁻¹' (chartAt H y₀).source ∈ nhds (0 : ℝ) :=
    horbit_cont.preimage_mem_nhds ((chartAt H y₀).open_source.mem_nhds (mem_chart_source H y₀))
  have hctgt_open : IsOpen c.target := isOpen_extChartAt_target (I := I) y₀
  have hc0_target : c (Φ 0 x) ∈ c.target := by
    rw [show Φ 0 x = y₀ from rfl]; exact mem_extChartAt_target (I := I) y₀
  have hbase_cont : ContinuousAt (fun s : ℝ => c (Φ s x)) 0 := by
    have hcont_c : ContinuousAt c (Φ 0 x) := by
      rw [show Φ 0 x = y₀ from rfl]
      exact continuousAt_extChartAt (I := I) y₀
    exact ContinuousAt.comp (g := fun y : M => c y) (f := fun s : ℝ => Φ s x) hcont_c horbit_cont
  have hbase_nhds : (fun s : ℝ => c (Φ s x)) ⁻¹' c.target ∈ nhds (0 : ℝ) :=
    hbase_cont.preimage_mem_nhds (hctgt_open.mem_nhds hc0_target)
  have hfib : ∀ s : ℝ, Φ s x ∈ (chartAt H y₀).source →
      mfderivWithin 𝓘(ℝ, E) I c.symm c.target (c (Φ s x)) (P s)
        = mfderiv I I (fun y : M => Φ s y) x v := by
    intro s hs
    have hxsrc : x ∈ (chartAt H x).source := mem_chart_source H x
    have hΦsource : Φ s x ∈ (chartAt H y₀).source := hs
    have hcomp := inTangentCoordinates_eq_mfderiv_comp (I := I) (I' := I)
      (f := fun _ : ℝ => x) (g := fun s : ℝ => Φ s x)
      (ϕ := fun s : ℝ => mfderiv I I (fun y : M => Φ s y) x) (x₀ := 0) (x := s) hxsrc hΦsource
    have hS₀ : mfderivWithin 𝓘(ℝ, E) I (extChartAt I x).symm (Set.range I) (extChartAt I x x)
        = ContinuousLinearMap.id ℝ (TangentSpace I x) :=
      mfderivWithin_range_extChartAt_symm (I := I) (x := x)
    have hPval : P s = mfderiv I 𝓘(ℝ, E) c (Φ s x) (mfderiv I I (fun y : M => Φ s y) x v) := by
      have hap := congrArg (fun L : E →L[ℝ] E => L v) hcomp
      simp only [hP_def, hS₀] at hap ⊢
      rw [hap]
      rfl
    have hΦtarget : c (Φ s x) ∈ c.target := by
      rw [hc]; exact (extChartAt I y₀).map_source (by rw [extChartAt_source]; exact hΦsource)
    have heqd : mfderivWithin 𝓘(ℝ, E) I c.symm c.target (c (Φ s x))
        = mfderivWithin 𝓘(ℝ, E) I c.symm (Set.range I) (c (Φ s x)) := by
      rw [mfderivWithin_of_isOpen hctgt_open hΦtarget,
        mfderivWithin_of_mem_nhds (Filter.mem_of_superset (hctgt_open.mem_nhds hΦtarget)
          (extChartAt_target_subset_range y₀))]
    rw [heqd, hPval]
    have hΦsource' : Φ s x ∈ (extChartAt I y₀).source := by rw [extChartAt_source]; exact hΦsource
    have hcancel := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := y₀)
      (y := Φ s x) hΦsource'
    have := congrArg (fun L : TangentSpace I (Φ s x) →L[ℝ] TangentSpace I (Φ s x) =>
        L (mfderiv I I (fun y : M => Φ s y) x v)) hcancel
    rw [hc]
    rw [(extChartAt I y₀).left_inv hΦsource']
    rw [← ContinuousLinearMap.comp_apply]
    exact this
  have hrecon : (fun s : ℝ =>
        (⟨Φ s x, mfderiv I I (fun y : M => Φ s y) x v⟩ : TangentBundle I M))
      =ᶠ[nhds (0 : ℝ)]
      (fun s : ℝ => tangentMapWithin 𝓘(ℝ, E) I c.symm c.target
        (TotalSpace.mk' E (c (Φ s x)) (P s))) := by
    filter_upwards [hsrc_nhds] with s hs
    have hbase : c.symm (c (Φ s x)) = Φ s x := by
      rw [hc]; exact (extChartAt I y₀).left_inv (by rw [extChartAt_source]; exact hs)
    change (⟨Φ s x, mfderiv I I (fun y : M => Φ s y) x v⟩ : TangentBundle I M)
      = ⟨c.symm (c (Φ s x)), mfderivWithin 𝓘(ℝ, E) I c.symm c.target (c (Φ s x)) (P s)⟩
    refine Bundle.TotalSpace.ext (x := ⟨Φ s x, mfderiv I I (fun y : M => Φ s y) x v⟩)
      (y := ⟨c.symm (c (Φ s x)), mfderivWithin 𝓘(ℝ, E) I c.symm c.target (c (Φ s x)) (P s)⟩)
      hbase.symm ?_
    exact heq_of_eq (hfib s hs).symm
  have hRHScont : ContinuousAt
      (fun s : ℝ => tangentMapWithin 𝓘(ℝ, E) I c.symm c.target
        (TotalSpace.mk' E (c (Φ s x)) (P s))) 0 := by
    have hcsm : ContMDiffOn 𝓘(ℝ, E) I 1 c.symm c.target :=
      (contMDiffOn_extChartAt_symm (I := I) (n := ∞) y₀).of_le (by
        exact le_of_lt (by exact_mod_cast ENat.natCast_lt_top 1))
    have htm : ContinuousOn (tangentMapWithin 𝓘(ℝ, E) I c.symm c.target)
        (Bundle.TotalSpace.proj ⁻¹' c.target) :=
      hcsm.continuousOn_tangentMapWithin le_rfl hctgt_open.uniqueMDiffOn
    have hpath : ContinuousAt
        (fun s : ℝ => (TotalSpace.mk' E (c (Φ s x)) (P s) : TangentBundle 𝓘(ℝ, E) E)) 0 := by
      have hpair : ContinuousAt (fun s : ℝ => ((c (Φ s x), P s) : ModelProd E E)) 0 :=
        hbase_cont.prodMk hPcont
      exact (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E) (H := E)).symm.continuous.continuousAt.comp
        hpair
    have htgt_nhds : Bundle.TotalSpace.proj ⁻¹' c.target ∈
        nhds (TotalSpace.mk' E (c (Φ 0 x)) (P 0) : TangentBundle 𝓘(ℝ, E) E) :=
      (hctgt_open.preimage (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).mem_nhds
        hc0_target
    have htm_at : ContinuousAt (tangentMapWithin 𝓘(ℝ, E) I c.symm c.target)
        (TotalSpace.mk' E (c (Φ 0 x)) (P 0)) := htm.continuousAt htgt_nhds
    exact ContinuousAt.comp'
      (g := tangentMapWithin 𝓘(ℝ, E) I c.symm c.target)
      (f := fun s : ℝ => (TotalSpace.mk' E (c (Φ s x)) (P s) : TangentBundle 𝓘(ℝ, E) E))
      htm_at hpath
  exact (hRHScont.congr hrecon.symm).continuousWithinAt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] in
private theorem flow_chartBasis_section_contMDiffWithinAt_of_jointSmooth
    (Φ : ℝ → M → M) {lo hi : ℝ}
    (hΦsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)
      (Set.Ioo lo hi ×ˢ (Set.univ : Set M)))
    (x₀ : M) (i : Fin (Module.finrank ℝ E)) (m : ℕ)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo lo hi) (b₀ : M)
    (hb₀ : b₀ ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) (m : ℕ)
      (fun p : ℝ × M =>
        (TotalSpace.mk' E (Φ p.1 p.2)
          (mfderiv I I (fun y : M => Φ p.1 y) p.2
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2))
          : TangentBundle I M))
      (Set.Ioo lo hi ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) (t₀, b₀) := by
  classical
  set S : Set (ℝ × M) := Set.Ioo lo hi ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet
    with hS
  have hS_sub : S ⊆ Set.Ioo lo hi ×ˢ (Set.univ : Set M) := by
    rw [hS]; exact Set.prod_mono_right (Set.subset_univ _)
  have ht₀b₀ : (t₀, b₀) ∈ S := ⟨ht₀, hb₀⟩
  have hm1top : (((m : ℕ) + 1 : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : (((m : ℕ) + 1 : ℕ) : ℕ∞) ≤ ⊤)
  have hmtop : ((m : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr (le_top : ((m : ℕ) : ℕ∞) ≤ ⊤)
  set f : (ℝ × M) → M → M := fun q y => Φ q.1 y with hf_def
  have hf_uncurry_eq : Function.uncurry f
      = (fun r : (ℝ × M) × M => Φ r.1.1 r.2) := rfl
  have hf : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod I) I ((m : ℕ) + 1 : ℕ)
      (Function.uncurry f) (S ×ˢ (Set.univ : Set M)) ((t₀, b₀), b₀) := by
    rw [hf_uncurry_eq]
    have hjointN : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ((m : ℕ) + 1 : ℕ)
        (fun q : ℝ × M => Φ q.1 q.2) (Set.Ioo lo hi ×ˢ Set.univ) :=
      hΦsm.of_le hm1top
    have hpre : ContMDiffWithinAt ((𝓘(ℝ, ℝ).prod I).prod I) (𝓘(ℝ, ℝ).prod I) ((m : ℕ) + 1 : ℕ)
        (fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M)) (S ×ˢ (Set.univ : Set M)) ((t₀, b₀), b₀) :=
      (contMDiffWithinAt_fst.fst).prodMk contMDiffWithinAt_snd
    have hmaps : Set.MapsTo (fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M))
        (S ×ˢ (Set.univ : Set M)) (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) := by
      rintro ⟨⟨t, b⟩, y⟩ ⟨hq, -⟩
      exact ⟨(hS_sub hq).1, Set.mem_univ _⟩
    have hmem' : ((fun r : (ℝ × M) × M => ((r.1.1, r.2) : ℝ × M)) ((t₀, b₀), b₀))
        ∈ Set.Ioo lo hi ×ˢ (Set.univ : Set M) := ⟨ht₀, Set.mem_univ _⟩
    exact (hjointN _ hmem').comp ((t₀, b₀), b₀) hpre hmaps
  have hg : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
      (fun q : ℝ × M => q.2) S (t₀, b₀) := contMDiffWithinAt_snd
  have hu : Set.MapsTo (fun q : ℝ × M => q.2) S (Set.univ : Set M) := fun _ _ => Set.mem_univ _
  have hϕ := ContMDiffWithinAt.mfderivWithin
    (I := I) (I' := I) (n := ((m : ℕ) + 1 : ℕ)) (m := (m : ℕ))
    (f := f) (g := fun q : ℝ × M => q.2) (t := S) (u := (Set.univ : Set M))
    (x₀ := (t₀, b₀))
    hf hg ht₀b₀ hu le_rfl uniqueMDiffOn_univ
  have hv : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) (m : ℕ)
      (fun q : ℝ × M => (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) x₀ i q.2 : TangentBundle I M))
      S (t₀, b₀) := by
    have hcb : ContMDiffWithinAt I (I.prod 𝓘(ℝ, E)) (m : ℕ)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVec (I := I) x₀ i)
        (trivializationAt E (TangentSpace I) x₀).baseSet b₀ :=
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) x₀ i b₀ hb₀).of_le hmtop
    have hsnd : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
        (fun q : ℝ × M => q.2) S (t₀, b₀) := contMDiffWithinAt_snd
    have hmaps2 : Set.MapsTo (fun q : ℝ × M => q.2) S
        (trivializationAt E (TangentSpace I) x₀).baseSet := fun q hq => hq.2
    exact hcb.comp (t₀, b₀) hsnd hmaps2
  have hb₂ : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I (m : ℕ)
      (fun q : ℝ × M => Φ q.1 q.2) S (t₀, b₀) :=
    ((hΦsm.of_le hmtop) _ (hS_sub ht₀b₀)).mono hS_sub
  have hkey := ContMDiffWithinAt.clm_apply_of_inCoordinates
    (IB₁ := I) (IB₂ := I) (F₁ := E) (F₂ := E)
    (E₁ := TangentSpace I (M := M)) (E₂ := TangentSpace I (M := M))
    (b₁ := fun q : ℝ × M => q.2) (b₂ := fun q : ℝ × M => Φ q.1 q.2)
    (ϕ := fun q : ℝ × M => mfderiv I I (fun y : M => Φ q.1 y) q.2)
    (v := fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i q.2)
    (m₀ := (t₀, b₀)) (s := S) (n := (m : ℕ))
    ?_ hv hb₂
  · convert hkey using 2
  · have hrw : (fun q : ℝ × M =>
          ContinuousLinearMap.inCoordinates E (TangentSpace I (M := M)) E (TangentSpace I (M := M))
          ((fun q : ℝ × M => q.2) (t₀, b₀)) ((fun q : ℝ × M => q.2) q)
          ((fun q : ℝ × M => Φ q.1 q.2) (t₀, b₀))
          ((fun q : ℝ × M => Φ q.1 q.2) q)
          ((fun q : ℝ × M => mfderiv I I (fun y : M => Φ q.1 y) q.2) q))
        = (fun q : ℝ × M => inTangentCoordinates I I (fun q : ℝ × M => q.2)
            (fun x => f x ((fun q : ℝ × M => q.2) x))
            (fun x => mfderivWithin I I (f x) (Set.univ) ((fun q : ℝ × M => q.2) x))
            (t₀, b₀) q) := by
      funext q
      unfold inTangentCoordinates
      have hfq : f q = fun y => Φ q.1 y := congrFun hf_def q
      dsimp only
      rw [hfq, mfderivWithin_univ]
    rw [hrw]
    exact hϕ

omit [NeZero (Module.finrank ℝ E)] in
theorem forward_flow_existence_smooth_neighborhood_of_jointsmooth_field
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hsmooth0 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    ∃ Φ : ℝ → M → M, (∀ x : M, Φ 0 x = x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x)
        (Set.Ici (0 : ℝ)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X_DT t (Φ t x)))) ∧
      (∀ x : M, ContinuousWithinAt (fun s : ℝ => Φ s x) (Set.Ici (0 : ℝ)) 0) ∧
      (∀ (x : M) (v : TangentSpace I x),
        ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E (Φ s x)
          (mfderiv I I (fun y : M => Φ s y) x v) : TangentBundle I M)) (Set.Ici (0 : ℝ)) 0) ∧
      (ContinuousOn (fun p : ℝ × M => Φ p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ)) ∧
      (∀ (x₀ : M) (i : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun p : ℝ × M =>
          (TotalSpace.mk' E (Φ p.1 p.2)
            (mfderiv I I (fun y : M => Φ p.1 y) p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
          (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∃ lo hi : ℝ, lo < 0 ∧ T < hi ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)
          (Set.Ioo lo hi ×ˢ Set.univ)) := by
  obtain ⟨Xext, hXsm, hXeq⟩ := seeley_time_extend X_DT T hT hsmooth0
  obtain ⟨Φ, Ψ, lo, hi, hlo, hhi, hΦ0, hΦsm, hΦvelocity, hΨsm, hΨΦ, hΦΨ⟩ :=
    global_flow_with_reverse_on_closed_interval_of_closed_manifold Xext hXsm T hT
  have hsub : Set.Ioo (0 : ℝ) T ⊆ Set.Ioo lo hi := fun t ht =>
    ⟨lt_trans hlo ht.1, lt_trans ht.2 hhi⟩
  have hIcoSub : Set.Ico (0 : ℝ) T ⊆ Set.Ioo lo hi := fun t ht =>
    ⟨lt_of_lt_of_le hlo ht.1, lt_trans ht.2 hhi⟩
  have hvel_eq : ∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M,
      HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) (Set.Ici (0 : ℝ)) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (X_DT t (Φ t x))) := by
    intro t ht x
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hat : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Xext t (Φ t x))) := hΦvelocity t (hsub ht) x
    have hrw : Xext t (Φ t x) = X_DT t (Φ t x) := hXeq t htIcc (Φ t x)
    rw [hrw] at hat
    exact hat.hasMFDerivWithinAt
  have hΦ_slice : ∀ t ∈ Set.Ioo lo hi, ContMDiff I I ∞ (Φ t) := by
    intro t ht x
    have hmem : ((t, x) : ℝ × M) ∈ Set.Ioo lo hi ×ˢ (Set.univ : Set M) :=
      ⟨ht, Set.mem_univ _⟩
    have hxsm : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2)
        (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) (t, x) := hΦsm _ hmem
    have hpair : ContMDiffAt I (𝓘(ℝ, ℝ).prod I) ∞ (fun y : M => ((t, y) : ℝ × M)) x :=
      contMDiffAt_const.prodMk contMDiffAt_id
    have hmaps : Set.MapsTo (fun y : M => ((t, y) : ℝ × M)) (Set.univ : Set M)
        (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) := fun y _ => ⟨ht, Set.mem_univ _⟩
    have hcomp := hxsm.comp x hpair.contMDiffWithinAt hmaps
    have hc := hcomp.contMDiffAt Filter.univ_mem
    have hfun : (fun q : ℝ × M => Φ q.1 q.2) ∘ Prod.mk t = Φ t := by
      funext y
      rfl
    rw [hfun] at hc
    exact hc
  refine ⟨Φ, hΦ0, ?_, hvel_eq, ?_, ?_, ?_, ?_, ⟨lo, hi, hlo, hhi, hΦsm⟩⟩
  · intro t ht
    have ht0 : 0 < t := ht.1
    have htHi : t < hi := lt_trans ht.2 hhi
    have htIco : t ∈ Set.Ico (0 : ℝ) hi := ⟨ht0.le, htHi⟩
    obtain ⟨d, hd_fwd, _hd_rev⟩ :=
      time_dependent_vf_diffeomorph_slice_of_smooth_bijective (Φ t) (Ψ t)
        (hΦ_slice t (hsub ht)) (hΨsm t ht0 htHi)
        (fun x => hΨΦ t htIco x) (fun x => hΦΨ t htIco x)
    exact ⟨d, hd_fwd⟩
  · intro x
    have hmem : ((0 : ℝ), x) ∈ Set.Ioo lo hi ×ˢ (Set.univ : Set M) :=
      ⟨⟨hlo, lt_trans hT hhi⟩, Set.mem_univ _⟩
    have hopen : IsOpen (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) := isOpen_Ioo.prod isOpen_univ
    have hjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun q : ℝ × M => Φ q.1 q.2) (0, x) :=
      (hΦsm _ hmem).contMDiffAt (hopen.mem_nhds hmem)
    have hpair : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞
        (fun s : ℝ => (s, x)) 0 := contMDiffAt_id.prodMk contMDiffAt_const
    have horbit : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => Φ s x) 0 :=
      hjoint.comp 0 hpair
    exact horbit.continuousAt.continuousWithinAt
  · intro x v
    exact flow_mfderiv_continuousWithinAt_zero_of_jointSmooth Φ hlo (lt_trans hT hhi) hΦsm x v
  · have hcontOn : ContinuousOn (fun q : ℝ × M => Φ q.1 q.2)
        (Set.Ioo lo hi ×ˢ (Set.univ : Set M)) := hΦsm.continuousOn
    exact hcontOn.mono (Set.prod_mono hIcoSub (subset_refl _))
  · intro x₀ i
    have hsecOn : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) (0 : ℕ)
        (fun p : ℝ × M =>
          (TotalSpace.mk' E (Φ p.1 p.2)
            (mfderiv I I (fun y : M => Φ p.1 y) p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
        (Set.Ioo lo hi ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) := by
      intro p hp
      exact flow_chartBasis_section_contMDiffWithinAt_of_jointSmooth Φ hΦsm x₀ i 0 p.1 hp.1 p.2 hp.2
    have hcontOn := hsecOn.continuousOn
    exact hcontOn.mono (Set.prod_mono hIcoSub (subset_refl _))

omit [NeZero (Module.finrank ℝ E)] in
theorem forward_flow_existence_onesided_of_jointsmooth_field
    (X_DT : ℝ → ∀ x : M, TangentSpace I x) (T : ℝ) (hT : 0 < T)
    (hsmooth0 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Icc (0 : ℝ) T ×ˢ Set.univ)) :
    ∃ Φ : ℝ → M → M, (∀ x : M, Φ 0 x = x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∃ d : M ≃ₘ⟮I, I⟯ M, ∀ x : M, d x = Φ t x) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) T, ∀ x : M, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => Φ s x)
        (Set.Ici (0 : ℝ)) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X_DT t (Φ t x)))) ∧
      (∀ x : M, ContinuousWithinAt (fun s : ℝ => Φ s x) (Set.Ici (0 : ℝ)) 0) ∧
      (∀ (x : M) (v : TangentSpace I x),
        ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E (Φ s x)
          (mfderiv I I (fun y : M => Φ s y) x v) : TangentBundle I M)) (Set.Ici (0 : ℝ)) 0) ∧
      (ContinuousOn (fun p : ℝ × M => Φ p.1 p.2) (Set.Ico 0 T ×ˢ Set.univ)) ∧
      (∀ (x₀ : M) (i : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun p : ℝ × M =>
          (TotalSpace.mk' E (Φ p.1 p.2)
            (mfderiv I I (fun y : M => Φ p.1 y) p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
          (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) := by
  obtain ⟨Φ, hΦ0, hdiffeo, hode, hcont0, hbundle0, horbit, hsection, -⟩ :=
    forward_flow_existence_smooth_neighborhood_of_jointsmooth_field (I := I) X_DT T hT hsmooth0
  exact ⟨Φ, hΦ0, hdiffeo, hode, hcont0, hbundle0, horbit, hsection⟩

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/ConjugatingFlow/ForwardFlow.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/ConjugatingDiffeoFamily.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.Analysis.Spectral.MetricRealization

open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
  [BoundarylessManifold I M] [I.Boundaryless] [T2Space M] in
private theorem contMDiffWithinAt_neg_tangentBundleSection
    (X : ℝ → ∀ x : M, TangentSpace I x)
    {u : Set (ℝ × M)} {q₀ : ℝ × M}
    (hX : ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X q.1 q.2) : TangentBundle I M)) u q₀) :
    ContMDiffWithinAt (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (-(X q.1 q.2)) : TangentBundle I M))
      u q₀ := by
  rw [Bundle.contMDiffWithinAt_totalSpace] at hX ⊢
  obtain ⟨hXproj, hXfib⟩ := hX
  refine ⟨hXproj, ?_⟩
  set e := trivializationAt E (TangentSpace I) (q₀.2) with he
  have hfib := hXfib.neg
  have hbase : ContinuousWithinAt (fun q : ℝ × M => q.2) u q₀ :=
    continuous_snd.continuousWithinAt
  have hmem : e.baseSet ∈ 𝓝 (q₀.2) :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
  have hpre : (fun q : ℝ × M => q.2) ⁻¹' e.baseSet ∈ 𝓝[u] q₀ := hbase hmem
  refine hfib.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [hpre] with x hx
    simpa using (e.linear ℝ hx).map_neg (X x.1 x.2)
  · simpa using
      (e.linear ℝ (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).map_neg (X q₀.1 q₀.2)

omit [NeZero (Module.finrank ℝ E)] in
theorem conjugating_diffeo_family_jointsmooth
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T_DT : ℝ) (hDT : 0 < T_DT)
    (h_smooth0 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Icc (0 : ℝ) T_DT ×ˢ Set.univ)) :
    ∃ T : ℝ, 0 < T ∧ T ≤ T_DT ∧ ∃ Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M),
      Φ_fam 0 = _root_.Diffeomorph.refl I M ∞ ∧
      (∀ x : M, ∀ s ∈ Set.Ioo (0 : ℝ) T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) x)
          (Set.Ici (0 : ℝ)) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(deTurckVF (I := I) (g_DT s) g_bg ((Φ_fam s : M → M) x))))) ∧
      (∀ x : M,
        ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ici (0 : ℝ)) 0) ∧
      (∀ (x : M) (v : TangentSpace I x),
        ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) : TangentBundle I M)) (Set.Ici (0 : ℝ)) 0) ∧
      (ContinuousOn (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) (Set.Ico 0 T ×ˢ Set.univ)) ∧
      (∀ (x₀ : M) (i : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun p : ℝ × M =>
          (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
            (mfderiv I I (Φ_fam p.1 : M → M) p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
          (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞
        (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) (Set.Ico (0 : ℝ) T ×ˢ Set.univ) := by
  set X_DT : ℝ → ∀ x : M, TangentSpace I x :=
    fun s x => -(deTurckVF (I := I) (g_DT s) g_bg x) with hXDT
  have hsmooth0_X : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (X_DT q.1 q.2) : TangentBundle I M))
      (Set.Icc (0 : ℝ) T_DT ×ˢ Set.univ) :=
    fun q hq => contMDiffWithinAt_neg_tangentBundleSection
      (fun s x => (deTurckVF (I := I) (g_DT s) g_bg x : TangentSpace I x)) (h_smooth0 q hq)
  obtain ⟨Φ, hΦ0, hdiffeo, hflow, hΦcont0,
      hΦbundle0, hΦorbit_joint, hΦsection_joint, lo, hi, hlo, hhi, hΦsm⟩ :=
    forward_flow_existence_smooth_neighborhood_of_jointsmooth_field
      (I := I) X_DT T_DT hDT hsmooth0_X
  obtain ⟨Φ_fam, hfam0, hfameq, hfamode⟩ :=
    exists_diffeomorphism_family_of_integral_curves (I := I) X_DT T_DT Φ
      (fun t ht htT => hdiffeo t ⟨ht, htT⟩)
      (fun t ht htT x => hflow t ⟨ht, htT⟩ x)
  have hfun_eqOn : ∀ s ∈ Set.Ico (0 : ℝ) T_DT, (Φ_fam s : M → M) = fun y : M => Φ s y := by
    intro s hs
    funext y
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0, hfam0, hΦ0]; rfl
    · exact hfameq s h0 hs.2 y
  refine ⟨T_DT, hDT, le_refl _, Φ_fam, hfam0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x s hs
    exact hfamode s hs.1 hs.2 x
  · intro x
    have heqOn : Set.EqOn (fun s : ℝ => (Φ_fam s : M → M) x) (fun s : ℝ => Φ s x)
        (Set.Ico 0 T_DT) := by
      intro s hs
      change (Φ_fam s : M → M) x = Φ s x
      rw [hfun_eqOn s hs]
    refine (hΦcont0 x).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hDT) heqOn) ?_
    rw [hfun_eqOn 0 ⟨le_rfl, hDT⟩]
  · intro x v
    have hbeq : Set.EqOn
        (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) : TangentBundle I M))
        (fun s : ℝ => (TotalSpace.mk' E (Φ s x)
          (mfderiv I I (fun y : M => Φ s y) x v) : TangentBundle I M)) (Set.Ico 0 T_DT) := by
      intro s hs
      change (TotalSpace.mk' E ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) : TangentBundle I M)
        = (TotalSpace.mk' E (Φ s x) (mfderiv I I (fun y : M => Φ s y) x v) : TangentBundle I M)
      rw [hfun_eqOn s hs]
    refine (hΦbundle0 x v).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ico_mem_nhdsGE hDT) hbeq) ?_
    change (TotalSpace.mk' E ((Φ_fam 0 : M → M) x)
        (mfderiv I I (Φ_fam 0 : M → M) x v) : TangentBundle I M)
      = (TotalSpace.mk' E (Φ 0 x) (mfderiv I I (fun y : M => Φ 0 y) x v) : TangentBundle I M)
    rw [hfun_eqOn 0 ⟨le_rfl, hDT⟩]
  · refine hΦorbit_joint.congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change (Φ_fam s : M → M) x = Φ s x
    rw [hfun_eqOn s hs]
  · intro x₀ i
    refine (hΦsection_joint x₀ i).congr ?_
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    change (TotalSpace.mk' E ((Φ_fam s : M → M) x)
        (mfderiv I I (Φ_fam s : M → M) x (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x))
        : TangentBundle I M)
      = (TotalSpace.mk' E (Φ s x)
          (mfderiv I I (fun y : M => Φ s y) x
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i x)) : TangentBundle I M)
    rw [hfun_eqOn s hs]
  · have hIcoSub : Set.Ico (0 : ℝ) T_DT ⊆ Set.Ioo lo hi := fun t ht =>
      ⟨lt_of_lt_of_le hlo ht.1, lt_trans ht.2 hhi⟩
    have hraw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2)
        (Set.Ico (0 : ℝ) T_DT ×ˢ Set.univ) :=
      hΦsm.mono (Set.prod_mono hIcoSub (subset_refl _))
    refine hraw.congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change (Φ_fam s : M → M) x = Φ s x
    rw [hfun_eqOn s hs]

omit [NeZero (Module.finrank ℝ E)] in
theorem conjugating_diffeo_family
    (g_DT : ℝ → SmoothRiemannianMetric I M) (g_bg : SmoothRiemannianMetric I M)
    (T_DT : ℝ) (hDT : 0 < T_DT)
    (h_smooth0 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (Set.Icc (0 : ℝ) T_DT ×ˢ Set.univ)) :
    ∃ T : ℝ, 0 < T ∧ T ≤ T_DT ∧ ∃ Φ_fam : ℝ → (M ≃ₘ⟮I, I⟯ M),
      Φ_fam 0 = _root_.Diffeomorph.refl I M ∞ ∧
      (∀ x : M, ∀ s ∈ Set.Ioo (0 : ℝ) T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (fun u : ℝ => (Φ_fam u : M → M) x)
          (Set.Ici (0 : ℝ)) s
          ((1 : ℝ →L[ℝ] ℝ).smulRight
            (-(deTurckVF (I := I) (g_DT s) g_bg ((Φ_fam s : M → M) x))))) ∧
      (∀ x : M,
        ContinuousWithinAt (fun s : ℝ => (Φ_fam s : M → M) x) (Set.Ici (0 : ℝ)) 0) ∧
      (∀ (x : M) (v : TangentSpace I x),
        ContinuousWithinAt (fun s : ℝ => (TotalSpace.mk' E ((Φ_fam s : M → M) x)
          (mfderiv I I (Φ_fam s : M → M) x v) : TangentBundle I M)) (Set.Ici (0 : ℝ)) 0) ∧
      (ContinuousOn (fun p : ℝ × M => (Φ_fam p.1 : M → M) p.2) (Set.Ico 0 T ×ˢ Set.univ)) ∧
      (∀ (x₀ : M) (i : Fin (Module.finrank ℝ E)),
        ContinuousOn (fun p : ℝ × M =>
          (TotalSpace.mk' E ((Φ_fam p.1 : M → M) p.2)
            (mfderiv I I (Φ_fam p.1 : M → M) p.2
              (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x₀ i p.2)) : TangentBundle I M))
          (Set.Ico 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) := by
  obtain ⟨T, hT0, hT_le, Φ_fam, h0, hode, hcont0, hbundle0, horbit, hsection, -⟩ :=
    conjugating_diffeo_family_jointsmooth (I := I) g_DT g_bg T_DT hDT h_smooth0
  exact ⟨T, hT0, hT_le, Φ_fam, h0, hode, hcont0, hbundle0, horbit, hsection⟩

end DifferentialGeometry.PDE.RicciFlow
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/ShortTime/GaugeRecovery/ConjugatingDiffeoFamily.lean ======
