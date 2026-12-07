-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/ODE/Existence/StateCoerciveMass.lean, DifferentialGeometry/Analysis/Parabolic/Dirichlet/Galerkin.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Submission.DG.Geometry.Metric.TensorInner.Fiber.CoerciveBilinearInverse
import Submission.DG.Analysis.ODE.Existence.GlobalLipschitzAffine
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.InnerProductSpace.PiL2
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletFormBounds
import Submission.DG.Analysis.Elliptic.WithBoundary.DirichletSmoothBasis
import Submission.DG.Analysis.Integration.Measure.Riemannian.CompactVolumeEquivalence
import Submission.DG.Analysis.Integration.Measure.Family.Continuity
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Gradient
import Submission.DG.Geometry.Operator.WithBoundary.GradientContinuity

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/ODE/Existence/StateCoerciveMass.lean ======
section


noncomputable section

open Set Metric
open scoped NNReal Topology

namespace DifferentialGeometry.Analysis.ODE

theorem coerciveMassODE_exists
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    {mass : ℝ → V →L[ℝ] V →L[ℝ] ℝ}
    {resid : ℝ → V → (V →L[ℝ] ℝ)} {T c A : ℝ} {L : ℝ≥0}
    (hT : 0 < T) (hc : 0 < c) (hA : 0 ≤ A)
    (hmass : ContinuousOn mass (Icc (0 : ℝ) T))
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      c * ‖v‖ * ‖v‖ ≤ mass t v v)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hcont : ∀ v : V, ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : V) :
    let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
      ⟨c, hc, hcoer t ht⟩
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((hco t ⟨ht.1, le_of_lt ht.2⟩).sharpCLM (resid t (γ t)))
          (Ici (0 : ℝ)) t := by
  classical
  dsimp only
  let hco : ∀ t ∈ Icc (0 : ℝ) T, IsCoercive (mass t) := fun t ht =>
    ⟨c, hc, hcoer t ht⟩
  let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let K : ℝ≥0 := cinv * L
  let f : ℝ → V → V := fun t v =>
    if ht : t ∈ Icc (0 : ℝ) T then
      (hco t ht).sharpCLM (resid t v)
    else 0
  have hsharp_norm : ∀ t (ht : t ∈ Icc (0 : ℝ) T),
      ‖(hco t ht).sharpCLM‖ ≤ c⁻¹ := by
    intro t ht
    exact (hco t ht).sharpCLM_norm_le hc (hcoer t ht)
  have hlip_f : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith K (f t) := by
    intro t ht
    have hsharp : LipschitzWith ‖(hco t ht).sharpCLM‖₊
        (hco t ht).sharpCLM := (hco t ht).sharpCLM.lipschitzWith
    have hcomp := hsharp.comp (hlip t ht)
    have hnorm_nn : ‖(hco t ht).sharpCLM‖₊ ≤ cinv := by
      exact_mod_cast hsharp_norm t ht
    have hKL : ‖(hco t ht).sharpCLM‖₊ * L ≤ K := by
      simpa only [K, mul_comm] using mul_le_mul_left hnorm_nn L
    rw [show f t = (hco t ht).sharpCLM ∘ resid t by
      funext v
      simp only [f, dite_eq_left ht, Function.comp_apply]]
    exact hcomp.weaken hKL
  have hsharp_cont : Continuous
      (fun t : Icc (0 : ℝ) T => (hco t t.2).sharpCLM) := by
    exact IsCoercive.sharpCLM_cont_sub mass hmass hco
  have hcont_f : ∀ v : V, ContinuousOn (fun t => f t v) (Icc (0 : ℝ) T) := by
    intro v
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : Continuous (fun t : Icc (0 : ℝ) T => resid t v) :=
      (hcont v).domRestrict
    have happ := hsharp_cont.clm_apply hres
    convert happ using 1
    ext t
    simp only [f, Set.domRestrict_apply, dite_eq_left t.property]
  have haff_f : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖f t v‖ ≤ c⁻¹ * A + (K : ℝ) * ‖v‖ := by
    intro t ht v
    have hop := ContinuousLinearMap.le_opNorm
      (hco t ht).sharpCLM (resid t v)
    have hcnn : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    calc
      ‖f t v‖ = ‖(hco t ht).sharpCLM (resid t v)‖ := by
        simp only [f, dite_eq_left ht]
      _ ≤ ‖(hco t ht).sharpCLM‖ * ‖resid t v‖ := hop
      _ ≤ c⁻¹ * (A + (L : ℝ) * ‖v‖) :=
        mul_le_mul (hsharp_norm t ht) (haff t ht v) (norm_nonneg _) hcnn
      _ = c⁻¹ * A + (K : ℝ) * ‖v‖ := by
        simp only [K, NNReal.coe_mul]
        rw [show (cinv : ℝ) = c⁻¹ from rfl, mul_add, mul_assoc]
  have hA' : 0 ≤ c⁻¹ * A := mul_nonneg (inv_nonneg.mpr hc.le) hA
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    forward_solution_of_lipschitzWith_affineBound
      (E := V) (f := f) hT hA' hlip_f hcont_f haff_f v₀
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_of_lt ht.2⟩
  simpa only [f, dite_eq_left ht'] using hγderiv t ht

theorem coerOn_of_lip
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V → V →L[ℝ] V →L[ℝ] ℝ) {c R : ℝ} {K : ℝ≥0}
    (hR : 0 ≤ R)
    (hB_lip : LipschitzOnWith K B (closedBall (0 : V) R))
    (hB_zero : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ B 0 v v)
    (hKR : (K : ℝ) * R ≤ c / 2) :
    ∀ u ∈ closedBall (0 : V) R, ∀ v : V,
      (c / 2) * ‖v‖ * ‖v‖ ≤ B u v v := by
  intro u hu v
  have hzero : (0 : V) ∈ closedBall (0 : V) R :=
    mem_closedBall_self hR
  have huR : ‖u‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hu
  have hdiff : ‖B u - B 0‖ ≤ (K : ℝ) * R := by
    calc
      ‖B u - B 0‖ ≤ (K : ℝ) * ‖u‖ := by
        simpa only [dist_eq_norm, sub_zero] using
          hB_lip.dist_le_mul u hu 0 hzero
      _ ≤ (K : ℝ) * R :=
        mul_le_mul_of_nonneg_left huR K.coe_nonneg
  let D : V →L[ℝ] V →L[ℝ] ℝ := B u - B 0
  have habs : |D v v| ≤ (c / 2) * ‖v‖ * ‖v‖ := by
    calc
      |D v v| = ‖D v v‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖D v‖ * ‖v‖ := (D v).le_opNorm v
      _ ≤ (‖D‖ * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right (D.le_opNorm v) (norm_nonneg v)
      _ ≤ (((K : ℝ) * R) * ‖v‖) * ‖v‖ := by
        gcongr
      _ ≤ ((c / 2) * ‖v‖) * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hKR (norm_nonneg v)) (norm_nonneg v)
      _ = (c / 2) * ‖v‖ * ‖v‖ := rfl
  have hDlow : -((c / 2) * ‖v‖ * ‖v‖) ≤ D v v :=
    neg_le_of_abs_le habs
  have heval : B u v v = B 0 v v + D v v := by
    simp only [D, sub_apply]
    ring
  rw [heval]
  calc
    (c / 2) * ‖v‖ * ‖v‖ =
        c * ‖v‖ * ‖v‖ - (c / 2) * ‖v‖ * ‖v‖ := by ring
    _ ≤ B 0 v v + D v v := add_le_add (hB_zero v) hDlow

theorem exists_state_mass_solution
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V]
    {mass : ℝ → V → V →L[ℝ] V →L[ℝ] ℝ}
    {resid : ℝ → V → (V →L[ℝ] ℝ)}
    {T R c A : ℝ} {Km Kr : ℝ≥0}
    (hT : 0 < T) (hR : 0 < R) (hc : 0 < c) (hA : 0 ≤ A)
    (hcoer : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, ∀ v : V,
        c * ‖v‖ * ‖v‖ ≤ mass t u v v)
    (hmass_lip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith Km (mass t) (closedBall (0 : V) R))
    (hmass_time : ∀ u ∈ closedBall (0 : V) R,
      ContinuousOn (fun t ↦ mass t u) (Icc (0 : ℝ) T))
    (hres_lip : ∀ t ∈ Icc (0 : ℝ) T,
      LipschitzOnWith Kr (resid t) (closedBall (0 : V) R))
    (hres_time : ∀ u ∈ closedBall (0 : V) R,
      ContinuousOn (fun t ↦ resid t u) (Icc (0 : ℝ) T))
    (hres_bound : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, ‖resid t u‖ ≤ A) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ T ∧
      ∃ γ : ℝ → V, γ 0 = 0 ∧ ContinuousOn γ (Icc (0 : ℝ) τ) ∧
        (∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ closedBall (0 : V) R) ∧
        ∃ velocity : ℝ → V,
          (∀ t, t ∈ Icc (0 : ℝ) τ →
            HasDerivWithinAt γ (velocity t) (Icc (0 : ℝ) τ) t) ∧
          ∀ t, t ∈ Icc (0 : ℝ) τ →
            mass t (γ t) (velocity t) = resid t (γ t) := by
  classical
  let cinv : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let An : ℝ≥0 := ⟨A, hA⟩
  let Lf : ℝ≥0 := cinv * An
  let Kf : ℝ≥0 := cinv * Kr + cinv * (Km * (cinv * An))
  have hKfcoe : (Kf : ℝ) =
      c⁻¹ * (Kr : ℝ) + c⁻¹ * ((Km : ℝ) * (c⁻¹ * A)) := by
    with_unfolding_all rfl
  let τ : ℝ := min T (R / ((Lf : ℝ) + 1))
  have hden : 0 < (Lf : ℝ) + 1 := by positivity
  have hτ : 0 < τ := lt_min hT (div_pos hR hden)
  have hτT : τ ≤ T := min_le_left _ _
  have hτR : τ ≤ R / ((Lf : ℝ) + 1) := min_le_right _ _
  have hLfR : (Lf : ℝ) * τ ≤ R := by
    calc
      (Lf : ℝ) * τ ≤ (Lf : ℝ) * (R / ((Lf : ℝ) + 1)) := by
        exact mul_le_mul_of_nonneg_left hτR Lf.coe_nonneg
      _ = ((Lf : ℝ) / ((Lf : ℝ) + 1)) * R := by ring
      _ ≤ 1 * R := by
        apply mul_le_mul_of_nonneg_right _ hR.le
        exact (div_le_one hden).2 (by linarith)
      _ = R := one_mul R
  let hco : ∀ t ∈ Icc (0 : ℝ) T,
      ∀ u ∈ closedBall (0 : V) R, IsCoercive (mass t u) :=
    fun t ht u hu ↦ ⟨c, hc, hcoer t ht u hu⟩
  let f : ℝ → V → V := fun t u ↦
    if ht : t ∈ Icc (0 : ℝ) T then
      if hu : u ∈ closedBall (0 : V) R then
        (hco t ht u hu).sharpCLM (resid t u)
      else 0
    else 0
  have htime_sub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans hτT⟩
  have hfnorm : ∀ t u, ‖f t u‖ ≤ (Lf : ℝ) := by
    intro t u
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · by_cases hu : u ∈ closedBall (0 : V) R
      · have hsharp : ‖(hco t ht u hu).sharpCLM‖ ≤ c⁻¹ :=
          (hco t ht u hu).sharpCLM_norm_le hc (hcoer t ht u hu)
        calc
          ‖f t u‖ = ‖(hco t ht u hu).sharpCLM (resid t u)‖ := by
            simp only [f, dite_eq_left ht, dite_eq_left hu]
          _ ≤ ‖(hco t ht u hu).sharpCLM‖ * ‖resid t u‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ c⁻¹ * A := by
            exact mul_le_mul hsharp (hres_bound t ht u hu)
              (norm_nonneg _) (inv_nonneg.mpr hc.le)
          _ = (Lf : ℝ) := by rfl
      · simp only [f, dite_eq_left ht, dite_eq_right hu, norm_zero]
        exact Lf.coe_nonneg
    · simp only [f, dite_eq_right ht, norm_zero]
      exact Lf.coe_nonneg
  have hflip : ∀ t ∈ Icc (0 : ℝ) τ,
      LipschitzOnWith Kf (f t) (closedBall (0 : V) R) := by
    intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := htime_sub ht
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro u hu v hv
    have hm : ‖mass t v - mass t u‖ ≤ (Km : ℝ) * ‖u - v‖ := by
      have h := (hmass_lip t htT).dist_le_mul v hv u hu
      rw [dist_eq_norm, dist_eq_norm] at h
      calc
        ‖mass t v - mass t u‖ ≤ (Km : ℝ) * ‖v - u‖ := h
        _ = (Km : ℝ) * ‖u - v‖ := by rw [norm_sub_rev]
    have hr : ‖resid t u - resid t v‖ ≤ (Kr : ℝ) * ‖u - v‖ := by
      simpa only [dist_eq_norm] using
        (hres_lip t htT).dist_le_mul u hu v hv
    have hs := (hco t htT u hu).sharp_var_le (hco t htT v hv)
      hc hc (hcoer t htT u hu) (hcoer t htT v hv)
      (resid t u) (resid t v)
    rw [dist_eq_norm]
    simp only [f, dite_eq_left htT, dite_eq_left hu, dite_eq_left hv]
    calc
      ‖(hco t htT u hu).sharpCLM (resid t u) -
          (hco t htT v hv).sharpCLM (resid t v)‖
          ≤ c⁻¹ * ‖resid t u - resid t v‖ +
            c⁻¹ * (‖mass t v - mass t u‖ *
              (c⁻¹ * ‖resid t v‖)) := by
            simpa only [IsCoercive.sharpCLM_apply] using hs
      _ ≤ c⁻¹ * ((Kr : ℝ) * ‖u - v‖) +
            c⁻¹ * (((Km : ℝ) * ‖u - v‖) * (c⁻¹ * A)) := by
            gcongr
            exact hres_bound t htT v hv
      _ = (Kf : ℝ) * dist u v := by
            rw [dist_eq_norm]
            rw [hKfcoe]
            ring
  have hftime : ∀ u ∈ closedBall (0 : V) R,
      ContinuousOn (fun t ↦ f t u) (Icc (0 : ℝ) τ) := by
    intro u hu
    have hm : ContinuousOn (fun t ↦ mass t u) (Icc (0 : ℝ) τ) :=
      (hmass_time u hu).mono htime_sub
    let hcsub : ∀ t ∈ Icc (0 : ℝ) τ, IsCoercive (mass t u) :=
      fun t ht ↦ hco t (htime_sub ht) u hu
    have hsharp : Continuous
        (fun t : Icc (0 : ℝ) τ ↦ (hcsub t t.2).sharpCLM) :=
      IsCoercive.sharpCLM_cont_sub (fun t ↦ mass t u) hm hcsub
    have hr : Continuous (fun t : Icc (0 : ℝ) τ ↦ resid t u) :=
      ((hres_time u hu).mono htime_sub).domRestrict
    rw [continuousOn_iff_continuous_domRestrict]
    have happ := hsharp.clm_apply hr
    convert happ using 1
    funext t
    simp only [f, Set.domRestrict_apply, dite_eq_left (htime_sub t.2), dite_eq_left hu]
  let tzero : Icc (0 : ℝ) τ := ⟨0, by exact ⟨le_rfl, hτ.le⟩⟩
  let aN : ℝ≥0 := ⟨R, hR.le⟩
  have hPL : IsPicardLindelof f tzero (0 : V) aN 0 Lf Kf :=
    { lipschitzOnWith := hflip
      continuousOn := hftime
      norm_le := fun t _ u _ ↦ hfnorm t u
      mul_max_le := by
        change (Lf : ℝ) * max (τ - 0) (0 - 0) ≤ R - 0
        simpa only [sub_zero, max_eq_left hτ.le] using hLfR }
  obtain ⟨γ, hγ0, hγderiv⟩ :=
    hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hγcont : ContinuousOn γ (Icc (0 : ℝ) τ) :=
    fun t ht ↦ (hγderiv t ht).continuousWithinAt
  have hγball : ∀ t ∈ Icc (0 : ℝ) τ,
      γ t ∈ closedBall (0 : V) R := by
    have hmove := norm_image_sub_le_of_norm_deriv_le_segment'
      hγderiv (fun t ht ↦ hfnorm t (γ t))
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖γ t‖ = ‖γ t - γ 0‖ := by rw [hγ0, sub_zero]
      _ ≤ (Lf : ℝ) * (t - 0) := hmove t ht
      _ ≤ (Lf : ℝ) * τ := by
        apply mul_le_mul_of_nonneg_left _ Lf.coe_nonneg
        simpa only [sub_zero] using ht.2
      _ ≤ R := hLfR
  let velocity : ℝ → V := fun t ↦ f t (γ t)
  refine ⟨τ, hτ, hτT, γ, hγ0, hγcont, hγball, velocity, ?_, ?_⟩
  · intro t ht
    exact hγderiv t ht
  · intro t ht
    have htT : t ∈ Icc (0 : ℝ) T := htime_sub ht
    have hu : γ t ∈ closedBall (0 : V) R := hγball t ht
    change mass t (γ t) (f t (γ t)) = resid t (γ t)
    rw [show f t (γ t) =
        (hco t htT (γ t) hu).sharpCLM (resid t (γ t)) by
      simp only [f, dite_eq_left htT, dite_eq_left hu]]
    simpa only [IsCoercive.sharpCLM_apply] using
      (hco t htT (γ t) hu).apply_sharp (resid t (γ t))

end DifferentialGeometry.Analysis.ODE

end
end
-- ====== end DifferentialGeometry/Analysis/ODE/Existence/StateCoerciveMass.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/Dirichlet/Galerkin.lean ======
section


noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold Topology ContDiff ENNReal NNReal
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet

open DifferentialGeometry.Tensor.Coordinates

open DifferentialGeometry.Analysis.Laplacian.WithBoundary
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Integral.DivergenceTheorem (tangentSectionAction)
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem dirichletMass_time_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    (g : ℝ → SmoothRiemannianMetric (I_half n) M)
    {K : Set ℝ} (hK : IsCompact K)
    (hcont : ∀ (x₀ : M)
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), ContinuousOn
      (fun p : ℝ × M => chartGramMatrix (I := I_half n) (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (I_half n)) x₀).baseSet))
    (u v : SmoothScalarDirichlet q) :
    ContinuousOn (fun t => dirichletMass (g t) u v) K := by
  unfold dirichletMass
  apply integral_family_cont (I := I_half n) (M := M) hK hcont
  exact (u.smooth.continuous.mul v.smooth.continuous).continuousOn.comp
    continuousOn_snd (fun _ _ => Set.mem_univ _)

omit [T2Space M] [CompactSpace M] in
private lemma tangentSectionAction_family_continuousOn
    {K : Set ℝ}
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (hX : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle (I_half n) M))
      (K ×ˢ (Set.univ : Set M)))
    {f : M → ℝ} (hf : ContMDiff (I_half n) 𝓘(ℝ, ℝ) ∞ f) :
    ContinuousOn
      (fun p : ℝ × M => tangentSectionAction (I := I_half n) (X p.1) f p.2)
      (K ×ˢ (Set.univ : Set M)) := by
  have htan : Continuous
      (tangentMap (I_half n) 𝓘(ℝ, ℝ) f) :=
    hf.continuous_tangentMap (by simp)
  have hcomp : ContinuousOn
      (fun p : ℝ × M =>
        tangentMap (I_half n) 𝓘(ℝ, ℝ) f
          (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2)))
      (K ×ˢ (Set.univ : Set M)) :=
    htan.continuousOn.comp hX (fun _ _ => Set.mem_univ _)
  have hsnd : Continuous
      (fun p : TangentBundle 𝓘(ℝ, ℝ) ℝ => p.2) :=
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := 0)).continuous
  exact (hsnd.continuousOn.comp hcomp (fun _ _ => Set.mem_univ _)).congr
    (fun _ _ => rfl)

theorem dirichletEnergy_time_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn
      (I := I_half n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
      (I := I_half n) (M := M) D G.metric)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular)
    (u v : SmoothScalarDirichlet q) :
    ContinuousOn (fun t => dirichletEnergy (G.metric t) u v) K := by
  unfold dirichletEnergy
  apply integral_family_cont (I := I_half n) (M := M) hK
  · exact fun x₀ i j => hG.chartGramMatrix_continuousOn hKreg x₀ i j
  · exact WithBoundary.gradient_inner_continuousOn_of_tsupport_subset_interior
      hG hKreg u.smooth v.smooth u.interior_support

theorem dirichletDrift_time_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn
      (I := I_half n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
      (I := I_half n) (M := M) D G.metric)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular)
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (hX : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle (I_half n) M))
      (K ×ˢ (Set.univ : Set M)))
    (u v : SmoothScalarDirichlet q) :
    ContinuousOn (fun t => dirichletDrift (G.metric t) (X t) u v) K := by
  unfold dirichletDrift
  apply integral_family_cont (I := I_half n) (M := M) hK
  · exact fun x₀ i j => hG.chartGramMatrix_continuousOn hKreg x₀ i j
  · have haction := tangentSectionAction_family_continuousOn X hX u.smooth
    have hv : ContinuousOn (fun p : ℝ × M => v.toFun p.2)
        (K ×ˢ (Set.univ : Set M)) :=
      v.smooth.continuous.continuousOn.comp continuousOn_snd
        (fun _ _ => Set.mem_univ _)
    refine (haction.mul hv).congr ?_
    intro p _
    change (G.metric p.1).inner p.2 (X p.1 p.2)
        (gradFun (I := I_half n) (G.metric p.1) u.toFun p.2) * v.toFun p.2 =
      tangentSectionAction (I := I_half n) (X p.1) u.toFun p.2 * v.toFun p.2
    rw [WithBoundary.tangentSectionAction_grad_g_with_boundary_eq_inner
      (I := I_half n) (G.metric p.1) (X p.1) p.2]

theorem dirichletWeakForm_time_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn
      (I := I_half n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
      (I := I_half n) (M := M) D G.metric)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular)
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (hX : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle (I_half n) M))
      (K ×ˢ (Set.univ : Set M)))
    (a : ℝ → ℝ) (ha : ContinuousOn a K)
    (u v : SmoothScalarDirichlet q) :
    ContinuousOn
      (fun t => dirichletWeakForm (G.metric t) (X t) (a t) u v) K := by
  have henergy := dirichletEnergy_time_cont hG hK hKreg u v
  have hdrift := dirichletDrift_time_cont hG hK hKreg X hX u v
  have hmass : ContinuousOn (fun t => dirichletMass (G.metric t) u v) K :=
    dirichletMass_time_cont G.metric hK
      (fun x₀ i j => hG.chartGramMatrix_continuousOn hKreg x₀ i j) u v
  unfold dirichletWeakForm
  refine ((henergy.neg.add hdrift).sub (ha.mul hmass)).congr ?_
  intro t _
  rfl

section Finite

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

def dirichletFinMass
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => dirichletMass h (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, dirichletMass_add_left])
    (fun c u v => by simp only [map_smul, dirichletMass_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, dirichletMass_add_right])
    (fun c u v => by
      simp only [map_smul, dirichletMass_smul_right, smul_eq_mul])).toContinuousBilinearMap

@[simp] theorem dirichletFinMass_apply
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) (u v : V) :
    dirichletFinMass h J u v = dirichletMass h (J u) (J v) := rfl

def dirichletFinEnergy
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => dirichletEnergy h (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, dirichletEnergy_add_left])
    (fun c u v => by simp only [map_smul, dirichletEnergy_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, dirichletEnergy_add_right])
    (fun c u v => by
      simp only [map_smul, dirichletEnergy_smul_right, smul_eq_mul])).toContinuousBilinearMap

@[simp] theorem dirichletFinEnergy_apply
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) (u v : V) :
    dirichletFinEnergy h J u v = dirichletEnergy h (J u) (J v) := rfl

theorem dirichletFinEnergy_self_nonneg
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) (u : V) :
    0 ≤ dirichletFinEnergy h J u u := by
  rw [dirichletFinEnergy_apply]
  exact dirichletEnergy_self_nonneg h (J u)

def dirichletFinDrift
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (X : Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => dirichletDrift h X (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, dirichletDrift_add_left])
    (fun c u v => by simp only [map_smul, dirichletDrift_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, dirichletDrift_add_right])
    (fun c u v => by
      simp only [map_smul, dirichletDrift_smul_right, smul_eq_mul])).toContinuousBilinearMap

@[simp] theorem dirichletFinDrift_apply
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (X : Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) (u v : V) :
    dirichletFinDrift h X J u v = dirichletDrift h X (J u) (J v) := rfl

def dirichletFinWeakForm
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (X : Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (a : ℝ) (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ
    (fun u v => dirichletWeakForm h X a (J u) (J v))
    (fun u₁ u₂ v => by simp only [map_add, dirichletWeakForm_add_left])
    (fun c u v => by simp only [map_smul, dirichletWeakForm_smul_left, smul_eq_mul])
    (fun u v₁ v₂ => by simp only [map_add, dirichletWeakForm_add_right])
    (fun c u v => by
      simp only [map_smul, dirichletWeakForm_smul_right, smul_eq_mul])).toContinuousBilinearMap

@[simp] theorem dirichletFinWeakForm_apply
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (X : Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (a : ℝ) (J : V →ₗ[ℝ] SmoothScalarDirichlet q) (u v : V) :
    dirichletFinWeakForm h X a J u v =
      dirichletWeakForm h X a (J u) (J v) := rfl

theorem dirichletFinWeakForm_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn
      (I := I_half n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
      (I := I_half n) (M := M) D G.metric)
    {K : Set ℝ} (hK : IsCompact K) (hKreg : K ⊆ D.regular)
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (hX : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle (I_half n) M))
      (K ×ˢ (Set.univ : Set M)))
    (a : ℝ → ℝ) (ha : ContinuousOn a K)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    ContinuousOn
      (fun t => dirichletFinWeakForm (G.metric t) (X t) (a t) J) K := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro v
  simpa only [dirichletFinWeakForm_apply] using
    dirichletWeakForm_time_cont hG hK hKreg X hX a ha (J u) (J v)

theorem dirichletFinMass_cont
    {q : SmoothRiemannianMetric (I_half n) M}
    (g : ℝ → SmoothRiemannianMetric (I_half n) M)
    {K : Set ℝ} (hK : IsCompact K)
    (hcont : ∀ (x₀ : M)
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), ContinuousOn
      (fun p : ℝ × M => chartGramMatrix (I := I_half n) (g p.1) x₀ p.2 i j)
      (K ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (I_half n)) x₀).baseSet))
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q) :
    ContinuousOn (fun t => dirichletFinMass (g t) J) K := by
  rw [continuousOn_clm_apply]
  intro u
  rw [continuousOn_clm_apply]
  intro v
  simpa only [dirichletFinMass_apply] using
    dirichletMass_time_cont g hK hcont (J u) (J v)

theorem dirichletFinMass_lower
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_half n) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I_half n) (M := M) h)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q)
    (horth : ∀ u : V, dirichletMass q (J u) (J u) = ‖u‖ ^ 2)
    (u : V) :
    C.toReal⁻¹ * ‖u‖ * ‖u‖ ≤ dirichletFinMass h J u u := by
  have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  have hrev := dirichletMass_self_rev h C hC0 hCtop hvol (J u)
  rw [horth u] at hrev
  calc
    C.toReal⁻¹ * ‖u‖ * ‖u‖ = C.toReal⁻¹ * ‖u‖ ^ 2 := by ring
    _ ≤ dirichletMass h (J u) (J u) := (inv_mul_le_iff₀ hCr).2 hrev
    _ = dirichletFinMass h J u u := by rw [dirichletFinMass_apply]

end Finite

section FiniteFamily

variable {ι : Type*} [Fintype ι]

def dirichletFinIncl
    {q : SmoothRiemannianMetric (I_half n) M}
    (φ : ι → SmoothScalarDirichlet q) :
    EuclideanSpace ℝ ι →ₗ[ℝ] SmoothScalarDirichlet q := by
  classical
  exact
    { toFun := fun u => ∑ i, u i • φ i
      map_add' := fun u v => by
        simp only [WithLp.ofLp_add, Pi.add_apply, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply] }

omit [T2Space M] [CompactSpace M] in
@[simp] theorem dirichletFinIncl_apply
    {q : SmoothRiemannianMetric (I_half n) M}
    (φ : ι → SmoothScalarDirichlet q) (u : EuclideanSpace ℝ ι) :
    dirichletFinIncl φ u = ∑ i, u i • φ i := rfl

theorem dirichletFinIncl_orth
    {q : SmoothRiemannianMetric (I_half n) M}
    (φ : ι → SmoothScalarDirichlet q)
    (hφ : Orthonormal ℝ (fun i => smoothToLpDirichlet q (φ i)))
    (u : EuclideanSpace ℝ ι) :
    dirichletMass q (dirichletFinIncl φ u) (dirichletFinIncl φ u) = ‖u‖ ^ 2 := by
  rw [show dirichletMass q (dirichletFinIncl φ u) (dirichletFinIncl φ u) =
      ‖smoothToLpDirichlet q (dirichletFinIncl φ u)‖ ^ 2 from
    (dirichletFinIncl φ u).norm_smoothToLp_sq.symm]
  rw [← real_inner_self_eq_norm_sq]
  rw [dirichletFinIncl_apply]
  simp only [map_sum, map_smul]
  rw [hφ.inner_sum (fun i => u i) (fun i => u i) Finset.univ]
  simp only [RCLike.conj_to_real]
  rw [EuclideanSpace.norm_sq_eq]
  congr 1
  funext i
  rw [Real.norm_eq_abs, sq_abs]
  ring

end FiniteFamily

section SmoothBasisFiniteFamily

variable {q : SmoothRiemannianMetric (I_half n) M}

noncomputable def smoothDirichletBasisFinIncl
    (s : Finset (SmoothDirichletBasisIndex q)) :
    EuclideanSpace ℝ s →ₗ[ℝ] SmoothScalarDirichlet q :=
  dirichletFinIncl (fun i : s => smoothDirichletBasisFunction q i)

noncomputable def smoothDirichletBasisCoordinates
    (s : Finset (SmoothDirichletBasisIndex q))
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) q)) :
    EuclideanSpace ℝ s :=
  WithLp.toLp 2 (fun i : s => (smoothDirichletHilbertBasis q).repr f i)

@[simp] theorem smoothDirichletBasisFinIncl_apply
    (s : Finset (SmoothDirichletBasisIndex q)) (u : EuclideanSpace ℝ s) :
    smoothDirichletBasisFinIncl s u =
      ∑ i, u i • smoothDirichletBasisFunction q i := rfl

theorem dirichletMass_smoothDirichletBasisFinIncl
    (s : Finset (SmoothDirichletBasisIndex q)) (u : EuclideanSpace ℝ s) :
    dirichletMass q (smoothDirichletBasisFinIncl s u)
        (smoothDirichletBasisFinIncl s u) = ‖u‖ ^ 2 := by
  apply dirichletFinIncl_orth
  change Orthonormal ℝ
    ((fun i => smoothToLpDirichlet q (smoothDirichletBasisFunction q i)) ∘
      ((↑) : s → SmoothDirichletBasisIndex q))
  exact (smoothDirichletBasisFunction_orthonormal q).comp
    ((↑) : s → SmoothDirichletBasisIndex q) Subtype.val_injective

theorem smoothDirichletBasisFinIncl_coordinates
    (m : ℕ)
    (f : Lp ℝ 2 (riemannianVolumeMeasure (I := I_half n) (M := M) q)) :
    smoothDirichletBasisFinIncl (smoothDirichletBasisFinset q m)
        (smoothDirichletBasisCoordinates (smoothDirichletBasisFinset q m) f) =
      smoothDirichletBasisApproximation q m f := by
  rw [smoothDirichletBasisFinIncl_apply]
  unfold smoothDirichletBasisApproximation
  simp only [smoothDirichletBasisCoordinates, PiLp.toLp_apply]
  exact Finset.sum_attach (smoothDirichletBasisFinset q m)
    (fun i => (smoothDirichletHilbertBasis q).repr f i •
      smoothDirichletBasisFunction q i)

end SmoothBasisFiniteFamily

section FiniteHilbert

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] [FiniteDimensional ℝ V]

omit [CompleteSpace V] in
theorem dirichletFinMass_coercive
    {q : SmoothRiemannianMetric (I_half n) M}
    (h : SmoothRiemannianMetric (I_half n) M)
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : riemannianVolumeMeasure (I := I_half n) (M := M) q ≤
      C • riemannianVolumeMeasure (I := I_half n) (M := M) h)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q)
    (horth : ∀ u : V, dirichletMass q (J u) (J u) = ‖u‖ ^ 2) :
    IsCoercive (dirichletFinMass h J) := by
  refine ⟨C.toReal⁻¹, inv_pos.mpr (ENNReal.toReal_pos hC0 hCtop), ?_⟩
  exact dirichletFinMass_lower h C hC0 hCtop hvol J horth

theorem dirichletFin_exists
    {q : SmoothRiemannianMetric (I_half n) M}
    (g : ℝ → SmoothRiemannianMetric (I_half n) M)
    {T : ℝ} (hT : 0 < T)
    (hcont : ∀ (x₀ : M)
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), ContinuousOn
      (fun p : ℝ × M => chartGramMatrix (I := I_half n) (g p.1) x₀ p.2 i j)
      (Icc (0 : ℝ) T ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (I_half n)) x₀).baseSet))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := I_half n) (M := M) q ≤
        C • riemannianVolumeMeasure (I := I_half n) (M := M) (g t))
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q)
    (horth : ∀ u : V, dirichletMass q (J u) (J u) = ‖u‖ ^ 2)
    (resid : ℝ → V → (V →L[ℝ] ℝ)) {A : ℝ} {L : ℝ≥0}
    (hA : 0 ≤ A)
    (hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t))
    (hres_cont : ∀ v : V, ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T))
    (haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ A + (L : ℝ) * ‖v‖)
    (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((dirichletFinMass_coercive (g t) C hC0 hCtop
              (hvol t ⟨ht.1, le_of_lt ht.2⟩) J horth).sharpCLM
            (resid t (γ t)))
          (Ici (0 : ℝ)) t := by
  have hCr : 0 < C.toReal := ENNReal.toReal_pos hC0 hCtop
  let mass : ℝ → V →L[ℝ] V →L[ℝ] ℝ := fun t => dirichletFinMass (g t) J
  have hmass : ContinuousOn mass (Icc (0 : ℝ) T) :=
    dirichletFinMass_cont g isCompact_Icc hcont J
  have hcoer : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      C.toReal⁻¹ * ‖v‖ * ‖v‖ ≤ mass t v v := by
    intro t ht v
    exact dirichletFinMass_lower (g t) C hC0 hCtop (hvol t ht) J horth v
  simpa only [mass] using
    (DifferentialGeometry.Analysis.ODE.coerciveMassODE_exists
      (mass := mass) (resid := resid) hT (inv_pos.mpr hCr)
      hA hmass hcoer hlip hres_cont haff v₀)

theorem dirichletFinWeakForm_exists
    {q : SmoothRiemannianMetric (I_half n) M}
    (g : ℝ → SmoothRiemannianMetric (I_half n) M)
    {T : ℝ} (hT : 0 < T)
    (hcont : ∀ (x₀ : M)
      (i j : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))), ContinuousOn
      (fun p : ℝ × M => chartGramMatrix (I := I_half n) (g p.1) x₀ p.2 i j)
      (Icc (0 : ℝ) T ×ˢ (trivializationAt (EuclideanSpace ℝ (Fin n))
        (TangentSpace (I_half n)) x₀).baseSet))
    (C : ℝ≥0∞) (hC0 : C ≠ 0) (hCtop : C ≠ ⊤)
    (hvol : ∀ t ∈ Icc (0 : ℝ) T,
      riemannianVolumeMeasure (I := I_half n) (M := M) q ≤
        C • riemannianVolumeMeasure (I := I_half n) (M := M) (g t))
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q)
    (horth : ∀ u : V, dirichletMass q (J u) (J u) = ‖u‖ ^ 2)
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (a : ℝ → ℝ)
    (hweak : ContinuousOn
      (fun t => dirichletFinWeakForm (g t) (X t) (a t) J)
      (Icc (0 : ℝ) T))
    (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        HasDerivWithinAt γ
          ((dirichletFinMass_coercive (g t) C hC0 hCtop
              (hvol t ⟨ht.1, le_of_lt ht.2⟩) J horth).sharpCLM
          (dirichletFinWeakForm (g t) (X t) (a t) J (γ t)))
          (Ici (0 : ℝ)) t := by
  let _ : SeminormedAddCommGroup (V →L[ℝ] V →L[ℝ] ℝ) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let B : ℝ → V →L[ℝ] V →L[ℝ] ℝ :=
    fun t => dirichletFinWeakForm (g t) (X t) (a t) J
  let resid : ℝ → V → (V →L[ℝ] ℝ) := fun t v => B t v
  have hB : ContinuousOn B (Icc (0 : ℝ) T) := hweak
  have hnorm : ContinuousOn (fun t => ‖B t‖) (Icc (0 : ℝ) T) := hB.norm
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image hnorm
  let L : ℝ≥0 := ⟨max C₀ 0, le_max_right C₀ 0⟩
  have hbound : ∀ t ∈ Icc (0 : ℝ) T, ‖B t‖ ≤ (L : ℝ) := by
    intro t ht
    exact (hC₀ ⟨t, ht, rfl⟩).trans (le_max_left C₀ 0)
  have hlip : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (resid t) := by
    intro t ht
    exact (B t).lipschitzWith.weaken (by
      exact_mod_cast hbound t ht)
  have htime : ∀ v : V, ContinuousOn (fun t => resid t v) (Icc (0 : ℝ) T) := by
    intro v
    exact hB.clm_apply continuousOn_const
  have haff : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ (L : ℝ) * ‖v‖ := by
    intro t ht v
    exact (B t).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg v))
  have haff' : ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      ‖resid t v‖ ≤ 0 + (L : ℝ) * ‖v‖ := by
    simpa only [zero_add] using haff
  simpa only [resid, B, zero_add] using
    (dirichletFin_exists g hT hcont C hC0 hCtop hvol J horth resid
      (A := 0) (L := L) le_rfl hlip htime haff' v₀)

theorem dirichletGalerkin_solution_exists
    {q : SmoothRiemannianMetric (I_half n) M}
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {G : DifferentialGeometry.Geometry.Curvature.MetricConnectionFamilyOn
      (I := I_half n) (M := M) D}
    (hG : DifferentialGeometry.Geometry.Curvature.MetricFamilySmoothOn
      (I := I_half n) (M := M) D G.metric)
    {T : ℝ} (hT : 0 < T) (hreg : Icc (0 : ℝ) T ⊆ D.regular)
    (J : V →ₗ[ℝ] SmoothScalarDirichlet q)
    (horth : ∀ u : V, dirichletMass q (J u) (J u) = ‖u‖ ^ 2)
    (X : ℝ → Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
      (TangentSpace (I_half n) : M → Type _)⟯)
    (hX : ContinuousOn
      (fun p : ℝ × M =>
        (TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) p.2 (X p.1 p.2) :
          TangentBundle (I_half n) M))
      (Icc (0 : ℝ) T ×ˢ (Set.univ : Set M)))
    (a : ℝ → ℝ) (ha : ContinuousOn a (Icc (0 : ℝ) T))
    (v₀ : V) :
    ∃ γ : ℝ → V, γ 0 = v₀ ∧ ContinuousOn γ (Icc (0 : ℝ) T) ∧
      ∀ t, (ht : t ∈ Ico (0 : ℝ) T) →
        ∃ v : V, HasDerivWithinAt γ v (Ici (0 : ℝ)) t ∧
          dirichletFinMass (G.metric t) J v =
            dirichletFinWeakForm (G.metric t) (X t) (a t) J (γ t) := by
  let hgram := fun x₀ i j => hG.chartGramMatrix_continuousOn hreg x₀ i j
  obtain ⟨C, hC0, hCtop, hvol⟩ :=
    volume_uniform_equiv (I := I_half n) (M := M) q G.metric
      isCompact_Icc hgram
  have hweak := dirichletFinWeakForm_cont hG isCompact_Icc hreg X hX a ha J
  obtain ⟨γ, hγ0, hγcont, hγderiv⟩ :=
    dirichletFinWeakForm_exists G.metric hT hgram C hC0 hCtop
      (fun t ht => (hvol t ht).2) J horth X a hweak v₀
  refine ⟨γ, hγ0, hγcont, ?_⟩
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) T := ⟨ht.1, le_of_lt ht.2⟩
  let hco := dirichletFinMass_coercive (G.metric t) C hC0 hCtop
    (hvol t ht').2 J horth
  let v := hco.sharpCLM
    (dirichletFinWeakForm (G.metric t) (X t) (a t) J (γ t))
  refine ⟨v, ?_, ?_⟩
  · simpa only [v, hco] using hγderiv t ht
  · simpa only [v, hco, IsCoercive.sharpCLM_apply] using
      hco.apply_sharp
        (dirichletFinWeakForm (G.metric t) (X t) (a t) J (γ t))

end FiniteHilbert

end DifferentialGeometry.Analysis.Parabolic.Dirichlet

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/Dirichlet/Galerkin.lean ======
