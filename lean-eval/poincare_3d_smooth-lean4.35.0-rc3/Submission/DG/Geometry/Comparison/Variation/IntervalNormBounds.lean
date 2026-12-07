-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Calculus/Cutoff/IntervalCutoffEstimate.lean, DifferentialGeometry/Geometry/Comparison/Variation/TailNormBounds.lean, DifferentialGeometry/Geometry/Comparison/Variation/IntervalNormBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Submission.DG.Geometry.Comparison.Variation.ExponentialTail
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Comparison.Variation.FirstVariation.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Calculus/Cutoff/IntervalCutoffEstimate.lean ======
section


noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace DifferentialGeometry.Analysis

private theorem exists_bound_deriv_smoothTransition :
    ∃ D : ℝ, 0 < D ∧ ∀ t, |deriv Real.smoothTransition t| ≤ D := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : Continuous (deriv Real.smoothTransition) := hc.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn : ContinuousOn (deriv Real.smoothTransition) (Icc (0 : ℝ) 1))
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro t
  by_cases hlo : t < 0
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds hlo] with s hs
      exact Real.smoothTransition.zero_of_nonpos hs.le
    rw [heq.deriv_eq, deriv_const, abs_zero]
    exact (zero_le_one.trans (le_max_right _ _))
  by_cases hhi : 1 < t
  · have heq : Real.smoothTransition =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds hhi] with s hs
      exact Real.smoothTransition.one_of_one_le hs.le
    rw [heq.deriv_eq, deriv_const, abs_zero]
    exact (zero_le_one.trans (le_max_right _ _))
  exact (show |deriv Real.smoothTransition t| ≤ D from
    hD t ⟨le_of_not_gt hlo, le_of_not_gt hhi⟩).trans (le_max_left _ _)

theorem exists_uniform_smooth_interval_step :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), a < b →
      ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ Monotone β ∧
        (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
        (∀ t, t ≤ a → β t = 0) ∧ (∀ t, b ≤ t → β t = 1) ∧
        ∀ t, |deriv β t| ≤ C / (b - a) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_deriv_smoothTransition
  refine ⟨C, hC, ?_⟩
  intro a b hab
  have hwidth : 0 < b - a := sub_pos.mpr hab
  let β : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - a) / (b - a))
  have hs : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const (b - a))
  refine ⟨β, hs, ?_, fun t ↦ ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, ?_, ?_, ?_⟩
  · intro s t hst
    exact Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (sub_le_sub_right hst a) hwidth.le)
  · intro t ht
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hwidth.le)
  · intro t ht
    exact Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hwidth).mpr (by linarith only [ht]))
  · intro t
    have hd := (((show ContDiff ℝ ∞ Real.smoothTransition from
      Real.smoothTransition.contDiff).differentiable (by simp) _).hasDerivAt).comp t
      (((hasDerivAt_id t).sub_const a).div_const (b - a))
    have heq : deriv β t =
        deriv Real.smoothTransition ((t - a) / (b - a)) * (1 / (b - a)) := hd.deriv
    rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hwidth)]
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul_of_nonneg_right (hbound ((t - a) / (b - a))) (inv_nonneg.mpr hwidth.le)

theorem exists_uniform_smooth_interval_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b η : ℝ), 0 < η →
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧ tsupport χ ⊆ Icc a b ∧
        (∀ t ∈ Icc (a + η) (b - η), χ t = 1) ∧
        ∀ t, |deriv χ t| ≤ C / η := by
  obtain ⟨D, hD, hbound⟩ := exists_bound_deriv_smoothTransition
  refine ⟨2 * D, by positivity, ?_⟩
  intro a b η hη
  let l : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - a) / η)
  let r : ℝ → ℝ := fun t ↦ Real.smoothTransition ((b - t) / η)
  let χ : ℝ → ℝ := fun t ↦ l t * r t
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const η)
  have hr : ContDiff ℝ ∞ r := Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const η)
  have hlb (t : ℝ) : 0 ≤ l t ∧ l t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hrb (t : ℝ) : 0 ≤ r t ∧ r t ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨χ, hl.mul hr, fun t ↦ ⟨mul_nonneg (hlb t).1 (hrb t).1,
    (mul_le_of_le_one_left (hrb t).1 (hlb t).2).trans (hrb t).2⟩, ?_, ?_, ?_⟩
  · apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hout
    have hz : χ t = 0 := by
      rcases not_and_or.mp hout with hlo | hhi
      · have he : l t = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        exact mul_eq_zero_of_left he _
      · have he : r t = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)
        exact mul_eq_zero_of_right _ he
    exact ht hz
  · intro t ht
    have he₁ : l t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hη).mpr (by linarith [ht.1]))
    have he₂ : r t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hη).mpr (by linarith [ht.2]))
    simp only [χ, he₁, he₂, one_mul]
  · intro t
    have hd (s : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition s) s :=
      ((show ContDiff ℝ ∞ Real.smoothTransition from
        Real.smoothTransition.contDiff).differentiable (by simp) s).hasDerivAt
    have hdl := (hd ((t - a) / η)).comp t (((hasDerivAt_id t).sub_const a).div_const η)
    have hdr := (hd ((b - t) / η)).comp t (((hasDerivAt_id t).const_sub b).div_const η)
    have he : HasDerivAt χ
        (deriv Real.smoothTransition ((t - a) / η) * (1 / η) * r t +
          l t * (deriv Real.smoothTransition ((b - t) / η) * (-1 / η))) t := hdl.mul hdr
    rw [he.deriv]
    have h₁ := hbound ((t - a) / η)
    have h₂ := hbound ((b - t) / η)
    calc
      _ ≤ |deriv Real.smoothTransition ((t - a) / η)| * (1 / η) * r t +
          l t * (|deriv Real.smoothTransition ((b - t) / η)| * (1 / η)) := by
        simpa only [abs_mul, abs_div, abs_one, abs_neg, abs_of_pos hη,
          abs_of_nonneg (hlb t).1, abs_of_nonneg (hrb t).1] using
          abs_add_le (deriv Real.smoothTransition ((t - a) / η) * (1 / η) * r t)
            (l t * (deriv Real.smoothTransition ((b - t) / η) * (-1 / η)))
      _ ≤ D * (1 / η) + D * (1 / η) := add_le_add
        ((mul_le_of_le_one_right (by positivity) (hrb t).2).trans
          (mul_le_mul_of_nonneg_right h₁ (by positivity)))
        ((mul_le_of_le_one_left (by positivity) (hlb t).2).trans
          (mul_le_mul_of_nonneg_right h₂ (by positivity)))
      _ = 2 * D / η := by ring

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Calculus/Cutoff/IntervalCutoffEstimate.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/TailNormBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Bundle Filter Set
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped ContDiff Manifold Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
private theorem variation_velocity_mul_parameter
    (f : ℝ → ℝ → M) (hf : IsSmoothVariation (I := I) f) (a t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f (a * u) t) 0 (1 : ℝ) : E) =
      a • (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ) : E) := by
  have hcurve : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (fun u ↦ f u t) :=
    hf.comp (contMDiff_id.prodMk contMDiff_const)
  let A : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) →L[ℝ]
      TangentSpace 𝓘(ℝ, ℝ) (a * 0) :=
    modelLinearMapToTangent
      (x := (0 : ℝ)) (y := a * 0) (A := a • ContinuousLinearMap.id ℝ ℝ)
  have hscale : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun u : ℝ ↦ a * u) 0 A :=
    HasFDerivAt.hasMFDerivAt_model ((hasFDerivAt_id (0 : ℝ)).const_mul a)
  have hcomp := (hcurve.mdifferentiableAt (by norm_num)).hasMFDerivAt.comp 0 hscale
  have hmodel := congrArg tangentLinearMapToModel hcomp.mfderiv
  rw [tangentLinearMapToModel_comp] at hmodel
  have hA : tangentLinearMapToModel A = a • ContinuousLinearMap.id ℝ ℝ :=
    tangentLinearMapToModel_modelLinearMapToTangent
  rw [hA] at hmodel
  have happ := congrArg (fun L : ℝ →L[ℝ] E ↦ L 1) hmodel
  have hraw :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f (a * u) t) 0 (1 : ℝ) : E) =
        a • (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) (a * 0) (1 : ℝ) : E) := by
    simp only [tangentLinearMapToModel_apply,
      tangentSpaceModelContinuousLinearEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_symm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      Function.comp_apply, smul_apply, map_smul] at happ
    exact happ
  have hpoint :
      (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) (a * 0) (1 : ℝ) : E) =
        (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ) : E) :=
    congrArg (fun x : ℝ ↦ (mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) x (1 : ℝ) : E))
      (mul_zero a)
  exact hraw.trans (congrArg (fun z : E ↦ a • z) hpoint)

theorem exists_uniform_smooth_tail_variation_with_geodesic_endpoint_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M)
      (gamma beta : ℝ → M) (L : ℝ), 0 < L →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma →
      IsGeodesicAt (I := I) g beta 0 → beta 0 = gamma L →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        (∀ t ∈ Icc (0 : ℝ) L, f 0 =ᶠ[𝓝 t] gamma) ∧
        (∀ u, f u =ᶠ[𝓝 (0 : ℝ)] gamma) ∧
        (fun u ↦ f u L) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 (0 : ℝ)] 0 ∧ chi L = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc (0 : ℝ) L, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 L) (V L) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc (0 : ℝ) L,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc (0 : ℝ) L, Y t = (chi t * (t / L)) • V t) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * (t / L) + chi t / L) • V t) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / L * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨D, hD, hstep⟩ := DifferentialGeometry.Analysis.exists_uniform_smooth_interval_step
  refine ⟨4 * D + 1, by positivity, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ g gamma beta L hL hgamma hbeta hbeta0
  obtain ⟨chi, hchi, _hchiMono, hchiRange, hchiZero, hchiOne, hchiDeriv⟩ :=
    hstep (L / 4) (L / 2) (by linarith)
  have hchiL : chi L = 1 := hchiOne L (by linarith)
  have hchiGerm : chi =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds (by positivity : (0 : ℝ) < L / 4)] with t ht
    exact hchiZero t ht.le
  have hchiBound (t : ℝ) : |chi t| ≤ 1 := by
    rw [abs_of_nonneg (hchiRange t).1]
    exact (hchiRange t).2
  have hchiDerivBound (t : ℝ) : |deriv chi t| ≤ 4 * D / L := by
    have heq : D / (L / 2 - L / 4) = 4 * D / L := by
      rw [show L / 2 - L / 4 = L / 4 by ring,
        div_div_eq_mul_div, mul_comm D 4]
    exact (hchiDeriv t).trans_eq heq
  let v : TangentSpace I (gamma L) := mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)
  obtain ⟨Gamma, V, hVtotal, hGamma, hGammaGerm, hterminalV,
      _hVdiff, hVpar, hVnorm, W, hWtotal, hWradial, hWcov,
      K, hKcompact, hWmem⟩ :=
    exists_smooth_parallel_field_with_terminal g gamma hgamma L hL v
  obtain ⟨_eta, f0, _hetaSmooth, _hetaId, _hetaBound, hf0, hfcentral,
      hfField, _hfFix, hfTerminal⟩ :=
    exists_clamped_geodesic_variation_on_compactCarrier
      g Gamma (fun t ↦ (W t : E)) L univ K hWtotal hKcompact
      (fun t _ ↦ hWmem t) (mem_univ L)
  have hWL : (W L : E) = (v : E) := by
    rw [hWradial L ⟨hL.le, le_rfl⟩]
    have hVL : (V L : E) = (v : E) :=
      congrArg (fun q : TangentBundle I M ↦ q.snd) hterminalV
    simpa [hL.ne'] using hVL
  have hbetaGamma : beta 0 = Gamma L :=
    hbeta0.trans (hGamma L ⟨hL.le, le_rfl⟩).symm
  obtain ⟨B, hBproj, hBint, hB0⟩ :=
    exists_centered_lift_of_isGeodesicAt g beta (Gamma L) (W L)
      hbeta hbetaGamma hWL.symm
  have hterminal : (fun u ↦ f0 u L) =ᶠ[𝓝 (0 : ℝ)] beta :=
    hfTerminal beta B hBproj hBint hB0
  let f : ℝ → ℝ → M := fun u t ↦ f0 (chi t * u) t
  let Y : ∀ t, TangentSpace I (f 0 t) :=
    fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
  have hf : IsSmoothVariation (I := I) f := by
    have hchiM : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (8 : ℕ) chi :=
      hchi.contMDiff.of_le (by
        change ((8 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
        exact WithTop.coe_le_coe.mpr le_top)
    exact hf0.comp (((hchiM.comp contMDiff_snd).mul contMDiff_fst).prodMk contMDiff_snd)
  have hcentral : f 0 = Gamma := by
    funext t
    simp only [f, mul_zero, hfcentral]
  have hY (t : ℝ) : (Y t : E) = chi t • (W t : E) := by
    exact (variation_velocity_mul_parameter (I := I) f0 hf0 (chi t) t).trans
      (congrArg (fun z : E ↦ chi t • z) (hfField t (mem_univ t)))
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      g.inner (Gamma t) (V t) (V t) =
        g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) := by
    exact (hVnorm t ht).trans
      (congrArg (fun x : M ↦ g.inner x (v : E) (v : E)) hbeta0.symm)
  have hcov (t : ℝ) (ht : t ∈ Icc (0 : ℝ) L) :
      (covDerivAlong (I := I) g (f 0) Y t : E) =
        (deriv chi t * (t / L) + chi t / L) • (V t : E) := by
    have htransport := covDerivAlong_congr_curve (I := I) (t := t) g
      (γ := f 0) (γ' := Gamma) Y (fun s ↦ chi s • W s)
      (Filter.Eventually.of_forall fun s ↦ congrFun hcentral s)
      (Filter.Eventually.of_forall hY)
    have hWdiff := chartRepAt_differentiableAt_of_total_contMDiffAt (I := I)
      (gamma := Gamma) (V := W) (t := t)
      (hWtotal.contMDiffAt.of_le (by norm_num : (2 : ℕ∞ω) ≤ 8))
    rw [htransport, covDerivAlong_smulFun g Gamma chi W t
      (hchi.differentiable (by simp) t) hWdiff,
      hWradial t ht, hWcov t ht, smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  refine ⟨f, hf, ?_, ?_, ?_, chi, hchi, hchiGerm, hchiL, hchiRange,
    (fun t ↦ (V t : E)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hfGamma : f 0 =ᶠ[𝓝 t] Gamma :=
      Filter.Eventually.of_forall fun s ↦ congrFun hcentral s
    exact hfGamma.trans (hGammaGerm t ht)
  · intro u
    filter_upwards [hchiGerm, hGammaGerm 0 ⟨le_rfl, hL.le⟩] with t ht hGt
    simp only [f, ht, Pi.zero_apply, zero_mul, hfcentral, hGt]
  · simpa only [f, hchiL, one_mul] using hterminal
  · have hVbase :
        (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (f 0 t) (V t : E) : TangentBundle I M)) =
        (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
          (Gamma t) (V t) : TangentBundle I M)) := by
      funext t
      apply TotalSpace.ext
      · exact congrFun hcentral t
      · rfl
    rw [hVbase]
    exact hVtotal
  · intro t ht
    have htransport := covDerivAlong_congr_curve (I := I) (t := t) g
      (γ := f 0) (γ' := Gamma) (fun s ↦ (V s : E)) V
      (Filter.Eventually.of_forall fun s ↦ congrFun hcentral s)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    exact htransport.trans (hVpar t ht)
  · apply TotalSpace.ext
    · exact (congrFun hcentral L).trans hbetaGamma.symm
    · have hVL : (V L : E) = (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ) : E) :=
        congrArg (fun q : TangentBundle I M ↦ q.snd) hterminalV
      change HEq (V L : E) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ) : E)
      exact heq_of_eq hVL
  · intro t ht
    rw [congrFun hcentral t]
    exact hnorm t ht
  · intro t ht
    exact (hY t).trans (by
      rw [hWradial t ht, smul_smul]
      rfl)
  · exact hcov
  · intro t ht
    change Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤ _
    rw [hY t, congrFun hcentral t, hWradial t ht, smul_smul,
      sqrt_inner_smul, hnorm t ht]
    have hratio : 0 ≤ t / L ∧ t / L ≤ 1 :=
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
    have hcoef : |chi t * (t / L)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hratio.1]
      exact (mul_le_of_le_one_left hratio.1 (hchiBound t)).trans hratio.2
    exact (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)).trans_eq (one_mul _)
  · intro t ht
    change Real.sqrt (g.inner (f 0 t)
      (covDerivAlong (I := I) g (f 0) Y t)
      (covDerivAlong (I := I) g (f 0) Y t)) ≤ _
    rw [hcov t ht, congrFun hcentral t, sqrt_inner_smul, hnorm t ht]
    have hratio : 0 ≤ t / L ∧ t / L ≤ 1 :=
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
    have hcoef : |deriv chi t * (t / L) + chi t / L| ≤ (4 * D + 1) / L := by
      calc
        _ ≤ |deriv chi t * (t / L)| + |chi t / L| := abs_add_le _ _
        _ = |deriv chi t| * (t / L) + |chi t| / L := by
          rw [abs_mul, abs_of_nonneg hratio.1, abs_div, abs_of_pos hL]
        _ ≤ 4 * D / L + 1 / L := by
          apply add_le_add
          · exact (mul_le_mul (hchiDerivBound t) hratio.2
              hratio.1 (by positivity)).trans_eq (mul_one _)
          · exact div_le_div_of_nonneg_right (hchiBound t) hL.le
        _ = (4 * D + 1) / L := (add_div _ _ _).symm
    exact mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)

theorem exists_smooth_tail_variation_with_geodesic_endpoint_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I M)
      (gamma beta : ℝ → M) (L : ℝ), 0 < L →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma →
      IsGeodesicAt (I := I) g beta 0 → beta 0 = gamma L →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        (∀ t ∈ Icc (0 : ℝ) L, f 0 =ᶠ[𝓝 t] gamma) ∧
        (∀ u, f u =ᶠ[𝓝 (0 : ℝ)] gamma) ∧
        (fun u ↦ f u L) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 (0 : ℝ)] 0 ∧ chi L = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc (0 : ℝ) L, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 L) (V L) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc (0 : ℝ) L,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc (0 : ℝ) L, Y t = (chi t * (t / L)) • V t) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * (t / L) + chi t / L) • V t) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc (0 : ℝ) L,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / L * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_smooth_tail_variation_with_geodesic_endpoint_norm_bounds
  exact ⟨C, hC, hproducer⟩

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/TailNormBounds.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Variation/IntervalNormBounds.lean ======
section



noncomputable section

namespace DifferentialGeometry.Geometry.Riemannian.Variation

open Bundle Filter Set
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open scoped ContDiff Manifold Topology

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem exists_uniform_smooth_interval_variation_with_geodesic_endpoint_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M)
      (gamma beta : ℝ → M) (c b : ℝ), c < b →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma →
      IsGeodesicAt (I := I) g beta 0 → beta 0 = gamma b →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        (∀ t ∈ Icc c b, f 0 =ᶠ[𝓝 t] gamma) ∧
        (∀ u, f u =ᶠ[𝓝 c] gamma) ∧
        (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 c] 0 ∧ chi b = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc c b, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 b) (V b) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc c b,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc c b, Y t = (chi t * ((t - c) / (b - c))) • V t) ∧
        (∀ t ∈ Icc c b,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * ((t - c) / (b - c)) + chi t / (b - c)) • V t) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / (b - c) * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_smooth_tail_variation_with_geodesic_endpoint_norm_bounds
  refine ⟨C, hC, ?_⟩
  intro E _ _ _ H _ I _ M _ _ _ _ g gamma beta c b hcb hgamma hbeta hbeta0
  let delta : ℝ → M := fun t ↦ gamma (c + t)
  have hdelta : ContMDiff 𝓘(ℝ, ℝ) I ∞ delta :=
    hgamma.comp (contMDiff_const.add contMDiff_id)
  have hbetaDelta : beta 0 = delta (b - c) := by
    simpa only [delta, add_sub_cancel] using hbeta0
  obtain ⟨f, hf, hcenter, hfix, hterminal, chi, hchi, hchiGerm, hchiEnd,
      hchiRange, V, hVtotal, hVpar, hVterminal, hVnorm, hY, hDY, hYbound, hDYbound⟩ :=
    hproducer g delta beta (b - c) (sub_pos.mpr hcb) hdelta hbeta hbetaDelta
  let F : ℝ → ℝ → M := fun u t ↦ f u (t - c)
  let Y : ∀ t, TangentSpace I (f 0 t) :=
    fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
  have hcentral : ContMDiff 𝓘(ℝ, ℝ) I (8 : ℕ) (f 0) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hsub (t : ℝ) (ht : t ∈ Icc c b) : t - c ∈ Icc (0 : ℝ) (b - c) := by
    constructor <;> linarith [ht.1, ht.2]
  have hshift (Z : ∀ t, TangentSpace I (f 0 t))
      (hZ : ∀ t, DifferentiableAt ℝ (chartRepAt (I := I) (f 0) Z t) t)
      (t : ℝ) :
      (covDerivAlong (I := I) g (F 0) (fun s ↦ Z (s - c)) t : E) =
        (covDerivAlong (I := I) g (f 0) Z (t - c) : E) := by
    have hd : HasDerivAt (fun s : ℝ ↦ s - c) 1 t := (hasDerivAt_id t).sub_const c
    have hc := covDerivAlong_comp (I := I) g (f 0) Z (fun s ↦ s - c) t
      (hcentral.mdifferentiableAt (by norm_num)) (hZ (t - c)) hd.differentiableAt
    simpa only [F, hd.deriv, one_smul] using hc
  have hVdiff (t : ℝ) : DifferentiableAt ℝ
      (chartRepAt (I := I) (f 0) V t) t :=
    chartRepAt_differentiableAt_of_total_contMDiffAt (I := I)
      (hVtotal.contMDiffAt.of_le (by
        change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
        exact WithTop.coe_le_coe.mpr le_top))
  have hYdiff (t : ℝ) : DifferentiableAt ℝ
      (chartRepAt (I := I) (f 0) Y t) t :=
    variationField_chartRep_differentiableAt (I := I) f hf t
  have hchiShift (t : ℝ) : deriv (fun s ↦ chi (s - c)) t = deriv chi (t - c) := by
    have hd := (hchi.differentiable (by simp) (t - c)).hasDerivAt.comp t
      ((hasDerivAt_id t).sub_const c)
    have hdv := hd.deriv
    simp only [Function.comp_def, id_eq, mul_one] at hdv
    exact hdv
  refine ⟨F, ?_, ?_, ?_, ?_, (fun t ↦ chi (t - c)),
    hchi.comp (contDiff_id.sub contDiff_const), ?_, hchiEnd,
    (fun t ↦ hchiRange (t - c)), (fun t ↦ V (t - c)), ?_, ?_, hVterminal,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact hf.comp (contMDiff_fst.prodMk (contMDiff_snd.sub contMDiff_const))
  · intro t ht
    have heq := (hcenter (t - c) (hsub t ht)).comp_tendsto
      (continuous_id.sub continuous_const).continuousAt
    filter_upwards [heq] with s hs
    change f 0 (s - c) = gamma (c + (s - c)) at hs
    rw [show c + (s - c) = s by ring] at hs
    exact hs
  · intro u
    have heq := (hfix u).comp_tendsto
      (show Tendsto (fun t : ℝ ↦ t - c) (𝓝 c) (𝓝 (0 : ℝ)) from by
        simpa only [id_eq, sub_self] using
          (continuousAt_id.sub_const c : ContinuousAt (fun t : ℝ ↦ t - c) c))
    filter_upwards [heq] with s hs
    change f u (s - c) = gamma (c + (s - c)) at hs
    rw [show c + (s - c) = s by ring] at hs
    exact hs
  · exact hterminal
  · exact hchiGerm.comp_tendsto (by
      simpa only [id_eq, sub_self] using
        (continuousAt_id.sub_const c : ContinuousAt (fun t : ℝ ↦ t - c) c))
  · exact hVtotal.comp (contMDiff_id.sub contMDiff_const)
  · intro t ht
    exact (hshift V hVdiff t).trans (hVpar (t - c) (hsub t ht))
  · intro t ht
    exact hVnorm (t - c) (hsub t ht)
  · intro t ht
    exact hY (t - c) (hsub t ht)
  · intro t ht
    change (covDerivAlong (I := I) g (F 0) (fun s ↦ Y (s - c)) t : E) = _
    rw [hshift Y hYdiff t, hchiShift t]
    exact hDY (t - c) (hsub t ht)
  · intro t ht
    exact hYbound (t - c) (hsub t ht)
  · intro t ht
    change Real.sqrt (g.inner (F 0 t)
      (covDerivAlong (I := I) g (F 0) (fun s ↦ Y (s - c)) t)
      (covDerivAlong (I := I) g (F 0) (fun s ↦ Y (s - c)) t)) ≤ _
    rw [hshift Y hYdiff t]
    exact hDYbound (t - c) (hsub t ht)

theorem exists_smooth_interval_variation_with_geodesic_endpoint_norm_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SmoothRiemannianMetric I M)
      (gamma beta : ℝ → M) (c b : ℝ), c < b →
      ContMDiff 𝓘(ℝ, ℝ) I ∞ gamma →
      IsGeodesicAt (I := I) g beta 0 → beta 0 = gamma b →
      ∃ f : ℝ → ℝ → M,
        IsSmoothVariation (I := I) f ∧
        (∀ t ∈ Icc c b, f 0 =ᶠ[𝓝 t] gamma) ∧
        (∀ u, f u =ᶠ[𝓝 c] gamma) ∧
        (fun u ↦ f u b) =ᶠ[𝓝 (0 : ℝ)] beta ∧
        ∃ chi : ℝ → ℝ, ContDiff ℝ ∞ chi ∧
          chi =ᶠ[𝓝 c] 0 ∧ chi b = 1 ∧
          (∀ t, 0 ≤ chi t ∧ chi t ≤ 1) ∧
        ∃ V : ∀ t, TangentSpace I (f 0 t),
          ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
            (fun t ↦ (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
              (f 0 t) (V t) : TangentBundle I M)) ∧
          (∀ t ∈ Icc c b, covDerivAlong (I := I) g (f 0) V t = 0) ∧
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (f 0 b) (V b) : TangentBundle I M) =
          (TotalSpace.mk' E (E := (TangentSpace I : M → Type _))
            (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)) : TangentBundle I M) ∧
          (∀ t ∈ Icc c b,
            g.inner (f 0 t) (V t) (V t) =
              g.inner (beta 0) (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
                (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))) ∧
        let Y : ∀ t, TangentSpace I (f 0 t) :=
          fun t ↦ mfderiv 𝓘(ℝ, ℝ) I (fun u ↦ f u t) 0 (1 : ℝ)
        (∀ t ∈ Icc c b, Y t = (chi t * ((t - c) / (b - c))) • V t) ∧
        (∀ t ∈ Icc c b,
          covDerivAlong (I := I) g (f 0) Y t =
            (deriv chi t * ((t - c) / (b - c)) + chi t / (b - c)) • V t) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t) (Y t) (Y t)) ≤
            Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) ∧
        (∀ t ∈ Icc c b,
          Real.sqrt (g.inner (f 0 t)
            (covDerivAlong (I := I) g (f 0) Y t)
            (covDerivAlong (I := I) g (f 0) Y t)) ≤
            C / (b - c) * Real.sqrt (g.inner (beta 0)
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ))
              (mfderiv 𝓘(ℝ, ℝ) I beta 0 (1 : ℝ)))) := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uniform_smooth_interval_variation_with_geodesic_endpoint_norm_bounds
  exact ⟨C, hC, hproducer⟩

end DifferentialGeometry.Geometry.Riemannian.Variation

end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Variation/IntervalNormBounds.lean ======
