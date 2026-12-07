-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/ConjugatePoint/MinimizingGeodesic.lean, DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Exponential.lean, DifferentialGeometry/Geometry/Comparison/Volume/Bishop/CompactBall.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.Variation.Radial
import Submission.DG.Geometry.Exponential.MinimizingDomain.Length
import Submission.DG.Geometry.Comparison.Variation.NoConjugatePoints.MinimalGeodesic
import Submission.DG.Geometry.Comparison.Variation.Curve.PathLength
import Submission.DG.Geometry.Comparison.Volume.Bishop.Radial
import Submission.DG.Geometry.Exponential.VolumeDensity
import Submission.DG.Geometry.Metric.Distance.Ball
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Geometry.Comparison.Volume.Segment.Count
import Submission.DG.Geometry.Exponential.Smoothness.Domain
import Submission.DG.Geometry.Comparison.Volume.Bishop.Ball
import Submission.DG.Geometry.Comparison.Volume.Segment.Polar.CompactBall
import Submission.DG.Geometry.Comparison.Volume.Segment.Polar.Pole
import Submission.DG.Geometry.Comparison.Volume.Segment.Polar.Basic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/ConjugatePoint/MinimizingGeodesic.lean ======
section


set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.Geometry.Riemannian.Exponential

open VolumeComparison Variation Geodesic CovariantDerivativeAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem injective_mfderiv_expMap_of_minimising_geodesic
    (g : SmoothRiemannianMetric I M) (p : M) (u : E) {L c : ℝ}
    (hunit : g.inner p u u = 1)
    (hdom : (show TangentSpace I p from L • u) ∈ expDomain (I := I) g p)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = p → η L = expMap (I := I) g p (show TangentSpace I p from L • u) →
      arcLength (I := I) g
        (fun t => expMap (I := I) g p (show TangentSpace I p from t • u)) 0 L ≤
          arcLength (I := I) g η 0 L)
    (hc : c ∈ Ioo (0 : ℝ) L) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (c • u)) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro z hz
  change E at z
  by_contra hzne
  have hL : 0 < L := hc.1.trans hc.2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
  have hcc : c ∈ Icc (0 : ℝ) L := Ioo_subset_Icc_self hc
  let U : Set ℝ := {t | (show TangentSpace I p from t • u) ∈ expDomain (I := I) g p}
  have hU : IsOpen U := by
    have hopen : IsOpen {v : E | (show TangentSpace I p from v) ∈ expDomain (I := I) g p} :=
      isOpen_expDomain (I := I) g p
    exact hopen.preimage (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => u)))
  obtain ⟨η, S, hS, hconn, h0S, hLS, hη⟩ := smul_mem_expDomain_iff.mp hdom
  have hseg : uIcc (0 : ℝ) L ⊆ U := by
    intro t ht
    exact smul_mem_expDomain_iff.mpr
      ⟨η, S, hS, hconn, h0S, hconn.ordConnected.uIcc_subset h0S hLS ht, hη⟩
  have hseg' : Icc (0 : ℝ) L ⊆ U := by
    simpa only [uIcc_of_le hL.le] using hseg
  let γr : ℝ → M := fun t => expMap (I := I) g p (show TangentSpace I p from t • u)
  let Jr := radialJacobiField (I := I) g p u z
  have hJr : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
      (fun t => (TotalSpace.mk' E (γr t) (Jr t) : TangentBundle I M)) U := by
    intro t ht
    exact (contMDiffAt_radialJacobiField (I := I) g p u z ht).contMDiffWithinAt
  obtain ⟨B, hB, hBeq⟩ := hJr.exists_extension_uIcc hU hseg
  let γ : ℝ → M := fun t => (B t).proj
  let J : ∀ t, TangentSpace I (γ t) := fun t => (B t).snd
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ :=
    (Bundle.contMDiff_proj (TangentSpace I)).comp hB
  have hJ : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞
      (fun t => (TotalSpace.mk' E (γ t) (J t) : TangentBundle I M)) := hB
  have hfield t (ht : t ∈ Icc (0 : ℝ) L) :
      (fun r => (TotalSpace.mk' E (γ r) (J r) : TangentBundle I M)) =ᶠ[𝓝 t]
        (fun r => (TotalSpace.mk' E (γr r) (Jr r) : TangentBundle I M)) :=
    hBeq t (by simpa only [uIcc_of_le hL.le] using ht)
  have hγeq t (ht : t ∈ Icc (0 : ℝ) L) : γ =ᶠ[𝓝 t] γr := by
    filter_upwards [hfield t ht] with r hr
    exact congrArg TotalSpace.proj hr
  have hJeq t (ht : t ∈ Icc (0 : ℝ) L) :
      (fun r => (J r : E)) =ᶠ[𝓝 t] (fun r => (Jr r : E)) := by
    filter_upwards [hfield t ht] with r hr
    exact congrArg (fun b : TangentBundle I M => (b.snd : E)) hr
  have hgeo : IsGeodesicOn (I := I) g γ (Icc 0 L) := by
    intro t ht
    exact HasGeodesicEquationAt.congr_of_eventuallyEq_at (hγeq t ht).eq_of_nhds
      (hγeq t ht) (hasGeodesicEquationAt_expMap_smul (I := I) g p u (hseg' ht))
  have hJac t (ht : t ∈ Ioo (0 : ℝ) L) : IsJacobiAt (I := I) g γ J t :=
    (isJacobiAt_radialJacobiField (I := I) g p u z
      (hseg' (Ioo_subset_Icc_self ht))).congr_of_eventuallyEq
        (hfield t (Ioo_subset_Icc_self ht)).symm
  have hγ0 : γ 0 = p := by
    rw [(hγeq 0 h0).eq_of_nhds]
    simp only [γr, zero_smul]
    exact expMap_zero (I := I) g p
  have hvel0 : (curveVelocity (I := I) γ 0 : E) = u :=
    (congrArg (fun A : ℝ →L[ℝ] E => A (1 : ℝ)) (hγeq 0 h0).mfderiv_eq).trans
      (radialCurve_launch_velocity (I := I) g p u)
  have hunit0 : g.inner (γ 0) (curveVelocity (I := I) γ 0)
      (curveVelocity (I := I) γ 0) = 1 := by
    rw [hvel0, hγ0]
    exact hunit
  have hJ0 : J 0 = 0 :=
    (hJeq 0 h0).eq_of_nhds.trans (radialJacobiField_zero (I := I) g p u z)
  have hJc : J c = 0 := by
    let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (c • u)
    have hr : (Jr c : E) = A (c • z) :=
      radialJacobiField_eq_mfderiv_expMap (I := I) g p u z c (hseg' hcc)
    have hz' : A z = 0 := hz
    have hA : A (c • z) = 0 :=
      (A.map_smul c z).trans ((congrArg (fun v : E => c • v) hz').trans (smul_zero c))
    exact (hJeq c hcc).eq_of_nhds.trans (hr.trans hA)
  have hDJ0 : covDerivAlong (I := I) g γ J 0 ≠ 0 := by
    have hD : (covDerivAlong (I := I) g γ J 0 : E) = z :=
      (covDerivAlong_congr_curve (I := I) g J Jr (hγeq 0 h0) (hJeq 0 h0)).trans
        (covDerivAlong_radialJacobiField_zero (I := I) g p u z)
    intro hzero
    exact hzne (hD.symm.trans hzero)
  have hlen : arcLength (I := I) g γ 0 L = arcLength (I := I) g γr 0 L := by
    unfold arcLength
    apply intervalIntegral.integral_congr
    intro t ht
    have hev := hγeq t (by simpa only [uIcc_of_le hL.le] using ht)
    change Real.sqrt (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ))) =
      Real.sqrt (g.inner (γr t) (mfderiv 𝓘(ℝ, ℝ) I γr t (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) I γr t (1 : ℝ)))
    rw [hev.eq_of_nhds, hev.mfderiv_eq]
    rfl
  have hminγ : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 L) →
      η 0 = γ 0 → η L = γ L → arcLength (I := I) g γ 0 L ≤ arcLength (I := I) g η 0 L := by
    intro η hη hη0 hηL
    rw [hlen]
    exact hmin η hη (hη0.trans hγ0)
      (hηL.trans (hγeq L ⟨hL.le, le_rfl⟩).eq_of_nhds)
  exact jacobi_field_ne_zero_of_minimising_geodesic (I := I) g γ J hγ
    hJ.contMDiffOn isOpen_univ (subset_univ _) hgeo hJac hunit0 hminγ hc hJ0 hDJ0 hJc

section ENorm

variable [(y : M) → ENorm (TangentSpace I y)]

theorem injective_mfderiv_expMap_of_le_riemannianEDist
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      riemannianEDist I p (expMap (I := I) g p (show TangentSpace I p from x)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x)) := by
  classical
  have hzero : Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0) := by
    rw [mfderiv_expMap_at_zero (I := I) g p]
    exact Function.injective_id
  by_cases hx0 : x = 0
  · have heq : t • x = (0 : E) := by rw [hx0, smul_zero]
    exact (congrArg (fun y : E => Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) y)) heq).mpr hzero
  by_cases ht0 : t = 0
  · have heq : t • x = (0 : E) := by rw [ht0, zero_smul]
    exact (congrArg (fun y : E => Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) y)) heq).mpr hzero
  let ℓ : ℝ := Real.sqrt (g.inner p x x)
  have hℓ : 0 < ℓ := Real.sqrt_pos.mpr (g.pos p x hx0)
  have hℓne : ℓ ≠ 0 := hℓ.ne'
  let u : E := ℓ⁻¹ • x
  have hunit : g.inner p u u = 1 := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
    change G (ℓ⁻¹ • x) (ℓ⁻¹ • x) = 1
    rw [G.map_smul, _root_.smul_apply, (G x).map_smul]
    simp only [smul_eq_mul]
    have hsq : G x x = ℓ ^ 2 := (Real.sq_sqrt (g.pos p x hx0).le).symm
    rw [hsq]
    field_simp
  have hlu : ℓ • u = x := by
    simp only [u, smul_smul, mul_inv_cancel₀ hℓne, one_smul]
  have hdom : (show TangentSpace I p from ℓ • u) ∈ expDomain (I := I) g p := by
    simpa only [hlu] using! hx
  have hminimal : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 ℓ) →
      η 0 = p → η ℓ = expMap (I := I) g p (show TangentSpace I p from ℓ • u) →
      arcLength (I := I) g
        (fun s => expMap (I := I) g p (show TangentSpace I p from s • u)) 0 ℓ ≤
          arcLength (I := I) g η 0 ℓ := by
    intro η hη hη0 hηℓ
    exact arcLength_expMap_smul_le_of_le_riemannianEDist (I := I) g hEnorm p u hℓ.le hdom
      (by simpa only [hlu] using! hmin) hη hη0 hηℓ
  have hc : t * ℓ ∈ Ioo (0 : ℝ) ℓ := by
    constructor
    · exact mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hℓ
    · simpa only [one_mul] using mul_lt_mul_of_pos_right ht.2 hℓ
  have hinj := injective_mfderiv_expMap_of_minimising_geodesic
    (I := I) g p u hunit hdom hminimal hc
  have heq : (t * ℓ) • u = t • x := by rw [mul_smul, hlu]
  exact (congrArg (fun y : E => Function.Injective (mfderiv 𝓘(ℝ, E) I
    (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) y)) heq).mp hinj

end ENorm

end DifferentialGeometry.Geometry.Riemannian.Exponential
end
-- ====== end DifferentialGeometry/Geometry/Exponential/ConjugatePoint/MinimizingGeodesic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Exponential.lean ======
section


noncomputable section

open Filter Set
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open Exponential Variation CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

theorem paramDensity_expMap_le_mul_hyperbolicDensity
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (q : ℝ) (hq : 0 ≤ q)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p x t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p x t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x ≤
      paramDensity (I := I) g
          (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 *
        hyperbolicDensity (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1) 1 := by
  classical
  by_cases hx0 : x = 0
  · subst x
    have hmetric : g.inner p (0 : E) (0 : E) = 0 := by
      let A : E →L[ℝ] ℝ := g.inner p (0 : E)
      exact A.map_zero
    simp [hmetric, hyperbolicDensity, hyperbolicSn]
  obtain ⟨w₀, hON₀, hperp₀⟩ := exists_perp_pos (I := I) g p x (g.pos p x hx0)
  let w : Fin (Module.finrank ℝ E - 1) → E := fun i => w₀ i
  have hON i j : g.inner p (w i) (w j) = if i = j then 1 else 0 := hON₀ i j
  have hperp i : g.inner p x (w i) = 0 := (g.symm p x (w i)).trans (hperp₀ i)
  have hLI : LinearIndependent ℝ (fun i => (w i : E)) := by
    let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner p
    let Q : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.coeLM ℝ).comp G.toLinearMap
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := Q)
    · rw [LinearMap.isOrthoᵢ_def]
      intro i j hij
      change g.inner p (w i) (w j) = 0
      rw [hON, ite_eq_right hij]
    · intro i
      change g.inner p (w i) (w i) ≠ 0
      rw [hON, ite_eq_left rfl]
      exact one_ne_zero
  have hdom t (ht : t ∈ Ioo (0 : ℝ) 1) :
      (show TangentSpace I p from t • x) ∈ expDomain (I := I) g p :=
    smul_mem_expDomain hx ⟨ht.1.le, ht.2.le⟩
  let γ := radialCurve (I := I) g p x
  let V := fun i => radialJacobiField (I := I) g p x (w i)
  have hG0 : curveGram (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
    ext i j
    exact hON i j
  have hD0 : curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from w i) 0 = 1 := by
    unfold curveDensity
    rw [hG0, Matrix.det_one, Real.sqrt_one]
  have hbound := curveDensity_radialJacobiField_le_mul_hyperbolicDensity
    (I := I) g p x hx0 (fun i => (w i : E)) hLI hperp (Fintype.card_fin _)
    q 1 hq hdom hinj hRic
  simp only [hD0, one_mul] at hbound
  have hx1 : (show TangentSpace I p from (1 : ℝ) • x) ∈ expDomain (I := I) g p := by
    simpa only [one_smul] using! hx
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 1 :=
    ((contMDiffAt_expMap (I := I) g p hx1).comp 1
      (contMDiff_id.smul (contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
        (fun _ : ℝ => x))).contMDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hVdiff i : DifferentiableAt ℝ (chartRepAt (I := I) γ (V i) 1) 1 :=
    differentiableAt_chartRep_radialJacobiField (I := I) g p x (w i)
      hx1
  have hDcont := curveDensity_cont (I := I) (n := 1) le_rfl g γ V 1 hγ hVdiff
  have hmodel := (hyperbolicDen_continuous
    (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1)).continuousAt (x := 1)
  have hendpoint : curveDensity (I := I) g γ V 1 ≤
      hyperbolicDensity (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1) 1 := by
    apply le_of_tendsto_of_tendsto
      (hDcont.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from inf_le_left))
      (hmodel.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from inf_le_left))
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hbound t ht
  rw [paramDensity_expMap_eq_mul_curveDensity_of_orthonormal
    (I := I) g p x hx (fun i => (w i : E)) hON hperp]
  exact mul_le_mul_of_nonneg_left hendpoint (Real.sqrt_nonneg _)

theorem paramDensity_expMap_le_of_ricci_nonneg
    (g : SmoothRiemannianMetric I M) (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hinj : ∀ t ∈ Ioo (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • x)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ricciTensor (I := I) g (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x ≤
      paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 := by
  have h := paramDensity_expMap_le_mul_hyperbolicDensity
    (I := I) g p x hx 0 le_rfl hinj (fun t ht => by simpa using! hRic t ht)
  simpa [hyperbolicDensity, hyperbolicSn] using! h

section ENorm

variable [(y : M) → ENorm (TangentSpace I y)]

theorem paramDensity_expMap_le_mul_hyperbolicDensity_of_le_riemannianEDist
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      Manifold.riemannianEDist I p (expMap (I := I) g p (show TangentSpace I p from x)))
    (q : ℝ) (hq : 0 ≤ q)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p x t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p x t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x ≤
      paramDensity (I := I) g
          (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 *
        hyperbolicDensity (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1) 1 := by
  exact paramDensity_expMap_le_mul_hyperbolicDensity (I := I) g p x hx q hq
    (fun _ ht => injective_mfderiv_expMap_of_le_riemannianEDist
      (I := I) g hEnorm p x hx hmin ⟨ht.1.le, ht.2⟩) hRic

theorem paramDensity_expMap_le_of_ricci_nonneg_of_le_riemannianEDist
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      Manifold.riemannianEDist I p (expMap (I := I) g p (show TangentSpace I p from x)))
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      0 ≤ ricciTensor (I := I) g (radialCurve (I := I) g p x t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
        (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) :
    paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x ≤
      paramDensity (I := I) g
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 := by
  have h := paramDensity_expMap_le_mul_hyperbolicDensity_of_le_riemannianEDist
    (I := I) g hEnorm p x hx hmin 0 le_rfl (fun t ht => by simpa using! hRic t ht)
  simpa [hyperbolicDensity, hyperbolicSn] using! h

end ENorm

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/Exponential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Comparison/Volume/Bishop/CompactBall.lean ======
section


set_option autoImplicit false

noncomputable section

open Bundle Filter Manifold MeasureTheory Set
open scoped ENNReal Manifold Topology

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open DifferentialGeometry.Geometry.Curvature
open Exponential
open NormalCoordinates
open Variation
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private local instance tangentSpaceNormedAddCommGroup
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TangentSpace I y) x

private local instance tangentSpaceInnerProductSpace
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : InnerProductSpace ℝ (TangentSpace I x) :=
  Bundle.instInnerProductSpaceReal (E := fun y : M => TangentSpace I y) x

private local instance tangentSpaceNormedSpace
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) : NormedSpace ℝ (TangentSpace I x) := inferInstance

local notation "F₀" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

omit [SigmaCompactSpace M]
    [T2Space (TangentBundle I M)] in
private lemma antitoneOn_radial_density_ratio_of_minimizing_endpoint
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) (u : E) (q L : ℝ)
    (hq : 0 ≤ q) (hL : 0 < L)
    (hunit : g.inner p u u = 1)
    (hraw : L • u ∈ minimizingDomain (I := I) g p)
    (v : Fin (Module.finrank ℝ E - 1) → E)
    (hON : ∀ i j, g.inner p (v i) (v j) = if i = j then 1 else 0)
    (hperp : ∀ i, g.inner p u (v i) = 0)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) L,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p u t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p u) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p u t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p u) t)) :
    AntitoneOn
      (fun t => curveDensity (I := I) g (radialCurve (I := I) g p u)
          (fun i => radialJacobiField (I := I) g p u (v i)) t /
        hyperbolicDensity q (Module.finrank ℝ E - 1) t)
      (Ioo (0 : ℝ) L) := by
  have hLdom : (show TangentSpace I p from L • u) ∈ expDomain (I := I) g p :=
    minimizingDomain_subset_expDomain (I := I) g p hraw
  have hdom : ∀ t ∈ Icc (0 : ℝ) L,
      (show TangentSpace I p from t • u) ∈ expDomain (I := I) g p := by
    intro t ht
    have hfrac : t / L ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1 hL.le, (div_le_one hL).mpr ht.2⟩
    have hscale := Exponential.smul_mem_expDomain (I := I) (g := g) (p := p)
      (v := show TangentSpace I p from L • u) hLdom hfrac
    change (show TangentSpace I p from (t / L) • (L • u)) ∈
      expDomain (I := I) g p at hscale
    simpa only [smul_smul, div_mul_cancel₀ t hL.ne', one_smul] using hscale
  have hinj (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) L) :
      Function.Injective (mfderiv 𝓘(ℝ, E) I
        (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) (t • u)) := by
    have hfrac : t / L ∈ Ico (0 : ℝ) 1 :=
      ⟨div_nonneg ht.1.le hL.le, (div_lt_one hL).mpr ht.2⟩
    have h := injective_mfderiv_expMap_of_le_riemannianEDist (I := I) g hEnorm
      p (L • u) hLdom hraw.le hfrac
    have heq : ((t / L) • (L • u) : E) = t • u := by
      rw [smul_smul, div_mul_cancel₀ t hL.ne']
    exact (congrArg (fun x : E => Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) x)) heq).mp h
  have hu : u ≠ 0 := by
    intro hzero
    have huT : (show TangentSpace I p from u) = 0 := by
      rw [hzero]
      rfl
    rw [huT, map_zero] at hunit
    norm_num at hunit
  have hsqrt : Real.sqrt (g.inner p u u) = 1 := by
    rw [hunit, Real.sqrt_one]
  simpa only [Fintype.card_fin, hsqrt, mul_one] using
    antitoneOn_curveDensity_radialJacobiField_div_hyperbolicDensity
      (I := I) g p u hu v (by
        simpa only using!
          (linIndep_of_ortho (I := I) g p (fun i => show TangentSpace I p from v i) hON))
      hperp (Fintype.card_fin _)
      q L hq (fun t ht => hdom t ⟨ht.1.le, ht.2.le⟩) hinj hRic

omit [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] in
private lemma euclideanNormalFrame_smul_mem_extendibleMinimizingDomain_inter_gBall_of_le
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (p : M) (A : ℝ)
    (u : Metric.sphere (0 : F₀) 1) {a b : Set.Ioi (0 : ℝ)}
    (hab : a ≤ b)
    (hb : (show E from euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1)) ∈
      extendibleMinimizingDomain (I := I) g p ∩ (show Set E from gBall (I := I) g p A)) :
    (show E from euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1)) ∈
      extendibleMinimizingDomain (I := I) g p ∩ (show Set E from gBall (I := I) g p A) := by
  let L : F₀ ≃L[ℝ] TangentSpace I p := euclideanNormalFrame (I := I) (E := E) g p
  let uT : E := show E from L u.1
  have hunorm : ‖u.1‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using u.2
  have hLa : (show E from L (a.1 • u.1)) = a.1 • uT := by
    exact L.map_smul a.1 u.1
  have hLb : (show E from L (b.1 • u.1)) = b.1 • uT := by
    exact L.map_smul b.1 u.1
  have hbInt : (show E from L (b.1 • u.1)) ∈ extendibleMinimizingDomain (I := I) g p := hb.1
  have hInt : (show E from L (a.1 • u.1)) ∈ extendibleMinimizingDomain (I := I) g p := by
    rw [hLa]
    exact smul_mem_extendibleMinimizingDomain_of_pos_of_le (I := I) g p a.2 hab (hLb ▸ hbInt)
  have hbA : b.1 < A := by
    have hbBall := hb.2
    change Real.sqrt (g.inner p
      (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))
      (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))) < A at hbBall
    simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg b.2.le,
      hunorm, mul_one] using hbBall
  refine ⟨?_, ?_⟩
  · exact hInt
  · change Real.sqrt (g.inner p
      (euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1))
      (euclideanNormalFrame (I := I) (E := E) g p (a.1 • u.1))) < A
    simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg a.2.le,
      hunorm, mul_one] using ((show a.1 ≤ b.1 from hab).trans_lt hbA)

theorem bishop_gromov_of_isCompact_closedEBall
    [PseudoEMetricSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {q s R : ℝ} (hq : 0 ≤ q) (hs : 0 < s) (hsR : s ≤ R)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)))
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      riemannianEDist I p y < ENNReal.ofReal R →
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
            g.inner y v v ≤
          ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal R} *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) *
        riemannianVolumeMeasure (I := I) (M := M) g
          {y : M | riemannianEDist I p y < ENNReal.ofReal s} := by
  classical
  cases subsingleton_or_nontrivial E with
  | inl h =>
    let _ : Subsingleton H := I.injective.subsingleton
    let _ : DiscreteTopology M := ChartedSpace.discreteTopology H M
    have hdim : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
    have hball {t : ℝ} (ht : 0 < t) :
        {y : M | riemannianEDist I p y < ENNReal.ofReal t} = {p} := by
      ext y
      constructor
      · intro hy
        obtain ⟨γ, hγ0, hγ1, hγsmooth, _⟩ := exists_lt_of_riemannianEDist_lt hy
        have hpy : p = y := by
          rw [← hγ0, ← hγ1]
          exact isPreconnected_Icc.constant hγsmooth.continuousOn (by simp) (by simp)
        exact hpy.symm
      · intro hy
        rw [mem_singleton_iff] at hy
        subst y
        change riemannianEDist I p p < ENNReal.ofReal t
        rw [riemannianEDist_self]
        exact ENNReal.ofReal_pos.mpr ht
    have hmodel (t : ℝ) : hyperbolicRadialVolume q 0 t = t := by
      simp [hyperbolicRadialVolume, hyperbolicDensity]
    rw [hdim, Nat.zero_sub, hmodel, hmodel, hball hs, hball (hs.trans_le hsR)]
    rw [mul_comm (ENNReal.ofReal R)]
    exact mul_le_mul' le_rfl (ENNReal.ofReal_mono hsR)
  | inr h =>
    let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt Module.finrank_pos⟩
    let d : ℕ := Module.finrank ℝ E - 1
    let A : ℝ := R
    let L : F₀ → E := fun w =>
      show E from euclideanNormalFrame (I := I) (E := E) g p w
    let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
      normalBasis (I := I) g p
    let Dn : F₀ → ℝ := fun w =>
      curveDensity (I := I) g
        (radialCurve (I := I) g p
          (euclideanNormalFrame (I := I) (E := E) g p w))
        (fun i => radialJacobiField (I := I) g p
          (euclideanNormalFrame (I := I) (E := E) g p w)
          (normalBasis (I := I) g p i)) 1
    let T : Set F₀ := L ⁻¹' (extendibleMinimizingDomain (I := I) g p ∩
      (show Set E from gBall (I := I) g p A))
    let S : Metric.sphere (0 : F₀) 1 → Set (Set.Ioi (0 : ℝ)) := fun u =>
      {r | r.1 • u.1 ∈ T}
    let F : Metric.sphere (0 : F₀) 1 → Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun u =>
      (S u).indicator fun r => ENNReal.ofReal (Dn (r.1 • u.1))
    let G : Set.Ioi (0 : ℝ) → ℝ≥0∞ := fun r =>
      ENNReal.ofReal (hyperbolicDensity (q * r.1) d 1)
    have hR : 0 < R := hs.trans_le hsR
    have hsA : s ≤ A := hsR
    have hK : MeasurableSet (extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from gBall (I := I) g p A)) :=
      ((measurableSet_extendibleMinimizingDomain (I := I) g hEnorm p).inter
        (measurableSet_gBall (I := I) g p A))
    have hL : Continuous L :=
      (euclideanNormalFrame (I := I) (E := E) g p).continuous
    have hT : MeasurableSet T := hK.preimage hL.measurable
    have hTdom : ∀ w ∈ T,
        euclideanNormalFrame (I := I) (E := E) g p w ∈ expDomain (I := I) g p := by
      intro w hw
      change L w ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from gBall (I := I) g p A) at hw
      exact minimizingDomain_subset_expDomain (I := I) g p
        (extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hw.1)
    have hDn_cont : ContinuousOn Dn T := by
      exact (continuousOn_curveDensity_radialJacobiField_basis (I := I) g p
        (normalBasis (I := I) g p)).comp
          (euclideanNormalFrame (I := I) g p).continuous.continuousOn hTdom
    have hDn_nonneg (w : F₀) : 0 ≤ Dn w := by
      simp only [Dn, curveDensity]
      exact Real.sqrt_nonneg _
    have hS_meas (u : Metric.sphere (0 : F₀) 1) : MeasurableSet (S u) :=
      hT.preimage (continuous_subtype_val.smul continuous_const).measurable
    have hF_meas (u : Metric.sphere (0 : F₀) 1) :
        AEMeasurable (F u) (Measure.volumeIoiPow d) := by
      apply (aemeasurable_indicator_iff (hS_meas u)).mpr
      apply ENNReal.measurable_ofReal.comp_aemeasurable
      have hDnS : ContinuousOn (fun r : Set.Ioi (0 : ℝ) => Dn (r.1 • u.1)) (S u) :=
        hDn_cont.comp (continuous_subtype_val.smul continuous_const).continuousOn
          (fun r hr => hr)
      exact hDnS.aemeasurable (hS_meas u)
    have hG_meas : Measurable G := by
      have hscale (r : Set.Ioi (0 : ℝ)) :
          hyperbolicDensity (q * r.1) d 1 =
            hyperbolicDensity q d r.1 / r.1 ^ d := by
        apply (eq_div_iff (pow_ne_zero d r.2.ne')).2
        simpa only [mul_one, mul_comm] using
          hyperbolicDens_scale q r.1 d 1 r.2.ne'
      rw [show G = fun r : Set.Ioi (0 : ℝ) =>
          ENNReal.ofReal (hyperbolicDensity q d r.1 / r.1 ^ d) by
        funext r
        change ENNReal.ofReal (hyperbolicDensity (q * r.1) d 1) =
          ENNReal.ofReal (hyperbolicDensity q d r.1 / r.1 ^ d)
        rw [hscale r]]
      exact ENNReal.measurable_ofReal.comp
        (((hyperbolicDen_continuous q d).measurable.comp measurable_subtype_coe).div
          (measurable_subtype_coe.pow_const d))
    have hS_down (u : Metric.sphere (0 : F₀) 1)
        {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) (hb : b ∈ S u) : a ∈ S u := by
      change L (b.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from gBall (I := I) g p A) at hb
      change L (a.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
        (show Set E from gBall (I := I) g p A)
      simpa only [L] using euclideanNormalFrame_smul_mem_extendibleMinimizingDomain_inter_gBall_of_le (I := I) g p A u hab hb
    have hu_inner (u : Metric.sphere (0 : F₀) 1) :
        g.inner p (L u.1) (L u.1) = 1 := by
      have hunorm : ‖u.1‖ = 1 := by
        simpa only [mem_sphere_zero_iff_norm] using u.2
      dsimp only [L]
      rw [euclideanNormalFrame_inner, real_inner_self_eq_norm_sq, hunorm, one_pow]
    have hsingle (r : Set.Ioi (0 : ℝ)) :
        Measure.volumeIoiPow d ({r} : Set (Set.Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow]
      apply withDensity_absolutelyContinuous
      rw [comap_subtype_coe_apply measurableSet_Ioi]
      exact ((show ({r} : Set (Set.Ioi (0 : ℝ))).Subsingleton from
        Set.subsingleton_singleton).image ((↑) : Set.Ioi (0 : ℝ) → ℝ)).measure_zero volume
    have hIio (r : Set.Ioi (0 : ℝ)) :
        Set.Iio r =ᵐ[Measure.volumeIoiPow d] Set.Iic r := Iio_ae_eq_Iic' (hsingle r)
    have hmodel {t : ℝ} (ht : 0 < t) :
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d) =
          ENNReal.ofReal (hyperbolicRadialVolume q d t) := by
      calc
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d) =
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), G r
            ∂Measure.volumeIoiPow d := setLIntegral_congr (hIio ⟨t, ht⟩).symm
        _ = ∫⁻ r : Set.Ioi (0 : ℝ),
            (Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ))).indicator G r ∂Measure.volumeIoiPow d :=
          (lintegral_indicator measurableSet_Iio G).symm
        _ = ENNReal.ofReal (hyperbolicRadialVolume q d t) := by
          simpa only [G] using
            lintegral_hyperbolicDensity_eq_hyperbolicRadialVolume q hq d ht
    have hpolar {t : ℝ} (ht : 0 < t) (htA : t ≤ A) :
        riemannianVolumeMeasure (I := I) (M := M) g
            {y : M | riemannianEDist I p y < ENNReal.ofReal t} =
          ∫⁻ u : Metric.sphere (0 : F₀) 1,
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨t, ht⟩ : Set.Ioi (0 : ℝ)), F u r
              ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere := by
      calc
        _ = ∫⁻ u : Metric.sphere (0 : F₀) 1,
            ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iio (⟨t, ht⟩ : Set.Ioi (0 : ℝ)),
              T.indicator (fun w => ENNReal.ofReal (Dn w)) (r.1 • u.1)
              ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere :=
          riemannianVolumeMeasure_ball_eq_lintegral_polar_euclideanNormalFrame
            (I := I) g hEnorm p htA hcpt
        _ = _ := by
          apply lintegral_congr
          intro u
          rw [setLIntegral_congr (hIio ⟨t, ht⟩)]
          apply lintegral_congr
          intro r
          by_cases hr : r.1 • u.1 ∈ T <;> simp [F, S, hr]
    have hcross (u : Metric.sphere (0 : F₀) 1)
        {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
        F u b * G a ≤ F u a * G b := by
      by_cases hbS : b ∈ S u
      · have haS : a ∈ S u := hS_down u hab hbS
        have hbS' := hbS
        change L (b.1 • u.1) ∈ extendibleMinimizingDomain (I := I) g p ∩
          (show Set E from gBall (I := I) g p A) at hbS'
        have hbA : b.1 < A := by
          have hbBall := hbS'.2
          change Real.sqrt (g.inner p
            (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))
            (euclideanNormalFrame (I := I) (E := E) g p (b.1 • u.1))) < A at hbBall
          have hunorm : ‖u.1‖ = 1 := by
            simpa only [mem_sphere_zero_iff_norm] using u.2
          simpa only [euclideanNormalFrame_sqrt, norm_smul, Real.norm_of_nonneg b.2.le,
            hunorm, mul_one] using hbBall
        let uT : E := L u.1
        have huT_one : g.inner p uT uT = 1 := by
          simpa only [uT] using hu_inner u
        have huT_pos : 0 < g.inner p uT uT := by
          simpa only [huT_one] using one_pos
        have hrawIntB : b.1 • uT ∈ extendibleMinimizingDomain (I := I) g p := by
          have hLb : L (b.1 • u.1) = b.1 • uT := by
            exact (euclideanNormalFrame (I := I) (E := E) g p).map_smul b.1 u.1
          rw [← hLb]
          exact hbS'.1
        obtain ⟨c, hc, hcraw⟩ := hrawIntB
        have hc0 : 0 < c := one_pos.trans hc
        have hcb : b.1 < c * b.1 := lt_mul_of_one_lt_left b.2 hc
        let ell : ℝ := min ((c * b.1 + b.1) / 2) A
        have hbell : b.1 < ell := by
          apply lt_min
          · nlinarith
          · exact hbA
        have hellpos : 0 < ell := b.2.trans hbell
        have hellA : ell ≤ A := min_le_right _ _
        have hellcb : ell < c * b.1 := by
          calc
            ell ≤ (c * b.1 + b.1) / 2 := min_le_left _ _
            _ < c * b.1 := by nlinarith
        have hrawIntL : ell • uT ∈ extendibleMinimizingDomain (I := I) g p := by
          refine ⟨c * b.1 / ell, (lt_div_iff₀ hellpos).mpr (by
            simpa only [one_mul] using hellcb), ?_⟩
          simpa only [smul_smul, div_mul_cancel₀ (c * b.1) hellpos.ne'] using hcraw
        have hrawL : ell • uT ∈ minimizingDomain (I := I) g p :=
          extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hrawIntL
        have hdomB : ∀ t ∈ Set.Icc (0 : ℝ) b.1,
            (show TangentSpace I p from t • uT) ∈ expDomain (I := I) g p := by
          intro t ht
          have hfrac : t / ell ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨div_nonneg ht.1 hellpos.le, (div_le_one hellpos).mpr (ht.2.trans hbell.le)⟩
          have hscale := Exponential.smul_mem_expDomain (I := I) (g := g) (p := p)
            (v := show TangentSpace I p from ell • uT)
            (minimizingDomain_subset_expDomain (I := I) g p hrawL) hfrac
          change (show TangentSpace I p from (t / ell) • (ell • uT)) ∈
            expDomain (I := I) g p at hscale
          simpa only [smul_smul, div_mul_cancel₀ t hellpos.ne', one_smul] using hscale
        have hRicRay : ∀ t ∈ Set.Ioo (0 : ℝ) ell,
            -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
                g.inner (radialCurve (I := I) g p uT t)
                  (curveVelocity (I := I) (radialCurve (I := I) g p uT) t)
                  (curveVelocity (I := I) (radialCurve (I := I) g p uT) t) ≤
              ricciTensor (I := I) g (radialCurve (I := I) g p uT t)
                (curveVelocity (I := I) (radialCurve (I := I) g p uT) t)
                (curveVelocity (I := I) (radialCurve (I := I) g p uT) t) := by
          intro t ht
          have hrawIntT : t • uT ∈ extendibleMinimizingDomain (I := I) g p :=
            smul_mem_extendibleMinimizingDomain_of_pos_of_le (I := I) g p ht.1 ht.2.le hrawIntL
          have hrawT := extendibleMinimizingDomain_subset_minimizingDomain (I := I) g hEnorm p hrawIntT
          have hnormT : Real.sqrt (g.inner p (t • uT) (t • uT)) = t := by
            calc
              Real.sqrt (g.inner p (t • uT) (t • uT)) =
                  t * Real.sqrt (g.inner p uT uT) := by
                with_unfolding_all exact
                  sqrt_gInner_smul_self (I := I) g p ht.1.le uT
              _ = t := by rw [huT_one, Real.sqrt_one, mul_one]
          have hball : riemannianEDist I p (radialCurve (I := I) g p uT t) <
              ENNReal.ofReal R := by
            change ENNReal.ofReal (Real.sqrt (g.inner p (t • uT) (t • uT))) =
              riemannianEDist I p (radialCurve (I := I) g p uT t) at hrawT
            rw [← hrawT, hnormT]
            exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (lt_of_lt_of_le ht.2 hellA)
          exact hRic _ _ hball
        obtain ⟨v, hON, hperp'⟩ := exists_perp_pos (I := I) g p uT huT_pos
        have hperp : ∀ i, g.inner p uT (v i) = 0 := by
          intro i
          rw [g.symm p uT (v i)]
          exact hperp' i
        let Dt : ℝ → ℝ := fun t =>
          curveDensity (I := I) g (radialCurve (I := I) g p uT)
            (fun i => radialJacobiField (I := I) g p uT (v i)) t
        have hanti : AntitoneOn (fun t => Dt t / hyperbolicDensity q d t)
            (Set.Ioo (0 : ℝ) ell) := by
          simpa only [Dt, d, huT_one, Real.sqrt_one, mul_one] using
            antitoneOn_radial_density_ratio_of_minimizing_endpoint (I := I) g hEnorm p uT q ell hq hellpos huT_one hrawL
              v hON hperp hRicRay
        have haWin : a.1 ∈ Set.Ioo (0 : ℝ) ell :=
          ⟨a.2, (show a.1 ≤ b.1 from hab).trans_lt hbell⟩
        have hbWin : b.1 ∈ Set.Ioo (0 : ℝ) ell := ⟨b.2, hbell⟩
        have hratio := hanti haWin hbWin hab
        have hHa : 0 < hyperbolicDensity q d a.1 := hyperbolicDensity_pos hq a.2
        have hHb : 0 < hyperbolicDensity q d b.1 := hyperbolicDensity_pos hq b.2
        have htrans : Dt b.1 * hyperbolicDensity q d a.1 ≤
            Dt a.1 * hyperbolicDensity q d b.1 :=
          (div_le_div_iff₀ hHb hHa).1 hratio
        have hdomA : ∀ t ∈ Set.Icc (0 : ℝ) a.1,
            (show TangentSpace I p from t • uT) ∈ expDomain (I := I) g p :=
          fun t ht => hdomB t ⟨ht.1, ht.2.trans hab⟩
        let C : ℝ := |(chartModelBasis E).det B|
        let N : ℝ := paramDensity (I := I) g
          (fun x : E => expMap (I := I) g p (show TangentSpace I p from x)) 0
        have hCN : 0 ≤ C * N := by
          dsimp only [C, N]
          exact mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
        have hscale (r : ℝ) (hr : 0 < r)
            (hdom : ∀ t ∈ Set.Icc (0 : ℝ) r,
              (show TangentSpace I p from t • uT) ∈ expDomain (I := I) g p) :
            r ^ d * Dn (r • u.1) = (C * N) * Dt r := by
          have hLr : L (r • u.1) = r • uT := by
            exact (euclideanNormalFrame (I := I) (E := E) g p).map_smul r u.1
          have hDn : Dn (r • u.1) = C *
              curveDensity (I := I) g (radialCurve (I := I) g p (r • uT))
                (fun i => radialJacobiField (I := I) g p (r • uT)
                  (chartModelBasis E i)) 1 := by
            dsimp only [Dn]
            have hNr : euclideanNormalFrame (I := I) (E := E) g p (r • u.1) =
                (show TangentSpace I p from r • uT) := by
              with_unfolding_all exact
                (euclideanNormalFrame (I := I) (E := E) g p).map_smul r u.1
            rw [hNr]
            have hbasis := curveDensity_radialJacobiField_basis
              (I := I) g p (r • uT)
              (hdom r ⟨hr.le, le_rfl⟩) (chartModelBasis E) B
            have hBval (i : Fin (Module.finrank ℝ E)) :
                normalBasis (I := I) g p i =
                  (show TangentSpace I p from B i) := by
              with_unfolding_all rfl
            simpa only [hBval, B, C] using hbasis
          have hrdom := hdom r ⟨hr.le, le_rfl⟩
          have hfac := paramDensity_expMap_smul_mul_pow_of_orthonormal
            (I := I) g p uT v hON hperp r hrdom
          rw [paramDensity_expMap_eq_curveDensity (I := I) g p (r • uT) hrdom,
            abs_of_pos hr] at hfac
          calc
            r ^ d * Dn (r • u.1) = C *
                (curveDensity (I := I) g (radialCurve (I := I) g p (r • uT))
                  (fun i => radialJacobiField (I := I) g p (r • uT)
                    (chartModelBasis E i)) 1 * r ^ d) := by rw [hDn]; ring
            _ = C * (N * Dt r) := by simpa only [N] using congrArg (fun z => C * z) hfac
            _ = (C * N) * Dt r := by ring
        have hSa := hscale a.1 a.2 hdomA
        have hSb := hscale b.1 b.2 hdomB
        have hGa : a.1 ^ d * hyperbolicDensity (q * a.1) d 1 =
            hyperbolicDensity q d a.1 := by
          simpa only [mul_one] using hyperbolicDens_scale q a.1 d 1 a.2.ne'
        have hGb : b.1 ^ d * hyperbolicDensity (q * b.1) d 1 =
            hyperbolicDensity q d b.1 := by
          simpa only [mul_one] using hyperbolicDens_scale q b.1 d 1 b.2.ne'
        have hpowa : 0 < a.1 ^ d := pow_pos a.2 d
        have hpowb : 0 < b.1 ^ d := pow_pos b.2 d
        have hreal : Dn (b.1 • u.1) * hyperbolicDensity (q * a.1) d 1 ≤
            Dn (a.1 • u.1) * hyperbolicDensity (q * b.1) d 1 := by
          apply (mul_le_mul_iff_right₀ (mul_pos hpowa hpowb)).mp
          calc
            (a.1 ^ d * b.1 ^ d) *
                (Dn (b.1 • u.1) * hyperbolicDensity (q * a.1) d 1) =
                (b.1 ^ d * Dn (b.1 • u.1)) *
                  (a.1 ^ d * hyperbolicDensity (q * a.1) d 1) := by ring
            _ = (C * N) * (Dt b.1 * hyperbolicDensity q d a.1) := by
              rw [hSb, hGa]
              ring
            _ ≤ (C * N) * (Dt a.1 * hyperbolicDensity q d b.1) :=
              mul_le_mul_of_nonneg_left htrans hCN
            _ = (a.1 ^ d * Dn (a.1 • u.1)) *
                (b.1 ^ d * hyperbolicDensity (q * b.1) d 1) := by
              rw [hSa, hGb]
              ring
            _ = (a.1 ^ d * b.1 ^ d) *
                (Dn (a.1 • u.1) * hyperbolicDensity (q * b.1) d 1) := by ring
        simp only [F, G, Set.indicator_of_mem hbS, Set.indicator_of_mem haS]
        rw [← ENNReal.ofReal_mul (hDn_nonneg (b.1 • u.1)),
          ← ENNReal.ofReal_mul (hDn_nonneg (a.1 • u.1))]
        exact ENNReal.ofReal_le_ofReal hreal
      · simp only [F, Set.indicator_of_notMem hbS, zero_mul, zero_le]
    have hdir (u : Metric.sphere (0 : F₀) 1) :
        (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), F u r
            ∂Measure.volumeIoiPow d) * ENNReal.ofReal (hyperbolicRadialVolume q d s) ≤
          (∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
            ∂Measure.volumeIoiPow d) * ENNReal.ofReal (hyperbolicRadialVolume q d R) := by
      have h := MeasureTheory.setLIntegral_Iic_mul_setLIntegral_Iic_le
        (μ := Measure.volumeIoiPow d) (f := F u) (g := G)
        (hF_meas u).restrict hG_meas.aemeasurable.restrict
        (fun {_a _b} hab _ => hcross u hab)
        (show (⟨s, hs⟩ : Set.Ioi (0 : ℝ)) ≤ ⟨R, hR⟩ from hsR)
      rw [hmodel hs, hmodel hR] at h
      exact h
    rw [show Module.finrank ℝ E - 1 = d by rfl]
    rw [hpolar hR le_rfl, hpolar hs hsA]
    rw [mul_comm (ENNReal.ofReal (hyperbolicRadialVolume q d R))
      (∫⁻ u : Metric.sphere (0 : F₀) 1,
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d ∂(volume : Measure F₀).toSphere)]
    rw [← lintegral_mul_const' (ENNReal.ofReal (hyperbolicRadialVolume q d s))
      (fun u : Metric.sphere (0 : F₀) 1 =>
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨R, hR⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d) ENNReal.ofReal_ne_top]
    rw [← lintegral_mul_const' (ENNReal.ofReal (hyperbolicRadialVolume q d R))
      (fun u : Metric.sphere (0 : F₀) 1 =>
        ∫⁻ r : Set.Ioi (0 : ℝ) in Set.Iic (⟨s, hs⟩ : Set.Ioi (0 : ℝ)), F u r
          ∂Measure.volumeIoiPow d) ENNReal.ofReal_ne_top]
    exact lintegral_mono hdir

section Absolute

omit [SigmaCompactSpace M] [T2Space (TangentBundle I M)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem normal_basis_density_le
    [(y : M) → ENorm (TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : ∀ (y : M) (v : TangentSpace I y),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner y v v)))
    (p : M) (x : E)
    (hx : (show TangentSpace I p from x) ∈ expDomain (I := I) g p)
    (hmin : ENNReal.ofReal (Real.sqrt (g.inner p x x)) ≤
      riemannianEDist I p (expMap (I := I) g p (show TangentSpace I p from x)))
    (q : ℝ) (hq : 0 ≤ q)
    (hRic : ∀ t ∈ Ioo (0 : ℝ) 1,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) *
          g.inner (radialCurve (I := I) g p x t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
            (curveVelocity (I := I) (radialCurve (I := I) g p x) t) ≤
        ricciTensor (I := I) g (radialCurve (I := I) g p x t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)
          (curveVelocity (I := I) (radialCurve (I := I) g p x) t)) :
    curveDensity (I := I) g (radialCurve (I := I) g p x)
        (fun i => radialJacobiField (I := I) g p x (normalBasis (I := I) g p i)) 1 ≤
      hyperbolicDensity (q * Real.sqrt (g.inner p x x)) (Module.finrank ℝ E - 1) 1 := by
  let B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := normalBasis (I := I) g p
  let C : ℝ := |(chartModelBasis E).det B|
  have hnormal0 : curveDensity (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
    have hG : curveGram (I := I) g (fun _ : ℝ => p)
        (fun i (_ : ℝ) => show TangentSpace I p from B i) 0 = 1 := by
      ext i j
      exact normalBasis_inner g p i j
    simp only [curveDensity, hG, Matrix.det_one, Real.sqrt_one]
  have hC : C * paramDensity (I := I) g
      (fun v : E => expMap (I := I) g p (show TangentSpace I p from v)) 0 = 1 := by
    rw [paramDensity_expMap_zero]
    have hchange := curveDensity_recomb (I := I) g (fun _ : ℝ => p)
      (fun i (_ : ℝ) => show TangentSpace I p from chartModelBasis E i)
      (fun i (_ : ℝ) => show TangentSpace I p from B i) 0
      ((chartModelBasis E).toMatrix B) (fun i => by
        change B i = ∑ j, ((chartModelBasis E).toMatrix B) j i • chartModelBasis E j
        simpa only [Module.Basis.toMatrix_apply] using
          ((chartModelBasis E).sum_repr (B i)).symm)
    rw [hnormal0] at hchange
    exact hchange.symm
  have hbound := paramDensity_expMap_le_mul_hyperbolicDensity_of_le_riemannianEDist
    g hEnorm p x hx hmin q hq hRic
  change curveDensity (I := I) g (radialCurve (I := I) g p x)
    (fun i => radialJacobiField (I := I) g p x (B i)) 1 ≤ _
  rw [curveDensity_radialJacobiField_basis g p x hx (chartModelBasis E) B,
    ← paramDensity_expMap_eq_curveDensity g p x hx]
  exact (mul_le_mul_of_nonneg_left hbound (abs_nonneg _)).trans_eq
    (by rw [← mul_assoc, hC, one_mul])

omit [T2Space (TangentBundle I M)] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianVolumeMeasure_ball_le_hyperbolic_of_isCompact_closedEBall
    [NeZero (Module.finrank ℝ E)]
    [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) (M := M) g)
    (p : M) {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hcpt : @IsCompact M PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
      (Metric.closedEBall p (ENNReal.ofReal R)))
    (hRic : ∀ (y : M) (v : TangentSpace I y),
      riemannianEDist I p y < ENNReal.ofReal R →
        -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
          ricciTensor (I := I) g y v v) :
    riemannianVolumeMeasure (I := I) (M := M) g
        {y : M | riemannianEDist I p y < ENNReal.ofReal R} ≤
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere univ) *
        ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) R) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let L : F ≃L[ℝ] E := euclideanNormalFrame (I := I) g p
  let K : Set E := extendibleMinimizingDomain (I := I) g p ∩ gBall (I := I) g p R
  let Dn : F → ℝ := fun w => curveDensity (I := I) g
    (radialCurve (I := I) g p (L w))
    (fun i => radialJacobiField (I := I) g p (L w) (normalBasis (I := I) g p i)) 1
  let Dh : F → ENNReal := fun w =>
    ENNReal.ofReal (hyperbolicDensity (q * ‖w‖) (Module.finrank ℝ E - 1) 1)
  have hsqrt (w : F) : Real.sqrt (g.inner p (L w) (L w)) = ‖w‖ := by
    with_unfolding_all exact euclideanNormalFrame_sqrt g p w
  have hK : MeasurableSet K :=
    (measurableSet_extendibleMinimizingDomain g hEnorm p).inter
      (measurableSet_gBall g p R)
  have hpreK : MeasurableSet (L ⁻¹' K) := hK.preimage L.continuous.measurable
  have hball : L ⁻¹' K ⊆ Metric.ball (0 : F) R := by
    intro w hw
    have hb := hw.2
    change Real.sqrt (g.inner p (L w) (L w)) < R at hb
    simpa only [hsqrt, Metric.mem_ball, dist_zero_right] using hb
  have hpoint (w : F) (hw : w ∈ L ⁻¹' K) : ENNReal.ofReal (Dn w) ≤ Dh w := by
    have hmin := extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hw.1
    have hd := normal_basis_density_le g hEnorm p (L w)
      (minimizingDomain_subset_expDomain g p hmin) hmin.le q hq
      (fun t ht => hRic _ _ (by
        have hraw : (1 : ℝ) • L w ∈ extendibleMinimizingDomain (I := I) g p := by
          simpa only [one_smul] using hw.1
        have hrawt := smul_mem_extendibleMinimizingDomain_of_pos_of_le
          g p ht.1 ht.2.le hraw
        have hmint := extendibleMinimizingDomain_subset_minimizingDomain g hEnorm p hrawt
        change ENNReal.ofReal (Real.sqrt (g.inner p (t • L w) (t • L w))) =
          riemannianEDist I p (radialCurve (I := I) g p (L w) t) at hmint
        rw [← hmint]
        apply (ENNReal.ofReal_lt_ofReal_iff hR).mpr
        have hscale : Real.sqrt (g.inner p (t • L w) (t • L w)) =
            t * Real.sqrt (g.inner p (L w) (L w)) := by
          with_unfolding_all exact sqrt_gInner_smul_self g p ht.1.le (L w)
        rw [hscale]
        exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht.2.le).trans_lt hw.2))
    apply ENNReal.ofReal_le_ofReal
    simpa only [Dn, Dh, hsqrt] using hd
  let _ : NeZero (Module.finrank ℝ F) := ⟨by simpa only [F, finrank_euclideanSpace, Fintype.card_fin] using
    (NeZero.ne (Module.finrank ℝ E))⟩
  calc
    _ = ∫⁻ w in L ⁻¹' K, ENNReal.ofReal (Dn w) ∂(volume : Measure F) :=
      riemannianVolumeMeasure_ball_eq_lintegral_curveDensity_euclideanNormalFrame
        g hEnorm p R hcpt
    _ ≤ ∫⁻ w in L ⁻¹' K, Dh w ∂(volume : Measure F) :=
      setLIntegral_mono' hpreK hpoint
    _ ≤ ∫⁻ w in Metric.ball (0 : F) R, Dh w ∂(volume : Measure F) :=
      lintegral_mono_set hball
    _ = _ := by
      simpa only [F, Dh, finrank_euclideanSpace, Fintype.card_fin] using hyperbolicBall_lintegral
        (E := F) q hq hR

end Absolute

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem volume_mul_pow_le_of_local_ricci_lower_bound
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) (p : M) {q r R : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hrR : r ≤ R)
    (hcpt : IsCompact (riemannianClosedBallOf g p R))
    (hRic : ∀ y ∈ riemannianBallOf g p R, ∀ v : TangentSpace I y,
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q ^ 2) * g.inner y v v ≤
        ricciTensor g y v v) :
    riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal (r ^ Module.finrank ℝ E) ≤
      ENNReal.ofReal (2 ^ Module.finrank ℝ E *
        Real.exp (q * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * R) *
          R ^ Module.finrank ℝ E) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) := by
  have hR : 0 < R := hr.trans_le hrR
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  have hcompact : IsCompact (Metric.closedEBall p (ENNReal.ofReal R)) := by
    convert hcpt using 1
    ext x
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
    rfl
  have hbg := bishop_gromov_of_isCompact_closedEBall g hEnorm p hq hr hrR hcompact
    (fun y v hy => hRic y hy v)
  let n := Module.finrank ℝ E
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
  have hlow : (r / 2) ^ n ≤ hyperbolicRadialVolume q (n - 1) r := by
    simpa only [hn] using hyperbolicRadialVolume_ge (n - 1) hq hr
  have hupp : hyperbolicRadialVolume q (n - 1) R ≤
      R ^ n * Real.exp (q * ((n - 1 : ℕ) : ℝ) * R) := by
    simpa only [hn] using hyperbolicRadialVolume_le (n - 1) hq (hr.le.trans hrR)
  have hcross : riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
      ENNReal.ofReal ((r / 2) ^ n) ≤
      ENNReal.ofReal (R ^ n * Real.exp (q * ((n - 1 : ℕ) : ℝ) * R)) *
        riemannianVolumeMeasure I M g (riemannianBallOf g p r) :=
    (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlow)).trans
      (hbg.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hupp) le_rfl))
  have hmul := mul_le_mul' hcross (le_refl (ENNReal.ofReal ((2 : ℝ) ^ n)))
  have hleft : ENNReal.ofReal ((r / 2) ^ n) * ENNReal.ofReal ((2 : ℝ) ^ n) =
      ENNReal.ofReal (r ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 1
    ring
  calc
    _ = (riemannianVolumeMeasure I M g (riemannianBallOf g p R) *
        ENNReal.ofReal ((r / 2) ^ n)) * ENNReal.ofReal ((2 : ℝ) ^ n) := by
          rw [mul_assoc, hleft]
    _ ≤ _ := hmul
    _ = _ := by
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring


end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
end
end
-- ====== end DifferentialGeometry/Geometry/Comparison/Volume/Bishop/CompactBall.lean ======
