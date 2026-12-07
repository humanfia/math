import Submission.Obl.Root.SmoothAffineFamily
import Submission.Obl.Root.NormalizationBounds
import Submission.Obl.Root.TransportEquationOfMap
import Submission.Obl.Root.CaffarelliAffine

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root

open Submission.Obl.Entropy__smooth_approximation

/-- A smooth Gaussian transport with some positive global Hessian interval.
No prescribed constants or normalization of the inverse-hazard field are required. -/
def SmoothCoarseGaussianTransport {m : ℕ}
    (W φ : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ ConvexOn ℝ univ φ ∧
  (∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ x v : EuclideanSpace ℝ (Fin m),
    c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v ∧
    fderiv ℝ (fderiv ℝ φ) x v v ≤ K * ‖v‖ ^ 2) ∧
  Measure.map (gradient φ) (stdGaussian (EuclideanSpace ℝ (Fin m))) =
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-W x)))

/-- The remaining analytic existence premise, stated without any affine family
or quantitative contraction requirement. -/
def SmoothCoarseGaussianExistence (m : ℕ) : Prop :=
  ∀ W : EuclideanSpace ℝ (Fin m) → ℝ, Regular W →
    ∃ φ, SmoothCoarseGaussianTransport W φ

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

namespace SmoothCoarseGaussianTransport

theorem positive {W φ : E → ℝ} (h : SmoothCoarseGaussianTransport W φ) (x : E) :
    (coordinateJacobian (gradient φ) x).PosDef := by
  have hφ₂ : ContDiff ℝ 2 φ := h.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hsym (y : E) : (coordinateJacobian (gradient φ) y).IsHermitian := by
    apply Matrix.isSymmetric_toEuclideanLin_iff.mp
    have hh := HessianGradient.symmetric_derivative hφ₂ y
    rw [fderiv_eq_coordinateJacobian] at hh
    exact hh
  obtain ⟨c, _, hc, _, hb⟩ := h.2.2.1
  exact Submission.Lib.GaussianTransport.posDef_of_pos_scalar_le hc
    (CaffarelliRegular.matrix_lower_of_hessian hsym
      (CaffarelliRegular.quadratic_of_derivative hφ₂ (fderiv_eq_coordinateJacobian _))
      (fun y v => (hb y v).1) x)

end SmoothCoarseGaussianTransport

/-- The affine linear inverse is represented by the inverse positive matrix. -/
theorem positiveMatrixEquiv_symm_clm (P : PositiveMatrix (Fin m)) :
    ((positiveMatrixEquiv P).symm : E →L[ℝ] E) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((P.val : Mat)⁻¹) := by
  let L := positiveMatrixEquiv P
  have hh : (L : E →L[ℝ] E) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((P.val : Mat)⁻¹) = 1 := by
    rw [positiveMatrixEquiv_clm, ← map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr P.property.det_pos.ne'), map_one]
  apply ContinuousLinearMap.ext
  intro x
  apply L.injective
  change L (L.symm x) = L (Matrix.toEuclideanCLM (𝕜 := ℝ) ((P.val : Mat)⁻¹) x)
  rw [L.apply_symm_apply]
  exact (congrArg (fun T : E →L[ℝ] E => T x) hh).symm

noncomputable def gaussianSourcePotential (x : E) : ℝ :=
  (m : ℝ) * Real.log (2 * Real.pi) / 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem contDiff_gaussianSourcePotential : ContDiff ℝ ∞ (gaussianSourcePotential : E → ℝ) := by
  exact contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem hessian_gaussianSourcePotential (x v : E) :
    fderiv ℝ (fderiv ℝ (gaussianSourcePotential : E → ℝ)) x v v = ‖v‖ ^ 2 := by
  unfold gaussianSourcePotential
  rw [Submission.Obl.Entropy__mollified_convex_sequence.add_quadratic_hessian contDiff_const]
  simp

theorem SmoothCoarseGaussianTransport.logdet {W φ : E → ℝ}
    (h : SmoothCoarseGaussianTransport W φ) (hW : Continuous W) (x : E) :
    Real.log (coordinateJacobian (gradient φ) x).det =
      W (gradient φ x) - gaussianSourcePotential x := by
  have hh := transport_logdet_of_map
    ((LegendreInverse.contDiff_gradient h.1).of_le (by simp)) hW h.positive h.2.2.2 x
  rw [Submission.Obl.Entropy__transport_covariance_completion.log_gaussianDensity] at hh
  dsimp [gaussianSourcePotential]
  linarith

/-- Generic smooth coarse existence supplies the full affine family, including
uniform quantitative contraction constants. -/
theorem smooth_affine_family_of_coarse_existence [Nonempty (Fin m)]
    {V : E → ℝ} (hV : Regular V) (hex : SmoothCoarseGaussianExistence m) :
    Nonempty (SmoothAffineTransportFamily V) := by
  classical
  let W (p : NormalizationParameters m) :=
    DensityLone.affinePotential V p.1 (positiveMatrixEquiv p.2) 0
  have hW (p : NormalizationParameters m) : Regular (W p) :=
    AffinePotential.regular_affinePotential hV p.1.property _ _
  choose φ hφ using fun p : NormalizationParameters m => hex (W p) (hW p)
  obtain ⟨a, b, ha, hab, hbounds⟩ := HomotopyPotential.uniform_normalized_hessian_bounds hV.1
  have hb : 0 < b := ha.trans_le hab
  have hscaled (p : NormalizationParameters m) {N : ℝ} (hN : 0 < N)
      (hNi : ‖((positiveMatrixEquiv p.2).symm : E →L[ℝ] E)‖ ≤ N) (x : E) :
      ((2 * Real.sqrt b)⁻¹ / N) • (1 : Mat) ≤ coordinateJacobian (gradient (φ p)) x ∧
        coordinateJacobian (gradient (φ p)) x ≤
          (2 / Real.sqrt a * ‖p.2.val‖) • (1 : Mat) := by
    obtain ⟨c, K, hc, hK, hφbounds⟩ := (hφ p).2.2.1
    have hMp : 0 < ‖(p.2.val : Mat)‖ := norm_pos_iff.mpr p.2.property.isUnit.ne_zero
    have hLm : ‖(positiveMatrixEquiv p.2 : E →L[ℝ] E)‖ ≤ ‖p.2.val‖ := by
      rw [positiveMatrixEquiv_clm, ← Matrix.cstar_norm_def]
      rfl
    have hVθ := (HomotopyPotential.smoothPotential_normalizedPotential hV.1 p.1.property).1
    have hU : ContDiff ℝ 2 (gaussianSourcePotential : E → ℝ) :=
      contDiff_gaussianSourcePotential.of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
    exact CaffarelliRegular.affine_matrix_bounds (hφ p).1 (hφ p).2.1 hU
      (hVθ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
      hessian_gaussianSourcePotential ha hab hc hK hMp hN (hbounds p.1 p.1.property)
      (positiveMatrixEquiv p.2) hLm hNi 0
      (fun y v => (hφbounds y v).1) (fun y v => (hφbounds y v).2)
      (hφ p).positive (fderiv_eq_coordinateJacobian _)
      ((hφ p).logdet (hW p).1.1.continuous) x
  refine ⟨{
    potential := φ
    smooth := fun p => (hφ p).1
    convex := fun p => (hφ p).2.1
    positive := fun p => (hφ p).positive
    law := ?_
    lowerConstant := (2 * Real.sqrt b)⁻¹
    upperConstant := 2 / Real.sqrt a
    lower_pos := by positivity
    upper_nonneg := by positivity
    lower := ?_
    upper := ?_
  }⟩
  · intro p
    have hlaw := (hφ p).2.2.2
    change Measure.map (gradient (φ p)) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density (W p) x)) at hlaw
    have hd : density (W p) =
        Submission.Obl.Entropy__affine_exponential_moments.affineDensity
          (positiveMatrixEquiv p.2) 0 (density (HomotopyPotential.normalizedPotential V p.1)) :=
      AffinePotential.density_transform _ _ _
    rw [hd] at hlaw
    exact hlaw
  · intro p r hr hfloor x
    have hNi : ‖((positiveMatrixEquiv p.2).symm : E →L[ℝ] E)‖ ≤ r⁻¹ := by
      rw [positiveMatrixEquiv_symm_clm, ← Matrix.cstar_norm_def]
      exact NormalizationBounds.norm_inv_le_of_scalar_le p.2.property hr hfloor
    have hh := (hscaled p (inv_pos.mpr hr) hNi x).1
    simpa only [div_inv_eq_mul] using hh
  · intro p x
    have hN : 0 < ‖((positiveMatrixEquiv p.2).symm : E →L[ℝ] E)‖ + 1 := by positivity
    exact (hscaled p hN (by linarith) x).2

end Submission.Obl.Root
