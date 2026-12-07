import Submission.Obl.Root.SmoothCoarseTransport
import Submission.Obl.Root.CaffarelliGrowth
import Submission.Obl.Root.TransportQuadraticGrowth
import Submission.Obl.Root.SmoothProperInverse

open Set MeasureTheory ProbabilityTheory
open scoped ContDiff Matrix MatrixOrder Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.Root.SmoothTransportContraction

open Submission.Obl.Entropy__smooth_approximation

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "Mat" => Matrix (Fin m) (Fin m) ℝ

/-- Smooth positive Gaussian transports satisfy the quantitative contraction
bound; all growth and full-space maximum hypotheses follow from their laws. -/
theorem hessian_upper {V φ : E → ℝ} (hV : Regular V)
    (hφ : ContDiff ℝ 2 φ) (hcφ : ConvexOn ℝ univ φ)
    (hpos : ∀ x, (coordinateJacobian (gradient φ) x).PosDef)
    (hlaw : Measure.map (gradient φ) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {b B : ℝ} (hb : 0 < b) (hB : 0 ≤ B)
    (hVlo : ∀ x v, b * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x v v)
    (hVhi : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (x v : E) :
    fderiv ℝ (fderiv ℝ φ) x v v ≤ 2 * Real.sqrt (1 / b) * ‖v‖ ^ 2 := by
  obtain ⟨c, D, hc, hlower⟩ := convex_transport_quadratic_lower hV hcφ hlaw
  obtain ⟨L, hL, hgrowth⟩ := convex_transport_gradient_growth hV hcφ hlaw
  have hgc : ContDiff ℝ 1 (gradient φ) :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hφ.fderiv_right (by norm_num))
  have hMA (y : E) : Real.log (coordinateJacobian (gradient φ) y).det =
      V (gradient φ y) - gaussianSourcePotential y := by
    have hh := transport_logdet_of_map hgc hV.1.1.continuous hpos hlaw y
    rw [Submission.Obl.Entropy__transport_covariance_completion.log_gaussianDensity] at hh
    dsimp [gaussianSourcePotential]
    linarith
  have hsource : ContDiff ℝ 2 (gaussianSourcePotential : E → ℝ) :=
    contDiff_gaussianSourcePotential.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  exact CaffarelliGrowth.hessian_bound_of_lower_envelope (D := D) hφ hcφ hsource
    (hV.1.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
    (show (0 : ℝ) ≤ 1 by norm_num) hb hB hc hL.le
    (fun y w => by simp only [hessian_gaussianSourcePotential, one_mul, le_refl])
    hVlo hVhi (fun y => by linarith [hlower y]) hgrowth hpos
    (CaffarelliRegular.quadratic_of_derivative hφ (fderiv_eq_coordinateJacobian _)) hMA x v

/-- The real conjugate of the smooth inverse potential is the original potential. -/
theorem conjugate_inverse_potential {φ : E → ℝ} (hφ : Differentiable ℝ φ)
    (hcφ : ConvexOn ℝ univ φ) (e : E ≃ₜ E) (he : ∀ x, gradient φ x = e x) :
    FenchelReal.domain (LegendreInverse.potential φ e) = univ ∧
      ∀ x, FenchelReal.conjugate (LegendreInverse.potential φ e) x = φ x := by
  have hs (x : E) : ∀ z, LegendreInverse.potential φ e (e x) +
      inner ℝ x (z - e x) ≤ LegendreInverse.potential φ e z := by
    simpa only [e.symm_apply_apply] using LegendreInverse.potential_support hφ hcφ e he (e x)
  constructor
  · apply eq_univ_of_forall
    intro x
    exact FenchelReal.mem_domain_of_support (hs x)
  · intro x
    rw [FenchelReal.conjugate_eq_of_support (hs x)]
    simp only [LegendreInverse.potential, e.symm_apply_apply, real_inner_comm (e x) x]
    ring

/-- Applying contraction to the smooth proper inverse gives the matching lower bound. -/
theorem hessian_lower {V φ : E → ℝ} (hV : Regular V)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hpos : ∀ x, (coordinateJacobian (gradient φ) x).PosDef)
    (hlaw : Measure.map (gradient φ) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x)))
    {B : ℝ} (hB : 0 < B)
    (hVhi : ∀ x v, fderiv ℝ (fderiv ℝ V) x v v ≤ B * ‖v‖ ^ 2)
    (x v : E) :
    (2 * Real.sqrt B)⁻¹ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ φ) x v v := by
  let J := coordinateJacobian (gradient φ)
  have hgc := LegendreInverse.contDiff_gradient hφ
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hdinj (y : E) : Function.Injective (fderiv ℝ (gradient φ) y) := by
    intro u w huw
    have hh : (J y) *ᵥ u = (J y) *ᵥ w := by
      simpa only [fderiv_eq_coordinateJacobian, Matrix.ofLp_toEuclideanCLM] using
        congrArg WithLp.ofLp huw
    have heq := Matrix.mulVec_injective_of_isUnit (hpos y).isUnit hh
    ext i
    exact congrFun heq i
  have hinj := Submission.Obl.Entropy__transport_covariance_completion.injective_of_posDef_jacobian
    (hgc.differentiable (by simp)) J (fun _ _ _ => rfl) hpos
  obtain ⟨c, D, hc, hf⟩ := convex_transport_quadratic_lower hV hcφ hlaw
  obtain ⟨e, _, he, hg, _, _, _⟩ := SmoothProperInverse.exists_legendre (D := D) hφ hcφ hc
    (fun y => by linarith [hf y]) hinj hdinj
  have he' : ∀ y, gradient φ y = e y := fun y => (he y).symm
  let ψ := LegendreInverse.potential φ e
  have hψ := LegendreInverse.contDiff_potential hφ e hg
  have hψconv := LegendreInverse.convex_potential (hφ.differentiable (by simp)) hcφ e he'
  have hψgrad : gradient ψ = e.symm := funext
    (LegendreInverse.gradient_potential (hφ.differentiable (by simp)) e he' (hg.differentiable (by simp)))
  have hψlaw : Measure.map (gradient ψ)
      (volume.withDensity (fun y => ENNReal.ofReal (density V y))) = stdGaussian E := by
    rw [hψgrad, ← hlaw, Measure.map_map e.symm.continuous.measurable hgc.continuous.measurable]
    have hh : (e.symm ∘ gradient φ) = id := by
      funext y
      simp only [Function.comp_apply, he', e.symm_apply_apply, id_eq]
    rw [hh, Measure.map_id]
  obtain ⟨K, hK, hsubgrad⟩ := reverse_convex_transport_subgradient_growth hV hψconv hψlaw
  have hψgrowth (y : E) : ‖gradient ψ y‖ ≤ K * (1 + ‖y‖) :=
    hsubgrad y (gradient ψ y) (convex_gradient_tangent hψconv (hψ.differentiable (by simp) y))
  obtain ⟨K₀, hK₀, hsubgrad₀⟩ := convex_transport_subgradient_growth hV hcφ hlaw
  have hupperφ := convex_quadratic_upper_of_subgradient_growth hcφ hK₀ hsubgrad₀
  obtain ⟨hdom, hconjugate⟩ := conjugate_inverse_potential (hφ.differentiable (by simp)) hcφ e he'
  have hψfloor : ∀ y, (1 / (4 * (2 * K₀))) * ‖y‖ ^ 2 - (φ 0 + K₀) ≤ ψ y :=
    quadratic_lower_of_conjugate_upper hdom (by positivity) (by simpa only [hconjugate] using hupperφ)
  have hsource : ContDiff ℝ 2 (gaussianSourcePotential : E → ℝ) :=
    contDiff_gaussianSourcePotential.of_le
      (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hV₂ : ContDiff ℝ 2 V := hV.1.1.of_le
    (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))
  have hMA (y : E) : Real.log (J y).det = V (gradient φ y) - gaussianSourcePotential y := by
    have hh := transport_logdet_of_map (hgc.of_le (by simp)) hV.1.1.continuous hpos hlaw y
    rw [Submission.Obl.Entropy__transport_covariance_completion.log_gaussianDensity] at hh
    dsimp [gaussianSourcePotential]
    linarith
  let Q : E → Mat := fun y => (J (e.symm y))⁻¹
  have hQ (y : E) : (Q y).PosDef := (hpos _).inv
  have hQq := LegendreInverse.quadratic_inverse_matrix hφ e he' hg hpos
    (fderiv_eq_coordinateJacobian _)
  have hQMA := LegendreInverse.logdet_inverse_matrix hφ e he' hg hMA
  have hψupper (y w : E) : fderiv ℝ (fderiv ℝ ψ) y w w ≤ 2 * Real.sqrt B * ‖w‖ ^ 2 := by
    have hh := CaffarelliGrowth.hessian_bound_of_lower_envelope (D := φ 0 + K₀)
      (hψ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))) hψconv
      hV₂ hsource hB.le (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
      (show 0 < 1 / (4 * (2 * K₀)) by positivity) hK.le hVhi
      (fun z u => by simp only [hessian_gaussianSourcePotential, one_mul, le_refl])
      (fun z u => by simp only [hessian_gaussianSourcePotential, one_mul, le_refl])
      (fun z => by linarith [hψfloor z]) hψgrowth hQ hQq hQMA y w
    simpa only [div_one] using hh
  have hInv : (J x)⁻¹ ≤ (2 * Real.sqrt B) • (1 : Mat) := by
    apply MatrixQuadraticOrder.upper_of_quadratic (hpos x).inv.isHermitian
    intro w
    have hh := hψupper (e x) w
    rw [← hQq] at hh
    simpa only [e.symm_apply_apply] using hh
  have hfloor := MatrixQuadraticOrder.lower_of_inverse_upper (hpos x)
    (show 0 < 2 * Real.sqrt B by positivity) hInv
  rw [← CaffarelliRegular.quadratic_of_derivative hφ₂ (fderiv_eq_coordinateJacobian _)]
  exact MatrixQuadraticOrder.quadratic_of_lower hfloor v

/-- No initial global Hessian interval is needed for a smooth positive transport. -/
theorem coarse_of_smooth_positive {V φ : E → ℝ} (hV : Regular V)
    (hφ : ContDiff ℝ ∞ φ) (hcφ : ConvexOn ℝ univ φ)
    (hpos : ∀ x, (coordinateJacobian (gradient φ) x).PosDef)
    (hlaw : Measure.map (gradient φ) (stdGaussian E) =
      volume.withDensity (fun x => ENNReal.ofReal (density V x))) :
    SmoothCoarseGaussianTransport V φ := by
  obtain ⟨_, b, B, hb, hbB, hbounds⟩ := hV.1
  have hB := hb.trans_le hbB
  refine ⟨hφ, hcφ, ⟨(2 * Real.sqrt B)⁻¹, 2 * Real.sqrt (1 / b), by positivity,
    by positivity, ?_⟩, hlaw⟩
  intro x v
  exact ⟨hessian_lower hV hφ hcφ hpos hlaw hB (fun y w => (hbounds y w).2) x v,
    hessian_upper hV (hφ.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
      hcφ hpos hlaw hb hB.le (fun y w => (hbounds y w).1) (fun y w => (hbounds y w).2) x v⟩

end Submission.Obl.Root.SmoothTransportContraction
