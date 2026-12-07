-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/LocalParametrix.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/LocalParametrix.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.TrialColumn
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.ParabolicScale

/-! # Radial Gaussian parametrix on a normalized coordinate chart -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock NavierStokesR3.Comparison
open scoped RealInnerProductSpace

noncomputable section

private theorem gaussian_gradient_bound {t : ℝ} (ht : 0 < t) (x u : HeatSpace) :
    |fderiv ℝ (heatKernel t) x u| ≤ ‖x‖/(2*t)*heatKernel t x*‖u‖ := by
  rw [(hasFDerivAt_heatKernel ht x).fderiv]
  change |(-(heatKernel t x/(2*t))) * ⟪x,u⟫| ≤ _
  have hg := heatKernel_nonneg ht.le x
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ heatKernel t x/(2*t))]
  calc
    _ ≤ (heatKernel t x/(2*t))*(‖x‖*‖u‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ..) (by positivity)
    _ = _ := by ring

private theorem bounded_frozen_amplitude {m r t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hrt : r*t ≤ 1) (e : OrthonormalBasis (Fin 3) ℝ HeatSpace)
    (F : BilinearForm HeatSpace) (hF : ‖F‖ ≤ m*r) (v : Spinor) :
    let b (i : Fin 3) := F (e (i+1)) (e (i+2))
    (∑ i, b i^2) ≤ 3*(m*r)^2 ∧
      ‖magneticAmplitude t b v‖ ≤ (1+‖cliffPotentialMap‖*m)*‖v‖ := by
  let b (i : Fin 3) := F (e (i+1)) (e (i+2))
  have hb (i) : |b i| ≤ m*r := by
    have hh := F.le_opNorm₂ (e (i+1)) (e (i+2))
    simp only [e.norm_eq_one,mul_one] at hh
    exact hh.trans hF
  have hbn : ‖b‖ ≤ m*r := (pi_norm_le_iff_of_nonneg (mul_nonneg hm hr)).2 hb
  constructor
  · calc
      _ ≤ ∑ _i : Fin 3, (m*r)^2 := Finset.sum_le_sum fun i _ ↦ by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (b i)) (hb i) 2
      _ = _ := by simp
  · change ‖v + t • spinCliffImag b v‖ ≤ _
    rw [← cliffPotentialMap_apply]
    have hT : ‖t • cliffPotentialMap b v‖ ≤ ‖cliffPotentialMap‖*m*‖v‖ := calc
      _ = t*‖cliffPotentialMap b v‖ := by rw [norm_smul,Real.norm_of_nonneg ht]
      _ ≤ t*(‖cliffPotentialMap‖*(m*r)*‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ ht
        exact ((cliffPotentialMap b).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          ((cliffPotentialMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbn (norm_nonneg cliffPotentialMap)))
          (norm_nonneg v))
      _ = (‖cliffPotentialMap‖*m*‖v‖)*(r*t) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hrt
    linarith only [norm_add_le v (t • cliffPotentialMap b v),hT]

private theorem jet_scale_bound
    (e : OrthonormalBasis (Fin 3) ℝ HeatSpace)
    {Z : HeatSpace → SpinEnd} {Q : HeatSpace → Covector HeatSpace}
    {X : Fin 3 → HeatSpace → HeatSpace} (F : BilinearForm HeatSpace) {x : HeatSpace}
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    {m r : ℝ} (hm : 0 ≤ m) (hr : 1 ≤ r)
    (hsize : ∀ j, ‖X j x‖ ≤ m) (hdev : ∀ j, ‖X j x - e j‖ ≤ m*‖x‖)
    (hXm : ∀ j, ‖fderiv ℝ (X j) x‖ ≤ m) (hZm : ‖fderiv ℝ Z x‖ ≤ m)
    (hF : ‖F‖ ≤ m*r) (hQm : ‖Q x‖ ≤ m*r*‖x‖)
    (hjet : ‖fderiv ℝ Q x - (1/2:ℝ) • F‖ ≤ m*r*Real.sqrt r*‖x‖) (i : Fin 3) :
    ‖fderiv ℝ (chartPotential Z Q X) x (X i x) - spinCliffImag (fun j ↦ F (e i) (e j)/2)‖ ≤
      (m^2+‖cliffPotentialMap‖*(2*m^3+m^2*(m+1)/2)) *
        (1+r*Real.sqrt r*‖x‖) := by
  have hr' : 0 ≤ r := by linarith
  have hsr := Real.one_le_sqrt.2 hr
  have hrz : r*‖x‖ ≤ r*Real.sqrt r*‖x‖ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr' hsr) (norm_nonneg _)
  have h := chartPotential_jet_bound e F hZ hQ hX hm (by positivity) (by positivity)
    hsize hdev hXm hjet i
  apply h.trans
  calc
    _ ≤ m*m + ‖cliffPotentialMap‖ * ((m*r*‖x‖)*m^2 +
        (m*r*Real.sqrt r*‖x‖)*m^2 + (m*r)*(m*‖x‖)*(m+1)/2) := by gcongr
    _ = m^2 + ‖cliffPotentialMap‖ * ((m^3+m^2*(m+1)/2)*(r*‖x‖) +
        m^3*(r*Real.sqrt r*‖x‖)) := by ring
    _ ≤ m^2 + ‖cliffPotentialMap‖ * ((m^3+m^2*(m+1)/2)*(r*Real.sqrt r*‖x‖) +
        m^3*(r*Real.sqrt r*‖x‖)) := by gcongr
    _ ≤ _ := by
      have h₁ : 0 ≤ ‖cliffPotentialMap‖*(2*m^3+m^2*(m+1)/2) := by positivity
      have h₂ : 0 ≤ m^2*(r*Real.sqrt r*‖x‖) := by positivity
      linarith only [h₁,h₂]

private theorem zeroth_scale_bound
    {Z : HeatSpace → SpinEnd} {Q : HeatSpace → Covector HeatSpace}
    {X : Fin 3 → HeatSpace → HeatSpace} {x : HeatSpace} {m r : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r)
    (hsize : ∀ j, ‖X j x‖ ≤ m) (hZm : ‖Z x‖ ≤ m) (hQm : ‖Q x‖ ≤ m*r*‖x‖) :
    ‖chartPotential Z Q X x‖^2 ≤
      (2*m^2 + 2*(‖cliffPotentialMap‖*m^2)^2) * (1 + r^2*‖x‖^2) := by
  have hbn : ‖fun j ↦ Q x (X j x)‖ ≤ (m*r*‖x‖)*m :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ((Q x).le_opNorm _).trans
      (mul_le_mul hQm (hsize j) (norm_nonneg _) (by positivity))
  let a := ‖cliffPotentialMap‖*m^2
  have h : ‖chartPotential Z Q X x‖ ≤ m+a*(r*‖x‖) := calc
    _ ≤ ‖Z x‖ + ‖cliffPotentialMap (fun j ↦ Q x (X j x))‖ := norm_add_le .. 
    _ ≤ m + ‖cliffPotentialMap‖*((m*r*‖x‖)*m) := add_le_add hZm
      ((cliffPotentialMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left hbn (norm_nonneg _)))
    _ = _ := by dsimp [a]; ring
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  change _ ≤ (2*m^2+2*a^2)*(1+r^2*‖x‖^2)
  nlinarith only [sq_nonneg (m-a*(r*‖x‖)),sq_nonneg a,sq_nonneg (m*(r*‖x‖))]

/-- On a normalized chart the interior heat residual is controlled by a
Gaussian of twice the variance. The constant is uniform in the curvature and
time scales. The radial hypotheses are supplied by radialForm_estimates. -/
theorem local_parametrix_bound (m : ℝ) (hm : 0 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀
      (e : OrthonormalBasis (Fin 3) ℝ HeatSpace)
      (Z : HeatSpace → SpinEnd) (Q : HeatSpace → Covector HeatSpace)
      (X : Fin 3 → HeatSpace → HeatSpace) (F : BilinearForm HeatSpace)
      (r t : ℝ) (x : HeatSpace) (v : Spinor),
      1 ≤ r → 0 < t → r*t ≤ 1 → (∀ u w, F u w = -F w u) →
      DifferentiableAt ℝ Z x → DifferentiableAt ℝ Q x → (∀ i, DifferentiableAt ℝ (X i) x) →
      (∀ i, ‖X i x‖ ≤ m) → (∀ i, ‖X i x-e i‖ ≤ m*‖x‖) →
      (∀ i, ‖fderiv ℝ (X i) x‖ ≤ m) → ‖Z x‖ ≤ m → ‖fderiv ℝ Z x‖ ≤ m →
      ‖F‖ ≤ m*r → Q x x = 0 → ‖Q x‖ ≤ m*r*‖x‖ →
      ‖fderiv ℝ Q x - (1/2:ℝ) • F‖ ≤ m*r*Real.sqrt r*‖x‖ →
      let B (i : Fin 3) := F (e (i+1)) (e (i+2))
      let Y := chartPotential Z Q X
      ‖deriv (fun s ↦ trialColumn B v s x) t + chartDirac X Y (chartDirac X Y (trialColumn B v t)) x‖ ≤
        C * (1/Real.sqrt t + r*Real.sqrt r*Real.sqrt t + r^2*t) * heatKernel (2*t) x * ‖v‖ := by
  obtain ⟨S,hS,hgauss⟩ := parabolic_residual_envelope
  let cy := m^2 + ‖cliffPotentialMap‖*(2*m^3+m^2*(m+1)/2)
  let cz := 2*m^2 + 2*(‖cliffPotentialMap‖*m^2)^2
  let ca := 1+‖cliffPotentialMap‖*m
  let c := 3*m*(m+1) + 9*m^2 + 3*cy + 6*m^2 + 3*m^2*(m+1) + cz
  have hcy : 0 ≤ cy := by dsimp [cy]; positivity
  have hcz : 0 ≤ cz := by dsimp [cz]; positivity
  have hca : 0 ≤ ca := by dsimp [ca]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨(c*ca+3*m^2)*S,by positivity,?_⟩
  intro e Z Q X F r t x v hr ht hrt hFa hZ hQ hX hsize hdev hXm hZm hdZm hF hrad hQm hjet
  dsimp only
  let z := ‖x‖
  let G := heatKernel t x
  let W := spatialErrorWeight r t z
  let Y := chartPotential Z Q X
  let F₀ i j := F (e i) (e j)
  let b i := Q x (X i x)
  let B (i : Fin 3) := F₀ (i+1) (i+2)
  let d := fderiv ℝ (heatKernel t) x
  let H i := fderiv ℝ (fderiv ℝ (heatKernel t)) x (X i x) (X i x)
  let g' := deriv (fun s ↦ heatKernel s x) t
  let j₀ := z/(2*t)*G*m^2
  let w₀ := z/(2*t)*G*m
  let y₀ := cy*(1+r*Real.sqrt r*z)
  have hr' : 0 ≤ r := by linarith
  have hz : 0 ≤ z := norm_nonneg x
  have hg : 0 ≤ G := heatKernel_nonneg ht.le x
  have hW₁ : z/t + z^3/t^2 ≤ W := by
    dsimp only [W,spatialErrorWeight]; linarith only [show 0 ≤ r*Real.sqrt r*z by positivity,
      show 0 ≤ r*z^3/t by positivity, show 0 ≤ r^2*(z^2+t) by positivity]
  have hW₂ : 1+r*Real.sqrt r*z ≤ W := by
    dsimp only [W,spatialErrorWeight]; linarith only [show 0 ≤ z/t by positivity,
      show 0 ≤ z^3/t^2 by positivity,show 0 ≤ r*z^3/t by positivity,show 0 ≤ r^2*(z^2+t) by positivity]
  have hW₃ : r*z^3/t ≤ W := by
    dsimp only [W,spatialErrorWeight]; linarith only [show 0 ≤ z/t by positivity,
      show 0 ≤ z^3/t^2 by positivity,show 0 ≤ r*Real.sqrt r*z by positivity,show 0 ≤ r^2*(z^2+t) by positivity]
  have hW₄ : 1 + r^2*z^2 + r^2*t ≤ W := by
    dsimp only [W,spatialErrorWeight]; linarith only [show 0 ≤ z/t by positivity,
      show 0 ≤ z^3/t^2 by positivity,show 0 ≤ r*Real.sqrt r*z by positivity,show 0 ≤ r*z^3/t by positivity]
  have hW : 0 ≤ W := (by positivity : 0 ≤ r*z^3/t).trans hW₃
  have hzW : z/(2*t) ≤ W := by
    have h₁ : 0 ≤ z/t := by positivity
    linarith only [hW₁, h₁, show 0 ≤ z^3/t^2 by positivity,show z/(2*t) = (z/t)/2 by ring]
  have hj (i j) : |d (fderiv ℝ (X j) x (X i x))| ≤ j₀ := by
    exact (gaussian_gradient_bound ht x _).trans (mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul (hXm j) (hsize i) (norm_nonneg _) hm).trans_eq
        (sq m).symm)) (by positivity : 0 ≤ z/(2*t)*G))
  have hw (i) : |d (X i x)| ≤ w₀ := (gaussian_gradient_bound ht x _).trans
    (mul_le_mul_of_nonneg_left (hsize i) (by positivity : 0 ≤ z/(2*t)*G))
  have hy := jet_scale_bound e F hZ hQ hX hm hr hsize hdev hXm hdZm hF hQm hjet
  have hval : Y x = Z x + spinCliffImag b := by rw [← cliffPotentialMap_apply]; rfl
  have hres := trialColumn_residual ht x X Y (Z x) F₀ b (fun i j ↦ hFa (e i) (e j)) hX
    (chartPotential_jet hZ hQ hX).1 hval v hj hw hy
  have hmetric : |g' - ∑ i, H i| ≤ (3*m*(m+1))*(W*G) := by
    rw [abs_sub_comm]
    apply (gaussian_frame_defect ht x e (fun i ↦ X i x) hm (by positivity) hsize hdev).trans
    calc
      _ = (3*m*(m+1))*((z^3/t^2/4+z/t/2)*G) := by dsimp only [G,z]; ring
      _ ≤ (3*m*(m+1))*(W*G) := by
        have : z^3/t^2/4 + z/t/2 ≤ W := by
          linarith only [hW₁,show 0 ≤ z^3/t^2 by positivity,show 0 ≤ z/t by positivity]
        gcongr
  have hjW : 9*j₀ ≤ 9*m^2*(W*G) := by
    change 9*(z/(2*t)*G*m^2) ≤ _
    calc
      _ = (9*m^2)*(z/(2*t)*G) := by ring
      _ ≤ _ := by gcongr
  have hwW : 6*w₀*‖Z x‖ ≤ 6*m^2*(W*G) := by
    calc
      _ ≤ 6*(z/(2*t)*G*m)*m := mul_le_mul_of_nonneg_left hZm (by positivity)
      _ = (6*m^2)*(z/(2*t)*G) := by ring
      _ ≤ _ := by gcongr
  have hyW : 3*G*y₀ ≤ 3*cy*(W*G) := by
    change 3*G*(cy*(1+r*Real.sqrt r*z)) ≤ _
    calc
      _ = (3*cy)*((1+r*Real.sqrt r*z)*G) := by ring
      _ ≤ _ := by gcongr
  have hdW : 2*|∑ i, b i*d (X i x)| ≤ 3*m^2*(m+1)*(W*G) := by
    have hh := gaussian_radial_drift ht x e (fun i ↦ X i x) (Q x) hrad hm (by positivity) hsize hdev
    calc
      _ ≤ 2*(3*((m*r*z)*z)*(m*z)*(m+1)*(G/(2*t))) := by
        apply mul_le_mul_of_nonneg_left (hh.trans ?_) (by norm_num)
        dsimp only [z,G]; gcongr
      _ = (3*m^2*(m+1))*((r*z^3/t)*G) := by ring
      _ ≤ _ := by gcongr
  have hY := zeroth_scale_bound hm hr' hsize hZm hQm
  have hYW : G*‖Y x‖^2 ≤ cz*(W*G) := by
    have hh : 1+r^2*z^2 ≤ W := by linarith only [hW₄,show 0 ≤ r^2*t by positivity]
    have h' := mul_le_mul_of_nonneg_left (hY.trans (mul_le_mul_of_nonneg_left hh hcz)) hg
    linarith only [h']
  have hbound :
      |g'-∑ i, H i| + (9*j₀+3*G*y₀+6*w₀*‖Z x‖+2*|∑ i, b i*d (X i x)| + G*‖Y x‖^2) ≤ c*(W*G) := by
    dsimp only [c]
    linarith only [hmetric,hjW,hwW,hyW,hdW,hYW]
  obtain ⟨hb,ha⟩ := bounded_frozen_amplitude hm hr' ht.le hrt e F hF v
  have htW : G*t*(∑ i, B i^2)*‖v‖ ≤ (3*m^2)*(W*G)*‖v‖ := by
    have hh : r^2*t ≤ W := by linarith only [hW₄,show 0 ≤ r^2*z^2 by positivity]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
    calc
      _ ≤ G*t*(3*(m*r)^2) := mul_le_mul_of_nonneg_left hb (mul_nonneg hg ht.le)
      _ = (3*m^2)*((r^2*t)*G) := by ring
      _ ≤ _ := by gcongr
  have hpre := add_le_add (mul_le_mul hbound ha (norm_nonneg _) (by positivity)) htW
  apply hres.trans (hpre.trans ?_)
  calc
    _ = (c*ca+3*m^2)*(G*W)*‖v‖ := by dsimp only [ca]; ring
    _ ≤ (c*ca+3*m^2)*(S*(1/Real.sqrt t + r*Real.sqrt r*Real.sqrt t+r^2*t)*heatKernel (2*t) x)*‖v‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hgauss hr ht hrt x) (by positivity)) (norm_nonneg v)
    _ = _ := by ring

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
