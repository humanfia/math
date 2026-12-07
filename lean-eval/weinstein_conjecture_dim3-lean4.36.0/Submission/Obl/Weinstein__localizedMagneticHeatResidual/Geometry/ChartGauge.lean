-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/ChartGauge.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/ChartGauge.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.MagneticJet

/-! # Local unitary conjugation of the coordinate Dirac square -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open Filter Set
open scoped Topology ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The local frame sending sections in the radial gauge back to sections in
the original connection when A-Q=dχ. -/
def inverseRadialPhase (χ : V → ℝ) (x : V) : ℂ := Complex.exp ((-χ x : ℝ)*Complex.I)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem inverseRadialPhase_norm (χ : V → ℝ) (x : V) : ‖inverseRadialPhase χ x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem inverseRadialPhase_derivative {χ : V → ℝ} {x : V} (hχ : DifferentiableAt ℝ χ x) :
    DifferentiableAt ℝ (inverseRadialPhase χ) x ∧ ∀ v,
      fderiv ℝ (inverseRadialPhase χ) x v =
        -(Complex.I * (fderiv ℝ χ x v : ℂ)) * inverseRadialPhase χ x := by
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp x hχ.hasFDerivAt.neg).mul_const Complex.I).cexp)
  change HasFDerivAt (inverseRadialPhase χ) _ x at h
  refine ⟨h.differentiableAt,fun v ↦ ?_⟩
  rw [h.fderiv]
  simp [inverseRadialPhase]
  ring

theorem chartDirac_complex_product (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {p : V → ℂ} {s : V → Spinor} {x : V}
    (hp : DifferentiableAt ℝ p x) (hs : DifferentiableAt ℝ s x) :
    chartDirac X Y (fun y ↦ p y • s y) x =
      p x • chartDirac X Y s x + ∑ i, fderiv ℝ p x (X i x) • cliffL i (s x) := by
  have hd := hp.hasFDerivAt.smul hs.hasFDerivAt
  change HasFDerivAt (fun y ↦ p y • s y) _ x at hd
  rw [chartDirac,hd.fderiv,chartDirac]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_add,map_smul,Finset.sum_add_distrib,smul_add,Finset.smul_sum]
  abel

/-- Conjugate D_A to D_Q using the logarithm of their difference at the point. -/
theorem chartDirac_unitary (X : Fin 3 → V → V) (Z : V → SpinEnd)
    (A Q : V → Covector V) (χ : V → ℝ) (s : V → Spinor) (x : V)
    (hQ : A x - Q x = fderiv ℝ χ x) (hχ : DifferentiableAt ℝ χ x)
    (hs : DifferentiableAt ℝ s x) :
    chartDirac X (chartPotential Z A X) (fun y ↦ inverseRadialPhase χ y • s y) x =
      inverseRadialPhase χ x • chartDirac X (chartPotential Z Q X) s x := by
  let p := inverseRadialPhase χ x
  let a j := A x (X j x)
  let b j := Q x (X j x)
  let c j := fderiv ℝ χ x (X j x)
  have hab : a = b + c := by
    ext j
    have hj := DFunLike.congr_fun hQ (X j x)
    change A x (X j x) - Q x (X j x) = _ at hj
    change A x (X j x) = Q x (X j x) + fderiv ℝ χ x (X j x)
    linarith only [hj]
  have hY : chartPotential Z A X x = chartPotential Z Q X x + spinCliffImag c := by
    change Z x + cliffPotentialMap a = Z x + cliffPotentialMap b + _
    rw [hab,map_add,cliffPotentialMap_apply c,add_assoc]
  have hD : chartDirac X (chartPotential Z A X) s x =
      chartDirac X (chartPotential Z Q X) s x + spinCliffImag c (s x) := by
    simp only [chartDirac,hY,add_apply,add_assoc]
  obtain ⟨hp,hd⟩ := inverseRadialPhase_derivative hχ
  rw [chartDirac_complex_product X _ hp hs,hD]
  simp only [smul_add,hd]
  have hrem : p • spinCliffImag c (s x) +
      ∑ j, (-(Complex.I*(c j : ℂ))*p) • cliffL j (s x) = 0 := by
    simp only [spinCliffImag,sum_apply,smul_apply,imagCoeff_apply,Finset.smul_sum,
      smul_smul,← Finset.sum_add_distrib, ← add_smul]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [show p*(Complex.I*(c i : ℂ)) +
      (-(Complex.I*(c i : ℂ))*p) = 0 by ring,zero_smul]
  rw [add_assoc]
  change _ + (p • spinCliffImag c (s x) + ∑ j, (-(Complex.I*(c j : ℂ))*p) • cliffL j (s x)) = _
  rw [hrem,add_zero]

theorem chartDirac_congr_nhds (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {s s' : V → Spinor} {x : V} (he : s =ᶠ[𝓝 x] s') :
    chartDirac X Y s x = chartDirac X Y s' x := by
  rw [chartDirac,chartDirac,he.fderiv_eq,he.eq_of_nhds]

/-- A local gauge identity on a neighborhood also conjugates the second
application, even if the charts or the local gauge have arbitrary values outside. -/
theorem chartDirac_square_unitary (X : Fin 3 → V → V) (Z : V → SpinEnd)
    (A Q : V → Covector V) (χ : V → ℝ) (s : V → Spinor) (x : V)
    (hnear : ∀ᶠ y in 𝓝 x, A y-Q y = fderiv ℝ χ y ∧
      DifferentiableAt ℝ χ y ∧ DifferentiableAt ℝ s y)
    (hDs : DifferentiableAt ℝ (chartDirac X (chartPotential Z Q X) s) x) :
    chartDirac X (chartPotential Z A X)
      (chartDirac X (chartPotential Z A X) (fun y ↦ inverseRadialPhase χ y • s y)) x =
      inverseRadialPhase χ x •
        chartDirac X (chartPotential Z Q X) (chartDirac X (chartPotential Z Q X) s) x := by
  have he : chartDirac X (chartPotential Z A X) (fun y ↦ inverseRadialPhase χ y • s y) =ᶠ[𝓝 x]
      fun y ↦ inverseRadialPhase χ y • chartDirac X (chartPotential Z Q X) s y := by
    filter_upwards [hnear] with y hy
    exact chartDirac_unitary X Z A Q χ s y hy.1 hy.2.1 hy.2.2
  have hp := hnear.self_of_nhds
  rw [← chartDirac_unitary X Z A Q χ _ x hp.1 hp.2.1 hDs]
  exact chartDirac_congr_nhds X _ he

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
