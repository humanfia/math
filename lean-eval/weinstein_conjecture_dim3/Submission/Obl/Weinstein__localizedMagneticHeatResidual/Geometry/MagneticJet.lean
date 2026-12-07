-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/MagneticJet.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/MagneticJet.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.DiracColumn
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.RadialExpansion
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.Gaussian

/-! # Differentiating the radial potential in a variable orthonormal frame -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open scoped RealInnerProductSpace

noncomputable section

theorem cliff_preserves_norm (i : Fin 3) (v : Spinor) : ‖cliffL i v‖ = ‖v‖ := by
  fin_cases i <;> simp [cliff,Prod.norm_def,max_comm]

/-- Real-linear dependence of the Dirac potential on its three components. -/
def cliffPotentialMap : (Fin 3 → ℝ) →L[ℝ] SpinEnd :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight (Complex.I • cliffL j)

theorem cliffPotentialMap_apply (a : Fin 3 → ℝ) : cliffPotentialMap a = spinCliffImag a := by
  simp only [cliffPotentialMap, spinCliffImag, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, ← smul_assoc, Complex.real_smul, imagCoeff_apply,
    mul_comm Complex.I]

/-- Assemble the background zeroth-order matrix and the potential in the local frame. -/
def chartPotential {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Z : V → SpinEnd) (Q : V → Covector V) (X : Fin 3 → V → V) (x : V) : SpinEnd :=
  Z x + cliffPotentialMap (fun j ↦ Q x (X j x))

theorem chartPotential_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Z : V → SpinEnd} {Q : V → Covector V} {X : Fin 3 → V → V} {x : V}
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hX : ∀ i, DifferentiableAt ℝ (X i) x) :
    DifferentiableAt ℝ (chartPotential Z Q X) x ∧ ∀ v,
      fderiv ℝ (chartPotential Z Q X) x v =
        fderiv ℝ Z x v + cliffPotentialMap (fun j ↦
          Q x (fderiv ℝ (X j) x v) + fderiv ℝ Q x v (X j x)) := by
  have he (j) := hQ.hasFDerivAt.clm_apply (hX j).hasFDerivAt
  have h := hZ.hasFDerivAt.add (cliffPotentialMap.hasFDerivAt.comp x (hasFDerivAt_pi.2 he))
  change HasFDerivAt (chartPotential Z Q X) _ x at h
  exact ⟨h.differentiableAt, fun v ↦ DFunLike.congr_fun h.fderiv v⟩

/-- Compare the first jet of the local potential with the skew half-curvature
at the chart center. All parameters are spatial operator-norm bounds. -/
theorem chartPotential_jet_bound
    (e : OrthonormalBasis (Fin 3) ℝ HeatSpace)
    {Z : HeatSpace → SpinEnd} {Q : HeatSpace → Covector HeatSpace}
    {X : Fin 3 → HeatSpace → HeatSpace} (F : BilinearForm HeatSpace) {x : HeatSpace}
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    {m δ E : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (hsize : ∀ j, ‖X j x‖ ≤ m) (hdev : ∀ j, ‖X j x - e j‖ ≤ δ)
    (hXm : ∀ j, ‖fderiv ℝ (X j) x‖ ≤ m)
    (hjet : ‖fderiv ℝ Q x - (1/2:ℝ) • F‖ ≤ E) (i : Fin 3) :
    ‖fderiv ℝ (chartPotential Z Q X) x (X i x) -
      spinCliffImag (fun j ↦ F (e i) (e j)/2)‖ ≤
      ‖fderiv ℝ Z x‖*m + ‖cliffPotentialMap‖*
        (‖Q x‖*m^2 + E*m^2 + ‖F‖*δ*(m+1)/2) := by
  let u := X i x
  let d := fderiv ℝ Q x - (1/2:ℝ) • F
  have hu : ‖u‖ ≤ m := hsize i
  have hd : ‖d‖ ≤ E := hjet
  let err (j : Fin 3) := Q x (fderiv ℝ (X j) x u) + fderiv ℝ Q x u (X j x) - F (e i) (e j)/2
  have he (j) : err j = Q x (fderiv ℝ (X j) x u) + d u (X j x) +
      (F (u-e i) (X j x) + F (e i) (X j x-e j))/2 := by
    simp [err,d,map_sub]
    ring
  have hb (j) : |err j| ≤ ‖Q x‖*m^2 + E*m^2 + ‖F‖*δ*(m+1)/2 := by
    have h₁ : |Q x (fderiv ℝ (X j) x u)| ≤ ‖Q x‖*m^2 := by
      calc
        _ ≤ ‖Q x‖ * ‖fderiv ℝ (X j) x u‖ := (Q x).le_opNorm _
        _ ≤ ‖Q x‖ * (‖fderiv ℝ (X j) x‖*‖u‖) := by gcongr; exact ContinuousLinearMap.le_opNorm .. 
        _ ≤ ‖Q x‖ * (m*m) := mul_le_mul_of_nonneg_left (mul_le_mul (hXm j) hu (norm_nonneg _) hm) (norm_nonneg _)
        _ = _ := by ring
    have h₂ : |d u (X j x)| ≤ E*m^2 := by
      calc
        _ ≤ ‖d‖*‖u‖*‖X j x‖ := d.le_opNorm₂ .. 
        _ ≤ E*m*m := mul_le_mul (mul_le_mul hd hu (norm_nonneg _) hE) (hsize j) (norm_nonneg _) (mul_nonneg hE hm)
        _ = _ := by ring
    have h₃ : |F (u-e i) (X j x)| ≤ ‖F‖*δ*m :=
      (F.le_opNorm₂ (u-e i) (X j x)).trans (mul_le_mul
        (mul_le_mul_of_nonneg_left (hdev i) (norm_nonneg F)) (hsize j) (norm_nonneg _)
        (mul_nonneg (norm_nonneg F) hδ))
    have h₄ : |F (e i) (X j x-e j)| ≤ ‖F‖*δ := by
      have hh := F.le_opNorm₂ (e i) (X j x-e j)
      rw [e.norm_eq_one,mul_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (hdev j) (norm_nonneg F))
    rw [he]
    have ht := abs_add_le (F (u-e i) (X j x)) (F (e i) (X j x-e j))
    have hh := abs_add_le (Q x (fderiv ℝ (X j) x u)) (d u (X j x))
    have ha := abs_add_le (Q x (fderiv ℝ (X j) x u) + d u (X j x))
      ((F (u-e i) (X j x) + F (e i) (X j x-e j))/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ha
    linarith only [ha,hh,ht,h₁,h₂,h₃,h₄]
  have he' := (pi_norm_le_iff_of_nonneg (x := err) (by positivity :
    0 ≤ ‖Q x‖*m^2 + E*m^2 + ‖F‖*δ*(m+1)/2)).2 hb
  have heq : fderiv ℝ (chartPotential Z Q X) x (X i x) -
      spinCliffImag (fun j ↦ F (e i) (e j)/2) =
      fderiv ℝ Z x u + cliffPotentialMap err := by
    rw [(chartPotential_jet hZ hQ hX).2, ← cliffPotentialMap_apply, add_sub_assoc, ← map_sub]
    rfl
  rw [heq]
  exact (norm_add_le ..).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))) ((cliffPotentialMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he' (norm_nonneg _))))

end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
