-- Adapted from this LOT tree, o047/x0089 at 623680e, Submission/Obl/Weinstein__abelianInsertedHeatCoefficient/Geometry/ChartCutoff.lean.
-- Adapted from this LOT tree, o020/x0036 at 988ad35, Submission/Obl/Weinstein__chargeBoundInFixedGrading/ChartCutoff.lean.
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.ChartGauge
import Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry.LocalParametrix

/-! # Commuting a spatial cutoff through the coordinate Dirac square -/

namespace Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry

open Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame Submission.Lib.FramedWeitzenbock
open NavierStokesR3.Comparison Filter
open scoped Topology ContDiff

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def cutoffSymbol (X : Fin 3 → V → V) (χ : V → ℝ) (x : V) : SpinEnd :=
  ∑ i, fderiv ℝ χ x (X i x) • cliffL i

theorem chartDirac_real_product (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {χ : V → ℝ} {s : V → Spinor} {x : V}
    (hχ : DifferentiableAt ℝ χ x) (hs : DifferentiableAt ℝ s x) :
    chartDirac X Y (fun y ↦ χ y • s y) x =
      χ x • chartDirac X Y s x + cutoffSymbol X χ x (s x) := by
  have hd := hχ.hasFDerivAt.smul hs.hasFDerivAt
  change HasFDerivAt (fun y ↦ χ y • s y) _ x at hd
  rw [chartDirac,hd.fderiv,chartDirac]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_add,
    ContinuousLinearMap.map_smul_of_tower,smul_add,Finset.sum_add_distrib,
    Finset.smul_sum,cutoffSymbol,sum_apply]
  abel

private theorem chartDirac_add (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {s u : V → Spinor} {x : V} (hs : DifferentiableAt ℝ s x) (hu : DifferentiableAt ℝ u x) :
    chartDirac X Y (fun y ↦ s y + u y) x = chartDirac X Y s x + chartDirac X Y u x := by
  simp only [chartDirac,fderiv_fun_add hs hu, add_apply,map_add,Finset.sum_add_distrib]
  abel

theorem chartDirac_scalar_differentiable (X : Fin 3 → V → V) (Y : V → SpinEnd)
    {g : V → ℝ} (hg : ContDiff ℝ 2 g) (x : V) (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (hY : DifferentiableAt ℝ Y x) (v : Spinor) :
    DifferentiableAt ℝ (chartDirac X Y (fun y ↦ g y • v)) x := by
  have h := funext fun y ↦ chartDirac_scalar X Y (hg.differentiable (by norm_num) y) v
  rw [h]
  have hd := (hg.contDiffAt.fderiv_right (x₀ := x) (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he := (((ContinuousLinearMap.apply ℂ Spinor v).restrictScalars ℝ).hasFDerivAt.comp x
    hY.hasFDerivAt).differentiableAt
  apply DifferentiableAt.add
  · exact DifferentiableAt.fun_sum fun i _ ↦ (hd.clm_apply (hX i)).smul_const _
  · exact (hg.differentiable (by norm_num) x).smul he

private theorem three_norm_bound (f : Fin 3 → Spinor) (K : ℝ) (hf : ∀ i, ‖f i‖ ≤ K) :
    ‖∑ i, f i‖ ≤ 3*K := calc
  _ ≤ ∑ i, ‖f i‖ := norm_sum_le ..
  _ ≤ ∑ _i : Fin 3, K := Finset.sum_le_sum fun i _ ↦ hf i
  _ = _ := by simp

/-- A cutoff introduces only the first spatial derivative of the Gaussian
and one undifferentiated power of the potential. -/
theorem chartDirac_cutoff_commutator (X : Fin 3 → V → V) (Y : V → SpinEnd)
    (χ g : V → ℝ) (x : V) (v : Spinor) (hg : ContDiff ℝ 2 g)
    (hχ : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ χ y) (hX : ∀ i, DifferentiableAt ℝ (X i) x)
    (hY : DifferentiableAt ℝ Y x) (hA : DifferentiableAt ℝ (cutoffSymbol X χ) x)
    {w a : ℝ} (hw : ∀ i, |fderiv ℝ g x (X i x)| ≤ w)
    (ha : ∀ i, ‖fderiv ℝ (cutoffSymbol X χ) x (X i x)‖ ≤ a) (hgp : 0 ≤ g x) :
    ‖chartDirac X Y (chartDirac X Y (fun y ↦ χ y • g y • v)) x -
      χ x • chartDirac X Y (chartDirac X Y (fun y ↦ g y • v)) x‖ ≤
      (6*w*‖cutoffSymbol X χ x‖ + 3*g x*a + 2*g x*‖Y x‖*‖cutoffSymbol X χ x‖)*‖v‖ := by
  let A := cutoffSymbol X χ
  let s := fun y ↦ g y • v
  let D := chartDirac X Y
  have hdg := hg.differentiable (by norm_num)
  have hχ₀ := hχ.self_of_nhds
  have he : D (fun y ↦ χ y • s y) =ᶠ[𝓝 x] fun y ↦ χ y • D s y + A y (s y) := by
    filter_upwards [hχ] with y hy
    exact chartDirac_real_product X Y hy ((hdg y).smul_const _)
  have h₁ : DifferentiableAt ℝ (D s) x := chartDirac_scalar_differentiable X Y hg x hX hY v
  have hA₁ : DifferentiableAt ℝ A x := hA
  have hdAv := ((ContinuousLinearMap.apply ℂ Spinor v).restrictScalars ℝ).hasFDerivAt.comp x hA₁.hasFDerivAt
  have hd := (hdg x).hasFDerivAt.smul hdAv
  have hfun : (fun y ↦ A y (s y)) = (fun y ↦ g y • A y v) :=
    funext fun y ↦ ContinuousLinearMap.map_smul_of_tower (A y) (g y) v
  have hAs : DifferentiableAt ℝ (fun y ↦ A y (s y)) x := by
    rw [hfun]
    exact hd.differentiableAt
  have hχD : DifferentiableAt ℝ (fun y ↦ χ y • D s y) x := hχ₀.smul h₁
  have hh : D (D (fun y ↦ χ y • s y)) x - χ x • D (D s) x =
      A x (D s x) + D (fun y ↦ A y (s y)) x := by
    change chartDirac X Y (D (fun y ↦ χ y • s y)) x - _ = _
    rw [chartDirac_congr_nhds X Y he,chartDirac_add X Y hχD hAs,
      chartDirac_real_product X Y hχ₀ h₁]
    change χ x • D (D s) x + A x (D s x) + D (fun y ↦ A y (s y)) x - _ = _
    abel
  change ‖D (D (fun y ↦ χ y • s y)) x - χ x • D (D s) x‖ ≤ _
  rw [hh]
  have hDs : ‖D s x‖ ≤ 3*(w*‖v‖) + (g x)*(‖Y x‖*‖v‖) := by
    rw [show D s x = _ from chartDirac_scalar X Y (hdg x) v]
    apply (norm_add_le ..).trans (add_le_add ?_ ?_)
    · apply three_norm_bound
      intro i
      rw [norm_smul,cliff_preserves_norm]
      exact mul_le_mul_of_nonneg_right (hw i) (norm_nonneg v)
    · rw [norm_smul,Real.norm_of_nonneg hgp]
      exact mul_le_mul_of_nonneg_left ((Y x).le_opNorm _) hgp
  have hAop := ((A x).le_opNorm (D s x)).trans (mul_le_mul_of_nonneg_left hDs (norm_nonneg (A x)))
  have hd' (u) : fderiv ℝ (fun y ↦ A y (s y)) x u =
      g x • (fderiv ℝ A x u) v + fderiv ℝ g x u • A x v := by
    rw [hfun]
    exact DFunLike.congr_fun hd.fderiv u
  have hsum : ‖∑ i, cliffL i (fderiv ℝ (fun y ↦ A y (s y)) x (X i x))‖ ≤
      3*(g x*(a*‖v‖) + w*(‖A x‖*‖v‖)) := by
    apply three_norm_bound
    intro i
    rw [cliff_preserves_norm,hd']
    apply (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul,Real.norm_of_nonneg hgp]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ A x (X i x)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg v))) hgp
    · rw [norm_smul]
      exact mul_le_mul (hw i) ((A x).le_opNorm v) (norm_nonneg _) ((abs_nonneg _).trans (hw i))
  have hz : ‖Y x (A x (s x))‖ ≤ ‖Y x‖*(g x*(‖A x‖*‖v‖)) := by
    change ‖Y x (A x (g x • v))‖ ≤ _
    rw [ContinuousLinearMap.map_smul_of_tower]
    apply ((Y x).le_opNorm _).trans
    rw [norm_smul,Real.norm_of_nonneg hgp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((A x).le_opNorm _) hgp) (norm_nonneg (Y x))
  have hDAs := (norm_add_le (∑ i, cliffL i (fderiv ℝ (fun y ↦ A y (s y)) x (X i x)))
    (Y x (A x (s x)))).trans (add_le_add hsum hz)
  apply (norm_add_le ..).trans
  change ‖A x (D s x)‖ + ‖∑ i, cliffL i (fderiv ℝ (fun y ↦ A y (s y)) x (X i x)) +
    Y x (A x (s x))‖ ≤ (6*w*‖A x‖+3*g x*a+2*g x*‖Y x‖*‖A x‖)*‖v‖
  linarith only [hAop,hDAs]

/-- Smooth cutoffs with bounded first two spatial derivatives yield uniform
bounds on the two coefficients of their commutator with the Dirac square. -/
theorem cutoffSymbol_bounds (X : Fin 3 → V → V) (χ : V → ℝ)
    (x : V) (hd : DifferentiableAt ℝ (fderiv ℝ χ) x)
    (hX : ∀ i, DifferentiableAt ℝ (X i) x) {m c₁ c₂ : ℝ}
    (hm : 0 ≤ m) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsize : ∀ i, ‖X i x‖ ≤ m) (hXm : ∀ i, ‖fderiv ℝ (X i) x‖ ≤ m)
    (hχ₁ : ‖fderiv ℝ χ x‖ ≤ c₁) (hχ₂ : ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ c₂) :
    DifferentiableAt ℝ (cutoffSymbol X χ) x ∧ ‖cutoffSymbol X χ x‖ ≤ 3*c₁*m ∧
      ∀ i, ‖fderiv ℝ (cutoffSymbol X χ) x (X i x)‖ ≤ 3*(c₁+c₂)*m^2 := by
  have hc i : ‖cliffL i‖ ≤ 1 := (cliffL i).opNorm_le_bound zero_le_one fun v ↦ by
    simp only [cliff_preserves_norm,one_mul,le_refl]
  let d := fderiv ℝ χ
  let dd := fderiv ℝ d x
  have hw (j) := hd.hasFDerivAt.clm_apply (hX j).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ (hw j).smul_const (cliffL j)
  change HasFDerivAt (cutoffSymbol X χ) _ x at h
  refine ⟨h.differentiableAt,?_,?_⟩
  · calc
      _ ≤ ∑ j, ‖d x (X j x) • cliffL j‖ := norm_sum_le ..
      _ ≤ ∑ _j : Fin 3, (c₁*m) := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]
        calc
          _ ≤ ‖d x (X j x)‖ := mul_le_of_le_one_right (norm_nonneg _) (hc _)
          _ ≤ _ := ((d x).le_opNorm _).trans (mul_le_mul hχ₁ (hsize _) (norm_nonneg _) hc₁)
      _ = _ := by simp; ring
  · intro i
    have heq : fderiv ℝ (cutoffSymbol X χ) x (X i x) =
        ∑ j, (d x (fderiv ℝ (X j) x (X i x)) + dd (X i x) (X j x)) • cliffL j := by
      rw [h.fderiv]; simp only [sum_apply]; rfl
    rw [heq]
    calc
      _ ≤ ∑ j, ‖(d x (fderiv ℝ (X j) x (X i x)) + dd (X i x) (X j x)) • cliffL j‖ :=
        norm_sum_le ..
      _ ≤ ∑ _j : Fin 3, ((c₁+c₂)*m^2) := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_smul]
        apply (mul_le_of_le_one_right (norm_nonneg _) (hc j)).trans
        apply (norm_add_le ..).trans
        calc
          _ ≤ c₁*(m*m) + c₂*m*m := add_le_add
            (((d x).le_opNorm _).trans (mul_le_mul hχ₁ ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul (hXm j) (hsize i) (norm_nonneg _) hm)) (norm_nonneg _) hc₁))
            ((dd.le_opNorm₂ ..).trans (mul_le_mul (mul_le_mul hχ₂ (hsize i) (norm_nonneg _) hc₂)
              (hsize j) (norm_nonneg _) (mul_nonneg hc₂ hm)))
          _ = _ := by ring
      _ = _ := by simp; ring


end
end Submission.Obl.Weinstein__localizedMagneticHeatResidual.Geometry
