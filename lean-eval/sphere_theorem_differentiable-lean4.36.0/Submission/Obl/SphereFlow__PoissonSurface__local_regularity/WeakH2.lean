import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.DivergenceMollification

open Set MeasureTheory

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time
open Submission.Obl.SphereFlow__SurfaceParabolic__short_time.EuclidAux

theorem integral_sq_add_le {f g : R2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x, (f x + g x) ^ 2 ≤ 2 * (∫ x, f x ^ 2) + 2 * ∫ x, g x ^ 2 := by
  have hdom : Integrable (fun x => 2 * f x ^ 2 + 2 * g x ^ 2) :=
    (hf.integrable_sq.const_mul 2).add (hg.integrable_sq.const_mul 2)
  calc
    _ ≤ ∫ x, 2 * f x ^ 2 + 2 * g x ^ 2 :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hdom
        (Filter.Eventually.of_forall fun x => by nlinarith [sq_nonneg (f x - g x)])
    _ = _ := by rw [integral_add (hf.integrable_sq.const_mul 2) (hg.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]

theorem memLp_sum_fin2 {f : Fin 2 → R2 → ℝ} (hf : ∀ i, MemLp (f i) 2 volume) :
    MemLp (fun x => ∑ i, f i x) 2 volume := by
  convert (hf 0).add (hf 1) using 1
  funext x
  simp [Fin.sum_univ_two]

theorem integral_sq_sum_fin2_le {f : Fin 2 → R2 → ℝ} (hf : ∀ i, MemLp (f i) 2 volume) :
    ∫ x, (∑ i, f i x) ^ 2 ≤ 2 * ∑ i, ∫ x, f i x ^ 2 := by
  simpa only [Fin.sum_univ_two, mul_add] using integral_sq_add_le (hf 0) (hf 1)

set_option maxHeartbeats 20000000 in
/-- The weak elliptic equation gives uniform H2 bounds for its mollifications.
All source and gradient hypotheses are L2 hypotheses, with no smoothness
assumption on the weak solution. -/
theorem uniform_hessianEnergy_mollify
    {a : Fin 2 → Fin 2 → R2 → ℝ} {u F : R2 → ℝ} {G : R2 → R2 →L[ℝ] ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    (hu : MemLp u 2 volume) (huc : HasCompactSupport u) (hG : MemLp G 2 volume)
    (hF : MemLp F 2 volume) (hgrad : HasWeakGradientOn volume univ u G)
    (hdiv : HasWeakCoordinateDivergence (fun i y => ∑ j, a i j y * G y (eb j)) F)
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L) :
    ∃ B : ℝ, ∀ ε : ℝ, 0 < ε → hessianEnergy (mollify volume (mollA ε) u) ≤ B := by
  let g := fun j y => G y (eb j)
  let D : ℝ := ∑ j : Fin 2, ∫ y, g j y ^ 2
  let C : ℝ := (Acst + 1) ^ 2 * L ^ 2
  let S : ℝ := 2 * (∫ y, F y ^ 2) + 16 * C * D
  have hgi (j : Fin 2) : MemLp (g j) 2 volume :=
    (ContinuousLinearMap.apply ℝ ℝ (eb j)).comp_memLp' hG
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hDa 0 0 0)
  have hpartial (x : R2) (i j k : Fin 2) : |pderiv k (a i j) x| ≤ L := by
    change |fderiv ℝ (a i j) x (eb k)| ≤ L
    rw [← Real.norm_eq_abs]
    have h := ((fderiv ℝ (a i j) x).le_opNorm (eb k)).trans
      (mul_le_mul_of_nonneg_right (hDa i j x) (norm_nonneg _))
    simpa only [B1.norm_eb, mul_one] using h
  refine ⟨(2 / c * S + 8 * L ^ 2 / c * D) / (c / 2), ?_⟩
  intro ε hε
  let v := mollify volume (mollA ε) u
  let r := fun i j x => pderiv i (fun z => a i j z * mollify volume (mollA ε) (g j) z -
    mollify volume (mollA ε) (fun y => a i j y * g j y) z) x
  have hr (i j : Fin 2) : MemLp (r i j) 2 volume ∧
      ∫ x, r i j x ^ 2 ≤ C * ∫ x, g j x ^ 2 := by
    have hh := fderiv_mollify_commutator_memLp_and_sq_le hε (ha i j) (hgi j) (hDa i j) (eb i)
    simpa only [r, pderiv, B1.pd, B1.norm_eb, one_pow, mul_one, C] using hh
  have hrSum : MemLp (fun x => ∑ i, ∑ j, r i j x) 2 volume :=
    memLp_sum_fin2 fun i => memLp_sum_fin2 fun j => (hr i j).1
  have hrBound : ∫ x, (∑ i, ∑ j, r i j x) ^ 2 ≤ 8 * C * D := by
    have h1 := integral_sq_sum_fin2_le (fun i => memLp_sum_fin2 fun j => (hr i j).1)
    have h2 (i : Fin 2) := integral_sq_sum_fin2_le (fun j => (hr i j).1)
    have h3 (i : Fin 2) := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hr i j).2)
    simp only [Fin.sum_univ_two] at h1 h2 h3 ⊢
    dsimp only [D]
    simp only [Fin.sum_univ_two]
    nlinarith only [h1, h2 0, h2 1, h3 0, h3 1]
  obtain ⟨hFi, hFb⟩ := mollify_memLp_and_sq_le (mollA_smooth ε).continuous (mollA_hcs hε)
    (mollA_nonneg ε) hF
  rw [mollA_integral hε, one_pow, one_mul] at hFb
  have hoperator : divergenceForm a v = fun x => mollify volume (mollA ε) F x +
      ∑ i, ∑ j, r i j x := by
    funext x
    exact mollified_operator_identity ha (hu.locallyIntegrable (by norm_num))
      (hG.locallyIntegrable (by norm_num)) hgrad hdiv (mollA_smooth ε) (mollA_hcs hε) x
  have hQbound : ∫ x, divergenceForm a v x ^ 2 ≤ S := by
    rw [hoperator]
    have hh := integral_sq_add_le hFi hrSum
    dsimp only [S]
    linarith only [hh, hFb, hrBound]
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    contDiff_mollify (mollA_smooth ε) (mollA_hcs hε) (hu.locallyIntegrable (by norm_num))
  have hvc : HasCompactSupport v := by
    have h := huc.convolution (μ := volume) (ContinuousLinearMap.mul ℝ ℝ) (mollA_hcs hε)
    exact h
  have hvG (j : Fin 2) : pderiv j v = mollify volume (mollA ε) (g j) := by
    funext x
    exact fderiv_mollify_of_weakGradient (mollA_smooth ε) (mollA_hcs hε)
      (hu.locallyIntegrable (by norm_num)) hgrad x (eb j)
  have hvGb : gradientEnergy v ≤ D := by
    apply Finset.sum_le_sum
    intro j hj
    rw [hvG j]
    have hh := (mollify_memLp_and_sq_le (mollA_smooth ε).continuous (mollA_hcs hε)
      (mollA_nonneg ε) (hgi j)).2
    simpa only [mollA_integral hε, one_pow, one_mul] using hh
  apply (le_div_iff₀ (show 0 < c / 2 by positivity)).mpr
  have hh := smooth_elliptic_hessian_estimate ha hv hvc hc hell hpartial
  have hb1 := mul_le_mul_of_nonneg_left hQbound (show 0 ≤ 2 / c by positivity)
  have hb2 := mul_le_mul_of_nonneg_left hvGb (show 0 ≤ 8 * L ^ 2 / c by positivity)
  nlinarith only [hh, hb1, hb2]

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
