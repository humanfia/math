-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianPath.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.Formulas
import Submission.Lib.FramedMonopole

/-! # The zeroth-order perturbation along the Hessian path -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Set Metric
open scoped Manifold ContDiff

noncomputable section

private theorem cliff_add (j : Fin 3) (s s' : Spinor) :
    cliff j (s + s') = cliff j s + cliff j s' := by
  fin_cases j <;> ext <;> simp [cliff_formula] <;> ring

private theorem cliff_smul (j : Fin 3) (z : ℂ) (s : Spinor) :
    cliff j (z • s) = z • cliff j s := by
  fin_cases j <;> ext <;> simp [cliff_formula, smul_eq_mul] <;> ring

private theorem realPair_smul_left (k : ℝ) (s s' : Spinor) :
    realPair (k • s) s' = k * realPair s s' := by
  simp [realPair_formula, Complex.add_re, Complex.mul_re]
  ring

private theorem cliff_real_smul' (j : Fin 3) (k : ℝ) (s : Spinor) :
    cliff j (k • s) = k • cliff j s := by
  fin_cases j <;> ext <;> simp [cliff_formula] <;> ring

/-- Pointwise endomorphism arising from the connection and spinor of the endpoint
configuration. It contains no derivatives of the varied field. -/
def hessianPotential (B : Fin 3 → ℝ) (Φ : Spinor) (v : Variation) : Variation :=
  (fun j => realPair (Complex.I • cliff j Φ) v.2.1,
   (∑ j, B j • (Complex.I • cliff j v.2.1)) + (∑ j, v.1 j • (Complex.I • cliff j Φ)) +
     (Complex.I * (v.2.2 : ℂ)) • Φ,
   realPair (Complex.I • Φ) v.2.1)

/-- The pointwise real inner product used for connections, spinors and gauge scalars. -/
def variationPair (v w : Variation) : ℝ :=
  (∑ j, v.1 j * w.1 j) + realPair v.2.1 w.2.1 + v.2.2 * w.2.2

/-- The perturbation of the reference Hessian is pointwise symmetric. -/
theorem hessianPotential_symmetric (B : Fin 3 → ℝ) (Φ : Spinor) (v w : Variation) :
    variationPair (hessianPotential B Φ v) w = variationPair v (hessianPotential B Φ w) := by
  norm_num [variationPair, hessianPotential, Fin.sum_univ_succ, cliff_formula, realPair_formula,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

private theorem hessianPotential_rescale (b k : ℝ) (P : (Fin 3 → ℝ) × Spinor) (v : Variation) :
    hessianPotential (b • P.1) (b • P.2) (k • v) = (b * k) • hessianPotential P.1 P.2 v := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential, cliff_formula, realPair_formula, Complex.add_re,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;>
        norm_num [hessianPotential, Fin.sum_univ_succ, cliff_formula, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
    · norm_num [hessianPotential, realPair_formula, Complex.add_re, Complex.mul_re, Complex.mul_im,
        smul_eq_mul]
      ring

/-- The same constant bounds the multiplication operators for all endpoint data.
The size of the perturbation grows linearly with both its coefficients and the variation. -/
theorem hessianPotential_bound : ∃ C > (0 : ℝ), ∀ B Φ v,
    ‖hessianPotential B Φ v‖ ≤ C * ‖(B, Φ)‖ * ‖v‖ := by
  let P := (Fin 3 → ℝ) × Spinor
  let F (q : P × Variation) := hessianPotential q.1.1 q.1.2 q.2
  have hcj (j : Fin 3) : Continuous (cliff j) := by
    change Continuous (fun s => cliff j s)
    fin_cases j <;> norm_num [cliff_formula] <;> constructor <;> fun_prop
  have hc : Continuous F := by
    unfold F P hessianPotential
    delta realPair
    fun_prop
  obtain ⟨K, hK⟩ := ((isCompact_closedBall (0 : P) 1).prod
    (isCompact_closedBall (0 : Variation) 1)).bddAbove_image hc.norm.continuousOn
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro B Φ v
  let p : P := (B, Φ)
  let q := ‖p‖⁻¹ • p
  let w := ‖v‖⁻¹ • v
  have hn {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (z : V) :
      ‖z‖ • (‖z‖⁻¹ • z) = z := by
    by_cases hz : z = 0
    · simp [hz]
    · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]
  have hq : (‖p‖ • q) = p := hn p
  have he := hessianPotential_rescale ‖p‖ ‖v‖ q w
  rw [show ‖p‖ • q.1 = B from congrArg Prod.fst hq,
    show ‖p‖ • q.2 = Φ from congrArg Prod.snd hq, hn v] at he
  have hkw : ‖F (q, w)‖ ≤ K := hK (Set.mem_image_of_mem _
    (show (q, w) ∈ Metric.closedBall (0 : P) 1 ×ˢ Metric.closedBall (0 : Variation) 1 from
      ⟨inv_norm_smul_mem_unitClosedBall p, inv_norm_smul_mem_unitClosedBall v⟩))
  calc
    ‖hessianPotential B Φ v‖ = (‖p‖ * ‖v‖) * ‖F (q, w)‖ := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    _ ≤ (‖p‖ * ‖v‖) * max 1 K := mul_le_mul_of_nonneg_left (hkw.trans (le_max_right ..))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by change _ = max 1 K * ‖p‖ * ‖v‖; ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Changing the connection of a Dirac operator adds pointwise Clifford multiplication. -/
theorem frame_dirac_perturb (f : Frame I M) (A B : M → Fin 3 → ℝ) (s : M → Spinor)
    (t : ℝ) (x : M) :
    f.dirac (fun y j => A y j + t * B y j) s x = f.dirac A s x +
      t • ∑ j, B x j • (Complex.I • cliff j (s x)) := by
  simp [dirac_formula, cliff_add, cliff_smul, cliff_real_smul', mul_add, add_smul,
    Finset.sum_add_distrib, mul_smul, Finset.smul_sum, add_comm, add_assoc, add_left_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm Complex.I t, smul_comm Complex.I (B x j)]

private theorem frame_dirac_shift (f : Frame I M) (B : M → Fin 3 → ℝ) (s : M → Spinor)
    (t : ℝ) (x : M) :
    f.dirac (fun y j => t * B y j) s x = f.dirac (fun _ _ => 0) s x +
      t • ∑ j, B x j • (Complex.I • cliff j (s x)) := by
  simpa using frame_dirac_perturb f (fun _ _ => 0) B s t x

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The Hessians in the grading are an affine path with common first-order part. -/
theorem hessian_affine_path (r : ℝ) (u : Configuration I M) (t : ℝ) (v : M → Variation) (x : M) :
    hessian g r u t v x = hessian g r u 0 v x +
      t • hessianPotential (g.frame.components u.potential x)
        (Real.sqrt (2 * r) • u.spinor x) (v x) := by
  have hcl (j : Fin 3) : cliff j 0 = 0 := by fin_cases j <;> simp [cliff_formula]
  have hp (s : Spinor) : realPair 0 s = 0 := by simp [realPair_formula]
  simp [hessian_formula, hessianPotential, frame_dirac_shift, hcl, hp, mul_smul, cliff_real_smul',
    smul_add, Finset.smul_sum]
  have hRt (k : ℝ) (s : Spinor) : k • t • s = t • k • s := smul_comm ..
  have hIt (s : Spinor) : Complex.I • t • s = t • Complex.I • s := smul_comm ..
  simp_rw [hIt, hRt, hIt, realPair_smul_left]
  refine ⟨?_, by abel, trivial⟩
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pointwise Lipschitz bound along the path, with the explicit large-parameter weight
on the background spinor. It is independent of derivatives of the variation. -/
theorem hessian_path_bound : ∃ C > (0 : ℝ), ∀ r (u : Configuration I M) t s v x,
    ‖hessian g r u t v x - hessian g r u s v x‖ ≤ |t - s| * C *
      ‖(g.frame.components u.potential x, Real.sqrt (2 * r) • u.spinor x)‖ * ‖v x‖ := by
  obtain ⟨C, hC, hb⟩ := hessianPotential_bound
  refine ⟨C, hC, ?_⟩
  intro r u t s v x
  let B := g.frame.components u.potential x
  let Φ := Real.sqrt (2 * r) • u.spinor x
  let V := hessianPotential B Φ (v x)
  have hd : hessian g r u t v x - hessian g r u s v x = (t - s) • V := by
    rw [hessian_affine_path g r u t, hessian_affine_path g r u s]
    change _ + t • V - (_ + s • V) = (t - s) • V
    rw [sub_smul]
    abel
  rw [hd, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ |t - s| * (C * ‖(B, Φ)‖ * ‖v x‖) := mul_le_mul_of_nonneg_left (hb _ _ _) (abs_nonneg _)
    _ = _ := by simp only [B, Φ, mul_assoc]

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
