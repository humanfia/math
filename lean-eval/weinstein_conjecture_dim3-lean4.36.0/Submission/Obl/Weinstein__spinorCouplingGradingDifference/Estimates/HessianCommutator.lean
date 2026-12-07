-- Adapted from o008/x0024, 68e2e29, Submission/Lib/FramedSpectralEstimates/HessianCommutator.lean.
import Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates.HessianGreen
import Submission.Lib.FramedWeitzenbock.DiracSquare

/-! # The anticommutator of the differential Hessian and the spinor mass -/

namespace Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FramedWeitzenbock
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open scoped Manifold ContDiff

noncomputable section

private def linearOfLine {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℝ X] [Module ℝ Y]
    (f : X → Y) (hf : ∀ x y (t : ℝ), f (x + t • y) = f x + t • f y) : X →ₗ[ℝ] Y where
  toFun := f
  map_add' x y := by simpa using hf x y 1
  map_smul' t x := by
    have h₀ : f 0 = 0 := by
      have he : f 0 = f 0 + f 0 := by simpa using hf 0 0 1
      exact (add_left_cancel (show f 0 + f 0 = f 0 + 0 by simpa using he.symm))
    simpa [h₀] using hf 0 x t

private theorem mass_line_spinor (s w : Spinor) (v : Variation) (t : ℝ) :
    hessianPotential 0 (s + t • w) v = hessianPotential 0 s v + t • hessianPotential 0 w v := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;> norm_num [hessianPotential, cliff_formula, realPair_formula,
        Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        smul_eq_mul] <;> ring
    · norm_num [hessianPotential, realPair_formula, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        smul_eq_mul]; ring

private theorem mass_line_variation (s : Spinor) (v w : Variation) (t : ℝ) :
    hessianPotential 0 s (v + t • w) = hessianPotential 0 s v + t • hessianPotential 0 s w := by
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianPotential, cliff_formula, realPair_formula, Fin.sum_univ_succ,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;> norm_num [hessianPotential, cliff_formula, realPair_formula,
        Fin.sum_univ_succ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        smul_eq_mul] <;> ring
    · norm_num [hessianPotential, realPair_formula, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        smul_eq_mul]; ring

/-- The mass is a continuous real bilinear operator in the spinor and test variation. -/
def spinorMassForm : Spinor →L[ℝ] Variation →L[ℝ] Variation :=
  let F (s : Spinor) := (linearOfLine _ (mass_line_variation s)).toContinuousLinearMap
  (linearOfLine F (by
    intro s w t
    apply ContinuousLinearMap.ext
    intro v
    exact mass_line_spinor s w v t)).toContinuousLinearMap

theorem spinorMassForm_apply (s : Spinor) (v : Variation) : spinorMassForm s v = hessianPotential 0 s v := rfl

private theorem symbol_line_variation (ξ : Fin 3 → ℝ) (v w : Variation) (t : ℝ) :
    hessianSymbol ξ (v + t • w) = hessianSymbol ξ v + t • hessianSymbol ξ w := by
  apply Prod.ext
  · funext j
    simp [hessianSymbol, smul_eq_mul]; ring
  · apply Prod.ext
    · apply Prod.ext <;> apply Complex.ext <;> norm_num [hessianSymbol, cliff_formula, Fin.sum_univ_succ,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring
    · simp [hessianSymbol, Fin.sum_univ_three, smul_eq_mul]; ring

/-- Clifford multiplication on the complete space of variations by one frame covector. -/
def hessianSymbolRow (j : Fin 3) : Variation →L[ℝ] Variation :=
  (linearOfLine _ (symbol_line_variation (Pi.single j 1))).toContinuousLinearMap

theorem hessianSymbolRow_apply (j : Fin 3) (v : Variation) :
    hessianSymbolRow j v = hessianSymbol (Pi.single j 1) v := rfl

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The connection coefficients in the zero-parameter Hessian. -/
def hessianFrameTerm (f : Frame I M) (x : M) (w : Variation) : Variation :=
  (fun j => -∑ k, f.bracket (j+1) (j+2) k x * w.1 k,
   diracCorrection f x w.2.1, -∑ j, ∑ k, f.christoffel j j k x * w.1 k)

variable [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c)

/-- The reference Hessian is its principal part in the three frame directions
plus multiplication by the geometric connection coefficients. -/
theorem hessian_reference_expansion (r : ℝ) (u : Configuration I M) {v : M → Variation}
    (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) (x : M) :
    hessian g r u 0 v x = (∑ j, hessianSymbolRow j (g.frame.deriv j v x)) + hessianFrameTerm g.frame x (v x) := by
  let P := ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  let Q := ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Spinor × ℝ)
  have hb (i j : Fin 3) : (g.frame.deriv i v x).1 j = g.frame.deriv i (fun y => (v y).1 j) x :=
    (frame_deriv_linear g.frame ((ContinuousLinearMap.proj j).comp P) hv i x).symm
  have hs (i : Fin 3) : (g.frame.deriv i v x).2.1 = g.frame.deriv i (fun y => (v y).2.1) x :=
    (frame_deriv_linear g.frame ((ContinuousLinearMap.fst ℝ Spinor ℝ).comp Q) hv i x).symm
  have hz (i : Fin 3) : (g.frame.deriv i v x).2.2 = g.frame.deriv i (fun y => (v y).2.2) x :=
    (frame_deriv_linear g.frame ((ContinuousLinearMap.snd ℝ Spinor ℝ).comp Q) hv i x).symm
  rw [hessian_at_zero, dirac_decomposition]
  apply Prod.ext
  · funext j
    fin_cases j <;> norm_num [hessianSymbolRow_apply, hessianSymbol, hessianFrameTerm, curl_formula,
      Fin.sum_univ_three, Pi.single_apply, hb, hz] <;> ring
  · apply Prod.ext
    · norm_num [hessianSymbolRow_apply, hessianSymbol, hessianFrameTerm, diracPrincipal, spinCov,
        Fin.sum_univ_three, Pi.single_apply, hs, cliffL_apply]
    · norm_num [hessianSymbolRow_apply, hessianSymbol, hessianFrameTerm, divergence_formula,
        Fin.sum_univ_three, Pi.single_apply, hb]
      ring

/-- Zeroth-order value of the anticommutator for a specified smooth spinor. -/
def spinorMassCommutator (f : Frame I M) (s : M → Spinor) (x : M) (w : Variation) : Variation :=
  (∑ j, hessianSymbolRow j (spinorMassForm (f.deriv j s x) w)) +
    hessianFrameTerm f x (spinorMassForm (s x) w) + spinorMassForm (s x) (hessianFrameTerm f x w)

/-- In the anticommutator with the actual differential Hessian all derivatives
of the test variation cancel, including when the background spinor varies in space. -/
theorem hessian_mass_anticommutator (r : ℝ) (u : Configuration I M) {s : M → Spinor} {v : M → Variation}
    (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) (hv : ContMDiff I 𝓘(ℝ, Variation) ∞ v) (x : M) :
    hessian g r u 0 (fun y => spinorMassForm (s y) (v y)) x + spinorMassForm (s x) (hessian g r u 0 v x) =
      spinorMassCommutator g.frame s x (v x) := by
  have hmv : ContMDiff I 𝓘(ℝ, Variation) ∞ (fun y => spinorMassForm (s y) (v y)) :=
    (spinorMassForm.contDiff.contMDiff.comp hs).clm_apply hv
  have hd (j : Fin 3) := frame_deriv_bilinear g.frame spinorMassForm hs hv j x
  have hc (j : Fin 3) (w : Variation) : hessianSymbolRow j (spinorMassForm (s x) w) =
      -(spinorMassForm (s x) (hessianSymbolRow j w)) := hessian_spinor_mass_anticommutes _ _ _
  simp only [hessian_reference_expansion g r u hmv, hessian_reference_expansion g r u hv,
    hd, map_add, map_sum, hc, Finset.sum_add_distrib, Finset.sum_neg_distrib, spinorMassCommutator]
  abel

/-- The physical squared length dominates the ambient product norm squared. -/
theorem norm_sq_le_variationPair (v : Variation) : ‖v‖ ^ 2 ≤ variationPair v v := by
  let A := ∑ j, (v.1 j) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc (j : Fin 3) : (v.1 j)^2 ≤ A := Finset.single_le_sum (fun k _ => sq_nonneg (v.1 k)) (Finset.mem_univ j)
  have hs := spin_norm_le v.2.1
  rw [spinPair_value] at hs
  have hP : 0 ≤ realPair v.2.1 v.2.1 := by rw [← spinPair_value]; exact spinPair_nonneg _
  have hq : variationPair v v = A + realPair v.2.1 v.2.1 + (v.2.2)^2 := by simp [variationPair, A, pow_two]
  have hnonneg : 0 ≤ variationPair v v := by rw [hq]; positivity
  apply (Real.le_sqrt (norm_nonneg _) hnonneg).mp
  change max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) ≤ _
  rw [hq, max_le_iff, max_le_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨fun j => Real.le_sqrt_of_sq_le ?_, hs.trans (Real.sqrt_le_sqrt ?_), Real.le_sqrt_of_sq_le ?_⟩
  · simpa only [Real.norm_eq_abs, sq_abs] using (show (v.1 j)^2 ≤ _ by linarith only [hc j,hP,sq_nonneg v.2.2])
  · linarith only [hA,sq_nonneg v.2.2]
  · rw [Real.norm_eq_abs, sq_abs]; linarith only [hA,hP]

omit [MeasurableSpace M] in
theorem frameTerm_smul (f : Frame I M) (x : M) (k : ℝ) (w : Variation) :
    hessianFrameTerm f x (k • w) = k • hessianFrameTerm f x w := by
  apply Prod.ext
  · funext j; simp [hessianFrameTerm, Fin.sum_univ_three]; ring
  · apply Prod.ext
    · exact ((diracCorrection f x).restrictScalars ℝ).map_smul k w.2.1
    · simp [hessianFrameTerm, Fin.sum_univ_three]; ring

omit [MeasurableSpace M] in
private theorem commutator_smul (f : Frame I M) (s : M → Spinor) (x : M) (k : ℝ) (w : Variation) :
    spinorMassCommutator f s x (k • w) = k • spinorMassCommutator f s x w := by
  simp only [spinorMassCommutator, map_smul, frameTerm_smul, smul_add, Finset.smul_sum]

private theorem variationPair_smul_both (k : ℝ) (v w : Variation) :
    variationPair (k • v) (k • w) = k ^ 2 * variationPair v w := by
  simp [variationPair, realPair_formula, Fin.sum_univ_three, Complex.add_re, Complex.mul_re]
  ring

variable [FiniteDimensional ℝ E]

omit [MeasurableSpace M] in
theorem continuous_frameTerm (f : Frame I M) : Continuous (fun z : M × Variation => hessianFrameTerm f z.1 z.2) := by
  have hbr (i j k : Fin 3) := (frame_bracket_smooth f i j k).continuous
  have hΓ (i j k : Fin 3) : Continuous (f.christoffel i j k) :=
    (((hbr i j k).sub (hbr j k i)).add (hbr k i j)).div_const _
  have hd := (smooth_diracCorrection f).continuous
  unfold hessianFrameTerm
  fun_prop

omit [MeasurableSpace M] in
private theorem continuous_commutator (f : Frame I M) {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) :
    Continuous (fun z : M × Variation => spinorMassCommutator f s z.1 z.2) := by
  have hm {q : M × Variation → Spinor} {b : M × Variation → Variation}
      (hq : Continuous q) (hb : Continuous b) : Continuous (fun x => spinorMassForm (q x) (b x)) :=
    (spinorMassForm.continuous.comp hq).clm_apply hb
  have hd (j : Fin 3) := (frame_deriv_smooth f hs j).continuous.comp (continuous_fst (Y := Variation))
  have hR := continuous_frameTerm f
  have h₁ := hm (hs.continuous.comp (continuous_fst (Y := Variation))) continuous_snd
  have h₂ := hR.comp (continuous_fst.prodMk h₁)
  have h₃ := hm (hs.continuous.comp continuous_fst) hR
  unfold spinorMassCommutator
  exact ((continuous_finsetSum _ (fun j _ => (hessianSymbolRow j).continuous.comp (hm (hd j) continuous_snd))).add h₂).add h₃

/-- On a compact manifold the zeroth-order anticommutator with a fixed smooth
spinor is uniformly bounded as a quadratic form on every smooth variation. -/
theorem hessian_mass_anticommutator_bound [CompactSpace M] {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) :
    ∃ C > (0 : ℝ), ∀ (r : ℝ) (u : Configuration I M) {v : M → Variation}, ContMDiff I 𝓘(ℝ,Variation) ∞ v → ∀ x,
      |variationPair (v x) (hessian g r u 0 (fun y => hessianPotential 0 (s y) (v y)) x +
        hessianPotential 0 (s x) (hessian g r u 0 v x))| ≤ C * variationPair (v x) (v x) := by
  let Q (z : M × Variation) := variationPair z.2 (spinorMassCommutator g.frame s z.1 z.2)
  have hV : Continuous (fun z : Variation × Variation => variationPair z.1 z.2) := by
    delta variationPair realPair; fun_prop
  have hc : Continuous Q := by
    change Continuous ((fun z : Variation × Variation => variationPair z.1 z.2) ∘
      fun z : M × Variation => (z.2, spinorMassCommutator g.frame s z.1 z.2))
    exact hV.comp (continuous_snd.prodMk (continuous_commutator g.frame hs))
  obtain ⟨K, hK⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : Variation) 1)).bddAbove_image hc.abs.continuousOn
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro r u v hv x
  change |variationPair (v x) (hessian g r u 0 (fun y => spinorMassForm (s y) (v y)) x +
    spinorMassForm (s x) (hessian g r u 0 v x))| ≤ _
  rw [hessian_mass_anticommutator g r u hs hv]
  let w := v x
  let z := ‖w‖⁻¹ • w
  have hn : ‖w‖ • z = w := by
    by_cases hw : w = 0
    · simp [z,hw]
    · simp [z, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hb : |Q (x,z)| ≤ K := hK (Set.mem_image_of_mem _ ⟨Set.mem_univ x, inv_norm_smul_mem_unitClosedBall w⟩)
  have he : Q (x, ‖w‖ • z) = ‖w‖^2 * Q (x,z) := by simp only [Q, commutator_smul, variationPair_smul_both]
  change |Q (x,w)| ≤ _
  rw [hn] at he
  rw [he, abs_mul, abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ ‖w‖^2 * max 1 K := mul_le_mul_of_nonneg_left (hb.trans (le_max_right ..)) (sq_nonneg _)
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_sq_le_variationPair w) (zero_le_one.trans (le_max_left ..))

end

end Submission.Obl.Weinstein__spinorCouplingGradingDifference.Estimates
