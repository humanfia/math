-- Adapted from this LOT tree, o060/x0157 at 85118ab, MagneticJet.lean.
import Submission.Lib.FramedRampEstimate.CylinderMaximum

/-! Auxiliary one-jet estimates for a cylinder with an independent magnetic source.
The time differentiation and geometric error estimates extend private calculations from
this LOT tree's FramedRampEstimate/CylinderMaximum.lean (adapted there from o019). -/

noncomputable section
namespace Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock Submission.Lib.SpinorMaximum Submission.Lib.ReebFlow
open Submission.Lib.FramedRampEstimate
open Set Filter Metric
open scoped Manifold ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
theorem spinPair_time {s v : ℝ → Spinor} {t : ℝ} {w : Spinor}
    (hs : ∀ y, HasDerivAt s (v y) y) (hv : HasDerivAt v w t) :
    deriv (deriv (fun y => spinPair (s y) (s y))) t =
      2 * spinPair (v t) (v t) + 2 * spinPair w (s t) := by
  have hfirst : deriv (fun y => spinPair (s y) (s y)) = fun y => 2 * spinPair (v y) (s y) := by
    funext y
    have hd := ((spinPair.hasFDerivAt.comp_hasDerivAt y (hs y)).clm_apply (hs y)).deriv
    change deriv (fun y => spinPair (s y) (s y)) y = spinPair (v y) (s y) + spinPair (s y) (v y) at hd
    rw [hd, spinPair_comm (s y) (v y), two_mul]
  have hd := (((spinPair.hasFDerivAt.comp_hasDerivAt t hv).clm_apply (hs t)).const_mul 2).deriv
  simp only [Function.comp_apply] at hd
  rw [hfirst, hd]
  ring

abbrev CylinderJet := SpinorJet × Spinor

def cylinderError (f : Frame I M) (h : OneForm I (M := M)) (x : M) (J : CylinderJet) : Spinor :=
  diracRemainder f h x J.1 - diracCorrection f x J.2

theorem cylinderError_bound [CompleteSpace E] [CompactSpace M]
    (f : Frame I M) (h : OneForm I (M := M)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x J, ‖cylinderError f h x J‖ ≤ K * ‖J‖ := by
  let D := cylinderError f h
  have hR := (diracRemainder_continuous f h).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd) : Continuous (fun p : M × CylinderJet => (p.1, p.2.1)))
  have hZ := ((spinEval.continuous.comp ((smooth_diracCorrection f).continuous.comp continuous_fst)).clm_apply
    (continuous_snd.comp continuous_snd) : Continuous (fun p : M × CylinderJet => diracCorrection f p.1 p.2.2))
  have hc : Continuous (Function.uncurry D) := hR.sub hZ
  obtain ⟨B, hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : CylinderJet) 1)).exists_bound_of_continuousOn hc.continuousOn
  have hom (x : M) (t : ℝ) (J : CylinderJet) : D x (t • J) = t • D x J := by
    change diracRemainder f h x (t • J.1) - diracCorrection f x (t • J.2) = _
    rw [diracRemainder_homogeneous, map_real_smul _ (diracCorrection f x).continuous]
    simp [D, cylinderError, smul_sub]
  refine ⟨max 0 B, le_max_left .., fun x J => ?_⟩
  by_cases hJ : J = 0
  · subst J
    simpa using congrArg norm (hom x 0 0) |>.le
  let unit := ‖J‖⁻¹ • J
  have hnorm : ‖unit‖ = 1 := by simp [unit, norm_smul, hJ]
  have he : ‖J‖ • unit = J := by simp [unit, smul_smul, hJ]
  have h := hB (x, unit) ⟨mem_univ x, by simpa [dist_zero_right, mem_closedBall] using hnorm.le⟩
  change ‖D x unit‖ ≤ B at h
  calc
    _ = ‖‖J‖ • D x unit‖ := congrArg norm ((congrArg (D x) he.symm).trans (hom x _ unit))
    _ = ‖D x unit‖ * ‖J‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h.trans (le_max_right ..)) (norm_nonneg _)

theorem jet_norm_bound (s : Spinor) (v : Fin 3 → Spinor) (q : Spinor) :
    ‖((s, v), q)‖ ≤ Real.sqrt (spinPair s s) +
      Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q) := by
  let G := Real.sqrt ((∑ j, spinPair (v j) (v j)) + spinPair q q)
  have hv (j) : spinPair (v j) (v j) ≤ ∑ i, spinPair (v i) (v i) :=
    Finset.single_le_sum (fun i _ => spinPair_nonneg (v i)) (Finset.mem_univ j)
  have hvs : 0 ≤ ∑ i, spinPair (v i) (v i) := Finset.sum_nonneg fun _ _ => spinPair_nonneg _
  have hq : ‖q‖ ≤ G := (spin_norm_le q).trans (Real.sqrt_le_sqrt (le_add_of_nonneg_left hvs))
  have hvg : ‖v‖ ≤ G := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j =>
    (spin_norm_le _).trans (Real.sqrt_le_sqrt ((hv j).trans (le_add_of_nonneg_right (spinPair_nonneg _))))
  change max (max ‖s‖ ‖v‖) ‖q‖ ≤ _
  rw [max_le_iff, max_le_iff]
  exact ⟨⟨(spin_norm_le _).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)),
    hvg.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩,
    hq.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩


/-- The coefficient of the magnetic error in the scalar length equation.
Each frame coordinate only requires a pointwise bound. -/
theorem cliff_pair (p : Fin 3 → ℝ) (s : Spinor) :
    |spinPair (spinCliffImag p s) s| ≤ (∑ j, |p j|) * spinPair s s := by
  have coord (j : Fin 3) : |moment j s| ≤ realPair s s := by
    simpa [Pi.single_apply,ite_mul] using moment_contraction_le (Pi.single j 1)
      (by simp [Pi.single_apply,ite_pow]) s
  have term (j : Fin 3) : spinPair (imagCoeff (p j) • cliffL j s) s = -(p j * moment j s) := by
    simp [spinPair_value,imagCoeff_apply,moment,realPair,Complex.add_re,Complex.mul_re,
      Complex.mul_im,smul_eq_mul]
    ring
  simp only [spinCliffImag,sum_apply,smul_apply,map_sum,term,Finset.sum_neg_distrib,abs_neg,spinPair_value]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => (abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (coord j) (abs_nonneg _))

theorem cliff_add (p e : Fin 3 → ℝ) (s : Spinor) :
    spinCliffImag (p+e) s = spinCliffImag p s + spinCliffImag e s := by
  simp only [spinCliffImag,sum_apply,smul_apply,Pi.add_apply,map_add,add_smul,Finset.sum_add_distrib]

open Submission.Lib.FramedRampEstimate in
/-- Differentiate the Dirac equation at a general connection velocity. -/
theorem acceleration (f : Frame I M) (b : ℝ → M → Fin 3 → ℝ) (s v : ℝ → M → Spinor)
    (eqn : ∀ t x, v t x = -(f.dirac (b t) (s t) x)) (t : ℝ) (x : M) (p : Fin 3 → ℝ)
    (db : ∀ j, HasDerivAt (fun y => b y x j) (-p j) t)
    (ds : HasDerivAt (fun y => s y x) (v t x) t)
    (dv : ∀ j, HasDerivAt (fun y => f.deriv j (s y) x) (f.deriv j (v t) x) t)
    (hv : ContMDiff I 𝓘(ℝ, Spinor) ∞ (v t)) :
    HasDerivAt (fun y => v y x) (f.dirac (b t) (f.dirac (b t) (s t)) x + spinCliffImag p (s t x)) t := by
  have hD := hasDerivAt_dirac f b s t x (-p) (v t) db ds dv
  have hs : f.dirac (b t) (s t) = fun y => -(v t y) := by simp_rw [eqn,neg_neg]
  have hD' : f.dirac (b t) (f.dirac (b t) (s t)) x = -f.dirac (b t) (v t) x := by
    rw [hs,dirac_decomposition,dirac_decomposition]
    have hj (j : Fin 3) : f.deriv j (fun y => -(v t y)) x = -f.deriv j (v t) x :=
      DFunLike.congr_fun ((hv.mdifferentiable (by simp) x).hasMFDerivAt.neg).mfderiv (f.vec j x)
    simp only [diracPrincipal,spinCov,hj,smul_neg,← neg_add,map_neg,Finset.sum_neg_distrib]
  apply hD.fun_neg.congr_of_eventuallyEq (Eventually.of_forall fun y => eqn y x) |>.congr_deriv
  rw [hD']
  simp only [spinCliffImag,sum_apply,smul_apply,Pi.neg_apply,map_neg,neg_smul,Finset.sum_neg_distrib]
  abel

end Submission.Obl.Weinstein__forcedCrossingSlabBudget.MagneticJet
