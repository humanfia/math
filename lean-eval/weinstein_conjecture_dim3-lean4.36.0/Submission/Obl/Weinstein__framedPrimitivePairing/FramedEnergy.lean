import Submission.Lib.FramedMonopole

-- From the o008 team, x0017 and x0021, FramedEnergy.lean on x0024 at 32ca354.

/-! # The signed spinor deficit and the contact curvature pairing -/

namespace Submission.Obl.Weinstein__framedPrimitivePairing

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

private theorem realPair_self (s : Spinor) :
    realPair s s = s.1.re ^ 2 + s.1.im ^ 2 + s.2.re ^ 2 + s.2.im ^ 2 := by
  simp [realPair, Complex.add_re, Complex.mul_re]
  ring

/-- The three real Clifford moment components give the quadratic Hopf map. -/
theorem spinor_moment_norm (s : Spinor) :
    ∑ j, (moment j s) ^ 2 = (realPair s s) ^ 2 := by
  rw [realPair_self]
  rcases s with ⟨u, v⟩
  norm_num [Fin.sum_univ_succ, moment, cliff, realPair, Complex.add_re,
    Complex.mul_re, Complex.mul_im, Complex.star_def, smul_eq_mul]
  ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  [MeasurableSpace M] {a : OneForm I (M := M)} {c : BoxCover I M}
  (g : Background a c) (u : Configuration I M)

/-- The unit contact covector splits the spinor into its two eigenlines. -/
theorem spinor_length_identities (x : M) :
    alpha g u x ^ 2 + beta g u x ^ 2 = realPair (u.spinor x) (u.spinor x) ∧
    alpha g u x ^ 2 - beta g u x ^ 2 =
      ∑ j, g.frame.components a x j * moment j (u.spinor x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g.frame.components a x)
    (fun j => moment j (u.spinor x))
  rw [g.unit x, spinor_moment_norm, one_mul] at h
  have hn : 0 ≤ realPair (u.spinor x) (u.spinor x) := by rw [realPair_self]; positivity
  have hs := abs_le.mp (abs_le_of_sq_le_sq h hn)
  rw [alpha, beta, Real.sq_sqrt (by linarith [hs.1]), Real.sq_sqrt (by linarith [hs.2])]
  exact ⟨by ring, by ring⟩

private theorem continuous_moment (j : Fin 3) : Continuous (moment j) := by
  fin_cases j <;> unfold moment realPair cliff <;> norm_num <;> fun_prop

/-- The components of a smooth one-form in the reference frame vary continuously. -/
theorem continuous_frame_component (P : OneForm I (M := M)) (j : Fin 3) :
    Continuous (fun x => g.frame.components P x j) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := (P.contMDiff x).clm_bundle_apply (E₂ := Bundle.Trivial M ℝ)
    ((g.frame.vec j).contMDiff x)
  exact (Bundle.contMDiffAt_totalSpace_iff.mp h).2.continuousAt

/-- Curvature in the global frame is continuous in each component. -/
theorem continuous_frame_magnetic (F : TwoForm I (M := M)) (j : Fin 3) :
    Continuous (fun x => g.frame.magnetic F x j) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := (F.contMDiff x).clm_bundle_apply
    (E₂ := fun y : M => TangentSpace I y →L[ℝ] ℝ) ((g.frame.vec (j + 1)).contMDiff x)
  have h' := h.clm_bundle_apply (E₂ := Bundle.Trivial M ℝ) ((g.frame.vec (j + 2)).contMDiff x)
  exact (Bundle.contMDiffAt_totalSpace_iff.mp h').2.continuousAt

/-- Both eigenline lengths are globally continuous, including at spinor zeroes. -/
theorem continuous_spinor_lengths (hu : Continuous u.spinor) :
    Continuous (alpha g u) ∧ Continuous (beta g u) := by
  have hs : Continuous (fun x => realPair (u.spinor x) (u.spinor x)) := by
    simp only [realPair_self]
    fun_prop
  have hm : Continuous (fun x => ∑ j, g.frame.components a x j * moment j (u.spinor x)) :=
    continuous_finsetSum _ fun j _ => (continuous_frame_component g a j).mul
      ((continuous_moment j).comp hu)
  exact ⟨((hs.add hm).div_const 2).sqrt, ((hs.sub hm).div_const 2).sqrt⟩

/-- Pointwise energy density, including the exact perturbation and the second component. -/
theorem signed_mass_density (h : OneForm I (M := M)) (r : ℝ) (hu : Solves g h r u) (x : M) :
    r * (1 - (alpha g u x) ^ 2) =
      -(∑ j, g.frame.components a x j * g.frame.magnetic u.curvature x j) +
        (∑ j, g.frame.components a x j * g.frame.curl (g.frame.components h) x j) -
        r * (beta g u x) ^ 2 := by
  have heq (j : Fin 3) := hu.2.2.2 x j
  simp_rw [heq]
  have hexpand (j : Fin 3) :
      g.frame.components a x j * (r * (moment j (u.spinor x) - g.frame.components a x j) +
        g.frame.curl (g.frame.components h) x j) =
      r * (g.frame.components a x j * moment j (u.spinor x)) -
        r * (g.frame.components a x j) ^ 2 +
        g.frame.components a x j * g.frame.curl (g.frame.components h) x j := by ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    g.unit x, ← (spinor_length_identities g u x).2]
  ring

/-- The signed defect has the curvature energy as an upper bound, up to the
fixed background and perturbation terms. This estimate is uniform in the field. -/
theorem integrated_signed_mass [CompactSpace M] [BorelSpace M] [IsFiniteMeasure g.vol]
    (h : OneForm I (M := M)) {r : ℝ} (hr : 0 ≤ r) (b : ℝ) (hu : Solves g h r u) :
    r * (∫ x, 1 - alpha g u x ^ 2 ∂g.vol) ≤ energy g b u - b +
      ∫ x, ∑ j, g.frame.components a x j * g.frame.curl (g.frame.components h) x j ∂g.vol := by
  let F := fun x => ∑ j, g.frame.components a x j * g.frame.magnetic u.curvature x j
  let H := fun x => ∑ j, g.frame.components a x j * g.frame.curl (g.frame.components h) x j
  have hF : Continuous F := continuous_finsetSum _ fun j _ =>
    (continuous_frame_component g a j).mul (continuous_frame_magnetic g u.curvature j)
  have hcurl (j : Fin 3) : Continuous (fun x => g.frame.curl (g.frame.components h) x j) := by
    have hc := (continuous_frame_magnetic g u.curvature j).sub
      ((((continuous_moment j).comp hu.1.continuous).sub (continuous_frame_component g a j)).const_mul r)
    refine hc.congr fun x => ?_
    change g.frame.magnetic u.curvature x j - r * (moment j (u.spinor x) -
      g.frame.components a x j) = g.frame.curl (g.frame.components h) x j
    linarith [hu.2.2.2 x j]
  have hH : Continuous H := continuous_finsetSum _ fun j _ =>
    (continuous_frame_component g a j).mul (hcurl j)
  have hint {f : M → ℝ} (hf : Continuous f) : Integrable f g.vol :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hbound : ∀ x, r * (1 - alpha g u x ^ 2) ≤ -F x + H x := by
    intro x
    rw [signed_mass_density g u h r hu x]
    exact sub_le_self _ (mul_nonneg hr (sq_nonneg _))
  have hs := continuous_spinor_lengths g u hu.1.continuous
  calc
    r * (∫ x, 1 - alpha g u x ^ 2 ∂g.vol) = ∫ x, r * (1 - alpha g u x ^ 2) ∂g.vol :=
      (integral_const_mul ..).symm
    _ ≤ ∫ x, -F x + H x ∂g.vol := integral_mono
      (hint ((continuous_const.sub (hs.1.pow 2)).const_mul r)) (hint (hF.neg.add hH)) hbound
    _ = energy g b u - b + ∫ x, H x ∂g.vol := by
      rw [integral_add (f := fun x => -F x) (hint hF.neg) (hint hH), integral_neg]
      change -(∫ x, F x ∂g.vol) + _ = (b - (∫ x, F x ∂g.vol)) - b + _
      ring

end

end Submission.Obl.Weinstein__framedPrimitivePairing
