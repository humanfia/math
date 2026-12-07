-- Adapted from this LOT tree, o008/x0023 at cdadef8, ContactSpinConnection.lean.
import Submission.Obl.Weinstein__hessianSpectralWindows.ContactDivergence
import Submission.Obl.Weinstein__hessianSpectralWindows.DiracGreen
import Submission.Obl.Weinstein__hessianSpectralWindows.HessianPath
import Submission.Lib.FramedWeitzenbock.DiracSquare
import Submission.Lib.FramedWeitzenbock.SpinReaction

/-! # The scalar connection determined by a nonvanishing Dirac spinor -/

noncomputable section

namespace Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.FramedMonopole Submission.Lib.ContactMonopole Submission.Lib.SpinorFrame
open Submission.Lib.FramedWeitzenbock
open scoped Manifold ContDiff

private def coupling (s : Spinor) (j : Fin 3) : Spinor := Complex.I • cliff j s

theorem spinor_expansion (s v : Spinor) :
    (∑ j, spinPair v (coupling s j) • coupling s j) +
      spinPair v (Complex.I • s) • (Complex.I • s) = spinPair s s • v := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [spinPair_value, coupling, Fin.sum_univ_succ, cliff, realPair, Complex.add_re,
      Complex.mul_re, Complex.add_im, Complex.mul_im, smul_eq_mul] <;> ring

private theorem coupling_orthogonal (s : Spinor) (i j : Fin 3) :
    spinPair (coupling s i) (coupling s j) = if i = j then spinPair s s else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [spinPair_value, coupling, cliff, realPair, Complex.add_re, Complex.mul_re,
      Complex.mul_im, smul_eq_mul] <;> ring

private theorem spinPair_i (v w : Spinor) :
    realPair v (Complex.I • w) = -realPair w (Complex.I • v) := by
  norm_num [realPair, Complex.add_re, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  ring

private theorem current_moment (j : Fin 3) (s : Spinor) :
    realPair (cliff j s) (Complex.I • s) = moment j s := by
  fin_cases j <;> norm_num [moment, cliff, realPair, Complex.add_re, Complex.mul_re, Complex.mul_im,
    smul_eq_mul] <;> ring

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

private def complexScalar (kappa : ℂ) : SpinEnd := kappa • ContinuousLinearMap.id ℂ Spinor

theorem dirac_smooth [CompleteSpace E] (f : Frame I M) {b : M → Fin 3 → ℝ}
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun x => b x j)
    {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) :
    ContMDiff I 𝓘(ℝ,Spinor) ∞ (f.dirac b s) := by
  rw [funext (dirac_decomposition f b s)]
  apply ContMDiff.add
  · exact ContMDiff.sum fun j _ =>
      ((cliffL j).restrictScalars ℝ).contDiff.contMDiff.comp (spinCov_smooth f hb hs j)
  · exact spinEval_smooth (smooth_diracCorrection f) hs

theorem dirac_complex_smul (f : Frame I M) (b : M → Fin 3 → ℝ) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (kappa : ℂ) (x : M) :
    f.dirac b (fun y => kappa • s y) x = kappa • f.dirac b s x := by
  let A := complexScalar kappa
  rw [dirac_decomposition, dirac_decomposition, smul_add]
  congr 1
  · change ∑ j, cliffL j (spinCov f b j (fun y => A (s y)) x) = kappa • ∑ j, cliffL j (spinCov f b j s x)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (congrArg (cliffL j) (spinCov_const_end (b := b) f A hs j x)).trans
        ((cliffL j).map_smul kappa (spinCov f b j s x))
  · exact (diracCorrection f x).map_smul kappa (s x)

/-- The missing real component in the Dirac equation is exactly the divergence
of the three spinor moments. -/
theorem dirac_phase_component (f : Frame I M) (b : M → Fin 3 → ℝ) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (x : M) :
    2 * spinPair (f.dirac b s x) (Complex.I • s x) = f.divergence (fun y j => moment j (s y)) x := by
  have hI : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun y => Complex.I • s y) :=
    ((complexScalar Complex.I).restrictScalars ℝ).contDiff.contMDiff.comp hs
  have h := frame_dirac_green f b (hs.mdifferentiable (by simp) x) (hI.mdifferentiable (by simp) x)
  have hc : diracCurrent s (fun y => Complex.I • s y) = fun y j => moment j (s y) :=
    funext fun y => funext fun j => current_moment j (s y)
  rw [hc, dirac_complex_smul f b hs, spinPair_i (s x) (f.dirac b s x)] at h
  rw [spinPair_value]
  linarith only [h]

/-- A smooth orthonormal coframe converts three scalar component functions
back to a global smooth one-form. -/
def oneFormOfComponents (f : Frame I M) (b : M → Fin 3 → ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => b y j) : OneForm I (M := M) :=
  ∑ j, scaleCovector (hb j) (f.covec j)

theorem components_oneFormOfComponents (f : Frame I M) (b : M → Fin 3 → ℝ)
    (hb : ∀ j, ContMDiff I 𝓘(ℝ) ∞ fun y => b y j) :
    f.components (oneFormOfComponents f b hb) = b := by
  funext x j
  change (oneFormOfComponents f b hb x) (f.vec j x) = b x j
  fin_cases j <;> simp [oneFormOfComponents, Fin.sum_univ_three, scaleCovector, f.dual, smul_eq_mul]

/-- Components of the unique potential obtained by cancelling the three
Clifford directions of the Dirac operator. -/
def coefficients (f : Frame I M) (s : M → Spinor) (x : M) (j : Fin 3) :=
  -spinPair (f.dirac (fun _ _ => 0) s x) (coupling (s x) j) / spinPair (s x) (s x)

variable [FiniteDimensional ℝ E]

private theorem coefficients_smooth (f : Frame I M) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hn : ∀ x, spinPair (s x) (s x) ≠ 0)
    (j : Fin 3) : ContMDiff I 𝓘(ℝ) ∞ (fun x => coefficients f s x j) := by
  have hq : ContMDiff I 𝓘(ℝ,Spinor) ∞ (fun x => coupling (s x) j) := by
    simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars', smul_apply, cliffL_apply, coupling] using
      (((Complex.I • cliffL j).restrictScalars ℝ).contDiff.contMDiff.comp hs)
  exact ((spinPair_smooth (dirac_smooth f (fun _ => contMDiff_const) hs) hq).neg).div₀
    (spinPair_smooth hs hs) hn

omit [FiniteDimensional ℝ E] in
private theorem dirac_shift (f : Frame I M) (b : M → Fin 3 → ℝ) (s : M → Spinor) (x : M) :
    f.dirac b s x = f.dirac (fun _ _ => 0) s x + ∑ j, b x j • coupling (s x) j := by
  simpa only [zero_add, one_mul, one_smul, coupling] using
    frame_dirac_perturb f (fun _ _ => 0) b s 1 x

/-- For a nowhere-zero smooth spinor with divergence-free current there is a
unique smooth connection that has it in its Dirac kernel. -/
theorem unique_connection_of_divergence_zero (f : Frame I M) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hn : ∀ x, spinPair (s x) (s x) ≠ 0)
    (hd : ∀ x, f.divergence (fun y j => moment j (s y)) x = 0) :
    ∃! P : OneForm I (M := M), ∀ x, f.dirac (f.components P) s x = 0 := by
  let b := coefficients f s
  let P := oneFormOfComponents f b (coefficients_smooth f hs hn)
  have hP : f.components P = b := components_oneFormOfComponents ..
  refine ⟨P, ?_, ?_⟩
  · intro x
    let v := f.dirac (fun _ _ => 0) s x
    let q := spinPair (s x) (s x)
    have hphase : spinPair v (Complex.I • s x) = 0 := by
      have he := (dirac_phase_component f (fun _ _ => 0) hs x).trans (hd x)
      linarith only [he]
    have he := spinor_expansion (s x) v
    rw [hphase, zero_smul, add_zero] at he
    have hcoef (j : Fin 3) : b x j = -q⁻¹ * spinPair v (coupling (s x) j) := by
      change -_ / _ = _
      ring
    rw [hP, dirac_shift]
    simp_rw [hcoef, mul_smul, ← Finset.smul_sum, he]
    change v + (-q⁻¹) • q • v = 0
    rw [neg_smul, inv_smul_smul₀ (hn x), add_neg_cancel]
  · intro Q hQ
    apply DFunLike.ext
    intro x
    let v := f.dirac (fun _ _ => 0) s x
    have hcomp (i : Fin 3) : f.components Q x i = b x i := by
      have h := hQ x
      rw [dirac_shift] at h
      have he := congrArg (fun w => spinPair w (coupling (s x) i)) h
      simp only [map_add, add_apply, map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul,
        coupling_orthogonal, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_zero, zero_apply] at he
      change _ = -spinPair v (coupling (s x) i) / spinPair (s x) (s x)
      apply (eq_div_iff (hn x)).mpr
      linarith only [he]
    apply ContinuousLinearMap.ext
    intro w
    rw [← f.expand x w, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, map_smul]
    exact congrArg (f.covec i x w • ·) ((hcomp i).trans (congrFun (congrFun hP x) i).symm)

variable [T2Space M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [I.Boundaryless]
  {a : OneForm I (M := M)} {c : BoxCover I M}

/-- The distinguished unit spinor gives an exact solution at every coupling
when the perturbation is its canonical connection. -/
theorem distinguished_solution (g : Background a c) {s : M → Spinor}
    (hs : ContMDiff I 𝓘(ℝ,Spinor) ∞ s) (hn : ∀ x, realPair (s x) (s x) = 1)
    (hm : ∀ x j, moment j (s x) = g.frame.components a x j) :
    ∃ (P : OneForm I (M := M)) (u : Configuration I M),
      u.potential = P ∧ u.spinor = s ∧
      (∀ x, alpha g u x = 1 ∧ beta g u x = 0) ∧ ∀ r, Solves g P r u := by
  have hd (x : M) : g.frame.divergence (fun y j => moment j (s y)) x = 0 := by
    rw [show (fun y j => moment j (s y)) = g.frame.components a from funext fun y => funext (hm y)]
    exact framed_contact_divergence_zero g x
  obtain ⟨P,hdP,_⟩ := unique_connection_of_divergence_zero g.frame hs
    (fun x => by rw [spinPair_value, hn]; exact one_ne_zero) hd
  let u : Configuration I M := ⟨P, frameExterior g.frame P, s⟩
  refine ⟨P,u,rfl,rfl,?_,?_⟩
  · intro x
    have hsum : ∑ j, g.frame.components a x j * moment j (s x) = 1 := by
      simpa only [hm, ← sq] using g.unit x
    change Real.sqrt ((realPair (s x) (s x)+_)/2) = 1 ∧ Real.sqrt ((realPair (s x) (s x)-_)/2) = 0
    rw [hn, hsum]
    norm_num
  · intro r
    refine ⟨hs,frameExterior_derivative g.frame P,hdP,?_⟩
    intro x j
    change g.frame.magnetic (frameExterior g.frame P) x j = r*(moment j (s x)-_) + _
    rw [frame_magnetic_curl g.frame (frameExterior_derivative g.frame P), hm, sub_self, mul_zero, zero_add]

end Submission.Obl.Weinstein__hessianSpectralWindows.ContactSpinConnection
