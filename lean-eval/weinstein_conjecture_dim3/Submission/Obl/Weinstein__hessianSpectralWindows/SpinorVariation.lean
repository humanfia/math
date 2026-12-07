-- Adapted from this LOT tree, o008/x0023 at cdadef8, SpinorVariation.lean.
import Submission.Lib.MovingDirac
import Submission.Obl.Weinstein__hessianSpectralWindows.DiracGreen
import Submission.Obl.Weinstein__hessianSpectralWindows.FramedDivergence

/-! # The formal adjoint of the spin Dirac operator and stationarity in spinor directions -/

namespace Submission.Obl.Weinstein__hessianSpectralWindows

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.SpinorFrame (cliffL cliffL_apply)
open Submission.Lib.MovingDirac (spinCorrection spinCorrection_apply)
open Submission.Lib.FramedWeitzenbock (frame_deriv_smooth frame_bracket_smooth)
open MeasureTheory
open scoped Manifold ContDiff

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

variable [FiniteDimensional ℝ E]

private theorem continuous_christoffel (f : Frame I M) (i j k : Fin 3) :
    Continuous (f.christoffel i j k) := by
  have hB (p q l : Fin 3) := (frame_bracket_smooth f p q l).continuous
  exact (((hB i j k).sub (hB j k i)).add (hB k i j)).div_const 2

private theorem continuous_dirac (f : Frame I M) (B : M → Fin 3 → ℝ)
    (hB : ∀ j, Continuous (fun x => B x j)) {s : M → Spinor} (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) :
    Continuous (f.dirac B s) := by
  have hd (j : Fin 3) := (frame_deriv_smooth f hs j).continuous
  have hc (j : Fin 3) : Continuous (cliff j) :=
    (cliffL j).continuous.congr fun s => cliffL_apply j s
  have hs' := hs.continuous
  have hΓ := continuous_christoffel f
  unfold Frame.dirac
  fun_prop

private theorem continuous_spin_pair {s t : M → Spinor} (hs : Continuous s) (ht : Continuous t) :
    Continuous (fun x => realPair (s x) (t x)) := by unfold realPair; fun_prop

omit [FiniteDimensional ℝ E] in
private theorem dirac_spinor_line (f : Frame I M) (B : M → Fin 3 → ℝ) {s u : M → Spinor} {x : M}
    (hs : MDifferentiableAt I 𝓘(ℝ, Spinor) s x) (hu : MDifferentiableAt I 𝓘(ℝ, Spinor) u x) (t : ℝ) :
    f.dirac B (fun y => s y + t • u y) x = f.dirac B s x + t • f.dirac B u x := by
  let Γ (i j k : Fin 3) := f.christoffel i j k x
  let C (j : Fin 3) := (cliffL j).restrictScalars ℝ
  let Z (j : Fin 3) := (((Complex.I * (B x j : ℂ)) • ContinuousLinearMap.id ℂ Spinor) +
    spinCorrection Γ j).restrictScalars ℝ
  have hform (v : M → Spinor) : f.dirac B v x = ∑ j, C j (f.deriv j v x + Z j (v x)) := by
    unfold Frame.dirac
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [C, Z, spinCorrection_apply, Γ, add_assoc]
  have hd (j : Fin 3) : f.deriv j (fun y => s y + t • u y) x = f.deriv j s x + t • f.deriv j u x := by
    have h := (hs.hasMFDerivAt.add (hu.hasMFDerivAt.const_smul t)).mfderiv
    exact DFunLike.congr_fun h (f.vec j x)
  rw [hform, hform, hform, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hd]
  simp only [map_add, map_smul, smul_add]
  abel

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M} (g : Background a c) [IsFiniteMeasure g.vol]

/-- The framed spin Dirac operator with real scalar connection is formally self-adjoint. -/
theorem frame_dirac_formal_adjoint (B : M → Fin 3 → ℝ) (hB : ∀ j, Continuous (fun x => B x j))
    {s u : M → Spinor} (hs : ContMDiff I 𝓘(ℝ, Spinor) ∞ s) (hu : ContMDiff I 𝓘(ℝ, Spinor) ∞ u) :
    (∫ x, realPair (g.frame.dirac B s x) (u x) ∂g.vol) = ∫ x, realPair (s x) (g.frame.dirac B u x) ∂g.vol := by
  have hint {v : M → ℝ} (h : Continuous v) : Integrable v g.vol :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply sub_eq_zero.mp
  rw [← integral_sub (hint (continuous_spin_pair (continuous_dirac g.frame B hB hs) hu.continuous))
    (hint (continuous_spin_pair hs.continuous (continuous_dirac g.frame B hB hu)))]
  have heq (x : M) := frame_dirac_green g.frame B (hs.mdifferentiable (by simp) x) (hu.mdifferentiable (by simp) x)
  simp_rw [heq]
  exact framed_integral_divergence g _ (contMDiff_diracCurrent hs hu)

/-- An affine spinor variation at fixed connection. -/
def varySpinor (u : Configuration I M) (v : M → Spinor) (t : ℝ) : Configuration I M :=
  {u with spinor := fun x => u.spinor x + t • v x}

private theorem spin_pair_line (v s w : Spinor) (t : ℝ) :
    realPair (t • v) (s + t • w) = t * realPair v s + t ^ 2 * realPair v w := by
  simp [realPair, Complex.add_re, Complex.add_im, Complex.mul_re]
  ring

/-- Every solution is stationary in every smooth spinor direction. -/
theorem framed_action_spinor_stationary {h : OneForm I (M := M)} {u : Configuration I M} {r : ℝ}
    (hu : Solves g h r u) (b : ℝ) {v : M → Spinor} (hv : ContMDiff I 𝓘(ℝ, Spinor) ∞ v) :
    HasDerivAt (fun t => framedAction g h b r (varySpinor u v t)) 0 0 := by
  let B := g.frame.components u.potential
  let D := g.frame.dirac B v
  have hB (j : Fin 3) : Continuous (fun x => B x j) := continuous_frame_component g u.potential j
  have ht : Continuous D := continuous_dirac g.frame B hB hv
  have hint {s : M → ℝ} (hc : Continuous s) : Integrable s g.vol :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, realPair (D x) (u.spinor x) ∂g.vol) = 0 := by
    change (∫ x, realPair (g.frame.dirac B v x) (u.spinor x) ∂g.vol) = 0
    rw [frame_dirac_formal_adjoint g B hB hv hu.1]
    simp only [B, hu.2.2.1, realPair, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero,
      Complex.zero_re, integral_zero]
  let L := ∫ x, realPair (D x) (v x) ∂g.vol
  have hv' (t : ℝ) : framedAction g h b r (varySpinor u v t) =
      (charge g h u - r * energy g b u) / 2 + t ^ 2 * (r * L) := by
    change _ + r * (∫ x, realPair (g.frame.dirac B (fun y => u.spinor y + t • v y) x)
      (u.spinor x + t • v x) ∂g.vol) = _
    have hx (x : M) : g.frame.dirac B (fun y => u.spinor y + t • v y) x = t • D x := by
      rw [dirac_spinor_line _ _ (hu.1.mdifferentiable (by simp) x) (hv.mdifferentiable (by simp) x)]
      change g.frame.dirac (g.frame.components u.potential) u.spinor x + _ = _
      rw [hu.2.2.1 x, zero_add]
    simp_rw [hx, spin_pair_line]
    rw [integral_add (f := fun x => t * realPair (D x) (u.spinor x))
      ((hint (continuous_spin_pair ht hu.1.continuous)).const_mul t)
      ((hint (continuous_spin_pair ht hv.continuous)).const_mul (t ^ 2)),
      integral_const_mul, integral_const_mul, hz]
    change (charge g h u - r * energy g b u) / 2 + r * (t * 0 + t ^ 2 * L) = _
    ring
  simp_rw [hv']
  simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) ((charge g h u - r * energy g b u) / 2)).add
    (((hasDerivAt_id 0).pow 2).mul_const (r * L))

end

end Submission.Obl.Weinstein__hessianSpectralWindows
