-- Adapted from this LOT tree, o070/x0171 at deb4397, SimultaneousMorse.lean.
-- Adapted from this LOT tree, o063/x0159 at 63b79b2, SimultaneousMorse.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.InvariantMorse
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedMass
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FixedRegularity

/-! A single invariant correction regularizes the fixed and free strata. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse

open Set Function Filter MeasureTheory InvariantMorse
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open Submission.Lib.FiniteMorseApproximation
open scoped Topology ContDiff

variable {b c : ℕ}

def correction (a : ℝ × Coeff b c) (x : State b c) : ℝ :=
  a.1*FixedMass.mass x.2 + perturb a.2 x

theorem smooth_correction : ContDiff ℝ ∞ (uncurry (@correction b c)) :=
  (contDiff_fst.fst.mul (FixedMass.smooth_mass.comp contDiff_snd.snd)).add
    (InvariantMorse.smooth.comp (contDiff_fst.snd.prodMk contDiff_snd))

theorem mass_rotate (w : ℂ) (hw : ‖w‖ = 1) (z : FixedMass.Spin c) :
    FixedMass.mass (w • z) = FixedMass.mass z := by
  have h : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq,hw,one_pow]
  simp [FixedMass.mass,FixedMass.dot_diag,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,h]

theorem invariant (a : ℝ × Coeff b c) (w : ℂ) (hw : ‖w‖ = 1) (x : State b c) :
    correction a (rotate w x) = correction a x := by
  unfold correction
  rw [InvariantMorse.invariant _ _ hw]
  change _*FixedMass.mass (w • x.2) + _ = _
  rw [mass_rotate _ hw]

/-- The correction preserves both the value and the entire stationary equation
at every fixed field, including fixed fields outside the marked branches. -/
theorem fixed_data (a : ℝ × Coeff b c) (v : Fin b → ℝ) :
    correction a (v,0) = 0 ∧ fderiv ℝ (correction a) (v,0) = 0 := by
  refine ⟨by simp [correction,FixedMass.mass,fixed_zero],?_⟩
  let P := ContinuousLinearMap.snd ℝ (Fin b → ℝ) (Fin c → ℂ)
  have mass := ((FixedMass.mass_derivative (0 : Fin c → ℂ)).comp (v,0) P.hasFDerivAt).const_mul a.1
  have tilt := ((InvariantMorse.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) (v,0) : DifferentiableAt ℝ (perturb a.2) (v,0)).hasFDerivAt
  change HasFDerivAt (perturb a.2) (fderiv ℝ (perturb a.2) (v,0)) (v,0) at tilt
  rw [fixed_derivative] at tilt
  have d := (mass.add tilt).fderiv
  change fderiv ℝ (correction a) (v,0) = _ at d
  simpa only [map_zero,ContinuousLinearMap.zero_comp,smul_zero,add_zero] using d

/-- All three errors may be made uniformly small on any compact block. -/
theorem small {N : Set (State b c)} (hN : IsCompact N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ × Coeff b c in 𝓝 0, ∀ x ∈ N, |correction a x| < ε ∧
      ‖fderiv ℝ (correction a) x‖ < ε ∧ ‖Hess (correction a) x‖ < ε := by
  have hD := smooth_partial (@smooth_correction b c)
  have hDD := smooth_partial hD
  have hz : correction (0 : ℝ × Coeff b c) = 0 := by ext x; simp [correction,perturb]
  apply hN.eventually_forall_of_forall_eventually
  intro x _
  apply Eventually.and
  · apply smooth_correction.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hz] using hε
  apply Eventually.and
  · apply hD.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hz] using hε
  · apply hDD.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hz] using hε

/-- The marked fixed fields need only have injective real Hessians and
penalty-independent spinor Hessians. A mass shift separates the finite
normal spectra; invariant polynomial perturbations then preserve those
fixed Hessians' invertibility while making all free critical orbits regular. -/
theorem exists_regular {J : Type*} [Finite J]
    (f : J → ℝ → State b c → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (uncurry (f j)))
    (hrot : ∀ j t w, ‖w‖ = 1 → ∀ x, f j t (rotate w x) = f j t x)
    (u : J → Fin b → ℝ)
    (hreal : ∀ j t, Injective (Hess (fun y => f j t (y,0)) (u j)))
    (hnormal : ∀ j t, Hess (fun z => f j t (u j,z)) 0 = Hess (fun z => f j 0 (u j,z)) 0)
    {U : Set (ℝ × Coeff b c)} (hU : U ∈ 𝓝 0) :
    ∃ a ∈ U, (∀ j t, regularOrbit (fun x => f j t x + correction a x) (u j,0)) ∧
      ∀ᵐ t : ℝ, ∀ j x, x.2 ≠ 0 → critical (fun y => f j t y + correction a y) x →
        regularOrbit (fun y => f j t y + correction a y) x := by
  obtain ⟨S,hS,T,hT,hST⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hS
  let H (j : J) := Hess (fun z => f j 0 (u j,z)) 0
  obtain ⟨s,hs,hinj⟩ := FixedMass.exists_shift H hε
  have hsS : s ∈ S := hball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hs.1] using hs.2)
  let F (j : J) (t : ℝ) (x : State b c) := f j t x + s*FixedMass.mass x.2
  have hF (j : J) : ContDiff ℝ ∞ (uncurry (F j)) :=
    (hf j).add (contDiff_const.mul (FixedMass.smooth_mass.comp contDiff_snd.snd))
  have invF (j : J) (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1) (x : State b c) :
      F j t (rotate w x) = F j t x := by
    unfold F
    rw [hrot _ _ _ hw]
    change _ + s*FixedMass.mass (w • x.2) = _
    rw [mass_rotate _ hw]
  let G (l : Coeff b c) (j : J) (t : ℝ) (x : State b c) := F j t x + perturb l x
  let K (j : J) (l : Coeff b c) := Hess (fun z => perturb l (u j,z)) 0
  have hK (j : J) : Continuous (K j) := by
    have hj : ContDiff ℝ ∞ (uncurry (fun (l : Coeff b c) (z : FixedMass.Spin c) => perturb l (u j,z))) :=
      InvariantMorse.smooth.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
    exact (smooth_partial (smooth_partial hj)).continuous.comp (continuous_id.prodMk continuous_const)
  let N (j : J) (l : Coeff b c) := H j + s • FixedMass.dot c + K j l
  have N₀ (j : J) : N j 0 = H j + s • FixedMass.dot c := by
    simp [N,K,perturb,Hess]
  have smoothG (l : Coeff b c) (j : J) (t : ℝ) : ContDiff ℝ ∞ (G l j t) :=
    ((hF j).comp (contDiff_const.prodMk contDiff_id)).add
      (InvariantMorse.smooth.comp (contDiff_const.prodMk contDiff_id))
  have good := FixedRegularity.eventually_regular_fixed (0 : Coeff b c) G u N
    (fun j => (continuous_const.add (hK j)).continuousAt)
    (fun j => N₀ j ▸ hinj j) smoothG
    (fun l j t => FixedRegularity.even_of_invariant (fun w hw x => by
      dsimp only [G]
      rw [invF _ _ _ hw,InvariantMorse.invariant _ _ hw]))
    (fun l j t => by simpa [G,F,fixed_zero,FixedMass.mass] using hreal j t)
    (fun l j t => by
      have base : ContDiff ℝ ∞ (fun z => f j t (u j,z)) :=
        (hf j).comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have shifted := FixedRegularity.hessian_add_mul _ _ base FixedMass.smooth_mass s 0
      have hpert : ContDiff ℝ ∞ (fun z => perturb l (u j,z)) :=
        InvariantMorse.smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      have add := FixedRegularity.hessian_add_mul (fun z => f j t (u j,z) + s*FixedMass.mass z) _
        (base.add (contDiff_const.mul FixedMass.smooth_mass)) hpert 1 0
      simp only [one_mul,one_smul,shifted,hnormal j t,FixedMass.hessian_mass] at add
      exact add)
  obtain ⟨l,⟨hl,hfix⟩,hfree⟩ := free_regular F hF invF (inter_mem hT good)
  refine ⟨(s,l),hST ⟨hsS,hl⟩,?_,?_⟩
  · simpa [G,F,correction,add_assoc] using hfix
  · simpa [F,correction,add_assoc] using hfree

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse
