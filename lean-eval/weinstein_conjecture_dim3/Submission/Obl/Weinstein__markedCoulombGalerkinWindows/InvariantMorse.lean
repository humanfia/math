-- Adapted from this LOT tree, o070/x0171 at deb4397, InvariantMorse.lean.
-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, InvariantMorse.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.AffineMorse
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.HessianPullback
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.FreeCharts

/-! Simultaneous invariant perturbations of the sampled actions. -/

noncomputable section

namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows
namespace InvariantMorse

open Function MeasureTheory Set Filter FreeCharts
open scoped Topology ContDiff
open Submission.Lib.FiniteMorseApproximation

variable {b c : ℕ}

abbrev Coeff (b c : ℕ) := (j : Fin c) → Slice b j →L[ℝ] ℝ

def perturb (l : Coeff b c) (x : State b c) := ∑ j, l j (coord j x)

theorem smooth : ContDiff ℝ ∞ (uncurry (@perturb b c)) := by
  unfold perturb uncurry
  apply ContDiff.sum
  intro j _
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin c => Slice b j →L[ℝ] ℝ) j).contDiff.comp
    contDiff_fst).clm_apply ((coord_smooth j).comp contDiff_snd)

theorem invariant (l : Coeff b c) (z : ℂ) (hz : ‖z‖ = 1) (x : State b c) :
    perturb l (rotate z x) = perturb l x := by simp [perturb,coord_rotate _ _ hz]

theorem fixed_zero (l : Coeff b c) (u : Fin b → ℝ) : perturb l (u,0) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [show coord j (u,0) = 0 by ext <;> simp [coord], map_zero]

/-- An invariant function that vanishes on the fixed locus has zero derivative
there. Invariance under the half-turn kills every normal derivative. -/
theorem fixed_derivative (l : Coeff b c) (u : Fin b → ℝ) :
    fderiv ℝ (perturb l) (u,0) = 0 := by
  have hf : Differentiable ℝ (perturb l) := (smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp)
  let negSpin : State b c →L[ℝ] State b c := (ContinuousLinearMap.fst ℝ _ _).prod
    (-ContinuousLinearMap.snd ℝ _ _)
  have heq : (perturb l) ∘ negSpin = perturb l := by
    funext x
    simpa [negSpin,rotate] using invariant l (-1) (by simp) x
  have hnorm := congrArg (fun f : State b c → ℝ => fderiv ℝ f (u,0)) heq
  rw [fderiv_comp _ (hf _) negSpin.differentiableAt, negSpin.fderiv] at hnorm
  have hfix : negSpin (u,0) = (u,0) := by simp [negSpin]
  rw [hfix] at hnorm
  have htan := (hf _).hasFDerivAt.comp u (hasFDerivAt_prodMk_left u (0 : Fin c → ℂ))
  have heq' : (perturb l) ∘ (fun x : Fin b → ℝ => (x,0)) = fun _ => 0 := funext (fixed_zero l)
  rw [heq'] at htan
  have hz := htan.unique (hasFDerivAt_const _ _)
  apply ContinuousLinearMap.ext
  intro x
  have ha := congrArg (fun L : (Fin b → ℝ) →L[ℝ] ℝ => L x.1) hz
  have hb := congrArg (fun L : State b c →L[ℝ] ℝ => L (0,x.2)) hnorm
  change fderiv ℝ (perturb l) (u,0) (x.1,0) = 0 at ha
  have hneg : negSpin (0,x.2) = -(0,x.2) := by simp [negSpin]
  simp only [ContinuousLinearMap.comp_apply,hneg,map_neg] at hb
  change fderiv ℝ (perturb l) (u,0) x = 0
  rw [show x = (x.1,0) + (0,x.2) by simp,map_add,ha]
  linarith

private abbrev Other (b : ℕ) {c : ℕ} (j : Fin c) :=
  (k : {k : Fin c // k ≠ j}) → Slice b (k : Fin c) →L[ℝ] ℝ

private def split (j : Fin c) :
    (Coeff b c × ℝ) ≃L[ℝ] (Other b j × ℝ) × (Slice b j →L[ℝ] ℝ) :=
  let e : Coeff b c ≃ₗ[ℝ] (Slice b j →L[ℝ] ℝ) × Other b j :=
    { Equiv.piSplitAt j (fun k => Slice b k →L[ℝ] ℝ) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((e.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodAssoc ℝ _ _ _)).trans (ContinuousLinearEquiv.prodComm ℝ _ _)

/-- A jointly smooth one-parameter family of circle-invariant functions has,
after a generic perturbation, only transversely Morse critical orbits on the
free stratum for almost every parameter. The joint assertion uses any additive
Haar measure on the perturbation and parameter space. -/
theorem free_regular_ae (μ : Measure (Coeff b c × ℝ)) [μ.IsAddHaarMeasure]
    (f : ℝ → State b c → ℝ) (hf : ContDiff ℝ ∞ (uncurry f))
    (hrot : ∀ t z, ‖z‖ = 1 → ∀ x, f t (rotate z x) = f t x) :
    ∀ᵐ s ∂μ, ∀ x : State b c, x.2 ≠ 0 →
      critical (fun w => f s.2 w + perturb s.1 w) x →
      regularOrbit (fun w => f s.2 w + perturb s.1 w) x := by
  classical
  have perChart (j : Fin c) : ∀ᵐ s ∂μ, ∀ x : State b c, x.2 j ≠ 0 →
      critical (fun w => f s.2 w + perturb s.1 w) x →
      regularOrbit (fun w => f s.2 w + perturb s.1 w) x := by
    let U : Set ((Other b j × ℝ) × Slice b j) := {w | 0 < w.2.2.1}
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    let g (a : Other b j × ℝ) (y : Slice b j) := f a.2 (sectionAt j y) +
      ∑ k : {k : Fin c // k ≠ j}, a.1 k (coord k.val (sectionAt j y))
    have hg : ContDiffOn ℝ ∞ (uncurry g) U := by
      intro w hw
      apply ContDiffAt.contDiffWithinAt
      have hs := (section_smooth j hw).comp w contDiffAt_snd
      apply ContDiffAt.add
      · exact hf.contDiffAt.comp w ((contDiffAt_snd.comp w contDiffAt_fst).prodMk hs)
      apply ContDiffAt.sum
      intro k _
      exact (show ContDiffAt ℝ ∞ (fun z : (Other b j × ℝ) × Slice b j => z.1.1 k) w by fun_prop
        ).clm_apply ((coord_smooth k.val).contDiffAt.comp w hs)
    filter_upwards [AffineMorse.ae_morse μ (split j) hU g hg] with s hreg
    intro x hx hcrit
    let a := (split j s).1
    let G (y : Slice b j) := g a y + s.1 j y
    have heq : (fun w => f s.2 w + perturb s.1 w) =ᶠ[𝓝 x] G ∘ coord j := by
      have hopen : IsOpen {w : State b c | w.2 j ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hx] with w hw
      have hr := rotate_section j hw
      have hfw := hrot s.2 _ (norm_unitAt j hw) (sectionAt j (coord j w))
      rw [hr] at hfw
      have hk (k : Fin c) := coord_rotate k _ (norm_unitAt j hw) (sectionAt j (coord j w))
      simp only [hr] at hk
      change f s.2 w + ∑ k, s.1 k (coord k w) =
        (f s.2 (sectionAt j (coord j w)) +
        ∑ k : {k : Fin c // k ≠ j}, s.1 k (coord k.val (sectionAt j (coord j w)))) + s.1 j (coord j w)
      rw [← hfw]
      simp only [← hk]
      rw [add_assoc,add_right_inj,add_comm]
      exact Fintype.sum_eq_add_sum_subtype_ne _ j
    have hy : (a,coord j x) ∈ U := Complex.normSq_pos.mpr hx
    have hsG : ContDiffAt ℝ ∞ G (coord j x) :=
      ((hg.contDiffAt (hU.mem_nhds hy)).comp _ (contDiffAt_const.prodMk contDiffAt_id)).add
        (s.1 j).contDiff.contDiffAt
    have hu := (coord_smooth (b := b) j).contDiffAt (x := x)
    have hsub := surjective_derivative j hx
    have hG := (HessianPullback.at_critical hu hsG heq hsub hcrit).1
    have hregG : Injective (fderiv ℝ (fderiv ℝ G) (coord j x)) := hreg _ hy hG
    intro v
    rw [HessianPullback.kernel hu hsG heq hsub hcrit hregG v]
    exact Iff.of_eq (congrArg (fun W : Submodule ℝ (State b c) => v ∈ W) (kernel_eq_phase j hx))
  filter_upwards [ae_all_iff.mpr perChart] with s hs
  intro x hx
  obtain ⟨j,hj⟩ : ∃ j, x.2 j ≠ 0 := by contrapose! hx; exact funext hx
  exact hs j x hj

theorem smooth_partial {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : P → X → Y} (hF : ContDiff ℝ ∞ (uncurry F)) :
    ContDiff ℝ ∞ (uncurry fun l => fderiv ℝ (F l)) := by
  have h : ContDiff ℝ ∞ (fun z : (P × X) × X => F z.1.1 z.2) :=
    hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact h.fderiv (f := fun w : P × X => F w.1) contDiff_snd (by simp)

/-- All three errors in value, first derivative, and Hessian on a compact
block go to zero with the perturbation coefficients. -/
theorem eventually_small {N : Set (State b c)} (hN : IsCompact N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : Coeff b c in 𝓝 0, ∀ x ∈ N, |perturb l x| < δ ∧
      ‖fderiv ℝ (perturb l) x‖ < δ ∧ ‖fderiv ℝ (fderiv ℝ (perturb l)) x‖ < δ := by
  let D := fun l : Coeff b c => fderiv ℝ (perturb l)
  have hD : ContDiff ℝ ∞ (uncurry D) := smooth_partial smooth
  have hDD := smooth_partial hD
  have h0 : perturb (0 : Coeff b c) = 0 := by ext; simp [perturb]
  apply hN.eventually_forall_of_forall_eventually
  intro x _
  apply Filter.Eventually.and
  · apply smooth.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,h0] using hδ
  apply Filter.Eventually.and
  · apply hD.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,D,h0] using hδ
  · apply hDD.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,D,h0] using hδ

/-- One perturbation in any prescribed neighborhood of zero works for all
sampled fibers and for almost every common penalty parameter. -/
theorem free_regular {Q : Type*} [Countable Q]
    (f : Q → ℝ → State b c → ℝ) (hf : ∀ q, ContDiff ℝ ∞ (uncurry (f q)))
    (hrot : ∀ q t z, ‖z‖ = 1 → ∀ x, f q t (rotate z x) = f q t x)
    {U : Set (Coeff b c)} (hU : U ∈ 𝓝 0) :
    ∃ l ∈ U, ∀ᵐ t : ℝ, ∀ (q : Q) (x : State b c), x.2 ≠ 0 →
      critical (fun w => f q t w + perturb l w) x →
      regularOrbit (fun w => f q t w + perturb l w) x := by
  let μ : Measure (Coeff b c) := Measure.addHaar
  have hall := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr (fun q =>
    free_regular_ae (μ.prod volume) (f q) (hf q) (hrot q)))
  exact Measure.exists_mem_of_measure_ne_zero_of_ae (μ.measure_pos_of_mem_nhds hU).ne'
    (ae_restrict_of_ae hall)

end InvariantMorse
end Submission.Obl.Weinstein__markedCoulombGalerkinWindows
