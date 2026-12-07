-- Adapted from this LOT tree, o070/x0171 at deb4397, PhysicalMorseBounds.lean.
-- Adapted from this LOT tree, o063/13650c5 at 13650c5, PhysicalMorseBounds.lean.
import Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse
import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Uniform perturbation bounds in the Hilbert metric of each physical trial space. -/

noncomputable section
namespace Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse

open Set Function Filter InvariantMorse MeasureTheory
open Submission.Lib.FiniteMorseApproximation
open Submission.Obl.Weinstein__freeBorelOrbitCriticalDegrees.FixedBlocks
open scoped Topology ContDiff Gradient

variable {b c : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem metric_small {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {m : P → V → ℝ} (hm : ContDiff ℝ ∞ (uncurry m)) (hm₀ : m 0 = 0)
    {N : Set V} (compact : IsCompact N) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a in 𝓝 0, ∀ v ∈ N, |m a v| < ε ∧
      ‖∇ (m a) v‖ < ε ∧ ‖fderiv ℝ (∇ (m a)) v‖ < ε := by
  let g (a : P) := ∇ (m a)
  have hd₁ := smooth_partial hm
  have hg : ContDiff ℝ ∞ (uncurry g) := (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.contDiff.comp hd₁
  have hd₂ := smooth_partial hg
  have hg₀ : g 0 = 0 := by
    funext x
    change (InnerProductSpace.toDual ℝ V).symm (fderiv ℝ (m 0) x) = 0
    simp [hm₀]
  apply compact.eventually_forall_of_forall_eventually
  intro x _
  apply Eventually.and
  · apply hm.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hm₀] using pos
  apply Eventually.and
  · apply hg.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hg₀] using pos
  · apply hd₂.continuous.norm.continuousAt.eventually_lt continuousAt_const
    simpa [uncurry,hg₀] using pos

set_option maxHeartbeats 700000 in
/-- The required value, gradient, and derivative bounds can be imposed in the
original Hilbert norm even when the chosen coefficient coordinates are distorted. -/
theorem physical_small (e : V →L[ℝ] State b c) {N : Set V} (compact : IsCompact N)
    {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ a : ℝ × Coeff b c in 𝓝 0, ∀ v ∈ N, |correction a (e v)| < ε ∧
      ‖∇ (correction a ∘ e) v‖ < ε ∧ ‖fderiv ℝ (∇ (correction a ∘ e)) v‖ < ε := by
  let m (a : ℝ × Coeff b c) (v : V) := correction a (e v)
  have pull : ContDiff ℝ ∞ (fun z : (ℝ × Coeff b c) × V => (z.1,e z.2)) :=
    contDiff_fst.prodMk (e.contDiff.comp contDiff_snd)
  have hm : ContDiff ℝ ∞ (uncurry m) := (@smooth_correction b c).comp pull
  have zero : correction (0 : ℝ × Coeff b c) = 0 := by ext x; simp [correction,perturb]
  have hm₀ : m 0 = 0 := funext (fun v => congrFun zero (e v))
  exact metric_small (m := m) hm hm₀ compact pos

/-- Simultaneous transverse regularity and all three physical estimates hold
for one common correction on the actual trial window. -/
theorem exists_physical {J : Type*} [Finite J] (e : V →L[ℝ] State b c)
    (f : J → ℝ → State b c → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (uncurry (f j)))
    (hrot : ∀ j t w, ‖w‖ = 1 → ∀ x, f j t (rotate w x) = f j t x)
    (u : J → Fin b → ℝ)
    (hreal : ∀ j t, Injective (Hess (fun y => f j t (y,0)) (u j)))
    (hnormal : ∀ j t, Hess (fun z => f j t (u j,z)) 0 = Hess (fun z => f j 0 (u j,z)) 0)
    {N : Set V} (compact : IsCompact N) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : ℝ × Coeff b c, (∀ v ∈ N, |correction a (e v)| < ε ∧
      ‖∇ (correction a ∘ e) v‖ < ε ∧ ‖fderiv ℝ (∇ (correction a ∘ e)) v‖ < ε) ∧
      (∀ j t, regularOrbit (fun x => f j t x + correction a x) (u j,0)) ∧
      ∀ᵐ t : ℝ, ∀ j x, x.2 ≠ 0 → critical (fun y => f j t y + correction a y) x →
        regularOrbit (fun y => f j t y + correction a y) x :=
  exists_regular f hf hrot u hreal hnormal (physical_small e compact pos)

end Submission.Obl.Weinstein__markedCoulombGalerkinWindows.SimultaneousMorse
