-- Adapted from this LOT tree, o064/x0160 at 1fe4f52, CriticalBranch.lean.
-- Adapted from this LOT tree, o060/x0148 at 4242adb, CriticalBranch.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FinitePenaltyWindow
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Local critical action branches and their logarithmic slopes. -/

noncomputable section

namespace Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FinitePenaltyWindow

open Set Filter
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A nondegenerate critical point continues uniquely on a slice as the
penalty coefficient varies. At a free circle orbit V can be the transverse
slice, since the invariant potential has the same value on every phase. -/
theorem implicit_critical {Q H : V → ℝ} (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    {x : V} {a : ℝ} (hx : fderiv ℝ (fun v => Q v+a*H v) x = 0)
    (hi : (fderiv ℝ (fderiv ℝ (fun v => Q v+a*H v)) x).IsInvertible) :
    ∃ g : ℝ → V, g a = x ∧ ContDiffAt ℝ ∞ g a ∧
      (∀ᶠ p : ℝ × V in 𝓝 (a,x), fderiv ℝ (fun v => Q v+p.1*H v) p.2 = 0 ↔ g p.1 = p.2) ∧
      HasDerivAt (fun s => Q (g s)+s*H (g s)) (H x) a := by
  let G (p : ℝ × V) := fderiv ℝ Q p.2 + p.1 • fderiv ℝ H p.2
  have hq := hQ.differentiable (by simp)
  have hh := hH.differentiable (by simp)
  have formula (b : ℝ) (z : V) : fderiv ℝ (fun v => Q v+b*H v) z = G (b,z) :=
    ((hq z).hasFDerivAt.add ((hh z).hasFDerivAt.const_mul b)).fderiv
  have smooth : ContDiff ℝ ∞ G := ((hQ.fderiv_right (m := ∞) (by simp)).comp contDiff_snd).add
    (contDiff_fst.smul ((hH.fderiv_right (m := ∞) (by simp)).comp contDiff_snd))
  have he : (fderiv ℝ G (a,x)).comp (ContinuousLinearMap.inr ℝ ℝ V) =
      fderiv ℝ (fderiv ℝ (fun v => Q v+a*H v)) x := by
    have hc := ((smooth.differentiable (by simp) (a,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right a x)).fderiv
    have hf : G ∘ (fun v => (a,v)) = fderiv ℝ (fun v => Q v+a*H v) := funext fun z => (formula a z).symm
    rw [hf] at hc
    exact hc.symm
  have inv : ((fderiv ℝ G (a,x)).comp (ContinuousLinearMap.inr ℝ ℝ V)).IsInvertible := he ▸ hi
  have h₀ : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g := (smooth.contDiffAt (x := (a,x))).implicitFunction h₀ inv
  have self : g a = x := smooth.contDiffAt.implicitFunction_apply_self h₀ inv
  have hg : ContDiffAt ℝ ∞ g a := smooth.contDiffAt.contDiffAt_implicitFunction h₀ inv
  refine ⟨g,self,hg,?_,?_⟩
  · have hz : G (a,x) = 0 := (formula _ _).symm.trans hx
    filter_upwards [smooth.contDiffAt.eventually_apply_eq_iff_implicitFunction h₀ inv] with p hp
    rwa [formula,← hz]
  · have hcrit : HasFDerivAt (fun v => Q v+a*H v) (0 : V →L[ℝ] ℝ) (g a) := by
      rw [self,← hx]
      exact ((hq x).add ((hh x).const_mul a)).hasFDerivAt
    exact self ▸ critical_slope Q H (hg.differentiableAt h₀) (hh (g a)) hcrit

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] in
/-- After logarithmic reparameterization the critical action derivative
divided by L is exactly the confining term at that critical point. -/
theorem log_critical_slope {Q H : V → ℝ} (L s : ℝ) {g : ℝ → V} (x : V)
    (h : HasDerivAt (fun a => Q (g a)+a*H (g a)) (H x) (Real.exp (L*(s-1)))) :
    HasDerivAt (fun u => let a := Real.exp (L*(u-1)); Q (g a)+a*H (g a))
      (L*(Real.exp (L*(s-1))*H x)) s := by
  have he := (((hasDerivAt_id s).sub_const 1).const_mul L).exp
  convert h.comp s he using 1
  · rfl
  · dsimp
    ring

end Submission.Obl.Weinstein__stoppedBorelMorseFiltration.FinitePenaltyWindow
