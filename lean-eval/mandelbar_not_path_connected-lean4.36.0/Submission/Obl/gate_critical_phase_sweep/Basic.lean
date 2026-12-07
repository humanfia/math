import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps
import Submission.Seed.Mandelbar.SecondIterate

-- v4.36 port: noncomputable section
noncomputable section


open Filter Topology Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis

namespace Submission.Obl.gate_critical_phase_sweep

def F (a : ℂ) : ℂ → ℂ := (Tantibar a)^[10]

lemma F_iterate (a w : ℂ) (n : ℕ) : (F a)^[n] w = (Tantibar a)^[10 * n] w := by
  change ((Tantibar a)^[10])^[n] w = _
  rw [← Function.iterate_mul]

lemma continuous_iterate (n : ℕ) : Continuous (fun p : ℂ × ℂ => (F p.1)^[n] p.2) := by
  simpa only [F_iterate] using Submission.Seed.Mandelbar.continuous_iterate_tantibar (10 * n)

lemma differentiable_F (c : ℂ) : Differentiable ℂ (F c) := by
  have h := (Submission.Seed.Mandelbar.secondIterate c).differentiable.iterate 5
  convert h using 1
  funext w
  exact congrFun (Submission.Seed.Mandelbar.iterate_two_mul c 5) w

lemma halfplane_open (b : ℝ) : IsOpen {w : ℂ | w.re < b} :=
  isOpen_lt Complex.continuous_re continuous_const

lemma halfplane_convex (b : ℝ) : Convex ℝ {w : ℂ | w.re < b} := by
  exact convex_halfSpace_re_lt b

lemma re_error {u v : ℂ} {e : ℝ} (h : ‖u - v‖ < e) : |u.re - v.re| < e := by
  exact lt_of_le_of_lt (Complex.abs_re_le_norm (u-v)) h

lemma im_error {u v : ℂ} {e : ℝ} (h : ‖u - v‖ < e) : |u.im - v.im| < e := by
  exact lt_of_le_of_lt (Complex.abs_im_le_norm (u-v)) h

lemma repelling_step {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hd : DifferentiableOn ℂ Ψ {w | w.re < -R})
    (he : ∀ w : ℂ, w.re < -R - 1 →
      (Tantibar c)^[5] (Ψ w) = Ψ (conj w + 1 / 2)) :
    ∀ w : ℂ, w.re < -R - 1 → F c (Ψ w) = Ψ (w + 1) := by
  have hleft : AnalyticOnNhd ℂ (fun w => F c (Ψ w)) {w : ℂ | w.re < -R - 1} := by
    intro w hw
    exact ((differentiable_F c).analyticAt (Ψ w)).comp
      (hd.analyticOnNhd (halfplane_open (-R)) w (by dsimp at hw ⊢; linarith))
  have hright : AnalyticOnNhd ℂ (fun w => Ψ (w + 1)) {w : ℂ | w.re < -R - 1} := by
    intro w hw
    apply (hd.analyticOnNhd (halfplane_open (-R)) (w + 1) ?_).comp (f := fun w : ℂ => w + 1)
      (analyticAt_id.add analyticAt_const)
    simp only [mem_ofPred_eq, Complex.add_re, Complex.one_re] at *
    linarith
  apply hleft.eqOn_of_preconnected_of_eventuallyEq hright
    (halfplane_convex (-R - 1)).isPreconnected (z₀ := ((-R - 3 : ℝ) : ℂ))
  · simp only [mem_ofPred_eq, Complex.ofReal_re]; linarith
  · have hn : ∀ᶠ w : ℂ in 𝓝 ((-R - 3 : ℝ) : ℂ), w.re < -R - 2 :=
      (halfplane_open (-R - 2)).mem_nhds (by simp; linarith)
    filter_upwards [hn] with w hw
    change (Tantibar c)^[10] (Ψ w) = Ψ (w + 1)
    rw [show (10 : ℕ) = 5 + 5 from rfl, iterate_add_apply, he w (by linarith),
      he (conj w + 1 / 2) (by simp; linarith)]
    congr 1
    simp only [map_add, map_div₀, map_one, map_ofNat, Complex.conj_conj]
    ring

lemma repelling_iterate {c : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (he : ∀ w : ℂ, w.re < -R - 1 → F c (Ψ w) = Ψ (w + 1))
    (w : ℂ) (n : ℕ) (hw : (w + n).re < -R) :
    (F c)^[n] (Ψ w) = Ψ (w + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (w + (n : ℂ)).re < -R - 1 := by
      simp only [Complex.add_re, Complex.natCast_re, Nat.cast_add, Nat.cast_one, Complex.one_re] at hw ⊢
      linarith
    rw [iterate_succ_apply', ih (by linarith), he _ hn]
    congr 1
    push_cast
    ring

lemma repelling_ne_fixed {c z : ℂ} {Ψ : ℂ → ℂ} {R : ℝ}
    (hi : InjOn Ψ {w | w.re < -R})
    (he : ∀ w : ℂ, w.re < -R - 1 → F c (Ψ w) = Ψ (w + 1))
    (hz : F c z = z) {w : ℂ} (hw : w.re < -R - 1) : Ψ w ≠ z := by
  intro hh
  have h := hi (show w ∈ {w | w.re < -R} by dsimp; linarith)
    (show w + 1 ∈ {w | w.re < -R} by simp; linarith)
    (by rw [← he w hw, hh, hz])
  have := congrArg Complex.re h
  simp at this

end Submission.Obl.gate_critical_phase_sweep
