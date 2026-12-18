import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordStripDrive
import Submission.Obl.Clifford__stripDriveClosed.Recover
import Submission.Obl.Clifford__stripDriveClosed.Limit
import Submission.Obl.Clifford__stripCompactness.Assembly
import Submission.Obl.Clifford__triangleScaleExpansion.Bounds
set_option linter.unusedVariables false

/-!
# `Submission.Clifford.stripDriveClosed`

The reachable parameters are closed. Along a sequence of reachable parameters
the amplitudes are bounded through order three on the triangle. Their even
extensions converge, along an ultrafilter, with two derivatives. The limit
keeps the margins and solves the driven equation, so it agrees on the triangle
with a smooth even amplitude (`smooth_even`). The bound on the third
derivatives passes to the limit as a Lipschitz bound on the second ones.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordStripTrials (domain Margins)
open Submission.Lib.CliffordStripDrive
open Submission.Obl.Clifford__stripSelection
open Submission.Obl.Clifford__stripCompactness
open Submission.Obl.Clifford__triangleScaleExpansion (triangle_convex)

namespace Submission.Obl.Clifford__stripDriveClosed

theorem allowance_nonneg (j : ℕ) : 0 ≤ allowance j := by
  unfold allowance
  positivity

/-- A bound on third derivatives on the triangle survives convergence of the
second derivatives there. -/
theorem third_bound {L : Filter ℕ} [L.NeBot] {Q : ℕ → Function2} {B a : Function2}
    {c : ℕ → ℝ} {c0 : ℝ} (hQ : ∀ n, ContDiff ℝ ∞ (Q n)) (hB : ContDiff ℝ ∞ B)
    (ha : ContDiff ℝ ∞ a) (hc : Tendsto c L (𝓝 c0))
    (hconv : ∀ p ∈ domain, Tendsto (fun n => iteratedFDeriv ℝ 2 (Q n) p) L
      (𝓝 (iteratedFDeriv ℝ 2 B p)))
    (hb : ∀ n, ∀ p ∈ domain, ‖iteratedFDeriv ℝ 3 (Q n) p - iteratedFDeriv ℝ 3 a p‖ ≤ c n) :
    ∀ p ∈ domain, ‖iteratedFDeriv ℝ 3 B p - iteratedFDeriv ℝ 3 a p‖ ≤ c0 := by
  have sub (g : Function2) (hg : ContDiff ℝ ∞ g) (j : ℕ) (x : ℝ × ℝ) :
      iteratedFDeriv ℝ j (g - a) x = iteratedFDeriv ℝ j g x - iteratedFDeriv ℝ j a x :=
    iteratedFDeriv_sub_apply (hg.of_le (by exact_mod_cast le_top)).contDiffAt
      (ha.of_le (by exact_mod_cast le_top)).contDiffAt
  have diff (g : Function2) (hg : ContDiff ℝ ∞ g) :
      Differentiable ℝ (iteratedFDeriv ℝ 2 (g - a)) :=
    (hg.sub ha).differentiable_iteratedFDeriv
      (lt_of_lt_of_le (by norm_num : ((2:ℕ) : WithTop ℕ∞) < 3) (by simp))
  have mem : ((1:ℝ),(0:ℝ)) ∈ domain := by
    change |(0:ℝ)| ≤ 1 ∧ (1:ℝ) ≤ 1
    simp
  have hc0 : 0 ≤ c0 := ge_of_tendsto' hc fun n => (norm_nonneg _).trans (hb n _ mem)
  have lipn : ∀ n, ∀ x ∈ domain, ∀ y ∈ domain,
      ‖iteratedFDeriv ℝ 2 (Q n - a) y - iteratedFDeriv ℝ 2 (Q n - a) x‖ ≤ c n * ‖y - x‖ := by
    intro n x hx y hy
    refine triangle_convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => diff (Q n) (hQ n) z) (fun z hz => ?_) hx hy
    rw [norm_fderiv_iteratedFDeriv, sub _ (hQ n)]
    exact hb n z hz
  have lip : ∀ x ∈ domain, ∀ y ∈ domain,
      ‖iteratedFDeriv ℝ 2 (B - a) y - iteratedFDeriv ℝ 2 (B - a) x‖ ≤ c0 * ‖y - x‖ := by
    intro x hx y hy
    have h1 : Tendsto (fun n => ‖iteratedFDeriv ℝ 2 (Q n - a) y -
        iteratedFDeriv ℝ 2 (Q n - a) x‖) L
        (𝓝 ‖iteratedFDeriv ℝ 2 (B - a) y - iteratedFDeriv ℝ 2 (B - a) x‖) := by
      simp only [sub _ (hQ _), sub _ hB]
      exact (((hconv y hy).sub_const _).sub ((hconv x hx).sub_const _)).norm
    exact le_of_tendsto_of_tendsto' h1 (hc.mul_const _) (fun n => lipn n x hx y hy)
  have core_bd : ∀ x ∈ core, ‖iteratedFDeriv ℝ 3 (B - a) x‖ ≤ c0 := by
    intro x hx
    rw [← norm_fderiv_iteratedFDeriv]
    refine (diff B hB x).hasFDerivAt.le_of_lip' hc0 ?_
    filter_upwards [core_open.mem_nhds hx] with y hy
    exact lip x (core_subset hx) y (core_subset hy)
  intro p hp
  rw [← sub B hB]
  exact le_on_closure (f := fun x => ‖iteratedFDeriv ℝ 3 (B - a) x‖) (g := fun _ => c0) core_bd
    ((hB.sub ha).continuous_iteratedFDeriv (by simp)).norm.continuousOn
    continuousOn_const (domain_subset_closure hp)

/-- Limits of reachable parameters are reachable. -/
theorem reachable_seq {k : ℕ} (hk : 2 ≤ k) {a f : Function2} (R : Reference k a f)
    {τ : ℕ → ℝ} {t : ℝ} (hτ : ∀ n, τ n ∈ reachable k a f) (ht : Tendsto τ atTop (𝓝 t)) :
    t ∈ reachable k a f := by
  have hI : t ∈ Icc (0:ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun n => (hτ n).1)
  choose A hA hN hS using fun n => (hτ n).2
  have hN1 : ∀ n, Near a (A n) 1 := fun n j hj p hp =>
    (hN n j hj p hp).trans
      (mul_le_mul_of_nonneg_right (by linarith [(hτ n).1.1]) (allowance_nonneg j))
  have hM : ∀ n, Margins (1/100) (A n) := fun n => (R.room (A n) (hA n) (hN1 n)).1
  have hB : ∀ n, Bound (A n) (10^9) := fun n => (R.room (A n) (hA n) (hN1 n)).2
  let P : ℕ → Function2 := fun n => Ext (A n)
  have hP : ∀ n, ContDiff ℝ ∞ (P n) := fun n => Ext_smooth (hA n).1
  have hPe : ∀ n, EqOn (P n) (A n) domain := fun n p hp => Ext_eq (hA n).2 hp
  obtain ⟨C, hC, hE⟩ := Ext_bound 3
  have hb : ∀ i, ∀ j : ℕ, j ≤ 2 + 1 → ∀ x, ‖iteratedFDeriv ℝ j (P i) x‖ ≤ C * 10^9 :=
    fun i j hj x => hE (A i) (hA i).1 (10^9) (hB i) j hj x
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht' : Tendsto τ u (𝓝 t) := ht.mono_left hu
  obtain ⟨Ai, hAi0, hconv⟩ := bounded_limit (m := 2) u
    (fun i => (hP i).of_le (by simp)) hb
  have hAi : ContDiff ℝ 2 Ai := by exact_mod_cast hAi0
  have two : ∀ y, TwoLimit (u : Filter ℕ) P Ai (fun _ => y) y := fun y =>
    ⟨Eventually.of_forall fun i => ((hP i).of_le two_le_infty).contDiffAt, hAi.contDiffAt,
      fun j hj => tlu_tendsto_at (hconv j hj) y⟩
  have hMP : ∀ n, Margins (1/100) (P n) := fun n =>
    margins_congr (hA n).1 (hP n) (Ext_even _) (hPe n) (hM n)
  have hMi : Margins (1/100) Ai := limit_margins (Eventually.of_forall hMP) two
  have hSi : Solves k f t Ai := by
    intro p hp
    have h0 : 0 ≤ p.1 := (abs_nonneg _).trans hp.1
    have h1 := tendsto_defect k R.smooth.continuous h0 ht' (two p)
    have e : ∀ n, defect k f (τ n) (P n) p = 0 := fun n => by
      rw [defect_congr (two_of_eqOn ((hP n).of_le two_le_infty)
        ((hA n).1.of_le two_le_infty) (hPe n) hp) k f (τ n)]
      exact hS n p hp
    simp only [e] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  obtain ⟨B, hBs, hBe, hBA⟩ := smooth_even hk hAi hMi.even R.smooth R.odd hSi
    (by norm_num : (0:ℝ) < 1/100) hMi.slope hMi.upper
  have key : ∀ n, ∀ j ≤ 3, ∀ p ∈ domain,
      ‖iteratedFDeriv ℝ j (P n) p - iteratedFDeriv ℝ j a p‖ ≤ (1 - τ n) * allowance j := by
    intro n j hj p hp
    rw [eqOn_iteratedFDeriv (hP n) (hA n).1 (hPe n) j hp]
    exact hN n j hj p hp
  have hlim (j : ℕ) : Tendsto (fun n => (1 - τ n) * allowance j) u
      (𝓝 ((1 - t) * allowance j)) := (ht'.const_sub 1).mul_const _
  have hconvB : ∀ j ≤ 2, ∀ p ∈ domain, Tendsto (fun n => iteratedFDeriv ℝ j (P n) p) u
      (𝓝 (iteratedFDeriv ℝ j B p)) := by
    intro j hj p hp
    rw [iter_eqOn (hBs.of_le two_le_infty) hAi hBA hj hp]
    exact tlu_tendsto_at (hconv j hj) p
  refine ⟨hI, B, ⟨hBs, hBe⟩, ?_, ?_⟩
  · intro j hj p hp
    by_cases h2 : j ≤ 2
    · exact le_of_tendsto_of_tendsto' ((hconvB j h2 p hp).sub_const _).norm (hlim j)
        (fun n => key n j hj p hp)
    · have j3 : j = 3 := by omega
      subst j3
      exact third_bound (L := (u : Filter ℕ)) hP hBs R.amplitude.1 (hlim 3)
        (hconvB 2 le_rfl) (fun n p hp => key n 3 le_rfl p hp) p hp
  · intro p hp
    rw [defect_congr (two_of_eqOn (hBs.of_le two_le_infty) hAi hBA hp)]
    exact hSi p hp

end Submission.Obl.Clifford__stripDriveClosed

theorem Submission.Clifford.stripDriveClosed : ∀ k : ℕ, 2 ≤ k → ∀ (a f : ℝ × ℝ → ℝ), Submission.Lib.CliffordStripDrive.Reference k a f → IsClosed (Submission.Lib.CliffordStripDrive.reachable k a f) := by
  intro k hk a f R
  exact IsSeqClosed.isClosed fun τ t hτ ht =>
    Submission.Obl.Clifford__stripDriveClosed.reachable_seq hk R hτ ht
