import Mathlib
import ChallengeDeps
import Submission.Lib.CliffordProfile
import Submission.Lib.CliffordStripTrials
import Submission.Obl.Clifford__stripSelection.Selection
import Submission.Obl.Clifford__stripSelection.Compact
import Submission.Obl.Clifford__stripSelection.Grid
import Submission.Obl.Clifford__stripSelection.StripLimit

/-! # Selection at a fixed scale on the strip

Select one trial per refinement by Brouwer's theorem. A common limit of
the derivatives through order three preserves every closed inequality.
At a positive radius, evaluate the equation along converging grid points.
-/

open Filter
open scoped Topology
open Submission.Lib.CliffordStripTrials
open Submission.Lib.CliffordMax (err_lim)
open Submission.Lib.CliffordAngular.Angular (Function2)

namespace Submission.Obl.Clifford__stripSelection

/-- This step does not need a special form for the scale. -/
theorem low_of_stages {c M l : ℝ}
    (h : ∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ Stage c M l n) : ∃ A : Function2, Low c M l A := by
  choose d hd hstage using h
  choose P hP hm hb he using fun i => select_trial (hstage i)
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hd' : Tendsto d u atTop :=
    (tendsto_atTop_mono hd tendsto_id).mono_left (Ultrafilter.of_le _)
  obtain ⟨A, ha, hj⟩ := bounded_limit (m := 3) u hP hb
  have moving {p : ℕ → ℝ × ℝ} {x : ℝ × ℝ} (hp : Tendsto p u (𝓝 x)) :
      TwoLimit u P A p x := TwoLimit.moving hP ha hj hp
  refine ⟨A, ha, limit_margins (Eventually.of_forall hm) (fun _ => moving tendsto_const_nhds),
    ?_, ?_⟩
  · intro j hj' x _
    have ht := (hj j hj').tendsto_comp
      (ha.continuous_iteratedFDeriv (by exact_mod_cast hj')).continuousAt
      (tendsto_const_nhds (x := x))
    exact le_of_tendsto ht.norm (Eventually.of_forall fun i => hb i j (by omega) x)
  · intro r z hr hr' hz
    obtain ⟨i, hi⟩ := grid_limit hd' hr hr' hz
    have ht := tendsto_op (tendsto_const_nhds (x := l)) hi hr
      (moving (hi.fst_nhds.prodMk_nhds (hi.fst_nhds.mul hi.snd_nhds)))
    have hle := le_of_tendsto_of_tendsto (ht.pow 2) ((err_lim.comp hd').pow 2)
      (Eventually.of_forall fun k => he k (i k))
    simpa only [zero_pow (by decide : 2 ≠ 0), sq_nonpos_iff] using hle

end Submission.Obl.Clifford__stripSelection

theorem Submission.Clifford.stripSelection : ∀ (c M : ℝ), 0 < c → 0 < M → ∀ k : ℕ, 2 ≤ k → (∀ b : ℕ, ∃ n : ℕ, b ≤ n ∧ Submission.Lib.CliffordStripTrials.Stage c M (Submission.Lib.CliffordProfile.scale k) n) → ∃ A : (ℝ × ℝ → ℝ), Submission.Lib.CliffordStripTrials.Low c M (Submission.Lib.CliffordProfile.scale k) A := by
  intro c M _ _ k _ h
  exact Submission.Obl.Clifford__stripSelection.low_of_stages h
