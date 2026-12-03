import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Accessors
import Submission.Obl.k4_scalar_initial_true_horizon
import Submission.Obl.k4_scalar_chart_normalization

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open Filter
open scoped Topology

theorem initial : Initial :=
  Submission.k4_scalar_initial_true_horizon

theorem calculus : Calculus :=
  Submission.k4_scalar_chart_normalization initial

theorem cost_bddBelow (p : RawData) : BddBelow {h | Cost p h} :=
  ⟨0, fun _ hh => hh.1⟩

theorem cost_nonempty {p : RawData} (hp : Exact p) : {h | Cost p h}.Nonempty :=
  ⟨p.L, initial p hp⟩

theorem horizon_nonneg {p : RawData} (hp : Exact p) : 0 ≤ Horizon p :=
  le_csInf (cost_nonempty hp) (fun _ hh => hh.1)

theorem horizon_le_cost {p : RawData} {h : ℝ} (hh : Cost p h) : Horizon p ≤ h :=
  csInf_le (cost_bddBelow p) hh

theorem horizon_le_length {p : RawData} (hp : Exact p) : Horizon p ≤ p.L :=
  horizon_le_cost (initial p hp)

theorem exists_cost_lt {p : RawData} (hp : Exact p) {h : ℝ}
    (hh : Horizon p < h) : ∃ h', Cost p h' ∧ h' < h := by
  exact exists_lt_of_csInf_lt (cost_nonempty hp) hh

theorem exists_cost_near {p : RawData} (hp : Exact p) {ε : ℝ} (hε : 0 < ε) :
    ∃ h, Cost p h ∧ h < Horizon p + ε :=
  exists_cost_lt hp (by linarith)

theorem Exact.length_pos {p : RawData} (hp : Exact p) : 0 < p.L :=
  hp.1.2.2.2.2.2.1

theorem Exact.resolution_ge_two {p : RawData} (hp : Exact p) (k : ℕ) : 2 ≤ p.N k :=
  hp.1.1 k

theorem Exact.resolution_gt_one {p : RawData} (hp : Exact p) (k : ℕ) : 1 < p.N k := by
  linarith [hp.resolution_ge_two k]

theorem Exact.resolution_ge_one {p : RawData} (hp : Exact p) (k : ℕ) : 1 ≤ p.N k :=
  (hp.resolution_gt_one k).le

theorem Exact.cap_nonneg {p : RawData} (hp : Exact p) : 0 ≤ p.d :=
  hp.1.2.2.2.2.2.2.1

theorem Exact.cap_lt_one {p : RawData} (hp : Exact p) : p.d < 1 :=
  hp.1.2.2.2.2.2.2.2.1

theorem Exact.profile_increment {p : RawData} (hp : Exact p)
    {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hsL : s ≤ p.L) :
    0 ≤ p.profile s - p.profile r ∧ p.profile s - p.profile r ≤ s - r :=
  hp.2.2.2.2.1 r s hr hrs hsL

theorem Exact.terminal_cap {p : RawData} (hp : Exact p) {s : ℝ}
    (hs : 0 ≤ s) (hsL : s ≤ p.L) :
    p.profile p.L - p.profile s ≤ p.d * (p.L - s) :=
  hp.2.2.2.2.2.2.1 s hs hsL

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
