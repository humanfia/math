import Submission.Obl.Clifford__gaussianFirstBarrier.Jets
import Submission.Obl.Clifford__gaussianFirstBarrier.Basics

/-! ## Component bounds in the physical grid -/
open scoped ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2)
open Submission.Lib.CliffordJacobi (dir)
open Submission.Lib.CliffordTriangle.Cylinder (D_split)
open Submission.Lib.CliffordSignedSystem (component)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordThinTrial (Sharp)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
open scoped N

structure First (p : Grid) (n : N) : Prop where
  u : n.Has p.u
  v : n.Has p.v
  b : n.Has p.b
  c : n.Has p.c

structure Second (p : Grid) (n : N) : Prop where
  i : n.Has p.i
  j : n.Has p.j
  h : n.Has p.h

namespace Base
variable {a : Function2} {p : ℝ × ℝ} {n : N}

theorem dx_bound (ha : ContDiff ℝ ∞ a) (p : ℝ × ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (dx a) p‖ ≤ ‖iteratedFDeriv ℝ (k+1) a p‖ := by
  have he : dx a = dir (1,1) a := by
    funext x
    simpa [dx] using! (D_split a (1,1) x).symm
  rw [he]
  exact component ha (by simp [Prod.norm_def]) k p

theorem dy_bound (ha : ContDiff ℝ ∞ a) (p : ℝ × ℝ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (dy a) p‖ ≤ ‖iteratedFDeriv ℝ (k+1) a p‖ := by
  have he : dy a = dir (1,-1) a := by
    funext x
    simpa [dy,sub_eq_add_neg] using! (D_split a (1,-1) x).symm
  rw [he]
  exact component ha (by simp [Prod.norm_def]) k p

theorem first (h : ‖fderiv ℝ a p‖ ≤ n.real) : First (read a p) n := by
  rw [norm_eq,max_le_iff] at h
  refine ⟨h.1,h.2,?_,?_⟩
  · change |(dx a p + dy a p)/2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (abs_add_le ..).trans (by linarith [h.1,h.2])
  · change |(dx a p - dy a p)/2| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact (abs_sub ..).trans (by linarith [h.1,h.2])

theorem next (ha : ContDiff ℝ ∞ a) (h : ‖iteratedFDeriv ℝ 2 a p‖ ≤ n.real) :
    First (read (dx a) p) n := by
  apply first
  rw [← norm_iteratedFDeriv_one]
  exact (dx_bound ha p 1).trans h

theorem second (ha : ContDiff ℝ ∞ a) (h : ‖iteratedFDeriv ℝ 2 a p‖ ≤ n.real) :
    Second (read a p) n := by
  have hx := next ha h
  have hy := (dy_bound ha p 1).trans h
  rw [norm_iteratedFDeriv_one,norm_eq,max_le_iff] at hy
  rw [show dy (dy a) p = (read a p).h from (read_dy ha p).2] at hy
  exact ⟨(read_dx ha p).2.1 ▸ hx.u,(read_dx ha p).2.2 ▸ hx.v,hy.2⟩

theorem last (ha : Sharp a) (hp : p ∈ domain) :
    Second (read (dx a) p) 1000000000 := by
  apply second (smooth_dx ha.amplitude.1)
  exact (dx_bound ha.amplitude.1 p 2).trans ((third ha hp).trans
    (by rw [N.num 1000000000]; norm_num))

theorem scaled_derivatives (ha : Sharp a) (hp : p ∈ domain) (g : ℝ)
    (hg : ‖fderiv ℝ a p‖ ≤ g) :
    |p.2*(read (dx a) p).u| ≤ 1000+2*g ∧ |p.2*(read (dx a) p).v| ≤ 1000+2*g := by
  have hh := dx_bound ha.amplitude.1 p 1
  rw [norm_iteratedFDeriv_one,norm_eq,max_le_iff] at hh
  have hw := weighted ha hp
  have hw' : |p.2| * ‖iteratedFDeriv ℝ 2 a p‖ ≤ 1000+2*g := hw.trans (by linarith)
  rw [abs_mul,abs_mul]
  exact ⟨(mul_le_mul_of_nonneg_left hh.1 (abs_nonneg _)).trans hw',
    (mul_le_mul_of_nonneg_left hh.2 (abs_nonneg _)).trans hw'⟩

end Base
end Submission.Obl.Clifford__gaussianFirstBarrier.Cartesian
