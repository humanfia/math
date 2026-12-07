import Submission.P2M.Sol_1fd1649383654ee591425ce95adb2282
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Data.Set.Card

open Metric Set
set_option maxHeartbeats 1000000 in
theorem Geometry.Equichordal.local_power_chart_fiber_ncard {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    (f : M → N) (c : OpenPartialHomeomorph M ℂ)
    (q : OpenPartialHomeomorph N ℂ) (b : ℂ) (n : ℕ) (hn : 0 < n)
    (r : ℝ) (hr : 0 < r) (hrc : ball (0 : ℂ) r ⊆ c.target)
    (hmap : MapsTo f c.source q.source)
    (hmodel : ∀ x ∈ c.source, q (f x) = b + c x ^ n)
    (y : N) (hy : y ∈ q.source) (hne : q y - b ≠ 0)
    (hsmall : ‖q y - b‖ < r ^ n) :
    ((c.symm '' ball (0 : ℂ) r) ∩ f ⁻¹' {y}).Finite ∧
      ((c.symm '' ball (0 : ℂ) r) ∩ f ⁻¹' {y}).ncard = n := by
  first
    | (revert M N f c q b n hn r hr hrc hmap hmodel y hy hne hsmall; exact @_root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution)
    | (revert M N f c q b n hn r hr hrc hmap hmodel y hy hne hsmall; exact no_implicit_lambda% _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution)
    | (revert M N f c q b n hn r hr hrc hmap hmodel y hy hne hsmall; exact _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution)
    | (apply _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution <;> assumption)
    | exact _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution
    | (intros; apply _root_.P2M_Sol_1fd1649383654ee591425ce95adb2282.solution <;> assumption)
