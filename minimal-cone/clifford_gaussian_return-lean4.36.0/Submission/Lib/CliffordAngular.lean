import Submission.Lib.CliffordAngular.Series

/-! # Finite two-variable criteria for collocation by signed graphs

Adapted from: here:root
The angular formula and Chebyshev bounds are from the work on root
by x0001 through 7d54196. The criteria use CliffordStencil to allow
first-order tolerances at finite lists of orbit points.
-/

open Filter Set CliffordGaussianReturn
open Submission.Lib.CliffordProfile Submission.Lib.CliffordCollocation
open Submission.Lib.CliffordPolynomial
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordAngular.Spectral
open Angular

/-- Separate finite tests at each resolution. Neither the shape nor
the size of the frequency set is prescribed. -/
def Feasible (N : ℕ) (δ M : ℝ) (A : Budget) : Prop :=
  ∀ᶠ n in atTop, ∀ S : Finset (ℝ × ℝ), ↑S ⊆ region →
    ∃ T : Table A N n, ∀ k, N ≤ k → k ≤ n →
      witness δ (T.func k) ∧ ∀ z ∈ S, check δ M (error n) (scale k) (T.func k) z

theorem boxes_of_tables {M δ : ℝ} {N : ℕ} {A : Budget}
    (hδ : 0 < δ) (hM : 1 ≤ M) (h : Feasible N δ M A) :
    ∃ (N : ℕ) (δ C : ℝ) (b : Estimates), 2 ≤ N ∧ 0 < δ ∧ 0 ≤ C ∧
      ∀ n ≥ N, HasBox δ C b N n := by
  obtain ⟨b,hb⟩ := controls A
  apply boxes_of_tests (b := b) (N := N) hδ hM
  filter_upwards [h,eventually_ge_atTop N] with n hn hN
  intro S hs
  obtain ⟨T,ht⟩ := hn S hs
  exact ⟨T.func,hb N n hN T,fun k hk hk' => ⟨series_smooth _ _, ht k hk hk'⟩⟩

end Submission.Lib.CliffordAngular.Spectral
