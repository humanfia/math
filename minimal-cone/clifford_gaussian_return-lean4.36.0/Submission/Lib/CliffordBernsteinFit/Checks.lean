import Submission.Lib.CliffordBernsteinFit.Block0
import Submission.Lib.CliffordBernsteinFit.Block1
import Submission.Lib.CliffordBernsteinFit.Block2
import Submission.Lib.CliffordBernsteinFit.Block3

open Submission.Lib.CliffordJetWindow (accumulate)

set_option autoImplicit false
namespace Submission.Lib.CliffordBernsteinFit

theorem and_entries {f : ℕ → Bool} {n : ℕ} (h : accumulate Bool.and true f n = true)
    {j : ℕ} (hj : j < n) : f j := by
  induction n with
  | zero => omega
  | succ k ih =>
    change (accumulate Bool.and true f k && f k) = true at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl|h'
    · exact b
    exact ih a h'

theorem check_chunk {t n : ℕ} (h : chunk t n) {i : ℕ} (hi : t ≤ i) (hi' : i < t+n) :
    check i := by
  have hh := and_entries (f := fun j => check (t+j)) (n := n) h
    (j := i-t) (by omega)
  rwa [Nat.add_sub_of_le hi] at hh

theorem checked (i : ℕ) (hi : i ≤ N) : check i := by
  unfold N at hi
  by_cases h0 : i < 10
  · exact check_chunk block0 (by omega) (by omega)
  by_cases h1 : i < 20
  · exact check_chunk block1 (by omega) (by omega)
  by_cases h2 : i < 30
  · exact check_chunk block2 (by omega) (by omega)
  by_cases h3 : i < 40
  · exact check_chunk block3 (by omega) (by omega)
  by_cases h4 : i < 50
  · exact check_chunk block4 (by omega) (by omega)
  by_cases h5 : i < 60
  · exact check_chunk block5 (by omega) (by omega)
  by_cases h6 : i < 70
  · exact check_chunk block6 (by omega) (by omega)
  by_cases h7 : i < 80
  · exact check_chunk block7 (by omega) (by omega)
  by_cases h8 : i < 90
  · exact check_chunk block8 (by omega) (by omega)
  by_cases h9 : i < 100
  · exact check_chunk block9 (by omega) (by omega)
  by_cases h10 : i < 110
  · exact check_chunk block10 (by omega) (by omega)
  by_cases h11 : i < 120
  · exact check_chunk block11 (by omega) (by omega)
  by_cases h12 : i < 130
  · exact check_chunk block12 (by omega) (by omega)
  by_cases h13 : i < 140
  · exact check_chunk block13 (by omega) (by omega)
  by_cases h14 : i < 150
  · exact check_chunk block14 (by omega) (by omega)
  exact check_chunk block15 (by omega) (by omega)

end Submission.Lib.CliffordBernsteinFit
