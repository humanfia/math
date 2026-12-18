import Submission.Obl.Clifford__trialGrowth.Derivatives

/-! # Verification data for the reference on the full square -/
open Set
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Candidate
open Compute Tensor Series Pack

open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordAngular.Spectral (cheb)
open scoped ContDiff Grid

noncomputable abbrev polynomial := Submission.Lib.CliffordLaurent.Candidate.polynomial

theorem pair_bound {grid : Grid} {a : Point grid} (o c d s x U r t rr xx rx : Compute.Pair a)
    {m : ℕ} (hn : (scaled o.code c.code d.code s.code x.code U.code r.code t.code rr.code xx.code rx.code).test 1 m) :
    |scaled o.real c.real d.real s.real x.real U.real r.real t.real rr.real xx.real rx.real| * m ≤ (1:ℝ) := by
  let b := scaled o c d s x U r t rr xx rx
  have he : b.code = scaled o.code c.code d.code s.code x.code U.code r.code t.code rr.code xx.code rx.code := rfl
  have hh : b.code.test 1 m := by rw [he]; exact hn
  have hz := b.bound hh
  rw [Nat.cast_one] at hz
  exact hz

theorem rep_code {grid : Grid} {a : Point grid} {k : ℕ} {L : Rows} (hf : fits grid k L)
    (i j : ℕ) (hc : inspect grid k L i j) : (give a hf i j hc).code = load grid L i j := rfl

theorem rep_real {grid : Grid} {a : Point grid} {k : ℕ} {L : Rows} (hf : fits grid k L)
    (i j : ℕ) (hc : inspect grid k L i j) :
    (give a hf i j hc).real = Compute.read grid L i j a.s a.t := rfl

end Submission.Obl.Clifford__trialGrowth.Candidate
