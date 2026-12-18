import Submission.Lib.CliffordSideJets

/-! # Derivatives in the two squared planar radii

Write a point as σ (1,s) + τ (1,−s), where s is either sign.
Moving orthogonally to the chosen radius in each of the two planes
increments σ and τ by the squares of the two respective displacements.
Taking 2a, 2b ordinary derivatives in those directions at zero gives
the (a,b) partial derivative in the squared radii times (2a)!/a! · (2b)!/b!.
-/

open scoped ContDiff
open Submission.Lib.CliffordJacobi (dir)
open Submission.Lib.CliffordSideJets

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordBlockJets

def factor : ℕ → ℝ
  | 0 => 1
  | n+1 => 2 * (2 * (n : ℝ) + 1) * factor n

theorem factor_pos (n : ℕ) : 0 < factor n := by
  induction n with
  | zero => norm_num [factor]
  | succ n ih => rw [factor]; positivity

theorem linear (n : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv (n+1) (fun y => y * g y) =
      fun y => y * iteratedDeriv (n+1) g y + (n+1 : ℝ) * iteratedDeriv n g y := by
  have h (n : ℕ) := ContDiff.differentiable_iteratedDeriv' n (hg.of_le (by simp))
  induction n with
  | zero =>
    ext y
    simpa [add_comm] using! ((hasDerivAt_id' y).fun_mul ((hg.differentiable (by simp)) y).hasDerivAt).deriv
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext y
    rw [(((hasDerivAt_id' y).fun_mul (h (n+1) y).hasDerivAt).fun_add
      ((h n y).hasDerivAt.const_mul ((n : ℝ) + 1))).deriv]
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, Nat.cast_succ]
    ring

theorem one_block {F : Fn} (hF : ContDiff ℝ ∞ F) (p v : Point) (n : ℕ) :
    iteratedDeriv (2*n) (fun y : ℝ => F (p + y^2 • v)) 0 =
      factor n * ((dir v)^[n] F) p := by
  induction n generalizing F with
  | zero => simp [factor]
  | succ n ih =>
    have hG := smooth_dir hF v
    have hg : ContDiff ℝ ∞ (fun y : ℝ => dir v F (p + y^2 • v)) :=
      hG.comp (by fun_prop)
    have he : deriv (fun y : ℝ => F (p + y^2 • v)) =
        fun y : ℝ => 2 * (y * dir v F (p + y^2 • v)) := by
      ext y
      have h := (ray_deriv hF p v (y^2)).comp y (hasDerivAt_pow 2 y)
      change deriv ((fun z : ℝ => F (p + z • v)) ∘ (fun t : ℝ => t^2)) y = _
      rw [h.deriv]
      norm_num
      ring
    rw [show 2*(n+1) = 2*n+1+1 by omega, iteratedDeriv_succ', he,
      iteratedDeriv_const_mul_field,linear _ hg]
    simp only [zero_mul,zero_add,ih hG,Function.iterate_succ_apply,factor]
    push_cast
    ring

def crossJet (s : ℝ) (a b : ℕ) (F : Fn) (p : Point) : ℝ :=
  iteratedDeriv (2*a) (fun y : ℝ =>
    iteratedDeriv (2*b) (fun z : ℝ =>
      F (p + y^2 • diag s + z^2 • diag (-s))) 0) 0

theorem two_blocks {F : Fn} (hF : ContDiff ℝ ∞ F) (p : Point) (s : ℝ) (a b : ℕ) :
    crossJet s a b F p = factor a * factor b * mixed s a b F p := by
  delta crossJet mixed
  simp_rw [one_block hF]
  rw [iteratedDeriv_const_mul_field,one_block (smooth_iter hF _ _)]
  ring

/-- The spatial lift in two planes, with sign s choosing which plane comes first. -/
def lift (s : ℝ) (F : Fn) (u : Point × Point) : ℝ :=
  F ((u.1.1^2 + u.1.2^2) • diag s + (u.2.1^2 + u.2.2^2) • diag (-s))

def half (s : ℝ) (p : Point) := (p.1 + s*p.2) / 2

theorem half_nonneg {p : Point} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : p ∈ Submission.Lib.CliffordStripTrials.domain) : 0 ≤ half s p := by
  have h := abs_le.mp hp.1
  delta half
  rcases hs with rfl|rfl <;> linarith

theorem lift_eq {p : Point} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : p ∈ Submission.Lib.CliffordStripTrials.domain) (F : Fn) (y z : ℝ) :
    lift s F ((Real.sqrt (half s p), y), (Real.sqrt (half (-s) p), z)) =
      F (p + y^2 • diag s + z^2 • diag (-s)) := by
  delta lift
  rw [Real.sq_sqrt (half_nonneg hs hp), Real.sq_sqrt (half_nonneg (opp hs) hp)]
  congr 1
  rcases hs with rfl|rfl <;> ext <;>
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,half,diag] <;> ring

theorem lift_jet {p : Point} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hp : p ∈ Submission.Lib.CliffordStripTrials.domain) (F : Fn) (a b : ℕ) :
    iteratedDeriv (2*a) (fun y : ℝ => iteratedDeriv (2*b) (fun z : ℝ =>
      lift s F ((Real.sqrt (half s p), y), (Real.sqrt (half (-s) p), z))) 0) 0 =
      crossJet s a b F p := by
  simp_rw [lift_eq hs hp]
  rfl

theorem attain {F : Fn} (hF : ContDiff ℝ ∞ F) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (n : ℕ) (p : Point) :
    ∃ a b, a + b = n ∧ |crossJet s a b F p| =
      factor a * factor b * ‖iteratedFDeriv ℝ n F p‖ := by
  obtain ⟨a,b,e,h⟩ := Submission.Lib.CliffordSideJets.attain hF hs n p
  exact ⟨a,b,e,by rw [two_blocks hF,abs_mul,abs_of_pos (mul_pos (factor_pos a) (factor_pos b)),h]⟩

end Submission.Lib.CliffordBlockJets
