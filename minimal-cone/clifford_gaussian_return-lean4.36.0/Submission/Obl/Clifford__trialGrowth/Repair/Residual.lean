import Submission.Lib.CliffordLaurent
import Submission.Obl.Clifford__trialGrowth.Repair.Regular
import Submission.Obl.Clifford__trialGrowth.Repair.Trial
import Submission.Obl.Clifford__trialGrowth.Algebra

/-! ## Compatibility of the polynomial residual at the tip -/
open Submission.Lib.CliffordAngular.Angular Submission.Lib.CliffordTriangle.Cylinder
open scoped ContDiff
open Submission.Lib.CliffordLaurent.Candidate (polynomial)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__trialGrowth.Repair

def lifted (s x : ℝ) (J : Jet) : Jet :=
  ⟨J.y, J.a+2*s*x*J.b, s^2*J.b,
   J.c+2*x*J.b+2*s*x*J.d+4*s^2*x^2*J.e,
   4*s*J.b+s^2*J.d+4*s^3*x*J.e, s^4*J.e⟩

theorem jet_pull {u : Pt → ℝ} (hu : ContDiff ℝ ∞ u) (s x : ℝ) :
    jet (pull u) (s,x) = lifted s x (jet u (s,s^2*x)) := by
  have hp : ContDiffAt ℝ ∞ (fun p : Pt => p.1*p.1) (s,x) := contDiffAt_fst.mul contDiffAt_fst
  have hw := hp.mul (contDiffAt_snd (𝕜 := ℝ))
  unfold pull
  simp only [pow_two]
  rw [jet_comp hu.contDiffAt contDiffAt_fst hw,jet_prod hp contDiffAt_snd,
    jet_prod contDiffAt_fst contDiffAt_fst,jet_fst,jet_snd]
  simp only [composite,lin,quad,Submission.Lib.CliffordTriangle.Cylinder.prod,
    lifted,Jet.mk.injEq]
  refine ⟨trivial,?_,?_,?_,?_,?_⟩ <;> ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem clear (s x w q k i B : ℝ) (J : Jet) :
    s * Chart.parts s x w q k i B (lifted s x J) =
      numerator 1 s (s^2*x) J.y J.a J.b J.c J.d J.e w q k i B := by
  simp only [Chart.parts,lifted,numerator,zsmul_eq_mul,Int.cast_ofNat]
  ring

theorem polynomial_parts (s x : ℝ) (J : Jet) :
    polynomial s x J =
      Chart.parts s x (1-s) (Chart.q (3/2) s) (Chart.K (3/2) s) (Chart.I (3/2) s)
        (4*(1-s)-(5/32)*Chart.q (3/2) s*Chart.q (3/2) s*s) J :=
  Chart.parts_eq (5/32) (3/2) s x J

theorem clear_polynomial (s x : ℝ) (J : Jet) :
    s * polynomial s x (lifted s x J) = expression s (s^2*x) J := by
  rw [polynomial_parts,clear]
  simp only [expression,regular,Chart.q,Chart.K,Chart.I,zsmul_eq_mul,Int.cast_ofNat,mul_one]

theorem zero_polynomial (x : ℝ) (J : Jet) :
    polynomial 0 x (lifted 0 x J) = 0 := by
  rw [polynomial_parts]
  simp [Chart.parts,Chart.K,Chart.q,lifted]
  ring

theorem residual {n : ℕ} {u : Pt → ℝ} (h : Deg n u) :
    ∃ r, Deg (9*n+20) r ∧ ∀ s x,
      polynomial s x (jet (pull u) (s,x)) = s * r (s,s^2*x) := by
  obtain ⟨r,hr,he⟩ := factorization h
  refine ⟨r,hr,fun s x => ?_⟩
  rw [jet_pull h.smooth]
  by_cases hs : s = 0
  · rw [hs,zero_polynomial,zero_mul]
  apply mul_left_cancel₀ hs
  rw [clear_polynomial,← mul_assoc,← pow_two]
  exact he (s,s^2*x)

open Polynomial

theorem residual_line {n : ℕ} {u : Pt → ℝ} (h : Deg n u) :
    ∃ r : Pt → ℝ, (∀ s z, z * polynomial s (z^2) (jet (pull u) (s,z^2)) =
      r (s,s*z)) ∧ ∀ a b : Pt, ∃ p : ℝ[X], p.natDegree ≤ 9*n+21 ∧
        ∀ t, p.eval t = r (a.1+t*b.1,a.2+t*b.2) := by
  obtain ⟨r,hr,he⟩ := residual h
  refine ⟨fun p => p.2 * r (p.1,p.2^2),fun s z => ?_,fun a b => ?_⟩
  · simp only [he,mul_pow]
    ring
  obtain ⟨p,hp,ep⟩ := hr.segment a b
  have hd : (C a.2 + X * C b.2).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  refine ⟨(C a.2+X*C b.2)*p,natDegree_mul_le.trans (by omega),fun t => ?_⟩
  simp only [eval_mul,eval_add,eval_C,eval_X,ep]

end Submission.Obl.Clifford__trialGrowth.Repair
