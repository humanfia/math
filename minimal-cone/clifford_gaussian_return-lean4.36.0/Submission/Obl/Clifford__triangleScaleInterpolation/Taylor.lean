import Submission.Lib.CliffordStripTrials
import Submission.Obl.Clifford__roundDescent.Borel
import Submission.Obl.Clifford__roundDescent.Integral

/-! Realize the coefficients at zero. The normalized remainders are themselves
smooth functions of all the variables, by the integral form of Taylor's theorem. -/

noncomputable section
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordStripTrials
open Submission.Obl.Clifford__roundDescent

namespace Submission.Obl.Clifford__triangleScaleInterpolation

abbrev Plane := ℝ × ℝ
abbrev Triple := ℝ × ℝ × ℝ
abbrev Field := Plane → ℝ

def polynomial (a : ℕ → Field) (m : ℕ) (t : ℝ) : Field :=
  ∑ i ∈ Finset.range m, t ^ i • a i

def Jets (f : ℝ × Plane → ℝ) (a : ℕ → Field) : Prop :=
  ∀ (i : ℕ) (z : Plane), iteratedDeriv i (fun t => f (t,z)) 0 = (i.factorial : ℝ) * a i z

theorem realize {a : ℕ → Field} (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ∃ f : ℝ × Plane → ℝ, ContDiff ℝ ∞ f ∧ Jets f a := by
  let c (i : ℕ) := (i.factorial : ℝ) • a i
  have hc (i) : ContDiff ℝ ∞ (c i) := (ha i).const_smul (i.factorial : ℝ)
  exact ⟨Borel.extension c hc, Borel.extension_contDiff c hc, Borel.extension_time_jets c hc⟩

variable {a : ℕ → Field} {f : ℝ × Plane → ℝ}

theorem smooth_time_derivative (hf : ContDiff ℝ ∞ f) (m : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Plane => iteratedDeriv m (fun t => f (t,p.2)) p.1) := by
  simp only [Borel.time_iteratedDeriv hf, Prod.mk.eta]
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => ℝ × Plane) ℝ
    (fun _ => (1,0))
  exact L.contDiff.comp (hf.iteratedFDeriv_right (by simp))

theorem taylor_polynomial (hf : ContDiff ℝ ∞ f) (hj : Jets f a)
    (n : ℕ) (t : ℝ) (ht : 0 < t) (z : Plane) :
    taylorWithinEval (fun s => f (s,z)) n (uIcc 0 t) 0 t = polynomial a (n+1) t z := by
  have h : ContDiff ℝ ∞ (fun s => f (s,z)) := hf.comp (contDiff_id.prodMk contDiff_const)
  rw [taylor_within_apply, polynomial, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne)
    (h.of_le (by simp)).contDiffAt left_mem_uIcc, hj, sub_zero, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hp : (i.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem smooth_remainder (hf : ContDiff ℝ ∞ f) (hj : Jets f a) (n : ℕ) :
    ∃ R : ℝ × Plane → ℝ, ContDiff ℝ ∞ R ∧ ∀ t : ℝ, 0 < t → ∀ z : Plane,
      f (t,z) - polynomial a (n+1) t z = t ^ (n+1) * R (t,z) := by
  let d (p : ℝ × Plane) := iteratedDeriv (n+1) (fun t => f (t,p.2)) p.1
  let G (p : (ℝ × Plane) × ℝ) :=
    (1 - p.2)^n / (n.factorial : ℝ) * d (p.2*p.1.1,p.1.2)
  have hd : ContDiff ℝ ∞ d := smooth_time_derivative hf _
  have hG : ContDiff ℝ ∞ G :=
    (((contDiff_const.sub contDiff_snd).pow n).div_const _).mul
      (hd.comp ((contDiff_snd.mul contDiff_fst.fst).prodMk contDiff_fst.snd))
  refine ⟨avgInt G, avgInt_smooth hG, fun t ht z => ?_⟩
  have h : ContDiff ℝ ∞ (fun s => f (s,z)) := hf.comp (contDiff_id.prodMk contDiff_const)
  rw [← taylor_polynomial hf hj n t ht z, taylor_integral_remainder
    (h.of_le (by simp)).contDiffOn]
  let F (s : ℝ) := (t-s)^n / (n.factorial : ℝ) * d (s,z)
  calc
    _ = ∫ s in (0:ℝ)..t, F s := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only [F,d]
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht.ne)
        (h.of_le (by simp)).contDiffAt hs, smul_eq_mul]
    _ = t • ∫ u in (0:ℝ)..1, F (u*t) := by
      rw [intervalIntegral.smul_integral_comp_mul_right, zero_mul, one_mul]
    _ = t^(n+1) * avgInt G (t,z) := by
      rw [smul_eq_mul, pow_succ', mul_assoc, avgInt, ← intervalIntegral.integral_const_mul (t^n)]
      congr 1
      apply intervalIntegral.integral_congr
      intro u _
      dsimp only [F,G]
      rw [show t-u*t = t*(1-u) by ring, mul_pow]
      ring

end Submission.Obl.Clifford__triangleScaleInterpolation
