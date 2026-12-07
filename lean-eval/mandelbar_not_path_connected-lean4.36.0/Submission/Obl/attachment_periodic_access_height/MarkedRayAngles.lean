import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.CertifiedAngles

-- v4.36 port: noncomputable section
noncomputable section


/-! Certified unit directions for the marked period-ten portrait. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

def traceNumerator : Fin 10 → ℕ := ![371, 281, 461, 101, 821, 404, 215, 593, 860, 326]

noncomputable def traceAngle (j : Fin 10) : ℝ := traceNumerator j / 1023

def traceNext (j : Fin 10) : Fin 10 := ⟨(j.val + 1) % 10, Nat.mod_lt _ (by norm_num)⟩

def traceUnit : Fin 10 → RationalRayDisk := ![
  ⟨-650207 / 1000000, 759757 / 1000000, 0⟩,
  ⟨-154463 / 1000000, 987999 / 1000000, 0⟩,
  ⟨-952283 / 1000000, 305218 / 1000000, 0⟩,
  ⟨813684 / 1000000, 581307 / 1000000, 0⟩,
  ⟨324164 / 1000000, -946001 / 1000000, 0⟩,
  ⟨-789835 / 1000000, 613319 / 1000000, 0⟩,
  ⟨247678 / 1000000, 968842 / 1000000, 0⟩,
  ⟨-877311 / 1000000, -479923 / 1000000, 0⟩,
  ⟨539348 / 1000000, -842083 / 1000000, 0⟩,
  ⟨-418206 / 1000000, 908352 / 1000000, 0⟩]

set_option maxHeartbeats 4000000 in
lemma trace_taylor_bound (j : Fin 10) :
    ‖angleTaylor (traceNumerator j) - (traceUnit j).center‖ ≤ 1 / 10000 := by
  fin_cases j <;>
    apply norm_le_of_sq_le (by norm_num) <;>
    norm_num [traceNumerator, traceUnit, RationalRayDisk.center, angleTaylor,
      Finset.sum_range_succ, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.mul_re, Complex.mul_im, pow_succ, Complex.I_re, Complex.I_im,
      Complex.div_re, Complex.div_im]

lemma trace_unit_error (j : Fin 10) :
    ‖rpt 0 (traceAngle j) - (traceUnit j).center‖ ≤ 1 / 1000 := by
  have hk : (traceNumerator j : ℝ) ≤ 1023 := by
    fin_cases j <;> norm_num [traceNumerator]
  have ht := angleTaylor_error (Nat.cast_nonneg (traceNumerator j)) hk
  have hq := trace_taylor_bound j
  have hh := norm_sub_le_norm_sub_add_norm_sub (rpt 0 (traceAngle j))
    (angleTaylor (traceNumerator j)) (traceUnit j).center
  dsimp [traceAngle] at hh ⊢
  linarith only [hh, ht, hq]

lemma bpt_tantibar {c : ℂ} (hc : c ∈ Mandelbar) {u : ℝ} (hu : 0 < u) (θ : ℝ) :
    Tantibar c (bpt c u θ) = bpt c (2 * u) (-2 * θ) := by
  have hdom : bpt c u θ ∈ bdom c := by
    change green c 0 < green c (bpt c u θ)
    rw [(mem_mandelbar_iff_green c).mp hc, green_bpt hc hu θ]
    exact hu
  apply (bchart c).injOn (by rw [bchart_source]; exact tantibar_mem_bdom hdom)
    (bpt_mem_source hc (by positivity) _)
  rw [bchart_tantibar_bpt (by rw [(mem_mandelbar_iff_green c).mp hc]; exact hu),
    bchart_bpt hc (by positivity)]

lemma trace_forward {u : ℝ} (hu : 0 < u) (j : Fin 10) :
    Tantibar cW (bpt cW u (traceAngle j)) = bpt cW (2 * u) (traceAngle (traceNext j)) := by
  rw [bpt_tantibar cW_mem_mandelbar hu]
  let shifts : Fin 10 → ℤ := ![-1, -1, -1, -1, -2, -1, -1, -2, -2, -1]
  have he : -2 * traceAngle j = traceAngle (traceNext j) + (shifts j : ℝ) := by
    fin_cases j <;> norm_num [traceAngle, traceNumerator, traceNext, shifts]
  rw [he, bpt_add_int]

end Submission.Obl.attachment_periodic_access_height
