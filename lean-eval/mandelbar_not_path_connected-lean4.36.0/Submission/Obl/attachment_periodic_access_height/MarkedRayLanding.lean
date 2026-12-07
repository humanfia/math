import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.MarkedRayEnclosure
import Submission.Obl.attachment_periodic_access_height.CharacteristicExactPeriod
import Submission.Obl.attachment_periodic_access_height.RayTrapping

-- v4.36 port: noncomputable section
noncomputable section


/-! From finite marked ray enclosures to a common landing point. -/

open Complex Set Filter Topology Metric Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma dyadic_intervals_cover (a : ℝ) (n m : ℕ) {u : ℝ}
    (hu : u ∈ Icc (a / 2 ^ (n + m)) (2 * a / 2 ^ n)) :
    ∃ j : ℕ, n ≤ j ∧ j ≤ n + m ∧ u ∈ Icc (a / 2 ^ j) (2 * a / 2 ^ j) := by
  induction m with
  | zero => exact ⟨n, le_rfl, by omega, by simpa using hu⟩
  | succ m ih =>
    by_cases h : a / 2 ^ (n + m) ≤ u
    · obtain ⟨j, hjn, hjm, hju⟩ := ih ⟨h, hu.2⟩
      exact ⟨j, hjn, by omega, hju⟩
    · refine ⟨n + (m + 1), by omega, le_rfl, hu.1, ?_⟩
      have he : 2 * a / 2 ^ (n + (m + 1)) = a / 2 ^ (n + m) := by
        rw [show n + (m + 1) = (n + m) + 1 by omega, pow_succ]
        field_simp
      rw [he]
      exact (lt_of_not_ge h).le

def MarkedFiniteRayBound : Prop := ∀ n : ℕ, 41 ≤ n → n ≤ 50 → ∀ j : Fin 2,
  ∀ u ∈ Icc (traceGridTime 0 / 2 ^ n) (traceGridTime 12 / 2 ^ n),
    ‖bpt cW u (traceAngle (tracePairIndex j)) - markedRayCenter‖ ≤ 9 / 50000

lemma marked_full_potential_band (h : MarkedFiniteRayBound) (j : Fin 2) {u : ℝ}
    (hu : u ∈ Icc (traceGridTime 0 / 2 ^ 50) (traceGridTime 12 / 2 ^ 41)) :
    ‖bpt cW u (traceAngle (tracePairIndex j)) - markedRayCenter‖ ≤ 9 / 50000 := by
  have he : traceGridTime 12 = 2 * traceGridTime 0 := by norm_num [traceGridTime]; ring
  obtain ⟨n, hn, hm, hu'⟩ := dyadic_intervals_cover (traceGridTime 0) 41 9
    (by simpa only [he] using hu)
  apply h n hn hm j u
  simpa only [he] using hu'

lemma marked_pair_fundamental_segment (h : MarkedFiniteRayBound) :
    ∃ S : ℝ, ∀ j : Fin 2, ∀ s ∈ Icc S (S + 1),
      ‖ray (bchart cW) (traceNumerator (tracePairIndex j)) s - markedRayCenter‖ < 1 / 5000 := by
  let a : ℝ := traceGridTime 0 / 2 ^ 50
  have ha : 0 < a := div_pos (traceGridTime_pos 0) (by positivity)
  let S : ℝ := Real.logb 1024 a
  have hs : (1024 : ℝ) ^ S = a := Real.rpow_logb (by norm_num) (by norm_num) ha
  have hs1 : (1024 : ℝ) ^ (S + 1) = traceGridTime 12 / 2 ^ 41 := by
    rw [Real.rpow_add (by norm_num), hs, Real.rpow_one]
    dsimp [a]
    norm_num [traceGridTime]
    ring
  refine ⟨S, fun j s hst => ?_⟩
  have hl := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1024) hst.1
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 1024) hst.2
  rw [hs] at hl
  rw [hs1] at hh
  have hb := marked_full_potential_band h j ⟨hl, hh⟩
  have heq : ray (bchart cW) (traceNumerator (tracePairIndex j)) s =
      bpt cW ((1024 : ℝ) ^ s) (traceAngle (tracePairIndex j)) := by
    rw [ray_bchart_eq_bpt]
    simp only [traceAngle, Int.cast_natCast]
  rw [heq]
  exact hb.trans_lt (by norm_num)

lemma marked_landing_mem_disk {k : ℤ} {p : ℂ} {S : ℝ}
    (hl : Tendsto (ray (bchart cW) k) atBot (𝓝 p))
    (hseg : ∀ s ∈ Icc S (S + 1), ‖ray (bchart cW) k s - markedRayCenter‖ < 1 / 5000) :
    ‖p - markedRayCenter‖ ≤ 1 / 5000 := by
  have hb := bchart_bottcher cW_mem_mandelbar
  have htail : ∀ s ≤ S, ray (bchart cW) k s ∈ closedBall markedRayCenter (1 / 5000) := by
    intro s hs
    have ht := periodic_curve_trapped (p := markedRayCenter) (r := 1 / 5000)
      (f := (Tantibar cW)^[10]) (γ := ray (bchart cW) k)
      (hb.continuous_ray k).continuousOn
      (fun t _ => hb.ray_ten k t) (fun w hw => marked_ray_sphere_expands hw)
      (fun t ht => by simpa only [dist_eq_norm] using hseg t ht) hs
    exact ht.le
  have hp := isClosed_closedBall.mem_of_tendsto hl (eventually_atBot.mpr ⟨S, htail⟩)
  simpa only [mem_closedBall, dist_eq_norm] using hp

theorem marked_common_landing_of_grid (h : MarkedFiniteRayBound) :
    CharacteristicCommonLanding cW := by
  obtain ⟨S, hS⟩ := marked_pair_fundamental_segment h
  have hb := bchart_bottcher cW_mem_mandelbar
  obtain ⟨p, hp, hlp⟩ := hb.ray_lands 371
  obtain ⟨q, hq, hlq⟩ := hb.ray_lands 404
  have hpb : ‖p - markedRayCenter‖ ≤ 1 / 5000 :=
    marked_landing_mem_disk hlp (by simpa [tracePairIndex, traceNumerator] using hS 0)
  have hqb : ‖q - markedRayCenter‖ ≤ 1 / 5000 :=
    marked_landing_mem_disk hlq (by simpa [tracePairIndex, traceNumerator] using hS 1)
  have he := marked_ray_fixed_unique hpb hqb hp hq
  subst q
  exact ⟨p, hlp, hlq⟩

end Submission.Obl.attachment_periodic_access_height
