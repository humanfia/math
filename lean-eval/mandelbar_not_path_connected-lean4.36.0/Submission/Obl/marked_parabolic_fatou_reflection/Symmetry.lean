import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Abstract

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

/-- A perturbation tending to zero does not change the logarithm at infinity inside a petal. -/
theorem log_reflection_limit {s t : ℕ → ℂ}
    (hs : Tendsto s atTop (cocompact ℂ))
    (hr : ∀ᶠ n in atTop, 2 < rho (s n))
    (ht : Tendsto (fun n => t n - conj (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => log (t n) - conj (log (s n))) atTop (𝓝 0) := by
  have hsn := tendsto_norm_of_cocompact hs
  have hb : ∀ᶠ n in atTop, ‖t n - conj (s n)‖ ≤ 1 := by
    have he := ht.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < (1 : ℝ)))
    simpa only [norm_zero] using he.mono (fun n hn => hn.le)
  have hbound : ∀ᶠ n in atTop,
      ‖log (t n) - conj (log (s n))‖ ≤ 2 / ‖s n‖ ^ 2 + 1 / ‖s n‖ := by
    filter_upwards [hr, hb, hsn.eventually (eventually_ge_atTop 2)] with n hrn hbn hnn
    have hp : conj (s n) ∈ petal (2 * 1) := by simpa only [mem_petal, rho_conj, mul_one] using hrn
    have hball : ∀ w : ℂ, ‖w - conj (s n)‖ ≤ ‖t n - conj (s n)‖ → w ∈ slitPlane := by
      intro w hw
      exact mem_slitPlane_of_mem_petal (by norm_num) hp (hw.trans hbn)
    have hlog := norm_log_sub_log_sub_le hball (by rw [norm_conj]; linarith)
    have hslit : s n ∈ slitPlane := by
      apply mem_slitPlane_of_mem_petal (r := 1) (by norm_num)
      · simpa only [mem_petal, mul_one] using hrn
      · simp
    rw [normalized_fatou_coordinates_five.conj_log hslit]
    calc ‖log (t n) - log (conj (s n))‖
        ≤ ‖log (t n) - log (conj (s n)) - (t n - conj (s n)) / conj (s n)‖ +
          ‖(t n - conj (s n)) / conj (s n)‖ := by
          simpa only [sub_add_cancel] using norm_add_le
            (log (t n) - log (conj (s n)) - (t n - conj (s n)) / conj (s n))
            ((t n - conj (s n)) / conj (s n))
      _ ≤ 2 * ‖t n - conj (s n)‖ ^ 2 / ‖conj (s n)‖ ^ 2 +
          ‖t n - conj (s n)‖ / ‖conj (s n)‖ := by rw [norm_div]; exact add_le_add hlog le_rfl
      _ ≤ 2 / ‖s n‖ ^ 2 + 1 / ‖s n‖ := by
          simp only [norm_conj]
          gcongr
          simpa using pow_le_pow_left₀ (norm_nonneg _) hbn 2
  apply squeeze_zero_norm' hbound
  have h1 := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hsn)
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hsn
  simpa only [Function.comp_apply, zero_add] using h1.add h2

/-- The model approximate coordinate respects any asymptotically trivial reflection. -/
theorem psi_reflection_limit {s t : ℕ → ℂ} {e : ℂ}
    (hs : Tendsto s atTop (cocompact ℂ))
    (hr : ∀ᶠ n in atTop, 2 < rho (s n))
    (ht : Tendsto (fun n => t n - conj (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => psi e (t n) - conj (psi e (s n))) atTop (𝓝 0) := by
  have hl := log_reflection_limit hs hr ht
  have hlim := ht.sub (hl.const_mul (bcoef e : ℂ))
  simpa only [psi, map_sub, map_mul, conj_ofReal, mul_sub, sub_sub_sub_comm,
    mul_zero, sub_zero] using hlim

/-- Reflection of Fatou coordinates follows by comparing their defining limits. -/
theorem phi_reflection_of_orbits {G B : ℂ → ℂ} {e : ℂ} {R1 R K : ℝ}
    (h : Good G e R1 R K) {u : ℂ} (hu : u ∈ petal R) (hBu : B u ∈ petal R)
    (hc : ∀ n : ℕ, (Fmap G)^[n] (B u) = B ((Fmap G)^[n] u))
    (hB : Tendsto (fun v => B v - conj v) (cocompact ℂ) (𝓝 0)) :
    phi G e (B u) = conj (phi G e u) := by
  have hs := h.tendsto_iterate hu
  have hr : ∀ᶠ n : ℕ in atTop, 2 < rho ((Fmap G)^[n] u) := by
    apply Eventually.of_forall
    intro n
    have hm := h.iterate_mem hu n
    have hR := h.eight_le
    change R < rho _ at hm
    linarith
  have hlim := psi_reflection_limit (e := e) hs hr (hB.comp hs)
  have hleft := h.tendsto_phi hBu
  have hright := (Complex.continuous_conj.tendsto _).comp (h.tendsto_phi hu)
  have hd := hleft.sub hright
  have he : (fun n : ℕ => (psi e ((Fmap G)^[n] (B u)) - n) -
      conj (psi e ((Fmap G)^[n] u) - n)) =
      (fun n : ℕ => psi e (B ((Fmap G)^[n] u)) - conj (psi e ((Fmap G)^[n] u))) := by
    funext n
    rw [hc n, map_sub, map_natCast]
    ring
  simp only [Function.comp_apply] at hd
  rw [he] at hd
  exact sub_eq_zero.mp (tendsto_nhds_unique hd hlim)

end Submission.Obl.marked_parabolic_fatou_reflection
