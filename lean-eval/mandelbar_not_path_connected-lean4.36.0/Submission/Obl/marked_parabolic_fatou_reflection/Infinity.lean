import Submission.Port.RealIrreducible
import Submission.Obl.normalized_fatou_coordinates_five.Abstract

open Complex Filter Topology Set Metric
open scoped ComplexConjugate

namespace Submission.Obl.marked_parabolic_fatou_reflection

open normalized_fatou_coordinates_five

/-- A nonzero linear term dominates a convergent error at infinity. -/
theorem cocompact_of_affine_reflection {B : ℂ → ℂ} {A b : ℂ} (hA : A ≠ 0)
    (hB : Tendsto (fun u => B u - A * conj u) (cocompact ℂ) (𝓝 b)) :
    Tendsto B (cocompact ℂ) (cocompact ℂ) := by
  apply tendsto_cocompact_of_norm
  have hAn := norm_pos_iff.mpr hA
  have hb : ∀ᶠ u in cocompact ℂ, ‖B u - A * conj u‖ ≤ ‖b‖ + 1 := by
    exact (hB.norm.eventually (gt_mem_nhds (by linarith))).mono fun u hu => hu.le
  have hn := tendsto_norm_of_cocompact (tendsto_id (α := ℂ) (x := cocompact ℂ))
  apply Filter.tendsto_atTop.mpr
  intro t
  filter_upwards [hb, hn.eventually (eventually_ge_atTop ((t + (‖b‖ + 1)) / ‖A‖))] with u hu hnu
  have hnu' : t + (‖b‖ + 1) ≤ ‖A‖ * ‖u‖ := by
    simp only [id_eq] at hnu
    rw [div_le_iff₀ hAn] at hnu
    nlinarith
  have he := norm_sub_norm_le (A * conj u) (B u)
  rw [norm_mul, norm_conj, norm_sub_rev] at he
  linarith

/-- A linear function can have a finite limit at infinity only if it is zero. -/
theorem linear_limit_at_infinity {A b : ℂ}
    (h : Tendsto (fun u : ℂ => A * u) (cocompact ℂ) (𝓝 b)) : A = 0 ∧ b = 0 := by
  have hA : A = 0 := by
    by_contra hA
    have hi : Tendsto (fun u : ℂ => A * u) (cocompact ℂ) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact]
      exact tendsto_mul_left_cobounded hA
    exact h.not_tendsto (disjoint_nhds_cocompact b) hi
  refine ⟨hA, ?_⟩
  simp only [hA, zero_mul] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

/-- An asymptotically affine reflection commuting with the normalized odd return has
no affine displacement. -/
theorem reflection_asymptotic_identity {G B : ℂ → ℂ} {A b : ℂ} (hA : A ≠ 0)
    (hG : Tendsto (fun u => G u - conj u) (cocompact ℂ) (𝓝 (1 / 2 : ℂ)))
    (hB : Tendsto (fun u => B u - A * conj u) (cocompact ℂ) (𝓝 b))
    (hc : ∀ᶠ u in cocompact ℂ, B (G u) = G (B u))
    (hi : ∀ᶠ u in cocompact ℂ, B (B u) = u) :
    A = 1 ∧ b = 0 ∧ Tendsto (fun u => B u - conj u) (cocompact ℂ) (𝓝 0) := by
  have hGt : Tendsto G (cocompact ℂ) (cocompact ℂ) := by
    apply cocompact_of_affine_reflection (A := 1) one_ne_zero
    simpa only [one_mul] using hG
  have hBt := cocompact_of_affine_reflection hA hB
  have hGconj := (Complex.continuous_conj.tendsto _).comp hG
  have hBconj := (Complex.continuous_conj.tendsto _).comp hB
  have hBG : Tendsto (fun u => B (G u) - A * u) (cocompact ℂ) (𝓝 (b + A / 2)) := by
    have hl := (hB.comp hGt).add (hGconj.const_mul A)
    convert hl using 1
    · ext u
      simp only [Function.comp_apply, map_sub, conj_conj]
      ring
    · simp only [map_div₀, map_one, map_ofNat]
      congr 1
      ring
  have hGB : Tendsto (fun u => G (B u) - conj A * u) (cocompact ℂ)
      (𝓝 (1 / 2 + conj b)) := by
    have hl := (hG.comp hBt).add hBconj
    convert hl using 1
    ext u
    simp only [Function.comp_apply, map_sub, map_mul, conj_conj]
    ring
  have hdiff : Tendsto (fun u : ℂ => (conj A - A) * u) (cocompact ℂ)
      (𝓝 (b + A / 2 - (1 / 2 + conj b))) := by
    apply (hBG.sub hGB).congr'
    filter_upwards [hc] with u hu
    rw [hu]
    ring
  obtain ⟨hreal, hcst⟩ := linear_limit_at_infinity hdiff
  have hreal' : conj A = A := sub_eq_zero.mp hreal
  have hAre : A.re = 1 := by
    have he := congrArg Complex.re hcst
    simp only [sub_re, add_re, div_ofNat_re, conj_re, zero_re, one_re] at he
    linarith
  have hAim : A.im = 0 := by
    have he := congrArg Complex.im hreal'
    simp only [conj_im] at he
    linarith
  have hA1 : A = 1 := Complex.ext hAre (by simpa using hAim)
  subst A
  have hbreal : b = conj b := by linear_combination hcst
  have hBB : Tendsto (fun u : ℂ => B (B u) - u) (cocompact ℂ) (𝓝 (b + conj b)) := by
    have hl := (hB.comp hBt).add hBconj
    convert hl using 1
    ext u
    simp only [Function.comp_apply, map_sub, one_mul, conj_conj]
    ring
  have hb0 : b = 0 := by
    have hlim : Tendsto (fun _ : ℂ => (0 : ℂ)) (cocompact ℂ) (𝓝 (b + conj b)) := by
      apply hBB.congr'
      filter_upwards [hi] with u hu
      simp only [hu, sub_self]
    have he : b + conj b = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
    rw [← hbreal] at he
    linear_combination he / 2
  refine ⟨rfl, hb0, ?_⟩
  simpa only [one_mul, hb0] using hB

/-- The normalized Fatou hypothesis supplies the affine asymptote of the odd return. -/
theorem odd_return_asymptote {G : ℂ → ℂ} {e : ℂ} {R1 C : ℝ} (h : FatouHyp G e R1 C) :
    Tendsto (fun u => G u - conj u) (cocompact ℂ) (𝓝 (1 / 2 : ℂ)) := by
  have hn := tendsto_norm_of_cocompact (tendsto_id (α := ℂ) (x := cocompact ℂ))
  have hbound : ∀ᶠ u in cocompact ℂ,
      ‖G u - conj u - 1 / 2‖ ≤ C / ‖u‖ ^ 2 + ‖e‖ / ‖u‖ := by
    filter_upwards [hn.eventually (eventually_ge_atTop R1)] with u hu
    calc ‖G u - conj u - 1 / 2‖
        ≤ ‖G u - (conj u + 1 / 2 + e / conj u)‖ + ‖e / conj u‖ := by
          convert norm_add_le (G u - (conj u + 1 / 2 + e / conj u)) (e / conj u) using 1
          congr 1
          ring
      _ ≤ C / ‖u‖ ^ 2 + ‖e‖ / ‖u‖ := by
          rw [norm_div, norm_conj]
          exact add_le_add (h.approx u hu) le_rfl
  have he : Tendsto (fun u => G u - conj u - 1 / 2) (cocompact ℂ) (𝓝 0) := by
    apply squeeze_zero_norm' hbound
    have h1 := (tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hn)
    have h2 := (tendsto_const_nhds (x := ‖e‖)).div_atTop hn
    simpa only [Function.comp_apply, id_eq, zero_add] using h1.add h2
  have he' := he.add_const (1 / 2 : ℂ)
  simpa only [sub_add_cancel, zero_add] using he'

end Submission.Obl.marked_parabolic_fatou_reflection
