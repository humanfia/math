import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.SnailAnalytic
import Submission.Obl.attachment_periodic_access_height.RootSeparation
import Submission.Obl.attachment_periodic_access_height.CharacteristicWake

/-! The snail lemma for the canonical periodic dynamical rays. -/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma exp_injective_of_dist_lt_two {u v : ℂ} (hd : dist u v < 2)
    (he : Complex.exp u = Complex.exp v) : u = v := by
  have him : |(u - v).im| < Real.pi :=
    (Complex.abs_im_le_norm _).trans_lt
      ((show ‖u - v‖ < 2 by simpa only [dist_eq_norm] using hd).trans
        (by linarith [Real.pi_gt_three]))
  apply sub_eq_zero.mp
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp him).1 (abs_lt.mp him).2.le
    (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])
    (by rw [Complex.exp_zero]; exact Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he)

/-- A neutral periodic ray landing point has multiplier one, including when its
antiholomorphic period is ten. No odd-period or simplicity hypothesis is needed. -/
theorem periodic_ray_neutral_multiplier_one {c p : ℂ} {k : ℤ}
    (hc : c ∈ Mandelbar) (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p))
    (hp : (Tantibar c)^[10] p = p) (hμ : ‖deriv ((Tantibar c)^[10]) p‖ = 1) :
    deriv ((Tantibar c)^[10]) p = 1 := by
  have hb := bchart_bottcher hc
  let φ : ℂ → ℂ := fun w => Complex.exp (w + ((2 * Real.pi * (k / 1023 : ℝ) : ℝ) : ℂ) * I)
  have hφd : Differentiable ℂ φ :=
    Complex.differentiable_exp.comp (differentiable_id.add_const _)
  have hφnorm : ∀ w, ‖φ w‖ = Real.exp w.re := by
    intro w
    dsimp only [φ]
    rw [Complex.norm_exp]
    simp
  have hφt : ∀ w : ℂ, 0 < w.re → φ w ∈ (bchart c).target := by
    intro w hw
    rw [hb.2.1]
    change 1 < ‖φ w‖
    rw [hφnorm]
    exact Real.one_lt_exp_iff.mpr hw
  have hφp : ∀ w : ℂ, φ w ^ 1024 = φ (1024 * w) := by
    intro w
    dsimp only [φ]
    rw [← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨k, ?_⟩
    push_cast
    ring
  have hφr : ∀ u : ℝ, φ (u : ℂ) = rpt u (k / 1023) := by
    intro u
    dsimp only [φ, rpt]
    congr 1
    push_cast
    ring
  have hsrc : ∀ w : ℂ, 0 < w.re → (bchart c).symm (φ w) ∈ (bchart c).source :=
    fun w hw => (bchart c).map_target (hφt w hw)
  have hesc : ∀ w : ℂ, 0 < w.re → (bchart c).symm (φ w) ∈ Escaping c := by
    intro w hw
    rw [← hb.source_eq]
    exact hsrc w hw
  have hpg : green c p = 0 := by
    have hh := green_iterate c p 10
    rw [hp] at hh
    norm_num at hh
    linarith
  let ψ : ℂ → ℂ := fun w => (bchart c).symm (φ w) - p
  have hψd : DifferentiableOn ℂ ψ {w : ℂ | 0 < w.re} :=
    (hb.2.2.2.1.differentiableOn.comp hφd.differentiableOn
      (fun w (hw : w ∈ {w : ℂ | 0 < w.re}) => hφt w hw)).sub_const _
  have hψn : ∀ w : ℂ, 0 < w.re → ψ w ≠ 0 := by
    intro w hw he
    have he' : (bchart c).symm (φ w) = p := sub_eq_zero.mp he
    have hh := hsrc w hw
    rw [he', bchart_source, green_zero_of_mem hc] at hh
    change 0 < green c p at hh
    rw [hpg] at hh
    exact lt_irrefl 0 hh
  have hψi : ∀ u v : ℂ, 0 < u.re → 0 < v.re → dist u v < 2 → ψ u = ψ v → u = v := by
    intro u v hu hv hd he
    have he' : (bchart c).symm (φ u) = (bchart c).symm (φ v) := sub_left_inj.mp he
    have hφeq : φ u = φ v := (bchart c).symm.injOn (hφt u hu) (hφt v hv) he'
    have hee : Complex.exp u = Complex.exp v := by
      dsimp only [φ] at hφeq
      rw [Complex.exp_add, Complex.exp_add] at hφeq
      exact mul_right_cancel₀ (Complex.exp_ne_zero _) hφeq
    exact exp_injective_of_dist_lt_two hd hee
  have hψlim : Tendsto (fun t : ℝ => ψ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hh := (tendsto_bpt_of_ray hl).sub_const p
    simpa only [ψ, hφr, bpt, sub_self] using hh
  let F : ℂ → ℂ := fun w => (Tantibar c)^[10] (w + p) - p
  have hF : HasDerivAt F (deriv ((Tantibar c)^[10]) p) 0 := by
    have hh0 : HasDerivAt ((Tantibar c)^[10]) (deriv ((Tantibar c)^[10]) p) (0 + p) := by
      simpa only [zero_add] using (differentiable_iterate_ten c p).hasDerivAt
    have hh := (hh0.comp 0
      ((hasDerivAt_id 0).add_const p)).sub_const p
    convert hh using 1 <;> simp only [F, comp_def, id_eq, mul_one]
  apply snail_halfPlane hF (by dsimp only [F]; simp [hp]) hμ (by norm_num : (1 : ℝ) < 1024)
    hψd hψn hψi hψlim
  intro w hw
  have hw' : 0 < ((1024 : ℂ) * w).re := by simpa using mul_pos (by norm_num : (0 : ℝ) < 1024) hw
  have hfe : (Tantibar c)^[10] ((bchart c).symm (φ w)) =
      (bchart c).symm (φ (1024 * w)) := by
    apply (bchart c).injOn
    · rw [hb.source_eq]
      exact escaping_iterate (hesc w hw) 10
    · exact hsrc _ hw'
    · rw [hb.conj_ten (hesc w hw), (bchart c).right_inv (hφt w hw), hφp,
        (bchart c).right_inv (hφt _ hw')]
  change (Tantibar c)^[10] ((bchart c).symm (φ w) - p + p) - p =
    (bchart c).symm (φ (1024 * w)) - p
  rw [sub_add_cancel, hfe]

theorem frontier_characteristicWake_parabolic {c : ℂ}
    (hc : c ∈ frontier characteristicWake ∩ Mandelbar) :
    ∃ p : ℂ, (Tendsto (ray (bchart c) 371) atBot (𝓝 p) ∨
      Tendsto (ray (bchart c) 404) atBot (𝓝 p)) ∧
      (Tantibar c)^[10] p = p ∧ deriv ((Tantibar c)^[10]) p = 1 := by
  obtain ⟨p, hl, hp, hm⟩ := frontier_characteristicWake_neutral hc
  refine ⟨p, hl, hp, ?_⟩
  rcases hl with hl | hl
  · exact periodic_ray_neutral_multiplier_one hc.2 hl hp hm
  · exact periodic_ray_neutral_multiplier_one hc.2 hl hp hm

end Submission.Obl.attachment_periodic_access_height
