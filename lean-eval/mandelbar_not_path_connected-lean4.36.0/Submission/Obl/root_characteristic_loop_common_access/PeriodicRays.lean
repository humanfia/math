import Submission.Port.RealIrreducible
import Submission.Obl.root_characteristic_loop_common_access.FiniteRootFiber
import Submission.Obl.root_characteristic_loop_common_access.PeriodicLoop

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis
open scoped ComplexConjugate

namespace Submission.Obl.root_characteristic_loop_common_access

/-- The retained landing map agrees with the literal radial-limit convention
used by the characteristic-ray obligation. -/
lemma UniformRadialLanding.radial_limit_iff {φ : ℂ → ℂ}
    (h : UniformRadialLanding φ) (ξ : Circle) (z : ℂ) :
    Tendsto (fun r : ℝ => φ ((r : ℂ) * (ξ : ℂ))) (𝓝[>] 1) (𝓝 z) ↔
      externalLanding φ ξ = z := by
  have ht : Tendsto (fun r : ℝ => φ ((r : ℂ) * (ξ : ℂ)))
      (𝓝[>] 1) (𝓝 (externalLanding φ ξ)) :=
    h.tendsto_radial ξ (tendsto_id'.mpr nhdsWithin_le_nhds) self_mem_nhdsWithin
  exact ⟨fun hz => tendsto_nhds_unique ht hz, fun hz => hz ▸ ht⟩

/-- A radial parameter whose unit shift is the tenth-return potential scaling. -/
noncomputable def rayRadius (s : ℝ) : ℝ := Real.exp (Real.exp (s * Real.log 1024))

lemma rayRadius_gt_one (s : ℝ) : 1 < rayRadius s :=
  Real.one_lt_exp_iff.mpr (Real.exp_pos _)

lemma rayRadius_continuous : Continuous rayRadius := by unfold rayRadius; fun_prop

lemma rayRadius_injective : Injective rayRadius := by
  intro s t he
  have hh := Real.exp_injective (Real.exp_injective he)
  exact mul_right_cancel₀ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 1024))) hh

lemma rayRadius_add_one (s : ℝ) : rayRadius (s + 1) = rayRadius s ^ 1024 := by
  unfold rayRadius
  rw [show (s + 1) * Real.log 1024 = s * Real.log 1024 + Real.log 1024 by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 1024), ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

lemma rayRadius_tendsto : Tendsto rayRadius atBot (𝓝 1) := by
  have hinner : Tendsto (fun s : ℝ => Real.exp (s * Real.log 1024)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_id.atBot_mul_const (Real.log_pos (by norm_num : (1 : ℝ) < 1024)))
  change Tendsto (fun s : ℝ => Real.exp (Real.exp (s * Real.log 1024))) atBot (𝓝 1)
  simpa only [Function.comp_def, Real.exp_zero] using
    Real.continuous_exp.continuousAt.tendsto.comp hinner

noncomputable def externalRay (b : OpenPartialHomeomorph ℂ ℂ) (ξ : Circle) (s : ℝ) : ℂ :=
  b.symm ((rayRadius s : ℂ) * (ξ : ℂ))

lemma norm_rayRadius_mul (s : ℝ) (ξ : Circle) :
    ‖(rayRadius s : ℂ) * (ξ : ℂ)‖ = rayRadius s := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith [rayRadius_gt_one s])]

lemma BoettcherData.externalRay_continuous {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (ξ : Circle) : Continuous (externalRay b ξ) := by
  apply h.inverse_continuousOn.comp_continuous
    ((Complex.continuous_ofReal.comp rayRadius_continuous).mul continuous_const)
  intro s
  change 1 < ‖(rayRadius s : ℂ) * (ξ : ℂ)‖
  rw [norm_rayRadius_mul]
  exact rayRadius_gt_one s

lemma BoettcherData.externalRay_escaping {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (ξ : Circle) (s : ℝ) : externalRay b ξ s ∉ filledSet c := by
  apply h.inverse_mapsTo
  change 1 < ‖(rayRadius s : ℂ) * (ξ : ℂ)‖
  rw [norm_rayRadius_mul]
  exact rayRadius_gt_one s

lemma BoettcherData.externalRay_coordinate {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (ξ : Circle) (s : ℝ) :
    b (externalRay b ξ s) = (rayRadius s : ℂ) * (ξ : ℂ) := by
  apply b.right_inv
  rw [h.target]
  change 1 < ‖(rayRadius s : ℂ) * (ξ : ℂ)‖
  rw [norm_rayRadius_mul]
  exact rayRadius_gt_one s

lemma BoettcherData.externalRay_injective {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (ξ : Circle) : Injective (externalRay b ξ) := by
  intro s t he
  have hm (u : ℝ) : (rayRadius u : ℂ) * (ξ : ℂ) ∈ b.target := by
    rw [h.target]
    change 1 < ‖(rayRadius u : ℂ) * (ξ : ℂ)‖
    rw [norm_rayRadius_mul]
    exact rayRadius_gt_one u
  have hh := b.symm.injOn (hm s) (hm t) he
  apply rayRadius_injective
  exact Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero ξ) hh)

lemma BoettcherData.externalRay_tendsto {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (_h : BoettcherData c b) (hl : UniformRadialLanding b.symm) (ξ : Circle) :
    Tendsto (externalRay b ξ) atBot (𝓝 (externalLanding b.symm ξ)) :=
  hl.tendsto_radial ξ rayRadius_tendsto (Eventually.of_forall rayRadius_gt_one)

lemma BoettcherData.externalRay_return {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (ξ : Circle) (s : ℝ) :
    (Tantibar c)^[10] (externalRay b ξ s) = externalRay b (ξ ^ 1024) (s + 1) := by
  unfold externalRay
  rw [h.inverse_return (by rw [norm_rayRadius_mul]; exact rayRadius_gt_one s),
    mul_pow, rayRadius_add_one, Complex.ofReal_pow, Circle.coe_pow]

lemma BoettcherData.inverse_radial_angle {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {r t : ℝ} (hr : 1 < r) (ht : 1 < t) {ξ η : Circle}
    (he : b.symm ((r : ℂ) * (ξ : ℂ)) = b.symm ((t : ℂ) * (η : ℂ))) : ξ = η := by
  have hn (u : ℝ) (hu : 1 < u) (θ : Circle) : ‖(u : ℂ) * (θ : ℂ)‖ = u := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
  have hm (u : ℝ) (hu : 1 < u) (θ : Circle) : (u : ℂ) * (θ : ℂ) ∈ b.target := by
    rw [h.target]
    change 1 < ‖(u : ℂ) * (θ : ℂ)‖
    rwa [hn u hu θ]
  have hh := b.symm.injOn (hm r hr ξ) (hm t ht η) he
  have hrt : r = t := by simpa only [hn r hr ξ, hn t ht η] using congrArg norm hh
  rw [hrt] at hh
  exact Circle.coe_injective (mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith : 0 < t))) hh)

lemma BoettcherData.externalRay_disjoint_half {c : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) {ξ : Circle} (hne : ξ ≠ ξ⁻¹ ^ 32) :
    ∀ s t : ℝ, externalRay b ξ s ≠ (Tantibar c)^[5] (externalRay b ξ t) := by
  intro s t he
  apply hne
  unfold externalRay at he
  rw [h.inverse_half (by rw [norm_rayRadius_mul]; exact rayRadius_gt_one t)] at he
  simp only [map_mul, Complex.conj_ofReal, mul_pow, ← Complex.ofReal_pow] at he
  apply h.inverse_radial_angle (rayRadius_gt_one s)
    (one_lt_pow₀ (rayRadius_gt_one t) (by norm_num : (32 : ℕ) ≠ 0))
  simpa only [Circle.coe_pow, Circle.coe_inv_eq_conj] using he

/-- Fixed return angles give exactly the periodic accesses required by o066. -/
lemma BoettcherData.externalRay_access {c z : ℂ} {b : OpenPartialHomeomorph ℂ ℂ}
    (h : BoettcherData c b) (hl : UniformRadialLanding b.symm) {ξ : Circle}
    (hξ : externalLanding b.symm ξ = z) (hfix : ξ ^ 1024 = ξ) :
    periodic_escaping_access_fundamental_loop.Access ((Tantibar c)^[5]) z (externalRay b ξ) := by
  have hzK : z ∈ filledSet c := by
    apply (isClosed_filledSet c).frontier_subset
    rw [← h.range_externalLanding hl]
    exact ⟨ξ, hξ⟩
  refine ⟨h.externalRay_continuous ξ, h.externalRay_injective ξ,
    hξ ▸ h.externalRay_tendsto hl ξ, fun s => ?_, fun s hs => ?_⟩
  · rw [← iterate_add_apply]
    simpa only [hfix] using h.externalRay_return ξ s
  · exact h.externalRay_escaping ξ s (hs ▸ hzK)

end Submission.Obl.root_characteristic_loop_common_access
