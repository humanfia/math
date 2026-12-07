import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.MarkedReturnBarrier
import Submission.Obl.characteristic_ray_cover_lower_half.ParameterRayTrapping

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height

/-! Cyclic ray barriers allowing a disk centered at the critical point. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

def DiskSphereSeparated (c : ℂ) (D E : RationalRayDisk) : Prop :=
  ∀ z : ℂ, ‖z - D.center‖ = (D.radius : ℝ) → (E.radius : ℝ) < ‖Tantibar c z - E.center‖

lemma RayCycleCheck.sphere_separated {c : ℂ} {P D E : RationalRayDisk} {q : RayCycleCheck}
    (hc : ‖c - P.center‖ ≤ (P.radius : ℝ)) (h : q.Valid P D E) :
    DiskSphereSeparated c D E := by
  rcases h with ⟨hA, hA₂, he, he₂, hgap⟩
  intro z hz
  have hr : (0 : ℝ) ≤ D.radius := hz ▸ norm_nonneg _
  have ha := RationalRayDisk.le_norm hA hA₂
  have herr := RationalRayDisk.imageDist_uniform hc he he₂
  have hlo : (D.radius : ℝ) * (2 * q.lower - D.radius) ≤
      ‖Tantibar c z - Tantibar c D.center‖ := by
    rw [norm_tantibar_sub, hz]
    apply mul_le_mul_of_nonneg_left _ hr
    have hh := two_norm_sub_le_norm_add z D.center
    rw [hz] at hh
    linarith
  have htri := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) E.center (Tantibar c D.center)
  rw [norm_sub_rev E.center (Tantibar c D.center)] at htri
  have hgap' : (E.radius : ℝ) + q.error + P.radius <
      (D.radius : ℝ) * (2 * q.lower - D.radius) := by exact_mod_cast hgap
  linarith

lemma pullback_curve_disk_of_sphere {c a b : ℂ} {γ : ℝ → ℂ} {l h r ρ : ℝ}
    (hcont : ContinuousOn γ (Icc l h))
    (him : ∀ t ∈ Icc l h, ‖Tantibar c (γ t) - b‖ ≤ ρ)
    (htop : ‖γ h - a‖ < r)
    (hsep : ∀ z : ℂ, ‖z - a‖ = r → ρ < ‖Tantibar c z - b‖) :
    ∀ t ∈ Icc l h, ‖γ t - a‖ < r := by
  intro t ht
  by_contra hbad
  have hn : ContinuousOn (fun u => ‖γ u - a‖) (Icc t h) :=
    ((hcont.mono (Icc_subset_Icc ht.1 le_rfl)).sub continuousOn_const).norm
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' ht.2 hn ⟨htop.le, le_of_not_gt hbad⟩
  exact (not_lt_of_ge (him u ⟨ht.1.trans hu.1, hu.2⟩)) (hsep (γ u) hue)

def CycleSphereSeparated (c : ℂ) (D : RayCycleDisks) : Prop :=
  ∀ j, DiskSphereSeparated c (D j) (D (traceNext j))

lemma cycle_sphere_band_step {c : ℂ} {D : RayCycleDisks} (hc : c ∈ Mandelbar)
    (hsep : CycleSphereSeparated c D) {a : ℝ} (ha : 0 < a)
    (hband : CyclePotentialBand c D a) : CyclePotentialBand c D (a / 2) := by
  intro j u hu
  have hcont : ContinuousOn (fun t : ℝ => bpt c (t / 2) (traceAngle j)) (Icc a (2 * a)) := by
    apply (continuousOn_bpt_pot hc (traceAngle j)).comp (continuous_id.div_const _).continuousOn
    intro t ht
    change 0 < t / 2
    linarith [ht.1]
  have htop : ‖bpt c (2 * a / 2) (traceAngle j) - (D j).center‖ < ((D j).radius : ℝ) := by
    rw [show 2 * a / 2 = a by ring]
    exact hband j a ⟨le_rfl, by linarith⟩
  have hI := pullback_curve_disk_of_sphere hcont
    (fun t ht => by
      rw [parameter_trace_forward hc (by linarith [ht.1] : 0 < t / 2),
        mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (hband (traceNext j) t ht).le) htop (hsep j)
  have hu' : 2 * u ∈ Icc a (2 * a) := by constructor <;> linarith [hu.1, hu.2]
  simpa only [show 2 * u / 2 = u by ring] using hI (2 * u) hu'

lemma cycle_sphere_all_bands {c : ℂ} {D : RayCycleDisks} (hc : c ∈ Mandelbar)
    (hsep : CycleSphereSeparated c D) {a : ℝ} (ha : 0 < a)
    (hband : CyclePotentialBand c D a) (n : ℕ) : CyclePotentialBand c D (a / 2 ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, div_one] using hband
  | succ n ih =>
    have hh := cycle_sphere_band_step hc hsep (div_pos ha (by positivity)) ih
    convert hh using 1
    rw [pow_succ]
    field_simp

lemma cycle_sphere_landing_mem {c p : ℂ} {D : RayCycleDisks} (hc : c ∈ Mandelbar)
    (hsep : CycleSphereSeparated c D) {a : ℝ} (ha : 0 < a)
    (hband : CyclePotentialBand c D a) (j : Fin 10)
    (hl : Tendsto (ray (bchart c) (traceNumerator j)) atBot (𝓝 p)) :
    ‖p - (D j).center‖ ≤ ((D j).radius : ℝ) := by
  have hbpt : Tendsto (fun u => bpt c u (traceAngle j)) (𝓝[>] 0) (𝓝 p) := by
    simpa only [traceAngle, Int.cast_natCast] using tendsto_bpt_of_ray hl
  have ht₀ : Tendsto (fun n : ℕ => a / (2 : ℝ) ^ n) atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul a
    simpa [div_eq_mul_inv, inv_pow] using hh
  have ht : Tendsto (fun n : ℕ => a / (2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨ht₀, tendsto_principal.mpr (Eventually.of_forall fun n => div_pos ha (by positivity))⟩
  have hlim := ((hbpt.comp ht).sub_const ((D j).center)).norm
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n =>
    (cycle_sphere_all_bands hc hsep ha hband n j _ ⟨le_rfl, by
      have hn : 0 < a / (2 : ℝ) ^ n := div_pos ha (by positivity)
      linarith⟩).le

def markedCycleDisks : RayCycleDisks := ![
  ⟨-5883 / 5000, 447 / 2500, 79 / 1000⟩,
  ⟨175818120 / 1000000000, 599552160 / 1000000000, 17 / 100⟩,
  ⟨-1505150781 / 1000000000, -32024267 / 1000000000, 17 / 100⟩,
  ⟨1087853321 / 1000000000, 82397298 / 1000000000, 47 / 100⟩,
  ⟨0, 0, 3 / 10⟩,
  ⟨-5883 / 5000, 447 / 2500, 79 / 1000⟩,
  ⟨175818120 / 1000000000, 599552160 / 1000000000, 17 / 100⟩,
  ⟨-1505150781 / 1000000000, -32024267 / 1000000000, 17 / 100⟩,
  ⟨1087853321 / 1000000000, 82397298 / 1000000000, 47 / 100⟩,
  ⟨0, 0, 3 / 10⟩]

private lemma marked_critical_sphere {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) :
    DiskSphereSeparated c (markedCycleDisks 4) (markedCycleDisks 0) := by
  intro z hz
  have hz' : ‖z‖ = 3 / 10 := by
    simpa [markedCycleDisks, RationalRayDisk.center,
      show Complex.mk (0 : ℝ) 0 = (0 : ℂ) from rfl] using hz
  have he : (markedCycleDisks 0).center = cW := by
    apply Complex.ext <;> norm_num [markedCycleDisks, RationalRayDisk.center, cW]
  rw [he]
  norm_num [markedCycleDisks]
  have hnorm : ‖Tantibar c z - c‖ = 9 / 100 := by
    simp only [Tantibar, add_sub_cancel_right, norm_pow, Complex.norm_conj, hz']
    norm_num
  have hh := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) cW c
  rw [norm_sub_rev cW c] at hh
  linarith

theorem marked_cycle_sphere_separated {c : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) :
    CycleSphereSeparated c markedCycleDisks := by
  have hcP : ‖c - markedParameterDisk.center‖ ≤ (markedParameterDisk.radius : ℝ) := by
    simpa [markedParameterDisk, RationalRayDisk.center, cW] using hc
  intro j
  fin_cases j
  · exact RayCycleCheck.sphere_separated (q := ⟨11901 / 10000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨6247 / 10000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨7527 / 5000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨10909 / 10000, 1 / 2000⟩) hcP (by decide +kernel)
  · exact marked_critical_sphere hc
  · exact RayCycleCheck.sphere_separated (q := ⟨11901 / 10000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨6247 / 10000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨7527 / 5000, 1 / 1000000⟩) hcP (by decide +kernel)
  · exact RayCycleCheck.sphere_separated (q := ⟨10909 / 10000, 1 / 2000⟩) hcP (by decide +kernel)
  · exact marked_critical_sphere hc

end Submission.Obl.characteristic_ray_cover_lower_half
