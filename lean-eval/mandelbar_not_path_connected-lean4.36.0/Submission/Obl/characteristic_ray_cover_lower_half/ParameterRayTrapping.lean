import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.ParameterRayInitial
import Submission.Obl.attachment_periodic_access_height.CharacteristicExactPeriod

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height

/-! Cyclic inverse disks trap the entire landing tails of a periodic ray portrait. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

lemma RationalRayDisk.distSq_real (D E : RationalRayDisk) :
    ‖D.center - E.center‖ ^ 2 = (D.distSq E : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [RationalRayDisk.center, RationalRayDisk.distSq, Complex.sub_re, Complex.sub_im,
    Rat.cast_add, Rat.cast_pow, Rat.cast_sub]
  ring

lemma RationalRayDisk.dist_lt {D E : RationalRayDisk} {r : ℚ} (hr : 0 < r)
    (h : D.distSq E < r ^ 2) : ‖D.center - E.center‖ < (r : ℝ) := by
  have he := RationalRayDisk.distSq_real D E
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hh : (D.distSq E : ℝ) < (r : ℝ) ^ 2 := by exact_mod_cast h
  nlinarith [norm_nonneg (D.center - E.center)]

abbrev RayCycleDisks := Fin 10 → RationalRayDisk

structure RayCycleCheck where
  lower : ℚ
  error : ℚ

def RayCycleCheck.Valid (P D E : RationalRayDisk) (q : RayCycleCheck) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ D.normSq ∧ 0 ≤ q.error ∧
    RationalRayDisk.imageDistSqAt P D E ≤ q.error ^ 2 ∧
    E.radius + q.error + P.radius < D.radius * (2 * q.lower - D.radius)

scoped instance (P D E : RationalRayDisk) (q : RayCycleCheck) : Decidable (q.Valid P D E) :=
  inferInstanceAs (Decidable (_ ∧ _))

def ParameterRayCycleCheck (P : RationalRayDisk) (D : RayCycleDisks) (q : Fin 10 → RayCycleCheck) : Prop :=
  ∀ j, (q j).Valid P (D j) (D (traceNext j))

scoped instance (P : RationalRayDisk) (D : RayCycleDisks) (q : Fin 10 → RayCycleCheck) :
    Decidable (ParameterRayCycleCheck P D q) := by
  unfold ParameterRayCycleCheck
  infer_instance

def CyclePotentialBand (c : ℂ) (D : RayCycleDisks) (a : ℝ) : Prop :=
  ∀ j, ∀ u ∈ Icc a (2 * a), ‖bpt c u (traceAngle j) - (D j).center‖ < ((D j).radius : ℝ)

lemma parameter_cycle_band_step {c : ℂ} {P : RationalRayDisk} {D : RayCycleDisks}
    {q : Fin 10 → RayCycleCheck} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ)) (hq : ParameterRayCycleCheck P D q)
    {a : ℝ} (ha : 0 < a) (hband : CyclePotentialBand c D a) : CyclePotentialBand c D (a / 2) := by
  intro j u hu
  rcases hq j with ⟨hL0, hL, he0, he, hr⟩
  have hcont : ContinuousOn (fun t : ℝ => bpt c (t / 2) (traceAngle j)) (Icc a (2 * a)) := by
    apply (continuousOn_bpt_pot hc (traceAngle j)).comp (continuous_id.div_const _).continuousOn
    intro t ht
    change 0 < t / 2
    linarith [ht.1]
  have htop : ‖bpt c (2 * a / 2) (traceAngle j) - (D j).center‖ < ((D j).radius : ℝ) := by
    rw [show 2 * a / 2 = a by ring]
    exact hband j a ⟨le_rfl, by linarith⟩
  have hI := pullback_curve_disk (r := ((D j).radius : ℝ)) hcont
    (fun t ht => by
      rw [parameter_trace_forward hc (by linarith [ht.1] : 0 < t / 2), mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      exact (hband (traceNext j) t ht).le)
    htop
    (RationalRayDisk.le_norm hL0 hL) (RationalRayDisk.imageDist_uniform hcP he0 he)
    (by exact_mod_cast (by simpa only [add_assoc] using hr))
  have hu' : 2 * u ∈ Icc a (2 * a) := by constructor <;> linarith [hu.1, hu.2]
  simpa only [show 2 * u / 2 = u by ring] using hI (2 * u) hu'

lemma parameter_cycle_all_bands {c : ℂ} {P : RationalRayDisk} {D : RayCycleDisks}
    {q : Fin 10 → RayCycleCheck} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ)) (hq : ParameterRayCycleCheck P D q)
    {a : ℝ} (ha : 0 < a) (hband : CyclePotentialBand c D a) (n : ℕ) :
    CyclePotentialBand c D (a / 2 ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, div_one] using hband
  | succ n ih =>
    have hh := parameter_cycle_band_step hc hcP hq (div_pos ha (by positivity)) ih
    convert hh using 1
    rw [pow_succ]
    field_simp

lemma parameter_cycle_landing_mem {c p : ℂ} {P : RationalRayDisk} {D : RayCycleDisks}
    {q : Fin 10 → RayCycleCheck} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ)) (hq : ParameterRayCycleCheck P D q)
    {a : ℝ} (ha : 0 < a) (hband : CyclePotentialBand c D a) (j : Fin 10)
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
    (parameter_cycle_all_bands hc hcP hq ha hband n j _ ⟨le_rfl, by
      have hn : 0 < a / (2 : ℝ) ^ n := div_pos ha (by positivity)
      linarith⟩).le

def ParameterTraceInside (D : ParameterRayRow) (C : RayCycleDisks) : Prop :=
  ∀ i j, 0 < (C j).radius - (D i j).radius ∧
    (D i j).distSq (C j) < ((C j).radius - (D i j).radius) ^ 2

scoped instance (D : ParameterRayRow) (C : RayCycleDisks) : Decidable (ParameterTraceInside D C) := by
  unfold ParameterTraceInside
  infer_instance

lemma parameterGrid_interval {t : ℝ} (n : ℕ)
    (ht : t ∈ Icc (parameterGridTime 0) (parameterGridTime (n + 1))) :
    ∃ i : Fin (n + 1), t ∈ Icc (parameterGridTime i.val) (parameterGridTime (i.val + 1)) := by
  induction n with
  | zero => exact ⟨0, ht⟩
  | succ n ih =>
    by_cases h : t ≤ parameterGridTime (n + 1)
    · obtain ⟨i, hi⟩ := ih ⟨ht.1, h⟩
      exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last (n + 1), ⟨(not_le.mp h).le, ht.2⟩⟩

lemma ParameterTraceInside.sound {c : ℂ} {n : ℕ} {D E : ParameterRayRow} {C : RayCycleDisks}
    (hb : ParameterTraceBounds c n D E) (hi : ParameterTraceInside D C) :
    CyclePotentialBand c C (parameterGridTime 0 / 2 ^ n) := by
  intro j u hu
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have he : parameterGridTime 16 = 2 * parameterGridTime 0 := by norm_num [parameterGridTime]; ring
  have ht : u * 2 ^ n ∈ Icc (parameterGridTime 0) (parameterGridTime 16) := by
    constructor
    · exact (div_le_iff₀ hpos).mp hu.1
    · have hh := (le_div_iff₀ hpos).mp (show u ≤ parameterGridTime 16 / 2 ^ n by
        rw [he]
        convert hu.2 using 1 <;> ring)
      exact hh
  obtain ⟨i, hit⟩ := parameterGrid_interval 15 ht
  have hp := (hb i j).1 (u * 2 ^ n) hit
  have hd := RationalRayDisk.dist_lt (hi i j).1 (hi i j).2
  have htri := norm_sub_le_norm_sub_add_norm_sub (bpt c u (traceAngle j))
    (D i j).center (C j).center
  simp only [parameterTraceCurve, mul_div_cancel_right₀ _ (ne_of_gt hpos)] at hp
  have hd' : ‖(D i j).center - (C j).center‖ <
      ((C j).radius : ℝ) - (D i j).radius := by exact_mod_cast hd
  linarith

theorem no_common_landing_of_parameter_cycle {c : ℂ} {P : RationalRayDisk}
    {n : ℕ} {D E : ParameterRayRow} {C : RayCycleDisks} {q : Fin 10 → RayCycleCheck}
    (hc : c ∈ Mandelbar) (hcP : ‖c - P.center‖ ≤ (P.radius : ℝ))
    (hb : ParameterTraceBounds c n D E) (hi : ParameterTraceInside D C)
    (hq : ParameterRayCycleCheck P C q)
    (hd : ((C 0).radius + (C 5).radius) ^ 2 < (C 0).distSq (C 5)) :
    ¬ CharacteristicCommonLanding c := by
  rintro ⟨p, hp, hp'⟩
  have hband := ParameterTraceInside.sound hb hi
  have ha : 0 < parameterGridTime 0 / (2 : ℝ)^n := div_pos (parameterGridTime_pos 0) (by positivity)
  have h₀ := parameter_cycle_landing_mem hc hcP hq ha hband 0 (by simpa [traceNumerator] using hp)
  have h₅ := parameter_cycle_landing_mem hc hcP hq ha hband 5 (by simpa [traceNumerator] using hp')
  have ht := norm_sub_le_norm_sub_add_norm_sub (C 0).center p (C 5).center
  rw [norm_sub_rev (C 0).center p] at ht
  have hnorm : ‖(C 0).center - (C 5).center‖ ≤ ((C 0).radius : ℝ) + (C 5).radius := by linarith
  have hr : (0 : ℝ) ≤ ((C 0).radius : ℝ) + (C 5).radius := (norm_nonneg _).trans hnorm
  have hs := (sq_le_sq₀ (norm_nonneg _) hr).mpr hnorm
  rw [RationalRayDisk.distSq_real] at hs
  have hd' : (((C 0).radius : ℝ) + (C 5).radius)^2 < ((C 0).distSq (C 5) : ℝ) := by exact_mod_cast hd
  linarith

end Submission.Obl.characteristic_ray_cover_lower_half
