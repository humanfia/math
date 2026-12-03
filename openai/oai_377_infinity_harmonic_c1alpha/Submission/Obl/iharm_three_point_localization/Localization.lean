import Submission.Obl.iharm_three_point_localization.Basic

open Filter Metric Set
open scoped Topology

noncomputable section

namespace Submission.Obl.iharm_three_point_localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma objective_upper {w B : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖)
    {v : Fin 3 → E} (hv : v ∈ tripleBall) (hr : 0 < radius v) :
    objective w B v ≤ C * radius v + C ^ 2 * radius v ^ 2 -
      B (center v) * profile (radius v) := by
  have hx := (abs_le.mp (hw (v 0) (hv 0) (center v) (norm_center_le hv))).2
  have hy := (abs_le.mp (hw (v 1) (hv 1) (center v) (norm_center_le hv))).2
  have hz := (abs_le.mp (hw (center v) (norm_center_le hv) (v 2) (hv 2))).2
  rw [norm_sub_center] at hx
  rw [norm_sub_center'] at hy
  rw [norm_sub_rev] at hz
  change w (center v) - w (v 2) ≤ C * ‖displacement v‖ at hz
  have hsq : 0 ≤ (C * radius v - ‖displacement v‖ / radius v) ^ 2 := sq_nonneg _
  have he : (C * radius v - ‖displacement v‖ / radius v) ^ 2 =
      C ^ 2 * radius v ^ 2 - 2 * C * ‖displacement v‖ +
        ‖displacement v‖ ^ 2 / radius v ^ 2 := by
    field_simp
    <;> ring
  rw [he] at hsq
  dsimp [objective, penalty]
  linarith

lemma objective_linear_upper {w B : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖)
    (hB : ∀ x, 0 ≤ B x) {v : Fin 3 → E} (hv : v ∈ tripleBall) (hr : 0 < radius v) :
    objective w B v ≤ (C + 2 * C ^ 2) * radius v := by
  have h := objective_upper (B := B) hC hw hv hr
  have hf := (profile_bounds hr.le (by have h := radius_le_of_mem hv; linarith)).1
  have hBf : 0 ≤ B (center v) * profile (radius v) := mul_nonneg (hB _) (by linarith)
  have hrr : radius v ^ 2 ≤ 2 * radius v := by have h := radius_le_of_mem hv; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hrr (sq_nonneg C)]

/-- A positive supremum is attained if the upper bound vanishes with the separation. -/
lemma compact_positive_maximum {X : Type*} [TopologicalSpace X] {K : Set X}
    {r F : X → ℝ} (hK : IsCompact K) (hr : Continuous r)
    (hF : ContinuousOn F (K ∩ {x | 0 < r x})) {D : ℝ} (hD : 0 ≤ D)
    (hupper : ∀ x ∈ K, 0 < r x → F x ≤ D * r x)
    (hpos : ∃ x ∈ K, 0 < r x ∧ 0 < F x) :
    ∃ x ∈ K, 0 < r x ∧ 0 < F x ∧ ∀ y ∈ K, 0 < r y → F y ≤ F x := by
  obtain ⟨x₀, hx₀, hr₀, hF₀⟩ := hpos
  let s := min (r x₀ / 2) (F x₀ / (2 * (D + 1)))
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hs₀ : s ≤ r x₀ := (min_le_left _ _).trans (by linarith)
  have hsF : (D + 1) * s ≤ F x₀ / 2 := by
    have h := min_le_right (r x₀ / 2) (F x₀ / (2 * (D + 1)))
    change s ≤ F x₀ / (2 * (D + 1)) at h
    have h' := (le_div_iff₀ (by positivity : 0 < 2 * (D + 1))).mp h
    nlinarith
  let S := K ∩ {x | s ≤ r x}
  have hS : IsCompact S := hK.inter_right (isClosed_le continuous_const hr)
  have hFS : ContinuousOn F S := hF.mono (fun x hx => ⟨hx.1, hs.trans_le hx.2⟩)
  obtain ⟨x, hx, hmax⟩ := hS.exists_isMaxOn ⟨x₀, hx₀, hs₀⟩ hFS
  have hF₀x : F x₀ ≤ F x := hmax ⟨hx₀, hs₀⟩
  refine ⟨x, hx.1, hs.trans_le hx.2, hF₀.trans_le hF₀x, ?_⟩
  intro y hy hry
  by_cases hsy : s ≤ r y
  · exact hmax ⟨hy, hsy⟩
  · have hyr : r y < s := lt_of_not_ge hsy
    have hub := hupper y hy hry
    have hys : D * r y ≤ D * s := mul_le_mul_of_nonneg_left hyr.le hD
    have hDs : D * s ≤ (D + 1) * s := by nlinarith
    linarith

lemma continuousOn_objective {w B : E → ℝ}
    (hw : ContinuousOn w (closedBall (0 : E) (3 / 4))) (hB : Continuous B) :
    ContinuousOn (objective w B) (tripleBall ∩ {v | 0 < radius v}) := by
  have hcoord (j : Fin 3) : ContinuousOn (fun v : Fin 3 → E => w (v j))
      (tripleBall ∩ {v | 0 < radius v}) := by
    apply hw.comp (continuous_apply j).continuousOn
    intro v hv
    simpa [mem_closedBall, dist_zero_right] using hv.1 j
  unfold objective penalty
  apply ((hcoord 0).add (hcoord 1) |>.sub ((hcoord 2).const_mul 2)).sub
  apply ((hB.comp continuous_center).continuousOn.mul
    (continuous_profile.comp continuous_radius).continuousOn).add
  apply (continuous_displacement.norm.pow 2).continuousOn.div
    (continuous_radius.pow 2).continuousOn
  intro v hv
  exact pow_ne_zero _ hv.2.ne'

lemma exists_positive_maximum [ProperSpace E] {w B : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖)
    (hwc : ContinuousOn w (closedBall (0 : E) (3 / 4))) (hBc : Continuous B)
    (hB : ∀ x, 0 ≤ B x)
    (hpos : ∃ v ∈ tripleBall, 0 < radius v ∧ 0 < objective w B v) :
    ∃ v ∈ tripleBall, 0 < radius v ∧ 0 < objective w B v ∧
      ∀ v' ∈ tripleBall, 0 < radius v' → objective w B v' ≤ objective w B v := by
  have hK : IsCompact (tripleBall (E := E)) := by
    have h := isCompact_pi_infinite (fun _ : Fin 3 => isCompact_closedBall (0 : E) (3 / 4))
    simpa [tripleBall, Set.pi, mem_closedBall, dist_zero_right] using h
  exact compact_positive_maximum hK continuous_radius (continuousOn_objective hwc hBc)
    (by positivity) (fun v hv hr => objective_linear_upper hC hw hB hv hr) hpos

lemma positive_radius_bound {w B : E → ℝ} {δ ε : ℝ} (hδ : 0 < δ)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → |w x| ≤ ε) (hB : ∀ x, δ / 2 ≤ B x)
    {v : Fin 3 → E} (hv : v ∈ tripleBall) (hp : 0 < objective w B v) :
    radius v < 16 * ε / δ := by
  have hx := abs_le.mp (hw _ (hv 0))
  have hy := abs_le.mp (hw _ (hv 1))
  have hz := abs_le.mp (hw _ (hv 2))
  have hf := (profile_bounds (radius_nonneg v) (by have h := radius_le_of_mem hv; linarith)).1
  have hBr := mul_le_mul (hB (center v)) hf
    (by linarith [radius_nonneg v]) (by linarith [hB (center v)])
  have hpen : 0 ≤ ‖displacement v‖ ^ 2 / radius v ^ 2 :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  dsimp [objective, penalty] at hp
  apply (lt_div_iff₀ hδ).mpr
  nlinarith

lemma maximizing_displacement_bound {w B : E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖)
    {v : Fin 3 → E} (hv : v ∈ tripleBall) (hr : 0 < radius v)
    (hmax : ∀ v' ∈ tripleBall, 0 < radius v' → objective w B v' ≤ objective w B v) :
    ‖displacement v‖ ≤ 2 * C * radius v ^ 2 := by
  let v' := Function.update v 2 (center v)
  have hv' : v' ∈ tripleBall := by
    intro j
    by_cases hj : j = 2
    · subst j
      simpa [v'] using norm_center_le hv
    · simpa [v', Function.update_of_ne hj] using hv j
  have hc : center v' = center v := by simp [center, v']
  have hr' : radius v' = radius v := by simp [radius, v']
  have hh : displacement v' = 0 := by simp [displacement, hc, v']
  have hm := hmax v' hv' (by simpa [hr'] using hr)
  have hw' := (abs_le.mp (hw (center v) (norm_center_le hv) (v 2) (hv 2))).2
  rw [norm_sub_rev] at hw'
  change w (center v) - w (v 2) ≤ C * ‖displacement v‖ at hw'
  have hp : ‖displacement v‖ ^ 2 / radius v ^ 2 ≤ 2 * C * ‖displacement v‖ := by
    dsimp only [objective, penalty] at hm
    rw [hc, hr', hh] at hm
    simp only [v', Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self,
      norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero] at hm
    linarith
  have hp' := (div_le_iff₀ (sq_pos_of_pos hr)).mp hp
  by_cases hh0 : ‖displacement v‖ = 0
  · rw [hh0]
    positivity
  · have hhpos := lt_of_le_of_ne (norm_nonneg (displacement v)) (Ne.symm hh0)
    nlinarith

lemma maximizing_center_bound {w B : E → ℝ} {C Bout : ℝ} (hC : 0 ≤ C)
    (hw : ∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖)
    (hBout : 2 * (C + 2 * C ^ 2) < Bout)
    (hB : ∀ x, 1 / 2 ≤ ‖x‖ → B x = Bout)
    {v : Fin 3 → E} (hv : v ∈ tripleBall) (hr : 0 < radius v)
    (hp : 0 < objective w B v) : ‖center v‖ < 1 / 2 := by
  by_contra! hc
  have h := objective_upper (B := B) hC hw hv hr
  rw [hB _ hc] at h
  have hf := (profile_bounds hr.le (by have h := radius_le_of_mem hv; linarith)).1
  have hBout0 : 0 ≤ Bout := by nlinarith [sq_nonneg C]
  have hf' := mul_le_mul_of_nonneg_left hf hBout0
  have hrr : radius v ^ 2 ≤ 2 * radius v := by have h := radius_le_of_mem hv; nlinarith
  have hrr' := mul_le_mul_of_nonneg_left hrr (sq_nonneg C)
  nlinarith

lemma interior_of_small_radius {C : ℝ} {v : Fin 3 → E}
    (hc : ‖center v‖ < 1 / 2) (hr : radius v < 1 / 2)
    (hh : ‖displacement v‖ ≤ 2 * C * radius v ^ 2)
    (hsmall : 2 * C * radius v ^ 2 < 1 / 4) : ∀ j, ‖v j‖ < 3 / 4 := by
  intro j
  have hend := norm_endpoint_le v
  have hz := norm_third_le v
  fin_cases j <;> dsimp <;> linarith

lemma localMax_of_maximum {w B : E → ℝ} {v : Fin 3 → E}
    (hv : ∀ j, ‖v j‖ < 3 / 4) (hr : 0 < radius v)
    (hmax : ∀ v' ∈ tripleBall, 0 < radius v' → objective w B v' ≤ objective w B v) :
    IsLocalMax (objective w B) v := by
  have hnear (j : Fin 3) : ∀ᶠ v' : Fin 3 → E in 𝓝 v, ‖v' j‖ < 3 / 4 :=
    (isOpen_lt (continuous_apply j |>.norm) continuous_const).mem_nhds (hv j)
  have hnear' : ∀ᶠ v' : Fin 3 → E in 𝓝 v, ∀ j, ‖v' j‖ < 3 / 4 :=
    Filter.eventually_all.mpr hnear
  have hrnear : ∀ᶠ v' in 𝓝 v, 0 < radius v' :=
    (isOpen_lt continuous_const continuous_radius).mem_nhds hr
  filter_upwards [hnear', hrnear] with v' hv' hr'
  exact hmax v' (fun j => (hv' j).le) hr'

lemma positive_witness {w B : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hB : ∀ x, ‖x‖ ≤ 1 / 4 → B x = δ / 2)
    {x y : E} (hx : ‖x‖ < 1 / 4) (hy : ‖y‖ < 1 / 4) (hxy : x ≠ y)
    (hdef : δ * ‖x - y‖ < w x + w y - 2 * w ((1 / 2 : ℝ) • (x + y))) :
    ∃ v ∈ tripleBall, 0 < radius v ∧ 0 < objective w B v := by
  let c := (1 / 2 : ℝ) • (x + y)
  have hc : ‖c‖ ≤ 1 / 4 := by
    dsimp [c]
    rw [norm_smul]
    norm_num
    have h := norm_add_le x y
    linarith
  let v : Fin 3 → E := ![x, y, c]
  have hv : v ∈ tripleBall := by
    intro j
    fin_cases j
    · change ‖x‖ ≤ 3 / 4
      linarith
    · change ‖y‖ ≤ 3 / 4
      linarith
    · change ‖c‖ ≤ 3 / 4
      linarith
  have hr : 0 < radius v := by
    simpa [radius, v] using norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  refine ⟨v, hv, hr, ?_⟩
  have hcen : center v = c := by simp [center, v, c]
  have hdisp : displacement v = 0 := by simp [displacement, hcen, v]
  have hf := (profile_bounds hr.le (by have h := radius_le_of_mem hv; linarith)).2
  have hb := hB c hc
  have hf' := mul_le_mul_of_nonneg_left hf (by linarith : 0 ≤ δ / 2)
  dsimp only [objective, penalty]
  rw [hcen, hdisp, hb]
  simp only [norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, add_zero]
  have hdef' : δ * radius v < w (v 0) + w (v 1) - 2 * w (v 2) := by
    simpa [v, radius, c] using hdef
  nlinarith

/-- The localization part of Proposition 2.5, with an arbitrary small separation threshold. -/
lemma localized_maximum [ProperSpace E] {C δ Bout : ℝ} {B : E → ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (hBc : Continuous B)
    (hBlower : ∀ x, δ / 2 ≤ B x)
    (hBinner : ∀ x, ‖x‖ ≤ 1 / 4 → B x = δ / 2)
    (hBout : 2 * (C + 2 * C ^ 2) < Bout)
    (hBouter : ∀ x, 1 / 2 ≤ ‖x‖ → B x = Bout)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ w : E → ℝ,
      ContinuousOn w (closedBall (0 : E) (3 / 4)) →
      (∀ x, ‖x‖ ≤ 3 / 4 → ∀ y, ‖y‖ ≤ 3 / 4 → |w x - w y| ≤ C * ‖x - y‖) →
      (∀ x, ‖x‖ ≤ 3 / 4 → |w x| ≤ ε) →
      (∃ x y : E, ‖x‖ < 1 / 4 ∧ ‖y‖ < 1 / 4 ∧ x ≠ y ∧
        δ * ‖x - y‖ < w x + w y - 2 * w ((1 / 2 : ℝ) • (x + y))) →
      ∃ v : Fin 3 → E, (∀ j, ‖v j‖ < 3 / 4) ∧ ‖center v‖ < 1 / 2 ∧ 0 < radius v ∧ radius v < ρ ∧
        ‖displacement v‖ ≤ 2 * C * radius v ^ 2 ∧ IsLocalMax (objective w B) v := by
  let t := min ρ (min (1 / 4) (1 / (16 * (C + 1))))
  have ht : 0 < t := lt_min hρ (lt_min (by norm_num) (by positivity))
  refine ⟨δ * t / 32, by positivity, ?_⟩
  intro w hwc hwl hwf hwpos
  obtain ⟨x, y, hx, hy, hxy, hdef⟩ := hwpos
  obtain ⟨v, hv, hr, hp, hmax⟩ := exists_positive_maximum hC hwl hwc hBc
    (fun x => (show 0 ≤ δ / 2 by positivity).trans (hBlower x))
    (positive_witness hδ hBinner hx hy hxy hdef)
  have hrt : radius v < t / 2 := by
    have h := positive_radius_bound hδ hwf hBlower hv hp
    convert h using 1 <;> field_simp <;> ring
  have hrt' : radius v < t := by linarith
  have hrρ : radius v < ρ := hrt'.trans_le (min_le_left _ _)
  have hr4 : radius v < 1 / 4 := hrt'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrden : radius v < 1 / (16 * (C + 1)) :=
    hrt'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : 2 * C * radius v ^ 2 < 1 / 4 := by
    have hden := (lt_div_iff₀ (by positivity : 0 < 16 * (C + 1))).mp hrden
    have hsq : radius v ^ 2 ≤ radius v := by nlinarith
    have hsq' := mul_le_mul_of_nonneg_left hsq hC
    nlinarith
  have hh := maximizing_displacement_bound hC hwl hv hr hmax
  have hc := maximizing_center_bound hC hwl hBout hBouter hv hr hp
  have hi := interior_of_small_radius hc (by linarith) hh hsmall
  exact ⟨v, hi, hc, hr, hrρ, hh, localMax_of_maximum hi hr hmax⟩

end Submission.Obl.iharm_three_point_localization
