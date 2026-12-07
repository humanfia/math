import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.PowerStable
import Submission.Seed.Mandelbar.Basic

/-!
# Uniqueness of the dynamically normalized parameter coordinate

An exterior homeomorphism normalized only at infinity could relabel parameter
rays. Matching the critical orbit with the antiholomorphic squaring model
eliminates that ambiguity. This file proves uniqueness from precisely those
two normalizations, without assuming differentiability in the parameter.
-/

open Set Filter Topology Function Complex
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

theorem antiholomorphic_square_even (w : ℂ) (n : ℕ) :
    (fun z : ℂ => (starRingEnd ℂ z) ^ 2)^[2 * n] w = w ^ (4 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 + 2 * n by omega, iterate_add_apply, ih]
    simp only [iterate_succ_apply', iterate_zero_apply, map_pow, starRingEnd_self_apply]
    rw [show (4 : ℕ) ^ (n + 1) = 4 ^ n * 4 by exact pow_succ _ _, pow_mul]
    ring

theorem isPreconnected_exterior_unit_disk : IsPreconnected {w : ℂ | 1 < ‖w‖} := by
  have he : Complex.exp '' {z : ℂ | 0 < z.re} = {w : ℂ | 1 < ‖w‖} := by
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      simpa only [mem_ofPred_eq, Complex.norm_exp, Real.one_lt_exp_iff] using hz
    · intro w hw
      have hw0 : w ≠ 0 := by
        intro he
        norm_num [he] at hw
      refine ⟨Complex.log w, ?_, Complex.exp_log hw0⟩
      show 0 < (Complex.log w).re
      rw [Complex.log_re]
      exact Real.log_pos hw
  rw [← he]
  exact (convex_halfSpace_re_gt 0).isPreconnected.image _
    Complex.continuous_exp.continuousOn

/-- Two parameter uniformizations with the same critical-orbit asymptotics
and normalization at infinity agree throughout the Mandelbar exterior. -/
theorem parameter_coordinate_unique (P Q : OpenPartialHomeomorph ℂ ℂ)
    (hPsource : P.source = Mandelbarᶜ) (hQsource : Q.source = Mandelbarᶜ)
    (hPtarget : P.target = {w : ℂ | 1 < ‖w‖})
    (hQtarget : Q.target = {w : ℂ | 1 < ‖w‖})
    (hPinfty : Tendsto (fun c => P c / c) (cocompact ℂ) (𝓝 1))
    (hQinfty : Tendsto (fun c => Q c / c) (cocompact ℂ) (𝓝 1))
    (hPdyn : ∀ c ∈ P.source, Tendsto
      (fun n : ℕ => (Tantibar c)^[n] c /
        (fun w : ℂ => (starRingEnd ℂ w) ^ 2)^[n] (P c)) atTop (𝓝 1))
    (hQdyn : ∀ c ∈ Q.source, Tendsto
      (fun n : ℕ => (Tantibar c)^[n] c /
        (fun w : ℂ => (starRingEnd ℂ w) ^ 2)^[n] (Q c)) atTop (𝓝 1)) :
    EqOn P Q Mandelbarᶜ := by
  have hconn : IsPreconnected P.source := by
    rw [← P.symm_image_target_eq_source]
    apply IsPreconnected.image _ _ P.continuousOn_symm
    simpa only [hPtarget] using isPreconnected_exterior_unit_disk
  have hne (b : OpenPartialHomeomorph ℂ ℂ)
      (ht : b.target = {w : ℂ | 1 < ‖w‖}) (c : ℂ) (hc : c ∈ b.source) : b c ≠ 0 := by
    have hbc := b.map_source hc
    rw [ht] at hbc
    intro he
    norm_num [he] at hbc
  apply normalized_coordinate_eqOn (hPsource ▸ hconn)
    Submission.Seed.Mandelbar.isCompact_mandelbar.compl_mem_cocompact
    (hPsource ▸ P.continuousOn) (hQsource ▸ Q.continuousOn)
    (fun c hc => hne Q hQtarget c (hQsource.symm ▸ hc)) hPinfty hQinfty
  intro c hc
  have hcP : c ∈ P.source := hPsource.symm ▸ hc
  have hcQ : c ∈ Q.source := hQsource.symm ▸ hc
  have hsub : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    apply tendsto_atTop_mono (fun n => show n ≤ 2 * n by omega) tendsto_id
  apply power_four_ratio_tendsto_one (hne P hPtarget c hcP) (hne Q hQtarget c hcQ)
    (a := fun n => (Tantibar c)^[2 * n] c)
  · simpa only [Function.comp_def, antiholomorphic_square_even] using (hPdyn c hcP).comp hsub
  · simpa only [Function.comp_def, antiholomorphic_square_even] using (hQdyn c hcQ).comp hsub

end Submission.Obl.attachment_periodic_access_height
