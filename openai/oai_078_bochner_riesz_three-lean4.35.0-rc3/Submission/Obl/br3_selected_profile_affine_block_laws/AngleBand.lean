/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/AngleBand.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o059, branch x0501, commit c62f226.
Source: Submission/Obl/br3_positive_aspect_rate_improvement/AngleBand.lean. Written in this workspace by x0501; original attributions retained below.
Relocated to o134 by x0483; imports and namespace changed to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CommonObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.IntersectionObservations
import Submission.Obl.br3_selected_profile_affine_block_laws.CoherenceInformation

/-!
Finite same-time orientation coherence on one angular band. The common and
intersection labels are the actual observations constructed in the imported
modules. The input score estimates refer to precisely these observations,
under precisely the current law.
-/

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information

structure SameTimePair (ρ b e t : ℝ) (Ω : Type*) [Fintype Ω] where
  particleCount : ℕ
  leftCount : ℕ
  rightCount : ℕ
  timeCount : ℕ
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  prob : ∑ ω, p ω = 1
  particle : Ω → Fin particleCount
  left : Ω → Fin leftCount
  right : Ω → Fin rightCount
  time : Ω → Fin timeCount
  leftTime : Fin leftCount → Fin timeCount
  rightTime : Fin rightCount → Fin timeCount
  leftFrame : Fin leftCount → ℂ
  rightFrame : Fin rightCount → ℂ
  leftV : Fin leftCount → ℂ
  leftX : Fin leftCount → ℂ
  rightV : Fin rightCount → ℂ
  rightX : Fin rightCount → ℂ
  V : Ω → ℂ
  X : Ω → ℂ
  left_unit : ∀ j, ‖leftFrame j‖ = 1
  right_unit : ∀ j, ‖rightFrame j‖ = 1
  times : ∀ ω, 0 < p ω →
    time ω = leftTime (left ω) ∧ time ω = rightTime (right ω)
  compat : ∀ ω, 0 < p ω →
    InRectangle (V ω) (leftV (left ω)) (leftFrame (left ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
    InRectangle (X ω) (leftX (left ω)) (leftFrame (left ω))
      (ρ ^ b * ρ ^ t) (ρ ^ (b + e) * ρ ^ t) ∧
    InRectangle (V ω) (rightV (right ω)) (rightFrame (right ω)) (ρ ^ b) (ρ ^ (b + e)) ∧
    InRectangle (X ω) (rightX (right ω)) (rightFrame (right ω))
      (ρ ^ b * ρ ^ t) (ρ ^ (b + e) * ρ ^ t)

namespace SameTimePair

variable {ρ b e t : ℝ} {Ω : Type*} [Fintype Ω]

abbrev CommonAlphabet (F : SameTimePair ρ b e t Ω) (d : ℝ) :=
  CommonObservations.Label (ρ ^ b) (ρ ^ d) (ρ ^ t)
    F.leftFrame F.left F.time F.V F.X

noncomputable def common (F : SameTimePair ρ b e t Ω) (d : ℝ) : Ω → F.CommonAlphabet d :=
  CommonObservations.obs (ρ ^ b) (ρ ^ d) (ρ ^ t)
    F.leftFrame F.left F.time F.V F.X

abbrev IntersectionAlphabet (F : SameTimePair ρ b e t Ω) (d ξ : ℝ) :=
  IntersectionObservations.Label (ρ ^ (b + e)) (ρ ^ (d + ξ)) (ρ ^ t)
    F.leftFrame F.left F.right F.V F.X

noncomputable def intersection (F : SameTimePair ρ b e t Ω) (d ξ : ℝ) :
    Ω → F.IntersectionAlphabet d ξ :=
  IntersectionObservations.obs (ρ ^ (b + e)) (ρ ^ (d + ξ)) (ρ ^ t)
    F.leftFrame F.left F.right F.V F.X

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

noncomputable def score {A : Type*} [MeasurableSpace A]
    (F : SameTimePair ρ b e t Ω) (weight : ℝ) (G : Ω → A) : ℝ :=
  CoherenceInformation.score (tableMeasure F.p) (Real.log (1 / ρ)) weight F.particle G F.time

theorem common_left_entropy (F : SameTimePair ρ b e t Ω) {d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e) :
    conditional (tableMeasure F.p) (F.common d) F.left ≤ Real.log (242 * 101 ^ 4 : ℕ) := by
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  have hminor : ρ ^ (b + e) ≤ ρ ^ b * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  apply CommonObservations.conditional_entropy_le
    (Real.rpow_pos_of_pos hρ b) hs
    hs1
    (Real.rpow_pos_of_pos hρ t) (Real.rpow_pos_of_pos hρ (b + e)).le hminor
    F.leftFrame F.left_unit F.left F.time F.V F.X F.p F.nonneg F.prob
    F.left F.leftTime F.leftFrame F.leftV F.leftX F.left_unit
  intro ω hω
  refine ⟨(F.times ω hω).1, ?_, (F.compat ω hω).1, (F.compat ω hω).2.1⟩
  have hself : (F.leftFrame (F.left ω) * star (F.leftFrame (F.left ω))).im = 0 := by
    simp [Complex.star_def, Complex.mul_conj', F.left_unit]
  rw [hself, abs_zero]
  positivity

theorem common_right_entropy (F : SameTimePair ρ b e t Ω) {d : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (hangle : ∀ ω, 0 < F.p ω →
      |(F.rightFrame (F.right ω) * star (F.leftFrame (F.left ω))).im| ≤ ρ ^ d) :
    conditional (tableMeasure F.p) (F.common d) F.right ≤ Real.log (242 * 101 ^ 4 : ℕ) := by
  have hs : 0 < ρ ^ d := Real.rpow_pos_of_pos hρ d
  have hs1 : ρ ^ d ≤ 1 := Real.rpow_le_one hρ.le hρ1.le hd
  have hminor : ρ ^ (b + e) ≤ ρ ^ b * ρ ^ d := by
    rw [← Real.rpow_add hρ]
    exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith)
  apply CommonObservations.conditional_entropy_le
    (Real.rpow_pos_of_pos hρ b) hs hs1
    (Real.rpow_pos_of_pos hρ t) (Real.rpow_pos_of_pos hρ (b + e)).le hminor
    F.leftFrame F.left_unit F.left F.time F.V F.X F.p F.nonneg F.prob
    F.right F.rightTime F.rightFrame F.rightV F.rightX F.right_unit
  intro ω hω
  exact ⟨(F.times ω hω).2, (hangle ω hω).trans (by nlinarith only [hs]),
    (F.compat ω hω).2.2.1, (F.compat ω hω).2.2.2⟩

theorem intersection_entropy (F : SameTimePair ρ b e t Ω) {d ξ : ℝ}
    (hρ : 0 < ρ)
    (hangle : ∀ ω, 0 < F.p ω →
      ρ ^ (d + ξ) ≤ |(F.rightFrame (F.right ω) / F.leftFrame (F.left ω)).im|) :
    conditional (tableMeasure F.p) (F.intersection d ξ) (fun ω => (F.left ω, F.right ω)) ≤
      Real.log (11 ^ 4 : ℕ) := by
  exact IntersectionObservations.conditional_entropy_le
    (Real.rpow_pos_of_pos hρ (b + e)) (Real.rpow_pos_of_pos hρ (d + ξ))
    (Real.rpow_pos_of_pos hρ t) F.leftFrame F.left_unit
    F.rightFrame F.rightV F.rightX F.right_unit F.leftV F.leftX
    F.left F.right F.V F.X F.p F.nonneg F.prob F.compat hangle

/-- The finite orientation estimate on one band. Here `H` can be the
current root level plus the universal duration rate. -/
theorem angle_band_defect (F : SameTimePair ρ b e t Ω)
    {γ d ξ H ηleft ηright κcommon κintersection error : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hd : 0 ≤ d) (hde : d ≤ e)
    (hupper : ∀ ω, 0 < F.p ω →
      |(F.rightFrame (F.right ω) * star (F.leftFrame (F.left ω))).im| ≤ ρ ^ d)
    (hlower : ∀ ω, 0 < F.p ω →
      ρ ^ (d + ξ) ≤ |(F.rightFrame (F.right ω) / F.leftFrame (F.left ω)).im|)
    (hdependence : information (tableMeasure F.p) F.left F.right F.particle ≤
      conditional (tableMeasure F.p) F.time F.particle + error)
    (hleft : H - ηleft ≤ F.score (apertureWeight γ b (b + e)) F.left)
    (hright : H - ηright ≤ F.score (apertureWeight γ b (b + e)) F.right)
    (hcommon : F.score (apertureWeight γ b (b + d)) (F.common d) ≤ H + κcommon)
    (hintersection : F.score (apertureWeight γ (b + e - d - ξ) (b + e))
      (F.intersection d ξ) ≤ H + κintersection) :
    2 * γ * (e - d) ≤ ηleft + ηright + κcommon + κintersection + (1 + γ) * ξ +
      (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) /
        Real.log (1 / ρ) := by
  have := tableMeasure_probability F.p F.nonneg F.prob
  have hell : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ).mpr hρ1)
  have htime := CoherenceInformation.conditional_time_le_common (tableMeasure F.p)
    F.particle F.time (F.common d) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete (fun q => q.val.1) (fun _ => rfl)
  have hdep : information (tableMeasure F.p) F.left F.right F.particle ≤
      conditional (tableMeasure F.p) (F.common d) F.particle + error := by
    linarith
  have hgain := CoherenceInformation.weight_gain_le_defects (tableMeasure F.p) hell
    F.particle F.left F.right (F.common d) (F.intersection d ξ) F.time
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete
    (apertureWeight γ b (b + e)) (apertureWeight γ b (b + e))
    (apertureWeight γ b (b + d)) (apertureWeight γ (b + e - d - ξ) (b + e))
    error hdep hleft hright hcommon hintersection
  have hl := F.common_left_entropy hρ hρ1 hd hde
  have hr := F.common_right_entropy hρ hρ1 hd hde hupper
  have hi := F.intersection_entropy hρ hlower
  have hcost : (conditional (tableMeasure F.p) (F.intersection d ξ)
      (fun ω => (F.left ω, F.right ω)) + conditional (tableMeasure F.p) (F.common d) F.left +
      conditional (tableMeasure F.p) (F.common d) F.right + error) / Real.log (1 / ρ) ≤
      (Real.log (11 ^ 4 : ℕ) + 2 * Real.log (242 * 101 ^ 4 : ℕ) + error) /
        Real.log (1 / ρ) :=
    div_le_div_of_nonneg_right (by linarith only [hl, hr, hi]) hell.le
  have hweight : apertureWeight γ (b + e - d - ξ) (b + e) + apertureWeight γ b (b + d) -
      apertureWeight γ b (b + e) - apertureWeight γ b (b + e) =
      2 * γ * (e - d) - (1 + γ) * ξ := by unfold apertureWeight; ring
  rw [hweight] at hgain
  linarith only [hgain, hcost]

end SameTimePair

end Submission.Obl.br3_selected_profile_affine_block_laws
