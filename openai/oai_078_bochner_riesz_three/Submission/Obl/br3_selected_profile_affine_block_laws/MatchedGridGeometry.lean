/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/MatchedGridGeometry.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/MatchedGridGeometry.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/MatchedGridGeometry.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Submission.Lib.BR3Transport

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

/-- The actual canonical matched observation lies in the physical caps
decoded from that observation, with one fixed factor eight enlargement.
The physical duration is the exact binary time depth. -/
theorem matchedGridObservation_geometry {ρ m i v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hm : 0 ≤ m) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (hnormal : ∀ ω, |normal ω| ≤ 1) :
    let t := dyadicClockDepth ρ (parameterDepthLevel ρ v)
    let obs := matchedGridObservation ρ m i v time normal particle V A
    ∀ ω,
      InRectangle (V (particle ω))
          (matchedGridVelocityCenter ρ m i v (obs ω).1.val (obs ω).2.val)
          (slopeFrame (matchedLabelSlope ρ m v (obs ω).2.val)) (8 * ρ ^ i) (8 * ρ ^ (i + m * v)) ∧
      InRectangle (A (particle ω) +
          matchedGridTimeClock ρ v time (matchedGridTimeCode ρ m v time normal (obs ω).2) • V (particle ω))
          (matchedGridPositionCenter ρ m i v (obs ω).1.val (obs ω).2.val)
          (slopeFrame (matchedLabelSlope ρ m v (obs ω).2.val))
          (8 * ρ ^ (i + t)) (8 * ρ ^ (i + m * v + t)) := by
  dsimp only
  intro ω
  let t := dyadicClockDepth ρ (parameterDepthLevel ρ v)
  let c := scalarDepthRepresentative ρ v (time ω)
  let R := scalarDepthRepresentative ρ (m * v) (normal ω)
  let L := matchedApertureDepths m i v
  let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
  let q := dataDepthGrid ρ L data ω
  let center := dyadicGridCenter ρ L q
  have hmv : 0 ≤ m * v := mul_nonneg hm hv
  have hL (k : Fin 4) : 0 ≤ L k := by
    fin_cases k
    · change 0 ≤ i
      exact hi
    · change 0 ≤ i + v
      exact add_nonneg hi hv
    · change 0 ≤ i + m * v
      exact add_nonneg hi hmv
    · change 0 ≤ i + (1 + m) * v
      exact add_nonneg hi (mul_nonneg (by linarith only [hm]) hv)
  have hcoord (k : Fin 4) : |data ω k - center k| ≤ ρ ^ L k :=
    dyadicGridCenter_error hρ hρ1.le L hL data ω k
  have hX := hcoord 0
  have hY := hcoord 1
  have hW := hcoord 2
  have hZ := hcoord 3
  change |(V (particle ω)).re - center 0| ≤ ρ ^ i at hX
  change |(A (particle ω)).re + c * (V (particle ω)).re - center 1| ≤ ρ ^ (i + v) at hY
  change |(V (particle ω)).im - R * (V (particle ω)).re - center 2| ≤ ρ ^ (i + m * v) at hW
  change |(A (particle ω)).im + c * (V (particle ω)).im -
    R * ((A (particle ω)).re + c * (V (particle ω)).re) - center 3| ≤ ρ ^ (i + (1 + m) * v) at hZ
  have hR : |R| ≤ 1 := by
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * v) (normal ω) 1
      (by simpa only [Nat.cast_one] using hnormal ω)
  have hAB : ρ ^ (i + m * v) ≤ ρ ^ i :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hmv])
  have hABt : ρ ^ (i + m * v + t) ≤ ρ ^ (i + t) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hmv])
  have hvel := slopeFrame_rectangle hR (Real.rpow_pos_of_pos hρ i).le
    (Real.rpow_pos_of_pos hρ (i + m * v)).le hAB hX hW
  have hclock := requested_width_le_twice_dyadicClockDepth hρ hρ1 hv
  have hYwidth : ρ ^ (i + v) ≤ 2 * ρ ^ (i + t) := by
    calc
      _ = ρ ^ i * ρ ^ v := Real.rpow_add hρ _ _
      _ ≤ ρ ^ i * (2 * ρ ^ t) := mul_le_mul_of_nonneg_left hclock (Real.rpow_pos_of_pos hρ i).le
      _ = _ := by rw [Real.rpow_add hρ i t]; ring
  have hZwidth : ρ ^ (i + (1 + m) * v) ≤ 2 * ρ ^ (i + m * v + t) := by
    calc
      _ = ρ ^ (i + m * v) * ρ ^ v := by rw [← Real.rpow_add hρ]; congr 1; ring
      _ ≤ ρ ^ (i + m * v) * (2 * ρ ^ t) :=
        mul_le_mul_of_nonneg_left hclock (Real.rpow_pos_of_pos hρ (i + m * v)).le
      _ = _ := by rw [Real.rpow_add hρ (i + m * v) t]; ring
  have hY' : |(A (particle ω) + c • V (particle ω)).re - center 1| ≤ 2 * ρ ^ (i + t) := by
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using hY.trans hYwidth
  have hZ' : |(A (particle ω) + c • V (particle ω)).im -
      R * (A (particle ω) + c • V (particle ω)).re - center 3| ≤ 2 * ρ ^ (i + m * v + t) := by
    simpa only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] using hZ.trans hZwidth
  have hpos := slopeFrame_rectangle hR (by positivity : 0 ≤ 2 * ρ ^ (i + t))
    (by positivity : 0 ≤ 2 * ρ ^ (i + m * v + t))
    (mul_le_mul_of_nonneg_left hABt (by norm_num : (0 : ℝ) ≤ 2)) hY' hZ'
  change InRectangle (V (particle ω)) (slopeFrameCenter R (center 0) (center 2)) (slopeFrame R)
      (8 * ρ ^ i) (8 * ρ ^ (i + m * v)) ∧
    InRectangle (A (particle ω) + c • V (particle ω))
      (slopeFrameCenter R (center 1) (center 3)) (slopeFrame R)
      (8 * ρ ^ (i + t)) (8 * ρ ^ (i + m * v + t))
  refine ⟨⟨hvel.1.trans ?_, hvel.2.trans ?_⟩, ?_⟩
  · nlinarith only [Real.rpow_pos_of_pos hρ i]
  · nlinarith only [Real.rpow_pos_of_pos hρ (i + m * v)]
  · simpa only [← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using hpos

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
