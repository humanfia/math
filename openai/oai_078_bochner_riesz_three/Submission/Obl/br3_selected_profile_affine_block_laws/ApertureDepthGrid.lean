/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ApertureDepthGrid.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, current commit b8e8179.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ApertureDepthGrid.lean. Written in this workspace by x0559 and the authors attributed below.
Original attributions retained below; relocated to o134 by x0483.
-/

/-
The finite geometry below extends MatchedGridObservation and MatchedGridGeometry,
adapted from this LOT tree, o040/x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
The label clock and normal depth stay v and m*v while the two aperture data depths b,a vary independently.
-/
import Submission.Obl.br3_selected_profile_affine_block_laws.MatchedGridObservation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset
open Submission.Lib.BR3Transport
open scoped Classical

variable {Ω : Type*} [Fintype Ω] {n : ℕ}

def physicalApertureDepths (b a v : ℝ) : Fin 4 → ℝ := ![b, b + v, a, a + v]
def physicalAperturePoint (b a v : ℝ) : Fin 5 → ℝ := Fin.snoc (physicalApertureDepths b a v) v

theorem physicalAperturePoint_eq_vec (b a v : ℝ) :
    physicalAperturePoint b a v = ![b, b + v, a, a + v, v] := by
  ext j
  fin_cases j <;> rfl

noncomputable abbrev ApertureDepthGridAlphabet (ρ m b a v : ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) :=
  ↑(univ.image (dataDepthGrid ρ (physicalApertureDepths b a v)
    (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)))) ×
    MatchedGridLabel ρ m v time normal

noncomputable def apertureDepthGridObservation (ρ m b a v : ℝ) (time normal : Ω → ℝ)
    (particle : Ω → Fin n) (V A : Fin n → ℂ) (ω : Ω) :
    ApertureDepthGridAlphabet ρ m b a v time normal particle V A :=
  (finiteGridTag (dataDepthGrid ρ (physicalApertureDepths b a v)
      (matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle))) ω,
    finiteGridTag (matchedLabelGrid ρ m v time normal) ω)

noncomputable def apertureDepthGridVelocityCenter (ρ m b a v : ℝ)
    (data : Fin 4 → ℤ) (label : Fin 2 → ℤ) : ℂ :=
  slopeFrameCenter (matchedLabelSlope ρ m v label)
    (dyadicGridCenter ρ (physicalApertureDepths b a v) data 0)
    (dyadicGridCenter ρ (physicalApertureDepths b a v) data 2)

noncomputable def apertureDepthGridPositionCenter (ρ m b a v : ℝ)
    (data : Fin 4 → ℤ) (label : Fin 2 → ℤ) : ℂ :=
  slopeFrameCenter (matchedLabelSlope ρ m v label)
    (dyadicGridCenter ρ (physicalApertureDepths b a v) data 1)
    (dyadicGridCenter ρ (physicalApertureDepths b a v) data 3)

lemma matchedPhysicalProfile_at_physicalAperture [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (ρ m b a v : ℝ) (time normal : Ω → ℝ) :
    matchedPhysicalProfile μ particle V A ρ m time normal (physicalAperturePoint b a v) =
      Submission.Lib.BR3PacketFinite.Information.mutualInformation μ particle
        (apertureDepthGridObservation ρ m b a v time normal particle V A) / Real.log (1 / ρ) := by
  unfold matchedPhysicalProfile finiteClockProfile physicalAperturePoint
  rw [depthTimeSplit_snoc]
  rfl

/-- The actual canonical matched observation lies in the physical caps
decoded from that observation, with one fixed factor eight enlargement.
The physical duration is the exact binary time depth. -/
theorem apertureDepthGridObservation_geometry {ρ m b a v : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hb : 0 ≤ b) (hba : b ≤ a) (hv : 0 ≤ v)
    (time normal : Ω → ℝ) (particle : Ω → Fin n) (V A : Fin n → ℂ)
    (hnormal : ∀ ω, |normal ω| ≤ 1) :
    let t := dyadicClockDepth ρ (parameterDepthLevel ρ v)
    let obs := apertureDepthGridObservation ρ m b a v time normal particle V A
    ∀ ω,
      InRectangle (V (particle ω))
          (apertureDepthGridVelocityCenter ρ m b a v (obs ω).1.val (obs ω).2.val)
          (slopeFrame (matchedLabelSlope ρ m v (obs ω).2.val)) (8 * ρ ^ b) (8 * ρ ^ (a)) ∧
      InRectangle (A (particle ω) +
          matchedGridTimeClock ρ v time (matchedGridTimeCode ρ m v time normal (obs ω).2) • V (particle ω))
          (apertureDepthGridPositionCenter ρ m b a v (obs ω).1.val (obs ω).2.val)
          (slopeFrame (matchedLabelSlope ρ m v (obs ω).2.val))
          (8 * ρ ^ (b + t)) (8 * ρ ^ (a + t)) := by
  dsimp only
  intro ω
  let t := dyadicClockDepth ρ (parameterDepthLevel ρ v)
  let c := scalarDepthRepresentative ρ v (time ω)
  let R := scalarDepthRepresentative ρ (m * v) (normal ω)
  let L := physicalApertureDepths b a v
  let data := matchedPrefixData ρ m v time normal (V ∘ particle) (A ∘ particle)
  let q := dataDepthGrid ρ L data ω
  let center := dyadicGridCenter ρ L q
  have hL (k : Fin 4) : 0 ≤ L k := by
    fin_cases k
    · exact hb
    · exact add_nonneg hb hv
    · exact hb.trans hba
    · exact add_nonneg (hb.trans hba) hv
  have hcoord (k : Fin 4) : |data ω k - center k| ≤ ρ ^ L k :=
    dyadicGridCenter_error hρ hρ1.le L hL data ω k
  have hX := hcoord 0
  have hY := hcoord 1
  have hW := hcoord 2
  have hZ := hcoord 3
  change |(V (particle ω)).re - center 0| ≤ ρ ^ b at hX
  change |(A (particle ω)).re + c * (V (particle ω)).re - center 1| ≤ ρ ^ (b + v) at hY
  change |(V (particle ω)).im - R * (V (particle ω)).re - center 2| ≤ ρ ^ (a) at hW
  change |(A (particle ω)).im + c * (V (particle ω)).im -
    R * ((A (particle ω)).re + c * (V (particle ω)).re) - center 3| ≤ ρ ^ (a + v) at hZ
  have hR : |R| ≤ 1 := by
    simpa only [Nat.cast_one] using scalarDepthRepresentative_abs_le_nat ρ (m * v) (normal ω) 1
      (by simpa only [Nat.cast_one] using hnormal ω)
  have hAB : ρ ^ (a) ≤ ρ ^ b :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hba])
  have hABt : ρ ^ (a + t) ≤ ρ ^ (b + t) :=
    Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith only [hba])
  have hvel := slopeFrame_rectangle hR (Real.rpow_pos_of_pos hρ b).le
    (Real.rpow_pos_of_pos hρ (a)).le hAB hX hW
  have hclock := requested_width_le_twice_dyadicClockDepth hρ hρ1 hv
  have hYwidth : ρ ^ (b + v) ≤ 2 * ρ ^ (b + t) := by
    calc
      _ = ρ ^ b * ρ ^ v := Real.rpow_add hρ _ _
      _ ≤ ρ ^ b * (2 * ρ ^ t) := mul_le_mul_of_nonneg_left hclock (Real.rpow_pos_of_pos hρ b).le
      _ = _ := by rw [Real.rpow_add hρ b t]; ring
  have hZwidth : ρ ^ (a + v) ≤ 2 * ρ ^ (a + t) := by
    calc
      _ = ρ ^ (a) * ρ ^ v := Real.rpow_add hρ _ _
      _ ≤ ρ ^ (a) * (2 * ρ ^ t) :=
        mul_le_mul_of_nonneg_left hclock (Real.rpow_pos_of_pos hρ (a)).le
      _ = _ := by rw [Real.rpow_add hρ (a) t]; ring
  have hY' : |(A (particle ω) + c • V (particle ω)).re - center 1| ≤ 2 * ρ ^ (b + t) := by
    simpa only [Complex.add_re, Complex.smul_re, smul_eq_mul] using hY.trans hYwidth
  have hZ' : |(A (particle ω) + c • V (particle ω)).im -
      R * (A (particle ω) + c • V (particle ω)).re - center 3| ≤ 2 * ρ ^ (a + t) := by
    simpa only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] using hZ.trans hZwidth
  have hpos := slopeFrame_rectangle hR (by positivity : 0 ≤ 2 * ρ ^ (b + t))
    (by positivity : 0 ≤ 2 * ρ ^ (a + t))
    (mul_le_mul_of_nonneg_left hABt (by norm_num : (0 : ℝ) ≤ 2)) hY' hZ'
  change InRectangle (V (particle ω)) (slopeFrameCenter R (center 0) (center 2)) (slopeFrame R)
      (8 * ρ ^ b) (8 * ρ ^ (a)) ∧
    InRectangle (A (particle ω) + c • V (particle ω))
      (slopeFrameCenter R (center 1) (center 3)) (slopeFrame R)
      (8 * ρ ^ (b + t)) (8 * ρ ^ (a + t))
  refine ⟨⟨hvel.1.trans ?_, hvel.2.trans ?_⟩, ?_⟩
  · nlinarith only [Real.rpow_pos_of_pos hρ b]
  · nlinarith only [Real.rpow_pos_of_pos hρ (a)]
  · simpa only [← mul_assoc, show (4 : ℝ) * 2 = 8 by norm_num] using hpos

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
