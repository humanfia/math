import Submission.Obl.br3_isotropic_uniform_rate_gap.StepOne
import Submission.Obl.br3_isotropic_uniform_rate_gap.Heavy

/-!
# Heavy velocity cells carry little mass in a near-saturated table

If the heavy part (velocity cell of conditional mass at least `η` given a fine
observation of the column) has mass `m_Y > 0`, it is itself a near-saturated table
(`near_saturated_part`), its velocity has entropy at most `log (1/η)` given the column
(`heavy_condEnt_le`), and Step 1 (`velocity_spread`) bounds that entropy below.  The
resulting inequality forces `m_Y` to be small.
-/

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport Submission.Obl.br3_fixed_shape_cap_standardization
open Obs

theorem heavy_mass_bound {γ β κ ε h D d η : ℝ} {n m : ℕ} {p : Fin n → Fin m → ℝ}
    {V A₀ : Fin n → ℂ} {c : Fin m → ℝ} {r z w : Fin m → ℂ} {κo : Type*} [DecidableEq κo]
    (hε : 0 < ε) (hε1 : ε < 1) (hd : 0 < d) (hd2 : d ≤ 1 / 2) (hη : 0 < η)
    (hT : ZeroTable ε γ h p V A₀ c r z w) (hU : UnivAt γ β κ ε)
    (hS : (h + β - D) * Real.log (1 / ε) ≤ tabScore p c) (O' : Fin m → κo)
    (hm : 0 < fiberMass (lawOf p)
      (heavyLabel (lawOf p) (fun x => O' x.2) (fun x => gridIndex (ε ^ d) (V x.1)) η) true) :
    β * d * Real.log (1 / ε) ≤
      Real.log (1 / fiberMass (lawOf p)
          (heavyLabel (lawOf p) (fun x => O' x.2) (fun x => gridIndex (ε ^ d) (V x.1)) η)
          true) +
        ((D + κ) * Real.log (1 / ε) + 4) /
          fiberMass (lawOf p)
            (heavyLabel (lawOf p) (fun x => O' x.2) (fun x => gridIndex (ε ^ d) (V x.1)) η)
            true + 10 + Real.log (1 / η) := by
  set Y := heavyLabel (lawOf p) (fun x => O' x.2) (fun x => gridIndex (ε ^ d) (V x.1)) η
    with hY
  set mY := fiberMass (lawOf p) Y true with hmY
  have hl : 0 < Real.log (1 / ε) := Real.log_pos ((one_lt_div hε).mpr hε1)
  have hP : ∀ x, 0 ≤ lawOf p x := fun x => hT.1 x.1 x.2
  -- the heavy part is a near-saturated zero-aspect table
  have hTY := partTable_zero hε hε1 hT Y true hm
  have hSY := near_saturated_part hε hε1 hT hU hS Y hm
  set hY' := h + Real.log (1 / mY) / Real.log (1 / ε) with hhY'
  set SY := tabScore (partTable p Y true) c with hSYdef
  -- its defect
  set DY := hY' + β - SY / Real.log (1 / ε) with hDY
  have hSY' : (hY' + β - DY) * Real.log (1 / ε) ≤ SY := by
    rw [hDY]
    have : (hY' + β - (hY' + β - SY / Real.log (1 / ε))) * Real.log (1 / ε) = SY := by
      field_simp
      ring
    rw [this]
  have hspread := velocity_spread hε hε1 hd hd2 hTY hU hSY'
  -- the heavy cells given the column are at most `1/η`
  have hheavy := heavy_condEnt_le hP Prod.snd (fun x : Fin n × Fin m => O' x.2)
    (fun x => gridIndex (ε ^ d) (V x.1)) (fun ω ω' h => by rw [h]) hη hm
  have hlaw : lawOf (partTable p Y true) = condLaw (lawOf p) Y true := lawOf_partTable p Y true
  rw [hlaw] at hspread
  -- combine
  have h1 : (β * d - DY - κ) * Real.log (1 / ε) - 10 ≤ Real.log (1 / η) := hspread.trans hheavy
  have h2 : DY * Real.log (1 / ε) = hY' * Real.log (1 / ε) + β * Real.log (1 / ε) - SY := by
    rw [hDY]; field_simp
  have h3 : hY' * Real.log (1 / ε) = h * Real.log (1 / ε) + Real.log (1 / mY) := by
    rw [hhY']; field_simp
  nlinarith [h1, h2, h3, hSY]

end Submission.Obl.br3_isotropic_uniform_rate_gap
