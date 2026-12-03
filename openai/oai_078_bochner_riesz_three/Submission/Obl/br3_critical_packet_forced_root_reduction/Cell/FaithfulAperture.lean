import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LineCaps
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.LocalPrepared

/-!
# The faithful aperture of a line cell (paper, Section 11, "a faithful aperture")

In a local packet system (the local system of one geometric localizer of a cut,
duration `t`, root time `1/2`), the *line cell* of a root atom at an endpoint time box
records the box and both columns of the atom's straight line at that box centre:
velocity at mesh `ε^(u-h)` and transported position at mesh `ε^(u-h+t')`, where
`u = (H_P - t)/2` and `t' = t + log 2/ℓ`. The *faithful aperture* of a line cell is the
rectangle pair centred at the cell centre with half-widths `ε^(u-h)` and `ε^(u-h+t')`
at the box centre. It contains the line of every atom of that cell, so positive
transport applies to every law supported on atoms and the faithful apertures of their
own line cells. Distinct box centres are at least `ε^t/2 = ε^(t')` apart.
-/

open scoped BigOperators

namespace Submission.Obl.br3_critical_packet_forced_root_reduction

namespace PacketSystem

open Submission.Obl.br3_packet_preliminary_rate
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut
open Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

/-- Distinct box centres are at least half the natural box length apart. -/
theorem half_rpow_le_abs_boxCenter_sub (S : PacketSystem) (hε : 0 < S.ε) (hε1 : S.ε < 1)
    (ht : 0 ≤ S.t) {k l : ℤ} (hkl : k ≠ l) :
    S.ε ^ S.t / 2 ≤ |S.boxCenter k - S.boxCenter l| := by
  have hN : (0 : ℝ) < 2 ^ S.nt := by positivity
  have hlog : 0 ≤ S.t * Real.logb 2 (1 / S.ε) := by
    apply mul_nonneg ht
    apply Real.logb_nonneg (by norm_num)
    rw [one_div, one_le_inv₀ hε]; exact hε1.le
  have hceil : (S.nt : ℝ) < S.t * Real.logb 2 (1 / S.ε) + 1 := Nat.ceil_lt_add_one hlog
  have hpow : (2 : ℝ) ^ S.nt < 2 * (1 / S.ε) ^ S.t := by
    have h1 : (2 : ℝ) ^ (S.nt : ℝ) < (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε) + 1) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hceil
    have e : (2 : ℝ) ^ (S.t * Real.logb 2 (1 / S.ε)) = (1 / S.ε) ^ S.t := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_one, e] at h1
    linarith
  have hεt : S.ε ^ S.t / 2 ≤ 1 / 2 ^ S.nt := by
    rw [div_le_div_iff₀ (by norm_num) hN, one_mul]
    have hinv : S.ε ^ S.t * (1 / S.ε) ^ S.t = 1 := by
      rw [← Real.mul_rpow hε.le (by positivity)]
      field_simp
      simp
    nlinarith [Real.rpow_pos_of_pos hε S.t]
  have hdiff : |S.boxCenter k - S.boxCenter l| = |(k : ℝ) - l| / 2 ^ S.nt := by
    unfold Submission.Obl.br3_packet_preliminary_rate.PacketSystem.boxCenter
    rw [← sub_div, abs_div, abs_of_pos hN]
    congr 1
    ring_nf
  rw [hdiff]
  have hone : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    have : (1 : ℤ) ≤ |k - l| := Int.one_le_abs (sub_ne_zero.mpr hkl)
    exact_mod_cast this
  calc S.ε ^ S.t / 2 ≤ 1 / 2 ^ S.nt := hεt
    _ ≤ |(k : ℝ) - l| / 2 ^ S.nt := div_le_div_of_nonneg_right hone hN.le

/-- The endpoint depth `u = (H_P - t)/2`. -/
noncomputable def endDepth (S : PacketSystem) : ℝ := (S.HP - S.t) / 2

/-- The duration used for positive transport: `t + log 2/ℓ`. -/
noncomputable def ptDuration (S : PacketSystem) : ℝ := S.t + Real.log 2 / S.ℓ

/-- The velocity mesh of line cells. -/
noncomputable def meshV (S : PacketSystem) (h : ℝ) : ℝ := S.ε ^ (endDepth S - h)

/-- The position mesh of line cells. -/
noncomputable def meshX (S : PacketSystem) (h : ℝ) : ℝ := S.ε ^ (endDepth S - h + ptDuration S)

/-- The transported position of a root atom at the centre of box `k`. -/
noncomputable def transported (S : PacketSystem) (i : Fin S.n) (k : ℤ) : E2 :=
  S.X i + (S.boxCenter k - 1 / 2) • S.V i

/-- The line cell of an atom at a box. -/
abbrev LineCell := ℤ × (ℤ × ℤ) × (ℤ × ℤ)

noncomputable def lineCell (S : PacketSystem) (h : ℝ) (i : Fin S.n) (k : ℤ) : LineCell :=
  (k, (⌊S.V i 0 / meshV S h⌋, ⌊S.V i 1 / meshV S h⌋),
    (⌊transported S i k 0 / meshX S h⌋, ⌊transported S i k 1 / meshX S h⌋))

/-- The velocity centre of a line cell. -/
noncomputable def cellVelocity (S : PacketSystem) (h : ℝ) (F : LineCell) : E2 :=
  mk2 (meshV S h * ((F.2.1.1 : ℝ) + 1 / 2)) (meshV S h * ((F.2.1.2 : ℝ) + 1 / 2))

/-- The position centre of a line cell (at its box centre). -/
noncomputable def cellPosition (S : PacketSystem) (h : ℝ) (F : LineCell) : E2 :=
  mk2 (meshX S h * ((F.2.2.1 : ℝ) + 1 / 2)) (meshX S h * ((F.2.2.2 : ℝ) + 1 / 2))

theorem abs_sub_floor_centre_le {m x : ℝ} (hm : 0 < m) :
    |x - m * ((⌊x / m⌋ : ℝ) + 1 / 2)| ≤ m / 2 := by
  have h1 := Int.floor_le (x / m)
  have h2 := Int.lt_floor_add_one (x / m)
  have e : m * (x / m) = x := by field_simp
  rw [abs_le]
  constructor <;> nlinarith

/-- **Faithfulness.** The line of an atom lies in the faithful aperture of its own line
cell, in the complex rectangle convention of positive transport. -/
theorem line_mem_faithful (S : PacketSystem) (hε : 0 < S.ε) (h : ℝ) (i : Fin S.n) (k : ℤ) :
    Submission.Lib.BR3Transport.InRectangle (lineV S.V i)
        (planeComplex (cellVelocity S h (lineCell S h i k))) 1
        (S.ε ^ (endDepth S - h)) (S.ε ^ (endDepth S - h)) ∧
      Submission.Lib.BR3Transport.InRectangle (lineA S.V S.X i + S.boxCenter k • lineV S.V i)
        (planeComplex (cellPosition S h (lineCell S h i k))) 1
        (S.ε ^ (endDepth S - h + ptDuration S)) (S.ε ^ (endDepth S - h + ptDuration S)) := by
  have hv : 0 < meshV S h := Real.rpow_pos_of_pos hε _
  have hx : 0 < meshX S h := Real.rpow_pos_of_pos hε _
  have hlin := lineA_add_smul S.V S.X i (S.boxCenter k)
  rw [hlin]
  unfold Submission.Lib.BR3Transport.InRectangle
  simp only [mul_one, ← map_sub, planeComplex_re, planeComplex_im, PiLp.sub_apply,
    cellVelocity, cellPosition, lineCell, lineV, mk2_zero, mk2_one]
  have hv' := hv
  have hx' := hx
  unfold meshV at hv'
  unfold meshX at hx'
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (abs_sub_floor_centre_le hv).trans (by unfold meshV; linarith)
  · exact (abs_sub_floor_centre_le hv).trans (by unfold meshV; linarith)
  · exact (abs_sub_floor_centre_le hx).trans (by unfold meshX; linarith)
  · exact (abs_sub_floor_centre_le hx).trans (by unfold meshX; linarith)

end PacketSystem

end Submission.Obl.br3_critical_packet_forced_root_reduction
