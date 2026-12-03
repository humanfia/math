import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CandidateProximity
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.GridRelativeCode
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Coordinates

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped Classical
open Submission.Lib.BR3PacketCut

theorem relativeShear_coords4 (lam : ℝ) (v x : E2) :
    FiniteCut.GridRelative.relativeShear lam (LocalStrip.coords4 v x) =
      LocalStrip.coords4 v (x + lam • v) := by
  funext a
  fin_cases a <;>
    simp [FiniteCut.GridRelative.relativeShear, LocalStrip.coords4,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- One bounded mark relates the nominal root cell to the actual outgoing
physical grid. Both shifts and offsets are fixed before the source array.
The physical grid may be coarser, and the contained-anchor shear is exact. -/
theorem exists_physical_source_grid_decoder {e Cn Cb r b u Cr clock : ℝ}
    (he : 0 < e) (hCn : 0 < Cn) (hCb : Cn ≤ Cb)
    (hclock : |clock - Cr| ≤ e ^ r)
    (V X : E2) (jnom jout : Fin 16) (off : Fin 4 → ℝ) :
    ∃ (code : E2 → E2 → Fin (7 ^ 4))
      (decode : (Fin 4 → ℤ) → Fin (7 ^ 4) → ℝ × (Fin 4 → ℤ)),
      ∀ v x,
        decode (LocalStrip.gridLabel (64 * Cn * e ^ (u - b)) jnom off
          (LocalStrip.coords4 v x)) (code v x) =
        (clock, complexColumnGrid (transportBufferWidth e Cb r u) jout
          (planeComplex (localVelocity (e ^ b) V v))
          (planeComplex (X + (e ^ r * e ^ b) • x +
            (clock - Cr) • localVelocity (e ^ b) V v))) := by
  have hCb0 : 0 < Cb := hCn.trans_le hCb
  have hsc : 0 < e ^ r := Real.rpow_pos_of_pos he _
  have hsv : 0 < e ^ b := Real.rpow_pos_of_pos he _
  let lam := (clock - Cr) / e ^ r
  let Xbase := X + (clock - Cr) • V
  let outoff := LocalStrip.coords4 (e ^ (-b) • V) (e ^ (-(r + b)) • Xbase)
  have hlam : |lam| ≤ 1 := by
    dsimp [lam]
    rw [abs_div, abs_of_pos hsc, div_le_one hsc]
    exact hclock
  have hw : 0 < 64 * Cn * e ^ (u - b) := by positivity
  have hww : 64 * Cn * e ^ (u - b) ≤ 64 * Cb * e ^ (u - b) := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCb (by norm_num))
      (Real.rpow_pos_of_pos he _).le
  obtain ⟨code, decode, menu, hdecode, _, _⟩ :=
    FiniteCut.GridRelative.exists_coarse_affine_shear_grid_decoder hw hww hlam
      jnom jout off outoff 0
  refine ⟨fun v x => code (LocalStrip.coords4 v x),
    fun p c => (clock, decode p c), ?_⟩
  intro v x
  apply congrArg (fun p : Fin 4 → ℤ => (clock, p))
  have hc := hdecode (LocalStrip.coords4 v x)
  simp only [Pi.zero_apply, add_zero, relativeShear_coords4] at hc
  change decode (LocalStrip.gridLabel (64 * Cn * e ^ (u - b)) jnom off
    (LocalStrip.coords4 v x)) (code (LocalStrip.coords4 v x)) =
    LocalStrip.gridLabel (64 * Cb * e ^ (u - b)) jout outoff
      (LocalStrip.coords4 v (x + lam • v)) at hc
  rw [hc, LocalStrip.gridLabel_nominal_pullback he hCb0 jout V Xbase v (x + lam • v)]
  have hcoef : (e ^ r * e ^ b) * lam = (clock - Cr) * e ^ b := by
    dsimp [lam]
    field_simp
  have hpos : Xbase + e ^ (r + b) • (x + lam • v) =
      X + (e ^ r * e ^ b) • x + (clock - Cr) • localVelocity (e ^ b) V v := by
    rw [Real.rpow_add he]
    dsimp only [Xbase, localVelocity]
    simp only [smul_add, smul_smul]
    rw [hcoef]
    module
  exact congrArg (fun y : E2 => complexColumnGrid (transportBufferWidth e Cb r u) jout
    (planeComplex (localVelocity (e ^ b) V v)) (planeComplex y)) hpos

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

noncomputable def nativeSourceCoarse (Cn : ℝ)
    (shift : GeometricIndex S r bstar → Fin 16)
    (off : GeometricIndex S r bstar → Fin 4 → ℝ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) : Fin 4 → ℤ :=
  LocalStrip.atomCell (F.localSystem geo) (64 * (Cn * (F.localSystem geo).ρt))
    (shift geo) (off geo) i

noncomputable def physicalSourceKey (Cb u : ℝ) (jout : Fin 16)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) : ℝ × (Fin 4 → ℤ) :=
  (geometricClock S r bstar geo,
    complexColumnGrid (transportBufferWidth S.ε Cb r u) jout
      (planeComplex (localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar geo)
        ((F.localSystem geo).V i)))
      (planeComplex (geometricPosition S r bstar geo +
        (S.ε ^ r * S.ε ^ bstar) • (F.localSystem geo).X i +
        (geometricClock S r bstar geo - geometricAnchor S r bstar geo) •
          localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar geo)
            ((F.localSystem geo).V i))))

/-- A relative code is fixed on every source before the coefficient
partition is refined or any winner is chosen. -/
structure SourceCoding (Cn Cb u : ℝ) (jout : Fin 16)
    (shift : GeometricIndex S r bstar → Fin 16)
    (off : GeometricIndex S r bstar → Fin 4 → ℝ) where
  code : ∀ geo : GeometricIndex S r bstar, Fin (F.localSystem geo).n → Fin (7 ^ 4)
  decode : GeometricIndex S r bstar → (Fin 4 → ℤ) → Fin (7 ^ 4) → ℝ × (Fin 4 → ℤ)
  equation : ∀ geo i, decode geo (F.nativeSourceCoarse Cn shift off geo i) (code geo i) =
    F.physicalSourceKey Cb u jout geo i

set_option backward.isDefEq.respectTransparency false in
theorem exists_sourceCoding (hS : S.InClass B) (hr : 0 ≤ r)
    {Cn Cb : ℝ} (hCn : 0 < Cn) (hCb : Cn ≤ Cb) (jout : Fin 16)
    (shift : GeometricIndex S r bstar → Fin 16)
    (off : GeometricIndex S r bstar → Fin 4 → ℝ) :
    Nonempty (F.SourceCoding Cn Cb ((S.HP - S.t) / 2) jout shift off) := by
  have hclock (geo : GeometricIndex S r bstar) :
      |geometricClock S r bstar geo - geometricAnchor S r bstar geo| ≤ S.ε ^ r :=
    (geometricClock_sub_anchor_le hS hr geo).trans (by
      have hp := (Real.rpow_pos_of_pos hS.1 r).le
      linarith)
  have hcodes (geo : GeometricIndex S r bstar) :=
    exists_physical_source_grid_decoder (r := r) (b := bstar)
      (u := (S.HP - S.t) / 2) hS.1 hCn hCb (hclock geo)
      (geometricVelocity S r bstar geo) (geometricPosition S r bstar geo)
      (shift geo) jout (off geo)
  choose code decode hdecode using hcodes
  refine ⟨{ code := fun geo i => code geo ((F.localSystem geo).V i) ((F.localSystem geo).X i)
            decode := decode
            equation := ?_ }⟩
  intro geo i
  have hρ : (F.localSystem geo).ρt = S.ε ^ ((S.HP - S.t) / 2 - bstar) := by
    rw [Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rhot_eq_rpow (F.valid geo)]
    change S.ε ^ (((F.localSystem geo).HP - (S.t - r)) / 2) = _
    rw [F.localSystem_HP hS]
    congr 1
    ring
  change decode geo (LocalStrip.gridLabel (64 * (Cn * (F.localSystem geo).ρt))
    (shift geo) (off geo) (LocalStrip.coords4 ((F.localSystem geo).V i)
      ((F.localSystem geo).X i))) _ = _
  rw [hρ]
  simpa only [mul_assoc, physicalSourceKey] using
    hdecode geo ((F.localSystem geo).V i) ((F.localSystem geo).X i)

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
