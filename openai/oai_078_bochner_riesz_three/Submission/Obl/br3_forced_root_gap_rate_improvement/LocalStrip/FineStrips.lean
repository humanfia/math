import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Bounds
import Submission.Obl.br3_packet_preliminary_rate.Tags

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip

open Submission.Obl.br3_packet_preliminary_rate.Tags

/-- A scalar coordinate lies within half a mesh of its actual translated
floor-cell center. -/
theorem abs_sub_floor_center {ρ : ℝ} (hρ : 0 < ρ) (x origin : ℝ) :
    |x - (ρ * ((⌊(x + origin) / ρ⌋ : ℝ) + 1 / 2) - origin)| ≤ ρ / 2 := by
  simpa [gridLabel] using abs_sub_gridCentre_le hρ (0 : Fin 16)
    (fun _ => origin) (fun _ => x) (0 : Fin 4)

/-- The fine strip remembers its whole candidate query, its root-scale
position tangent bin, and its endpoint-scale position normal bin. -/
abbrev FineStripKey := Query × ℤ × ℤ

noncomputable def fineStripKey (S : PacketSystem) (width : ℝ) (j : Fin 16)
    (off : Fin 4 → ℝ) (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2)
    (origin : Query → Fin 2 → ℝ) (O : Fin S.m) : FineStripKey :=
  let q := query S width j off O
  let v := frames q.1 (S.refPos O)
  (q, ⌊(v 0 + origin q 0) / S.ρ0⌋, ⌊(v 1 + origin q 1) / S.σt⌋)

noncomputable def fineStripCenter (S : PacketSystem)
    (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2)
    (origin : Query → Fin 2 → ℝ) (z : FineStripKey) : E2 :=
  shiftCenter (frames z.1.1) 0
    (S.ρ0 * ((z.2.1 : ℝ) + 1 / 2) - origin z.1 0)
    (S.σt * ((z.2.2 : ℝ) + 1 / 2) - origin z.1 1)

/-- Every physical output in a fine strip lies in its literal oriented
root-by-endpoint rectangle. The candidate query and time box are retained. -/
theorem fineStripKey_inRect {S : PacketSystem} {B : ClassBounds} (hS : S.InClass B)
    (width : ℝ) (j : Fin 16) (off : Fin 4 → ℝ)
    (frames : (Fin 4 → ℤ) → E2 →ₗᵢ[ℝ] E2) (origin : Query → Fin 2 → ℝ)
    (O : Fin S.m) :
    InRect (frames (query S width j off O).1)
      (fineStripCenter S frames origin (fineStripKey S width j off frames origin O))
      S.ρ0 S.σt (S.refPos O) := by
  have hρ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.rho0_pos hS
  have hσ := Submission.Obl.br3_packet_preliminary_rate.PacketSystem.sigmat_pos hS
  let q := query S width j off O
  let U := frames q.1
  have h0 := abs_sub_floor_center hρ ((U (S.refPos O)) 0) (origin q 0)
  have h1 := abs_sub_floor_center hσ ((U (S.refPos O)) 1) (origin q 1)
  unfold InRect
  simp only [fineStripCenter, fineStripKey, frame_sub_shiftCenter, sub_zero,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨h0.trans (by linarith), h1.trans (by linarith)⟩

end Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip
