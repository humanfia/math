/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/Narrowing/StripPhysical.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
/- Adapted from this LOT tree, obligation o204, session x0749, commit
   1955092c3d4727495e5b2717738d1b879f8c062c, file Submission/Obl/k4_uniform_sampled_isotropic_branches/Native/StripPhysical.lean.
   Earlier o116/x0389 provenance is retained below. -/
/- Adapted from LOT obligation o116, branch x0389, commit e3859a9b;
   original file Submission/Obl/k4_isotropic_residual_candidates/StripPhysical.lean.
   Original comments and attributions are preserved below. -/
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripObservation

/-! Compose the normalized strip frame through its actual parent chart. -/

noncomputable section

namespace Submission.Lib.K4PotentialStripAtlas.Narrowing
open Submission.Lib.K4PotentialPlaneMenus

open Submission.Lib.K4VelocityStrips Submission.Lib.K4XInterface
open scoped RealInnerProductSpace

def physicalStripCenter (Q : Matrix (Fin 2) (Fin 2) ℝ) (c n : StripSpace)
    (t₀ q s β : ℝ) : StripSpace :=
  c + Matrix.toEuclideanLin Q (stripCenter n s β - (t₀ / q) • stripVelocity n β)

def physicalStripVelocity (Q : Matrix (Fin 2) (Fin 2) ℝ) (u n : StripSpace)
    (q β : ℝ) : StripSpace :=
  u + Matrix.toEuclideanLin Q (q⁻¹ • stripVelocity n β)

theorem physical_strip_whole_block_fit
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (c u e n : StripSpace)
    (l : ℕ × (Fin 6 → ℝ)) {t₀ q K D r s β t : ℝ}
    (hQ : Q.det ≠ 0) (hq : 0 < q) (hK : 0 < K) (hD : 0 ≤ D) (hr : 0 < r)
    (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : inner ℝ e n = 0)
    (hfit : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖packetPosition Q c u l (t₀ + q * θ)‖ ≤ K)
    (hvel : |inner ℝ (packetVelocity q Q u l) n - β| ≤ D * r)
    (hmid : |inner ℝ (packetPosition Q c u l (t₀ + q / 2)) n - s| ≤ r)
    (ht : t ∈ Set.Icc t₀ (t₀ + q)) :
    ‖Matrix.toEuclideanLin (Q * stripLocalFrame K D r e n)⁻¹
      (gy l t - physicalStripCenter Q c n t₀ q s β -
        t • physicalStripVelocity Q u n q β)‖ ≤ 2 := by
  let θ := (t - t₀) / q
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [ht.1]) hq.le, ?_⟩
    exact (div_le_one hq).mpr (by linarith [ht.2])
  have htime : t₀ + q * θ = t := by dsimp [θ]; field_simp; ring
  have hmidtime : t₀ + q * (1 / 2 : ℝ) = t₀ + q / 2 := by ring
  have hlocal := strip_whole_block_fit hK hD hr he hn hen
    (a := packetPosition Q c u l t₀) (v := packetVelocity q Q u l)
    (fun θ hθ => by rw [← packetPosition_affine]; exact hfit θ hθ) hvel
    (by rw [← packetPosition_affine, hmidtime]; exact hmid) hθ
  have hN : (stripLocalFrame K D r e n).det ≠ 0 := by
    have hdet := stripLocalFrame_abs_det hK hD hr he hn hen
    exact abs_pos.mp (hdet ▸ (by positivity : 0 < K * (1 + D) * r))
  unfold physicalStripCenter physicalStripVelocity
  rw [frame_comp_apply Q (stripLocalFrame K D r e n) hQ hN]
  have hid : packetPosition Q c u l t -
      (stripCenter n s β - (t₀ / q) • stripVelocity n β) -
        t • (q⁻¹ • stripVelocity n β) =
      packetPosition Q c u l t₀ + θ • packetVelocity q Q u l -
        stripCenter n s β - θ • stripVelocity n β := by
    have hpos : packetPosition Q c u l t =
        packetPosition Q c u l t₀ + θ • packetVelocity q Q u l := by
      simpa only [htime] using packetPosition_affine Q c u l t₀ q θ
    rw [hpos]
    dsimp [θ]
    module
  change ‖Matrix.toEuclideanLin (stripLocalFrame K D r e n)⁻¹
    (packetPosition Q c u l t - (stripCenter n s β - (t₀ / q) • stripVelocity n β) -
      t • (q⁻¹ • stripVelocity n β))‖ ≤ 2
  rw [hid]
  exact hlocal

end Submission.Lib.K4PotentialStripAtlas.Narrowing
