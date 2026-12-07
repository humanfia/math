import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SourceGridCoding
import Submission.Obl.br3_forced_root_gap_rate_improvement.LocalStrip.Bounds
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.Attainable

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut

open scoped Classical

/-- The absolute physical normal bin is the local native fine bin with
its translated origin. The unit frame may be chosen separately per cell. -/
theorem normalBin_source_pullback (n : ℂ) (hn : ‖n‖ = 1)
    {sv ρ : ℝ} (hsv : 0 < sv) (V v : E2) :
    ⌊((complexRealFrame n hn v) 1 + (complexRealFrame n hn (sv⁻¹ • V)) 1) / ρ⌋ =
      Chain.normalBin n (sv * ρ) (localVelocity sv V v) := by
  have hf (z : E2) : (complexRealFrame n hn z) 1 = (planeComplex z * n).im := by
    rw [← planeComplex_im, planeComplex_complexRealFrame, mul_comm]
  have hp := LocalStrip.normalBin_nominal_pullback (complexRealFrame n hn) V v
    (ρ := ρ) hsv.ne'
  simpa only [hf, Chain.normalBin, localVelocity] using hp

namespace GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)

noncomputable def physicalSourceFine (Cb u : ℝ) (jout : Fin 16)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (geo : GeometricIndex S r bstar) (i : Fin (F.localSystem geo).n) : ℤ :=
  Chain.normalBin (predict (F.physicalSourceKey Cb u jout geo i))
    (S.ε ^ ((S.HP - r) / 2))
    (localVelocity (S.ε ^ bstar) (geometricVelocity S r bstar geo) ((F.localSystem geo).V i))

namespace SourceCoding

variable {F} {Cn Cb u : ℝ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (coding : F.SourceCoding Cn Cb u jout shift off)

theorem key_of_code (geo : GeometricIndex S r bstar)
    (i : Fin (F.localSystem geo).n) (mark : Fin (7 ^ 4)) (hc : coding.code geo i = mark) :
    F.physicalSourceKey Cb u jout geo i =
      coding.decode geo (F.nativeSourceCoarse Cn shift off geo i) mark := by
  rw [← hc]
  exact (coding.equation geo i).symm

noncomputable def normals (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (geo : GeometricIndex S r bstar) (mark : Fin (7 ^ 4)) (p : Fin 4 → ℤ) : ℂ :=
  predict (coding.decode geo p mark)

noncomputable def frames (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (hn : ∀ q, ‖predict q‖ = 1)
    (geo : GeometricIndex S r bstar) (mark : Fin (7 ^ 4))
    (p : Fin 4 → ℤ) : E2 →ₗᵢ[ℝ] E2 :=
  complexRealFrame (coding.normals predict geo mark p) (hn _)

noncomputable def fineOrigin (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (hn : ∀ q, ‖predict q‖ = 1)
    (geo : GeometricIndex S r bstar) (mark : Fin (7 ^ 4))
    (p : Fin 4 → ℤ) : ℝ :=
  (coding.frames predict hn geo mark p
    ((S.ε ^ bstar)⁻¹ • geometricVelocity S r bstar geo)) 1

set_option backward.isDefEq.respectTransparency false in
theorem physicalSourceFine_eq_native (hS : S.InClass B)
    (predict : ℝ × (Fin 4 → ℤ) → ℂ) (hn : ∀ q, ‖predict q‖ = 1)
    (geo : GeometricIndex S r bstar) (mark : Fin (7 ^ 4))
    (i : Fin (F.localSystem geo).n) (hc : coding.code geo i = mark) :
    F.physicalSourceFine Cb u jout predict geo i =
      LocalStrip.fineBin (F.localSystem geo) (F.nativeSourceCoarse Cn shift off geo)
        (coding.frames predict hn geo mark) (coding.fineOrigin predict hn geo mark) i := by
  have hρ : S.ε ^ bstar * (F.localSystem geo).ρ0 = S.ε ^ ((S.HP - r) / 2) := by
    rw [PacketSystem.rho0_eq_eps_rpow (F.valid geo), F.localSystem_HP hS]
    change S.ε ^ bstar * S.ε ^ ((S.HP - r - 2 * bstar) / 2) = _
    rw [← Real.rpow_add hS.1]
    congr 1
    ring
  unfold physicalSourceFine
  rw [coding.key_of_code geo i mark hc, ← hρ]
  exact (normalBin_source_pullback
    (coding.normals predict geo mark (F.nativeSourceCoarse Cn shift off geo i)) (hn _)
    (Real.rpow_pos_of_pos hS.1 _) (geometricVelocity S r bstar geo)
    ((F.localSystem geo).V i)).symm

end SourceCoding

end GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut
