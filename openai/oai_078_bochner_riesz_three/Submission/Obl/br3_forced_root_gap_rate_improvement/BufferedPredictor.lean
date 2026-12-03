import Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedMenu
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalComponent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedMenu

variable {S : PacketSystem} {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
  {C r u : ℝ} {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)
  [Nonempty (Fin M.count)]

/-- Extend the one finite prepared predictor to all physical keys. Its
values on every source and output key are exactly the selected normals. -/
noncomputable def predictedNormal {k : ℕ} (D : Fin k → Aperture)
    (predict : Fin M.count → Fin k) (key : ℝ × (Fin 4 → ℤ)) : ℂ :=
  apertureFrame (D (predict (M.encode key)))

theorem predictedNormal_unit {k : ℕ} (D : Fin k → Aperture)
    (predict : Fin M.count → Fin k) (key : ℝ × (Fin 4 → ℤ)) :
    ‖M.predictedNormal D predict key‖ = 1 := apertureFrame_norm _

theorem predictedNormal_output {k : ℕ} (D : Fin k → Aperture)
    (predict : Fin M.count → Fin k) (O : Fin S.m) :
    M.predictedNormal D predict
        (PacketSystem.bufferedKey S C r u j (S.c O) (S.W O) (S.Y O)) =
      apertureFrame (D (predict (M.output O))) := by
  change apertureFrame (D (predict (M.encode (bufferedUnionKey S cT VT YT C r u j (Sum.inl O))))) = _
  rw [M.encode_key]
  rfl

theorem predictedNormal_source {k : ℕ} (D : Fin k → Aperture)
    (predict : Fin M.count → Fin k) (i : T) :
    M.predictedNormal D predict
        (cT i, Submission.Lib.BR3PacketCut.complexColumnGrid
          (Submission.Lib.BR3PacketCut.transportBufferWidth S.ε C r u) j
          (planeComplex (VT i)) (planeComplex (YT i))) =
      apertureFrame (D (predict (M.source i))) := by
  change apertureFrame (D (predict (M.encode (bufferedUnionKey S cT VT YT C r u j (Sum.inr i))))) = _
  rw [M.encode_key]
  rfl

end Submission.Obl.br3_forced_root_gap_rate_improvement.BufferedMenu
