import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SourceFineCoding
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.CurrentLocalLaw
import Submission.Obl.br3_forced_root_gap_rate_improvement.NormalComponent

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily

open scoped Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  {F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H}

namespace SourceCoding

variable {Cn Cb u : ℝ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (coding : F.SourceCoding Cn Cb u jout shift off)

/-- The predicted normal of the local query is exactly the shared
physical predictor. An actual candidate witnesses the equality. -/
theorem normals_query_eq (predict : ℝ × (Fin 4 → ℤ) → ℂ)
    (geo : GeometricIndex S r bstar) (mark : Fin (7 ^ 4))
    (ret : Finset (Fin (F.localSystem geo).n)) (Rc : ℝ)
    (O : Fin (F.localSystem geo).m) (key : ℝ × (Fin 4 → ℤ))
    (hcode : ∀ i ∈ ret, coding.code geo i = mark)
    (hne : (LocalStrip.candidates (F.localSystem geo)
      (64 * (Cn * (F.localSystem geo).ρt)) (shift geo) (off geo) Rc ret
      (LocalStrip.query (F.localSystem geo) (64 * (Cn * (F.localSystem geo).ρt))
        (shift geo) (off geo) O)).Nonempty)
    (hkey : ∀ i ∈ LocalStrip.candidates (F.localSystem geo)
      (64 * (Cn * (F.localSystem geo).ρt)) (shift geo) (off geo) Rc ret
      (LocalStrip.query (F.localSystem geo) (64 * (Cn * (F.localSystem geo).ρt))
        (shift geo) (off geo) O), F.physicalSourceKey Cb u jout geo i = key) :
    coding.normals predict geo mark
      (LocalStrip.query (F.localSystem geo) (64 * (Cn * (F.localSystem geo).ρt))
        (shift geo) (off geo) O).1 = predict key := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨hret, hcell, _⟩ := Finset.mem_filter.mp hi
  have hc : F.nativeSourceCoarse Cn shift off geo i =
      (LocalStrip.query (F.localSystem geo) (64 * (Cn * (F.localSystem geo).ρt))
        (shift geo) (off geo) O).1 := hcell
  apply congrArg predict
  exact (congrArg (fun P => coding.decode geo P mark) hc).symm.trans
    ((coding.key_of_code geo i mark (hcode i hret)).symm.trans (hkey i hi))

end SourceCoding

namespace CurrentWinnerData

variable {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x} {q : ℕ}
  {prep : ∀ j : GeometricIndex S r bstar, Fin (F.localSystem j).n → Fin q}
  (W : F.CurrentWinnerData x R prep)

theorem localLaw_apertureFrame (j : GeometricIndex S r bstar × Fin q)
    (hj : 0 < W.currentProb j) (ω : Ω) :
    apertureFrame (R.aperture j.1 ((W.localLaw j hj).label ω)) =
      apertureFrame (D (x.label ω)) :=
  apertureFrame_eq_of_U (W.localLaw_shape j hj ω).2.2

end CurrentWinnerData

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily
