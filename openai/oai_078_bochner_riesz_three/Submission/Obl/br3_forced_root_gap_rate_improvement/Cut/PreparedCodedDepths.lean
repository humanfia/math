import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.SourceFineCoding
import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedAssignedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.FiberSubdivisionCongr

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open scoped BigOperators Classical

namespace FiniteCut

abbrev CodedAssignedDepthMark (Hbar ξ : ℝ) := Fin (7 ^ 4) × AssignedDepthMark Hbar ξ

end FiniteCut

namespace Cut.GeometricCutFamily

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Hbar Cn Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (G : ∀ j, (M j).AssignedGeometry)
  (hHbar : ∀ j, (F.localSystem j).HP / 2 ≤ Hbar) (hξ : 0 < ξ)
  (coding : F.SourceCoding Cn Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ) (h : ℝ)

noncomputable def codedAssignedMarks (geo : GeometricIndex S r bstar)
    (i : Fin (F.localSystem geo).n) : FiniteCut.CodedAssignedDepthMark Hbar ξ :=
  (coding.code geo i, (G geo).mark (hHbar geo) hξ
    (F.physicalSourceKey Cb u jout geo) predict h i)

abbrev CodedPreparedIndex (nm ng : ℕ) (Hbar ξ : ℝ) :=
  GeometricIndex S r bstar × Fin (Fintype.card
    (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound
      (FiniteCut.CodedAssignedDepthMark Hbar ξ)))

noncomputable def preparedCodedMark (j : F.CodedPreparedIndex nm ng Hbar ξ) :
    FiniteCut.CodedAssignedDepthMark Hbar ξ :=
  (F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j).1.2

variable (bound : ∀ j, (F.localSystem j).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

set_option backward.isDefEq.respectTransparency false in
/-- The finite shear code, both assigned depths and the exact physical
misalignment flag are constant on every retained numerical class. -/
theorem prepared_coded_depths
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ)
    (i : Fin (F.localSystem j.1).n) (hi : i ∈ W.retained j) :
    coding.code j.1 i = (F.preparedCodedMark j).1 ∧
    ((G j.1).aperture ((G j.1).assignment i)).b =
      (((F.preparedCodedMark j).2.1.1.val : ℝ) * ξ) ∧
    ((G j.1).aperture ((G j.1).assignment i)).a =
      (((F.preparedCodedMark j).2.1.2.val : ℝ) * ξ) ∧
    ((F.preparedCodedMark j).2.2 = true ↔ S.ε ^ h ≤
      |((G j.1).normal i / predict (F.physicalSourceKey Cb u jout j.1 i)).im|) := by
  have hm := F.prepared_retained_mark M
    (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound W j i hi
  have hc := congrArg (fun m : FiniteCut.CodedAssignedDepthMark Hbar ξ => m.1) hm
  have hd := congrArg (fun m : FiniteCut.CodedAssignedDepthMark Hbar ξ => m.2) hm
  change (G j.1).mark (hHbar j.1) hξ (F.physicalSourceKey Cb u jout j.1) predict h i =
    (F.preparedCodedMark j).2 at hd
  have hdepth := (G j.1).mark_depths (hHbar j.1) hξ
    (F.physicalSourceKey Cb u jout j.1) predict h i
  have hfar := (G j.1).mark_far (hHbar j.1) hξ
    (F.physicalSourceKey Cb u jout j.1) predict h i
  rw [hd] at hdepth hfar
  exact ⟨hc, hdepth.1, hdepth.2, hfar⟩

set_option backward.isDefEq.respectTransparency false in
/-- The actual globally prepared fine bins give literally the native
local strip subclass once its fixed relative code is decoded. The whole
original marked class is used in this identity. -/
theorem prepared_coded_retained_eq_native
    (hS : S.InClass B) (hn : ∀ q, ‖predict q‖ = 1)
    (W : F.CurrentWinnerData x R (F.preparedPartition M
      (F.codedAssignedMarks M G hHbar hξ coding predict h)
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound))
    (j : F.CodedPreparedIndex nm ng Hbar ξ) :
    W.retained j =
      let t := F.preparedDecode (A := FiniteCut.CodedAssignedDepthMark Hbar ξ) j
      Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass 2
        ((M j.1).markedWhole (F.codedAssignedMarks M G hHbar hξ coding predict h j.1) t.1)
        (F.nativeSourceCoarse Cn shift off j.1)
        (LocalStrip.fineBin (F.localSystem j.1) (F.nativeSourceCoarse Cn shift off j.1)
          (coding.frames predict hn j.1 t.1.2.1) (coding.fineOrigin predict hn j.1 t.1.2.1))
        t.2.1.val t.2.2.val := by
  rw [F.prepared_retained_eq M
    (F.codedAssignedMarks M G hHbar hξ coding predict h)
    (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound W]
  apply FiniteCut.FiberSubdivision.subclass_congr_on
  · intro i _
    rfl
  · intro i hi
    have hm := (Finset.mem_filter.mp hi).2
    have hc := congrArg (fun m : FiniteCut.CodedAssignedDepthMark Hbar ξ => m.1) hm
    exact coding.physicalSourceFine_eq_native hS predict hn j.1 _ i hc

end Cut.GeometricCutFamily

end Submission.Obl.br3_forced_root_gap_rate_improvement
