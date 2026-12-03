import Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.PreparedCodedDepths
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteCut.FiberRatioCoarsening
import Submission.Obl.br3_forced_root_gap_rate_improvement.Chain.OutgoingState

namespace Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily

open scoped BigOperators Classical

variable {S : PacketSystem} {B B' : ClassBounds}
  {r bstar floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r bstar floorPower C Q E Kenergy H)
  {γ ξ Cn Cb u : ℝ} {nm ng : ℕ} {jout : Fin 16}
  {shift : GeometricIndex S r bstar → Fin 16}
  {off : GeometricIndex S r bstar → Fin 4 → ℝ}
  (M : ∀ j : GeometricIndex S r bstar,
    FiniteCut.GreedyCoefficientClasses (F.localSystem j).V (F.localSystem j).X
      (F.localSystem j).co Finset.univ S.ε S.ℓ γ ((F.localSystem j).HP / 2) ξ nm ng)
  (coding : F.SourceCoding Cn Cb u jout shift off)
  (predict : ℝ × (Fin 4 → ℤ) → ℂ)
  {A : Type*} [Fintype A] [DecidableEq A]
  (mark : ∀ geo : GeometricIndex S r bstar, Fin (F.localSystem geo).n → A)
  (decodeMark : A → Fin (7 ^ 4))
  (hcode : ∀ geo i, coding.code geo i = decodeMark (mark geo i))
  (bound : ∀ geo, (F.localSystem geo).n ≤ F.preparedPopulationBound)
  {k : ℕ} {D : Fin k → Aperture} {Ω : Type*} [Fintype Ω]
  {x : ExtendedLaw S D Ω} {R : F.CurrentRefinement x}

include coding decodeMark hcode

set_option backward.isDefEq.respectTransparency false in
/-- The actual retained numerical classes carry raw physical normal-bin
credit on the physical key alone. All nominal labels and relative marks
are forgotten by deterministic coarsening, with no count loss. -/
theorem prepared_physical_class_credit (hS : S.InClass B)
    (W : F.CurrentWinnerData x R (F.preparedPartition M mark
      (F.nativeSourceCoarse Cn shift off) (F.physicalSourceFine Cb u jout predict) bound))
    (j : GeometricIndex S r bstar × Fin (Fintype.card
      (FiniteCut.PreparedSliceTag nm ng F.preparedPopulationBound A)))
    (p : ℝ × (Fin 4 → ℤ)) (w : ℤ) :
    (((W.retained j).filter (fun i => F.physicalSourceKey Cb u jout j.1 i = p ∧
      F.physicalSourceFine Cb u jout predict j.1 i = w)).card : ℝ) ≤
      S.ε ^ ((((F.preparedDecode (A := A) j).2.2.val : ℝ) - 1) *
        (Real.log 2 / S.ℓ)) *
      (((W.retained j).filter (fun i => F.physicalSourceKey Cb u jout j.1 i = p)).card : ℝ) := by
  let t := F.preparedDecode (A := A) j
  let coarse := F.nativeSourceCoarse Cn shift off j.1
  let fine := F.physicalSourceFine Cb u jout predict j.1
  let decode := fun P => coding.decode j.1 P (decodeMark t.1.2)
  have hdecode (i : Fin (F.localSystem j.1).n) (hi : i ∈ W.retained j) :
      F.physicalSourceKey Cb u jout j.1 i = decode (coarse i) := by
    have hm := F.prepared_retained_mark M mark (F.nativeSourceCoarse Cn shift off)
      (F.physicalSourceFine Cb u jout predict) bound W j i hi
    have hc : coding.code j.1 i = decodeMark t.1.2 :=
      (hcode j.1 i).trans (congrArg decodeMark hm)
    exact coding.key_of_code j.1 i _ hc
  apply FiniteCut.fiber_ratio_coarsen (W.retained j) coarse
    (F.physicalSourceKey Cb u jout j.1) fine decode hdecode _ p w
  intro P z
  rw [F.prepared_retained_eq M mark (F.nativeSourceCoarse Cn shift off)
    (F.physicalSourceFine Cb u jout predict) bound W]
  exact Chain.class_credit_of_subclass (by norm_num : 1 < 2)
    ((M j.1).markedWhole (mark j.1) t.1) coarse fine t.2.1.val t.2.2.val hS.1 hS.2.1 P z

end Submission.Obl.br3_forced_root_gap_rate_improvement.Cut.GeometricCutFamily
