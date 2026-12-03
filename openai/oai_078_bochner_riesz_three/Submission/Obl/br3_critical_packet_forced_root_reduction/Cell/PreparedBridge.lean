import Submission.Obl.br3_critical_packet_forced_root_reduction.Cell.CurrentRepayment
import Submission.Obl.br3_critical_packet_forced_root_reduction.Cut.PreparedClassSites

/-!
# The prepared subclass of the family is the repayment's retained class

`GeometricCutFamily.preparedSubclass` (literal two-coordinate fiber subdivision with the
prepared width and the absolute fine-velocity offset) is the class `cutClass` of
`iso_cut_repayment` with the identity fine frame and fine offset `geometricVelocity`.
-/

namespace Submission.Obl.br3_critical_packet_forced_root_reduction.Cell

open Submission.Obl.br3_critical_packet_forced_root_reduction.Cut

variable {S : PacketSystem} {B B' : ClassBounds}
  {r floorPower C Q E Kenergy : ℝ} {H : ℕ → ℝ}
  (F : GeometricCutFamily S B B' r 0 floorPower C Q E Kenergy H)

theorem preparedSubclass_eq_cutClass (R' : ℝ) (shift : GeometricIndex S r 0 → Fin 16)
    (off : GeometricIndex S r 0 → Fin 4 → ℝ) (j : GeometricIndex S r 0)
    (whole : Finset (Fin (F.roots j).n)) (a b : ℕ) :
    F.preparedSubclass R' shift off j whole a b =
      cutClass R' (F.localSystem j) LinearIsometry.id (shift j) (off j)
        (fun q => geometricVelocity S r 0 j q) whole a b := rfl

end Submission.Obl.br3_critical_packet_forced_root_reduction.Cell
