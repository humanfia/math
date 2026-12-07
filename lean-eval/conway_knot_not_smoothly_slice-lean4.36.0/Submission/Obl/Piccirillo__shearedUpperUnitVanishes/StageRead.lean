-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/StageRead.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ScanTarget
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

namespace ColorBundle
variable {B : Type} {X K O T : ColorBundle B}
  (f : ∀ φ, T.Fiber φ → O.Fiber φ)

def Marked.retarget (A : Marked X O) : Marked X T :=
  ⟨A.D,fun φ => (A.U φ).submatrix (f φ) id⟩

def Edit.retarget {A : Marked X O} {Z : Marked K O} (p : Edit A Z) :
    Edit (A.retarget f) (Z.retarget f) where
  e := p.e
  r := p.r
  H := p.H
  V := p.V
  L := p.L
  e_plain := p.e_plain
  r_plain := p.r_plain
  H_plain := p.H_plain
  V_plain := p.V_plain
  re := p.re
  decomp := p.decomp
  rH := p.rH
  He := p.He
  HH := p.HH
  HDH := p.HDH
  HGh := p.HGh
  HGe := p.HGe
  rGL := p.rGL
  inclusion := p.inclusion
  differential := p.differential
  evaluation := by
    funext φ
    change (Z.U φ).submatrix (f φ) id = (A.U φ).submatrix (f φ) id * p.L φ
    rw [p.evaluation]
    exact (Matrix.submatrix_mul_equiv (A.U φ) (p.L φ) (f φ) (Equiv.refl _) id).symm

theorem Reduces.retarget {A : Marked X O} {Z : Marked K O} (h : Reduces A Z) :
    Reduces (A.retarget f) (Z.retarget f) := by
  induction h with
  | refl => exact .refl _
  | single p => exact .single (p.retarget f)
  | trans _ _ a b => exact .trans a b

end ColorBundle

namespace CompanionScan
open CompanionFrontiers SemanticDisk
variable (r : Bool) (j : Fin 32)

/-- Put the stored disk on its physical boundary and fixed oriented target.
For the actual tables these fields equal their stored values. -/
def placed (t : DiskReplay.Table) : DiskReplay.Table :=
  {t with boundary := frontier r j, oriented := OrientedDiskScan.word r j}

theorem placed_eq (t : DiskReplay.Table) (bd : t.boundary = frontier r j)
    (ori : t.oriented = OrientedDiskScan.word r j) : placed r j t = t := by
  cases t
  simp_all [placed]

abbrev tableOf (t : DiskReplay.Table) := ReplaySemanticDisk.table (placed r j t) (OrientedDiskScan.quantum r j)

abbrev canonical (t : DiskReplay.Table) : Marked (generators (tableOf r j t)) (orientation r j) :=
  ReplaySemanticDisk.read (placed r j t) (OrientedDiskScan.quantum r j)

abbrev rawTarget (H : Valid r) := ((stages r H).raw j).shape.orientation ((stages r H).raw j).oriented

def targetIndex (H : Valid r) (φ : Fin (frontier r j).length → Bool) (o : (rawTarget r j H).Fiber φ) :
    (orientation r j).Fiber φ := ⟨(),by
      change ColorBundle.Fits (SemanticDisk.packedMate (OrientedDiskScan.word r j)) φ
      rw [← oriented_mate r H j]
      exact o.property⟩

def stageRead (H : Valid r) (t : DiskReplay.Table) :
    Marked (generators (tableOf r j t)) (rawTarget r j H) :=
  (canonical r j t).retarget (targetIndex r j H)

theorem stage_D (H : Valid r) (t : DiskReplay.Table) (φ : Fin (frontier r j).length → Bool)
    (z a : (generators (tableOf r j t)).Fiber φ) :
    (stageRead r j H t).D φ z a =
      DiskReplay.DiskValue.differential (placed r j t) φ a.val.val.val z.val.val.val :=
  ReplaySemanticDisk.differential _ _ _ _ _

theorem stage_U (H : Valid r) (t : DiskReplay.Table) (φ : Fin (frontier r j).length → Bool)
    (o : (rawTarget r j H).Fiber φ) (a : (generators (tableOf r j t)).Fiber φ) :
    (stageRead r j H t).U φ o a = DiskReplay.DiskValue.marked (placed r j t) φ a.val.val.val :=
  ReplaySemanticDisk.marked (placed r j t) (OrientedDiskScan.quantum r j) φ (targetIndex r j H φ o) a

theorem stage_reduces (H : Valid r) {a b : DiskReplay.Table} (h : Reduces (canonical r j a) (canonical r j b)) :
    Reduces (stageRead r j H a) (stageRead r j H b) := h.retarget _

end CompanionScan
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
