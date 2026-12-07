import Submission.Lib.SurgeryVertex
import Submission.Obl.Surgery__localizedTetrahedronTori.PhysicalSurgerySystem

/-! Place any prescribed stationary and moving models of the period
calculation in the same four physical charts. The push, the coherent
deletions and their control parameters are carried over literally. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.VertexSystem

open Submission.Lib.SurgeryVertex Set
open PhysicalSurgerySystem
open scoped ContDiff Manifold
noncomputable section

def push (P : Push) : TypeIPush.Model where
  r := P.r
  R := P.R
  positive := P.positive
  small := P.small
  room := P.room
  move := P.move
  continuous := P.continuous
  continuous_inv := P.continuous_inv
  smooth := P.smooth
  smooth_inv := P.smooth_inv
  start := P.start
  translate := P.translate
  exterior := P.exterior
  tunnels := P.tunnels

def stationary (P : Stationary) : StaticDeletions.Family (push P.push) where
  perm := P.perm
  smooth := P.smooth
  smooth_inv := P.smooth_inv
  start := P.start
  finish := P.finish
  far := P.far
  translates := P.translates
  mark := P.mark
  tunnel := P.tunnel
  common := P.common

def moving (M : Moving) : CoherentDeletions.Motion where
  r := M.r
  positive := M.positive
  small := M.small
  R := M.R
  room := M.room
  move := M.move
  smooth := M.smooth
  smooth_inv := M.smooth_inv
  common := M.common
  trivial := M.trivial
  start := M.start
  seam := M.seam
  translate := M.translate
  exterior := M.exterior
  tunnel := M.tunnel
  peg_fixed := M.peg_fixed

private def place (A : TypeIPush.Model) (B : StaticDeletions.Family A)
    (K : CoherentDeletions.Motion) : System :=
  let h := DiskPages.exists_with (PhysicalSurgerySystem.radius A K) (radii A K) (positive A K)
    (fun i ↦ PhysicalPageCoordinates.coordinates '' track A B K i)
    (fun i ↦ (compact_track A B K i).image PhysicalPageCoordinates.coordinates.continuous)
  ⟨A,B,K,h.choose,fun i x hx ↦ h.choose_spec i (PhysicalPageCoordinates.coordinates x) ⟨x,hx,rfl⟩⟩

def system (P : Stationary) (M : Moving) : System := place (push P.push) (stationary P) (moving M)

theorem static_maps (P : Stationary) (M : Moving) (w : Controls) :
    (system P M).staticFamily.perm w = P.perm w := rfl

theorem moving_maps (P : Stationary) (M : Moving) (w : MovingCenter.Params) :
    (system P M).moving.move w = M.move w := rfl

theorem moving_position (M : Moving) (f : M.Flags) (p : Page) (l : Leaf) (t : ℝ) :
    ((moving M).path ((f.controls p l).1,(f.controls p l).2,t) p).2 =
      M.position f t p l := rfl

/-- A neighborhood of the whole unit slab belongs to the upper plateau
of the returning ball path. Its two copies cancel even at the top face. -/
theorem stationary_position (P : Stationary) (f : P.Flags) {p : Page} (hp : p.1 ≤ 4/3)
    (l : Leaf) (b : Bool) :
    (if b then ((stationary P).extDir true (f.controls p l).1 (f.controls p l).2 p).2 else p.2) =
      P.position f b p l := by
  cases b
  · rfl
  · let B := (stationary P).ballMotion
    let w := f.controls p l
    let L := P.perm (Real.smoothTransition w.1,Real.smoothTransition w.2,
      Submission.Lib.StaticSurgeryCoordinates.level p.1)
    change L.symm (B.perm 1 ((B.perm (Submission.Lib.StaticSurgeryCoordinates.level (2-p.1))).symm p.2)) = L.symm p.2
    rw [Submission.Lib.StaticSurgeryCoordinates.level_right (by linarith : 2/3 ≤ 2-p.1),
      Equiv.apply_symm_apply]

end
end Submission.Obl.Surgery__localizedTetrahedronTori.VertexSystem
