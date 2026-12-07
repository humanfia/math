-- Adapted from: here:o103
import Submission.Lib.AnnularClaspData.Hopf

namespace Submission.Lib.AnnularClaspData.Hopf

open Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.KirbyMovieChecks

/-- One row clears the disk at y = 0 against one of the two planar stationary fibers. -/
structure Clearing where
  fixed : Loop
  moving : Loop
  fixedHit : ℕ
  movingHits : List ℕ

def onConwaySide : Clearing := ⟨green 33,blue 33,1,[6,20,30,34,39,43,48,52,62]⟩
def onTwistedSide : Clearing := ⟨blue 0,green 0,6,[1,8,13,17,27,55,65,69,74]⟩

structure Cut where
  index : ℕ
  low : Point
  high : Point
  shift : Point
  x : Point
  y : Point
  around : Loop

/-- Cut the two traversing edges at the same pair of heights. -/
private def atHeight (e : Edge) (h : ℚ) : Point :=
  e.1 + ((h-e.1 1)/(e.2 1-e.1 1)) • (e.2-e.1)

def Clearing.cut (data : Clearing) (j : ℕ) (p : Loop) : Cut :=
  let i := data.movingHits.getD j 0 + j*(data.fixed.length+4)
  let e := (edges p).getD i (0,0)
  let f := (edges data.fixed).getD data.fixedHit (0,0)
  let height : ℚ := 8 / 2^j
  let up := decide (e.1 1 < e.2 1)
  let dy := if up then height else -height
  let shift : Point := ![0,0,-3/(2^j : ℚ)]
  let cycle := data.fixed.rotate (data.fixedHit+1)
  let route := if up == decide (f.1 1 < f.2 1) then cycle.reverse else cycle
  ⟨i,atHeight e (-dy),atHeight e dy,shift,atHeight f (-dy)+shift,atHeight f dy+shift,
    route.map (·+shift)⟩

def Cut.bend (c : Cut) : List ArcEdit :=
  let i := c.index+1
  [.insert i c.low, .insert (i+1) c.high, .insert (i+1) c.x, .insert (i+2) c.y]

def Cut.returning (c : Cut) (p : Loop) : Loop :=
  (c.high :: (p.rotate (c.index+1) ++ [c.low])).reverse

def Cut.replace (c : Cut) (p : Loop) : Loop :=
  p.take (c.index+1) ++ [c.low,c.x] ++ c.around ++ [c.y,c.high] ++ p.drop (c.index+1)

def Clearing.survivor (data : Clearing) : ℕ → Loop
  | 0 => data.moving
  | j+1 => let p := data.survivor j; (data.cut j p).replace p

end Submission.Lib.AnnularClaspData.Hopf
