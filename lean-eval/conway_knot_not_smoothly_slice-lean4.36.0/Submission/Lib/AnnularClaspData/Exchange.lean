-- Adapted from: here:o103
import Submission.Lib.AnnularClaspData.Rim
import Submission.Lib.AnnularClaspData.StripTest
import Submission.Lib.AnnularClaspData.Disks
import Submission.Lib.ConwayKirbyFrames.Cones

namespace Submission.Lib.AnnularClaspData.Hopf

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.KirbyMovieChecks
open Submission.Lib.KirbyPictures Submission.Lib.ConwayKirbyCompact Submission.Lib.ConwayKirbyFrames

def Cut.rim (c : Cut) := circuit c.x c.y [] c.around
def Cut.short (c : Cut) (p : Loop) := circuit c.x c.y [] (c.returning p)
def Cut.long (c : Cut) (p : Loop) := circuit c.x c.y c.around (c.returning p)
def Cut.prepared (c : Cut) (p : Loop) := endpoint p c.bend
def Cut.oldEdges (c : Cut) : List Edge := [(c.x,c.y)]
def Cut.newEdges (c : Cut) : List Edge := (c.x :: c.around).zip (c.around ++ [c.y])
def Cut.rest (c : Cut) (p : Loop) := (edges (c.short p)).erase (c.x,c.y)

private def apex : Point := ![31970023,-29300291,38901217]

/-- The three variable strip tests and the two cone tests refer to the same
subdivided longitude. Simplicity can be inherited on all its unchanged edges. -/
@[mk_iff] structure ExchangeTest (d : Clearing) (c : Cut) (p : Loop) : Prop where
  approach : movieTest (edges red ++ edges d.fixed) p c.bend = true
  injects : StripTest.clear d.fixed c.shift (edges d.fixed) [] true = true
  avoidsRed : StripTest.clear d.fixed c.shift (edges red) [] false = true
  avoidsReturn : let a := c.x :: (c.returning p ++ [c.y])
    StripTest.clear d.fixed c.shift (a.zip a.tail) [c.x,c.y] false = true
  rimSimple : simpleTest c.rim
  rimLocus : let h := d.fixed.map (· + c.shift); let f := (edges h).getD d.fixedHit (0,0)
    RimTest c.rim h f c.x c.y ∨ RimTest c.rim h f c.y c.x
  reverseSimple : simpleTest (circuit c.x c.y c.around [])
  reverseRim : EdgeMatch (edges (circuit c.x c.y c.around [])) (edges c.rim)
  startEdges : (edges (c.prepared p)).Perm (c.oldEdges ++ c.rest p)
  shortEdges : (edges (c.short p)).Perm (c.oldEdges ++ c.rest p)
  longEdges : (edges (c.long p)).Perm (c.newEdges ++ c.rest p)
  finishEdges : (edges (c.replace p)).Perm (c.newEdges ++ c.rest p)
  shortSimple : newEdgesTest (c.short p) c.oldEdges (c.rest p)
  longSimple : newEdgesTest (c.long p) c.newEdges (c.rest p)
  finishSimple : newEdgesTest (c.replace p) c.newEdges (c.rest p)
  clearRed : loopsSeparated red (c.replace p) = true
  clearFixed : loopsSeparated (c.replace p) d.fixed = true
  pushSimple : simpleTest (d.fixed.map (· + c.shift))
  pushClear : loopsSeparated d.fixed (d.fixed.map (· + c.shift)) = true
  zeroFraming : coneTest apex d.fixed (d.fixed.map (· + c.shift)) = true
  oldLink : coneTest apex (c.prepared p) d.fixed = true
  newLink : coneTest apex (c.replace p) d.fixed = true


scoped instance (d : Clearing) (c : Cut) (p : Loop) : Decidable (ExchangeTest d c p) :=
  decidable_of_iff' _ (exchangeTest_iff d c p)

private theorem same_locus {p q : Loop} (h : (edges p).Perm (edges q)) : locus p = locus q :=
  locus_of_edges (fun _ he => Or.inl (h.mem_iff.mp he)) (fun _ he => Or.inl (h.mem_iff.mpr he))

structure CheckedExchange (d : Clearing) (c : Cut) (p : Loop) : Prop where
  bend : MovieSection (edges red ++ edges d.fixed) p (c.prepared p)
  forward : Detour red d.fixed (c.prepared p) (c.replace p)
  backward : Detour red d.fixed (c.replace p) (c.prepared p)
  valid : (Diagram.mk red (c.replace p) d.fixed).Valid

theorem ExchangeTest.sound {d : Clearing} {c : Cut} {p : Loop}
    (h : ExchangeTest d c p) (hv : (Diagram.mk red p d.fixed).Valid) : CheckedExchange d c p := by
  have bm : MovieSection (edges red ++ edges d.fixed) p (c.prepared p) := section_of_checks _ h.approach rfl
  have hb := (marked_blue_movie hv bm).1
  have sc := simple_after_replacement hb.2.1 h.startEdges h.shortEdges h.shortSimple
  have sl := simple_after_replacement hb.2.1 h.startEdges h.longEdges h.longSimple
  have sp := simple_after_replacement hb.2.1 h.startEdges h.finishEdges h.finishSimple
  have ep := same_locus (h.shortEdges.trans h.startEdges.symm)
  have eq := same_locus (h.longEdges.trans h.finishEdges.symm)
  have hrim : locus c.rim = locus (d.fixed.map (· + c.shift)) :=
    h.rimLocus.elim locus_of_rim locus_of_rim
  have push := balancedCone_of_test hv.2.2.1 (simple_of_test h.pushSimple)
    (loci_disjoint h.pushClear) h.zeroFraming
  have h₁ := balancedCone_of_test hb.2.1 hv.2.2.1 hb.2.2.2.2.2 h.oldLink
  have clearFixed := loci_disjoint h.clearFixed
  have h₂ := balancedCone_of_test sp hv.2.2.1 clearFixed h.newLink
  have hi := StripTest.inj h.injects
  have hd := StripTest.disjoint h.avoidsRed
  have ha := StripTest.arc_clear h.avoidsReturn
  have sr := simple_of_test h.rimSimple
  refine ⟨bm, ⟨c.shift,c.x,c.y,[],c.around,c.returning p,hi,hd,ha,sr,sc,sl,hrim,ep,eq,push,h₁⟩,
    ?_, ⟨hv.1,sp,hv.2.2.1,loci_disjoint h.clearRed,hv.2.2.2.2.1,clearFixed⟩⟩
  -- The two traversals of the far rim go in opposite directions.
  have rev : locus (circuit c.x c.y c.around []) = locus c.rim := by
    exact carrier_of_edges h.reverseRim.1 h.reverseRim.2
  have revSimple : Simple (circuit c.x c.y c.around []) := by
    exact simple_of_test h.reverseSimple
  exact ⟨c.shift,c.x,c.y,c.around,[],c.returning p,hi,hd,ha,revSimple,sl,sc,rev.trans hrim,
    eq,ep,push,h₂⟩

abbrev StageCheck (d : Clearing) (j : ℕ) :=
  let p := d.survivor j
  ExchangeTest d (d.cut j p) p

end Submission.Lib.AnnularClaspData.Hopf
