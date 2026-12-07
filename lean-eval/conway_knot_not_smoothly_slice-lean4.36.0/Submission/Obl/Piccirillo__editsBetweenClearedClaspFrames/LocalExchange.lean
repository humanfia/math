import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.MarkedGridEdits
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.FlatPush
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.DetourClear
import Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames.SplicedCircuit
import Submission.Lib.AnnularClaspData.Exchange
import Submission.Lib.KirbyEarChecks

/-! The fieldwise exchange certificate and its soundness proof adapt the direct o146 module
shared by x0220 from o103/x0220-clasp-frames (45995d9, ExchangeChecks.lean).
The two moving-loop linking witnesses are transported through the bend and the detour. -/

namespace Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.KirbyMovieChecks
open Submission.Lib.KirbyPictures Submission.Lib.ConwayKirbyCompact Submission.Lib.KirbyEarChecks
open Submission.Lib.AnnularClaspData Submission.Lib.AnnularClaspData.Hopf

open Submission.Obl.Piccirillo__pantsOfLongitudeSplice (balancedCone_of_zeroLink balancedCone_swap detour_balanced_stationary simple_translate locus_circuit)

private def normal (d : Clearing) : Point := if d.fixedHit = 1 then ![0,-1,1] else ![0,1,1]

/-- The four bend triangles carry a filling of the moving component through the bend.
The planar stationary component has a fan disjoint from its translate. -/
@[mk_iff] structure LocalExchange (d : Clearing) (c : Cut) (p : Loop) : Prop where
  approach : MarkedGridEdits.check (edges red ++ edges d.fixed) p c.bend = true
  flat : SweepSeparation.flat (normal d) d.fixed = true
  transverse : project (normal d) c.shift ≠ 0
  avoidsRed : SweepSeparation.clear (normal d) c.shift d.fixed (edges red) [] = true
  avoidsReturn : let a := c.x :: (c.returning p ++ [c.y])
    SweepSeparation.clear (normal d) c.shift d.fixed (a.zip a.tail) [c.x,c.y] = true
  rimSimple : SegmentCheck.simple c.rim = true
  rimLocus : let h := d.fixed.map (· + c.shift); let f := (edges h).getD d.fixedHit (0,0)
    RimTest c.rim h f c.x c.y ∨ RimTest c.rim h f c.y c.x
  reverseSimple : SegmentCheck.simple (circuit c.x c.y c.around []) = true
  reverseRim : EdgeMatch (edges (circuit c.x c.y c.around [])) (edges c.rim)
  startEdges : (edges (c.prepared p)).rotate (c.index+2) = edges (c.short p)
  finishEdges : (edges (c.replace p)).rotate (c.index+2) = edges (c.long p)


scoped instance (d : Clearing) (c : Cut) (p : Loop) : Decidable (LocalExchange d c p) :=
  decidable_of_iff' _ (localExchange_iff d c p)

theorem LocalExchange.sound {d : Clearing} {c : Cut} {p : Loop}
    (h : LocalExchange d c p) (hv : (Diagram.mk red p d.fixed).Valid)
    (base : BalancedCone p d.fixed) : CheckedExchange d c p := by
  have bm : MovieSection (edges red ++ edges d.fixed) p (c.prepared p) := MarkedGridEdits.section_of_test h.approach
  have hb := (marked_blue_movie hv bm).1
  have rotated {a b : List Edge} {i : ℕ} (eq : a.rotate i = b) : a.Perm b :=
    (a.rotate_perm i).symm.trans (List.Perm.of_eq eq)
  have start := rotated h.startEdges
  have finish := rotated h.finishEdges
  have sc := simple_of_edge_perm hb.2.1 start
  have perm {a b : Loop} (h : (edges a).Perm (edges b)) : locus a = locus b :=
    locus_of_edges (fun _ he => Or.inl (h.mem_iff.mp he)) (fun _ he => Or.inl (h.mem_iff.mpr he))
  have ep := perm start.symm
  have eq := perm finish.symm
  have hrim : locus c.rim = locus (d.fixed.map (· + c.shift)) :=
    h.rimLocus.elim locus_of_rim locus_of_rim
  have hi := SweepSeparation.injective h.flat h.transverse
  have hd := SweepSeparation.disjoint h.flat h.avoidsRed
  have pushClear := disjoint_translate_of_inj hi
  have push := balancedCone_of_zeroLink hv.2.2.1 (simple_translate hv.2.2.1 c.shift)
    pushClear (planar_push_zeroLink h.flat h.transverse)
  have hk : locus d.fixed ⊆ carrier (edges red ++ edges d.fixed) := by
    rw [edge_carrier_union]
    exact subset_union_right
  have h₁ := balancedCone_of_zeroLink hb.2.1 hv.2.2.1 hb.2.2.2.2.2
    (MarkedGridEdits.zeroLink_endpoint h.approach hk (Submission.Piccirillo.zeroLinkOfBalancedCone _ _ base))
  obtain ⟨clearRed,clearFixed⟩ := disjoint_after_detour ep hrim eq hb pushClear hd
  have ha := SweepSeparation.arc_clear h.flat h.avoidsReturn
  have sr := SegmentCheck.simple_sound h.rimSimple
  have revSimple : Simple (circuit c.x c.y c.around []) := by
    exact SegmentCheck.simple_sound h.reverseSimple
  have far : arc c.x c.y c.around ⊆ locus (d.fixed.map (· + c.shift)) := by
    rw [← hrim, Cut.rim, locus_circuit]
    exact subset_union_right
  have sl : Simple (c.long p) := simple_spliced_circuit sc revSimple
    (fun _ hz => ha ⟨translated_subset_sweep _ _ (far hz.1), hz.2⟩)
  have sp := simple_of_edge_perm sl finish.symm
  have forth : Detour red d.fixed (c.prepared p) (c.replace p) :=
    ⟨c.shift,c.x,c.y,[],c.around,c.returning p,hi,hd,ha,sr,sc,sl,hrim,ep,eq,push,h₁⟩
  have valid : (Diagram.mk red (c.replace p) d.fixed).Valid :=
    ⟨hv.1,sp,hv.2.2.1,clearRed,hv.2.2.2.2.1,clearFixed⟩
  have h₂ := balancedCone_swap (detour_balanced_stationary valid forth)
  refine ⟨bm, forth, ?_, valid⟩
  -- The two traversals of the far rim go in opposite directions.
  have rev : locus (circuit c.x c.y c.around []) = locus c.rim := by
    exact carrier_of_edges h.reverseRim.1 h.reverseRim.2
  exact ⟨c.shift,c.x,c.y,c.around,[],c.returning p,hi,hd,ha,revSimple,sl,sc,rev.trans hrim,
    eq,ep,push,h₂⟩

abbrev LocalStage (d : Clearing) (j : ℕ) :=
  let p := d.survivor j
  LocalExchange d (d.cut j p) p

end Submission.Obl.Piccirillo__editsBetweenClearedClaspFrames
