import Mathlib
import ChallengeDeps
import Submission.Lib.KirbyBands
import Submission.Lib.KirbySplice
import Submission.Lib.SpliceCollar
import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Install

/-! Correct the straight collar on an interior subinterval of the returning arc.
The sign and number of rational triangular turns cancel the class of its upper
rim in the complementary edge-chain quotient. -/

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open Submission.Obl.Piccirillo__correctCollarFramingOnReturn
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

theorem Submission.Piccirillo.correctCollarFramingOnReturn : ∀ (r k p q : Submission.Lib.KirbyBands.Loop) (D : Submission.Lib.SpliceCollar.Site r k p q) (w : Submission.Lib.KirbyBands.Point) (ts : List Submission.Lib.KirbyBands.Triangle), Submission.Lib.KirbyBands.Simple p → Submission.Lib.KirbyBands.Simple q → Set.InjOn (Submission.Lib.KirbySplice.sweep w) (Submission.Lib.SpliceCollar.cylinder p) → Submission.Lib.SpliceCollar.Site.Fits D (Submission.Lib.KirbySplice.sweep w) → Submission.Lib.SpliceCollar.Misses ts (Submission.Lib.KirbySplice.sweep w '' Submission.Lib.SpliceCollar.cylinder p) → ∃ (s : Submission.Lib.KirbyBands.Loop) (C : Submission.Lib.SpliceCollar.Collar p s), Submission.Lib.SpliceCollar.Site.Fits D (Submission.Lib.SpliceCollar.Collar.map C) ∧ Submission.Lib.SpliceCollar.Misses ts (Submission.Lib.KirbyBands.locus s) ∧ Submission.Lib.KirbyBands.ZeroLink s q := by
  intro r k p q D w ts _ _ emb fit miss
  obtain ⟨a,l,m,oldList,newList,seam⟩ := aligned_return D
  let P := closedLoop a D.x l
  let Q := closedLoop a D.x m
  change _ = P at oldList
  change _ = Q at newList
  have old : locus P = locus p := oldList ▸ D.oldRim
  have newRim : locus Q = locus q := newList ▸ D.newRim
  have hP : Simple P := oldList ▸ D.simpleOld
  have hQ : Simple Q := newList ▸ D.simpleNew
  obtain ⟨U,room⟩ := choose_room D hP hQ old newRim seam emb fit miss
  have ab : a ≠ D.x := by
    apply Submission.Lib.ConeLinking.edge_nondegenerate (e := (a,D.x)) hP
    rw [closed_edges]
    simp
  have baseEdge : segment ℚ a D.x ⊆ locus p := by
    rw [← old,closed_locus]
    exact subset_union_right
  obtain ⟨F₀,hW⟩ := transverse_frame ab baseEdge emb
  obtain ⟨e,he,u,v,hu,huv,hv,window⟩ := choose_window F₀ room.cv room.op room.center
  let F := F₀.shrink e he.1
  have width : F.W = e • w := congrArg (e • ·) hW
  have clear : Disjoint (locus (P.map (·+F.W))) (locus Q) := by
    rw [locus_translate,width,old,newRim,← locus_translate]
    exact upper_clear D emb fit he
  have edgeClear : Disjoint (segment ℚ (F.pt 0 R₀) (F.pt 1 R₀)) (locus Q) := by
    apply clear.mono_left
    rw [locus,straight_edges F l,carrier_append,carrier_single]
    exact subset_union_right
  let C : AxisChart (locus Q) (Submission.Obl.Piccirillo__correctCollarFramingOnReturn.center a D.x) (D.x-a) :=
    ⟨U,room.cv,room.op,room.center,fun z hz hq => room.axisOnly z hz (newRim ▸ hq)⟩
  obtain ⟨G,hG⟩ := polygon_localClass hQ
  have germ : LocalClass (locus Q) (Submission.Obl.Piccirillo__correctCollarFramingOnReturn.center a D.x) (D.x-a) G := by
    simpa only [posn,dir,closing_edge,mix,Submission.Obl.Piccirillo__correctCollarFramingOnReturn.center,AffineMap.lineMap_apply_module] using
      hG (closingIx a D.x m) (1/2) (by constructor <;> norm_num)
  obtain ⟨n,hn⟩ := initial_class hQ hG clear
  obtain ⟨S,hS⟩ := corrected_strip C germ edgeClear (-n) hu hv huv window
  obtain ⟨collar,fits,misses⟩ := install D he F width old hP room S emb fit miss
  refine ⟨rimLoop l S,collar,fits,misses,?_⟩
  have bound : ZeroLink (rimLoop l S) Q := by
    apply class_zero
    rw [value_rim,hn,hS,neg_zsmul,add_neg_cancel]
  simpa only [ZeroLink,newRim] using bound
