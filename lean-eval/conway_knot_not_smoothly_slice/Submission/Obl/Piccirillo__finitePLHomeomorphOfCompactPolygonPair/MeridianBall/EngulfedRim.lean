-- Adapted from this LOT tree, o156 (x0398, x0441), d1a9055, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/EngulfedRim.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.BallCaps
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.OuterLevels
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.PasteCaps
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall.Plateau

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall

noncomputable section

/-- Suppose a PL ball inside the prescribed open side engulfs the inner
rim of a marked PL annulus. Cutting that annulus along a regular level of
the ball depth, and capping the outermost cuts simultaneously, gives a
proper marked PL spanning disk. The original core need only be continuous. -/
theorem fill_engulfed_rim (p : AffineBasis (Fin 3) ℝ Plane) {C : Set Plane}
    (cc : IsCompact C) (ci : C ⊆ interior (triangle p)) (u : Plane → R3)
    (uc : Continuous u) (ui : InjOn u (triangle p))
    (F : Finset (Plane →ᵃ[ℝ] R3)) (hF : ∀ x ∈ triangle p \ interior C, ∃ L ∈ F, u x = L x)
    {U : Set R3} (us : MapsTo u (interior (triangle p)) U)
    (b : AffineBasis (Fin 4) ℝ R3) {N : Set R3} (d : solid b ≃ₜ N) (df : ChartFormulas d)
    (nu : N ⊆ U) (outer : MapsTo u (frontier (triangle p)) Nᶜ) (inner : MapsTo u (frontier C) (interior N)) :
    ∃ (Q : Set R3) (f : triangle p ≃ₜ Q), ChartFormulas f ∧
      (∀ x : triangle p, x.val ∈ frontier (triangle p) → (f x).val = u x.val) ∧
      ∀ x : triangle p, x.val ∈ interior (triangle p) → (f x).val ∈ U := by
  classical
  let T := triangle p
  obtain ⟨w,wc,⟨A,hA⟩,bound,pos,section'⟩ := ball_depth b d df
  have zr (x : Plane) (hx : x ∈ frontier T) : w (u x) = 0 :=
    le_antisymm (not_lt.mp (fun hp => outer hx (interior_subset ((pos _).mp hp)))) (bound _).1
  obtain ⟨a,H,ab,Hc,Hf,Hb,Hout,He⟩ := plateau_height p cc ci (w ∘ u) (wc.comp uc) zr
    (fun x hx => (pos _).mpr (inner hx)) (Finset.image₂ AffineMap.comp A F) (by
      intro x hx
      obtain ⟨L,hL,hl⟩ := hF x hx
      obtain ⟨M,hM,hm⟩ := hA (u x)
      exact ⟨M.comp L,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,hm.trans (congrArg M hl)⟩)
  obtain ⟨r,hr,M,ms,mr,md,small⟩ := outer_level_disks p H Hc Hf Hb Hout (a := 0) le_rfl ab.1
  obtain ⟨B,k,kf,bn,_,bin,bfr⟩ := section' r ⟨hr.1,hr.2.trans_le ab.2⟩
  let J (i : M) := i.val
  have jt i : (J i).closedRegion ⊆ T := (ms i.val i.2).trans interior_subset
  have rim_in (i : M) : (J i).carrier ⊆ (J i).closedRegion :=
    (J i).closedRegion_eq_union.symm ▸ subset_union_right
  have hl i {x} (hx : x ∈ (J i).carrier) : x ∉ C ∧ w (u x) = r := by
    have eq := mr i.val i.2 x hx
    have cut := He x (jt i (rim_in i hx)) (eq.trans_lt hr.2)
    exact ⟨cut.1,cut.2.symm.trans eq⟩
  have dis : Pairwise fun i j => Disjoint (u '' (J i).carrier) (u '' (J j).carrier) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have eq' := ui (jt j (rim_in j hy)) (jt i (rim_in i hx)) eq
    exact disjoint_left.mp (md hij) (rim_in i hx) (eq' ▸ rim_in j hy)
  obtain ⟨P,c,cf,ps,cr,ch,cd⟩ := simultaneous_ball_caps b k kf J (fun _ => u)
    (fun _ => uc.continuousOn) (fun i => ui.mono ((rim_in i).trans (jt i)))
    (fun i x hx => bfr.symm.subset (hl i hx).2) dis (fun _ => F)
    (fun i x hx => hF x ⟨jt i (rim_in i hx),fun h => (hl i hx).1 (interior_subset h)⟩)
  let K := T \ ⋃ i, (J i).interiorRegion
  have kept {x} (hx : x ∈ K) : x ∉ C ∧ w (u x) ≤ r := by
    have le : H x ≤ r := by
      by_cases hm : ∃ i : M, x ∈ (J i).closedRegion
      · obtain ⟨i,hi⟩ := hm
        have rim := ((J i).closedRegion_eq_union.subset hi).resolve_left
          (fun h => hx.2 (mem_iUnion.mpr ⟨i,h⟩))
        exact (mr i.val i.2 x rim).le
      · exact (small x fun j hj h => hm ⟨⟨j,hj⟩,h⟩).le
    have cut := He x hx.1 (le.trans_lt hr.2)
    exact ⟨cut.1,cut.2.symm.le.trans le⟩
  obtain ⟨Q,f,ff,fu,fc,_⟩ := paste_polygon_caps J (compact_triangle p) jt md u uc.continuousOn ui c cf
    cr cd (interior B) ch (fun x hx h => (kept hx).2.not_gt (bin.subset h))
    F (fun x hx => hF x ⟨hx.1,fun hi => (kept hx).1 (interior_subset hi)⟩)
  refine ⟨Q,f,ff,fun x hx => fu x ?_,fun x hx => ?_⟩
  · rintro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact hx.2 (ms i.val i.2 ((J i).closedRegion_eq_union.symm.subset (Or.inl hi)))
  · by_cases hm : x.val ∈ ⋃ i, (J i).interiorRegion
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hm
      let y : (J i).closedRegion := ⟨x.val,(J i).closedRegion_eq_union.symm.subset (Or.inl hi)⟩
      change (f ⟨y.val,jt i y.2⟩).val ∈ U
      rw [fc i y]
      exact nu (bn (ps i (c i y).2))
    · rw [fu x hm]
      exact us hx

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MeridianBall
