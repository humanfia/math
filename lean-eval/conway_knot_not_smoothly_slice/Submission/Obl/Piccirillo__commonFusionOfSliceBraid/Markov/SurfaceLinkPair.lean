-- The marked neighborhoods and the orientation transfer adapt this tree's
-- o053/x0123 Reduction.lean (baa095e) and MatchedTubes.lean (01c702b).
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.TubePatching
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.SurfaceComparison
import Submission.Lib.LocalTorusComparison
import Submission.Obl.Piccirillo__productTubeOfEdgeCircle.PolygonChart
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks

open Set Geometry Function Filter LeanEval.KnotTheory
open Lib.PolygonalMoves Lib.OrientedPolygonMoves Lib.PolyhedralPairs Lib.PolyhedralTorus
open Lib.LocalTorusComparison (LocalTubeMatching)
open Lib.TorusChartGluing (paste_model_filling extend_fixed_region)
open Piccirillo__triangleMovesOfFinitePLLinkMap (carrier loop_range image_carries)
open scoped Topology
noncomputable section

private theorem match_single_core (tubes : LocalTubeMatching) (b : AffineBasis (Fin 4) ℝ R3)
    (P Q : PLKnot) (U : Set R3) (H : solid b ≃ₜ solid b) (hp : P.IsSimple) (hq : Q.IsSimple)
    (op : IsOpen U) (hPU : P.image ⊆ U) (hUD : U ⊆ interior (solid b)) (hQD : Q.image ⊆ interior (solid b))
    (hbd : FixesBoundary H) (hPQ : Carries H P.image Q.image) :
    ∃ (k : solid b ≃ₜ solid b) (V : Set R3), (∀ x : solid b, x.val ∉ U → k x = H x) ∧
      Carries k P.image Q.image ∧ IsOpen V ∧ P.image ⊆ V ∧ V ⊆ U ∧ HasAffineFormulas k V := by
  obtain ⟨e, he, ePL⟩ := Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hp (hPU.trans hUD)
  obtain ⟨f, hf, fPL⟩ := Piccirillo__productTubeOfEdgeCircle.TubeModel.chart_of_polygon hq hQD
  obtain ⟨p,q,t,hpl,hql,hpe,hqf,hpU,toff,ht⟩ := tubes b e f H U ePL fPL hbd
    (by simpa only [he,hf] using hPQ) op (he ▸ hPU) hUD
  obtain ⟨k,koff,hk,V,opened,hPV,inV,form⟩ := paste_model_filling p q hpl hql t ht Piccirillo.fillModelSolidTorusBoundary
  rw [hpe,he] at hPV
  refine ⟨k,V,fun x hx => (koff x (fun inside => hx (hpU inside))).trans (toff x hx),?_,opened,hPV,inV.trans hpU,form⟩
  simpa only [hpe,he,hqf,hf] using hk

/-- Matching local product tubes gives a compact ambient identification that
is already piecewise affine on neighborhoods of all oriented link components. -/
theorem affine_near_links_of_tube_matching (tubes : LocalTubeMatching) (L M : Set PLKnot)
    (h : R3 ≃ₜ R3) (K : Set R3) (hL : IsLink L) (hM : IsLink M) (hK : IsCompact K)
    (hfix : EqOn h id Kᶜ) (hc : CarriesLink h L M) :
    ∃ g : R3 ≃ₜ R3, CompactAmbient g ∧ (∀ x ∈ carrier L, AffineGerm g x) ∧ CarriesLink g L M := by
  have : Finite L := hL.1.to_subtype
  obtain ⟨b, hb⟩ := enclosing_solid ((hK.union (carrier_isCompact hL.1)).union
    (carrier_isCompact hM.1))
  have hKD := subset_union_left.trans (subset_union_left.trans hb)
  have hLD := subset_union_right.trans (subset_union_left.trans hb)
  have hMD := subset_union_right.trans hb
  obtain ⟨H, Hbd, Hval⟩ := restrict_supported h hKD hfix
  obtain ⟨U, hU, sep⟩ := separating_component_neighborhoods hL hLD
  have im (P : L) : ∃ Q ∈ M, h '' P.val.image = Q.image := by
    obtain ⟨Q, hQ, hPQ⟩ := hc.1 P P.property
    exact ⟨Q, hQ, image_carries hPQ⟩
  choose Q hQ hPQ using im
  obtain ⟨W, hW⟩ : ∃ W : L → Set R3, ∀ i, IsOpen (W i) ∧ i.val.image ⊆ W i ∧
      W i ⊆ interior (solid b) ∧
      ∀ k : solid b ≃ₜ solid b, (∀ x : solid b, x.val ∉ W i → k x = x) →
        Carries k i.val.image i.val.image →
        ∃ s : ℝ ≃o ℝ, (∀ t, s (t+1) = s t+1) ∧
          ∀ (t : ℝ) (x : solid b), x.val = loop i.val t → (k x).val = loop i.val (s t) := by
    choose W hW using fun i : L => orientation_neighborhood i.val (hL.2.1 _ i.property)
      ((subset_iUnion₂_of_subset i.val i.property Subset.rfl).trans hLD)
    exact ⟨W, hW⟩
  have hqD (P : L) : (Q P).image ⊆ interior (solid b) :=
    (subset_iUnion₂_of_subset (Q P) (hQ P) Subset.rfl).trans hMD
  have hloc (P : L) := match_single_core tubes b P.val (Q P) (U P ∩ W P) H
    (hL.2.1 _ P.property) (hM.2.1 _ (hQ P)) ((hU P).1.inter (hW P).1)
    (subset_inter (hU P).2.1 (hW P).2.1) (inter_subset_left.trans (hU P).2.2) (hqD P) Hbd (by
      intro x
      rw [Hval, ← hPQ P]
      exact h.injective.mem_set_image.symm)
  choose k V kout kcarry vOpen pV inUW aff using hloc
  have inU (i : L) := (inUW i).trans inter_subset_left
  obtain ⟨G, gU, gout⟩ := patch_homeomorphs H (fun P : L => Subtype.val ⁻¹' U P)
    (fun _ _ hn => (sep hn).preimage Subtype.val) k
    (fun i x hx => kout i x (fun H => hx H.1))
  have gbd : FixesBoundary G := by
    intro x hx
    rw [gout, Hbd x hx]
    rintro hmem
    obtain ⟨P, hP⟩ := mem_iUnion.mp hmem
    exact hx.2 ((hU P).2.2 hP)
  have compactD : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  obtain ⟨g,onSolid,off⟩ := extend_fixed_region compactD.isClosed G gbd
  have agree (P : L) (x : R3) (hx : x ∈ P.val.image) :
      ∃ z : solid b, z.val = x ∧ g x = (k P z).val := by
    have hu := (hU P).2.1 hx
    let z : solid b := ⟨x,interior_subset ((hU P).2.2 hu)⟩
    exact ⟨z,rfl,(onSolid z).trans (congrArg Subtype.val (gU P hu))⟩
  have near (x : R3) (hx : x ∈ carrier L) : AffineGerm g x := by
    obtain ⟨p,hp,hx⟩ := mem_iUnion₂.mp hx
    let i : L := ⟨p,hp⟩
    obtain ⟨F,form⟩ := aff i
    refine ⟨F,Filter.mem_of_superset ((vOpen i).mem_nhds (pV i hx)) ?_⟩
    intro y hy
    have hu := inU i hy
    let z : solid b := ⟨y,interior_subset ((hU i).2.2 hu)⟩
    obtain ⟨A,hA,eq⟩ := form z hy
    exact ⟨A,hA,(onSolid z).trans ((congrArg Subtype.val (gU i hu)).trans eq)⟩
  have transfer {P : L} {R : PLKnot} (hcR : Submission.Lib.OrientedBraidClosure.Carries h
      (loop P.val) (loop R)) : Submission.Lib.OrientedBraidClosure.Carries g (loop P.val) (loop R) := by
    let c := (k P).trans H.symm
    have same : Carries H P.val.image (Q P).image := by
      intro x
      rw [Hval, ← hPQ P]
      exact h.injective.mem_set_image.symm
    have keep : Carries c P.val.image P.val.image := by
      intro x
      rw [same (c x)]
      change _ ↔ (H (H.symm (k P x))).val ∈ (Q P).image
      rw [H.apply_symm_apply]
      exact kcarry P x
    obtain ⟨s, hper, hclock⟩ := (hW P).2.2.2 c
      (fun x hx => H.symm_apply_eq.mpr (kout P x (fun H => hx H.2))) keep
    obtain ⟨q, hq, heq⟩ := hcR
    refine ⟨s.trans q, fun t => ?_, fun t => ?_⟩
    · change q (s (t+1)) = q (s t)+1
      rw [hper, hq]
    · obtain ⟨x, hx, hgx⟩ := agree P (loop P.val t) (loop_range _ ▸ mem_range_self t)
      have hkc : (k P x).val = h (loop P.val (s t)) := by
        rw [← hclock t x hx, ← Hval]
        exact congrArg Subtype.val (H.apply_symm_apply (k P x)).symm
      exact hgx.trans (hkc.trans (heq _))
  refine ⟨g, ⟨solid b, compactD, off⟩, near, ?_, ?_⟩
  · intro P hP
    obtain ⟨R, hR, hr⟩ := hc.1 P hP
    exact ⟨R, hR, transfer (P := ⟨P,hP⟩) hr⟩
  · intro R hR
    obtain ⟨P, hP, hr⟩ := hc.2 R hR
    exact ⟨P, hP, transfer (P := ⟨P,hP⟩) hr⟩

/-- An oriented link pair follows from product tube matching and relative
straightening in dimensions one and two. -/
theorem polygon_pair_of_surface_straightening (tubes : LocalTubeMatching)
    (segments : SegmentStraightening) (triangles : TriangleStraightening)
    (L M : Set PLKnot) (h : R3 ≃ₜ R3) (K : Set R3) (hL : IsLink L) (hM : IsLink M)
    (hK : IsCompact K) (fix : EqOn h id Kᶜ) (carry : CarriesLink h L M) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ CarriesLink g L M := by
  obtain ⟨k,supported,loc,match_⟩ := affine_near_links_of_tube_matching tubes L M h K hL hM hK fix carry
  obtain ⟨g,pl,eq⟩ := extend_link_germ segments triangles L hL.1 k supported loc
  exact ⟨g,pl,carries_of_eq_on_carrier match_ eq⟩

end
end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks
