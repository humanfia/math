import Submission.Lib.PolygonalMoves
import Submission.Lib.TorusChartGluing
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.CompactRegion

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening

open Set Filter Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolygonalMoves
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
open scoped Topology

/-- Compactly supported relative PL approximation in an open subset of three-space. -/
def OpenApproximation : Prop :=
  ∀ (U A : Set R3) (h : R3 ≃ₜ R3), IsOpen U → IsCompact A → A ⊆ U →
    (∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V

/-- Approximate in the complement of the compact marking. The final support can grow
past the original ball since the sought link equivalence is ambient. -/
theorem extend_marked_germ (approx : OpenApproximation) {D S : Set R3} (k : D ≃ₜ D)
    (hD : IsCompact D) (hS : IsCompact S) (hb : FixesBoundary k) (hn : PLNear k S) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ ∀ x : D, x.val ∈ S → g x = (k x).val := by
  classical
  obtain ⟨T, ht, hi, hd, hT⟩ := hn
  obtain ⟨H, hH, hoff⟩ := Submission.Lib.TorusChartGluing.extend_fixed_region hD.isClosed k hb
  let A := D \ interior T.space
  have away (x : R3) (hx : x ∉ A) : HasAffineFormulasAt H x := by
    by_cases hxD : x ∈ D
    · have hxT : x ∈ interior T.space := by_contra fun nh => hx ⟨hxD,nh⟩
      let F := ht.toFinset
      choose L hL using fun s : F => hT s.val (ht.mem_toFinset.mp s.property)
      refine ⟨Finset.univ.image L, ?_⟩
      filter_upwards [mem_interior_iff_mem_nhds.mp hxT] with y hy
      obtain ⟨s,hs,hyS⟩ := SimplicialComplex.mem_space_iff.mp hy
      let t : F := ⟨s,ht.mem_toFinset.mpr hs⟩
      let p : D := ⟨y,interior_subset (hd hy)⟩
      exact ⟨L t,Finset.mem_image_of_mem _ (Finset.mem_univ t),(hH p).trans (hL t p hyS)⟩
    · refine ⟨{AffineMap.id ℝ R3}, ?_⟩
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hxD] with y hy
      exact ⟨_,Finset.mem_singleton_self _,hoff hy⟩
  have sub : A ⊆ Sᶜ := fun _ hx hm => hx.2 (hi hm)
  obtain ⟨g,C,hC,hCS,eq,loc⟩ := approx Sᶜ A H hS.isClosed.isOpen_compl (hD.diff isOpen_interior)
    sub (by
      intro x hx
      obtain ⟨V,_,hV,form⟩ := (away x hx.2).small_cover H.continuous isOpen_univ (mem_univ x)
      exact ⟨V,hV,form⟩)
  have agree (x : R3) (hx : x ∈ S) : g x = H x := eq (fun h => hCS h hx)
  refine ⟨g,?_,fun x hx => (agree x hx).trans (hH x)⟩
  obtain ⟨V, hv, F, hF, affine⟩ := cover_near_compact (f := g) (hD.union hC) (by
    intro x _
    by_cases hs : x ∈ S
    · have ho := hC.isClosed.isOpen_compl.mem_nhds (x := x) (fun h => hCS h hs)
      have germ := (away x (fun h => sub h hs)).congr (eq.eventuallyEq_of_mem ho).symm
      obtain ⟨W,_,hw,hc⟩ := germ.small_cover g.continuous isOpen_univ (mem_univ x)
      exact ⟨W,hw,hc⟩
    · obtain ⟨W,_,hw,hc⟩ := loc x hs
      exact ⟨W,hw,hc⟩)
  refine ⟨F,affine,fun x hx => ?_⟩
  have hout : x ∉ D ∪ C := by
    intro h
    obtain ⟨t,ht,hin⟩ := mem_iUnion₂.mp (hF.symm ▸ interior_subset (hv h))
    exact hx t ht hin
  exact (eq (fun h => hout (Or.inr h))).trans (hoff (fun h => hout (Or.inl h)))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening
