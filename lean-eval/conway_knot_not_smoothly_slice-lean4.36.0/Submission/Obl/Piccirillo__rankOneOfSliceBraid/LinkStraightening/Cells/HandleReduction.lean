-- Adapted from this LOT tree, o088/x0337 at 9084d9d, Submission/Obl/Piccirillo__plApproximationOnOpenSet/HandleReduction.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells.CriticalAttachments
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells.Vertices
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.BallChart
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells.CellFilling

open Set Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs Submission.Lib.PolyhedralBoundary Submission.Lib.PolyhedralTorus
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

private theorem start_mesh_vertices {M : SimplicialComplex ℝ R3} (hM : M.faces.Finite)
    (hc : IsCompact M.space) (h : R3 ≃ₜ R3) {W : Set R3} (hw : frontier M.space ⊆ interior W)
    (hcov : AffineCoverOn h W) :
    ∃ g : R3 ≃ₜ R3, EqOn g h (interior M.space)ᶜ ∧
      ∀ x ∈ frontier M.space ∪ meshSkeleton M 1, HasAffineFormulasAt g x := by
  classical
  let A := M.space \ interior W
  have hA : IsCompact A := hc.diff isOpen_interior
  have hAi : A ⊆ interior M.space :=
    fun x hx => by_contra fun hm => hx.2 (hw ⟨subset_closure hx.1,hm⟩)
  have hloc : ∀ x ∈ interior M.space \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V :=
    fun x hx => ⟨W,by_contra fun hn => hx.2 ⟨interior_subset hx.1,hn⟩,hcov⟩
  let I := (hM.toFinset.biUnion id).filter fun x => x ∈ interior M.space
  obtain ⟨g,K,hK,hKU,hfix,hI⟩ := straighten_vertices h isOpen_interior hA hAi hloc I
    (fun _ hx => (Finset.mem_filter.mp hx).2)
  have onbd {x : R3} (hx : x ∈ frontier M.space) : HasAffineFormulasAt g x := by
    have hout : x ∉ K := fun hm => hx.2 (hKU hm)
    exact (hasAffineFormulasAt_of_cover (hw hx) hcov).congr
      (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds hout) fun _ hy => (hfix hy).symm)
  refine ⟨g,hfix.mono (compl_subset_compl.mpr hKU),?_⟩
  rintro x (hx | ⟨s,hs,hsc,hx⟩)
  · exact onbd hx
  obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 from
    hsc.antisymm (Finset.card_pos.mpr (M.nonempty_of_mem_faces hs)))
  have ex : x = p := by simpa [faceHull] using hx
  subst p
  by_cases hi : x ∈ interior M.space
  · have hm : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨{x},hM.mem_toFinset.mpr hs,Finset.mem_singleton_self _⟩,hi⟩
    obtain ⟨B,hB⟩ := (hI x hm).2
    exact ⟨{B.toAffineMap},hB.mono fun y hy => ⟨B.toAffineMap,Finset.mem_singleton_self _,hy⟩⟩
  · exact onbd ⟨subset_closure (M.convexHull_subset_space hs hx),hi⟩

private theorem formulas_on_compact_of_germs (g : R3 ≃ₜ R3) {D : Set R3}
    (hc : IsCompact D) (hg : ∀ x ∈ D, HasAffineFormulasAt g x) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ D, ∃ L ∈ F, g x = L x := by
  obtain ⟨W,hW,hcov⟩ := cover_near_compact hc (fun x hx => by
    obtain ⟨V,_,hi,hV⟩ := (hg x hx).small_cover g.continuous isOpen_univ (mem_univ x)
    exact ⟨V,hi,hV⟩)
  obtain ⟨F,hF⟩ := formulas_of_cover hcov
  exact ⟨F,fun x hx => hF x (interior_subset (hW hx))⟩

/-- Straightening just one segment and one triangle relative to their entire rims
suffices for an arbitrary finite two-skeleton, including the exterior marking. -/
theorem skeleton_of_critical_attachments (edge : FullBoundaryStraightening 2)
    (disk : FullBoundaryStraightening 3) (P : Set R3) (h : R3 ≃ₜ R3) (hb : BoundaryMap P h)
    (near : ∃ W : Set R3, frontier P ⊆ interior W ∧ AffineCoverOn h W) :
    ∃ (e : R3 ≃ₜ R3) (T : Finset (Fin 4 → R3)), EqOn e h (interior P)ᶜ ∧
      (⋃ t ∈ T, solid t) = P ∧ (∀ t ∈ T, AffineIndependent ℝ t) ∧
      (∀ t ∈ T, ∀ u ∈ T, t ≠ u → Disjoint (solid t) (interior (solid u))) ∧
      ∀ t ∈ T, ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, e x = L x := by
  classical
  obtain ⟨hc,hr,_,N,hN,hfr,_⟩ := hb
  obtain ⟨W,hw,hcov⟩ := near
  have hcuts : HasCutPlanes (frontier P) := hfr ▸ cuts_complex N hN
  obtain ⟨F,hF⟩ := hcuts
  let M := complex (ofForms F) P
  let B := complex (ofForms F) (frontier P)
  obtain ⟨hP,hB,hBM⟩ : M.space = P ∧ B.space = frontier P ∧ B ≤ M :=
    triangulate_closed_region hc (hF _ (fun _ => mem_ofForms))
  have hMs := faces_finite (ofForms F) P
  have hBMfr : B.space = frontier M.space := hP.symm ▸ hB
  obtain ⟨f,hf,hfv⟩ := start_mesh_vertices (M := M) hMs (hP.symm ▸ hc) h (hP.symm ▸ hw) hcov
  obtain ⟨g,K,hK,hKU,hg,h1⟩ := straighten_next_skeleton (M := M) (B := B) (by decide : 1 ≤ 1)
    edge hMs hBM hBMfr f hfv
  obtain ⟨e,S,hS,hSU,he,h2⟩ := straighten_next_skeleton (M := M) (B := B) (by decide : 1 ≤ 2)
    disk hMs hBM hBMfr g h1
  obtain ⟨T,hT,hTi,hsep⟩ := full_tetrahedral_mesh M hMs (hP.symm ▸ hr)
  refine ⟨e,T,hP ▸ ((he.mono (compl_subset_compl.mpr hSU)).trans
    ((hg.mono (compl_subset_compl.mpr hKU)).trans hf)),hT.trans hP,fun t ht => (hTi t ht).1,hsep,?_⟩
  intro t ht
  obtain ⟨hi,s,hs,hsc,heq⟩ := hTi t ht
  have hsolid : solid t = faceHull s := congrArg (convexHull ℝ) heq
  have hct : IsCompact (solid t) := (finite_range t).isCompact_convexHull ℝ
  apply formulas_on_compact_of_germs e (hct.of_isClosed_subset isClosed_frontier hct.isClosed.frontier_subset)
  intro x hx
  have hR : x ∈ faceRim s := by
    rw [faceRim_eq_frontier hsc (M.indep hs),← hsolid]
    exact hx
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hR
  have hcard : (s.erase i).card = 3 := by rw [Finset.card_erase_of_mem hi,hsc]
  exact h2 x (Or.inr ⟨s.erase i,M.down_closed hs (Finset.erase_subset ..)
    (Finset.card_pos.mp (by omega)),hcard.le,hxi⟩)

/-- The exact open-set theorem from its three local geometric inputs. The ball
input supplies just an unmarked forward-affine chart. -/
theorem approximation_of_critical_attachments (edge : FullBoundaryStraightening 2)
    (disk : FullBoundaryStraightening 3)
    (ball : ∀ (t : Fin 4 → R3) (e : R3 ≃ₜ R3), AffineIndependent ℝ t →
      (∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ x ∈ frontier (solid t), ∃ L ∈ F, e x = L x) →
      ∃ q : solid t ≃ₜ (e '' solid t), HasAffineFormulas q (solid t))
    (U A : Set R3) (h : R3 ≃ₜ R3) (ho : IsOpen U) (hc : IsCompact A)
    (hin : A ⊆ U) (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V := by
  apply approximation_of_skeleton_and_ball (skeleton_of_critical_attachments edge disk) _ U A h ho hc hin hloc
  intro t e hi hF
  obtain ⟨q,hq⟩ := ball t e hi hF
  exact fill_of_unparameterized_ball t e hi hF q hq

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells
