-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/CompactRegion.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers
import Submission.Lib.PolyhedralBoundary
import Submission.Lib.PolyhedralCollar

open LeanEval.KnotTheory Set Filter Topology
open Submission.Lib.AffineArrangement Submission.Lib.PolyhedralPairs
open Submission.Lib.CubicalNeighborhood Submission.Lib.PolyhedralRegions
open Submission.Lib.PolyhedralBoundary Submission.Lib.PolyhedralTorus

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- A compact family of points with local affine covers has one finite affine cover
whose interior contains the whole family. -/
theorem cover_near_compact {f : R3 → R3} {S : Set R3} (hc : IsCompact S)
    (hloc : ∀ x ∈ S, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn f V) :
    ∃ V : Set R3, S ⊆ interior V ∧ AffineCoverOn f V := by
  classical
  choose V hxV hV using fun x : S => hloc x x.2
  obtain ⟨I, hI⟩ := hc.elim_finite_subcover (fun i => interior (V i))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩)
  choose T heq hT using hV
  let F := I.biUnion T
  let W := ⋃ t ∈ F, solid t
  have sub (i : S) (hi : i ∈ I) : V i ⊆ W := by
    rw [← heq i]
    exact iUnion₂_subset fun t ht y hy => mem_iUnion₂.mpr ⟨t, Finset.mem_biUnion.mpr ⟨i, hi, ht⟩, hy⟩
  refine ⟨W, hI.trans (iUnion₂_subset fun i hi => interior_mono (sub i hi)), F, rfl, ?_⟩
  intro t ht
  obtain ⟨i, _, hti⟩ := Finset.mem_biUnion.mp ht
  exact hT i t hti

/-- Enclose the exceptional compactum in a regular closed region. The given map has
one finite affine cover across its entire frontier and a compatible boundary mesh. -/
theorem exists_polyhedral_core {U A : Set R3} (h : R3 ≃ₜ R3)
    (ho : IsOpen U) (hc : IsCompact A) (hAU : A ⊆ U)
    (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) :
    ∃ K : Set R3, A ⊆ interior K ∧ K ⊆ U ∧ BoundaryMap K h ∧
      ∃ W : Set R3, frontier K ⊆ interior W ∧ AffineCoverOn h W := by
  classical
  obtain ⟨C, r, _, hA, hU, hK, hreg, hsurf⟩ := exists_boxRegion hc ho hAU
  let K := boxRegion C r
  have hfr : frontier K ⊆ U \ A :=
    fun x hx => ⟨hU (hK.isClosed.frontier_subset hx), fun ha => hx.2 (hA ha)⟩
  obtain ⟨W, hW, hcov⟩ := cover_near_compact
    (hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset)
    (fun x hx => hloc x (hfr hx))
  obtain ⟨F, _, hF⟩ := boxRegion_cuts C r
  obtain ⟨G, hG⟩ := cover_cuts hcov
  let B := ofForms (F ∪ G)
  have hcut : IsUnionOfCells B (frontier K) := fun x hx y hy =>
    hF x hx y (fun l hl => hy l (mem_ofForms (Finset.mem_union_left G hl)))
  obtain ⟨_, hspace, _⟩ := triangulate_closed_region hK hcut
  refine ⟨K, hA, hU, ⟨hK, hreg, hsurf, complex B (frontier K), faces_finite _ _, hspace, ?_⟩,
    W, hW, hcov⟩
  intro s hs
  obtain ⟨x, hx, hsub⟩ := hull_subset_cell_of_face hs
  obtain ⟨L, hL⟩ := hG x (interior_subset (hW hx))
  exact ⟨L, fun y hy => hL y (fun l hl => hsub hy l (mem_ofForms (Finset.mem_union_right F hl)))⟩

/-- Paste an arbitrary new map of the closed region onto the old image when the
boundary values agree. -/
theorem paste_filling {K : Set R3} (hK : IsClosed K) (h : R3 ≃ₜ R3)
    (d : K ≃ₜ (h '' K)) (hb : ∀ x : K, x.val ∈ frontier K → (d x).val = h x) :
    ∃ g : R3 ≃ₜ R3, (∀ x : K, g x = (d x).val) ∧ EqOn g h Kᶜ := by
  obtain ⟨g, hg, hoff⟩ := Submission.Lib.PolyhedralCollar.paste_region hK h d hb
  exact ⟨g, hg, hoff.mono (compl_subset_compl.mpr interior_subset)⟩

/-- At a joining surface the formula at each nearby point comes from the finite
family on one side or the finite family on the other. -/
theorem local_covers_after_replacement {U A K : Set R3} (ho : IsOpen U) (h g : R3 ≃ₜ R3)
    (hA : A ⊆ interior K) (hoff : EqOn g h Kᶜ)
    (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V)
    (F : Finset (R3 →ᵃ[ℝ] R3)) (hin : ∀ y ∈ K, ∃ L ∈ F, g y = L y) :
    ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V := by
  classical
  intro x hx
  apply HasAffineFormulasAt.small_cover _ g.continuous ho hx
  by_cases hi : x ∈ interior K
  · exact ⟨F, Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hi) hin⟩
  obtain ⟨V, hv, hcov⟩ := hloc x ⟨hx, fun ha => hi (hA ha)⟩
  obtain ⟨G, hG⟩ := hasAffineFormulasAt_of_cover hv hcov
  refine ⟨F ∪ G, ?_⟩
  filter_upwards [hG] with y hy
  by_cases hyK : y ∈ K
  · obtain ⟨L, hl, he⟩ := hin y hyK
    exact ⟨L, Finset.mem_union_left G hl, he⟩
  · obtain ⟨L, hl, he⟩ := hy
    exact ⟨L, Finset.mem_union_right F hl, (hoff hyK).trans he⟩

/-- A PL filling of the compact region suffices for the open-set problem. -/
theorem replace_on_core {U A K : Set R3} (ho : IsOpen U) (h : R3 ≃ₜ R3)
    (hA : A ⊆ interior K) (hK : IsClosed K)
    (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V)
    (d : K ≃ₜ (h '' K)) (hb : ∀ x : K, x.val ∈ frontier K → (d x).val = h x)
    (hd : HasAffineFormulas d K) :
    ∃ g : R3 ≃ₜ R3, EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V := by
  obtain ⟨g, hg, hoff⟩ := paste_filling hK h d hb
  obtain ⟨F, hF⟩ := hd
  refine ⟨g, hoff, local_covers_after_replacement ho h g hA hoff hloc F ?_⟩
  intro y hy
  obtain ⟨L, hL, he⟩ := hF ⟨y, hy⟩ hy
  exact ⟨L, hL, (hg ⟨y, hy⟩).trans he⟩

/-- Reduce relative approximation on any open set to the finite relative extension
problem on compact polyhedral regions with a prescribed boundary germ. -/
theorem approximation_of_relative_filling
    (fill : ∀ (K : Set R3) (h : R3 ≃ₜ R3), BoundaryMap K h →
      (∃ W : Set R3, frontier K ⊆ interior W ∧ AffineCoverOn h W) →
      ∃ d : K ≃ₜ (h '' K), (∀ x : K, x.val ∈ frontier K → (d x).val = h x) ∧
        HasAffineFormulas d K)
    (U A : Set R3) (h : R3 ≃ₜ R3) (ho : IsOpen U) (hc : IsCompact A)
    (hAU : A ⊆ U) (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V := by
  obtain ⟨K, hin, hU, hb, hW⟩ := exists_polyhedral_core h ho hc hAU hloc
  obtain ⟨d, he, hd⟩ := fill K h hb hW
  obtain ⟨g, hoff, hg⟩ := replace_on_core ho h hin hb.1.isClosed hloc d he hd
  exact ⟨g, K, hb.1, hU, hoff, hg⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
