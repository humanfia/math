-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/OpenPL.lean.
import Submission.Lib.AffineArrangement
import Submission.Lib.CubicalNeighborhood
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.FinitePL

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression

open LeanEval.KnotTheory Set Filter
open Submission.Lib.AffineArrangement Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralPairs Submission.Lib.PolygonalMoves
open scoped Topology

/-- The parameters of the relative approximation on an open set in o088. -/
def OpenPLApproximation : Prop :=
  ∀ (U A : Set R3) (h : R3 ≃ₜ R3),
    IsOpen U → IsCompact A → A ⊆ U →
    (∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V) →
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn g V

/-- A tetrahedral affine cover can be restricted to any smaller simplex by
cutting it with the barycentric coordinate planes of both covers. -/
theorem affineCoverOn_simplex {f : R3 → R3} {V : Set R3} (hf : AffineCoverOn f V)
    (b : AffineBasis (Fin 4) ℝ R3) (hb : solid b ⊆ V) : AffineCoverOn f (solid b) := by
  classical
  obtain ⟨F,hF⟩ := cover_cuts hf
  let G := Finset.univ.image b.coord
  let T := ofForms (F ∪ G)
  have hs : ∀ x ∈ solid b, Dc T x ⊆ solid b := by
    intro x hx y hy
    change _ ∈ convexHull ℝ (range b) at hx ⊢
    rw [b.convexHull_eq_nonneg_coord] at hx ⊢
    intro i
    exact hy _ (mem_ofForms (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i,Finset.mem_univ _,rfl⟩))) (hx i)
  have hc : IsCompact (solid b) := (finite_range b).isCompact_convexHull ℝ
  have hr : closure (interior (solid b)) = solid b :=
    ((convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior
      ⟨_, b.centroid_mem_interior_convexHull⟩).trans hc.isClosed.closure_eq
  apply affineCover_of_triangulation (complex T (solid b)) (faces_finite ..)
    (space_eq_of_cells hc.isBounded hs) hr
  intro s hface
  obtain ⟨x,hx,hsub⟩ := hull_subset_cell_of_face hface
  obtain ⟨L,hL⟩ := hF x (hb hx)
  exact ⟨L, fun y hy => hL y (fun l hl => hsub hy l (mem_ofForms (Finset.mem_union_left G hl)))⟩

theorem simplex_in_nhds {x : R3} {W : Set R3} (hW : W ∈ 𝓝 x) :
    ∃ b : AffineBasis (Fin 4) ℝ R3, x ∈ interior (solid b) ∧ solid b ⊆ W := by
  have hh := exists_mem_interior_convexHull_affineBasis hW
  have hd : Module.finrank ℝ R3 + 1 = 4 := by simp [R3]
  rw [hd] at hh
  exact hh

/-- Points where the map has finitely many affine tetrahedra on a neighborhood. -/
def affineLocus (f : R3 → R3) : Set R3 :=
  {x | ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn f V}

theorem isOpen_affineLocus (f : R3 → R3) : IsOpen (affineLocus f) :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨V,hx,hV⟩ =>
    Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun _ hy => ⟨V,hy,hV⟩

private theorem transfer_cover {f g : R3 → R3} {V : Set R3} (hf : AffineCoverOn f V)
    (he : EqOn g f V) : AffineCoverOn g V := by
  obtain ⟨T,rfl,hT⟩ := hf
  refine ⟨T,rfl,fun t ht => ?_⟩
  obtain ⟨hi,L,hL⟩ := hT t ht
  exact ⟨hi,L,fun y hy => (he (mem_iUnion₂.mpr ⟨t,ht,hy⟩)).trans (hL hy)⟩

theorem affineLocus_of_eventuallyEq {f g : R3 → R3} {x : R3}
    (hx : x ∈ affineLocus f) (he : g =ᶠ[𝓝 x] f) : x ∈ affineLocus g := by
  obtain ⟨V,hxV,hV⟩ := hx
  obtain ⟨b,hb,hs⟩ := simplex_in_nhds (inter_mem (isOpen_interior.mem_nhds hxV) he)
  exact ⟨solid b,hb,transfer_cover (affineCoverOn_simplex hV b
    (fun y hy => interior_subset (hs hy).1)) (fun y hy => (hs hy).2)⟩

private theorem outside_affineLocus {h : R3 ≃ₜ R3} {K : Set R3} (hK : IsClosed K)
    (hfix : EqOn h id Kᶜ) : Kᶜ ⊆ affineLocus h := by
  classical
  intro x hx
  obtain ⟨b,hb,hs⟩ := simplex_in_nhds (hK.isOpen_compl.mem_nhds hx)
  refine ⟨_,hb,{⇑b},by simp,?_⟩
  intro t ht
  rcases Finset.mem_singleton.mp ht with rfl
  exact ⟨b.ind, AffineMap.id ℝ R3, fun y hy => hfix (hs hy)⟩

/-- A globally locally PL homeomorphism with compact support has finitely
many tetrahedra witnessing the ambient predicate used for triangle moves. -/
theorem finitePL_of_locallyPL {h : R3 ≃ₜ R3} {K : Set R3} (hK : IsCompact K)
    (hfix : EqOn h id Kᶜ) (hloc : ∀ x ∈ K, x ∈ affineLocus h) : FinitePL h := by
  classical
  choose V hV T hT hform using fun x : K => hloc x x.2
  have hc : K ⊆ ⋃ x : K, interior (V x) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩, hV ⟨y,hy⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover _ (fun _ => isOpen_interior) hc
  refine ⟨s.biUnion T, fun t ht => ?_, fun y hy => hfix ?_⟩
  · obtain ⟨x,_,ht⟩ := Finset.mem_biUnion.mp ht
    exact hform x t ht
  · intro hyK
    obtain ⟨x,hx,hyV⟩ := mem_iUnion₂.mp (hs hyK)
    have hyU := interior_subset hyV
    rw [← hT] at hyU
    obtain ⟨t,ht,hyt⟩ := mem_iUnion₂.mp hyU
    exact hy _ (Finset.mem_biUnion.mpr ⟨x,hx,ht⟩) hyt

/-- Repair exactly the closed set where a compactly supported map fails to
be locally PL. Performing the repair on the complement of a closed mark
keeps the map on that mark and gives a global finite PL realization. -/
theorem finitePL_relative_to_affine_locus (repair : OpenPLApproximation)
    (h : R3 ≃ₜ R3) {C S : Set R3} (hC : IsCompact C) (hfix : EqOn h id Cᶜ)
    (hS : IsClosed S) (hPL : S ⊆ affineLocus h) :
    ∃ g : R3 ≃ₜ R3, FinitePL g ∧ EqOn g h S := by
  let A := (affineLocus h)ᶜ
  have hac : IsCompact A := hC.of_isClosed_subset (isOpen_affineLocus h).isClosed_compl
    (compl_subset_comm.mp (outside_affineLocus hC.isClosed hfix))
  obtain ⟨g,K,hK,hsupp,hgh,hloc⟩ :=
    repair Sᶜ A h hS.isOpen_compl hac (compl_subset_compl.mpr hPL) (fun x hx =>
      Classical.not_not.mp hx.2)
  have heq : EqOn g h S := fun x hx => hgh (fun hK => hsupp hK hx)
  refine ⟨g, finitePL_of_locallyPL (hK.union hC) (fun x hx =>
    (hgh (fun h => hx (Or.inl h))).trans (hfix (fun h => hx (Or.inr h)))) ?_, heq⟩
  intro x _
  by_cases hx : x ∈ S
  · exact affineLocus_of_eventuallyEq (hPL hx)
      (Filter.mem_of_superset (hK.isClosed.isOpen_compl.mem_nhds (fun hK => hsupp hK hx)) fun _ hi => hgh hi)
  · obtain ⟨V,_,hV,hform⟩ := hloc x hx
    exact ⟨V,hV,hform⟩

theorem vertexMoves_of_locallyPL (repair : OpenPLApproximation)
    {P Q : PLKnot} (hp : P.IsSimple) (hq : Q.IsSimple) (h : R3 ≃ₜ R3)
    {C : Set R3} (hC : IsCompact C) (hfix : EqOn h id Cᶜ)
    (hP : IsClosed P.image) (hloc : P.image ⊆ affineLocus h)
    (him : h '' P.image = Q.image) : Relation.EqvGen Lib.KnotMotion.VertexStep P Q := by
  obtain ⟨g,hg,hgh⟩ := finitePL_relative_to_affine_locus repair h hC hfix hP hloc
  exact vertexMoves_of_finitePL hp hq g hg (hgh.image_eq.trans him)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
