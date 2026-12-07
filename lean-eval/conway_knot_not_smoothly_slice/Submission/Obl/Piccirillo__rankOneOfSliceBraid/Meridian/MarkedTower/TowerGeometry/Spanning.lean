-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/Spanning.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/Spanning.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.Descent
import Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall.MidsectionMap

open Submission.Obl.Piccirillo__extendProperDiskAcrossCutBall (Germ midsectionDisk)
open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

/-- The descended disk in the original physical midsection, with its marked
rim, piecewise affine parametrization, and relative interior in the open ball. -/
theorem spatial_section_disk (t : Fin 4 → R3) (h : R3 ≃ₜ R3) (ind : AffineIndependent ℝ t)
    (germ : ∀ x ∈ midsectionDisk t ∩ frontier (solid t), Germ h x) :
    ∃ (P : Set R3) (d : midsectionDisk t ≃ₜ P),
      (∃ G : Finset (R3 →ᵃ[ℝ] R3), ∀ x : midsectionDisk t, ∃ L ∈ G, (d x).val = L x.val) ∧
      (∀ x : midsectionDisk t, x.val ∈ frontier (solid t) → (d x).val = h x.val) ∧
      ∀ x : midsectionDisk t, x.val ∉ frontier (solid t) → (d x).val ∈ h '' interior (solid t) := by
  classical
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t,ind,ind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
    (by simp [R3])⟩
  obtain ⟨p⟩ : Nonempty (AffineBasis (Fin 3) ℝ Plane) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [Plane])
  obtain ⟨f,rim,L,chain,top⟩ := tower_for_midsection b p h germ
  obtain ⟨m⟩ := descend_marked_section (descend_one_section b p h rim) chain top
  let T := triangle p
  let D := midsectionDisk t
  let ι := sectionMap b p
  let π := sectionProjection b p
  have left := leftInverse_sectionMap b p
  have image : ι '' T = D := sectionMap_image b p
  have pre (z : D) : π z.val ∈ T ∧ ι (π z.val) = z.val := by
    obtain ⟨u,hu,eu⟩ := image.ge z.property
    rw [← eu,left u]
    exact ⟨hu,rfl⟩
  let e : D ≃ₜ T := {
    toFun := fun z => ⟨π z.val,(pre z).1⟩
    invFun := fun x => ⟨ι x.val,image.subset (mem_image_of_mem ι x.property)⟩
    left_inv := fun z => Subtype.ext (pre z).2
    right_inv := fun x => Subtype.ext (left x.val)
    continuous_toFun := (π.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (ι.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _ }
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp ((finite_range p).isCompact_convexHull ℝ)
  let k : C(T,R3) := m.disk
  let u := (k.continuous.isClosedEmbedding m.injective).isEmbedding.toHomeomorph
  let d := e.trans u
  obtain ⟨F,form⟩ := m.affine
  refine ⟨range k,d,⟨F.image (fun A => A.comp π),fun z => ?_⟩,fun z hz => ?_,fun z hz => ?_⟩
  · obtain ⟨A,hA,eq⟩ := form (e z)
    exact ⟨A.comp π,Finset.mem_image_of_mem _ hA,eq⟩
  · have eq := (pre z).2
    have mr := (sectionMap_frontier b p (e z).property).mp (eq.symm ▸ hz)
    exact (m.rim (e z) mr).trans ((rim (e z) mr).trans (congrArg h eq))
  · apply m.proper (e z)
    by_contra outside
    have edge : (e z).val ∈ frontier T := ⟨subset_closure (e z).property,outside⟩
    exact hz ((pre z).2 ▸ (sectionMap_frontier b p (e z).property).mpr edge)

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
