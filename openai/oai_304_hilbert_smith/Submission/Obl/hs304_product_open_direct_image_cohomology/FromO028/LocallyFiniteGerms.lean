-- Adapted from this LOT tree, obligation o028, session x0078,
-- commit 348055ded2c6bb7dd9cdf11a725c021de8f7047a.
-- Original file: Submission/Obl/hs304_fixed_lattice_characters/LocallyFiniteGerms.lean.
-- Original provenance comments are retained below.
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.LocallyFinite

/-! Neighbourhood refinements for patching singular cochains. -/

namespace Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028

open Set Filter Topology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- A point-indexed open cover has a locally finite refinement whose
closures stay in the specified original members. -/
theorem exists_locallyFinite_open_closure_refinement [RegularSpace X] [ParacompactSpace X]
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ V : X → Set X, (∀ x, IsOpen (V x)) ∧ (⋃ x, V x) = univ ∧
      LocallyFinite V ∧ ∀ x, closure (V x) ⊆ U x := by
  have hsmall (x : X) : ∃ V : Set X, (x ∈ V ∧ IsOpen V) ∧ closure V ⊆ U x :=
    (hasBasis_opens_closure x).mem_iff.mp ((hU x).mem_nhds (hxU x))
  choose W hW hWU using hsmall
  obtain ⟨V, hVo, hcover, hfinite, hVW⟩ := precise_refinement W (fun x => (hW x).2)
    (iUnion_eq_univ_iff.mpr (fun x => ⟨x, (hW x).1⟩))
  exact ⟨V, hVo, hcover, hfinite, fun x => (closure_mono (hVW x)).trans (hWU x)⟩

/-- For a locally finite closed family, one neighbourhood simultaneously
lies in the specified neighbourhoods for all members it meets. -/
theorem LocallyFinite.exists_uniform_neighbourhood {ι : Type*} {F : ι → Set X}
    (hF : LocallyFinite F) (hclosed : ∀ i, IsClosed (F i)) (x : X)
    (N : ι → Set X) (hN : ∀ i, x ∈ F i → N i ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ i, (V ∩ F i).Nonempty → x ∈ F i ∧ V ⊆ N i := by
  have hinter : (⋂ i ∈ {i | x ∈ F i}, N i) ∈ 𝓝 x :=
    (Filter.biInter_mem (hF.point_finite x)).mpr hN
  obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp
    (inter_mem hinter (hF.eventually_subset hclosed x))
  refine ⟨V, hVo, hxV, ?_⟩
  intro i ⟨y, hyV, hyF⟩
  have hxF : x ∈ F i := (hVsub hyV).2 hyF
  refine ⟨hxF, ?_⟩
  intro z hzV
  exact mem_iInter.mp (mem_iInter.mp (hVsub hzV).1 i) hxF

end

end Submission.Obl.hs304_product_open_direct_image_cohomology.FromO028
