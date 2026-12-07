-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/LocalCovers.lean.
import Submission.Lib.PolyhedralRegions

open LeanEval.KnotTheory Set Filter Topology
open Submission.Lib.PolyhedralPairs Submission.Lib.CubicalNeighborhood
open Submission.Lib.PolyhedralRegions

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

/-- Near the point, the map takes its values from a single finite family of affine maps. -/
def HasAffineFormulasAt (f : R3 → R3) (x : R3) : Prop :=
  ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ᶠ y in 𝓝 x, ∃ L ∈ F, f y = L y

theorem HasAffineFormulasAt.congr {f g : R3 → R3} {x : R3} (hf : HasAffineFormulasAt f x)
    (he : f =ᶠ[𝓝 x] g) : HasAffineFormulasAt g x := by
  obtain ⟨F,hF⟩ := hf
  exact ⟨F, (he.and hF).mono fun y ⟨hy,hm⟩ => hy ▸ hm⟩

theorem HasAffineFormulasAt.comp {g f : R3 → R3} {x : R3}
    (hg : HasAffineFormulasAt g (f x)) (hf : HasAffineFormulasAt f x)
    (hc : ContinuousAt f x) : HasAffineFormulasAt (g ∘ f) x := by
  classical
  obtain ⟨G,hG⟩ := hg
  obtain ⟨F,hF⟩ := hf
  refine ⟨Finset.image₂ AffineMap.comp G F, ?_⟩
  filter_upwards [hc.preimage_mem_nhds hG,hF] with y hy hz
  obtain ⟨B,hB,hey⟩ := hy
  obtain ⟨A,hA,hez⟩ := hz
  exact ⟨_,Finset.mem_image₂.mpr ⟨B,hB,A,hA,rfl⟩,hey.trans (congrArg B hez)⟩

theorem isOpen_affine_locus (f : R3 → R3) : IsOpen {x | HasAffineFormulasAt f x} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨F,hF⟩
  exact hF.eventually_nhds.mono fun _ h => ⟨F,h⟩

theorem formulas_of_cover {f : R3 → R3} {V : Set R3} (hf : AffineCoverOn f V) :
    ∃ F : Finset (R3 →ᵃ[ℝ] R3), ∀ y ∈ V, ∃ L ∈ F, f y = L y := by
  classical
  obtain ⟨T, hV, hT⟩ := hf
  choose L hL using fun t : T => (hT t t.2).2
  refine ⟨Finset.univ.image L, ?_⟩
  intro y hy
  obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.mp (hV.symm ▸ hy)
  let i : T := ⟨t, ht⟩
  exact ⟨L i, Finset.mem_image_of_mem L (Finset.mem_univ i), hL i hyt⟩

theorem hasAffineFormulasAt_of_cover {f : R3 → R3} {x : R3} {V : Set R3}
    (hx : x ∈ interior V) (hf : AffineCoverOn f V) : HasAffineFormulasAt f x := by
  obtain ⟨F, hF⟩ := formulas_of_cover hf
  exact ⟨F, Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun y hy => hF y hy)⟩

/-- Choose full tetrahedra inside any prescribed open neighborhood, even if the original
affine pieces at the point run across the boundary of that neighborhood. -/
theorem HasAffineFormulasAt.small_cover {f : R3 → R3} {x : R3}
    (hf : HasAffineFormulasAt f x) (hc : Continuous f) {U : Set R3}
    (ho : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn f V := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨W, hW, hoW, hxW⟩ := eventually_nhds_iff.mp hF
  obtain ⟨C, r, _, hin, hout, hcompact, hreg, _⟩ :=
    exists_boxRegion (S := {x}) isCompact_singleton (ho.inter hoW)
      (singleton_subset_iff.mpr ⟨hx, hxW⟩)
  obtain ⟨G, _, hG⟩ := boxRegion_cuts C r
  exact ⟨boxRegion C r, hout.trans inter_subset_left, hin (mem_singleton _),
    affineCover_of_selection hcompact hreg
      ⟨G, fun B hGB y hy z hz => hG y hy z (fun l hl => hz l (hGB hl))⟩
      hc.continuousOn F (fun y hy => hW y (hout hy).2)⟩

/-- On the open region where a map already has local covers, its witnesses can be
chosen inside the region itself. -/
theorem restrict_local_covers {U : Set R3} (ho : IsOpen U) {f : R3 → R3}
    (hc : Continuous f)
    (h : ∀ x ∈ U, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn f V) :
    ∀ x ∈ U, ∃ V : Set R3, V ⊆ U ∧ x ∈ interior V ∧ AffineCoverOn f V := by
  intro x hx
  obtain ⟨V, hv, hf⟩ := h x hx
  exact (hasAffineFormulasAt_of_cover hv hf).small_cover hc ho hx

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage
