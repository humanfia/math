-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/GermPasting.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Subdivision
import Mathlib.Topology.IsLocalHomeomorph

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric Filter Topology LeanEval.KnotTheory

/-- A compact injective family of local homeomorphism germs has one open
partial homeomorphism representative. -/
theorem chart_of_local_germs {C : Set R3} (hC : IsCompact C) (f : R3 → R3) (fi : InjOn f C)
    (germs : ∀ x ∈ C, ∃ e : OpenPartialHomeomorph R3 R3,
      x ∈ e.source ∧ f =ᶠ[𝓝 x] e) :
    ∃ e : OpenPartialHomeomorph R3 R3, C ⊆ e.source ∧ ⇑e = f := by
  let O := {x | ∃ e : OpenPartialHomeomorph R3 R3, x ∈ e.source ∧ f =ᶠ[𝓝 x] e}
  have oO : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨e,hx,he⟩
    filter_upwards [e.open_source.mem_nhds hx,eventually_eventually_nhds.mpr he] with y hy hy'
    exact ⟨e,hy,hy'⟩
  have loc : IsLocalHomeomorphOn f O := by
    apply IsLocalHomeomorphOn.mk
    rintro x ⟨e,hx,he⟩
    refine ⟨e.restr {y | f y = e y},⟨hx,mem_interior_iff_mem_nhds.mpr he⟩,fun y hy => ?_⟩
    exact interior_subset hy.2
  have ds : C ⊆ O := germs
  have li (x : R3) (hx : x ∈ C) : ∃ S ∈ 𝓝 x, InjOn f S := by
    obtain ⟨e,hex,he⟩ := loc x (ds hx)
    exact ⟨e.source,e.open_source.mem_nhds hex,he ▸ e.injOn⟩
  obtain ⟨V,oV,sV,iV⟩ := fi.exists_isOpen_superset hC (fun x hx => loc.continuousAt (ds hx)) li
  let U := V ∩ O
  have oU : IsOpen U := oV.inter oO
  have lU : IsLocalHomeomorphOn f U := loc.mono inter_subset_right
  have op : IsOpenMap (U.domRestrict f) := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    change 𝓝 (f x.val) ≤ map (f ∘ Subtype.val) (𝓝 x)
    rw [← map_map,oU.isOpenEmbedding_subtypeVal.map_nhds_eq,lU.map_nhds_eq x.property]
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((iV.mono inter_subset_left).toPartialEquiv (s := U)) lU.continuousOn op oU,subset_inter sV ds,rfl⟩

/-- Fill the germ at a puncture of a compact fixed set when all nearby
nonpunctured marked points already have identity germs. -/
theorem fill_chart_puncture {C : Set R3} (hC : IsCompact C) {c : R3}
    (j : OpenPartialHomeomorph R3 R3) (dom : C \ {c} ⊆ j.source) (fix : EqOn j id (C \ {c}))
    {r : ℝ} (hr : 0 < r)
    (tails : ∀ x ∈ C \ {c}, dist x c < 2*r → ⇑j =ᶠ[𝓝 x] id) :
    ∃ e : OpenPartialHomeomorph R3 R3, C ⊆ e.source ∧ EqOn e id C ∧
      (⇑e =ᶠ[𝓝 c] id) ∧ ∀ x ∈ C \ {c}, ⇑e =ᶠ[𝓝 x] j := by
  classical
  let f (x : R3) := if dist x c < r then x else j x
  have center : f =ᶠ[𝓝 c] id := by
    filter_upwards [ball_mem_nhds c hr] with x hx using ite_eq_left hx
  have away (x : R3) (hx : x ∈ C \ {c}) : f =ᶠ[𝓝 x] j := by
    by_cases hd : dist x c < 2*r
    · filter_upwards [tails x hx hd] with y hy
      simp [f,hy]
    · have hxd : r < dist x c := by linarith [le_of_not_gt hd]
      filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds hxd]
        with y hy using ite_eq_right (not_lt.mpr hy.le)
  have idC : EqOn f id C := by
    intro x hx
    by_cases eq : x = c
    · exact eq ▸ center.eq_of_nhds
    · exact (away x ⟨hx,eq⟩).eq_of_nhds.trans (fix ⟨hx,eq⟩)
  obtain ⟨e,src,val⟩ := chart_of_local_germs hC f (fun _ hx _ hy h => (idC hx).symm.trans (h.trans (idC hy))) (fun x hx => by
    by_cases eq : x = c
    · exact eq ▸ ⟨OpenPartialHomeomorph.refl _,trivial,center⟩
    · exact ⟨j,dom ⟨hx,eq⟩,away x ⟨hx,eq⟩⟩)
  exact ⟨e,src,val ▸ idC,val ▸ center,val ▸ away⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
