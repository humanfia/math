-- Adapted from this LOT tree, o088/x0337 at 9084d9d, Submission/Obl/Piccirillo__plApproximationOnOpenSet/Vertices.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.LocalCovers
import Submission.Lib.GermLocalization

open LeanEval.KnotTheory Set Topology Filter Metric
open Submission.Lib.PolyhedralPairs Submission.Lib.GermLocalization

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells

open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

private def HasAffineGerm (h : R3 ≃ₜ R3) : Prop :=
  ∃ (z : R3) (B : R3 ≃ᵃ[ℝ] R3), ⇑h =ᶠ[𝓝 z] ⇑B

private theorem affine_germ_of_cover (h : R3 ≃ₜ R3) {V : Set R3} (hn : V.Nonempty)
    (hc : AffineCoverOn h V) : HasAffineGerm h := by
  classical
  obtain ⟨T, heq, hT⟩ := hc
  obtain ⟨x,hx⟩ := hn
  obtain ⟨t, ht, _⟩ := mem_iUnion₂.mp (heq.symm ▸ hx)
  obtain ⟨hi, L, hL⟩ := hT t ht
  let b : AffineBasis (Fin 4) ℝ R3 := ⟨t, hi,
    hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [R3])⟩
  let z := Finset.univ.centroid ℝ b
  have hz : z ∈ interior (solid t) := b.centroid_mem_interior_convexHull
  have hsub : h '' interior (solid t) ⊆ (L.range : Set R3) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, (hL (interior_subset hy)).symm⟩
  have htop := (h.isOpenMap _ isOpen_interior).affineSpan_eq_top ⟨_, mem_image_of_mem h hz⟩
  have hs := L.range_eq_top_iff_surjective.mp (top_unique (htop ▸ (affineSpan_le.mpr hsub)))
  let B := AffineEquiv.ofBijective (φ := L) ⟨L.linear_injective_iff.mp
    (LinearMap.injective_iff_surjective.mpr (L.linear_surjective_iff.mpr hs)), hs⟩
  exact ⟨z, B, Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hz) hL⟩

/-- A compact patch can be made exactly affine, with support in a prescribed ball,
whenever the patch and the preimage of its prescribed affine image fit in that ball.
The affine linear part is obtained from one germ anywhere in the original map. -/
theorem localize_affine_patch (h : R3 ≃ₜ R3) (B : R3 ≃ᵃ[ℝ] R3) {z : R3}
    (hB : ⇑h =ᶠ[𝓝 z] ⇑B) (d : R3) {C : Set R3} (hc : IsCompact C) {a : R3} {r : ℝ}
    (hr : 0 < r) (hfit : C ∪ (fun y => h.symm (B (d + y))) '' C ⊆ ball a r) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ ball a r ∧ EqOn g h Kᶜ ∧
      ∀ y ∈ C, g y = B (d + y) := by
  let u := Homeomorph.addLeft d
  let v := (u.trans B.toContinuousAffineEquiv.toHomeomorph).trans h.symm
  have hu : Tendsto u (𝓝 (u.symm z)) (𝓝 z) := by
    simpa only [u.apply_symm_apply] using u.continuous.tendsto (u.symm z)
  have hv : ⇑v =ᶠ[𝓝 (u.symm z)] ⇑u := by
    filter_upwards [hB.comp_tendsto hu] with y hy
    change h.symm (B (u y)) = u y
    rw [← show h (u y) = B (u y) from hy, h.symm_apply_apply]
  have hb (y : R3) : ‖u y - y‖ ≤ ‖d‖ := by simp [u]
  obtain ⟨v₀, L, hL, hf, he⟩ := localize_of_bounded_germ v u hv hb C hc
  have hfits : C ∪ v₀ '' C ⊆ ball a r := by
    apply union_subset ((subset_union_left.trans hfit) : C ⊆ ball a r)
    rintro _ ⟨y,hy,rfl⟩
    rw [he hy]
    exact hfit (Or.inr ⟨y,hy,rfl⟩)
  obtain ⟨w, K, hK, hKr, hfix, hw⟩ := restrict_support_to_ball v₀ hL hf hc a hr hfits
  refine ⟨w.trans h, K, hK, hKr, fun y hy => congrArg h (hfix hy), fun y hy => ?_⟩
  change h (w y) = _
  rw [hw hy, he hy]
  exact h.apply_symm_apply _

private theorem straighten_point (h : R3 ≃ₜ R3) (hg : HasAffineGerm h)
    {U : Set R3} (ho : IsOpen U) {x : R3} (hx : x ∈ U) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3) (A : R3 ≃ᵃ[ℝ] R3),
      IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧ g x = h x ∧ ⇑g =ᶠ[𝓝 x] ⇑A := by
  obtain ⟨z,B,hB⟩ := hg
  let d := B.symm (h x) - x
  let A := (AffineEquiv.constVAdd ℝ R3 d).trans B
  let w (y : R3) := h.symm (B (d + y))
  have hax : A x = h x := by change B (B.symm (h x) - x + x) = h x; simp
  have hwx : w x = x := (congrArg h.symm hax).trans (h.symm_apply_apply x)
  obtain ⟨r,hr,hrU⟩ := isOpen_iff.mp ho x hx
  have hcont : Continuous w := h.symm.continuous.comp (B.toAffineMap.continuous_of_finiteDimensional.comp
    (continuous_const.add continuous_id))
  have hxw : w x ∈ ball x r := hwx.symm ▸ mem_ball_self hr
  let O := ball x r ∩ w ⁻¹' ball x r
  have hoO : IsOpen O := isOpen_ball.inter (isOpen_ball.preimage hcont)
  have hmO : ({x} : Set R3) ⊆ O := singleton_subset_iff.mpr ⟨mem_ball_self hr, hxw⟩
  obtain ⟨C,hC,hxi,hCin⟩ := exists_compact_between isCompact_singleton hoO hmO
  obtain ⟨g,K,hK,hsub,hfix,hon⟩ := localize_affine_patch h B hB d hC hr
    (union_subset (hCin.trans inter_subset_left) (image_subset_iff.mpr (hCin.trans inter_subset_right)))
  have hxC := singleton_subset_iff.mp hxi
  refine ⟨g,K,A,hK,hsub.trans hrU,hfix,(hon x (interior_subset hxC)).trans hax, ?_⟩
  exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hxC) (fun _ hy => hon _ hy)

private theorem straighten_vertices_of_germ (h : R3 ≃ₜ R3) (hh : HasAffineGerm h) (I : Finset R3)
    {U : Set R3} (ho : IsOpen U) (hin : (I : Set R3) ⊆ U) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧ HasAffineGerm g ∧
      ∀ x ∈ I, g x = h x ∧ ∃ A : R3 ≃ᵃ[ℝ] R3, ⇑g =ᶠ[𝓝 x] ⇑A := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty => exact ⟨h, ∅, isCompact_empty, empty_subset _, (fun _ _ => rfl), hh, by simp⟩
  | @insert x I hx ih =>
    have hi : (I : Set R3) ⊆ U \ {x} := fun y hy =>
      ⟨hin (Finset.mem_insert_of_mem hy), fun he => hx (mem_singleton_iff.mp he ▸ hy)⟩
    obtain ⟨e,K,hK,hKin,hKfix,he,hI⟩ := ih (ho.sdiff isClosed_singleton) hi
    have hout : x ∉ K := fun hy => (hKin hy).2 (mem_singleton x)
    have ho' := ho.sdiff I.finite_toSet.isClosed
    obtain ⟨g,S,A,hS,hSin,hSfix,hgx,hg⟩ :=
      straighten_point e he ho' ⟨hin (Finset.mem_insert_self ..), hx⟩
    refine ⟨g, K ∪ S, hK.union hS, union_subset (hKin.trans sdiff_subset)
      (hSin.trans sdiff_subset), fun y hy => (hSfix (fun hm => hy (Or.inr hm))).trans
      (hKfix (fun hm => hy (Or.inl hm))), ⟨x,A,hg⟩, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact ⟨hgx.trans (hKfix hout), A,hg⟩
    obtain ⟨hey,B,hB⟩ := hI y hy
    have hout' : y ∉ S := fun hs => (hSin hs).2 hy
    have hge : ⇑g =ᶠ[𝓝 y] ⇑e := Filter.mem_of_superset (hS.isClosed.isOpen_compl.mem_nhds hout') hSfix
    exact ⟨(hSfix hout').trans hey, B, Filter.EventuallyEq.trans hge hB⟩

/-- The zero-dimensional stage of relative straightening, with the original images
of every prescribed vertex and an affine homeomorphism on a neighborhood of each. -/
theorem straighten_vertices {U A : Set R3} (h : R3 ≃ₜ R3) (ho : IsOpen U)
    (hc : IsCompact A) (hAU : A ⊆ U)
    (hloc : ∀ x ∈ U \ A, ∃ V : Set R3, x ∈ interior V ∧ AffineCoverOn h V)
    (I : Finset R3) (hI : (I : Set R3) ⊆ U) :
    ∃ (g : R3 ≃ₜ R3) (K : Set R3), IsCompact K ∧ K ⊆ U ∧ EqOn g h Kᶜ ∧
      ∀ x ∈ I, g x = h x ∧ ∃ B : R3 ≃ᵃ[ℝ] R3, ⇑g =ᶠ[𝓝 x] ⇑B := by
  by_cases hn : U.Nonempty
  · have hne : (U \ A).Nonempty := by
      apply sdiff_nonempty.mpr
      intro he
      have hUA := Subset.antisymm he hAU
      exact hc.ne_univ (hUA ▸ (show IsClopen U from ⟨hUA ▸ hc.isClosed, ho⟩).eq_univ hn)
    obtain ⟨x,hx⟩ := hne
    obtain ⟨V,hV,hcov⟩ := hloc x hx
    obtain ⟨g,K,hK,hKU,hfix,_,hg⟩ := straighten_vertices_of_germ h
      (affine_germ_of_cover h ⟨_,interior_subset hV⟩ hcov) I ho hI
    exact ⟨g,K,hK,hKU,hfix,hg⟩
  · exact ⟨h, ∅, isCompact_empty, empty_subset _, (fun _ _ => rfl), fun x hx => (hn ⟨x,hI hx⟩).elim⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Cells
