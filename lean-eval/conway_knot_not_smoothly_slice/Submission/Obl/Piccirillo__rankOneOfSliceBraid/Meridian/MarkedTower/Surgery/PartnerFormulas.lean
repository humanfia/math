-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PartnerFormulas.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PartnerFormulas.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PartnerFormulas.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.AffineInverse
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SetCharts

/-! Finite affine formulas for a marked double-curve partner. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian

open Set Function Topology Metric
open Piccirillo__plBallOfPolyhedralBoundaryImage (compactImageChart inverse_formulas_of_regular_source ChartFormulas)

noncomputable section

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Over a compact interior part of a locally embedded PL disk, every
parameter is recovered from its physical image by a finite list of affine
maps. The list may return different parameters for the two sheets. -/
theorem affine_sheet_inverses {D S : Set E} (f : E → Z) (c : ContinuousOn f D)
    (F : Finset (E →ᵃ[ℝ] Z)) (pl : ∀ x ∈ D, ∃ L ∈ F, f x = L x) (compact : IsCompact S)
    (charts : ∀ x ∈ S, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ InjOn f U) :
    ∃ G : Finset (Z →ᵃ[ℝ] E), ∀ x ∈ S, ∃ L ∈ G, x = L (f x) := by
  classical
  have localInverse (x : S) : ∃ (r : ℝ) (G : Finset (Z →ᵃ[ℝ] E)),
      0 < r ∧ ∀ y ∈ ball x.val r, ∃ L ∈ G, y = L (f y) := by
    obtain ⟨U,op,inside,domain,inj⟩ := charts x.val x.property
    obtain ⟨r,pos,small⟩ := nhds_basis_closedBall.mem_iff.mp (op.mem_nhds inside)
    let P := closedBall x.val r
    have region : closure (interior P) = P := by
      rw [show P = closedBall x.val r from rfl,interior_closedBall x.val pos.ne',closure_ball x.val pos.ne']
    let h := compactImageChart (isCompact_closedBall x.val r) f (c.mono (small.trans domain)) (inj.mono small) rfl
    obtain ⟨G,hG⟩ := inverse_formulas_of_regular_source h (isCompact_closedBall ..) region F
      (fun t => pl t.val (domain (small t.property)))
    refine ⟨r,G,pos,?_⟩
    intro y hy
    let z : P := ⟨y,ball_subset_closedBall hy⟩
    obtain ⟨M,hM,eq⟩ := hG (h z)
    rw [h.symm_apply_apply] at eq
    exact ⟨M,hM,eq⟩
  choose r G positive inverse using localInverse
  have cover : S ⊆ ⋃ x : S, ball x.val (r x) := fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (positive ⟨x,hx⟩)⟩
  obtain ⟨T,hT⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_ball) cover
  refine ⟨T.biUnion G,fun x hx => ?_⟩
  obtain ⟨i,hi,hit⟩ := mem_iUnion₂.mp (hT hx)
  obtain ⟨L,hL,eq⟩ := inverse i x hit
  exact ⟨L,Finset.mem_biUnion.mpr ⟨i,hi,hL⟩,eq⟩

/-- The partner of a marked double curve is automatically PL as soon as the
receiving rim lies in the locally embedded part of a PL disk. -/
theorem partner_formulas {D J K : Set E} (f : E → Z) (c : ContinuousOn f D)
    (F : Finset (E →ᵃ[ℝ] Z)) (pl : ∀ x ∈ D, ∃ L ∈ F, f x = L x)
    (jd : J ⊆ D) (compact : IsCompact K)
    (charts : ∀ y ∈ K, ∃ U : Set E, IsOpen U ∧ y ∈ U ∧ U ⊆ D ∧ InjOn f U)
    (r : J ≃ₜ K) (same : ∀ x : J, f (r x).val = f x.val) : ChartFormulas r := by
  classical
  obtain ⟨G,hG⟩ := affine_sheet_inverses f c F pl compact charts
  refine ⟨Finset.image₂ AffineMap.comp G F,fun x => ?_⟩
  obtain ⟨L,hL,eqL⟩ := pl x.val (jd x.property)
  obtain ⟨M,hM,eqM⟩ := hG (r x).val (r x).property
  exact ⟨M.comp L,Finset.mem_image₂.mpr ⟨M,hM,L,hL,rfl⟩,eqM.trans (congrArg M ((same x).trans eqL))⟩

/-- An identical physical trace on two compact embedded rims supplies their
pointwise partner homeomorphism. -/
theorem partner_of_common_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {J K : Set X} (cJ : IsCompact J) (cK : IsCompact K)
    (f : X → Y) (cj : ContinuousOn f J) (ck : ContinuousOn f K)
    (ij : InjOn f J) (ik : InjOn f K) (images : f '' J = f '' K) :
    ∃ r : J ≃ₜ K, ∀ x : J, f (r x).val = f x.val := by
  let j := compactImageChart cJ f cj ij images
  let k := compactImageChart cK f ck ik rfl
  exact ⟨j.trans k.symm,fun x => congrArg Subtype.val (k.apply_symm_apply (j x))⟩

/-- No fold along either rim is possible when every physical point on one
rim also occurs on the other and every fibre in the disk has size at most two. -/
theorem injOn_paired_rims {X Y : Type*} {D J K : Set X} (f : X → Y)
    (jd : J ⊆ D) (kd : K ⊆ D) (sep : Disjoint J K) (images : f '' J ⊆ f '' K)
    (two : ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    InjOn f J := by
  intro x hx y hy eq
  obtain ⟨z,hz,ez⟩ := images (mem_image_of_mem f hx)
  exact (two x (jd hx) y (jd hy) z (kd hz) eq ez.symm).resolve_right (fun h =>
    h.elim (fun e => disjoint_left.mp sep (e ▸ hx) hz) (fun e => disjoint_left.mp sep (e ▸ hy) hz))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian
