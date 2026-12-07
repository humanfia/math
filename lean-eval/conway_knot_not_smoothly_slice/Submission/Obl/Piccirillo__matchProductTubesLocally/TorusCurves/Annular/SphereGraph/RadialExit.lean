-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/SphereGraph/RadialExit.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph
open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.exists_radial_first_exit, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/RadialExit.lean:8-51, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric
/-- A proper homeomorphism carries each outward radial ray to a ray with a first
intersection with any round circle surrounding its starting point. -/
theorem exists_radial_first_exit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] (f : E ≃ₜ E) (p : E) (hp : ‖p‖ = 1)
    (R : ℝ) (hR : ‖f p‖ < R) :
    ∃ T : ℝ, 1 < T ∧ ‖f (T • p)‖ = R ∧
      ∀ s : ℝ, 1 ≤ s → s < T → ‖f (s • p)‖ < R := by
  have hcompact := (isCompact_closedBall (0 : E) R).image f.symm.continuous
  obtain ⟨M, hM, hbound⟩ := hcompact.isBounded.exists_pos_norm_lt
  let B := M + 2
  have hB : 1 < B := by dsimp [B]; linarith
  have hlast : R < ‖f (B • p)‖ := by
    by_contra h
    have hy : f (B • p) ∈ closedBall (0 : E) R := by simpa using le_of_not_gt h
    have hx : B • p ∈ f.symm '' closedBall (0 : E) R :=
      ⟨f (B • p), hy, f.symm_apply_apply _⟩
    have hb := hbound _ hx
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ B)] at hb
    dsimp [B] at hb
    linarith
  have hc : Continuous (fun s : ℝ => ‖f (s • p)‖) := by fun_prop
  let A : Set ℝ := Icc 1 B ∩ {s | ‖f (s • p)‖ = R}
  have hAc : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  have hAne : A.Nonempty := by
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc hB.le hc.continuousOn
      (show R ∈ Icc ‖f ((1 : ℝ) • p)‖ ‖f (B • p)‖ from
        ⟨by simpa using hR.le, hlast.le⟩)
    exact ⟨s, hs, he⟩
  obtain ⟨T, hT, hmin⟩ := hAc.exists_isLeast hAne
  have hT1 : 1 < T := by
    refine lt_of_le_of_ne hT.1.1 ?_
    intro he
    have hte : ‖f (T • p)‖ = R := hT.2
    rw [← he, one_smul] at hte
    exact hR.ne hte
  refine ⟨T, hT1, hT.2, ?_⟩
  intro s hs hsT
  by_contra hn
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hs hc.continuousOn
    (show R ∈ Icc ‖f ((1 : ℝ) • p)‖ ‖f (s • p)‖ from
      ⟨by simpa using hR.le, le_of_not_gt hn⟩)
  have huA : u ∈ A := ⟨⟨hu.1, hu.2.trans (hsT.le.trans hT.1.2)⟩, he⟩
  exact (not_le_of_gt (hu.2.trans_lt hsT)) (hmin huA)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.outward_rays_disjoint, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/RadialExit.lean:53-68, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric
/-- Distinct unit directions determine disjoint outward radial rays. -/
theorem outward_rays_disjoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    Disjoint ((fun r : ℝ => r • p) '' Ici 1) ((fun s : ℝ => s • q) '' Ici 1) := by
  apply disjoint_left.mpr
  rintro x ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
  change 1 ≤ r at hr
  change 1 ≤ s at hs
  have hrs : r = s := by
    have h := congrArg norm he
    rw [norm_smul, norm_smul, hp, hq, mul_one, mul_one,
      Real.norm_of_nonneg (by linarith : 0 ≤ s),
      Real.norm_of_nonneg (by linarith : 0 ≤ r)] at h
    exact h.symm
  subst s
  exact hpq ((smul_right_injective E (by linarith : r ≠ 0)) he.symm)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_graph_isotopy.isArcBetween_radial_segment, obligation o091, Submission/Obl/hs_sphere_graph_isotopy/RadialExit.lean:70-83, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_sphere_graph_isotopy | open Set Metric
/-- A nondegenerate finite radial segment is an arc with the prescribed endpoints. -/
theorem isArcBetween_radial_segment (p : EuclideanSpace ℝ (Fin 2))
    (hp : ‖p‖ = 1) (T : ℝ) (hT : 1 < T) :
    _root_.Schoenflies.IsArcBetween ((fun r : ℝ => r • p) '' Icc 1 T) p (T • p) := by
  have he : ((fun r : ℝ => r • p) '' Icc 1 T) = segment ℝ p (T • p) := by
    have h := image_segment ℝ (LinearMap.toSpanSingleton ℝ _ p).toAffineMap 1 T
    simpa only [segment_eq_Icc hT.le, LinearMap.coe_toAffineMap,
      LinearMap.toSpanSingleton_apply, one_smul] using h
  rw [he]
  apply _root_.Schoenflies.isArcBetween_segment
  intro h
  have hn := congrArg norm h
  rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (by linarith : 0 ≤ T)] at hn
  linarith

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.SphereGraph

