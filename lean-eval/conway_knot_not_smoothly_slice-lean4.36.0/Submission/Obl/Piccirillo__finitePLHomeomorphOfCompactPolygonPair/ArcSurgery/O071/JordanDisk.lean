
import LeanPool.Schoenflies.Curve
import Mathlib
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.CrosscutCells
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.ModelCurve

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Metric Set Topology Bornology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.circleLoop, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:27-29, lib 73afa41051ce.
/-- The standard loop around the unit circle of `ℝ²`. -/
noncomputable def circleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (Circle.exp (2 * Real.pi * t) : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.continuous_circleLoop, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:31-34, lib 73afa41051ce.
theorem continuous_circleLoop : Continuous circleLoop := by
  unfold circleLoop
  exact Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.norm_circleLoop, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:36-39, lib 73afa41051ce.
theorem norm_circleLoop (t : ℝ) : ‖circleLoop t‖ = 1 := by
  unfold circleLoop
  rw [LinearIsometryEquiv.norm_map]
  exact Circle.norm_coe _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.circleLoop_eq_iff, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:41-52, lib 73afa41051ce.
theorem circleLoop_eq_iff {s t : ℝ} :
    circleLoop s = circleLoop t ↔ ∃ m : ℤ, s = t + m := by
  unfold circleLoop
  rw [Complex.orthonormalBasisOneI.repr.injective.eq_iff, Circle.coe_inj, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    have : 2 * Real.pi * s = 2 * Real.pi * (t + m) := by rw [hm]; ring
    exact mul_left_cancel₀ hpi this
  · rintro ⟨m, rfl⟩
    exact ⟨m, by ring⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isLoop_circleLoop, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:54-69, lib 73afa41051ce.
theorem isLoop_circleLoop : IsLoop circleLoop where
  continuousOn := continuous_circleLoop.continuousOn
  closes := by
    rw [circleLoop_eq_iff]
    exact ⟨-1, by norm_num⟩
  injOn := by
    intro s hs t ht hst
    obtain ⟨m, hm⟩ := circleLoop_eq_iff.1 hst
    have h1 : (m : ℝ) < 1 := by linarith [hs.1, hs.2, ht.1, ht.2]
    have h2 : (-1 : ℝ) < m := by linarith [hs.1, hs.2, ht.1, ht.2]
    have : m = 0 := by
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : -1 < m := by exact_mod_cast h2
      omega
    subst this
    simpa using hm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.circleLoop_image, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:71-96, lib 73afa41051ce.
theorem circleLoop_image : circleLoop '' unitInterval = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext y
  constructor
  · rintro ⟨t, -, rfl⟩
    simp [norm_circleLoop]
  · intro hy
    rw [mem_sphere_zero_iff_norm] at hy
    set z : ℂ := Complex.orthonormalBasisOneI.repr.symm y with hz
    have hz1 : ‖z‖ = 1 := by rw [hz, LinearIsometryEquiv.norm_map, hy]
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective (⟨z, mem_sphere_zero_iff_norm.2 hz1⟩ : Circle)
    set k : ℤ := ⌊θ / (2 * Real.pi)⌋ with hk
    have hpi : 0 < 2 * Real.pi := by positivity
    refine ⟨θ / (2 * Real.pi) - k, ⟨?_, ?_⟩, ?_⟩
    · have := Int.floor_le (θ / (2 * Real.pi))
      linarith
    · have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      linarith
    · have h : circleLoop (θ / (2 * Real.pi) - k) = circleLoop (θ / (2 * Real.pi)) :=
        circleLoop_eq_iff.2 ⟨-k, by push_cast; ring⟩
      rw [h]
      unfold circleLoop
      have : 2 * Real.pi * (θ / (2 * Real.pi)) = θ := by field_simp
      rw [this, hθ]
      show Complex.orthonormalBasisOneI.repr z = y
      rw [hz]
      exact LinearIsometryEquiv.apply_symm_apply _ _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isJordanCurve_sphere, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:98-99, lib 73afa41051ce.
theorem isJordanCurve_sphere : IsJordanCurve (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨circleLoop, isLoop_circleLoop, circleLoop_image⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
open Metric Set Topology Bornology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Planar.Schoenflies
section InsideOutside

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.one_lt_rank_plane, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:105-107, lib 73afa41051ce.
theorem one_lt_rank_plane : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.compl_closedBall_eq_image, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:109-145, lib 73afa41051ce.
theorem compl_closedBall_eq_image :
    (closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ = (fun x : (EuclideanSpace ℝ (Fin 2)) => x + ‖x‖⁻¹ • x) '' {0}ᶜ := by
  ext y
  constructor
  · intro hy
    have hy1 : 1 < ‖y‖ := by simpa using hy
    have hy0 : 0 < ‖y‖ := by linarith
    refine ⟨(1 - ‖y‖⁻¹) • y, ?_, ?_⟩
    · intro h
      have h' : ‖(1 - ‖y‖⁻¹) • y‖ = 0 := by
        rw [Set.mem_singleton_iff] at h
        rw [h, norm_zero]
      rw [norm_smul, Real.norm_of_nonneg (by
        have : ‖y‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
        linarith)] at h'
      have : (1 - ‖y‖⁻¹) * ‖y‖ = ‖y‖ - 1 := by field_simp
      rw [this] at h'
      linarith
    · have hn : ‖(1 - ‖y‖⁻¹) • y‖ = ‖y‖ - 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by
          have : ‖y‖⁻¹ < 1 := inv_lt_one_of_one_lt₀ hy1
          linarith)]
        field_simp
      simp only
      rw [hn, smul_smul, ← add_smul]
      have hne : ‖y‖ - 1 ≠ 0 := by linarith
      have : (1 - ‖y‖⁻¹) + (‖y‖ - 1)⁻¹ * (1 - ‖y‖⁻¹) = 1 := by
        field_simp
        ring
      rw [this, one_smul]
  · rintro ⟨x, hx, rfl⟩
    have hx0 : 0 < ‖x‖ := norm_pos_iff.2 (by simpa using hx)
    have : x + ‖x‖⁻¹ • x = (1 + ‖x‖⁻¹) • x := by rw [add_smul, one_smul]
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    rw [this, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      inv_mul_cancel₀ hx0.ne']
    linarith

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.isConnected_compl_closedBall_one, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:147-153, lib 73afa41051ce.
theorem isConnected_compl_closedBall_one : IsConnected ((closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ) := by
  rw [compl_closedBall_eq_image]
  refine (isConnected_compl_singleton_of_one_lt_rank one_lt_rank_plane 0).image _ ?_
  intro x hx
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hx)
  exact (continuousAt_id.add ((continuous_norm.continuousAt.inv₀ hx0).smul
    continuousAt_id)).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.not_isBounded_compl_closedBall_one, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:155-160, lib 73afa41051ce.
theorem not_isBounded_compl_closedBall_one : ¬ IsBounded ((closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ) := by
  intro h
  apply NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 2))
  have : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) = closedBall 0 1 ∪ (closedBall 0 1)ᶜ := by simp
  rw [this]
  exact isBounded_closedBall.union h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.inside_sphere, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:162-200, lib 73afa41051ce.
theorem inside_sphere : inside (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1) = ball 0 1 := by
  ext x
  rw [mem_inside_iff]
  constructor
  · rintro ⟨hxC, hb⟩
    by_contra hx
    have hx' : 1 < ‖x‖ := by
      rw [mem_sphere_zero_iff_norm] at hxC
      rw [mem_ball_zero_iff, not_lt] at hx
      exact lt_of_le_of_ne hx (Ne.symm hxC)
    have hsub : (closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ ⊆ connectedComponentIn (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ x := by
      refine isConnected_compl_closedBall_one.isPreconnected.subset_connectedComponentIn
        (by simpa using hx') ?_
      intro y hy
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at hy
      simp only [mem_compl_iff, mem_sphere_iff_norm, sub_zero]
      exact ne_of_gt hy
    exact not_isBounded_compl_closedBall_one (hb.subset hsub)
  · intro hx
    have hx1 : ‖x‖ < 1 := by simpa using hx
    refine ⟨by simp [hx1.ne], ?_⟩
    have hsub : connectedComponentIn (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ x ⊆ ball 0 1 := by
      have hcover : connectedComponentIn (sphere (0 : (EuclideanSpace ℝ (Fin 2))) 1)ᶜ x ⊆
          ball 0 1 ∪ (closedBall 0 1)ᶜ := by
        intro y hy
        have hy' := connectedComponentIn_subset _ _ hy
        simp only [mem_compl_iff, mem_sphere_iff_norm, sub_zero] at hy'
        rcases lt_or_gt_of_ne hy' with h | h
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using h)
      rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_ball
          isClosed_closedBall.isOpen_compl
          (Set.disjoint_compl_right_iff_subset.2 ball_subset_closedBall) hcover with h | h
      · exact h
      · exfalso
        have := h (mem_connectedComponentIn (by simp [hx1.ne]))
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] at this
        linarith
    exact isBounded_ball.subset hsub

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.symm_image_image', obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:229-230, lib 73afa41051ce.
theorem symm_image_image' (Φ : (EuclideanSpace ℝ (Fin 2)) ≃ₜ (EuclideanSpace ℝ (Fin 2))) (s : Set (EuclideanSpace ℝ (Fin 2))) : Φ.symm '' (Φ '' s) = s := by
  simp [Set.image_image]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.image_inside_subset, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:232-238, lib 73afa41051ce.
/-- A homeomorphism of the plane carries the inside of a set into the inside of its image. -/
theorem image_inside_subset (Φ : (EuclideanSpace ℝ (Fin 2)) ≃ₜ (EuclideanSpace ℝ (Fin 2))) (C : Set (EuclideanSpace ℝ (Fin 2))) : Φ '' inside C ⊆ inside (Φ '' C) := by
  rintro _ ⟨x, ⟨hxC, hb⟩, rfl⟩
  refine ⟨fun h => hxC ((Φ.injective.mem_set_image).1 h), ?_⟩
  rw [← Φ.image_compl, ← Φ.image_connectedComponentIn hxC]
  exact (hb.isCompact_closure.image Φ.continuous).isBounded.subset
    (image_mono subset_closure)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.image_inside, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/JordanDisk.lean:240-245, lib 73afa41051ce.
theorem image_inside (Φ : (EuclideanSpace ℝ (Fin 2)) ≃ₜ (EuclideanSpace ℝ (Fin 2))) (C : Set (EuclideanSpace ℝ (Fin 2))) : Φ '' inside C = inside (Φ '' C) := by
  refine (image_inside_subset Φ C).antisymm ?_
  intro y hy
  have := image_inside_subset Φ.symm (Φ '' C) (mem_image_of_mem _ hy)
  rw [symm_image_image'] at this
  exact ⟨_, this, Φ.apply_symm_apply y⟩

end InsideOutside
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
end

end
