-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/CirclePosition/JordanDisk.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition.Schoenflies

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition
open Metric Set Topology Bornology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.circleLoop, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:25-27, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
/-- The standard loop around the unit circle of `ℝ²`. -/
noncomputable def circleLoop (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (Circle.exp (2 * Real.pi * t) : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.continuous_circleLoop, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:29-32, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
theorem continuous_circleLoop : Continuous circleLoop := by
  unfold circleLoop
  exact Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.norm_circleLoop, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:34-37, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
theorem norm_circleLoop (t : ℝ) : ‖circleLoop t‖ = 1 := by
  unfold circleLoop
  rw [LinearIsometryEquiv.norm_map]
  exact Circle.norm_coe _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.circleLoop_eq_iff, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:39-50, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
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
--   Submission.Obl.hs_surface_circle_finite_position.isLoop_circleLoop, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:52-67, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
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
--   Submission.Obl.hs_surface_circle_finite_position.circleLoop_image, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:69-94, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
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
--   Submission.Obl.hs_surface_circle_finite_position.isJordanCurve_sphere, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:96-97, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology
theorem isJordanCurve_sphere : IsJordanCurve (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨circleLoop, isLoop_circleLoop, circleLoop_image⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition
open Metric Set Topology Bornology
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.one_lt_rank_plane, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:103-105, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem one_lt_rank_plane : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.compl_closedBall_eq_image, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:107-143, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem compl_closedBall_eq_image :
    (closedBall (0 : E2) 1)ᶜ = (fun x : E2 => x + ‖x‖⁻¹ • x) '' {0}ᶜ := by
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
--   Submission.Obl.hs_surface_circle_finite_position.isConnected_compl_closedBall_one, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:145-151, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem isConnected_compl_closedBall_one : IsConnected ((closedBall (0 : E2) 1)ᶜ) := by
  rw [compl_closedBall_eq_image]
  refine (isConnected_compl_singleton_of_one_lt_rank one_lt_rank_plane 0).image _ ?_
  intro x hx
  have hx0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hx)
  exact (continuousAt_id.add ((continuous_norm.continuousAt.inv₀ hx0).smul
    continuousAt_id)).continuousWithinAt

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.not_isBounded_compl_closedBall_one, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:153-158, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem not_isBounded_compl_closedBall_one : ¬ IsBounded ((closedBall (0 : E2) 1)ᶜ) := by
  intro h
  apply NormedSpace.unbounded_univ ℝ E2
  have : (Set.univ : Set E2) = closedBall 0 1 ∪ (closedBall 0 1)ᶜ := by simp
  rw [this]
  exact isBounded_closedBall.union h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.inside_sphere, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:160-198, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem inside_sphere : inside (sphere (0 : E2) 1) = ball 0 1 := by
  ext x
  rw [mem_inside_iff]
  constructor
  · rintro ⟨hxC, hb⟩
    by_contra hx
    have hx' : 1 < ‖x‖ := by
      rw [mem_sphere_zero_iff_norm] at hxC
      rw [mem_ball_zero_iff, not_lt] at hx
      exact lt_of_le_of_ne hx (Ne.symm hxC)
    have hsub : (closedBall (0 : E2) 1)ᶜ ⊆ connectedComponentIn (sphere (0 : E2) 1)ᶜ x := by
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
    have hsub : connectedComponentIn (sphere (0 : E2) 1)ᶜ x ⊆ ball 0 1 := by
      have hcover : connectedComponentIn (sphere (0 : E2) 1)ᶜ x ⊆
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
--   Submission.Obl.hs_surface_circle_finite_position.outside_sphere, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:200-225, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem outside_sphere : outside (sphere (0 : E2) 1) = (closedBall 0 1)ᶜ := by
  have h1 := inside_union_outside (sphere (0 : E2) 1)
  have h2 : Disjoint (inside (sphere (0 : E2) 1)) (outside (sphere (0 : E2) 1)) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, hb⟩ ⟨-, hnb⟩
    exact hnb hb
  rw [inside_sphere] at h1 h2
  ext x
  constructor
  · intro hx hxc
    have hxs : x ∉ sphere (0 : E2) 1 := hx.1
    have : x ∈ ball (0 : E2) 1 := by
      rw [← sphere_union_ball] at hxc
      rcases hxc with h | h
      · exact absurd h hxs
      · exact h
    exact Set.disjoint_left.1 h2 this hx
  · intro hx
    have hxs : x ∈ (sphere (0 : E2) 1)ᶜ := by
      intro h
      apply hx
      exact sphere_subset_closedBall h
    rw [← h1] at hxs
    rcases hxs with h | h
    · exact absurd (ball_subset_closedBall h) hx
    · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.symm_image_image', obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:227-228, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem symm_image_image' (Φ : E2 ≃ₜ E2) (s : Set E2) : Φ.symm '' (Φ '' s) = s := by
  simp [Set.image_image]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.image_inside_subset, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:230-236, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
/-- A homeomorphism of the plane carries the inside of a set into the inside of its image. -/
theorem image_inside_subset (Φ : E2 ≃ₜ E2) (C : Set E2) : Φ '' inside C ⊆ inside (Φ '' C) := by
  rintro _ ⟨x, ⟨hxC, hb⟩, rfl⟩
  refine ⟨fun h => hxC ((Φ.injective.mem_set_image).1 h), ?_⟩
  rw [← Φ.image_compl, ← Φ.image_connectedComponentIn hxC]
  exact (hb.isCompact_closure.image Φ.continuous).isBounded.subset
    (image_mono subset_closure)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.image_inside, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:238-243, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem image_inside (Φ : E2 ≃ₜ E2) (C : Set E2) : Φ '' inside C = inside (Φ '' C) := by
  refine (image_inside_subset Φ C).antisymm ?_
  intro y hy
  have := image_inside_subset Φ.symm (Φ '' C) (mem_image_of_mem _ hy)
  rw [symm_image_image'] at this
  exact ⟨_, this, Φ.apply_symm_apply y⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.image_outside_subset, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:245-255, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
/-- A homeomorphism of the plane carries the outside of a set into the outside of its image. -/
theorem image_outside_subset (Φ : E2 ≃ₜ E2) (C : Set E2) :
    Φ '' outside C ⊆ outside (Φ '' C) := by
  rintro _ ⟨x, ⟨hxC, hb⟩, rfl⟩
  refine ⟨fun h => hxC ((Φ.injective.mem_set_image).1 h), ?_⟩
  rw [← Φ.image_compl, ← Φ.image_connectedComponentIn hxC]
  intro hb'
  apply hb
  have := (hb'.isCompact_closure.image Φ.symm.continuous).isBounded.subset
    (image_mono subset_closure)
  rwa [symm_image_image'] at this

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.image_outside, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:257-262, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
theorem image_outside (Φ : E2 ≃ₜ E2) (C : Set E2) : Φ '' outside C = outside (Φ '' C) := by
  refine (image_outside_subset Φ C).antisymm ?_
  intro y hy
  have := image_outside_subset Φ.symm (Φ '' C) (mem_image_of_mem _ hy)
  rw [symm_image_image'] at this
  exact ⟨_, this, Φ.apply_symm_apply y⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_circle_finite_position.exists_homeomorph_sphere, obligation o106, Submission/Obl/hs_surface_circle_finite_position/JordanDisk.lean:264-284, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_circle_finite_position | open Metric Set Schoenflies Topology Bornology | section InsideOutside
/-- **Jordan domains are round.** For every Jordan curve `C` there is a homeomorphism of the
plane carrying `C`, its inside and its outside onto the unit circle, the open unit ball and the
complement of the closed unit ball. -/
theorem exists_homeomorph_sphere {C : Set E2} (hC : IsJordanCurve C) :
    ∃ Φ : E2 ≃ₜ E2, Φ '' C = sphere 0 1 ∧ Φ '' inside C = ball 0 1 ∧
      Φ '' outside C = (closedBall 0 1)ᶜ := by
  obtain ⟨e⟩ := hC.homeomorph isJordanCurve_sphere
  obtain ⟨Φ, hΦ⟩ := jordan_schoenflies_of_homeomorph hC isJordanCurve_sphere e
  have hΦC : Φ '' C = sphere 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [show Φ x = e ⟨x, hx⟩ from hΦ ⟨x, hx⟩]
      exact (e ⟨x, hx⟩).2
    · intro hy
      obtain ⟨x, hx⟩ := e.surjective ⟨y, hy⟩
      refine ⟨x, x.2, ?_⟩
      rw [hΦ x, hx]
  refine ⟨Φ, hΦC, ?_, ?_⟩
  · rw [image_inside, hΦC, inside_sphere]
  · rw [image_outside, hΦC, outside_sphere]

end
end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.CirclePosition

