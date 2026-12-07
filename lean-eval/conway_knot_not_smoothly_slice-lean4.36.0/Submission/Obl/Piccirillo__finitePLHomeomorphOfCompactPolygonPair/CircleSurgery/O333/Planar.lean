import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O296.Innermost
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingConnected
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.CrossingJordan
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.ImmersionCompact
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.InnermostCollision
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Orientation
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.SheetTopology

noncomputable section

variable [planeFacts : Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.JordanTheorems]
include planeFacts

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry


section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.CirclePlan, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:21-89, lib 73afa41051ce.
/-- The parameter-disk data of one circle surgery. -/
structure CirclePlan {Y : Type*} [TopologicalSpace Y] (d : C(Disk, Y)) where
  K : Set (collisionPairs id d)
  C : Set Disk
  C' : Set Disk
  P : Set Disk
  Q : Set Disk
  P' : Set Disk
  Q' : Set Disk
  τ : Disk → Disk
  nested : Prop
  isClopen_K : IsClopen K
  K_nonempty : K.Nonempty
  K_fst_int : ∀ v ∈ K, ‖(v.1.1 : ℂ)‖ < 1
  K_snd_int : ∀ v ∈ K, ‖(v.1.2 : ℂ)‖ < 1
  C_eq : C = (fun v : collisionPairs id d => v.1.1) '' K
  C'_eq : C' = (fun v : collisionPairs id d => v.1.2) '' K
  swap_not_mem : ∀ v ∈ K, collisionSwap v ∉ K
  isCompact_C : IsCompact C
  isCompact_C' : IsCompact C'
  disjoint_C_C' : Disjoint C C'
  /-- Every double point with first parameter on `C` belongs to `K`. -/
  mem_K_of_fst : ∀ z w : Disk, z ≠ w → d z = d w → z ∈ C → ∃ v ∈ K, v.1 = (z, w)
  /-- Every double point with second parameter on `C'` belongs to `K`. -/
  mem_K_of_snd : ∀ z w : Disk, z ≠ w → d z = d w → w ∈ C' → ∃ v ∈ K, v.1 = (z, w)
  isOpen_P : IsOpen P
  isOpen_Q : IsOpen Q
  disjoint_P_Q : Disjoint P Q
  disjoint_P_C : Disjoint P C
  disjoint_Q_C : Disjoint Q C
  cover : ∀ z, z ∈ P ∨ z ∈ C ∨ z ∈ Q
  C_subset_closure_P : C ⊆ closure P
  C_subset_closure_Q : C ⊆ closure Q
  closure_P : closure P = P ∪ C
  PC_int : ∀ z ∈ P ∪ C, ‖(z : ℂ)‖ < 1
  isOpen_P' : IsOpen P'
  isOpen_Q' : IsOpen Q'
  disjoint_P'_Q' : Disjoint P' Q'
  disjoint_P'_C' : Disjoint P' C'
  disjoint_Q'_C' : Disjoint Q' C'
  cover' : ∀ z, z ∈ P' ∨ z ∈ C' ∨ z ∈ Q'
  C'_subset_closure_P' : C' ⊆ closure P'
  C'_subset_closure_Q' : C' ⊆ closure Q'
  closure_P' : closure P' = P' ∪ C'
  P'C'_int : ∀ z ∈ P' ∪ C', ‖(z : ℂ)‖ < 1
  /-- No double point inside the innermost curve `C`. -/
  innermost : ∀ z ∈ P, ∀ w, z ≠ w → d z ≠ d w
  case_nested : nested → C ∪ P ⊆ P'
  case_disjoint : ¬ nested → Disjoint (C ∪ P) (C' ∪ P')
  continuous_d_τ : Continuous fun z => d (τ z)
  τ_injective : Function.Injective τ
  τ_eq_self : ∀ z, z ∈ Q → z ∈ Q' → τ z = z
  τ_P'C' : ∀ z ∈ P' ∪ C', τ z ∈ P ∪ C
  τ_P' : ∀ z ∈ P', τ z ∈ P
  τ_C' : ∀ z ∈ C', τ z ∈ C ∧ d (τ z) = d z
  continuousOn_τ_P'C' : ContinuousOn τ (P' ∪ C')
  τ_homeo_P' : ∃ h : ↥P' ≃ₜ ↥P, ∀ z : ↥P', τ z = (h z : Disk)
  image_τ_P'C' : τ '' (P' ∪ C') = P ∪ C
  image_τ_C' : τ '' C' = C
  τ_nested_Q' : nested → ∀ z ∈ Q', τ z = z
  range_τ_nested : nested → range τ = Q' ∪ (P ∪ C)
  τ_PC : ¬ nested → ∀ z ∈ P ∪ C, τ z ∈ P' ∪ C'
  τ_P : ¬ nested → ∀ z ∈ P, τ z ∈ P'
  τ_C : ¬ nested → ∀ z ∈ C, τ z ∈ C' ∧ d (τ z) = d z
  continuousOn_τ_PC : ¬ nested → ContinuousOn τ (P ∪ C)
  τ_homeo_P : ¬ nested → ∃ h : ↥P ≃ₜ ↥P', ∀ z : ↥P, τ z = (h z : Disk)
  image_τ_PC : ¬ nested → τ '' (P ∪ C) = P' ∪ C'
  image_τ_C : ¬ nested → τ '' C = C'
  surjective_τ_disjoint : ¬ nested → Function.Surjective τ

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:96-97, lib 73afa41051ce.
/-- The parameter disk, read in the Euclidean plane of the Jordan curve theorem. -/
noncomputable def planIota (z : Disk) : Plane := Complex.orthonormalBasisOneI.repr (z : ℂ)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.norm_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:99-100, lib 73afa41051ce.
theorem norm_planIota (z : Disk) : ‖planIota z‖ = ‖(z : ℂ)‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.isEmbedding_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:102-103, lib 73afa41051ce.
theorem isEmbedding_planIota : IsEmbedding planIota :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.continuous_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:105-105, lib 73afa41051ce.
theorem continuous_planIota : Continuous planIota := isEmbedding_planIota.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota_injective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:107-107, lib 73afa41051ce.
theorem planIota_injective : Function.Injective planIota := isEmbedding_planIota.injective

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota_mem_closedBall, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:109-111, lib 73afa41051ce.
theorem planIota_mem_closedBall (z : Disk) : planIota z ∈ Metric.closedBall (0 : Plane) 1 := by
  rw [mem_closedBall_zero_iff, norm_planIota]
  exact mem_closedBall_zero_iff.mp z.property

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planRetract, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:113-115, lib 73afa41051ce.
/-- The radial retraction of the plane onto the closed unit disk, read in `ℂ`. -/
noncomputable def planRetract (x : Plane) : ℂ :=
  (max 1 ‖x‖)⁻¹ • Complex.orthonormalBasisOneI.repr.symm x

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planRetract_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:117-120, lib 73afa41051ce.
theorem planRetract_mem (x : Plane) : planRetract x ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, planRetract, norm_smul, LinearIsometryEquiv.norm_map, norm_inv,
    Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact inv_mul_le_one_of_le₀ (le_max_right _ _) (le_trans zero_le_one (le_max_left _ _))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planDelta, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:122-123, lib 73afa41051ce.
/-- A continuous left inverse of `planIota`, exact on the closed unit disk. -/
noncomputable def planDelta (x : Plane) : Disk := ⟨planRetract x, planRetract_mem x⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.continuous_planDelta, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:125-130, lib 73afa41051ce.
theorem continuous_planDelta : Continuous planDelta := by
  apply Continuous.subtype_mk
  show Continuous fun x : Plane => (max 1 ‖x‖)⁻¹ • Complex.orthonormalBasisOneI.repr.symm x
  exact ((continuous_const.max continuous_norm).inv₀
      (fun x => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne')).smul
    Complex.orthonormalBasisOneI.repr.symm.continuous

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota_planDelta, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:132-134, lib 73afa41051ce.
theorem planIota_planDelta {x : Plane} (hx : ‖x‖ ≤ 1) : planIota (planDelta x) = x := by
  simp only [planIota, planDelta, planRetract, max_eq_left hx, inv_one, one_smul,
    LinearIsometryEquiv.apply_symm_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planDelta_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:136-141, lib 73afa41051ce.
theorem planDelta_planIota (z : Disk) : planDelta (planIota z) = z := by
  apply Subtype.ext
  have hz : ‖planIota z‖ ≤ 1 := mem_closedBall_zero_iff.mp (planIota_mem_closedBall z)
  simp only [planDelta, planRetract]
  rw [max_eq_left hz, inv_one, one_smul]
  simp only [planIota, LinearIsometryEquiv.symm_apply_apply]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota_planDelta_of_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:143-145, lib 73afa41051ce.
theorem planIota_planDelta_of_mem {x : Plane} (hx : x ∈ Metric.ball (0 : Plane) 1) :
    planIota (planDelta x) = x :=
  planIota_planDelta (mem_ball_zero_iff.mp hx).le

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.image_preimage_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:147-154, lib 73afa41051ce.
theorem image_preimage_planIota {S : Set Plane} (hS : S ⊆ Metric.ball (0 : Plane) 1) :
    planIota '' (planIota ⁻¹' S) = S := by
  apply Subset.antisymm (image_preimage_subset _ _)
  intro x hx
  refine ⟨planDelta x, ?_, planIota_planDelta_of_mem (hS hx)⟩
  change planIota (planDelta x) ∈ S
  rw [planIota_planDelta_of_mem (hS hx)]
  exact hx

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.closure_preimage_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:156-158, lib 73afa41051ce.
theorem closure_preimage_planIota {S : Set Plane} (hS : S ⊆ Metric.ball (0 : Plane) 1) :
    closure (planIota ⁻¹' S) = planIota ⁻¹' closure S := by
  rw [isEmbedding_planIota.closure_eq_preimage_closure_image, image_preimage_planIota hS]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.mem_closure_preimage_planIota, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:160-171, lib 73afa41051ce.
theorem mem_closure_preimage_planIota {S : Set Plane} {z : Disk} (hz : ‖(z : ℂ)‖ < 1)
    (h : planIota z ∈ closure S) : z ∈ closure (planIota ⁻¹' S) := by
  rw [isEmbedding_planIota.closure_eq_preimage_closure_image]
  have hzb : planIota z ∈ Metric.ball (0 : Plane) 1 := by
    rw [mem_ball_zero_iff, norm_planIota]; exact hz
  have h1 := Metric.isOpen_ball.inter_closure ⟨hzb, h⟩
  refine closure_mono ?_ h1
  rintro x ⟨hxb, hxS⟩
  refine ⟨planDelta x, ?_, planIota_planDelta_of_mem hxb⟩
  change planIota (planDelta x) ∈ S
  rw [planIota_planDelta_of_mem hxb]
  exact hxS

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section Sides
variable {J : Set Plane}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_isOpen_inside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:180-181, lib 73afa41051ce.
theorem plan_isOpen_inside (hJ : IsJordanCurve J) : IsOpen (planIota ⁻¹' inside J) :=
  (jordan_curve_isSeparating hJ).isOpen_inside.preimage continuous_planIota

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_isOpen_outside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:183-184, lib 73afa41051ce.
theorem plan_isOpen_outside (hJ : IsJordanCurve J) : IsOpen (planIota ⁻¹' outside J) :=
  (jordan_curve_isSeparating hJ).isOpen_outside.preimage continuous_planIota

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_disjoint_inside_outside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:186-188, lib 73afa41051ce.
theorem plan_disjoint_inside_outside :
    Disjoint (planIota ⁻¹' inside J) (planIota ⁻¹' outside J) :=
  disjoint_inside_outside.preimage _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_disjoint_inside_curve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:190-191, lib 73afa41051ce.
theorem plan_disjoint_inside_curve : Disjoint (planIota ⁻¹' inside J) (planIota ⁻¹' J) :=
  Disjoint.preimage _ (disjoint_left.mpr fun _ hx => hx.1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_disjoint_outside_curve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:193-194, lib 73afa41051ce.
theorem plan_disjoint_outside_curve : Disjoint (planIota ⁻¹' outside J) (planIota ⁻¹' J) :=
  Disjoint.preimage _ (disjoint_left.mpr fun _ hx => hx.1)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_cover, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:196-203, lib 73afa41051ce.
theorem plan_cover (z : Disk) :
    z ∈ planIota ⁻¹' inside J ∨ z ∈ planIota ⁻¹' J ∨ z ∈ planIota ⁻¹' outside J := by
  by_cases hz : planIota z ∈ J
  · exact Or.inr (Or.inl hz)
  · have : planIota z ∈ inside J ∪ outside J := by rw [inside_union_outside]; exact hz
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_jordanRegion_subset_ball, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:205-207, lib 73afa41051ce.
theorem plan_jordanRegion_subset_ball (hJ : IsJordanCurve J)
    (hb : J ⊆ Metric.ball (0 : Plane) 1) : jordanRegion J ⊆ Metric.ball (0 : Plane) 1 :=
  Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball.jordanRegion_subset_unit_ball hJ hb

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_inside_subset_ball, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:209-211, lib 73afa41051ce.
theorem plan_inside_subset_ball (hJ : IsJordanCurve J)
    (hb : J ⊆ Metric.ball (0 : Plane) 1) : inside J ⊆ Metric.ball (0 : Plane) 1 :=
  subset_union_right.trans (plan_jordanRegion_subset_ball hJ hb)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_closure_inside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:213-216, lib 73afa41051ce.
theorem plan_closure_inside (hJ : IsJordanCurve J) (hb : J ⊆ Metric.ball (0 : Plane) 1) :
    closure (planIota ⁻¹' inside J) = planIota ⁻¹' inside J ∪ planIota ⁻¹' J := by
  rw [closure_preimage_planIota (plan_inside_subset_ball hJ hb), ← jordanRegion_eq_closure hJ,
    jordanRegion, preimage_union, union_comm]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_curve_subset_closure_inside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:218-222, lib 73afa41051ce.
theorem plan_curve_subset_closure_inside (hJ : IsJordanCurve J)
    (hb : J ⊆ Metric.ball (0 : Plane) 1) :
    planIota ⁻¹' J ⊆ closure (planIota ⁻¹' inside J) := by
  rw [plan_closure_inside hJ hb]
  exact subset_union_right

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_curve_subset_closure_outside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:224-232, lib 73afa41051ce.
theorem plan_curve_subset_closure_outside (hJ : IsJordanCurve J)
    (hb : J ⊆ Metric.ball (0 : Plane) 1) :
    planIota ⁻¹' J ⊆ closure (planIota ⁻¹' outside J) := by
  intro z hz
  have hzb := hb hz
  rw [mem_ball_zero_iff, norm_planIota] at hzb
  apply mem_closure_preimage_planIota hzb
  apply frontier_subset_closure
  rwa [(jordan_curve_isSeparating hJ).frontier_outside]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_region_int, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:234-242, lib 73afa41051ce.
theorem plan_region_int (hJ : IsJordanCurve J) (hb : J ⊆ Metric.ball (0 : Plane) 1) :
    ∀ z ∈ planIota ⁻¹' inside J ∪ planIota ⁻¹' J, ‖(z : ℂ)‖ < 1 := by
  intro z hz
  have : planIota z ∈ jordanRegion J := by
    rcases hz with hz | hz
    · exact Or.inr hz
    · exact Or.inl hz
  have h := plan_jordanRegion_subset_ball hJ hb this
  rwa [mem_ball_zero_iff, norm_planIota] at h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_mem_region_iff, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:244-247, lib 73afa41051ce.
theorem plan_mem_region_iff {z : Disk} :
    z ∈ planIota ⁻¹' inside J ∪ planIota ⁻¹' J ↔ planIota z ∈ jordanRegion J := by
  simp only [mem_union, mem_preimage, jordanRegion]
  exact or_comm

end Sides
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section TwoCurves
variable {J J' : Set Plane}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_regions_disjoint, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:257-279, lib 73afa41051ce.
/-- If two disjoint Jordan curves lie outside each other, their closed disks are disjoint. -/
theorem plan_regions_disjoint (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J')
    (hdis : Disjoint J J') (h1 : J' ⊆ outside J) (h2 : J ⊆ outside J') :
    Disjoint (jordanRegion J) (jordanRegion J') := by
  have hsep := _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.jordan_curve_isSeparating hJ
  have hsep' := _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.jordan_curve_isSeparating hJ'
  have hconn : IsPreconnected (jordanRegion J') := by
    rw [jordanRegion_eq_closure hJ']
    exact hsep'.isConnected_inside.isPreconnected.closure
  have hcompl : jordanRegion J' ⊆ outside J ∪ inside J := by
    rw [union_comm, inside_union_outside]
    rintro x (hx | hx) hxJ
    · exact disjoint_left.mp hdis hxJ hx
    · exact disjoint_left.mp disjoint_inside_outside hx (h2 hxJ)
  obtain ⟨p, hp⟩ := hJ'.nonempty
  have hsub : jordanRegion J' ⊆ outside J :=
    hconn.subset_left_of_subset_union hsep.isOpen_outside hsep.isOpen_inside
      disjoint_inside_outside.symm hcompl ⟨p, Or.inl hp, h1 hp⟩
  refine Disjoint.mono_right hsub ?_
  rw [disjoint_left]
  rintro x (hx | hx) hxo
  · exact hxo.1 hx
  · exact disjoint_left.mp disjoint_inside_outside hx hxo

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_dichotomy, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:281-295, lib 73afa41051ce.
/-- Two disjoint Jordan curves, the second outside the first: either the closed disk of the
first lies inside the second, or the two closed disks are disjoint. -/
theorem plan_dichotomy (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J')
    (hdis : Disjoint J J') (h1 : J' ⊆ outside J) :
    jordanRegion J ⊆ inside J' ∨ Disjoint (jordanRegion J) (jordanRegion J') := by
  have hsep' := _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.jordan_curve_isSeparating hJ'
  have hcover : J ⊆ inside J' ∪ outside J' := by
    rw [inside_union_outside]
    intro x hx hx'
    exact disjoint_left.mp hdis hx hx'
  rcases hJ.isConnected.isPreconnected.subset_or_subset hsep'.isOpen_inside
    hsep'.isOpen_outside disjoint_inside_outside hcover with h | h
  · exact Or.inl
      (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.Sources.hs_separator_core_disk_innermost_ball.jordanRegion_subset_inside hJ' hJ h)
  · exact Or.inr (plan_regions_disjoint hJ hJ' hdis h1 h)

end TwoCurves
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section Tau

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planTau, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:305-308, lib 73afa41051ce.
open Classical in
/-- The reparametrization of a circle surgery, from an extension `f` of the partner map over the
closed disk `P' ∪ C'` and its inverse `g` over the closed disk `P ∪ C`. -/
noncomputable def planTau (C C' P P' : Set Disk) (f g : Disk → Disk) (z : Disk) : Disk :=
  if z ∈ P' ∪ C' then f z else if z ∈ P ∪ C then g z else z

end Tau
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section Tau
variable {C C' P P' Q Q' : Set Disk} {f g : Disk → Disk}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planTau_of_mem', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:312-313, lib 73afa41051ce.
theorem planTau_of_mem' {z : Disk} (h : z ∈ P' ∪ C') : planTau C C' P P' f g z = f z := by
  rw [planTau, ite_eq_left h]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planTau_of_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:315-317, lib 73afa41051ce.
theorem planTau_of_mem {z : Disk} (h1 : z ∉ P' ∪ C') (h2 : z ∈ P ∪ C) :
    planTau C C' P P' f g z = g z := by
  rw [planTau, ite_eq_right h1, ite_eq_left h2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planTau_of_not_mem, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:319-321, lib 73afa41051ce.
theorem planTau_of_not_mem {z : Disk} (h1 : z ∉ P' ∪ C') (h2 : z ∉ P ∪ C) :
    planTau C C' P P' f g z = z := by
  rw [planTau, ite_eq_right h1, ite_eq_right h2]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_frontier_subset, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:323-330, lib 73afa41051ce.
theorem plan_frontier_subset {P C : Set Disk} (hP : IsOpen P) (hcl : closure P = P ∪ C) :
    frontier (P ∪ C) ⊆ C := by
  have hc : IsClosed (P ∪ C) := hcl ▸ isClosed_closure
  intro z hz
  rw [frontier, hc.closure_eq] at hz
  rcases hz.1 with h | h
  · exact absurd (interior_maximal subset_union_left hP h) hz.2
  · exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_continuous_d_tau, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:332-360, lib 73afa41051ce.
theorem plan_continuous_d_tau {Y : Type*} [TopologicalSpace Y] (d : C(Disk, Y))
    (hP : IsOpen P) (hP' : IsOpen P')
    (hclP : closure P = P ∪ C) (hclP' : closure P' = P' ∪ C')
    (hC'PC : Disjoint C' (P ∪ C)) (hf : Continuous f) (hg : Continuous g)
    (hfd : ∀ z ∈ C', d (f z) = d z) (hgd : ∀ z ∈ C, d (g z) = d z) :
    Continuous fun z => d (planTau C C' P P' f g z) := by
  classical
  have hfr := plan_frontier_subset hP hclP
  have hfr' := plan_frontier_subset hP' hclP'
  have hinner : Continuous fun z => if z ∈ P ∪ C then d (g z) else d z := by
    apply Continuous.if
    · intro a ha
      exact hgd a (hfr ha)
    · exact d.continuous.comp hg
    · exact d.continuous
  have heq : (fun z => d (planTau C C' P P' f g z)) =
      fun z => if z ∈ P' ∪ C' then d (f z) else (if z ∈ P ∪ C then d (g z) else d z) := by
    funext z
    unfold planTau
    split_ifs <;> rfl
  rw [heq]
  apply Continuous.if
  · intro a ha
    have haC' := hfr' ha
    have haPC : a ∉ P ∪ C := fun h => disjoint_left.mp hC'PC haC' h
    rw [ite_eq_right haPC]
    exact hfd a haC'
  · exact d.continuous.comp hf
  · exact hinner

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_not_mem_of_disjoint, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:362-366, lib 73afa41051ce.
theorem plan_not_mem_of_disjoint (hdis : Disjoint (C ∪ P) (C' ∪ P')) {z : Disk}
    (hz : z ∈ P ∪ C) : z ∉ P' ∪ C' := by
  intro h
  rw [union_comm] at hz h
  exact disjoint_left.mp hdis hz h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_injective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:368-406, lib 73afa41051ce.
theorem plan_tau_injective {nested : Prop} (hnest : nested → C ∪ P ⊆ P')
    (hdisj : ¬ nested → Disjoint (C ∪ P) (C' ∪ P'))
    (hfPC : MapsTo f (P' ∪ C') (P ∪ C)) (hgPC : MapsTo g (P ∪ C) (P' ∪ C'))
    (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    Function.Injective (planTau C C' P P' f g) := by
  have key : ∀ z, z ∈ P ∪ C → z ∉ P' ∪ C' → Disjoint (C ∪ P) (C' ∪ P') := by
    intro z hz hz'
    by_cases hn : nested
    · exfalso
      apply hz'
      rw [union_comm] at hz
      exact Or.inl (hnest hn hz)
    · exact hdisj hn
  have cross : ∀ a b, a ∈ P' ∪ C' → b ∉ P' ∪ C' →
      planTau C C' P P' f g a ≠ planTau C C' P P' f g b := by
    intro a b ha hb hab
    rw [planTau_of_mem' ha] at hab
    by_cases hb2 : b ∈ P ∪ C
    · rw [planTau_of_mem hb hb2] at hab
      have h1 := hfPC ha
      have h2 := hgPC hb2
      rw [hab] at h1
      exact plan_not_mem_of_disjoint (key b hb2 hb) h1 h2
    · rw [planTau_of_not_mem hb hb2] at hab
      exact hb2 (hab ▸ hfPC ha)
  intro a b hab
  by_cases ha : a ∈ P' ∪ C' <;> by_cases hb : b ∈ P' ∪ C'
  · rw [planTau_of_mem' ha, planTau_of_mem' hb] at hab
    rw [← hgf a ha, ← hgf b hb, hab]
  · exact absurd hab (cross a b ha hb)
  · exact absurd hab.symm (cross b a hb ha)
  · by_cases ha2 : a ∈ P ∪ C <;> by_cases hb2 : b ∈ P ∪ C
    · rw [planTau_of_mem ha ha2, planTau_of_mem hb hb2] at hab
      rw [← hfg a ha2, ← hfg b hb2, hab]
    · rw [planTau_of_mem ha ha2, planTau_of_not_mem hb hb2] at hab
      exact absurd (hab ▸ hgPC ha2) hb
    · rw [planTau_of_not_mem ha ha2, planTau_of_mem hb hb2] at hab
      exact absurd (hab ▸ hgPC hb2) ha
    · rwa [planTau_of_not_mem ha ha2, planTau_of_not_mem hb hb2] at hab

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_eq_self, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:408-418, lib 73afa41051ce.
theorem plan_tau_eq_self (hPQ : Disjoint P Q) (hQC : Disjoint Q C) (hP'Q' : Disjoint P' Q')
    (hQ'C' : Disjoint Q' C') :
    ∀ z, z ∈ Q → z ∈ Q' → planTau C C' P P' f g z = z := by
  intro z hz hz'
  apply planTau_of_not_mem
  · rintro (h | h)
    · exact disjoint_left.mp hP'Q' h hz'
    · exact disjoint_left.mp hQ'C' hz' h
  · rintro (h | h)
    · exact disjoint_left.mp hPQ h hz
    · exact disjoint_left.mp hQC hz h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_P'C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:420-424, lib 73afa41051ce.
theorem plan_tau_P'C' (hfPC : MapsTo f (P' ∪ C') (P ∪ C)) :
    ∀ z ∈ P' ∪ C', planTau C C' P P' f g z ∈ P ∪ C := by
  intro z hz
  rw [planTau_of_mem' hz]
  exact hfPC hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_P', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:426-429, lib 73afa41051ce.
theorem plan_tau_P' (hfP : MapsTo f P' P) : ∀ z ∈ P', planTau C C' P P' f g z ∈ P := by
  intro z hz
  rw [planTau_of_mem' (Or.inl hz)]
  exact hfP hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:431-436, lib 73afa41051ce.
theorem plan_tau_C' {Y : Type*} {d : Disk → Y} (hfC : MapsTo f C' C)
    (hfd : ∀ z ∈ C', d (f z) = d z) :
    ∀ z ∈ C', planTau C C' P P' f g z ∈ C ∧ d (planTau C C' P P' f g z) = d z := by
  intro z hz
  rw [planTau_of_mem' (Or.inr hz)]
  exact ⟨hfC hz, hfd z hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_continuousOn_tau_P'C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:438-440, lib 73afa41051ce.
theorem plan_continuousOn_tau_P'C' (hf : Continuous f) :
    ContinuousOn (planTau C C' P P' f g) (P' ∪ C') :=
  hf.continuousOn.congr fun _ hz => planTau_of_mem' hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_homeo_P', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:442-453, lib 73afa41051ce.
theorem plan_tau_homeo_P' (hf : Continuous f) (hg : Continuous g)
    (hfP : MapsTo f P' P) (hgP : MapsTo g P P')
    (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    ∃ h : ↥P' ≃ₜ ↥P, ∀ z : ↥P', planTau C C' P P' f g z = (h z : Disk) := by
  let h : ↥P' ≃ₜ ↥P :=
    { toFun := fun z => ⟨f z, hfP z.2⟩
      invFun := fun y => ⟨g y, hgP y.2⟩
      left_inv := fun z => Subtype.ext (hgf z (Or.inl z.2))
      right_inv := fun y => Subtype.ext (hfg y (Or.inl y.2))
      continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨h, fun z => planTau_of_mem' (Or.inl z.2)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_image_tau_P'C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:455-462, lib 73afa41051ce.
theorem plan_image_tau_P'C' (hfPC : MapsTo f (P' ∪ C') (P ∪ C))
    (hgPC : MapsTo g (P ∪ C) (P' ∪ C')) (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    planTau C C' P P' f g '' (P' ∪ C') = P ∪ C := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact plan_tau_P'C' hfPC z hz
  · intro y hy
    exact ⟨g y, hgPC hy, by rw [planTau_of_mem' (hgPC hy), hfg y hy]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_image_tau_C', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:464-472, lib 73afa41051ce.
theorem plan_image_tau_C' (hfC : MapsTo f C' C) (hgC : MapsTo g C C')
    (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    planTau C C' P P' f g '' C' = C := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [planTau_of_mem' (Or.inr hz)]
    exact hfC hz
  · intro y hy
    exact ⟨g y, hgC hy, by rw [planTau_of_mem' (Or.inr (hgC hy)), hfg y (Or.inr hy)]⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_nested_Q', obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:474-484, lib 73afa41051ce.
theorem plan_tau_nested_Q' (hnest : C ∪ P ⊆ P') (hP'Q' : Disjoint P' Q')
    (hQ'C' : Disjoint Q' C') : ∀ z ∈ Q', planTau C C' P P' f g z = z := by
  intro z hz
  have h1 : z ∉ P' ∪ C' := by
    rintro (h | h)
    · exact disjoint_left.mp hP'Q' h hz
    · exact disjoint_left.mp hQ'C' hz h
  apply planTau_of_not_mem h1
  intro h
  rw [union_comm] at h
  exact h1 (Or.inl (hnest h))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_range_tau_nested, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:486-508, lib 73afa41051ce.
theorem plan_range_tau_nested (hnest : C ∪ P ⊆ P') (hP'Q' : Disjoint P' Q')
    (hQ'C' : Disjoint Q' C') (cover' : ∀ z, z ∈ P' ∨ z ∈ C' ∨ z ∈ Q')
    (hfPC : MapsTo f (P' ∪ C') (P ∪ C)) (hgPC : MapsTo g (P ∪ C) (P' ∪ C'))
    (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    range (planTau C C' P P' f g) = Q' ∪ (P ∪ C) := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ P' ∪ C'
    · exact Or.inr (plan_tau_P'C' hfPC z hz)
    · have hz2 : z ∉ P ∪ C := by
        intro h
        rw [union_comm] at h
        exact hz (Or.inl (hnest h))
      rw [planTau_of_not_mem hz hz2]
      rcases cover' z with h | h | h
      · exact absurd (Or.inl h) hz
      · exact absurd (Or.inr h) hz
      · exact Or.inl h
  · rintro y (hy | hy)
    · exact ⟨y, plan_tau_nested_Q' hnest hP'Q' hQ'C' y hy⟩
    · rw [← plan_image_tau_P'C' hfPC hgPC hfg] at hy
      obtain ⟨z, -, rfl⟩ := hy
      exact mem_range_self z

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_PC, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:510-514, lib 73afa41051ce.
theorem plan_tau_PC (hdis : Disjoint (C ∪ P) (C' ∪ P')) (hgPC : MapsTo g (P ∪ C) (P' ∪ C')) :
    ∀ z ∈ P ∪ C, planTau C C' P P' f g z ∈ P' ∪ C' := by
  intro z hz
  rw [planTau_of_mem (plan_not_mem_of_disjoint hdis hz) hz]
  exact hgPC hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_P, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:516-520, lib 73afa41051ce.
theorem plan_tau_P (hdis : Disjoint (C ∪ P) (C' ∪ P')) (hgP : MapsTo g P P') :
    ∀ z ∈ P, planTau C C' P P' f g z ∈ P' := by
  intro z hz
  rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (Or.inl hz)) (Or.inl hz)]
  exact hgP hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_C, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:522-527, lib 73afa41051ce.
theorem plan_tau_C {Y : Type*} {d : Disk → Y} (hdis : Disjoint (C ∪ P) (C' ∪ P'))
    (hgC : MapsTo g C C') (hgd : ∀ z ∈ C, d (g z) = d z) :
    ∀ z ∈ C, planTau C C' P P' f g z ∈ C' ∧ d (planTau C C' P P' f g z) = d z := by
  intro z hz
  rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (Or.inr hz)) (Or.inr hz)]
  exact ⟨hgC hz, hgd z hz⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_continuousOn_tau_PC, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:529-531, lib 73afa41051ce.
theorem plan_continuousOn_tau_PC (hdis : Disjoint (C ∪ P) (C' ∪ P')) (hg : Continuous g) :
    ContinuousOn (planTau C C' P P' f g) (P ∪ C) :=
  hg.continuousOn.congr fun _ hz => planTau_of_mem (plan_not_mem_of_disjoint hdis hz) hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_tau_homeo_P, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:533-545, lib 73afa41051ce.
theorem plan_tau_homeo_P (hdis : Disjoint (C ∪ P) (C' ∪ P')) (hf : Continuous f)
    (hg : Continuous g) (hfP : MapsTo f P' P) (hgP : MapsTo g P P')
    (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    ∃ h : ↥P ≃ₜ ↥P', ∀ z : ↥P, planTau C C' P P' f g z = (h z : Disk) := by
  let h : ↥P ≃ₜ ↥P' :=
    { toFun := fun z => ⟨g z, hgP z.2⟩
      invFun := fun y => ⟨f y, hfP y.2⟩
      left_inv := fun z => Subtype.ext (hfg z (Or.inl z.2))
      right_inv := fun y => Subtype.ext (hgf y (Or.inl y.2))
      continuous_toFun := (hg.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hf.comp continuous_subtype_val).subtype_mk _ }
  exact ⟨h, fun z =>
    planTau_of_mem (plan_not_mem_of_disjoint hdis (Or.inl z.2)) (Or.inl z.2)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_image_tau_PC, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:547-556, lib 73afa41051ce.
theorem plan_image_tau_PC (hdis : Disjoint (C ∪ P) (C' ∪ P'))
    (hfPC : MapsTo f (P' ∪ C') (P ∪ C)) (hgPC : MapsTo g (P ∪ C) (P' ∪ C'))
    (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) :
    planTau C C' P P' f g '' (P ∪ C) = P' ∪ C' := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    exact plan_tau_PC hdis hgPC z hz
  · intro y hy
    refine ⟨f y, hfPC hy, ?_⟩
    rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (hfPC hy)) (hfPC hy), hgf y hy]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_image_tau_C, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:558-568, lib 73afa41051ce.
theorem plan_image_tau_C (hdis : Disjoint (C ∪ P) (C' ∪ P')) (hfC : MapsTo f C' C)
    (hgC : MapsTo g C C') (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) :
    planTau C C' P P' f g '' C = C' := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (Or.inr hz)) (Or.inr hz)]
    exact hgC hz
  · intro y hy
    refine ⟨f y, hfC hy, ?_⟩
    rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (Or.inr (hfC hy))) (Or.inr (hfC hy)),
      hgf y (Or.inr hy)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_surjective_tau, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:570-580, lib 73afa41051ce.
theorem plan_surjective_tau (hdis : Disjoint (C ∪ P) (C' ∪ P'))
    (hfPC : MapsTo f (P' ∪ C') (P ∪ C)) (hgPC : MapsTo g (P ∪ C) (P' ∪ C'))
    (hgf : ∀ z ∈ P' ∪ C', g (f z) = z) (hfg : ∀ z ∈ P ∪ C, f (g z) = z) :
    Function.Surjective (planTau C C' P P' f g) := by
  intro y
  by_cases hy : y ∈ P ∪ C
  · exact ⟨g y, by rw [planTau_of_mem' (hgPC hy), hfg y hy]⟩
  · by_cases hy' : y ∈ P' ∪ C'
    · refine ⟨f y, ?_⟩
      rw [planTau_of_mem (plan_not_mem_of_disjoint hdis (hfPC hy')) (hfPC hy'), hgf y hy']
    · exact ⟨y, planTau_of_not_mem hy' hy⟩

end Tau
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section Extension

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planMap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:589-591, lib 73afa41051ce.
/-- The disk map induced by a homeomorphism of the plane (exact where the image stays in the
closed unit disk). -/
noncomputable def planMap (F : Plane ≃ₜ Plane) (z : Disk) : Disk := planDelta (F (planIota z))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.continuous_planMap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:593-594, lib 73afa41051ce.
theorem continuous_planMap (F : Plane ≃ₜ Plane) : Continuous (planMap F) :=
  continuous_planDelta.comp (F.continuous.comp continuous_planIota)

end Extension
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
section Extension
variable {A B : Set Plane} {F : Plane ≃ₜ Plane}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.planIota_planMap, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:598-604, lib 73afa41051ce.
theorem planIota_planMap (hB : IsJordanCurve B) (hbB : B ⊆ Metric.ball (0 : Plane) 1)
    (hFA : F '' A = B) {z : Disk} (hz : planIota z ∈ jordanRegion A) :
    planIota (planMap F z) = F (planIota z) := by
  have : F (planIota z) ∈ jordanRegion B := by
    rw [← hFA, ← image_jordanRegion]
    exact mem_image_of_mem F hz
  exact planIota_planDelta_of_mem (plan_jordanRegion_subset_ball hB hbB this)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_mapsTo_region, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:606-613, lib 73afa41051ce.
theorem plan_mapsTo_region (hB : IsJordanCurve B) (hbB : B ⊆ Metric.ball (0 : Plane) 1)
    (hFA : F '' A = B) :
    MapsTo (planMap F) (planIota ⁻¹' inside A ∪ planIota ⁻¹' A)
      (planIota ⁻¹' inside B ∪ planIota ⁻¹' B) := by
  intro z hz
  rw [plan_mem_region_iff] at hz ⊢
  rw [planIota_planMap hB hbB hFA hz, ← hFA, ← image_jordanRegion]
  exact mem_image_of_mem F hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_mapsTo_inside, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:615-621, lib 73afa41051ce.
theorem plan_mapsTo_inside (hB : IsJordanCurve B) (hbB : B ⊆ Metric.ball (0 : Plane) 1)
    (hFA : F '' A = B) :
    MapsTo (planMap F) (planIota ⁻¹' inside A) (planIota ⁻¹' inside B) := by
  intro z hz
  change planIota (planMap F z) ∈ inside B
  rw [planIota_planMap hB hbB hFA (Or.inr hz), ← hFA, ← image_inside]
  exact mem_image_of_mem F hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_mapsTo_curve, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:623-629, lib 73afa41051ce.
theorem plan_mapsTo_curve (hB : IsJordanCurve B) (hbB : B ⊆ Metric.ball (0 : Plane) 1)
    (hFA : F '' A = B) :
    MapsTo (planMap F) (planIota ⁻¹' A) (planIota ⁻¹' B) := by
  intro z hz
  change planIota (planMap F z) ∈ B
  rw [planIota_planMap hB hbB hFA (Or.inl hz), ← hFA]
  exact mem_image_of_mem F hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_planMap_symm, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:631-637, lib 73afa41051ce.
theorem plan_planMap_symm (hB : IsJordanCurve B) (hbB : B ⊆ Metric.ball (0 : Plane) 1)
    (hFA : F '' A = B) :
    ∀ z ∈ planIota ⁻¹' inside A ∪ planIota ⁻¹' A, planMap F.symm (planMap F z) = z := by
  intro z hz
  rw [plan_mem_region_iff] at hz
  rw [planMap, planIota_planMap hB hbB hFA hz, Homeomorph.symm_apply_apply,
    planDelta_planIota]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.plan_symm_image, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:639-640, lib 73afa41051ce.
theorem plan_symm_image (hFA : F '' A = B) : F.symm '' B = A := by
  rw [← hFA, Homeomorph.image_symm, preimage_image_eq _ F.injective]

end Extension
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
open Schoenflies
open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry
variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.exists_circlePlan, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:646-885, lib 73afa41051ce.
/-- An interior double circle gives a circle surgery plan. -/
theorem exists_circlePlan {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (hcircle : ∃ zw : collisionPairs id d, ∀ v ∈ connectedComponent zw, ‖(v.1.1 : ℂ)‖ < 1) :
    Nonempty (CirclePlan d) := by
  classical
  have : CompactSpace (collisionPairs id d) :=
    isCompact_iff_compactSpace.mp hd.2.2.isCompact_collisionPairs
  have : LocallyConnectedSpace (collisionPairs id d) := hn.locallyConnected_collisionPairs hq hd
  -- an innermost interior component
  obtain ⟨zw, hzw⟩ := hcircle
  have hex : ∃ i : ComponentIndex d, InteriorComponent d i :=
    ⟨ConnectedComponents.mk zw, fun v hv => hzw v (ConnectedComponents.coe_eq_coe'.mp hv)⟩
  obtain ⟨i, hi, hinner⟩ := hn.exists_innermost_collision hq hd hex
  obtain ⟨v0, rfl⟩ := ConnectedComponents.surjective_coe i
  rw [indexedCurve_mk] at hinner
  set K : Set (collisionPairs id d) := connectedComponent v0 with hK
  have hint0 : ∀ v ∈ K, ‖(v.1.1 : ℂ)‖ < 1 :=
    fun v hv => hi v (ConnectedComponents.coe_eq_coe'.mpr hv)
  have hint1 : ∀ v ∈ K, ‖(v.1.2 : ℂ)‖ < 1 := by
    intro v hv
    have h1 := hint0 v hv
    have hle : ‖(v.1.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.mp v.1.2.property
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact absurd ((collision_boundary_iff hd.2.1 v.2).mpr h) h1.ne
  -- the swapped component
  have hswapK : collisionSwap '' K = connectedComponent (collisionSwap v0) := by
    have := (collisionSwap (p := id) (d := d)).image_connectedComponentIn (mem_univ v0)
    rwa [connectedComponentIn_univ, image_univ_of_surjective collisionSwap.surjective,
      connectedComponentIn_univ] at this
  have hint0' : ∀ v ∈ connectedComponent (collisionSwap v0), ‖(v.1.1 : ℂ)‖ < 1 := by
    rw [← hswapK]
    rintro _ ⟨u, hu, rfl⟩
    exact hint1 u hu
  have hswap : ∀ v ∈ K, collisionSwap v ∉ K := by
    intro v hv h
    have hKv : K = connectedComponent v := connectedComponent_eq hv
    have hintv : ∀ u ∈ connectedComponent v, ‖(u.1.1 : ℂ)‖ < 1 :=
      fun u hu => hint0 u (hKv ▸ hu)
    exact hn.swap_not_mem_component hq hd v hintv (hKv ▸ h)
  -- the two curves in the plane
  set J : Set Plane := sourcePoint d '' K with hJ
  set J' : Set Plane := (fun v => sourcePoint d (collisionSwap v)) '' K with hJ'
  have hJ'c : J' = componentCurve d (collisionSwap v0) := by
    rw [componentCurve, ← hswapK, image_image]
  have hJJ : IsJordanCurve J := hn.componentCurve_isJordan hq hd v0 hint0
  have hJJ' : IsJordanCurve J' := hJ'c ▸ hn.componentCurve_isJordan hq hd _ hint0'
  have hJb : J ⊆ Metric.ball (0 : Plane) 1 := componentCurve_subset_ball v0 hint0
  have hJb' : J' ⊆ Metric.ball (0 : Plane) 1 := hJ'c ▸ componentCurve_subset_ball _ hint0'
  have hCeq : (fun v : collisionPairs id d => v.1.1) '' K = planIota ⁻¹' J := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, hvz⟩
      exact ⟨v, hv, planIota_injective hvz⟩
  have hC'eq : (fun v : collisionPairs id d => v.1.2) '' K = planIota ⁻¹' J' := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, hvz⟩
      exact ⟨v, hv, planIota_injective hvz⟩
  have hJJdis : Disjoint J J' := by
    rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, huv⟩
    have h := hd.sourcePoint_isEmbedding.injective huv
    exact hswap u hu (h ▸ hv)
  have hJ'out : J' ⊆ outside J := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 : sourcePoint d (collisionSwap u) ∉ J :=
      fun h => disjoint_left.mp hJJdis h ⟨u, hu, rfl⟩
    have h2 : sourcePoint d (collisionSwap u) ∉ inside J :=
      fun h => disjoint_left.mp hinner h (mem_range_self _)
    have : sourcePoint d (collisionSwap u) ∈ inside J ∪ outside J := by
      rw [inside_union_outside]
      exact h1
    exact this.resolve_left h2
  -- the partner homeomorphism, extended by Schoenflies
  have hS := hd.sourcePoint_isEmbedding
  have hT : IsEmbedding (fun v : collisionPairs id d => sourcePoint d (collisionSwap v)) :=
    hS.comp collisionSwap.isEmbedding
  let eS := hS.homeomorphImage K
  let eT := hT.homeomorphImage K
  obtain ⟨F, hFe⟩ :=
    _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.PlaneGeometry.jordan_schoenflies_of_homeomorph hJJ' hJJ
      (eT.symm.trans eS)
  have hF : ∀ v ∈ K, F (sourcePoint d (collisionSwap v)) = sourcePoint d v := by
    intro v hv
    rw [hFe ⟨sourcePoint d (collisionSwap v), v, hv, rfl⟩]
    have h2 : eT.symm ⟨sourcePoint d (collisionSwap v), v, hv, rfl⟩ = ⟨v, hv⟩ := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    rw [Homeomorph.trans_apply, h2]
    rfl
  have hFJ : F '' J' = J := by
    rw [hJ', image_image]
    exact image_congr hF
  have hFJ' : F.symm '' J = J' := plan_symm_image hFJ
  -- the extension maps
  have hfPC := plan_mapsTo_region hJJ hJb hFJ
  have hfP := plan_mapsTo_inside hJJ hJb hFJ
  have hfC := plan_mapsTo_curve hJJ hJb hFJ
  have hgPC := plan_mapsTo_region hJJ' hJb' hFJ'
  have hgP := plan_mapsTo_inside hJJ' hJb' hFJ'
  have hgC := plan_mapsTo_curve hJJ' hJb' hFJ'
  have hgf := plan_planMap_symm hJJ hJb hFJ
  have hfg : ∀ z ∈ planIota ⁻¹' inside J ∪ planIota ⁻¹' J,
      planMap F (planMap F.symm z) = z := by
    have := plan_planMap_symm hJJ' hJb' hFJ'
    simpa only [Homeomorph.symm_symm] using this
  have hfd : ∀ z ∈ planIota ⁻¹' J', d (planMap F z) = d z := by
    intro z hz
    rw [← hC'eq] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    have h1 : planMap F v.1.2 = v.1.1 := by
      change planDelta (F (sourcePoint d (collisionSwap v))) = v.1.1
      rw [hF v hv]
      exact planDelta_planIota v.1.1
    rw [h1]
    exact v.2.2
  have hgd : ∀ z ∈ planIota ⁻¹' J, d (planMap F.symm z) = d z := by
    intro z hz
    rw [← hCeq] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    have h1 : planMap F.symm v.1.1 = v.1.2 := by
      change planDelta (F.symm (sourcePoint d v)) = v.1.2
      rw [← hF v hv, Homeomorph.symm_apply_apply]
      exact planDelta_planIota v.1.2
    rw [h1]
    exact v.2.2.symm
  -- nested or disjoint
  have hdich := plan_dichotomy hJJ hJJ' hJJdis hJ'out
  have case_disjoint : ¬ (planIota ⁻¹' J ∪ planIota ⁻¹' inside J ⊆ planIota ⁻¹' inside J') →
      Disjoint (planIota ⁻¹' J ∪ planIota ⁻¹' inside J)
        (planIota ⁻¹' J' ∪ planIota ⁻¹' inside J') := by
    intro hn'
    rcases hdich with h | h
    · exfalso
      apply hn'
      intro z hz
      exact h hz
    · exact h.preimage planIota
  have hC'PC : Disjoint (planIota ⁻¹' J') (planIota ⁻¹' inside J ∪ planIota ⁻¹' J) := by
    rw [disjoint_left]
    intro z hz hz2
    have ho := hJ'out hz
    rcases hz2 with h | h
    · exact disjoint_left.mp disjoint_inside_outside h ho
    · exact ho.1 h
  exact ⟨{
    K := K
    C := planIota ⁻¹' J
    C' := planIota ⁻¹' J'
    P := planIota ⁻¹' inside J
    Q := planIota ⁻¹' outside J
    P' := planIota ⁻¹' inside J'
    Q' := planIota ⁻¹' outside J'
    τ := planTau (planIota ⁻¹' J) (planIota ⁻¹' J') (planIota ⁻¹' inside J)
      (planIota ⁻¹' inside J') (planMap F) (planMap F.symm)
    nested := planIota ⁻¹' J ∪ planIota ⁻¹' inside J ⊆ planIota ⁻¹' inside J'
    isClopen_K := isClopen_connectedComponent
    K_nonempty := ⟨v0, mem_connectedComponent⟩
    K_fst_int := hint0
    K_snd_int := hint1
    C_eq := hCeq.symm
    C'_eq := hC'eq.symm
    swap_not_mem := hswap
    isCompact_C := (hJJ.isClosed.preimage continuous_planIota).isCompact
    isCompact_C' := (hJJ'.isClosed.preimage continuous_planIota).isCompact
    disjoint_C_C' := hJJdis.preimage planIota
    mem_K_of_fst := by
      intro z w hzw hdzw hz
      rw [← hCeq] at hz
      obtain ⟨v, hv, hvz⟩ := hz
      refine ⟨v, hv, ?_⟩
      have : v = ⟨(z, w), hzw, hdzw⟩ := hd.collision_fst_isEmbedding.injective hvz
      rw [this]
    mem_K_of_snd := by
      intro z w hzw hdzw hw
      rw [← hC'eq] at hw
      obtain ⟨v, hv, hvw⟩ := hw
      refine ⟨v, hv, ?_⟩
      have h1 : collisionSwap v = collisionSwap (⟨(z, w), hzw, hdzw⟩ : collisionPairs id d) :=
        hd.collision_fst_isEmbedding.injective hvw
      rw [collisionSwap.injective h1]
    isOpen_P := plan_isOpen_inside hJJ
    isOpen_Q := plan_isOpen_outside hJJ
    disjoint_P_Q := plan_disjoint_inside_outside
    disjoint_P_C := plan_disjoint_inside_curve
    disjoint_Q_C := plan_disjoint_outside_curve
    cover := plan_cover
    C_subset_closure_P := plan_curve_subset_closure_inside hJJ hJb
    C_subset_closure_Q := plan_curve_subset_closure_outside hJJ hJb
    closure_P := plan_closure_inside hJJ hJb
    PC_int := plan_region_int hJJ hJb
    isOpen_P' := plan_isOpen_inside hJJ'
    isOpen_Q' := plan_isOpen_outside hJJ'
    disjoint_P'_Q' := plan_disjoint_inside_outside
    disjoint_P'_C' := plan_disjoint_inside_curve
    disjoint_Q'_C' := plan_disjoint_outside_curve
    cover' := plan_cover
    C'_subset_closure_P' := plan_curve_subset_closure_inside hJJ' hJb'
    C'_subset_closure_Q' := plan_curve_subset_closure_outside hJJ' hJb'
    closure_P' := plan_closure_inside hJJ' hJb'
    P'C'_int := plan_region_int hJJ' hJb'
    innermost := by
      intro z hz w hzw hdzw
      exact disjoint_left.mp hinner hz ⟨⟨(z, w), hzw, hdzw⟩, rfl⟩
    case_nested := id
    case_disjoint := case_disjoint
    continuous_d_τ := plan_continuous_d_tau d (plan_isOpen_inside hJJ)
      (plan_isOpen_inside hJJ') (plan_closure_inside hJJ hJb) (plan_closure_inside hJJ' hJb')
      hC'PC (continuous_planMap F) (continuous_planMap F.symm) hfd hgd
    τ_injective := plan_tau_injective id case_disjoint hfPC hgPC hgf hfg
    τ_eq_self := plan_tau_eq_self plan_disjoint_inside_outside plan_disjoint_outside_curve
      plan_disjoint_inside_outside plan_disjoint_outside_curve
    τ_P'C' := plan_tau_P'C' hfPC
    τ_P' := plan_tau_P' hfP
    τ_C' := plan_tau_C' hfC hfd
    continuousOn_τ_P'C' := plan_continuousOn_tau_P'C' (continuous_planMap F)
    τ_homeo_P' := plan_tau_homeo_P' (continuous_planMap F) (continuous_planMap F.symm)
      hfP hgP hgf hfg
    image_τ_P'C' := plan_image_tau_P'C' hfPC hgPC hfg
    image_τ_C' := plan_image_tau_C' hfC hgC hfg
    τ_nested_Q' := fun h => plan_tau_nested_Q' h plan_disjoint_inside_outside
      plan_disjoint_outside_curve
    range_τ_nested := fun h => plan_range_tau_nested h plan_disjoint_inside_outside
      plan_disjoint_outside_curve plan_cover hfPC hgPC hfg
    τ_PC := fun h => plan_tau_PC (case_disjoint h) hgPC
    τ_P := fun h => plan_tau_P (case_disjoint h) hgP
    τ_C := fun h => plan_tau_C (case_disjoint h) hgC hgd
    continuousOn_τ_PC := fun h =>
      plan_continuousOn_tau_PC (case_disjoint h) (continuous_planMap F.symm)
    τ_homeo_P := fun h => plan_tau_homeo_P (case_disjoint h) (continuous_planMap F)
      (continuous_planMap F.symm) hfP hgP hgf hfg
    image_τ_PC := fun h => plan_image_tau_PC (case_disjoint h) hfPC hgPC hgf
    image_τ_C := fun h => plan_image_tau_C (case_disjoint h) hfC hgC hgf
    surjective_τ_disjoint := fun h => plan_surjective_tau (case_disjoint h) hfPC hgPC hgf hfg }⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.CirclePlan.exists_thin, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Planar.lean:887-955, lib 73afa41051ce.
/-- Thin neighbourhoods of the two curves: `d` is injective on each, and they meet only along
the pairs of the double circle. -/
theorem CirclePlan.exists_thin {q : Y → E} {ρ : E → ℝ} {d : C(Disk, Y)}
    (hq : IsLocalHomeomorph q) (hd : GoodImmersion q ρ d) (hn : NormalCrossings q ρ d)
    (S : CirclePlan d) {N N' : Set Disk} (hN : IsOpen N) (hN' : IsOpen N')
    (hCN : S.C ⊆ N) (hC'N' : S.C' ⊆ N') :
    ∃ A A' : Set Disk, IsOpen A ∧ IsOpen A' ∧ S.C ⊆ A ∧ S.C' ⊆ A' ∧ A ⊆ N ∧ A' ⊆ N' ∧
      Disjoint A A' ∧ InjOn d A ∧ InjOn d A' ∧
      (∀ z ∈ A, ∀ w ∈ A', d z = d w → z ∈ S.C ∧ w ∈ S.C') := by
  -- only the compactness of the double-point locus and the fields of `S` are used
  have hTc : IsClosed (collisionPairs id d) := hd.2.2.isClosed_collisionPairs
  have hKfst : ∀ v : collisionPairs id d, v.1.1 ∈ S.C → v ∈ S.K := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := S.mem_K_of_fst v.1.1 v.1.2 v.2.1 v.2.2 hv
    have : u = v := Subtype.ext huv
    exact this ▸ hu
  have hKsnd : ∀ v : collisionPairs id d, v.1.2 ∈ S.C' → v ∈ S.K := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := S.mem_K_of_snd v.1.1 v.1.2 v.2.1 v.2.2 hv
    have : u = v := Subtype.ext huv
    exact this ▸ hu
  have hKC : ∀ v ∈ S.K, v.1.1 ∈ S.C := fun v hv => S.C_eq ▸ ⟨v, hv, rfl⟩
  have hKC' : ∀ v ∈ S.K, v.1.2 ∈ S.C' := fun v hv => S.C'_eq ▸ ⟨v, hv, rfl⟩
  -- no double point with both parameters on `C`, or both on `C'`
  have h1 : S.C ×ˢ S.C ⊆ (collisionPairs id d)ᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ hzw
    have hv := hKfst ⟨(z, w), hzw⟩ hz
    exact disjoint_left.mp S.disjoint_C_C' hw (hKC' _ hv)
  obtain ⟨u1, v1, hu1, hv1, hCu1, hCv1, huv1⟩ :=
    generalized_tube_lemma S.isCompact_C S.isCompact_C hTc.isOpen_compl h1
  have h2 : S.C' ×ˢ S.C' ⊆ (collisionPairs id d)ᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ hzw
    have hv := hKsnd ⟨(z, w), hzw⟩ hw
    exact disjoint_left.mp S.disjoint_C_C' (hKC _ hv) hz
  obtain ⟨u2, v2, hu2, hv2, hCu2, hCv2, huv2⟩ :=
    generalized_tube_lemma S.isCompact_C' S.isCompact_C' hTc.isOpen_compl h2
  -- the double points outside `K` stay away from `C × C'`
  have hL : IsClosed (Subtype.val '' (S.Kᶜ) : Set (Disk × Disk)) :=
    hTc.isClosedEmbedding_subtypeVal.isClosedMap _ S.isClopen_K.isOpen.isClosed_compl
  have h3 : S.C ×ˢ S.C' ⊆ (Subtype.val '' (S.Kᶜ))ᶜ := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩ ⟨v, hvK, hv⟩
    apply hvK
    apply hKfst
    rw [hv]
    exact hz
  obtain ⟨u3, v3, hu3, hv3, hCu3, hCv3, huv3⟩ :=
    generalized_tube_lemma S.isCompact_C S.isCompact_C' hL.isOpen_compl h3
  obtain ⟨U, V, hU, hV, hCU, hC'V, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact S.isCompact_C S.isCompact_C' S.disjoint_C_C'
  have hAA' : Disjoint (N ∩ u1 ∩ v1 ∩ u3 ∩ U) (N' ∩ u2 ∩ v2 ∩ v3 ∩ V) :=
    hUV.mono inter_subset_right inter_subset_right
  refine ⟨N ∩ u1 ∩ v1 ∩ u3 ∩ U, N' ∩ u2 ∩ v2 ∩ v3 ∩ V,
    (((hN.inter hu1).inter hv1).inter hu3).inter hU,
    (((hN'.inter hu2).inter hv2).inter hv3).inter hV,
    subset_inter (subset_inter (subset_inter (subset_inter hCN hCu1) hCv1) hCu3) hCU,
    subset_inter (subset_inter (subset_inter (subset_inter hC'N' hCu2) hCv2) hCv3) hC'V,
    fun z hz => hz.1.1.1.1, fun z hz => hz.1.1.1.1, hAA', ?_, ?_, ?_⟩
  · intro z hz w hw hdzw
    by_contra hne
    exact huv1 (mk_mem_prod hz.1.1.1.2 hw.1.1.2) (⟨hne, hdzw⟩ : (z, w) ∈ collisionPairs id d)
  · intro z hz w hw hdzw
    by_contra hne
    exact huv2 (mk_mem_prod hz.1.1.1.2 hw.1.1.2) (⟨hne, hdzw⟩ : (z, w) ∈ collisionPairs id d)
  · intro z hz w hw hdzw
    have hne : z ≠ w := fun h => disjoint_left.mp hAA' hz (h ▸ hw)
    have hvK : (⟨(z, w), hne, hdzw⟩ : collisionPairs id d) ∈ S.K := by
      by_contra hvK
      exact huv3 ⟨hz.1.2, hw.1.2⟩ ⟨⟨(z, w), hne, hdzw⟩, hvK, rfl⟩
    exact ⟨hKC _ hvK, hKC' _ hvK⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
