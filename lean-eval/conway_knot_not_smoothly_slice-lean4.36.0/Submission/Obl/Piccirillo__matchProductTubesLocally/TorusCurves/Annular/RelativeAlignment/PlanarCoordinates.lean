-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/Annular/RelativeAlignment/PlanarCoordinates.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.JordanClosed
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment.PlanarAnnulus

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

section
namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment
open Set
open _root_.Schoenflies hiding Plane IsArc IsArcBetween IsLoop IsJordanCurve Piece
open _root_.Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Planar.Schoenflies

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.circleVector, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:11-12, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
def circleVector : C(Circle, Plane) :=
  ⟨fun z => Complex.orthonormalBasisOneI.repr (z : ℂ), by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.norm_circleVector, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:14-16, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
@[simp] theorem norm_circleVector (z : Circle) : ‖circleVector z‖ = 1 := by
  change ‖Complex.orthonormalBasisOneI.repr (z : ℂ)‖ = 1
  rw [LinearIsometryEquiv.norm_map, Circle.norm_coe]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.circleVector_injective, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:18-20, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
theorem circleVector_injective : Function.Injective circleVector := by
  intro z w h
  exact Subtype.ext (Complex.orthonormalBasisOneI.repr.injective h)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.roundAnnulusMap, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:22-23, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
def roundAnnulusMap : C(Circle × unitInterval, Plane) :=
  ⟨fun p => (1 + (p.2 : ℝ)) • circleVector p.1, by fun_prop⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.norm_roundAnnulusMap, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:25-29, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
@[simp] theorem norm_roundAnnulusMap (p : Circle × unitInterval) :
    ‖roundAnnulusMap p‖ = 1 + (p.2 : ℝ) := by
  change ‖(1 + (p.2 : ℝ)) • circleVector p.1‖ = _
  rw [norm_smul, norm_circleVector, mul_one,
    Real.norm_of_nonneg (by linarith [p.2.property.1])]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.roundAnnulusMap_injective, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:31-42, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
theorem roundAnnulusMap_injective : Function.Injective roundAnnulusMap := by
  intro p q h
  have hn := congrArg norm h
  rw [norm_roundAnnulusMap, norm_roundAnnulusMap] at hn
  have ht : p.2 = q.2 := Subtype.ext (by linarith)
  apply Prod.ext _ ht
  apply circleVector_injective
  have hr : (1 + (p.2 : ℝ)) ≠ 0 := by linarith [p.2.property.1]
  change (1 + (p.2 : ℝ)) • circleVector p.1 =
    (1 + (q.2 : ℝ)) • circleVector q.1 at h
  rw [← ht] at h
  exact (smul_right_injective _ hr) h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.range_roundAnnulusMap, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:44-61, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
theorem range_roundAnnulusMap : range roundAnnulusMap = RoundAnnulus := by
  apply Subset.antisymm
  · rintro _ ⟨⟨z, t⟩, rfl⟩
    change 1 ≤ ‖roundAnnulusMap (z, t)‖ ∧ ‖roundAnnulusMap (z, t)‖ ≤ 2
    rw [norm_roundAnnulusMap]
    constructor <;> linarith [t.property.1, t.property.2]
  · intro x hx
    have hn : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx.1
    let z : Circle := ⟨‖x‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm x, by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_smul, LinearIsometryEquiv.norm_map,
        Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']⟩
    let t : unitInterval := ⟨‖x‖ - 1, by constructor <;> linarith [hx.1, hx.2]⟩
    refine ⟨(z, t), ?_⟩
    change (1 + (‖x‖ - 1)) •
      Complex.orthonormalBasisOneI.repr (‖x‖⁻¹ • Complex.orthonormalBasisOneI.repr.symm x) = x
    rw [LinearIsometryEquiv.map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul,
      show 1 + (‖x‖ - 1) = ‖x‖ by ring, mul_inv_cancel₀ hn.ne', one_smul]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_grid_relative_disjoint_alignment.range_roundAnnulusMap_level, obligation o211, Submission/Obl/hs_grid_relative_disjoint_alignment/PlanarCoordinates.lean:70-87, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_grid_relative_disjoint_alignment | open Set Schoenflies
theorem range_roundAnnulusMap_level (t : unitInterval) :
    range (fun z => roundAnnulusMap (z, t)) = Metric.sphere 0 (1 + (t : ℝ)) := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (norm_roundAnnulusMap (z, t))
  · intro hx
    have hn : ‖x‖ = 1 + (t : ℝ) := mem_sphere_zero_iff_norm.mp hx
    have hm : x ∈ RoundAnnulus := by
      change 1 ≤ ‖x‖ ∧ ‖x‖ ≤ 2
      rw [hn]
      constructor <;> linarith [t.property.1, t.property.2]
    obtain ⟨p, hp⟩ := range_roundAnnulusMap.symm ▸ hm
    have he : p.2 = t := by
      have := norm_roundAnnulusMap p
      rw [hp, hn] at this
      exact Subtype.ext (by linarith)
    exact ⟨p.1, by simpa only [← he] using hp⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.Annular.RelativeAlignment
end

