import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.MarkedUnknot
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.PoleSupport

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
noncomputable section

private def reverseHeight : (LinkPlane × ℝ) ≃ₗ[ℝ] (LinkPlane × ℝ) :=
  (LinearEquiv.refl ℝ LinkPlane).prodCongr (LinearEquiv.neg ℝ)

def mirror : R3 ≃ₗ[ℝ] R3 := (Pyramid.pack.symm.trans reverseHeight).trans Pyramid.pack

theorem mirror_horizontal (x : LinkPlane) : mirror (DiskSweep.planeAtZero x) = DiskSweep.planeAtZero x := by
  change Pyramid.pack (reverseHeight (Pyramid.pack.symm (Pyramid.pack (x,0)))) = _
  rw [Pyramid.pack.symm_apply_apply]
  change Pyramid.pack (x,-(0:ℝ)) = Pyramid.pack (x,0)
  rw [neg_zero]

theorem mirror_det : mirror.toLinearMap.det = -1 := by
  have h : (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toLinearMap = (-1:ℝ) • LinearMap.id := by
    ext
    simp
  calc
    _ = reverseHeight.toLinearMap.det := LinearMap.det_conj _ Pyramid.pack
    _ = (LinearMap.id (R := ℝ) (M := LinkPlane)).det * (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toLinearMap.det :=
      LinearMap.det_prodMap (LinearMap.id (R := ℝ) (M := LinkPlane)) (LinearEquiv.neg ℝ : ℝ ≃ₗ[ℝ] ℝ).toLinearMap 
    _ = -1 := by rw [h,LinearMap.det_smul,LinearMap.det_id,LinearMap.det_id]; simp

theorem mirror_invol (x : R3) : mirror (mirror x) = x := by
  obtain ⟨⟨y,t⟩,rfl⟩ := Pyramid.pack.surjective x
  change Pyramid.pack (reverseHeight (Pyramid.pack.symm (Pyramid.pack
    (reverseHeight (Pyramid.pack.symm (Pyramid.pack (y,t))))))) = _
  rw [Pyramid.pack.symm_apply_apply,Pyramid.pack.symm_apply_apply]
  change Pyramid.pack (y,-(-t)) = _
  rw [neg_neg]

theorem axial_horizontal (t : ℝ) : axialPoint t ∈ range DiskSweep.planeAtZero :=
  ⟨!₂[0,t],rfl⟩

/-- Select an ambient reflection when needed to make the remaining affine
factor positive. The chosen involution fixes the whole source plane. -/
theorem positive_by_mirror (A : R3 ≃ᵃ[ℝ] R3) :
    ∃ R : R3 ≃ᵃ[ℝ] R3, EqOn R id (range DiskSweep.planeAtZero) ∧
      (∀ x, R (R x) = x) ∧ 0 < (A.trans R).linear.toLinearMap.det := by
  by_cases pos : 0 < A.linear.toLinearMap.det
  · exact ⟨AffineEquiv.refl ℝ R3,fun _ _ => rfl,fun _ => rfl,by
      change 0 < (LinearMap.id.comp A.linear.toLinearMap).det
      simpa using pos⟩
  · have neg := lt_of_le_of_ne (le_of_not_gt pos) A.linear.isUnit_det'.ne_zero
    refine ⟨mirror.toAffineEquiv,?_,mirror_invol,?_⟩
    · rintro _ ⟨u,rfl⟩
      exact mirror_horizontal u
    · change 0 < (mirror.toLinearMap.comp A.linear.toLinearMap).det
      rw [LinearMap.det_comp,mirror_det,neg_one_mul]
      exact neg_pos.mpr neg

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.AxialGerm
