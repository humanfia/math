import Submission.Obl.Piccirillo__correctCollarFramingOnReturn.Faces
import Submission.Obl.Piccirillo__zeroLinkOfBalancedCone.Local
import Submission.Lib.ConeLinking.Contacts

namespace Submission.Obl.Piccirillo__correctCollarFramingOnReturn

open Set Submission.Lib.KirbyBands Submission.Lib.KirbySplice Submission.Lib.SpliceCollar
open AffineMap Submission.Lib.KirbyPictures
open Submission.Obl.Piccirillo__zeroLinkOfBalancedCone

noncomputable section

abbrev R₀ : Plane := (1,0)
abbrev R₁ : Plane := (0,1)
abbrev R₂ : Plane := (-1,-1)

/-- Affine coordinates along the return edge and two transverse directions. -/
structure Frame (a b : Point) where
  W : Point
  V : Point
  regular : 0 < area (b-a) W V

namespace Frame
variable {a b : Point} (F : Frame a b)

def radial : Plane →ₗ[ℚ] Point :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight F.W + (LinearMap.snd ℚ ℚ ℚ).smulRight F.V

theorem radial_eq (u : Plane) : F.radial u = u.1 • F.W + u.2 • F.V := rfl

def pt (t : ℚ) (u : Plane) := lineMap a b t + F.radial u

theorem pt_zero (t : ℚ) : F.pt t 0 = lineMap a b t := by simp [pt]
theorem pt_first (t : ℚ) : F.pt t R₀ = lineMap a b t + F.W := by simp [pt,radial_eq]
theorem pt_ray (t h : ℚ) : F.pt t (h • R₀) = lineMap a b t + h • F.W := by
  simp [pt,radial_eq]

theorem pt_inj {t s : ℚ} {u v : Plane} (h : F.pt t u = F.pt s v) : t=s ∧ u=v := by
  have det : triple (b-a) F.W F.V = area (b-a) F.W F.V := by simp [area_eq,triple]; ring
  have eqn : t • (b-a) + u.1 • F.W + u.2 • F.V =
      s • (b-a) + v.1 • F.W + v.2 • F.V := by
    simp only [pt,radial_eq,lineMap_apply_module] at h
    linear_combination (norm := module) h
  obtain ⟨h₁,h₂,h₃⟩ := Submission.Lib.ConeLinking.TrianglePair.coordinates_eq
    (det ▸ F.regular.ne') eqn
  exact ⟨h₁,Prod.ext h₂ h₃⟩

/-- Longitudinal affine coordinate in the global ambient space. -/
def station : Point →ᵃ[ℚ] ℚ :=
  (area (b-a) F.W F.V)⁻¹ • sideForm a F.W F.V

theorem station_pt (t : ℚ) (u : Plane) : F.station (F.pt t u) = t := by
  have eqn : F.pt t u - a = t • (b-a) + u.1 • F.W + u.2 • F.V := by
    simp only [pt,radial_eq,lineMap_apply_module]; module
  have cyc : area F.W F.V (b-a) = area (b-a) F.W F.V := by simp [area_eq,triple]; ring
  change _ * sideForm a F.W F.V _ = _
  rw [sideForm_apply,eqn]
  simp only [map_add,map_smul,smul_eq_mul,area_dir,area_self,mul_zero,add_zero,cyc]
  field_simp [F.regular.ne']

theorem station_base (t : ℚ) : F.station (lineMap a b t) = t := by
  rw [← F.pt_zero, F.station_pt]

theorem pt_mix (l r s : ℚ) (u v : Plane) :
    lineMap (F.pt l u) (F.pt r v) s = F.pt (lineMap l r s) (lineMap u v s) := by
  simp only [pt,lineMap_apply_module,map_add,map_smul,smul_eq_mul]
  module

end Frame

end
end Submission.Obl.Piccirillo__correctCollarFramingOnReturn
