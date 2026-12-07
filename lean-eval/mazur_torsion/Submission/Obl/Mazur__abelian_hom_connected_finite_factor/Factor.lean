import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Connected
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Finite
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Group
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Positive
import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Reduced
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open AlgebraicGeometry CategoryTheory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese
set_option backward.isDefEq.respectTransparency false
/-- The Stein factor of a proper homomorphism inherits the group operations.
Finiteness makes it an abelian variety, and the section condition on the first
map gives geometrically connected fibers. -/
theorem factor_of_finite_integral_closure
    (H : ∀ (A C : Type) [CommRing A] [CommRing C] [Algebra ℚ A] [Algebra A C]
      [Algebra.FiniteType ℚ A] [Algebra.FiniteType A C] [IsDomain C],
      Module.Finite A (integralClosure A C))
    (V B : AbelianScheme (Spec (.of ℚ))) (h : V.group ⟶ B.group)
    (hh : h.hom.hom ≠ toUnit _ ≫ η[B.group.X]) :
    ∃ (D : AbelianScheme (Spec (.of ℚ))) (q : V.group ⟶ D.group) (m : D.group ⟶ B.group)
      (d : ℕ), q ≫ m = h ∧ GeometricallyConnected q.hom.hom.left ∧
      IsFinite m.hom.hom.left ∧ SmoothOfRelativeDimension (d + 1) D.group.X.hom := by
  let f := h.hom.hom.left
  have := V.proper
  have := V.smooth
  have := V.connected
  have := B.proper
  have := V.commutative
  have : IsProper (f ≫ B.group.X.hom) := h.hom.hom.w ▸ V.proper
  have : IsProper f := IsProper.of_comp f B.group.X.hom
  have := Submission.Lib.AbelianHomExtension.integral_smooth_connected_group ℚ V.group.X
  have hfin := finite_fromNormalization_of_affine_domain H f B.group.X.hom
  let N := Over.mk (f.fromNormalization ≫ B.group.X.hom)
  let q : V.group.X ⟶ N := Over.homMk f.toNormalization (by simp [N, f])
  let m : N ⟶ B.group.X := Over.homMk f.fromNormalization rfl
  have fac : q ≫ m = h.hom.hom := Over.OverMorphism.ext f.toNormalization_fromNormalization
  have : IsMonHom (q ≫ m) := fac ▸ inferInstanceAs (IsMonHom h.hom.hom)
  have : IsIntegralHom m.left := inferInstanceAs (IsIntegralHom f.fromNormalization)
  have hq : SteinMap q.left := steinMap_toNormalization f
  obtain ⟨grp, hcomm, hqhom, hmhom⟩ := exists_grpObj_of_steinMap q m hq
  have : IsFinite m.left := hfin
  have : IsProper N.hom := inferInstanceAs (IsProper (m.left ≫ B.group.X.hom))
  have := hq.proper
  have := hq.surj
  have : GeometricallyConnected (q.left ≫ N.hom) := q.w ▸ V.connected
  have : GeometricallyReduced (q.left ≫ N.hom) := q.w ▸ geometricallyReduced_of_smooth V.group.X.hom
  have := geometricallyReduced_of_comp q.left N.hom hq.sections
  let _ : GrpObj (Over.mk N.hom) := grp
  let D : AbelianScheme (Spec (.of ℚ)) := {
    group := ⟨N⟩
    proper := inferInstanceAs (IsProper N.hom)
    smooth := smooth_of_grpObj N.hom
    connected := geometricallyConnected_of_comp q.left N.hom
    commutative := hcomm }
  let q' : V.group ⟶ D.group := Grp.homMk q
  let m' : D.group ⟶ B.group := Grp.homMk m
  have : IsReduced N.left := inferInstanceAs (IsReduced f.normalization)
  have hc := geometricallyConnected_of_group_sections q hq.sections
  obtain ⟨d, hd⟩ := positive_dimension_of_nonzero_composite V D B q' m' (fac ▸ hh)
  exact ⟨D, q', m', d, Grp.hom_ext _ _ fac, hc, hfin, hd⟩
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
