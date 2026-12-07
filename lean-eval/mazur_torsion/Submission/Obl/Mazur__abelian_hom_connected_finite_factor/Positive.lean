import Submission.Obl.Mazur__abelian_hom_connected_finite_factor.Dimension
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.Morphisms.Etale
namespace Submission.Obl.Mazur__abelian_hom_connected_finite_factor
open AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory
open Submission.Lib.PointedAlbanese
private theorem isIso_identity_of_dimension_zero
    (D : AbelianScheme (Spec (.of ℚ))) (hd : SmoothOfRelativeDimension 0 D.group.X.hom) :
    IsIso η[D.group.X] := by
  let e := η[D.group.X].left
  have w : e ≫ D.group.X.hom = 𝟙 _ := η[D.group.X].w
  have := D.connected
  have := GeometricallyConnected.connectedSpace_of_subsingleton D.group.X.hom
  have : Etale D.group.X.hom := (Etale.iff_smoothOfRelativeDimension_zero _).mpr hd
  have : Etale (e ≫ D.group.X.hom) := w ▸ inferInstanceAs (Etale (𝟙 _))
  have := Etale.of_comp e D.group.X.hom
  have : IsClosedImmersion e := inferInstanceAs (IsClosedImmersion η[D.group.X].left)
  have := IsOpenImmersion.of_flat_of_mono e
  have hcl : IsClopen (Set.range e) := ⟨e.isClosedMap.isClosed_range, e.isOpenEmbedding.isOpen_range⟩
  have hne : (Set.range e).Nonempty := ⟨_, IsLocalRing.closedPoint ℚ, rfl⟩
  have : Surjective e := ⟨Set.range_eq_univ.mp (hcl.eq_univ hne)⟩
  have : IsIso e := (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, inferInstance⟩
  have : IsIso ((Over.forget _).map η[D.group.X]) := ‹IsIso e›
  exact isIso_of_reflects_iso η[D.group.X] (Over.forget _)
theorem positive_dimension_of_nonzero_composite
    (V D B : AbelianScheme (Spec (.of ℚ))) (q : V.group ⟶ D.group) (m : D.group ⟶ B.group)
    (hnz : q.hom.hom ≫ m.hom.hom ≠ toUnit _ ≫ η[B.group.X]) :
    ∃ d, SmoothOfRelativeDimension (d + 1) D.group.X.hom := by
  have := D.smooth
  have := D.connected
  have := GeometricallyConnected.connectedSpace_of_subsingleton D.group.X.hom
  obtain ⟨n, hn⟩ := exists_smooth_relative_dimension D.group.X.hom
  cases n with
  | succ d => exact ⟨d, hn⟩
  | zero =>
    have := isIso_identity_of_dimension_zero D hn
    have hq : q.hom.hom = toUnit _ ≫ η[D.group.X] := by
      calc
        q.hom.hom = (q.hom.hom ≫ inv η[D.group.X]) ≫ η[D.group.X] := by simp
        _ = _ := by congr 1; exact Subsingleton.elim _ _
    exact (hnz (by rw [hq, Category.assoc, IsMonHom.one_hom])).elim
end Submission.Obl.Mazur__abelian_hom_connected_finite_factor
