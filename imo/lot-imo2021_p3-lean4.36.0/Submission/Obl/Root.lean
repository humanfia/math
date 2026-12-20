import ChallengeDeps
import Submission.Helpers
import Submission.Obl.tangent_point_exists_exterior
import Submission.Obl.ef_through_exterior_tangent
import Submission.Obl.centers_through_exterior_tangent

open Imo2021P3
open scoped EuclideanGeometry
open Affine Module
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P] [Fact (finrank ℝ V = 2)]

namespace Submission

/-- The glue.  The three children are applied to one point `p` of the line `BC`, outside
the segment `BC`, with `dist p B * dist p C = (dist p D)^2`:

* `tangent_point_exists_exterior` produces such a `p` (it is the point where the tangent
  at `D` to the circle `(BCD)` meets the line `BC`);
* `ef_through_exterior_tangent` gives `E ≠ F` and puts `p` on the line `EF`;
* `centers_through_exterior_tangent` gives `O₁ ≠ O₂` and puts `p` on the line `O₁O₂`.

Then `p` lies on all three of the lines `BC`, `EF`, `O₁O₂`. -/
theorem imo2021_p3 {A B C D E F X O₁ O₂ : P}
    (affineIndependent_ABC : AffineIndependent ℝ ![A, B, C])
    (acuteAngled_ABC : (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).AcuteAngled)
    (AC_lt_AB : dist A C < dist A B)
    (D_mem_interior_ABC : D ∈ (⟨_, affineIndependent_ABC⟩ : Triangle ℝ P).interior)
    (angle_DAB_eq_angle_CAD : ∠ D A B = ∠ C A D) (wbtw_A_E_C : Wbtw ℝ A E C)
    (angle_ADE_eq_angle_BCD : ∠ A D E = ∠ B C D) (wbtw_A_F_B : Wbtw ℝ A F B)
    (angle_FDA_eq_angle_DBC : ∠ F D A = ∠ D B C) (X_mem_AC : X ∈ line[ℝ, A, C])
    (CX_eq_BX : dist C X = dist B X)
    (affineIndependent_ADC : AffineIndependent ℝ ![A, D, C])
    (O₁_eq_circumcenter_ADC :
      O₁ = (⟨_, affineIndependent_ADC⟩ : Triangle ℝ P).circumcenter)
    (affineIndependent_EXD : AffineIndependent ℝ ![E, X, D])
    (O₂_eq_circumcenter_EXD :
      O₂ = (⟨_, affineIndependent_EXD⟩ : Triangle ℝ P).circumcenter) :
    E ≠ F ∧ O₁ ≠ O₂ ∧
    (line[ℝ, B, C] ∩ line[ℝ, E, F] ∩ line[ℝ, O₁, O₂] : Set P).Nonempty := by
  obtain ⟨p, hpBC, hpout, hppow⟩ :=
    tangent_point_exists_exterior (V := V) (P := P) A B C D E F X O₁ O₂
      affineIndependent_ABC acuteAngled_ABC AC_lt_AB D_mem_interior_ABC
      angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
      angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
  obtain ⟨hE_ne_F, hEF⟩ :=
    ef_through_exterior_tangent (V := V) (P := P) A B C D E F X O₁ O₂
      affineIndependent_ABC acuteAngled_ABC AC_lt_AB D_mem_interior_ABC
      angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
      angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
  obtain ⟨hO₁_ne_O₂, hO⟩ :=
    centers_through_exterior_tangent (V := V) (P := P) A B C D E F X O₁ O₂
      affineIndependent_ABC acuteAngled_ABC AC_lt_AB D_mem_interior_ABC
      angle_DAB_eq_angle_CAD wbtw_A_E_C angle_ADE_eq_angle_BCD wbtw_A_F_B
      angle_FDA_eq_angle_DBC X_mem_AC CX_eq_BX affineIndependent_ADC
      O₁_eq_circumcenter_ADC affineIndependent_EXD O₂_eq_circumcenter_EXD
  exact ⟨hE_ne_F, hO₁_ne_O₂,
    ⟨p, ⟨⟨hpBC, hEF p hpBC hpout hppow⟩, hO p hpBC hpout hppow⟩⟩⟩

end Submission
