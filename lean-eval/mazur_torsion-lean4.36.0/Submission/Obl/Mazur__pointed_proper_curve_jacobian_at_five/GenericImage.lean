import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.TupleSchemes
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.SubgroupImage
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.CurveDivisorBound
namespace Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors Submission.Lib.AbelSum
open Submission.Lib.DominantDivisorFamily Submission.Lib.GeometricDivisorDescent
universe u
theorem sumMap_comp {S : Scheme.{u}} {X : Over S} (A B : AbelianScheme S) (a : X ⟶ A.group.X)
    (h : A.group.X ⟶ B.group.X) [IsMonHom h] (n : ℕ) :
    sumMap A a n ≫ h = sumMap B (a ≫ h) n := by
  have := A.commutative
  have := B.commutative
  let V := piObj fun _ : Fin n ↦ X
  let H : (V ⟶ A.group.X) →* (V ⟶ B.group.X) :=
    ((yonedaGrp.map (Grp.homMk (A := A.group) (B := B.group) h)).app (.op V)).hom
  change H (∏ i : Fin n, Pi.π (fun _ : Fin n ↦ X) i ≫ a) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Category.assoc _ a h
variable {k : Type u} [Field k] {C : Over (Spec (.of k))}
    [IsProper C.hom] [Smooth C.hom] [GeometricallyIntegral C.hom]
/-- A bounded Abel sum that represents all divisor values realizes the generated
abelian subvariety, including its closed embedding and its pointed curve map. -/
theorem exists_generated_generic_image (c : Over.mk (𝟙 _) ⟶ C)
    (A : AbelianScheme (Spec (.of k))) (a : C ⟶ A.group.X) (ha : c ≫ a = η[A.group.X])
    (n : ℕ) (hb : ∀ D : DivisorZero C, ∃ v : Points (powerObj C n),
      v ≫ sumMap A a n = value A a D) :
    ∃ (B : AbelianScheme (Spec (.of k))) (m : B.group.X ⟶ A.group.X) (b : C ⟶ B.group.X),
      IsMonHom m ∧ IsClosedImmersion m.left ∧ b ≫ m = a ∧ c ≫ b = η[B.group.X] ∧
      Function.Surjective (fun v : Points (powerObj C n) ↦ v ≫ sumMap B b n) := by
  let H := (valueHom A a).range
  have hrange : Set.range (fun v : Points (powerObj C n) ↦ v ≫ sumMap A a n) = H := by
    apply Set.Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      exact ⟨Multiplicative.ofAdd (tupleDivisor c n v), (sumMap_eq_value c A a ha n v).symm⟩
    · rintro _ ⟨D, rfl⟩
      exact hb D.toAdd
  have : IsProper (powerObj C n).hom := property_power_hom @IsProper C inferInstance _
  have := geometricallyIntegral_power_of_smooth C n
  obtain ⟨B, m, v, hm, hclosed, hv, hs, hpoints⟩ :=
    exists_abelian_image_of_proper_family A (sumMap A a n) H hrange
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  obtain ⟨b, hba⟩ := factor_closed_of_geometric_points m a (by
    intro x
    change x ≫ a ∈ Set.range _
    rw [hpoints]
    refine ⟨Multiplicative.ofAdd (pointDifference x (toUnit _ ≫ c)), ?_⟩
    change value A a (pointDifference x (toUnit _ ≫ c)) = _
    rw [value_pointDifference, Category.assoc, ha]
    exact div_one _)
  have : Mono m := Over.mono_of_mono_left m
  have hb₀ : c ≫ b = η[B.group.X] := (cancel_mono m).mp (by
    rw [Category.assoc, hba, ha, IsMonHom.one_hom m])
  have hsum : sumMap B b n = v := (cancel_mono m).mp (by rw [sumMap_comp, hba, hv])
  exact ⟨B, m, b, hm, hclosed, hba, hb₀, hsum ▸ hs⟩
/-- The same length works for the closed image of every pointed map from the
curve to a rational abelian variety. -/
theorem generated_images (X : Over (Spec (.of ℚ)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyIntegral X.hom]
    (c : Over.mk (𝟙 _) ⟶ X) :
    ∃ n : ℕ, ∀ (A : AbelianScheme (Spec (.of ℚ))) (a : X ⟶ A.group.X),
      c ≫ a = η[A.group.X] →
      ∃ (B : AbelianScheme (Spec (.of ℚ))) (m : B.group.X ⟶ A.group.X) (b : X ⟶ B.group.X),
        IsMonHom m ∧ IsClosedImmersion m.left ∧ b ≫ m = a ∧ c ≫ b = η[B.group.X] ∧
        Function.Surjective (fun v : Points (powerObj X n) => v ≫ sumMap B b n) := by
  have := SmoothOfRelativeDimension.smooth 1 X.hom
  obtain ⟨n, hn⟩ := bounded_abel_values X c
  exact ⟨n, fun A a ha => exists_generated_generic_image c A a ha n (hn A a ha)⟩
end Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GenericImage
