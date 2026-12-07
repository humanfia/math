-- Adapted from: here:o037
import Submission.Lib.CuspVelocity
import Submission.Lib.HeckeChartTrace.Descent
namespace Submission.Lib.HeckeChartTrace
open AlgebraicGeometry CategoryTheory MonObj CartesianMonoidalCategory
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.CuspVelocity
open PowerSeries
noncomputable section
/-- Translate a chart map so that the cusp is sent to the identity section. -/
def centerAtInfinity {p : ℕ} {J : AbelianScheme base} (f : chart p ⟶ J.group.X) :
    chart p ⟶ J.group.X :=
  f / (toUnit _ ≫ infinity p ≫ f)
theorem centerAtInfinity_pointed {p : ℕ} {J : AbelianScheme base} (f : chart p ⟶ J.group.X) :
    infinity p ≫ centerAtInfinity f = η[J.group.X] := by
  rw [centerAtInfinity, GrpObj.comp_div, ← Category.assoc, toUnit_unique (infinity p ≫ toUnit _) (𝟙 _),
    Category.id_comp, div_self', MonObj.one_eq_one]
private theorem difference_center {X W : Over base} {J : AbelianScheme base}
    (f : X ⟶ J.group.X) (s : Over.mk (𝟙 base) ⟶ J.group.X) (u v : W ⟶ X) :
    (u ≫ (f / (toUnit _ ≫ s))) / (v ≫ (f / (toUnit _ ≫ s))) = (u ≫ f) / (v ≫ f) := by
  rw [GrpObj.comp_div, GrpObj.comp_div, ← Category.assoc, ← Category.assoc,
    toUnit_unique (u ≫ toUnit _) (v ≫ toUnit _), div_div_div_cancel_right]
/-- Translation by the value at the cusp preserves the logarithmic derivative. -/
theorem velocityPoint_center {p : ℕ} {J : AbelianScheme base} (f : chart p ⟶ J.group.X) :
    velocityPoint (centerAtInfinity f) = velocityPoint f :=
  difference_center f (infinity p ≫ f) _ _
theorem invariantExpansion_center {p : ℕ} {J : AbelianScheme base} (f : chart p ⟶ J.group.X)
    (b : J.group.X.left.presheaf.stalk (origin J)) :
    invariantExpansion (centerAtInfinity f) b = invariantExpansion f b := by
  suffices h : velocityGerm (centerAtInfinity f) = velocityGerm f by
    simp only [invariantExpansion, h]
  unfold velocityGerm
  congr 1
  exact congrArg (·.left) (velocityPoint_center f)
/-- A coefficient can be realized by a group endomorphism as soon as it is realized
by a morphism of the chart. This allows an integral Hecke correspondence to be used
directly on chart points, and automatically subtracts its cusp value. -/
theorem endomorphism_of_chart_coefficient {p : ℕ} {J : AbelianScheme base}
    (a : chart p ⟶ J.group.X) (ha : IsAlbanese (infinity p) J a)
    (n : ℕ) (f : chart p ⟶ J.group.X)
    (h : ∀ b, coeff 1 (invariantExpansion f b) = coeff n (invariantExpansion a b)) :
    ∃ t : J.group.X ⟶ J.group.X, IsMonHom t ∧ ∀ b,
      coeff 1 (invariantExpansion (a ≫ t) b) = coeff n (invariantExpansion a b) := by
  obtain ⟨t, ⟨ht, he⟩, _⟩ :=
    ha.2 J (centerAtInfinity f) (centerAtInfinity_pointed f)
  exact ⟨t, ht, fun b => he ▸ (congrArg (coeff 1) (invariantExpansion_center f b)).trans (h b)⟩
end
end Submission.Lib.HeckeChartTrace
