import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.GeneratedTarget
import Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five.CurveDivisorBound
import Submission.Lib.AbelDegreeSpecialization.TupleGeometry
namespace Submission.Obl.Mazur__hecke_translate_unramified_stalk
open AlgebraicGeometry CategoryTheory Limits MonObj
open Submission.Lib.ModularCuspChart Submission.Lib.PointedAlbanese Submission.Lib.GeometricDivisors
open Submission.Lib.PrimeChartGenericFiber Submission.Lib.GeometricDivisorDescent Submission.Lib.AbelSum
open Submission.Obl.Mazur__pointed_proper_curve_jacobian_at_five
open BoundedRelations
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
private abbrev F := Over.pullback genericInclusion
/-- The integral Albanese is a retract of a pointed target generated
by the rational curve, so a single bounded ordered sum covers it. -/
theorem exists_surjective_rational_sum (C : Over base) [SmoothOfRelativeDimension 1 C.hom]
    [GeometricallyIntegral C.hom] [IsProper C.hom] (c : Section C) (J : AbelianScheme base)
    (a : C ⟶ J.group.X) (ha : IsAlbanese c J a) :
    ∃ n : ℕ, Surjective (sumMap (baseChange genericInclusion J) (F.map a) n).left := by
  let T : Target c := ⟨J, a, ha.1⟩
  obtain ⟨H, ⟨m, hm⟩, hgen⟩ := exists_generated_target c T
  change H.a ≫ m.hom.hom = a at hm
  obtain ⟨l, ⟨hl, he⟩, -⟩ := ha.2 H.A H.a H.pointed
  have him : l ≫ m.hom.hom = 𝟙 _ := (ha.2 J a ha.1).unique
    ⟨inferInstance, by rw [← Category.assoc, he, hm]⟩ ⟨inferInstance, Category.comp_id _⟩
  have hval : Function.Surjective (value T.generic T.genericMap) := by
    intro y
    obtain ⟨D, hD⟩ := hgen (y ≫ F.map l)
    refine ⟨D, ?_⟩
    let mQ : H.generic.group ⟶ T.generic.group := F.mapGrp.map m
    have hcurve : H.genericMap ≫ mQ.hom.hom = T.genericMap := by
      change F.map H.a ≫ F.map m.hom.hom = F.map a
      rw [← F.map_comp, hm]
    rw [← hcurve, ← value_comp, hD, Category.assoc]
    change y ≫ F.map l ≫ F.map m.hom.hom = y
    rw [← F.map_comp, him, F.map_id]
    exact Category.comp_id y
  let X := F.obj C
  have : GeometricallyIntegral X.hom := inferInstanceAs (GeometricallyIntegral (pullback.snd _ _))
  have : SmoothOfRelativeDimension 1 X.hom := inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd _ _))
  have : IsProper X.hom := inferInstanceAs (IsProper (pullback.snd _ _))
  obtain ⟨n, hn⟩ := bounded_abel_values X (pullSection genericInclusion c)
  let q := sumMap T.generic T.genericMap n
  have honto : Function.Surjective (fun x : Points _ ↦ x ≫ q) := by
    intro y
    obtain ⟨D,rfl⟩ := hval y
    exact hn T.generic T.genericMap T.generic_pointed D
  have := T.generic.proper
  have hdom := dominant_of_onto_points q honto
  have hpr := Lib.AbelDegreeSpecialization.tuple_property X (@IsProper) inferInstance n
  have : IsProper (q.left ≫ T.generic.group.X.hom) := q.w ▸ hpr
  have := IsProper.of_comp q.left T.generic.group.X.hom
  exact ⟨n, ⟨Set.range_eq_univ.mp (q.left.isClosedMap.isClosed_range.closure_eq.symm.trans
    q.left.denseRange.closure_range)⟩⟩
end
end Submission.Obl.Mazur__hecke_translate_unramified_stalk
