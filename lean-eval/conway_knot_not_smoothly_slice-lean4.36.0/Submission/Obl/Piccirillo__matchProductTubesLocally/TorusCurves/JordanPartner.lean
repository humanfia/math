-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/JordanPartner.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.PolygonPartner
import LeanPool.Schoenflies.Curve

/-! The plane-cover argument with arbitrary Jordan curves. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology Metric Submission.Lib.SquareTubeGeometry

private abbrev EPlane := _root_.Schoenflies.Plane

/-- The interval loop used by the planar Jordan theorem is obtained by
traversing the square circle exactly once. -/
theorem jordanCurve_range (f : C(Square,EPlane)) (hf : Injective f) :
    _root_.Schoenflies.IsJordanCurve (range f) := by
  let e := Submission.Lib.SolidTorusSlopes.squareParam
  let w (t : ℝ) := e (t : AddCircle (1:ℝ))
  have cw : Continuous w := e.continuous.comp continuous_quotient_mk'
  refine ⟨fun t => f (w t), ⟨(f.continuous.comp cw).continuousOn, ?_, ?_⟩, ?_⟩
  · exact congrArg f (show wrapAngle 0 = wrapAngle 1 from squareLoop.target.symm)
  · intro x hx y hy h
    apply AddCircle.injOn_coe_Ico 1 0 (by simpa using hx) (by simpa using hy)
    exact e.injective (hf h)
  · ext z
    constructor
    · rintro ⟨t,_,rfl⟩
      exact mem_range_self _
    · rintro ⟨y,rfl⟩
      obtain ⟨t,rfl⟩ := wrapAngle_surjective y
      exact ⟨t,t.2,rfl⟩

/-- Relative planar Jordan–Schoenflies, in Euclidean coordinates, gives
the unmarked straightening required by the covering-plane construction. -/
theorem straighten_from_relative_jordan
    (extension : ∀ {A B : Set EPlane}, _root_.Schoenflies.IsJordanCurve A →
      _root_.Schoenflies.IsJordanCurve B → ∀ e : A ≃ₜ B, ∃ h : EPlane ≃ₜ EPlane,
        ∀ x : A, h x = e x) (g : C(Square,Plane)) (hg : Injective g) :
    ∃ e : Plane ≃ₜ Plane, e '' sphere 0 1 = range g := by
  let u := polygonCoordinates.toHomeomorph
  let i : C(Square,EPlane) := (u : C(Plane,EPlane)).comp (ContinuousMap.subtypeVal _)
  let j : C(Square,EPlane) := (u : C(Plane,EPlane)).comp g
  have hi : Injective i := u.injective.comp Subtype.val_injective
  have hj : Injective j := u.injective.comp hg
  let a := (i.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph
  let b := (j.continuous.isClosedEmbedding hj).isEmbedding.toHomeomorph
  obtain ⟨G,hG⟩ := extension (jordanCurve_range i hi) (jordanCurve_range j hj) (a.symm.trans b)
  let F := (u.trans G).trans u.symm
  have val (z : Square) : F z.val = g z := by
    change u.symm (G (i z)) = g z
    have hz : G (i z) = j z := by
      have he := hG (a z)
      change G (i z) = (b (a.symm (a z))).val at he
      rw [a.symm_apply_apply] at he
      exact he
    rw [hz]
    exact u.symm_apply_apply _
  refine ⟨F, ?_⟩
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,(val ⟨z,hz⟩).symm⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z.val,z.2,val z⟩

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
