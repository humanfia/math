-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/LongitudeCurve.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.IntrinsicAnnulus
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.LongitudeNormalization

/-! Ambient straightening of a primitive longitudinal curve on the standard torus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Function Topology Submission.Lib.SquareTubeGeometry
open Submission.Lib.RoundTubeGeometry (squareAngle)

private theorem normal_null_of_mark {g : CircleTorus ≃ₜ CircleTorus} (c : C(Circle,CircleTorus))
    (ci : Injective c) (normal : (ContinuousMap.snd.comp c).Nullhomotopic)
    (mark : g '' standardLongitude = range c) :
    (ContinuousMap.snd.comp ((g : C(CircleTorus,CircleTorus)).comp longitudeParam)).Nullhomotopic := by
  let p := (g : C(CircleTorus,CircleTorus)).comp longitudeParam
  have pi : Injective p := g.injective.comp (fun _ _ e => congrArg Prod.fst e)
  have pr : range p = range c := by
    change range (g ∘ longitudeParam) = _
    rw [range_comp,range_longitudeParam,mark]
  obtain ⟨r,hr⟩ := reparametrize_embedded_circle p c pi ci pr
  have eq : (ContinuousMap.snd.comp c).comp (r : C(Circle,Circle)) = ContinuousMap.snd.comp p :=
    ContinuousMap.ext (fun z => congrArg Prod.snd (hr z))
  exact eq ▸ normal.comp_left (r : C(Circle,Circle))

/-- A simple torus curve with essential longitude and null normal coordinate
is the image of the standard longitude under a homeomorphism homotopic to the identity. -/
theorem straighten_longitude_curve (c : C(Circle,CircleTorus)) (ci : Injective c)
    (lon : ¬(ContinuousMap.fst.comp c).Nullhomotopic) (normal : (ContinuousMap.snd.comp c).Nullhomotopic) :
    ∃ b : CircleTorus ≃ₜ CircleTorus, (ContinuousMap.id CircleTorus).Homotopic (b : C(CircleTorus,CircleTorus)) ∧
      b '' (univ ×ˢ ({1} : Set Circle)) = range c := by
  let a := squareAngle
  let u := (Homeomorph.prodComm Circle Circle).trans (a.symm.prodCongr a.symm)
  let f : C(Square,Torus) := (u : C(CircleTorus,Torus)).comp (c.comp (a : C(Square,Circle)))
  let test : C(Torus,Circle) := (a : C(Square,Circle)).comp .snd
  have fi : Injective f := u.injective.comp (ci.comp a.injective)
  have f0 : (ContinuousMap.fst.comp f).Nullhomotopic :=
    (normal.comp_left (a : C(Square,Circle))).comp_right (a.symm : C(Circle,Square))
  have essential : ¬(test.comp f).Nullhomotopic := by
    intro nh
    have eq : (test.comp f).comp (a.symm : C(Circle,Square)) = ContinuousMap.fst.comp c := by
      ext1 z
      change a (a.symm (c (a (a.symm z))).1) = (c z).1
      simp
    exact lon (eq ▸ nh.comp_left (a.symm : C(Circle,Square)))
  obtain ⟨d⟩ := CyclicPlane.lifted_disk f fi f0 (fun null => essential (null.comp_right test))
  obtain ⟨A,onto,lower,upper,fib⟩ := d.torus_cut_annulus fi
  obtain ⟨b,mark⟩ := straighten_cut_annulus f fi test essential A onto lower upper fib
  let g := b.trans u.symm
  have gm : g '' standardLongitude = range c := by
    change (u.symm ∘ b) '' standardLongitude = _
    rw [image_comp,mark]
    have fr : range f = u '' range c := (a.surjective.range_comp (u ∘ c)).trans (range_comp u c)
    rw [fr,u.image_symm,u.preimage_image]
  obtain ⟨G,hom,hG⟩ := normalize_longitude g (normal_null_of_mark c ci normal gm)
  exact ⟨G,hom,hG.trans gm⟩

/-- The projected curve of a marked longitude in the cyclic cover straightens
by a torus homeomorphism homotopic to the identity. -/
theorem straighten_lifted_longitude (γ : C(Circle,Circle × ℝ))
    (embedded : Injective (fun z => ((γ z).1,Circle.exp (γ z).2)))
    (essential : ¬(ContinuousMap.fst.comp γ).Nullhomotopic) :
    ∃ b : (Circle × Circle) ≃ₜ (Circle × Circle),
      (ContinuousMap.id (Circle × Circle)).Homotopic (b : C(Circle × Circle,Circle × Circle)) ∧
      b '' (univ ×ˢ ({1} : Set Circle)) = range (fun z => ((γ z).1,Circle.exp (γ z).2)) := by
  let angle : C(ℝ,Circle) := ⟨Circle.exp,Circle.exp.continuous⟩
  let c := (ContinuousMap.fst.comp γ).prodMk (angle.comp (ContinuousMap.snd.comp γ))
  exact straighten_longitude_curve c embedded essential
    (((id_nullhomotopic ℝ).comp_left (ContinuousMap.snd.comp γ)).comp_right angle)

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
