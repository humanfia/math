-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CyclicPlane.lean.
import Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.PlaneLifts

/-! Realize the cyclic cover of the torus as the punctured meridian plane.
The deck transformations are positive dilations. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves

open Set Metric Topology Function Real Submission.Lib.SquareTubeGeometry
open Submission.Lib.RoundTubeGeometry (squareAngle)

namespace CyclicPlane

abbrev Punctured := ({0}ᶜ : Set Plane)

def polar : (ℝ × Square) ≃ₜ Punctured :=
  ((Homeomorph.prodComm ℝ Square).trans
    ((Homeomorph.refl Square).prodCongr Real.expOrderIso.toHomeomorph)).trans
      (homeomorphUnitSphereProd Plane).symm

theorem polar_value (p : ℝ × Square) : (polar p).val = Real.exp p.1 • p.2.val := by
  change ((homeomorphUnitSphereProd Plane).symm (p.2,Real.expOrderIso p.1)).val = _
  simp [homeomorphUnitSphereProd_symm_apply_coe]

def quotient : C(Punctured,Torus) :=
  let angle : C(ℝ,Square) := ⟨fun t => squareAngle.symm (Circle.exp t),
    squareAngle.symm.continuous.comp Circle.exp.continuous⟩
  ((angle.comp .fst).prodMk .snd).comp (polar.symm : C(Punctured,ℝ × Square))

theorem quotient_polar (p : ℝ × Square) : quotient (polar p) = (squareAngle.symm (Circle.exp p.1),p.2) := by
  change (squareAngle.symm (Circle.exp (polar.symm (polar p)).1), (polar.symm (polar p)).2) = _
  rw [polar.symm_apply_apply]

theorem quotient_surjective : Surjective quotient := by
  rintro ⟨a,b⟩
  obtain ⟨t,ht⟩ := Circle.exp_surjective (squareAngle a)
  exact ⟨polar (t,b),by rw [quotient_polar,ht,squareAngle.symm_apply_apply]⟩

def scale (k : ℤ) : ℝ := Real.exp ((k:ℝ)*(2*π))

theorem scale_pos (k : ℤ) : 0 < scale k := Real.exp_pos _

theorem scale_add (i j : ℤ) : scale (i+j) = scale i * scale j := by
  rw [scale,Int.cast_add,add_mul,Real.exp_add]
  rfl

theorem scale_one_gt : 1 < scale 1 := by
  apply Real.one_lt_exp_iff.mpr
  positivity

theorem scale_ne_one {k : ℤ} (hk : k ≠ 0) : scale k ≠ 1 := by
  intro h
  have hz : (k:ℝ)*(2*π) = 0 := Real.exp_injective (h.trans Real.exp_zero.symm)
  exact hk (Int.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity)))

theorem polar_shift (p : ℝ × Square) (k : ℤ) :
    (polar (p.1+k*(2*π),p.2)).val = scale k • (polar p).val := by
  rw [polar_value,polar_value,smul_smul]
  change Real.exp (p.1 + (k:ℝ)*(2*π)) • p.2.val = (scale k * Real.exp p.1) • p.2.val
  rw [Real.exp_add,mul_comm,scale]

/-- Two nonzero plane points have the same torus image precisely when a deck
dilation takes one to the other. -/
theorem quotient_eq_iff (x y : Punctured) : quotient x = quotient y ↔
    ∃ k : ℤ, x.val = scale k • y.val := by
  obtain ⟨⟨t,a⟩,rfl⟩ := polar.surjective x
  obtain ⟨⟨u,b⟩,rfl⟩ := polar.surjective y
  rw [quotient_polar,quotient_polar]
  constructor
  · intro h
    obtain ⟨ht,ab⟩ := Prod.mk.inj h
    obtain ⟨k,hk⟩ := Circle.exp_eq_exp.mp (squareAngle.symm.injective ht)
    change a = b at ab
    change t = u + (k:ℝ)*(2*π) at hk
    subst a t
    exact ⟨k,polar_shift (u,b) k⟩
  · rintro ⟨k,hk⟩
    have he : polar (t,a) = polar (u+k*(2*π),b) := Subtype.ext (hk.trans (polar_shift (u,b) k).symm)
    obtain ⟨tr,ab⟩ := Prod.mk.inj (polar.injective he)
    exact Prod.ext (congrArg squareAngle.symm (Circle.exp_eq_exp.mpr ⟨k,tr⟩)) ab

/-- A torus map lifts to the punctured cyclic plane once its first angular
coordinate has a continuous real argument. -/
theorem lift {X : Type*} [TopologicalSpace X] (f : C(X,Torus))
    (h : (ContinuousMap.fst.comp f).Nullhomotopic) :
    ∃ g : C(X,Punctured), ∀ x, quotient (g x) = f x := by
  obtain ⟨t,ht⟩ := circle_log_of_nullhomotopic
    ((squareAngle : C(Square,Circle)).comp (ContinuousMap.fst.comp f))
    (h.comp_right (squareAngle : C(Square,Circle)))
  let g := (polar : C(_,Punctured)).comp (t.prodMk (ContinuousMap.snd.comp f))
  refine ⟨g,fun x => ?_⟩
  change quotient (polar (t x,(f x).2)) = _
  rw [quotient_polar]
  exact Prod.ext ((congrArg squareAngle.symm (ht x)).trans (squareAngle.symm_apply_apply _)) rfl

end CyclicPlane

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves
