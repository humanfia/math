-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/TorusCurves/CircleCancellation.lean.
import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Characters
import Submission.Lib.RoundTubeGeometry.Square

/-! Cancel a nonzero circle degree when matching the two ends of a cut annulus. -/

noncomputable section

namespace Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleDegree

open Set Function Topology Submission.Lib.SquareTubeGeometry
open Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

def power (n : ℤ) : C(Circle,Circle) := ⟨fun z => z^n,by fun_prop⟩

theorem exists_power (f : C(Circle,Circle)) : ∃ n : ℤ, (power n).Homotopic f := by
  obtain ⟨a,b,h⟩ := exists_character_homotopic (f.comp .fst)
  let j : C(Circle,Circle × Circle) := (ContinuousMap.id _).prodMk (.const _ 1)
  have ht := h.comp (.refl j)
  refine ⟨a,?_⟩
  convert ht using 1
  · ext1 z
    simp [power,character,j]
  · rfl

theorem power_unique {n m : ℤ} (h : (power n).Homotopic (power m)) : n = m := by
  have mark (k : ℤ) : (power k).comp ContinuousMap.fst = character k 0 :=
    ContinuousMap.ext (fun z => by simp [power,character])
  exact (character_homotopic_injective (mark n ▸ mark m ▸ h.comp (.refl ContinuousMap.fst))).1

theorem cancel {f g : C(Circle,Circle)} (ess : ¬f.Nullhomotopic) (hg : (f.comp g).Homotopic f) :
    (ContinuousMap.id Circle).Homotopic g := by
  obtain ⟨n,hn⟩ := exists_power f
  obtain ⟨j,hj⟩ := exists_power g
  have nz : n ≠ 0 := by
    rintro rfl
    have eq : power 0 = ContinuousMap.const Circle 1 := ContinuousMap.ext (by simp [power])
    exact ess ⟨1,eq ▸ hn.symm⟩
  have h := ((hn.comp hj).trans hg).trans hn.symm
  have mult : (power n).comp (power j) = power (j*n) :=
    ContinuousMap.ext (fun z => (zpow_mul z j n).symm)
  have eqj : j = 1 := mul_right_cancel₀ nz (show j*n = 1*n by simpa using power_unique (mult ▸ h))
  subst j
  have e : power 1 = ContinuousMap.id _ := ContinuousMap.ext (by simp [power])
  exact e ▸ hj

/-- The same cancellation in square-circle coordinates, with a circle-valued
test map of nonzero degree. -/
theorem cancel_square (f : C(Square,Circle)) (g : Square ≃ₜ Square) (ess : ¬f.Nullhomotopic)
    (hg : (f.comp (g : C(Square,Square))).Homotopic f) :
    (ContinuousMap.id Square).Homotopic (g : C(Square,Square)) := by
  let e := Submission.Lib.RoundTubeGeometry.squareAngle
  let F := f.comp (e.symm : C(Circle,Square))
  let G := (e.symm.trans g).trans e
  have fess : ¬F.Nullhomotopic := by
    intro h
    have eF : F.comp (e : C(Square,Circle)) = f := ContinuousMap.ext (fun z => congrArg f (e.symm_apply_apply z))
    exact ess (eF ▸ h.comp_left (e : C(Square,Circle)))
  have comp : F.comp (G : C(Circle,Circle)) = (f.comp (g : C(Square,Square))).comp (e.symm : C(Circle,Square)) := by
    ext1 z
    change f (e.symm (e (g (e.symm z)))) = _
    rw [e.symm_apply_apply]
    rfl
  have hom := cancel fess (comp.symm ▸ hg.comp (.refl (e.symm : C(Circle,Square))))
  have hconj := (ContinuousMap.Homotopic.refl (e.symm : C(Circle,Square))).comp (hom.comp (.refl (e : C(Square,Circle))))
  convert hconj using 1
  · ext1 z
    exact (e.symm_apply_apply z).symm
  · ext1 z
    change g z = e.symm (e (g (e.symm (e z))))
    simp

end Submission.Obl.Piccirillo__matchProductTubesLocally.TorusCurves.CircleDegree
