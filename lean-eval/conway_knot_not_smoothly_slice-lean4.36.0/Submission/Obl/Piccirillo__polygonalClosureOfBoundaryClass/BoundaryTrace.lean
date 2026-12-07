-- Adapted from o004 x0003, 7199164.
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.BoundarySheets

open Function Set Complex LeanEval.KnotTheory
open scoped Topology

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass

open Lib.BraidedSurface Lib.RibbonSurface Lib.RibbonBoundary Lib.OrientedBraidClosure
open Lib.PolygonRounding

noncomputable section

/-- Spatial product coordinates of a page of the zero-framed solid torus. -/
def tubePoint (z w : ℂ) : R3 :=
  BraidClosure.mkR3 ((2+w.re)*z.re) ((2+w.re)*z.im) w.im

namespace RimClocks

variable {d n : ℕ} {P : Projection d n} (A : RimClocks P)

def nextLabel (l : A.Label) : A.Label :=
  ⟨l.1,⟨(l.2.val+1) % A.degree l.1, Nat.mod_lt _ (A.positive l.1)⟩⟩

theorem source_add_one (l : A.Label) (t : ℝ) : A.source l (t+1) = A.source (A.nextLabel l) t := by
  rcases l with ⟨i,j⟩
  change rimParameter i ((A.clock i).symm ((t+1)+j.val)) =
    rimParameter i ((A.clock i).symm (t+((j.val+1) % A.degree i : ℕ)))
  by_cases hl : j.val + 1 < A.degree i
  · rw [Nat.mod_eq_of_lt hl,Nat.cast_add,Nat.cast_one,add_right_comm t 1,add_assoc]
  · have hj : j.val+1 = A.degree i := by omega
    rw [hj,Nat.mod_self,Nat.cast_zero,add_zero]
    apply (rimParameter_eq_iff i _ _).mpr
    refine ⟨1,?_⟩
    simp only [Int.cast_one]
    apply (A.clock i).injective
    rw [OrderIso.apply_symm_apply,A.shift,OrderIso.apply_symm_apply]
    have he : (j.val:ℝ)+1 = A.degree i := by exact_mod_cast hj
    linarith

/-- Starting on any lap of a rim, follow its fiber coordinate through a full
component while the base runs at constant angular speed. -/
def trace (q : Plane → ℂ) (l : A.Label) (t : ℝ) : R3 :=
  tubePoint (phase ((A.degree l.1:ℝ)*t)) (q (A.source l ((A.degree l.1:ℝ)*t)))

theorem carries_trace (q : Plane → ℂ) (l : A.Label) :
    Carries id (rims d (torusMap P.base q) false l.1) (A.trace q l) := by
  rcases l with ⟨i,j⟩
  have pos : 0 < (A.degree i:ℝ) := by exact_mod_cast A.positive i
  let f := ((A.clock i).trans (OrderIso.addRight (-(j.val:ℝ)))).trans
    (OrderIso.mulRight₀ (A.degree i:ℝ)⁻¹ (inv_pos.mpr pos))
  have eval (t : ℝ) : f t = (A.clock i t - j.val) / A.degree i := by
    change (A.clock i t + -((j.val:ℝ))) * _ = _
    rw [div_eq_mul_inv,sub_eq_add_neg]
    rfl
  refine ⟨f,fun t => ?_,fun t => ?_⟩
  · rw [eval,eval,A.shift]
    field_simp
    ring
  · have prod : (A.degree i:ℝ)*f t = A.clock i t - j.val := by
      rw [eval]
      field_simp
    have ph : phase (A.clock i t) = phase (A.clock i t-j.val) :=
      (phase_eq_iff _ _).mpr ⟨j.val,by push_cast; ring⟩
    rw [spatial_rim_parameter]
    change tubePoint (P.base (rimParameter i t)) (q (rimParameter i t)) =
      tubePoint (phase ((A.degree i:ℝ)*f t))
        (q (rimParameter i ((A.clock i).symm ((A.degree i:ℝ)*f t+j.val))))
    rw [prod,sub_add_cancel,OrderIso.symm_apply_apply,A.base,ph]

theorem linkIsotopic_trace (q : Plane → ℂ) :
    LinkIsotopic (rims d (torusMap P.base q) false) (A.trace q) := by
  refine ⟨identityIsotopy,fun i => ?_,fun l => ⟨l.1,A.carries_trace q l⟩⟩
  let l : A.Label := ⟨i,⟨0,A.positive i⟩⟩
  exact ⟨l,A.carries_trace q l⟩

/-- The explicit strands trace the compact unordered configurations appearing
in the boundary class, for every choice of access path. -/
theorem coordinates_of_boundaryClass {q : Plane → ℂ} {b : Lib.DiskMeridians.GeometricBraid n}
    (hb : Lib.DiskMeridians.BoundaryClass P q b) :
    ∃ (K : Lib.DiskMeridians.Conf n) (tail : Path (Lib.DiskMeridians.standardConf n) K)
      (p : Path K K),
      (∀ t, ((p t).val : Set ℂ) = range (fun l => q (A.source l t))) ∧
      b = Lib.DiskMeridians.loopValue ((tail.trans p).trans tail.symm) := by
  obtain ⟨K,tail,p,hp,he⟩ := hb
  exact ⟨K,tail,p,fun t => (hp t).trans (A.fiber_coordinates q t).symm,he⟩

end RimClocks
end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
