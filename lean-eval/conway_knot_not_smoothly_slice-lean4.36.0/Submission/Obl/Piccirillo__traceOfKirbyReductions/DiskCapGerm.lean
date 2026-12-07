import Submission.Obl.Piccirillo__traceOfKirbyReductions.CapScaling

namespace Submission.Obl.Piccirillo__traceOfKirbyReductions

open Set Function Filter Metric LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.MarkedHandles
open scoped Topology ContDiff

noncomputable section

def capCoordinates : R3 ≃L[ℝ] ℂ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).trans meridianCoordinates.symm.toContinuousLinearEquiv

def floorScale (a : ℝ) (x : R3) := capCoordinates.symm (capScale a (capCoordinates x))

theorem floorScale_smooth {a : ℝ} (ha : 0 < a) (x : R3) :
    ContDiffAt ℝ ∞ (uncurry floorScale) (a,x) :=
  capCoordinates.symm.contDiff.contDiffAt.comp _ ((capScale_smooth ha (capCoordinates x)).comp (f := fun p : ℝ × R3 => (p.1,capCoordinates p.2)) (a,x)
    (contDiffAt_fst.prodMk (capCoordinates.contDiff.contDiffAt.comp _ contDiffAt_snd)))

theorem floorScale_inv {a : ℝ} (ha : 0 < a) (x : R3) : floorScale a⁻¹ (floorScale a x) = x := by
  simp only [floorScale,capCoordinates.apply_symm_apply,capScale_inv ha,capCoordinates.symm_apply_apply]

theorem floorScale_one (x : R3) : floorScale 1 x = x := by simp [floorScale,capScale_one]

theorem floorScale_red {a : ℝ} (ha : 0 < a) : EqOn (floorScale a) id redCircle := by
  rintro _ ⟨p,hp,rfl⟩
  have coords : capCoordinates (floorPoint p) = ((⟨p.1,p.2⟩ : ℂ),0) := rfl
  have norm1 : Complex.normSq (⟨p.1,p.2⟩ : ℂ) = 1 := by
    change p.1*p.1+p.2*p.2 = 1
    change p.1^2+p.2^2 = 1 at hp
    linarith
  apply capCoordinates.injective
  change capCoordinates (capCoordinates.symm _) = capCoordinates (floorPoint p)
  rw [capCoordinates.apply_symm_apply,coords]
  simp [capScale,norm1,diskRadialGain_rim ha]

theorem floorScale_red_iff {a : ℝ} (ha : 0 < a) (x : R3) : floorScale a x ∈ redCircle ↔ x ∈ redCircle := by
  constructor
  · intro h
    rwa [← floorScale_inv ha x,floorScale_red (inv_pos.mpr ha) h]
  · intro h; rwa [floorScale_red ha h]

theorem capWeight_outside (x : R3) (hx : x ∉ floorPoint '' disk2) : 0 < capWeight (capCoordinates x) := by
  let z := capCoordinates x
  by_cases hz : z.2 = 0
  · have hnorm : 1 < Complex.normSq z.1 := by
      by_contra! le
      apply hx
      refine ⟨(z.1.re,z.1.im),?_,?_⟩
      · change z.1.re^2 + z.1.im^2 ≤ 1
        simpa only [Complex.normSq_apply,pow_two] using le
      · apply capCoordinates.injective
        exact Prod.ext (Complex.ext rfl rfl) hz.symm
    exact (div_pos (sub_pos.mpr hnorm) (by positivity : 0 < ‖z.1‖+1)).trans_le (le_max_right ..)
  · exact (abs_pos.mpr hz).trans_le (le_max_left ..)

/-- Height parameter for squeezing support against the missing disk. It is one
in the entire attaching collar and vanishes precisely at the flat cap level. -/
def capTime (z : ℝ) := (z+2)^2 / ((z+2)^2 + expNegInvGlue (-1-z))

private theorem capTime_den (z : ℝ) : 0 < (z+2)^2 + expNegInvGlue (-1-z) := by
  by_cases hz : z = -2
  · subst z; norm_num; exact expNegInvGlue.pos_of_pos zero_lt_one
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by intro h; apply hz; linarith)) (expNegInvGlue.nonneg _)

theorem capTime_smooth : ContDiff ℝ ∞ capTime := by
  unfold capTime
  apply ContDiff.div (by fun_prop) _ (fun x => (capTime_den x).ne')
  exact (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => (x+2)^2)).add (expNegInvGlue.contDiff.comp (by fun_prop))

theorem capTime_at_cap : capTime (-2) = 0 := by norm_num [capTime]

theorem capTime_pos {z : ℝ} (hz : z ≠ -2) : 0 < capTime z :=
  div_pos (sq_pos_of_ne_zero (by intro h; apply hz; linarith)) (capTime_den z)

theorem capTime_one {z : ℝ} (hz : -1 ≤ z) : capTime z = 1 := by
  rw [capTime,expNegInvGlue.zero_of_nonpos (by linarith : -1-z ≤ 0),add_zero,div_self]
  exact pow_ne_zero 2 (by linarith)

end
end Submission.Obl.Piccirillo__traceOfKirbyReductions
