import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Lift
import Submission.Obl.Piccirillo__embedTraceOfTransverseDisk.Collar

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__sliceOfTraceEmbedding
open scoped Topology ContDiff Real

noncomputable section

/-- The planar base of the full three-dimensional block, including all three collars. -/
def base : Set Plane :=
  {p | radius p ≤ 9 / 2 ∧ 1 / 2 ≤ radius (p - (-2,0)) ∧ 1 / 2 ≤ radius (p - (2,0))}

theorem base_compact : IsCompact base := by
  apply (isCompact_closedBall (0 : Plane) 5).of_isClosed_subset
  · change IsClosed ({p : Plane | radius p ≤ 9/2} ∩
        ({p : Plane | 1/2 ≤ radius (p - (-2,0))} ∩ {p : Plane | 1/2 ≤ radius (p - (2,0))}))
    exact (isClosed_le radius_cont continuous_const).inter <|
      (isClosed_le continuous_const (radius_cont.comp (continuous_id.sub continuous_const))).inter
        (isClosed_le continuous_const (radius_cont.comp (continuous_id.sub continuous_const)))
  · intro p hp
    change radius p ≤ 9 / 2 ∧ _ at hp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Piccirillo__embedTraceOfTransverseDisk.norm_le_radius p).trans (by linarith [hp.1])

def cuffCenter (i : Fin 3) : Plane := ![(-2,0), (2,0), 0] i
def cuffRadius (i : Fin 3) : ℝ := ![1,1,4] i
def cuffPlane (i : Fin 3) (u : Plane) : Plane := cuffCenter i + cuffRadius i • u

theorem cuffRadius_pos (i : Fin 3) : 0 < cuffRadius i := by fin_cases i <;> norm_num [cuffRadius]

theorem collarPoint_zero (i : Fin 3) (u : Plane) :
    collarPoint i u 0 = (cuffPlane i u,0) := by
  fin_cases i <;> simp [collarPoint, cuffPlane, cuffCenter, cuffRadius]

theorem cuffPlane_mem (i : Fin 3) {u : Plane} (hu : u ∈ circle1) : cuffPlane i u ∈ base := by
  rcases u with ⟨x,y⟩
  change x^2 + y^2 = 1 at hu
  have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y]
  have rad_le (p : Plane) (c : ℝ) (hc : 0 ≤ c) (h : p.1^2 + p.2^2 ≤ c^2) :
      radius p ≤ c := by nlinarith only [radius_sq p,h,hc]
  have le_rad (p : Plane) (c : ℝ) (h : c^2 ≤ p.1^2 + p.2^2) :
      c ≤ radius p := by nlinarith only [radius_sq p,radius_nonneg p,h]
  refine ⟨rad_le _ _ (by norm_num) ?_, le_rad _ _ ?_, le_rad _ _ ?_⟩ <;>
    fin_cases i <;> norm_num [cuffPlane,cuffCenter,cuffRadius] <;> nlinarith only [hu,hx.1,hx.2]

private theorem clock_inj : InjOn unitVec (Ico 0 (2*π)) := by
  intro s hs t ht he
  apply AddCircle.injOn_coe_Ico (2*π) 0 (by simpa using hs) (by simpa using ht)
  exact Real.Angle.cos_sin_inj (congrArg Prod.fst he) (congrArg Prod.snd he)

theorem cuff_knot (F : Plane → R3) (h : InjOn F base) (i : Fin 3)
    (hr : ∀ p ∈ base, RegularAt F p) :
    ∃ J : Knot, range J.curve = F '' (cuffPlane i '' circle1) := by
  let c := cuffRadius i
  let d := cuffCenter i
  have hc : c ≠ 0 := (cuffRadius_pos i).ne'
  let inv (u : Plane) := c⁻¹ • (u-d)
  have left : LeftInverse inv (cuffPlane i) := fun u => by simp [inv,c,d,cuffPlane,hc,smul_smul]
  have aff (u : Plane) : RegularAt (cuffPlane i) u :=
    regularAt_of_leftInverse (g := inv) (by unfold cuffPlane; fun_prop)
      (by dsimp [inv]; fun_prop) (Eventually.of_forall left)
  let curve := F ∘ cuffPlane i ∘ unitVec
  have axis (s : ℝ) : cuffPlane i (unitVec s) ∈ base := cuffPlane_mem i (mem_circle.mpr (radius_unit s))
  have reg (t) : RegularAt curve t :=
    (hr _ (axis t)).comp (f := cuffPlane i ∘ unitVec) ((aff _).comp (f := unitVec) (unitVec_reg t))
  refine ⟨⟨curve,contDiff_iff_contDiffAt.mpr fun t => (reg t).smooth,
    unit_periodic.comp (F ∘ cuffPlane i), ?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    exact clock_inj hx hy (left.injective (h (axis _) (axis _) he))
  · intro t
    change (fderiv ℝ curve t) (1 : ℝ) ≠ 0
    exact ((reg t).inj.ne one_ne_zero).trans_eq (map_zero _)
  · change range (F ∘ cuffPlane i ∘ unitVec) = _
    have eq : range unitVec = circle1 := by
      exact Subset.antisymm (range_subset_iff.mpr fun s => mem_circle.mpr (radius_unit s))
        (fun u hu => ⟨_,unit_of_mem hu⟩)
    rw [range_comp,range_comp,eq]

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
