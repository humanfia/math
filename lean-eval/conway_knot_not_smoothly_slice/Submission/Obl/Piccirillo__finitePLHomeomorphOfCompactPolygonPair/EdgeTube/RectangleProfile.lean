-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleProfile.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.BallPlaneFrame

open Set Metric Filter LeanEval.KnotTheory EuclideanGeometry

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.BallPlaneFrame

/-- The rectangle has its long left edge on the source axis. Its negative
marked pole is the midpoint of that edge. -/
def modelRectangle : Set R3 := {x | x 2 = 0 ∧
  ((x 0 = 0 ∨ x 0 = 4) ∧ |x 1+1| ≤ 4 ∨ x 0 ∈ Icc (0:ℝ) 4 ∧ |x 1+1| = 4)}

/-- The horizontal graph obtained by inverting the other three edges of
the rectangle at the midpoint of its axial edge. -/
noncomputable def rectWidth (t : ℝ) : ℝ :=
  if |t| ≤ 1/8 then 1/8 + Real.sqrt ((1/8)^2-t^2) else Real.sqrt (|t|/4-t^2)

theorem rectWidth_cont : Continuous rectWidth := by
  unfold rectWidth
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_abs continuous_const
  intro x hx
  have sq : x^2 = (1/8:ℝ)^2 := by rw [← sq_abs,hx]
  rw [hx,sq]
  norm_num

theorem rectWidth_nonneg (t : ℝ) : 0 ≤ rectWidth t := by
  unfold rectWidth
  split_ifs <;> positivity

theorem rectWidth_off {t : ℝ} (h : 1/4 ≤ |t|) : rectWidth t = 0 := by
  rw [rectWidth,ite_eq_right (by linarith : ¬ |t| ≤ 1/8)]
  apply Real.sqrt_eq_zero_of_nonpos
  nlinarith [mul_nonneg (abs_nonneg t) (sub_nonneg.mpr h),sq_abs t]

/-- The graph misses the puncture and inverts into the flat marked rectangle.
Its image near both poles is the original vertical straight segment. -/
theorem graph_in_rectangle (t : ℝ) :
    let x : R3 := !₂[rectWidth t,-1+t,0]
    x ≠ pole ∧ invertPole x ∈ modelRectangle := by
  dsimp only
  let b := rectWidth t
  let x : R3 := !₂[b,-1+t,0]
  have bn : 0 ≤ b := rectWidth_nonneg t
  have nonzero : 0 < b^2+t^2 := by
    by_cases tz : t = 0
    · subst t
      dsimp [b,rectWidth]
      norm_num
    · positivity
  have ds : dist x pole ^ 2 = b^2 + t^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
    change (b-0)^2+(-1+t-(-1))^2+(0-0)^2=_
    ring
  have no : x ≠ pole := fun e => by
    rw [e,dist_self,zero_pow (by decide : 2 ≠ 0)] at ds
    linarith
  have coords (i : Fin 3) : invertPole x i = (x i-pole i)/(b^2+t^2)+pole i := by
    change (1/dist x pole)^2*(x i-pole i)+pole i = _
    rw [div_pow,one_pow,ds]
    ring
  let D := b^2+t^2
  have px : invertPole x 0 = b/D := by rw [coords]; change (b-0)/D+0 = _; ring
  have py : invertPole x 1 + 1 = t/D := by rw [coords]; change (-1+t-(-1))/D+-1+1 = _; ring
  have pz : invertPole x 2 = 0 := by rw [coords]; change (0-0)/D+0 = 0; ring
  refine ⟨no,pz,?_⟩
  change ((invertPole x 0 = 0 ∨ invertPole x 0 = 4) ∧ |invertPole x 1+1| ≤ 4) ∨
    invertPole x 0 ∈ Icc (0:ℝ) 4 ∧ |invertPole x 1+1| = 4
  rw [px,py,abs_div,abs_of_pos nonzero]
  by_cases small : |t| ≤ 1/8
  · have v : b = 1/8 + Real.sqrt ((1/8)^2-t^2) := ite_eq_left small
    have rad : 0 ≤ (1/8:ℝ)^2-t^2 := by
      nlinarith [sq_abs t,abs_nonneg t,mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 1/8+|t| by positivity)]
    have sq := Real.sq_sqrt rad
    have Dval : b^2+t^2 = b/4 := by rw [v]; nlinarith [sq]
    left
    refine ⟨Or.inr ((div_eq_iff nonzero.ne').mpr (by rw [Dval]; ring)),(div_le_iff₀ nonzero).mpr ?_⟩
    rw [Dval]
    linarith [Real.sqrt_nonneg ((1/8)^2-t^2)]
  · by_cases mid : |t| ≤ 1/4
    · have v : b = Real.sqrt (|t|/4-t^2) := ite_eq_right small
      have rad : 0 ≤ |t|/4-t^2 := by nlinarith [sq_abs t,mul_nonneg (abs_nonneg t) (sub_nonneg.mpr mid)]
      have bs : b^2 = |t|/4-t^2 := v ▸ Real.sq_sqrt rad
      have bound : b ≤ |t| := by
        apply (sq_le_sq₀ bn (abs_nonneg t)).mp
        nlinarith [mul_nonneg (abs_nonneg t) (show 0 ≤ |t|-1/8 by linarith),sq_abs t]
      have Dval : b^2+t^2 = |t|/4 := by linarith
      right
      exact ⟨⟨div_nonneg bn nonzero.le,(div_le_iff₀ nonzero).mpr (by rw [Dval]; linarith)⟩,
        (div_eq_iff nonzero.ne').mpr (by rw [Dval]; ring)⟩
    · have z : b = 0 := rectWidth_off (le_of_not_ge mid)
      left
      refine ⟨Or.inl (by rw [z,zero_div]),(div_le_iff₀ nonzero).mpr ?_⟩
      dsimp [D]
      nlinarith [sq_abs t,mul_nonneg (abs_nonneg t) (show 0 ≤ |t|-1/4 by linarith)]

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.BallPlaneFrame
