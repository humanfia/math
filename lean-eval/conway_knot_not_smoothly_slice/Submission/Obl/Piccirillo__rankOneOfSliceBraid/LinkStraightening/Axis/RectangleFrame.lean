-- Adapted from this LOT tree, o154/6b16d33 at 6b16d33, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/RectangleFrame.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RectangleProfile
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.RimChart

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock

open Set Filter Metric LeanEval.KnotTheory BallPlaneFrame
open scoped Topology

noncomputable section

private def rectLinear : (V × ℝ) ≃ₗ[ℝ] R3 where
  toFun z := !₂[2*z.1 0,4*z.1 1,z.2]
  invFun x := (![x 0/2,x 1/4],x 2)
  left_inv z := by
    refine Prod.ext ?_ ?_
    · funext i; fin_cases i <;> dsimp <;> ring
    · rfl
  right_inv x := by ext i; fin_cases i <;> dsimp <;> ring
  map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> dsimp <;> ring

def rectangleFrame : Frame := rectLinear.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ R3 !₂[2,-1,0])

private theorem rect_x (z : V) : sheet rectangleFrame z 0 = 2+2*z 0 := rfl
private theorem rect_y (z : V) : sheet rectangleFrame z 1 = -1+4*z 1 := rfl
private theorem rect_z (z : V) : sheet rectangleFrame z 2 = 0 := by change (0:ℝ)+0 = 0; simp

private theorem rim_constraint (x y : ℝ) : max |(x-2)/2| |(y+1)/4| = 1 ↔
    (x=0 ∨ x=4) ∧ |y+1| ≤ 4 ∨ x ∈ Icc (0:ℝ) 4 ∧ |y+1|=4 := by
  have a : |(x-2)/2| ≤ 1 ↔ x ∈ Icc (0:ℝ) 4 := by rw [abs_le,mem_Icc]; constructor <;> rintro ⟨u,v⟩ <;> constructor <;> linarith
  have b : |(y+1)/4| ≤ 1 ↔ |y+1| ≤ 4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]; constructor <;> intro h <;> linarith
  have c : |(x-2)/2| = 1 ↔ x=0 ∨ x=4 := by
    rw [abs_eq (by norm_num)]
    constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
  have d : |(y+1)/4| = 1 ↔ |y+1|=4 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]; constructor <;> intro h <;> linarith
  constructor
  · intro h
    have len := max_le_iff.mp h.le
    rcases max_choice |(x-2)/2| |(y+1)/4| with hx | hy
    · exact Or.inl ⟨c.mp (hx.symm.trans h),b.mp len.2⟩
    · exact Or.inr ⟨a.mp len.1,d.mp (hy.symm.trans h)⟩
  · rintro (⟨hx,hy⟩|⟨hx,hy⟩)
    · rw [c.mpr hx,max_eq_left (b.mpr hy)]
    · rw [d.mpr hy,max_eq_right (a.mpr hx)]

theorem rectangle_rim : sheet rectangleFrame '' Rim = modelRectangle := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    have n := (square_norm z).symm.trans (mem_sphere_zero_iff_norm.mp hz)
    refine ⟨rect_z z,?_⟩
    rw [rect_x,rect_y,← rim_constraint]
    convert n using 2 <;> congr 1 <;> ring
  · rintro ⟨flat,side⟩
    let v : V := ![(x 0-2)/2,(x 1+1)/4]
    refine ⟨v,mem_sphere_zero_iff_norm.mpr ((square_norm v).trans ((rim_constraint ..).mpr side)),?_⟩
    ext i
    fin_cases i
    · change 2+2*((x 0-2)/2) = x 0; ring
    · change -1+4*((x 1+1)/4) = x 1; ring
    · exact (rect_z v).trans flat.symm

def axialCoord (t : ℝ) : V := ![-1,(t+1)/4]

theorem sheet_axial (t : ℝ) : sheet rectangleFrame (axialCoord t) = axialPoint t := by
  ext i
  fin_cases i
  · change 2+2*(-1:ℝ)=0; ring
  · change -1+4*((t+1)/4)=t; ring
  · exact rect_z _

theorem axial_in_rim {t : ℝ} (ht : t ∈ Icc (-5:ℝ) 3) : axialCoord t ∈ Rim := by
  rw [mem_sphere_zero_iff_norm,square_norm]
  change max |(-1:ℝ)| |(t+1)/4| = 1
  have le : |(t+1)/4| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  simpa only [abs_neg,abs_one] using max_eq_left le

theorem rectangle_mirror : ∃ J : R3 ≃ᵃ[ℝ] R3, EqOn J id modelRectangle ∧
    EqOn J id (range axialPoint) ∧ J.linear.toLinearMap.det < 0 := by
  let D := (LinearEquiv.refl ℝ V).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ (-1) (by norm_num))
  let J := (rectangleFrame.symm.trans D.toAffineEquiv).trans rectangleFrame
  have allSheet (z : V) : J (sheet rectangleFrame z) = sheet rectangleFrame z := by
    change rectangleFrame (D (rectangleFrame.symm (rectangleFrame (z,0)))) = rectangleFrame (z,0)
    rw [rectangleFrame.symm_apply_apply]
    apply congrArg rectangleFrame
    exact Prod.ext rfl (mul_zero _)
  have dD : D.toLinearMap.det = -1 := by
    change ((LinearMap.id (R := ℝ) (M := V)).prodMap ((-1:ℝ) • (LinearMap.id (R := ℝ) (M := ℝ)))).det = -1
    simp [LinearMap.det_prodMap]
  refine ⟨J,?_,?_,?_⟩
  · rw [← rectangle_rim]
    rintro _ ⟨z,_,rfl⟩
    exact allSheet z
  · rintro _ ⟨t,rfl⟩
    rw [← sheet_axial]
    exact allSheet _
  · have det := (LinearMap.det_conj D.toLinearMap rectangleFrame.linear).trans dD
    change J.linear.toLinearMap.det < 0
    exact (show J.linear.toLinearMap.det = -1 from det).trans_lt (by norm_num)

/-- The part of the model rectangle off an extended axial interval is
carried by a closed set disjoint from the unit marked diameter. -/
theorem rectangle_obstacle {l r : ℝ} (lo : -5 ≤ l) (left : l < -1)
    (right : 1 < r) (hi : r ≤ 3) :
    ∃ X : Set R3, IsClosed X ∧ Disjoint (axialPoint '' Icc (-1:ℝ) 1) X ∧
      modelRectangle ⊆ X ∪ axialPoint '' Icc l r := by
  let X : Set R3 := {x | x 1 ≤ l ∨ r ≤ x 1 ∨ 4 ≤ x 0}
  have co (i : Fin 3) : Continuous (fun x : R3 => x i) := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).continuous
  have hX : IsClosed X := (isClosed_le (co 1) (continuous_const (y := l))).union
    ((isClosed_le (continuous_const (y := r)) (co 1)).union (isClosed_le (continuous_const (y := (4:ℝ))) (co 0)))
  refine ⟨X,hX,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨s,hs,rfl⟩ (h | h | h)
    · exact left.not_ge (le_trans hs.1 h)
    · exact right.not_ge (le_trans h hs.2)
    · norm_num [axialPoint] at h
  · rintro x ⟨z,e⟩
    by_cases hit : x ∈ X
    · exact Or.inl hit
    · have yl : l < x 1 := lt_of_not_ge (fun h => hit (Or.inl h))
      have yr : x 1 < r := lt_of_not_ge (fun h => hit (Or.inr (Or.inl h)))
      have width : x 0 < 4 := lt_of_not_ge (fun h => hit (Or.inr (Or.inr h)))
      have y : |x 1+1| < 4 := abs_lt.mpr ⟨by linarith,by linarith⟩
      have x₀ : x 0 = 0 := by
        rcases e with ⟨h,_⟩ | ⟨_,h⟩
        · exact h.resolve_right width.ne
        · exact (y.ne h).elim
      refine Or.inr ⟨x 1,⟨yl.le,yr.le⟩,?_⟩
      ext i
      fin_cases i
      · exact x₀.symm
      · rfl
      · exact z.symm

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.LinkStraightening.Axis.SquareClock
