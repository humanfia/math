import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.BentRays

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function AffineMap Metric LeanEval.KnotTheory

noncomputable section

structure EndCap (δ : ℝ) where
  pole : ℝ
  sign : pole = -1 ∨ pole = 1
  level : ℝ
  near : 1-2*δ < pole*level ∧ pole*level < 1-δ

namespace EndCap

variable {δ : ℝ} (E : EndCap δ)

def far : ℝ := E.pole*(1+3*δ)
def height (t : ℝ) : ℝ := (1-t)*E.far+t*E.level
def polarTime : ℝ := (E.pole-E.far)/(E.level-E.far)

theorem sign_sq : E.pole*E.pole=1 := by rcases E.sign with s|s <;> rw [s] <;> norm_num
theorem far_radial : E.pole*E.far=1+3*δ := by rw [far,← mul_assoc,E.sign_sq,one_mul]
theorem height_radial (t : ℝ) : E.pole * E.height t = (1-t)*(1+3*δ)+t*(E.pole*E.level) := by
  rw [← E.far_radial,height]; ring

theorem different (dp : 0 < δ) : E.level ≠ E.far := by
  intro eq
  have h := E.near.2
  rw [eq,E.far_radial] at h
  linarith

theorem height_decreases (dp : 0 < δ) : StrictAnti (fun t => E.pole*E.height t) := by
  intro s t st
  change E.pole*E.height t < E.pole*E.height s
  rw [E.height_radial,E.height_radial]
  nlinarith [mul_pos (sub_pos.mpr st) (show 0 < 1+3*δ-E.pole*E.level by linarith [E.near.2])]

theorem at_pole (dp : 0 < δ) : E.height E.polarTime = E.pole := by
  rw [polarTime,height]
  field_simp [sub_ne_zero.mpr (E.different dp)]
  ring

theorem time_bounds (dp : 0 < δ) : E.polarTime ∈ Ioo (1/2:ℝ) (4/5) := by
  have half : 1 < E.pole*E.height (1/2) := by rw [E.height_radial]; linarith [E.near.1]
  have fourths : E.pole*E.height (4/5) < 1 := by rw [E.height_radial]; linarith [E.near.2]
  have eq : E.pole*E.height E.polarTime = 1 := by rw [E.at_pole dp,E.sign_sq]
  exact ⟨lt_of_not_ge (fun h => (eq.trans_lt half).not_ge ((E.height_decreases dp).antitone h)),
    lt_of_not_ge (fun h => (fourths.trans_eq eq.symm).not_ge ((E.height_decreases dp).antitone h))⟩

theorem height_one : E.height 1 = E.level := by simp [height]
theorem height_zero : E.height 0 = E.far := by simp [height]

theorem cap_side (dp : 0 < δ) {t : ℝ} (ht : t ≤ 1) : E.pole*E.level ≤ E.pole*E.height t := by
  rw [← E.height_one]
  exact (E.height_decreases dp).antitone ht

theorem abs_height (dp : 0 < δ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |E.height t - E.pole| ≤ 3*δ := by
  have low := E.cap_side dp ht.2
  have up := (E.height_decreases dp).antitone ht.1
  change E.pole*E.height t ≤ E.pole*E.height 0 at up
  rw [E.height_zero,E.far_radial] at up
  have lo := E.near.1
  rcases E.sign with hs|hs <;> rw [hs] at low up lo ⊢ <;> rw [abs_le] <;> constructor <;> linarith

/-- The entire bent cap, including the cone tip, lies in the pole
neighborhood where the original chart already has finite affine formulas. -/
theorem bent_in_ball (dp : 0 < δ) {a b z : R3}
    (aa : a ∈ thinBox δ) (bb : b ∈ thinBox δ) (zz : z ∈ thinBox δ) (zl : z 1 = E.level)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    capShear a b E.far E.level (capSlope a b) (lineMap (capTip b E.far) z t)
      ∈ ball (point 0 E.pole 0) (4*δ) := by
  let x := lineMap (capTip b E.far) z t
  let K := capSlope a b
  let y := capShear a b E.far E.level K x
  have time : depth E.far E.level x = t := ray_time b (E.different dp) zl t
  have val : x 1 = E.height t := (ray_coord b z E.far t 1).trans (by rw [zl]; rfl)
  have tpos := ht.1
  have spos := sub_nonneg.mpr ht.2
  have transverse {u v M : ℝ} (ub : |u| ≤ M) (vb : |v| ≤ M) : |(1-t)*u+t*v| ≤ M := by
    calc
      |(1-t)*u+t*v| ≤ |(1-t)*u|+|t*v| := abs_add_le ..
      _ = (1-t)*|u| + t*|v| := by rw [abs_mul,abs_mul,abs_of_nonneg spos,abs_of_nonneg tpos]
      _ ≤ (1-t)*M+t*M := add_le_add (mul_le_mul_of_nonneg_left ub spos) (mul_le_mul_of_nonneg_left vb tpos)
      _ = M := by ring
  have pos0 (v : R3) (hx : v ∈ thinBox δ) : |v 0| ≤ 3*(δ/32) := by rw [abs_of_pos hx.1]; exact hx.2.1.le
  have x0 : |x 0| ≤ 3*(δ/32) := (ray_coord b z E.far t 0) ▸ transverse (pos0 b bb) (pos0 z zz)
  have x2 : |x 2| ≤ 2*(δ/32) := (ray_coord b z E.far t 2) ▸ transverse bb.2.2.1.le zz.2.2.1.le
  have gate : 0 ≤ capGate (b 0) K (x 0) := le_max_left .. 
  have off := offset_nonneg ht aa.1.le bb.1.le
  have ym : |y 0| ≤ 6*(δ/32) := by
    change |x 0-min (travelOffset _ _ (depth E.far E.level x)) _| ≤ _
    rw [time]
    have dif := abs_sub (x 0) (min (travelOffset (a 0) (b 0) t) (capGate (b 0) K (x 0)))
    rw [abs_of_nonneg (le_min off gate)] at dif
    have upper := (min_le_left (travelOffset (a 0) (b 0) t) (capGate (b 0) K (x 0))).trans
      ((le_abs_self _).trans (offset_bounds ht (pos0 a aa) (pos0 b bb)))
    linarith
  have zm : |y 2| ≤ 4*(δ/32) := by
    change |x 2-clamp _ (travelOffset _ _ (depth E.far E.level x))| ≤ _
    rw [time]
    have dif := abs_sub (x 2) (clamp (capGate (b 0) K (x 0)) (travelOffset (a 2) (b 2) t))
    have upper := (abs_clamp_le (s := travelOffset (a 2) (b 2) t) gate).trans
      (offset_bounds ht aa.2.2.1.le bb.2.2.1.le)
    linarith
  change dist y (point 0 E.pole 0) < _
  rw [dist_eq_norm]
  have n := norm_le_coordinates (y-point 0 E.pole 0)
  change _ ≤ |y 0-0| + |x 1-E.pole| + |y 2-0| at n
  rw [sub_zero,sub_zero,val] at n
  change ‖y-point 0 E.pole 0‖ < 4*δ
  linarith only [n,ym,zm,E.abs_height dp ht,dp]

end EndCap
end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
