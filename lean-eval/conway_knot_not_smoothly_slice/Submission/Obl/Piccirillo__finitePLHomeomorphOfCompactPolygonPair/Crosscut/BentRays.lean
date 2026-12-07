import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.CapShear
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut.PolarBox

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut

open Set Function AffineMap Metric LeanEval.KnotTheory

noncomputable section

def capTip (b : R3) (d : ℝ) : R3 := point (b 0) d (b 2)

def capSlope (a b : R3) : ℝ := 2 / (b 0 - a 0)

theorem capSlope_pos {a b : R3} (order : a 0 < b 0) : 0 < capSlope a b :=
  div_pos (by norm_num) (sub_pos.mpr order)

theorem ray_coord (b z : R3) (d t : ℝ) (i : Fin 3) :
    lineMap (capTip b d) z t i = (1-t)*(capTip b d i) + t*z i := by
  rw [lineMap_apply_module]
  rfl

theorem ray_time (b : R3) {l d : ℝ} (dl : l ≠ d) {z : R3} (hz : z 1 = l) (t : ℝ) :
    depth d l (lineMap (capTip b d) z t) = t := by
  rw [depth_apply,ray_coord,hz]
  change ((1-t)*d+t*l-d)/(l-d)=t
  field_simp
  ring

theorem clamp_eq {g s : ℝ} (hs : |s| ≤ g) : clamp g s = s := by
  rw [clamp,min_eq_right (abs_le.mp hs).2,max_eq_right (abs_le.mp hs).1]

theorem bent_outer_ray (a b : R3) {l d : ℝ} (dl : l ≠ d) (hb : b 1 = l)
    (ha₀ : 0 ≤ a 0) (hb₀ : 0 ≤ b 0) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    capShear a b d l (capSlope a b) (lineMap (capTip b d) b t) = point (b 0) ((1-t)*d+t*l) (b 2) := by
  let x := lineMap (capTip b d) b t
  have x0 : x 0 = b 0 := (ray_coord b b d t 0).trans (by change (1-t)*b 0+t*b 0=b 0; ring)
  have x2 : x 2 = b 2 := (ray_coord b b d t 2).trans (by change (1-t)*b 2+t*b 2=b 2; ring)
  have gap : capGate (b 0) (capSlope a b) (x 0) = 0 := by simp [x0,capGate]
  have time : depth d l x = t := ray_time b dl hb t
  have cap (z : ℝ) : clamp 0 z = 0 := by simp [clamp]
  ext i
  fin_cases i
  · change x 0 - min (travelOffset _ _ (depth d l x)) _ = b 0
    rw [gap,time,min_eq_right (offset_nonneg ht ha₀ hb₀),x0,sub_zero]
  · exact (ray_coord b b d t 1).trans (by rw [hb]; rfl)
  · change x 2 - clamp _ _ = b 2
    rw [gap,cap,x2,sub_zero]

/-- Between half-depth and the original connector, the inner generator
has a straight axial interval followed by a straight segment to its
original endpoint. The outer generator stays at its own transverse point. -/
theorem bent_inner_ray {a b : R3} {l d : ℝ} (dl : l ≠ d) (ha : a 1 = l)
    (order : a 0 < b 0) (bounds : ∀ i ∈ ({0,2} : Set (Fin 3)), |a i| ≤ 1 ∧ |b i| ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (1/2:ℝ) 1) :
    capShear a b d l (capSlope a b) (lineMap (capTip b d) a t) =
      point (travel t * a 0) ((1-t)*d+t*l) (travel t*a 2) := by
  let x := lineMap (capTip b d) a t
  have x0 : x 0 = (1-t)*b 0+t*a 0 := ray_coord b a d t 0
  have x2 : x 2 = (1-t)*b 2+t*a 2 := ray_coord b a d t 2
  have time : depth d l x = t := ray_time b dl ha t
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have gate : 1 ≤ capGate (b 0) (capSlope a b) (x 0) := by
    have calcSlope : capSlope a b * (b 0-x 0) = 2*t := by
      rw [capSlope,x0]; field_simp [sub_ne_zero.mpr order.ne']; ring
    exact (show 1 ≤ 2*t by linarith [ht.1]).trans (calcSlope ▸ le_max_right 0 (capSlope a b * (b 0-x 0)))
  have b0 := bounds 0 (by simp)
  have b2 := bounds 2 (by simp)
  have off0 := (le_abs_self _).trans ((offset_bounds ht' b0.1 b0.2).trans gate)
  have off2 := (offset_bounds ht' b2.1 b2.2).trans gate
  ext i
  fin_cases i
  · change x 0 - min (travelOffset _ _ (depth d l x)) _ = travel t * a 0
    rw [time,min_eq_left off0,x0,travelOffset]; ring
  · exact (ray_coord b a d t 1).trans (by rw [ha]; rfl)
  · change x 2 - clamp _ (travelOffset _ _ (depth d l x)) = travel t * a 2
    rw [time,clamp_eq off2,x2,travelOffset]; ring

theorem thin_transverse {δ : ℝ} {x : R3} (small : δ ≤ 1/8) (hx : x ∈ thinBox δ) :
    ∀ i ∈ ({0,2} : Set (Fin 3)), |x i| ≤ 1 := by
  rintro i (rfl|rfl)
  · rw [abs_of_pos hx.1]; linarith [hx.2.1]
  · linarith [hx.2.2.1]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Crosscut
