import Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion.SaddleBox

namespace Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion

open Submission.Lib.RibbonSurface LeanEval.KnotTheory Set Function Filter Metric
open scoped ContDiff Topology

/-- A one-parameter change of coordinates preserving both branches of the
saddle and its signed-square height. -/
noncomputable def tiltMap (k : ℝ) (z : Plane) : Plane :=
  (Real.sqrt (1+k^2)*z.1 + k*z.2, k*z.1 + Real.sqrt (1+k^2)*z.2)

theorem tiltMap_smooth (k : ℝ) : ContDiff ℝ ∞ (tiltMap k) := by
  unfold tiltMap
  fun_prop

@[simp] theorem tiltMap_center (k : ℝ) : tiltMap k 0 = 0 := by simp [tiltMap]

theorem tiltMap_inverse (k : ℝ) (z : Plane) : tiltMap (-k) (tiltMap k z) = z := by
  have h := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity)
  apply Prod.ext <;> simp only [tiltMap,neg_sq]
  · linear_combination z.1*h
  · linear_combination z.2*h

theorem tiltMap_height (k : ℝ) (z : Plane) : saddleHeight (tiltMap k z) = saddleHeight z := by
  have h := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity)
  unfold saddleHeight tiltMap
  dsimp only
  linear_combination (z.2^2-z.1^2)*h

theorem tiltMap_maps {R k : ℝ} (_hR : 0 < R) (hk : |k| ≤ 1) :
    MapsTo (tiltMap k) (closedBall (0:Plane) (R/4)) (closedBall 0 R) := by
  intro z hz
  have h := Real.sq_sqrt (show 0 ≤ 1+k^2 by positivity)
  have k₂ : k^2 ≤ 1 := by
    rcases abs_le.mp hk with ⟨l,u⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-k) (by linarith : 0 ≤ 1+k)]
  have hc : |Real.sqrt (1+k^2)| ≤ 2 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith
  rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs] at hz ⊢
  have term {a v : ℝ} (ha : |a| ≤ 2) (hv : |v| ≤ R/4) : |a*v| ≤ 2*(R/4) := by
    rw [abs_mul]
    gcongr
  constructor
  · exact (abs_add_le ..).trans ((add_le_add (term hc hz.1) (term (hk.trans (by norm_num)) hz.2)).trans (by linarith))
  · exact (abs_add_le ..).trans ((add_le_add (term (hk.trans (by norm_num)) hz.1) (term hc hz.2)).trans (by linarith))

namespace SaddleBox

variable {D : Set Plane} {F : Plane → R3 × ℝ} {p : Plane}

/-- Tilt the handle core while retaining a fixed fraction of the box size. -/
noncomputable def tilt (B : SaddleBox D F p) (k : ℝ) (hk : |k| ≤ 1) : SaddleBox D F p where
  patch := B.patch
  coord := tiltMap (-k) ∘ B.coord
  point := B.point ∘ tiltMap k
  sCoord := (tiltMap_smooth _).comp B.sCoord
  sPoint := B.sPoint.comp (tiltMap_smooth _)
  coord_center := by simp [B.coord_center]
  point_center := by simp [B.point_center]
  U := B.U
  openU := B.openU
  center := B.center
  inDomain := B.inDomain
  inPatch := B.inPatch
  positive := B.positive
  equation := by simpa only [comp_apply,tiltMap_height] using B.equation
  left := by
    intro x hx
    have e := tiltMap_inverse (-k) (B.coord x)
    simp only [comp_apply,neg_neg] at e ⊢
    rw [e,B.left hx]
  size := B.size/4
  size_pos := by linarith [B.size_pos]
  maps := B.maps.comp (tiltMap_maps B.size_pos hk)
  right := by
    intro z hz
    change tiltMap (-k) (B.coord (B.point (tiltMap k z))) = z
    rw [B.right (tiltMap_maps B.size_pos hk hz),tiltMap_inverse]

/-- The two feet can avoid any prescribed finite subset of the parameter
plane. The untilted coordinates of a foot have first component ±ka. -/
theorem exists_tilt_avoiding (B : SaddleBox D F p) {a : ℝ} (ha : 0 < a)
    (fits : a < B.size/4) {E : Set Plane} (fin : E.Finite) :
    ∃ (k : ℝ) (hk : |k| ≤ 1), (B.tilt k hk).point (0,a) ∉ E ∧
      (B.tilt k hk).point (0,-a) ∉ E := by
  let bad (v : ℝ) := (fun x : Plane => (B.coord x).1/v) '' E
  have finite := (fin.image (fun x => (B.coord x).1/a)).union (fin.image (fun x => (B.coord x).1/(-a)))
  obtain ⟨k,hk,good⟩ := (Ioo_infinite (by norm_num : (-1:ℝ) < 1)).sdiff finite |>.nonempty
  have bound : |k| ≤ 1 := abs_le.mpr ⟨hk.1.le,hk.2.le⟩
  have avoids (v : ℝ) (hv : |v| = a) (hv' : v ≠ 0) (avoid : k ∉ bad v) :
      (B.tilt k bound).point (0,v) ∉ E := by
    intro he
    apply avoid
    have mem : ((0,v):Plane) ∈ closedBall 0 (B.size/4) := by
      rw [mem_closedBall_zero_iff,Prod.norm_def,max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,hv,abs_zero]
      exact ⟨ha.le.trans fits.le,fits.le⟩
    refine ⟨_,he,?_⟩
    change (B.coord (B.point (tiltMap k (0,v)))).1/v = k
    rw [B.right (tiltMap_maps B.size_pos bound mem)]
    simp [tiltMap,hv']
  exact ⟨k,bound,avoids a (abs_of_pos ha) ha.ne' (fun h => good (Or.inl h)),
    avoids (-a) (by simp [abs_of_pos ha]) (neg_ne_zero.mpr ha.ne') (fun h => good (Or.inr h))⟩

end SaddleBox
end Submission.Obl.Piccirillo__crossSaddleWithRibbonImmersion
