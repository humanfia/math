import Submission.Obl.Clifford__gaussianProfile.Action

/-! # A test in a moving tangent direction -/
open Set Filter CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordAngular.Affine (grad_eval dot_add)
open Submission.Obl.Clifford__interiorJetBounds.Frame (dot_comm)
open Submission.Obl.Clifford__displacementSpatialBounds.Flow (metric metric_apply metric_ell denom_pos)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Curvature

variable {u f K : Fun} {x w v : X}

def row (u K : Fun) (w v : X) (y : X) :=
  dir w (dir v u) y + (-dot w v) * K y + (-1) * (dir w u y * (dir v u y * K y))

def gap (u : Fun) (x w : X) (y : X) := dir w u y + (-1) * dir w u x

def test (u K : Fun) (x w : X) (y : X) :=
  let v := grad u x
  let d := denom u x
  row u K w w y + (-2/d) * (gap u x w y * row u K v w y) +
    (1/d^2) * (gap u x w y * (gap u x w y * row u K v v y))

theorem row_sm (hu : Smooth u x) (hk : ContDiffAt ℝ ∞ K x) (w v : X) :
    ContDiffAt ℝ ∞ (row u K w v) x :=
  (((hu.d v).d w).atPt.add (contDiffAt_const.mul hk)).add
    (contDiffAt_const.mul ((hu.d w).atPt.mul ((hu.d v).atPt.mul hk)))

theorem row_eq (hu : Smooth u x) (K : Fun) (w v : X) :
    row u K w v x = J u x (K x) w v := by
  rw [row,dir_dir hu.atPt,J,first,dd]
  ring

theorem gap_sm (hu : Smooth u x) (w : X) : ContDiffAt ℝ ∞ (gap u x w) x :=
  (hu.d w).atPt.add contDiffAt_const

theorem gap_zero (u : Fun) (x w : X) : gap u x w x = 0 := by simp [gap]

theorem test_sm (hu : Smooth u x) (hk : ContDiffAt ℝ ∞ K x) (w : X) :
    ContDiffAt ℝ ∞ (test u K x w) x :=
  ((row_sm hu hk w w).add
    (contDiffAt_const.mul ((gap_sm hu w).mul (row_sm hu hk _ _)))).add
    (contDiffAt_const.mul ((gap_sm hu w).mul ((gap_sm hu w).mul (row_sm hu hk _ _))))

theorem test_eq (hu : Smooth u v) (K : Fun) (x w : X) :
    test u K x w v = J u v (K v)
      (w + (-gap u x w v / denom u x) • grad u x)
      (w + (-gap u x w v / denom u x) • grad u x) := by
  simp only [test,row_eq hu,expand_J hu]
  rw [show J u v (K v) (grad u x) w = J u v (K v) w (grad u x) by
    rw [J,J,hu.symm,first,first,dot_comm]; ring]
  ring

theorem lin_gap (hu : Minimal u x) (hk : Principal u x w (K x))
    (hf : ContDiffAt ℝ ∞ f x) :
    lin u (fun y => gap u x w y * f y) x = 2 * (K x) * denom u x * dir w f x := by
  have hz : lin u (gap u x w) x = 0 := by
    unfold gap
    rw [lin_add u (hu.1.d w).atPt (contDiffAt_const (c := dir w u x)),lin_const,hu.first]
    ring
  have hc : pairing u x (gap u x w) f = pairing u x (dir w u) f := by
    unfold pairing gap
    rw [fderiv_add_const]
  rw [lin_mul u (gap_sm hu.1 w) hf,gap_zero,hz,hc,hk.cross_dir hu.1]
  ring

theorem dir_gap (hu : Smooth u x) (w : X) (hf : ContDiffAt ℝ ∞ f x) :
    dir w (fun y => gap u x w y * f y) x = f x * dd u x w w := by
  rw [dir,fderiv_fun_mul ((gap_sm hu w).differentiableAt (by simp))
    (hf.differentiableAt (by simp)),gap_zero,zero_smul,zero_add,smul_apply,smul_eq_mul]
  unfold gap
  rw [fderiv_add_const,hu.hess]

theorem d_row (hu : Smooth u x) (hk : ContDiffAt ℝ ∞ K x) (w v : X) :
    dir w (row u K v w) x = dd (dir w u) x w v -
    first u x v w * dir w K x - K x * (dir v u x * dd u x w w +
      dd u x w v * dir w u x) := by
  have hv := (hu.d v).atPt.differentiableAt (by simp)
  have hw := (hu.d w).atPt.differentiableAt (by simp)
  have hK := hk.differentiableAt (by simp)
  have hd := ((hu.d w).d v).atPt.differentiableAt (by simp)
  unfold row
  rw [dir,fderiv_fun_add (hd.fun_add (hK.const_mul _))
    ((hv.fun_mul (hw.fun_mul hK)).const_mul _),fderiv_fun_add hd (hK.const_mul _),
    fderiv_const_mul hK,fderiv_const_mul (hv.fun_mul (hw.fun_mul hK)),
    fderiv_fun_mul hv (hw.fun_mul hK),fderiv_fun_mul hw hK]
  simp only [add_apply,smul_apply,smul_eq_mul,(hu.d w).hess,hu.hess]
  simp only [first,dir]
  ring

theorem lin_row (hu : Minimal u x) (hk : ContDiffAt ℝ ∞ K x) (h : Principal u x w (K x)) :
    lin u (row u K w w) x =
    lin u (dir w (dir w u)) x - first u x w w * lin u K x -
    2 * K x * denom u x * (K x * dd u x w w + 2 * dir w u x * dir w K x) := by
  have hw := (hu.1.d w).atPt
  have hd := ((hu.1.d w).d w).atPt
  have hf := hw.mul hk
  unfold row
  rw [lin_add u (hd.add (contDiffAt_const.mul hk)) (hw.mul hf),
    lin_add u hd hk,lin_mul u hw hf,hu.first,lin_mul u hw hk,hu.first,
    h.cross_dir hu.1,h.cross_dir hu.1]
  rw [first,show dir w (fun y => dir w u y * K y) x = fderiv ℝ (fun y => dir w u y * K y) x w from rfl,
    fderiv_fun_mul (hw.differentiableAt (by simp)) (hk.differentiableAt (by simp))]
  simp only [add_apply,smul_apply,smul_eq_mul,hu.1.hess]
  unfold dir
  ring

set_option maxHeartbeats 500000 in
theorem lin_test (hu : Minimal u x) (hk : ContDiffAt ℝ ∞ K x) (h : Principal u x w (K x)) :
    lin u (test u K x w) x = -(first u x w w) * lin u K x := by
  let v := grad u x
  have hg := gap_sm hu.1 w
  have ha := row_sm hu.1 hk w w
  have hb := row_sm hu.1 hk v w
  have hc := row_sm hu.1 hk v v
  have hm : first u x v w = dir w u x * denom u x := by
    rw [← first_g,first,first,dot_comm]
    unfold v
    ring
  have hv : dir v u x = denom u x - 1 := by rw [denom,add_sub_cancel_left]; rfl
  have hr : row u K v v x = denom u x * lap u x - K x * ((denom u x - 1) * denom u x) := by
    rw [row_eq hu.1,J,first_gg,← hu.trace]
    rfl
  change lin u (fun y => row u K w w y + (-2/denom u x) * (gap u x w y * row u K v w y) +
      (1/denom u x^2) * (gap u x w y * (gap u x w y * row u K v v y))) x = _
  rw [lin_add u (ha.add (contDiffAt_const.mul (hg.mul hb))) (hg.mul (hg.mul hc)),
    lin_add u ha (hg.mul hb),lin_gap hu h hb,lin_gap hu h (hg.mul hc),
    dir_gap hu.1 w hc,d_row hu.1 hk,lin_row hu hk h,h.second hu,hr,h w,hm,hv]
  unfold v
  rw [(hu.1.d w).symm w (grad u x)]
  have hd := denom_pos' u x
  field_simp
  ring

theorem no_touch (hu : Minimal u x) (hk : ContDiffAt ℝ ∞ K x) (hw : w ≠ 0)
    (hl : lin u K x < 0)
    (he : J u x (K x) w w = 0) (hm : ∀ᶠ y in 𝓝 x, ∀ v, J u y (K y) v v ≤ 0) : False := by
  have h := principal hu.1 he hm.self_of_nhds
  have hmax : IsLocalMax (test u K x w) x := by
    have ht : test u K x w x = 0 := by
      simpa [gap_zero] using (test_eq hu.1 K x w).trans (by simpa [gap_zero] using he)
    refine show ∀ᶠ y in 𝓝 x, test u K x w y ≤ test u K x w x from ?_
    filter_upwards [hm,hu.1.eventually_nhds] with y hy hs
    rw [ht,test_eq hs]
    exact hy _
  have hh := lin_max u (test_sm hu.1 hk w) hmax
  rw [lin_test hu hk h] at hh
  exact hh.not_gt (mul_pos_of_neg_of_neg (neg_lt_zero.mpr (first_pos _ _ hw)) hl)

theorem no_peak (hu : Minimal u x) (hw : w ≠ 0) {a b : ℝ}
    (hb : 0 < b) (ha : 0 < a - b * power u x)
    (he : J u x (a - b * power u x) w w = 0)
    (hm : ∀ᶠ y in 𝓝 x, ∀ v, J u y (a - b * power u y) v v ≤ 0) : False := by
  have hd : dd u x w w ≠ 0 :=
    (sub_eq_zero.mp he).trans_ne (mul_pos ha (first_pos u x hw)).ne'
  refine no_touch (K := fun y => a + (-b) * power u y) hu
    (contDiffAt_const.add (contDiffAt_const.mul (power_sm hu.1))) hw ?_
    (by simpa [sub_eq_add_neg] using he) (by simpa [sub_eq_add_neg] using hm)
  rw [lin_add u contDiffAt_const (power_sm hu.1),lin_const,zero_add]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hb) (slope_strict hu hd)

end Submission.Obl.Clifford__gaussianProfile.Curvature
