import Submission.Obl.Clifford__gaussianProfile.Rigidity

/-! # Scale and direction of weighted curvature -/
open Filter Set Metric CliffordGaussianReturn
open scoped Topology ContDiff
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordJets
open Submission.Obl.Clifford__displacementSpatialBounds.Flow
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

open Curvature

open Submission.Obl.Clifford__displacementMixedBounds.Parabolic (dx dx_cut)

def bend (i : X) (u : Field X) (p : Point) (w : X) := dd (graph i u p) p.1 w w
def weightDir (i : X) (C : ℝ) (u : Field X) (p : Point) :=
  width C (graph i u p) p.1
def excess (i : X) (C R : ℝ) (u : Field X) (z : Point × X) :=
  (R - ‖z.1‖) * bend i u z.1 z.2 / weightDir i C u z.1 z.2

variable {u : Field X} {C R M a : ℝ} {i : X} {o p : Point}

theorem weight_pos (hp : power (graph i u p) p.1 ≤ C-1) {w : X} (hw : w ≠ 0) :
    0 < weightDir i C u p w :=
  mul_pos (by linarith : 0 < C - power (graph i u p) p.1) (first_pos _ _ hw)

theorem w_nonneg (hp : power (graph i u p) p.1 ≤ C-1) (w : X) :
    0 ≤ weightDir i C u p w :=
  mul_nonneg (by linarith : 0 ≤ C - power (graph i u p) p.1)
    (add_nonneg (dot_nonneg _) (mul_self_nonneg _))

theorem zoom_D (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : Point) (i : X) :
    fderiv ℝ (graph i (zoom o a u) p) p.1 =
      fderiv ℝ (graph i u (shrink o a p)) (shrink o a p).1 := by
  rw [graph_D (zoom_sm hu o a),graph_D hu,dx_zoom hu ha]
  rfl

theorem zoom_power (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : Point) (i : X) :
    power (graph i (zoom o a u) p) p.1 = power (graph i u (shrink o a p)) (shrink o a p).1 := by
  simp only [power,dir,zoom_D hu ha]

theorem zoom_weight (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : Point) (i : X) (C : ℝ)
    (w : X) : weightDir i C (zoom o a u) p w = weightDir i C u (shrink o a p) w := by
  simp only [weightDir,width,first,dir,zoom_D hu ha,zoom_power hu ha]

theorem zoom_bend (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : Point) (i : X) (w : X) :
    bend i (zoom o a u) p w = a * bend i u (shrink o a p) w := by
  rw [bend,bend,graph_dd (zoom_sm hu o a),graph_dd hu,dd_zoom hu ha]
  rfl

theorem zoom_minimal (hu : ContDiff ℝ ∞ u) (ha : 0 < a) (o p : Point) (i : X) :
    minimal (graph i (zoom o a u) p) p.1 =
    a * minimal (graph i u (shrink o a p)) (shrink o a p).1 := by
  rw [minimal_eq,minimal_eq,graph_dd (zoom_sm hu o a),graph_dd hu,
    dd_zoom hu ha,map_smul,smul_eq_mul]
  have he : grad (graph i (zoom o a u) p) p.1 = grad (graph i u (shrink o a p)) (shrink o a p).1 := by
    ext j
    simp only [grad,zoom_D hu ha]
  simp only [denom,pair,he,zoom_D hu ha]
  ring

theorem excess_cont (hu : ContDiff ℝ ∞ u)
    (hp : ∀ p ∈ box X R, power (graph i u p) p.1 ≤ C-1) :
    ContinuousOn (excess i C R u) (box X R ×ˢ sphere (0:X) 1) := by
  let g := dx (fun _ : Unit => u) ()
  have hg : ContDiff ℝ ∞ g := (hu.fderiv_right (by simp)).clm_comp contDiff_const
  have hcut (s : ℝ) : cut g s = fderiv ℝ (cut u s) := by
    funext x
    exact dx_cut (u := fun _ : Unit => u) () (x,s) hu.contDiffAt
  have hD : Continuous (fun p : Point => fderiv ℝ (graph i u p) p.1) := by
    have he : (fun p : Point => fderiv ℝ (graph i u p) p.1) =
        fun p => g p + project i := by
      funext p
      rw [graph_D hu,← hcut]
      rfl
    rw [he]
    exact hg.continuous.add continuous_const
  have hH : Continuous (fun p : Point => dd (graph i u p) p.1) := by
    have he : (fun p : Point => dd (graph i u p) p.1) = dx (fun _ : Unit => g) () := by
      funext p
      rw [graph_dd hu,dd,← hcut]
      exact (dx_cut (u := fun _ : Unit => g) () p hg.contDiffAt).symm
    rw [he]
    exact ((hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const).continuous
  have hc : Continuous (fun z : Point × X => weightDir i C u z.1 z.2) := by
    have hg' : Continuous (fun z : Point × X => dir z.2 (graph i u z.1) z.1.1) :=
      (hD.comp continuous_fst).clm_apply continuous_snd
    have ht : Continuous (fun p : Point => power (graph i u p) p.1) :=
      continuous_finsetSum _ fun j _ =>
        (hD.clm_apply continuous_const).mul (hD.clm_apply continuous_const)
    exact (continuous_const.sub (ht.comp continuous_fst)).mul
      (Continuous.add (f := fun z : Point × X => dot z.2 z.2) (by unfold dot; fun_prop)
        (hg'.mul hg'))
  have hb : Continuous (fun z : Point × X => bend i u z.1 z.2) :=
    ((hH.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  refine (((continuous_const.sub continuous_fst.norm).mul hb).continuousOn).div
    hc.continuousOn (fun z hz => (weight_pos (hp z.1 hz.1) ?_).ne')
  intro he
  have hn : ‖z.2‖ = 1 := by simpa [mem_sphere] using hz.2
  simp [he] at hn

def Controls (i : X) (C R M : ℝ) (u : Field X) :=
  ∀ p ∈ box X R, ∀ w : X, (R-‖p‖)*bend i u p w ≤ M*weightDir i C u p w

theorem sphere_bound (h : ∀ w : X, ‖w‖ = 1 →
    (R-‖p‖)*bend i u p w ≤ M*weightDir i C u p w) (v : X) :
    (R-‖p‖)*bend i u p v ≤ M*weightDir i C u p v := by
  by_cases hv : v = 0
  · simp [hv,bend,weightDir,width,first,dot,dir]
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have h₁ : bend i u p (r • v) = r^2 * bend i u p v := by
    simp only [bend,map_smul,smul_apply,smul_eq_mul]
    ring
  have h₂ : weightDir i C u p (r • v) = r^2 * weightDir i C u p v := by
    simp only [weightDir,width,first,dir,map_smul,dot_left,dot_right,smul_eq_mul]
    ring
  have hh := h (r • v) (by rw [norm_smul,Real.norm_of_nonneg hr.le]; exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv))
  rw [h₁,h₂] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
  linarith only [hh]

theorem best (hu : ContDiff ℝ ∞ u) (hR : 0 < R)
    (hp : ∀ p ∈ box X R, power (graph i u p) p.1 ≤ C-1) :
    ∃ M : ℝ, Controls i C R M u ∧ ∃ o ∈ box X R, ∃ w : X, ‖w‖ = 1 ∧
      M * weightDir i C u o w = (R-‖o‖)*bend i u o w := by
  have hk : IsCompact (box X R) := (isCompact_closedBall ..).prod isCompact_Icc
  have hv : (axis 0 : X) ∈ sphere (0:X) 1 := by simp [axis,Pi.norm_single]
  obtain ⟨⟨o,w⟩,⟨ho,hw⟩,he⟩ := (hk.prod (isCompact_sphere 0 1)).exists_isMaxOn
    ⟨(0,axis 0),box_zero X hR.le,hv⟩ (excess_cont hu hp)
  refine ⟨excess i C R u (o,w),fun p hp' => sphere_bound (fun v hv' => ?_),
    o,ho,w,by simpa [mem_sphere] using hw,?_⟩
  · have hn : v ≠ 0 := by rintro rfl; simp at hv'
    have hev := he (show (p,v) ∈ box X R ×ˢ sphere (0:X) 1 from ⟨hp',by simpa [mem_sphere] using hv'⟩)
    change (R-‖p‖)*bend i u p v / weightDir i C u p v ≤ excess i C R u (o,w) at hev
    exact (div_le_iff₀ (weight_pos (hp p hp') hn)).mp hev
  · have hn : w ≠ 0 := by rintro rfl; simp at hw
    exact div_mul_cancel₀ _ (weight_pos (hp o ho) hn).ne'

end Submission.Obl.Clifford__gaussianProfile.Regularity
