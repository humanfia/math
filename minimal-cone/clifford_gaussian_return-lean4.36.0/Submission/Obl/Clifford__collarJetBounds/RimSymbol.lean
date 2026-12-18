import Submission.Obl.Clifford__collarJetBounds.RimSymbol.Drift
import Submission.Obl.Clifford__interiorJetBounds.Frame

/-! # A regular quasilinear law near a rim zero -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordSamples
open Submission.Lib.CliffordElliptic
open Submission.Lib.CliffordJacobi (dir dir_dir timeDir space regular_near)
open Submission.Lib.CliffordRimJets (component)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimSymbol
open Submission.Lib
variable {H w : Profile} {b : Move} {δ l t : ℝ} {p o : Point} {z : Args}
  {D : Dual Point} {F : Point →L[ℝ] Point} {c : Point}

theorem point_base (h : Patch H b o 0) (hz : H o = 0) (t : ℝ) :
    point b (o,0,t,0) = o := by
  have he := h.start
  rw [hz] at he
  change b (o,-0) = o
  rwa [neg_zero]

theorem slope_base (h : Patch H b o 0) (hz : H o = 0) (t : ℝ) :
    slope H b (o,0,t,0) = fderiv ℝ H o := by
  have he : G H b (o,0,t,0) = H := by
    funext y
    delta G graph affine
    simp
  rw [slope,he,point_base h hz]

theorem fiber_derivatives (h : Patch H b o 0) (hb : Fiber H δ o b)
    (hz : H o = 0) (t : ℝ) :
    fderiv ℝ H o (vec H b (o,0,t,0)) = 1 ∧
      ∀ v : Point, jac H b (o,0,t,0) v + fderiv ℝ H o v • vec H b (o,0,t,0) = v := by
  let a : Args := (o,0,t,0)
  have ha : At H b a := h
  have hv : HasDerivAt (alongMap b a) (vec H b a) (H o) :=
    ((along_smooth ha).differentiableAt (by simp)).hasDerivAt
  have h₀ : alongMap b a (H o) = o := h.start
  have hd := (h.base.differentiableAt (by simp)).hasFDerivAt
  have h₁ : fderiv ℝ H o (vec H b a) = 1 := by
    have hi : ContDiffAt ℝ ∞ H (alongMap b a (H o)) := by rw [h₀]; exact h.base
    have he := (hi.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (H o) hv
    have heq : id =ᶠ[𝓝 (H o)] H ∘ alongMap b a := by
      have hc : Tendsto (fun r => (o,r)) (𝓝 (H o)) (𝓝 (o,(0:ℝ))) := by
        rw [hz]
        exact continuousAt_const.prodMk_nhds continuousAt_id
      exact (hc.eventually hb.level).mono fun _ hx => hx.symm
    have hx := (he.congr_of_eventuallyEq heq).unique (hasDerivAt_id (H o))
    rwa [h₀] at hx
  refine ⟨h₁,?_⟩
  intro v
  have hd' := (h.along.differentiableAt (by simp)).hasFDerivAt
  have hj : jac H b a v = fderiv ℝ b (o,H o) (v,0) := by
    unfold a
    rw [jac,point_base h hz]
    have he := (hd'.comp o (hasFDerivAt_prodMk_left (𝕜 := ℝ) o (H o))).fderiv
    exact DFunLike.congr_fun he v
  have hc : vec H b a = fderiv ℝ b (o,H o) (0,1) :=
    hv.unique (hd'.comp_hasDerivAt (H o) ((hasDerivAt_const (H o) o).prodMk (hasDerivAt_id' _)))
  have he : id =ᶠ[𝓝 o] b ∘ (fun y => (y,H y)) := hb.self.mono fun _ hy => hy.symm
  have hd'' := (hd'.comp o ((hasFDerivAt_id _).prodMk hd)).congr_of_eventuallyEq he
  have hh : fderiv ℝ b (o,H o) (v,fderiv ℝ H o v) = v :=
    DFunLike.congr_fun (hd''.unique (hasFDerivAt_id ..)) v
  have hp : (v,fderiv ℝ H o v) = (v,0) + fderiv ℝ H o v • ((0,1) : Point × ℝ) := by
    simp [Prod.mk_add_mk]
  rw [hp,map_add,map_smul,← hj,← hc] at hh
  exact hh

theorem regular (hh : Admissible H) (he : Solves 0 H) (ho : o ∈ unitSection)
    (hz : H o = 0) (hb : Fiber H δ o b) : CliffordRim.Regular (law H b) o := by
  have hn := Submission.Obl.Clifford__interiorJetBounds.Frame.section_ne ho
  have hp := patch_near hh hn hz hb
  have h : Patch H b o 0 := hp.self_of_nhds
  constructor
  · intro t _
    have hc : ContinuousAt (fun y : Args => (y.1,y.2.2.2.1)) (o,0,t,0) := by fun_prop
    filter_upwards [hc.eventually hp] with z hq using coeff_smooth hq
  · intro t _ v hv
    obtain ⟨hd,hf⟩ := fiber_derivatives h hb hz t
    have ha : At H b (o,0,t,0) := h
    change 0 < ∑ i, ∑ j, A H b (o,0,t,0) (pair (some i) (some j)) * v i * v j
    delta A
    rw [point_base h hz,slope_base h hz]
    exact positive ho.1 (vec_height ha) hd hf v hv
  · intro t _
    have ha : At H b (o,0,t,0) := h
    change 0 < divided (slope H b (o,0,t,0)) (jac H b (o,0,t,0)) none
    rw [divided_eq _ (jac_height ha),slope_base h hz]
    have h₀ := hh.regular o ho.1 hn hz
    rw [dot_def] at h₀
    simp only [sq]
    exact h₀
  · exact fun t _ => inward hh h hz ho.1 t
  · have hc : ContinuousAt (fun y : Point => (y,(0:ℝ))) o := by fun_prop
    filter_upwards [hc.eventually hp] with y hy hys t _ using low_zero he hy hys t

theorem symbol (H : Profile) (hh : Admissible H) (he : Solves 0 H)
    (δ : ℝ) (_hd : 0 < δ) (o : Point) (ho : o ∈ unitSection)
    (_hs : o.2 = 0) (hz : H o = 0) (b : Move) (hb : Fiber H δ o b) :
    ∃ L : Law, CliffordRim.Regular L o ∧ Represents L H b o :=
  ⟨law H b,regular hh he ho hz hb,
    represents hh (Submission.Obl.Clifford__interiorJetBounds.Frame.section_ne ho) hz hb⟩

end Submission.Obl.Clifford__collarJetBounds.RimSymbol
