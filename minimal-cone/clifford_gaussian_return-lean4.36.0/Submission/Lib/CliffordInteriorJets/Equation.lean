import Submission.Lib.CliffordInteriorJets.Chain

/-! # The prescribed equation as a quasilinear equation for the graph -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordStationary
open Submission.Lib.CliffordGraph Submission.Lib.CliffordAngular
open Submission.Lib.CliffordAngular.Angular
open Submission.Lib.CliffordPolynomial (lift embed)
open Submission.Lib.CliffordElliptic
open Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordInteriorJets

variable {g : Scalar} {z : Pl}

theorem gx_neg_germ {H F : Profile} {p : Point} (h : H =ᶠ[𝓝 p] -F) :
    gx H p = -gx F p := by
  funext i
  delta gx
  rw [h.fderiv_eq, fderiv_neg]
  rfl

/-- The squared spatial gradient at a chart point, from the first jet of the graph. -/
theorem Q_chart (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    Q (profile g) (chart g z) =
      NN (-g z) (-fderiv ℝ g z (1,0)) (2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1))
        (z.1 + z.2^2) z.2 := by
  let x := (chart g z).1
  have hr : Mode.radius x = z.1 + z.2^2 := by
    change dot x x = _
    rw [dot_q,(chart_q hz).1]
    rfl
  have he : embed x = chart g z := Prod.ext rfl (congrArg (fun r : ℝ => 1-r) hr)
  have ht : x 4 = z.2 := rfl
  have hL : BlockGraph.bX x = -g z := (chart_q hz).2
  have hw : coordinates x = (z.1 + z.2^2,z.2) := Prod.ext hr ht
  have hp := chart_ne hz
  have h₁ : ∀ᶠ y in 𝓝 (chart g z), ContDiffAt ℝ ∞ (profile g) y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hp] with y hy using profile_smooth hy hg
  have h₂ := Submission.Lib.CliffordJets.lift_near (smooth (angular_smooth hg)) x
  rw [he] at h₂
  have hgx : gx (profile g) (chart g z) = -gx (lift (surface (angular g))) (chart g z) := by
    refine at_closed_face (gx_smooth h₁.self_of_nhds).continuousAt
      (gx_smooth h₂.self_of_nhds).continuousAt.neg (chart_nonneg hz) fun y hy => ?_
    apply gx_neg_germ
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hy)] with q hq
    exact profile_eq g (le_of_lt hq) (point_ne hq)
  have hf := (fields (angular_smooth hg) x).1
  rw [he, hw, hr, ht, hL, jet_angular hg z] at hf
  delta Q
  rw [hgx]
  have hd : ∀ a : X, dot (-a) (-a) = dot a a := fun a => by
    simp [dot_def]
  rw [hd, hf]
  rfl

/-- Coefficients of the three second derivatives of the graph. -/
def a11 (v a b r t : ℝ) : ℝ := kc v a b r t - 4*t*kd v a b r t + 4*t^2*ke v a b r t
def a12 (v a b r t : ℝ) : ℝ := kd v a b r t - 2*t*ke v a b r t

theorem graph_form (v a b r t X Y : ℝ) :
    a11 v a b r t * X^2 + 2 * a12 v a b r t * X * Y + ke v a b r t * Y^2 =
      kc v a b r t * X^2 + 2 * kd v a b r t * X * (Y - 2*t*X) + ke v a b r t * (Y - 2*t*X)^2 := by
  unfold a11 a12
  ring

theorem graph_ell {v a b r t : ℝ} (hq : |v| < r - t^2) (hr : r < 1) :
    Ell (symb (a11 v a b r t) (a12 v a b r t) (ke v a b r t)) := by
  apply symb_ell
  intro X Y hn
  rw [graph_form]
  apply form_pos hq hr
  rcases hn with h|h
  · exact Or.inl h
  · by_cases hX : X = 0
    · right
      rw [hX]
      simpa using h
    · exact Or.inl hX

/-- The lower order part of the prescribed equation. -/
def lower (f : Scalar) (τ : ℝ) (x : Pl) (v a b : ℝ) : ℝ :=
  -val v a b 0 0 0 (x.1 + x.2^2) x.2 + 2 * a * ke v a b (x.1 + x.2^2) x.2
    - τ * f x * (Real.sqrt (NN v a b (x.1 + x.2^2) x.2))^3

/-- The defect of `CliffordGraph` at a point of the domain. -/
theorem defect_eq (f : Scalar) (τ : ℝ) (hg : ContDiff ℝ ∞ g) (hz : z ∈ domain g) :
    Submission.Lib.CliffordGraph.defect f τ g z =
      symb (a11 (-g z) (-fderiv ℝ g z (1,0)) (2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1))
          (z.1 + z.2^2) z.2)
        (a12 (-g z) (-fderiv ℝ g z (1,0)) (2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1))
          (z.1 + z.2^2) z.2)
        (ke (-g z) (-fderiv ℝ g z (1,0)) (2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1))
          (z.1 + z.2^2) z.2) (dd g z)
      + lower f τ z (-g z) (-fderiv ℝ g z (1,0))
          (2*z.2*fderiv ℝ g z (1,0) - fderiv ℝ g z (0,1)) := by
  delta Submission.Lib.CliffordGraph.defect
  rw [Q_chart hg hz]
  change -value 0 (jet (angular g) (z.1 + z.2^2, z.2)) (z.1 + z.2^2) z.2 (-g z) - _ = _
  rw [jet_angular hg z]
  change -val _ _ _ _ _ _ _ _ - _ = _
  rw [val_split, symb_apply]
  unfold lower a11 a12
  ring

end Submission.Lib.CliffordInteriorJets
