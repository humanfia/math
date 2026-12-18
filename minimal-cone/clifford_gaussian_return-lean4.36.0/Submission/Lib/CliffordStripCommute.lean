import Submission.Lib.CliffordStripVariation
import Submission.Lib.CliffordJacobi.Contact

/-! # The prescribed strip equation differentiated along a solution

For a solution `A` of the prescribed equation put `b = shape A`. The strip
residual `res l f t r z P` is an explicit function of the point `(r,z)` and of the
jet `P`, and it vanishes at `P = jet b (r,z)` (`res_zero`). Differentiating this
identity in `z` or in `r` gives the equations satisfied by the first derivatives
of `b`: with `Q = jet (dt b) (r,z)` (or `jet (dr b) (r,z)`) the residual is
stationary along `s ↦ (z+s, P + s Q)` (`commute_z`), resp. `s ↦ (r+s, P + s Q)`
(`commute_r`). Splitting off the second order slots of `Q` gives the cofactor form
of `CliffordStripPrincipal` applied to the third derivatives of `b`, equal to the
first order variation (the second jet of the solution frozen) plus the derivative
of the residual in the point at a frozen jet (`principal_z`, `principal_r`).
These are the equations a second order maximum test for `b` starts from.
Everything holds at each index `k` with `0 ≤ scale k`.
-/

open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordAngular.Angular (Function2 Jet jet dr dt)
open Submission.Lib.CliffordTriangle
open Submission.Lib.CliffordTriangle.Cylinder (radial area area_pos)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordProfile (scale)
open Submission.Lib.CliffordStripPrincipal (h rr rz zz)
open Submission.Lib.CliffordStripVariation
open Submission.Lib.CliffordJacobi (dir dir_smooth commute)

set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordStripCommute

/-- The strip residual at a point `(r,z)` and a jet `P`. -/
def res (l : ℝ) (f : Function2) (t r z : ℝ) (P : Jet) : ℝ :=
  Triangle.op l r z P -
    t * √r * f (r, √r * z * P.y) * (√(area (radial l r) z P.y P.a P.b))^3

variable {k : ℕ} {f A : Function2} {t r z : ℝ}

/-- At the jet of the shape the residual is the defect times a positive factor. -/
theorem res_eq (hA : ContDiff ℝ ∞ A) (hr : 0 < r) (z : ℝ) :
    res (scale k) f t r z (jet (Triangle.shape A) (r,z)) =
      √r * (1 + (Triangle.shape A (r,z))^2)^3 * defect k f t A (r,r*z) := by
  have key := Submission.Lib.CliffordStripSpeed.residual_formula k f t hA hr z
  dsimp only at key
  have hT : Submission.Lib.CliffordSupport.Quadratic.T A (r,r*z) =
      √r * z * Triangle.shape A (r,z) := by
    have hs : √r * √r = r := Real.mul_self_sqrt hr.le
    change r*z*A (r,r*z) = √r * z * (√r * A (r,r*z))
    linear_combination (-(z * A (r,r*z))) * hs
  rw [hT] at key
  exact key

/-- A solution annihilates the residual on the closed strip. -/
theorem res_zero (hA : ContDiff ℝ ∞ A) (hS : Solves k f t A) (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : |z| ≤ 1) : res (scale k) f t r z (jet (Triangle.shape A) (r,z)) = 0 := by
  rw [res_eq hA hr z, hS _ (strip_mem hr hr1 hz), mul_zero]

/-- The six slots of a jet as a point of a normed space. -/
abbrev Slots := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def toJet (x : Slots) : Jet := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def ofJet (P : Jet) : Slots := (P.y, P.a, P.b, P.c, P.d, P.e)

/-- The residual as a function of the point and the slots together. -/
def total (l : ℝ) (f : Function2) (t : ℝ) (x : ℝ × ℝ × Slots) : ℝ :=
  res l f t x.1 x.2.1 (toJet x.2.2)

/-- The residual is differentiable in the point and the jet together, where the
radius is positive and the area does not vanish. -/
theorem total_diff (l : ℝ) (hf : Differentiable ℝ f) (t : ℝ) {P : Jet} (hr : 0 < r)
    (hm : area (radial l r) z P.y P.a P.b ≠ 0) :
    DifferentiableAt ℝ (total l f t) (r, z, ofJet P) := by
  have ho : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => Triangle.op l x.1 x.2.1 (toJet x.2.2)) (r, z, ofJet P) := by
    simp only [Triangle.op, Cylinder.strip, Cylinder.latitude, Cylinder.block, Cylinder.prod,
      Cylinder.tAxis, Cylinder.rAxis, Cylinder.pair, Cylinder.lower, Cylinder.lengthSq, toJet,
      Cylinder.radial, Cylinder.driftR, Cylinder.halfDeriv]
    fun_prop
  have h1 : DifferentiableAt ℝ (fun x : ℝ × ℝ × Slots => √x.1) (r, z, ofJet P) :=
    differentiableAt_fst.sqrt hr.ne'
  have h2 : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => f (x.1, √x.1 * x.2.1 * x.2.2.1)) (r, z, ofJet P) := by
    have hin : DifferentiableAt ℝ
        (fun x : ℝ × ℝ × Slots => (x.1, √x.1 * x.2.1 * x.2.2.1)) (r, z, ofJet P) :=
      differentiableAt_fst.prodMk ((h1.mul (by fun_prop)).mul (by fun_prop))
    exact (hf _).comp _ hin
  have h3 : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => area (radial l x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1)
      (r, z, ofJet P) := by
    simp only [area, Cylinder.radial]
    fun_prop
  have h4 : DifferentiableAt ℝ
      (fun x : ℝ × ℝ × Slots => √(area (radial l x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1))
      (r, z, ofJet P) := h3.sqrt hm
  have h5 : DifferentiableAt ℝ (fun x : ℝ × ℝ × Slots => t * √x.1) (r, z, ofJet P) :=
    (differentiableAt_const t).mul h1
  exact ho.sub ((h5.mul h2).mul (h4.pow 3))

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → ℝ}

/-- Two curves through the same point with the same velocity: if `G` vanishes along
the first, it is stationary along the second. -/
theorem tangent {c₁ c₂ : ℝ → E} {v : E} (hG : DifferentiableAt ℝ G (c₁ 0))
    (h0 : c₂ 0 = c₁ 0) (h₁ : HasDerivAt c₁ v 0) (h₂ : HasDerivAt c₂ v 0)
    (hz : ∀ᶠ s in 𝓝 (0:ℝ), G (c₁ s) = 0) : HasDerivAt (fun s => G (c₂ s)) 0 0 := by
  have a : HasDerivAt (fun s => G (c₁ s)) (fderiv ℝ G (c₁ 0) v) 0 :=
    hG.hasFDerivAt.comp_hasDerivAt 0 h₁
  have a0 : HasDerivAt (fun s => G (c₁ s)) 0 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz
  have e : fderiv ℝ G (c₁ 0) v = 0 := a.unique a0
  have hG' : HasFDerivAt G (fderiv ℝ G (c₁ 0)) (c₂ 0) := by
    rw [h0]
    exact hG.hasFDerivAt
  have b : HasDerivAt (fun s => G (c₂ s)) (fderiv ℝ G (c₁ 0) v) 0 :=
    hG'.comp_hasDerivAt 0 h₂
  rw [e] at b
  exact b

/-- The derivative along a line through `x`. -/
theorem along_line {x : E} (hG : DifferentiableAt ℝ G x) (v : E) :
    HasDerivAt (fun s : ℝ => G (x + s • v)) (fderiv ℝ G x v) 0 := by
  have hc : HasDerivAt (fun s : ℝ => x + s • v) v 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hG' : HasFDerivAt G (fderiv ℝ G x) ((fun s : ℝ => x + s • v) 0) := by
    change HasFDerivAt G (fderiv ℝ G x) (x + (0:ℝ) • v)
    rw [zero_smul, add_zero]
    exact hG.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => x + s • v) (0:ℝ) hG' hc

/-- The derivative along a sum of two directions is the sum of the derivatives. -/
theorem line_add {x : E} (hG : DifferentiableAt ℝ G x) (v w : E) :
    deriv (fun s : ℝ => G (x + s • (v + w))) 0 =
      deriv (fun s : ℝ => G (x + s • v)) 0 + deriv (fun s : ℝ => G (x + s • w)) 0 := by
  rw [(along_line hG (v+w)).deriv, (along_line hG v).deriv, (along_line hG w).deriv, map_add]

end Abstract

section Shift

variable {F : Function2} {p : ℝ × ℝ}

theorem shift_z (hF : DifferentiableAt ℝ F (r,z)) :
    HasDerivAt (fun s : ℝ => F (r, z+s)) (dt F (r,z)) 0 := by
  have hc : HasDerivAt (fun s : ℝ => ((r, z+s) : ℝ × ℝ)) (0,1) 0 :=
    (hasDerivAt_const (0:ℝ) r).prodMk ((hasDerivAt_id' (0:ℝ)).const_add z)
  have hF' : HasFDerivAt F (fderiv ℝ F (r,z)) ((fun s : ℝ => ((r, z+s) : ℝ × ℝ)) 0) := by
    change HasFDerivAt F (fderiv ℝ F (r,z)) (r, z+0)
    rw [add_zero]
    exact hF.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((r, z+s) : ℝ × ℝ)) (0:ℝ) hF' hc

theorem shift_r (hF : DifferentiableAt ℝ F (r,z)) :
    HasDerivAt (fun s : ℝ => F (r+s, z)) (dr F (r,z)) 0 := by
  have hc : HasDerivAt (fun s : ℝ => ((r+s, z) : ℝ × ℝ)) (1,0) 0 :=
    ((hasDerivAt_id' (0:ℝ)).const_add r).prodMk (hasDerivAt_const (0:ℝ) z)
  have hF' : HasFDerivAt F (fderiv ℝ F (r,z)) ((fun s : ℝ => ((r+s, z) : ℝ × ℝ)) 0) := by
    change HasFDerivAt F (fderiv ℝ F (r,z)) (r+0, z)
    rw [add_zero]
    exact hF.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((r+s, z) : ℝ × ℝ)) (0:ℝ) hF' hc

theorem dr_at (hF : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (dr F) p := dir_smooth hF (1,0)

theorem dt_at (hF : ContDiffAt ℝ ∞ F p) : ContDiffAt ℝ ∞ (dt F) p := dir_smooth hF (0,1)

theorem diff_at (hF : ContDiffAt ℝ ∞ F p) : DifferentiableAt ℝ F p :=
  hF.differentiableAt (by simp)

/-- The two first derivatives commute. -/
theorem swap (hF : ContDiffAt ℝ ∞ F p) : dt (dr F) p = dr (dt F) p :=
  commute hF (0,1) (1,0)

theorem swap_near (hF : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x) :
    dt (dr F) =ᶠ[𝓝 p] dr (dt F) :=
  hF.mono fun _ hx => swap hx

theorem swap_rr (hF : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x) :
    dt (dr (dr F)) p = dr (dr (dt F)) p := by
  have h1 : dt (dr (dr F)) p = dr (dt (dr F)) p := swap (dr_at hF.self_of_nhds)
  have h2 : dr (dt (dr F)) p = dr (dr (dt F)) p :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1,0)) (swap_near hF).fderiv_eq
  exact h1.trans h2

theorem swap_tt (hF : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ F x) :
    dt (dt (dr F)) p = dr (dt (dt F)) p := by
  have h1 : dt (dt (dr F)) p = dt (dr (dt F)) p :=
    congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0,1)) (swap_near hF).fderiv_eq
  exact h1.trans (swap (dt_at hF.self_of_nhds))

/-- The jet along a vertical segment and its velocity, the jet of `dt F`. -/
theorem jet_shift_z (hF : ∀ᶠ x in 𝓝 ((r,z) : ℝ × ℝ), ContDiffAt ℝ ∞ F x) :
    HasDerivAt (fun s : ℝ => ((r, z+s, ofJet (jet F (r,z+s))) : ℝ × ℝ × Slots))
      (0, 1, ofJet (jet (dt F) (r,z))) 0 := by
  have hp := hF.self_of_nhds
  have hy := shift_z (diff_at hp)
  have ha := (shift_z (diff_at (dr_at hp))).congr_deriv (swap hp)
  have hb := shift_z (diff_at (dt_at hp))
  have hc := (shift_z (diff_at (dr_at (dr_at hp)))).congr_deriv (swap_rr hF)
  have hd := ((shift_z (diff_at (dt_at (dr_at hp)))).fun_add
    (shift_z (diff_at (dr_at (dt_at hp))))).congr_deriv
      (show dt (dt (dr F)) (r,z) + dt (dr (dt F)) (r,z) =
        dt (dr (dt F)) (r,z) + dr (dt (dt F)) (r,z) by rw [swap_tt hF, add_comm])
  have he := shift_z (diff_at (dt_at (dt_at hp)))
  exact (hasDerivAt_const (0:ℝ) r).prodMk (((hasDerivAt_id' (0:ℝ)).const_add z).prodMk
    (hy.prodMk (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk he))))))

/-- The jet along a horizontal segment and its velocity, the jet of `dr F`. -/
theorem jet_shift_r (hF : ∀ᶠ x in 𝓝 ((r,z) : ℝ × ℝ), ContDiffAt ℝ ∞ F x) :
    HasDerivAt (fun s : ℝ => ((r+s, z, ofJet (jet F (r+s,z))) : ℝ × ℝ × Slots))
      (1, 0, ofJet (jet (dr F) (r,z))) 0 := by
  have hp := hF.self_of_nhds
  have hy := shift_r (diff_at hp)
  have ha := shift_r (diff_at (dr_at hp))
  have hb := (shift_r (diff_at (dt_at hp))).congr_deriv (swap hp).symm
  have hc := shift_r (diff_at (dr_at (dr_at hp)))
  have hd := ((shift_r (diff_at (dt_at (dr_at hp)))).fun_add
    (shift_r (diff_at (dr_at (dt_at hp))))).congr_deriv
      (show dr (dt (dr F)) (r,z) + dr (dr (dt F)) (r,z) =
        dt (dr (dr F)) (r,z) + dr (dt (dr F)) (r,z) by rw [swap_rr hF, add_comm])
  have he := (shift_r (diff_at (dt_at (dt_at hp)))).congr_deriv (swap_tt hF).symm
  exact ((hasDerivAt_id' (0:ℝ)).const_add r).prodMk ((hasDerivAt_const (0:ℝ) z).prodMk
    (hy.prodMk (ha.prodMk (hb.prodMk (hc.prodMk (hd.prodMk he))))))

end Shift

/-- The shape is smooth near every point of positive radius. -/
theorem shape_near (hA : ContDiff ℝ ∞ A) (hr : 0 < r) (z : ℝ) :
    ∀ᶠ x in 𝓝 ((r,z) : ℝ × ℝ), ContDiffAt ℝ ∞ (Triangle.shape A) x := by
  have ho : ∀ᶠ x : ℝ × ℝ in 𝓝 (r,z), 0 < x.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hr)
  exact ho.mono fun x hx =>
    Submission.Lib.CliffordStripModel.Scalar.shape_regular hA hx x.2

/-- The area does not vanish at the jet of a solution inside the margins. -/
theorem area_ne (hl : 0 ≤ scale k) (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| ≤ 1)
    (hu : |r*z| * A (r,r*z)^2 < 1) :
    let P := jet (Triangle.shape A) (r,z)
    area (radial (scale k) r) z P.y P.a P.b ≠ 0 := by
  intro P
  have hB : 0 ≤ radial (scale k) r := by
    have h1 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
    have h2 : 0 ≤ scale k * r := mul_nonneg hl hr.le
    unfold radial
    positivity
  have hy : P.y = √r * A (r,r*z) := rfl
  have hb : |z * P.y^2| < 1 := by
    rw [hy, mul_pow, Real.sq_sqrt hr.le, ← mul_assoc, mul_comm z r, abs_mul,
      abs_of_nonneg (sq_nonneg (A (r,r*z)))]
    exact hu
  exact (area_pos hB hz hb _ _).ne'

/-- The equation differentiated in `z`: the residual is stationary along the jet of
`dt b`, the point moving with it. -/
theorem commute_z (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hS : Solves k f t A) (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| < 1)
    (hu : |r*z| * A (r,r*z)^2 < 1) :
    let b := Triangle.shape A
    HasDerivAt (fun s : ℝ => res (scale k) f t r (z+s)
      (line (jet b (r,z)) (jet (dt b) (r,z)) s)) 0 0 := by
  intro b
  have hm := area_ne (k := k) hl hr hr1 hz.le hu
  have hG := total_diff (scale k) hf t hr hm
  have h₁ := jet_shift_z (shape_near hA hr z)
  have h₂ : HasDerivAt (fun s : ℝ => ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      s • ((0, 1, ofJet (jet (dt b) (r,z))) : ℝ × ℝ × Slots))
      (0, 1, ofJet (jet (dt b) (r,z))) 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), total (scale k) f t (r, z+s, ofJet (jet b (r,z+s))) = 0 := by
    have hc : ContinuousAt (fun s : ℝ => |z+s|) 0 := by fun_prop
    have hlt : ∀ᶠ s in 𝓝 (0:ℝ), |z+s| < 1 :=
      hc.eventually (gt_mem_nhds (show |z+0| < 1 by rwa [add_zero]))
    exact hlt.mono fun s hs => res_zero hA hS hr hr1 hs.le
  have hG' : DifferentiableAt ℝ (total (scale k) f t)
      ((fun s : ℝ => ((r, z+s, ofJet (jet b (r,z+s))) : ℝ × ℝ × Slots)) 0) := by
    change DifferentiableAt ℝ (total (scale k) f t) (r, z+0, ofJet (jet b (r,z+0)))
    rw [add_zero]
    exact hG
  have h0 : (fun s : ℝ => ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      s • ((0, 1, ofJet (jet (dt b) (r,z))) : ℝ × ℝ × Slots)) 0 =
      (fun s : ℝ => ((r, z+s, ofJet (jet b (r,z+s))) : ℝ × ℝ × Slots)) 0 := by
    change ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      (0:ℝ) • ((0, 1, ofJet (jet (dt b) (r,z))) : ℝ × ℝ × Slots) =
      (r, z+0, ofJet (jet b (r,z+0)))
    rw [zero_smul, add_zero, add_zero]
  have key := tangent hG' h0 h₁ h₂ hev
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change res (scale k) f t r (z+s) (line (jet b (r,z)) (jet (dt b) (r,z)) s) =
    res (scale k) f t (r + s*0) (z + s*1) (line (jet b (r,z)) (jet (dt b) (r,z)) s)
  rw [mul_zero, add_zero, mul_one]

/-- The equation differentiated in `r`: the residual is stationary along the jet of
`dr b`, the point moving with it. -/
theorem commute_r (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hS : Solves k f t A) (hr : 0 < r) (hr1 : r < 1) (hz : |z| ≤ 1)
    (hu : |r*z| * A (r,r*z)^2 < 1) :
    let b := Triangle.shape A
    HasDerivAt (fun s : ℝ => res (scale k) f t (r+s) z
      (line (jet b (r,z)) (jet (dr b) (r,z)) s)) 0 0 := by
  intro b
  have hm := area_ne (k := k) hl hr hr1.le hz hu
  have hG := total_diff (scale k) hf t hr hm
  have h₁ := jet_shift_r (shape_near hA hr z)
  have h₂ : HasDerivAt (fun s : ℝ => ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      s • ((1, 0, ofJet (jet (dr b) (r,z))) : ℝ × ℝ × Slots))
      (1, 0, ofJet (jet (dr b) (r,z))) 0 :=
    (((hasDerivAt_id' (0:ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)
  have hev : ∀ᶠ s in 𝓝 (0:ℝ), total (scale k) f t (r+s, z, ofJet (jet b (r+s,z))) = 0 := by
    have hc : ContinuousAt (fun s : ℝ => r+s) 0 := by fun_prop
    have hlt : ∀ᶠ s in 𝓝 (0:ℝ), r+s < 1 :=
      hc.eventually (gt_mem_nhds (show r+0 < 1 by rwa [add_zero]))
    have hgt : ∀ᶠ s in 𝓝 (0:ℝ), 0 < r+s :=
      hc.eventually (lt_mem_nhds (show 0 < r+0 by rwa [add_zero]))
    exact (hlt.and hgt).mono fun s hs => res_zero hA hS hs.2 hs.1.le hz
  have hG' : DifferentiableAt ℝ (total (scale k) f t)
      ((fun s : ℝ => ((r+s, z, ofJet (jet b (r+s,z))) : ℝ × ℝ × Slots)) 0) := by
    change DifferentiableAt ℝ (total (scale k) f t) (r+0, z, ofJet (jet b (r+0,z)))
    rw [add_zero]
    exact hG
  have h0 : (fun s : ℝ => ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      s • ((1, 0, ofJet (jet (dr b) (r,z))) : ℝ × ℝ × Slots)) 0 =
      (fun s : ℝ => ((r+s, z, ofJet (jet b (r+s,z))) : ℝ × ℝ × Slots)) 0 := by
    change ((r, z, ofJet (jet b (r,z))) : ℝ × ℝ × Slots) +
      (0:ℝ) • ((1, 0, ofJet (jet (dr b) (r,z))) : ℝ × ℝ × Slots) =
      (r+0, z, ofJet (jet b (r+0,z)))
    rw [zero_smul, add_zero, add_zero]
  have key := tangent hG' h0 h₁ h₂ hev
  refine key.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  change res (scale k) f t (r+s) z (line (jet b (r,z)) (jet (dr b) (r,z)) s) =
    res (scale k) f t (r + s*1) (z + s*0) (line (jet b (r,z)) (jet (dr b) (r,z)) s)
  rw [mul_zero, add_zero, mul_one]

/-- The derivative of the residual along the line `P + u Q` at a fixed point, with
the cofactor form split off. No equation is used. -/
theorem phi_hasDerivAt (l : ℝ) (hf : Differentiable ℝ f) (t d r z : ℝ) (P Q : Jet)
    (hm : area (radial l r) z P.y P.a P.b ≠ 0) :
    HasDerivAt (Phi l f t d r z P Q)
      (deriv (fun u => Triangle.op l r z (low P Q u)) 0 -
        z * h P * (rr (radial l r) z P * Q.c + rz (radial l r) z P * Q.d +
          zz (radial l r) z P * Q.e) -
        deriv (force l f t d r z P Q) 0) 0 := by
  have hF := (force_diff l hf t d r z P Q hm).hasDerivAt
  have hO := ((op_low_diff l r z P Q) 0).hasDerivAt
  let Kf : ℝ → ℝ := fun u => z * h (low P Q u) * (rr (radial l r) z (low P Q u) * Q.c +
        rz (radial l r) z (low P Q u) * Q.d + zz (radial l r) z (low P Q u) * Q.e)
  have hK : DifferentiableAt ℝ Kf 0 := by
    dsimp only [Kf]
    simp only [low, h, rr_eq, rz_eq, zz_eq, Submission.Lib.CliffordStripPrincipal.P,
      Submission.Lib.CliffordStripPrincipal.J]
    fun_prop
  have huK : HasDerivAt (fun u : ℝ => u * Kf u) (Kf 0) 0 := by
    have h1 : HasDerivAt (fun u : ℝ => u) 1 0 := hasDerivAt_id' 0
    exact (h1.fun_mul hK.hasDerivAt).congr_deriv (by ring)
  have hk0 : Kf 0 = z * h P * (rr (radial l r) z P * Q.c + rz (radial l r) z P * Q.d +
      zz (radial l r) z P * Q.e) := by
    have hl0 : low P Q 0 = P := by simp [low]
    simp only [Kf, hl0]
  rw [← hk0]
  refine ((hO.sub huK).sub hF).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [Phi, Pi.sub_apply]
  rw [op_line_low]

/-- A residual that is stationary along `s ↦ (r + s α, z + s β, P + s Q)`: the
cofactor form applied to the second order slots of `Q` equals the first order
variation, the second order slots of `P` frozen, plus the derivative in the point
at the frozen jet `P`. -/
theorem principal_of (l : ℝ) (hf : Differentiable ℝ f) (t : ℝ) {P Q : Jet} (hr : 0 < r)
    (hm : area (radial l r) z P.y P.a P.b ≠ 0) (α β : ℝ)
    (h0 : HasDerivAt (fun s : ℝ => res l f t (r + s*α) (z + s*β) (line P Q s)) 0 0) :
    z * h P * (rr (radial l r) z P * Q.c + rz (radial l r) z P * Q.d +
        zz (radial l r) z P * Q.e) =
      deriv (fun u => Triangle.op l r z (low P Q u)) 0 - deriv (force l f t 0 r z P Q) 0 +
        deriv (fun s : ℝ => res l f t (r + s*α) (z + s*β) P) 0 := by
  have hG := total_diff l hf t hr hm
  have e1 : (fun s : ℝ => total l f t (((r, z, ofJet P) : ℝ × ℝ × Slots) +
      s • (((α, β, (0,0,0,0,0,0)) : ℝ × ℝ × Slots) + ((0, 0, ofJet Q) : ℝ × ℝ × Slots)))) =
      fun s : ℝ => res l f t (r + s*α) (z + s*β) (line P Q s) := by
    funext s
    change res l f t (r + s*(α+0)) (z + s*(β+0)) ⟨P.y + s*(0+Q.y), P.a + s*(0+Q.a),
      P.b + s*(0+Q.b), P.c + s*(0+Q.c), P.d + s*(0+Q.d), P.e + s*(0+Q.e)⟩ =
      res l f t (r + s*α) (z + s*β) ⟨P.y + s*Q.y, P.a + s*Q.a,
      P.b + s*Q.b, P.c + s*Q.c, P.d + s*Q.d, P.e + s*Q.e⟩
    rw [add_zero, add_zero, zero_add, zero_add, zero_add, zero_add, zero_add, zero_add]
  have e2 : (fun s : ℝ => total l f t (((r, z, ofJet P) : ℝ × ℝ × Slots) +
      s • ((α, β, (0,0,0,0,0,0)) : ℝ × ℝ × Slots))) =
      fun s : ℝ => res l f t (r + s*α) (z + s*β) P := by
    funext s
    change res l f t (r + s*α) (z + s*β) ⟨P.y + s*0, P.a + s*0,
      P.b + s*0, P.c + s*0, P.d + s*0, P.e + s*0⟩ =
      res l f t (r + s*α) (z + s*β) ⟨P.y, P.a, P.b, P.c, P.d, P.e⟩
    rw [mul_zero, add_zero, add_zero, add_zero, add_zero, add_zero, add_zero]
  have e3 : (fun s : ℝ => total l f t (((r, z, ofJet P) : ℝ × ℝ × Slots) +
      s • ((0, 0, ofJet Q) : ℝ × ℝ × Slots))) = Phi l f t 0 r z P Q := by
    funext s
    change Triangle.op l (r + s*0) (z + s*0) (line P Q s) -
        t * √(r + s*0) * f (r + s*0, √(r + s*0) * (z + s*0) * (P.y+s*Q.y)) *
        (√(area (radial l (r + s*0)) (z + s*0) (P.y+s*Q.y) (P.a+s*Q.a) (P.b+s*Q.b)))^3 =
      Triangle.op l r z (line P Q s) -
        (t + s*0) * √r * f (r, √r * z * (P.y+s*Q.y)) *
        (√(area (radial l r) z (P.y+s*Q.y) (P.a+s*Q.a) (P.b+s*Q.b)))^3
    rw [mul_zero, add_zero, add_zero, add_zero]
  have hsum := line_add hG ((α, β, (0,0,0,0,0,0)) : ℝ × ℝ × Slots) (0, 0, ofJet Q)
  rw [e1, e2, e3, h0.deriv, (phi_hasDerivAt l hf t 0 r z P Q hm).deriv] at hsum
  linarith

/-- The equation for `dt b`, principal part isolated. -/
theorem principal_z (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hS : Solves k f t A) (hr : 0 < r) (hr1 : r ≤ 1) (hz : |z| < 1)
    (hu : |r*z| * A (r,r*z)^2 < 1) :
    let b := Triangle.shape A
    let P := jet b (r,z)
    let Q := jet (dt b) (r,z)
    let B := radial (scale k) r
    z * h P * (rr B z P * Q.c + rz B z P * Q.d + zz B z P * Q.e) =
      deriv (fun u => Triangle.op (scale k) r z (low P Q u)) 0 -
        deriv (force (scale k) f t 0 r z P Q) 0 +
        deriv (fun s : ℝ => res (scale k) f t r (z+s) P) 0 := by
  intro b P Q B
  have hm := area_ne (k := k) hl hr hr1 hz.le hu
  have hc := commute_z hl hf hA hS hr hr1 hz hu
  have h0 : HasDerivAt (fun s : ℝ => res (scale k) f t (r + s*0) (z + s*1) (line P Q s)) 0 0 := by
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change res (scale k) f t (r + s*0) (z + s*1) (line P Q s) =
      res (scale k) f t r (z+s) (line P Q s)
    rw [mul_zero, add_zero, mul_one]
  have key := principal_of (scale k) hf t hr hm 0 1 h0
  have e : (fun s : ℝ => res (scale k) f t (r + s*0) (z + s*1) P) =
      fun s : ℝ => res (scale k) f t r (z+s) P := by
    funext s
    rw [mul_zero, add_zero, mul_one]
  rw [e] at key
  exact key

/-- The equation for `dr b`, principal part isolated. -/
theorem principal_r (hl : 0 ≤ scale k) (hf : Differentiable ℝ f) (hA : ContDiff ℝ ∞ A)
    (hS : Solves k f t A) (hr : 0 < r) (hr1 : r < 1) (hz : |z| ≤ 1)
    (hu : |r*z| * A (r,r*z)^2 < 1) :
    let b := Triangle.shape A
    let P := jet b (r,z)
    let Q := jet (dr b) (r,z)
    let B := radial (scale k) r
    z * h P * (rr B z P * Q.c + rz B z P * Q.d + zz B z P * Q.e) =
      deriv (fun u => Triangle.op (scale k) r z (low P Q u)) 0 -
        deriv (force (scale k) f t 0 r z P Q) 0 +
        deriv (fun s : ℝ => res (scale k) f t (r+s) z P) 0 := by
  intro b P Q B
  have hm := area_ne (k := k) hl hr hr1.le hz hu
  have hc := commute_r hl hf hA hS hr hr1 hz hu
  have h0 : HasDerivAt (fun s : ℝ => res (scale k) f t (r + s*1) (z + s*0) (line P Q s)) 0 0 := by
    refine hc.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    change res (scale k) f t (r + s*1) (z + s*0) (line P Q s) =
      res (scale k) f t (r+s) z (line P Q s)
    rw [mul_zero, add_zero, mul_one]
  have key := principal_of (scale k) hf t hr hm 1 0 h0
  have e : (fun s : ℝ => res (scale k) f t (r + s*1) (z + s*0) P) =
      fun s : ℝ => res (scale k) f t (r+s) z P := by
    funext s
    rw [mul_zero, add_zero, mul_one]
  rw [e] at key
  exact key

end Submission.Lib.CliffordStripCommute
