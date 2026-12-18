import Submission.Obl.Clifford__roundOperator.Symmetry

/-! The moving-zero test. Work in the disk for the chain rule, so no
differentiable choice of axial lift is needed at the rim. -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordReturn Submission.Lib.CliffordRound
  Submission.Lib.CliffordSobolev
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Submission.Obl.Clifford__roundOperator

open Submission.Obl.Clifford__interiorJetBounds
open Submission.Lib.CliffordJacobi (regular_near)
variable {H V U B : Profile} {δ e t a r s : ℝ} {J : Y → X} {k : ℕ}
  {q : Point} {y : Y} {p : Pt k} {x : W k}


variable {v : Fn k} {d : ℝ}

def test (H U B : Profile) (t : ℝ) (w : ℝ × ℝ × Point) :=
  residual H w.2.1 t (U + w.1 • B) w.2.2

theorem test_sm (hh : Admissible H) (hu : Variation U) (hw : Variation B)
    {w : ℝ × ℝ × Point} (hn : w.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (test H U B t) w := by
  have h₁ := (regular_near hu.1 hn).self_of_nhds
  have h₂ := (regular_near hw.1 hn).self_of_nhds
  have h₃ := (regular_near hh.smooth hn).self_of_nhds
  let F := fun w : ℝ × ℝ × Point => U + w.1 • B
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) (w,w.2.2) :=
    (h₁.comp (w,w.2.2) contDiffAt_snd).add (contDiffAt_fst.fst.smul (h₂.comp (w,w.2.2) contDiffAt_snd))
  have hg : ContDiffAt ℝ ∞ (Function.uncurry fun _ : ℝ × ℝ × Point => H) (w,w.2.2) :=
    h₃.comp (w,w.2.2) contDiffAt_snd
  exact (smooth_equation hf contDiffAt_snd.snd contDiffAt_snd.fst).sub
    (contDiffAt_const.mul ((smooth_equation hg contDiffAt_snd.snd contDiffAt_snd.fst).sub
      (smooth_equation hg contDiffAt_snd.snd contDiffAt_const)))

theorem remove_quad (hh : Admissible H) (hu : Variation U) (hw : Variation B)
    {q : ℝ → Point} (hq : DifferentiableAt ℝ q 0) (hn : q 0 ≠ 0) (l t : ℝ) :
    deriv (fun s => residual H (l+s^2) t (U + s • B) (q s)) 0 =
      deriv (fun s => residual H l t (U + s • B) (q s)) 0 := by
  let f := test H U B t
  have h₁ : HasDerivAt (fun s : ℝ => l+s^2) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).const_add l)
  have hd (g : ℝ → ℝ) (hg : HasDerivAt g 0 0) :
      deriv (fun s => residual H (g s) t (U + s • B) (q s)) 0 =
        fderiv ℝ f (0,g 0,q 0) (1,0,deriv q 0) := by
    have hf : DifferentiableAt ℝ f (0,g 0,q 0) :=
      (test_sm hh hu hw (t := t) (w := (0,g 0,q 0)) hn).differentiableAt (by simp)
    exact (hf.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,g s,q s)) 0
      ((hasDerivAt_id' 0).prodMk (hg.prodMk hq.hasDerivAt))).deriv
  rw [hd _ h₁,hd _ (hasDerivAt_const _ l)]
  simp

namespace Geo
variable (C : Geo H δ J k e)

def target (V B : Profile) (w : ℝ × Y) : Point :=
  C.atHeight w.2 (-(e * V (base J w.2) + w.1 * B (base J w.2)))

def pulled (V B : Profile) (t : ℝ) (w : ℝ × Y) : ℝ :=
  test H (H + e • V) B t (w.1,e^2,C.target V B w)

theorem at_zero (V B : Profile) (y : Y) :
    C.target V B (0,y) = C.atHeight y (heightV J e V y 0) := by
  simp [target,heightV]

theorem target_sm (hv : InBall H δ V) (hw : InBall H δ B) (hy : y ∈ disk) :
    ContDiffAt ℝ ∞ (C.target V B) (0,y) := by
  have hd := (C.base_sm hy).self_of_nhds
  have hn := Frame.section_ne (C.on_base hy).1
  let h (w : ℝ × Y) := -(e * V (base J w.2) + w.1 * B (base J w.2))
  have hs : |h (0,y)| < 2*e := by
    simpa [h] using C.bound hy hv (s := 0) (by simp)
  have h₁ := ((regular_near hv.1.1 hn).self_of_nhds.comp _ hd)
  have h₂ := ((regular_near hw.1.1 hn).self_of_nhds.comp _ hd)
  have hg : ContDiffAt ℝ ∞ h (0,y) :=
    ((contDiffAt_const.mul (h₁.comp ((0:ℝ),y) contDiffAt_snd)).add
      (contDiffAt_fst.mul (h₂.comp ((0:ℝ),y) contDiffAt_snd))).neg
  exact (C.ht_sm hy hs).self_of_nhds.comp (f := fun w : ℝ × Y => (w.2,h w)) (0,y)
    (contDiffAt_snd.prodMk hg)

theorem pulled_diff (hv : InBall H δ V) (hw : InBall H δ B) (hy : y ∈ disk) (t : ℝ) :
    DifferentiableAt ℝ (C.pulled V B t) (0,y) := by
  have h₁ := C.target_sm hv hw hy
  have h₂ : C.target V B (0,y) ≠ 0 := by
    rw [C.at_zero]
    exact C.ne hy (C.bound hy hv (by simp))
  have hd := test_sm C.hh (var_add (varH C.hh) hv.1 e) hw.1
    (t := t) (w := (0,e^2,C.target V B (0,y))) h₂
  exact (hd.comp (f := fun w : ℝ × Y => (w.1,e^2,C.target V B w)) (0,y)
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk h₁))).differentiableAt (by simp)

theorem pulled_zero (hv : InBall H δ V) (ho : OnPath H (e^2) t (H + e • V))
    (B : Profile) (hy : y ∈ disk) : C.pulled V B t (0,y) = 0 := by
  have hs : |heightV J e V y 0| < 2*e := C.bound hy hv (by simp)
  simp only [pulled,test,at_zero,zero_smul,add_zero]
  apply ho (C.atHeight y (heightV J e V y 0)) (C.on_base hy).1.1 (C.ne hy hs)
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,C.val hy hs,C.trace hy hs hv]
  simp [heightV]

theorem transfer_line (hv : InBall H δ V) (hw : InBall H δ B)
    (hsm : Smooth v) (hd : 0 < d)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = d * v p) (hp : p ∈ shell k)
    (t : ℝ) :
    (fun s : ℝ => applyOp (C.model V t).op 0 (0 + s • v) p) =ᶠ[𝓝 0]
      fun s => C.pulled V B t ((e/d)*s,foot p) := by
  have hc : ∀ᶠ s : ℝ in 𝓝 0, |(s • v) p| < 1 := by
    have h₁ : ContinuousAt (fun s : ℝ => |s*v p|) 0 := by fun_prop
    exact h₁.eventually (gt_mem_nhds (by simp))
  filter_upwards [hc] with s hs
  have ht (x : W k) (hx : C.Valid x) :
      (H + e • V + ((e/d)*s) • B) (orbit (scale k) x) =
        (H + e • V) (orbit (scale k) x) + e * (C.coords x).2.2 * (s • v) (C.project x) := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx.trace hw,htr _ hx.shell,Pi.smul_apply,
      smul_eq_mul]
    congr 1
    field_simp
  rw [zero_add,C.transfer hv hp (Submission.Lib.CliffordRotations.smooth_scale s hsm) hs
    (var_add (var_add (varH C.hh) hv.1 e) hw.1 _) ht,add_zero]
  have he : heightV J e V (foot p) ((s • v) p) =
      -(e * V (base J (foot p)) + (e/d)*s * B (base J (foot p))) := by
    rw [heightV,htr p hp,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [he]
  rfl


theorem fixed_direction (hv : InBall H δ V) (hw : InBall H δ B)
    (hsm : Smooth v) (hd : 0 < d)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = d * v p)
    (hlin : ∀ p ∈ shell k, linear (C.model V t).op 0 0 v p = 0) (hy : y ∈ disk) :
    fderiv ℝ (C.pulled V B t) (0,y) (1,0) = 0 := by
  obtain ⟨p,hp,rfl⟩ := shell_of_disk C.hk hy
  have h := hlin p hp
  rw [linear,(C.transfer_line hv hw hsm hd htr hp t).deriv_eq] at h
  let f := C.pulled V B t
  have hf : DifferentiableAt ℝ f ((e/d)*0,foot p) := by
    rw [mul_zero]
    exact C.pulled_diff hv hw hy t
  have h₁ : HasDerivAt (fun s : ℝ => ((e/d)*s,foot p)) (e/d,0) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (e/d)).prodMk (hasDerivAt_const _ (foot p)))
  have h₂ : fderiv ℝ f ((e/d)*0,foot p) (e/d,0) = 0 :=
    (hf.hasFDerivAt.comp_hasDerivAt (l := f) (f := fun s => ((e/d)*s,foot p)) 0 h₁).deriv.symm.trans h
  rw [mul_zero,show (e/d,(0:Y)) = (e/d) • ((1,0) : ℝ × Y) by simp [Prod.smul_mk],
    map_smul,smul_eq_mul] at h₂
  exact (mul_eq_zero.mp h₂).resolve_left (div_pos C.he hd).ne'

theorem moving_direction (hv : InBall H δ V) (hw : InBall H δ B)
    (ho : OnPath H (e^2) t (H + e • V))
    (hfix : ∀ y ∈ disk, fderiv ℝ (C.pulled V B t) (0,y) (1,0) = 0)
    {Y₀ : ℝ → Y} (hd : DifferentiableAt ℝ Y₀ 0) (hy : ∀ᶠ s in 𝓝 0, Y₀ s ∈ disk) :
    HasDerivAt (fun s => C.pulled V B t (s,Y₀ s)) 0 0 := by
  have hy₀ := hy.self_of_nhds
  have hf := (C.pulled_diff hv hw hy₀ t).hasFDerivAt
  have hz : (fun s => C.pulled V B t (0,Y₀ s)) =ᶠ[𝓝 0] fun _ => 0 :=
    hy.mono fun _ h => C.pulled_zero hv ho B h
  have h₁ := (hf.comp_hasDerivAt (f := fun s => (0,Y₀ s)) 0
    ((hasDerivAt_const _ _).prodMk hd.hasDerivAt)).unique
      ((hasDerivAt_const _ _).congr_of_eventuallyEq hz)
  have h := hf.comp_hasDerivAt (f := fun s => (s,Y₀ s)) 0
    ((hasDerivAt_id' 0).prodMk hd.hasDerivAt)
  rw [show ((1:ℝ),deriv Y₀ 0) = (1,(0:Y)) + (0,deriv Y₀ 0) by simp [Prod.mk_add_mk],
    map_add,hfix _ hy₀,h₁,zero_add] at h
  exact h

theorem at_moving_zero (hv : InBall H δ V) (hw : InBall H δ B)
    (hs : |s| < e) (hq : 0 ≤ q.2) (hn : q ≠ 0) (hz : (H + e • V + s • B) q = 0)
    (t : ℝ) :
    (C.G q).1 ∈ disk ∧ 0 < (C.G q).2.2 ∧ ContDiffAt ℝ ∞ C.G q ∧
    residual H (e^2) t (H + e • V + s • B) q =
      1/(C.G q).2.2 * C.pulled V B t (s,(C.G q).1) := by
  obtain ⟨y,hy,a,ha,he,hb⟩ := C.represent hv hw hs hq hn hz
  subst q
  rw [C.g_at hy hb ha]
  exact ⟨hy,ha,(C.g_near hy hb ha).self_of_nhds.2.1,
    C.residual_dilate (var_add (var_add (varH C.hh) hv.1 e) hw.1 s) hy hb ha t⟩

theorem kernel (hv : InBall H δ V) (ho : OnPath H (e^2) t (H + e • V))
    (hsm : Smooth v) (hlin : ∀ p ∈ shell k, linear (C.model V t).op 0 0 v p = 0)
    (hd : 0 < d) (hw : InBall H δ B)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = d * v p) :
    ¬ Detected H (e^2) t (H + e • V) B := by
  rintro ⟨q,hq,hz,hne⟩
  apply hne
  have hf := hq.differentiableAt (by simp)
  rw [remove_quad C.hh (var_add (varH C.hh) hv.1 e) hw.1 hf hz.self_of_nhds.2.1]
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, |s| < e :=
    continuousAt_id.abs.eventually (gt_mem_nhds (by simpa using C.he))
  have h := (hsmall.and hz).mono fun s hs =>
    C.at_moving_zero hv hw hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 t
  have h₀ := h.self_of_nhds
  have hg : DifferentiableAt ℝ (C.G ∘ q) 0 :=
    (h₀.2.2.1.differentiableAt (by simp)).comp 0 hf
  have hy : ∀ᶠ s in 𝓝 (0:ℝ), (C.G (q s)).1 ∈ disk := h.mono fun _ hi => hi.1
  have h₁ := C.moving_direction hv hw ho (fun _ h => C.fixed_direction hv hw hsm hd htr hlin h)
    (Y₀ := fun s => (C.G (q s)).1) hg.fst hy
  have h₂ : DifferentiableAt ℝ (fun s => 1/(C.G (q s)).2.2) 0 :=
    (differentiableAt_const (1:ℝ)).div hg.snd.snd h₀.2.1.ne'
  have he : (fun s => residual H (e^2) t (H + e • V + s • B) (q s)) =ᶠ[𝓝 0]
      fun s => 1/(C.G (q s)).2.2 * C.pulled V B t (s,(C.G (q s)).1) :=
    h.mono fun _ hi => hi.2.2.2
  rw [he.deriv_eq,(h₂.hasDerivAt.fun_mul h₁).deriv, C.pulled_zero hv ho B h₀.1]
  ring

