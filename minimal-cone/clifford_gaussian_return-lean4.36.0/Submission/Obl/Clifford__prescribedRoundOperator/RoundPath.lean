import Submission.Obl.Clifford__prescribedRoundOperator.RoundLaw

/-! # Transport of solutions and variations to the round operator -/
open CliffordGaussianReturn hiding disk
open Filter Set
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGauge (InBall unitSection Point tube)
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open Submission.Lib.CliffordStationary (Symm flip flip_apply)
open Submission.Lib.CliffordGraph (Scalar SmoothOdd coord rad rad_pos rad_smooth coord_smooth)
open Submission.Lib.CliffordJacobi (regular_near)
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed)
open Submission.Obl.Clifford__roundOperator
open Submission.Obl.Clifford__interiorJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedRoundOperator.Round

variable {H V B : Profile} {δ e t a b r s : ℝ} {J : Y → X} {k N : ℕ}

variable {f : Scalar} {p p' : Pt k} {x : W k} {u : Fn k} {y : Y} {θ : ℝ}

open Submission.Lib.CliffordGraph (coord_scale rad_rescale gx_closed)
open Submission.Lib.CliffordStationary (trivial)
open Submission.Lib.CliffordPrescribedPath (force)
variable (C : Geo H δ J k e)

theorem dilate_force {U : Profile} (hu : Variation U) {q : Point}
    (hs : 0 ≤ q.2) (hn : q ≠ 0) (ha : 0 < a) :
    force f U (Frame.dilate a q) = 1/a * force f U q := by
  have h : gx U (Frame.dilate a q) = gx U q :=
    (gx_closed hu trivial ha hs hn).trans (one_smul _ _)
  unfold force Submission.Lib.CliffordJacobi.Q
  rw [h]
  rcases q with ⟨x,s⟩
  unfold Frame.dilate
  rw [coord_scale x hs ha,rad_rescale x hs ha]
  ring

theorem dilate_path {U : Profile} (hu : Variation U) (hy : y ∈ disk)
    (hs : |r| < 2*e) (ha : 0 < a) (u b : ℝ) :
    residual f t H (scale k) u b U (Frame.dilate a (C.atHeight y r)) =
      1/a * residual f t H (scale k) u b U (C.atHeight y r) := by
  have hz := C.residual_dilate hu hy hs ha b
  rw [C.sq] at hz
  have hq : 0 ≤ (C.atHeight y r).2 := (C.on_base hy).1.1
  simp only [Submission.Lib.CliffordPrescribedPath.residual,hz,dilate_force hu hq (C.ne hy hs) ha]
  ring

theorem path (hv : InBall H δ V) (hw : InBall H δ B) (hu : UnitBall u) (ha : |a| < 1)
    (hop : ∀ p ∈ shell k, applyOp (forcedOp (C.model V (1-θ)) f t s θ) r (a • u) p = 0)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = V (base J (foot p)) + a * u p) :
    OnPath f t H (scale k) ((θ+r)*s) (1-(θ+r)) (H+e • B) := by
  have hB := var_add (varH C.hh) hw.1 e
  have hm (x : W k) (hx : C.Valid x) :
      (H + e • B) (orbit (scale k) x) = (H + e • V) (orbit (scale k) x) +
        e * (C.coords x).2.2 * (a • u) (C.project x) := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx.trace hw,hx.trace hv,htr _ hx.shell]
    ring
  intro q hq hn hz
  obtain ⟨y,hy,d,hd,rfl,hs⟩ := C.represent hw hw (s := 0) (by simpa using C.he)
    hq hn (by simpa using hz)
  obtain ⟨p,hp,rfl⟩ := shell_of_disk C.hk hy
  have hx := hop _ hp
  rw [transfer C hv hp (Submission.Lib.CliffordRotations.smooth_scale a hu.1)
    (Geo.small_smul hu ha hp) hB hm] at hx
  rw [dilate_path C hB hy hs hd]
  have ht : -(e * B (base J (foot p)) + 0 * B (base J (foot p))) =
      heightV J e V (foot p) ((a • u) p) := by
    rw [zero_mul,add_zero,htr _ hp]
    rfl
  rw [ht,hx,mul_zero]

def value (f : Scalar) (t s θ : ℝ) (V B : Profile) (z : ℝ × Y) :=
  residual f t H (scale k) (θ*s) (1-θ) (H+e • V+z.1 • B) (C.target V B z)

theorem value_zero (hv : InBall H δ V)
    (ho : OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V))
    (B : Profile) (hy : y ∈ disk) : value C f t s θ V B (0,y) = 0 := by
  have hs : |heightV J e V y 0| < 2*e := C.bound hy hv (by simp)
  simp only [value,C.at_zero,zero_smul,add_zero]
  apply ho (C.atHeight y (heightV J e V y 0)) (C.on_base hy).1.1 (C.ne hy hs)
  rw [Pi.add_apply,C.val hy hs,Pi.smul_apply,C.trace hy hs hv]
  simp [heightV]

theorem value_smooth (hf : SmoothOdd f) (hv : InBall H δ V) (hw : InBall H δ B)
    (hy : y ∈ disk) : DifferentiableAt ℝ (value C f t s θ V B) (0,y) := by
  let q := C.target V B
  let g := fun z : ℝ × Y => gx (H+e • V+z.1 • B) (q z)
  have hq : ContDiffAt ℝ ∞ q (0,y) := C.target_sm hv hw hy
  have hs : |heightV J e V y 0| < 2*e := C.bound hy hv (by simp)
  have hn : q (0,y) ≠ 0 := (C.at_zero V B y).trans_ne (C.ne hy hs)
  have hg : g (0,y) ≠ 0 := by
    simp only [g,q,zero_smul,add_zero,C.at_zero]
    exact fibre_gradient C hv hy hs
  have cg : ContDiffAt ℝ ∞ g (0,y) := by
    let F := fun z : ℝ × Y => H+e • V+z.1 • B
    have c₁ := (regular_near (var_add (varH C.hh) hv.1 e).1 hn).self_of_nhds
    have c₂ := (regular_near hw.1.1 hn).self_of_nhds
    have cF : ContDiffAt ℝ ∞ (Function.uncurry F) ((0,y),q (0,y)) :=
      (c₁.comp (f := Prod.snd) ((0,y),q (0,y)) contDiffAt_snd).add (contDiffAt_fst.fst.smul (c₂.comp (f := Prod.snd) ((0,y),q (0,y)) contDiffAt_snd))
    have cd := ContDiffAt.fderiv (n := ∞) (f := F) cF hq (by simp)
    exact contDiffAt_pi.mpr fun i => cd.clm_apply
      (contDiffAt_const (c := Submission.Lib.CliffordJacobi.space i))
  have hf' := (power_smooth hf hq cg hn hg).differentiableAt (by simp)
  unfold value
  rw [← C.sq]
  exact (C.pulled_diff hv hw hy (1-θ)).sub (hf'.const_mul (t-θ*s))


theorem fixed_test (hv : InBall H δ V) (hw : InBall H δ B)
    {v : Fn k} (hsm : Smooth v) {d : ℝ} (hd : 0 < d)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = d*v p)
    (hlin : ∀ p ∈ shell k, linear (forcedOp (C.model V (1-θ)) f t s θ) 0 0 v p = 0)
    (hy : y ∈ disk) : deriv (fun a => value C f t s θ V B (a,y)) 0 = 0 := by
  obtain ⟨p,hp,rfl⟩ := shell_of_disk C.hk hy
  let Q := forcedOp (C.model V (1-θ)) f t s θ
  let g (a : ℝ) := value C f t s θ V B (a,foot p)
  have he : (fun a : ℝ => applyOp Q 0 (0+a • v) p) =ᶠ[𝓝 0]
      (fun a => g ((e/d)*a)) := by
    have hc : Continuous (fun a : ℝ => |(a • v) p|) := by
      simp only [Pi.smul_apply,smul_eq_mul]
      fun_prop
    have hx : |((0:ℝ) • v) p| < 1 := by simp
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx)] with a ha
    have hscale : ∀ z : ℝ, e/d*a*(d*z) = e*(a*z) := by intro z; field_simp
    have hB := var_add (var_add (varH C.hh) hv.1 e) hw.1 (e/d*a)
    have hV (x : W k) (h : C.Valid x) :
        (H + e • V + (e/d*a) • B) (orbit (scale k) x) =
          (H+e • V) (orbit (scale k) x) + e*(C.coords x).2.2*(a • v) (C.project x) := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,h.trace hw,htr _ h.shell]
      rw [mul_left_comm (e/d*a) _ (d*v (C.project x)),hscale]
      ring
    unfold Q
    rw [zero_add,transfer C hv hp (Submission.Lib.CliffordRotations.smooth_scale a hsm) ha
      hB hV,add_zero]
    have hh : heightV J e V (foot p) ((a • v) p) =
        -(e*V (base J (foot p)) + e/d*a*B (base J (foot p))) := by
      rw [htr p hp,hscale,heightV,Pi.smul_apply,smul_eq_mul,mul_add]
    rw [hh]
    rfl
  have hh := he.deriv_eq.symm.trans (hlin p hp)
  rw [deriv_comp_mul_left (e/d) g,mul_zero,smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (div_pos C.he hd).ne'

theorem moving_test {F : ℝ × Y → ℝ}
    {y : ℝ → Y} (hy : DifferentiableAt ℝ y 0) (hF : DifferentiableAt ℝ F (0,y 0))
    (hz : ∀ᶠ a in 𝓝 (0:ℝ), F (0,y a) = 0)
    (hd : deriv (fun a => F (a,y 0)) 0 = 0) :
    HasDerivAt (fun a => F (a,y a)) 0 0 := by
  have hx := hasDerivAt_id' (0:ℝ)
  have h₁ : fderiv ℝ F (0,y 0) (1,0) = 0 :=
    (hF.hasFDerivAt.comp_hasDerivAt (f := fun a => (a,y 0)) 0
      (hx.prodMk (hasDerivAt_const _ _))).deriv.symm.trans hd
  have h₂ : fderiv ℝ F (0,y 0) (0,deriv y 0) = 0 :=
    (hF.hasFDerivAt.comp_hasDerivAt (f := fun a => (0,y a)) 0
      ((hasDerivAt_const _ _).prodMk hy.hasDerivAt)).unique
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hz)
  have hs : fderiv ℝ F (0,y 0) (1,deriv y 0) = 0 := by
    simpa only [← map_add,Prod.mk_add_mk,zero_add,add_zero] using congrArg₂ (· + ·) h₁ h₂
  nth_rw 1 [← hs]
  exact hF.hasFDerivAt.comp_hasDerivAt (f := fun a => (a,y a)) 0 (hx.prodMk hy.hasDerivAt)

theorem evaluation_at_zero (hv : InBall H δ V) (hw : InBall H δ B) (ha : |a| < e)
    {q : Point} (hs : 0 ≤ q.2) (hn : q ≠ 0) (hz : (H+e • V+a • B) q = 0) :
    (C.G q).1 ∈ disk ∧ 0 < (C.G q).2.2 ∧ ContDiffAt ℝ ∞ C.G q ∧
    residual f t H (scale k) (θ*s) (1-θ) (H+e • V+a • B) q =
      1/(C.G q).2.2 * value C f t s θ V B (a,(C.G q).1) := by
  obtain ⟨y,hy,d,hd,rfl,hr⟩ := C.represent hv hw ha hs hn hz
  have hD := var_add (var_add (varH C.hh) hv.1 e) hw.1 a
  rw [C.g_at hy hr hd]
  exact ⟨hy,hd,(C.g_near hy hr hd).self_of_nhds.2.1,dilate_path C hD hy hr hd _ _⟩


theorem correction {U : Profile} (hh : Admissible H) (hu : Variation U) (hb : Variation B)
    {q : ℝ → Point} (hq : DifferentiableAt ℝ q 0) (hn : q 0 ≠ 0) (l b : ℝ) :
    HasDerivAt (fun a : ℝ => Submission.Lib.CliffordGauge.residual H (l+a^2) b (U+a • B) (q a)
      - Submission.Lib.CliffordGauge.residual H l b (U+a • B) (q a)) 0 0 := by
  have diff (g : ℝ → ℝ) (hg : DifferentiableAt ℝ g 0) :
      DifferentiableAt ℝ (fun a : ℝ => Submission.Lib.CliffordGauge.residual H (g a) b
        (U+a • B) (q a)) 0 :=
    ((test_sm hh hu hb (t:=b) (w:=(0,g 0,q 0)) hn).differentiableAt (by simp)).comp 0
      (f := fun a => (a,g a,q a)) (differentiableAt_id.prodMk (hg.prodMk hq))
  have h := (diff (fun a=> l+a^2) (by fun_prop)).hasDerivAt.fun_sub
    (diff (fun _ => l) (by fun_prop)).hasDerivAt
  rw [remove_quad hh hu hb hq hn l b,sub_self] at h
  exact h

theorem kernel (hf : SmoothOdd f) (hv : InBall H δ V)
    (ho : OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V))
    {v : Fn k} (hsm : Smooth v)
    (hlin : ∀ p ∈ shell k, linear (forcedOp (C.model V (1-θ)) f t s θ) 0 0 v p = 0)
    {d : ℝ} (hd : 0 < d) (hw : InBall H δ B)
    (htr : ∀ p ∈ shell k, B (base J (foot p)) = d * v p) :
    ¬ Detected f t H (scale k) (θ*s) (1-θ) (H+e • V) B := by
  rintro ⟨q,hq,hz,hne⟩
  have hq' := hq.differentiableAt (by simp)
  have he := (continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<e by simpa using C.he))).and hz
  have h := he.mono fun a ha =>
    evaluation_at_zero C (f:=f) (t:=t) (θ:=θ) (s:=s) hv hw ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  have h0 := h.self_of_nhds
  let y : ℝ → Y := fun a => (C.G (q a)).1
  have hG : DifferentiableAt ℝ (C.G ∘ q) 0 := (h0.2.2.1.differentiableAt (by simp)).comp 0 hq'
  have hval := moving_test (F := value C f t s θ V B) (y:=y) hG.fst
    (value_smooth C hf hv hw h0.1) (h.mono fun _ hi => value_zero C hv ho B hi.1)
    (fixed_test C hv hw hsm hd htr hlin h0.1)
  have hfac : DifferentiableAt ℝ (fun a => 1/(C.G (q a)).2.2) 0 :=
    (differentiableAt_const (1:ℝ)).div hG.snd.snd h0.2.1.ne'
  have hfixed : HasDerivAt (fun a => residual f t H (scale k) (θ*s) (1-θ)
      (H+e • V+a • B) (q a)) 0 0 := by
    have hp := hfac.hasDerivAt.fun_mul hval
    have hy : y 0 ∈ disk := h0.1
    rw [value_zero C hv ho B hy,mul_zero,mul_zero,zero_add] at hp
    exact hp.congr_of_eventuallyEq (h.mono fun _ hi => hi.2.2.2)
  have hdiff := correction C.hh (var_add (varH C.hh) hv.1 e) hw.1 hq' hz.self_of_nhds.2.1
    (scale k) (1-θ)
  have hall := hdiff.fun_add hfixed
  rw [zero_add] at hall
  apply hne
  apply HasDerivAt.deriv
  apply hall.congr_of_eventuallyEq
  filter_upwards with a
  simp only [Submission.Lib.CliffordPrescribedPath.residual]
  ring

include C in
theorem at_geometry (hf : SmoothOdd f) (hv : InBall H δ V)
    (ho : OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V)) :
    Conclusion f t H δ J k e s θ V := by
  refine ⟨_,regular C hf hv ho,?_,?_⟩
  · intro v hEdge hlin B d hd hw htr
    exact kernel C hf hv ho hEdge.1.1 hlin hd hw htr
  · have ha : ∀ᶠ a in 𝓝 (0:ℝ), |a| < 1 :=
      continuousAt_id.abs.eventually (gt_mem_nhds (show |(0:ℝ)|<1 by simp))
    filter_upwards [mem_nhdsWithin_of_mem_nhds ha] with a h b _ u hu hop B hw htr
    exact path C hv hw hu h hop htr

theorem prescribedRoundOperator (f : Scalar) (t : ℝ) (H : Profile) (δ : ℝ) (J : Y → X)
    (hf : SmoothOdd f) (hh : Admissible H) (ht : Transverse H)
    (_he : Submission.Lib.CliffordPrescribedPath.Forced f t H) (hc : TubeChart H δ J) :
    ∀ᶠ N in atTop, ∀ k e, Allowed N k e → ∀ s ∈ Icc 0 e, ∀ θ ∈ Icc (0:ℝ) 1,
      ∀ V, InBall H δ V → OnPath f t H (scale k) (θ*s) (1-θ) (H+e • V) →
        Conclusion f t H δ J k e s θ V :=
  reduce_operator f t (fun C _ _ _ hv ho => at_geometry C hf hv ho) hh ht hc

end Submission.Obl.Clifford__prescribedRoundOperator.Round
