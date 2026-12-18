import Submission.Obl.Clifford__collarJetBounds.RimSymbol.Algebra

/-! # The local law from an affine tangent graph -/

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

def point (b : Move) (z : Args) := b (z.1,-z.2.2.2.1)
def backMap (H : Profile) (b : Move) (z : Args) (y : Point) := b (y,H z.1)
def alongMap (b : Move) (z : Args) (s : ℝ) := b (z.1,s)
def G (H : Profile) (b : Move) (z : Args) :=
  graph H (fun _ => 1) (backMap H b z) (affine z.1 z.2.2.2)
def slope (H : Profile) (b : Move) (z : Args) := fderiv ℝ (G H b z) (point b z)
def jac (H : Profile) (b : Move) (z : Args) := fderiv ℝ (backMap H b z) (point b z)
def vec (H : Profile) (b : Move) (z : Args) := fderiv ℝ (alongMap b z) (H z.1) 1
def accel (H : Profile) (b : Move) (z : Args) :=
  fderiv ℝ (fderiv ℝ (alongMap b z)) (H z.1) 1 1

def A (H : Profile) (b : Move) (z : Args) :=
  total z.2.1 (point b z) (slope H b z) (jac H b z) (vec H b z)

def low (H : Profile) (b : Move) (z : Args) :=
  jetOp z.2.1 (point b z) (G H b z) -
    z.2.2.1 * (jetOp z.2.1 (point b z) H - jetOp 0 (point b z) H) + z.2.2.2.2 (accel H b z)

def law (H : Profile) (b : Move) : Law where
  spatial i j z := A H b z (pair (some i) (some j))
  mixed i z := divided (slope H b z) (jac H b z) (some i)
  normal z := divided (slope H b z) (jac H b z) none
  lower := low H b

structure Patch (H : Profile) (b : Move) (p : Point) (v : ℝ) : Prop where
  base : ContDiffAt ℝ ∞ H p
  base_ne : p ≠ 0
  end_ne : b (p,-v) ≠ 0
  at_end : ContDiffAt ℝ ∞ H (b (p,-v))
  move : ContDiffAt ℝ ∞ b (p,-v)
  back : ContDiffAt ℝ ∞ b (b (p,-v),H p)
  along : ContDiffAt ℝ ∞ b (p,H p)
  start : b (p,H p) = p
  finish : b (b (p,-v),H p) = p
  level : H (b (p,-v)) = -v
  height : (b (p,-v)).2 = p.2
  back_ht : ∀ᶠ y in 𝓝 (b (p,-v),H p), (b y).2 = y.1.2
  along_ht : ∀ᶠ y in 𝓝 (p,H p), (b y).2 = y.1.2

theorem patch_near (hh : Admissible H) (ho : o ≠ 0) (hz : H o = 0) (hb : Fiber H δ o b) :
    ∀ᶠ y in 𝓝 (o,(0:ℝ)), Patch H b y.1 y.2 := by
  have hn : Tendsto (fun y : Point × ℝ => (y.1,-y.2)) (𝓝 (o,0)) (𝓝 (o,0)) := by
    simpa only [Pi.neg_apply,neg_zero] using (continuous_fst.prodMk continuous_snd.neg).tendsto (o,(0:ℝ))
  have hbo : b (o,0) = o := by simpa only [hz] using hb.self.self_of_nhds
  have hm : Tendsto (fun y : Point × ℝ => b (y.1,-y.2)) (𝓝 (o,0)) (𝓝 o) := by
    have hc := hb.smooth.self_of_nhds.continuousAt.tendsto
    rw [hbo] at hc
    exact hc.comp hn
  have he := regular_near hh.smooth ho
  have hf := he.self_of_nhds.continuousAt.tendsto
  rw [hz] at hf
  have hs := (continuous_fst.tendsto (o,(0:ℝ))).prodMk_nhds (hf.comp (continuous_fst.tendsto _))
  have ht := hm.prodMk_nhds (hf.comp (continuous_fst.tendsto _))
  have hne : ∀ᶠ p in 𝓝 o, p ≠ 0 := eventually_ne_nhds ho
  filter_upwards [continuousAt_fst.eventually he,continuousAt_fst.eventually hne,hm.eventually hne,
    hm.eventually he,hn.eventually hb.smooth,ht.eventually hb.smooth,hs.eventually hb.smooth,
    continuousAt_fst.eventually hb.self,hn.eventually hb.back,hn.eventually hb.level,
    hn.eventually hb.height,ht.eventually hb.height.eventually_nhds,
    hs.eventually hb.height.eventually_nhds]
    with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,h₁₃⟩

def At (H : Profile) (b : Move) (z : Args) := Patch H b z.1 z.2.2.2.1

theorem back_smooth (h : At H b z) : ContDiffAt ℝ ∞ (backMap H b z) (point b z) :=
  (show Patch H b z.1 z.2.2.2.1 from h).back.comp (f := fun y : Point => (y,H z.1)) (point b z)
    (contDiffAt_id.prodMk contDiffAt_const)

theorem along_smooth (h : At H b z) : ContDiffAt ℝ ∞ (alongMap b z) (H z.1) :=
  (show Patch H b z.1 z.2.2.2.1 from h).along.comp _ (contDiffAt_const.prodMk contDiffAt_id)

theorem jac_height (h : At H b z) (v : Point) : (jac H b z v).2 = v.2 := by
  have hh := back_smooth h
  have hc : ContinuousAt (fun y : Point => (y,H z.1)) (point b z) := by fun_prop
  let s := ContinuousLinearMap.snd ℝ X ℝ
  have hd := s.hasFDerivAt.comp (point b z) (hh.differentiableAt (by simp)).hasFDerivAt
  have he : s =ᶠ[𝓝 (point b z)] s ∘ backMap H b z := by
    unfold At at h
    exact (hc.eventually h.back_ht).mono fun _ hy => hy.symm
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).unique s.hasFDerivAt) v

theorem vec_height (h : At H b z) : (vec H b z).2 = 0 := by
  have hh := along_smooth h
  have hc : ContinuousAt (fun y : ℝ => (z.1,y)) (H z.1) := by fun_prop
  let s := ContinuousLinearMap.snd ℝ X ℝ
  have hd := s.hasFDerivAt.comp (H z.1) (hh.differentiableAt (by simp)).hasFDerivAt
  have he : (fun _ => z.1.2) =ᶠ[𝓝 (H z.1)] s ∘ alongMap b z := by
    unfold At at h
    exact (hc.eventually h.along_ht).mono fun _ hy => hy.symm
  exact DFunLike.congr_fun ((hd.congr_of_eventuallyEq he).unique (hasFDerivAt_const ..)) 1

theorem entries (h : At H b z) (i j : Index) :
    (law H b).entry z i j = A H b z (pair i j) := by
  have ht (k : Index) : A H b z (pair none k) =
      factor z * divided (slope H b z) (jac H b z) k := by
    rw [A,height _ _ _ (jac_height h) (vec_height h)]
    have he : (point b z).2 = z.1.2 := (show Patch H b z.1 z.2.2.2.1 from h).height
    rw [he]
    rfl
  cases i <;> cases j
  · exact (ht none).symm
  · exact (ht _).symm
  · rw [A,symm]
    exact (ht _).symm
  · rfl

theorem slope_jac_smooth (h : At H b z) :
    ContDiffAt ℝ ∞ (point b) z ∧
    ContDiffAt ℝ ∞ (Function.uncurry (G H b)) (z,point b z) ∧
    ContDiffAt ℝ ∞ (slope H b) z ∧ ContDiffAt ℝ ∞ (jac H b) z := by
  unfold At at h
  have hp : ContDiffAt ℝ ∞ (point b) z :=
    h.move.comp (f := fun a : Args => (a.1,-a.2.2.2.1)) z (by fun_prop)
  have hh : ContDiffAt ℝ ∞ H (point b z) := h.at_end
  let x := (z,point b z)
  have hy : ContDiffAt ℝ ∞ (Function.uncurry (backMap H b)) x :=
    h.back.comp (f := fun y : Args × Point => (y.2,H y.1.1)) x
      (contDiffAt_snd.prodMk (h.base.comp x contDiffAt_fst.fst))
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (G H b)) x :=
    (hh.comp x contDiffAt_snd).add (contDiffAt_const.mul
      (contDiffAt_fst.snd.snd.snd.fst.add (contDiffAt_fst.snd.snd.snd.snd.clm_apply
        (hy.sub contDiffAt_fst.fst))))
  exact ⟨hp,hg,ContDiffAt.fderiv (f := G H b) hg hp (by simp),
    ContDiffAt.fderiv (f := backMap H b) hy hp (by simp)⟩

theorem vec_accel_smooth (h : At H b z) :
    ContDiffAt ℝ ∞ (vec H b) z ∧ ContDiffAt ℝ ∞ (accel H b) z := by
  unfold At at h
  have hh : ContDiffAt ℝ ∞ (fun y : Args => H y.1) z := h.base.comp z contDiffAt_fst
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (alongMap b)) (z,H z.1) :=
    h.along.comp (f := fun x : Args × ℝ => (x.1.1,x.2)) (z,H z.1)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (alongMap b y) (H y.1)) z :=
    ContDiffAt.fderiv (f := alongMap b) hg hh (by simp)
  have he : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ (alongMap b y)) (H y.1)) z :=
    ContDiffAt.fderiv (f := fun y => fderiv ℝ (alongMap b y)) (fd_param hg) hh (by simp)
  exact ⟨hd.clm_apply (contDiffAt_const (c := 1)),
    (he.clm_apply (contDiffAt_const (c := 1))).clm_apply (contDiffAt_const (c := 1))⟩

theorem coeff_smooth (h : At H b z) :
    (∀ i j, ContDiffAt ℝ ∞ ((law H b).spatial i j) z ∧
      (law H b).spatial i j z = (law H b).spatial j i z) ∧
    (∀ i, ContDiffAt ℝ ∞ ((law H b).mixed i) z) ∧
    ContDiffAt ℝ ∞ (law H b).normal z ∧ ContDiffAt ℝ ∞ (law H b).lower z := by
  obtain ⟨hp,hg,hd,hj⟩ := slope_jac_smooth h
  obtain ⟨hc,ha⟩ := vec_accel_smooth h
  have hm (i : Index) : ContDiffAt ℝ ∞
      (fun y => divided (slope H b y) (jac H b y) i) z := by
    exact ContDiffAt.sum fun k _ => (hd.clm_apply (contDiffAt_const (c := space k))).mul
      ((component i).contDiff.contDiffAt.comp z (hj.clm_apply (tang_sm hd (some k) none)))
  have hl : ContDiffAt ℝ ∞ (fun y : Args => y.2.1) z := contDiffAt_snd.fst
  have hA : ContDiffAt ℝ ∞ (A H b) z :=
    (principal_sm hl hp hd hj).add (quad_sm.contDiffAt.comp z hc)
  refine ⟨fun i j => ⟨hA.clm_apply (contDiffAt_const (c := pair (some i) (some j))),
    symm ..⟩,fun i => hm (some i),hm none,?_⟩
  unfold At at h
  have hh : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : Args => H)) (z,point b z) :=
    h.at_end.comp (z,point b z) contDiffAt_snd
  exact ((jetOp_sm hl hp hg).sub (contDiffAt_snd.snd.fst.mul
    ((jetOp_sm hl hp hh).sub (jetOp_sm contDiffAt_const hp hh)))).add
      (contDiffAt_snd.snd.snd.snd.clm_apply ha)

end Submission.Obl.Clifford__collarJetBounds.RimSymbol
