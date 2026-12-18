import Submission.Lib.CliffordPrescribedPath
import Submission.Obl.Clifford__prescribedLocalStep.Detect

/-! # Joint evaluations and simple scalar tests on a moving zero set -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordJacobi (Point Q space point_ne)
open Submission.Lib.CliffordGauge (InBall StrictBall JetBounds)
open Submission.Obl.Clifford__continueProfile
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep

variable {H V : Profile} {f : Scalar} {t : ℝ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {A : B → Profile} {x : B} {q : B → Point}

theorem joint_force (hf : SmoothOdd f) (ha : Smooth A)
    (hq : ContDiffAt ℝ ∞ q x) (hp : q x ≠ 0) (hr : 0 < Q (A x) (q x)) :
    ContDiffAt ℝ ∞ (fun u => force f (A u) (q u)) x := by
  have hD : ContDiffAt ℝ ∞ (fun u => fderiv ℝ (A u) (q u)) x :=
    ContDiffAt.fderiv (n := ∞) (f := A) (ha _ _ hp) hq (by simp)
  have hg : ContDiffAt ℝ ∞ (fun u => gx (A u) (q u)) x :=
    contDiffAt_pi.mpr fun i => hD.clm_apply (contDiffAt_const (c := space i))
  exact (drive_smooth hf hp (x := gx (A x) (q x)) hr).comp
    (f := fun u => (q u,gx (A u) (q u))) x (hq.prodMk hg)

/-- A scale of order two is invisible in a first variation. -/
theorem ignore_quadratic {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ ∞ F (0,0)) (c : ℝ) :
    deriv (fun s : ℝ => F (c*s^2,s)) 0 = deriv (fun s : ℝ => F (0,s)) 0 := by
  have h : HasDerivAt (fun s : ℝ => c*s^2) 0 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul c
  have d := h.prodMk (hasDerivAt_id' (0:ℝ))
  have d' := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (hasDerivAt_id' (0:ℝ))
  have hf := (hF.differentiableAt (by simp)).hasFDerivAt
  have hg : HasFDerivAt F (fderiv ℝ F (0,0)) (c*(0:ℝ)^2,0) := by simpa using hf
  exact (hg.comp_hasDerivAt (f := fun s => (c*s^2,s)) 0 d).deriv.trans (hf.comp_hasDerivAt (f := fun s => (0,s)) 0 d').deriv.symm

variable [CompleteSpace B]

/-- Follow a test point in an arbitrary smooth parameter family. -/
theorem follow_test (ha : Smooth A) {p : Point} (hs : 0 < p.2) (hz : A x p = 0)
    (hr : 0 < Q (A x) p) :
    ∃ q : B → Point, q x = p ∧ ContDiffAt ℝ ∞ q x ∧
      ∀ᶠ u in 𝓝 x, 0 ≤ (q u).2 ∧ q u ≠ 0 ∧ A u (q u) = 0 := by
  have hni : fderiv ℝ (A x) p (gx (A x) p,0) ≠ 0 := by
    rw [fderiv_dot]
    exact hr.ne'
  obtain ⟨r,h0,hd,he⟩ := follow_zero ha (point_ne hs) hz hni
  let q : B → Point := fun u => p + r u • (gx (A x) p,(0:ℝ))
  have hx : q x = p := by simp [q,h0]
  have hc : ContDiffAt ℝ ∞ q x := by unfold q; fun_prop
  refine ⟨q,hx,hc,?_⟩
  filter_upwards [he] with u hu
  have hu' : 0 < (q u).2 := by simpa [q] using hs
  exact ⟨hu'.le,point_ne hu',hu⟩


open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected DetectsAtZero Clear Allowed samples)

open Submission.Lib.CliffordGraph (Shape Prescribed profile)
open Submission.Lib.CliffordTransport (KernelTest)

theorem detectsAtZero {g : Scalar} (hf : SmoothOdd f) (hg : Shape g) (he : Prescribed f t g)
    (hk : KernelTest f t g) : DetectsAtZero f t (profile g) :=
  fun _ hv hm => detects hf hg he hk hv hm

omit [CompleteSpace B] in
theorem path_smooth (hf : SmoothOdd f) (hh : Admissible H) (ha : Smooth A)
    (hq : ContDiffAt ℝ ∞ q x) (hp : q x ≠ 0) (hr : 0 < Q (A x) (q x))
    {l u b : B → ℝ} (hl : ContDiffAt ℝ ∞ l x) (hu : ContDiffAt ℝ ∞ u x)
    (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun z => residual f t H (l z) (u z) (b z) (A z) (q z)) x :=
  (residual_smooth hh ha hq hp hl hb).sub ((contDiffAt_const.sub hu).mul
    (joint_force hf ha hq hp hr))

theorem test_deriv (hf : SmoothOdd f) (hh : Admissible H) {p : Point}
    (hp : p ≠ 0) (hz : H p = 0) (hs : 0 ≤ p.2) (hv : Variation V)
    {γ : ℝ → Point} (hγ : ContDiffAt ℝ ∞ γ 0) (h0 : γ 0 = p) (c b : ℝ) :
    deriv (fun s : ℝ => residual f t H (c*s^2) 0 b (H+s • V) (γ s)) 0 =
      deriv (fun s : ℝ => field f t (H+s • V) (γ s)) 0 := by
  let A := fun z : ℝ × ℝ => H + z.2 • V
  let q := fun z : ℝ × ℝ => γ z.2
  have cv : Smooth (fun _ : ℝ × ℝ => V) :=
    fun z y hn => (hv.1.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).comp
      (f := Prod.snd) (z,y) contDiffAt_snd
  have ca : Smooth A := (smooth_const hh).add (cv.smul contDiff_snd)
  have cq : ContDiffAt ℝ ∞ q (0,0) := hγ.comp (f := Prod.snd) _ contDiffAt_snd
  have cq0 : q (0,0) = p := h0
  have hp' : q (0,0) ≠ 0 := cq0.trans_ne hp
  have hr : 0 < Q (A (0,0)) (q (0,0)) := by
    rw [cq0,show A (0,0) = H by simp [A]]
    exact hh.regular _ hs hp hz
  let F := fun z : ℝ × ℝ => residual f t H z.1 0 b (A z) (q z)
  have hF : ContDiffAt ℝ ∞ F (0,0) :=
    path_smooth hf hh ca cq hp' hr contDiffAt_fst contDiffAt_const contDiffAt_const
  refine (ignore_quadratic hF c).trans ?_
  congr 1
  funext s
  change residual f t H 0 0 b (H+s • V) (γ s) = field f t (H+s • V) (γ s)
  rw [Submission.Lib.CliffordPrescribedPath.residual,residual_def,sub_self,mul_zero,sub_zero,
    sub_zero]
  rfl


theorem on_zero (he : Forced f t H) (b : ℝ) : OnPath f t H 0 0 b H := by
  intro p hs hp hz
  rw [Submission.Lib.CliffordPrescribedPath.residual,residual_def,sub_self,mul_zero,sub_zero,
    sub_zero,he p hs hp hz]
  exact sub_self _

/-- In a smooth parameter family, test along the last variable. At the
base parameter its shift is zero and its operator scale is quadratic.
At all nearby parameters the derivative still detects the variation,
and two path solutions with the same parameter must coincide locally. -/
theorem test_path (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hd : DetectsAtZero f t H) {D : B × ℝ → Profile} (hD : Smooth D)
    {l u b : B × ℝ → ℝ} (hl : ContDiff ℝ ∞ l) (hu : ContDiff ℝ ∞ u)
    (hb : ContDiff ℝ ∞ b) (hv : Variation V) (hm : Moves H V)
    (h0 : ∀ s : ℝ, D (x,s) = H + s • V) {c r : ℝ}
    (hx : ∀ s : ℝ, l (x,s) = c*s^2 ∧ u (x,s) = 0 ∧ b (x,s) = r) :
    (∀ᶠ a in 𝓝 x, ∃ γ : ℝ → Point, ContDiffAt ℝ 1 γ 0 ∧
      (∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ (γ s).2 ∧ γ s ≠ 0 ∧ D (a,s) (γ s) = 0) ∧
      deriv (fun s : ℝ => residual f t H (l (a,s)) (u (a,s)) (b (a,s))
        (D (a,s)) (γ s)) 0 ≠ 0) ∧
    ∀ᶠ z : B × ℝ in 𝓝 (x,0),
      OnPath f t H (l (z.1,0)) (u (z.1,0)) (b (z.1,0)) (D (z.1,0)) →
      OnPath f t H (l z) (u z) (b z) (D z) → z.2 = 0 := by
  obtain ⟨p,hs,hp,hz,hp'⟩ := hd V hv hm
  have hx0 : D (x,0) = H := by rw [h0,zero_smul,add_zero]
  have hr : 0 < Q (D (x,0)) p := by rw [hx0]; exact hh.regular p hs.le hp hz
  obtain ⟨q,hq,cq,eq⟩ := follow_test hD hs (hx0.symm ▸ hz) hr
  let F (z : B × ℝ) := residual f t H (l z) (u z) (b z) (D z) (q z)
  have cf : ContDiffAt ℝ ∞ F (x,0) :=
    path_smooth hf hh hD cq (hq.trans_ne hp) (by rw [hq]; exact hr)
      hl.contDiffAt hu.contDiffAt hb.contDiffAt
  have hf0 : F (x,0) = 0 := by
    unfold F
    rw [hq,hx0,(hx 0).1,(hx 0).2.1,(hx 0).2.2,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact on_zero he r p hs.le hp hz
  have df : deriv (fun s => F (x,s)) 0 ≠ 0 := by
    let γ (s : ℝ) := q (x,s)
    have cg : ContDiffAt ℝ ∞ γ 0 := cq.comp (f := fun s => (x,s)) 0 (by fun_prop)
    have eg : ∀ᶠ s : ℝ in 𝓝 0, (H+s • V) (γ s) = 0 := by
      have h : Tendsto (fun s : ℝ => (x,s)) (𝓝 0) (𝓝 (x,0)) :=
        (continuous_const.prodMk continuous_id).continuousAt
      filter_upwards [h.eventually eq] with s e
      rw [← h0]
      exact e.2.2
    have e : (fun s => F (x,s)) =
        fun s => residual f t H (c*s^2) 0 r (H+s • V) (γ s) := by
      funext s
      unfold F
      rw [(hx s).1,(hx s).2.1,(hx s).2.2,h0]
    rw [e,test_deriv hf hh hp hz hs.le hv cg hq]
    exact hp' γ hq (cg.differentiableAt (by simp)) eg
  obtain ⟨hd',hu'⟩ := simple cf hf0 df
  have ct : Tendsto (fun a => (a,(0:ℝ))) (𝓝 x) (𝓝 (x,0)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  constructor
  · have hc := (cq.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)
    rw [nhds_prod_eq] at eq
    filter_upwards [hd',ct.eventually hc,eq.curry] with a ha h1 h2
    exact ⟨fun s => q (a,s),h1.comp (f := fun s => (a,s)) 0 (by fun_prop),h2,ha⟩
  · have ht := ct.comp (continuous_fst.continuousAt (x := (x,(0:ℝ)))).tendsto
    filter_upwards [hu',eq,ht.eventually eq] with z hu' h h' a b'
    exact hu' (a _ h'.1 h'.2.1 h'.2.2) (b' _ h.1 h.2.1 h.2.2)

end Submission.Obl.Clifford__prescribedLocalStep
