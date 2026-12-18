import Submission.Obl.Clifford__interiorJetBounds.ChartEqn.Graph

/-! Construction of the smooth elliptic equation in a chart. -/
open Filter Set CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
  Submission.Lib.CliffordElliptic Submission.Lib.CliffordInterior
open Submission.Lib.CliffordJacobi (regular_near)
noncomputable section
namespace Submission.Obl.Clifford__interiorJetBounds.ChartEqn

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fd_param {g : E → F → G} {p : E × F} (h : ContDiffAt ℝ ∞ (Function.uncurry g) p) :
    ContDiffAt ℝ ∞ (Function.uncurry (fun x => fderiv ℝ (g x))) p := by
  exact ContDiffAt.fderiv (f := fun y : E × F => g y.1) (g := Prod.snd) (n := ∞)
    (h.comp (p,p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)

def jetOp (l : ℝ) (p : Point) (H : Profile) : ℝ :=
  paired l p (fderiv ℝ H p) (dd H p) + rest l p (fderiv ℝ H p)

theorem jetOp_sm {x : E} {g : E → Profile} {p : E → Point} {l : E → ℝ}
    (hl : ContDiffAt ℝ ∞ l x) (hp : ContDiffAt ℝ ∞ p x)
    (h : ContDiffAt ℝ ∞ (Function.uncurry g) (x,p x)) :
    ContDiffAt ℝ ∞ (fun y => jetOp (l y) (p y) (g y)) x := by
  have hd : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (g y) (p y)) x :=
    ContDiffAt.fderiv (f := g) h hp (by simp)
  have hb : ContDiffAt ℝ ∞ (fun y => dd (g y) (p y)) x :=
    ContDiffAt.fderiv (f := fun y => fderiv ℝ (g y)) (fd_param (g := g) h) hp (by simp)
  exact (paired_sm hl hp hd hb).add (rest_sm hl hp hd)

variable {H : Profile} {δ b : ℝ} (C : Chart H δ b)

/-- Choose the point on the fiber using the value of the graph. -/
def atGraph (s : State Y) := C.γ (s.2.1,-s.2.2.2.1)

/-- Keeping only the affine part of the trace gives all lower order terms. -/
def affineGraph (s : State Y) := graph H C.R C.π (affine s.2.1 s.2.2.2)

def chartEqn : Eqn Y where
  A s := principal s.1 (atGraph C s) (fderiv ℝ (affineGraph C s) (atGraph C s))
    (fderiv ℝ C.π (atGraph C s))
  B s := jetOp s.1 (atGraph C s) (affineGraph C s) -
    s.2.2.1 * (jetOp s.1 (atGraph C s) H - jetOp 0 (atGraph C s) H)

theorem chart_pos {y : Y} (hy : y ∈ C.U) {h : ℝ} (hb : |h| < b) :
    0 < (C.γ (y,h)).2 := (C.height y hy h hb).symm ▸ C.pos y hy

theorem chart_H (ha : Admissible H) {y : Y} (hy : y ∈ C.U) {h : ℝ} (hb : |h| < b) :
    ContDiffAt ℝ ∞ H (C.γ (y,h)) :=
  (regular_near ha.smooth (fun he => (chart_pos C hy hb).ne' (congrArg Prod.snd he))).self_of_nhds

set_option maxHeartbeats 500000 in
theorem chart_sm (ha : Admissible H) (s : State Y) (hy : s.2.1 ∈ C.U)
    (hs : |s.2.2.2.1| < b) :
    ContDiffAt ℝ ∞ (chartEqn C).A s ∧ ContDiffAt ℝ ∞ (chartEqn C).B s := by
  have hn : |-s.2.2.2.1| < b := by rwa [abs_neg]
  have hp : ContDiffAt ℝ ∞ (atGraph C) s :=
    (C.smooth_γ _ hy _ hn).comp s (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd.fst.neg)
  have hh : ContDiffAt ℝ ∞ H (atGraph C s) := chart_H C ha hy hn
  have hR : ContDiffAt ℝ ∞ C.R (atGraph C s) := C.smooth_R _ hy _ hn
  have hπ : ContDiffAt ℝ ∞ C.π (atGraph C s) := C.smooth_π _ hy _ hn
  have hg : ContDiffAt ℝ ∞ (Function.uncurry (affineGraph C)) (s,atGraph C s) := by
    let p := (s, atGraph C s)
    exact (hh.comp p contDiffAt_snd).add ((hR.comp p contDiffAt_snd).mul
      (contDiffAt_fst.snd.snd.snd.fst.add (contDiffAt_fst.snd.snd.snd.snd.clm_apply
        ((hπ.comp p contDiffAt_snd).sub contDiffAt_fst.snd.fst))))
  have hd : ContDiffAt ℝ ∞ (fun s => fderiv ℝ (affineGraph C s) (atGraph C s)) s :=
    ContDiffAt.fderiv (f := affineGraph C) hg hp (by simp)
  have hh' : ContDiffAt ℝ ∞ (Function.uncurry (fun _ : State Y => H)) (s,atGraph C s) :=
    hh.comp (s,atGraph C s) contDiffAt_snd
  refine ⟨principal_sm contDiffAt_fst hp hd ((deriv_smooth hπ).comp s hp),?_⟩
  exact (jetOp_sm contDiffAt_fst hp hg).sub (contDiffAt_snd.snd.fst.mul
    ((jetOp_sm contDiffAt_fst hp hh').sub (jetOp_sm contDiffAt_const hp hh')))

theorem graph_transverse (ha : Admissible H) {y : Y} (hy : y ∈ C.U) {h : ℝ}
    (hb : |h| < b) (j : OneJet Y) :
    ∃ v : X, fderiv ℝ (graph H C.R C.π (affine y j)) (C.γ (y,h)) (v,0) = 1 ∧
      fderiv ℝ C.π (C.γ (y,h)) (v,0) = 0 := by
  let k := fun s => C.γ (y,s)
  let d := deriv k h
  have hγ : HasDerivAt k d h :=
    (((C.smooth_γ y hy h hb).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt h
      ((hasDerivAt_const h y).prodMk (hasDerivAt_id' h))).differentiableAt.hasDerivAt
  have hn : ∀ᶠ s in 𝓝 h, |s| < b := continuous_abs.continuousAt.eventually (gt_mem_nhds hb)
  have h₁ : HasDerivAt (fun _ : ℝ => (C.q y).2) d.2 h :=
    (((ContinuousLinearMap.snd ℝ X ℝ).hasFDerivAt.comp_hasDerivAt h hγ)).congr_of_eventuallyEq
      (hn.mono fun s hs => (C.height _ hy _ hs).symm)
  have hd : d = (d.1,0) := Prod.ext rfl (h₁.unique (hasDerivAt_const ..))
  have hπ := C.smooth_π y hy h hb
  have hf := graph_sm (chart_H C ha hy hb) (C.smooth_R y hy h hb) hπ
    (affine_sm y j).contDiffAt
  have h₂ := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt h hγ
  have h₃ := (hπ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt h hγ
  refine ⟨d.1,?_,?_⟩
  · change fderiv ℝ _ (k h) (d.1,0) = _
    rw [← hd]
    apply h₂.unique
    apply ((hasDerivAt_id' h).add_const (affine y j y)).congr_of_eventuallyEq
    filter_upwards [hn] with s hs
    simp [graph,k,C.scale y hy s hs,C.value y hy s hs,C.proj y hy s hs]
  · change fderiv ℝ _ (k h) (d.1,0) = _
    rw [← hd]
    exact h₃.unique ((hasDerivAt_const h y).congr_of_eventuallyEq
      (hn.mono fun s hs => C.proj _ hy _ hs))

theorem regular (ha : Admissible H) (he : Solves 0 H) (hb : 0 < b) :
    (chartEqn C).Regular C.U (b/2) := by
  refine ⟨by positivity,fun s hy hs => chart_sm C ha s hy (by linarith),?_,?_⟩
  · intro s hy hs hl
    have hn : |-s.2.2.2.1| < b := by rw [abs_neg]; linarith
    exact principal_ell hl (chart_pos C hy hn).le (C.onto _ hy _ hn)
      (graph_transverse C ha hy hn _)
  · intro y hy t
    have hγ : atGraph C (0,y,t,0) = C.γ (y,0) := by simp [atGraph]
    have hg : affineGraph C (0,y,t,0) = H := by
      funext p
      simp [affineGraph,affine,graph]
    have hs : |(0:ℝ)| < b := by simpa
    have hh := chart_H C ha hy hs
    have hp := chart_pos C hy hs
    have hn : C.γ (y,0) ≠ 0 := fun h => hp.ne' (congrArg Prod.snd h)
    change jetOp 0 (atGraph C (0,y,t,0)) (affineGraph C (0,y,t,0)) -
      t * (jetOp 0 (atGraph C (0,y,t,0)) H - jetOp 0 (atGraph C (0,y,t,0)) H) = 0
    rw [hγ,hg,sub_self,mul_zero,sub_zero]
    exact (equation_parts hh 0).symm.trans (he _ hp.le hn (C.value _ hy _ hs))

theorem evaluate (ha : Admissible H) (l t : ℝ) (y : Y) (hy : y ∈ C.U)
    (f : Y → ℝ) (hf : ContDiffAt ℝ ∞ f y) (hs : |f y| < b) :
    Submission.Lib.CliffordGauge.residual H l t (fun p => H p + C.R p * f (C.π p))
      (C.γ (y,-f y)) = (chartEqn C).eval l y t (oneJet f y) (dd f y) := by
  have hn : |-f y| < b := by rwa [abs_neg]
  have hh := chart_H C ha hy hn
  have hr := C.smooth_R _ hy _ hn
  have hπ := C.smooth_π _ hy _ hn
  have hg := graph_sm hh hr hπ (affine_sm y (oneJet f y)).contDiffAt
  refine (graph_residual hh hr hπ (C.proj _ hy _ hn) (C.scale _ hy _ hn) hf l t).trans ?_
  delta Submission.Lib.CliffordGauge.residual
  rw [equation_parts hg,equation_parts hh,equation_parts hh]
  rfl

end Submission.Obl.Clifford__interiorJetBounds.ChartEqn
