import Submission.Obl.Clifford__prescribedLocalStep.Test
import Submission.Obl.Clifford__interiorJetBounds

/-! # The interior equation with a prescribed curvature

The affine graph has the correct first jet at the contact point, so it
suffices for evaluating the additional term. Transversality on each
vertical fiber makes this term smooth on the entire range of jets. -/
open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordReturn
open Submission.Lib.CliffordGraph (Scalar SmoothOdd)
open Submission.Lib.CliffordJacobi (Point Q space point_ne)
open Submission.Lib.CliffordGauge (InBall JetBounds)
open Submission.Lib.CliffordPrescribedPath (residual OnPath Detected Allowed samples)
open Submission.Lib.CliffordInterior Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__interiorJetBounds
open Filter Set
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__prescribedLocalStep.Interior

variable {H V W : Profile} {f : Scalar} {t b δ l u e : ℝ}

open ChartEqn

variable (C : Chart H δ b)

def loadTerm (f : Scalar) (s : State Y) :=
  force f (affineGraph C s) (atGraph C s)

def law (f : Scalar) (t : ℝ) : Eqn Y where
  A := (chartEqn C).A
  B s := (chartEqn C).B s - t * loadTerm C f s

def applyLaw (P : Eqn Y) (G : State Y → ℝ) (l u r : ℝ) (x : Y)
    (j : OneJet Y) (D : Hess Y) :=
  P.eval l x r j D + u * G (l,x,r,j)

theorem load_smooth (hf : SmoothOdd f) (hh : Admissible H)
    {s : State Y} (hy : s.2.1 ∈ C.U) (hs : |s.2.2.2.1| < b) :
    ContDiffAt ℝ ∞ (loadTerm C f) s := by
  have hn : |-s.2.2.2.1| < b := by rwa [abs_neg]
  let p := atGraph C s
  have hp : p ≠ 0 := point_ne (chart_pos C hy hn)
  have hq : 0 < Q (affineGraph C s) p := by
    refine (dot_nonneg _).lt_of_ne ?_
    intro h
    have hz : gx (affineGraph C s) p = 0 := (dot_eq_zero _).mp h.symm
    obtain ⟨v,hv,_⟩ := graph_transverse C hh hy hn s.2.2.2
    change fderiv ℝ (affineGraph C s) p (v,0) = 1 at hv
    rw [fderiv_dot,hz] at hv
    simp [dot] at hv
  have ca : ContDiffAt ℝ ∞ (atGraph C) s :=
    (C.smooth_γ _ hy _ hn).comp s (contDiffAt_snd.fst.prodMk contDiffAt_snd.snd.snd.fst.neg)
  have cA : ContDiffAt ℝ ∞ (Function.uncurry (affineGraph C)) (s,p) := by
    have ch : ContDiffAt ℝ ∞ (fun z : State Y × Point => H z.2) (s,p) :=
      (chart_H C hh hy hn).comp (f := Prod.snd) (s,p) contDiffAt_snd
    have cr : ContDiffAt ℝ ∞ (fun z : State Y × Point => C.R z.2) (s,p) :=
      (C.smooth_R _ hy _ hn).comp (f := Prod.snd) (s,p) contDiffAt_snd
    have cy : ContDiffAt ℝ ∞ (fun z : State Y × Point => C.π z.2) (s,p) :=
      (C.smooth_π _ hy _ hn).comp (f := Prod.snd) (s,p) contDiffAt_snd
    unfold Function.uncurry affineGraph graph affine
    refine ch.add (cr.mul (ContDiffAt.add (by fun_prop) (ContDiffAt.clm_apply (by fun_prop) ?_)))
    exact cy.sub (by fun_prop)
  have cd := ContDiffAt.fderiv (n := ∞) (f := affineGraph C) cA ca (by simp)
  have cg : ContDiffAt ℝ ∞ (fun z => gx (affineGraph C z) (atGraph C z)) s :=
    contDiffAt_pi.mpr fun i => cd.clm_apply (contDiffAt_const (c := space i))
  exact (drive_smooth hf hp (x := gx (affineGraph C s) p) hq).comp
    (f := fun z => (atGraph C z,gx (affineGraph C z) (atGraph C z))) s (ca.prodMk cg)

theorem law_regular (hf : SmoothOdd f) (hh : Admissible H) (he : Forced f t H)
    (hb : 0 < b) : (law C f t).Regular C.U (b/2) := by
  refine ⟨half_pos hb,?_,?_,?_⟩
  · intro s hy hs
    obtain ⟨ca,cb⟩ := chart_sm C hh s hy (by linarith)
    exact ⟨ca,cb.sub (contDiffAt_const.mul (load_smooth C hf hh hy (by linarith)))⟩
  · intro s hy hs hl
    have hn : |-s.2.2.2.1| < b := by rw [abs_neg]; linarith
    exact principal_ell hl (chart_pos C hy hn).le (C.onto _ hy _ hn)
      (graph_transverse C hh hy hn _)
  · intro x hx r
    have h : |(0:ℝ)| < b := by simpa using hb
    have hp := chart_pos C hx h
    have eq := he _ hp.le (point_ne hp) (C.value _ hx _ h)
    have hg : affineGraph C (0,x,r,0) = H := by
      funext p
      simp [affineGraph,graph,affine]
    suffices (chartEqn C).B (0,x,r,0) = t * loadTerm C f (0,x,r,0) from
      sub_eq_zero.mpr this
    simp only [chartEqn,loadTerm,hg,sub_self,mul_zero,sub_zero]
    rw [show atGraph C (0,x,r,0) = C.γ (x,0) by simp [atGraph]]
    exact (equation_parts (chart_H C hh hx h) 0).symm.trans eq


theorem law_two (hh : Admissible H) (hv : InBall H δ V) (hw : InBall H δ W)
    {x : Y} (hx : x ∈ C.U) (e s l u r : ℝ)
    (hs : |(e • (V ∘ C.q) + s • (W ∘ C.q)) x| < b) :
    let p := C.γ (x,-(e • (V ∘ C.q) + s • (W ∘ C.q)) x)
    0 ≤ p.2 ∧ p ≠ 0 ∧ (H + e • V + s • W) p = 0 ∧
      residual f t H l u r (H + e • V + s • W) p =
        applyLaw (law C f t) (loadTerm C f) l u r x
          (e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x)
          (e • dd (V ∘ C.q) x + s • dd (W ∘ C.q) x) := by
  intro p
  let a := e • (V ∘ C.q) + s • (W ∘ C.q)
  have hn : |-a x| < b := by rwa [abs_neg]
  have hp := point_ok hx hn
  refine ⟨hp.1,hp.2,?_,?_⟩
  · change H p + e * V p + s * W p = 0
    dsimp only [p]
    rw [C.value x hx _ hn,trace_value hv hx hn,trace_value hw hx hn]
    simp only [a,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply]
    ring
  have ca : ContDiffAt ℝ ∞ a x :=
    ((trace_smooth hv hx).const_smul e).add ((trace_smooth hw hx).const_smul s)
  have hD : fderiv ℝ (H + e • V + s • W) p =
      fderiv ℝ (affineGraph C (l,x,r,oneJet a x)) p :=
    (germ_two hv hw hx hn e s).fderiv_eq.trans
      (graph_compare (chart_H C hh hx hn) (C.smooth_R _ hx _ hn) (C.smooth_π _ hx _ hn)
        (C.proj _ hx _ hn) (C.scale _ hx _ hn) ca).1
  have hF : force f (H + e • V + s • W) p = loadTerm C f (l,x,r,oneJet a x) := by
    delta force Q gx
    rw [hD]
    rfl
  have ht := models_two (Q := chartEqn C) (evaluate C hh) hv hw hx e s l r hs
  have hj : oneJet a x = e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x :=
    (jet_two (trace_smooth hv hx) (trace_smooth hw hx) e s).1
  rw [hj] at hF
  change Submission.Lib.CliffordGauge.residual H l r (H + e • V + s • W) p -
    (t - u) * force f (H + e • V + s • W) p = _
  rw [hF,show Submission.Lib.CliffordGauge.residual H l r (H+e • V+s • W) p = _ from ht]
  simp only [applyLaw,law,Eqn.eval]
  ring

variable {r : ℝ}

theorem solution_identity (hh : Admissible H) (he : 0 < e ∧ e ≤ b/2)
    (hv : InBall H δ V) (hs : OnPath f t H l u r (H + e • V)) (x : Y) (hx : x ∈ C.U) :
    applyLaw (law C f t) (loadTerm C f) l u r x (e • oneJet (V ∘ C.q) x)
      (e • dd (V ∘ C.q) x) = 0 := by
  have h := law_two (f := f) (t := t) C hh hv hv hx e 0 l u r (small_zero he hv hx V)
  simp only [zero_smul,add_zero] at h
  exact h.2.2.2.symm.trans (hs _ h.1 h.2.1 h.2.2.1)

theorem test_identity (hh : Admissible H) (he : 0 < e ∧ e ≤ b/2)
    (hv : InBall H δ V) (hw : InBall H δ W)
    (hbad : ¬ Detected f t H l u r (H+e • V) W) (x : Y) (hx : x ∈ C.U) :
    deriv (fun s : ℝ => applyLaw (law C f t) (loadTerm C f) (l+s^2) u r x
      (e • oneJet (V ∘ C.q) x + s • oneJet (W ∘ C.q) x)
      (e • dd (V ∘ C.q) x + s • dd (W ∘ C.q) x)) 0 = 0 := by
  let a (s : ℝ) := (e • (V ∘ C.q) + s • (W ∘ C.q)) x
  let γ (s : ℝ) := C.γ (x,-a s)
  have ca : ContDiff ℝ 1 a := by
    simp only [a,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h0 : |a 0| < b := small_zero he hv hx W
  have hγ : ContDiffAt ℝ 1 γ 0 := by
    have hn : |-a 0| < b := by rwa [abs_neg]
    exact ((C.smooth_γ _ hx _ hn).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).comp
      (f := fun s => (x,-a s)) 0 (contDiffAt_const.prodMk ca.contDiffAt.neg)
  have hm := (ca.continuous.abs.continuousAt.eventually (gt_mem_nhds h0)).mono
    (fun s hs => law_two (f := f) (t := t) C hh hv hw hx e s (l+s^2) u r hs)
  by_contra hn
  apply hbad
  exact ⟨γ,hγ,hm.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩),
    (EventuallyEq.deriv_eq (hm.mono fun _ h => h.2.2.2)).trans_ne hn⟩

end Submission.Obl.Clifford__prescribedLocalStep.Interior
