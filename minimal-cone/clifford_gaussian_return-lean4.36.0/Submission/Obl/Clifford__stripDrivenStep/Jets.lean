import Submission.Obl.Clifford__stripDrivenStep.Pull
import Submission.Obl.Clifford__stripDrivenStep.Round
import Submission.Lib.CliffordStripSpeed

/-! Smooth dependence of the pointwise defect on a finite dimensional family
of amplitudes, and a difference quotient with a moving direction. -/
open Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordSupport.Quadratic
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordProfile (scale scale_pos)
open Submission.Lib.CliffordStripSpeed (speedSq_pos)
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn (fd_param)
open Submission.Obl.Clifford__roundCompactness (differenceQuotient)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripDrivenStep
variable {k : ℕ} {A f : Shape} {Z : Family} {p : Pair} {b t : ℝ}

namespace Jets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : E → Shape}
  {x : E → Triple} {n m : E → Coeff} {H : E → Curv}

def CoeffSm (n : E → Coeff) := ContDiff ℝ ∞ (fun u => (n u).r) ∧
  ContDiff ℝ ∞ (fun u => (n u).t) ∧ ContDiff ℝ ∞ (fun u => (n u).Q)

def CurvSm (H : E → Curv) := ContDiff ℝ ∞ (fun u => (H u).rr) ∧
  ContDiff ℝ ∞ (fun u => (H u).rq) ∧ ContDiff ℝ ∞ (fun u => (H u).qq)

theorem CoeffSm.ax (hn : CoeffSm n) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun u => (n u).ax (x u)) :=
  (((contDiff_const.mul hn.1).mul hx.fst).add (hn.2.1.mul hx.snd.fst)).add
    ((contDiff_const.mul hn.2.2).mul hx.snd.snd)

theorem CoeffSm.pair (hn : CoeffSm n) (hm : CoeffSm m) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun u => (n u).pair (m u) (x u)) :=
  (((contDiff_const.mul hn.1).mul (hm.ax hx)).add
    (hn.2.1.mul (((contDiff_const.mul hm.1).mul hx.snd.fst).add hm.2.1))).add
    ((contDiff_const.mul hn.2.2).mul ((hm.1.mul hx.snd.snd).add
      (hm.2.2.mul (hx.fst.sub (hx.snd.fst.pow 2)))))

theorem CoeffSm.diff (hn : CoeffSm n) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun u => (n u).diff (x u)) :=
  ((contDiff_const.mul ((hn.1.pow 2).add (hn.2.2.pow 2))).mul hx.snd.snd).add
    (((contDiff_const.mul hn.1).mul hn.2.2).mul (hx.fst.sub (hx.snd.fst.pow 2)))

theorem CurvSm.val (h : CurvSm H) {a b : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun u => (H u).val (a u) (b u)) :=
  ((h.1.mul (ha.pow 2)).add ((h.2.1.mul ha).mul hb)).add (h.2.2.mul (hb.pow 2))

theorem coeffs (hp : p ∈ domain) (h : ContDiff ℝ ∞ (Function.uncurry B)) :
    ContDiff ℝ ∞ (fun u => data (B u) p) ∧ CoeffSm (fun u => project (B u) p) ∧
    CoeffSm (fun u => normal (B u) p) ∧ CurvSm (fun u => curv (B u) p) := by
  have ha : ContDiff ℝ ∞ (fun u => B u p) := h.comp (contDiff_id.prodMk contDiff_const)
  have ht : ContDiff ℝ ∞ (Function.uncurry (fun u => T (B u))) := contDiff_snd.snd.mul h
  have hd : ContDiff ℝ ∞ (Function.uncurry (fun u => D (B u))) :=
    contDiff_snd.snd.mul (contDiff_const.sub (contDiff_snd.fst.mul (h.pow 2)))
  have hx : ContDiff ℝ ∞ (fun u => data (B u) p) := contDiff_const.prodMk
    ((ht.prodMk hd).comp (contDiff_id.prodMk contDiff_const))
  have hk := contDiff_const (c := (1:ℝ)) |>.add ((contDiff_const (c := p.1)).mul (ha.pow 2))
  have hk' (u : E) : 1 + p.1 * B u p ^ 2 ≠ 0 := by
    have := (abs_nonneg _).trans hp.1
    positivity
  have hm : CoeffSm (fun u => project (B u) p) :=
    ⟨(contDiff_const.mul (ha.pow 2)).div hk hk',(contDiff_const.mul ha).div hk hk',
     contDiff_const.div hk hk'⟩
  have hf : ContDiff ℝ ∞ (fun u => fderiv ℝ (T (B u)) p) :=
    (show ContDiff ℝ ∞ (Function.uncurry (fun u => fderiv ℝ (T (B u)))) from
      contDiff_iff_contDiffAt.mpr fun _ => fd_param ht.contDiffAt).comp
        (contDiff_id.prodMk contDiff_const)
  have hr := hf.clm_apply (contDiff_const (c := ((1,0) : Pair)))
  have hv := hf.clm_apply (contDiff_const (c := ((0,1) : Pair)))
  have hn : CoeffSm (fun u => normal (B u) p) :=
    ⟨hr.neg.sub (hv.mul hm.1),contDiff_const.sub (hv.mul hm.2.1),hv.neg.mul hm.2.2⟩
  have hh (g : E → Shape) (hg : ContDiff ℝ ∞ (Function.uncurry g)) :
      ContDiff ℝ ∞ (fun u => fderiv ℝ (fderiv ℝ (g u)) p) :=
    (show ContDiff ℝ ∞ (Function.uncurry (fun u => fderiv ℝ (fderiv ℝ (g u)))) from
      contDiff_iff_contDiffAt.mpr fun _ => fd_param (fd_param hg.contDiffAt)).comp
        (contDiff_id.prodMk contDiff_const)
  have hH (v w : Pair) : ContDiff ℝ ∞ (fun u =>
      (normal (B u) p).t * fderiv ℝ (fderiv ℝ (T (B u))) p v w +
      (normal (B u) p).Q * fderiv ℝ (fderiv ℝ (D (B u))) p v w) :=
    (hn.2.1.mul (((hh _ ht).clm_apply contDiff_const).clm_apply contDiff_const)).add
      (hn.2.2.mul (((hh _ hd).clm_apply contDiff_const).clm_apply contDiff_const))
  exact ⟨hx,hm,hn,hH _ _,(hH _ _).add (hH _ _),hH _ _⟩

theorem smooth_op (hx : ContDiff ℝ ∞ x) (hn : CoeffSm n) (hm : CoeffSm m)
    (hH : CurvSm H) (l : ℝ) :
    ContDiff ℝ ∞ (fun u => op l (x u) (n u) (m u) (H u)) := by
  have hb : ContDiff ℝ ∞ (fun u => bias l (x u).1) :=
    (hx.fst.add (contDiff_const.mul (contDiff_const.sub hx.fst))).sub contDiff_const
  have hv : CoeffSm (fun u => (n u).shift (bias l (x u).1 * (n u).ax (x u))) :=
    ⟨hn.1.add ((hb.mul (hn.ax hx)).div_const _),hn.2⟩
  have hl : ContDiff ℝ ∞ (fun u => lap (n u) (m u) (H u) (x u)) :=
    (contDiff_const.mul hn.1).sub ((((contDiff_const.mul hH.1).mul hx.fst).add
      ((contDiff_const.mul hH.2.1).mul (hm.ax hx))).add (hH.2.2.mul (hm.pair hm hx)))
  have h₁ : ContDiff ℝ ∞ (fun u => alongX (n u) (m u) (H u) (x u)) :=
    ((hn.1.mul (contDiff_const.mul hx.fst)).add (hn.2.2.mul (contDiff_const.mul hx.snd.snd))).sub
      (hH.val (contDiff_const.mul hx.fst) (hm.ax hx))
  have h₂ (v : E → Coeff) (hv : CoeffSm v) :
      ContDiff ℝ ∞ (fun u => alongV (n u) (m u) (H u) (x u) (v u)) :=
    ((hn.1.mul (contDiff_const.mul (hv.pair hv hx))).add
      (hn.2.2.mul (contDiff_const.mul (hv.diff hx)))).sub
        (hH.val (contDiff_const.mul (hv.ax hx)) (hm.pair hv hx))
  have hd : ContDiff ℝ ∞ (fun u => drift l (x u).1) := by unfold drift; fun_prop
  have he : ContDiff ℝ ∞ (fun u => extra l (x u).1) := by unfold extra; fun_prop
  exact ((((hn.pair hn hx).add (hb.mul ((hn.ax hx).pow 2))).mul
    ((hl.add (hb.mul h₁)).sub (hd.mul (hn.ax hx)))).sub (h₂ _ hv)).add
    (he.mul ((hn.ax hx).pow 3))

theorem defect_sm (hk : 2 ≤ k) (hp : p ∈ domain) (h : Center A)
    (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ (Function.uncurry B))
    {s : E → ℝ} (hs : ContDiff ℝ ∞ s) {x : E} (he : B x = A) :
    ContDiffAt ℝ ∞ (fun u => defect k f (s u) (B u) p) x := by
  obtain ⟨hx,hn,hm,hH⟩ := coeffs hp hb
  have h₁ : ContDiff ℝ ∞ (fun u => speedSq (scale k) (B u) p) :=
    (hm.pair hm hx).add (contDiff_const.mul ((hm.ax hx).pow 2))
  have ht : ContDiff ℝ ∞ (fun u => (p.1,T (B u) p)) := hx.fst.prodMk hx.snd.fst
  have h₀ : speedSq (scale k) (B x) p ≠ 0 := by
    rw [he]
    exact (speedSq_pos (scale_pos hk).le (by norm_num : (0:ℝ) < 1/100) h.amp.1 h.room hp).ne'
  exact (smooth_op hx hm hn hH _).contDiffAt.sub ((hs.mul (hf.comp ht)).contDiffAt.mul
    ((h₁.contDiffAt.sqrt h₀).pow 3))

end Jets


theorem variation_limit (hk : 2 ≤ k) (hp : p ∈ domain) (h : Center A)
    (hf : ContDiff ℝ ∞ f) (hs : Solves k f t A)
    (hZ : ContDiff ℝ ∞ (Function.uncurry Z)) (b : ℝ) {z : ℕ → Pair}
    (hz : Tendsto z atTop (𝓝 0)) (ha : Tendsto (fun i => (z i).1) atTop (𝓝[>] (0:ℝ))) :
    Tendsto (fun i => (z i).1⁻¹ * defect k f (t + (z i).1*b) (moved A Z (z i)) p) atTop
      (𝓝 (deriv (fun s : ℝ => defect k f (t+s*b) (A+s • Z 0) p) 0)) := by
  let B := fun u : ℝ × Pair => A + u.1 • Z u.2
  let g := fun u : ℝ × Pair => defect k f (t+u.1*b) (B u) p
  have hb : ContDiff ℝ ∞ (Function.uncurry B) :=
    (h.amp.1.comp contDiff_snd).add (contDiff_fst.fst.smul
      (hZ.comp (contDiff_fst.snd.prodMk contDiff_snd)))
  have hg : ContDiffAt ℝ ∞ g (0,0) := Jets.defect_sm hk hp h hf hb
    (contDiff_const.add (contDiff_fst.mul contDiff_const)) (by simp [B])
  have h₀ : HasDerivAt (fun s : ℝ => (s,(0:Pair))) (1,(0:Pair)) 0 :=
    (hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:Pair))
  have hd := (hg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ h₀
  change Tendsto _ _ (𝓝 (deriv (g ∘ (fun s => (s,(0:Pair)))) 0))
  rw [hd.deriv]
  have hl := differenceQuotient hg (tendsto_const_nhds.prodMk_nhds hz)
    (tendsto_const_nhds (x := ((1,(0:Pair)) : ℝ × Pair))) ha
  apply hl.congr'
  filter_upwards with i
  simp [g,B,Prod.smul_mk,moved,hs p hp]

theorem linear_scale {V : Shape} (d : ℝ) (hv : Linearized k f t A V b) :
    Linearized k f t A (d • V) (d*b) := by
  refine ⟨⟨hv.1.1.const_smul d,fun r q => by simp [hv.1.2]⟩,fun p hp => ?_⟩
  let g := fun s : ℝ => defect k f (t+s*b) (A+s • V) p
  have he : (fun s : ℝ => defect k f (t+s*(d*b)) (A+s • d • V) p) =
      fun s => g (d*s) := by
    ext s
    simp only [g,smul_smul,← mul_assoc,mul_comm s d]
  rw [he,deriv_comp_mul_left]
  simp [show deriv g 0 = 0 from hv.2 p hp]

end Submission.Obl.Clifford__stripDrivenStep
