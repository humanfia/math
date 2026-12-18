import Submission.Obl.Clifford__gaussianProfile.Follow

/-! # Uniform control of the displacement direction from one physical jet -/
open Set Metric CliffordGaussianReturn
open scoped ContDiff Topology
open Submission.Lib.CliffordProfile Submission.Lib.CliffordJacobi
open Submission.Lib.CliffordGraph Submission.Lib.CliffordTransport
open Submission.Lib.CliffordElliptic
open Submission.Obl.Clifford__uniformDisplacementCharts
open Submission.Obl.Clifford__stripUniformJets (Sol)
open Submission.Obl.Clifford__stripUniformJets.Sol (annulus)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Regularity

def Varies (r η : ℝ) (g : Scalar) :=
  ∀ z ∈ domain g, ∀ w ∈ domain g, ‖z-w‖ ≤ r → ‖oneJet g z - oneJet g w‖ ≤ η

namespace Normal

abbrev State := Point × OneJet Base × Point
def graph (x : Point × ℝ) := L x.1.1 / rad x.1 + rad x.1 * x.2
def normal (x : State) : Covector :=
  (fderiv ℝ graph (x.1,x.2.1.1)).comp
    ((ContinuousLinearMap.id ℝ Point).prod (x.2.1.2.comp (fderiv ℝ coord x.1)))
def component (x : State) := |normal x x.2.2|
def speed (x : State) := solve (normal x,x.2.2)
def data (g : Scalar) (e p : Point) : State := (p,oneJet g (coord p),e)
def locus (B : ℝ) : Set State := annulus ×ˢ closedBall 0 B ×ˢ closedBall 0 1
variable {x : State} {p : Point} {g : Scalar} {d B : ℝ}

theorem graph_sm {v : Point × ℝ} (hv : v.1 ≠ 0) : ContDiffAt ℝ ∞ graph v := by
  have hr := (rad_smooth hv).comp v (contDiffAt_fst (F := ℝ))
  exact (ContDiffAt.div (f := fun u : Point × ℝ => L u.1.1)
    (by unfold L A Submission.Lib.CliffordGraph.B; fun_prop) hr (rad_pos hv).ne').add
    (hr.mul contDiffAt_snd)

theorem normal_eq (hg : SmoothOdd g) (hp : p ∈ annulus) (e : Point) :
    normal (data g e p) = fderiv ℝ (profile g) p := by
  have ht := (hg.1.differentiable (by simp) (coord p)).hasFDerivAt.comp p
    ((coord_smooth (annulus_ne hp)).differentiableAt (by simp)).hasFDerivAt
  exact ((graph_sm (v := (p,g (coord p))) (annulus_ne hp)).differentiableAt
    (by simp)).hasFDerivAt.comp p ((hasFDerivAt_id p).prodMk ht) |>.fderiv.symm

theorem normal_cont (h : x ∈ locus B) : ContinuousAt normal x := by
  have he := annulus_ne h.1
  have ha := (graph_sm (v := (x.1,x.2.1.1)) he).continuousAt_fderiv (by simp)
  have hb := (coord_smooth he).continuousAt_fderiv (by simp)
  have hc : ContinuousAt (fun y : State => y.2.1.2.comp (fderiv ℝ coord y.1)) x :=
    continuousAt_snd.fst.snd.clm_comp (hb.comp continuousAt_fst)
  have hd := (continuousAt_const (y := ContinuousLinearMap.id ℝ Point)).prodMk hc
  have hp := (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp hd
  exact (ha.comp (f := fun y : State => (y.1,y.2.1.1))
    (continuousAt_fst.prodMk continuousAt_snd.fst.fst)).clm_comp hp

theorem control (B : ℝ) (hd : 0 < d) :
    ∃ A : ℝ, 0 < A ∧ ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ x ∈ locus B, ∀ y ∈ locus B, dist x y < ρ → 2*d ≤ component y →
        d ≤ component x ∧ ‖speed x‖ < A ∧ ‖speed x - speed y‖ ≤ ε/2 := by
  have hk : IsCompact (locus B) := Sol.compact.prod
    ((isCompact_closedBall ..).prod (isCompact_closedBall ..))
  have hc : ContinuousOn component (locus B) :=
    fun x hx => ((normal_cont hx).clm_apply continuousAt_snd.snd).abs.continuousWithinAt
  let K := {x ∈ locus B | d ≤ component x}
  have hl : IsCompact K := hk.of_isClosed_subset
    (hk.isClosed.isClosed_le continuousOn_const hc) (fun _ h => h.1)
  have hs : ContinuousOn speed K := by
    intro x hx
    have ha := normal_cont hx.1
    have hn : normal x x.2.2 ≠ 0 := abs_pos.mp (hd.trans_le hx.2)
    exact (((ha.clm_apply continuousAt_snd.snd).inv₀ hn).neg.smul ha).continuousWithinAt
  obtain ⟨C,hC⟩ := hl.exists_bound_of_continuousOn hs
  obtain ⟨b,hb,hb'⟩ := uniformContinuousOn_iff.mp
    (hk.uniformContinuousOn_of_continuous hc) d hd
  refine ⟨max 0 C+1, by positivity,fun ε hε => ?_⟩
  obtain ⟨a,ha,ha'⟩ := uniformContinuousOn_iff.mp
    (hl.uniformContinuousOn_of_continuous hs) (ε/2) (half_pos hε)
  refine ⟨min a b,lt_min ha hb,fun x hx y hy h h' => ?_⟩
  have hv := hb' x hx y hy (lt_min_iff.mp h).2
  rw [Real.dist_eq,abs_lt] at hv
  have h₁ : x ∈ K := ⟨hx,by linarith⟩
  have h₂ : y ∈ K := ⟨hy,by linarith⟩
  refine ⟨h₁.2,lt_add_of_le_of_pos ((hC x h₁).trans (le_max_right ..)) zero_lt_one,?_⟩
  rw [← dist_eq_norm]
  exact (ha' x h₁ y h₂ (lt_min_iff.mp h).1).le

theorem orient {δ : ℝ} (hd : 0 < δ) (B : ℝ) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ g : Scalar, SmoothOdd g → Guard g δ → (∀ z ∈ domain g, ‖oneJet g z‖ ≤ B) →
        Varies r η g → ∀ z ∈ domain g, ∃ i : Idx,
          Directed (profile g) (chart g z) (axis i,0) d A ε ρ := by
  obtain ⟨a,ha,ha'⟩ := axis_lower hd
  obtain ⟨A,hA,h⟩ := control B (half_pos ha)
  refine ⟨A,a/2,hA,half_pos ha,fun ε hε => ?_⟩
  obtain ⟨b,hb,hb'⟩ := h ε hε
  refine ⟨b/2,half_pos hb,fun r hr => ?_⟩
  have hc : ContinuousOn coord annulus :=
    fun _ hp => (coord_smooth (annulus_ne hp)).continuousAt.continuousWithinAt
  obtain ⟨s,hs,hs'⟩ := uniformContinuousOn_iff.mp
    (Sol.compact.uniformContinuousOn_of_continuous hc) r hr
  refine ⟨min b s/2, by positivity,fun g hg hδ hj hv z hz => ?_⟩
  obtain ⟨i,hi⟩ := ha' g hg hδ z hz
  let e : Point := (axis i,0)
  let o := chart g z
  have ho : o ∈ annulus := unit_mem (chart_nonneg hz) (chart_mass hz)
  have hm (y) (hy : y ∈ annulus) (hyz : profile g y = 0) : data g e y ∈ locus B :=
    ⟨hy,mem_closedBall_zero_iff.mpr (hj _ (represent hy.2 (annulus_ne hy) hyz).1),
      mem_closedBall_zero_iff.mpr (by change ‖e‖ ≤ 1; simp [e,Prod.norm_def,axis,Pi.norm_single])⟩
  have hpos : 2*(a/2) ≤ component (data g e o) := by
    rw [component,normal_eq hg ho,two_mul,add_halves]
    exact hi
  refine ⟨i,fun p hp hpz hpo => ?_⟩
  have hlt : dist p o < min b s := by
    rw [dist_eq_norm]
    exact hpo.trans_lt (half_lt_self (lt_min hb hs))
  have hd' := hs' p hp o ho (lt_min_iff.mp hlt).2
  rw [dist_eq_norm] at hd'
  have hjo := hv _ (represent hp.2 (annulus_ne hp) hpz).1 _
    (represent ho.2 (annulus_ne ho) (chart_zero hz)).1 hd'.le
  have hD : dist (data g e p) (data g e o) < b := by
    change max (dist p o) (max (dist (oneJet g (coord p)) (oneJet g (coord o))) (dist e e)) < b
    rw [dist_self,max_lt_iff,max_lt_iff]
    exact ⟨(lt_min_iff.mp hlt).1,by rw [dist_eq_norm]; exact hjo.trans_lt (half_lt_self hb),hb⟩
  have hout := hb' _ (hm p hp hpz) _ (hm o ho (chart_zero hz)) hD hpos
  rw [component,speed,speed,normal_eq hg hp,normal_eq hg ho] at hout
  exact hout

end Normal

end Submission.Obl.Clifford__gaussianProfile.Regularity
