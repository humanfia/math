import Submission.Obl.Clifford__gaussianProfile.Latitude
import Submission.Obl.Clifford__gaussianProfile.Budget

/-! # A first-order tube with an integral bound on displacement from a reference -/
open Filter Set Metric
open scoped Topology ContDiff NNReal
open Submission.Lib
open Submission.Lib.CliffordAngular.Angular (dr dt Function2)
open Submission.Lib.CliffordStripTrials (domain)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordStrip (Signed)
open Submission.Lib.CliffordWindowChart (compact LocalChart)
open Submission.Obl.Clifford__gaussianDriveStep (chart_exists)
open Submission.Obl.Clifford__gaussianDriveClosed (amplitude_limit)
open Submission.Obl.Clifford__stripRegularity (Two)
open Submission.Obl.Clifford__stripSelection (TwoLimit)
open Submission.Obl.Clifford__stripCompactness (Ext Ext_smooth Ext_eq)
open Submission.Obl.Clifford__stripDriveClosed (defect_congr tendsto_defect)
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Drive

abbrev Position := Pair × ℝ × ℝ × ℝ

def Meets (S : Set Position) (A : Function2) :=
  ∀ p ∈ domain, (p,A p,dr A p,dt A p) ∈ S

def budget (n : ℕ) (t : ℝ) := (264-263*t)/10^n

def accessible (n : ℕ) (S : Set Position) (a f : Function2) : Set ℝ :=
  {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ s : Leaf, Meets S s.A ∧ Solves 1 f t s.A ∧
    mass (s.A-a) ≤ budget n t ^ 2}

structure Barrier (n : ℕ) (a f : Function2) (S : Set Position) : Prop where
  closed : IsClosed S
  range : ∀ A, Amplitude A → Meets S A → Range A
  start : Meets S a
  strict : ∀ t ∈ Ioc (0:ℝ) 1, ∀ A, Amplitude A → Meets S A → Solves 1 f t A →
    mass (A-a) ≤ budget n t^2 → Meets (interior S) A

variable {n : ℕ} {a f A : Function2} {S : Set Position} {t : ℝ}

theorem positive (n : ℕ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < budget n t :=
  div_pos (by linarith [ht.2]) (by positivity)

theorem enter (h : Barrier n a f S) (ht : t ∈ Icc (0:ℝ) 1) (ha : Amplitude A)
    (hm : Meets S A) (he : Solves 1 f t A) (hb : mass (A-a) ≤ budget n t^2) :
    t ∈ accessible n S a f := by
  have hr := (h.range A ha hm).margin
  have hc : LocalChart A := ⟨fun _ _ => .of_forall fun _ => ha.1.contDiffAt,ha.2,
    fun p hp => lt_of_lt_of_le (by norm_num) (hr.slope p hp)⟩
  obtain ⟨B,hB,_,hBA⟩ := hc.with_window hr.window
  obtain ⟨G,hG⟩ := chart_exists hB
  have hsm : Meets S B := by
    intro p hp
    rw [dr,dt,(hBA p hp).fderiv_eq,(hBA p hp).self_of_nhds]
    exact hm p hp
  refine ⟨ht,⟨B,G,hG,h.range B ⟨hB.smooth,hB.even⟩ hsm⟩,hsm,?_,?_⟩
  · intro p hp
    have h₂ := (Two.refl (ha.1.contDiffAt (x := p) |>.of_le (by simp))).congr (hBA p hp).symm
    exact (defect_congr h₂ 1 f t).trans (he _ hp)
  · change mass (B-a) ≤ _
    rw [Cost.agree (W := A-a) (fun p hp => by simp [Pi.sub_apply,(hBA p hp).self_of_nhds])]
    exact hb

theorem uniform_limit {l : Filter ℕ} [l.NeBot] {u : ℕ → Function2}
    (hu : ∀ i, Amplitude (u i)) (ht : ∀ p ∈ domain, Tendsto (fun i => u i p) l (𝓝 (A p)))
    {C : ℝ} (hc : ∀ i p, ‖iteratedFDeriv ℝ 1 (Ext (u i)) p‖ ≤ C) :
    TendstoUniformlyOn (fun i => u i-a) (A-a) l domain := by
  have hl (i) : LipschitzWith C.toNNReal (Ext (u i)) := by
    apply lipschitzWith_of_nnNorm_fderiv_le ((Ext_smooth (hu i).1).differentiable (by simp))
    intro p
    apply NNReal.coe_le_coe.mp
    simpa [norm_iteratedFDeriv_one] using (hc i p).trans (Real.le_coe_toNNReal C)
  let U (i : ℕ) (p : domain) := u i p
  have hu' (i) : LipschitzWith C.toNNReal (U i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (hl i).dist_le_mul x.val y.val
    rw [Ext_eq (hu i).2 x.property,Ext_eq (hu i).2 y.property] at h
    exact h
  let _ : CompactSpace domain := isCompact_iff_compactSpace.mp compact
  have he := (LipschitzWith.uniformEquicontinuous U _ hu').equicontinuous
  have h : TendstoUniformly U (fun x => A x) l := UniformFun.tendsto_iff_tendstoUniformly.mp
    ((he.tendsto_uniformFun_iff_pi l (fun x => A x)).mpr
      (tendsto_pi_nhds.mpr fun x => ht _ x.property))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with i hi p hp
  rw [Pi.sub_apply,Pi.sub_apply,dist_sub_right]
  exact hi ⟨p,hp⟩


theorem Leaf.amp (s : Leaf) : Amplitude s.A :=
  ⟨s.matchG.data.smooth,s.matchG.data.even⟩

theorem track_closed (h : Barrier n a f S) (ha : Continuous a) (hf : Signed f) :
    IsClosed (accessible n S a f) := by
  apply IsSeqClosed.isClosed
  intro τ t hτ ht
  have hI (i) := (hτ i).1
  choose u hm hs hb using fun i => (hτ i).2
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hu := Leaf.extensions hf hI hs
  obtain ⟨A,hA,hlim⟩ := amplitude_limit l (fun i => (u i).amp) hu
  have hd (p) (hp : p ∈ domain) :
      TwoLimit (l : Filter ℕ) (fun i => (u i).A) A (fun _ => p) p :=
    ⟨.of_forall fun i => ((u i).amp.1.of_le (by simp)).contDiffAt,
      (hA.1.of_le (by simp)).contDiffAt,fun j _ => hlim j p hp⟩
  have ht' : Tendsto τ l (𝓝 t) := ht.mono_left (Ultrafilter.of_le _)
  apply enter h (isClosed_Icc.mem_of_tendsto ht (.of_forall hI)) hA
  · intro p hp
    have hy := hd p hp
    exact h.closed.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds
      (hy.value.prodMk_nhds ((hy.first (1,0)).prodMk_nhds (hy.first (0,1)))))
      (.of_forall fun i => hm i p hp)
  · intro p hp
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_defect 1 hf.smooth.continuous ((abs_nonneg _).trans hp.1) ht' (hd p hp))
      tendsto_const_nhds (.of_forall fun i => hs i p hp)
  · obtain ⟨C,hC⟩ := hu 1
    apply Cost.closed (r := fun i => budget n (τ i))
      (fun i => (u i).amp.1.continuous.sub ha) (hA.1.continuous.sub ha)
      (uniform_limit (fun i => (u i).amp) (fun p hp => (hd p hp).value) hC)
      (fun i => positive n (hI i)) _ hb
    exact ((show Continuous (budget n) by unfold budget; fun_prop).tendsto _).comp ht'

theorem track_start (h : Barrier n a f S) (r : Reference 1 a f) : (1:ℝ) ∈ accessible n S a f := by
  refine enter h ⟨zero_le_one,le_rfl⟩ r.amplitude h.start r.start ?_
  simp [sub_self,mass,sq_nonneg]

end Submission.Obl.Clifford__gaussianProfile.Drive
