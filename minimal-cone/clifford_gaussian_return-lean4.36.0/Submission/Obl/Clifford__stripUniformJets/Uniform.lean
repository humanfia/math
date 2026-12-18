import Submission.Obl.Clifford__stripUniformJets.GraphLaw
import Submission.Lib.CliffordMean.Gaussian

/-! # Uniform control of the graph symbol

On a compact set of base points and bounded low jets with Uᵢ = 0, the spatial
quadratic form is uniformly positive and the drift points inward for small scale.
These properties give scale-independent constants in the collar estimates.
-/

open CliffordGaussianReturn Filter Set
open scoped Topology ContDiff
open Submission.Lib Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordSamples (Word partials basis coord)
open Submission.Lib.CliffordJacobi (space timeDir dir dir_dir)
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets Submission.Lib.CliffordCollarForm
open Submission.Obl.Clifford__collarJetBounds
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__stripUniformJets

namespace Graph
open Submission.Obl.Clifford__interiorJetBounds.ChartEqn
open RimWeight
open RimSymbol (divided)
variable {i : Fin 5} {p : Point} {U : Profile} {a : Args}

theorem normal_eq (i : Fin 5) (a : Args) :
    (law i).normal a = ∑ j, slope i a (space j)^2 :=
  RimSymbol.divided_eq _ (fun _ => rfl)

theorem pos_normal (h : slope i a (space i) = 1) : 0 < (law i).normal a := by
  rw [normal_eq]
  exact Finset.sum_pos' (by intros; positivity) ⟨i,Finset.mem_univ _, by rw [h]; norm_num⟩

theorem positive (h : slope i a (space i) = 1) (hl : a.2.1 = 0) (hs : 0 ≤ a.1.2)
    (v : X) (hv : v ≠ 0) :
    0 < ∑ j, ∑ k, (law i).spatial j k a * v j * v k := by
  let D := slope i a
  let F := ContinuousLinearMap.id ℝ Point - D.smulRight (space i)
  have hf (x : Point) : F x + D x • space i = x := sub_add_cancel ..
  have he : principal 0 a.1 D F = principal 0 a.1 D (.id ℝ Point) := by
    have ht (j k : Ind) : F (tang D j k) = tang D j k := by
      have hh : D (tang D j k) = 0 := by simp [tang,mul_comm]
      simp [F,hh]
    simp only [Submission.Obl.Clifford__interiorJetBounds.ChartEqn.principal,ht,ContinuousLinearMap.id_apply]
  have hb := RimSymbol.positive hs (c := space i) rfl h hf v hv
  change 0 < ∑ j, ∑ k, form i a (RimSymbol.pair (some j) (some k)) * v j * v k
  simp only [RimSymbol.total,show principal 0 a.1 (slope i a) F = _ from he] at hb
  simpa only [form,RimSymbol.total,hl] using hb

theorem drift_positive (h : slope i a (space i) = 1) (hl : a.2.1 = 0) (H : Hess) :
    0 < beta (law i) a H none := by
  let t := slopeDir none
  have hs := regular i a
  have hd {g : Args → ℝ} (hg : ContDiffAt ℝ ∞ g a) :
      fderiv ℝ g a t = deriv (fun r : ℝ => g (a + r • t)) 0 := by
    have hd : HasDerivAt (fun r : ℝ => a + r • t) t 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const t).const_add a
    have he : HasFDerivAt g (fderiv ℝ g a) (a + (0:ℝ) • t) := by
      simpa using (hg.differentiableAt (by simp)).hasFDerivAt
    exact (he.comp_hasDerivAt 0 hd).deriv.symm
  have hh (r : ℝ) (j : Fin 5) : slope i (a + r • t) (space j) = slope i a (space j) := by
    simp [slope,t,slopeDir,component,space]
  have hp (r : ℝ) : (a + r • t).1 = a.1 := by simp [t,slopeDir]
  have he (r : ℝ) : (a + r • t).2.1 = 0 := by simp [t,slopeDir,hl]
  have hc (j k : Index) : fderiv ℝ (field (law i) j k) a t = 0 := by
    rw [hd (hs.entry j k)]
    have hm : (fun r : ℝ => field (law i) j k (a + r • t)) =
        fun _ => field (law i) j k a := by
      ext r
      simp only [field,entries,form,RimSymbol.total,add_apply,principal_apply,hp,he,hl,
        Fintype.sum_option,μ,zero_mul,mul_zero,Finset.sum_const_zero,zero_add,tang,e,hh]
    rw [hm,deriv_const']
  have hm : (fun r : ℝ => (law i).lower (a + r • t)) =
      fun r => (law i).normal a * (2 * (slope i a timeDir + r)) := by
    ext r
    have ht : slope i (a + r • t) timeDir = slope i a timeDir + r := by
      simp [slope,t,slopeDir,component,timeDir,add_assoc]
    rw [normal_eq]
    change rest _ _ _ = _
    rw [he]
    simp [rest,nSq,Fintype.sum_option,μ,e,hh,ht]
  unfold beta
  change 0 < (∑ j, ∑ k, fderiv ℝ (field (law i) j k) a t *
    H (basis j) (basis k)) + fderiv ℝ (law i).lower a t
  simp only [hc,zero_mul,Finset.sum_const_zero,zero_add,hd hs.lower,hm]
  rw [(((hasDerivAt_id' (0:ℝ)).const_add _).const_mul (2:ℝ) |>.const_mul
    ((law i).normal a)).deriv]
  have := pos_normal h
  positivity

theorem model_pos' (h : slope i a (space i) = 1) (hl : a.2.1 = 0) (hs : 0 ≤ a.1.2)
    (v : I → ℝ) (hv : v ≠ 0) : 0 < CliffordCollarForm.quad (model (law i) a) v := by
  let x : X := fun j => v (some j)
  have he : CliffordCollarForm.quad (model (law i) a) v =
      (law i).normal a * v none ^ 2 +
        ∑ j, ∑ k, (law i).spatial j k a * x j * x k := by
    simp [CliffordCollarForm.quad,model,rad,factor,hl,x,sq,mul_assoc]
  rw [he]
  by_cases hx : x = 0
  · have hn : v none ≠ 0 := fun e => hv (funext fun j => by
      cases j with
      | none => exact e
      | some j => exact congrFun hx j)
    rw [hx]
    simpa using mul_pos (pos_normal h) (sq_pos_of_ne_zero hn)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (pos_normal h).le (sq_nonneg _))
    (positive h hl hs _ hx)

variable {α : Type} {f : Filter α} {z : α → Args} {C : α → ℝ}
def Fit (i : Fin 5) (a : Args) (m : Hess) (b : ℝ) :=
  Uniform (law i) a m b ∧ |beta (law i) a m none| ≤ b ∧
    ∀ j k, |field (law i) j k a| ≤ b

theorem model_cont' (i : Fin 5) (a : Args) (j k : Index) :
    ContinuousAt (fun x => model (law i) x j k) a := by
  have hs := regular i a
  have hr : Continuous rad := by delta rad factor; fun_prop
  have hm' (k : Fin 5) : ContinuousAt ((law i).mixed k) a := by
    change ContinuousAt (fun z => divided (slope i z) (.id ℝ Point) (some k)) a
    unfold divided slope tang
    fun_prop
  cases j with
  | none => cases k with
    | none => exact hs.normal.continuousAt
    | some k => exact hr.continuousAt.mul (hm' k)
  | some j => cases k with
    | none => exact hr.continuousAt.mul (hm' j)
    | some k => exact (hs.entry (some j) (some k)).continuousAt

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 300000
theorem ell (h : slope i a (space i) = 1) (hl : a.2.1 = 0) (hp : 0 ≤ a.1.2)
    (hz : Tendsto z f (𝓝 a)) (hC : Tendsto C f atTop) :
    ∀ᶠ y in f, ∀ v : I → ℝ, ‖v‖^2 ≤ C y * CliffordCollarForm.quad (model (law i) (z y)) v := by
    suffices hh : ∀ᶠ y in f, ∀ v ∈ Metric.sphere (0 : I → ℝ) 1,
        1 ≤ C y * CliffordCollarForm.quad (model (law i) (z y)) v from
      hh.mono fun _ hy => scale_bound hy
    apply all_compact (isCompact_sphere _ _)
    intro v hv
    refine lower ?_ (model_pos' h hl hp v (by intro e; simp [e] at hv)) (hC.comp tendsto_fst)
    delta CliffordCollarForm.quad
    apply tendsto_finsetSum
    intro j _
    apply tendsto_finsetSum
    intro k _
    have hv' (b : I) := ((continuous_apply b).tendsto v).comp (tendsto_snd (f := f))
    have ht' := model_cont' i a j k
    exact ((((ht'.tendsto.comp hz).comp tendsto_fst).mul (hv' j)).mul (hv' k))

theorem fit_aux {L : Law} (hs : Smooth L a) (hn : 0 < L.normal a)
    {m : α → Hess} {M : Hess} (hpos : 0 < beta L a M none)
    (hz : Tendsto z f (𝓝 a)) (hm : Tendsto m f (𝓝 M)) (hC : Tendsto C f atTop)
    (hb : ∀ᶠ y in f, ∀ v : I → ℝ, ‖v‖^2 ≤ C y * CliffordCollarForm.quad (model L (z y)) v)
    (hr' : ∀ b, Smooth L b) : ∀ᶠ y in f, Uniform L (z y) (m y) (C y) ∧
      |beta L (z y) (m y) none| ≤ C y ∧ ∀ j k, |field L j k (z y)| ≤ C y := by
  have hx : Tendsto (fun y => (z y,m y)) f (𝓝 (a,M)) := hz.prodMk_nhds hm
  have hd (k : I) := (beta_cont (h := M) hs k).tendsto.comp hx
  have he : ContinuousAt (lead L) a :=
    (show ContinuousAt (fun a : Args => 4 * a.2.1) a by fun_prop).mul hs.normal.continuousAt
  have hr : Continuous rad := by delta rad factor; fun_prop
  have ht : ContinuousAt (fun z => ∑ j, field L j j z) a := by
    unfold ContinuousAt
    apply tendsto_finsetSum
    exact fun j _ => (hs.entry j j).continuousAt
  have h₁ : ∀ᶠ y in f, ∀ b j k, |fderiv ℝ (field L j k) (z y)
      (direction (z y) (m y) b)| ≤ C y := eventually_all.mpr fun b =>
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      by
        have q := (dir_cont (h := M) (hs.entry j k) b).tendsto.comp hx
        exact bounded q hC
  have h₂ : ∀ᶠ y in f, ∀ b, |rad (z y) * fderiv ℝ L.normal (z y)
      (direction (z y) (m y) b)| ≤ C y := eventually_all.mpr fun b =>
    by
      have q := ((hr.tendsto a).comp hz).mul ((dir_cont (h := M) hs.normal b).tendsto.comp hx)
      exact bounded q hC
  have h₃ : ∀ᶠ y in f, ∀ b, |beta L (z y) (m y) b| ≤ C y :=
    eventually_all.mpr fun b => bounded (hd b) hC
  have h₄ : ∀ᶠ y in f, ∀ j k, |field L j k (z y)| ≤ C y :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      by
        have q := (hs.entry j k).continuousAt.tendsto.comp hz
        exact bounded q hC
  filter_upwards [hC.eventually_ge_atTop 1,
    (hs.normal.continuousAt.tendsto.comp hz).eventually (lt_mem_nhds hn),
    lower (hd none) hpos hC,bounded (he.tendsto.comp hz) hC,
    bounded (ht.tendsto.comp hz) hC,hb,h₁,h₂,h₃,h₄] with y ha hn hd he ht hb hf hg hs hj
  exact ⟨⟨hr' _,ha,hn,hd,fun j => hs (some j),he,ht,hb,hf,hg⟩,hs none,hj⟩

theorem fit_limit (h : slope i a (space i) = 1) (hl : a.2.1 = 0) (hp : 0 ≤ a.1.2)
    (hz : Tendsto z f (𝓝 a)) {m : α → Hess} {M : Hess} (hm : Tendsto m f (𝓝 M))
    (hC : Tendsto C f atTop) : ∀ᶠ y in f, Fit i (z y) (m y) (C y) := by
  have hs := regular i a
  exact fit_aux hs (pos_normal h) (drift_positive h hl M) hz hm hC (ell h hl hp hz hC)
    (fun b => regular i b)

open Metric

local instance proper : ProperSpace (Jet × Hess) := FiniteDimensional.proper ℝ (Jet × Hess)
theorem uniform (i : Fin 5) (S : Set Point) (hs : IsCompact S) (K : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ k : ℕ in atTop, ∀ p ∈ S, 0 ≤ p.2 → ∀ U : Profile,
      ContDiffAt ℝ ∞ U p → Size 3 U p K → fderiv ℝ U p (space i) = 0 →
      Fit i (atJet (scale k) 0 U p) (dd U p) B := by
  let T : Set (Point × Jet × Hess) := ((S ∩ {p | 0 ≤ p.2}) ×ˢ
      closedBall (0 : Jet × Hess) (Real.sqrt K)) ∩ {x | x.2.1.2 (space i) = 0}
  have ht : IsCompact T := by
    exact ((hs.inter_right (isClosed_le continuous_const continuous_snd)).prod
      (isCompact_closedBall ..)).inter_right (isClosed_eq (by fun_prop) continuous_const)
  let z := fun (k : ℕ) (x : Point × Jet × Hess) => (x.1,scale k,(0:ℝ),x.2.1)
  have hb : ∀ᶠ y in (atTop : Filter ℝ) ×ˢ (atTop : Filter ℕ),
      ∀ x ∈ T, Fit i (z y.2 x) x.2.2 y.1 := by
    apply all_compact ht
    intro x hx
    let a : Args := (x.1,0,0,x.2.1)
    have hd : slope i a (space i) = 1 := by
      change coord i (space i) + x.2.1.2 (space i) = 1
      rw [show x.2.1.2 (space i) = 0 from hx.2,add_zero]
      exact Pi.single_eq_same _ _
    apply fit_limit (a := a) (M := x.2.2) hd rfl hx.1.1.2 _ _ (tendsto_fst.comp tendsto_fst)
    · exact (continuous_fst.tendsto x |>.comp tendsto_snd).prodMk_nhds
        ((CliffordMean.scale_limit.comp (tendsto_snd.comp tendsto_fst)).prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds ((continuous_snd.fst.tendsto x).comp tendsto_snd)))
    · exact ((continuous_snd.snd.tendsto x).comp tendsto_snd)
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop 1).and hb.curry).exists
  refine ⟨B,hB,h.mono fun k hk p hp hs U hu hm hd => hk
    (p,(U p,fderiv ℝ U p),dd U p) ⟨⟨⟨hp,hs⟩,?_⟩,hd⟩⟩
  have h := size_state (e := 1) hu hm
  rw [mem_closedBall]
  rw [dist_zero_right (E := Jet × Hess)]
  rwa [one_smul,abs_one,one_mul] at h

end Graph
end Submission.Obl.Clifford__stripUniformJets
