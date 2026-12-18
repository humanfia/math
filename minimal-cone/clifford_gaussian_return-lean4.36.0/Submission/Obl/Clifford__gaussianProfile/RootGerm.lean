import Submission.Obl.Clifford__stripRegularity.Symbol
import Submission.Obl.Clifford__gaussianProfile.JetInverse

/-! # Smooth implicit roots and one-sided agreement of their jets -/

open Set Filter
open scoped ContDiff Topology
open Submission.Lib.CliffordJacobi Submission.Lib.CliffordProfile
open Submission.Lib.CliffordElliptic
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__gaussianProfile.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem agree_right {u v : E × ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u 0) (hv : ContDiffAt ℝ ∞ v 0)
    (he : ∀ᶠ p in 𝓝 (0 : E × ℝ), 0 < p.2 → u p = v p) (j : ℕ) :
    iteratedFDeriv ℝ j u 0 = iteratedFDeriv ℝ j v 0 := by
  have ht : Tendsto (fun t : ℝ => ((0:E),t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds nhdsWithin_le_nhds
  have h₁ := (hu.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp ht
  have h₂ := (hv.continuousAt_iteratedFDeriv (k := j) (by simp)).tendsto.comp ht
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [ht.eventually he.eventually_nhds,self_mem_nhdsWithin] with t ht' hpos
  have h : u =ᶠ[𝓝 ((0:E),t)] v := by
    filter_upwards [ht',continuousAt_snd.eventually (lt_mem_nhds (show 0 < ((0:E),t).2 from hpos))] with p hp hp'
    exact hp hp'
  exact (h.iteratedFDeriv ℝ j).self_of_nhds

structure Root (F : (E × ℝ) → ℝ) (w : E → ℝ) : Prop where
  center : w 0 = 0
  smooth : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ w x
  solves : ∀ᶠ x in 𝓝 0, F (x,w x) = 0
  unique : ∀ᶠ z in 𝓝 0, F z = 0 ↔ w z.1 = z.2

theorem fiber_deriv {F : E × ℝ → ℝ} {p : E × ℝ} (hf : ContDiffAt ℝ ∞ F p) :
    deriv (fun t => F (p.1,t)) p.2 = dir (0,1) F p :=
  ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv

theorem root_exists [CompleteSpace E] {F : E × ℝ → ℝ}
    (hf : ∀ᶠ p in 𝓝 (0 : E × ℝ), ContDiffAt ℝ ∞ F p)
    (hz : F 0 = 0) (hd : dir (0,1) F 0 ≠ 0) : ∃ w, Root F w := by
  have hd' : deriv (fun t => F (0,t)) 0 ≠ 0 := by
    rw [fiber_deriv (p := (0,0)) hf.self_of_nhds]
    exact hd
  obtain ⟨w,hw,hs,he,hu⟩ := Submission.Obl.Clifford__stripRegularity.implicit
    (p := 0) (t := 0) hf.self_of_nhds (by simp) hd'
  change ∀ᶠ y in 𝓝 0, F (y,w y) = F 0 at he
  change ∀ᶠ y in 𝓝 0, F y = F 0 ↔ w y.1 = y.2 at hu
  rw [hz] at he hu
  refine ⟨w,hw,?_,he,hu⟩
  have ht : Tendsto (fun x => (x,w x)) (𝓝 0) (𝓝 0) := by
    have h := tendsto_id.prodMk_nhds hs.continuousAt.tendsto
    rw [hw] at h
    exact h
  have hn := (dir_smooth hf.self_of_nhds (0,1)).continuousAt.eventually
    (isOpen_compl_singleton.mem_nhds hd)
  filter_upwards [ht.eventually hf,ht.eventually hn,near_diff hs,he.eventually_nhds]
    with x hx hne hdiff he'
  have hd'' : deriv (fun t => F (x,t)) (w x) ≠ 0 := by
    rw [fiber_deriv (p := (x,w x)) hx]
    exact hne
  obtain ⟨v,_,hv,_,hl⟩ := Submission.Obl.Clifford__stripRegularity.implicit
    (p := x) (t := w x) hx (by simp) hd''
  apply hv.congr_of_eventuallyEq
  have ht' : Tendsto (fun y => (y,w y)) (𝓝 x) (𝓝 (x,w x)) :=
    tendsto_id.prodMk_nhds hdiff.continuousAt
  filter_upwards [ht'.eventually hl,he'] with y hy hey
  exact (hy.mp (hey.trans he'.self_of_nhds.symm)).symm

theorem Root.axis {F : E × ℝ → ℝ} {w : E → ℝ} (h : Root F w) (hf : ContDiffAt ℝ ∞ F 0)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {P : D × ℝ → E}
    (hp : ContDiffAt ℝ ∞ P 0) (hz : P 0 = 0) (he : ∀ t : ℝ, F (P (0,t),0) = -t) :
    dir (0,1) F 0 * dir (0,1) (w ∘ P) 0 = 1 := by
  let a := fderiv ℝ P 0 (0,1)
  let b := dir (0,1) (w ∘ P) 0
  have hv : HasDerivAt (fun t : ℝ => ((0:D),t)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hh : HasDerivAt (fun t => P (0,t)) a 0 :=
    (hp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hv
  have hw : ContDiffAt ℝ ∞ (w ∘ P) 0 :=
    ContDiffAt.comp 0 (by rw [hz]; exact h.smooth.self_of_nhds) hp
  have h' : HasDerivAt (fun t : ℝ => w (P (0,t))) b 0 :=
    (hw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ hv
  have h0 : HasDerivAt (fun t : ℝ => F (P (0,t),0)) (fderiv ℝ F 0 (a,0)) 0 := by
    have hf' := (show ContDiffAt ℝ ∞ F (P (0,0),0) from by
      rw [show ((0:D),(0:ℝ)) = (0:D × ℝ) from rfl,hz]; exact hf)
    have hy := (hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (P (0,t),(0:ℝ))) 0
      (hh.prodMk (hasDerivAt_const _ (0:ℝ)))
    simpa only [Function.comp_apply,show ((0:D),(0:ℝ)) = (0:D × ℝ) from rfl,hz] using! hy
  have h1 : HasDerivAt (fun t : ℝ => F (P (0,t),w (P (0,t)))) (fderiv ℝ F 0 (a,b)) 0 := by
    have hf' := (show ContDiffAt ℝ ∞ F (P (0,0),w (P (0,0))) from by
      rw [show ((0:D),(0:ℝ)) = (0:D × ℝ) from rfl,hz,h.center]; exact hf)
    have hy := (hf'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (P (0,t),w (P (0,t)))) 0 (hh.prodMk h')
    simpa only [Function.comp_apply,show ((0:D),(0:ℝ)) = (0:D × ℝ) from rfl,hz,h.center] using! hy
  have ht : Tendsto (fun t : ℝ => P (0,t)) (𝓝 0) (𝓝 0) := by
    simpa only [show ((0:D),(0:ℝ)) = (0:D × ℝ) from rfl,hz] using hh.continuousAt.tendsto
  have h2 := h1.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (ht.eventually h.solves))
  have h3 := h0.unique ((hasDerivAt_id' (0:ℝ)).neg.congr_of_eventuallyEq
    (Eventually.of_forall he))
  rw [show (a,b) = (a,(0:ℝ)) + b • ((0,1) : E × ℝ) by ext <;> simp,
    map_add,map_smul,h3,smul_eq_mul] at h2
  change fderiv ℝ F 0 (0,1) * b = 1
  linarith

end Submission.Obl.Clifford__gaussianProfile.Orbit
