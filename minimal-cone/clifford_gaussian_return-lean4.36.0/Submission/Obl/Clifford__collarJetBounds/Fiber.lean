import Submission.Obl.Clifford__collarJetBounds.Collar
import Submission.Lib.CliffordRim

/-! # Prescribing the level of H along a tube fiber -/

open Submission.Lib CliffordGaussianReturn Filter Set
open Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge Submission.Lib.CliffordRim
open scoped Topology ContDiff

set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.Collar
open Submission.Lib.CliffordReturn Submission.Lib.CliffordJets

variable {H : Profile} {o : Point} {δ : ℝ}

def heightMap (H : Profile) (x : Point × ℝ) : Point × ℝ :=
  (x.1, H (straight H x).1)

theorem height_inverse (hh : Admissible H) (ho : o ∈ rim) (hz : H o = 0) :
    ∃ f : Point × ℝ → Point × ℝ, (∀ᶠ y in 𝓝 (o,(0:ℝ)), f (heightMap H y) = y) ∧
      ∀ᶠ z in 𝓝 (o,(0:ℝ)), heightMap H (f z) = z ∧ ContDiffAt ℝ ∞ f z := by
  have hr : 0 < radius o := by rw [section_radius ho.1]; exact one_pos
  have he : (straight H (o,0)).1 = o := flow_zero H hr
  have he' : heightMap H (o,0) = (o,0) := Prod.ext rfl ((congrArg H he).trans hz)
  have hs := straight_smooth hh ho.1
  have hc := CliffordJacobi.regular_near hh.smooth (section_ne ho.1)
  rw [← he] at hc
  have hp : ∀ᶠ z in 𝓝 (o,(0:ℝ)), ContDiffAt ℝ ∞ (heightMap H) z := by
    filter_upwards [hs,hs.self_of_nhds.continuousAt.fst.eventually hc] with z ht h
    exact contDiffAt_fst.prodMk (h.comp z ht.fst)
  suffices hi : Function.Injective (fderiv ℝ (heightMap H) (o,0)) by
    simpa only [he'] using inverse_near hp hi
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ)).prodMk
    ((hc.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (o,(0:ℝ))
      (hs.self_of_nhds.fst.differentiableAt (by simp)).hasFDerivAt))
  rw [show fderiv ℝ (heightMap H) (o,0) = _ from hd.fderiv] at hw
  have h₁ : w.1 = 0 := congrArg Prod.fst hw
  have h₂ : fderiv ℝ H (straight H (o,0)).1 (fderiv ℝ (fun z => (straight H z).1) (o,0) w) = 0 :=
    congrArg Prod.snd hw
  rw [he,show fderiv ℝ (fun z => (straight H z).1) (o,0) = _ from
      ((hs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.fst).fderiv] at h₂
  change fderiv ℝ H o (fderiv ℝ (straight H) (o,0) w).1 = 0 at h₂
  rw [straight_deriv hh ho hz,h₁,zero_add,map_smul,smul_eq_mul,fderiv_dot] at h₂
  exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right
    (hh.regular o ho.1.1 (section_ne ho.1) hz).ne')

theorem cut_near (hd : 0 < δ) : ∀ᶠ r in 𝓝 (0:ℝ), |r| < δ ∧ cut δ r = 1 := by
  have hc : Continuous (fun r : ℝ => 4 * (r / δ)^2 - 1) := by fun_prop
  filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hd :
    |(0:ℝ)| < δ)),hc.continuousAt.eventually (gt_mem_nhds
    (show 4 * ((0:ℝ) / δ)^2 - 1 < 0 by simp))] with r hr h
  exact ⟨hr, by rw [cut,Real.smoothTransition.zero_of_nonpos (le_of_lt h),sub_zero]⟩

theorem fiber (hh : Admissible H) (hd : 0 < δ) (ho : o ∈ rim) (hz : H o = 0) :
    ∃ b : Move, Fiber H δ o b := by
  have hr : 0 < radius o := by rw [section_radius ho.1]; exact one_pos
  have he : straight H (o,0) = (o,0) := Prod.ext (flow_zero H hr) hz
  have he' : heightMap H (o,0) = (o,0) := Prod.ext rfl
    ((congrArg H (flow_zero H hr)).trans hz)
  obtain ⟨g,gl,gr⟩ := inverse_near (straight_smooth hh ho.1) (straight_inj hh ho hz)
  obtain ⟨f,fl,fr⟩ := height_inverse hh ho hz
  rw [he] at gr
  have hg := gl.self_of_nhds
  have hf := fl.self_of_nhds
  rw [he] at hg
  rw [he'] at hf
  let R (p : Point) := g (p,0)
  let a : Move := fun z => (R z.1).1
  let d (z : Point × ℝ) := (a z,z.2)
  let S := f ∘ d
  let b (z : Point × ℝ) := (straight H (S z)).1
  have hR : ∀ᶠ p in 𝓝 o, straight H (R p) = (p,0) ∧ ContDiffAt ℝ ∞ R p := by
    have ht : Tendsto (fun p : Point => (p,(0:ℝ))) (𝓝 o) (𝓝 (o,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually gr] with p hp
    exact ⟨hp.1,hp.2.comp p (contDiffAt_id.prodMk contDiffAt_const)⟩
  have rt : Tendsto R (𝓝 o) (𝓝 (o,0)) := by
    simpa only [show R o = (o,0) from hg] using hR.self_of_nhds.2.continuousAt.tendsto
  have ha : ∀ᶠ z in 𝓝 (o,(0:ℝ)), ContDiffAt ℝ ∞ d z := by
    filter_upwards [continuousAt_fst.eventually hR] with z h
    exact (h.2.comp z contDiffAt_fst).fst.prodMk contDiffAt_snd
  have dt : Tendsto d (𝓝 (o,0)) (𝓝 (o,0)) := by
    have h0 : d (o,0) = (o,0) := by simp only [d,a,R,hg]
    simpa only [h0] using ha.self_of_nhds.continuousAt.tendsto
  have st : Tendsto S (𝓝 (o,0)) (𝓝 (o,0)) := by
    have h : Tendsto f (𝓝 (o,0)) (𝓝 (o,0)) := by
      simpa only [hf] using fr.self_of_nhds.2.continuousAt.tendsto
    exact h.comp dt
  have hself : ∀ᶠ p in 𝓝 o, b (p,H p) = p := by
    filter_upwards [hR,rt.eventually fl] with p hp h
    have hu : (straight H (R p)).1 = p := congrArg Prod.fst hp.1
    have heq : d (p,H p) = heightMap H (R p) := Prod.ext rfl (congrArg H hu.symm)
    have heq' : S (p,H p) = R p := (congrArg f heq).trans h
    exact (congrArg (fun w => (straight H w).1) heq').trans hu
  have hmain : ∀ᶠ z in 𝓝 (o,(0:ℝ)), ContDiffAt ℝ ∞ b z ∧ (b z).2 = z.1.2 ∧
      H (b z) = z.2 ∧ b (b z,H z.1) = z.1 ∧
      (0 ≤ z.1.2 → ∀ V, InBall H δ V → V (b z) = V z.1) := by
    have hrad : ∀ᶠ p in 𝓝 o, 0 < radius p := cont_radius.continuousAt.eventually (lt_mem_nhds hr)
    have hs := st.eventually (straight_smooth hh ho.1)
    filter_upwards [ha,dt.eventually fr,hs,st.eventually gl,continuousAt_fst.eventually hR,
      continuousAt_fst.eventually hself,st.snd_nhds.eventually (cut_near hd),
      continuousAt_fst.eventually (rt.snd_nhds.eventually (cut_near hd)),
      continuousAt_fst.eventually (rt.fst_nhds.eventually hrad)]
      with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
    have hsm : ContDiffAt ℝ ∞ S z := h₂.2.comp z h₁
    have ha' : (S z).1 = (R z.1).1 := by
      have e := congrArg Prod.fst h₂.1
      exact e
    have hb : H (b z) = z.2 := congrArg Prod.snd h₂.1
    have hp : flow H (R z.1).1 (R z.1).2 = z.1 := congrArg Prod.fst h₅.1
    have hzero : H (R z.1).1 = 0 := congrArg Prod.snd h₅.1
    have htime : (R z.1).1.2 = z.1.2 := by
      have e := congrArg Prod.snd hp
      exact e
    have hv : straight H (S z) = (b z,0) :=
      Prod.ext rfl ((congrArg H ha').trans hzero)
    have hbase : R (b z) = S z := by rw [hv] at h₄; exact h₄
    have hd' : d (b z,H z.1) = d (z.1,H z.1) :=
      Prod.ext ((congrArg Prod.fst hbase).trans ha') rfl
    have hback : b (b z,H z.1) = z.1 :=
      (congrArg (fun w => (straight H (f w)).1) hd').trans h₆
    refine ⟨(h₃.comp z hsm).fst, (congrArg Prod.snd ha').trans htime,hb,hback,?_⟩
    intro hq V hv
    have hp' : (R z.1).1 ∈ half := show 0 ≤ (R z.1).1.2 by rw [htime]; exact hq
    have h₁' := flow_value hh hv hp' h₉ hzero h₇.1
    have h₂' := flow_value hh hv hp' h₉ hzero h₈.1
    change V (flow H (S z).1 (S z).2) = _
    rw [ha',h₁',h₇.2]
    rw [hp,h₈.2] at h₂'
    exact h₂'.symm
  exact ⟨b,hmain.mono (fun _ h => h.1),hmain.mono (fun _ h => h.2.1),
    hmain.mono (fun _ h => h.2.2.1),hself,hmain.mono (fun _ h => h.2.2.2.1),
    hmain.mono (fun _ h => h.2.2.2.2)⟩

end Submission.Obl.Clifford__collarJetBounds.Collar
