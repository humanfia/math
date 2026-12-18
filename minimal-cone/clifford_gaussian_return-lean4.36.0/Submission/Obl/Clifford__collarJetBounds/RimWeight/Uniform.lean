import Submission.Obl.Clifford__collarJetBounds.RimWeight.Jet

/-! # Uniform control when the base jet and scale tend to zero -/

open CliffordGaussianReturn Submission.Lib.CliffordProfile Submission.Lib.CliffordGauge
open Submission.Lib.CliffordRim Submission.Lib.CliffordRimJets
open Submission.Lib.CliffordCollarForm Submission.Lib.CliffordSamples
open Filter Set
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Submission.Obl.Clifford__collarJetBounds.RimWeight
open Submission.Lib

variable {L : Law} {p o : Point} {V W u : Profile} {n : ℕ}
  {l t B r d K R : ℝ} {w : Word}
variable {α : Type} {f : Filter α} {z : α → Args} {a : Args} {C : α → ℝ}

theorem beta_cont {h : Hess} (hs : Smooth L a) (i : I) :
    ContinuousAt (fun x : Args × Hess => beta L x.1 x.2 i) (a,h) := by
  have he (j k : I) : ContinuousAt (fun x : Args × Hess =>
      fderiv ℝ (field L j k) x.1 (slopeDir i) * x.2 (basis j) (basis k)) (a,h) := by
    have hc : ContinuousAt (fun x : Args × Hess => fderiv ℝ (field L j k) x.1) (a,h) :=
      ((hs.entry j k).continuousAt_fderiv (by simp)).comp continuousAt_fst
    have hd : ContinuousAt (fun x : Args × Hess => x.2 (basis j) (basis k)) (a,h) := by fun_prop
    exact (hc.clm_apply (continuousAt_const (y := slopeDir i))).mul hd
  have hl : ContinuousAt (fun x : Args × Hess => fderiv ℝ L.lower x.1) (a,h) :=
    (hs.lower.continuousAt_fderiv (by simp)).comp continuousAt_fst
  unfold beta ContinuousAt
  apply Tendsto.add
  · apply tendsto_finsetSum
    intro j _
    apply tendsto_finsetSum
    exact fun k _ => he j k
  exact hl.clm_apply (continuousAt_const (y := slopeDir i))

theorem dir_cont {h : Hess} {g : Args → ℝ} (hs : ContDiffAt ℝ ∞ g a) (k : I) :
    ContinuousAt (fun x : Args × Hess => fderiv ℝ g x.1 (direction x.1 x.2 k)) (a,h) := by
  have hc : ContinuousAt (fun x : Args × Hess => fderiv ℝ g x.1) (a,h) :=
    (hs.continuousAt_fderiv (by simp)).comp continuousAt_fst
  apply hc.clm_apply
  unfold direction
  fun_prop

theorem uniform_limit (h : CliffordRim.Regular L o) (ht : t ∈ Icc (0:ℝ) 1)
    (hz : Tendsto z f (𝓝 (o,0,t,0))) {m : α → Hess} (hm : Tendsto m f (𝓝 0))
    (hC : Tendsto C f atTop) : ∀ᶠ y in f, Uniform L (z y) (m y) (C y) := by
  let x : Args := (o,0,t,0)
  have hs := (smooth_near h ht).self_of_nhds
  have hx := hz.prodMk_nhds hm
  have hd (k : I) :=
    (beta_cont (h := 0) hs k).tendsto.comp hx
  have he : ContinuousAt (lead L) x := by
    have h' : ContinuousAt (fun a : Args => 4 * a.2.1) x := by fun_prop
    exact h'.mul hs.normal.continuousAt
  have hr : Continuous rad := by delta rad factor; fun_prop
  have htr : ContinuousAt (fun z => ∑ i, field L i i z) x := by
    unfold ContinuousAt
    apply tendsto_finsetSum
    exact fun i _ => (hs.entry i i).continuousAt
  have hf : ∀ᶠ y in f, ∀ k i j, |fderiv ℝ (field L i j) (z y)
      (direction (z y) (m y) k)| ≤ C y :=
    eventually_all.mpr fun k => eventually_all.mpr fun i => eventually_all.mpr fun j => by
      have q := (dir_cont (h := 0) (hs.entry i j) k).tendsto.comp hx
      exact bounded q hC
  have hn : ∀ᶠ y in f, ∀ k, |rad (z y) * fderiv ℝ L.normal (z y)
      (direction (z y) (m y) k)| ≤ C y :=
    eventually_all.mpr fun k => by
      have q := ((hr.tendsto x).comp hz).mul ((dir_cont (h := 0) hs.normal k).tendsto.comp hx)
      exact bounded q hC
  have hb : ∀ᶠ y in f, ∀ i : Fin 5, |beta L (z y) (m y) (some i)| ≤ C y :=
    eventually_all.mpr fun i => bounded (hd (some i)) hC
  filter_upwards [hz.eventually (smooth_near h ht),hC.eventually_ge_atTop 1,
    (hs.normal.continuousAt.tendsto.comp hz).eventually (lt_mem_nhds (h.normal_pos t ht)),
    lower (hd none) (beta_base h ht) hC,hb,bounded (he.tendsto.comp hz) hC,
    bounded (htr.tendsto.comp hz) hC,elliptic h ht hz hC,hf,hn] with y h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩

abbrev State := Point × ℝ × Jet × Hess

def params (x : State) (t : ℝ) : Args := (x.1,x.2.1,t,x.2.2.1)

theorem uniform_near (h : CliffordRim.Regular L o) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ x in 𝓝 ((o,0,0,0) : State), ∀ t ∈ Icc (0:ℝ) 1,
      Uniform L (params x t) x.2.2.2 B := by
  let x : State := (o,0,0,0)
  have hh : ∀ᶠ y in (atTop : Filter ℝ) ×ˢ 𝓝 x, ∀ t ∈ Icc (0:ℝ) 1,
      Uniform L (params y.2 t) y.2.2.2.2 y.1 := by
    apply all_compact isCompact_Icc
    intro t ht
    have ht' : Tendsto (fun y : (ℝ × State) × ℝ => (y.1.2,y.2))
        ((atTop ×ˢ 𝓝 x) ×ˢ 𝓝 t) (𝓝 (x,t)) :=
      (tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd
    have hp : Continuous (fun z : State × ℝ => params z.1 z.2) := by unfold params; fun_prop
    have hm : Continuous (fun z : State × ℝ => z.1.2.2.2) := by fun_prop
    exact uniform_limit h ht ((hp.tendsto _).comp ht') ((hm.tendsto _).comp ht')
      (tendsto_fst.comp tendsto_fst)
  exact ((eventually_ge_atTop 1).and hh.curry).exists

end Submission.Obl.Clifford__collarJetBounds.RimWeight
