import Submission.P2M.Context_b1b6547b819942f486a3ca9fa56b566e
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_power_kernel_of_scalar_projection
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_self_equalizer
import Mathlib.Analysis.LocallyConvex.SeparatingDual
                                                                                     
                                                                              
                                                    

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_6a96a581a5ec4acca9abe3c0a0ba02d2.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ analyticOrderNatAt (fun z => f z - f a) a ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        AnalyticOnNhd ℂ (fun z => f (φ z)) (ball 0 r) ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
          f (φ z) = f (φ w) ↔ z ^ d = w ^ d) := by
  have hfsub : AnalyticAt ℂ (fun z => f z - f a) a := hf.sub analyticAt_const
  have hnotzero : ¬ ∀ᶠ z in 𝓝 a, f z - f a = 0 := by
    simpa only [sub_eq_zero] using hnonconst
  obtain ⟨n, u, hu, hu0, hfactor⟩ :=
    hfsub.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnotzero
  have horder : analyticOrderAt (fun z => f z - f a) a = (n : ℕ∞) :=
    hfsub.analyticOrderAt_eq_natCast.mpr ⟨u, hu, hu0, hfactor⟩
  obtain ⟨L, hLu⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hu0
  let g : ℂ → ℂ := fun z => L (f z)
  have hg : AnalyticAt ℂ g a := (L.analyticAt _).comp hf
  have hgu : AnalyticAt ℂ (fun z => L (u z)) a := (L.analyticAt _).comp hu
  have hgfactor : ∀ᶠ z in 𝓝 a, g z - g a = (z - a) ^ n • L (u z) := by
    filter_upwards [hfactor] with z hz
    dsimp only [g]
    rw [← map_sub, hz, map_smul]
  have hgorder : analyticOrderAt (fun z => g z - g a) a = (n : ℕ∞) :=
    (hg.sub analyticAt_const).analyticOrderAt_eq_natCast.mpr
      ⟨fun z => L (u z), hgu, hLu, hgfactor⟩
  have hgNonconst : ¬ ∀ᶠ z in 𝓝 a, g z = g a := by
    intro h
    have hzero : analyticOrderAt (fun z => g z - g a) a = ⊤ :=
      analyticOrderAt_eq_top.mpr (h.mono fun z hz => sub_eq_zero.mpr hz)
    rw [hgorder] at hzero
    exact ENat.natCast_ne_top n hzero
  have hV' : V ∩ {x | AnalyticAt ℂ f x} ∈ 𝓝 a :=
    inter_mem hV hf.eventually_analyticAt
  obtain ⟨m, hm, hmorder, R, hR, φ, hφan, hφinj, hφ0, hφmap, hφV, hφg, _⟩ :=
    analyticAt_local_power_self_equalizer g a hg hgNonconst _ hV'
  have hmn : m = n := by
    exact_mod_cast hmorder.symm.trans hgorder
  have hcoman : AnalyticOnNhd ℂ (fun z => f (φ z)) (ball 0 R) :=
    fun z hz => ((hφV hz).2).comp (hφan z hz)
  have hscalar : ∀ᶠ z in 𝓝 (0 : ℂ), L (f (φ z)) = L (f (φ 0)) + z ^ m := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    simpa only [hφ0] using hφg z hz
  obtain ⟨d, hd, hdm, r, hr, hrR, hcomp, hkernel⟩ :=
    analyticAt_power_kernel_of_scalar_projection (fun z => f (φ z))
      (hcoman 0 (mem_ball_self hR)) L m hm hscalar
      (ball 0 R) (isOpen_ball.mem_nhds (mem_ball_self hR))
  refine ⟨d, hd, ?_, r, hr, φ, hφan.mono hrR, hφinj.mono hrR,
    hφ0, hφmap, fun z hz => (hφV (hrR hz)).1, hcomp, hkernel⟩
  simpa only [analyticOrderNatAt, horder, ENat.toNat_natCast, hmn] using hdm

