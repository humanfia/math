import Submission.P2M.Context_3316d5ebb3b245e6a33ead8d138e9d10
import Submission.Theorems.Thm_Geometry_Equichordal_analyticAt_local_power_kernel_vector
import Submission.Theorems.Thm_Geometry_Equichordal_analyticOnNhd_exists_power_descent
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
                                                                             
                                                                           
                                                    

open Geometry.Equichordal
open Topology Filter Metric Set

theorem _root_.P2M_Sol_eca1ffb3a6f94e74bb87959a4d423c5b.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (f : ℂ → E) (a : ℂ) (hf : AnalyticAt ℂ f a)
    (hnonconst : ¬ ∀ᶠ z in 𝓝 a, f z = f a)
    (V : Set ℂ) (hV : V ∈ 𝓝 a) :
    ∃ d : ℕ, 0 < d ∧ d ∣ analyticOrderNatAt (fun z => f z - f a) a ∧
      ∃ r > 0, ∃ φ : ℂ → ℂ, ∃ ψ : ℂ → E,
        AnalyticOnNhd ℂ φ (ball 0 r) ∧ InjOn φ (ball 0 r) ∧ φ 0 = a ∧
        Filter.map φ (𝓝 0) = 𝓝 a ∧ MapsTo φ (ball 0 r) V ∧
        AnalyticOnNhd ℂ ψ (ball 0 (r ^ d)) ∧ InjOn ψ (ball 0 (r ^ d)) ∧ ψ 0 = f a ∧
        (∀ z ∈ ball (0 : ℂ) r, f (φ z) = ψ (z ^ d)) ∧
        ψ '' ball 0 (r ^ d) = (fun z => f (φ z)) '' ball 0 r ∧
        Filter.map ψ (𝓝 0) = Filter.map f (𝓝 a) := by
  obtain ⟨d, hd, hdm, r, hr, φ, hφan, hφinj, hφ0, hφmap, hφV, hgan, hkernel⟩ :=
    analyticAt_local_power_kernel_vector f a hf hnonconst V hV
  obtain ⟨ψ, hψan, hψ0, hfactor, himage, hmap, _⟩ :=
    analyticOnNhd_exists_power_descent (fun z => f (φ z)) r hr d hd hgan
      (fun z hz w hw => (hkernel z hz w hw).mpr)
  have hψinj : InjOn ψ (ball 0 (r ^ d)) := by
    intro z hz w hw heq
    let u : ℂ := z ^ ((d : ℂ)⁻¹)
    let v : ℂ := w ^ ((d : ℂ)⁻¹)
    have hu : u ^ d = z := Complex.cpow_nat_inv_pow z hd.ne'
    have hv : v ^ d = w := Complex.cpow_nat_inv_pow w hd.ne'
    have hub : u ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hd.ne').mp
      rw [← norm_pow, hu]
      exact mem_ball_zero_iff.mp hz
    have hvb : v ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff]
      apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hd.ne').mp
      rw [← norm_pow, hv]
      exact mem_ball_zero_iff.mp hw
    have huv : f (φ u) = f (φ v) := by
      rw [← hfactor u hub, ← hfactor v hvb, hu, hv]
      exact heq
    simpa only [hu, hv] using (hkernel u hub v hvb).mp huv
  refine ⟨d, hd, hdm, r, hr, φ, ψ, hφan, hφinj, hφ0, hφmap, hφV,
    hψan, hψinj, hψ0.trans (congrArg f hφ0),
    fun z hz => (hfactor z hz).symm, himage, ?_⟩
  calc
    Filter.map ψ (𝓝 0) = Filter.map (fun z => f (φ z)) (𝓝 0) := hmap
    _ = Filter.map f (Filter.map φ (𝓝 0)) := by rw [Filter.map_map]; rfl
    _ = Filter.map f (𝓝 a) := congrArg (Filter.map f) hφmap

