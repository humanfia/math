import Submission.P2M.Context_68a9159c063b43e7a49af2b573a3a896
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
                                                    
                                                         
                                                       

open Topology Filter Metric Set

theorem _root_.P2M_Sol_b777a098ba35406294638f9dbf3f1fe7.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (g : ℂ → E) (r : ℝ) (hr : 0 < r) (d : ℕ) (hd : 0 < d)
    (hg : AnalyticOnNhd ℂ g (ball 0 r))
    (hconstant : ∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      z ^ d = w ^ d → g z = g w) :
    ∃ G : ℂ → E,
      AnalyticOnNhd ℂ G (ball 0 (r ^ d)) ∧ G 0 = g 0 ∧
      (∀ z ∈ ball (0 : ℂ) r, G (z ^ d) = g z) ∧
      G '' ball 0 (r ^ d) = g '' ball 0 r ∧
      Filter.map G (𝓝 0) = Filter.map g (𝓝 0) ∧
      (∀ G' : ℂ → E, (∀ z ∈ ball (0 : ℂ) r, G' (z ^ d) = g z) →
        EqOn G' G (ball 0 (r ^ d))) := by
  let R : ℂ → ℂ := fun w => w ^ ((d : ℂ)⁻¹)
  have hRpow (w : ℂ) : R w ^ d = w := Complex.cpow_nat_inv_pow w hd.ne'
  have hR0 : R 0 = 0 := by simp [R, hd.ne']
  have hRcont : ContinuousAt R 0 := by
    apply Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp))
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
    positivity
  have hRmem {w : ℂ} (hw : w ∈ ball (0 : ℂ) (r ^ d)) : R w ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff] at hw ⊢
    apply (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hd.ne').mp
    rwa [← norm_pow, hRpow]
  have hpowmem {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
      z ^ d ∈ ball (0 : ℂ) (r ^ d) := by
    rw [mem_ball_zero_iff, norm_pow]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.le hd.ne').mpr
      (mem_ball_zero_iff.mp hz)
  let G : ℂ → E := fun w => g (R w)
  have hfactor (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : G (z ^ d) = g z :=
    hconstant _ (hRmem (hpowmem hz)) z hz (hRpow _)
  have hG0 : G 0 = g 0 := by simp [G, hR0]
  have hGcont : ContinuousAt G 0 := by
    exact ((hg 0 (mem_ball_self hr)).continuousAt.comp_of_eq hRcont hR0)
  have hGoff (w : ℂ) (hw : w ∈ ball (0 : ℂ) (r ^ d)) (hw0 : w ≠ 0) :
      AnalyticAt ℂ G w := by
    let S : ℂ → ℂ := fun t => R w * (t / w) ^ ((d : ℂ)⁻¹)
    have hS : AnalyticAt ℂ S w := by
      apply analyticAt_const.mul
      exact (analyticAt_id.div_const).cpow analyticAt_const (by simp [hw0])
    have hSw : S w = R w := by simp [S, hw0]
    have hSpow (t : ℂ) : S t ^ d = t := by
      dsimp only [S]
      rw [mul_pow, hRpow, Complex.cpow_nat_inv_pow _ hd.ne']
      exact mul_div_cancel₀ t hw0
    have hSball : ∀ᶠ t in 𝓝 w, S t ∈ ball (0 : ℂ) r :=
      hS.continuousAt.eventually (isOpen_ball.mem_nhds (hSw ▸ hRmem hw))
    have heq : (fun t => g (S t)) =ᶠ[𝓝 w] G := by
      filter_upwards [hSball, isOpen_ball.mem_nhds hw] with t ht htr
      exact hconstant (S t) ht (R t) (hRmem htr) ((hSpow t).trans (hRpow t).symm)
    exact ((hg (R w) (hRmem hw)).comp_of_eq hS hSw).congr heq
  have hGan : AnalyticOnNhd ℂ G (ball 0 (r ^ d)) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst w
      apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hGcont
      apply eventually_nhdsWithin_iff.mpr
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (pow_pos hr d))] with w hw hw0
      exact (hGoff w hw hw0).differentiableAt
    · exact hGoff w hw hw0
  have hpowmap : Filter.map (fun z : ℂ => z ^ d) (𝓝 0) = 𝓝 0 := by
    apply le_antisymm
    · simpa only [Tendsto, zero_pow hd.ne'] using (continuous_pow d).tendsto (0 : ℂ)
    · have ht : Filter.map R (𝓝 0) ≤ 𝓝 0 := by
        simpa only [ContinuousAt, Tendsto, hR0] using hRcont
      have h := Filter.map_mono (m := fun z : ℂ => z ^ d) ht
      simpa only [Filter.map_map, Function.comp_def, hRpow, Filter.map_id'] using h
  refine ⟨G, hGan, hG0, hfactor, ?_, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨R w, hRmem hw, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z ^ d, hpowmem hz, hfactor z hz⟩
  · calc
      Filter.map G (𝓝 0) = Filter.map G (Filter.map (fun z : ℂ => z ^ d) (𝓝 0)) :=
        congrArg (Filter.map G) hpowmap.symm
      _ = Filter.map (fun z => G (z ^ d)) (𝓝 0) := by rw [Filter.map_map]; rfl
      _ = Filter.map g (𝓝 0) := by
        apply Filter.map_congr
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
        exact hfactor z hz
  · intro G' hG' w hw
    calc
      G' w = G' (R w ^ d) := congrArg G' (hRpow w).symm
      _ = g (R w) := hG' _ (hRmem hw)
      _ = G w := rfl

