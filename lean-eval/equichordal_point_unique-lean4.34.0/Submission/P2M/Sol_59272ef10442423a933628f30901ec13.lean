import Submission.P2M.Context_3cc4d4ec9f8348f1aa7439809cd96dea
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_zero_iff_activeTrace_escape
import Submission.Theorems.Thm_Geometry_Equichordal_fanWordCharacteristic_product_bounds
import Submission.Theorems.Thm_Geometry_Equichordal_fanWord_activeTrace_index_bounds
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic
                                                                                          
                                                                             
                                                                         
                                                       
                     

open Geometry.Equichordal Metric Set Filter Topology

-- Weighted trace decay controls the Cartesian phase even when its axial center escapes.
theorem _root_.P2M_Sol_59272ef10442423a933628f30901ec13.solution (b : ℝ) (hb : 0 < b) (hb1 : b < 1 / 2)
    (φ : ℂ → ℂ × ℂ) (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hfamily : ∀ (w : List Bool) (z : ℂ), ‖z‖ < r →
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).1 -
        fanHalfCenter (fanWordIndex 0 w)‖ ≤ C * fanWordCharacteristic b w * ‖z‖ ^ 2 ∧
      ‖(fanWordCurve (b : ℂ) ((1 - 2 * b) / (1 + 2 * b)) φ w z).2‖ ≤
        C * fanWordCharacteristic b w * ‖z‖)
    (w : ℕ → List Bool)
    (hc : Tendsto (fun n => fanWordCharacteristic b (w n)) atTop (𝓝 0)) :
    let μ := (1 - 2 * b) / (1 + 2 * b)
    let Ψ := fanWordCurve (b : ℂ) μ φ
    TendstoUniformlyOn
      (fun n z => Ψ (w n) z - (fanHalfCenter (fanWordIndex 0 (w n)), 0))
      (fun _ => 0) atTop (ball (0 : ℂ) r) ∧
    TendstoUniformlyOn
      (fun n z => semiProjectivePoint (b : ℂ) (Ψ (w n) z).1 (Ψ (w n) z).2 -
        (fanHalfCenter (fanWordIndex 0 (w n)), 0))
      (fun _ => 0) atTop (ball (0 : ℂ) r) := by
  let μ := (1 - 2 * b) / (1 + 2 * b)
  let Ψ := fanWordCurve (b : ℂ) μ φ
  let c := fun n => fanWordCharacteristic b (w n)
  let m := fun n => (fanWordActiveTrace (w n)).length
  let a := fun n => fanHalfCenter (fanWordIndex 0 (w n))
  change TendstoUniformlyOn (fun n z => Ψ (w n) z - (a n, 0))
      (fun _ => 0) atTop (ball (0 : ℂ) r) ∧ _
  have hchar : ∀ n, 0 < c n ∧ c n ≤ 1 := by
    obtain ⟨hq, hq1, hh⟩ := fanWordCharacteristic_product_bounds b hb hb1
    intro n
    exact ⟨(hh (w n)).2.1, (hh (w n)).2.2.1.trans (pow_le_one₀ hq.le hq1.le)⟩
  have hwlimit : Tendsto (fun n => ((m n : ℝ) + 1) * c n) atTop (𝓝 0) :=
    (fanWordCharacteristic_zero_iff_activeTrace_escape b hb hb1).2 w |>.2 hc
  have hbound : ∀ n z, ‖z‖ < r →
      ‖(Ψ (w n) z).1 - a n‖ ≤ C * c n * r ^ 2 ∧
      ‖(Ψ (w n) z).2‖ ≤ C * c n * r := by
    intro n z hz
    obtain ⟨hx, hy⟩ := hfamily (w n) z hz
    have hs : ‖z‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg z]
    exact ⟨hx.trans (mul_le_mul_of_nonneg_left hs (mul_nonneg hC.le (hchar n).1.le)),
      hy.trans (mul_le_mul_of_nonneg_left hz.le (mul_nonneg hC.le (hchar n).1.le))⟩
  have hcenter : ∀ n, ‖a n - (b : ℂ)‖ ≤ 3 * ((m n : ℝ) + 1) := by
    intro n
    let k := fanWordIndex 0 (w n)
    have hi : (k.natAbs : ℝ) ≤ 2 * ((m n : ℝ) + 1) := by
      exact_mod_cast (fanWord_activeTrace_index_bounds (w n)).1
    have hnk : ‖(k : ℂ)‖ = (k.natAbs : ℝ) := by simp
    have hconstant : ‖(-1 / 2 : ℂ) - (b : ℂ)‖ ≤ 1 := by
      have hh := norm_sub_le (-1 / 2 : ℂ) (b : ℂ)
      norm_num [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at hh
      linarith
    have heq : a n - (b : ℂ) = (k : ℂ) + ((-1 / 2 : ℂ) - (b : ℂ)) := by
      dsimp [a, k, fanHalfCenter]
      push_cast
      ring
    calc
      _ = ‖(k : ℂ) + ((-1 / 2 : ℂ) - (b : ℂ))‖ := by rw [heq]
      _ ≤ ‖(k : ℂ)‖ + ‖(-1 / 2 : ℂ) - (b : ℂ)‖ := norm_add_le _ _
      _ ≤ (k.natAbs : ℝ) + 1 := by rw [hnk]; exact add_le_add le_rfl hconstant
      _ ≤ 3 * ((m n : ℝ) + 1) := by
        have hm : 0 ≤ (m n : ℝ) := Nat.cast_nonneg _
        linarith
  have hfirst : Tendsto (fun n => C * c n * r ^ 2) atTop (𝓝 0) := by
    simpa using (hc.const_mul C).mul_const (r ^ 2)
  have hsecond : Tendsto (fun n => C * c n * r) atTop (𝓝 0) := by
    simpa using (hc.const_mul C).mul_const r
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht : Tendsto (fun n => C * c n * r ^ 2 + C * c n * r) atTop (𝓝 0) := by
      simpa using hfirst.add hsecond
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    have hzr : ‖z‖ < r := by simpa using hz
    obtain ⟨hx, hy⟩ := hbound n z hzr
    have hh : ‖Ψ (w n) z - (a n, 0)‖ ≤ C * c n * r ^ 2 + C * c n * r := by
      change max ‖(Ψ (w n) z).1 - a n‖ ‖(Ψ (w n) z).2 - 0‖ ≤ _
      rw [sub_zero]
      exact max_le (hx.trans (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg hC.le (hchar n).1.le) hr.le)))
        (hy.trans (le_add_of_nonneg_left (mul_nonneg
          (mul_nonneg hC.le (hchar n).1.le) (sq_nonneg r))))
    simpa only [dist_zero_left] using hh.trans_lt hn
  · let Y := fun n => C ^ 2 * r ^ 3 * c n + 3 * C * r * (((m n : ℝ) + 1) * c n)
    have hY : Tendsto Y atTop (𝓝 0) := by
      simpa [Y] using (hc.const_mul (C ^ 2 * r ^ 3)).add (hwlimit.const_mul (3 * C * r))
    have hybound : ∀ n z, ‖z‖ < r → ‖((Ψ (w n) z).1 - (b : ℂ)) * (Ψ (w n) z).2‖ ≤ Y n := by
      intro n z hz
      obtain ⟨hx, hy⟩ := hbound n z hz
      have hxu : ‖(Ψ (w n) z).1 - a n‖ ≤ C * r ^ 2 := by
        apply hx.trans
        have hh := mul_le_mul_of_nonneg_left (hchar n).2 (mul_nonneg hC.le (sq_nonneg r))
        nlinarith
      have hxb : ‖(Ψ (w n) z).1 - (b : ℂ)‖ ≤ C * r ^ 2 + 3 * ((m n : ℝ) + 1) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (a n) _).trans (add_le_add hxu (hcenter n))
      calc
        _ = ‖(Ψ (w n) z).1 - (b : ℂ)‖ * ‖(Ψ (w n) z).2‖ := norm_mul _ _
        _ ≤ (C * r ^ 2 + 3 * ((m n : ℝ) + 1)) * (C * c n * r) :=
          mul_le_mul hxb hy (norm_nonneg _) (by positivity)
        _ = Y n := by dsimp [Y]; ring
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have ht : Tendsto (fun n => C * c n * r ^ 2 + Y n) atTop (𝓝 0) := by
      simpa using hfirst.add hY
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro z hz
    have hzr : ‖z‖ < r := by simpa using hz
    have hx := (hbound n z hzr).1
    have hy := hybound n z hzr
    have hYn : 0 ≤ Y n := (norm_nonneg _).trans hy
    have hh : ‖semiProjectivePoint (b : ℂ) (Ψ (w n) z).1 (Ψ (w n) z).2 - (a n, 0)‖ ≤
        C * c n * r ^ 2 + Y n := by
      change max ‖(Ψ (w n) z).1 - a n‖ ‖((Ψ (w n) z).1 - (b : ℂ)) * (Ψ (w n) z).2 - 0‖ ≤ _
      rw [sub_zero]
      exact max_le (hx.trans (le_add_of_nonneg_right hYn))
        (hy.trans (le_add_of_nonneg_left (mul_nonneg
          (mul_nonneg hC.le (hchar n).1.le) (sq_nonneg r))))
    simpa only [dist_zero_left] using hh.trans_lt hn

