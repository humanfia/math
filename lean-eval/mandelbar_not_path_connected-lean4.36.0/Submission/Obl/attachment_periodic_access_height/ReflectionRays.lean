import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.ReflectionDynamics

/-! Rays and critical limits under the three parameter-axis reflections. -/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma dynamicalReflection_rayPoint {ω : ℂ} {m : ℤ}
    (hω : ω = rpt 0 ((m : ℝ) / 1023)) (k : ℤ) (s : ℝ) :
    dynamicalReflection ω (rayPoint k s) = rayPoint (m - k) s := by
  rw [dynamicalReflection, hω, rayPoint_eq_rpt, rayPoint_eq_rpt]
  unfold rpt
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_zero,
    zero_add, Int.cast_sub, map_ofNat]
  push_cast
  ring

theorem dynamicalReflection_ray {ω c : ℂ} {m : ℤ} (hω : ω ^ 3 = 1)
    (hm : ω = rpt 0 ((m : ℝ) / 1023)) (hc : dynamicalReflection ω c = c)
    (hcM : c ∈ Mandelbar) (k : ℤ) (s : ℝ) :
    dynamicalReflection ω (ray (bchart c) k s) = ray (bchart c) (m - k) s := by
  have hb := bchart_bottcher hcM
  have hmem (l : ℤ) : ray (bchart c) l s ∈ bdom c :=
    (mem_bdom_iff_escapes hcM).mpr (hb.ray_mem l s)
  apply injOn_bott c (dynamicalReflection_mem_bdom hω hc (hmem k)) (hmem (m - k))
  rw [bott_dynamicalReflection hω hc (hmem k), ← bchart_apply, ← bchart_apply,
    hb.b_ray, hb.b_ray, dynamicalReflection_rayPoint hm]

theorem reflected_ray_landing {ω c p : ℂ} {m k : ℤ} (hω : ω ^ 3 = 1)
    (hm : ω = rpt 0 ((m : ℝ) / 1023)) (hc : dynamicalReflection ω c = c)
    (hcM : c ∈ Mandelbar) (hl : Tendsto (ray (bchart c) k) atBot (𝓝 p)) :
    Tendsto (ray (bchart c) (m - k)) atBot (𝓝 (dynamicalReflection ω p)) := by
  have hh := (continuous_dynamicalReflection ω).continuousAt.tendsto.comp hl
  simpa only [Function.comp_def, dynamicalReflection_ray hω hm hc hcM] using hh

lemma exists_axis_reflection {c : ℂ} (hc : (c ^ 3).im = 0) :
    ∃ i : Fin 3, ∃ ω : ℂ, ω ^ 3 = 1 ∧
      ω = rpt 0 (((341 * (i.val : ℤ) : ℤ) : ℝ) / 1023) ∧
      dynamicalReflection ω c = c := by
  have hω : ∃ ω : ℂ, ω ^ 3 = 1 ∧ dynamicalReflection ω c = c := by
    by_cases hc0 : c = 0
    · exact ⟨1, by norm_num, by simp [hc0, dynamicalReflection]⟩
    · refine ⟨c / conj c, ?_, ?_⟩
      · have he : conj (c ^ 3) = c ^ 3 := by
          apply Complex.ext
          · exact Complex.conj_re _
          · rw [Complex.conj_im, hc, neg_zero]
        rw [div_pow, ← map_pow, he, div_self (pow_ne_zero _ hc0)]
      · exact div_mul_cancel₀ c (by simpa using hc0)
  obtain ⟨ω, hω, hωc⟩ := hω
  obtain ⟨i, hi, he⟩ := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).eq_pow_of_pow_eq_one hω
  refine ⟨⟨i, hi⟩, ω, hω, ?_, hωc⟩
  rw [← he, ← Complex.exp_nat_mul, rpt]
  congr 1
  push_cast
  ring

lemma critical_limit_fixed_by_reflection {ω c p : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 p)) :
    dynamicalReflection ω p = p := by
  have hh := (continuous_dynamicalReflection ω).continuousAt.tendsto.comp ht
  simp only [Function.comp_def, dynamicalReflection_iterate hω hc, hc] at hh
  exact tendsto_nhds_unique hh ht

lemma cycle_fixed_by_reflection {ω c p : ℂ} (hω : ω ^ 3 = 1)
    (hc : dynamicalReflection ω c = c) (hp : (Tantibar c)^[5] p = p)
    {j : ℕ} (hj : dynamicalReflection ω ((Tantibar c)^[j] p) = (Tantibar c)^[j] p) :
    dynamicalReflection ω p = p := by
  have hcycle : (Tantibar c)^[5 * j] p = p := by
    rw [Function.iterate_mul]
    exact (show IsFixedPt ((Tantibar c)^[5]) p from hp).iterate j
  calc
    dynamicalReflection ω p = dynamicalReflection ω ((Tantibar c)^[5 * j] p) := by rw [hcycle]
    _ = dynamicalReflection ω ((Tantibar c)^[4 * j] ((Tantibar c)^[j] p)) := by
      rw [← Function.iterate_add_apply]
      congr 2
      omega
    _ = (Tantibar c)^[4 * j] ((Tantibar c)^[j] p) := by
      rw [dynamicalReflection_iterate hω hc, hj]
    _ = p := by
      rw [← Function.iterate_add_apply, show 4 * j + j = 5 * j by omega, hcycle]

end Submission.Obl.attachment_periodic_access_height
