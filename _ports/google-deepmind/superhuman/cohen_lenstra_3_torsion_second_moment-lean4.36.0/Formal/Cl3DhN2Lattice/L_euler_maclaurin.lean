/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem euler_maclaurin_first_order (h : ℝ → ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hh : ContDiff ℝ 1 h) (hvanish : ∀ x : ℝ, (M : ℝ) ≤ x → h x = 0) :
    ((∑ m ∈ Finset.Icc 1 M, h (m : ℝ)) - (∫ v in (0 : ℝ)..(M : ℝ), h v) =
      -(1 / 2 : ℝ) * h 0 +
        (∑ m ∈ Finset.range M,
          (∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v))) ∧
    |(∑' m : ℕ, h ((m + 1 : ℕ) : ℝ)) - (∫ v in Set.Ioi (0 : ℝ), h v)| ≤
      (1 / 2 : ℝ) * |h 0| + (1 / 2 : ℝ) * (∫ v in Set.Ioi (0 : ℝ), |deriv h v|) := by
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hcont : Continuous h := hh.continuous
  have hdiff : Differentiable ℝ h := hh.differentiable (by simp)
  have hcont_deriv : Continuous (deriv h) := hh.continuous_deriv (by simp)
  -- Step 1: Integration by parts on each unit interval [m, m + 1].
  have hibp : ∀ m : ℕ,
      (∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v) =
        (1 / 2 : ℝ) * h ((m : ℝ) + 1) + (1 / 2 : ℝ) * h (m : ℝ) -
          (∫ v in (m : ℝ)..((m : ℝ) + 1), h v) := by
    intro m
    have hibp_raw := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (m : ℝ)) (b := (m : ℝ) + 1)
      (u := fun v : ℝ => v - (m : ℝ) - 1 / 2)
      (u' := fun _ : ℝ => (1 : ℝ))
      (v := h)
      (v' := deriv h)
      (fun v _ => ((hasDerivAt_id v).sub_const (m : ℝ)).sub_const (1 / 2 : ℝ))
      (fun v _ => (hdiff v).hasDerivAt)
      (continuous_const.intervalIntegrable (m : ℝ) ((m : ℝ) + 1))
      (hcont_deriv.intervalIntegrable (m : ℝ) ((m : ℝ) + 1))
    simp only [one_mul] at hibp_raw
    have hrhs : (((m : ℝ) + 1) - (m : ℝ) - 1 / 2) * h ((m : ℝ) + 1) -
        ((m : ℝ) - (m : ℝ) - 1 / 2) * h (m : ℝ) =
        (1 / 2 : ℝ) * h ((m : ℝ) + 1) + (1 / 2 : ℝ) * h (m : ℝ) := by ring
    linarith [hibp_raw, hrhs]
  -- Step 2: Telescoping identity over m = 0, ..., N - 1 for any N.
  have htelescope : ∀ N : ℕ,
      (∑ m ∈ Finset.range N,
        (∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v)) =
        (∑ m ∈ Finset.Icc 1 N, h (m : ℝ)) + (1 / 2 : ℝ) * h 0 -
          (1 / 2 : ℝ) * h (N : ℝ) - (∫ v in (0 : ℝ)..(N : ℝ), h v) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hn_not_mem : n + 1 ∉ Finset.Icc 1 n := by simp
      have hsum_succ : (∑ m ∈ Finset.Icc 1 (n + 1), h (m : ℝ)) =
          h ((n : ℝ) + 1) + ∑ m ∈ Finset.Icc 1 n, h (m : ℝ) := by
        rw [hIcc, Finset.sum_insert hn_not_mem]
        push_cast
        ring
      have hint_adj : (∫ v in (0 : ℝ)..(((n + 1 : ℕ) : ℝ)), h v) =
          (∫ v in (0 : ℝ)..(n : ℝ), h v) + (∫ v in (n : ℝ)..((n : ℝ) + 1), h v) := by
        push_cast
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable (0 : ℝ) (n : ℝ))
          (hcont.intervalIntegrable (n : ℝ) ((n : ℝ) + 1))).symm
      have hn_cast : h (((n + 1 : ℕ) : ℝ)) = h ((n : ℝ) + 1) := by push_cast; rfl
      rw [Finset.sum_range_succ, ih, hibp n, hsum_succ, hint_adj, hn_cast]
      ring
  -- Deduce Part 1 using h(M) = 0.
  have hpart1 :
      (∑ m ∈ Finset.Icc 1 M, h (m : ℝ)) - (∫ v in (0 : ℝ)..(M : ℝ), h v) =
        -(1 / 2 : ℝ) * h 0 +
          (∑ m ∈ Finset.range M,
            (∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v)) := by
    have htelM := htelescope M
    have hhM : h (M : ℝ) = 0 := hvanish (M : ℝ) le_rfl
    linarith
  refine ⟨hpart1, ?_⟩
  -- Step 3: Reduce the infinite sum and improper integrals on (0, ∞) to [0, M].
  have hsum_range_eq_Icc : ∀ N : ℕ,
      (∑ m ∈ Finset.range N, h ((m + 1 : ℕ) : ℝ)) = ∑ m ∈ Finset.Icc 1 N, h (m : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp)]
      ring
  have hsum_inf : (∑' m : ℕ, h ((m + 1 : ℕ) : ℝ)) = ∑ m ∈ Finset.Icc 1 M, h (m : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range M)]
    · exact hsum_range_eq_Icc M
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      apply hvanish
      exact_mod_cast (by omega : M ≤ m + 1)
  have integral_Ioi_eq_interval : ∀ f : ℝ → ℝ, Continuous f →
      (∀ x : ℝ, (M : ℝ) < x → f x = 0) →
      (∫ v in Set.Ioi (0 : ℝ), f v) = ∫ v in (0 : ℝ)..(M : ℝ), f v := by
    intro f hf_cont hf_zero
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (M : ℝ) ∪ Set.Ioi (M : ℝ) := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases hxM : x ≤ (M : ℝ)
        · exact Or.inl ⟨hx, hxM⟩
        · exact Or.inr (by linarith)
      · rintro (⟨hx, _⟩ | hx)
        · exact hx
        · linarith
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) (M : ℝ)) (Set.Ioi (M : ℝ)) := by
      rw [Set.disjoint_iff]
      rintro x ⟨⟨_, hx1⟩, hx2⟩
      simp only [Set.mem_Ioi, Set.mem_empty_iff_false] at hx2 ⊢
      linarith
    have hint1 : MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) (M : ℝ)) :=
      (hf_cont.intervalIntegrable (0 : ℝ) (M : ℝ)).1
    have heq0 : Set.EqOn (fun _ : ℝ => (0 : ℝ)) f (Set.Ioi (M : ℝ)) :=
      fun x hx => (hf_zero x hx).symm
    have hint2 : MeasureTheory.IntegrableOn f (Set.Ioi (M : ℝ)) :=
      MeasureTheory.integrableOn_zero.congr_fun heq0 measurableSet_Ioi
    have hint2_zero : (∫ x in Set.Ioi (M : ℝ), f x) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun x hx => hf_zero x hx
    rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
      hint2_zero, add_zero, intervalIntegral.integral_of_le hM0]
  have integral_eq_sum_range : ∀ f : ℝ → ℝ, Continuous f → ∀ N : ℕ,
      (∫ v in (0 : ℝ)..(N : ℝ), f v) =
        ∑ m ∈ Finset.range N, ∫ v in (m : ℝ)..((m : ℝ) + 1), f v := by
    intro f hf_cont N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (0 : ℝ) (n : ℝ))
        (hf_cont.intervalIntegrable (n : ℝ) ((n : ℝ) + 1))).symm
  have hint_inf : (∫ v in Set.Ioi (0 : ℝ), h v) = ∫ v in (0 : ℝ)..(M : ℝ), h v :=
    integral_Ioi_eq_interval h hcont (fun x hx => hvanish x (le_of_lt hx))
  have hderiv_zero_gt : ∀ x : ℝ, (M : ℝ) < x → |deriv h x| = 0 := by
    intro x hx
    have hev : Filter.EventuallyEq (nhds x) h (fun _ : ℝ => (0 : ℝ)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) (fun y hy => hvanish y (le_of_lt hy))
    have hd : deriv h x = 0 := ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv
    simp [hd]
  have hint_deriv_inf : (∫ v in Set.Ioi (0 : ℝ), |deriv h v|) =
      ∑ m ∈ Finset.range M, ∫ v in (m : ℝ)..((m : ℝ) + 1), |deriv h v| := by
    rw [integral_Ioi_eq_interval (fun v => |deriv h v|) (continuous_abs.comp hcont_deriv)
        hderiv_zero_gt,
      integral_eq_sum_range (fun v => |deriv h v|) (continuous_abs.comp hcont_deriv) M]
  -- Step 4: Bound each interval integral using |v - m - 1/2| ≤ 1/2 on [m, m + 1].
  have hterm_le : ∀ m : ℕ,
      |∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v| ≤
        (1 / 2 : ℝ) * ∫ v in (m : ℝ)..((m : ℝ) + 1), |deriv h v| := by
    intro m
    have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    have hcont_term : Continuous (fun v : ℝ => (v - (m : ℝ) - 1 / 2) * deriv h v) :=
      (((continuous_id.sub continuous_const).sub continuous_const).mul hcont_deriv)
    have h1 : |∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v| ≤
        ∫ v in (m : ℝ)..((m : ℝ) + 1), |(v - (m : ℝ) - 1 / 2) * deriv h v| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (μ := MeasureTheory.volume)
          (f := fun v : ℝ => (v - (m : ℝ) - 1 / 2) * deriv h v) hm_le
    have h2 : (∫ v in (m : ℝ)..((m : ℝ) + 1), |(v - (m : ℝ) - 1 / 2) * deriv h v|) ≤
        (1 / 2 : ℝ) * ∫ v in (m : ℝ)..((m : ℝ) + 1), |deriv h v| := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hm_le
      · exact (continuous_abs.comp hcont_term).intervalIntegrable _ _
      · exact (continuous_const.mul (continuous_abs.comp hcont_deriv)).intervalIntegrable _ _
      · intro v hv
        rw [Set.mem_Icc] at hv
        rw [abs_mul]
        have hv_abs : |v - (m : ℝ) - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        exact mul_le_mul_of_nonneg_right hv_abs (abs_nonneg (deriv h v))
    linarith
  rw [hsum_inf, hint_inf, hpart1, hint_deriv_inf]
  set S := ∑ m ∈ Finset.range M,
    (∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v)
  have htri1 : |-(1 / 2 : ℝ) * h 0 + S| ≤ |-(1 / 2 : ℝ) * h 0| + |S| := by
    simpa only [Real.norm_eq_abs] using norm_add_le (-(1 / 2 : ℝ) * h 0) S
  have hh0_abs : |-(1 / 2 : ℝ) * h 0| = (1 / 2 : ℝ) * |h 0| := by
    rw [abs_mul]
    norm_num
  have htri2 : |S| ≤
      ∑ m ∈ Finset.range M,
        |∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v| := by
    simpa only [Real.norm_eq_abs] using
      norm_sum_le (Finset.range M)
        (fun m : ℕ => ∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v)
  have hsum_bound :
      (∑ m ∈ Finset.range M,
        |∫ v in (m : ℝ)..((m : ℝ) + 1), (v - (m : ℝ) - 1 / 2) * deriv h v|) ≤
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range M, ∫ v in (m : ℝ)..((m : ℝ) + 1), |deriv h v| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun m _ => hterm_le m)
  linarith

end Cl3DhN2Lattice
end
