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
import Formal.Cl3DhN2Lattice.L_zeta_moebius

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem sum_tau_le (U : ℝ) (hU : 1 ≤ U) :
    Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun n => ((Nat.divisors n).card : ℝ)) ≤
      U * (1 + Real.log U) := by
  have hcount : ∀ N : ℕ,
      Finset.sum (Finset.Icc 1 N) (fun n => (Nat.divisors n).card) =
        Finset.sum (Finset.Icc 1 N) (fun d => N / d) := by
    intro N
    have h1 :
        Finset.sum (Finset.Icc 1 N) (fun n => (Nat.divisors n).card) =
          Finset.sum (Finset.Icc 1 N)
            (fun n => Finset.sum (Finset.Icc 1 N) (fun d => if d ∣ n then (1 : ℕ) else 0)) := by
      apply Finset.sum_congr rfl
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      have hn_pos : 0 < n := by omega
      rw [← Finset.card_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdn, hn0⟩
        refine ⟨⟨?_, ?_⟩, hdn⟩
        · rcases d with _ | d
          · rcases hdn with ⟨k, hk⟩
            simp at hk
            exact absurd hk hn0
          · omega
        · exact (Nat.le_of_dvd hn_pos hdn).trans hnN
      · rintro ⟨_, hdn⟩
        exact ⟨hdn, by omega⟩
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : 0 < d := by omega
    rw [← Finset.card_filter]
    have himg :
        (Finset.Icc 1 N).filter (fun n => d ∣ n) =
          (Finset.Icc 1 (N / d)).image (fun m => d * m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, m, rfl⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩
        · rcases m with _ | m
          · simp at hn1
          · omega
        · exact (Nat.le_div_iff_mul_le hd0).mpr (by rw [mul_comm]; exact hnN)
      · rintro ⟨m, ⟨hm1, hmd⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, ⟨m, rfl⟩⟩
        · exact Nat.mul_pos hd0 hm1
        · have h := (Nat.le_div_iff_mul_le hd0).mp hmd
          rw [mul_comm] at h
          exact h
    have hinj : Function.Injective (fun m : ℕ => d * m) := by
      intro m₁ m₂ hm
      exact Nat.eq_of_mul_eq_mul_left hd0 hm
    rw [himg, Finset.card_image_of_injective _ hinj]
    simp
  calc
    Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun n => ((Nat.divisors n).card : ℝ))
        = ((Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun n => (Nat.divisors n).card) : ℕ) : ℝ) := by
            rw [← Nat.cast_sum]
      _ = ((Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun d => Nat.floor U / d) : ℕ) : ℝ) := by
            rw [hcount]
      _ = Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun d => ((Nat.floor U / d : ℕ) : ℝ)) := by
            rw [Nat.cast_sum]
      _ ≤ Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun d : ℕ => U * (1 / (d : ℝ))) := by
            apply Finset.sum_le_sum
            intro d hd
            have hd_pos : (0 : ℝ) < (d : ℝ) :=
              Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
            rw [mul_one_div, le_div_iff₀ hd_pos]
            have hmul : ((Nat.floor U / d : ℕ) : ℝ) * (d : ℝ) ≤ (Nat.floor U : ℝ) := by
              rw [← Nat.cast_mul]
              exact Nat.cast_le.mpr (Nat.div_mul_le_self (Nat.floor U) d)
            exact hmul.trans (Nat.floor_le (by linarith : (0 : ℝ) ≤ U))
      _ = U * Finset.sum (Finset.Icc 1 (Nat.floor U)) (fun d : ℕ => 1 / (d : ℝ)) := by
            rw [← Finset.mul_sum]
      _ ≤ U * (1 + Real.log U) :=
            mul_le_mul_of_nonneg_left (hasSum_moebius_div_sq.2.2.2.2 U hU) (by linarith)

end Cl3DhN2Lattice
end
