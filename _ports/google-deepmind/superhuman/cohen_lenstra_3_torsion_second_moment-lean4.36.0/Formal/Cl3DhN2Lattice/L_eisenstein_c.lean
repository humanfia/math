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
import Formal.Cl3DhN2Lattice.D_psi
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.L_eisenstein_inv
import Formal.Cl3DhN2Lattice.L_eisenstein_a
import Formal.Cl3DhN2Lattice.L_eisenstein_b

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem eisenstein_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 4 ≤ T → ∀ z : UpperHalfPlane,
      0 ≤ eisenstein T z ∧ eisenstein T z ≤ C := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := eisenstein_sub_one_bound
  refine ⟨1 + 2 * Real.sqrt 5 * C₀, by positivity, ?_⟩
  intro T hT z
  have hT_pos : 0 < T := by linarith
  have hinv := eisenstein_sl2_invariant T hT_pos z
  refine ⟨hinv.2.1, ?_⟩
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← hinv.2.2.1 γ]
  set w : UpperHalfPlane := γ • z
  have hw : w ∈ fundDom := by
    refine ⟨hγ.2, ?_⟩
    simpa [Complex.normSq_apply, sq] using hγ.1
  rcases le_or_gt (2 * T) w.im with hge | hlt
  · rw [(eisenstein_eq_zero_of_ge hT hw).1 hge]
    positivity
  · have hbound : |eisenstein T w - 1| ≤
        C₀ * Real.sqrt (w.im / T) * Real.log (2 + T / w.im) :=
      hC₀ T hT w hw hlt
    have hw_pos : 0 < w.im := w.im_pos
    have ht_pos : 0 < 2 + T / w.im := by positivity
    have hlog_le : Real.log (2 + T / w.im) ≤ 2 * Real.sqrt (2 + T / w.im) := by
      have h1 : Real.log (Real.sqrt (2 + T / w.im)) = Real.log (2 + T / w.im) / 2 :=
        Real.log_sqrt ht_pos.le
      have h2 : Real.log (Real.sqrt (2 + T / w.im)) ≤ Real.sqrt (2 + T / w.im) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht_pos)
      linarith
    have hinner : (w.im / T) * (2 + T / w.im) ≤ 5 := by
      have hmul : (w.im / T) * (2 + T / w.im) = 2 * (w.im / T) + 1 := by
        have hcancel : (w.im / T) * (T / w.im) = 1 := by
          rw [← inv_div w.im T]
          exact mul_inv_cancel₀ (div_pos hw_pos hT_pos).ne'
        linarith [mul_add (w.im / T) 2 (T / w.im)]
      have hdiv : w.im / T < 2 := (div_lt_iff₀ hT_pos).mpr hlt
      linarith
    have hprod : Real.sqrt (w.im / T) * Real.log (2 + T / w.im) ≤ 2 * Real.sqrt 5 := by
      calc Real.sqrt (w.im / T) * Real.log (2 + T / w.im)
          ≤ Real.sqrt (w.im / T) * (2 * Real.sqrt (2 + T / w.im)) :=
            mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg _)
        _ = 2 * (Real.sqrt (w.im / T) * Real.sqrt (2 + T / w.im)) := by ring
        _ = 2 * Real.sqrt ((w.im / T) * (2 + T / w.im)) := by
            rw [← Real.sqrt_mul (div_pos hw_pos hT_pos).le]
        _ ≤ 2 * Real.sqrt 5 :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by norm_num)
    have hstep : C₀ * Real.sqrt (w.im / T) * Real.log (2 + T / w.im) ≤ 2 * Real.sqrt 5 * C₀ := by
      calc C₀ * Real.sqrt (w.im / T) * Real.log (2 + T / w.im)
          = C₀ * (Real.sqrt (w.im / T) * Real.log (2 + T / w.im)) := by ring
        _ ≤ C₀ * (2 * Real.sqrt 5) := mul_le_mul_of_nonneg_left hprod hC₀_pos.le
        _ = 2 * Real.sqrt 5 * C₀ := by ring
    linarith [(abs_le.mp hbound).2]

end Cl3DhN2Lattice
end
