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
import Formal.Cl3DhN2Lattice.D_W_Sfund
import Formal.Cl3DhN2Lattice.D_sieve
import Formal.Cl3DhN2Lattice.L_sieve_decomp
import Formal.Cl3DhN2Lattice.L_sieve_Emid
import Formal.Cl3DhN2Lattice.L_sieve_Elarge
import Formal.Cl3DhN2Lattice.D_Dp
import Formal.Cl3DhN2Lattice.D_disc
import Formal.Cl3DhN2Lattice.D_eisenstein
import Formal.Cl3DhN2Lattice.D_eta_up
import Formal.Cl3DhN2Lattice.D_local_Ip
import Formal.Cl3DhN2Lattice.D_local_U
import Formal.Cl3DhN2Lattice.D_local_quad
import Formal.Cl3DhN2Lattice.D_mobius_R
import Formal.Cl3DhN2Lattice.D_padic_meas
import Formal.Cl3DhN2Lattice.D_quad_field
import Formal.Cl3DhN2Lattice.D_quad_order
import Formal.Cl3DhN2Lattice.D_reduced_form
import Formal.Cl3DhN2Lattice.D_rescaled
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.D_valid

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

theorem SMob_sub_Sfund_bound (B : ℕ → ℝ) (hB : ∀ j : ℕ, 0 ≤ B j) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (X T D₁ ε₀ : ℝ),
        X1 ≤ X →
        T = X ^ (1 / 400 : ℝ) →
        D₁ = X ^ (1 / 32 : ℝ) →
        X ^ (-1 / 400 : ℝ) ≤ ε₀ →
        ε₀ ≤ 1 / 4 →
        ∀ η : ℝ → ℝ,
          ContDiff ℝ (⊤ : ENat) η →
          (∀ u : ℝ, 0 ≤ η u ∧ η u ≤ 1) →
          tsupport η ⊆ Set.Icc (1 / 4 : ℝ) 2 →
          (∀ (j : ℕ) (u : ℝ), ‖iteratedDeriv j η u‖ ≤ B j * ε₀ ^ (-(j : ℤ))) →
          |SMob X T D₁ η - Sfund X T η| ≤ C * X ^ (97 / 100 : ℝ) := by
  obtain ⟨C_dec, hC_dec_pos, h_dec⟩ := SMob_sub_Sfund_le
  obtain ⟨_, C_mid, _, hC_mid_pos, h_mid⟩ := sieve_Emid_bound B hB
  obtain ⟨C_large, hC_large_pos, h_large⟩ := sieve_Elarge_bound B hB
  refine ⟨C_dec * (1 + C_mid + C_large), by positivity, ?_⟩
  intro X T D₁ ε₀ hX hT hD₁ hε₀_lo hε₀_hi η hη_smooth hη_bounds hη_supp hη_deriv
  have h1X1 : (1 : ℝ) ≤ X1 := by
    rw [X1]
    calc
      (1 : ℝ) = (1 : ℝ) ^ 400 := by norm_num
      _ ≤ (8 : ℝ) ^ 400 := by gcongr; norm_num
  have h1X : (1 : ℝ) ≤ X := h1X1.trans hX
  have hX_pow : X ^ (76 / 100 : ℝ) ≤ X ^ (97 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1X (by norm_num)
  have h_exp : (-1 / 400 : ℝ) = -(1 / 400 : ℝ) := by norm_num
  have hε₀_lo' : X ^ (-(1 / 400 : ℝ)) ≤ ε₀ := by
    rw [← h_exp]
    exact hε₀_lo
  have hη_deriv' : ∀ (j : ℕ) (u : ℝ), |iteratedDeriv j η u| ≤ B j * ε₀ ^ (-(j : ℤ)) := by
    intro j u
    simpa only [Real.norm_eq_abs] using hη_deriv j u
  have h_dec_X :=
    h_dec X T D₁ hX hT hD₁ η hη_smooth.continuous.measurable hη_bounds hη_supp
  have h_mid_X :=
    (h_mid X T D₁ hX hT hD₁ ε₀ hε₀_lo' hε₀_hi η hη_smooth hη_bounds hη_supp hη_deriv').2
  have h_large_X : Elarge X T D₁ η ≤ C_large * X ^ (97 / 100 : ℝ) := by
    rw [hT, hD₁]
    exact h_large X hX ε₀ hε₀_lo' hε₀_hi η hη_smooth hη_bounds hη_supp hη_deriv'
  have h_sum :
      X ^ (76 / 100 : ℝ) + X ^ (1 / 1000 : ℝ) * Emid X T D₁ η + Elarge X T D₁ η ≤
        (1 + C_mid + C_large) * X ^ (97 / 100 : ℝ) := by
    calc
      X ^ (76 / 100 : ℝ) + X ^ (1 / 1000 : ℝ) * Emid X T D₁ η + Elarge X T D₁ η
        ≤ X ^ (97 / 100 : ℝ) + C_mid * X ^ (97 / 100 : ℝ) + C_large * X ^ (97 / 100 : ℝ) :=
          add_le_add (add_le_add hX_pow h_mid_X) h_large_X
      _ = (1 + C_mid + C_large) * X ^ (97 / 100 : ℝ) := by ring
  calc
    |SMob X T D₁ η - Sfund X T η|
      ≤ C_dec * (X ^ (76 / 100 : ℝ) + X ^ (1 / 1000 : ℝ) * Emid X T D₁ η + Elarge X T D₁ η) :=
        h_dec_X
    _ ≤ C_dec * ((1 + C_mid + C_large) * X ^ (97 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left h_sum hC_dec_pos.le
    _ = C_dec * (1 + C_mid + C_large) * X ^ (97 / 100 : ℝ) := by ring

end Cl3DhN2Lattice
end
