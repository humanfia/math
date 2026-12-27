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
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_P12
import Formal.Cl3SecondMoment.L3_2_ids
import Formal.Cl3SecondMoment.L3_2_quad
import Formal.Cl3SecondMoment.L3_3
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem datum_rational_formulas {p : Rank2Pair} (d : Rank2Datum p) (hd : d.IsNondeg) :
    d.M1 ^ 2 * d.u1 =
        d.v1 * (d.n2 ^ 3 * d.q3 * d.q4 + d.n3 ^ 3 * d.q2 * d.q4 + d.n4 ^ 3 * d.q2 * d.q3) -
          d.n2 * d.n3 * d.n4 * (2 * d.q2 * d.q3 * d.q4 + d.v1 ^ 3) ∧
      (∀ (j k l : Fin 3), j ≠ k → j ≠ l → k ≠ l →
        d.M1 ^ 2 * d.wF j =
          d.nF j ^ 3 * (2 * d.v1 ^ 3 - d.q2 * d.q3 * d.q4) -
            3 * d.n2 * d.n3 * d.n4 * d.qF j * d.v1 ^ 2 +
            d.qF j ^ 2 * (d.nF k ^ 3 * d.qF l + d.nF l ^ 3 * d.qF k)) ∧
      -(p.D : ℤ) * d.M1 ^ 4 = polyP12 d.v1 d.q2 d.q3 d.q4 d.n2 d.n3 d.n4 := by
  have hv1 : d.v1 ≠ 0 := by
    have := hd.1
    omega
  have hn2 : d.n2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hd.2.2)
  have hq2 : d.q2 ≠ 0 := (datum_q_ne_zero_and_gcd d 0).1
  have hM1 : d.M1 = d.q2 * d.q3 * d.q4 - d.v1 ^ 3 := rfl
  have hquad2 := datum_norm_and_quad_eq d 0 1 2 (by decide) (by decide) (by decide)
  simp only [Rank2Datum.nF_zero, Rank2Datum.nF_one, Rank2Datum.nF_two,
    Rank2Datum.qF_zero, Rank2Datum.yF_zero, Rank2Datum.yF_one, Rank2Datum.yF_two] at hquad2
  have hy2M : d.q2 * d.n3 * d.n4 - d.v1 * d.n2 ^ 2 = (d.y2 : ℤ) * d.M1 := hquad2.2
  have hy3M : d.q3 * d.n2 * d.n4 - d.v1 * d.n3 ^ 2 = (d.y3 : ℤ) * d.M1 := by
    simpa using (datum_norm_and_quad_eq d 1 0 2 (by decide) (by decide) (by decide)).2
  have hy4M : d.q4 * d.n2 * d.n3 - d.v1 * d.n4 ^ 2 = (d.y4 : ℤ) * d.M1 := by
    simpa using (datum_norm_and_quad_eq d 2 0 1 (by decide) (by decide) (by decide)).2
  have hsyz := datum_syzygy_and_norms d
  have hu1 :
      d.M1 ^ 2 * d.u1 =
        d.v1 * (d.n2 ^ 3 * d.q3 * d.q4 + d.n3 ^ 3 * d.q2 * d.q4 + d.n4 ^ 3 * d.q2 * d.q3) -
          d.n2 * d.n3 * d.n4 * (2 * d.q2 * d.q3 * d.q4 + d.v1 ^ 3) := by
    apply mul_left_cancel₀ (mul_ne_zero hn2 hq2)
    have hstep : d.n2 * d.q2 * (d.M1 ^ 2 * d.u1) =
        d.v1 ^ 2 * ((d.y2 : ℤ) * d.M1) ^ 2 - d.n2 ^ 2 * ((d.y2 : ℤ) * d.M1) * d.M1 -
          d.q2 ^ 2 * ((d.y3 : ℤ) * d.M1) * ((d.y4 : ℤ) * d.M1) := by
      linear_combination d.M1 ^ 2 * hquad2.1
    rw [hstep, ← hy2M, ← hy3M, ← hy4M, hM1]
    ring
  refine ⟨hu1, ?_, ?_⟩
  · have hwF : ∀ j : Fin 3, 2 * (d.yF j : ℤ) * d.nF j = d.v1 * d.wF j - d.u1 * d.qF j := by
      intro j
      fin_cases j
      · exact hsyz.2.2.1.2.1.1
      · exact hsyz.2.2.1.2.1.2.1
      · exact hsyz.2.2.1.2.1.2.2
    intro j k l hjk hjl hkl
    apply mul_left_cancel₀ hv1
    have hstep : d.v1 * (d.M1 ^ 2 * d.wF j) =
        2 * ((d.yF j : ℤ) * d.M1) * d.M1 * d.nF j + (d.M1 ^ 2 * d.u1) * d.qF j := by
      linear_combination -d.M1 ^ 2 * hwF j
    rw [hstep, ← (datum_norm_and_quad_eq d j k l hjk hjl hkl).2, hu1, hM1]
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first
      | exact absurd rfl hjk
      | exact absurd rfl hjl
      | exact absurd rfl hkl
      | (dsimp [Rank2Datum.qF, Rank2Datum.nF]; ring)
  · apply mul_left_cancel₀ (pow_ne_zero 2 hv1)
    have hnorm1 : d.u1 ^ 2 + (p.D : ℤ) * d.v1 ^ 2 = 4 * (d.y2 : ℤ) * (d.y3 : ℤ) * (d.y4 : ℤ) :=
      hsyz.2.1.1.1
    have hstep : d.v1 ^ 2 * (-(p.D : ℤ) * d.M1 ^ 4) =
        (d.M1 ^ 2 * d.u1) ^ 2 -
          4 * ((d.y2 : ℤ) * d.M1) * ((d.y3 : ℤ) * d.M1) * ((d.y4 : ℤ) * d.M1) * d.M1 := by
      linear_combination -d.M1 ^ 4 * hnorm1
    rw [hstep, hu1, ← hy2M, ← hy3M, ← hy4M, hM1, polyP12]
    ring

end Cl3SecondMoment
end
