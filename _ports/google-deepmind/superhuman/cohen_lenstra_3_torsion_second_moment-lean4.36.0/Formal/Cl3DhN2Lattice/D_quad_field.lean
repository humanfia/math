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
import Formal.Cl3DhN2Lattice.D_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

/-- For each nonnegative integer `D`, `quadField D` is the subfield `K_{-D} = ℚ(i√D)` of `ℂ`
(with `K_0 = ℚ` and `[K_{-D} : ℚ] = 2` for `D ≥ 1`). -/
def quadField (D : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {Complex.I * (Real.sqrt D : ℂ)}

/-- Every `quadField D` (including `D = 0`) is a number field, since `i√D` is a root of the monic
polynomial `X ^ 2 + C (D : ℚ) ∈ ℚ[X]`. -/
instance instNumberFieldQuadField (D : ℕ) : NumberField (quadField D) := by
  have hsq : (Complex.I * (Real.sqrt D : ℂ)) ^ 2 = -(D : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg D),
      Complex.ofReal_natCast, neg_one_mul]
  have hx : IsIntegral ℚ (Complex.I * (Real.sqrt D : ℂ)) := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (D : ℚ), ?_, ?_⟩
    · refine (Polynomial.monic_X_pow 2).add_of_left ?_
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_two)
    · simp [hsq]
  have hchar : CharZero (quadField D) :=
    ⟨fun a b h => by
      have hq : (a : ℚ) = (b : ℚ) :=
        (algebraMap ℚ (quadField D)).injective (by
          rw [map_natCast, map_natCast]
          exact h)
      exact Nat.cast_injective hq⟩
  have hfin : Module.Finite ℚ (quadField D) :=
    IntermediateField.adjoin.finiteDimensional hx
  refine @NumberField.mk _ _ hchar ?_
  convert hfin

/-- The ring of integers `𝒪_{K_{-D}}` of `K_{-D}`. -/
abbrev quadInt (D : ℕ) :=
  NumberField.RingOfIntegers (quadField D)

/-- The `3`-torsion subgroup `Cl(K_{-D})[3] = {c ∈ Cl(K_{-D}) : c ^ 3 = 1}` of the ideal class
group of `K_{-D}`. -/
def cl3Subgroup (D : ℕ) : Subgroup (ClassGroup (quadInt D)) where
  carrier := {c | c ^ 3 = 1}
  one_mem' := show (1 : ClassGroup (quadInt D)) ^ 3 = 1 from one_pow 3
  mul_mem' := fun {a b} ha hb => by
    change a ^ 3 = 1 at ha
    change b ^ 3 = 1 at hb
    change (a * b) ^ 3 = 1
    rw [mul_pow, ha, hb, one_mul]
  inv_mem' := fun {a} ha => by
    change a ^ 3 = 1 at ha
    change a⁻¹ ^ 3 = 1
    rw [inv_pow, ha, inv_one]

/-- For real `X`, `N3Tot X` is
`𝒩_3^{tot}(X) = #{(-D, G) : -D ∈ ℱ⁻(X), G ≤ Cl(K_{-D})[3], |G| = 3}`. -/
def N3Tot (X : ℝ) : ℕ :=
  ∑ d ∈ FMinus X, Nat.card {G : Subgroup (cl3Subgroup d.natAbs) // Nat.card G = 3}

end Cl3DhN2Lattice
end
