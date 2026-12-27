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
import Formal.Cl3SecondMoment.D_arith_funcs
import Formal.Cl3SecondMoment.D_rank2_pair
import Formal.Cl3SecondMoment.D_rank2_datum
import Formal.Cl3SecondMoment.D_box_saving
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.D_ideal_prim_conj
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_minkowski_red_ideal
import Formal.Cl3SecondMoment.D_neg_fund_disc

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

/-- For a positive integer `z`, its dyadic floor exponent `⌊log₂ z⌋` (with `dyadExp 0 = 0`). -/
def dyadExp (z : ℕ) : ℕ :=
  Nat.log 2 z

/-- For a positive integer `z`, its dyadic floor power `2 ^ ⌊log₂ z⌋` (with `dyadPow 0 = 1`). -/
def dyadPow (z : ℕ) : ℕ :=
  2 ^ Nat.log 2 z

/-- Dyadic box structure `ℬ₁` for Regime 1, storing the 11 natural exponents encoding the powers
of `2`: `(Y₁, Y₂, Y₃, Y₄, V, Q₂', Q₃', Q₄', M, H₂, H₃) ∈ {2^m : m ∈ ℕ}¹¹`. -/
@[ext]
structure BoxR1 where
  /-- Dyadic exponent of `Y₁ = 2 ^ mY1`. -/
  mY1 : ℕ
  /-- Dyadic exponent of `Y₂ = 2 ^ mY2`. -/
  mY2 : ℕ
  /-- Dyadic exponent of `Y₃ = 2 ^ mY3`. -/
  mY3 : ℕ
  /-- Dyadic exponent of `Y₄ = 2 ^ mY4`. -/
  mY4 : ℕ
  /-- Dyadic exponent of `V = 2 ^ mV`. -/
  mV : ℕ
  /-- Dyadic exponent of `Q₂' = 2 ^ mQ2'`. -/
  mQ2' : ℕ
  /-- Dyadic exponent of `Q₃' = 2 ^ mQ3'`. -/
  mQ3' : ℕ
  /-- Dyadic exponent of `Q₄' = 2 ^ mQ4'`. -/
  mQ4' : ℕ
  /-- Dyadic exponent of `M = 2 ^ mM`. -/
  mM : ℕ
  /-- Dyadic exponent of `H₂ = 2 ^ mH2`. -/
  mH2 : ℕ
  /-- Dyadic exponent of `H₃ = 2 ^ mH3`. -/
  mH3 : ℕ
  deriving DecidableEq

/-- Dyadic box structure `ℬ₂` for Regime 2, extending `BoxR1` with the 12th natural exponent
`mH4` encoding `H₄ = 2 ^ mH4`. -/
@[ext]
structure BoxR2 extends BoxR1 where
  /-- Dyadic exponent of `H₄ = 2 ^ mH4`. -/
  mH4 : ℕ
  deriving DecidableEq

/-- Dyadic scale `Y₁ := 2 ^ mY1`. -/
def BoxR1.Y1 (b : BoxR1) : ℕ := 2 ^ b.mY1

/-- Dyadic scale `Y₂ := 2 ^ mY2`. -/
def BoxR1.Y2 (b : BoxR1) : ℕ := 2 ^ b.mY2

/-- Dyadic scale `Y₃ := 2 ^ mY3`. -/
def BoxR1.Y3 (b : BoxR1) : ℕ := 2 ^ b.mY3

/-- Dyadic scale `Y₄ := 2 ^ mY4`. -/
def BoxR1.Y4 (b : BoxR1) : ℕ := 2 ^ b.mY4

/-- Dyadic scale `V := 2 ^ mV`. -/
def BoxR1.V (b : BoxR1) : ℕ := 2 ^ b.mV

/-- Dyadic scale `Q₂' := 2 ^ mQ2'`. -/
def BoxR1.Q2' (b : BoxR1) : ℕ := 2 ^ b.mQ2'

/-- Dyadic scale `Q₃' := 2 ^ mQ3'`. -/
def BoxR1.Q3' (b : BoxR1) : ℕ := 2 ^ b.mQ3'

/-- Dyadic scale `Q₄' := 2 ^ mQ4'`. -/
def BoxR1.Q4' (b : BoxR1) : ℕ := 2 ^ b.mQ4'

/-- Dyadic scale `M := 2 ^ mM`. -/
def BoxR1.M (b : BoxR1) : ℕ := 2 ^ b.mM

/-- Dyadic scale `H₂ := 2 ^ mH2`. -/
def BoxR1.H2 (b : BoxR1) : ℕ := 2 ^ b.mH2

/-- Dyadic scale `H₃ := 2 ^ mH3`. -/
def BoxR1.H3 (b : BoxR1) : ℕ := 2 ^ b.mH3

/-- Dyadic scale `H₄ := 2 ^ mH4`. -/
def BoxR2.H4 (b : BoxR2) : ℕ := 2 ^ b.mH4

/-- `Fin 3`-indexed accessor for `(Y₂, Y₃, Y₄)` (`0 ↦ Y₂`, `1 ↦ Y₃`, `2 ↦ Y₄`). -/
def BoxR1.YF (b : BoxR1) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => b.Y2
  | 1 => b.Y3
  | _ => b.Y4

/-- `Fin 3`-indexed accessor for `(Q₂', Q₃', Q₄')` (`0 ↦ Q₂'`, `1 ↦ Q₃'`, `2 ↦ Q₄'`). -/
def BoxR1.Q'F (b : BoxR1) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => b.Q2'
  | 1 => b.Q3'
  | _ => b.Q4'

/-- `Fin 3`-indexed accessor for `(H₂, H₃, H₄)` (`0 ↦ H₂`, `1 ↦ H₃`, `2 ↦ H₄`). -/
def BoxR2.HF (b : BoxR2) (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => b.H2
  | 1 => b.H3
  | _ => b.H4

@[simp] theorem BoxR1.YF_zero (b : BoxR1) : b.YF 0 = b.Y2 := rfl
@[simp] theorem BoxR1.YF_one (b : BoxR1) : b.YF 1 = b.Y3 := rfl
@[simp] theorem BoxR1.YF_two (b : BoxR1) : b.YF 2 = b.Y4 := rfl

@[simp] theorem BoxR1.Q'F_zero (b : BoxR1) : b.Q'F 0 = b.Q2' := rfl
@[simp] theorem BoxR1.Q'F_one (b : BoxR1) : b.Q'F 1 = b.Q3' := rfl
@[simp] theorem BoxR1.Q'F_two (b : BoxR1) : b.Q'F 2 = b.Q4' := rfl

@[simp] theorem BoxR2.HF_zero (b : BoxR2) : b.HF 0 = b.H2 := rfl
@[simp] theorem BoxR2.HF_one (b : BoxR2) : b.HF 1 = b.H3 := rfl
@[simp] theorem BoxR2.HF_two (b : BoxR2) : b.HF 2 = b.H4 := rfl

/-- Box-saving parameter `δ₂ := Y₂ M / (V H₂²)` of a dyadic box. -/
def BoxR1.delta2 (b : BoxR1) : ℝ :=
  boxDelta (b.Y2 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H2 : ℝ)

/-- Box-saving parameter `δ₃ := Y₃ M / (V H₃²)` of a dyadic box. -/
def BoxR1.delta3 (b : BoxR1) : ℝ :=
  boxDelta (b.Y3 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H3 : ℝ)

/-- Box-saving parameter `δ₄ := Y₄ M / (V H₄²)` of a Regime 2 dyadic box. -/
def BoxR2.delta4 (b : BoxR2) : ℝ :=
  boxDelta (b.Y4 : ℝ) (b.V : ℝ) (b.M : ℝ) (b.H4 : ℝ)

/-- Median box-saving parameter `δ_mid := median(δ₂, δ₃, δ₄)` of a Regime 2 dyadic box. -/
def BoxR2.deltaMid (b : BoxR2) : ℝ :=
  boxDeltaMid (b.Y2 : ℝ) (b.Y3 : ℝ) (b.Y4 : ℝ) (b.V : ℝ) (b.M : ℝ)
    (b.H2 : ℝ) (b.H3 : ℝ) (b.H4 : ℝ)

/-- Median rescaled box width `W_mid := median(W₂, W₃, W₄)` of a Regime 2 dyadic box. -/
def BoxR2.Wmid (b : BoxR2) : ℝ :=
  boxWMid (b.Y2 : ℝ) (b.Y3 : ℝ) (b.Y4 : ℝ) (b.H2 : ℝ) (b.H3 : ℝ) (b.H4 : ℝ)

/-- Archimedean box-saving factor `D_mid` of a Regime 2 dyadic box. -/
def BoxR2.Dmid (b : BoxR2) : ℝ :=
  boxDmid (b.Y2 : ℝ) (b.Y3 : ℝ) (b.Y4 : ℝ) (b.V : ℝ) (b.M : ℝ)
    (b.H2 : ℝ) (b.H3 : ℝ) (b.H4 : ℝ)

/-- The 11-tuple of dyadic floor exponents of `(y₁, y₂, y₃, y₄, v₁, |q₂|, |q₃|, |q₄|, |M₁|, |n₂|, |n₃|)`
associated to a rank-2 3-torsion datum `d`. -/
def Rank2Datum.toBoxR1 {p : Rank2Pair} (d : Rank2Datum p) : BoxR1 where
  mY1 := dyadExp d.y1
  mY2 := dyadExp d.y2
  mY3 := dyadExp d.y3
  mY4 := dyadExp d.y4
  mV := dyadExp d.v1.natAbs
  mQ2' := dyadExp d.q2.natAbs
  mQ3' := dyadExp d.q3.natAbs
  mQ4' := dyadExp d.q4.natAbs
  mM := dyadExp d.M1.natAbs
  mH2 := dyadExp d.n2.natAbs
  mH3 := dyadExp d.n3.natAbs

/-- The 12-tuple of dyadic floor exponents of
`(y₁, y₂, y₃, y₄, v₁, |q₂|, |q₃|, |q₄|, |M₁|, |n₂|, |n₃|, |n₄|)` associated to a rank-2 3-torsion
datum `d`. -/
def Rank2Datum.toBoxR2 {p : Rank2Pair} (d : Rank2Datum p) : BoxR2 where
  toBoxR1 := d.toBoxR1
  mH4 := dyadExp d.n4.natAbs

/-- Componentwise characterization of `d.toBoxR1 = b`. -/
theorem Rank2Datum.toBoxR1_eq_iff {p : Rank2Pair} (d : Rank2Datum p) (b : BoxR1) :
    d.toBoxR1 = b ↔
      dyadExp d.y1 = b.mY1 ∧
      dyadExp d.y2 = b.mY2 ∧
      dyadExp d.y3 = b.mY3 ∧
      dyadExp d.y4 = b.mY4 ∧
      dyadExp d.v1.natAbs = b.mV ∧
      dyadExp d.q2.natAbs = b.mQ2' ∧
      dyadExp d.q3.natAbs = b.mQ3' ∧
      dyadExp d.q4.natAbs = b.mQ4' ∧
      dyadExp d.M1.natAbs = b.mM ∧
      dyadExp d.n2.natAbs = b.mH2 ∧
      dyadExp d.n3.natAbs = b.mH3 := by
  cases b
  simp only [Rank2Datum.toBoxR1, BoxR1.mk.injEq]

/-- Componentwise characterization of `d.toBoxR2 = b`. -/
theorem Rank2Datum.toBoxR2_eq_iff {p : Rank2Pair} (d : Rank2Datum p) (b : BoxR2) :
    d.toBoxR2 = b ↔
      dyadExp d.y1 = b.mY1 ∧
      dyadExp d.y2 = b.mY2 ∧
      dyadExp d.y3 = b.mY3 ∧
      dyadExp d.y4 = b.mY4 ∧
      dyadExp d.v1.natAbs = b.mV ∧
      dyadExp d.q2.natAbs = b.mQ2' ∧
      dyadExp d.q3.natAbs = b.mQ3' ∧
      dyadExp d.q4.natAbs = b.mQ4' ∧
      dyadExp d.M1.natAbs = b.mM ∧
      dyadExp d.n2.natAbs = b.mH2 ∧
      dyadExp d.n3.natAbs = b.mH3 ∧
      dyadExp d.n4.natAbs = b.mH4 := by
  rcases b with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _⟩
  simp only [Rank2Datum.toBoxR2, Rank2Datum.toBoxR1, BoxR2.mk.injEq, BoxR1.mk.injEq, and_assoc]

/-- A rank-2 3-torsion datum `d` attached to `p = (D, H)` realizes Regime 1 box `b1` at scale `B`
if `B^4 ≤ D < 2 B^4`, `d` is non-degenerate (`v₁ ≥ 1`, `M₁ ≠ 0`, `n₂ n₃ n₄ ≠ 0`), the dyadic floor
exponents of `(y₁, y₂, y₃, y₄, v₁, |q₂|, |q₃|, |q₄|, |M₁|, |n₂|, |n₃|)` equal those of `b1`,
`|n₂| ≥ |n₃| ≥ |n₄|`, and (with `H₄ := 2 ^ ⌊log₂ |n₄|⌋` and `δⱼ := Yⱼ M / (V Hⱼ²)`)
`median(δ₂, δ₃, δ₄) ≥ 1 / 1000`. -/
def RealizesBoxR1 (B : ℝ) (b1 : BoxR1) {p : Rank2Pair} (d : Rank2Datum p) : Prop :=
  B ^ 4 ≤ (p.D : ℝ) ∧
  (p.D : ℝ) < 2 * B ^ 4 ∧
  d.IsNondeg ∧
  d.toBoxR1 = b1 ∧
  d.n3.natAbs ≤ d.n2.natAbs ∧
  d.n4.natAbs ≤ d.n3.natAbs ∧
  (1 : ℝ) / 1000 ≤
    boxDeltaMid (b1.Y2 : ℝ) (b1.Y3 : ℝ) (b1.Y4 : ℝ) (b1.V : ℝ) (b1.M : ℝ)
      (b1.H2 : ℝ) (b1.H3 : ℝ) (dyadPow d.n4.natAbs : ℝ)

/-- A rank-2 3-torsion datum `d` attached to `p = (D, H)` realizes Regime 2 box `b2` at scale `B`
if `B^4 ≤ D < 2 B^4`, `d` is non-degenerate, the dyadic floor exponents of
`(y₁, y₂, y₃, y₄, v₁, |q₂|, |q₃|, |q₄|, |M₁|, |n₂|, |n₃|, |n₄|)` equal those of `b2`, and
(with `δⱼ := Yⱼ M / (V Hⱼ²)`) `δ₂ ≤ δ₃ ≤ δ₄` and `δ₃ < 1 / 1000`. -/
def RealizesBoxR2 (B : ℝ) (b2 : BoxR2) {p : Rank2Pair} (d : Rank2Datum p) : Prop :=
  B ^ 4 ≤ (p.D : ℝ) ∧
  (p.D : ℝ) < 2 * B ^ 4 ∧
  d.IsNondeg ∧
  d.toBoxR2 = b2 ∧
  b2.delta2 ≤ b2.delta3 ∧
  b2.delta3 ≤ b2.delta4 ∧
  b2.delta3 < (1 : ℝ) / 1000

/-- Regime 1 box `b1` is nonempty at scale `B` if there exists a rank-2 3-torsion pair `(D, H)` and
an attached datum `d` realizing `b1` at scale `B`. -/
def NonemptyR1 (B : ℝ) (b1 : BoxR1) : Prop :=
  ∃ (p : Rank2Pair) (d : Rank2Datum p), RealizesBoxR1 B b1 d

/-- Regime 2 box `b2` is nonempty at scale `B` if there exists a rank-2 3-torsion pair `(D, H)` and
an attached datum `d` realizing `b2` at scale `B`. -/
def NonemptyR2 (B : ℝ) (b2 : BoxR2) : Prop :=
  ∃ (p : Rank2Pair) (d : Rank2Datum p), RealizesBoxR2 B b2 d

/-- Effective `H₄` upper bound in Regime 1:
`H₄^eff := min(2 H₃, (8 V H₂² + 4 Y₂ M) / (Q₂' H₃), (8 V H₃² + 4 Y₃ M) / (Q₃' H₂))`. -/
def BoxR1.H4eff (b : BoxR1) : ℝ :=
  min (2 * (b.H3 : ℝ))
    (min ((8 * (b.V : ℝ) * (b.H2 : ℝ) ^ 2 + 4 * (b.Y2 : ℝ) * (b.M : ℝ)) /
            ((b.Q2' : ℝ) * (b.H3 : ℝ)))
         ((8 * (b.V : ℝ) * (b.H3 : ℝ) ^ 2 + 4 * (b.Y3 : ℝ) * (b.M : ℝ)) /
            ((b.Q3' : ℝ) * (b.H2 : ℝ))))

/-- 0D tuple count scale `N₄ := min(V Q₂' Q₃' Q₄', V M)`. -/
def BoxR1.N4 (b : BoxR1) : ℝ :=
  min ((b.V : ℝ) * (b.Q2' : ℝ) * (b.Q3' : ℝ) * (b.Q4' : ℝ)) ((b.V : ℝ) * (b.M : ℝ))

/-- Discriminant/divisor ratio parameter `Δ := max(1, B^4 / (V M))`. -/
def BoxR1.Delta (b : BoxR1) (B : ℝ) : ℝ :=
  max 1 (B ^ 4 / ((b.V : ℝ) * (b.M : ℝ)))

/-- Fixed saving exponent `ε₀ := 1 / 200` (eq. (6.5)). -/
def eps0 : ℝ :=
  (1 : ℝ) / 200

/-- Scale-excess product `Π₁(ℬ₁)` for Regime 1:
`(∏_{r=1}^4 B² / Yᵣ) (B / V) (∏_{j=2}^4 B / Qⱼ') (B³ / M) (B² / H₂) (B² / H₃)`. -/
def BoxR1.Pi1 (b : BoxR1) (B : ℝ) : ℝ :=
  ((B ^ 2 / (b.Y1 : ℝ)) * (B ^ 2 / (b.Y2 : ℝ)) * (B ^ 2 / (b.Y3 : ℝ)) * (B ^ 2 / (b.Y4 : ℝ))) *
    (B / (b.V : ℝ)) *
    ((B / (b.Q2' : ℝ)) * (B / (b.Q3' : ℝ)) * (B / (b.Q4' : ℝ))) *
    (B ^ 3 / (b.M : ℝ)) *
    (B ^ 2 / (b.H2 : ℝ)) *
    (B ^ 2 / (b.H3 : ℝ))

/-- Scale-excess product `Π₂(ℬ₂) := Π₁(ℬ₁) · (B² / H₄)` for Regime 2. -/
def BoxR2.Pi2 (b : BoxR2) (B : ℝ) : ℝ :=
  b.toBoxR1.Pi1 B * (B ^ 2 / (b.H4 : ℝ))

/-- Regime 1 2D lattice factor `𝒜_{1,2D} := V H₃ √Y₂`. -/
def BoxR1.A1_2D (b : BoxR1) : ℝ :=
  (b.V : ℝ) * (b.H3 : ℝ) * Real.sqrt (b.Y2 : ℝ)

/-- Regime 1 3D lattice factor `𝒜_{1,3D} := V H₂ H₃ H₄^eff / M`. -/
def BoxR1.A1_3D (b : BoxR1) : ℝ :=
  ((b.V : ℝ) * (b.H2 : ℝ) * (b.H3 : ℝ) * b.H4eff) / (b.M : ℝ)

/-- Regime 2 2D lattice factor `𝒜_{2,2D} := (V √(Y₂ Y₃ Y₄) W_mid) / (√Y₁ D_mid)`. -/
def BoxR2.A2_2D (b : BoxR2) : ℝ :=
  ((b.V : ℝ) * Real.sqrt ((b.Y2 : ℝ) * (b.Y3 : ℝ) * (b.Y4 : ℝ)) * b.Wmid) /
    (Real.sqrt (b.Y1 : ℝ) * b.Dmid)

/-- Regime 2 3D lattice factor `𝒜_{2,3D} := (V H₂ H₃ H₄) / (M D_mid²)`. -/
def BoxR2.A2_3D (b : BoxR2) : ℝ :=
  ((b.V : ℝ) * (b.H2 : ℝ) * (b.H3 : ℝ) * (b.H4 : ℝ)) / ((b.M : ℝ) * b.Dmid ^ 2)

/-- Regime 1 0D main term `𝒯_{1,0D} := N₄`. -/
def BoxR1.T1_0D (b : BoxR1) : ℝ :=
  b.N4

/-- Regime 1 2D main term `𝒯_{1,2D} := (N₄ / (V M)) 𝒜_{1,2D}`. -/
def BoxR1.T1_2D (b : BoxR1) : ℝ :=
  (b.N4 / ((b.V : ℝ) * (b.M : ℝ))) * b.A1_2D

/-- Regime 1 3D main term `𝒯_{1,3D} := (N₄ / (V M)) 𝒜_{1,3D}`. -/
def BoxR1.T1_3D (b : BoxR1) : ℝ :=
  (b.N4 / ((b.V : ℝ) * (b.M : ℝ))) * b.A1_3D

/-- Regime 2 0D main term `𝒯_{2,0D} := N₄`. -/
def BoxR2.T2_0D (b : BoxR2) : ℝ :=
  b.N4

/-- Regime 2 2D main term `𝒯_{2,2D} := (N₄ / (V M)) 𝒜_{2,2D}`. -/
def BoxR2.T2_2D (b : BoxR2) : ℝ :=
  (b.N4 / ((b.V : ℝ) * (b.M : ℝ))) * b.A2_2D

/-- Regime 2 3D main term `𝒯_{2,3D} := (N₄ / (V M)) 𝒜_{2,3D}`. -/
def BoxR2.T2_3D (b : BoxR2) : ℝ :=
  (b.N4 / ((b.V : ℝ) * (b.M : ℝ))) * b.A2_3D

end Cl3SecondMoment
end
