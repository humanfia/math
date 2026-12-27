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
namespace Cl3SecondMoment

/-- A set `K ⊆ ℝ^d` is a compact origin-symmetric convex body with nonempty interior if it is
compact, convex over `ℝ`, symmetric under negation (`x ∈ K → -x ∈ K`), and has nonempty interior. -/
structure IsSymmConvexBody {d : ℕ} (K : Set (Fin d → ℝ)) : Prop where
  isCompact : IsCompact K
  convex : Convex ℝ K
  symm : ∀ x ∈ K, -x ∈ K
  interior_nonempty : (interior K).Nonempty

/-- The gauge norm (Minkowski functional) of `K ⊆ ℝ^d` at `x`:
`‖x‖_K := inf { λ > 0 : x ∈ λ • K }`, defined via Mathlib's `gauge K x`. -/
def gaugeNorm {d : ℕ} (K : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  gauge K x

/-- The covolume `det(Λ)` of a lattice `Λ ⊆ ℝ^d` with respect to standard Lebesgue measure. -/
def latticeCovolume {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : ℝ :=
  ZLattice.covolume Λ MeasureTheory.volume

/-- The dual lattice `Λ* := { y ∈ ℝ^d : y · x ∈ ℤ for all x ∈ Λ }` of a `ℤ`-submodule
`Λ ⊆ ℝ^d`, viewed as a `ℤ`-submodule of `ℝ^d`. -/
def dualLattice {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) : Submodule ℤ (Fin d → ℝ) where
  carrier := { y : Fin d → ℝ | ∀ x ∈ Λ, ∃ k : ℤ, dotProduct y x = (k : ℝ) }
  zero_mem' := fun x _ => ⟨0, by rw [zero_dotProduct, Int.cast_zero]⟩
  add_mem' := fun ha hb x hx => by
    obtain ⟨ka, hka⟩ := ha x hx
    obtain ⟨kb, hkb⟩ := hb x hx
    exact ⟨ka + kb, by rw [add_dotProduct, hka, hkb, Int.cast_add]⟩
  smul_mem' := fun c y hy x hx => by
    obtain ⟨k, hk⟩ := hy x hx
    refine ⟨c * k, ?_⟩
    calc dotProduct (c • y) x
        = ∑ i : Fin d, (c : ℝ) * (y i * x i) := by simp [dotProduct, zsmul_eq_mul, mul_assoc]
      _ = (c : ℝ) * dotProduct y x := by rw [← Finset.mul_sum]; rfl
      _ = ((c * k : ℤ) : ℝ) := by rw [hk, Int.cast_mul]

@[simp]
theorem mem_dualLattice {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} {y : Fin d → ℝ} :
    y ∈ dualLattice Λ ↔ ∀ x ∈ Λ, ∃ k : ℤ, dotProduct y x = (k : ℝ) :=
  Iff.rfl

/-- The `i`-th successive minimum of a lattice `Λ ⊆ ℝ^d` with respect to `K ⊆ ℝ^d` (1-indexed,
for `1 ≤ i ≤ d`): `ν_i(Λ, K) := inf { λ > 0 : dim span_ℝ(Λ ∩ λ K) ≥ i }`. -/
def succMinima {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ)) (i : ℕ) : ℝ :=
  sInf { r : ℝ | 0 < r ∧ i ≤ Module.finrank ℝ
    (Submodule.span ℝ ((Λ : Set (Fin d → ℝ)) ∩ ((fun x : Fin d → ℝ => r • x) '' K))) }

/-- The dual norm (symmetric support function) of `K ⊆ ℝ^d` at `y`:
`sup_{x ∈ K} |y · x|`. -/
def dualNorm {d : ℕ} (K : Set (Fin d → ℝ)) (y : Fin d → ℝ) : ℝ :=
  sSup ((fun x : Fin d → ℝ => |dotProduct y x|) '' K)

/-- The dual first minimum of a lattice `Λ ⊆ ℝ^d` with respect to `K ⊆ ℝ^d`:
`ν₁*(Λ, K) := inf_{y ∈ Λ* \ {0}} sup_{x ∈ K} |y · x|`. -/
def dualFirstMin {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (K : Set (Fin d → ℝ)) : ℝ :=
  sInf (dualNorm K '' ((dualLattice Λ : Set (Fin d → ℝ)) \ {0}))

end Cl3SecondMoment
end
