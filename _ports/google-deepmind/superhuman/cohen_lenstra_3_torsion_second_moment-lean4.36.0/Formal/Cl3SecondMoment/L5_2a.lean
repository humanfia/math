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
import Formal.Cl3SecondMoment.D_local_type
import Formal.Cl3SecondMoment.D_arith_funcs

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3SecondMoment

theorem s2_ge_ceil_half {p : ℕ} {τ : LocalType} (hτ : τ.IsValid p) :
    (τ.e + τ.a + 1) / 2 + τ.extra ≤ τ.s2 ∧
      1 ≤ (τ.e + τ.a + 1) / 2 + τ.extra := by
  have he : 1 ≤ τ.e := hτ.e_pos
  let g : ℕ → ℕ := fun x => τ.e - τ.a - 2 * x
  have hg : Antitone g := fun _ _ h => by dsimp only [g]; omega
  have heMid : τ.eMid = g τ.fMid := by
    change median3 (g τ.f2) (g τ.f3) (g τ.f4) = g (median3 τ.f2 τ.f3 τ.f4)
    simp only [median3, hg.map_max, hg.map_min]
    generalize g τ.f2 = x, g τ.f3 = y, g τ.f4 = z
    omega
  rw [LocalType.s2, heMid]
  dsimp only [g]
  constructor <;> omega

end Cl3SecondMoment
end
