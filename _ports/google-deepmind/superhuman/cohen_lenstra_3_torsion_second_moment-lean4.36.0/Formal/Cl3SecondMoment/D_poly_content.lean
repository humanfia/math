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

/-- Content of an integer polynomial `f ∈ ℤ[X]`, defined as the greatest common divisor of the
absolute values of its coefficients (and `0` for `f = 0`). -/
def intPolyContent (f : Polynomial ℤ) : ℕ :=
  f.support.gcd fun j => (f.coeff j).natAbs

end Cl3SecondMoment
end
