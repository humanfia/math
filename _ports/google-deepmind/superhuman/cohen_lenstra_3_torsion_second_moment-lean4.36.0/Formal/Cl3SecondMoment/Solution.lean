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
import Formal.Cl3SecondMoment.D_neg_fund_disc
import Formal.Cl3SecondMoment.D_neg_fund_disc_finset
import Formal.Cl3SecondMoment.D_imag_quad
import Formal.Cl3SecondMoment.D_cl_torsion
import Formal.Cl3SecondMoment.T1

/-
# Solution Module: Linear Upper Bound for the Second Moment of 3-Torsion

Exports `Cl3SecondMoment.cl3_second_moment_upper` verbatim from
`Formal.Cl3SecondMoment.T1` (without importing
`Formal.Cl3SecondMoment.Challenge`). Contains zero `sorry`s and zero custom
axioms, depending strictly on Lean's three standard kernel axioms (`propext`,
`Classical.choice`, `Quot.sound`). The first-moment Davenport–Heilbronn upper
bound in `Formal.Cl3SecondMoment.A_davenport_heilbronn_upper` is proved
unconditionally from `Formal.Cl3DhN2Lattice.T1`.
-/
