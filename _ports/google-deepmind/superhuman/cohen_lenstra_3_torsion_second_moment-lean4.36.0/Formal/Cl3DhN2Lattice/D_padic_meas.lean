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
namespace Cl3DhN2Lattice

/-- Equip `ℤ_[p]` with its Borel σ-algebra. -/
instance (priority := low) instMeasurableSpacePadicInt (p : ℕ) [Fact p.Prime] :
    MeasurableSpace (PadicInt p) :=
  borel (PadicInt p)

/-- The measurable structure on `ℤ_[p]` is the Borel σ-algebra. -/
instance (priority := low) instBorelSpacePadicInt (p : ℕ) [Fact p.Prime] :
    BorelSpace (PadicInt p) :=
  ⟨rfl⟩

/-- The unique normalized additive Haar measure `μ_p` on `ℤ_[p]`, satisfying `μ_p(ℤ_[p]) = 1`. -/
def padicMeas (p : ℕ) [Fact p.Prime] : MeasureTheory.Measure (PadicInt p) :=
  MeasureTheory.Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (PadicInt p))

instance instIsAddHaarMeasurePadicMeas (p : ℕ) [Fact p.Prime] :
    MeasureTheory.Measure.IsAddHaarMeasure (padicMeas p) := by
  unfold padicMeas
  infer_instance

instance instIsProbabilityMeasurePadicMeas (p : ℕ) [Fact p.Prime] :
    MeasureTheory.IsProbabilityMeasure (padicMeas p) :=
  ⟨by
    change MeasureTheory.Measure.addHaarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (PadicInt p))
        ((⊤ : TopologicalSpace.PositiveCompacts (PadicInt p)) : Set (PadicInt p)) = 1
    rw [MeasureTheory.Measure.addHaarMeasure_self]⟩

/-- The normalized product additive Haar measure `μ_p^{(d)}` on `ℤ_[p]^d`
(modeled as `Fin d → ℤ_[p]`), satisfying `μ_p^{(d)}(ℤ_[p]^d) = 1`. -/
def padicMeasPi (p d : ℕ) [Fact p.Prime] :
    MeasureTheory.Measure (Fin d → PadicInt p) :=
  MeasureTheory.Measure.pi (fun _ : Fin d => padicMeas p)

instance instIsProbabilityMeasurePadicMeasPi (p d : ℕ) [Fact p.Prime] :
    MeasureTheory.IsProbabilityMeasure (padicMeasPi p d) := by
  unfold padicMeasPi
  infer_instance

end Cl3DhN2Lattice
end
