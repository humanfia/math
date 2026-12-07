import Mathlib
import Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface

/-!
# Basic definitions for the analytic core

Chart representations, the density of the reference measure in a chart, the reference integral
on `M`, iterated chart derivatives along words, and the Sobolev energies.

All integrals are Lebesgue integrals over `R2` of functions extended by zero outside a chart
target, so no measure on `M` is needed.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time

variable {M : Type*} [TopologicalSpace M]

namespace Atlas

variable (A : Atlas M)

/-- The representation of `f` in chart `i`. -/
noncomputable def hat (i : A.ι) (f : M → ℝ) : R2 → ℝ := f ∘ (A.ch i).symm

/-- Extension by zero outside the target of chart `i`. -/
noncomputable def ext0 (i : A.ι) (g : R2 → ℝ) : R2 → ℝ :=
  Set.indicator (A.ch i).target g

/-- The transition map from chart `i` to chart `l`. -/
noncomputable def tr (i l : A.ι) : R2 → R2 := (A.ch l) ∘ (A.ch i).symm

open Classical in
/-- The density, in chart `i`, of the reference measure
`μ = ∑ l, (ch l).symm_* (σ l ^ 2 · Lebesgue)`. -/
noncomputable def dens (i : A.ι) (z : R2) : ℝ :=
  ∑ l, if (A.ch i).symm z ∈ (A.ch l).source then
      A.σ l ((A.ch i).symm z) ^ 2 * |(fderiv ℝ (A.tr i l) z).det|
    else 0

/-- The reference integral of a function on `M`. -/
noncomputable def integral (f : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z)) z

/-- The weight of chart `i` in the energies: `σ_i² · dens_i` on the target, `0` outside. -/
noncomputable def wt (i : A.ι) : R2 → ℝ :=
  A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z)

end Atlas

/-- The square of the Hilbert–Schmidt norm of the `j`-th derivative of `g` at `z`, in the standard
basis: the sum of the squares of all partial derivatives of order `j`. -/
noncomputable def hs2 (j : ℕ) (g : R2 → ℝ) (z : R2) : ℝ :=
  ∑ wd : Fin j → Fin 2, (iteratedFDeriv ℝ j g z (fun m => eb (wd m))) ^ 2

namespace Atlas

variable (A : Atlas M)

/-- The Sobolev energy of order `k`: `∑_i ∫ σ_i² dens_i ∑_{j ≤ k} |D^j f̂_i|²`. -/
noncomputable def energy (k : ℕ) (f : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z

/-- The partial derivative of `f` along the word `wd` in chart `i`, localized by `σ i`. It is a
function on `M`, supported in the support of `σ i`. -/
noncomputable def dpart (i : A.ι) {j : ℕ} (wd : Fin j → Fin 2) (f : M → ℝ) (x : M) : ℝ :=
  A.σ i x * iteratedFDeriv ℝ j (A.hat i f) (A.ch i x) (fun m => eb (wd m))

end Atlas

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time
