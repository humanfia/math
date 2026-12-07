import Mathlib

/-!
# Basic definitions for the `d`-dimensional analytic core

This is the `d`-dimensional version of the definitions used by the analytic core of the
accepted obligation o071 (`Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Interface`
and `...An.Basic`), where the model space was `ℝ²`.

* `Rn d`: the model space `EuclideanSpace ℝ (Fin d)`, with standard basis `eb`.
* `Atlas d M`: a finite smooth atlas of `M` by open subsets of `Rn d`, together with a quadratic
  partition of unity `∑ σ i ^ 2 = 1` subordinate to it.
* Chart representations, the density of the reference measure, the reference integral, the
  weights and the Sobolev energies.

All integrals are Lebesgue integrals over `Rn d` of functions extended by zero outside a chart
target, so no measure on `M` is needed.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

/-- The model space. -/
abbrev Rn (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The standard basis vectors of `Rn d`. -/
noncomputable abbrev eb {d : ℕ} (j : Fin d) : Rn d := EuclideanSpace.single j 1

/-- A finite smooth atlas of a space by open subsets of `Rn d`, together with a quadratic
partition of unity `∑ σ i ^ 2 = 1` subordinate to it. -/
structure Atlas (d : ℕ) (M : Type*) [TopologicalSpace M] where
  /-- The index type of the charts. -/
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  /-- The charts. -/
  ch : ι → OpenPartialHomeomorph M (Rn d)
  /-- Smooth transition maps. -/
  trans_smooth : ∀ i j, ContDiffOn ℝ ∞ (ch j ∘ (ch i).symm)
    ((ch i).target ∩ (ch i).symm ⁻¹' (ch j).source)
  /-- The partition functions. -/
  σ : ι → M → ℝ
  σ_smooth : ∀ i j, ContDiffOn ℝ ∞ (σ j ∘ (ch i).symm) (ch i).target
  σ_supp : ∀ i, tsupport (σ i) ⊆ (ch i).source
  σ_nonneg : ∀ i x, 0 ≤ σ i x
  σ_sum : ∀ x, ∑ i, σ i x ^ 2 = 1

scoped instance {d : ℕ} {M : Type*} [TopologicalSpace M] (A : Atlas d M) : Fintype A.ι :=
  A.instFintype
scoped instance {d : ℕ} {M : Type*} [TopologicalSpace M] (A : Atlas d M) : DecidableEq A.ι :=
  A.instDecEq

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- Smoothness of a real function, read in every chart of the atlas. -/
def Atlas.Smooth (A : Atlas d M) (f : M → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (A.ch i).symm) (A.ch i).target

namespace Atlas

variable (A : Atlas d M)

/-- The representation of `f` in chart `i`. -/
noncomputable def hat (i : A.ι) (f : M → ℝ) : Rn d → ℝ := f ∘ (A.ch i).symm

/-- Extension by zero outside the target of chart `i`. -/
noncomputable def ext0 (i : A.ι) (g : Rn d → ℝ) : Rn d → ℝ :=
  Set.indicator (A.ch i).target g

/-- The transition map from chart `i` to chart `l`. -/
noncomputable def tr (i l : A.ι) : Rn d → Rn d := (A.ch l) ∘ (A.ch i).symm

open Classical in
/-- The density, in chart `i`, of the reference measure
`μ = ∑ l, (ch l).symm_* (σ l ^ 2 · Lebesgue)`. -/
noncomputable def dens (i : A.ι) (z : Rn d) : ℝ :=
  ∑ l, if (A.ch i).symm z ∈ (A.ch l).source then
      A.σ l ((A.ch i).symm z) ^ 2 * |(fderiv ℝ (A.tr i l) z).det|
    else 0

/-- The reference integral of a function on `M`. -/
noncomputable def integral (f : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * f ((A.ch i).symm z)) z

/-- The weight of chart `i` in the energies: `σ_i² · dens_i` on the target, `0` outside. -/
noncomputable def wt (i : A.ι) : Rn d → ℝ :=
  A.ext0 i (fun z => A.σ i ((A.ch i).symm z) ^ 2 * A.dens i z)

end Atlas

/-- The square of the Hilbert–Schmidt norm of the `j`-th derivative of `g` at `z`, in the standard
basis: the sum of the squares of all partial derivatives of order `j`. -/
noncomputable def hs2 (j : ℕ) (g : Rn d → ℝ) (z : Rn d) : ℝ :=
  ∑ wd : Fin j → Fin d, (iteratedFDeriv ℝ j g z (fun m => eb (wd m))) ^ 2

namespace Atlas

variable (A : Atlas d M)

/-- The Sobolev energy of order `k`: `∑_i ∫ σ_i² dens_i ∑_{j ≤ k} |D^j f̂_i|²`. -/
noncomputable def energy (k : ℕ) (f : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (k + 1), hs2 j (A.hat i f) z

/-- The partial derivative of `f` along the word `wd` in chart `i`, localized by `σ i`. It is a
function on `M`, supported in the support of `σ i`. -/
noncomputable def dpart (i : A.ι) {j : ℕ} (wd : Fin j → Fin d) (f : M → ℝ) (x : M) : ℝ :=
  A.σ i x * iteratedFDeriv ℝ j (A.hat i f) (A.ch i x) (fun m => eb (wd m))

end Atlas

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
