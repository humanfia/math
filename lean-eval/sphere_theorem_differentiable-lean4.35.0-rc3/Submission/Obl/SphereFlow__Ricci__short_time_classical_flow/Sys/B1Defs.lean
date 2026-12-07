import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Interface
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Integral
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Euclid
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.CoreA

/-!
# Definitions of layer B1 (energies of tuples, the regularized field)

Vector version of o071's `An/CoreB1.lean`. For a tuple `u : Fin N → M → ℝ` the energy of order
`k` is the sum of the scalar energies of the components (`venergy`). The regularized vector field
is `Gr ε u = J_ε (P (J_ε u))` (componentwise mollifier). The two estimates used by the
time-dependent argument:

* `energy_ineq`: the derivative of the energy of order `n` along `Gr ε` is bounded by
  `C (venergy (max (n-1) n₀)) * (1 + venergy n)` for `n ≥ n₀ d = 2 d + 6`, uniformly in
  `ε ∈ (0,1]`;
* `l2_diff`: the `L²` distance of two regularized flows grows at most exponentially, up to
  `O(ε + δ)`.

STATUS: statements fixed; proofs in progress.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ}

/-- The pairing of the `j`-th derivatives of `g` and `h` at `z` (Hilbert–Schmidt, standard
basis). -/
noncomputable def hsPair (j : ℕ) (g h : Rn d → ℝ) (z : Rn d) : ℝ :=
  ∑ wd : Fin j → Fin d,
    iteratedFDeriv ℝ j g z (fun m => eb (wd m)) * iteratedFDeriv ℝ j h z (fun m => eb (wd m))

/-- The base order of the energy estimates in dimension `d`. -/
def n₀ (d : ℕ) : ℕ := 2 * d + 6

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M) {N : ℕ}

namespace Atlas

/-- The energy of order `k` of a tuple: the sum of the energies of the components. -/
noncomputable def venergy (k : ℕ) (u : Fin N → M → ℝ) : ℝ := ∑ α, A.energy k (u α)

/-- The derivative of `energy n` at `f` in the direction `g`. -/
noncomputable def denergy (n : ℕ) (f g : M → ℝ) : ℝ :=
  ∑ i, ∫ z, A.wt i z * ∑ j ∈ Finset.range (n + 1), 2 * hsPair j (A.hat i f) (A.hat i g) z

/-- The derivative of `venergy n` at `u` in the direction `v`. -/
noncomputable def vdenergy (n : ℕ) (u v : Fin N → M → ℝ) : ℝ := ∑ α, A.denergy n (u α) (v α)

/-- The regularized vector field `J_ε (P (J_ε u))`. -/
noncomputable def Gr (P : QOp A N) (ε : ℝ) (u : Fin N → M → ℝ) : Fin N → M → ℝ :=
  fun α => A.J ε (P.op (fun β => A.J ε (u β)) α)

end Atlas

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
