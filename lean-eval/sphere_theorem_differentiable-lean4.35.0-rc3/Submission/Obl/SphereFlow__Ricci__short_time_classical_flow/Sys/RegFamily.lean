import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.B1
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.RFMain

/-!
# The regularized family (vector version of o071's `An/RegFamily.lean`)

For every scale `ε ∈ (0,1]` a solution `W ε` of the regularized system
`∂_t W = Gr ε W = J_ε P(J_ε W)`, `W ε 0 = φ`, on a common interval `[0, T₀]`, smooth in space,
with energies of every order bounded uniformly in `ε` and `t`, and `L²`-Cauchy as `ε → 0`.

The construction and the estimates are in `Sys/RFOp.lean` (the nonlinearity `P (J ε ·)` on
`Fin N → C(M, ℝ)`: continuity and Lipschitz bound on sup-norm balls) and `Sys/RFMain.lean`
(`RF.reg_family_of`: the family, for given energy and `L²` difference inequalities); here they
are instantiated with `energy_ineq` and `l2_diff` of layer B1.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] (A : Atlas d M)
  {N : ℕ}

theorem reg_family (hd : 0 < d) (P : QOp A N) (hP : P.Compatible) (φ : Fin N → M → ℝ)
    (hφ : ∀ α, A.Smooth (φ α)) :
    ∃ T₀ > (0 : ℝ), ∃ W : ℝ → ℝ → Fin N → M → ℝ,
      (∀ ε, W ε 0 = φ) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α, A.Smooth (W ε t α) ∧ Continuous (W ε t α)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α x,
        W ε t α x = φ α x + ∫ s in (0 : ℝ)..t, A.Gr P ε (W ε s) α x) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, ∀ α,
        TendstoUniformly (fun s => W ε s α) (W ε t α) (𝓝[Icc 0 T₀] t)) ∧
      (∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i α, ∀ m : ℕ, ContinuousOn
        (fun p : ℝ × Rn d => iteratedFDeriv ℝ m (A.hat i (W ε p.1 α)) p.2)
        (Icc 0 T₀ ×ˢ (A.ch i).target)) ∧
      (∀ n : ℕ, ∃ B : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀, A.venergy n (W ε t) ≤ B) ∧
      (∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 T₀,
        ∑ α, A.integral ((W ε t α - W δ t α) ^ 2) ≤ C * (ε + δ)) :=
  RF.reg_family_of A hd P hP φ hφ (fun n hn => energy_ineq A hd P hP n hn) (l2_diff A hd P hP)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
