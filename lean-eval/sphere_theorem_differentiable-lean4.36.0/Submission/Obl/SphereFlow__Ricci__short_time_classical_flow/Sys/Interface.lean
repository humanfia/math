import Mathlib
import Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys.Basic

/-!
# The analytic core for quasilinear parabolic systems: statement

`SysACT` is short-time existence, smooth up to the initial time, for a system
`∂ₜ u_α = (P u)_α` of `N` real functions on a compact space with a finite smooth atlas of charts
into `Rn d`, where `P` is a quasilinear second-order operator with *diagonal* principal part:
in chart `i`, at `z = ch i x`,

  `(P u)_α (x) = ∑_{c,e} a_i(z, u(x)) c e · ∂_c ∂_e û_α(z) + b_i(z, u(x), ∂û(z)) α`,

with `a_i` smooth, symmetric and positive definite for every value of `u`, and `b_i` smooth.
The chart expressions are assumed compatible on overlaps (for smooth `u`), and the global
operator is glued with the partition of unity (`∑ σ i ^ 2 = 1`), so it agrees with every chart
expression.

This generalizes the analytic core `ACT` of o071 (dimension `2`, one equation,
nonlinearity `k + e^{-2w} (L w - K)`).
-/

open Set Filter Topology
open scoped ContDiff

universe u

namespace Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys

variable {d : ℕ} {M : Type*} [TopologicalSpace M]

/-- A quasilinear second-order operator on `N`-tuples of functions with diagonal principal part,
given in every chart `i` by a smooth positive definite principal coefficient `a i z U` (depending
on the point and the value `U` of the unknown) and a smooth lower-order term `b i z U P`
(depending on the point, the value and the first chart derivatives `P β c = ∂_c û_β`). -/
structure QOp (A : Atlas d M) (N : ℕ) where
  a : A.ι → Rn d → (Fin N → ℝ) → Fin d → Fin d → ℝ
  b : A.ι → Rn d → (Fin N → ℝ) → (Fin N → Fin d → ℝ) → Fin N → ℝ
  a_smooth : ∀ i c e, ContDiffOn ℝ ∞ (fun p : Rn d × (Fin N → ℝ) => a i p.1 p.2 c e)
    ((A.ch i).target ×ˢ univ)
  b_smooth : ∀ i α, ContDiffOn ℝ ∞
    (fun p : Rn d × (Fin N → ℝ) × (Fin N → Fin d → ℝ) => b i p.1 p.2.1 p.2.2 α)
    ((A.ch i).target ×ˢ univ)
  a_symm : ∀ i z U c e, a i z U c e = a i z U e c
  a_pos : ∀ i, ∀ z ∈ (A.ch i).target, ∀ (U : Fin N → ℝ) (ξ : Fin d → ℝ), ξ ≠ 0 →
    0 < ∑ c, ∑ e, a i z U c e * ξ c * ξ e

namespace QOp

variable {A : Atlas d M} {N : ℕ}

/-- The operator read in chart `i` at the point `x` (meaningful for `x` in the chart source). -/
noncomputable def loc (P : QOp A N) (i : A.ι) (u : Fin N → M → ℝ) (α : Fin N) (x : M) : ℝ :=
  ∑ c, ∑ e, P.a i (A.ch i x) (fun β => u β x) c e *
      fderiv ℝ (fun y => fderiv ℝ (A.hat i (u α)) y (eb e)) (A.ch i x) (eb c) +
    P.b i (A.ch i x) (fun β => u β x)
      (fun β c => fderiv ℝ (A.hat i (u β)) (A.ch i x) (eb c)) α

/-- The chartwise expressions agree on overlaps, for smooth tuples. -/
def Compatible (P : QOp A N) : Prop :=
  ∀ u : Fin N → M → ℝ, (∀ β, A.Smooth (u β)) → ∀ i i', ∀ x ∈ (A.ch i).source ∩ (A.ch i').source,
    ∀ α, P.loc i u α x = P.loc i' u α x

/-- The global operator, glued with the partition of unity. -/
noncomputable def op (P : QOp A N) (u : Fin N → M → ℝ) (α : Fin N) (x : M) : ℝ :=
  ∑ i, A.σ i x ^ 2 * P.loc i u α x

end QOp

/-- The analytic core for systems: short-time existence of a solution of `∂ₜ u = P u`, smooth up
to the initial time, on a compact space with a finite smooth atlas of charts into `Rn d`. -/
def SysACT : Prop :=
  ∀ (d N : ℕ), 0 < d → ∀ {M : Type u} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    (A : Atlas d M) (P : QOp A N), P.Compatible →
    ∀ φ : Fin N → M → ℝ, (∀ α, A.Smooth (φ α)) →
    ∃ T > (0 : ℝ), ∃ w : ℝ → Fin N → M → ℝ, (∀ α x, w 0 α x = φ α x) ∧
      (∀ i α, ContDiffOn ℝ ∞ (fun p : ℝ × Rn d => w p.1 α ((A.ch i).symm p.2))
        (Set.Ico 0 T ×ˢ (A.ch i).target)) ∧
      (∀ t ∈ Set.Ico 0 T, ∀ α x,
        HasDerivWithinAt (fun s => w s α x) (P.op (w t) α x) (Set.Ico 0 T) t)

end Submission.Obl.SphereFlow__Ricci__short_time_classical_flow.Sys
