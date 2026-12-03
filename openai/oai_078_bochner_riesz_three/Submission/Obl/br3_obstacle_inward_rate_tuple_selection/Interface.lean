import Mathlib

/-!
# Interface between the local estimates and the compact selection of o128

`LocalRegions` is what the analytic part (obstacle/contact strips, the earlier-time
wedge, Lebesgue points of `S'`, the frozen tangent half-ball traces) provides at almost
every contact time; the compact tuple selection turns its approximate regions into exact
admissible tuples.
-/

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open MeasureTheory

/-- The frozen strong half-ball mean trace of `g` at `(i,u)`, normal coordinate
`q.1 + p*q.2`, side `k` (side `0` is `q.1 + p*q.2 < 0`). -/
def HalfTrace (g : (ℝ × ℝ) → ℝ) (i u p t : ℝ) (k : Fin 2) : Prop :=
  Filter.Tendsto (fun h : ℝ => ∫ q in {q : ℝ × ℝ | ‖q‖ < 1 ∧
      (if k = 0 then q.1 + p*q.2 < 0 else 0 < q.1 + p*q.2)}, |g ((i,u) + h • q) - t|)
    (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (0:ℝ))

/-- The frozen robust generic rate laws at time rate `s` for the tuple `r`. -/
def RateLaw (c : Fin 4 → ℝ) (m L s : ℝ) (r : Fin 4 → ℝ) : Prop :=
  (∀ j, 0 ≤ r j ∧ r j ≤ 1) ∧
    ((0 < r 0 → r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L/2*((∑ j, r j)-2)) ∧
      (0 < r 0 → 1+s ≤ ((∑ j, c j*r j)-m)+L*(1-r 3)) ∧
      (r 3 < 1 → 1+s ≤ ((∑ j, c j*r j)-m)-L*((∑ j, r j)-2)+L*r 0) ∧
      (0 < r 0 → r 3 < 1 → ∀ v : ℝ, 0 ≤ v → v ≤ L/2 →
        1+s ≤ ((∑ j, c j*r j)-m)-v*((∑ j, r j)-2)+(L-v)*(1-r 3)))

/-- The open part of the strip where the generic rate laws are supplied. -/
def lawDomain (L : ℝ) : Set (ℝ × ℝ) :=
  {q | q.2 ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < q.1 ∧ q.1 + L * q.2 < L}

/-- For every `ε > 0` a region of positive finite area inside `Dom` on which `f` has mean
at most `ε` and `e` has mean at most `ε`. -/
def ApproxRegions (Dom : Set (ℝ × ℝ)) (f e : (ℝ × ℝ) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : Set (ℝ × ℝ), MeasurableSet R ∧ 0 < volume R ∧ volume R < ⊤ ∧
    R ⊆ Dom ∧ IntegrableOn f R ∧ IntegrableOn e R ∧
    (∫ q in R, f q) ≤ ε * volume.real R ∧ (∫ q in R, e q) ≤ ε * volume.real R

/-- The error of a tuple field against a proposed trace tuple `A`, on the clocks that are not
characteristic (`c j ≠ p`), plus the time-rate error against `S'(u)`. -/
noncomputable def traceError (c : Fin 4 → ℝ) (p : ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ)
    (A : Fin 4 → ℝ) (S : ℝ → ℝ) (u : ℝ) (q : ℝ × ℝ) : ℝ :=
  (∑ j, if c j ≠ p then |a j q - A j| else 0) + |deriv S q.2 - deriv S u|

/-- What the local analysis provides at almost every contact time: nonnegative deficit traces,
`γ ≤ A⁻₀` and minus regions of nonpositive surplus when `p > 0`, plus regions of nonnegative
surplus when `p < L`, and positive-X plus regions when `p = 0`; all with vanishing trace
and time-rate error. -/
def LocalRegions (γ L : ℝ) (c : Fin 4 → ℝ) (a : Fin 4 → (ℝ × ℝ) → ℝ) (D : (ℝ × ℝ) → ℝ)
    (b S : ℝ → ℝ) : Prop :=
  ∀ᵐ u ∂volume.restrict (Set.Ioo (0:ℝ) 1), ∀ (A : Fin 2 → Fin 4 → ℝ) (d : Fin 2 → ℝ),
    (∀ k : Fin 2, HalfTrace D (b u) u (-deriv b u) (d k) k ∧
      ∀ j : Fin 4, c j ≠ -deriv b u → HalfTrace (a j) (b u) u (-deriv b u) (A k j) k) →
    0 ≤ -deriv b u → -deriv b u ≤ L →
    (∀ k, 0 ≤ d k) ∧
    (0 < -deriv b u → γ ≤ A 0 0 ∧
      ApproxRegions (lawDomain L) (fun q => (∑ j, a j q) - 2)
        (traceError c (-deriv b u) a (A 0) S u)) ∧
    (-deriv b u < L →
      ApproxRegions (lawDomain L) (fun q => 2 - ∑ j, a j q)
        (traceError c (-deriv b u) a (A 1) S u)) ∧
    (-deriv b u = 0 →
      ApproxRegions (lawDomain L) (fun q => γ - a 0 q)
        (traceError c (-deriv b u) a (A 1) S u))

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
