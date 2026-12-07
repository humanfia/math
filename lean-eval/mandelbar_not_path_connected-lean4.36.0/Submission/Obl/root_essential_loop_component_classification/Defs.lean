import Submission.Port.RealIrreducible
import Mathlib
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Shared definitions for `root_essential_loop_component_classification`

Notation used throughout (see `BLUEPRINT.md` next to this file):

* `f = Tantibar c`, `w ↦ conj w ^ 2 + c` (antiholomorphic); `g = f^[5]`; `F = f^[10]`.
* `Kset c` : the filled Julia set (bounded forward orbits); its complement is the
  escaping set `Ω`, the source of the Böttcher map `b`.
* `Eset c Ψ R` : the integer-saturated escaping set in the repelling coordinate.
* `tau ξ = conj ξ + 1/2` : the half-return in the repelling coordinate.
* `Bpt b ρ φ = b⁻¹ (exp (ρ + 2π i φ))` : the point of `Ω` with potential `ρ > 0`
  and external angle `φ` (in turns).
-/

open Complex Filter Topology Set
open scoped ComplexConjugate

namespace Submission.Obl.root_essential_loop_component_classification

open LeanEval.ComplexAnalysis

noncomputable section

/-- The filled Julia set of `f_c(w) = conj(w)^2 + c`. -/
def Kset (c : ℂ) : Set ℂ := {w | ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M}

/-- The integer-saturated escaping set in the repelling coordinate. -/
def Eset (c : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : Set ℂ :=
  {ξ | ∃ n : ℕ, (ξ - (n : ℂ)).re < -R ∧ Ψ (ξ - (n : ℂ)) ∉ Kset c}

/-- The half-return in the repelling coordinate. -/
def tau (ξ : ℂ) : ℂ := conj ξ + 1 / 2

/-- The hypothesis block `Data(c,z)` of the frozen statement. -/
def DataHyp (c z : ℂ) : Prop :=
  Complex.im (c ^ 3) ≠ 0 ∧ Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0) ∧
    (Tantibar c)^[5] z = z ∧ (∀ n : ℕ, 0 < n → n < 5 → (Tantibar c)^[n] z ≠ z) ∧
    deriv ((Tantibar c)^[10]) z = 1 ∧ deriv (deriv ((Tantibar c)^[10])) z ≠ 0 ∧
    Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z)

/-- The hypothesis block `Rep(c,z,Ψ,R)` of the frozen statement. -/
def RepHyp (c z : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) : Prop :=
  DifferentiableOn ℂ Ψ {ξ : ℂ | ξ.re < -R} ∧ InjOn Ψ {ξ : ℂ | ξ.re < -R} ∧
    (∀ ξ : ℂ, ξ.re < -R - 1 → (Tantibar c)^[5] (Ψ ξ) = Ψ (conj ξ + 1 / 2)) ∧
    Tendsto Ψ (cocompact ℂ ⊓ 𝓟 {ξ : ℂ | ξ.re < -R}) (𝓝 z)

/-- The hypothesis block on the global Böttcher map `b` of the frozen statement. -/
def BoettcherHyp (c : ℂ) (b : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  b.source = {w : ℂ | ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] w‖ ≤ M} ∧
    b.target = {w : ℂ | 1 < ‖w‖} ∧
    AnalyticOnNhd ℂ (fun w : ℂ => b w) b.source ∧
    AnalyticOnNhd ℂ (fun w : ℂ => b.symm w) b.target ∧
    (∀ w : ℂ, w ∈ b.source → b (Tantibar c w) = (conj (b w)) ^ 2) ∧
    Tendsto (fun w : ℂ => b w / w) (cocompact ℂ) (𝓝 (1 : ℂ))

/-- The hypothesis block `L(σ)` on a loop of the frozen statement. -/
def LoopHyp (c : ℂ) (Ψ : ℂ → ℂ) (R : ℝ) (σ : C(unitInterval, ℂ)) : Prop :=
  σ 1 = σ 0 + 1 ∧
    (∀ s : unitInterval, (σ s).re < -R - 2 ∧
      ¬ ∃ M : ℝ, ∀ n : ℕ, ‖(Tantibar c)^[n] (Ψ (σ s))‖ ≤ M) ∧
    (∀ (s t : unitInterval) (k : ℤ), σ s = σ t + (k : ℂ) →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
    (∀ (s t : unitInterval) (k : ℤ), σ s ≠ conj (σ t) + 1 / 2 + (k : ℂ))

/-- The point of the escaping set with potential `ρ` and external angle `φ` (in turns):
`b⁻¹ (exp (ρ + 2π i φ))`. Meaningful for `ρ > 0`. -/
noncomputable def Bpt (b : OpenPartialHomeomorph ℂ ℂ) (ρ φ : ℝ) : ℂ :=
  b.symm (Complex.exp ((ρ : ℂ) + 2 * (Real.pi : ℂ) * I * (φ : ℂ)))

/-- `HasAngle c Ψ b ℓ m`: the loop `ℓ` (in the repelling coordinate) carries the external
angle `m / 1023`: there is a curve `ζ` in the right half-plane with `ζ 1 = 1024 ζ 0` such
that the backward iterates of the loop are given in log-Böttcher coordinates centred at
`2π i m/1023` by `ζ / 1024 ^ k`. -/
def HasAngle (Ψ : ℂ → ℂ) (b : OpenPartialHomeomorph ℂ ℂ) (ℓ : C(unitInterval, ℂ)) (m : ℤ) :
    Prop :=
  ∃ ζ : C(unitInterval, ℂ), (∀ s, 0 < (ζ s).re) ∧ ζ 1 = 1024 * ζ 0 ∧
    ∀ (s : unitInterval) (k : ℕ),
      Ψ (ℓ s - (k : ℂ)) =
        b.symm (Complex.exp (2 * (Real.pi : ℂ) * I * ((m : ℂ) / 1023) + ζ s / 1024 ^ k))

/-- A ray lands at `p`. -/
def RayLands (b : OpenPartialHomeomorph ℂ ℂ) (φ : ℝ) (p : ℂ) : Prop :=
  Tendsto (fun ρ : ℝ => Bpt b ρ φ) (𝓝[>] 0) (𝓝 p)

end

end Submission.Obl.root_essential_loop_component_classification
