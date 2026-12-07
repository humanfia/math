import Submission.Lib.FloerCubicalCover
import Submission.Lib.FramedFloerTransport

/-! # Cubical comparison and perturbed continuation increments -/

noncomputable section

namespace Submission.Lib.FloerContinuationData

open LeanEval.Geometry.WeinsteinConjecture3DProblem
open Submission.Lib.ContactMonopole Submission.Lib.FramedMonopole
open Submission.Lib.FloerCubicalCover
open MeasureTheory Set
open scoped Manifold ContDiff Interval

/-- A fixed smooth coupling profile for one ordered pair. -/
def UnitRamp (p q : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ t ≤ 0, ρ t = p) ∧ (∀ t ≥ 1, ρ t = q) ∧
    ∀ t, ρ t ∈ uIcc p q ∧ |deriv ρ t| ≤ 2 * |p - q|

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [MeasurableSpace M]
  {a : OneForm I (M := M)} {c : BoxCover I M}

/-- Increments on the varying interval of an entire temporal-gauge pair.
The two evolution defects have uniform norm at most δ. The bound K controls
the physical spinor squared and the kinetic integral on every finite slab. -/
def approximateGains (g : Background a c) (h : OneForm I (M := M))
    (ρ : ℝ → ℝ) (K δ : ℝ) : Set ℝ :=
  {v | ∃ (B : ℝ × M → Fin 3 → ℝ) (Φ : ℝ × M → Spinor),
    let β := fun (t : ℝ) (x : M) (j : Fin 3) => deriv (fun s => B (s, x) j) t
    let ψ := fun (t : ℝ) (x : M) => deriv (fun s => Φ (s, x)) t
    let curlB := fun (t : ℝ) => g.frame.curl (fun x => B (t, x))
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin 3 → ℝ) ∞ B ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Spinor) ∞ Φ ∧
    (∀ z, realPair (Φ z) (Φ z) ≤ K) ∧
    (∀ T : ℝ, 0 ≤ T →
      (∫ t in -T..T, ∫ x, (∑ j, (β t x j)^2) + realPair (ψ t x) (ψ t x) ∂g.vol) ≤ K) ∧
    (∀ t x j, |β t x j + curlB t x j - moment j (Φ (t, x)) / 2 +
      ρ t * g.frame.components a x j - g.frame.curl (g.frame.components h) x j| ≤ δ) ∧
    (∀ t x, ‖ψ t x + g.frame.dirac (fun y => B (t, y)) (fun y => Φ (t, y)) x‖ ≤ δ) ∧
    v = ∫ t in (0 : ℝ)..1, ∫ x, -(∑ j, (β t x j)^2) +
      deriv ρ t / 2 * ∑ j, g.frame.components a x j * curlB t x j ∂g.vol}

/-- A degree slice of the comparison from the lifted cubical bar complex.
The comparison reflects boundaries on cycles. The endpoint matrices act on
all representatives of each image class. The sets of permitted entry costs
can be chosen separately for each ordered pair. -/
def CubicalComparison {Q : Type*} (k : ℤ) (S : Q → Set ℝ)
    (G : Q → Q → Set ℝ) (η : ℝ) : Prop :=
  ∃ (n : ℕ) (D : Chain (ℤ →₀ ZMod 2) n →ₗ[ℤ] Chain (ℤ →₀ ZMod 2) n)
    (ι : Q → Type) (B : (q : Q) → Submodule (ZMod 2) (ι q →₀ ZMod 2))
    (act : (q : Q) → ι q → ℝ)
    (L : (p q : Q) → (ι p →₀ ZMod 2) →ₗ[ZMod 2] (ι q →₀ ZMod 2)),
    HasCellularBoundary D ∧ (∀ w, D (D w) = 0) ∧
    (∀ p q, B p ≤ (B q).comap (L p q)) ∧
    (∀ (p q : Q) i j, j ∈ (L p q (Finsupp.single i 1)).support →
      ∃ v ∈ G p q, act q j ≤ act p i + v + η) ∧
    ∀ z, Homogeneous 0 k z → D z = 0 →
      ∃ t : (q : Q) → ι q →₀ ZMod 2,
        (∀ q, t q ∈ B q → ∃ w, D w = z) ∧
        (∀ p q, L p q (t p) - t q ∈ B q) ∧
        ∀ q v, v - t q ∈ B q → ∀ j ∈ v.support, act q j ∈ Metric.thickening η (S q)

end Submission.Lib.FloerContinuationData
