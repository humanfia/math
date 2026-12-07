import Mathlib

/-! # Local estimates for monopoles in a Reeb flow box -/

namespace Submission.Lib.MonopoleVortices

open Filter Set MeasureTheory
open scoped ContDiff Topology

abbrev BoxSpace := ℝ × ℂ

noncomputable def box : Set BoxSpace := Set.Ioo (-1) 1 ×ˢ Metric.ball 0 1

noncomputable def disk : Set ℂ := Metric.ball 0 (1 / 2)

noncomputable def innerDisk : Set ℂ := Metric.ball 0 (1 / 4)

def LargeScale (r : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ r n) ∧ Tendsto r atTop atTop

/-- The coordinate time s represents actual flow time τs from the transversal.
The local representatives in different boxes have the common modulus m. -/
def Represents {M : Type*} [TopologicalSpace M] (φ : Flow ℝ M) (m : ℕ → M → ℝ)
    (x : M) (τ : ℝ) (f : ℕ → BoxSpace → ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph BoxSpace M, box ⊆ e.source ∧ e (0, 0) = x ∧
    (∀ p ∈ box, e p = φ (τ * p.1) (e (0, p.2))) ∧
    ∀ n p, p ∈ box → ‖f n p‖ = m n (e p)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Scalar covariant derivative for the unitary connection with potential iA. -/
noncomputable def cov (A : V → V →L[ℝ] ℝ) (u : V → ℂ) (p v : V) : ℂ :=
  fderiv ℝ u p v + Complex.I * (A p v : ℂ) * u p

/-- The real two-form dA in vector-space coordinates. -/
noncomputable def curv (A : V → V →L[ℝ] ℝ) (p v w : V) : ℝ :=
  fderiv ℝ A p v w - fderiv ℝ A p w v

def area (v w : ℂ) : ℝ := v.re * w.im - v.im * w.re

/-- Local first-order consequences of the contact Seiberg–Witten equations.
The second spinor component is b. X,Y lift an oriented frame of the disk.
The fixed spin connection and the small perturbations give bounded residuals. -/
def MonopoleBounds (r : ℕ → ℝ) (τ : ℝ) (f : ℕ → BoxSpace → ℂ) : Prop :=
  ∃ (K : ℝ) (X Y : BoxSpace → BoxSpace) (b : ℕ → BoxSpace → ℂ)
    (A : ℕ → BoxSpace → BoxSpace →L[ℝ] ℝ),
    0 < K ∧ ContDiffOn ℝ ∞ X box ∧ ContDiffOn ℝ ∞ Y box ∧
    (∀ p ∈ box, 0 < area (X p).2 (Y p).2) ∧
    (∀ n, ContDiffOn ℝ ∞ (f n) box ∧ ContDiffOn ℝ ∞ (b n) box ∧
      ContDiffOn ℝ ∞ (A n) box ∧
      r n * (∫ p in box, max 0 (1 - ‖f n p‖ ^ 2)) ≤ K) ∧
    ∀ n p, p ∈ box →
      let W : BoxSpace := (τ⁻¹, 0)
      let Df := cov (A n) (f n) p
      let Db := cov (A n) (b n) p
      let F := curv (A n) p
      A n p W = 0 ∧ ‖f n p‖ ≤ 1 + K / r n ∧ ‖b n p‖ ≤ K / Real.sqrt (r n) ∧
      (∀ v, ‖Df v‖ ≤ K * Real.sqrt (r n) * ‖v‖) ∧ (∀ v, ‖Db v‖ ≤ K * ‖v‖) ∧
      ‖Complex.I * Df W - Db (X p) + Complex.I * Db (Y p)‖ ≤ K ∧
      ‖Df (X p) + Complex.I * Df (Y p) - Complex.I * Db W‖ ≤ K ∧
      |F (X p) (Y p) - r n * (‖f n p‖ ^ 2 - ‖b n p‖ ^ 2 - 1)| ≤ K ∧
      |F (Y p) W| ≤ K * Real.sqrt (r n) ∧ |F W (X p)| ≤ K * Real.sqrt (r n)

/-- Uniform variation along flow lines in a temporal gauge. -/
def TimeControl (f : ℕ → BoxSpace → ℂ) : Prop :=
  (∀ n, ContinuousOn (f n) box) ∧ ∃ K > (0 : ℝ), ∀ n (s : ℝ) (z : ℂ),
    |s| < 1 / 2 → z ∈ disk → ‖f n (s, z) - f n (0, z)‖ ≤ K * |s|

/-- The approximate abelian vortex equations on the transverse plane.
The sublevel area bounds record the energy available on this disk. -/
def SliceBounds (r : ℕ → ℝ) (u : ℕ → ℂ → ℂ) : Prop :=
  ∃ (K : ℝ) (e₁ e₂ : ℂ → ℂ) (A : ℕ → ℂ → ℂ →L[ℝ] ℝ),
    0 < K ∧ ContinuousOn e₁ disk ∧ ContinuousOn e₂ disk ∧
    (∀ z ∈ disk, 0 < area (e₁ z) (e₂ z)) ∧
    (∀ n, ContDiffOn ℝ ∞ (u n) disk ∧ ContDiffOn ℝ ∞ (A n) disk) ∧
    (∀ c : ℝ, c < 1 → ∃ B : ℝ, ∀ n, r n * volume.real {z ∈ disk | ‖u n z‖ ≤ c} ≤ B) ∧
    ∀ n z, z ∈ disk →
      let D := cov (A n) (u n) z
      ‖u n z‖ ≤ 1 + K / r n ∧ (∀ v, ‖D v‖ ≤ K * Real.sqrt (r n) * ‖v‖) ∧
      ‖D (e₁ z) + Complex.I * D (e₂ z)‖ ≤ K ∧
      |curv (A n) z (e₁ z) (e₂ z) - r n * (‖u n z‖ ^ 2 - 1)| ≤ K * Real.sqrt (r n)

/-- A bound on separated low-norm points, and stability of a nearby zero under
any continuous perturbation of size at most 1/4. -/
def DiskControl (u : ℕ → ℂ → ℂ) : Prop :=
  (∃ N : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Finset ℂ,
    (∀ z ∈ S, z ∈ innerDisk ∧ ‖u n z‖ ≤ 1 / 2) →
    (∀ z ∈ S, ∀ w ∈ S, z ≠ w → ε ≤ dist z w) → S.card ≤ N) ∧
  (∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ z ∈ innerDisk,
    ‖u n z‖ ≤ 1 - δ → ∀ g : ℂ → ℂ, ContinuousOn g disk →
    (∀ w ∈ disk, ‖g w - u n w‖ ≤ 1 / 4) → ∃ w ∈ disk, dist w z < ε ∧ g w = 0)

end Submission.Lib.MonopoleVortices
