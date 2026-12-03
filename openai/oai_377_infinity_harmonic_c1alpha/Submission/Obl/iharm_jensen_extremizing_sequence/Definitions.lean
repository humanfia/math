import Mathlib
import ChallengeDeps

open Filter
open scoped Topology

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def mean {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E) : E :=
  ∑ i, θ i • y i

noncomputable def variance {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E) : ℝ :=
  ∑ i, θ i * ‖y i - mean θ y‖ ^ 2

noncomputable def radius {n : ℕ} (θ : Fin n → ℝ) (y : Fin n → E) : ℝ :=
  Real.sqrt (variance θ y)

noncomputable def defect (v : E × ℝ → ℝ) (t : ℝ) {n : ℕ}
    (θ : Fin n → ℝ) (y : Fin n → E) : ℝ :=
  ∑ i, θ i * v (y i, t) - v (mean θ y, t)

def JensenBound (κ : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) → (∑ i, θ i) = 1 →
    defect v t θ y ≤ κ * radius θ y

def Centered (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 →
    |v (h, 1 + ℓ)| ≤ C0

noncomputable def fittedFrame (v : E × ℝ → ℝ) (x : E) (t R : ℝ) (p : E)
    (a : ℝ) (z : E × ℝ) : ℝ :=
  (v (x + R • (z.1 + (z.2 - 1) • p), t + R * (z.2 - 1)) - v (x, t)) / R -
    inner ℝ p z.1 - (a + ‖p‖ ^ 2 / 2) * (z.2 - 1)

def Fits (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∀ (x : E) (t R : ℝ), 0 < R → ∃ (p : E) (a : ℝ),
    ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ R → ‖h - ℓ • p‖ ≤ R →
      |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h -
        (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * R

variable [FiniteDimensional ℝ E]

noncomputable def direction (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)

def Solution (v : E × ℝ → ℝ) : Prop :=
  ∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z →
    ((∀ᶠ w in 𝓝 z, v w ≤ φ w) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (direction (fderiv ℝ φ z))
        (direction (fderiv ℝ φ z))) ∧
    ((∀ᶠ w in 𝓝 z, φ w ≤ v w) →
      fderiv ℝ (fderiv ℝ φ) z (direction (fderiv ℝ φ z))
        (direction (fderiv ℝ φ z)) ≤ 0)

def Fitted (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  Continuous v ∧ Solution v ∧ Fits C0 v

end Submission.Obl.iharm_jensen_extremizing_sequence
