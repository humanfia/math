import Mathlib
import ChallengeDeps

/-!
Formula abbreviations used only by the glue. Every child statement expands
these formulas, using bound predicates and envelope functions with explicit
specifications, so its frozen type needs only Mathlib and ChallengeDeps.
-/

namespace Submission.Obl.iharm_liouville

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

noncomputable def direction (L : (E × ℝ) →L[ℝ] ℝ) : E × ℝ :=
  ((InnerProductSpace.toDual ℝ E).symm
    (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), 1)

def Fit (C0 : ℝ) (v : E × ℝ → ℝ) (x : E) (t r : ℝ) (p : E) (a : ℝ) : Prop :=
  ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r →
    |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h -
      (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r

def Admissible (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  Continuous v ∧
    (∀ (z : E × ℝ) (φ : E × ℝ → ℝ),
      ContDiffAt ℝ 2 φ z → φ z = v z →
        ((∀ᶠ w in nhds z, v w ≤ φ w) →
          0 ≤ fderiv ℝ (fderiv ℝ φ) z (direction (fderiv ℝ φ z))
            (direction (fderiv ℝ φ z))) ∧
        ((∀ᶠ w in nhds z, φ w ≤ v w) →
          fderiv ℝ (fderiv ℝ φ) z (direction (fderiv ℝ φ z))
            (direction (fderiv ℝ φ z)) ≤ 0)) ∧
    ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), Fit C0 v x t r p a

def Centered (C0 : ℝ) (v : E × ℝ → ℝ) : Prop :=
  v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 →
    |v (h, 1 + ℓ)| ≤ C0

def Growth (A : (E × ℝ → ℝ) → Prop) (C0 : ℝ) : Prop :=
  ∃ G : ℝ, 0 < G ∧ ∀ v, A v → Centered C0 v →
    ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K →
      |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2

def Compact (A : (E × ℝ → ℝ) → Prop) (C0 : ℝ) : Prop :=
  ∀ v : ℕ → E × ℝ → ℝ, (∀ n, A (v n) ∧ Centered C0 (v n)) →
    ∃ f, A f ∧ Centered C0 f ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoLocallyUniformly (fun n => v (s n)) f Filter.atTop

noncomputable def forward (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))

noncomputable def backward (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))

noncomputable def barycentric (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ) : ℝ :=
  sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
    (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧
    Finset.univ.sum (fun i => θ i • y i) = z.1 ∧
    s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) -
      Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}

def IsAffine (v : E × ℝ → ℝ) : Prop :=
  ∃ (p : E) (q c : ℝ), ∀ (x : E) (t : ℝ),
    v (x, t) = inner ℝ p x + q * t + c

def Contact
    (A : (E × ℝ → ℝ) → Prop) (C0 : ℝ)
    (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (κ : ℝ) (v W : E × ℝ → ℝ) : Prop :=
  0 < κ ∧ A v ∧ Centered C0 v ∧
    (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) ∧
    ContinuousOn W {z : E × ℝ | 0 < z.2} ∧
    (∀ z : E × ℝ, 0 < z.2 →
      v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) ∧
    (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ,
      ContDiffAt ℝ 2 φ z → φ z = W z →
      (∀ᶠ w in nhds z, W w ≤ φ w) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) z (direction (fderiv ℝ φ z))
        (direction (fderiv ℝ φ z))) ∧
    W (0, 1) = v (0, 1) ∧
    ∃ H : ℝ,
      Filter.Tendsto (fun r => (P r v (0, 1) - v (0, 1)) / r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧
      Filter.Tendsto (fun r => (v (0, 1) - M r v (0, 1)) / r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧
      Filter.Tendsto (fun r => (P r W (0, 1) - W (0, 1)) / r)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H)

def Marks (C0 : ℝ)
    (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (κ : ℝ) (v : E × ℝ → ℝ) : Prop :=
  ∃ (b : E) (K : ℝ) (r : ℕ → ℝ) (x p : ℕ → E) (a : ℕ → ℝ),
    0 ≤ K ∧ (∀ n, 0 < r n) ∧ Filter.Tendsto r Filter.atTop (nhds 0) ∧
    (∃ H : ℝ,
      Filter.Tendsto (fun ℓ => (P ℓ v (b, 0) - v (b, 0)) / ℓ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧
      Filter.Tendsto (fun ℓ => (v (b, 0) - M ℓ v (b, 0)) / ℓ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) ∧
    ∀ n, Fit C0 v (x n) (r n) (r n) (p n) (a n) ∧
      C (r n) v (x n, r n) - v (x n, r n) = κ ^ 2 * r n / 2 ∧
      ‖b - x n + r n • p n‖ ≤ K * r n

def ConstantSlopes
    (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ)
    (f : E × ℝ → ℝ) (b : E) (B : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r →
    P r f (b, 0) - f (b, 0) = B * r ∧
    f (b, 0) - M r f (b, 0) = B * r

end Submission.Obl.iharm_liouville
