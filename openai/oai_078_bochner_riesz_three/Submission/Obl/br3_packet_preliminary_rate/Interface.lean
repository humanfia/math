-- Adapted from this LOT tree, obligation o084 (br3_gevrey_unit_population_moment),
-- session x0326, branch x0326, commit 9fd7d1a, file Submission/Obl/br3_gevrey_unit_population_moment/Packet/Interface.lean
-- (itself adapted from o060 session x0229, commit 6748492, as noted below).
-- Only the namespace and the module paths were changed.
import Mathlib

-- Adapted from this tree's obligation o060 (br3_finite_synthesis_moment_of_positive_transport),
-- branch x0229, commit 6748492, file Submission/Obl/br3_finite_synthesis_moment_of_positive_transport/Interface.lean
-- (session x0229). Only the namespace and the module paths were changed.

/-!
# The endpoint growth interface for o060

The frozen theorem of o060 is reduced (in `Final.lean`) to `EndpointGrowth γ` for
every `0 < γ < 1`.  `EndpointGrowth γ` is the packet growth theorem (paper,
Theorem 9.1) at the endpoint `t = H_P = L = 1`, for finite root syntheses, with
the root score taken over the synthesis *coefficients*:

* a root law is a finite table `q` of atoms against root apertures (an oriented
  velocity rectangle and an oriented position rectangle of widths
  `lam^(-b), lam^(-a)`, `0 ≤ b ≤ a ≤ 1/2`), supported on compatible pairs with
  nonzero coefficients;
* its score is `H(T) + ½ H(T|D) + (3/2) E log |c_T|^2 + (ℓ/2) E w_γ(D)` in natural
  units (`ℓ = log lam`), see `rootScoreNat`;
* `RootBounded lam γ K` says that `K ℓ` bounds every such score and also the norm
  option `(3/2) log Σ |c_T|^2`.

`EndpointGrowth γ` then asks for a constant, fixed before `lam`, the phase, the
synthesis and the endpoint family, with
`Σ_i |endpoint pairing_i|^3 ≤ C lam^K lam^(γ/2+ν)`.
Using coefficient root scores (instead of canonical analysis masses) makes the
final conversion purely algebraic and makes the local root comparison of the
growth argument a count, not a Bessel estimate.
-/

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators

/-- The plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Membership in the oriented rectangle with center `z`, axes given by the isometry `U`
and half-widths `w₀, w₁`. -/
def InRect (U : E2 →ₗᵢ[ℝ] E2) (z : E2) (w₀ w₁ : ℝ) (v : E2) : Prop :=
  |(U (v - z)) 0| ≤ w₀ ∧ |(U (v - z)) 1| ≤ w₁

/-- The aperture weight `w_γ(b, a) = (1 + γ) b + (1 - γ) a`. -/
def apWeight (γ b a : ℝ) : ℝ := (1 + γ) * b + (1 - γ) * a

/-- The coefficient root score of a finite table `q` of atoms against root aperture
labels, in natural units (the paper's score times `ℓ`):
`H(T) + ½ H(T|D) + (3/2) E log |c_T|^2 + (ℓ/2) E w_γ(D)`. -/
noncomputable def rootScoreNat {n k : ℕ} (q : Fin n → Fin k → ℝ) (co : Fin n → ℂ)
    (γ ℓ : ℝ) (b a : Fin k → ℝ) : ℝ :=
  (∑ i, Real.negMulLog (∑ j, q i j)) +
    (1 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log ((∑ l, q l j) / q i j)) +
    (3 / 2 : ℝ) * (∑ i, ∑ j, q i j * Real.log (‖co i‖ ^ 2)) +
    (ℓ / 2) * (∑ i, ∑ j, q i j * apWeight γ (b j) (a j))

/-- `K` (in units of `log lam`) bounds every coefficient root score of the synthesis
with centers `V, X` and coefficients `co`, and the norm option. -/
def RootBounded {n : ℕ} (lam γ K : ℝ) (V X : Fin n → E2) (co : Fin n → ℂ) : Prop :=
  (∀ (k : ℕ) (q : Fin n → Fin k → ℝ) (U : Fin k → (E2 →ₗᵢ[ℝ] E2)) (z w : Fin k → E2)
      (b a : Fin k → ℝ),
      (∀ i j, 0 ≤ q i j) → (∑ i, ∑ j, q i j) = 1 →
      (∀ j, 0 ≤ b j ∧ b j ≤ a j ∧ a j ≤ 1 / 2) →
      (∀ i j, 0 < q i j → co i ≠ 0 ∧
        InRect (U j) (z j) (lam ^ (-b j)) (lam ^ (-a j)) (V i) ∧
        InRect (U j) (w j) (lam ^ (-b j)) (lam ^ (-a j)) (X i)) →
      rootScoreNat q co γ (Real.log lam) b a ≤ K * Real.log lam) ∧
  (3 / 2 : ℝ) * Real.log (∑ i, ‖co i‖ ^ 2) ≤ K * Real.log lam

/-- The phase hypotheses of the frozen statement, for a fixed sign `σ`. -/
def PhaseHyp (a₀ a₁ A σ : ℝ) (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (fun c => Function.uncurry (Φ c))) ∧
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry ζ) ∧
  (∀ v p u w, inner ℝ (fderiv ℝ (ζ v) p u) w = inner ℝ u (fderiv ℝ (ζ v) p w)) ∧
  (∀ v p u, a₀ * ‖u‖ ^ 2 ≤ σ * inner ℝ (fderiv ℝ (ζ v) p u) u ∧
    σ * inner ℝ (fderiv ℝ (ζ v) p u) u ≤ a₁ * ‖u‖ ^ 2) ∧
  (∀ (k : ℕ) (q : E2 × E2),
    ‖iteratedFDeriv ℝ k (Function.uncurry (fun v => fderiv ℝ (ζ v))) q‖ ≤
      A ^ (k + 1) * (Nat.factorial k : ℝ) ^ 3) ∧
  (∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x v, HasGradientAt (Φ c x) (ζ v (x - c • v)) v)

/-- The synthesis of root atoms at time `1/2` and scale `ρ`. -/
noncomputable def synth {n : ℕ} (lam ρ : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (V X : Fin n → E2)
    (η : Fin n → E2 → ℂ) (co : Fin n → ℂ) (v : E2) : ℂ :=
  ∑ i, co i * ((ρ⁻¹ : ℝ) : ℂ) * η i (ρ⁻¹ • (v - V i)) *
    Complex.exp (-(Complex.I * ((lam * Φ (1 / 2) (X i) v : ℝ) : ℂ)))

/-- The hypotheses on the atoms of a root synthesis: a separation coloring with `J`
colors at scale `ρ`, bounded centers, and windows with support radius `R` and
derivative bounds `M`. -/
def AtomHyp {n : ℕ} (J : ℕ) (R ρ : ℝ) (M : ℕ → ℝ) (V X : Fin n → E2)
    (η : Fin n → E2 → ℂ) (col : Fin n → Fin J) : Prop :=
  (∀ i j, i ≠ j → col i = col j → ρ ≤ ‖V i - V j‖ ∨ ρ ≤ ‖X i - X j‖) ∧
  (∀ i, ‖V i‖ ≤ R ∧ ‖X i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (η i) ∧
    (∀ v, η i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (η i) v‖ ≤ M k)

/-- The hypotheses on a separated endpoint family. -/
def SiteHyp {m : ℕ} (lam R : ℝ) (M : ℕ → ℝ) (c : Fin m → ℝ) (Y : Fin m → E2)
    (ψ : Fin m → E2 → ℂ) : Prop :=
  (∀ i j, i ≠ j → lam⁻¹ ≤ |c i - c j| ∨ lam⁻¹ ≤ ‖Y i - Y j‖) ∧
  (∀ i, c i ∈ Set.Icc 0 1 ∧ ‖Y i‖ ≤ R ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ i) ∧
    (∀ v, ψ i v ≠ 0 → ‖v‖ ≤ R) ∧ ∀ k v, ‖iteratedFDeriv ℝ k (ψ i) v‖ ≤ M k)

/-- The endpoint pairing of a site with an input `f`. -/
noncomputable def endpointPairing (lam : ℝ) (Φ : ℝ → E2 → E2 → ℝ) (c : ℝ) (Y : E2)
    (ψ : E2 → ℂ) (f : E2 → ℂ) : ℂ :=
  ∫ v, Complex.exp (Complex.I * ((lam * Φ c Y v : ℝ) : ℂ)) * ψ v * f v

/-- **Endpoint packet growth** for finite root syntheses with coefficient root scores
(paper, Theorem 9.1 at the endpoint `t = H_P = L = 1`, with loss `γ/2 + ν`).
The constant is fixed before `lam`, the phase, the synthesis and the endpoint family. -/
def EndpointGrowth (γ : ℝ) : Prop :=
  ∀ R a₀ a₁ A : ℝ, 1 ≤ R → 0 < a₀ → 1 ≤ A → ∀ (J : ℕ), 0 < J → ∀ M : ℕ → ℝ,
  ∀ ν : ℝ, 0 < ν → ∃ C : ℝ, 0 < C ∧
  ∀ lam : ℝ, 2 ≤ lam → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
  ∀ (ζ : E2 → E2 → E2) (Φ : ℝ → E2 → E2 → ℝ), PhaseHyp a₀ a₁ A σ ζ Φ →
  ∀ ρ : ℝ, ρ = lam ^ (-(1 : ℝ) / 2) →
  ∀ (n : ℕ) (V X : Fin n → E2) (η : Fin n → E2 → ℂ) (co : Fin n → ℂ)
    (col : Fin n → Fin J), AtomHyp J R ρ M V X η col →
  ∀ K : ℝ, RootBounded lam γ K V X co →
  ∀ (m : ℕ) (c : Fin m → ℝ) (Y : Fin m → E2) (ψ : Fin m → E2 → ℂ), SiteHyp lam R M c Y ψ →
  (∑ i, ‖endpointPairing lam Φ (c i) (Y i) (ψ i) (synth lam ρ Φ V X η co)‖ ^ 3) ≤
    C * lam ^ K * lam ^ (γ / 2 + ν)

end Submission.Obl.br3_packet_preliminary_rate
