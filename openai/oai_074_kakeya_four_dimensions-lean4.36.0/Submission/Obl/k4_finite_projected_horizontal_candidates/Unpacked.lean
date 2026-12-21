import Mathlib
import Submission.Obl.k4_finite_projected_horizontal_candidates.Model

/-!
# The candidate principle of o200, unpacked

`CandidatePrinciple` (in `Model.lean`) is the candidate principle `E` of the frozen statement.
`Data` bundles its model data; `Hyp1`..`Hyp4` and `Concl` are its four hypotheses and its
conclusion, with the frozen lambdas `x`, `I`, `z`, `fit` replaced by `Data.x`, `dyI`, `Data.z`,
`Data.fit` (definitionally equal). `candidatePrinciple_iff` restates the principle with them.
-/

namespace Submission.Obl.k4_finite_projected_horizontal_candidates

open MeasureTheory

noncomputable section

/-- The model data of the candidate principle. -/
structure Data (α : Type) [MeasurableSpace α] where
  ν : ℕ → Measure α
  μ : ℕ → Measure (α × ℝ)
  ρ : ℕ → Measure (α × ℝ)
  π : ℕ → Measure ℝ
  b : ℕ → α → Fin 6 → ℝ
  P : ℕ → MvPolynomial (Fin 4) ℝ
  T : ℕ → ℝ → ℕ
  n : ℕ → ℝ → ℕ
  j : (k : ℕ) → (s : ℝ) → Fin (n k s) → Fin (2 ^ T k s)
  A : (k : ℕ) → (s : ℝ) → Fin (n k s) → Set α
  B : (k : ℕ) → (s : ℝ) → Fin (n k s) → Set α
  c : (k : ℕ) → (s : ℝ) → Fin (n k s) → Fin 5 → ℝ
  F : (k : ℕ) → (s : ℝ) → Fin (n k s) → MvPolynomial (Fin 4) ℝ

/-- The dyadic time block `I T j`. -/
def dyI : (T : ℕ) → Fin (2 ^ T) → Set ℝ :=
  fun T j => Set.Icc (((j : ℕ) : ℝ) / (2 : ℝ) ^ T) ((((j : ℕ) : ℝ) + 1) / (2 : ℝ) ^ T)

namespace Data

variable {α : Type} [MeasurableSpace α] (D : Data α)

/-- The trajectory `x k l t`. -/
def x : ℕ → α → ℝ → Fin 4 → ℝ :=
  fun k l t => ![t, D.b k l 0 + t * D.b k l 3, D.b k l 1 + t * D.b k l 4, D.b k l 2 + t * D.b k l 5]

/-- The base cell code `z k Nk r p`. -/
def z : ℕ → ℝ → ℝ → (α × ℝ) → Fin 3 → ℤ :=
  fun k Nk r p e => ⌊(![p.2, (D.x k p.1 p.2) 1, (D.x k p.1 p.2) 2] : Fin 3 → ℝ) e / (Nk ^ (-r))⌋

/-- The fit predicate `fit k H a Q l I`. -/
def fit : ℕ → ℝ → ℝ → MvPolynomial (Fin 4) ℝ → α → Set ℝ → Prop :=
  fun k H a Q l I => ∀ t ∈ I, |MvPolynomial.eval (D.x k l t) Q| ≤ H * a ∧
    |MvPolynomial.eval (D.x k l t) (MvPolynomial.pderiv (3 : Fin 4) Q)| ≤ H ∧
    |MvPolynomial.eval (D.x k l t) (MvPolynomial.pderiv (3 : Fin 4)
      (MvPolynomial.pderiv (3 : Fin 4) Q))| ≤ H / a

end Data

variable {α : Type} [MeasurableSpace α]

/-- First hypothesis of the model: measures, bounds and the native polynomial. -/
def Hyp1 (K : ℕ → ℝ) (D : Data α) : Prop :=
  (∀ k, Measurable (D.b k) ∧ MeasureTheory.IsProbabilityMeasure (D.ν k) ∧ MeasureTheory.IsProbabilityMeasure (D.π k) ∧ D.μ k ≤ ENNReal.ofReal (K k) • ((D.ν k).prod MeasureTheory.volume) ∧ D.ρ k ≤ D.μ k ∧ D.μ k (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧ ENNReal.ofReal ((K k)⁻¹) ≤ D.ρ k Set.univ ∧ (D.P k).totalDegree ≤ 2 ∧ (∀ᵐ l ∂D.ν k, |D.b k l 0| + |D.b k l 1| + |D.b k l 3| + |D.b k l 4| ≤ K k) ∧ (∀ᵐ p ∂D.μ k, (∀ t ∈ Set.Icc (0 : ℝ) 1, |MvPolynomial.eval (D.x k p.1 t) (D.P k)| ≤ K k ∧ |MvPolynomial.eval (D.x k p.1 t) (MvPolynomial.pderiv (3 : Fin 4) (D.P k))| ≤ K k ∧ |MvPolynomial.eval (D.x k p.1 t) (MvPolynomial.pderiv (3 : Fin 4) (MvPolynomial.pderiv (3 : Fin 4) (D.P k)))| ≤ K k) ∧ (K k)⁻¹ ≤ |MvPolynomial.eval (D.x k p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (D.P k))|))

/-- Second hypothesis: palette, base caps and joint caps. -/
def Hyp2 (N K : ℕ → ℝ) (d S : ℝ) (D : Data α) : Prop :=
  (∀ R : ℝ, 1 < R → ∀ᶠ k in Filter.atTop, ∀ r s v : ℝ, R⁻¹ ≤ r → r ≤ R → 0 ≤ s → s ≤ R → R⁻¹ ≤ v → v ≤ R → (∀ a : ℤ, D.π k {w : ℝ | ⌊w / (N k ^ (-v))⌋ = a} ≤ ENNReal.ofReal (K k * N k ^ (-S * v))) ∧ (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a : ℤ), D.μ k {p | D.z k (N k) r p = q ∧ ⌊(if h then MvPolynomial.eval (D.x k p.1 p.2) (D.P k) else (D.x k p.1 p.2) 3) / (N k ^ (-s))⌋ = a} ≤ ENNReal.ofReal (K k * N k ^ (-3 * r - d * s))) ∧ (∀ h : Bool, ∀ (q : Fin 3 → ℤ) (a v₀ : ℤ), D.μ k {p | D.z k (N k) r p = q ∧ ⌊(if h then MvPolynomial.eval (D.x k p.1 p.2) (D.P k) else (D.x k p.1 p.2) 3) / (N k ^ (-s))⌋ = a ∧ ⌊D.b k p.1 3 / (N k ^ (-v))⌋ = v₀} ≤ ENNReal.ofReal (K k * N k ^ (-3 * r - d * s)) * D.π k {w : ℝ | ⌊w / (N k ^ (-v))⌋ = v₀}))

/-- Third hypothesis: the true labels at every depth. -/
def Hyp3 (N K : ℕ → ℝ) (d κ ℓ U e₀ : ℝ) (horizontal : Bool) (D : Data α) : Prop :=
  (∀ R : ℝ, 1 < R → ∀ᶠ k in Filter.atTop, ∀ s : ℝ, R⁻¹ ≤ s → s ≤ U → (fun (q : ℝ) (a g : ℝ → ℝ) => N k ^ (κ * s) / K k ≤ (2 : ℝ) ^ D.T k s ∧ (2 : ℝ) ^ D.T k s ≤ K k * N k ^ (κ * s) ∧ (∀ i, MeasurableSet (D.A k s i) ∧ MeasurableSet (D.B k s i) ∧ D.B k s i ⊆ D.A k s i) ∧ (∀ i i', i ≠ i' → D.j k s i = D.j k s i' → Disjoint (D.A k s i) (D.A k s i')) ∧ (∀ i, ENNReal.ofReal (a s ^ d * q ^ 2 * g s / K k) ≤ D.ν k (D.A k s i) ∧ D.ν k (D.A k s i) ≤ ENNReal.ofReal (K k * a s ^ d * q ^ 2 * g s) ∧ ENNReal.ofReal (q / K k) * D.ν k (D.A k s i) ≤ D.μ k (D.B k s i ×ˢ dyI (D.T k s) (D.j k s i)) ∧ (∀ e, |D.c k s i e| ≤ K k) ∧ (D.F k s i).totalDegree ≤ 2 ∧ (∀ l ∈ D.A k s i, ∀ t ∈ dyI (D.T k s) (D.j k s i), |(D.x k l t) 1 - D.c k s i 0 - t * D.c k s i 1| ≤ K k * q ∧ |(D.x k l t) 2 - D.c k s i 2 - t * D.c k s i 3 - D.c k s i 4 * (D.x k l t) 1| ≤ K k * q * g s ∧ |D.b k l 4 - D.c k s i 3 - D.c k s i 4 * D.b k l 3| ≤ K k * g s) ∧ (∀ l ∈ D.B k s i, D.fit k (K k) (a s) (D.F k s i) l (dyI (D.T k s) (D.j k s i))) ∧ (∀ᵐ p ∂D.μ k, p.1 ∈ D.B k s i → p.2 ∈ dyI (D.T k s) (D.j k s i) → (K k)⁻¹ ≤ |MvPolynomial.eval (D.x k p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) (D.F k s i))|) ∧ (horizontal = true → D.P k = MvPolynomial.X (3 : Fin 4) ∧ (∀ᵐ p ∂D.μ k, |D.b k p.1 4 + D.b k p.1 0| ≤ N k ^ (-e₀)) ∧ |D.c k s i 3 + D.c k s i 0 + ((D.j k s i : ℕ) + (1 : ℝ) / 2) * q * D.c k s i 1| + |D.c k s i 4 - ((D.j k s i : ℕ) + (1 : ℝ) / 2) * q| ≤ K k * q ∧ (∃ L : Fin 4 → ℝ, D.F k s i = MvPolynomial.X (3 : Fin 4) - (MvPolynomial.C (L 0) + MvPolynomial.C (L 1) * MvPolynomial.X (0 : Fin 4) + MvPolynomial.C (L 2) * MvPolynomial.X (1 : Fin 4) + MvPolynomial.C (L 3) * MvPolynomial.X (2 : Fin 4)) ∧ |L 3| ≤ K k * (1 + a s / q ^ 2) ∧ ∀ l ∈ D.B k s i, ∀ t ∈ dyI (D.T k s) (D.j k s i), |L 1 - (D.x k l t) 1 * L 3| + |L 2 + t * L 3| ≤ K k * (1 + a s / q)))) ∧ (∀ᵐ p ∂D.μ k, ∃ i, p.1 ∈ D.B k s i ∧ p.2 ∈ dyI (D.T k s) (D.j k s i)) ∧ (∀ (i : Fin (D.n k s)) (v : ℝ) (v₀ : ℤ), R⁻¹ ≤ v → v ≤ R → D.μ k {p | p.1 ∈ D.B k s i ∧ p.2 ∈ dyI (D.T k s) (D.j k s i) ∧ ⌊D.b k p.1 3 / (N k ^ (-v))⌋ = v₀} ≤ ENNReal.ofReal (K k * q) * D.ν k (D.A k s i) * D.π k {w : ℝ | ⌊w / (N k ^ (-v))⌋ = v₀})) ((2 : ℝ) ^ (-(D.T k s : ℤ))) (fun s => N k ^ (-s)) (fun s => N k ^ (-ℓ * s)))

/-- Fourth hypothesis: nesting of the labels. -/
def Hyp4 (U : ℝ) (D : Data α) : Prop :=
  (∀ R : ℝ, 1 < R → ∀ᶠ k in Filter.atTop, ∀ s t : ℝ, R⁻¹ ≤ s → s < t → t ≤ U → ∀ i : Fin (D.n k t), ∃ h : Fin (D.n k s), D.A k t i ⊆ D.A k s h ∧ dyI (D.T k t) (D.j k t i) ⊆ dyI (D.T k s) (D.j k s h))

/-- The conclusion: candidates on arbitrarily late samples. -/
def Concl (N : ℕ → ℝ) (d ℓ U : ℝ) (D : Data α) : Prop :=
  ∃ R : ℝ, 1 < R ∧ ∀ ε : ℝ, 0 < ε → ∃ᶠ k in Filter.atTop, ∃ (s v : ℝ) (i : Fin (D.n k s)), R⁻¹ ≤ s ∧ s ≤ R ∧ R⁻¹ ≤ v ∧ v ≤ R ∧ s + v ≤ U ∧ ((∃ Q : MvPolynomial (Fin 4) ℝ, Q.totalDegree ≤ 2 ∧ (∀ e, |Q.coeff e| ≤ N k ^ R * ((1 + ∑ e ∈ (D.F k s i).support, |(D.F k s i).coeff e|) + ∑ e ∈ (D.P k).support, |(D.P k).coeff e|) ^ R) ∧ ENNReal.ofReal (N k ^ (-d * v - ε) / (2 : ℝ) ^ D.T k s) * D.ν k (D.A k s i) ≤ D.ρ k {p | p.1 ∈ D.B k s i ∧ p.2 ∈ dyI (D.T k s) (D.j k s i) ∧ D.fit k (N k ^ ε) (N k ^ (-s - v)) Q p.1 (dyI (D.T k s) (D.j k s i)) ∧ N k ^ (-ε) ≤ |MvPolynomial.eval (D.x k p.1 p.2) (MvPolynomial.pderiv (3 : Fin 4) Q)|}) ∨ (∃ z : Fin 2 → ℝ, (∀ e, |z e| ≤ N k ^ R) ∧ ENNReal.ofReal (N k ^ (-ε) / (2 : ℝ) ^ D.T k s) * D.ν k (D.A k s i) ≤ D.ρ k {p | p.1 ∈ D.B k s i ∧ p.2 ∈ dyI (D.T k s) (D.j k s i) ∧ |D.b k p.1 4 - z 0 - z 1 * D.b k p.1 3| ≤ N k ^ ε * N k ^ (-ℓ * s - v)}))

theorem candidatePrinciple_iff (horizontal : Bool) (regime : ℝ → Prop) :
    CandidatePrinciple horizontal regime ↔
      ∀ (N K : ℕ → ℝ), (∀ k, 2 ≤ N k) → Filter.Tendsto N Filter.atTop Filter.atTop →
        ((∀ k, 1 ≤ K k) ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, K k ≤ N k ^ ε) →
        ∀ d κ ℓ S U e₀ : ℝ, 0 ≤ d → d < 1 → 0 < κ → κ ≤ 1 → 0 < ℓ → 0 < S → S ≤ 1 →
        0 < U → 0 < e₀ → regime κ → (horizontal = true → ℓ = κ) →
        ∀ (α : Type) [MeasurableSpace α] (D : Data α),
          Hyp1 K D → Hyp2 N K d S D → Hyp3 N K d κ ℓ U e₀ horizontal D → Hyp4 U D →
          Concl N d ℓ U D := by
  constructor
  · intro h N K hN hNt hK d κ ℓ S U e₀ hd0 hd1 hκ0 hκ1 hℓ hS0 hS1 hU he₀ hreg hhor α _ D
      h1 h2 h3 h4
    exact h N K hN hNt hK d κ ℓ S U e₀ hd0 hd1 hκ0 hκ1 hℓ hS0 hS1 hU he₀ hreg hhor α
      D.ν D.μ D.ρ D.π D.b D.P D.T D.n D.j D.A D.B D.c D.F h1 h2 h3 h4
  · intro h N K hN hNt hK d κ ℓ S U e₀ hd0 hd1 hκ0 hκ1 hℓ hS0 hS1 hU he₀ hreg hhor α _
      ν μ ρ π b P T n j A B c F h1 h2 h3 h4
    exact h N K hN hNt hK d κ ℓ S U e₀ hd0 hd1 hκ0 hκ1 hℓ hS0 hS1 hU he₀ hreg hhor α
      ⟨ν, μ, ρ, π, b, P, T, n, j, A, B, c, F⟩ h1 h2 h3 h4

end

end Submission.Obl.k4_finite_projected_horizontal_candidates
