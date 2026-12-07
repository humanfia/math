import Submission.VMVT.Basic
import Mathlib

noncomputable section

open scoped BigOperators ComplexConjugate

namespace Submission.VMVT.Padic

abbrev Coeff := ℤ →₀ ℂ

def massSq (γ : Coeff) : ℝ :=
  ∑ n ∈ γ.support, ‖γ n‖ ^ 2

theorem massSq_nonneg (γ : Coeff) : 0 ≤ massSq γ := by
  unfold massSq
  positivity

def SpacedSystem (p c k : ℕ) [Fact p.Prime]
    (φ : Fin k → Polynomial ℤ) : Prop :=
  ∀ j, (φ j).map (Int.castRingHom (ZMod (p ^ c))) =
    (Polynomial.X : Polynomial (ZMod (p ^ c))) ^ (j.1 + 1)

def residueMassSq (p h : ℕ) [Fact p.Prime] (γ : Coeff)
    (ξ : ZMod (p ^ h)) : ℝ :=
  ∑ n ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ h)) = ξ), ‖γ n‖ ^ 2

theorem residueMassSq_nonneg (p h : ℕ) [Fact p.Prime] (γ : Coeff)
    (ξ : ZMod (p ^ h)) : 0 ≤ residueMassSq p h γ ξ := by
  unfold residueMassSq
  positivity

def polyEvalMod (q : ℕ) (f : Polynomial ℤ) (n : ℤ) : ZMod q :=
  Polynomial.eval (n : ZMod q) (f.map (Int.castRingHom (ZMod q)))

def phaseChar (p B k : ℕ) [Fact p.Prime] (φ : Fin k → Polynomial ℤ)
    (α : Fin k → ZMod (p ^ B)) (n : ℤ) : ℂ :=
  ZMod.stdAddChar (∑ j, α j * polyEvalMod (p ^ B) (φ j) n)

def residueNumerator (p B h k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ h)) : ℂ :=
  ∑ n ∈ γ.support.filter (fun n : ℤ => (n : ZMod (p ^ h)) = ξ),
    γ n * phaseChar p B k φ α n

theorem residueNumerator_eq_zero (p B h k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ h)) (hzero : residueMassSq p h γ ξ = 0) :
    residueNumerator p B h k γ φ α ξ = 0 := by
  classical
  unfold residueNumerator
  apply Finset.sum_eq_zero
  intro n hn
  have hnormSq : ‖γ n‖ ^ 2 = 0 := by
    apply (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖γ i‖)).mp
      (by simpa [residueMassSq] using hzero)
    exact hn
  have hγ : γ n = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at hnormSq
    exact hnormSq
  simp [hγ]

def normalizedResidueSum (p B h k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) (α : Fin k → ZMod (p ^ B))
    (ξ : ZMod (p ^ h)) : ℂ :=
  if residueMassSq p h γ ξ = 0 then 0
  else residueNumerator p B h k γ φ α ξ / Real.sqrt (residueMassSq p h γ ξ)

def padicAverage (p B k : ℕ) [Fact p.Prime] {𝕜 : Type*} [Field 𝕜]
    (F : (Fin k → ZMod (p ^ B)) → 𝕜) : 𝕜 :=
  (∑ α, F α) / Fintype.card (Fin k → ZMod (p ^ B))

theorem padicAverage_add (p B k : ℕ) [Fact p.Prime] {𝕜 : Type*} [Field 𝕜]
    (F G : (Fin k → ZMod (p ^ B)) → 𝕜) :
    padicAverage p B k (fun α => F α + G α) =
      padicAverage p B k F + padicAverage p B k G := by
  unfold padicAverage
  rw [Finset.sum_add_distrib]
  ring

theorem padicAverage_smul (p B k : ℕ) [Fact p.Prime] {𝕜 : Type*} [Field 𝕜] (c : 𝕜)
    (F : (Fin k → ZMod (p ^ B)) → 𝕜) :
    padicAverage p B k (fun α => c * F α) = c * padicAverage p B k F := by
  unfold padicAverage
  rw [← Finset.mul_sum]
  ring

theorem padicAverage_nonneg (p B k : ℕ) [Fact p.Prime]
    (F : (Fin k → ZMod (p ^ B)) → ℝ) (hF : ∀ α, 0 ≤ F α) :
    0 ≤ padicAverage p B k F := by
  unfold padicAverage
  exact div_nonneg (Finset.sum_nonneg fun α _ => hF α) (Nat.cast_nonneg _)

def U (p B s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : ℝ :=
  padicAverage p B k fun α =>
    ‖normalizedResidueSum p B 0 k γ φ α 0‖ ^ (2 * s)

def Ures (p B h s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : ℝ :=
  if massSq γ = 0 then 0
  else (massSq γ)⁻¹ * ∑ ξ : ZMod (p ^ h),
    residueMassSq p h γ ξ * padicAverage p B k (fun α =>
      ‖normalizedResidueSum p B h k γ φ α ξ‖ ^ (2 * s))

def triangular (r : ℕ) : ℕ :=
  r * (r + 1) / 2

def mixedK (p B a b _c ν r s k : ℕ) [Fact p.Prime] (γ : Coeff)
    (φ : Fin k → Polynomial ℤ) : ℝ :=
  if massSq γ = 0 then 0
  else (massSq γ)⁻¹ ^ 2 * ∑ ξ : ZMod (p ^ a), ∑ η : ZMod (p ^ b),
    if ((ξ.val : ℕ) : ZMod (p ^ ν)) = (η.val : ZMod (p ^ ν)) then 0
    else residueMassSq p a γ ξ * residueMassSq p b γ η *
      padicAverage p B k (fun α =>
        ‖normalizedResidueSum p B a k γ φ α ξ‖ ^ (2 * triangular r) *
        ‖normalizedResidueSum p B b k γ φ α η‖ ^ (2 * s - 2 * triangular r))

def normalizedK (p B H a b c ν r s k : ℕ) [Fact p.Prime] (Δ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) : ℝ :=
  let denominator := (p : ℝ) ^ (Δ * H) * Ures p B H s k γ φ
  if denominator = 0 then 0
  else (mixedK p B a b c ν r s k γ φ / denominator) ^
    ((k - 1 : ℕ) / ((r * (k - r) : ℕ) : ℝ))

structure BaseAdmissible (p c k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) : Prop where
  degree_pos : 0 < k
  degree_lt_prime : k < p
  spaced : SpacedSystem p c k φ
  coeff_ne_zero : γ ≠ 0

def rawConcentrationRatio (p B H s k : ℕ) [Fact p.Prime]
    (γ : Coeff) (φ : Fin k → Polynomial ℤ) : ℝ :=
  if H = 0 ∨ Ures p B H s k γ φ = 0 then 0
  else Real.log (U p B s k γ φ / Ures p B H s k γ φ) /
    Real.log ((p : ℝ) ^ H)

structure ConcentrationDatum (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ) where
  spacingDepth : ℕ
  coeff : Coeff
  system : Fin k → Polynomial ℤ
  admissible : BaseAdmissible p spacingDepth k coeff system
  spacing : Nat.ceil (τ * B) ≤ spacingDepth
  restrictedMean_pos : 0 < Ures p B H s k coeff system

def worstRatioSet (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ) : Set ℝ :=
  {r | ∃ d : ConcentrationDatum p B H s k τ,
    r = rawConcentrationRatio p B H s k d.coeff d.system}

def worstRatio (p B H s k : ℕ) [Fact p.Prime] (τ : ℝ) : ℝ :=
  sSup (worstRatioSet p B H s k τ)

def lambdaStar {p k : ℕ} [Fact p.Prime] (s θ : ℕ) (τ : ℝ) : ℝ :=
  Filter.limsup
    (fun B : ℕ => worstRatio p B (Nat.ceil (B / (θ : ℝ))) s k τ)
    Filter.atTop

def lambda {p k : ℕ} [Fact p.Prime] (s θ : ℕ) : ℝ :=
  Filter.limsup
    (fun n : ℕ => lambdaStar (p := p) (k := k) s θ (1 / (n + 1 : ℝ)))
    Filter.atTop

structure RestrictedAdmissible (p c k B h H s : ℕ) [Fact p.Prime]
    (ε τ δ : ℝ) (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    : Prop extends BaseAdmissible p c k γ φ where
  epsilon_pos : 0 < ε
  tau_pos : 0 < τ
  tau_lt_delta : τ < δ
  delta_lt_one : δ < 1
  height_eq : H = Nat.ceil (B / (k : ℝ))
  depth_large : Nat.ceil (τ * B) ≤ c
  restricted_depth : (h : ℝ) ≤ (1 - δ) * H
  terminalMean_pos : 0 < Ures p B H s k γ φ

structure MixedAdmissible (p c k B H a b ν r s : ℕ) [Fact p.Prime]
    (τ δ : ℝ)
    (γ : Coeff) (φ : Fin k → Polynomial ℤ)
    : Prop extends BaseAdmissible p c k γ φ where
  tau_pos : 0 < τ
  tau_lt_delta : τ < δ
  delta_lt_one : δ < 1
  height_eq : H = Nat.ceil (B / (k : ℝ))
  depth_large : Nat.ceil (τ * B) ≤ c
  rank_pos : 0 < r
  rank_le : r ≤ k - 1
  separation_depth_le_first : ν ≤ a
  separation_depth_le_second : ν ≤ b
  terminal_depth : (max a b : ℝ) ≤ (1 - δ) * H
  terminalMean_pos : 0 < Ures p B H s k γ φ

structure IterationHierarchy (p k K N : ℕ) [Fact p.Prime]
    (Λ ε τ δ μ : ℝ) : Prop where
  degree_ge_two : 2 ≤ k
  degree_lt_prime : k < p
  criticalIndex_eq : K = Submission.VMVT.criticalIndex k
  lambda_eq : lambda (p := p) (k := k) K k = Λ
  lambda_pos : 0 < Λ
  lambda_le_critical : Λ ≤ K
  epsilon_pos : 0 < ε
  two_epsilon_lt_lambda : 2 * ε < Λ
  tau_pos : 0 < τ
  tau_lt_delta : τ < δ
  delta_lt_mu : δ < μ
  mu_lt_one : μ < 1
  delta_lt_half : δ < 1 / 2
  delta_small : (k : ℝ) ^ 2 * δ < 1
  lambdaStar_lower : Λ - ε / 2 ≤ lambdaStar (p := p) (k := k) K k τ
  iterationCount_eq : N = Nat.ceil (16 * (K : ℝ) * k / Λ)
  extraction_small : 8 * (k : ℝ) * ε < δ ^ 2 * μ * Λ
  decay_small : 16 * (k : ℝ) ^ 3 * ε < δ * μ * Λ ^ 2
  spacing_small : 2 * (k : ℝ) * τ < δ * (1 - δ) * μ
  terminal_small : 4 * (k : ℝ) ^ (2 * N + 2) * μ < 1

end Submission.VMVT.Padic
