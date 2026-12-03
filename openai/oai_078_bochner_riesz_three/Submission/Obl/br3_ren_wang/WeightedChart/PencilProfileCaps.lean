-- Integrated from this LOT tree, o005/x0093, commit 0c248271,
-- WeightedChart/PencilProfileCaps.lean; existing attribution follows.
import Submission.Obl.br3_ren_wang.WeightedChart.PencilScaleMatch
import Submission.Obl.br3_ren_wang.WeightedChart.PencilPopulations
import Submission.Obl.br3_ren_wang.SupercriticalChart.Chart.LineCaps

namespace Submission.Obl.br3_ren_wang.WeightedChart

open Finset
open Submission.Lib.BR3Incidence (Plane residual)
open Submission.Obl.br3_rw_regularize (blockGrid)
open Submission.Obl.br3_rw_multiscale_of_expansion (mesh mesh_pos)
open SupercriticalChart.Chart
open scoped Classical

/-- Exact original counts convert an occupied-prefix ratio to its
reciprocal population ratio, against a positive original row floor. -/
theorem population_fraction_le
    {F₀ F₁ μ₀ μ₁ m μmin : ℕ} {A θ : ℝ}
    (hF₀ : 0 < F₀) (hμmin : 0 < μmin) (hθ : 0 < θ) (hA : 0 ≤ A)
    (hprod₀ : F₀ * μ₀ = m) (hprod₁ : F₁ * μ₁ = m)
    (hfloor : θ * μ₀ ≤ (μmin : ℝ)) (hcount : (F₀ : ℝ) ≤ A * F₁) :
    (μ₁ : ℝ) / μmin ≤ A / θ := by
  have hp₀ : (F₀ : ℝ) * μ₀ = m := by exact_mod_cast hprod₀
  have hp₁ : (F₁ : ℝ) * μ₁ = m := by exact_mod_cast hprod₁
  have hμ : (μ₁ : ℝ) ≤ A * μ₀ := by
    apply (mul_le_mul_iff_left₀ (Nat.cast_pos.mpr hF₀ : (0 : ℝ) < F₀)).mp
    calc
      (μ₁ : ℝ) * F₀ = (F₀ : ℝ) * μ₁ := mul_comm _ _
      _ ≤ (A * F₁) * (μ₁ : ℝ) := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg _)
      _ = A * ((F₁ : ℝ) * μ₁) := by ring
      _ = A * ((F₀ : ℝ) * μ₀) := by rw [hp₀, hp₁]
      _ = _ := by ring
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hμmin : (0 : ℝ) < μmin) hθ).mpr
  calc
    _ ≤ (A * μ₀) * θ := mul_le_mul_of_nonneg_right hμ hθ.le
    _ = A * (θ * μ₀) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfloor hA

/-- A TRUE original conditional pencil-prefix bound gives an actual
native chart-ball cap, at its explicit matched ORIGINAL level. This
preserves arbitrary full pencil tails and charges only an explicit
2^(N+2) rounding factor and the actual original row-retention fraction. -/
theorem actual_pencil_profile_ball_cap
    {N n a₀ k J j : ℕ} {ρ σ β A θ : ℝ}
    (hN : 0 < N) (hj : 2 ≤ J * j) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hβ : 0 ≤ β) (hA : 0 < A) (hθ : 0 < θ)
    (P : Finset Plane) (T W : Plane → Finset Plane) (μ F : ℕ → ℕ)
    (m μmin : ℕ) (hμmin : 0 < μmin)
    (hW : ∀ x ∈ P, W x ⊆ T x) (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσj : σ ≤ mesh J j)
    (hscale : mesh N n ≤ ρ / 4) (hk : k ≤ n)
    (hpops : ∀ u ≤ n, 0 < F u ∧ F u * μ u = m ∧
      ∀ x ∈ P, ∀ b ∈ (T x).image (blockGrid N u),
        ((T x).filter (fun l => blockGrid N u l = b)).card = μ u)
    (hfloor : θ * μ k ≤ (μmin : ℝ))
    (hcount : (F k : ℝ) ≤ A * (mesh N (pencilParentLevel N k J j - k)) ^ β *
      F (pencilParentLevel N k J j))
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ))
    (hrow : ∀ x ∈ P, ∀ l ∈ W x, tubeKey N a₀ k P x l = κ → μmin ≤ rowIn N a₀ k P W κ x)
    (y ζ : Plane) :
    (((tubeAtoms N a₀ k P T W κ).filter (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
        dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ 2 * mesh J j)).card : ℝ) ≤
      ((28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
        (((tubeAtoms N a₀ k P T W κ).filter
          (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  let b := pencilParentLevel N k J j
  have hresolved := pencilParentLevel_resolved hN hj hρ hσ hchart hσj hscale
  have hbn : b ≤ n := hresolved.2.le
  have hgeom := pencilParentLevel_geometry (k := k) hN hj
  have hcap := tube_atoms_line_cap (σ := σ) hW hPbox hinc hμmin hrow hσ
    (r := 2 * mesh J j) (j := b)
    (by linarith only [hσj, mesh_pos J j])
    (by convert hgeom.2.1 using 1 <;> ring) hresolved.1 (hpops b hbn).2.2 y ζ
  have hpop := population_fraction_le (hpops k hk).1 hμmin hθ
    (mul_nonneg hA.le (Real.rpow_nonneg (mesh_pos N (b - k)).le β))
    (hpops k hk).2.1 (hpops b hbn).2.1 hfloor hcount
  have hpow : (mesh N (b - k)) ^ β ≤
      ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β := by
    calc
      _ ≤ ((2 : ℝ) ^ (N + 2) * mesh J j) ^ β :=
        Real.rpow_le_rpow (mesh_pos N (b - k)).le hgeom.2.2 hβ
      _ = _ := Real.mul_rpow (by positivity) (mesh_pos J j).le
  have hcoef : 28 * (μ b : ℝ) / μmin ≤
      (28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β := by
    calc
      _ = 28 * ((μ b : ℝ) / μmin) := by ring
      _ ≤ 28 * ((A * (mesh N (b - k)) ^ β) / θ) :=
        mul_le_mul_of_nonneg_left hpop (by norm_num)
      _ = (28 * A / θ) * (mesh N (b - k)) ^ β := by ring
      _ ≤ (28 * A / θ) * (((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  exact hcap.trans (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _))

/-- The initial one or two binary levels need only the trivial cap.
The same explicit angular budget already exceeds one there. -/
theorem initial_pencil_cap_ge_one {N J j : ℕ} {β A θ : ℝ}
    (hj : J * j < 2) (hβ : 0 ≤ β) (hA : 1 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    1 ≤ (28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β := by
  have hbase : 1 ≤ (2 : ℝ) ^ (N + 2) * mesh J j := by
    rw [mesh, mul_one_div]
    apply (one_le_div (by positivity : (0 : ℝ) < 2 ^ (J * j))).mpr
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hpow := Real.one_le_rpow hbase hβ
  rw [Real.mul_rpow (by positivity) (mesh_pos J j).le] at hpow
  have hcoef : 1 ≤ 28 * A / θ := by
    apply (le_div_iff₀ hθ).mpr
    nlinarith only [hA, hθ1]
  simpa only [mul_assoc] using one_le_mul_of_one_le_of_one_le hcoef hpow

/-- The actual cap at every native level, including the initial binary
levels. Only levels with at least two bits request an original tail
prefix certificate. -/
theorem actual_pencil_profile_ball_cap_all
    {N n a₀ k J j : ℕ} {ρ σ β A θ : ℝ}
    (hN : 0 < N) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hβ : 0 ≤ β) (hA : 1 ≤ A) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (P : Finset Plane) (T W : Plane → Finset Plane) (μ F : ℕ → ℕ)
    (m μmin : ℕ) (hμmin : 0 < μmin)
    (hW : ∀ x ∈ P, W x ⊆ T x) (hPbox : ∀ x ∈ P, |x 0| ≤ 1)
    (hinc : ∀ x ∈ P, ∀ l ∈ T x, |residual x l| ≤ ρ)
    (hchart : ρ / (4 * twidth N a₀ k) ≤ σ) (hσj : σ ≤ mesh J j)
    (hscale : mesh N n ≤ ρ / 4) (hk : k ≤ n)
    (hpops : ∀ u ≤ n, 0 < F u ∧ F u * μ u = m ∧
      ∀ x ∈ P, ∀ b ∈ (T x).image (blockGrid N u),
        ((T x).filter (fun l => blockGrid N u l = b)).card = μ u)
    (hfloor : θ * μ k ≤ (μmin : ℝ))
    (hcount : 2 ≤ J * j → (F k : ℝ) ≤
      A * (mesh N (pencilParentLevel N k J j - k)) ^ β * F (pencilParentLevel N k J j))
    (κ : (Fin 2 → ℤ) × (ℤ × ℤ))
    (hrow : ∀ x ∈ P, ∀ l ∈ W x, tubeKey N a₀ k P x l = κ → μmin ≤ rowIn N a₀ k P W κ x)
    (y ζ : Plane) :
    (((tubeAtoms N a₀ k P T W κ).filter (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y ∧
        dist (chartLn N a₀ k σ P ω.1.1 ω.1.2) ζ ≤ 2 * mesh J j)).card : ℝ) ≤
      ((28 * A / θ) * ((2 : ℝ) ^ (N + 2)) ^ β * (mesh J j) ^ β) *
        (((tubeAtoms N a₀ k P T W κ).filter
          (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) := by
  by_cases hj : 2 ≤ J * j
  · exact actual_pencil_profile_ball_cap hN hj hρ hσ hβ (lt_of_lt_of_le zero_lt_one hA) hθ
      P T W μ F m μmin hμmin hW hPbox hinc hchart hσj hscale hk hpops hfloor (hcount hj) κ hrow y ζ
  · have hcoef := initial_pencil_cap_ge_one (N := N) (lt_of_not_ge hj) hβ hA hθ hθ1
    calc
      _ ≤ (((tubeAtoms N a₀ k P T W κ).filter
          (fun ω => chartPt N a₀ k σ P ω.1.1 ω.1.2 = y)).card : ℝ) :=
        Nat.cast_le.mpr (card_le_card (by
          intro ω hω
          exact mem_filter.mpr ⟨(mem_filter.mp hω).1, (mem_filter.mp hω).2.1⟩))
      _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) hcoef

end Submission.Obl.br3_ren_wang.WeightedChart
