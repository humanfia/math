import Submission.Obl.k4_critical_derivative_evaluation_lists.GroupClustering
import Submission.Obl.k4_critical_derivative_evaluation_lists.SubbinListAssembly
import Submission.Obl.k4_critical_derivative_evaluation_lists.PowerBudget

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open MeasureTheory Set Finset
open scoped ENNReal Classical
open Submission.Obl.k4_scalar_coefficient_clustering

noncomputable section

/-- Original grouped scalar caps and small spacetime support give subpower
lists for the full-time derivative, retaining original current mass. -/
theorem scalar_lists_of_grouped_input (d c ε : ℝ)
    (hd : 0 ≤ d) (hd1 : d < 1) (hc : 0 < c) (hε : 0 < ε) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N₀ : ℝ, 2 ≤ N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      ∀ K : ℝ, 1 ≤ K → K ≤ N ^ ζ →
      ∀ (α : Type) (Γ : Type*) [MeasurableSpace α] [MeasurableSpace Γ]
        [MeasurableSingletonClass Γ] [Countable Γ] [DecidableEq Γ]
        (p : GroupedScalarInput α Γ N K c d),
      ∃ (σ : Measure (α × ℝ)) (lists : Γ → ℤ → ℤ → Finset ℤ),
        σ ≤ p.current ∧ ENNReal.ofReal (N ^ (-ε)) ≤ σ univ ∧
        (∀ g u j, ((lists g u j).card : ℝ) ≤ N ^ ε) ∧
        ∀ᵐ z ∂σ, ⌊p.coefficients z.1 1 / N ^ (-c)⌋ ∈
          lists (p.group z.1) ⌊z.2 / N ^ (-4 * c)⌋
            ⌊quadratic (p.coefficients z.1) z.2 / N ^ (-c)⌋ := by
  obtain ⟨η, hη, hηε, M₀, hM₀, hcluster⟩ :=
    reference_coefficient_groups d c (ε / 10) hd hd1 hc (by positivity)
  let τ := min (η / 20) (ε / 100)
  let ζ := τ / 100
  let lam := ε / 2
  have hτ : 0 < τ := lt_min (by positivity) (by positivity)
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hτη : τ ≤ η / 20 := min_le_left _ _
  have hτε : τ ≤ ε / 100 := min_le_right _ _
  have hζτ : 2 * ζ < τ := by dsimp [ζ]; linarith
  have hζη : 2 * ζ < η := by dsimp [ζ]; linarith
  have hbudget : 2 * ζ + η + ε / 10 < lam := by dsimp [ζ, lam]; linarith
  have hζε : ζ < ε := by dsimp [ζ]; linarith
  have hζτη : ζ + τ ≤ η := by dsimp [ζ]; linarith
  have hζlam : ζ + lam ≤ ε := by dsimp [ζ, lam]; linarith
  obtain ⟨M₁, hM₁, hpower⟩ := uniform_group_power_budget hζτ hζη hbudget hζε
  refine ⟨ζ, hζ, max M₀ M₁, hM₀.trans (le_max_left _ _), ?_⟩
  intro N hN K hK hKN α Γ _ _ _ _ _ p
  letI := p.prior_finite
  letI := p.current_finite
  have hNM₀ : M₀ ≤ N := (le_max_left _ _).trans hN
  have hNM₁ : M₁ ≤ N := (le_max_right _ _).trans hN
  have hN2 : 2 ≤ N := hM₀.trans hNM₀
  have hN1 : 1 ≤ N := by linarith
  have hNp : 0 < N := by linarith
  have hKp : 0 < K := by linarith
  have hK0 : 0 ≤ K := hKp.le
  have hpow (u v : ℝ) (huv : u ≤ v) : N ^ u ≤ N ^ v :=
    Real.rpow_le_rpow_of_exponent_le hN1 huv
  have hKNη : K ≤ N ^ η := hKN.trans (hpow _ _ (by linarith))
  have hKL : K * N ^ τ ≤ N ^ η := by
    calc
      _ ≤ N ^ ζ * N ^ τ := mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hNp.le _)
      _ = N ^ (ζ + τ) := (Real.rpow_add hNp _ _).symm
      _ ≤ _ := hpow _ _ hζτη
  obtain ⟨σ₀, G, C, hGsub, hW, hσ₀, hbudget₀, hC, hmem₀⟩ :=
    hcluster N hNM₀ K τ hK hτ hKNη hKL α Γ p
  letI : IsFiniteMeasure σ₀ := isFiniteMeasure_of_le p.current hσ₀
  have hq : (N ^ (-c)) ^ d = N ^ (-c * d) := by rw [← Real.rpow_mul hNp.le]
  have hCq : ∀ g ∈ G, ((C g).card : ℝ) * (N ^ (-c)) ^ d ≤ N ^ (η + ε / 10) := by
    intro g hg
    rw [hq]
    calc
      _ ≤ N ^ (η + c * d + ε / 10) * N ^ (-c * d) :=
        mul_le_mul_of_nonneg_right (hC g) (Real.rpow_nonneg hNp.le _)
      _ = _ := by rw [← Real.rpow_add hNp]; congr 1; ring
  obtain ⟨σ, lists, hσ, hbudget₁, hcard, hmem⟩ := coefficient_tables_to_subbin_lists
    hN1 hK0 hc p σ₀ hσ₀ G hGsub hW C (N ^ (η + ε / 10)) (N ^ lam)
    (Real.rpow_nonneg hNp.le _) (Real.rpow_pos_of_pos hNp _) hCq hmem₀
  letI : IsFiniteMeasure σ := isFiniteMeasure_of_le p.current (hσ.trans hσ₀)
  have hsumW : ∑ g ∈ G, p.weight g ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg hGsub (fun g _ _ => p.weight_nonneg g)).trans p.weight_budget
  let E₀ := K / N ^ τ + p.prior.real univ / N ^ τ
  let E₁ := N ^ (-η) * ∑ g ∈ G, p.weight g
  let E₂ := 4 * N ^ (η + ε / 10) * K / N ^ lam
  have hE₀ : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hE₁ : 0 ≤ E₁ := mul_nonneg (Real.rpow_nonneg hNp.le _)
    (Finset.sum_nonneg (fun g _ => p.weight_nonneg g))
  have hE₂ : 0 ≤ E₂ := by dsimp [E₂]; positivity
  have hreal₀ : p.current.real univ ≤ σ₀.real univ + E₀ + E₁ := by
    have hh := ENNReal.toReal_mono (by finiteness) hbudget₀
    rw [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (measure_ne_top σ₀ univ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hE₀, ENNReal.toReal_ofReal hE₁] at hh
    exact hh
  have hreal₁ : σ₀.real univ ≤ σ.real univ + E₂ := by
    have hh := ENNReal.toReal_mono (by finiteness) hbudget₁
    rw [ENNReal.toReal_add (measure_ne_top σ univ) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hE₂] at hh
    exact hh
  have hKsq : K ^ 2 ≤ N ^ (2 * ζ) := by
    calc
      _ ≤ (N ^ ζ) ^ 2 := pow_le_pow_left₀ hK0 hKN 2
      _ = _ := by rw [pow_two, ← Real.rpow_add hNp]; congr 1; ring
  have hcost₀ : E₀ * K ≤ 2 * N ^ (2 * ζ - τ) := by
    have hprior : p.prior.real univ ≤ K := p.prior_mass.trans hK
    have hE : E₀ ≤ 2 * K / N ^ τ := by
      dsimp [E₀]
      have hh := div_le_div_of_nonneg_right hprior (Real.rpow_nonneg hNp.le τ)
      calc
        _ ≤ K / N ^ τ + K / N ^ τ := add_le_add le_rfl hh
        _ = _ := by ring
    calc
      _ ≤ (2 * K / N ^ τ) * K := mul_le_mul_of_nonneg_right hE hK0
      _ = 2 * K ^ 2 * N ^ (-τ) := by rw [Real.rpow_neg hNp.le]; ring
      _ ≤ 2 * N ^ (2 * ζ) * N ^ (-τ) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hNp, sub_eq_add_neg]
  have hcost₁ : E₁ * K ≤ N ^ (2 * ζ - η) := by
    calc
      _ ≤ (N ^ (-η) * K) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsumW (Real.rpow_nonneg hNp.le _)) hK0
      _ = K ^ 2 * N ^ (-η) := by ring
      _ ≤ N ^ (2 * ζ) * N ^ (-η) := mul_le_mul_of_nonneg_right hKsq (Real.rpow_nonneg hNp.le _)
      _ = _ := by rw [← Real.rpow_add hNp, sub_eq_add_neg]
  have hcost₂ : E₂ * K ≤ 4 * N ^ (2 * ζ + η + ε / 10 - lam) := by
    calc
      _ = 4 * K ^ 2 * N ^ (η + ε / 10 - lam) := by
        rw [Real.rpow_sub hNp]
        dsimp [E₂]
        ring
      _ ≤ 4 * N ^ (2 * ζ) * N ^ (η + ε / 10 - lam) := by gcongr
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hNp]; congr 2 <;> ring
  have hsample := hpower N hNM₁
  have hcost : (E₀ + E₁ + E₂) * K ≤ 1 / 2 := by
    linarith only [hcost₀, hcost₁, hcost₂, hsample.1]
  have hlow : 1 ≤ K * p.current.real univ := by
    have hh := mul_le_mul_of_nonneg_left p.current_mass hK0
    simpa only [mul_inv_cancel₀ hKp.ne'] using hh
  have hσK : 1 / 2 ≤ K * σ.real univ := by
    have hrealall : p.current.real univ ≤ σ.real univ + E₀ + E₁ + E₂ := by
      linarith only [hreal₀, hreal₁]
    have hupper := mul_le_mul_of_nonneg_left hrealall hK0
    nlinarith only [hupper, hlow, hcost]
  have htarget : K * N ^ (-ε) ≤ 1 / 2 := by
    have hbig : 2 * K ≤ N ^ ε := (by nlinarith only [hKN, hsample.2])
    have hh := mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hNp.le (-ε))
    have heq : N ^ ε * N ^ (-ε) = 1 := by rw [← Real.rpow_add hNp]; simp
    rw [heq] at hh
    linarith
  have hmass : ENNReal.ofReal (N ^ (-ε)) ≤ σ univ := by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top σ univ)).mpr
    exact (mul_le_mul_iff_right₀ hKp).mp (htarget.trans hσK)
  refine ⟨σ, lists, hσ.trans hσ₀, hmass, ?_, hmem⟩
  intro g u j
  calc
    _ ≤ K * N ^ lam := hcard g u j
    _ ≤ N ^ ζ * N ^ lam := mul_le_mul_of_nonneg_right hKN (Real.rpow_nonneg hNp.le _)
    _ = N ^ (ζ + lam) := (Real.rpow_add hNp _ _).symm
    _ ≤ _ := hpow _ _ hζlam

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
