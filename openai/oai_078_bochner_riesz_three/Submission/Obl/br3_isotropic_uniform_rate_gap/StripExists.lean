import Submission.Obl.br3_isotropic_uniform_rate_gap.BlockSelection
import Submission.Obl.br3_isotropic_uniform_rate_gap.GridExtraction
import Submission.Obl.br3_isotropic_uniform_rate_gap.LastDefs

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open Submission.Obl.br3_fixed_shape_cap_standardization
open Submission.Lib.BR3ScalarExpansion.wz_square_frostman_graph_projection.SP
open scoped Classical

def pointTriple (x : ℤ × (ℤ × ℤ)) : Fin 3 → ℤ := ![x.1, x.2.1, x.2.2]

/-- A near-saturated zero-aspect table has a velocity strip of fixed positive
mass, chosen from an intermediate child cell of the observed column. -/
theorem strip_exists {β : ℝ} (hβ : 0 < β) (hβ2 : β ≤ 2) (N : ℕ) (hN : 1000 / β ^ 2 ≤ N) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    ∀ (γ h D : ℝ) (n m : ℕ) (p : Fin n → Fin m → ℝ) (V A₀ : Fin n → ℂ) (c : Fin m → ℝ)
      (r z w : Fin m → ℂ),
      D ≤ β / 8 → ZeroTable ε γ h p V A₀ c r z w →
      (h + β - D) * Real.log (1 / ε) ≤ tabScore p c →
      ∃ s : ℝ, ε ^ (1 - 1 / (2 * (N : ℝ))) ≤ s ∧ s ≤ 1 ∧
        ∃ rS zS : ℤ × (ℤ × ℤ) → ℂ, (∀ x, ‖rS x‖ = 1) ∧ (∀ x, ‖zS x‖ ≤ 4) ∧
          β ^ 2 / 12800 ≤ ∑ i, ∑ j,
            if |((V i - zS (childCell s (c j) (w j))) * rS (childCell s (c j) (w j))).im| ≤
                ε ^ (β / (200 * (N : ℝ))) then p i j else 0 := by
  classical
  have hNpos : 0 < N := by
    by_contra hn
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos hn
    have hh : (0 : ℝ) < 1000 / β ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hβ)
    rw [hN0, Nat.cast_zero] at hN
    linarith only [hh, hN]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  let C : ℝ := 2 ^ (N + 1)
  let θ : ℝ := β / 100
  let CE : ℝ := 6 * Real.log (18 + 4 * C) + 6 * Real.log 84 + 3 * Real.log 441
  let CS : ℝ := (7 * β / 8) * N * Real.log 2 + 7 * Real.log 16 + 12 * Real.log 8
  let QL : ℝ := max (2 * (N : ℝ) * Real.log 18 / θ) ((N : ℝ) ^ 2 * Real.log 2)
  let L : ℝ := max CS (max (24 * CE / β) (QL / N + Real.log 2))
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_gridBase_log_large hNpos L
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεsmall γ h D n m p V A₀ c r z w hD H hsat
  obtain ⟨hε1, hL⟩ := hsmall ε hε hεsmall
  let M := gridBase ε N
  obtain ⟨hM2, hlo, hhi, hscale, hscaleup, hloglo, hloghi⟩ := gridBase_bounds hNpos hε hε1
  change 2 ≤ M at hM2
  have hMpos : 0 < M := by omega
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hCS : CS ≤ Real.log M := (le_max_left _ _).trans hL
  have hCE' : 24 * CE / β ≤ Real.log M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hCE : CE ≤ (β / 24) * Real.log M := by
    have hh := (div_le_iff₀ hβ).mp hCE'
    nlinarith only [hh]
  have hQL' : QL / N + Real.log 2 ≤ Real.log M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hL
  have hQL : QL ≤ Real.log (1 / ε) := by
    have hh := mul_le_mul_of_nonneg_left hQL' hNr.le
    have hc : (N : ℝ) * (QL / N) = QL := by field_simp
    nlinarith only [hh, hc, hloghi]
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hwidthBudget : 2 * (N : ℝ) * Real.log 18 ≤ θ * Real.log (1 / ε) := by
    have hh := (le_max_left _ _).trans hQL
    change 2 * (N : ℝ) * Real.log 18 / θ ≤ Real.log (1 / ε) at hh
    have hh' := (div_le_iff₀ hθ).mp hh
    simpa only [mul_comm] using hh'
  have hcellBudget : (N : ℝ) ^ 2 * Real.log 2 ≤ Real.log (1 / ε) :=
    (le_max_right _ _).trans hQL
  have hwidth : 16 * (M : ℝ) ^ (-(β / 100)) + 2 / (M : ℝ) ≤
      ε ^ (β / (200 * (N : ℝ))) := by
    have hh := gridBase_strip_width hNpos hε hε1 hθ (show θ ≤ 1 by dsimp [θ]; linarith) hwidthBudget
    have heq : θ / (2 * (N : ℝ)) = β / (200 * (N : ℝ)) := by
      dsimp [θ]
      field_simp <;> ring
    rw [heq] at hh
    exact hh
  obtain ⟨k, hk, hdeficit⟩ := zero_table_selected_block hβ hβ2 hN hε hε1 hD H hsat
    hM2 hscale hloghi hCS
  have hp (ij : Fin n × Fin m) : 0 ≤ lawOf p ij := H.1 ij.1 ij.2
  have hp1 : (∑ ij, lawOf p ij) = 1 := by rw [Fintype.sum_prod_type]; exact H.2.1
  have hbudget : (2 * ε) * (M : ℝ) ^ (k + 1) ≤ C := by
    have hh := pow_le_pow_right₀ hMr (show k + 1 ≤ N by omega)
    have hh' := mul_le_mul_of_nonneg_left hh hε.le
    calc
      _ ≤ 2 * (ε * (M : ℝ) ^ N) := by nlinarith only [hh']
      _ ≤ 2 * (2 : ℝ) ^ N := mul_le_mul_of_nonneg_left hscaleup (by norm_num)
      _ = C := by dsimp [C]; rw [pow_succ]; ring
  obtain ⟨R, Z, hR, hZ, hmass⟩ := grid_strip_positive_mass (lawOf p) hp hp1 Prod.fst
    (fun ij => c ij.2) (fun ij => complexVector (w ij.2)) V (fun i => complexVector (A₀ i))
    (fun i => (H.2.2.1 i).1) hM2 k (2 * ε) C (by positivity) (by dsimp [C]; positivity)
    (fun ij hij j => zero_table_trajectory_error H ij.1 ij.2 hij j) hbudget hβ hCE hdeficit
  let s : ℝ := ((M : ℝ) ^ (k + 1))⁻¹
  have hs := gridBase_child_scale hNpos hε hε1 (show (k + 1) + 2 ≤ N by omega) hcellBudget
  change ε ^ (1 - 1 / (2 * (N : ℝ))) ≤ s ∧ s ≤ 1 at hs
  refine ⟨s, hs.1, hs.2, (fun x => R (pointTriple x)), (fun x => Z (pointTriple x)),
    (fun x => hR _), (fun x => (hZ _).trans (by norm_num)), ?_⟩
  let pt := fun j : Fin m => vectorPrefix M (k + 1) (Fin.cases (c j) (complexVector (w j)))
  have hindex (j : Fin m) : pointTriple (childCell s (c j) (w j)) = pt j := by
    funext l
    fin_cases l
    · change ⌊c j / s⌋ = ⌊(M : ℝ) ^ (k + 1) * c j⌋
      simp [s, div_inv_eq_mul, mul_comm]
    · change ⌊(w j).re / s⌋ = ⌊(M : ℝ) ^ (k + 1) * (w j).re⌋
      simp [s, div_inv_eq_mul, mul_comm]
    · change ⌊(w j).im / s⌋ = ⌊(M : ℝ) ^ (k + 1) * (w j).im⌋
      simp [s, div_inv_eq_mul, mul_comm]
  simp only [hindex]
  rw [Fintype.sum_prod_type] at hmass
  change β ^ 2 / 12800 ≤ ∑ i, ∑ j,
    if |((V i - Z (pt j)) * R (pt j)).im| ≤
      16 * (M : ℝ) ^ (-(β / 100)) + 2 / (M : ℝ) then p i j else 0 at hmass
  apply hmass.trans
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  by_cases hs : |((V i - Z (pt j)) * R (pt j)).im| ≤
        16 * (M : ℝ) ^ (-(β / 100)) + 2 / (M : ℝ)
  · simpa only [if_pos hs, if_pos (hs.trans hwidth)] using le_refl (p i j)
  · rw [if_neg hs]
    exact ite_nonneg (H.1 i j) (le_refl 0)

end Submission.Obl.br3_isotropic_uniform_rate_gap
