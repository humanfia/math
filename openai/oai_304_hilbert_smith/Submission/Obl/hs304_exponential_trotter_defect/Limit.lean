import Submission.Obl.hs304_exponential_trotter_defect.Product
import Submission.Obl.hs304_exponential_trotter_defect.Speed

namespace Submission.Obl.hs304_exponential_trotter_defect

variable {G : Type*} [Group G]

variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {E : Type*} [NormedAddCommGroup E]

/-- A speed estimate and the Trotter formula imply a bilinear exponential defect. -/
lemma trotter_defect_of_speed (l : GroupNorm G) (γ : E → ℝ → G)
    {R C r M : ℝ} (hl : Continuous l) (hR : 0 < R) (hC : 0 ≤ C)
    (hr : 0 < r) (hM : 0 < M)
    (hcomm : ∀ x y : G, l x < R → l y < R →
      l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y)
    (hadd : ∀ v s t, γ v (s + t) = γ v s * γ v t)
    (hspeed : ∀ v t, |t| * ‖v‖ ≤ r → l (γ v t) ≤ M * |t| * ‖v‖)
    (htrot : ∀ v w t, Filter.Tendsto
      (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) *
        γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1))
      Filter.atTop (nhds (γ (v + w) t))) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 ≤ D ∧ ∀ v w : E,
      ‖v‖ < δ → ‖w‖ < δ →
      l ((γ (v + w) 1)⁻¹ * (γ v 1 * γ w 1)) ≤ D * ‖v‖ * ‖w‖ := by
  let S : ℝ := R / 8
  have hS : 0 < S := div_pos hR (by norm_num)
  let δ : ℝ := min r (S / M)
  let D : ℝ := (1 + C * S) * C * M * M
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨δ, D, lt_min hr (div_pos hS hM), hD, ?_⟩
  intro v w hv hw
  have hvr : ‖v‖ ≤ r := (le_of_lt hv).trans (min_le_left _ _)
  have hwr : ‖w‖ ≤ r := (le_of_lt hw).trans (min_le_left _ _)
  have hvM : M * ‖v‖ ≤ S := by
    have hh := (le_div_iff₀ hM).mp ((le_of_lt hv).trans (min_le_right _ _))
    nlinarith
  have hwM : M * ‖w‖ ≤ S := by
    have hh := (le_div_iff₀ hM).mp ((le_of_lt hw).trans (min_le_right _ _))
    nlinarith
  have happrox (n : ℕ) :
      l ((γ v 1 * γ w 1)⁻¹ *
        (γ v (1 / ((n + 1 : ℕ) : ℝ)) * γ w (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) ≤
        D * ‖v‖ * ‖w‖ := by
    let m : ℝ := ((n + 1 : ℕ) : ℝ)
    have hm : 0 < m := by dsimp [m]; positivity
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have htm : 0 ≤ 1 / m := le_of_lt (one_div_pos.mpr hm)
    have htm1 : 1 / m ≤ 1 := (div_le_one₀ hm).mpr hm1
    have hs (u : E) (hu : ‖u‖ ≤ r) : m * l (γ u (1 / m)) ≤ M * ‖u‖ := by
      have harg : |1 / m| * ‖u‖ ≤ r := by
        rw [abs_of_nonneg htm]
        exact (mul_le_of_le_one_left (norm_nonneg u) htm1).trans hu
      have hh := mul_le_mul_of_nonneg_left (hspeed u (1 / m) harg) (le_of_lt hm)
      rw [abs_of_nonneg htm] at hh
      calc
        m * l (γ u (1 / m)) ≤ m * (M * (1 / m) * ‖u‖) := hh
        _ = M * ‖u‖ := by field_simp
    have hp (u : E) : γ u (1 / m) ^ (n + 1) = γ u 1 := by
      rw [pow_eq_of_add γ hadd]
      change γ u (m * (1 / m)) = γ u 1
      rw [mul_one_div_cancel (ne_of_gt hm)]
    have hh := product_power_defect l hC hcomm (Nat.succ_pos n)
      ((hs v hvr).trans hvM) ((hs w hwr).trans hwM)
      (show 4 * S < R by dsimp [S]; linarith)
    rw [hp v, hp w] at hh
    calc
      l ((γ v 1 * γ w 1)⁻¹ *
          (γ v (1 / m) * γ w (1 / m)) ^ (n + 1)) ≤
          (1 + C * S) * C * (m * l (γ v (1 / m))) *
            (m * l (γ w (1 / m))) := hh
      _ ≤ (1 + C * S) * C * (M * ‖v‖) * (M * ‖w‖) := by
        have hvbound := mul_le_mul_of_nonneg_left (hs v hvr)
          (show 0 ≤ (1 + C * S) * C by positivity)
        exact mul_le_mul hvbound (hs w hwr)
          (mul_nonneg (le_of_lt hm) (apply_nonneg l _)) (by positivity)
      _ = D * ‖v‖ * ‖w‖ := by dsimp [D]; ring
  have hlim : Filter.Tendsto
      (fun n : ℕ => l ((γ v 1 * γ w 1)⁻¹ *
        (γ v (1 / ((n + 1 : ℕ) : ℝ)) *
          γ w (1 / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)))
      Filter.atTop (nhds (l ((γ v 1 * γ w 1)⁻¹ * γ (v + w) 1))) :=
    hl.continuousAt.tendsto.comp (tendsto_const_nhds.mul (htrot v w 1))
  have hh := le_of_tendsto hlim (Filter.Eventually.of_forall happrox)
  have hinv : l ((γ (v + w) 1)⁻¹ * (γ v 1 * γ w 1)) =
      l ((γ v 1 * γ w 1)⁻¹ * γ (v + w) 1) := by
    simpa only [mul_inv_rev, inv_inv] using
      (map_inv_eq_map l ((γ v 1 * γ w 1)⁻¹ * γ (v + w) 1))
  rw [hinv]
  exact hh

end Submission.Obl.hs304_exponential_trotter_defect
