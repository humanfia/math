import Submission.Lib.IHarmRescaling
import Submission.Obl.iharm_normalized_physical_fits.Comparison

namespace Submission.Obl.iharm_normalized_physical_fits

open Submission.Lib.IHarmRescaling

open Submission.Lib.IHarmRescaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Comparing arbitrary fits at two radii uses finitely many intermediate doublings. -/
lemma cylComparison_radius_chain {a b C η S R : ℝ} {U : E → ℝ} {z N₀ N₁ : E}
    {c₀ c₁ : ℝ} (hcmp : CylComparison (E := E) a b C)
    (hη : 0 < η) (hη1 : η < 1) (hS : 0 < S) (k : ℕ)
    (hlo : (2 : ℝ) ^ k * S ≤ R) (hhi : R ≤ (2 : ℝ) ^ (k + 1) * S)
    (hN₀ : ‖N₀‖ = 1) (hN₁ : ‖N₁‖ = 1)
    (hc₀ : a ≤ c₀ ∧ c₀ ≤ b) (hc₁ : a ≤ c₁ ∧ c₁ ≤ b)
    (hf₀ : CylFit U z S η N₀ c₀) (hf₁ : CylFit U z R η N₁ c₁)
    (hgood : ∀ j ≤ k, ∃ (N : E) (c : ℝ),
      ‖N‖ = 1 ∧ a ≤ c ∧ c ≤ b ∧ CylFit U z ((2 : ℝ) ^ j * S) η N c) :
    ‖N₀ - N₁‖ ≤ (k + 2 : ℕ) * (C * Real.sqrt η) ∧
      |c₀ - c₁| ≤ (k + 2 : ℕ) * (C * η) := by
  classical
  have hex : ∀ j : ℕ, ∃ (N : E) (c : ℝ), j ≤ k →
      ‖N‖ = 1 ∧ a ≤ c ∧ c ≤ b ∧ CylFit U z ((2 : ℝ) ^ j * S) η N c := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨N, c, h⟩ := hgood j hj
      exact ⟨N, c, fun _ => h⟩
    · exact ⟨N₀, c₀, fun h => (hj h).elim⟩
  choose Ns cs hs using hex
  have hchain := cylComparison_dyadic hcmp hη hη1 hS Ns cs k
    (fun j hj => (hs j hj).1)
    (fun j hj => ⟨(hs j hj).2.1, (hs j hj).2.2.1⟩)
    (fun j hj => (hs j hj).2.2.2)
  have hfirst := hcmp U z z N₀ (Ns 0) c₀ (cs 0) S S η hη hη1 hS
    hN₀ (hs 0 (Nat.zero_le k)).1 hc₀.1 hc₀.2
    (hs 0 (Nat.zero_le k)).2.1 (hs 0 (Nat.zero_le k)).2.2.1 hf₀
    (by simpa using (hs 0 (Nat.zero_le k)).2.2.2)
    (Or.inl ⟨rfl, le_rfl, by linarith⟩)
  have hlast := hcmp U z z (Ns k) N₁ (cs k) c₁ ((2 : ℝ) ^ k * S) R η
    hη hη1 (mul_pos (pow_pos (by norm_num) _) hS) (hs k le_rfl).1 hN₁
    (hs k le_rfl).2.1 (hs k le_rfl).2.2.1 hc₁.1 hc₁.2
    (hs k le_rfl).2.2.2 hf₁
    (Or.inl ⟨rfl, hlo, by simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hhi⟩)
  have hfirstN : ‖N₀ - Ns 0‖ ≤ C * Real.sqrt η := by
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hfirst.1
  have hlastN : ‖Ns k - N₁‖ ≤ C * Real.sqrt η := by
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hlast.1
  constructor
  · calc
      ‖N₀ - N₁‖ ≤ ‖N₀ - Ns 0‖ + ‖Ns 0 - N₁‖ := by simpa only [dist_eq_norm] using dist_triangle N₀ (Ns 0) N₁
      _ ≤ ‖N₀ - Ns 0‖ + (‖Ns 0 - Ns k‖ + ‖Ns k - N₁‖) :=
        add_le_add le_rfl (by simpa only [dist_eq_norm] using dist_triangle (Ns 0) (Ns k) N₁)
      _ ≤ C * Real.sqrt η + ((k : ℝ) * (C * Real.sqrt η) + C * Real.sqrt η) := by
        exact add_le_add hfirstN (add_le_add (by simpa [norm_sub_rev] using hchain.1) hlastN)
      _ = (k + 2 : ℕ) * (C * Real.sqrt η) := by push_cast; ring
  · calc
      |c₀ - c₁| ≤ |c₀ - cs 0| + |cs 0 - c₁| := abs_sub_le _ _ _
      _ ≤ |c₀ - cs 0| + (|cs 0 - cs k| + |cs k - c₁|) :=
        add_le_add le_rfl (abs_sub_le _ _ _)
      _ ≤ C * η + ((k : ℝ) * (C * η) + C * η) :=
        add_le_add hfirst.2 (add_le_add (by simpa [abs_sub_comm] using hchain.2) hlast.2)
      _ = (k + 2 : ℕ) * (C * η) := by push_cast; ring

end Submission.Obl.iharm_normalized_physical_fits
