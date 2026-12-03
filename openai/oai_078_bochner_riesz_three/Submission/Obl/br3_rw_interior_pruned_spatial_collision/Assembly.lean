import Submission.Obl.br3_rw_interior_pruned_spatial_collision.UniformPruning

namespace Submission.Obl.br3_rw_interior_pruned_spatial_collision

open Submission.Lib.BR3TwoSided (Configuration Lower Rate FixedGain)

/-- The collision alternative is evaluated on the source itself at a complementary
dyadic scale. No restriction of that source occurs in this conclusion. -/
def DyadicCollisionGain (s d t ζ : ℝ) : Prop :=
  ∃ β e₀ η₀ D₀ : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧ 0 < e₀ ∧ 0 < η₀ ∧ 0 < D₀ ∧
    ∀ ρ : ℝ, 0 < ρ → ρ < D₀ → ρ < 1 →
    ∀ (P : Finset Plane) (m : ℕ) (T : Plane → Finset Plane),
      Configuration ρ η₀ s d P m T → Lower ρ η₀ d P →
      (∀ x ∈ P, Lower ρ η₀ s (T x)) →
      ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e₀)) * m →
      ∃ j : ℕ, (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ β ∧
        ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ)) ^ (s + ζ) ≤
          spatialCollision ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ))
            (ρ ^ (1 / 2 : ℝ) / 2 ^ j) P m T

/-- Convert a dyadic complementary split into the exact real exponent in the frozen
statement. Both floor meshes agree exactly, so the raw degree cap transfers. -/
theorem exists_dyadic_split_exponent {ρ β : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (j : ℕ) (hj : (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ≤ ρ ^ β) :
    ∃ b : ℝ, β ≤ b ∧ b ≤ 1 / 2 ∧
      ρ ^ b = (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) ∧
      ρ ^ (1 - b) = ρ ^ (1 / 2 : ℝ) / 2 ^ j := by
  have hroot : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hmesh : 0 < (2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ) := by positivity
  refine ⟨Real.logb ρ ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ)), ?_, ?_,
    Real.rpow_logb hρ hρ1.ne hmesh, ?_⟩
  · rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1,
      Real.rpow_logb hρ hρ1.ne hmesh]
    exact hj
  · rw [← Real.rpow_le_rpow_left_iff_of_base_lt_one hρ hρ1,
      Real.rpow_logb hρ hρ1.ne hmesh]
    have hJ1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  · rw [Real.rpow_sub hρ, Real.rpow_one, Real.rpow_logb hρ hρ1.ne hmesh]
    have hsquare : ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ := by
      rw [← Real.rpow_add hρ]
      norm_num
    calc
      ρ / ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ)) =
          (ρ ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) /
            ((2 : ℝ) ^ j * ρ ^ (1 / 2 : ℝ)) := by rw [hsquare]
      _ = ρ ^ (1 / 2 : ℝ) / 2 ^ j := by field_simp

/-- Combine the freely accurate pruned source and the unchanged-source collision
alternative. The output scale lower bound is fixed before all source errors. -/
theorem prunedCollisionAt_of_dyadic_gain {s d t ζ : ℝ}
    (hsource : ∀ eCap : ℝ, 0 < eCap →
      SourceFamilyWith s d t (fun ρ P T => DyadicDegreeCap ρ eCap d t P T))
    (hgain : DyadicCollisionGain s d t ζ) : PrunedCollisionAt s d t ζ := by
  obtain ⟨β, e₀, η₀, D₀, hβ, hβ2, he₀, hη₀, hD₀, hcollision⟩ := hgain
  refine ⟨β, hβ, hβ2, ?_⟩
  intro e η D he hη hD
  obtain ⟨ρ, hρ, hρD, hρ1, P, m, T, hC, hLP, hLT, hbudget, hcap⟩ :=
    hsource e he (min e e₀) (min η η₀) (min D D₀)
      (lt_min he he₀) (lt_min hη hη₀) (lt_min hD hD₀)
  have hbad₀ : ((P.biUnion T).card : ℝ) < ρ ^ (-(t + e₀)) * m :=
    hbudget.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith [min_le_right e e₀]))
      (Nat.cast_nonneg _))
  obtain ⟨j, hj, hW⟩ := hcollision ρ hρ (hρD.trans_le (min_le_right _ _)) hρ1 P m T
    (hC.weaken hρ hρ1.le (min_le_right _ _))
    (hLP.weaken hρ hρ1.le (min_le_right _ _))
    (fun x hx => (hLT x hx).weaken hρ hρ1.le (min_le_right _ _)) hbad₀
  obtain ⟨b, hβb, hb2, hb, ha⟩ := exists_dyadic_split_exponent hρ hρ1 j hj
  refine ⟨ρ, hρ, hρD.trans_le (min_le_left _ _), hρ1, P, m, T,
    hC.weaken hρ hρ1.le (min_le_left _ _),
    hLP.weaken hρ hρ1.le (min_le_left _ _),
    fun x hx => (hLT x hx).weaken hρ hρ1.le (min_le_left _ _), ?_,
    b, hβb, hb2, ?_, ?_⟩
  · exact hbudget.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le (by linarith [min_le_left e e₀]))
      (Nat.cast_nonneg _))
  · rw [Real.rpow_mul hρ.le b (s + ζ), hb, ha]
    exact hW
  · rw [ha]
    exact hcap j (hj.trans (Real.rpow_le_one hρ.le hρ1.le hβ.le))

end Submission.Obl.br3_rw_interior_pruned_spatial_collision
