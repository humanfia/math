import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_exponential_trotter_defect.Speed

/-!
Elementary consequences of the gauge and one-parameter subgroup hypotheses.
-/

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The six gauge hypotheses in the frozen statement. -/
structure GaugeData (l : GroupNorm G) (R C : ℝ) : Prop where
  continuous : Continuous l
  small_balls : ∀ U : Set G, U ∈ nhds (1 : G) →
    ∃ ε : ℝ, 0 < ε ∧ {x : G | l x < ε} ⊆ U
  radius_pos : 0 < R
  constant_ge_one : 1 ≤ C
  escape : ∀ (x : G) (n : ℕ), (∀ i : ℕ, i ≤ n → l (x ^ i) < R) →
    (n : ℝ) * l x ≤ C * l (x ^ n)
  commutator : ∀ x y : G, l x < R → l y < R →
    l (x * y * x⁻¹ * y⁻¹) ≤ C * l x * l y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The six coordinate hypotheses in the frozen statement. -/
structure CurveData (γ : E → ℝ → G) : Prop where
  continuous : Continuous (fun p : E × ℝ => γ p.1 p.2)
  add_time : ∀ v s t, γ v (s + t) = γ v s * γ v t
  zero_curve : ∀ t, γ 0 t = 1
  smul_time : ∀ v s t, γ (s • v) t = γ v (s * t)
  exhaustive : ∀ φ : ℝ → G, Continuous φ →
    (∀ s t, φ (s + t) = φ s * φ t) → ∃! v : E, ∀ t, φ t = γ v t
  trotter : ∀ v w t, Tendsto
    (fun n : ℕ => (γ v (t / ((n + 1 : ℕ) : ℝ)) *
      γ w (t / ((n + 1 : ℕ) : ℝ))) ^ (n + 1)) atTop (nhds (γ (v + w) t))

variable {γ : E → ℝ → G} (hγ : CurveData γ)

include hγ

theorem CurveData.time_zero (v : E) : γ v 0 = 1 := by
  simpa only [zero_smul, zero_mul, hγ.zero_curve] using (hγ.smul_time v 0 1).symm

theorem CurveData.time_nat_mul (v : E) (n : ℕ) (t : ℝ) :
    γ v ((n : ℝ) * t) = γ v t ^ n := by
  exact (Submission.Obl.hs304_exponential_trotter_defect.pow_eq_of_add γ hγ.add_time v t n).symm

theorem CurveData.time_neg (v : E) (t : ℝ) : γ v (-t) = (γ v t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hγ.add_time, neg_add_cancel, hγ.time_zero]

theorem CurveData.curve_injective {v w : E} (h : ∀ t, γ v t = γ w t) : v = w := by
  obtain ⟨z, hz, huniq⟩ := hγ.exhaustive (γ v)
    (hγ.continuous.comp (continuous_const.prodMk continuous_id)) (hγ.add_time v)
  exact (huniq v (fun _ => rfl)).trans (huniq w h).symm

omit hγ

theorem GaugeData.eq_one_of_all_powers_small {l : GroupNorm G} {R C : ℝ}
    (hl : GaugeData l R C) {x : G} (hx : ∀ n : ℕ, l (x ^ n) < R) : x = 1 := by
  apply eq_one_of_map_eq_zero l
  by_contra hne
  have hxpos : 0 < l x := lt_of_le_of_ne (apply_nonneg l x) (Ne.symm hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (C * R / l x)
  have hlarge : C * R < (n : ℝ) * l x := (div_lt_iff₀ hxpos).mp hn
  have hC : 0 ≤ C := le_trans zero_le_one hl.constant_ge_one
  have hsmall := (hl.escape x n (fun i _ => hx i)).trans
    (mul_le_mul_of_nonneg_left (hx n).le hC)
  exact (not_lt_of_ge hsmall) hlarge

end Submission.Obl.hs304_exponential_local_homeomorph
