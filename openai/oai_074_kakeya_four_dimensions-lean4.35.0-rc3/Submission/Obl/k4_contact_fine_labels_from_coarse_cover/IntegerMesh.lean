-- Adapted from this LOT tree, o241, session x0834, branch x0834 at 511ef044.
-- Original file: Submission/Obl/k4_contact_equal_rate_affine_palettes/IntegerMesh.lean
import Submission.Obl.k4_contact_fine_labels_from_coarse_cover.ModelScales
import Submission.Obl.k4_profile_density_bounds.Asymptotics

namespace Submission.Obl.k4_contact_fine_labels_from_coarse_cover

open Filter

/-- Reciprocal integer meshes respect time boundaries while keeping the
prescribed real-exponent spatial resolution. -/
theorem exists_integer_mesh {N s : ℝ} (hN : 1 ≤ N) (hs : 0 ≤ s) :
    ∃ M : ℕ, 0 < M ∧ N ^ (40 * s) ≤ (M : ℝ) ∧
      (M : ℝ) ≤ 2 * N ^ (40 * s) ∧ (M : ℝ)⁻¹ ≤ N ^ (-40 * s) := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hA : 1 ≤ N ^ (40 * s) := Real.one_le_rpow hN (by linarith)
  have hA0 : 0 < N ^ (40 * s) := Real.rpow_pos_of_pos hN0 _
  let M : ℕ := ⌈N ^ (40 * s)⌉₊
  have hlo : N ^ (40 * s) ≤ (M : ℝ) := Nat.le_ceil _
  have hM : 0 < M := by exact_mod_cast (zero_lt_one.trans_le (hA.trans hlo))
  have hhi : (M : ℝ) ≤ 2 * N ^ (40 * s) := by
    have h := (Nat.ceil_lt_add_one hA0.le).le
    change (M : ℝ) ≤ N ^ (40 * s) + 1 at h
    linarith
  refine ⟨M, hM, hlo, hhi, ?_⟩
  have h := one_div_le_one_div_of_le hA0 hlo
  simpa only [one_div, show -40 * s = -(40 * s) by ring, Real.rpow_neg hN0.le] using h

namespace Model

variable {α : Type*} [MeasurableSpace α] (p : Model α)

/-- The original fine mesh resolves the time-normalized occupied mesh,
uniformly over all labels at the fixed shallow depth. -/
theorem eventually_time_mesh_resolves (hp : p.Valid) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k in atTop, ∀ q : ℝ, 0 < q → (p.K k)⁻¹ * p.N k ^ (-p.κ * s) ≤ q →
      ∀ M : ℕ, 0 < M → (M : ℝ) ≤ 2 * p.N k ^ (40 * s) →
      p.N k ^ (-100 * s) / q ≤ (M : ℝ)⁻¹ := by
  have hsmall := Submission.Obl.k4_profile_density_bounds.eventually_subpower_mul_rpow_lt
    (fun k => (by linarith [hp.N_ge k] : 1 ≤ p.N k)) hp.N_lim hp.K_ge hp.K_sub 1
    (show -59 * s < 0 by linarith) (show (0 : ℝ) ≤ 2 by norm_num)
  filter_upwards [hsmall] with k hk
  simp only [pow_one, Real.rpow_zero] at hk
  intro q hq hql M hM hMhi
  have hN := Valid.N_pos p hp k
  have hK := Valid.K_pos p hp k
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hbase : 0 < (p.K k)⁻¹ * p.N k ^ (-p.κ * s) := by positivity
  have hinv : ((p.K k)⁻¹ * p.N k ^ (-p.κ * s))⁻¹ =
      p.K k * p.N k ^ (p.κ * s) := by
    rw [mul_inv_rev, inv_inv, show -p.κ * s = -(p.κ * s) by ring,
      Real.rpow_neg hN.le, inv_inv]
    ring
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hMpos).mpr
  calc
    _ ≤ (p.N k ^ (-100 * s) / q) * (2 * p.N k ^ (40 * s)) :=
      mul_le_mul_of_nonneg_left hMhi (by positivity)
    _ ≤ (p.N k ^ (-100 * s) / ((p.K k)⁻¹ * p.N k ^ (-p.κ * s))) *
        (2 * p.N k ^ (40 * s)) := by gcongr
    _ = 2 * p.K k * (p.N k ^ (-100 * s) * p.N k ^ (p.κ * s) *
        p.N k ^ (40 * s)) := by rw [div_eq_mul_inv, hinv]; ring
    _ = 2 * p.K k * p.N k ^ ((-60 + p.κ) * s) := by
      rw [← Real.rpow_add hN, ← Real.rpow_add hN]
      congr 2
      ring
    _ ≤ 2 * p.K k * p.N k ^ (-59 * s) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [hp.N_ge k])
      nlinarith [hp.κ_le_one]
    _ ≤ 1 := hk.le

end Model
end Submission.Obl.k4_contact_fine_labels_from_coarse_cover
