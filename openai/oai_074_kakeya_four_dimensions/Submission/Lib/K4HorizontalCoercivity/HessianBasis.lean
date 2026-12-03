/-
Adapted from: here:o107
Written in this tree by x0353, commits b38e8db through 29b5a36.
-/
import Mathlib

/-! Change from the horizontal frame to ordinary coordinate Hessians. -/

namespace Submission.Lib.K4HorizontalCoercivity

noncomputable section

open scoped BigOperators

def horizontalBasis (t z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, -z], ![0, 1, t], ![0, 0, 2]]

def horizontalBasisCoeffs (t z : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![1, 0, z / 2], ![0, 1, -t / 2], ![0, 0, 1 / 2]]

theorem horizontalBasis_reconstruct (t z : ℝ) (i : Fin 3) :
    Pi.single i (1 : ℝ) = ∑ j : Fin 3, horizontalBasisCoeffs t z i j • horizontalBasis t z j := by
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [horizontalBasisCoeffs, horizontalBasis, Fin.sum_univ_three]

theorem horizontalBasis_coeffs_bound (t z K : ℝ) (hK : 1 ≤ K)
    (ht : |t| ≤ K) (hz : |z| ≤ K) (i : Fin 3) :
    (∑ j : Fin 3, |horizontalBasisCoeffs t z i j|) ≤ 2 * K := by
  fin_cases i <;> simp [horizontalBasisCoeffs, Fin.sum_univ_three, abs_div] <;> linarith

theorem bilinear_sum_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (v : ι → V) (w : κ → V) (a : ι → ℝ) (b : κ → ℝ)
    (E : ℝ) (h : ∀ i j, |B (v i) (w j)| ≤ E) :
    |B (∑ i, a i • v i) (∑ j, b j • w j)| ≤
      (∑ i, |a i|) * (∑ j, |b j|) * E := by
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  calc
    |∑ j, b j * ∑ i, a i * B (v i) (w j)|
        = |∑ i, ∑ j, a i * b j * B (v i) (w j)| := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
    _ ≤ ∑ i, |∑ j, a i * b j * B (v i) (w j)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i * b j * B (v i) (w j)| :=
      Finset.sum_le_sum fun _ _ =>
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |a i| * |b j| * E := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      gcongr
      exact h i j
    _ = (∑ i, |a i|) * (∑ j, |b j|) * E := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- A horizontal-frame bound gives a polynomial bound on every ordinary Hessian entry. -/
theorem horizontalBasis_hessian_bound
    (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ)
    (t z K E : ℝ) (hK : 1 ≤ K) (hE : 0 ≤ E) (ht : |t| ≤ K) (hz : |z| ≤ K)
    (h : ∀ i j, |B (horizontalBasis t z i) (horizontalBasis t z j)| ≤ E)
    (i j : Fin 3) :
    |B (Pi.single i 1) (Pi.single j 1)| ≤ 4 * K ^ 2 * E := by
  rw [horizontalBasis_reconstruct t z i, horizontalBasis_reconstruct t z j]
  refine (bilinear_sum_bound B _ _ _ _ E h).trans ?_
  calc
    _ ≤ (2 * K) * (2 * K) * E := by
      gcongr
      · exact horizontalBasis_coeffs_bound t z K hK ht hz i
      · exact horizontalBasis_coeffs_bound t z K hK ht hz j
    _ = _ := by ring

/-- In three coordinates an entrywise bilinear-form bound controls its operator norm. -/
theorem norm_bilinear_of_entries
    (B : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i j : Fin 3, |B (Pi.single i 1) (Pi.single j 1)| ≤ C) :
    ‖B‖ ≤ 9 * C := by
  have hrepr (u : Fin 3 → ℝ) : u = ∑ i : Fin 3, u i • Pi.single i (1 : ℝ) := by
    ext i
    simp [Pi.smul_apply, Pi.single_apply]
  have hsum (u : Fin 3 → ℝ) : (∑ i : Fin 3, |u i|) ≤ 3 * ‖u‖ := by
    calc
      _ ≤ ∑ _ : Fin 3, ‖u‖ := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm u i
      _ = _ := by simp
  apply B.opNorm_le_bound (by positivity)
  intro u
  apply (B u).opNorm_le_bound (by positivity)
  intro v
  calc
    ‖B u v‖ = |B u v| := Real.norm_eq_abs _
    _ ≤ (∑ i : Fin 3, |u i|) * (∑ i : Fin 3, |v i|) * C := by
      conv_lhs => rw [hrepr u, hrepr v]
      exact bilinear_sum_bound B _ _ u v C h
    _ ≤ (3 * ‖u‖) * (3 * ‖v‖) * C := by gcongr <;> exact hsum _
    _ = (9 * C * ‖u‖) * ‖v‖ := by ring

end

end Submission.Lib.K4HorizontalCoercivity
