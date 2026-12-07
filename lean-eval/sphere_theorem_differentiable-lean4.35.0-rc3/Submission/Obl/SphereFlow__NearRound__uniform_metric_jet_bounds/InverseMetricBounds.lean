/- Adapted from the same proof tree, o084/x0245 at f32046e90a3ff8a7d45f4e1f0b86209debe219ba. -/
import Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds.TensorNormBounds

/-! Inverse metric coefficient bounds from uniform positivity. -/

open Finset

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

lemma inverse_entries_le_of_quadratic_lower {n : ℕ}
    (G P : Fin n → Fin n → ℝ)
    (hGP : ∀ i j, ∑ l, G i l * P l j = if i = j then 1 else 0)
    {μ : ℝ} (hμ : 0 < μ)
    (hlower : ∀ v : Fin n → ℝ, μ*(∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * G i j * v j) :
    ∀ i j, |P i j| ≤ μ⁻¹ := by
  classical
  have hcol (j : Fin n) : μ*(∑ i, (P i j)^2) ≤ P j j := by
    have hh := hlower (fun i => P i j)
    have he : (∑ i, ∑ l, P i j * G i l * P l j) = P j j := by
      calc
        _ = ∑ i, P i j * (∑ l, G i l * P l j) := by
          simp only [Finset.mul_sum, mul_assoc]
        _ = _ := by simp only [hGP, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
    rwa [he] at hh
  have hdiag (j : Fin n) : μ * P j j ≤ 1 := by
    have hs : (P j j)^2 ≤ ∑ i, (P i j)^2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (P i j)) (Finset.mem_univ j)
    have hh := (mul_le_mul_of_nonneg_left hs hμ.le).trans (hcol j)
    have hm := mul_le_mul_of_nonneg_left hh hμ.le
    nlinarith [sq_nonneg (μ*P j j-1)]
  intro i j
  have hs : (P i j)^2 ≤ ∑ l, (P l j)^2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (P l j)) (Finset.mem_univ i)
  have hh := (mul_le_mul_of_nonneg_left hs hμ.le).trans (hcol j)
  have hm := (mul_le_mul_of_nonneg_left hh hμ.le).trans (hdiag j)
  have habs : |μ * P i j| ≤ 1 := abs_le_of_sq_le_sq (by nlinarith only [hm]) zero_le_one
  rw [abs_mul, abs_of_pos hμ] at habs
  rw [← one_div, le_div_iff₀ hμ]
  simpa only [mul_comm] using habs


open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma inverse_gram_entries_le_of_comparison {n : ℕ} (hn : Module.finrank ℝ E = n) (hn0 : 0 < n)
    (b : Module.Basis (Fin n) ℝ E) (G H : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hGs : ∀ v w, G v w = G w v) (hGp : ∀ v, v ≠ 0 → 0 < G v v)
    (hHs : ∀ v w, H v w = H w v) (hHp : ∀ v, v ≠ 0 → 0 < H v v)
    {μ D : ℝ} (hμ : 0 < μ) (hD : 0 < D)
    (hcomp : ∀ v, μ * H v v ≤ G v v)
    (hdiag : ∀ i, (Matrix.of fun a c => H (b a) (b c))⁻¹ i i ≤ D) :
    ∀ i j, |(Matrix.of fun a c => G (b a) (b c))⁻¹ i j| ≤ (n:ℝ)*D/μ := by
  classical
  let Q := Matrix.of fun a c => G (b a) (b c)
  have hQ : Q.PosDef := gram_posDef b G hGs hGp
  have hQP : ∀ i j, ∑ l, Q i l * Q⁻¹ l j = if i = j then 1 else 0 := by
    intro i j
    have hh := congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i j)
      (Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ.det_pos.ne'))
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hh
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hND : 0 < (n:ℝ)*D := mul_pos hnR hD
  have hlow (a : Fin n → ℝ) : (μ/((n:ℝ)*D))*(∑ i, (a i)^2) ≤
      ∑ i, ∑ j, a i * Q i j * a j := by
    let w := b.equivFun.symm a
    have hw (i : Fin n) : b.repr w i = a i := congrFun (b.equivFun.apply_symm_apply a) i
    have hH0 : 0 ≤ H w w := by
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact (hHp w hw0).le
    have hcoord (i : Fin n) : (a i)^2 ≤ D * H w w := by
      rw [← hw i]
      exact (basis_coordinate_sq_le hn b H hHs hHp i w).trans
        (mul_le_mul_of_nonneg_right (hdiag i) hH0)
    have hs : (∑ i, (a i)^2) ≤ ((n:ℝ)*D)*H w w := by
      have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_assoc] using hh
    have hew : (∑ i, a i • b i) = w := by
      simpa only [hw] using b.sum_repr w
    have hww : G w w = ∑ i, ∑ j, a i * Q i j * a j := by
      conv_lhs => rw [← hew]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [Q, Matrix.of_apply]
      rw [hGs (b j) (b i)]
      ring
    calc
      _ ≤ (μ/((n:ℝ)*D))*(((n:ℝ)*D)*H w w) :=
        mul_le_mul_of_nonneg_left hs (div_nonneg hμ.le hND.le)
      _ = μ*H w w := by field_simp
      _ ≤ G w w := hcomp w
      _ = _ := hww
  have hh := inverse_entries_le_of_quadratic_lower Q (fun i j => Q⁻¹ i j) hQP
    (div_pos hμ hND) hlow
  simpa only [inv_div] using hh

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
