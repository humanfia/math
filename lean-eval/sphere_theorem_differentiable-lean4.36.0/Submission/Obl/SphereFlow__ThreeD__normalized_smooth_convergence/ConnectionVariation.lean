import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.EnergyEstimates
import Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime.Bianchi

/-!
# Variation of the metric connection

Differentiating metric compatibility and using torsion freeness gives the
variation of the connection directly in covariant form. This proof uses only
commuting space and time derivations and the metric flow equation.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι : Type*} [Fintype ι]

/-- The covariant derivative of a covariant two-tensor in components. -/
def covDerivativeTwo (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (U : ι → ι → R) (m i j : ι) : R :=
  d m (U i j) - (∑ k, Γ k m i * U k j) - ∑ k, Γ k m j * U i k

theorem covDerivativeTwo_eq (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (U : ι → ι → R) (m i j : ι) :
    covDerivativeTwo d Γ U m i j =
      bundleD d (covTwoConnection Γ) m (Function.uncurry U) (i,j) :=
  (covTwo_derivative d Γ m U i j).symm

theorem covDerivativeTwo_symm (d : ι → Derivation ℝ R R) (Γ : ι → ι → ι → R)
    (U : ι → ι → R) (hU : ∀ i j, U i j = U j i) (m i j : ι) :
    covDerivativeTwo d Γ U m i j = covDerivativeTwo d Γ U m j i := by
  have h1 : ∑ k, Γ k m i * U k j = ∑ k, Γ k m i * U j k :=
    sum_congr rfl fun k _ => by rw [hU k j]
  have h2 : ∑ k, Γ k m j * U i k = ∑ k, Γ k m j * U k i :=
    sum_congr rfl fun k _ => by rw [hU i k]
  simp only [covDerivativeTwo, hU i j, h1, h2]
  ring

/-- The time derivative of metric compatibility, written using the covariant
derivative of the metric variation. -/
theorem differentiated_metric_compatibility
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g Rc : ι → ι → R) (Γ : ι → ι → ι → R)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j) (m i j : ι) :
    -2 * covDerivativeTwo d Γ Rc m i j =
      ∑ k, (dt (Γ k m i) * g k j + g i k * dt (Γ k m j)) := by
  have hh := congrArg dt (hmet m i j)
  have htwo : d m (2:R) = 0 := by simpa using (d m).map_natCast 2
  simp only [hdt, hflow, map_sum, map_add, Derivation.leibniz, smul_eq_mul,
    map_neg, htwo, mul_zero, add_zero, neg_mul, mul_neg,
    mul_add, add_mul, sum_add_distrib, sum_neg_distrib] at hh
  simp only [covDerivativeTwo, sum_add_distrib]
  have h1 : ∑ k, Γ k m i * (2 * Rc k j) = 2 * ∑ k, Γ k m i * Rc k j := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have h2 : ∑ k, Γ k m j * (2 * Rc i k) = 2 * ∑ k, Γ k m j * Rc i k := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  rw [h1, h2] at hh
  simp only [mul_comm (g _ _)] at hh ⊢
  linear_combination hh

open Classical in
/-- The variation of a torsion-free metric connection under `g' = -2 Rc`. -/
theorem connection_variation [DecidableEq ι]
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : ι → ι → R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j) (q i j : ι) :
    dt (Γ q i j) = -∑ l, P q l *
      (covDerivativeTwo d Γ Rc i j l + covDerivativeTwo d Γ Rc j i l -
        covDerivativeTwo d Γ Rc l i j) := by
  have hV (k i j : ι) : dt (Γ k i j) = dt (Γ k j i) := congrArg dt (hΓ k i j)
  have hl (l : ι) : ∑ k, dt (Γ k i j) * g k l =
      -(covDerivativeTwo d Γ Rc i j l + covDerivativeTwo d Γ Rc j i l -
        covDerivativeTwo d Γ Rc l i j) := by
    have h1 := differentiated_metric_compatibility d dt hdt g Rc Γ hmet hflow i j l
    have h2 := differentiated_metric_compatibility d dt hdt g Rc Γ hmet hflow j i l
    have h3 := differentiated_metric_compatibility d dt hdt g Rc Γ hmet hflow l i j
    simp only [sum_add_distrib, hV _ j i, hV _ l i, hV _ l j, hg j, hg i] at h1 h2 h3
    simp only [mul_comm (g _ _)] at h1 h2 h3
    have he : (2:ℝ) • ((∑ k, dt (Γ k i j) * g k l) +
      (covDerivativeTwo d Γ Rc i j l + covDerivativeTwo d Γ Rc j i l -
        covDerivativeTwo d Γ Rc l i j)) = 0 := by
      rw [two_smul, ← two_mul]
      linear_combination -h1 - h2 + h3
    have hz := (smul_eq_zero.mp he).resolve_left (by norm_num : (2:ℝ) ≠ 0)
    linear_combination hz
  have hinv : ∑ l, P q l * (∑ k, dt (Γ k i j) * g k l) = dt (Γ q i j) := by
    simp only [mul_sum]
    rw [sum_comm]
    have he (k : ι) : ∑ l, P q l * (dt (Γ k i j) * g k l) =
        (∑ l, P q l * g l k) * dt (Γ k i j) := by
      rw [sum_mul]
      exact sum_congr rfl fun l _ => by rw [hg k l]; ring
    simp only [he, hPg, ite_mul, one_mul, zero_mul]
    simp
  rw [← hinv]
  simp only [hl, mul_neg, sum_neg_distrib]

open Classical in
/-- Differentiating the inverse relation gives the inverse metric variation. -/
theorem inverse_metric_variation [DecidableEq ι] (dt : Derivation ℝ R R)
    (g P Rc : ι → ι → R)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j) (i j : ι) :
    dt (P i j) = 2 * ∑ a, ∑ b, P i a * Rc a b * P b j := by
  have hh (a : ι) : ∑ b, (g a b * dt (P b j) - 2 * Rc a b * P b j) = 0 := by
    have h := congrArg dt (hgP a j)
    have hz : dt (if a = j then (1:R) else 0) = 0 := by split_ifs <;> simp
    rw [hz, map_sum] at h
    calc
      _ = ∑ b, dt (g a b * P b j) := by
        refine sum_congr rfl fun b _ => ?_
        rw [Derivation.leibniz, hflow]
        simp only [smul_eq_mul]
        ring
      _ = 0 := h
  have hcancel : ∑ a, ∑ b, P i a * g a b * dt (P b j) = dt (P i j) := by
    rw [sum_comm]
    simp only [← sum_mul, hPg, ite_mul, one_mul, zero_mul]
    simp
  have he : (∑ a, ∑ b, P i a * g a b * dt (P b j)) -
      2 * (∑ a, ∑ b, P i a * Rc a b * P b j) = 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    calc
      _ = P i a * ∑ b, (g a b * dt (P b j) - 2 * Rc a b * P b j) := by
        rw [mul_sum]
        exact sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hh, mul_zero]
  rw [hcancel] at he
  exact sub_eq_zero.mp he

open Classical in
/-- In an orthonormal basis the inverse metric variation is twice Ricci. -/
theorem inverse_metric_variation_at [DecidableEq ι] (dt : Derivation ℝ R R)
    (g P Rc : ι → ι → R)
    (hgP : ∀ i j, ∑ k, g i k * P k j = if i = j then 1 else 0)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (i j : ι) :
    φ (dt (P i j)) = 2 * φ (Rc i j) := by
  have hh := congrArg φ (inverse_metric_variation dt g P Rc hgP hPg hflow i j)
  simpa [hP, ite_mul, mul_ite, map_ofNat] using hh

open Classical in
/-- Pointwise covariant form of the connection variation. -/
theorem connection_variation_at [DecidableEq ι]
    (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (g P Rc : ι → ι → R) (hg : ∀ i j, g i j = g j i)
    (hPg : ∀ i j, ∑ k, P i k * g k j = if i = j then 1 else 0)
    (Γ : ι → ι → ι → R) (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (hmet : ∀ m i j, d m (g i j) = ∑ k, (Γ k m i * g k j + g i k * Γ k m j))
    (hflow : ∀ i j, dt (g i j) = -2 * Rc i j)
    (φ : R →ₐ[ℝ] ℝ) (hP : ∀ i j, φ (P i j) = if i = j then 1 else 0) (q i j : ι) :
    φ (dt (Γ q i j)) =
      -(φ (covDerivativeTwo d Γ Rc i j q) + φ (covDerivativeTwo d Γ Rc j i q) -
        φ (covDerivativeTwo d Γ Rc q i j)) := by
  have hh := congrArg φ (connection_variation d dt hdt g P Rc hg hPg Γ hΓ hmet hflow q i j)
  simpa [hP, ite_mul] using hh

open Classical in
/-- The induced two-tensor connection has two connection-variation terms. -/
theorem abs_covTwo_time_variation_le (dt : Derivation ℝ R R)
    (φ : R →ₐ[ℝ] ℝ) (Γ : ι → ι → ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hΓ : ∀ k i j, |φ (dt (Γ k i j))| ≤ B) (m : ι) (p q : ι × ι) :
    |φ (dt (covTwoConnection Γ m p q))| ≤ 2*B := by
  have hp : |φ (dt (if p.1 = q.1 then -Γ q.2 m p.2 else 0))| ≤ B := by
    split_ifs <;> simp only [map_neg, abs_neg, map_zero, abs_zero]
    · exact hΓ _ _ _
    · exact hB
  have hq : |φ (dt (if p.2 = q.2 then Γ q.1 m p.1 else 0))| ≤ B := by
    split_ifs
    · exact hΓ _ _ _
    · simpa using hB
  change |φ (dt ((if p.1 = q.1 then -Γ q.2 m p.2 else 0) -
    (if p.2 = q.2 then Γ q.1 m p.1 else 0)))| ≤ 2*B
  rw [map_sub, map_sub]
  exact (abs_sub _ _).trans ((add_le_add hp hq).trans_eq (by ring))

open Classical in
/-- The two-tensor curvature contains two copies of the base curvature. -/
theorem abs_covTwo_curvature_le (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (φ : R →ₐ[ℝ] ℝ) (Γ : ι → ι → ι → R) {B : ℝ} (hB : 0 ≤ B)
    (hRm : ∀ k i j l, |φ (baseCurvature d Γ k i j l)| ≤ B)
    (i j : ι) (p q : ι × ι) :
    |φ (bundleCurvature d (covTwoConnection Γ) i j p q)| ≤ 2*B := by
  rw [covTwoConnection, bundleCurvature_prolonged d hd, cotangent_curvature]
  have hp : |φ (if p.1 = q.1 then -baseCurvature d Γ q.2 i j p.2 else 0)| ≤ B := by
    split_ifs <;> simp only [map_neg, abs_neg, map_zero, abs_zero]
    · exact hRm _ _ _ _
    · exact hB
  have hq : |φ (if p.2 = q.2 then baseCurvature d Γ q.1 i j p.1 else 0)| ≤ B := by
    split_ifs
    · exact hRm _ _ _ _
    · simpa using hB
  rw [map_sub]
  exact (abs_sub _ _).trans ((add_le_add hp hq).trans_eq (by ring))

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
