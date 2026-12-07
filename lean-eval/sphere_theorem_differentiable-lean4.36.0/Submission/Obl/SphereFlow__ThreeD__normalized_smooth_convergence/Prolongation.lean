import Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence.GradientCommutation

/-!
# Adding a covariant tensor index

The matrix connection and metric on a tensor's covariant derivative are the
tensor products of the original connection/metric with the cotangent ones.
These identities permit repeated use of the same bundle norm calculus.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

set_option linter.unusedSectionVars false

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

open Classical in
/-- Adding one covariant index to a matrix connection. -/
noncomputable def prolongedConnection (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i : ι) (p q : ι × κ) : R :=
  (if p.1 = q.1 then A i p.2 q.2 else 0) - (if p.2 = q.2 then Γ q.1 i p.1 else 0)

/-- The metric on a bundle-valued one-form. -/
def prolongedMetric (P : ι → ι → R) (G : κ → κ → R) (p q : ι × κ) : R :=
  P p.1 q.1 * G p.2 q.2

theorem bundleD_prolonged (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (i : ι)
    (B : ι → κ → R) (j : ι) (a : κ) :
    bundleD d (prolongedConnection A Γ) i (Function.uncurry B) (j, a) =
      bundleD1 d A Γ i B j a := by
  classical
  simp only [bundleD, bundleD1, prolongedConnection, Function.uncurry,
    Fintype.sum_prod_type, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    sub_mul, ite_mul, zero_mul, sum_sub_distrib]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  ring

theorem bundleD_prolonged_eq (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (i : ι) (B : ι → κ → R) :
    bundleD d (prolongedConnection A Γ) i (Function.uncurry B) =
      Function.uncurry (bundleD1 d A Γ i B) := by
  funext ⟨j, a⟩
  exact bundleD_prolonged d A Γ i B j a

theorem bundleLap_prolonged (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (B : ι → κ → R) (j : ι) (a : κ) :
    bundleLap d (prolongedConnection A Γ) Γ P (Function.uncurry B) (j, a) =
      bundleLap1 d A Γ P B j a := by
  simp only [bundleLap, bundleLap1, bundleD_prolonged_eq, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.uncurry,
    bundleD2_of_derivative]

theorem prolongedMetric_symm (P : ι → ι → R) (hP : ∀ i j, P i j = P j i)
    (G : κ → κ → R) (hG : ∀ a b, G a b = G b a) (p q : ι × κ) :
    prolongedMetric P G p q = prolongedMetric P G q p := by
  simp only [prolongedMetric, hP p.1 q.1, hG p.2 q.2]

/-- Metric compatibility is preserved by adding a covariant index. -/
theorem prolongedMetric_compatible (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (G : κ → κ → R)
    (hG : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b))
    (m : ι) (p q : ι × κ) :
    d m (prolongedMetric P G p q) =
      ∑ r, (prolongedConnection A Γ m r p * prolongedMetric P G r q +
        prolongedMetric P G p r * prolongedConnection A Γ m r q) := by
  classical
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  simp only [prolongedMetric, prolongedConnection, Derivation.leibniz, smul_eq_mul,
    hP, hG, Fintype.sum_prod_type, sum_add_distrib, mul_add, mul_sub,
    sub_mul, ite_mul, mul_ite, zero_mul, mul_zero, sum_sub_distrib]
  simp only [sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  simp only [mul_sum, mul_add, mul_neg]
  simp only [mul_left_comm, mul_comm]
  ring

/-- The prolonged norm is the contraction of the one-form's component pairings. -/
theorem bundlePair_prolonged (P : ι → ι → R) (G : κ → κ → R)
    (B C : ι → κ → R) :
    bundlePair (prolongedMetric P G) (Function.uncurry B) (Function.uncurry C) =
      ∑ i, ∑ j, P i j * bundlePair G (B i) (C j) := by
  simp only [bundlePair, prolongedMetric, Fintype.sum_prod_type,
    Function.uncurry, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

theorem prolongedMetric_variation_pair (dt : Derivation ℝ R R)
    (P : ι → ι → R) (G : κ → κ → R) (B C : ι → κ → R) :
    bundlePair (fun p q => dt (prolongedMetric P G p q))
        (Function.uncurry B) (Function.uncurry C) =
      (∑ i, ∑ j, dt (P i j) * bundlePair G (B i) (C j)) +
        ∑ i, ∑ j, P i j * bundlePair (fun a b => dt (G a b)) (B i) (C j) := by
  simp only [bundlePair, prolongedMetric, Fintype.sum_prod_type, Function.uncurry,
    Derivation.leibniz, smul_eq_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => by ring

/-- Squared-norm evolution for a bundle-valued one-form, with all terms written
as contractions in the original fibre metric. -/
theorem oneFormNorm_evolution (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hPs : ∀ i j, P i j = P j i)
    (hPd : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (G : κ → κ → R) (hGs : ∀ a b, G a b = G b a)
    (hGd : ∀ m a b, d m (G a b) = ∑ c, (A m c a * G c b + G a c * A m c b))
    (B J : ι → κ → R)
    (hflow : ∀ i a, dt (B i a) - bundleLap1 d A Γ P B i a = J i a) :
    dt (∑ i, ∑ j, P i j * bundlePair G (B i) (B j)) -
        scalarLap d Γ P (∑ i, ∑ j, P i j * bundlePair G (B i) (B j)) =
      2 * (∑ i, ∑ j, P i j * bundlePair G (J i) (B j)) +
        (∑ i, ∑ j, dt (P i j) * bundlePair G (B i) (B j)) +
        (∑ i, ∑ j, P i j * bundlePair (fun a b => dt (G a b)) (B i) (B j)) -
      2 * ∑ k, ∑ l, P k l *
        (∑ i, ∑ j, P i j * bundlePair G (bundleD1 d A Γ k B i) (bundleD1 d A Γ l B j)) := by
  have h := bundleNorm_evolution d dt (prolongedConnection A Γ) Γ P hPs
    (prolongedMetric P G) (prolongedMetric_symm P hPs G hGs)
    (prolongedMetric_compatible d A Γ P hPd G hGd) (Function.uncurry B)
  have hJ : (fun a => dt (Function.uncurry B a)) -
      bundleLap d (prolongedConnection A Γ) Γ P (Function.uncurry B) = Function.uncurry J := by
    funext ⟨i, a⟩
    exact (congrArg (dt (B i a) - ·) (bundleLap_prolonged d A Γ P B i a)).trans (hflow i a)
  rw [hJ, prolongedMetric_variation_pair] at h
  simp only [bundleD_prolonged_eq, bundlePair_prolonged] at h
  linear_combination h

open Classical in
/-- Curvature of the prolonged connection acts on the old indices and the new
covariant index separately. -/
theorem bundleCurvature_prolonged (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R)
    (i j : ι) (p q : ι × κ) :
    bundleCurvature d (prolongedConnection A Γ) i j p q =
      (if p.1 = q.1 then bundleCurvature d A i j p.2 q.2 else 0) -
        (if p.2 = q.2 then baseCurvature d Γ q.1 i j p.1 else 0) := by
  let B : ι → κ → R := fun k a => if k = q.1 then if a = q.2 then 1 else 0 else 0
  have h1 := bundleD_commutator d hd (prolongedConnection A Γ) i j (Function.uncurry B) p
  rw [bundleD_prolonged_eq, bundleD_prolonged_eq,
    bundleD_prolonged_eq, bundleD_prolonged_eq] at h1
  have h2 := bundleD1_commutator d hd A Γ i j p.1 B p.2
  simp only [Function.uncurry] at h1
  have h := h1.symm.trans h2
  simpa [B, Fintype.sum_prod_type, mul_ite] using h

/-- Matrix connection on covectors. -/
def cotangentConnection (Γ : ι → ι → ι → R) (m a b : ι) : R := -Γ b m a

theorem cotangentMetric_compatible (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hPd : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (m i j : ι) :
    d m (P i j) = ∑ k,
      (cotangentConnection Γ m k i * P k j + P i k * cotangentConnection Γ m k j) := by
  rw [hPd, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by simp only [cotangentConnection]; ring

theorem cotangent_curvature (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (i j a b : ι) :
    bundleCurvature d (cotangentConnection Γ) i j a b = -baseCurvature d Γ b i j a := by
  simp only [bundleCurvature, cotangentConnection, baseCurvature, map_neg]
  have h : ∑ c, (-Γ c i a * -Γ b j c - -Γ c j a * -Γ b i c) =
      -(∑ c, (Γ b i c * Γ c j a - Γ b j c * Γ c i a)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun c _ => by ring
  rw [h]
  ring

/-- Connection on covariant two-tensors, such as Ricci and its tracefree part. -/
noncomputable def covTwoConnection (Γ : ι → ι → ι → R) : ι → (ι × ι) → (ι × ι) → R :=
  prolongedConnection (cotangentConnection Γ) Γ

theorem covTwoMetric_compatible (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hPd : ∀ m i j, d m (P i j) =
      -∑ k, (P k j * Γ i m k + P i k * Γ j m k))
    (m : ι) (p q : ι × ι) :
    d m (prolongedMetric P P p q) =
      ∑ r, (covTwoConnection Γ m r p * prolongedMetric P P r q +
        prolongedMetric P P p r * covTwoConnection Γ m r q) :=
  prolongedMetric_compatible d (cotangentConnection Γ) Γ P hPd P
    (cotangentMetric_compatible d Γ P hPd) m p q

theorem covTwo_derivative (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (m : ι) (U : ι → ι → R) (i j : ι) :
    bundleD d (covTwoConnection Γ) m (Function.uncurry U) (i, j) =
      d m (U i j) - (∑ k, Γ k m i * U k j) - ∑ k, Γ k m j * U i k := by
  rw [covTwoConnection, bundleD_prolonged]
  simp only [bundleD1, bundleD, cotangentConnection, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, neg_mul, sum_neg_distrib]
  ring

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
