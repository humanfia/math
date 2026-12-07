import Mathlib

/-!
# Covariant derivative and norm calculus in a differential ring

The fibre index is arbitrary and finite, so this calculus applies to tensor
bundles of every rank. The connection acts by matrices on the fibre index.
-/

namespace Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence

open Finset

set_option linter.unusedSectionVars false

section Connection

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A connection acting on an array of components. -/
noncomputable def bundleD (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (i : ι) (u : κ → R) : κ → R := fun a =>
  d i (u a) + ∑ b, A i a b * u b

/-- Curvature of the matrix connection. -/
noncomputable def bundleCurvature (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (i j : ι) (a b : κ) : R :=
  d i (A j a b) - d j (A i a b) +
    ∑ c, (A i a c * A j c b - A j a c * A i c b)

lemma bundleD_add (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (i : ι) (u v : κ → R) : bundleD d A i (u + v) = bundleD d A i u + bundleD d A i v := by
  ext a
  simp [bundleD, mul_add, sum_add_distrib, add_add_add_comm]

lemma bundleD_sub (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (i : ι) (u v : κ → R) : bundleD d A i (u - v) = bundleD d A i u - bundleD d A i v := by
  ext a
  simp only [bundleD, Pi.sub_apply, map_sub, mul_sub, sum_sub_distrib]
  ring

lemma bundleD_sum {η : Type*} (s : Finset η) (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (i : ι) (u : η → κ → R) :
    bundleD d A i (∑ j ∈ s, u j) = ∑ j ∈ s, bundleD d A i (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext a; simp [bundleD]
  | @insert j s hj ih => simp [hj, bundleD_add, ih]

lemma bundleD_smul (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (i : ι) (f : R) (u : κ → R) :
    bundleD d A i (f • u) = (d i f) • u + f • bundleD d A i u := by
  ext a
  simp only [bundleD, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
    Pi.add_apply, mul_add, mul_sum]
  have h : ∑ b, A i a b * (f * u b) = ∑ b, f * (A i a b * u b) :=
    sum_congr rfl fun b _ => by ring
  rw [h]
  ring

/-- Commuting coordinate derivations produce the curvature commutator. -/
theorem bundleD_commutator (d : ι → Derivation ℝ R R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (A : ι → κ → κ → R) (i j : ι) (u : κ → R) (a : κ) :
    bundleD d A i (bundleD d A j u) a - bundleD d A j (bundleD d A i u) a =
      ∑ b, bundleCurvature d A i j a b * u b := by
  have hswap (k l : ι) :
      ∑ b, ∑ c, A k a b * (A l b c * u c) =
        ∑ b, ∑ c, A k a c * A l c b * u b := by
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  simp only [bundleD, bundleCurvature, map_add, map_sum, Derivation.leibniz,
    smul_eq_mul, mul_add, mul_sum, add_mul, sub_mul, sum_mul,
    sum_add_distrib, sum_sub_distrib, hd i j]
  rw [hswap i j, hswap j i]
  have hmul (k l : ι) :
      ∑ b, u b * d k (A l a b) = ∑ b, d k (A l a b) * u b :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [hmul i j, hmul j i]
  ring

/-- Time differentiation of a covariant derivative includes connection variation. -/
theorem bundleD_time_derivative (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (A : ι → κ → κ → R) (i : ι) (u : κ → R) (a : κ) :
    dt (bundleD d A i u a) =
      bundleD d A i (fun b => dt (u b)) a + ∑ b, dt (A i a b) * u b := by
  simp only [bundleD, map_add, map_sum, Derivation.leibniz, smul_eq_mul, hdt,
    sum_add_distrib]
  have h : ∑ b, u b * dt (A i a b) = ∑ b, dt (A i a b) * u b :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [h]
  ring

end Connection

section Pairing

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A component expression for a bundle pairing. -/
def bundlePair (G : κ → κ → R) (u v : κ → R) : R := ∑ a, ∑ b, G a b * u a * v b

lemma bundlePair_symm (G : κ → κ → R) (hG : ∀ a b, G a b = G b a) (u v : κ → R) :
    bundlePair G u v = bundlePair G v u := by
  unfold bundlePair
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hG b a]; ring

lemma bundlePair_add_left (G : κ → κ → R) (u v w : κ → R) :
    bundlePair G (u + v) w = bundlePair G u w + bundlePair G v w := by
  simp [bundlePair, mul_add, add_mul, sum_add_distrib]

lemma bundlePair_add_right (G : κ → κ → R) (u v w : κ → R) :
    bundlePair G u (v + w) = bundlePair G u v + bundlePair G u w := by
  simp [bundlePair, mul_add, sum_add_distrib]

lemma bundlePair_sub_left (G : κ → κ → R) (u v w : κ → R) :
    bundlePair G (u - v) w = bundlePair G u w - bundlePair G v w := by
  simp [bundlePair, mul_sub, sub_mul, sum_sub_distrib]

lemma bundlePair_sub_right (G : κ → κ → R) (u v w : κ → R) :
    bundlePair G u (v - w) = bundlePair G u v - bundlePair G u w := by
  simp [bundlePair, mul_sub, sum_sub_distrib]

lemma bundlePair_smul_left (G : κ → κ → R) (f : R) (u v : κ → R) :
    bundlePair G (f • u) v = f * bundlePair G u v := by
  simp only [bundlePair, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma bundlePair_smul_right (G : κ → κ → R) (f : R) (u v : κ → R) :
    bundlePair G u (f • v) = f * bundlePair G u v := by
  simp only [bundlePair, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

lemma bundlePair_sum_left {η : Type*} (s : Finset η) (G : κ → κ → R)
    (u : η → κ → R) (v : κ → R) :
    bundlePair G (∑ i ∈ s, u i) v = ∑ i ∈ s, bundlePair G (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bundlePair]
  | @insert i s hi ih => simp [hi, bundlePair_add_left, ih]

lemma bundlePair_sum_right {η : Type*} (s : Finset η) (G : κ → κ → R)
    (u : κ → R) (v : η → κ → R) :
    bundlePair G u (∑ i ∈ s, v i) = ∑ i ∈ s, bundlePair G u (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bundlePair]
  | @insert i s hi ih => simp [hi, bundlePair_add_right, ih]

/-- Metric compatibility gives the covariant product rule. -/
theorem bundlePair_derivative (d : ι → Derivation ℝ R R) (A : ι → κ → κ → R)
    (G : κ → κ → R)
    (hmet : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (i : ι) (u v : κ → R) :
    d i (bundlePair G u v) =
      bundlePair G (bundleD d A i u) v + bundlePair G u (bundleD d A i v) := by
  have h1 : ∑ a, ∑ b, ∑ c, A i c a * G c b * u a * v b =
      ∑ a, ∑ b, ∑ c, G a b * (A i a c * u c) * v b := by
    calc
      _ = ∑ c, ∑ b, ∑ a, A i c a * G c b * u a * v b := by
        rw [sum_comm]
        simp_rw [sum_comm (f := fun a c => A i c a * G c _ * u a * v _)]
        rw [sum_comm]
      _ = _ := sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun c _ => by ring
  have h2 : ∑ a, ∑ b, ∑ c, G a c * A i c b * u a * v b =
      ∑ a, ∑ b, ∑ c, G a b * u a * (A i b c * v c) := by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  simp only [bundlePair, bundleD, map_sum, Derivation.leibniz, smul_eq_mul, hmet,
    sum_add_distrib, sum_mul, mul_sum, mul_add, add_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm] at h1 h2 ⊢
  linear_combination h1 + h2

/-- The pairing's time variation splits into the two section variations and the
metric variation. -/
theorem bundlePair_time_derivative (dt : Derivation ℝ R R)
    (G : κ → κ → R) (u v : κ → R) :
    dt (bundlePair G u v) =
      bundlePair G (fun a => dt (u a)) v + bundlePair G u (fun a => dt (v a)) +
      bundlePair (fun a b => dt (G a b)) u v := by
  simp only [bundlePair, map_sum, Derivation.leibniz, smul_eq_mul,
    ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

end Pairing

section Laplacian

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Scalar Laplacian written using coordinate derivations and Christoffel symbols. -/
noncomputable def scalarLap (d : ι → Derivation ℝ R R)
    (Γ : ι → ι → ι → R) (P : ι → ι → R) (f : R) : R :=
  ∑ i, ∑ j, P i j * (d i (d j f) - ∑ k, Γ k i j * d k f)

/-- The rough Laplacian of a section with matrix connection `A`. -/
noncomputable def bundleLap (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R) (u : κ → R) : κ → R :=
  ∑ i, ∑ j, P i j • (bundleD d A i (bundleD d A j u) - ∑ k, Γ k i j • bundleD d A k u)

/-- The covariant product rule for the rough Laplacian. -/
theorem bundlePair_laplacian (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ i j, P i j = P j i) (G : κ → κ → R)
    (hmet : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (u v : κ → R) :
    scalarLap d Γ P (bundlePair G u v) =
      bundlePair G (bundleLap d A Γ P u) v + bundlePair G u (bundleLap d A Γ P v) +
      2 * ∑ i, ∑ j, P i j * bundlePair G (bundleD d A i u) (bundleD d A j v) := by
  have hcross : ∑ i, ∑ j, P i j * bundlePair G (bundleD d A j u) (bundleD d A i v) =
      ∑ i, ∑ j, P i j * bundlePair G (bundleD d A i u) (bundleD d A j v) := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hP j i]
  simp only [scalarLap, bundleLap, bundlePair_sum_left, bundlePair_sum_right,
    bundlePair_smul_left, bundlePair_smul_right, bundlePair_sub_left, bundlePair_sub_right,
    bundlePair_derivative d A G hmet, map_add, mul_add, mul_sub, mul_sum,
    sum_add_distrib, sum_sub_distrib]
  rw [hcross]
  simp only [← mul_sum]
  ring

/-- The norm-square Bochner identity for a metric-compatible bundle connection. -/
theorem bundleNorm_laplacian (d : ι → Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ i j, P i j = P j i) (G : κ → κ → R) (hG : ∀ a b, G a b = G b a)
    (hmet : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (u : κ → R) :
    scalarLap d Γ P (bundlePair G u u) =
      2 * bundlePair G (bundleLap d A Γ P u) u +
      2 * ∑ i, ∑ j, P i j * bundlePair G (bundleD d A i u) (bundleD d A j u) := by
  rw [bundlePair_laplacian d A Γ P hP G hmet,
    bundlePair_symm G hG u (bundleLap d A Γ P u)]
  ring

/-- Evolution of a squared norm: the rough Laplacian produces a negative
gradient-square term, with explicit reaction and metric-variation terms. -/
theorem bundleNorm_evolution (d : ι → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (A : ι → κ → κ → R) (Γ : ι → ι → ι → R) (P : ι → ι → R)
    (hP : ∀ i j, P i j = P j i) (G : κ → κ → R) (hG : ∀ a b, G a b = G b a)
    (hmet : ∀ i a b, d i (G a b) = ∑ c, (A i c a * G c b + G a c * A i c b))
    (u : κ → R) :
    dt (bundlePair G u u) - scalarLap d Γ P (bundlePair G u u) =
      2 * bundlePair G ((fun a => dt (u a)) - bundleLap d A Γ P u) u +
      bundlePair (fun a b => dt (G a b)) u u -
      2 * ∑ i, ∑ j, P i j * bundlePair G (bundleD d A i u) (bundleD d A j u) := by
  rw [bundlePair_time_derivative, bundleNorm_laplacian d A Γ P hP G hG hmet,
    bundlePair_symm G hG u (fun a => dt (u a)), bundlePair_sub_left]
  ring

end Laplacian

end Submission.Obl.SphereFlow__ThreeD__normalized_smooth_convergence
