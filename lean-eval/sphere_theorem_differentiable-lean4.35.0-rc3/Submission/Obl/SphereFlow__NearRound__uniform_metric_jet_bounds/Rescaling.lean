import Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Ring

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Submission.Obl.SphereFlow__ThreeD__positive_ricci_finite_lifetime
open Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi

variable {R : Type*} [CommRing R] [Algebra ℝ R] {n : ℕ}

/-- A spatially constant scalar factor pulls out of a spatial derivation. -/
lemma deriv_mul_of_constant (d : Derivation ℝ R R) {q : R} (hq : d q = 0) (f : R) :
    d (q*f) = q*d f := by
  rw [Derivation.leibniz, hq]
  simp [smul_eq_mul]

/-- Spatial rescaling of a metric rescales its first-kind Christoffel symbols. -/
lemma chrisK_rescale (d : Fin n → Derivation ℝ R R) (g : Fin n → Fin n → R)
    (q : R) (hq : ∀ i, d i q = 0) (i j k : Fin n) :
    chrisK (fun i => ⇑(d i)) (fun i j => q*g i j) i j k =
      q*chrisK (fun i => ⇑(d i)) g i j k := by
  simp only [chrisK, deriv_mul_of_constant _ (hq _)]
  rw [← mul_add, ← mul_sub]
  simp only [Algebra.smul_def]
  ring

/-- A spatially constant rescaling preserves the connection coefficients. -/
lemma christ_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (k i j : Fin n) :
    christ (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) k i j =
      christ (fun i => ⇑(d i)) g P k i j := by
  unfold christ
  apply Finset.sum_congr rfl
  intro l _
  rw [chrisK_rescale d g q hq]
  calc r*P k l*(q*chrisK (fun i => ⇑(d i)) g i j l)
      = (r*q)*(P k l*chrisK (fun i => ⇑(d i)) g i j l) := by ring
    _ = _ := by rw [hqr, one_mul]

/-- A spatially constant rescaling multiplies the covariant curvature tensor by
that factor, while the inverse metric has the reciprocal factor. -/
lemma riemLow_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (i j k l : Fin n) :
    riemLow (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) i j k l =
      q*riemLow (fun i => ⇑(d i)) g P i j k l := by
  have hterm (a b : Fin n) (i j k l : Fin n) :
      (r*P a b)*(q*chrisK (fun i => ⇑(d i)) g j k a)*(q*chrisK (fun i => ⇑(d i)) g i l b) =
      q*(P a b*chrisK (fun i => ⇑(d i)) g j k a*chrisK (fun i => ⇑(d i)) g i l b) := by
    calc _ = (r*q)*q*(P a b*chrisK (fun i => ⇑(d i)) g j k a*chrisK (fun i => ⇑(d i)) g i l b) := by ring
      _ = _ := by rw [hqr, one_mul]
  simp only [riemLow, chrisK_rescale d g q hq,
    deriv_mul_of_constant _ (hq _), hterm, ← Finset.mul_sum]
  ring

/-- The Ricci tensor is unchanged by a spatially constant scalar rescaling. -/
lemma ricci_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (j k : Fin n) :
    ricci (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) j k =
      ricci (fun i => ⇑(d i)) g P j k := by
  unfold ricci
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  rw [riemLow_rescale d g P q r hqr hq]
  calc r*P i l*(q*riemLow (fun i => ⇑(d i)) g P i j k l)
      = (r*q)*(P i l*riemLow (fun i => ⇑(d i)) g P i j k l) := by ring
    _ = _ := by rw [hqr, one_mul]

/-- A spatially constant inverse factor has zero spatial derivative as well. -/
lemma deriv_inverse_of_constant (d : Derivation ℝ R R) {q r : R}
    (hqr : r*q = 1) (hq : d q = 0) : d r = 0 := by
  have h := congrArg d hqr
  have h' : q*d r = 0 := by
    simpa [Derivation.leibniz, hq, smul_eq_mul] using h
  calc d r = (r*q)*d r := by rw [hqr, one_mul]
    _ = r*(q*d r) := by ring
    _ = 0 := by rw [h', mul_zero]

/-- Removing a spatially constant normalization in a differential ring requires
only a scalar integrating factor. Time is represented by the rescaled derivation,
so no inverse time parametrization is needed for the tensor identities. -/
noncomputable def ricciFlowDataOfNormalized
    (d : Fin n → Derivation ℝ R R) (dt : Derivation ℝ R R)
    (g P : Fin n → Fin n → R) (ρ q r : R)
    (hd : ∀ i j f, d i (d j f) = d j (d i f))
    (hdt : ∀ i f, dt (d i f) = d i (dt f))
    (hg : ∀ i j, g i j = g j i) (hP : ∀ i j, P i j = P j i)
    (hgP : ∀ i k, ∑ j, g i j*P j k = if i=k then 1 else 0)
    (hPg : ∀ i k, ∑ j, P i j*g j k = if i=k then 1 else 0)
    (hflow : ∀ i j, dt (g i j) =
      -(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i) + 2*ρ*g i j)
    (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (hqtime : dt q = -2*ρ*q) : RFData R n where
  d := d
  dt := r • dt
  g := fun i j => q*g i j
  P := fun i j => r*P i j
  hd := hd
  hdt := by
    intro i f
    change r*dt (d i f) = d i (r*dt f)
    rw [deriv_mul_of_constant _ (deriv_inverse_of_constant (d i) hqr (hq i)), hdt]
  hg := fun i j => congrArg (q * ·) (hg i j)
  hP := fun i j => congrArg (r * ·) (hP i j)
  hgP := by
    intro i k
    simp_rw [show ∀ j, (q*g i j)*(r*P j k) = (r*q)*(g i j*P j k) from fun j => by ring]
    rw [← Finset.mul_sum, hqr, one_mul, hgP]
  hPg := by
    intro i k
    simp_rw [show ∀ j, (r*P i j)*(q*g j k) = (r*q)*(P i j*g j k) from fun j => by ring]
    rw [← Finset.mul_sum, hqr, one_mul, hPg]
  hflow := by
    intro i j
    change r*dt (q*g i j) = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hflow, hqtime,
      ricci_rescale d g P q r hqr hq, ricci_rescale d g P q r hqr hq]
    calc _ = -(r*q)*(ricci (fun k => ⇑(d k)) g P i j + ricci (fun k => ⇑(d k)) g P j i) := by ring
      _ = _ := by rw [hqr]; ring


/-- Covariant differentiation commutes with a spatially constant factor. -/
lemma cov_const_mul (d : Fin n → Derivation ℝ R R)
    (Γ : Fin n → Fin n → Fin n → R) (q : R) (hq : ∀ i, d i q = 0)
    {k : ℕ} (S : Ten R n k) :
    cov (fun i => ⇑(d i)) Γ (fun J => q*S J) =
      fun J => q*cov (fun i => ⇑(d i)) Γ S J := by
  funext J
  simp only [cov, deriv_mul_of_constant _ (hq _)]
  simp_rw [show ∀ a b c : R, a*(b*c) = b*(a*c) from fun a b c => by ring]
  simp only [mul_sub, Finset.mul_sum]

/-- Every covariant curvature derivative has the same metric scaling factor. -/
lemma nab_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (m : ℕ) :
    nab (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) m =
      fun J => q*nab (fun i => ⇑(d i)) g P m J := by
  have hΓ : christ (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) =
      christ (fun i => ⇑(d i)) g P := by
    funext i j k
    exact christ_rescale d g P q r hqr hq _ _ _
  induction m with
  | zero =>
    funext J
    exact riemLow_rescale d g P q r hqr hq _ _ _ _
  | succ m ih =>
    simp only [nab, ih, hΓ]
    exact cov_const_mul d _ q hq _

/-- The tensor inner product keeps track of one inverse metric per slot. -/
lemma inner_rescale (P : Fin n → Fin n → R) (r a b : R)
    {k : ℕ} (S T : Ten R n k) :
    inner (fun i j => r*P i j) (fun J => a*S J) (fun J => b*T J) =
      (r^k*a*b)*inner P S T := by
  classical
  simp only [Submission.Obl.SphereFlow__Ricci__bounded_curvature_coordinate_jets.Shi.inner, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro J _
  ring

/-- A scalar Laplacian has inverse scaling under a constant metric rescaling. -/
lemma lap_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) (f : R) :
    lap (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) f =
      r*lap (fun i => ⇑(d i)) g P f := by
  simp only [lap, christ_rescale d g P q r hqr hq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- A spatially constant multiplier commutes with the scalar Laplacian. -/
lemma lap_const_mul (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q : R) (hq : ∀ i, d i q = 0) (f : R) :
    lap (fun i => ⇑(d i)) g P (q*f) = q*lap (fun i => ⇑(d i)) g P f := by
  simp only [lap, deriv_mul_of_constant _ (hq _)]
  simp_rw [show ∀ a b c : R, a*(b*c) = b*(a*c) from fun a b c => by ring]
  simp only [← Finset.mul_sum, ← mul_sub]
  simp only [mul_left_comm _ q, Finset.mul_sum]

/-- A spatially constant factor pulls out of the rough tensor Laplacian. -/
lemma lapT_const_mul (d : Fin n → Derivation ℝ R R)
    (Γ : Fin n → Fin n → Fin n → R) (P : Fin n → Fin n → R)
    (q : R) (hq : ∀ i, d i q = 0) {k : ℕ} (S : Ten R n k) :
    lapT (fun i => ⇑(d i)) Γ P (fun J => q*S J) =
      fun J => q*lapT (fun i => ⇑(d i)) Γ P S J := by
  simp only [lapT, cov_const_mul d Γ q hq]
  funext J
  simp only [contr]
  simp_rw [show ∀ a b c : R, a*(b*c) = b*(a*c) from fun a b c => by ring]
  simp only [Finset.mul_sum]

/-- The rough Laplacian has inverse scaling under a constant metric rescaling. -/
lemma lapT_rescale (d : Fin n → Derivation ℝ R R) (g P : Fin n → Fin n → R)
    (q r : R) (hqr : r*q = 1) (hq : ∀ i, d i q = 0) {k : ℕ} (S : Ten R n k) :
    lapT (fun i => ⇑(d i))
      (christ (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j))
      (fun i j => r*P i j) S =
      fun J => r*lapT (fun i => ⇑(d i)) (christ (fun i => ⇑(d i)) g P) P S J := by
  have hΓ : christ (fun i => ⇑(d i)) (fun i j => q*g i j) (fun i j => r*P i j) =
      christ (fun i => ⇑(d i)) g P := by
    funext i j k
    exact christ_rescale d g P q r hqr hq _ _ _
  simp only [hΓ, lapT]
  funext J
  simp only [contr, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
