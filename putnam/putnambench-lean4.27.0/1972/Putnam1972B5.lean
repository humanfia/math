import Mathlib

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open EuclideanGeometry Set Metric InnerProductGeometry
open scoped BigOperators RealInnerProductSpace

private def gramExpr (a b c d p q : ℝ) : ℝ :=
  a^2*b^2*c^2 + 2*a*b^2*c*p*q*(q*a*d - a^2 + a*b*p)
    - a^2*b^2*c^2*q^2 - b^2*(q*a*d - a^2 + a*b*p)^2 - a^2*b^2*c^2*p^2

private lemma det_product_eq_zero
    (a b c d p q : ℝ)
    (h1 : a^2 + b^2 - c^2 - d^2 - 2*p*(a*b-c*d) = 0)
    (h2 : b^2 + c^2 - d^2 - a^2 - 2*q*(b*c-d*a) = 0) :
    (a*b - c*d)^2 * (b*c - d*a)^2 * gramExpr a b c d p q = 0 := by
  have hcert :
      (a*b - c*d)^2 * (b*c - d*a)^2 * gramExpr a b c d p q
      = (-(p * q * a^5 * b^4 * c * d^2) +
      2 * p * q * a^4 * b^5 * c^2 * d +
      p * q * a^4 * b^3 * c^2 * d^3 +
      -(p * q * a^3 * b^6 * c^3) +
      -2 * p * q * a^3 * b^4 * c^3 * d^2 +
      p * q * a^2 * b^5 * c^4 * d +
      (1 / 2 : ℝ) * p * a^5 * b^5 * d^2 +
      (1 / 2 : ℝ) * p * a^5 * b^3 * c^2 * d^2 +
      -(p * a^4 * b^6 * c * d) +
      -(p * a^4 * b^4 * c^3 * d) +
      (-1 / 2 : ℝ) * p * a^4 * b^4 * c * d^3 +
      (-1 / 2 : ℝ) * p * a^4 * b^2 * c^3 * d^3 +
      (1 / 2 : ℝ) * p * a^3 * b^7 * c^2 +
      (1 / 2 : ℝ) * p * a^3 * b^5 * c^4 +
      p * a^3 * b^5 * c^2 * d^2 +
      p * a^3 * b^3 * c^4 * d^2 +
      (-1 / 2 : ℝ) * p * a^2 * b^6 * c^3 * d +
      (-1 / 2 : ℝ) * p * a^2 * b^4 * c^5 * d +
      -(q^2 * a^5 * b^3 * c * d^3) +
      2 * q^2 * a^4 * b^4 * c^2 * d^2 +
      q^2 * a^4 * b^2 * c^2 * d^4 +
      -(q^2 * a^3 * b^5 * c^3 * d) +
      -2 * q^2 * a^3 * b^3 * c^3 * d^3 +
      q^2 * a^2 * b^4 * c^4 * d^2 +
      (1 / 2 : ℝ) * q * a^6 * b^3 * c * d^2 +
      -(q * a^5 * b^4 * c^2 * d) +
      q * a^5 * b^4 * d^3 +
      -(q * a^5 * b^2 * c^2 * d^3) +
      (1 / 2 : ℝ) * q * a^4 * b^5 * c^3 +
      (-5 / 2 : ℝ) * q * a^4 * b^5 * c * d^2 +
      (5 / 2 : ℝ) * q * a^4 * b^3 * c^3 * d^2 +
      (-1 / 2 : ℝ) * q * a^4 * b^3 * c * d^4 +
      2 * q * a^3 * b^6 * c^2 * d +
      -2 * q * a^3 * b^4 * c^4 * d +
      q * a^3 * b^4 * c^2 * d^3 +
      (-1 / 2 : ℝ) * q * a^2 * b^7 * c^3 +
      (1 / 2 : ℝ) * q * a^2 * b^5 * c^5 +
      (-1 / 2 : ℝ) * q * a^2 * b^5 * c^3 * d^2 +
      (-3 / 4 : ℝ) * a^6 * b^4 * d^2 +
      (1 / 4 : ℝ) * a^6 * b^2 * c^2 * d^2 +
      (3 / 2 : ℝ) * a^5 * b^5 * c * d +
      (-1 / 2 : ℝ) * a^5 * b^3 * c^3 * d +
      a^5 * b^3 * c * d^3 +
      (-3 / 4 : ℝ) * a^4 * b^6 * c^2 +
      (1 / 4 : ℝ) * a^4 * b^6 * d^2 +
      (1 / 4 : ℝ) * a^4 * b^4 * c^4 +
      -2 * a^4 * b^4 * c^2 * d^2 +
      (-1 / 4 : ℝ) * a^4 * b^4 * d^4 +
      (-1 / 4 : ℝ) * a^4 * b^2 * c^4 * d^2 +
      (-1 / 4 : ℝ) * a^4 * b^2 * c^2 * d^4 +
      (-1 / 2 : ℝ) * a^3 * b^7 * c * d +
      a^3 * b^5 * c^3 * d +
      (1 / 2 : ℝ) * a^3 * b^5 * c * d^3 +
      (1 / 2 : ℝ) * a^3 * b^3 * c^5 * d +
      (1 / 2 : ℝ) * a^3 * b^3 * c^3 * d^3 +
      (1 / 4 : ℝ) * a^2 * b^8 * c^2 +
      (-1 / 4 : ℝ) * a^2 * b^6 * c^2 * d^2 +
      (-1 / 4 : ℝ) * a^2 * b^4 * c^6 +
      (-1 / 4 : ℝ) * a^2 * b^4 * c^4 * d^2) *
          (a^2 + b^2 - c^2 - d^2 - 2*p*(a*b-c*d))
        + ((1 / 2 : ℝ) * q * a^6 * b^3 * c * d^2 +
      -(q * a^5 * b^4 * c^2 * d) +
      (-1 / 2 : ℝ) * q * a^5 * b^4 * d^3 +
      (-1 / 2 : ℝ) * q * a^5 * b^2 * c^2 * d^3 +
      (1 / 2 : ℝ) * q * a^4 * b^5 * c^3 +
      q * a^4 * b^5 * c * d^2 +
      q * a^4 * b^3 * c^3 * d^2 +
      (1 / 2 : ℝ) * q * a^4 * b^3 * c * d^4 +
      (-1 / 2 : ℝ) * q * a^3 * b^6 * c^2 * d +
      (-1 / 2 : ℝ) * q * a^3 * b^4 * c^4 * d +
      -(q * a^3 * b^4 * c^2 * d^3) +
      (1 / 2 : ℝ) * q * a^2 * b^5 * c^3 * d^2 +
      (1 / 4 : ℝ) * a^6 * b^4 * d^2 +
      (1 / 4 : ℝ) * a^6 * b^2 * c^2 * d^2 +
      (-1 / 2 : ℝ) * a^5 * b^5 * c * d +
      (-1 / 2 : ℝ) * a^5 * b^3 * c^3 * d +
      -(a^5 * b^3 * c * d^3) +
      (1 / 4 : ℝ) * a^4 * b^6 * c^2 +
      (-1 / 4 : ℝ) * a^4 * b^6 * d^2 +
      (1 / 4 : ℝ) * a^4 * b^4 * c^4 +
      (5 / 2 : ℝ) * a^4 * b^4 * c^2 * d^2 +
      (1 / 4 : ℝ) * a^4 * b^4 * d^4 +
      (-1 / 4 : ℝ) * a^4 * b^2 * c^4 * d^2 +
      (1 / 4 : ℝ) * a^4 * b^2 * c^2 * d^4 +
      (1 / 2 : ℝ) * a^3 * b^7 * c * d +
      -2 * a^3 * b^5 * c^3 * d +
      (-1 / 2 : ℝ) * a^3 * b^5 * c * d^3 +
      (1 / 2 : ℝ) * a^3 * b^3 * c^5 * d +
      (-1 / 2 : ℝ) * a^3 * b^3 * c^3 * d^3 +
      (-1 / 4 : ℝ) * a^2 * b^8 * c^2 +
      (1 / 2 : ℝ) * a^2 * b^6 * c^4 +
      (1 / 4 : ℝ) * a^2 * b^6 * c^2 * d^2 +
      (-1 / 4 : ℝ) * a^2 * b^4 * c^6 +
      (1 / 4 : ℝ) * a^2 * b^4 * c^4 * d^2) *
          (b^2 + c^2 - d^2 - a^2 - 2*q*(b*c-d*a)) := by
    unfold gramExpr
    ring
  rw [h1, h2] at hcert
  simpa using hcert

private lemma length_alg
    (a b c d p q det : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h1 : a^2 + b^2 - c^2 - d^2 - 2*p*(a*b-c*d) = 0)
    (h2 : b^2 + c^2 - d^2 - a^2 - 2*q*(b*c-d*a) = 0)
    (hdet : det = gramExpr a b c d p q)
    (hdetpos : 0 < det)
    (hprod : (a*b - c*d)^2 * (b*c - d*a)^2 * gramExpr a b c d p q = 0) :
    a = c ∧ b = d := by
  have hdetexpr_pos : 0 < gramExpr a b c d p q := by rwa [hdet] at hdetpos
  have hdetexpr_ne : gramExpr a b c d p q ≠ 0 := ne_of_gt hdetexpr_pos
  have hfac : (a*b - c*d)^2 * (b*c - d*a)^2 = 0 := by
    by_contra hne
    exact (mul_ne_zero hne hdetexpr_ne) hprod
  rcases mul_eq_zero.mp hfac with habsq | hbcsq
  · have hab : a*b = c*d := by nlinarith [habsq]
    have hsumsq : a^2 + b^2 = c^2 + d^2 := by
      have h1' := h1
      have hab0 : a*b - c*d = 0 := by linarith
      rw [hab0] at h1'
      ring_nf at h1'
      linarith
    have hsum : a + b = c + d := by
      have hsq : (a+b)^2 = (c+d)^2 := by
        calc
          (a+b)^2 = a^2 + b^2 + 2*(a*b) := by ring
          _ = c^2 + d^2 + 2*(c*d) := by rw [hsumsq, hab]
          _ = (c+d)^2 := by ring
      exact sq_eq_sq₀ (add_nonneg ha.le hb.le) (add_nonneg hc.le hd.le) |>.mp hsq
    have ha_cases : (a - c) * (a - d) = 0 := by nlinarith [hsum, hab]
    rcases mul_eq_zero.mp ha_cases with hac | had
    · have hac' : a = c := by linarith
      have hbd' : b = d := by nlinarith [hab, hac', hc]
      exact ⟨hac', hbd'⟩
    · have had' : a = d := by linarith
      have hbc' : b = c := by nlinarith [hsum, had']
      by_cases hac' : a = c
      · have hbd' : b = d := by nlinarith [had', hbc', hac']
        exact ⟨hac', hbd'⟩
      · have hdetzero : det = 0 := by
          have hba_ne : b ≠ a := by
            intro hba
            exact hac' (by linarith)
          have hsq_ne : b^2 - a^2 ≠ 0 := by
            intro hsq
            have hsumpos : 0 < b + a := by positivity
            have : b - a = 0 := by
              nlinarith [show b^2 - a^2 = (b - a) * (b + a) by ring, hsq, hsumpos]
            exact hba_ne (by linarith)
          have hq1 : q = 1 := by
            have hqfac : (b^2 - a^2) * (2 - 2*q) = 0 := by
              have h2' := h2
              rw [← had', ← hbc'] at h2'
              ring_nf at h2' ⊢
              linarith
            rcases mul_eq_zero.mp hqfac with hbad | hqbad
            · exact False.elim (hsq_ne hbad)
            · linarith
          rw [hdet, had', hbc', hq1]
          simp [gramExpr]
          ring
        nlinarith [hdetpos, hdetzero]
  · have hbc : b*c = d*a := by nlinarith [hbcsq]
    have hsumsq : b^2 + c^2 = d^2 + a^2 := by
      have h2' := h2
      have hbc0 : b*c - d*a = 0 := by linarith
      rw [hbc0] at h2'
      ring_nf at h2'
      linarith
    have hsum : b + c = d + a := by
      have hsq : (b+c)^2 = (d+a)^2 := by
        calc
          (b+c)^2 = b^2 + c^2 + 2*(b*c) := by ring
          _ = d^2 + a^2 + 2*(d*a) := by rw [hsumsq, hbc]
          _ = (d+a)^2 := by ring
      exact sq_eq_sq₀ (add_nonneg hb.le hc.le) (add_nonneg hd.le ha.le) |>.mp hsq
    have hb_cases : (b - d) * (b - a) = 0 := by nlinarith [hsum, hbc]
    rcases mul_eq_zero.mp hb_cases with hbd | hba
    · have hbd' : b = d := by linarith
      have hac' : a = c := by nlinarith [hbc, hbd', hd]
      exact ⟨hac', hbd'⟩
    · have hba' : b = a := by linarith
      have hcd' : c = d := by nlinarith [hsum, hba']
      by_cases hbd' : b = d
      · have hac' : a = c := by nlinarith [hba', hcd', hbd']
        exact ⟨hac', hbd'⟩
      · have hdetzero : det = 0 := by
          have hdb_ne : d ≠ b := by
            intro hdb
            exact hbd' (by linarith)
          have hsq_ne : d^2 - b^2 ≠ 0 := by
            intro hsq
            have hsumpos : 0 < d + b := by positivity
            have : d - b = 0 := by
              nlinarith [show d^2 - b^2 = (d - b) * (d + b) by ring, hsq, hsumpos]
            exact hdb_ne (by linarith)
          have hp1 : p = 1 := by
            have hpfac : (b^2 - d^2) * (2 - 2*p) = 0 := by
              have h1' := h1
              rw [← hba', hcd'] at h1'
              ring_nf at h1' ⊢
              linarith
            rcases mul_eq_zero.mp hpfac with hbad | hpbad
            · exact False.elim (hsq_ne (by linarith))
            · linarith
          rw [hdet, hba', hcd', hp1]
          simp [gramExpr]
          ring
        nlinarith [hdetpos, hdetzero]

private lemma affineIndependent_of_not_coplanar
    {A B C D : EuclideanSpace ℝ (Fin 3)}
    (hnonplanar : ¬Coplanar ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3)))) :
    AffineIndependent ℝ ![D, C, B, A] := by
  rw [affineIndependent_iff_not_finrank_vectorSpan_le ℝ ![D, C, B, A] (n := 2) (by decide)]
  intro hle
  apply hnonplanar
  rw [coplanar_iff_finrank_le_two]
  have hset :
      Set.range ![D, C, B, A] = ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext p
    simp [Matrix.range_cons, Matrix.range_empty]
  rw [hset] at hle
  exact hle

private lemma side_linearIndependent_of_not_coplanar
    {A B C D : EuclideanSpace ℝ (Fin 3)}
    (hnonplanar : ¬Coplanar ℝ ({A, B, C, D} : Set (EuclideanSpace ℝ (Fin 3)))) :
    LinearIndependent ℝ ![(B -ᵥ A : EuclideanSpace ℝ (Fin 3)),
      (C -ᵥ B : EuclideanSpace ℝ (Fin 3)), (D -ᵥ C : EuclideanSpace ℝ (Fin 3))] := by
  let P : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![D, C, B, A]
  have hAI : AffineIndependent ℝ P := by
    simpa [P] using affineIndependent_of_not_coplanar (A := A) (B := B) (C := C) (D := D) hnonplanar
  have hLI_sub : LinearIndependent ℝ
      (fun i : {i // i ≠ (3 : Fin 4)} => (P i -ᵥ P 3 : EuclideanSpace ℝ (Fin 3))) := by
    exact (affineIndependent_iff_linearIndependent_vsub ℝ P (3 : Fin 4)).mp hAI
  let e : Fin 3 → {i // i ≠ (3 : Fin 4)} :=
    fun i => ⟨i.castSucc, by fin_cases i <;> decide⟩
  have hLI : LinearIndependent ℝ
      (fun i : Fin 3 => (P (e i) -ᵥ P 3 : EuclideanSpace ℝ (Fin 3))) :=
    hLI_sub.comp e (by intro i j hij; simpa [e] using congrArg Subtype.val hij)
  rw [Fintype.linearIndependent_iff] at hLI ⊢
  intro r hsum i
  let coeff : Fin 3 → ℝ := ![r 2, r 1 - r 2, r 0 - r 1]
  have hsum' :
      (∑ j : Fin 3, coeff j • (P (e j) -ᵥ P 3 : EuclideanSpace ℝ (Fin 3))) = 0 := by
    rw [← hsum]
    ext k
    simp [coeff, P, e, Fin.sum_univ_three]
    ring
  have hcoeff := hLI coeff hsum'
  have h0 := hcoeff 0
  have h1 := hcoeff 1
  have h2 := hcoeff 2
  fin_cases i <;> simp [coeff] at h0 h1 h2 ⊢ <;> linarith

/--
Let $ABCD$ be a skew (non-planar) quadrilateral. Prove that if $\angle ABC = \angle CDA$ and $\angle BCD = \angle DAB$, then $AB = CD$ and $AD = BC$.
-/
theorem putnam_1972_b5
(A B C D : EuclideanSpace ℝ (Fin 3))
(hnonplanar : ¬Coplanar ℝ {A, B, C, D})
(hangles : ∠ A B C = ∠ C D A ∧ ∠ B C D = ∠ D A B)
: dist A B = dist C D ∧ dist B C = dist D A := by
  let x : EuclideanSpace ℝ (Fin 3) := B -ᵥ A
  let y : EuclideanSpace ℝ (Fin 3) := C -ᵥ B
  let z : EuclideanSpace ℝ (Fin 3) := D -ᵥ C
  let a : ℝ := dist A B
  let b : ℝ := dist B C
  let c : ℝ := dist C D
  let d : ℝ := dist D A
  let p : ℝ := Real.cos (InnerProductGeometry.angle (-x) y)
  let q : ℝ := Real.cos (InnerProductGeometry.angle (-y) z)
  have hp_aff : p = Real.cos (∠ A B C) := by
    simp [p, x, y, EuclideanGeometry.angle]
  have hq_aff : q = Real.cos (∠ B C D) := by
    simp [q, y, z, EuclideanGeometry.angle]
  have h1 : a^2 + b^2 - c^2 - d^2 - 2*p*(a*b-c*d) = 0 := by
    have hc1 := EuclideanGeometry.law_cos A B C
    have hc2 := EuclideanGeometry.law_cos C D A
    rw [← hangles.1] at hc2
    simp [a, b, c, d, p, hp_aff, pow_two, dist_comm] at hc1 hc2 ⊢
    nlinarith
  have h2 : b^2 + c^2 - d^2 - a^2 - 2*q*(b*c-d*a) = 0 := by
    have hc1 := EuclideanGeometry.law_cos B C D
    have hc2 := EuclideanGeometry.law_cos D A B
    rw [← hangles.2] at hc2
    simp [a, b, c, d, q, hq_aff, pow_two, dist_comm] at hc1 hc2 ⊢
    nlinarith
  have hxy : ⟪x, y⟫ = -a*b*p := by
    change ⟪B - A, C - B⟫ = -a*b*p
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    have hp : p = Real.cos (InnerProductGeometry.angle (A - B) (C - B)) := by
      simp [p, x, y]
    have hn1 : ‖A - B‖ = a := by simp [a, dist_eq_norm]
    have hn2 : ‖C - B‖ = b := by
      rw [← norm_neg (C - B), neg_sub]
      simp [b, dist_eq_norm]
    have hi : ⟪A - B, C - B⟫ = -⟪B - A, C - B⟫ := by
      have hAB : A - B = -(B - A) := by abel
      rw [hAB, inner_neg_left]
    rw [← hp, hn1, hn2, hi] at hcos
    linarith
  have hyz : ⟪y, z⟫ = -b*c*q := by
    change ⟪C - B, D - C⟫ = -b*c*q
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - C) (D - C)
    have hqv : q = Real.cos (InnerProductGeometry.angle (B - C) (D - C)) := by
      simp [q, y, z]
    have hn1 : ‖B - C‖ = b := by simp [b, dist_eq_norm]
    have hn2 : ‖D - C‖ = c := by
      rw [← norm_neg (D - C), neg_sub]
      simp [c, dist_eq_norm]
    have hi : ⟪B - C, D - C⟫ = -⟪C - B, D - C⟫ := by
      have hBC : B - C = -(C - B) := by abel
      rw [hBC, inner_neg_left]
    rw [← hqv, hn1, hn2, hi] at hcos
    linarith
  have hxz : ⟪x, z⟫ = q*a*d - a^2 + a*b*p := by
    change ⟪B - A, D - C⟫ = q*a*d - a^2 + a*b*p
    have hqA : q = Real.cos (InnerProductGeometry.angle (D - A) (B - A)) := by
      have hq_aff2 : q = Real.cos (∠ D A B) := by
        rw [hq_aff, ← hangles.2]
      simpa [EuclideanGeometry.angle] using hq_aff2
    have hcos := InnerProductGeometry.cos_angle_mul_norm_mul_norm (D - A) (B - A)
    have hnD : ‖D - A‖ = d := by simp [d, dist_eq_norm]
    have hnB : ‖B - A‖ = a := by
      rw [← norm_neg (B - A), neg_sub]
      simp [a, dist_eq_norm]
    rw [← hqA, hnD, hnB] at hcos
    have hD : D - A = (B - A) + (C - B) + (D - C) := by abel
    rw [hD] at hcos
    have hxy' : ⟪C - B, B - A⟫ = -a*b*p := by
      rw [real_inner_comm]
      simpa [x, y] using hxy
    have hself : ⟪B - A, B - A⟫ = a^2 := by
      rw [real_inner_self_eq_norm_sq, hnB]
    rw [inner_add_left, inner_add_left, hxy', hself] at hcos
    rw [real_inner_comm (B - A) (D - C)] at hcos
    nlinarith
  have hLI_base := side_linearIndependent_of_not_coplanar (A := A) (B := B) (C := C) (D := D) hnonplanar
  let sides : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![x, y, z]
  have hLI_sides : LinearIndependent ℝ sides := by
    simpa [sides, x, y, z] using hLI_base
  have hx_ne : x ≠ 0 := by
    simpa [sides] using LinearIndependent.ne_zero 0 hLI_sides
  have hy_ne : y ≠ 0 := by
    simpa [sides] using LinearIndependent.ne_zero 1 hLI_sides
  have hz_ne : z ≠ 0 := by
    simpa [sides] using LinearIndependent.ne_zero 2 hLI_sides
  have hAB : A ≠ B := by
    intro hAB
    apply hx_ne
    simp [x, hAB]
  have hBC : B ≠ C := by
    intro hBC
    apply hy_ne
    simp [y, hBC]
  have hCD : C ≠ D := by
    intro hCD
    apply hz_ne
    simp [z, hCD]
  have hAI4 := affineIndependent_of_not_coplanar (A := A) (B := B) (C := C) (D := D) hnonplanar
  have hDA : D ≠ A := by
    intro hDAeq
    have hinj : Function.Injective ![D, C, B, A] := hAI4.injective
    have hidx : (0 : Fin 4) = 3 := hinj (by simp [hDAeq])
    have hidxval : (0 : ℕ) = 3 := congrArg Fin.val hidx
    norm_num at hidxval
  have ha : 0 < a := by
    exact dist_pos.mpr hAB
  have hb : 0 < b := by
    exact dist_pos.mpr hBC
  have hc : 0 < c := by
    exact dist_pos.mpr hCD
  have hd : 0 < d := by
    exact dist_pos.mpr hDA
  have hxx : ‖x‖ ^ 2 = a^2 := by
    change ‖B - A‖ ^ 2 = a^2
    rw [← norm_neg (B - A), neg_sub]
    simp [a, dist_eq_norm]
  have hyy : ‖y‖ ^ 2 = b^2 := by
    change ‖C - B‖ ^ 2 = b^2
    rw [← norm_neg (C - B), neg_sub]
    simp [b, dist_eq_norm]
  have hzz : ‖z‖ ^ 2 = c^2 := by
    change ‖D - C‖ ^ 2 = c^2
    rw [← norm_neg (D - C), neg_sub]
    simp [c, dist_eq_norm]
  have hxy' : ⟪y, x⟫ = -a*b*p := by
    rw [real_inner_comm]
    exact hxy
  have hyz' : ⟪z, y⟫ = -b*c*q := by
    rw [real_inner_comm]
    exact hyz
  have hxz' : ⟪z, x⟫ = q*a*d - a^2 + a*b*p := by
    rw [real_inner_comm]
    exact hxz
  have hdet : (Matrix.gram ℝ sides).det = gramExpr a b c d p q := by
    rw [Matrix.det_fin_three]
    simp [gramExpr, Matrix.gram, sides, hxx, hyy, hzz, hxy, hxy', hyz, hyz', hxz, hxz']
    ring
  have hposdef : (Matrix.gram ℝ sides).PosDef :=
    Matrix.posDef_gram_of_linearIndependent hLI_sides
  have hdetpos : 0 < (Matrix.gram ℝ sides).det :=
    Matrix.PosDef.det_pos hposdef
  have hprod : (a*b - c*d)^2 * (b*c - d*a)^2 * gramExpr a b c d p q = 0 := by
    simpa using det_product_eq_zero a b c d p q h1 h2
  have hlen := length_alg a b c d p q (Matrix.gram ℝ sides).det
    ha hb hc hd h1 h2 hdet hdetpos hprod
  constructor
  · simpa [a, c] using hlen.1
  · simpa [b, d] using hlen.2
