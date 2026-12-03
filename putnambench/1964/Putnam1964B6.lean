import Mathlib

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def putnam_1964_b6_rot90 (v : Plane) : Plane := !₂[-v 1, v 0]

private lemma putnam_1964_b6_inner_rot90_self (v : Plane) :
    inner ℝ (putnam_1964_b6_rot90 v) v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [putnam_1964_b6_rot90, dotProduct, Fin.sum_univ_two]
  ring

private lemma putnam_1964_b6_rot90_ne_zero {v : Plane} (hv : v ≠ 0) :
    putnam_1964_b6_rot90 v ≠ 0 := by
  intro h
  apply hv
  ext i
  fin_cases i
  · have h0 := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [putnam_1964_b6_rot90] at h0
    simpa using h0
  · have h1 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [putnam_1964_b6_rot90] at h1
    simpa using h1

private lemma putnam_1964_b6_norm_inv_smul_rot90 {v : Plane} (hv : v ≠ 0) :
    ‖(‖putnam_1964_b6_rot90 v‖)⁻¹ • putnam_1964_b6_rot90 v‖ = 1 := by
  have hr : putnam_1964_b6_rot90 v ≠ 0 := putnam_1964_b6_rot90_ne_zero hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
  field_simp [norm_ne_zero_iff.mpr hr]

private lemma putnam_1964_b6_exists_unit_inner_nonpos_of_ne_zero
    (p q : Plane) (hp : p ≠ 0) :
    ∃ x : Plane, ‖x‖ = 1 ∧ inner ℝ x p ≤ 0 ∧ inner ℝ x q ≤ 0 := by
  let r : Plane := (‖putnam_1964_b6_rot90 p‖)⁻¹ • putnam_1964_b6_rot90 p
  have hrnorm : ‖r‖ = 1 := by
    simpa [r] using putnam_1964_b6_norm_inv_smul_rot90 hp
  have hrp : inner ℝ r p = 0 := by
    change inner ℝ ((‖putnam_1964_b6_rot90 p‖)⁻¹ • putnam_1964_b6_rot90 p) p = 0
    rw [real_inner_smul_left, putnam_1964_b6_inner_rot90_self, mul_zero]
  by_cases hq : inner ℝ r q ≤ 0
  · exact ⟨r, hrnorm, by simp [hrp], hq⟩
  · have hqpos : 0 < inner ℝ r q := lt_of_not_ge hq
    refine ⟨-r, by simp [hrnorm], ?_, ?_⟩
    · simp [hrp]
    · have : inner ℝ (-r) q = -inner ℝ r q := by simp
      rw [this]
      linarith

private lemma putnam_1964_b6_one_lt_dist_of_norm_eq_one_inner_nonpos
    {x c : Plane} (hx : ‖x‖ = 1) (hc : c ≠ 0) (hxc : inner ℝ x c ≤ 0) :
    1 < dist c x := by
  have hinner := real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two x c
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsq : 1 < ‖x - c‖ ^ 2 := by
    rw [pow_two]
    nlinarith [hinner, hxc, hcpos]
  have hnorm : 1 < ‖x - c‖ := (one_lt_sq_iff₀ (norm_nonneg _)).mp hsq
  rw [dist_eq_norm, norm_sub_rev]
  exact hnorm

/--
Let $D$ be the unit disk in the plane. Show that we cannot find congruent sets $A, B$ with $A \cap B = \emptyset$ and $A \cup B = D$.
-/
theorem putnam_1964_b6
    (D : Set (EuclideanSpace ℝ (Fin 2)))
    (hD : D = {v : EuclideanSpace ℝ (Fin 2) | dist 0 v ≤ 1})
    (cong : Set (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) → Prop)
    (hcong : ∀ A B, cong A B ↔ ∃ f : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)), B = f '' A ∧ ∀ v w : EuclideanSpace ℝ (Fin 2), dist v w = dist (f v) (f w))
    : (¬∃ A B : Set (EuclideanSpace ℝ (Fin 2)), cong A B ∧ A ∩ B = ∅ ∧ A ∪ B = D) :=
by
  rintro ⟨A, B, hcongAB, hdisj, hcover⟩
  rw [hcong] at hcongAB
  rcases hcongAB with ⟨f, hBf, hdist⟩
  let hi : Isometry f := Isometry.of_dist_eq fun x y => (hdist x y).symm
  let ai : Plane →ᵃⁱ[ℝ] Plane := hi.affineIsometryOfStrictConvexSpace
  let e : Plane ≃ᵃⁱ[ℝ] Plane := ai.toAffineIsometryEquiv rfl
  have hBe : B = e '' A := by
    rw [hBf]
    exact Set.image_congr' fun x => by simp [e, ai]
  have hAsubD : A ⊆ D := by
    intro x hx
    rw [← hcover]
    exact Or.inl hx
  have hBsubD : B ⊆ D := by
    intro x hx
    rw [← hcover]
    exact Or.inr hx
  by_cases hfix0 : e 0 = 0
  · have h0union : (0 : Plane) ∈ A ∪ B := by
      rw [hcover, hD]
      simp
    rcases h0union with h0A | h0B
    · have h0B : (0 : Plane) ∈ B := by
        rw [hBe]
        exact ⟨0, h0A, by simp [hfix0]⟩
      simpa [hdisj] using (show (0 : Plane) ∈ A ∩ B from ⟨h0A, h0B⟩)
    · have h0Bmem : (0 : Plane) ∈ B := h0B
      rw [hBe] at h0B
      rcases h0B with ⟨a, haA, hae⟩
      have ha0 : a = 0 := e.injective (by simpa [hfix0] using hae)
      have h0A : (0 : Plane) ∈ A := by
        simpa [ha0] using haA
      simpa [hdisj] using (show (0 : Plane) ∈ A ∩ B from ⟨h0A, h0Bmem⟩)
  · have hsymm0 : e.symm 0 ≠ 0 := by
      intro hsymm0
      apply hfix0
      calc
        e 0 = e (e.symm 0) := by rw [hsymm0]
        _ = 0 := by simp
    obtain ⟨x, hxnorm, hxp, hxq⟩ :=
      putnam_1964_b6_exists_unit_inner_nonpos_of_ne_zero (e 0) (e.symm 0) hfix0
    have hxnotB : x ∉ B := by
      intro hxB
      rw [hBe] at hxB
      rcases hxB with ⟨a, haA, hae⟩
      have haD : a ∈ D := hAsubD haA
      have hadist : dist 0 a ≤ 1 := by
        simpa [hD] using haD
      have hdist_eq : dist (e 0) x = dist 0 a := by
        calc
          dist (e 0) x = dist (e 0) (e a) := by rw [hae]
          _ = dist 0 a := e.dist_map 0 a
      have hx_far : 1 < dist (e 0) x :=
        putnam_1964_b6_one_lt_dist_of_norm_eq_one_inner_nonpos hxnorm hfix0 hxp
      linarith
    have hxnotA : x ∉ A := by
      intro hxA
      have hexB : e x ∈ B := by
        rw [hBe]
        exact ⟨x, hxA, rfl⟩
      have hexD : e x ∈ D := hBsubD hexB
      have hexdist : dist 0 (e x) ≤ 1 := by
        simpa [hD] using hexD
      have hdist_eq : dist (e.symm 0) x = dist 0 (e x) := by
        calc
          dist (e.symm 0) x = dist (e (e.symm 0)) (e x) :=
            (e.dist_map (e.symm 0) x).symm
          _ = dist 0 (e x) := by simp
      have hx_far : 1 < dist (e.symm 0) x :=
        putnam_1964_b6_one_lt_dist_of_norm_eq_one_inner_nonpos hxnorm hsymm0 hxq
      linarith
    have hxunion : x ∈ A ∪ B := by
      rw [hcover, hD]
      simp [dist_eq_norm, hxnorm]
    exact hxunion.elim hxnotA hxnotB
