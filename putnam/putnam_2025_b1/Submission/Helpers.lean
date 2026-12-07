import ChallengeDeps

open Affine EuclideanGeometry
open scoped RealInnerProductSpace

namespace Submission.Helpers

variable {color : EuclideanSpace ℝ (Fin 2) → Bool}

/-! ## The 90 degree rotation of the plane -/

/-- Rotation by 90 degrees. -/
def rot (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := !₂[-(v 1), v 0]

lemma rot_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot v 0 = -(v 1) := by simp [rot]

lemma rot_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot v 1 = v 0 := by simp [rot]

lemma rot_inner (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot v⟫ = 0 := by
  simp [rot, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma rot_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖rot v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [rot_apply_zero, rot_apply_one]
  simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Norm of a linear combination of two orthogonal vectors of equal length. -/
lemma norm_smul_add_smul_sq {u w : EuclideanSpace ℝ (Fin 2)} (h1 : ‖w‖ = ‖u‖)
    (h2 : ⟪u, w⟫ = 0) (a b : ℝ) :
    ‖a • u + b • w‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, h1, real_inner_smul_left, real_inner_smul_right, h2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-- Norm of a linear combination of two vectors at 60 degrees, of equal length. -/
lemma norm_smul_add_smul_sq' {u p : EuclideanSpace ℝ (Fin 2)} (h1 : ‖p‖ = ‖u‖)
    (h2 : ⟪u, p⟫ = (1 / 2) * ‖u‖ ^ 2) (a b : ℝ) :
    ‖a • u + b • p‖ ^ 2 = (a ^ 2 + a * b + b ^ 2) * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, h1, real_inner_smul_left, real_inner_smul_right, h2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]; ring

/-! ## Three equidistant points are not collinear -/

/-- Three distinct points equidistant from `O` are not collinear. -/
lemma not_collinear_of_dist_eq {X Y Z O : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hdXY : dist O X = dist O Y) (hdYZ : dist O Y = dist O Z) :
    ¬ Collinear ℝ ({X, Y, Z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hmemX : X ∈ (⟨O, dist O X⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := by
    simp only [mem_sphere]; exact (dist_comm O X).symm
  have hmemY : Y ∈ (⟨O, dist O X⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := by
    simp only [mem_sphere]; linarith [dist_comm O Y, hdXY]
  have hmemZ : Z ∈ (⟨O, dist O X⟩ : Sphere (EuclideanSpace ℝ (Fin 2))) := by
    simp only [mem_sphere]; linarith [dist_comm O Z, hdXY, hdYZ]
  intro hcol
  rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
  · have hs : Sbtw ℝ X Y Z := ⟨h, hXY.symm, hYZ⟩
    have hlt := Sphere.dist_center_lt_radius_of_sbtw hmemX hmemZ hs
    simp only [] at hlt
    linarith [hdXY, hlt]
  · have hs : Sbtw ℝ Y Z X := ⟨h, hYZ.symm, hXZ.symm⟩
    have hlt := Sphere.dist_center_lt_radius_of_sbtw hmemY hmemX hs
    simp only [] at hlt
    linarith [hdXY, hdYZ, hlt]
  · have hs : Sbtw ℝ Z X Y := ⟨h, hXZ, hXY⟩
    have hlt := Sphere.dist_center_lt_radius_of_sbtw hmemZ hmemY hs
    simp only [] at hlt
    linarith [hlt]

/-! ## The key lemma -/

/-- Three distinct points on a circle with a common color force the center to have that color. -/
lemma key (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {X Y Z O : EuclideanSpace ℝ (Fin 2)} (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hdXY : dist O X = dist O Y) (hdYZ : dist O Y = dist O Z)
    (hcXY : color X = color Y) (hcYZ : color Y = color Z) :
    color O = color X := by
  have hnc := not_collinear_of_dist_eq hXY hXZ hYZ hdXY hdYZ
  have hind : AffineIndependent ℝ ![X, Y, Z] := affineIndependent_iff_not_collinear_set.mpr hnc
  let s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2 := ⟨![X, Y, Z], hind⟩
  have hspan : affineSpan ℝ (Set.range s.points) = ⊤ := by
    refine Affine.Simplex.span_eq_top s ?_
    simp
  have hcen : O = s.circumcenter := by
    refine Simplex.eq_circumcenter_of_dist_eq (p := O) (r := dist O X) s ?_ ?_
    · simp [hspan]
    · intro i
      fin_cases i <;> simp [s] <;>
        linarith [dist_comm O X, dist_comm O Y, dist_comm O Z, hdXY, hdYZ]
  rw [hcen]
  refine h s ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [s, hcXY, hcYZ]

/-- If `X, Y, Z` are equidistant from `O`, `O` has color `c` while `X` and `Y` do not,
then `Z` has color `c`. -/
lemma force_eq (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {c : Bool} {O X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hdXY : dist O X = dist O Y) (hdYZ : dist O Y = dist O Z)
    (hO : color O = c) (hX : color X ≠ c) (hY : color Y ≠ c) : color Z = c := by
  by_contra hZ
  have h1 : color X = color Y := by
    revert hX hY; cases color X <;> cases color Y <;> cases c <;> simp_all
  have h2 : color Y = color Z := by
    revert hY hZ; cases color Y <;> cases color Z <;> cases c <;> simp_all
  have hk := key h hXY hXZ hYZ hdXY hdYZ h1 h2
  rw [hO] at hk
  exact hX hk.symm

/-- If `X, Y, Z` are equidistant from `O`, `O` does not have color `c` while `X` and `Y` do,
then `Z` does not have color `c`. -/
lemma force_ne (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {c : Bool} {O X Y Z : EuclideanSpace ℝ (Fin 2)}
    (hXY : X ≠ Y) (hXZ : X ≠ Z) (hYZ : Y ≠ Z)
    (hdXY : dist O X = dist O Y) (hdYZ : dist O Y = dist O Z)
    (hO : color O ≠ c) (hX : color X = c) (hY : color Y = c) : color Z ≠ c := by
  intro hZ
  have hk := key h hXY hXZ hYZ hdXY hdYZ (by rw [hX, hY]) (by rw [hY, hZ])
  rw [hX] at hk
  exact hO hk

/-! ## Distances between translates -/

lemma dist_add_add (P a b : EuclideanSpace ℝ (Fin 2)) : dist (P + a) (P + b) = ‖a - b‖ := by
  rw [dist_eq_norm, add_sub_add_left_eq_sub]

lemma dist_self_add (P a : EuclideanSpace ℝ (Fin 2)) : dist P (P + a) = ‖a‖ := by
  have h := dist_add_add P 0 a
  rwa [add_zero, zero_sub, norm_neg] at h

/-! ## The chain of forced colours -/

/-- Points `A + i • u + j • p` have squared distance `(i ^ 2 + i * j + j ^ 2) * ‖u‖ ^ 2`
whenever `‖p‖ = ‖u‖` and `⟪u, p⟫ = ‖u‖ ^ 2 / 2`.  With `u = B - A` and `p` the third vertex
of the equilateral triangle on `AB`, this is the triangular lattice with all its metric data. -/
lemma chain (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {A u p : EuclideanSpace ℝ (Fin 2)} {c : Bool}
    (hu : u ≠ 0) (hp : ‖p‖ = ‖u‖) (hip : ⟪u, p⟫ = (1 / 2) * ‖u‖ ^ 2)
    (hA : color A = c) (hB : color (A + u) ≠ c) (hQp : color (A + p) ≠ c)
    (hQm : color (A + (u - p)) = c) : False := by
  have hu2 : (0 : ℝ) < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu) 2
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun i j => A + (i • u + j • p)
  have hd : ∀ (i j i' j' : ℝ),
      dist (X i j) (X i' j') ^ 2
        = ((i - i') ^ 2 + (i - i') * (j - j') + (j - j') ^ 2) * ‖u‖ ^ 2 := by
    intro i j i' j'
    show dist (A + (i • u + j • p)) (A + (i' • u + j' • p)) ^ 2 = _
    have hsub : (A + (i • u + j • p)) - (A + (i' • u + j' • p))
        = (i - i') • u + (j - j') • p := by
      rw [add_sub_add_left_eq_sub, add_sub_add_comm, sub_smul, sub_smul]
    rw [dist_eq_norm, hsub, norm_smul_add_smul_sq' hp hip]
  have hne : ∀ (i j i' j' : ℝ),
      0 < (i - i') ^ 2 + (i - i') * (j - j') + (j - j') ^ 2 → X i j ≠ X i' j' := by
    intro i j i' j' hk hij
    have hz : dist (X i j) (X i' j') ^ 2 = 0 := by rw [hij, dist_self]; norm_num
    rw [hd i j i' j'] at hz
    rcases mul_eq_zero.mp hz with h' | h'
    · exact absurd h' (ne_of_gt hk)
    · exact absurd h' (ne_of_gt hu2)
  have heq : ∀ (i j k l i' j' k' l' : ℝ),
      (i - k) ^ 2 + (i - k) * (j - l) + (j - l) ^ 2
        = (i' - k') ^ 2 + (i' - k') * (j' - l') + (j' - l') ^ 2 →
      dist (X i j) (X k l) = dist (X i' j') (X k' l') := by
    intro i j k l i' j' k' l' hh
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hd, hd, hh]
  have hA' : color (X 0 0) = c := by
    show color (A + ((0 : ℝ) • u + (0 : ℝ) • p)) = c
    simpa using hA
  have hB' : color (X 1 0) ≠ c := by
    show color (A + ((1 : ℝ) • u + (0 : ℝ) • p)) ≠ c
    simpa using hB
  have hQp' : color (X 0 1) ≠ c := by
    show color (A + ((0 : ℝ) • u + (1 : ℝ) • p)) ≠ c
    simpa using hQp
  have hQm' : color (X 1 (-1)) = c := by
    show color (A + ((1 : ℝ) • u + (-1 : ℝ) • p)) = c
    rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
    exact hQm
  have h1 : color (X (-1) 0) = c :=
    force_eq h (hne 1 0 0 1 (by norm_num)) (hne 1 0 (-1) 0 (by norm_num))
      (hne 0 1 (-1) 0 (by norm_num))
      (heq 0 0 1 0 0 0 0 1 (by norm_num)) (heq 0 0 0 1 0 0 (-1) 0 (by norm_num))
      hA' hB' hQp'
  have h2 : color (X (-1) 1) = c :=
    force_eq h (hne 1 0 0 1 (by norm_num)) (hne 1 0 (-1) 1 (by norm_num))
      (hne 0 1 (-1) 1 (by norm_num))
      (heq 0 0 1 0 0 0 0 1 (by norm_num)) (heq 0 0 0 1 0 0 (-1) 1 (by norm_num))
      hA' hB' hQp'
  have h3 : color (X 0 2) ≠ c :=
    force_ne h (hne (-1) 1 0 0 (by norm_num)) (hne (-1) 1 0 2 (by norm_num))
      (hne 0 0 0 2 (by norm_num))
      (heq 0 1 (-1) 1 0 1 0 0 (by norm_num)) (heq 0 1 0 0 0 1 0 2 (by norm_num))
      hQp' h2 hA'
  have h4 : color (X (-1) 2) ≠ c :=
    force_ne h (hne (-1) 1 0 0 (by norm_num)) (hne (-1) 1 (-1) 2 (by norm_num))
      (hne 0 0 (-1) 2 (by norm_num))
      (heq 0 1 (-1) 1 0 1 0 0 (by norm_num)) (heq 0 1 0 0 0 1 (-1) 2 (by norm_num))
      hQp' h2 hA'
  have h5 : color (X (-2) 1) ≠ c :=
    force_ne h (hne (-1) 0 1 (-1) (by norm_num)) (hne (-1) 0 (-2) 1 (by norm_num))
      (hne 1 (-1) (-2) 1 (by norm_num))
      (heq 0 2 (-1) 0 0 2 1 (-1) (by norm_num))
      (heq 0 2 1 (-1) 0 2 (-2) 1 (by norm_num))
      h3 h1 hQm'
  have h6 : color (X 0 2) = c :=
    force_eq h (hne (-2) 1 (-1) 2 (by norm_num)) (hne (-2) 1 0 2 (by norm_num))
      (hne (-1) 2 0 2 (by norm_num))
      (heq 1 (-1) (-2) 1 1 (-1) (-1) 2 (by norm_num))
      (heq 1 (-1) (-1) 2 1 (-1) 0 2 (by norm_num))
      hQm' h5 h4
  exact absurd h6 h3

lemma Bool.eq_of_ne {x y c : Bool} (hx : x ≠ c) (hy : y ≠ c) : x = y := by
  cases x <;> cases y <;> cases c <;> simp_all

/-- Two points of different colours lead to a contradiction. -/
lemma no_two_colors (h : ∀ s : Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2,
      (∀ i j : Fin 3, color (s.points i) = color (s.points j)) →
      color s.circumcenter = color (s.points 0))
    {P Q : EuclideanSpace ℝ (Fin 2)} (hPQ : P ≠ Q) (hne : color P ≠ color Q) : False := by
  set c : Bool := color P with hc
  have hPc : color P = c := hc.symm
  have hQc : color Q ≠ c := hne.symm
  set u : EuclideanSpace ℝ (Fin 2) := Q - P with hu
  have hu_ne : u ≠ 0 := by
    rw [hu, sub_ne_zero]; exact hPQ.symm
  have hQu : color (P + u) ≠ c := by
    rw [show P + u = Q from by rw [hu]; abel]
    exact hQc
  have hu2 : (0 : ℝ) < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.mpr hu_ne) 2
  set w : EuclideanSpace ℝ (Fin 2) := rot u with hw
  have hw_norm : ‖w‖ = ‖u‖ := by rw [hw]; exact rot_norm u
  have hw_inner : ⟪u, w⟫ = 0 := by rw [hw]; exact rot_inner u
  set p : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2) • w with hp
  have hp_norm : ‖p‖ = ‖u‖ := by
    rw [hp, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_smul_add_smul_sq hw_norm hw_inner]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [h3, sq_nonneg ‖u‖]
  have hp_inner : ⟪u, p⟫ = (1 / 2) * ‖u‖ ^ 2 := by
    rw [hp, inner_add_right, real_inner_smul_right, real_inner_smul_right, hw_inner,
      real_inner_self_eq_norm_sq]
    ring
  have hp_inner' : ⟪p, u⟫ = (1 / 2) * ‖u‖ ^ 2 := by rw [real_inner_comm]; exact hp_inner
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hp_norm
    exact (norm_pos_iff.mpr hu_ne).ne' hp_norm.symm
  have hup_norm : ‖u - p‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, hp_norm, hp_inner]
    ring
  have hup_inner : ⟪u, u - p⟫ = (1 / 2) * ‖u‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hp_inner]; ring
  have hup_ne : u - p ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hup_norm
    exact (norm_pos_iff.mpr hu_ne).ne' hup_norm.symm
  have h2p_sq : ‖(2 : ℝ) • p - u‖ ^ 2 = 3 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hp_norm, real_inner_smul_left, hp_inner']
    rw [Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have h2p_ne : (2 : ℝ) • p - u ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h2p_sq
    nlinarith [hu2]
  have hp_ne_up : p ≠ u - p := by
    intro hh
    have h2 : (2 : ℝ) • p = u := by
      rw [two_smul]; nth_rewrite 1 [hh]; abel
    exact h2p_ne (by rw [h2, sub_self])
  have hu_ne_p : u ≠ p := by
    intro hh; exact hup_ne (by rw [hh, sub_self])
  have hu_ne_up : u ≠ u - p := by
    intro hh
    have hp0 : p = 0 := by
      have h1 : p = u - (u - p) := (sub_sub_cancel u p).symm
      rw [h1, ← hh, sub_self]
    exact hp_ne hp0
  have hne_sub : ∀ a b : EuclideanSpace ℝ (Fin 2), a ≠ b → P + a ≠ P + b := by
    intro a b hab hh
    exact hab (add_left_cancel hh)
  have hP_Qp : P ≠ P + p := by
    have h := hne_sub p 0 hp_ne; simpa using h.symm
  have hP_Qm : P ≠ P + (u - p) := by
    have h := hne_sub (u - p) 0 hup_ne; simpa using h.symm
  have hQp_Qm : P + p ≠ P + (u - p) := hne_sub p (u - p) hp_ne_up
  have hQu_Qp : P + u ≠ P + p := hne_sub u p hu_ne_p
  have hQu_Qm : P + u ≠ P + (u - p) := hne_sub u (u - p) hu_ne_up
  by_cases hcase : color (P + p) = c
  · have hQm_ne : color (P + (u - p)) ≠ c := by
      intro hQm_eq
      have hk := key (O := P + u) (X := P) (Y := P + p) (Z := P + (u - p))
        h hP_Qp hP_Qm hQp_Qm
        (by rw [dist_comm, dist_self_add, dist_add_add, hup_norm])
        (by rw [dist_add_add, dist_add_add, sub_sub_cancel, hup_norm, hp_norm])
        (by rw [hPc, hcase]) (by rw [hcase, hQm_eq])
      rw [hPc] at hk
      exact hQu hk
    refine chain (A := P) (u := u) (p := u - p) h hu_ne hup_norm hup_inner hPc hQu hQm_ne ?_
    rw [sub_sub_cancel]
    exact hcase
  · have hQm_eq : color (P + (u - p)) = c := by
      by_contra hQm_ne
      have hk := key (O := P) (X := P + u) (Y := P + p) (Z := P + (u - p))
        h hQu_Qp hQu_Qm hQp_Qm
        (by rw [dist_self_add, dist_self_add, hp_norm])
        (by rw [dist_self_add, dist_self_add, hp_norm, hup_norm])
        (Bool.eq_of_ne hQu hcase) (Bool.eq_of_ne hcase hQm_ne)
      rw [hPc] at hk
      exact hQu hk.symm
    exact chain (A := P) (u := u) (p := p) h hu_ne hp_norm hp_inner hPc hQu hcase hQm_eq

end Submission.Helpers
