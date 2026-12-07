import Mathlib

open Set
open scoped EuclideanGeometry

noncomputable section

private abbrev putnam_1971_a3_E := EuclideanSpace ℝ (Fin 2)

private def putnam_1971_a3_toE (p : ℝ × ℝ) : putnam_1971_a3_E :=
  WithLp.toLp 2 ![p.1, p.2]

private lemma putnam_1971_a3_toE_injective : Function.Injective putnam_1971_a3_toE := by
  intro p q h
  have hfun : ![p.1, p.2] = ![q.1, q.2] := WithLp.toLp_injective 2 h
  exact Prod.ext (by simpa using congrFun hfun 0) (by simpa using congrFun hfun 1)

private lemma putnam_1971_a3_dist_toE (p q : ℝ × ℝ) :
    dist (putnam_1971_a3_toE p) (putnam_1971_a3_toE q) =
      √((p.1 - q.1)^2 + (p.2 - q.2)^2) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  simp [putnam_1971_a3_toE, Fin.sum_univ_two, Real.norm_eq_abs, sq]

private lemma putnam_1971_a3_sin_mul_dists_toE (a b c : ℝ × ℝ) :
    Real.sin (∠ (putnam_1971_a3_toE a) (putnam_1971_a3_toE b) (putnam_1971_a3_toE c)) *
      (dist (putnam_1971_a3_toE a) (putnam_1971_a3_toE b) *
        dist (putnam_1971_a3_toE c) (putnam_1971_a3_toE b)) =
    |(a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1)| := by
  rw [EuclideanGeometry.angle]
  simp only [vsub_eq_sub]
  rw [dist_eq_norm, dist_eq_norm]
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm]
  rw [show
      inner ℝ (putnam_1971_a3_toE a - putnam_1971_a3_toE b)
          (putnam_1971_a3_toE a - putnam_1971_a3_toE b) *
        inner ℝ (putnam_1971_a3_toE c - putnam_1971_a3_toE b)
          (putnam_1971_a3_toE c - putnam_1971_a3_toE b) -
        inner ℝ (putnam_1971_a3_toE a - putnam_1971_a3_toE b)
          (putnam_1971_a3_toE c - putnam_1971_a3_toE b) *
        inner ℝ (putnam_1971_a3_toE a - putnam_1971_a3_toE b)
          (putnam_1971_a3_toE c - putnam_1971_a3_toE b) =
        ((a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1))^2 by
    repeat rw [PiLp.inner_apply]
    simp [putnam_1971_a3_toE, Fin.sum_univ_two, sq]
    ring]
  rw [Real.sqrt_sq_eq_abs]

/--
The three vertices of a triangle of sides $a,b,c$ are lattice points and lie on a circle of radius $R$. Show that $abc \geq 2R$.
-/
theorem putnam_1971_a3
    (a b c : ℝ × ℝ)
    (R : ℝ)
    (habclattice : a.1 = round a.1 ∧ a.2 = round a.2 ∧ b.1 = round b.1 ∧ b.2 = round b.2 ∧ c.1 = round c.1 ∧ c.2 = round c.2)
    (habcneq : a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hR : R > 0)
    (hcircle : ∃ C : ℝ × ℝ,
      √((a.1 - C.1)^2 + (a.2 - C.2)^2) = R ∧
      √((b.1 - C.1)^2 + (b.2 - C.2)^2) = R ∧
      √((c.1 - C.1)^2 + (c.2 - C.2)^2) = R) :
    (√((a.1 - b.1)^2 + (a.2 - b.2)^2)) * (√((a.1 - c.1)^2 + (a.2 - c.2)^2)) * (√((b.1 - c.1)^2 + (b.2 - c.2)^2)) ≥ 2 * R :=
  by
  classical
  rcases habclattice with ⟨ha1, ha2, hb1, hb2, hc1, hc2⟩
  rcases hcircle with ⟨O, hAO, hBO, hCO⟩
  let A := putnam_1971_a3_toE a
  let B := putnam_1971_a3_toE b
  let Cpt := putnam_1971_a3_toE c
  let Oe := putnam_1971_a3_toE O
  have hAB : A ≠ B := fun h => habcneq.1 (putnam_1971_a3_toE_injective h)
  have hAC : A ≠ Cpt := fun h => habcneq.2.1 (putnam_1971_a3_toE_injective h)
  have hBC : B ≠ Cpt := fun h => habcneq.2.2 (putnam_1971_a3_toE_injective h)
  have hcos : EuclideanGeometry.Cospherical ({A, B, Cpt} : Set putnam_1971_a3_E) := by
    refine ⟨Oe, R, ?_⟩
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp | hp | hp
    · subst p
      simpa [A, Oe, putnam_1971_a3_dist_toE] using hAO
    · subst p
      simpa [B, Oe, putnam_1971_a3_dist_toE] using hBO
    · subst p
      simpa [Cpt, Oe, putnam_1971_a3_dist_toE] using hCO
  have hind : AffineIndependent ℝ ![A, B, Cpt] :=
    hcos.affineIndependent_of_ne hAB hAC hBC
  let t : Affine.Triangle ℝ putnam_1971_a3_E := ⟨![A, B, Cpt], hind⟩
  have hOspan : Oe ∈ affineSpan ℝ (Set.range t.points) := by
    dsimp [t]
    have hspan : affineSpan ℝ (Set.range (![A, B, Cpt] : Fin 3 → putnam_1971_a3_E)) =
        (⊤ : AffineSubspace ℝ putnam_1971_a3_E) := by
      refine hind.affineSpan_eq_of_le_of_card_eq_finrank_add_one ?_ ?_
      · exact le_top
      · rw [AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
        norm_num
    rw [hspan]
    simp
  have hR_circ : R = t.circumradius := by
    refine t.eq_circumradius_of_dist_eq hOspan ?_
    intro i
    fin_cases i <;> simp [t, A, B, Cpt, Oe, putnam_1971_a3_dist_toE, hAO, hBO, hCO]
  have hncol : ¬ Collinear ℝ ({A, B, Cpt} : Set (EuclideanSpace ℝ (Fin 2))) := by
    exact (affineIndependent_iff_not_collinear_set).1 hind
  have hsin_pos : 0 < Real.sin (∠ A B Cpt) :=
    Real.sin_pos_of_pos_of_lt_pi
      (EuclideanGeometry.angle_pos_of_not_collinear hncol)
      (EuclideanGeometry.angle_lt_pi_of_not_collinear hncol)
  have hformula : dist A Cpt / Real.sin (∠ A B Cpt) = 2 * R := by
    have hf := Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius
      (t := t) (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
    have hf' : dist A Cpt / Real.sin (∠ A B Cpt) = 2 * t.circumradius := by
      simpa [t] using hf
    simpa [hR_circ] using hf'
  have hAC_eq : dist A Cpt = 2 * R * Real.sin (∠ A B Cpt) := by
    rw [div_eq_iff hsin_pos.ne'] at hformula
    simpa [mul_assoc] using hformula
  let d : ℝ := (a.1 - b.1) * (c.2 - b.2) - (a.2 - b.2) * (c.1 - b.1)
  have harea : Real.sin (∠ A B Cpt) * (dist A B * dist Cpt B) = |d| := by
    simpa [A, B, Cpt, d] using putnam_1971_a3_sin_mul_dists_toE a b c
  have hd_abs_pos : 0 < |d| := by
    have hABpos : 0 < dist A B := dist_pos.mpr hAB
    have hCBpos : 0 < dist Cpt B := dist_pos.mpr hBC.symm
    have hpos : 0 < Real.sin (∠ A B Cpt) * (dist A B * dist Cpt B) :=
      mul_pos hsin_pos (mul_pos hABpos hCBpos)
    simpa [harea] using hpos
  let D : ℤ := (round a.1 - round b.1) * (round c.2 - round b.2) -
    (round a.2 - round b.2) * (round c.1 - round b.1)
  have hd_cast : d = (D : ℝ) := by
    dsimp [d, D]
    rw [ha1, ha2, hb1, hb2, hc1, hc2]
    norm_num
  have hD_ne : D ≠ 0 := by
    have hd_ne : d ≠ 0 := abs_pos.mp hd_abs_pos
    intro hD
    apply hd_ne
    simp [hd_cast, hD]
  have hd_abs_ge_one : (1 : ℝ) ≤ |d| := by
    have hDabs : (1 : ℝ) ≤ |(D : ℝ)| := by
      exact_mod_cast Int.one_le_abs hD_ne
    simpa [hd_cast] using hDabs
  have hprod_eq : dist A B * dist A Cpt * dist B Cpt = 2 * R * |d| := by
    calc
      dist A B * dist A Cpt * dist B Cpt
          = 2 * R * (Real.sin (∠ A B Cpt) * (dist A B * dist Cpt B)) := by
              rw [hAC_eq, dist_comm B Cpt]
              ring
      _ = 2 * R * |d| := by rw [harea]
  have hprod_ge : dist A B * dist A Cpt * dist B Cpt ≥ 2 * R := by
    rw [hprod_eq]
    have h2R_nonneg : 0 ≤ 2 * R := by nlinarith [hR]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hd_abs_ge_one h2R_nonneg
  simpa [A, B, Cpt, putnam_1971_a3_dist_toE] using hprod_ge
