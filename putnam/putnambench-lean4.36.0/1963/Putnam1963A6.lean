import Mathlib

open Topology Filter

private lemma ellipse_mem_conic
    {F1 F2 H : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
    (hH : H ∈ E) :
    4 * r ^ 2 * dist F1 H ^ 2 =
      (r ^ 2 + dist F1 H ^ 2 - dist F2 H ^ 2) ^ 2 := by
  let a := dist F1 H
  let b := dist F2 H
  have hsum : dist F1 H + dist F2 H = r := by
    simpa [hE] using hH
  have hsum' : a + b = r := by
    simpa [a, b] using hsum
  change 4 * r ^ 2 * a ^ 2 = (r ^ 2 + a ^ 2 - b ^ 2) ^ 2
  rw [← hsum']
  ring

private lemma exists_lineMap_of_collinear_pair
    {P U V : EuclideanSpace ℝ (Fin 2)}
    (hcol : Collinear ℝ ({P, U, V} : Set (EuclideanSpace ℝ (Fin 2))))
    (hUV : U ≠ V) :
    ∃ t : ℝ, P = AffineMap.lineMap U V t := by
  have hmem : P ∈ affineSpan ℝ ({U, V} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hUV
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨t, ht⟩
  exact ⟨t, ht.symm⟩

private lemma midpoint_eq_of_lineMap_pair
    {U V P Q M : EuclideanSpace ℝ (Fin 2)}
    {s t : ℝ}
    (hM : M = midpoint ℝ U V)
    (hP : P = AffineMap.lineMap U V s)
    (hQ : Q = AffineMap.lineMap U V t)
    (hst : s + t = 1) :
    M = midpoint ℝ P Q := by
  subst M
  subst P
  subst Q
  have ht : t = 1 - s := by linarith
  ext i
  simp [midpoint_eq_smul_add, AffineMap.lineMap_apply_module, ht]
  ring

private noncomputable def ellipseConic
    (F1 F2 : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (X : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * r ^ 2 * ‖X - F1‖ ^ 2 -
    (r ^ 2 + ‖X - F1‖ ^ 2 - ‖X - F2‖ ^ 2) ^ 2

private lemma line_conic_eval
    (F1 F2 X Y : EuclideanSpace ℝ (Fin 2)) (r t : ℝ) :
    ellipseConic F1 F2 r (AffineMap.lineMap X Y t)
      =
    (1 - t) * ellipseConic F1 F2 r X + t * ellipseConic F1 F2 r Y
      + 4 * (r ^ 2 * ‖Y - X‖ ^ 2 - inner ℝ (Y - X) (F2 - F1) ^ 2) * t * (t - 1) := by
  have h1 : AffineMap.lineMap X Y t - F1 = (X - F1) + t • (Y - X) := by
    rw [AffineMap.lineMap_apply_module']; abel
  have h2 : AffineMap.lineMap X Y t - F2 = (X - F2) + t • (Y - X) := by
    rw [AffineMap.lineMap_apply_module']; abel
  have h3 : Y - F1 = (X - F1) + (Y - X) := by abel
  have h4 : Y - F2 = (X - F2) + (Y - X) := by abel
  have hin : inner ℝ (X - F1) (Y - X) = inner ℝ (X - F2) (Y - X) + inner ℝ (Y - X) (F2 - F1) := by
    rw [show X - F1 = (X - F2) + (F2 - F1) by abel, inner_add_left,
      real_inner_comm (F2 - F1) (Y - X)]
  unfold ellipseConic
  rw [h1, h2, h3, h4]
  simp only [norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hin]
  ring

private lemma conic_line_coeff_pos
    {F1 F2 X Y : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : r > dist F1 F2) (hXY : X ≠ Y) :
    0 < r ^ 2 * ‖Y - X‖ ^ 2 - inner ℝ (Y - X) (F2 - F1) ^ 2 := by
  let v := Y - X
  let d := F2 - F1
  have hv : v ≠ 0 := by
    simp [v, sub_eq_zero, hXY.symm]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg hr
  have hdlt : ‖d‖ < r := by
    simpa [d, dist_eq_norm, norm_sub_rev] using hr
  have hprod : ‖v‖ * ‖d‖ < ‖v‖ * r :=
    mul_lt_mul_of_pos_left hdlt hvpos
  have hle := abs_real_inner_le_norm v d
  have habs : |inner ℝ v d| < ‖v‖ * r := lt_of_le_of_lt hle hprod
  have hsq : (inner ℝ v d) ^ 2 < (‖v‖ * r) ^ 2 := by
    have hnonneg : 0 ≤ ‖v‖ * r := mul_nonneg (norm_nonneg _) hrpos.le
    nlinarith [sq_abs (inner ℝ v d), abs_nonneg (inner ℝ v d)]
  nlinarith [hsq]

private lemma ellipse_mem_conic_zero
    {F1 F2 H : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
    (hH : H ∈ E) :
    ellipseConic F1 F2 r H = 0 := by
  have hquad :
      4 * r ^ 2 * dist F1 H ^ 2 =
        (r ^ 2 + dist F1 H ^ 2 - dist F2 H ^ 2) ^ 2 :=
    ellipse_mem_conic hE hH
  unfold ellipseConic
  have hquad' :
      4 * r ^ 2 * ‖H - F1‖ ^ 2 =
        (r ^ 2 + ‖H - F1‖ ^ 2 - ‖H - F2‖ ^ 2) ^ 2 := by
    simpa [dist_eq_norm, norm_sub_rev] using hquad
  rw [hquad']
  ring

private lemma ellipse_line_two_points
    {F1 F2 X Y Z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
    (hr : r > dist F1 F2)
    (hX : X ∈ E) (hY : Y ∈ E) (hXY : X ≠ Y)
    (hZ : Z ∈ E)
    (hcol : Collinear ℝ ({Z, X, Y} : Set (EuclideanSpace ℝ (Fin 2)))) :
    Z = X ∨ Z = Y := by
  have hmem : Z ∈ affineSpan ℝ ({X, Y} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hXY
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨t, ht⟩
  have hqX := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hX
  have hqY := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hY
  have hqZ := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hZ
  have hline := line_conic_eval F1 F2 X Y r t
  rw [← ht] at hqZ
  rw [hline, hqX, hqY] at hqZ
  have hpos := conic_line_coeff_pos (F1 := F1) (F2 := F2) (X := X) (Y := Y) (r := r) hr hXY
  have hcoeff : 4 * (r ^ 2 * ‖Y - X‖ ^ 2 - inner ℝ (Y - X) (F2 - F1) ^ 2) ≠ 0 := by
    nlinarith
  have ht01 : t = 0 ∨ t = 1 := by
    have : t * (t - 1) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp this with ht0 | ht1
    · exact Or.inl ht0
    · exact Or.inr (sub_eq_zero.mp ht1)
  rcases ht01 with rfl | rfl
  · left
    have hXZ : X = Z := by simpa [AffineMap.lineMap_apply_module] using ht
    exact hXZ.symm
  · right
    have hYZ : Y = Z := by simpa [AffineMap.lineMap_apply_module] using ht
    exact hYZ.symm

private noncomputable def ellipseQuadCoeff
    (F1 F2 : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (r ^ 2 * ‖v‖ ^ 2 - inner ℝ v (F2 - F1) ^ 2)

private noncomputable def ellipseLinCoeff
    (F1 F2 : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (M v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  8 * r ^ 2 * inner ℝ (M - F1) v -
    4 * (r ^ 2 + ‖M - F1‖ ^ 2 - ‖M - F2‖ ^ 2) * inner ℝ v (F2 - F1)

private lemma conic_add
    (F1 F2 M v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ellipseConic F1 F2 r (M + v)
      =
    ellipseConic F1 F2 r M + ellipseLinCoeff F1 F2 r M v +
      ellipseQuadCoeff F1 F2 r v := by
  simp [ellipseConic, ellipseLinCoeff, ellipseQuadCoeff, EuclideanSpace.norm_sq_eq,
    PiLp.inner_apply]
  ring_nf

private lemma linCoeff_add
    (F1 F2 M v w : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ellipseLinCoeff F1 F2 r M (v + w) =
      ellipseLinCoeff F1 F2 r M v + ellipseLinCoeff F1 F2 r M w := by
  simp [ellipseLinCoeff, inner_add_right, inner_add_left]
  ring

private lemma linCoeff_smul
    (F1 F2 M v : EuclideanSpace ℝ (Fin 2)) (r a : ℝ) :
    ellipseLinCoeff F1 F2 r M (a • v) =
      a * ellipseLinCoeff F1 F2 r M v := by
  simp [ellipseLinCoeff, real_inner_smul_right, real_inner_smul_left]
  ring

private lemma linCoeff_neg
    (F1 F2 M v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ellipseLinCoeff F1 F2 r M (-v) =
      - ellipseLinCoeff F1 F2 r M v := by
  simpa using linCoeff_smul F1 F2 M v r (-1)

private lemma quadCoeff_smul
    (F1 F2 v : EuclideanSpace ℝ (Fin 2)) (r a : ℝ) :
    ellipseQuadCoeff F1 F2 r (a • v) =
      a ^ 2 * ellipseQuadCoeff F1 F2 r v := by
  simp [ellipseQuadCoeff, norm_smul, real_inner_smul_left, Real.norm_eq_abs]
  rw [mul_pow, sq_abs]
  ring_nf

private lemma quadCoeff_neg
    (F1 F2 v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ellipseQuadCoeff F1 F2 r (-v) =
      ellipseQuadCoeff F1 F2 r v := by
  simpa using quadCoeff_smul F1 F2 v r (-1)

private lemma quadCoeff_pos
    {F1 F2 v : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : r > dist F1 F2) (hv : v ≠ 0) :
    0 < ellipseQuadCoeff F1 F2 r v := by
  have h := conic_line_coeff_pos (F1 := F1) (F2 := F2) (X := 0) (Y := v) (r := r) hr
    (by simpa using hv.symm)
  simpa [ellipseQuadCoeff] using (mul_pos (by norm_num : (0 : ℝ) < 4) h)

private lemma two_roots_on_ray
    (F1 F2 M v : EuclideanSpace ℝ (Fin 2)) (r a : ℝ)
    (h1 : ellipseConic F1 F2 r (M + v) = 0)
    (ha : ellipseConic F1 F2 r (M + a • v) = 0)
    (ha1 : a ≠ 1) :
    ellipseConic F1 F2 r M = ellipseQuadCoeff F1 F2 r v * a ∧
      a * ellipseLinCoeff F1 F2 r M v + ellipseConic F1 F2 r M * (1 + a) = 0 := by
  have e1 : ellipseConic F1 F2 r M + ellipseLinCoeff F1 F2 r M v +
      ellipseQuadCoeff F1 F2 r v = 0 := by
    simpa [conic_add] using h1
  have ea : ellipseConic F1 F2 r M + a * ellipseLinCoeff F1 F2 r M v +
      a ^ 2 * ellipseQuadCoeff F1 F2 r v = 0 := by
    simpa [conic_add, linCoeff_smul, quadCoeff_smul] using ha
  have hfactor : (a - 1) *
      (ellipseLinCoeff F1 F2 r M v + (a + 1) * ellipseQuadCoeff F1 F2 r v) = 0 := by
    nlinarith
  have hlin :
      ellipseLinCoeff F1 F2 r M v + (a + 1) * ellipseQuadCoeff F1 F2 r v = 0 := by
    exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr ha1)
  have hq : ellipseConic F1 F2 r M = ellipseQuadCoeff F1 F2 r v * a := by
    nlinarith
  constructor
  · exact hq
  · calc
      a * ellipseLinCoeff F1 F2 r M v + ellipseConic F1 F2 r M * (1 + a)
          = a * (ellipseLinCoeff F1 F2 r M v +
              (a + 1) * ellipseQuadCoeff F1 F2 r v) := by
              rw [hq]
              ring
      _ = 0 := by rw [hlin, mul_zero]

private lemma symmetric_roots_on_line
    (F1 F2 M v : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hpos : 0 < ellipseQuadCoeff F1 F2 r v)
    (hplus : ellipseConic F1 F2 r (M + v) = 0)
    (hminus : ellipseConic F1 F2 r (M - v) = 0) :
    ellipseLinCoeff F1 F2 r M v = 0 ∧
      ellipseConic F1 F2 r M = - ellipseQuadCoeff F1 F2 r v ∧
      ellipseConic F1 F2 r M ≠ 0 := by
  have eplus : ellipseConic F1 F2 r M + ellipseLinCoeff F1 F2 r M v +
      ellipseQuadCoeff F1 F2 r v = 0 := by
    simpa [conic_add] using hplus
  have eminus : ellipseConic F1 F2 r M - ellipseLinCoeff F1 F2 r M v +
      ellipseQuadCoeff F1 F2 r v = 0 := by
    simpa [sub_eq_add_neg, conic_add, linCoeff_neg, quadCoeff_neg] using hminus
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

private lemma affineIndependent_of_not_collinear
    {M A C : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    AffineIndependent ℝ ![M, A, C] := by
  rw [affineIndependent_iff_not_collinear_set]
  simpa using h

private noncomputable def conicAffineBasis
    {M A C : EuclideanSpace ℝ (Fin 2)}
    (h : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    AffineBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 2)) := by
  let p : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![M, A, C]
  have hind : AffineIndependent ℝ p := by
    change AffineIndependent ℝ ![M, A, C]
    exact affineIndependent_of_not_collinear h
  exact
    { toFun := p
      ind' := hind
      tot' := (hind.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp) }

private lemma coord_AC
    {M A C P : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hAC : A ≠ C)
    (hP : Collinear ℝ ({P, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (conicAffineBasis hnot).coord 1 P + (conicAffineBasis hnot).coord 2 P = 1 := by
  let b := conicAffineBasis hnot
  have hmem : P ∈ affineSpan ℝ ({A, C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hP.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAC
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨t, ht⟩
  have h1A : (conicAffineBasis hnot).coord 1 A = 1 := by
    change (conicAffineBasis hnot).coord 1 ((conicAffineBasis hnot) 1) = 1
    exact AffineBasis.coord_apply_eq _ _
  have h1C : (conicAffineBasis hnot).coord 1 C = 0 := by
    change (conicAffineBasis hnot).coord 1 ((conicAffineBasis hnot) 2) = 0
    exact AffineBasis.coord_apply_ne _ (by decide : (1 : Fin 3) ≠ 2)
  have h2A : (conicAffineBasis hnot).coord 2 A = 0 := by
    change (conicAffineBasis hnot).coord 2 ((conicAffineBasis hnot) 1) = 0
    exact AffineBasis.coord_apply_ne _ (by decide : (2 : Fin 3) ≠ 1)
  have h2C : (conicAffineBasis hnot).coord 2 C = 1 := by
    change (conicAffineBasis hnot).coord 2 ((conicAffineBasis hnot) 2) = 1
    exact AffineBasis.coord_apply_eq _ _
  rw [← ht]
  simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, h1A, h1C, h2A, h2C]

private lemma coord_BD
    {M A B C D Q : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBD : B ≠ D)
    (hB2 : (conicAffineBasis hnot).coord 2 B = 0)
    (hD1 : (conicAffineBasis hnot).coord 1 D = 0)
    (hQ : Collinear ℝ ({Q, B, D} : Set (EuclideanSpace ℝ (Fin 2)))) :
    (conicAffineBasis hnot).coord 2 D * (conicAffineBasis hnot).coord 1 Q +
        (conicAffineBasis hnot).coord 1 B * (conicAffineBasis hnot).coord 2 Q =
      (conicAffineBasis hnot).coord 1 B * (conicAffineBasis hnot).coord 2 D := by
  let b := conicAffineBasis hnot
  have hmem : Q ∈ affineSpan ℝ ({B, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hQ.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hBD
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hmem
  rcases hmem with ⟨t, ht⟩
  rw [← ht]
  simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hB2, hD1]
  ring

private lemma coord_UV
    {M A C U V X : EuclideanSpace ℝ (Fin 2)}
    {s : ℝ}
    (hnot : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2))))
    (hMuv : M = midpoint ℝ U V)
    (hX : X = AffineMap.lineMap U V s) :
    (conicAffineBasis hnot).coord 1 X =
        (1 - 2 * s) * (conicAffineBasis hnot).coord 1 U ∧
      (conicAffineBasis hnot).coord 2 X =
        (1 - 2 * s) * (conicAffineBasis hnot).coord 2 U := by
  let b := conicAffineBasis hnot
  have h1M : b.coord 1 M = 0 := by
    change b.coord 1 (b 0) = 0
    exact AffineBasis.coord_apply_ne _ (by decide : (1 : Fin 3) ≠ 0)
  have h2M : b.coord 2 M = 0 := by
    change b.coord 2 (b 0) = 0
    exact AffineBasis.coord_apply_ne _ (by decide : (2 : Fin 3) ≠ 0)
  have hmid1 : b.coord 1 M = midpoint ℝ (b.coord 1 U) (b.coord 1 V) := by
    rw [hMuv]
    exact AffineMap.map_midpoint (b.coord 1) U V
  have hmid2 : b.coord 2 M = midpoint ℝ (b.coord 2 U) (b.coord 2 V) := by
    rw [hMuv]
    exact AffineMap.map_midpoint (b.coord 2) U V
  have hV1 : b.coord 1 V = - b.coord 1 U := by
    have hsum := midpoint_add_self (R := ℝ) (b.coord 1 U) (b.coord 1 V)
    rw [← hmid1, h1M, zero_add] at hsum
    linarith
  have hV2 : b.coord 2 V = - b.coord 2 U := by
    have hsum := midpoint_add_self (R := ℝ) (b.coord 2 U) (b.coord 2 V)
    rw [← hmid2, h2M, zero_add] at hsum
    linarith
  subst X
  constructor
  · simp [b, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hV1]
    ring
  · simp [b, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, hV2]
    ring

private lemma vsub_coord_decomp
    {M A C X : EuclideanSpace ℝ (Fin 2)}
    (hnot : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X - M =
      (conicAffineBasis hnot).coord 1 X • (A - M) +
        (conicAffineBasis hnot).coord 2 X • (C - M) := by
  let b := conicAffineBasis hnot
  have hcombX := AffineBasis.linear_combination_coord_eq_self b X
  have hsumX := AffineBasis.sum_coord_apply_eq_one b X
  rw [Fin.sum_univ_three] at hcombX hsumX
  change b.coord 0 X • M + b.coord 1 X • A + b.coord 2 X • C = X at hcombX
  change b.coord 0 X + b.coord 1 X + b.coord 2 X = 1 at hsumX
  have hcoord0 : b.coord 0 X = 1 - b.coord 1 X - b.coord 2 X := by
    linarith
  calc
    X - M =
        (b.coord 0 X • M + b.coord 1 X • A + b.coord 2 X • C) - M := by
          rw [hcombX]
    _ = b.coord 1 X • (A - M) + b.coord 2 X • (C - M) := by
          ext i
          simp
          rw [hcoord0]
          ring

private lemma final_scalar
    {qM b d m n τ μ LA LC : ℝ}
    (hA : b * LA + qM * (1 + b) = 0)
    (hC : d * LC + qM * (1 + d) = 0)
    (hlin : m * LA + n * LC = 0)
    (hqM : qM ≠ 0)
    (hb : b ≠ 0)
    (hd : d ≠ 0)
    (hP : τ * (m + n) = 1)
    (hQ : μ * (d * m + b * n) = b * d) :
    τ + μ = 0 := by
  have hnumq : qM * (m * d * (1 + b) + n * b * (1 + d)) = 0 := by
    calc
      qM * (m * d * (1 + b) + n * b * (1 + d))
          = m * d * (b * LA + qM * (1 + b)) +
              n * b * (d * LC + qM * (1 + d)) -
              b * d * (m * LA + n * LC) := by ring
      _ = 0 := by rw [hA, hC, hlin]; ring
  have hnum : m * d * (1 + b) + n * b * (1 + d) = 0 :=
    eq_zero_of_ne_zero_of_mul_left_eq_zero hqM hnumq
  have hden : d * m + b * n = - (b * d) * (m + n) := by
    nlinarith
  have hQ' : μ * (-(b * d) * (m + n)) = b * d := by
    rwa [hden] at hQ
  have hbd : b * d ≠ 0 := mul_ne_zero hb hd
  have hmun : μ * (m + n) = -1 := by
    have hmul : (b * d) * (μ * (m + n) + 1) = 0 := by
      nlinarith
    have hzero : μ * (m + n) + 1 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hbd
    linarith
  have hmn : m + n ≠ 0 := by
    intro hmn
    rw [hmn, mul_zero] at hP
    norm_num at hP
  have hsumprod : (τ + μ) * (m + n) = 0 := by
    nlinarith
  exact (mul_eq_zero.mp hsumprod).resolve_right hmn

private lemma same_line_chord_segment_eq
    {F1 F2 X Y Z W : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
    (hr : r > dist F1 F2)
    (hX : X ∈ E) (hY : Y ∈ E) (hXY : X ≠ Y)
    (hZ : Z ∈ E) (hW : W ∈ E) (hZW : Z ≠ W)
    (hZline : Z ∈ affineSpan ℝ ({X, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hWline : W ∈ affineSpan ℝ ({X, Y} : Set (EuclideanSpace ℝ (Fin 2)))) :
    segment ℝ Z W = segment ℝ X Y := by
  have hcolZ : Collinear ℝ ({Z, X, Y} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hZline
  have hcolW : Collinear ℝ ({W, X, Y} : Set (EuclideanSpace ℝ (Fin 2))) :=
    collinear_insert_of_mem_affineSpan_pair hWline
  have hz := ellipse_line_two_points (F1 := F1) (F2 := F2) (r := r) hE hr hX hY hXY hZ hcolZ
  have hw := ellipse_line_two_points (F1 := F1) (F2 := F2) (r := r) hE hr hX hY hXY hW hcolW
  rcases hz with rfl | rfl
  · rcases hw with rfl | rfl
    · exact (hZW rfl).elim
    · rfl
  · rcases hw with rfl | rfl
    · simpa using segment_symm ℝ Z W
    · exact (hZW rfl).elim

/--
Let $U$ and $V$ be distinct points on an ellipse, with $M$ the midpoint of chord $\overline{UV}$, and let $\overline{AB}$ and $\overline{CD}$ be any two other chords through $M$. If line $UV$ intersects line $AC$ at $P$ and line $BD$ at $Q$, prove that $M$ is the midpoint of segment $\overline{PQ}$.
-/
theorem putnam_1963_a6
(F1 F2 U V A B C D P Q : EuclideanSpace ℝ (Fin 2))
(r : ℝ)
(E : Set (EuclideanSpace ℝ (Fin 2)))
(hE : E = {H : EuclideanSpace ℝ (Fin 2) | dist F1 H + dist F2 H = r})
(M : EuclideanSpace ℝ (Fin 2))
(hMuv : M = midpoint ℝ U V)
(hr : r > dist F1 F2)
(hUV : U ∈ E ∧ V ∈ E ∧ U ≠ V)
(hAB : A ∈ E ∧ B ∈ E ∧ A ≠ B)
(hCD : C ∈ E ∧ D ∈ E ∧ C ≠ D)
(hAC : A ≠ C)
(hBD : B ≠ D)
(hdistinct : segment ℝ A B ≠ segment ℝ U V ∧ segment ℝ C D ≠ segment ℝ U V ∧ segment ℝ A B ≠ segment ℝ C D)
(hM : M ∈ segment ℝ A B ∧ M ∈ segment ℝ C D)
(hP : Collinear ℝ {P, A, C} ∧ Collinear ℝ {P, U, V})
(hQ : Collinear ℝ {Q, B, D} ∧ Collinear ℝ {Q, U, V})
: M = midpoint ℝ P Q := by
  have hqU := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hUV.1
  have hqV := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hUV.2.1
  have hqA := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hAB.1
  have hqB := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hAB.2.1
  have hqC := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hCD.1
  have hqD := ellipse_mem_conic_zero (F1 := F1) (F2 := F2) (r := r) hE hCD.2.1
  let u := U - M
  have hUM : U ≠ M := by
    intro hUM
    have hmid : midpoint ℝ U V = U := by
      exact hMuv.symm.trans hUM.symm
    exact hUV.2.2 ((midpoint_eq_left_iff (R := ℝ)).mp hmid)
  have hu0 : u ≠ 0 := by
    simpa [u, sub_eq_zero] using hUM
  have hUroot : ellipseConic F1 F2 r (M + u) = 0 := by
    simpa [u] using hqU
  have hVexpr : M - u = V := by
    have hsum : M + M = U + V := by
      simp [hMuv, midpoint_add_self (R := ℝ) U V]
    dsimp [u]
    ext i
    have hi := congr_arg (fun X : EuclideanSpace ℝ (Fin 2) => X i) hsum
    simp at hi ⊢
    linarith
  have hVroot : ellipseConic F1 F2 r (M - u) = 0 := by
    rw [hVexpr]
    exact hqV
  have hquadUpos := quadCoeff_pos (F1 := F1) (F2 := F2) (r := r) hr hu0
  have hsym := symmetric_roots_on_line F1 F2 M u r hquadUpos hUroot hVroot
  have hlinU : ellipseLinCoeff F1 F2 r M u = 0 := hsym.1
  have hqMne : ellipseConic F1 F2 r M ≠ 0 := hsym.2.2
  have hAneM : A ≠ M := by
    intro h
    exact hqMne (by simpa [h] using hqA)
  have hBneM : B ≠ M := by
    intro h
    exact hqMne (by simpa [h] using hqB)
  have hCneM : C ≠ M := by
    intro h
    exact hqMne (by simpa [h] using hqC)
  have hDneM : D ≠ M := by
    intro h
    exact hqMne (by simpa [h] using hqD)
  have hMABline : M ∈ affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hseg := hM.1
    rw [segment_eq_image_lineMap] at hseg
    rcases hseg with ⟨t, ht, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t A B
  have hMCDline : M ∈ affineSpan ℝ ({C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hseg := hM.2
    rw [segment_eq_image_lineMap] at hseg
    rcases hseg with ⟨t, ht, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t C D
  have hnot : ¬ Collinear ℝ ({M, A, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    have hClineMA : C ∈ affineSpan ℝ ({M, A} : Set (EuclideanSpace ℝ (Fin 2))) :=
      hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hAneM.symm
    have hlineMAAB :
        affineSpan ℝ ({M, A} : Set (EuclideanSpace ℝ (Fin 2))) =
          affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hMABline (left_mem_affineSpan_pair ℝ A B) hAneM.symm
    have hClineAB : C ∈ affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rwa [hlineMAAB] at hClineMA
    have hlineCMAB :
        affineSpan ℝ ({C, M} : Set (EuclideanSpace ℝ (Fin 2))) =
          affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hClineAB hMABline hCneM
    have hlineCMCD :
        affineSpan ℝ ({C, M} : Set (EuclideanSpace ℝ (Fin 2))) =
          affineSpan ℝ ({C, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ C D) hMCDline hCneM
    have hDlineAB : D ∈ affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hlineCMAB, hlineCMCD]
      exact right_mem_affineSpan_pair ℝ C D
    have hseg := same_line_chord_segment_eq (F1 := F1) (F2 := F2) (r := r) hE hr
      hAB.1 hAB.2.1 hAB.2.2 hCD.1 hCD.2.1 hCD.2.2 hClineAB hDlineAB
    exact hdistinct.2.2 hseg.symm
  let vA := A - M
  let vC := C - M
  have hlineMAAB :
      affineSpan ℝ ({M, A} : Set (EuclideanSpace ℝ (Fin 2))) =
        affineSpan ℝ ({A, B} : Set (EuclideanSpace ℝ (Fin 2))) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hMABline (left_mem_affineSpan_pair ℝ A B) hAneM.symm
  have hBlineMA : B ∈ affineSpan ℝ ({M, A} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hlineMAAB]
    exact right_mem_affineSpan_pair ℝ A B
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hBlineMA
  rcases hBlineMA with ⟨b, hbmap⟩
  have hbexpr : B = M + b • vA := by
    rw [← hbmap]
    simp [vA, AffineMap.lineMap_apply_module']
    abel
  have hb_ne_one : b ≠ 1 := by
    intro hb1
    have hBA : B = A := by
      rw [← hbmap, hb1]
      simp [AffineMap.lineMap_apply_module]
    exact hAB.2.2 hBA.symm
  have hb_ne_zero : b ≠ 0 := by
    intro hb0
    have hBM : B = M := by
      rw [← hbmap, hb0]
      simp [AffineMap.lineMap_apply_module]
    exact hBneM hBM
  have hAroot : ellipseConic F1 F2 r (M + vA) = 0 := by
    simpa [vA] using hqA
  have hBroot : ellipseConic F1 F2 r (M + b • vA) = 0 := by
    rw [← hbexpr]
    exact hqB
  have hrelA := two_roots_on_ray F1 F2 M vA r b hAroot hBroot hb_ne_one
  have hlineCMCD :
      affineSpan ℝ ({M, C} : Set (EuclideanSpace ℝ (Fin 2))) =
        affineSpan ℝ ({C, D} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hline :
        affineSpan ℝ ({C, M} : Set (EuclideanSpace ℝ (Fin 2))) =
          affineSpan ℝ ({C, D} : Set (EuclideanSpace ℝ (Fin 2))) :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ C D) hMCDline hCneM
    simpa [Set.pair_comm] using hline
  have hDlineMC : D ∈ affineSpan ℝ ({M, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hlineCMCD]
    exact right_mem_affineSpan_pair ℝ C D
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hDlineMC
  rcases hDlineMC with ⟨d, hdmap⟩
  have hdexpr : D = M + d • vC := by
    rw [← hdmap]
    simp [vC, AffineMap.lineMap_apply_module']
    abel
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    have hDC : D = C := by
      rw [← hdmap, hd1]
      simp [AffineMap.lineMap_apply_module]
    exact hCD.2.2 hDC.symm
  have hd_ne_zero : d ≠ 0 := by
    intro hd0
    have hDM : D = M := by
      rw [← hdmap, hd0]
      simp [AffineMap.lineMap_apply_module]
    exact hDneM hDM
  have hCroot : ellipseConic F1 F2 r (M + vC) = 0 := by
    simpa [vC] using hqC
  have hDroot : ellipseConic F1 F2 r (M + d • vC) = 0 := by
    rw [← hdexpr]
    exact hqD
  have hrelC := two_roots_on_ray F1 F2 M vC r d hCroot hDroot hd_ne_one
  let basis := conicAffineBasis hnot
  let m := basis.coord 1 U
  let n := basis.coord 2 U
  have hudecomp : u = m • vA + n • vC := by
    dsimp [u, m, n, basis, vA, vC]
    exact vsub_coord_decomp hnot
  have hlin_decomp :
      ellipseLinCoeff F1 F2 r M u =
        m * ellipseLinCoeff F1 F2 r M vA + n * ellipseLinCoeff F1 F2 r M vC := by
    rw [hudecomp, linCoeff_add, linCoeff_smul, linCoeff_smul]
  have hlinScalar : m * ellipseLinCoeff F1 F2 r M vA + n * ellipseLinCoeff F1 F2 r M vC = 0 := by
    rwa [← hlin_decomp]
  rcases exists_lineMap_of_collinear_pair hP.2 hUV.2.2 with ⟨s, hsP⟩
  rcases exists_lineMap_of_collinear_pair hQ.2 hUV.2.2 with ⟨t, htQ⟩
  let τ := 1 - 2 * s
  let μ := 1 - 2 * t
  have hPUV := coord_UV (M := M) (A := A) (C := C) (U := U) (V := V) (X := P)
    (s := s) hnot hMuv hsP
  have hQUV := coord_UV (M := M) (A := A) (C := C) (U := U) (V := V) (X := Q)
    (s := t) hnot hMuv htQ
  have hPAC := coord_AC (M := M) (A := A) (C := C) (P := P) hnot hAC hP.1
  have hPscalar : τ * (m + n) = 1 := by
    dsimp [τ, m, n] at hPUV ⊢
    calc
      τ * (basis.coord 1 U + basis.coord 2 U)
          = basis.coord 1 P + basis.coord 2 P := by
              rw [hPUV.1, hPUV.2]
              ring
      _ = 1 := hPAC
  have hB1 : basis.coord 1 B = b := by
    rw [← hbmap]
    have h1M : basis.coord 1 M = 0 := by
      change basis.coord 1 (basis 0) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (1 : Fin 3) ≠ 0)
    have h1A : basis.coord 1 A = 1 := by
      change basis.coord 1 (basis 1) = 1
      exact AffineBasis.coord_apply_eq _ _
    simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, h1M, h1A]
  have hB2 : basis.coord 2 B = 0 := by
    rw [← hbmap]
    have h2M : basis.coord 2 M = 0 := by
      change basis.coord 2 (basis 0) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (2 : Fin 3) ≠ 0)
    have h2A : basis.coord 2 A = 0 := by
      change basis.coord 2 (basis 1) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (2 : Fin 3) ≠ 1)
    simp [AffineMap.apply_lineMap, h2M, h2A]
  have hD1 : basis.coord 1 D = 0 := by
    rw [← hdmap]
    have h1M : basis.coord 1 M = 0 := by
      change basis.coord 1 (basis 0) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (1 : Fin 3) ≠ 0)
    have h1C : basis.coord 1 C = 0 := by
      change basis.coord 1 (basis 2) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (1 : Fin 3) ≠ 2)
    simp [AffineMap.apply_lineMap, h1M, h1C]
  have hD2 : basis.coord 2 D = d := by
    rw [← hdmap]
    have h2M : basis.coord 2 M = 0 := by
      change basis.coord 2 (basis 0) = 0
      exact AffineBasis.coord_apply_ne _ (by decide : (2 : Fin 3) ≠ 0)
    have h2C : basis.coord 2 C = 1 := by
      change basis.coord 2 (basis 2) = 1
      exact AffineBasis.coord_apply_eq _ _
    simp [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring, h2M, h2C]
  have hQBD := coord_BD (M := M) (A := A) (B := B) (C := C) (D := D) (Q := Q)
    hnot hBD (by simpa using hB2) (by simpa using hD1) hQ.1
  have hQscalar : μ * (d * m + b * n) = b * d := by
    dsimp [μ, m, n] at hQUV ⊢
    rw [hB1, hD2] at hQBD
    calc
      μ * (d * basis.coord 1 U + b * basis.coord 2 U)
          = d * basis.coord 1 Q + b * basis.coord 2 Q := by
              rw [hQUV.1, hQUV.2]
              ring
      _ = b * d := hQBD
  have htau_mu : τ + μ = 0 :=
    final_scalar hrelA.2 hrelC.2 hlinScalar hqMne hb_ne_zero hd_ne_zero hPscalar hQscalar
  have hst : s + t = 1 := by
    dsimp [τ, μ] at htau_mu
    linarith
  exact midpoint_eq_of_lineMap_pair hMuv hsP htQ hst
