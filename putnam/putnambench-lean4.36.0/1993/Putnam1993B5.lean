import Mathlib

private lemma putnam_1993_b5_sq_modEq_eight_of_odd {n : ℤ} (hn : Odd n) :
    n ^ 2 ≡ 1 [ZMOD 8] := by
  rcases hn with ⟨k, rfl⟩
  rcases Int.even_mul_succ_self k with ⟨t, ht⟩
  rw [show (2 * k + 1) ^ 2 = 8 * t + 1 by nlinarith]
  simp

private lemma putnam_1993_b5_two_mul_sq_modEq_sixteen_of_odd {n : ℤ} (hn : Odd n) :
    2 * n ^ 2 ≡ 2 [ZMOD 16] := by
  rcases hn with ⟨k, rfl⟩
  rcases Int.even_mul_succ_self k with ⟨t, ht⟩
  rw [show 2 * (2 * k + 1) ^ 2 = 16 * t + 2 by nlinarith]
  simp

private lemma putnam_1993_b5_sq_modEq_sixteen_of_modEq_eight_one {x : ℤ}
    (hx : x ≡ 1 [ZMOD 8]) :
    x * x ≡ 1 [ZMOD 16] := by
  rw [Int.modEq_iff_add_fac] at hx
  rcases hx with ⟨t, ht⟩
  have hx' : x = 1 - 8 * t := by omega
  rw [hx']
  rw [Int.modEq_iff_dvd]
  use t - 4 * t * t
  ring

private lemma putnam_1993_b5_two_mul_prod_modEq_sixteen_of_modEq_eight_one {x y z : ℤ}
    (hx : x ≡ 1 [ZMOD 8]) (hy : y ≡ 1 [ZMOD 8]) (hz : z ≡ 1 [ZMOD 8]) :
    2 * (x * y * z) ≡ 2 [ZMOD 16] := by
  have hprod8 : x * y * z ≡ 1 [ZMOD 8] := by
    simpa using (hx.mul hy).mul hz
  have h2 := hprod8.mul_left' (c := 2)
  simpa [mul_assoc] using h2

private lemma putnam_1993_b5_det_modEq_four {a b c d e f : ℤ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (hd : Odd d) (he : Odd e) (hf : Odd f) :
    Matrix.det !![2 * a ^ 2, a ^ 2 + b ^ 2 - d ^ 2, a ^ 2 + c ^ 2 - e ^ 2;
                  a ^ 2 + b ^ 2 - d ^ 2, 2 * b ^ 2, b ^ 2 + c ^ 2 - f ^ 2;
                  a ^ 2 + c ^ 2 - e ^ 2, b ^ 2 + c ^ 2 - f ^ 2, 2 * c ^ 2]
      ≡ 4 [ZMOD 16] := by
  set A : ℤ := 2 * a ^ 2
  set B : ℤ := 2 * b ^ 2
  set C : ℤ := 2 * c ^ 2
  set X : ℤ := a ^ 2 + b ^ 2 - d ^ 2
  set Y : ℤ := a ^ 2 + c ^ 2 - e ^ 2
  set Z : ℤ := b ^ 2 + c ^ 2 - f ^ 2
  have hA : A ≡ 2 [ZMOD 16] := by
    simpa [A] using putnam_1993_b5_two_mul_sq_modEq_sixteen_of_odd ha
  have hB : B ≡ 2 [ZMOD 16] := by
    simpa [B] using putnam_1993_b5_two_mul_sq_modEq_sixteen_of_odd hb
  have hC : C ≡ 2 [ZMOD 16] := by
    simpa [C] using putnam_1993_b5_two_mul_sq_modEq_sixteen_of_odd hc
  have hX8 : X ≡ 1 [ZMOD 8] := by
    simpa [X] using
      ((putnam_1993_b5_sq_modEq_eight_of_odd ha).add
        (putnam_1993_b5_sq_modEq_eight_of_odd hb)).sub
        (putnam_1993_b5_sq_modEq_eight_of_odd hd)
  have hY8 : Y ≡ 1 [ZMOD 8] := by
    simpa [Y] using
      ((putnam_1993_b5_sq_modEq_eight_of_odd ha).add
        (putnam_1993_b5_sq_modEq_eight_of_odd hc)).sub
        (putnam_1993_b5_sq_modEq_eight_of_odd he)
  have hZ8 : Z ≡ 1 [ZMOD 8] := by
    simpa [Z] using
      ((putnam_1993_b5_sq_modEq_eight_of_odd hb).add
        (putnam_1993_b5_sq_modEq_eight_of_odd hc)).sub
        (putnam_1993_b5_sq_modEq_eight_of_odd hf)
  have hXsq : X * X ≡ 1 [ZMOD 16] :=
    putnam_1993_b5_sq_modEq_sixteen_of_modEq_eight_one hX8
  have hYsq : Y * Y ≡ 1 [ZMOD 16] :=
    putnam_1993_b5_sq_modEq_sixteen_of_modEq_eight_one hY8
  have hZsq : Z * Z ≡ 1 [ZMOD 16] :=
    putnam_1993_b5_sq_modEq_sixteen_of_modEq_eight_one hZ8
  have hABC : A * B * C ≡ 8 [ZMOD 16] := by
    simpa using (hA.mul hB).mul hC
  have hAZZ : A * Z * Z ≡ 2 [ZMOD 16] := by
    simpa [mul_assoc] using hA.mul hZsq
  have hXXC : X * X * C ≡ 2 [ZMOD 16] := by
    simpa [mul_assoc] using hXsq.mul hC
  have hYYB : Y * B * Y ≡ 2 [ZMOD 16] := by
    have hBY : B * (Y * Y) ≡ 2 [ZMOD 16] := by
      simpa using hB.mul hYsq
    simpa [mul_assoc, mul_comm, mul_left_comm] using hBY
  have hmix : X * Z * Y + Y * X * Z ≡ 2 [ZMOD 16] := by
    have htwo : 2 * (X * Y * Z) ≡ 2 [ZMOD 16] :=
      putnam_1993_b5_two_mul_prod_modEq_sixteen_of_modEq_eight_one hX8 hY8 hZ8
    simpa [two_mul, mul_assoc, mul_comm, mul_left_comm] using htwo
  have hdetExpr :
      A * B * C - A * Z * Z - X * X * C + X * Z * Y + Y * X * Z - Y * B * Y
        ≡ 4 [ZMOD 16] := by
    simpa [add_assoc] using (((hABC.sub hAZZ).sub hXXC).add hmix).sub hYYB
  rw [Matrix.det_fin_three]
  simpa [A, B, C, X, Y, Z] using hdetExpr

private lemma putnam_1993_b5_gram_det_zero
    (r : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    Matrix.det (fun i j => inner ℝ (r i) (r j)) = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => inner ℝ (r i) (r j)
  have hdep : ¬ LinearIndependent ℝ r := by
    intro hli
    have hle : Fintype.card (Fin 3) ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) :=
      hli.fintype_card_le_finrank
    norm_num [finrank_euclideanSpace_fin] at hle
  have hrowsDep : ¬ LinearIndependent ℝ (fun i => M i) := by
    rw [Fintype.not_linearIndependent_iff] at hdep ⊢
    rcases hdep with ⟨c, hc0, i, hci⟩
    refine ⟨c, ?_, i, hci⟩
    ext j
    have hinner : inner ℝ (∑ i, c i • r i) (r j) = 0 := by
      rw [hc0]
      simp
    simpa [M, sum_inner, Finset.sum_apply, real_inner_smul_left] using hinner
  have hMdet : M.det = 0 :=
    Matrix.det_eq_zero_of_not_linearIndependent_rows hrowsDep
  simpa [M] using hMdet

private lemma putnam_1993_b5_inner_sub_self_eq_sq_of_dist
    {x z : EuclideanSpace ℝ (Fin 2)} {m : ℤ}
    (h : dist x z = (m : ℝ)) :
    inner ℝ (x - z) (x - z) = (m : ℝ) ^ 2 := by
  calc
    inner ℝ (x - z) (x - z) = ‖x - z‖ ^ 2 := real_inner_self_eq_norm_sq _
    _ = dist x z ^ 2 := by rw [dist_eq_norm]
    _ = (m : ℝ) ^ 2 := by rw [h]

private lemma putnam_1993_b5_two_inner_sub_eq_int_of_dist
    {x y z : EuclideanSpace ℝ (Fin 2)} {m n k : ℤ}
    (hx : dist x z = (m : ℝ)) (hy : dist y z = (n : ℝ))
    (hxy : dist x y = (k : ℝ)) :
    2 * inner ℝ (x - z) (y - z) = ((m ^ 2 + n ^ 2 - k ^ 2 : ℤ) : ℝ) := by
  have hxnorm : ‖x - z‖ * ‖x - z‖ = (m : ℝ) ^ 2 := by
    calc
      ‖x - z‖ * ‖x - z‖ = ‖x - z‖ ^ 2 := by ring
      _ = dist x z ^ 2 := by rw [dist_eq_norm]
      _ = (m : ℝ) ^ 2 := by rw [hx]
  have hynorm : ‖y - z‖ * ‖y - z‖ = (n : ℝ) ^ 2 := by
    calc
      ‖y - z‖ * ‖y - z‖ = ‖y - z‖ ^ 2 := by ring
      _ = dist y z ^ 2 := by rw [dist_eq_norm]
      _ = (n : ℝ) ^ 2 := by rw [hy]
  have hxynorm : ‖(x - z) - (y - z)‖ * ‖(x - z) - (y - z)‖ = (k : ℝ) ^ 2 := by
    have hsub : (x - z) - (y - z) = x - y := by abel
    calc
      ‖(x - z) - (y - z)‖ * ‖(x - z) - (y - z)‖ =
          ‖x - y‖ * ‖x - y‖ := by rw [hsub]
      _ = ‖x - y‖ ^ 2 := by ring
      _ = dist x y ^ 2 := by rw [dist_eq_norm]
      _ = (k : ℝ) ^ 2 := by rw [hxy]
  have hpol :=
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
      (x - z) (y - z)
  have hcast : ((m ^ 2 + n ^ 2 - k ^ 2 : ℤ) : ℝ) =
      (m : ℝ) ^ 2 + (n : ℝ) ^ 2 - (k : ℝ) ^ 2 := by
    norm_num
  nlinarith

/--
Show there do not exist four points in the Euclidean plane such that the pairwise distances between the points are all odd integers.
-/
theorem putnam_1993_b5:
  ¬∃ p : Fin 4 → (EuclideanSpace ℝ (Fin 2)),
    ∀ i j, i ≠ j →
      (∃ n : ℤ, dist (p i) (p j) = n ∧ Odd n) := by
  rintro ⟨p, hp⟩
  obtain ⟨a, ha_dist, ha_odd⟩ := hp (1 : Fin 4) 0 (by decide)
  obtain ⟨b, hb_dist, hb_odd⟩ := hp (2 : Fin 4) 0 (by decide)
  obtain ⟨c, hc_dist, hc_odd⟩ := hp (3 : Fin 4) 0 (by decide)
  obtain ⟨d, hd_dist, hd_odd⟩ := hp (1 : Fin 4) 2 (by decide)
  obtain ⟨e, he_dist, he_odd⟩ := hp (1 : Fin 4) 3 (by decide)
  obtain ⟨f, hf_dist, hf_odd⟩ := hp (2 : Fin 4) 3 (by decide)
  let u : EuclideanSpace ℝ (Fin 2) := p 1 - p 0
  let v : EuclideanSpace ℝ (Fin 2) := p 2 - p 0
  let w : EuclideanSpace ℝ (Fin 2) := p 3 - p 0
  let A : Matrix (Fin 3) (Fin 3) ℤ :=
    !![2 * a ^ 2, a ^ 2 + b ^ 2 - d ^ 2, a ^ 2 + c ^ 2 - e ^ 2;
       a ^ 2 + b ^ 2 - d ^ 2, 2 * b ^ 2, b ^ 2 + c ^ 2 - f ^ 2;
       a ^ 2 + c ^ 2 - e ^ 2, b ^ 2 + c ^ 2 - f ^ 2, 2 * c ^ 2]
  let r : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![u, v, w]
  let G : Matrix (Fin 3) (Fin 3) ℝ := fun i j => inner ℝ (r i) (r j)
  have hGdet : G.det = 0 := by
    simpa [G] using putnam_1993_b5_gram_det_zero r
  have huu : inner ℝ u u = (a : ℝ) ^ 2 := by
    simpa [u] using
      putnam_1993_b5_inner_sub_self_eq_sq_of_dist
        (x := p (1 : Fin 4)) (z := p 0) ha_dist
  have hvv : inner ℝ v v = (b : ℝ) ^ 2 := by
    simpa [v] using
      putnam_1993_b5_inner_sub_self_eq_sq_of_dist
        (x := p (2 : Fin 4)) (z := p 0) hb_dist
  have hww : inner ℝ w w = (c : ℝ) ^ 2 := by
    simpa [w] using
      putnam_1993_b5_inner_sub_self_eq_sq_of_dist
        (x := p (3 : Fin 4)) (z := p 0) hc_dist
  have huv : 2 * inner ℝ u v = ((a ^ 2 + b ^ 2 - d ^ 2 : ℤ) : ℝ) := by
    simpa [u, v] using
      putnam_1993_b5_two_inner_sub_eq_int_of_dist
        (x := p (1 : Fin 4)) (y := p (2 : Fin 4)) (z := p 0)
        ha_dist hb_dist hd_dist
  have huw : 2 * inner ℝ u w = ((a ^ 2 + c ^ 2 - e ^ 2 : ℤ) : ℝ) := by
    simpa [u, w] using
      putnam_1993_b5_two_inner_sub_eq_int_of_dist
        (x := p (1 : Fin 4)) (y := p (3 : Fin 4)) (z := p 0)
        ha_dist hc_dist he_dist
  have hvw : 2 * inner ℝ v w = ((b ^ 2 + c ^ 2 - f ^ 2 : ℤ) : ℝ) := by
    simpa [v, w] using
      putnam_1993_b5_two_inner_sub_eq_int_of_dist
        (x := p (2 : Fin 4)) (y := p (3 : Fin 4)) (z := p 0)
        hb_dist hc_dist hf_dist
  have h00 : ((2 * a ^ 2 : ℤ) : ℝ) = 2 * inner ℝ u u := by
    rw [huu]
    norm_num
  have h11 : ((2 * b ^ 2 : ℤ) : ℝ) = 2 * inner ℝ v v := by
    rw [hvv]
    norm_num
  have h22 : ((2 * c ^ 2 : ℤ) : ℝ) = 2 * inner ℝ w w := by
    rw [hww]
    norm_num
  have h01 : ((a ^ 2 + b ^ 2 - d ^ 2 : ℤ) : ℝ) = 2 * inner ℝ u v := huv.symm
  have h10 : ((a ^ 2 + b ^ 2 - d ^ 2 : ℤ) : ℝ) = 2 * inner ℝ v u := by
    simpa [real_inner_comm] using h01
  have h02 : ((a ^ 2 + c ^ 2 - e ^ 2 : ℤ) : ℝ) = 2 * inner ℝ u w := huw.symm
  have h20 : ((a ^ 2 + c ^ 2 - e ^ 2 : ℤ) : ℝ) = 2 * inner ℝ w u := by
    simpa [real_inner_comm] using h02
  have h12 : ((b ^ 2 + c ^ 2 - f ^ 2 : ℤ) : ℝ) = 2 * inner ℝ v w := hvw.symm
  have h21 : ((b ^ 2 + c ^ 2 - f ^ 2 : ℤ) : ℝ) = 2 * inner ℝ w v := by
    simpa [real_inner_comm] using h12
  have hAmod : A.det ≡ 4 [ZMOD 16] := by
    simpa [A] using
      putnam_1993_b5_det_modEq_four ha_odd hb_odd hc_odd hd_odd he_odd hf_odd
  have hAdet_zero : A.det = 0 := by
    have hcast_eq : (Int.castRingHom ℝ).mapMatrix A = (2 : ℝ) • G := by
      ext i j
      rw [Matrix.smul_apply]
      fin_cases i <;> fin_cases j
      · simpa [A, G, r] using h00
      · simpa [A, G, r] using h01
      · simpa [A, G, r] using h02
      · simpa [A, G, r] using h10
      · simpa [A, G, r] using h11
      · simpa [A, G, r] using h12
      · simpa [A, G, r] using h20
      · simpa [A, G, r] using h21
      · simpa [A, G, r] using h22
    have hcast_det : ((A.det : ℤ) : ℝ) = 0 := by
      calc
        ((A.det : ℤ) : ℝ) = Matrix.det ((Int.castRingHom ℝ).mapMatrix A) := by
          simpa using RingHom.map_det (Int.castRingHom ℝ) A
        _ = Matrix.det ((2 : ℝ) • G) := by rw [hcast_eq]
        _ = (2 : ℝ) ^ Fintype.card (Fin 3) * G.det := by
          rw [Matrix.det_smul]
        _ = 0 := by rw [hGdet, mul_zero]
    exact Int.cast_eq_zero.mp hcast_det
  rw [hAdet_zero] at hAmod
  norm_num [Int.ModEq] at hAmod
