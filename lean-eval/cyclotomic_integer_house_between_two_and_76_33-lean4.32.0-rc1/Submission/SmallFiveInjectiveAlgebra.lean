import Submission.SmallFiveOnePairResidual

namespace Submission.SmallFiveInjectiveAlgebra

set_option maxRecDepth 100000

lemma four_root_trace_relation
    (x X z Z : ℂ)
    (hxX : x * X = 1)
    (hzZ : z * Z = 1)
    (hcross : x * z + X * Z = 1) :
    (x + X) ^ 2 + (z + Z) ^ 2 -
        (x + X) * (z + Z) = 3 := by
  have hB :
      x * Z + X * z = (x + X) * (z + Z) - 1 := by
    linear_combination -hcross
  have hprod :
      (x * z + X * Z) * (x * Z + X * z) =
        (x + X) ^ 2 + (z + Z) ^ 2 - 4 := by
    calc
      (x * z + X * Z) * (x * Z + X * z) =
          x ^ 2 * (z * Z) + (x * X) * z ^ 2 +
            (x * X) * Z ^ 2 + X ^ 2 * (z * Z) := by ring
      _ = x ^ 2 + z ^ 2 + Z ^ 2 + X ^ 2 := by
        rw [hxX, hzZ]
        ring
      _ = (x + X) ^ 2 + (z + Z) ^ 2 - 4 := by
        linear_combination -2 * hxX - 2 * hzZ
  rw [hcross, one_mul, hB] at hprod
  linear_combination -hprod

lemma four_root_fourth_rewrite
    (x X z Z : ℂ)
    (hxX : x * X = 1)
    (hzZ : z * Z = 1)
    (hcross : x * z + X * Z = 1) :
    180 + 20 * (z ^ 3 * X + Z ^ 3 * x +
      z * x ^ 3 + Z * X ^ 3) -
        (x + X + z + Z) ^ 4 =
      111 + 11 * ((x + X) * (z + Z)) ^ 2 -
        38 * ((x + X) * (z + Z)) +
        20 * (2 - (x + X) * (z + Z)) * (x + X) ^ 2 := by
  let U : ℂ := x + X
  let T : ℂ := z + Z
  let P : ℂ := U * T
  have hB : x * Z + X * z = P - 1 := by
    dsimp only [P, U, T]
    linear_combination -hcross
  have hrel : U ^ 2 + T ^ 2 - P = 3 := by
    have hprod :
        (x * z + X * Z) * (x * Z + X * z) =
          U ^ 2 + T ^ 2 - 4 := by
      calc
        (x * z + X * Z) * (x * Z + X * z) =
            x ^ 2 * (z * Z) + (x * X) * z ^ 2 +
              (x * X) * Z ^ 2 + X ^ 2 * (z * Z) := by ring
        _ = x ^ 2 + z ^ 2 + Z ^ 2 + X ^ 2 := by
          rw [hxX, hzZ]
          ring
        _ = U ^ 2 + T ^ 2 - 4 := by
          dsimp only [U, T]
          linear_combination -2 * hxX - 2 * hzZ
    rw [hcross, one_mul, hB] at hprod
    linear_combination -hprod
  have hxquad : x ^ 2 = U * x - 1 := by
    dsimp only [U]
    linear_combination -hxX
  have hXquad : X ^ 2 = U * X - 1 := by
    dsimp only [U]
    linear_combination -hxX
  have hzquad : z ^ 2 = T * z - 1 := by
    dsimp only [T]
    linear_combination -hzZ
  have hZquad : Z ^ 2 = T * Z - 1 := by
    dsimp only [T]
    linear_combination -hzZ
  have hxcube : x ^ 3 = (U ^ 2 - 1) * x - U := by
    calc
      x ^ 3 = x * x ^ 2 := by ring
      _ = x * (U * x - 1) := by rw [hxquad]
      _ = U * x ^ 2 - x := by ring
      _ = U * (U * x - 1) - x := by rw [hxquad]
      _ = _ := by ring
  have hXcube : X ^ 3 = (U ^ 2 - 1) * X - U := by
    calc
      X ^ 3 = X * X ^ 2 := by ring
      _ = X * (U * X - 1) := by rw [hXquad]
      _ = U * X ^ 2 - X := by ring
      _ = U * (U * X - 1) - X := by rw [hXquad]
      _ = _ := by ring
  have hzcube : z ^ 3 = (T ^ 2 - 1) * z - T := by
    calc
      z ^ 3 = z * z ^ 2 := by ring
      _ = z * (T * z - 1) := by rw [hzquad]
      _ = T * z ^ 2 - z := by ring
      _ = T * (T * z - 1) - z := by rw [hzquad]
      _ = _ := by ring
  have hZcube : Z ^ 3 = (T ^ 2 - 1) * Z - T := by
    calc
      Z ^ 3 = Z * Z ^ 2 := by ring
      _ = Z * (T * Z - 1) := by rw [hZquad]
      _ = T * Z ^ 2 - Z := by ring
      _ = T * (T * Z - 1) - Z := by rw [hZquad]
      _ = _ := by ring
  have hS :
      z ^ 3 * X + Z ^ 3 * x + z * x ^ 3 + Z * X ^ 3 =
        (T ^ 2 - 1) * (x * Z + X * z) - T * U +
          (U ^ 2 - 1) * (x * z + X * Z) - U * T := by
    rw [hzcube, hZcube, hxcube, hXcube]
    ring
  rw [hS, hB, hcross]
  have hsum : x + X + z + Z = U + T := by
    dsimp only [U, T]
    ring
  rw [hsum]
  have hsum_sq : (U + T) ^ 2 = 3 + 3 * P := by
    dsimp only [P] at hrel ⊢
    linear_combination hrel
  rw [show (U + T) ^ 4 = ((U + T) ^ 2) ^ 2 by ring, hsum_sq]
  dsimp only [P] at hrel ⊢
  linear_combination
    (20 * (U * T - 1)) * hrel

lemma left_pattern_power_identities
    (y z Z D : ℂ)
    (hy5 : y ^ 5 = 1)
    (hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0)
    (hzZ : z * Z = 1)
    (hskew : (z - Z) ^ 2 = -1)
    (hD : D ^ 2 = 1) :
    let x := Z + D
    let X := z + D
    let A₁ := y * x + y ^ 2 * z + y ^ 3 * Z + y ^ 4 * X
    let A₂ := y ^ 2 * x + y ^ 4 * z + y * Z + y ^ 3 * X
    let A₃ := y ^ 3 * x + y * z + y ^ 4 * Z + y ^ 2 * X
    let A₄ := y ^ 4 * x + y ^ 3 * z + y ^ 2 * Z + y * X
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
        14 + 2 * D * (z + Z) ∧
      A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
        152 + 64 * D * (z + Z) := by
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  have hzZ' : Z * z = 1 := by rw [mul_comm]; exact hzZ
  have hsum2 : z ^ 2 + Z ^ 2 = 1 := by
    linear_combination hskew + 2 * hzZ
  have hsum3 : z ^ 3 + Z ^ 3 = 0 := by
    calc
      z ^ 3 + Z ^ 3 =
          (z + Z) * (z ^ 2 + Z ^ 2 - z * Z) := by ring
      _ = 0 := by rw [hsum2, hzZ]; ring
  have hsum4 : z ^ 4 + Z ^ 4 = -1 := by
    calc
      z ^ 4 + Z ^ 4 =
          (z ^ 2 + Z ^ 2) ^ 2 - 2 * (z * Z) ^ 2 := by ring
      _ = -1 := by rw [hsum2, hzZ]; norm_num
  have hD3 : D ^ 3 = D := by
    calc D ^ 3 = D ^ 2 * D := by ring
      _ = D := by rw [hD, one_mul]
  have hD4 : D ^ 4 = 1 := by
    calc D ^ 4 = (D ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hD, one_pow]
  have hZDzz : Z * D * z ^ 2 = D * z := by
    calc
      Z * D * z ^ 2 = D * (Z * z) * z := by ring
      _ = D * z := by rw [hzZ']; ring
  have hZD2z : Z * D ^ 2 * z = D ^ 2 := by
    calc
      Z * D ^ 2 * z = D ^ 2 * (Z * z) := by ring
      _ = D ^ 2 := by rw [hzZ', mul_one]
  have hZ2Dz : Z ^ 2 * D * z = Z * D := by
    calc
      Z ^ 2 * D * z = Z * D * (Z * z) := by ring
      _ = Z * D := by rw [hzZ', mul_one]
  have hZ2z2 : Z ^ 2 * z ^ 2 = 1 := by
    calc
      Z ^ 2 * z ^ 2 = (Z * z) ^ 2 := by ring
      _ = 1 := by rw [hzZ', one_pow]
  have hZz3 : Z * z ^ 3 = z ^ 2 := by
    calc
      Z * z ^ 3 = (Z * z) * z ^ 2 := by ring
      _ = z ^ 2 := by rw [hzZ', one_mul]
  have hZ3z : Z ^ 3 * z = Z ^ 2 := by
    calc
      Z ^ 3 * z = Z ^ 2 * (Z * z) := by ring
      _ = Z ^ 2 := by rw [hzZ', mul_one]
  dsimp only
  constructor
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5]
    norm_num
    rw [hy4]
    ring_nf
    linear_combination -4 * hskew + 4 * hzZ + 6 * hD
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
      pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
      pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
      pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5,
      pow_eq_pow_mod 15 hy5, pow_eq_pow_mod 16 hy5]
    norm_num
    rw [hy4]
    ring_nf
    calc
      _ = 266 + 64 * D * (z + Z) -
            44 * D * (z ^ 3 + Z ^ 3) -
            110 * (z ^ 2 + Z ^ 2) +
            4 * (z ^ 4 + Z ^ 4) := by
              rw [hZDzz, hZD2z, hZ2Dz, hZ2z2, hZz3, hZ3z,
                hD, hD3, hD4]
              ring
      _ = _ := by rw [hsum2, hsum3, hsum4]; ring

lemma right_pattern_power_identities
    (y x X D : ℂ)
    (hy5 : y ^ 5 = 1)
    (hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0)
    (hxX : x * X = 1)
    (hskew : (x - X) ^ 2 = -1)
    (hD : D ^ 2 = 1) :
    let z := X - D
    let Z := x - D
    let A₁ := y * x + y ^ 2 * z + y ^ 3 * Z + y ^ 4 * X
    let A₂ := y ^ 2 * x + y ^ 4 * z + y * Z + y ^ 3 * X
    let A₃ := y ^ 3 * x + y * z + y ^ 4 * Z + y ^ 2 * X
    let A₄ := y ^ 4 * x + y ^ 3 * z + y ^ 2 * Z + y * X
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
        14 - 2 * D * (x + X) ∧
      A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
        92 - 4 * D * (x + X) := by
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  have hxX' : X * x = 1 := by rw [mul_comm]; exact hxX
  have hsum2 : x ^ 2 + X ^ 2 = 1 := by
    linear_combination hskew + 2 * hxX
  have hsum3 : x ^ 3 + X ^ 3 = 0 := by
    calc
      x ^ 3 + X ^ 3 =
          (x + X) * (x ^ 2 + X ^ 2 - x * X) := by ring
      _ = 0 := by rw [hsum2, hxX]; ring
  have hsum4 : x ^ 4 + X ^ 4 = -1 := by
    calc
      x ^ 4 + X ^ 4 =
          (x ^ 2 + X ^ 2) ^ 2 - 2 * (x * X) ^ 2 := by ring
      _ = -1 := by rw [hsum2, hxX]; norm_num
  have hD3 : D ^ 3 = D := by
    calc D ^ 3 = D ^ 2 * D := by ring
      _ = D := by rw [hD, one_mul]
  have hD4 : D ^ 4 = 1 := by
    calc D ^ 4 = (D ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hD, one_pow]
  have hXDxx : X * D * x ^ 2 = D * x := by
    calc
      X * D * x ^ 2 = D * (X * x) * x := by ring
      _ = D * x := by rw [hxX']; ring
  have hXD2x : X * D ^ 2 * x = D ^ 2 := by
    calc
      X * D ^ 2 * x = D ^ 2 * (X * x) := by ring
      _ = D ^ 2 := by rw [hxX', mul_one]
  have hX2Dx : X ^ 2 * D * x = X * D := by
    calc
      X ^ 2 * D * x = X * D * (X * x) := by ring
      _ = X * D := by rw [hxX', mul_one]
  have hX2x2 : X ^ 2 * x ^ 2 = 1 := by
    calc
      X ^ 2 * x ^ 2 = (X * x) ^ 2 := by ring
      _ = 1 := by rw [hxX', one_pow]
  have hXx3 : X * x ^ 3 = x ^ 2 := by
    calc
      X * x ^ 3 = (X * x) * x ^ 2 := by ring
      _ = x ^ 2 := by rw [hxX', one_mul]
  have hX3x : X ^ 3 * x = X ^ 2 := by
    calc
      X ^ 3 * x = X ^ 2 * (X * x) := by ring
      _ = X ^ 2 := by rw [hxX', mul_one]
  have hxDX2 : x * D * X ^ 2 = D * X := by
    calc
      x * D * X ^ 2 = D * (x * X) * X := by ring
      _ = D * X := by rw [hxX]; ring
  have hxD2X : x * D ^ 2 * X = D ^ 2 := by
    calc
      x * D ^ 2 * X = D ^ 2 * (x * X) := by ring
      _ = D ^ 2 := by rw [hxX, mul_one]
  have hx2DX : x ^ 2 * D * X = x * D := by
    calc
      x ^ 2 * D * X = x * D * (x * X) := by ring
      _ = x * D := by rw [hxX, mul_one]
  have hx2X2 : x ^ 2 * X ^ 2 = 1 := by
    calc
      x ^ 2 * X ^ 2 = (x * X) ^ 2 := by ring
      _ = 1 := by rw [hxX, one_pow]
  have hxX3 : x * X ^ 3 = X ^ 2 := by
    calc
      x * X ^ 3 = (x * X) * X ^ 2 := by ring
      _ = X ^ 2 := by rw [hxX, one_mul]
  have hx3X : x ^ 3 * X = x ^ 2 := by
    calc
      x ^ 3 * X = x ^ 2 * (x * X) := by ring
      _ = x ^ 2 := by rw [hxX, mul_one]
  dsimp only
  constructor
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5]
    norm_num
    rw [hy4]
    ring_nf
    linear_combination -4 * hskew + 4 * hxX + 6 * hD
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
      pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
      pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
      pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5,
      pow_eq_pow_mod 15 hy5, pow_eq_pow_mod 16 hy5]
    norm_num
    rw [hy4]
    ring_nf
    calc
      _ = 146 - 4 * D * (x + X) -
            16 * D * (x ^ 3 + X ^ 3) -
            50 * (x ^ 2 + X ^ 2) +
            4 * (x ^ 4 + X ^ 4) := by
              rw [hxDX2, hxD2X, hx2DX, hx2X2, hxX3, hx3X,
                hD, hD3, hD4]
              ring
      _ = _ := by rw [hsum2, hsum3, hsum4]; ring

lemma four_root_pattern_power_identities
    (y x X z Z : ℂ)
    (hy5 : y ^ 5 = 1)
    (hysum : 1 + y + y ^ 2 + y ^ 3 + y ^ 4 = 0)
    (hxX : x * X = 1)
    (hzZ : z * Z = 1) :
    let A₁ := y * x + y ^ 2 * z + y ^ 3 * Z + y ^ 4 * X
    let A₂ := y ^ 2 * x + y ^ 4 * z + y * Z + y ^ 3 * X
    let A₃ := y ^ 3 * x + y * z + y ^ 4 * Z + y ^ 2 * X
    let A₄ := y ^ 4 * x + y ^ 3 * z + y ^ 2 * Z + y * X
    A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2 =
        20 - (x + X + z + Z) ^ 2 ∧
      A₁ ^ 4 + A₂ ^ 4 + A₃ ^ 4 + A₄ ^ 4 =
        180 + 20 * (z ^ 3 * X + Z ^ 3 * x +
          z * x ^ 3 + Z * X ^ 3) -
            (x + X + z + Z) ^ 4 := by
  have hy4 : y ^ 4 = -(1 + y + y ^ 2 + y ^ 3) := by
    linear_combination hysum
  have hprod : x * z * Z * X = 1 := by
    calc
      x * z * Z * X = (x * X) * (z * Z) := by ring
      _ = 1 := by rw [hxX, hzZ, one_mul]
  have hxz2X : x * z ^ 2 * X = z ^ 2 := by
    calc
      x * z ^ 2 * X = (x * X) * z ^ 2 := by ring
      _ = z ^ 2 := by rw [hxX, one_mul]
  have hxZ2X : x * Z ^ 2 * X = Z ^ 2 := by
    calc
      x * Z ^ 2 * X = (x * X) * Z ^ 2 := by ring
      _ = Z ^ 2 := by rw [hxX, one_mul]
  have hx2zZ : x ^ 2 * z * Z = x ^ 2 := by
    calc
      x ^ 2 * z * Z = x ^ 2 * (z * Z) := by ring
      _ = x ^ 2 := by rw [hzZ, mul_one]
  have hx2X2 : x ^ 2 * X ^ 2 = 1 := by
    calc
      x ^ 2 * X ^ 2 = (x * X) ^ 2 := by ring
      _ = 1 := by rw [hxX, one_pow]
  have hzZX2 : z * Z * X ^ 2 = X ^ 2 := by
    rw [hzZ, one_mul]
  have hz2Z2 : z ^ 2 * Z ^ 2 = 1 := by
    calc
      z ^ 2 * Z ^ 2 = (z * Z) ^ 2 := by ring
      _ = 1 := by rw [hzZ, one_pow]
  dsimp only
  constructor
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5]
    norm_num
    rw [hy4]
    ring_nf
    linear_combination 10 * hxX + 10 * hzZ
  · ring_nf
    simp only [pow_eq_pow_mod 5 hy5, pow_eq_pow_mod 6 hy5,
      pow_eq_pow_mod 7 hy5, pow_eq_pow_mod 8 hy5,
      pow_eq_pow_mod 9 hy5, pow_eq_pow_mod 10 hy5,
      pow_eq_pow_mod 11 hy5, pow_eq_pow_mod 12 hy5,
      pow_eq_pow_mod 13 hy5, pow_eq_pow_mod 14 hy5,
      pow_eq_pow_mod 15 hy5, pow_eq_pow_mod 16 hy5]
    norm_num
    rw [hy4]
    ring_nf
    rw [hprod, hxz2X, hxZ2X, hx2zZ, hx2X2,
      hzZX2, hz2Z2]
    ring

end Submission.SmallFiveInjectiveAlgebra
