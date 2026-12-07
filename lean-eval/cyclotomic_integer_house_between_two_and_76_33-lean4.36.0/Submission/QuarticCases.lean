import Submission.QuarticCertificateComplete

namespace Submission.QuarticCases

set_option maxHeartbeats 300000

lemma reflected_exceptional {A B C D : ℤ} (h : exceptional (-A) B (-C) D) :
    exceptional A B C D := by
  rcases h with h | h | h | h | h
  · left
    norm_num at h ⊢
    omega
  · right; left
    norm_num at h ⊢
    omega
  · right; right; right; right
    norm_num at h ⊢
    omega
  · right; right; right; left
    norm_num at h ⊢
    omega
  · right; right; left
    norm_num at h ⊢
    omega

lemma exceptional_of_root_data
    (A B C D R : ℤ) (x y z w : ℝ)
    (hsum : x + y + z + w = A)
    (hpair : x * y + x * z + x * w + y * z + y * w + z * w = B)
    (htriple : x * y * z + x * y * w + x * z * w + y * z * w = C)
    (hprod : x * y * z * w = D)
    (hxabs : |x| < (76 : ℝ) / 33) (hyabs : |y| < (76 : ℝ) / 33)
    (hzabs : |z| < (76 : ℝ) / 33) (hwabs : |w| < (76 : ℝ) / 33)
    (hxpos : 1 < x) (hyneg : y < -1) (hhouse : 2 < x ∨ y < -2)
    (hRlo : -10 ≤ R) (hRhi : R ≤ 10)
    (hres : resolvent A B C D R = 0)
    (hgal : galoisCondition A B C D R = true) : exceptional A B C D := by
  let M : ℝ := (76 : ℝ) / 33
  have hxlo : -M < x := (abs_lt.mp hxabs).1
  have hxhi : x < M := (abs_lt.mp hxabs).2
  have hylo : -M < y := (abs_lt.mp hyabs).1
  have hyhi : y < M := (abs_lt.mp hyabs).2
  have hzlo : -M < z := (abs_lt.mp hzabs).1
  have hzhi : z < M := (abs_lt.mp hzabs).2
  have hwlo : -M < w := (abs_lt.mp hwabs).1
  have hwhi : w < M := (abs_lt.mp hwabs).2
  have hAloR : (-6 : ℝ) < A := by rw [← hsum]; dsimp [M] at *; linarith
  have hAhiR : (A : ℝ) < 6 := by rw [← hsum]; dsimp [M] at *; linarith
  have hAloZ : (-6 : ℤ) < A := by exact_mod_cast hAloR
  have hAhiZ : A < (6 : ℤ) := by exact_mod_cast hAhiR
  have hAlo : (-5 : ℤ) ≤ A := by omega
  have hAhi : A ≤ (5 : ℤ) := by omega
  have hp2real : ((p2 A B : ℤ) : ℝ) = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 := by
    simp only [p2]
    push_cast
    rw [← hsum, ← hpair]
    ring
  have hp3real : ((p3 A B C : ℤ) : ℝ) = x ^ 3 + y ^ 3 + z ^ 3 + w ^ 3 := by
    simp only [p3]
    push_cast
    rw [← hsum, ← hpair, ← htriple]
    ring
  have hp4real : ((p4 A B C D : ℤ) : ℝ) = x ^ 4 + y ^ 4 + z ^ 4 + w ^ 4 := by
    simp only [p4]
    push_cast
    rw [← hsum, ← hpair, ← htriple, ← hprod]
    ring
  have hsquare (v : ℝ) (hv : |v| < M) : v ^ 2 < M ^ 2 := by
    have h := pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num : (2 : ℕ) ≠ 0)
    rwa [sq_abs] at h
  have hfourth (v : ℝ) (hv : |v| < M) : v ^ 4 < M ^ 4 := by
    have h := pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num : (4 : ℕ) ≠ 0)
    rw [← abs_pow] at h
    rwa [abs_of_nonneg (by positivity)] at h
  have hsixth (v : ℝ) (hv : |v| < M) : v ^ 6 < M ^ 6 := by
    have h := pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num : (6 : ℕ) ≠ 0)
    rw [← abs_pow] at h
    rwa [abs_of_nonneg (by positivity)] at h
  have heighth (v : ℝ) (hv : |v| < M) : v ^ 8 < M ^ 8 := by
    have h := pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num : (8 : ℕ) ≠ 0)
    rw [← abs_pow] at h
    rwa [abs_of_nonneg (by positivity)] at h
  have hxsq := hsquare x hxabs
  have hysq := hsquare y hyabs
  have hzsq := hsquare z hzabs
  have hwsq := hsquare w hwabs
  have hp2loR : (5 : ℝ) < (p2 A B : ℤ) := by
    rw [hp2real]
    rcases hhouse with hxhouse | hyhouse
    · nlinarith [sq_nonneg z, sq_nonneg w]
    · nlinarith [sq_nonneg z, sq_nonneg w]
  have hp2hiR : ((p2 A B : ℤ) : ℝ) < 22 := by
    rw [hp2real]
    dsimp [M] at hxsq hysq hzsq hwsq
    linarith only [hxsq, hysq, hzsq, hwsq,
      show 4 * ((76 : ℝ) / 33) ^ 2 < 22 by norm_num]
  have hp2loZ : (5 : ℤ) < p2 A B := by exact_mod_cast hp2loR
  have hp2hiZ : p2 A B < (22 : ℤ) := by exact_mod_cast hp2hiR
  have hp2lo : (6 : ℤ) ≤ p2 A B := by omega
  have hp2hi : p2 A B ≤ (21 : ℤ) := by omega
  have hcube (v : ℝ) (hv : |v| < M) : |v ^ 3| < M ^ 3 := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hv (abs_nonneg v) (by norm_num)
  have hxcube := hcube x hxabs
  have hycube := hcube y hyabs
  have hzcube := hcube z hzabs
  have hwcube := hcube w hwabs
  have hp3loR : (-49 : ℝ) < (p3 A B C : ℤ) := by
    rw [hp3real]
    dsimp [M] at hxcube hycube hzcube hwcube
    linarith only [hxcube, hycube, hzcube, hwcube,
      neg_le_abs (x ^ 3), neg_le_abs (y ^ 3), neg_le_abs (z ^ 3),
      neg_le_abs (w ^ 3), show 4 * ((76 : ℝ) / 33) ^ 3 < 49 by norm_num]
  have hp3hiR : ((p3 A B C : ℤ) : ℝ) < 49 := by
    rw [hp3real]
    dsimp [M] at hxcube hycube hzcube hwcube
    linarith only [hxcube, hycube, hzcube, hwcube,
      le_abs_self (x ^ 3), le_abs_self (y ^ 3), le_abs_self (z ^ 3),
      le_abs_self (w ^ 3), show 4 * ((76 : ℝ) / 33) ^ 3 < 49 by norm_num]
  have hp3loZ : (-49 : ℤ) < p3 A B C := by exact_mod_cast hp3loR
  have hp3hiZ : p3 A B C < (49 : ℤ) := by exact_mod_cast hp3hiR
  have hp3lo : (-48 : ℤ) ≤ p3 A B C := by omega
  have hp3hi : p3 A B C ≤ (48 : ℤ) := by omega
  have hxfour := hfourth x hxabs
  have hyfour := hfourth y hyabs
  have hzfour := hfourth z hzabs
  have hwfour := hfourth w hwabs
  have hp4loR : (17 : ℝ) < (p4 A B C D : ℤ) := by
    rw [hp4real]
    have hxone : (1 : ℝ) < x ^ 4 := by
      have h := pow_lt_pow_left₀ hxpos (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at h ⊢
      exact h
    have hyone : (1 : ℝ) < y ^ 4 := by
      have hneg : (1 : ℝ) < -y := by linarith
      have h := pow_lt_pow_left₀ hneg (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at h ⊢
      simpa using h
    rcases hhouse with hxhouse | hyhouse
    · have hxlarge : (16 : ℝ) < x ^ 4 := by
        have h := pow_lt_pow_left₀ hxhouse (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (4 : ℕ) ≠ 0)
        norm_num at h ⊢
        exact h
      linarith [sq_nonneg (z ^ 2), sq_nonneg (w ^ 2)]
    · have hylarge : (16 : ℝ) < y ^ 4 := by
        have hneg : (2 : ℝ) < -y := by linarith
        have h := pow_lt_pow_left₀ hneg (by norm_num : (0 : ℝ) ≤ 2)
          (by norm_num : (4 : ℕ) ≠ 0)
        norm_num at h ⊢
        simpa using h
      linarith [sq_nonneg (z ^ 2), sq_nonneg (w ^ 2)]
  have hp4hiR : ((p4 A B C D : ℤ) : ℝ) < 113 := by
    rw [hp4real]
    dsimp [M] at hxfour hyfour hzfour hwfour
    linarith only [hxfour, hyfour, hzfour, hwfour,
      show 4 * ((76 : ℝ) / 33) ^ 4 < 113 by norm_num]
  have hp4loZ : (17 : ℤ) < p4 A B C D := by exact_mod_cast hp4loR
  have hp4hiZ : p4 A B C D < (113 : ℤ) := by exact_mod_cast hp4hiR
  have hp4lo : (18 : ℤ) ≤ p4 A B C D := by omega
  have hp4hi : p4 A B C D ≤ (112 : ℤ) := by omega
  have htriple_abs (p q r : ℝ) (hp : |p| < M) (hq : |q| < M) (hr : |r| < M) :
      |p * q * r| < M ^ 3 := by
    rw [abs_mul, abs_mul]
    calc
      |p| * |q| * |r| < M * M * M := by gcongr
      _ = M ^ 3 := by ring
  have hxyz := htriple_abs x y z hxabs hyabs hzabs
  have hxyw := htriple_abs x y w hxabs hyabs hwabs
  have hxzw := htriple_abs x z w hxabs hzabs hwabs
  have hyzw := htriple_abs y z w hyabs hzabs hwabs
  have hCloR : (-49 : ℝ) < C := by
    rw [← htriple]
    dsimp [M] at hxyz hxyw hxzw hyzw
    linarith only [hxyz, hxyw, hxzw, hyzw,
      neg_le_abs (x * y * z), neg_le_abs (x * y * w),
      neg_le_abs (x * z * w), neg_le_abs (y * z * w),
      show 4 * ((76 : ℝ) / 33) ^ 3 < 49 by norm_num]
  have hChiR : (C : ℝ) < 49 := by
    rw [← htriple]
    dsimp [M] at hxyz hxyw hxzw hyzw
    linarith only [hxyz, hxyw, hxzw, hyzw,
      le_abs_self (x * y * z), le_abs_self (x * y * w),
      le_abs_self (x * z * w), le_abs_self (y * z * w),
      show 4 * ((76 : ℝ) / 33) ^ 3 < 49 by norm_num]
  have hCloZ : (-49 : ℤ) < C := by exact_mod_cast hCloR
  have hChiZ : C < (49 : ℤ) := by exact_mod_cast hChiR
  have hClo : (-48 : ℤ) ≤ C := by omega
  have hChi : C ≤ (48 : ℤ) := by omega
  have hprodabs : |x * y * z * w| < M ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul]
    calc
      |x| * |y| * |z| * |w| < M * M * M * M := by gcongr
      _ = M ^ 4 := by ring
  have hDabsR : |(D : ℝ)| < 29 := by
    rw [← hprod]
    exact lt_trans hprodabs (by dsimp [M]; norm_num)
  have hDloR : (-29 : ℝ) < D := (abs_lt.mp hDabsR).1
  have hDhiR : (D : ℝ) < 29 := (abs_lt.mp hDabsR).2
  have hDloZ : (-29 : ℤ) < D := by exact_mod_cast hDloR
  have hDhiZ : D < (29 : ℤ) := by exact_mod_cast hDhiR
  have hDlo : (-28 : ℤ) ≤ D := by omega
  have hDhi : D ≤ (28 : ℤ) := by omega
  have hxpoly : x ^ 4 - (A : ℝ) * x ^ 3 + B * x ^ 2 - C * x + D = 0 := by
    rw [← hsum, ← hpair, ← htriple, ← hprod]
    ring
  have hypoly : y ^ 4 - (A : ℝ) * y ^ 3 + B * y ^ 2 - C * y + D = 0 := by
    rw [← hsum, ← hpair, ← htriple, ← hprod]
    ring
  have hzpoly : z ^ 4 - (A : ℝ) * z ^ 3 + B * z ^ 2 - C * z + D = 0 := by
    rw [← hsum, ← hpair, ← htriple, ← hprod]
    ring
  have hwpoly : w ^ 4 - (A : ℝ) * w ^ 3 + B * w ^ 2 - C * w + D = 0 := by
    rw [← hsum, ← hpair, ← htriple, ← hprod]
    ring
  have hp5real : ((p5 A B C D : ℤ) : ℝ) = x ^ 5 + y ^ 5 + z ^ 5 + w ^ 5 := by
    simp only [p5]
    push_cast
    rw [hp4real, hp3real, hp2real]
    linear_combination -x * hxpoly - y * hypoly - z * hzpoly - w * hwpoly + (D : ℝ) * hsum
  have hp6real : ((p6 A B C D : ℤ) : ℝ) = x ^ 6 + y ^ 6 + z ^ 6 + w ^ 6 := by
    simp only [p6]
    push_cast
    rw [hp5real, hp4real, hp3real, hp2real]
    linear_combination -(x ^ 2) * hxpoly - y ^ 2 * hypoly - z ^ 2 * hzpoly - w ^ 2 * hwpoly
  have hp7real : ((p7 A B C D : ℤ) : ℝ) = x ^ 7 + y ^ 7 + z ^ 7 + w ^ 7 := by
    simp only [p7]
    push_cast
    rw [hp6real, hp5real, hp4real, hp3real]
    linear_combination -(x ^ 3) * hxpoly - y ^ 3 * hypoly - z ^ 3 * hzpoly - w ^ 3 * hwpoly
  have hp8real : ((p8 A B C D : ℤ) : ℝ) = x ^ 8 + y ^ 8 + z ^ 8 + w ^ 8 := by
    simp only [p8]
    push_cast
    rw [hp7real, hp6real, hp5real, hp4real]
    linear_combination -(x ^ 4) * hxpoly - y ^ 4 * hypoly - z ^ 4 * hzpoly - w ^ 4 * hwpoly
  have hxsix := hsixth x hxabs
  have hysix := hsixth y hyabs
  have hzsix := hsixth z hzabs
  have hwsix := hsixth w hwabs
  have hp6loR : (0 : ℝ) ≤ (p6 A B C D : ℤ) := by
    rw [hp6real]
    positivity
  have hp6hiR : ((p6 A B C D : ℤ) : ℝ) < 597 := by
    rw [hp6real]
    dsimp [M] at hxsix hysix hzsix hwsix
    linarith only [hxsix, hysix, hzsix, hwsix,
      show 4 * ((76 : ℝ) / 33) ^ 6 < 597 by norm_num]
  have hp6lo : (0 : ℤ) ≤ p6 A B C D := by exact_mod_cast hp6loR
  have hp6hiZ : p6 A B C D < (597 : ℤ) := by exact_mod_cast hp6hiR
  have hp6hi : p6 A B C D ≤ (596 : ℤ) := by omega
  have hxeight := heighth x hxabs
  have hyeight := heighth y hyabs
  have hzeight := heighth z hzabs
  have hweight := heighth w hwabs
  have hp8loR : (0 : ℝ) ≤ (p8 A B C D : ℤ) := by
    rw [hp8real]
    positivity
  have hp8hiR : ((p8 A B C D : ℤ) : ℝ) < 3166 := by
    rw [hp8real]
    dsimp [M] at hxeight hyeight hzeight hweight
    linarith only [hxeight, hyeight, hzeight, hweight,
      show 4 * ((76 : ℝ) / 33) ^ 8 < 3166 by norm_num]
  have hp8lo : (0 : ℤ) ≤ p8 A B C D := by exact_mod_cast hp8loR
  have hp8hiZ : p8 A B C D < (3166 : ℤ) := by exact_mod_cast hp8hiR
  have hp8hi : p8 A B C D ≤ (3165 : ℤ) := by omega
  have hcases := coefficient_cases_of_integer_data A B C D R hAlo hAhi
    hp2lo hp2hi hp3lo hp3hi hp4lo hp4hi hClo hChi hDlo hDhi
    hp6lo hp6hi hp8lo hp8hi hRlo hRhi hres hgal
  rcases hhouse with hxhouse | hyhouse
  · rcases hcases.1 with hex | hpossign | hnegsign
    · exact hex
    · exact (positive_bernstein_ne_zero A B C D x hxhouse hxhi hpossign
        (by rw [← hsum, ← hpair, ← htriple, ← hprod]; ring)).elim
    · exact (negative_bernstein_ne_zero A B C D y (by
          convert hylo using 1
          dsimp [M]
          ring) hyneg hnegsign
        (by rw [← hsum, ← hpair, ← htriple, ← hprod]; ring)).elim
  · rcases hcases.2 with hex | hpossign | hnegsign
    · exact hex
    · have hpoly :
          (-y) ^ 4 - ((-A : ℤ) : ℝ) * (-y) ^ 3 + (B : ℝ) * (-y) ^ 2 -
              ((-C : ℤ) : ℝ) * (-y) + D = 0 := by
        push_cast
        rw [← hsum, ← hpair, ← htriple, ← hprod]
        ring
      exact (positive_bernstein_ne_zero (-A) B (-C) D (-y)
        (by linarith) (by dsimp [M] at hylo; linarith) hpossign hpoly).elim
    · have hpoly :
          (-x) ^ 4 - ((-A : ℤ) : ℝ) * (-x) ^ 3 + (B : ℝ) * (-x) ^ 2 -
              ((-C : ℤ) : ℝ) * (-x) + D = 0 := by
        push_cast
        rw [← hsum, ← hpair, ← htriple, ← hprod]
        ring
      exact (negative_bernstein_ne_zero (-A) B (-C) D (-x)
        (by dsimp [M] at hxhi; linarith) (by linarith) hnegsign hpoly).elim

end Submission.QuarticCases
