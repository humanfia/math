import Submission.CubicCases
import Submission.OrbitMoments

open NumberField

namespace Submission.CubicOrbit

set_option maxHeartbeats 0

theorem no_exact_three_element_galois_orbit
    {K : Type*} [Field K] [NumberField K] [alg : Algebra ℚ K]
    (n : ℕ) [NeZero n] [IsCyclotomicExtension {n} ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_bounds : 2 < house β ∧ house β < (76 : ℝ) / 33)
    (ι : K →+* ℂ) (g a : K ≃ₐ[ℚ] K)
    (hpos : 1 < (ι β).re) (hneg : (ι (g β)).re < -1)
    (hmin : ∀ b : K ≃ₐ[ℚ] K, (ι (g β)).re ≤ (ι (b β)).re)
    (hmax : ∀ b : K ≃ₐ[ℚ] K, (ι (b β)).re ≤ (ι β).re)
    (hg_ne : g β ≠ β) (ha_ne : a β ≠ β) (hag_ne : a β ≠ g β)
    (horbit : ∀ b : K ≃ₐ[ℚ] K, b β = β ∨ b β = g β ∨ b β = a β) : False := by
  have halg : alg = (DivisionRing.toRatAlgebra : Algebra ℚ K) := Subsingleton.elim _ _
  cases halg
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {n} ℚ K
  have hcomm (b c : K ≃ₐ[ℚ] K) (x : K) : b (c x) = c (b x) := by
    have h := congrArg (fun e : K ≃ₐ[ℚ] K => e x) (Helpers.cyclotomic_aut_comm n b c)
    exact h
  have hg2_ne_beta : g (g β) ≠ β := by
    intro hg2
    rcases horbit (g * a) with hga | hga | hga
    · simp only [AlgEquiv.mul_apply] at hga
      have : a β = g β := by
        apply g.injective
        rw [hg2]
        exact hga
      exact hag_ne this
    · simp only [AlgEquiv.mul_apply] at hga
      have : a β = β := by
        apply g.injective
        exact hga
      exact ha_ne this
    · simp only [AlgEquiv.mul_apply] at hga
      have : g β = β := by
        apply a.injective
        calc
          a (g β) = g (a β) := (hcomm g a β).symm
          _ = a β := hga
      exact hg_ne this
  have hg2_ne_g : g (g β) ≠ g β := by
    intro h
    exact hg_ne (g.injective h)
  have hg2 : g (g β) = a β := by
    rcases horbit (g * g) with h | h | h
    · exact (hg2_ne_beta h).elim
    · exact (hg2_ne_g h).elim
    · exact h
  have hg3 : g (a β) = β := by
    rcases horbit (g * a) with h | h | h
    · simp only [AlgEquiv.mul_apply] at h
      exact h
    · simp only [AlgEquiv.mul_apply] at h
      have : a β = β := g.injective h
      exact (ha_ne this).elim
    · simp only [AlgEquiv.mul_apply] at h
      have : a β = g β := by
        apply g.injective
        rw [hg2]
        exact h
      exact (hag_ne this).elim
  have hbg (b : K ≃ₐ[ℚ] K) : b (g β) = g (b β) := hcomm b g β
  have hba (b : K ≃ₐ[ℚ] K) : b (a β) = g (g (b β)) := by
    rw [← hg2, hcomm b g (g β), hcomm b g β]
  let s : K := β + g β + a β
  let q : K := β * g β + g β * a β + a β * β
  let r : K := β * g β * a β
  have hs_fixed (b : K ≃ₐ[ℚ] K) : b s = s := by
    dsimp [s]
    rw [map_add, map_add, hbg, hba]
    rcases horbit b with hb | hb | hb
    · rw [hb, hg2]
    · rw [hb, hg2, hg3]
      ring
    · rw [hb, hg3]
      ring
  have hq_fixed (b : K ≃ₐ[ℚ] K) : b q = q := by
    dsimp [q]
    rw [map_add, map_add, map_mul, map_mul, map_mul, hbg, hba]
    rcases horbit b with hb | hb | hb
    · rw [hb, hg2]
    · rw [hb, hg2, hg3]
      ring
    · rw [hb, hg3]
      ring
  have hr_fixed (b : K ≃ₐ[ℚ] K) : b r = r := by
    dsimp [r]
    rw [map_mul, map_mul, hbg, hba]
    rcases horbit b with hb | hb | hb
    · rw [hb, hg2]
    · rw [hb, hg2, hg3]
      ring
    · rw [hb, hg3]
      ring
  obtain ⟨s₀, hs₀⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) s).mpr hs_fixed
  obtain ⟨q₀, hq₀⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) q).mpr hq_fixed
  obtain ⟨r₀, hr₀⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) r).mpr hr_fixed
  have hg_int : IsIntegral ℤ (g β) := map_isIntegral_int g.toRingHom hβ_int
  have ha_int : IsIntegral ℤ (a β) := map_isIntegral_int a.toRingHom hβ_int
  have hs_int : IsIntegral ℤ s₀ := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rw [hs₀]
    exact (hβ_int.add hg_int).add ha_int
  have hq_int : IsIntegral ℤ q₀ := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rw [hq₀]
    exact ((hβ_int.mul hg_int).add (hg_int.mul ha_int)).add (ha_int.mul hβ_int)
  have hr_int : IsIntegral ℤ r₀ := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rw [hr₀]
    exact (hβ_int.mul hg_int).mul ha_int
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp hs_int
  obtain ⟨B, hB⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  obtain ⟨C, hC⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have hs : s = (A : K) := by rw [← hs₀, ← hA]; norm_num
  have hq : q = (B : K) := by rw [← hq₀, ← hB]; norm_num
  have hr : r = (C : K) := by rw [← hr₀, ← hC]; norm_num
  let x : ℝ := (ι β).re
  let y : ℝ := (ι (g β)).re
  let z : ℝ := (ι (a β)).re
  change 1 < x at hpos
  change y < -1 at hneg
  have hreal (b : K ≃ₐ[ℚ] K) : ι (b β) = (((ι (b β)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simpa using Helpers.embedding_im_eq_zero_of_mem_maximalRealSubfield
        hβ_real (ι.comp b.toRingHom)
  have hreal_one : ι β = ((x : ℝ) : ℂ) := by simpa [x] using hreal 1
  have hreal_g : ι (g β) = ((y : ℝ) : ℂ) := by simpa [y] using hreal g
  have hreal_a : ι (a β) = ((z : ℝ) : ℂ) := by simpa [z] using hreal a
  have habs (b : K ≃ₐ[ℚ] K) : |(ι (b β)).re| < (76 : ℝ) / 33 := by
    have hn := Helpers.embedding_norm_lt_of_house_lt hβ_bounds.2 (ι.comp b.toRingHom)
    change ‖ι (b β)‖ < (76 : ℝ) / 33 at hn
    rw [hreal b, Complex.norm_real, Real.norm_eq_abs] at hn
    exact hn
  have hxabs : |x| < (76 : ℝ) / 33 := by simpa [x] using habs 1
  have hyabs : |y| < (76 : ℝ) / 33 := by simpa [y] using habs g
  have hzabs : |z| < (76 : ℝ) / 33 := by simpa [z] using habs a
  have hsum : x + y + z = (A : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hs)
    dsimp [s, x, y, z] at h ⊢
    simpa only [map_add, map_intCast, Complex.add_re, Complex.intCast_re] using h
  have hpair : x * y + y * z + z * x = (B : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hq)
    dsimp [q] at h
    simp only [map_add, map_mul, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a] at h
    dsimp [x, y, z] at h ⊢
    norm_num at h ⊢
    exact h
  have hprod : x * y * z = (C : ℝ) := by
    have h := congrArg Complex.re (congrArg ι hr)
    dsimp [r] at h
    simp only [map_mul, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a] at h
    dsimp [x, y, z] at h ⊢
    norm_num at h ⊢
    exact h
  have hre_injective (b c : K ≃ₐ[ℚ] K)
      (h : (ι (b β)).re = (ι (c β)).re) : b β = c β := by
    apply ι.injective
    rw [hreal b, hreal c, h]
  have hyz : y ≤ z := by simpa [y, z] using hmin a
  have hzx : z ≤ x := by simpa [x, z] using hmax a
  have hyz_ne : y ≠ z := by
    intro heq
    exact hag_ne (hre_injective a g (by simpa [y, z] using heq.symm))
  have hzx_ne : z ≠ x := by
    intro heq
    have h := hre_injective a 1 (by simpa [x, z] using heq)
    simp only [AlgEquiv.one_apply] at h
    exact ha_ne h
  have hyz_strict : y < z := lt_of_le_of_ne hyz hyz_ne
  have hzx_strict : z < x := lt_of_le_of_ne hzx hzx_ne
  let δ : K := (β - g β) * (g β - a β) * (a β - β)
  have hδ_fixed (b : K ≃ₐ[ℚ] K) : b δ = δ := by
    dsimp [δ]
    rw [map_mul, map_mul, map_sub, map_sub, map_sub, hbg, hba]
    rcases horbit b with hb | hb | hb
    · rw [hb, hg2]
    · rw [hb, hg2, hg3]
      ring
    · rw [hb, hg3]
      ring
  obtain ⟨d₀, hd₀⟩ :=
    (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) δ).mpr hδ_fixed
  have hδ_int : IsIntegral ℤ δ :=
    ((hβ_int.sub hg_int).mul (hg_int.sub ha_int)).mul (ha_int.sub hβ_int)
  have hd_int : IsIntegral ℤ d₀ := by
    apply (isIntegral_algebraMap_iff (A := ℚ) (B := K)
      (FaithfulSMul.algebraMap_injective ℚ K)).mp
    rwa [hd₀]
  obtain ⟨D, hD⟩ := IsIntegrallyClosed.isIntegral_iff.mp hd_int
  have hδ : δ = (D : K) := by rw [← hd₀, ← hD]; norm_num
  have hDreal : (D : ℝ) = (x - y) * (y - z) * (z - x) := by
    have h := congrArg Complex.re (congrArg ι hδ)
    dsimp [δ] at h
    simp only [map_mul, map_sub, map_intCast] at h
    rw [hreal_one, hreal_g, hreal_a] at h
    dsimp [x, y, z] at h ⊢
    norm_num at h ⊢
    linarith
  have hxlo : -(76 : ℝ) / 33 < x := by nlinarith [(abs_lt.mp hxabs).1]
  have hxhi : x < (76 : ℝ) / 33 := (abs_lt.mp hxabs).2
  have hylo : -(76 : ℝ) / 33 < y := by nlinarith [(abs_lt.mp hyabs).1]
  have hyhi : y < (76 : ℝ) / 33 := (abs_lt.mp hyabs).2
  have hzlo : -(76 : ℝ) / 33 < z := by nlinarith [(abs_lt.mp hzabs).1]
  have hzhi : z < (76 : ℝ) / 33 := (abs_lt.mp hzabs).2
  have hAloR : (-7 : ℝ) < A := by rw [← hsum]; linarith
  have hAhiR : (A : ℝ) < 7 := by rw [← hsum]; linarith
  have hAloZ : (-7 : ℤ) < A := by exact_mod_cast hAloR
  have hAhiZ : A < (7 : ℤ) := by exact_mod_cast hAhiR
  have hmul_abs (u v : ℝ)
      (hu : |u| < (76 : ℝ) / 33) (hv : |v| < (76 : ℝ) / 33) :
      |u * v| < ((76 : ℝ) / 33) ^ 2 := by
    rw [abs_mul, pow_two]
    calc
      |u| * |v| ≤ ((76 : ℝ) / 33) * |v| :=
        mul_le_mul_of_nonneg_right (le_of_lt hu) (abs_nonneg v)
      _ < ((76 : ℝ) / 33) * ((76 : ℝ) / 33) :=
        mul_lt_mul_of_pos_left hv (by norm_num)
  have hxyabs := hmul_abs x y hxabs hyabs
  have hyzabs := hmul_abs y z hyabs hzabs
  have hzxabs := hmul_abs z x hzabs hxabs
  have hBupperR : (B : ℝ) < 3 * ((76 : ℝ) / 33) ^ 2 := by
    rw [← hpair]
    nlinarith [le_abs_self (x * y), le_abs_self (y * z), le_abs_self (z * x)]
  have hBlowerR : -3 * ((76 : ℝ) / 33) ^ 2 < (B : ℝ) := by
    rw [← hpair]
    nlinarith [neg_le_abs (x * y), neg_le_abs (y * z), neg_le_abs (z * x)]
  have hBhiR : (B : ℝ) < 16 := by
    nlinarith only [hBupperR, show 3 * ((76 : ℝ) / 33) ^ 2 < 16 by norm_num]
  have hBloR : (-16 : ℝ) < B := by
    nlinarith only [hBlowerR, show 3 * ((76 : ℝ) / 33) ^ 2 < 16 by norm_num]
  have hBhiZ : B < (16 : ℤ) := by exact_mod_cast hBhiR
  have hBloZ : (-16 : ℤ) < B := by exact_mod_cast hBloR
  have hxyzabs : |x * y * z| < ((76 : ℝ) / 33) ^ 3 := by
    rw [abs_mul]
    calc
      |x * y| * |z| ≤ ((76 : ℝ) / 33) ^ 2 * |z| :=
        mul_le_mul_of_nonneg_right (le_of_lt hxyabs) (abs_nonneg z)
      _ < ((76 : ℝ) / 33) ^ 2 * ((76 : ℝ) / 33) :=
        mul_lt_mul_of_pos_left hzabs (by positivity)
      _ = ((76 : ℝ) / 33) ^ 3 := by ring
  have hCabsR : |(C : ℝ)| < 13 := by
    rw [← hprod]
    exact lt_trans hxyzabs (by norm_num)
  have hCloR : (-13 : ℝ) < C := (abs_lt.mp hCabsR).1
  have hChiR : (C : ℝ) < 13 := (abs_lt.mp hCabsR).2
  have hCloZ : (-13 : ℤ) < C := by exact_mod_cast hCloR
  have hChiZ : C < (13 : ℤ) := by exact_mod_cast hChiR
  have hDalt : (D : ℝ) = (x - y) * (z - y) * (x - z) := by rw [hDreal]; ring
  have hspanpos : 0 < x - y := by linarith
  have huzpos : 0 < z - y := by linarith
  have hxzpos : 0 < x - z := by linarith
  have hDposR : 0 < (D : ℝ) := by rw [hDalt]; positivity
  have hDposZ : 0 < D := by exact_mod_cast hDposR
  have hspanupper : x - y < (152 : ℝ) / 33 := by linarith
  have hfour_uv : 4 * (z - y) * (x - z) ≤ ((z - y) + (x - z)) ^ 2 := by
    nlinarith only [sq_nonneg ((z - y) - (x - z))]
  have hfourD : 4 * (D : ℝ) ≤ (x - y) ^ 3 := by
    calc
      4 * (D : ℝ) = (x - y) * (4 * (z - y) * (x - z)) := by rw [hDalt]; ring
      _ ≤ (x - y) * ((z - y) + (x - z)) ^ 2 :=
        mul_le_mul_of_nonneg_left hfour_uv (le_of_lt hspanpos)
      _ = (x - y) ^ 3 := by ring
  have hspanCube : (x - y) ^ 3 < ((152 : ℝ) / 33) ^ 3 :=
    pow_lt_pow_left₀ hspanupper (le_of_lt hspanpos) (by norm_num)
  have hDltR : (D : ℝ) < 25 := by
    nlinarith only [hfourD, hspanCube,
      show ((152 : ℝ) / 33) ^ 3 < 100 by norm_num]
  have hDltZ : D < (25 : ℤ) := by exact_mod_cast hDltR
  have hp2real : ((A ^ 2 - 2 * B : ℤ) : ℝ) = x ^ 2 + y ^ 2 + z ^ 2 := by
    push_cast
    rw [← hsum, ← hpair]
    ring
  have hp2lowerR : (2 : ℝ) < (A ^ 2 - 2 * B : ℤ) := by
    rw [hp2real]
    nlinarith [sq_nonneg z]
  have hxsq : x ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have h := pow_lt_pow_left₀ hxabs (abs_nonneg x) (by norm_num : (2 : ℕ) ≠ 0)
    rwa [sq_abs] at h
  have hysq : y ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have h := pow_lt_pow_left₀ hyabs (abs_nonneg y) (by norm_num : (2 : ℕ) ≠ 0)
    rwa [sq_abs] at h
  have hzsq : z ^ 2 < ((76 : ℝ) / 33) ^ 2 := by
    have h := pow_lt_pow_left₀ hzabs (abs_nonneg z) (by norm_num : (2 : ℕ) ≠ 0)
    rwa [sq_abs] at h
  have hp2upperR : ((A ^ 2 - 2 * B : ℤ) : ℝ) < 16 := by
    rw [hp2real]
    nlinarith [show 3 * ((76 : ℝ) / 33) ^ 2 < 16 by norm_num]
  have hp2lowerZ : (2 : ℤ) < A ^ 2 - 2 * B := by exact_mod_cast hp2lowerR
  have hp2upperZ : A ^ 2 - 2 * B < (16 : ℤ) := by exact_mod_cast hp2upperR
  have hp3real : ((A ^ 3 - 3 * A * B + 3 * C : ℤ) : ℝ) = x ^ 3 + y ^ 3 + z ^ 3 := by
    push_cast
    rw [← hsum, ← hpair, ← hprod]
    ring
  have hxcube : |x ^ 3| < ((76 : ℝ) / 33) ^ 3 := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hxabs (abs_nonneg x) (by norm_num)
  have hycube : |y ^ 3| < ((76 : ℝ) / 33) ^ 3 := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hyabs (abs_nonneg y) (by norm_num)
  have hzcube : |z ^ 3| < ((76 : ℝ) / 33) ^ 3 := by
    rw [abs_pow]
    exact pow_lt_pow_left₀ hzabs (abs_nonneg z) (by norm_num)
  have hp3upperR : ((A ^ 3 - 3 * A * B + 3 * C : ℤ) : ℝ) < 37 := by
    rw [hp3real]
    nlinarith [le_abs_self (x ^ 3), le_abs_self (y ^ 3), le_abs_self (z ^ 3),
      show 3 * ((76 : ℝ) / 33) ^ 3 < 37 by norm_num]
  have hp3lowerR : (-37 : ℝ) < (A ^ 3 - 3 * A * B + 3 * C : ℤ) := by
    rw [hp3real]
    nlinarith [neg_le_abs (x ^ 3), neg_le_abs (y ^ 3), neg_le_abs (z ^ 3),
      show 3 * ((76 : ℝ) / 33) ^ 3 < 37 by norm_num]
  have hp3upperZ : A ^ 3 - 3 * A * B + 3 * C < (37 : ℤ) := by exact_mod_cast hp3upperR
  have hp3lowerZ : (-37 : ℤ) < A ^ 3 - 3 * A * B + 3 * C := by exact_mod_cast hp3lowerR
  have hdiscR :
      (D : ℝ) ^ 2 = (A : ℝ) ^ 2 * (B : ℝ) ^ 2 - 4 * (B : ℝ) ^ 3 -
        4 * (A : ℝ) ^ 3 * C - 27 * (C : ℝ) ^ 2 + 18 * A * B * C := by
    rw [hDreal, ← hsum, ← hpair, ← hprod]
    ring
  have hdiscZ : D ^ 2 = CubicCases.cubicDisc A B C := by
    unfold CubicCases.cubicDisc
    exact_mod_cast hdiscR
  have hmem : (A, B, C) ∈ CubicCases.cubicCases :=
    CubicCases.cubicCases_of_integer_data A B C D
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hdiscZ
  have hhouse : 2 < x ∨ y < -2 := by
    obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (K →+* ℂ)).Nonempty)
      (fun σ : K →+* ℂ => ‖σ β‖₊)
    have hhouseσ : house β = ‖σ β‖ := by rw [NumberField.house_eq_sup', hσ]; rfl
    obtain ⟨b, hb⟩ := Helpers.exists_aut_comp_eq_embedding n ι σ
    have hσβ : σ β = ι (b β) := by
      have := DFunLike.congr_fun hb β
      exact this.symm
    have habsβ : 2 < |(ι (b β)).re| := by
      rw [hhouseσ, hσβ, hreal b, Complex.norm_real, Real.norm_eq_abs] at hβ_bounds
      exact hβ_bounds.1
    rcases lt_or_ge (ι (b β)).re 0 with hbneg | hbnonneg
    · right
      rw [abs_of_neg hbneg] at habsβ
      have := hmin b
      change y ≤ (ι (b β)).re at this
      linarith
    · left
      rw [abs_of_nonneg hbnonneg] at habsβ
      have := hmax b
      change (ι (b β)).re ≤ x at this
      linarith
  exact CubicCases.cubicCases_contradiction A B C x y z hmem hsum hpair hprod
    hxhi hylo hpos hneg hhouse

end Submission.CubicOrbit
