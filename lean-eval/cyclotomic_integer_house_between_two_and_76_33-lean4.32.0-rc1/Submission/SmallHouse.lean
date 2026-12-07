import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Tactic

open NumberField Polynomial IntermediateField

namespace Submission.SmallHouse

theorem conjugate_control {K : Type*} [Field K] [NumberField K] {β : K}
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_lt_two : house β < 2) :
    ∀ σ : K →+* ℂ, star (σ β) = σ β ∧ ‖σ β‖ < 2 := by
  intro σ
  exact ⟨(NumberField.mem_maximalRealSubfield_iff β).mp hβ_real σ,
    lt_of_le_of_lt (NumberField.norm_embedding_le_house β σ) hβ_lt_two⟩

theorem quadratic_root_norm_eq_one {a z : ℂ} (hreal : star a = a) (hnorm : ‖a‖ < 2)
    (hz : z ^ 2 - a * z + 1 = 0) : ‖z‖ = 1 := by
  have ha_im_neg : -a.im = a.im := by
    simpa using congrArg Complex.im hreal
  have ha_im : a.im = 0 := by linarith
  have ha_eq : a = (a.re : ℂ) := by
    rw [Complex.ext_iff]
    constructor <;> simp [ha_im]
  have hnorm_re : ‖(a.re : ℂ)‖ < 2 := by
    rw [ha_eq] at hnorm
    exact hnorm
  have hAabs : |a.re| < 2 := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using hnorm_re
  have hz_re := congrArg Complex.re hz
  have hz_im := congrArg Complex.im hz
  simp [pow_two, Complex.mul_re, Complex.mul_im, ha_im] at hz_re hz_im
  have him_factor : z.im * (2 * z.re - a.re) = 0 := by
    nlinarith [hz_im]
  rcases mul_eq_zero.mp him_factor with hy | hx
  · have hdisc_nonneg : 0 ≤ a.re ^ 2 - 4 := by
      have hroot : z.re ^ 2 - a.re * z.re + 1 = 0 := by
        nlinarith [hz_re, hy]
      have hdisc_eq : a.re ^ 2 - 4 = (2 * z.re - a.re) ^ 2 := by
        nlinarith [hroot]
      rw [hdisc_eq]
      positivity
    have hdisc_neg : a.re ^ 2 - 4 < 0 := by
      have hsq : a.re ^ 2 < 2 ^ 2 := by
        rw [sq_lt_sq]
        simpa using hAabs
      nlinarith
    linarith
  · have hx' : 2 * z.re = a.re := by linarith
    have hsum : z.re * z.re + z.im * z.im = 1 := by
      rw [← hx'] at hz_re
      nlinarith
    have hnormSq : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]
      nlinarith
    have hsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, hnormSq]
    nlinarith [norm_nonneg z]

theorem quadratic_root_isIntegral {A : Type*} [CommRing A] [Algebra ℤ A] [Nontrivial A] {a z : A}
    (ha : IsIntegral ℤ a) (hz : z ^ 2 - a * z + 1 = 0) : IsIntegral ℤ z := by
  let S := Algebra.adjoin ℤ ({a} : Set A)
  haveI : Algebra.IsIntegral ℤ S := Algebra.IsIntegral.adjoin (R := ℤ) (A := A)
    (S := ({a} : Set A)) (by
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      exact ha)
  have haS_mem : a ∈ S := Algebra.subset_adjoin (by simp)
  let aS : S := ⟨a, haS_mem⟩
  let p : S[X] := X ^ 2 - C aS * X + 1
  have hp_monic : p.Monic := by
    dsimp [p]
    monicity!
  have hp_nat : p.natDegree ≠ 0 := by
    have hdeg : p.natDegree = 2 := by
      dsimp [p]
      compute_degree!
    omega
  have hroot : (aeval z) p = 0 := by
    dsimp [p, aS]
    simpa using hz
  have hzS : IsIntegral S z := by
    refine IsIntegral.of_aeval_monic hp_monic hp_nat ?_
    rw [hroot]
    exact isIntegral_zero
  exact isIntegral_trans (R := ℤ) (A := S) z hzS

theorem quadratic_coeff_eq_add_inv {F : Type*} [Field F] {b y : F} (hy_ne : y ≠ 0)
    (hy_eq : y ^ 2 - b * y + 1 = 0) : b = y + y⁻¹ := by
  have hmul : b * y = y ^ 2 + 1 := by
    linear_combination -hy_eq
  calc
    b = (b * y) * y⁻¹ := by field_simp [hy_ne]
    _ = (y ^ 2 + 1) * y⁻¹ := by rw [hmul]
    _ = y + y⁻¹ := by field_simp [hy_ne]

theorem house_algebraMap_eq {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra ℚ K] [Algebra K L] [Algebra ℚ L]
    [IsScalarTower ℚ K L] [Algebra.IsAlgebraic K L] (x : K) :
    house (algebraMap K L x) = house x := by
  classical
  apply le_antisymm
  · rw [NumberField.house_eq_sup', NumberField.house_eq_sup']
    exact_mod_cast Finset.sup'_le (Finset.univ_nonempty : Finset.univ.Nonempty)
      (fun φ : L →+* ℂ => ‖φ (algebraMap K L x)‖₊) (fun φ _ => by
        exact Finset.le_sup'
          (f := fun σ : K →+* ℂ => ‖σ x‖₊)
          (Finset.mem_univ (φ.comp (algebraMap K L))))
  · obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty : Finset.univ.Nonempty)
      (fun σ : K →+* ℂ => ‖σ x‖₊)
    let τ : L →+* ℂ := NumberField.ComplexEmbedding.lift L σ
    have hτ : τ (algebraMap K L x) = σ x := by
      exact NumberField.ComplexEmbedding.lift_algebraMap_apply L σ x
    calc
      house x = ‖σ x‖ := by rw [NumberField.house_eq_sup', hσ]; rfl
      _ = ‖τ (algebraMap K L x)‖ := by rw [hτ]
      _ ≤ house (algebraMap K L x) :=
        NumberField.norm_embedding_le_house (algebraMap K L x) τ

theorem complex_exp_mul_I_add_inv_norm_eq_abs_two_mul_cos (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) + (Complex.exp ((θ : ℂ) * Complex.I))⁻¹‖ =
      |2 * Real.cos θ| := by
  have hinv : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      Complex.exp ((-θ : ℝ) * Complex.I) := by
    rw [← Complex.exp_neg]
    congr 1
    push_cast
    ring_nf
  have hsum : Complex.exp ((θ : ℂ) * Complex.I) +
      (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
    rw [hinv, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
    apply Complex.ext <;> simp [Real.cos_neg, Real.sin_neg, two_mul]
  rw [hsum, Complex.norm_real, Real.norm_eq_abs]

theorem abs_cos_le_cos_of_mem_Icc {δ θ : ℝ} (hδ0 : 0 ≤ δ) (hδle : δ ≤ Real.pi / 2)
    (hθlo : δ ≤ θ) (hθhi : θ ≤ Real.pi - δ) : |Real.cos θ| ≤ Real.cos δ := by
  by_cases hθ : θ ≤ Real.pi / 2
  · have hcos_nonneg : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ⟩
    rw [abs_of_nonneg hcos_nonneg]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos]) hθlo
  · have hθge : Real.pi / 2 ≤ θ := le_of_not_ge hθ
    have hcos_nonpos : Real.cos θ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hθge (by linarith)
    rw [abs_of_nonpos hcos_nonpos]
    have hmain := Real.cos_le_cos_of_nonneg_of_le_pi (x := δ) (y := Real.pi - θ)
      hδ0 (by linarith [Real.pi_pos]) (by linarith)
    rw [Real.cos_pi_sub] at hmain
    linarith

theorem odd_lower_residue_abs_cos_le {d a : ℕ} (hd : 0 < d) (hodd : Odd d)
    (ha0 : a ≠ 0) (hhalf : 2 * a ≤ d) :
    |Real.cos ((a : ℝ) / d * (2 * Real.pi))| ≤ Real.cos (Real.pi / d) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hπ : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hcase_lt : 2 * a < d := by
    refine lt_of_le_of_ne hhalf ?_
    intro hEq
    have heven : Even d := by
      use a
      omega
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  have hδ0 : 0 ≤ Real.pi / d := by positivity
  have hδle : Real.pi / d ≤ Real.pi / 2 := by
    have hd2Nat : 2 ≤ d := by omega
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2Nat
    field_simp [hdR.ne']
    nlinarith [hπ, hd2]
  have hθlo : Real.pi / d ≤ (a : ℝ) / d * (2 * Real.pi) := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
    field_simp [hdR.ne']
    nlinarith [hπ, ha1]
  have hθhi : (a : ℝ) / d * (2 * Real.pi) ≤ Real.pi - Real.pi / d := by
    have hle : (2 * a + 1 : ℕ) ≤ d := Nat.succ_le_of_lt hcase_lt
    have hleR : (2 * (a : ℝ) + 1) ≤ d := by exact_mod_cast hle
    field_simp [hdR.ne']
    nlinarith [hπ, hleR]
  exact abs_cos_le_cos_of_mem_Icc hδ0 hδle hθlo hθhi

theorem odd_residue_abs_cos_le {d a : ℕ} (hd : 0 < d) (hodd : Odd d)
    (ha0 : a ≠ 0) (halt : a < d) :
    |Real.cos ((a : ℝ) / d * (2 * Real.pi))| ≤ Real.cos (Real.pi / d) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  by_cases hcase : 2 * a ≤ d
  · exact odd_lower_residue_abs_cos_le hd hodd ha0 hcase
  · let b : ℕ := d - a
    have hb_pos : 0 < b := Nat.sub_pos_of_lt halt
    have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
    have hb_half : 2 * b ≤ d := by
      dsimp [b]
      omega
    have hcos_eq : Real.cos ((a : ℝ) / d * (2 * Real.pi)) =
        Real.cos ((b : ℝ) / d * (2 * Real.pi)) := by
      dsimp [b]
      rw [← Real.cos_two_pi_sub ((d - a : ℕ) / (d : ℝ) * (2 * Real.pi))]
      congr 1
      rw [Nat.cast_sub halt.le]
      field_simp [hdR.ne']
      ring
    rw [hcos_eq]
    exact odd_lower_residue_abs_cos_le hd hodd hb_ne hb_half

theorem even_lower_residue_abs_cos_le {d a : ℕ} (hd : 0 < d) (heven : Even d)
    (ha0 : a ≠ 0) (hhalf : 2 * a < d) :
    |Real.cos ((a : ℝ) / d * (2 * Real.pi))| ≤ Real.cos (2 * Real.pi / d) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hπ : 0 < Real.pi := Real.pi_pos
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  have hgap : 2 * a + 2 ≤ d := by
    have hs : 2 * a + 1 ≤ d := Nat.succ_le_of_lt hhalf
    rcases heven with ⟨k, hk⟩
    omega
  have hδ0 : 0 ≤ 2 * Real.pi / d := by positivity
  have hδle : 2 * Real.pi / d ≤ Real.pi / 2 := by
    have hd4Nat : 4 ≤ d := by omega
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd4Nat
    field_simp [hdR.ne']
    nlinarith [hπ, hd4]
  have hθlo : 2 * Real.pi / d ≤ (a : ℝ) / d * (2 * Real.pi) := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_pos
    field_simp [hdR.ne']
    nlinarith [hπ, ha1]
  have hθhi : (a : ℝ) / d * (2 * Real.pi) ≤ Real.pi - 2 * Real.pi / d := by
    have hgapR : (2 * (a : ℝ) + 2) ≤ d := by exact_mod_cast hgap
    field_simp [hdR.ne']
    nlinarith [hπ, hgapR]
  exact abs_cos_le_cos_of_mem_Icc hδ0 hδle hθlo hθhi

theorem even_residue_abs_cos_le {d a : ℕ} (hd : 2 < d) (heven : Even d)
    (ha0 : a ≠ 0) (halt : a < d) (hcop : a.Coprime d) :
    |Real.cos ((a : ℝ) / d * (2 * Real.pi))| ≤ Real.cos (2 * Real.pi / d) := by
  have hdpos : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hdpos
  by_cases hcase : 2 * a ≤ d
  · have hstrict : 2 * a < d := by
      refine lt_of_le_of_ne hcase ?_
      intro hEq
      have ha_gt1 : 1 < a := by
        by_contra hle
        have ha_le1 : a ≤ 1 := by omega
        omega
      have hnot : ¬ a.Coprime d :=
        Nat.not_coprime_of_dvd_of_dvd ha_gt1 (dvd_refl a) ⟨2, by omega⟩
      exact hnot hcop
    exact even_lower_residue_abs_cos_le hdpos heven ha0 hstrict
  · let b : ℕ := d - a
    have hb_pos : 0 < b := Nat.sub_pos_of_lt halt
    have hb_ne : b ≠ 0 := Nat.ne_of_gt hb_pos
    have hb_half : 2 * b < d := by
      dsimp [b]
      omega
    have hcos_eq : Real.cos ((a : ℝ) / d * (2 * Real.pi)) =
        Real.cos ((b : ℝ) / d * (2 * Real.pi)) := by
      dsimp [b]
      rw [← Real.cos_two_pi_sub ((d - a : ℕ) / (d : ℝ) * (2 * Real.pi))]
      congr 1
      rw [Nat.cast_sub halt.le]
      field_simp [hdR.ne']
      ring
    rw [hcos_eq]
    exact even_lower_residue_abs_cos_le hdpos heven hb_ne hb_half

theorem primitiveRoot_norm_le_odd_candidate {d : ℕ} {w : ℂ} (hd : 1 < d)
    (hodd : Odd d) (hw : IsPrimitiveRoot w d) :
    ‖w + w⁻¹‖ ≤ 2 * Real.cos (Real.pi / d) := by
  obtain ⟨a, halt, hcop, hw_eq⟩ := (Complex.isPrimitiveRoot_iff w d (by omega)).mp hw
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    have hcop0 := hcop
    rw [Nat.coprime_zero_left] at hcop0
    omega
  have hnorm : ‖w + w⁻¹‖ = |2 * Real.cos ((a : ℝ) / d * (2 * Real.pi))| := by
    rw [← hw_eq]
    let θ : ℝ := (a : ℝ) / d * (2 * Real.pi)
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (↑a / ↑d)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [θ]
      congr 1
      push_cast
      ring_nf
    rw [hexp]
    exact complex_exp_mul_I_add_inv_norm_eq_abs_two_mul_cos θ
  rw [hnorm]
  have hcos := odd_residue_abs_cos_le (d := d) (a := a) (by omega) hodd ha0 halt
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  calc
    |2 * Real.cos ((a : ℝ) / d * (2 * Real.pi))| =
        2 * |Real.cos ((a : ℝ) / d * (2 * Real.pi))| := by
      rw [abs_mul, abs_of_nonneg htwo]
    _ ≤ 2 * Real.cos (Real.pi / d) := mul_le_mul_of_nonneg_left hcos htwo

theorem primitiveRoot_norm_le_even_candidate {d : ℕ} {w : ℂ} (hd : 2 < d)
    (heven : Even d) (hw : IsPrimitiveRoot w d) :
    ‖w + w⁻¹‖ ≤ 2 * Real.cos (2 * Real.pi / d) := by
  obtain ⟨a, halt, hcop, hw_eq⟩ := (Complex.isPrimitiveRoot_iff w d (by omega)).mp hw
  have ha0 : a ≠ 0 := by
    intro ha
    subst a
    have hcop0 := hcop
    rw [Nat.coprime_zero_left] at hcop0
    omega
  have hnorm : ‖w + w⁻¹‖ = |2 * Real.cos ((a : ℝ) / d * (2 * Real.pi))| := by
    rw [← hw_eq]
    let θ : ℝ := (a : ℝ) / d * (2 * Real.pi)
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (↑a / ↑d)) =
        Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp [θ]
      congr 1
      push_cast
      ring_nf
    rw [hexp]
    exact complex_exp_mul_I_add_inv_norm_eq_abs_two_mul_cos θ
  rw [hnorm]
  have hcos := even_residue_abs_cos_le (d := d) (a := a) hd heven ha0 halt hcop
  have htwo : 0 ≤ (2 : ℝ) := by norm_num
  calc
    |2 * Real.cos ((a : ℝ) / d * (2 * Real.pi))| =
        2 * |Real.cos ((a : ℝ) / d * (2 * Real.pi))| := by
      rw [abs_mul, abs_of_nonneg htwo]
    _ ≤ 2 * Real.cos (2 * Real.pi / d) := mul_le_mul_of_nonneg_left hcos htwo

theorem primitiveRoot_norm_one {w : ℂ} (hw : IsPrimitiveRoot w 1) :
    ‖w + w⁻¹‖ = 2 := by
  rw [(IsPrimitiveRoot.one_right_iff.mp hw)]
  norm_num

theorem primitiveRoot_norm_two {w : ℂ} (hw : IsPrimitiveRoot w 2) :
    ‖w + w⁻¹‖ = 2 := by
  rw [IsPrimitiveRoot.eq_neg_one_of_two_right hw]
  norm_num

theorem even_primitive_exp_norm_candidate {d : ℕ} (hd : 2 < d) (heven : Even d) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I / ↑d) +
        (Complex.exp (2 * ↑Real.pi * Complex.I / ↑d))⁻¹‖ =
      2 * Real.cos (2 * Real.pi / d) := by
  let θ : ℝ := 2 * Real.pi / d
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I / ↑d) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    congr 1
    push_cast
    field_simp [hdC, hdR]
  rw [hexp, complex_exp_mul_I_add_inv_norm_eq_abs_two_mul_cos θ]
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθle : θ ≤ Real.pi / 2 := by
    have hd4Nat : 4 ≤ d := by
      rcases heven with ⟨k, hk⟩
      omega
    have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd4Nat
    have hdRpos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    dsimp [θ]
    field_simp [hdRpos.ne']
    nlinarith [Real.pi_pos, hd4]
  have hcos_nonneg : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ0], hθle⟩
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hcos_nonneg)]

theorem odd_primitive_exp_norm_candidate {d k : ℕ} (hd : d = 2 * k + 1)
    (hkpos : 0 < k) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * (↑k / ↑d)) +
        (Complex.exp (2 * ↑Real.pi * Complex.I * (↑k / ↑d)))⁻¹‖ =
      2 * Real.cos (Real.pi / d) := by
  let θ : ℝ := (k : ℝ) / d * (2 * Real.pi)
  have hdpos : 0 < d := by
    rw [hd]
    omega
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
  have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (↑k / ↑d)) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp [θ]
    congr 1
    push_cast
    field_simp [hdC, hdR]
  rw [hexp, complex_exp_mul_I_add_inv_norm_eq_abs_two_mul_cos θ]
  have hangle : θ = Real.pi - Real.pi / d := by
    dsimp [θ]
    rw [hd]
    have hkden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hkden]
    norm_num
    ring_nf
  have hδ0 : 0 ≤ Real.pi / d := by positivity
  have hδle : Real.pi / d ≤ Real.pi / 2 := by
    have hd2Nat : 2 ≤ d := by
      rw [hd]
      omega
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2Nat
    have hdRpos : 0 < (d : ℝ) := by exact_mod_cast hdpos
    field_simp [hdRpos.ne']
    nlinarith [Real.pi_pos, hd2]
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / d) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hδ0], hδle⟩
  rw [hangle, Real.cos_pi_sub]
  simp [abs_mul, abs_of_nonneg hcos_nonneg]

theorem exists_rat_embedding_of_primitive_root {L : Type*} [Field L] [Algebra ℚ L]
    [FiniteDimensional ℚ L] {y : L} {d : ℕ} (hd : 0 < d)
    (hy : IsPrimitiveRoot y d) {w : ℂ} (hw : IsPrimitiveRoot w d) :
    ∃ φ : L →+* ℂ, φ y = w := by
  haveI : NeZero (d : ℚ) := NeZero.of_pos (by exact_mod_cast hd)
  have hroot : (aeval w) (minpoly ℚ y) = 0 := by
    have hmin : cyclotomic d ℚ = minpoly ℚ y :=
      hy.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hd)
    rw [← hmin]
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
    exact (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℂ) hd).mpr hw
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (F := ℚ) (E := L) (K := ℂ)
    (fun s => ⟨IsIntegral.of_finite ℚ s, IsAlgClosed.splits _⟩) hroot
  exact ⟨φ.toRingHom, hφ⟩

theorem exists_rootOfUnity_lift {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (hβ_lt_two : house β < 2) :
    ∃ z : AlgebraicClosure K,
      z ^ 2 - (algebraMap K (AlgebraicClosure K) β) * z + 1 = 0 ∧
      z ≠ 0 ∧ IsIntegral ℤ z ∧
      ∃ (q : ℕ) (_ : 0 < q),
        let L := K⟮z⟯
        let y : L := ⟨z, mem_adjoin_simple_self K z⟩
        y ^ q = 1 ∧ algebraMap K L β = y + y⁻¹ := by
  let E := AlgebraicClosure K
  let bE : E := algebraMap K E β
  let p : E[X] := X ^ 2 - C bE * X + 1
  have hp_degree : p.degree ≠ 0 := by
    have hdeg : p.natDegree = 2 := by
      dsimp [p]
      compute_degree!
    intro hzero
    have hnat : p.natDegree = 0 := natDegree_eq_of_degree_eq_some hzero
    omega
  obtain ⟨z, hzroot⟩ := IsAlgClosed.exists_root p hp_degree
  have hz : z ^ 2 - bE * z + 1 = 0 := by
    dsimp [p] at hzroot
    simpa [Polynomial.IsRoot.def] using hzroot
  have hbE_int : IsIntegral ℤ bE := by
    exact IsIntegral.algebraMap hβ_int
  have hz_intZ : IsIntegral ℤ z := quadratic_root_isIntegral hbE_int hz
  have hz_intK : IsIntegral K z := hz_intZ.tower_top
  have hz_ne_zero : z ≠ 0 := by
    intro hz0
    subst z
    norm_num at hz
  let L := K⟮z⟯
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hz_intK
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  haveI : CharZero L := IntermediateField.charZero (K⟮z⟯)
  letI : NumberField L := NumberField.mk
  let y : L := ⟨z, mem_adjoin_simple_self K z⟩
  have hy_ne : y ≠ 0 := by
    intro hy0
    exact hz_ne_zero (Subtype.ext_iff.mp hy0)
  have hy_int : IsIntegral ℤ y := by
    exact IntermediateField.coe_isIntegral_iff.mp hz_intZ
  have hy_eq : y ^ 2 - algebraMap K L β * y + 1 = 0 := by
    apply Subtype.ext
    change z ^ 2 - (algebraMap K E β) * z + 1 = 0
    exact hz
  have hnorm : ∀ φ : L →+* ℂ, ‖φ y‖ = 1 := by
    intro φ
    let σ : K →+* ℂ := φ.comp (algebraMap K L)
    have hctrl := conjugate_control (β := β) hβ_real hβ_lt_two σ
    have hφroot : (φ y) ^ 2 - (σ β) * (φ y) + 1 = 0 := by
      have hmap := congrArg φ hy_eq
      simpa [σ] using hmap
    exact quadratic_root_norm_eq_one hctrl.1 hctrl.2 hφroot
  obtain ⟨q, hqpos, hyq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_eq_one (K := L)
    (A := ℂ) hy_int hnorm
  refine ⟨z, hz, hz_ne_zero, hz_intZ, q, hqpos, ?_, ?_⟩
  · exact hyq
  · exact quadratic_coeff_eq_add_inv hy_ne hy_eq

theorem exists_primitiveRoot_lift {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (hβ_lt_two : house β < 2) :
    ∃ z : AlgebraicClosure K,
      z ^ 2 - (algebraMap K (AlgebraicClosure K) β) * z + 1 = 0 ∧
      z ≠ 0 ∧ IsIntegral ℤ z ∧
      ∃ (d : ℕ) (_ : 0 < d),
        let L := K⟮z⟯
        let y : L := ⟨z, mem_adjoin_simple_self K z⟩
        IsPrimitiveRoot y d ∧
          algebraMap K L β = y + y⁻¹ ∧
            ∃ hNF : NumberField L, @house L _ hNF (algebraMap K L β) = house β := by
  obtain ⟨z, hzroot, hz_ne, hz_intZ, q, hqpos, hyq, hβ_eq⟩ :=
    exists_rootOfUnity_lift hβ_int hβ_real hβ_lt_two
  let L := K⟮z⟯
  let y : L := ⟨z, mem_adjoin_simple_self K z⟩
  obtain ⟨d, hdpos, hyd⟩ := IsPrimitiveRoot.exists_pos (ζ := y) hyq hqpos.ne'
  have hz_intK : IsIntegral K z := hz_intZ.tower_top
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hz_intK
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  haveI : CharZero L := IntermediateField.charZero (K⟮z⟯)
  letI : NumberField L := NumberField.mk
  haveI : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  refine ⟨z, hzroot, hz_ne, hz_intZ, d, hdpos, ?_, ?_, ?_⟩
  · exact hyd
  · exact hβ_eq
  · refine ⟨inferInstance, ?_⟩
    exact house_algebraMap_eq (K := K) (L := L) β

theorem exists_complex_primitiveRoot_house_eq_norm_add_inv_and_trace_le_house {K : Type*}
    [Field K] [NumberField K] [Algebra ℚ K] {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K) (hβ_lt_two : house β < 2) :
    ∃ (d : ℕ) (_ : 0 < d) (w : ℂ), IsPrimitiveRoot w d ∧
      house β = ‖w + w⁻¹‖ ∧
        ∀ u : ℂ, IsPrimitiveRoot u d → ‖u + u⁻¹‖ ≤ house β := by
  obtain ⟨z, -, -, hz_intZ, d, hdpos, hyd, hβ_eq, hhouse_pack⟩ :=
    exists_primitiveRoot_lift hβ_int hβ_real hβ_lt_two
  let L := K⟮z⟯
  let y : L := ⟨z, mem_adjoin_simple_self K z⟩
  have hz_intK : IsIntegral K z := hz_intZ.tower_top
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional hz_intK
  haveI : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ K L
  obtain ⟨hNF, hhouse⟩ := hhouse_pack
  letI : NumberField L := hNF
  obtain ⟨φ, -, hφ⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (L →+* ℂ)).Nonempty)
    (fun φ : L →+* ℂ => ‖φ (algebraMap K L β)‖₊)
  let w : ℂ := φ y
  have hw : IsPrimitiveRoot w d := IsPrimitiveRoot.map_of_injective hyd φ.injective
  have hmap : φ (algebraMap K L β) = w + w⁻¹ := by
    rw [hβ_eq]
    simp only [map_add, map_inv₀]
    change φ y + (φ y)⁻¹ = w + w⁻¹
    rfl
  have hhouse_w : house β = ‖w + w⁻¹‖ := by
    calc
      house β = @house L _ hNF (algebraMap K L β) := hhouse.symm
      _ = ‖φ (algebraMap K L β)‖ := by rw [NumberField.house_eq_sup', hφ]; rfl
      _ = ‖w + w⁻¹‖ := by rw [hmap]
  refine ⟨d, hdpos, w, hw, hhouse_w, fun u hu => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_rat_embedding_of_primitive_root (L := L) hdpos hyd hu
  have hu_map : ψ (algebraMap K L β) = u + u⁻¹ := by
    have h := congrArg ψ hβ_eq
    simpa [hψ] using h
  calc
    ‖u + u⁻¹‖ = ‖ψ (algebraMap K L β)‖ := by rw [hu_map]
    _ ≤ @house L _ hNF (algebraMap K L β) :=
      NumberField.norm_embedding_le_house (algebraMap K L β) ψ
    _ = house β := hhouse

theorem strict_house_cosine_branch {K : Type*} [Field K] [NumberField K] [Algebra ℚ K]
    {β : K} (hβ_int : IsIntegral ℤ β)
    (hβ_real : β ∈ NumberField.maximalRealSubfield K)
    (hβ_lt_two : house β < 2) :
    ∃ m : ℕ, 0 < m ∧ house β = 2 * Real.cos (Real.pi / m) := by
  obtain ⟨d, hdpos, w, hw, hhouse, hle⟩ :=
    exists_complex_primitiveRoot_house_eq_norm_add_inv_and_trace_le_house hβ_int hβ_real
      hβ_lt_two
  have hd_ne_one : d ≠ 1 := by
    intro hd1
    subst d
    have hhouse_two : house β = 2 := by
      rw [hhouse, primitiveRoot_norm_one hw]
    linarith
  have hd_ne_two : d ≠ 2 := by
    intro hd2
    subst d
    have hhouse_two : house β = 2 := by
      rw [hhouse, primitiveRoot_norm_two hw]
    linarith
  by_cases heven : Even d
  · have hdgt2 : 2 < d := by omega
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    have hu : IsPrimitiveRoot u d := by
      dsimp [u]
      exact Complex.isPrimitiveRoot_exp d hdpos.ne'
    have hlower : 2 * Real.cos (2 * Real.pi / d) ≤ house β := by
      have htrace := hle u hu
      rw [even_primitive_exp_norm_candidate hdgt2 heven] at htrace
      exact htrace
    have hupper : house β ≤ 2 * Real.cos (2 * Real.pi / d) := by
      rw [hhouse]
      exact primitiveRoot_norm_le_even_candidate hdgt2 heven hw
    have hEq : house β = 2 * Real.cos (2 * Real.pi / d) := le_antisymm hupper hlower
    rcases heven with ⟨k, hk⟩
    have hkpos : 0 < k := by omega
    refine ⟨k, hkpos, ?_⟩
    rw [hEq]
    have hangle : 2 * Real.pi / d = Real.pi / k := by
      rw [hk]
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
      field_simp [hkR]
      norm_num
      ring
    rw [hangle]
  · have hodd : Odd d := Nat.not_even_iff_odd.mp heven
    have hdgt1 : 1 < d := by omega
    have hupper : house β ≤ 2 * Real.cos (Real.pi / d) := by
      rw [hhouse]
      exact primitiveRoot_norm_le_odd_candidate hdgt1 hodd hw
    rcases hodd with ⟨k, hk⟩
    have hkpos : 0 < k := by omega
    have hcop : k.Coprime d := by
      rw [hk]
      rw [show 2 * k + 1 = 1 + k + k by omega]
      rw [Nat.coprime_add_self_right]
      rw [Nat.coprime_add_self_right]
      exact Nat.coprime_one_right k
    let u : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k / d))
    have hu : IsPrimitiveRoot u d := by
      dsimp [u]
      exact Complex.isPrimitiveRoot_exp_of_coprime k d hdpos.ne' hcop
    have hlower : 2 * Real.cos (Real.pi / d) ≤ house β := by
      have htrace := hle u hu
      rw [odd_primitive_exp_norm_candidate hk hkpos] at htrace
      exact htrace
    exact ⟨d, hdpos, le_antisymm hupper hlower⟩

end Submission.SmallHouse
