import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic
/-- The integers of the real quadratic field of discriminant five, in the
basis 1, φ with φ² = φ+1. -/
abbrev GoldenInt := QuadraticAlgebra ℤ 1 1
open QuadraticAlgebra
private theorem norm_nonzero {z : GoldenInt} (hz : z ≠ 0) : z.norm ≠ 0 := by
  intro h
  have he : z.re*z.re+z.re*z.im-z.im*z.im = 0 := by simpa [norm_def] using h
  by_cases hi : z.im = 0
  · exact hz (QuadraticAlgebra.ext (by simp [hi] at he; simpa using he) hi)
  · have hi' : (z.im : ℚ) ≠ 0 := by exact_mod_cast hi
    have he' : (z.re:ℚ)*z.re+z.re*z.im-z.im*z.im = 0 := by exact_mod_cast he
    have hs : IsSquare (5 : ℚ) := by
      refine ⟨(2*(z.re : ℚ)+z.im)/z.im, ?_⟩
      field_simp
      linear_combination -4*he'
    exact (by norm_num : ¬ IsSquare (5 : ℕ)) (Rat.isSquare_natCast_iff.mp hs)
private def nearestQuotient (x y : GoldenInt) : GoldenInt :=
  ⟨round (((x*star y).re : ℚ)/y.norm), round (((x*star y).im : ℚ)/y.norm)⟩
private theorem norm_error {s t : ℚ} (hs : |s| ≤ 1/2) (ht : |t| ≤ 1/2) :
    |s*s+s*t-t*t| < 1 := by
  calc
    _ ≤ |s*s|+|s*t|+|t*t| := (abs_sub (s*s+s*t) (t*t)).trans
      (add_le_add_left (abs_add_le (s*s) (s*t)) |t*t|)
    _ < 1 := by
      simp only [abs_mul]
      nlinarith only [mul_le_mul hs hs (abs_nonneg _) (by norm_num),
        mul_le_mul hs ht (abs_nonneg _) (by norm_num),
        mul_le_mul ht ht (abs_nonneg _) (by norm_num)]
private theorem rem_lt (x y : GoldenInt) (hy : y ≠ 0) :
    (x-y*nearestQuotient x y).norm.natAbs < y.norm.natAbs := by
  let q := nearestQuotient x y
  let u := x*star y
  let n := y.norm
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast norm_nonzero hy
  let s : ℚ := (u.re:ℚ)/n-q.re
  let t : ℚ := (u.im:ℚ)/n-q.im
  have he : |s*s+s*t-t*t| < 1 := norm_error (abs_sub_round _) (abs_sub_round _)
  have heq : (x-y*q)*star y = u - (algebraMap ℤ GoldenInt n)*q := by
    dsimp only [u,n]
    rw [algebraMap_norm_eq_mul_star]
    ring
  have H := congrArg (⇑(norm : GoldenInt →* ℤ)) heq
  rw [map_mul,QuadraticAlgebra.norm_star] at H
  change (x-y*q).norm*n = _ at H
  simp only [norm_def (u - _), re_sub,im_sub,re_mul,im_mul,algebraMap_re,algebraMap_im,
    zero_mul,mul_zero,add_zero,one_mul] at H
  have hst : ((x-y*q).norm : ℚ)/n = s*s+s*t-t*t := by
    dsimp only [s,t]
    field_simp
    exact_mod_cast (by linear_combination H :
      (x-y*q).norm*n = (u.re-n*q.re)*(u.re-n*q.re+(u.im-n*q.im))-(u.im-n*q.im)^2)
  rw [← hst,abs_div, div_lt_one (abs_pos.mpr hn)] at he
  change (x-y*q).norm.natAbs < n.natAbs
  rw [← Int.ofNat_lt,← Int.abs_eq_natAbs,← Int.abs_eq_natAbs]
  exact_mod_cast he
/-- Rounding each coefficient gives a Euclidean algorithm for the absolute
norm, since the norm of the rounding error has absolute value at most 3/4. -/
private abbrev goldenEuclidean : EuclideanDomain GoldenInt :=
  { (inferInstance : CommRing GoldenInt), (inferInstance : Nontrivial GoldenInt) with
    quotient := nearestQuotient
    quotient_zero := by intro a; simp [nearestQuotient]
    remainder := fun a b => a-b*nearestQuotient a b
    quotient_mul_add_remainder_eq := by intros; ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure fun a : GoldenInt => a.norm.natAbs).wf
    remainder_lt := rem_lt
    mul_left_not_lt := by
      intro a b hb
      rw [map_mul,Int.natAbs_mul]
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (norm_nonzero hb))) }
theorem golden_associated_fifth {a b v : GoldenInt} (hc : IsCoprime a b) (h : a*b=v^5) :
    ∃ g : GoldenInt, Associated (g^5) a := by
  let _ := goldenEuclidean
  exact exists_associated_pow_of_mul_eq_pow' hc h
private def phi : GoldenInt := ⟨0,1⟩
private def phiInv : GoldenInt := ⟨-1,1⟩
private theorem golden_smaller {a b : ℤ} (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b = -1)
    (hb : 5 ≤ |b|) : |5*a+8*b| < |b| ∨ |5*a-3*b| < |b| := by
  have hh : |(5*a+8*b)*(5*a-3*b)| ≤ b*b+25 := by
    rw [show (5*a+8*b)*(5*a-3*b)=b*b+25*(a*a+a*b-b*b) by ring]
    rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> nlinarith [sq_nonneg b]
  rw [abs_mul] at hh
  have hd := abs_sub (5*a+8*b) (5*a-3*b)
  rw [show 5*a+8*b-(5*a-3*b)=11*b by ring,abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 11)] at hd
  by_contra! hn
  have hb' : |b| * |b| = b*b := by rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)]
  rcases le_total |5*a+8*b| |5*a-3*b| with hl|hl
  · have hle : 5*|b| ≤ |5*a-3*b| := by omega
    nlinarith only [hb', hh, mul_le_mul hn.1 hle (by positivity) (abs_nonneg _),
      mul_le_mul hb hb (by norm_num) (abs_nonneg _)]
  · have hle : 5*|b| ≤ |5*a+8*b| := by omega
    nlinarith only [hb', hh, mul_le_mul hle hn.2 (abs_nonneg _) (abs_nonneg _),
      mul_le_mul hb hb (by norm_num) (abs_nonneg _)]
/-- A unit whose φ-coefficient is divisible by five is itself a fifth power.
Multiplication by φ⁵ or φ⁻⁵ reduces the absolute value of that coefficient. -/
theorem golden_unit_fifth (u : GoldenInt) (hu : IsUnit u) (h5 : 5 ∣ u.im) :
    ∃ v : GoldenInt, u = v^5 := by
  have H := Int.isUnit_iff.mp (hu.map (norm : GoldenInt →* ℤ))
  by_cases hz : u.im = 0
  · simp [norm_def,hz] at H
    have hv : u.re = 1 ∨ u.re = -1 := by
      rcases H with H|H
      · simpa using (Int.mul_eq_one_iff_eq_one_or_neg_one.mp H)
      · nlinarith [sq_nonneg u.re]
    rcases hv with hv|hv
    · exact ⟨1, by apply QuadraticAlgebra.ext <;> simp [hv,hz]⟩
    · exact ⟨-1, by rw [show (-1:GoldenInt)^5 = -1 by decide]; apply QuadraticAlgebra.ext <;> simp [hv,hz]⟩
  have hge : 5 ≤ |u.im| := by
    obtain ⟨k,hk⟩ := h5
    rw [hk,abs_mul,abs_of_nonneg (by decide : (0:ℤ) ≤ 5)]
    have hk' : k ≠ 0 := by rintro rfl; simp_all
    have := abs_pos.mpr hk'
    omega
  have hn : phi*phiInv=1 := by decide
  have hφ : IsUnit phi := IsUnit.of_mul_eq_one _ hn
  have hψ : IsUnit phiInv := IsUnit.of_mul_eq_one _ (by rwa [mul_comm phiInv phi])
  have h₁ : (u*phi^5).im = 5*u.re+8*u.im := by
    simp [phi,pow_succ]; ring
  have h₂ : (u*phiInv^5).im = 5*u.re-3*u.im := by
    simp [phiInv,pow_succ]; ring
  rcases golden_smaller (by simpa [norm_def] using H) hge with h | h
  · have hs : (u*phi^5).im.natAbs < u.im.natAbs := by
      rw [h₁]; rwa [← Int.ofNat_lt,← Int.abs_eq_natAbs,← Int.abs_eq_natAbs]
    obtain ⟨v,hv⟩ := golden_unit_fifth (u*phi^5) (hu.mul (hφ.pow 5))
      (by rw [h₁]; exact dvd_add (dvd_mul_right ..) (dvd_mul_of_dvd_right h5 _))
    exact ⟨v*phiInv, by rw [mul_pow,← hv,mul_assoc,← mul_pow,hn,one_pow,mul_one]⟩
  · have hs : (u*phiInv^5).im.natAbs < u.im.natAbs := by
      rw [h₂]; rwa [← Int.ofNat_lt,← Int.abs_eq_natAbs,← Int.abs_eq_natAbs]
    obtain ⟨v,hv⟩ := golden_unit_fifth (u*phiInv^5) (hu.mul (hψ.pow 5))
      (by rw [h₂]; exact dvd_sub (dvd_mul_right ..) (dvd_mul_of_dvd_right h5 _))
    exact ⟨v*phi, by rw [mul_pow,← hv,mul_assoc,← mul_pow,mul_comm phiInv,hn,one_pow,mul_one]⟩
termination_by u.im.natAbs
decreasing_by all_goals exact hs
end Submission.Obl.Mazur__level_twentyFive_quintic
