import Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource.ClassLabelLists

/-! A fixed polynomial-size finite carrier for all literal own-intercept classes. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource

open MeasureTheory Set

noncomputable section

/-- Every assigned line has its class in this finite carrier. -/
def AtlasData.fullClassCatalog {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    (N width : ℝ) (Mf : ℕ) : Finset (Fin a.n × ℤ) :=
  Finset.univ.product (codeWindow width (300 * (N ^ Mf) ^ 3) 0)

theorem AtlasData.Valid.mem_fullClassCatalog {W m Mp Dp : ℕ} {p : OriginalPath W}
    {N L κ₁ δ₀ σ : ℝ} {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {E : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    (hp : p.Valid 0 N L ω ν E B f κ₁ m s δ₀ Mp Dp σ)
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ} {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν E B m s Ξ Mf Df 2 α e H)
    (hN : 2 ≤ N) {width : ℝ} (hw : 0 < width)
    (v : Fin a.n) (l : Trajectory) (hl : l ∈ a.assigned v) :
    (v,a.interceptCode v width l) ∈ a.fullClassCatalog N width Mf := by
  classical
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,?_⟩
  exact mem_codeWindow hw (by simpa only [sub_zero] using ha.ownIntercept_bound hp hN v l hl)

theorem fullClassCatalog_card {W : ℕ} {p : OriginalPath W} (a : AtlasData p)
    {N width : ℝ} {Mf ML : ℕ} (hN : 2 ≤ N)
    (hn : (a.n : ℝ) ≤ N ^ Mf) (hw : 0 < width)
    (hwidth : (N ^ ML)⁻¹ ≤ width) :
    ((a.fullClassCatalog N width Mf).card : ℝ) ≤ N ^ (4 * Mf + ML + 10) := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hpow : 0 < N ^ ML := by positivity
  have hinv : width⁻¹ ≤ N ^ ML := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < (N ^ ML)⁻¹) hwidth
    simpa only [one_div,inv_inv] using hh
  have hcodes := card_codeWindow_le (c := 0) hw (by positivity : 0 ≤ 300 * (N ^ Mf) ^ 3)
  have hprod : ((a.fullClassCatalog N width Mf).card : ℝ) ≤
      N ^ Mf * (600 * (N ^ Mf) ^ 3 * N ^ ML + 2) := by
    rw [AtlasData.fullClassCatalog,Finset.product_eq_sprod,Finset.card_product]
    simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_mul]
    apply mul_le_mul hn ?_ (by positivity) (by positivity)
    apply hcodes.trans
    rw [div_eq_mul_inv]
    have hh := mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 600 * (N ^ Mf) ^ 3)
    nlinarith only [hh]
  have hbig : 1 ≤ N ^ (3 * Mf + ML) := one_le_pow₀ hN1
  have h600 : 602 ≤ N ^ 10 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN 10
    norm_num at hh
    linarith
  calc _ ≤ N ^ Mf * (600 * (N ^ Mf) ^ 3 * N ^ ML + 2) := hprod
       _ ≤ N ^ Mf * (602 * N ^ (3 * Mf + ML)) := by
         apply mul_le_mul_of_nonneg_left ?_ (by positivity)
         rw [← pow_mul,mul_assoc,← pow_add]
         have heq : Mf * 3 + ML = 3 * Mf + ML := by omega
         rw [heq]
         nlinarith only [hbig]
       _ = 602 * N ^ (4 * Mf + ML) := by
         rw [mul_left_comm,← pow_add]
         congr 2
         omega
       _ ≤ N ^ 10 * N ^ (4 * Mf + ML) := mul_le_mul_of_nonneg_right h600 (by positivity)
       _ = _ := by rw [← pow_add]; congr 1; omega

theorem class_width_lower_at_depth {N L rc width : ℝ} (hN : 1 ≤ N)
    (hrc : rc ≤ L) (hw : delta N rc ≤ width) : (N ^ ⌈L⌉₊)⁻¹ ≤ width := by
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  calc _ = N ^ (-((⌈L⌉₊ : ℕ) : ℝ)) := by rw [Real.rpow_neg hN0.le,Real.rpow_natCast]
       _ ≤ N ^ (-rc) := Real.rpow_le_rpow_of_exponent_le hN
         (neg_le_neg (hrc.trans (Nat.le_ceil _)))
       _ ≤ delta N rc := (Submission.Obl.k4_profile_density_bounds.width_bounds hN0 rc).1
       _ ≤ width := hw

end
end Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
