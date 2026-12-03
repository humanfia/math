import Submission.Lib.BR3PacketCut.TwoColumnIntersection

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketCut
open Submission.Lib.BR3PacketFinite.Information
open MeasureTheory

/-- Two normal strips suffice: no bound on either tangential width is
needed in the intersection argument. -/
theorem normal_strips_difference_bound {e a d K : ℝ} {v v' z₁ z₂ r₁ r₂ : ℂ}
    (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hr₁ : ‖r₁‖ = 1) (hr₂ : ‖r₂‖ = 1)
    (hangle : e ^ d ≤ |(r₂ / r₁).im|)
    (hv₁ : |((v - z₁) * r₁).im| ≤ K * e ^ a)
    (hv'₁ : |((v' - z₁) * r₁).im| ≤ K * e ^ a)
    (hv₂ : |((v - z₂) * r₂).im| ≤ K * e ^ a)
    (hv'₂ : |((v' - z₂) * r₂).im| ≤ K * e ^ a) :
    ‖v - v'‖ ≤ 6 * K * e ^ (a - d) := by
  have hr₁ne : r₁ ≠ 0 := by intro h; simpa [h] using hr₁
  have hratio : ‖r₂ / r₁‖ = 1 := by rw [norm_div, hr₁, hr₂, div_self one_ne_zero]
  have hsim : 0 < |(r₂ / r₁).im| := (Real.rpow_pos_of_pos he _).trans_le hangle
  have hdiff (r z : ℂ) (h : |((v - z) * r).im| ≤ K * e ^ a)
      (h' : |((v' - z) * r).im| ≤ K * e ^ a) :
      |((v - v') * r).im| ≤ 2 * K * e ^ a := by
    have hid : (v - v') * r = (v - z) * r - (v' - z) * r := by ring
    rw [hid, Complex.sub_im]
    exact (abs_sub _ _).trans (by linarith)
  have hnormal := hdiff r₁ z₁ hv₁ hv'₁
  have hnormal' := hdiff r₂ z₂ hv₂ hv'₂
  have hid : ((v - v') * r₁) * (r₂ / r₁) = (v - v') * r₂ := by field_simp
  have htan := two_normals_control_tangent
    ((Complex.abs_re_le_norm (r₂ / r₁)).trans_eq hratio) hsim hnormal
    (by simpa only [hid] using hnormal')
  have htan' : |((v - v') * r₁).re| ≤ 4 * K * e ^ (a - d) := by
    refine htan.trans ((div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos he _) hangle).trans_eq ?_)
    rw [Real.rpow_sub he]
    ring
  have hpow := Real.rpow_le_rpow_of_exponent_ge he he1 (show a - d ≤ a by linarith)
  have him : |((v - v') * r₁).im| ≤ 2 * K * e ^ (a - d) :=
    hnormal.trans (mul_le_mul_of_nonneg_left hpow (by positivity))
  calc
    _ = ‖(v - v') * r₁‖ := by rw [norm_mul, hr₁, mul_one]
    _ ≤ |((v - v') * r₁).re| + |((v - v') * r₁).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ _ := by linarith

/-- The literal two-column normal-strip intersection entropy, with a
possibly coarser grid and an exact known time label. All geometry is on the
current law; the four coordinates are counted once. -/
theorem two_column_normal_strip_entropy
    {Ω P Q A : Type*} [Fintype Ω] [Fintype P] [Fintype Q] [Nonempty P]
    [MeasurableSpace Ω] [MeasurableSpace P] [MeasurableSpace Q]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass P] [MeasurableSingletonClass Q]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (coarse : Ω → P) (query : Ω → Q) (index : P → Fin 4 → ℤ)
    (known : P → A) (recover : Q → A)
    (hinj : Function.Injective (fun p => (known p, index p)))
    (good : Ω → Prop) (hgood : ∀ᵐ ω ∂μ, good ω)
    (hknown : ∀ ω, good ω → known (coarse ω) = recover (query ω))
    (velocity position : Ω → ℂ) (r₁ r₂ z₁ z₂ w₁ w₂ : Q → ℂ)
    (shift : Fin 4 → ℝ)
    {e u a d K : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hdepth : 0 ≤ u - a + d)
    (hr₁ : ∀ q, ‖r₁ q‖ = 1) (hr₂ : ∀ q, ‖r₂ q‖ = 1)
    (hangle : ∀ ω, good ω → e ^ d ≤ |(r₂ (query ω) / r₁ (query ω)).im|)
    (hindex : ∀ ω j, index (coarse ω) j =
      ⌊(twoColumnCoordinates (velocity ω) (position ω) j - shift j) / e ^ u⌋)
    (hv₁ : ∀ ω, good ω → |((velocity ω - z₁ (query ω)) * r₁ (query ω)).im| ≤ K * e ^ a)
    (hv₂ : ∀ ω, good ω → |((velocity ω - z₂ (query ω)) * r₂ (query ω)).im| ≤ K * e ^ a)
    (hx₁ : ∀ ω, good ω → |((position ω - w₁ (query ω)) * r₁ (query ω)).im| ≤ K * e ^ a)
    (hx₂ : ∀ ω, good ω → |((position ω - w₂ (query ω)) * r₂ (query ω)).im| ≤ K * e ^ a) :
    conditional μ coarse query ≤ 4 * ((u - a + d) * Real.log (1 / e) + Real.log (12 * K + 5)) := by
  have hconstant : 2 * (6 * K) + 5 = 12 * K + 5 := by ring
  apply (conditional_grid_entropy_of_fiber_diameter μ coarse query index known recover hinj
    good hgood hknown (fun ω j => twoColumnCoordinates (velocity ω) (position ω) j - shift j)
    he he1 hdepth (by positivity : 0 ≤ 6 * K) hindex ?_).trans (by norm_num [hconstant])
  intro ω ω' hω hω' hquery j
  have hv := normal_strips_difference_bound he he1 hd hK (hr₁ _) (hr₂ _) (hangle ω hω)
    (hv₁ ω hω) (by simpa only [hquery] using hv₁ ω' hω')
    (hv₂ ω hω) (by simpa only [hquery] using hv₂ ω' hω')
  have hx := normal_strips_difference_bound he he1 hd hK (hr₁ _) (hr₂ _) (hangle ω hω)
    (hx₁ ω hω) (by simpa only [hquery] using hx₁ ω' hω')
    (hx₂ ω hω) (by simpa only [hquery] using hx₂ ω' hω')
  have hexp : u - (u - a + d) = a - d := by ring
  rw [hexp]
  have hsub (x y z : ℝ) : (x - z) - (y - z) = x - y := by ring
  simp only [hsub]
  fin_cases j
  · simpa [twoColumnCoordinates, Complex.sub_re] using (Complex.abs_re_le_norm _).trans hv
  · simpa [twoColumnCoordinates, Complex.sub_im] using (Complex.abs_im_le_norm _).trans hv
  · simpa [twoColumnCoordinates, Complex.sub_re] using (Complex.abs_re_le_norm _).trans hx
  · simpa [twoColumnCoordinates, Complex.sub_im] using (Complex.abs_im_le_norm _).trans hx

end Submission.Obl.br3_forced_root_gap_rate_improvement
