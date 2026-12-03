/-
Uniform gains and concavity for clipped half-scale population profiles.

Adapted from: here:o151
Own proofs by session x0819: ConcaveHalfScale, ConcaveChartShape and
ConcaveAverage under Submission/Obl/br3_rw_ahlfors_preprojection_chart/.
Motivation from o157/x0782's findings is retained below. This general
library imports only Mathlib; no geometric realization or open incidence
obligation is assumed.
-/
/- Own scalar proofs by x0819. Motivated by this LOT tree's o157 findings
by x0782 (2026-10-20 21:47Z and 22:11Z). The fixed half-scale choice and
the combined classical/endpoint/middle envelope are own deductions. -/
import Mathlib

namespace Submission.Lib.BR3HalfProfile

noncomputable section

/-- The lower envelope supplied by classical, endpoint and middle rates.
Here `c=s/2-γ`, so the middle rate at point dimension `x` is `x/2+c`. -/
def envelope (c x : ℝ) : ℝ := min x (min 1 (x / 2 + c))

theorem envelope_mono (c : ℝ) : Monotone (envelope c) := by
  intro x y hxy
  unfold envelope
  exact min_le_min hxy (min_le_min le_rfl (by linarith))

/-- Extra coarse information pays for any corresponding decrease of the
conditional chart dimension. The statement retains all three rate branches. -/
theorem compensated_mono (c C : ℝ) :
    Monotone (fun a : ℝ => a + envelope c (C - a)) := by
  intro a b hab
  unfold envelope
  simp only [min_def]
  split_ifs <;> linarith

/-- In a concave profile, a positive excess anywhere yields a quantitative
excess at the fixed half scale. -/
theorem excess_at_half {f : ℝ → ℝ} {d θ v : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) (hzero : f 0 = 0) (hone : f 1 = d)
    (hv : v ∈ Set.Icc 0 1) (hθ : 0 ≤ θ) (hexcess : d * v + θ ≤ f v) :
    d / 2 + θ / 2 ≤ f (1 / 2) := by
  by_cases hvhalf : v ≤ 1 / 2
  · have hden : 0 < 1 - v := by linarith [hv.1]
    let a := 1 / (2 * (1 - v))
    let b := 1 - a
    have ha0 : 0 ≤ a := by dsimp [a]; positivity
    have ha1 : a ≤ 1 := by
      dsimp [a]
      apply (div_le_iff₀ (by positivity : 0 < 2 * (1 - v))).mpr
      linarith
    have hb0 : 0 ≤ b := by dsimp [b]; linarith
    have hab : a + b = 1 := by dsimp [b]; ring
    have hpoint : a * v + b * 1 = 1 / 2 := by
      dsimp [a, b]
      field_simp
      ring
    have hc := hf.2 hv (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      ha0 hb0 hab
    simp only [smul_eq_mul, hpoint, hone] at hc
    have haHalf : 1 / 2 ≤ a := by
      dsimp [a]
      apply (le_div_iff₀ (by positivity : 0 < 2 * (1 - v))).mpr
      linarith [hv.1]
    have hmul := mul_le_mul_of_nonneg_left hexcess ha0
    have hθmul := mul_le_mul_of_nonneg_right haHalf hθ
    have hpointd := congrArg (fun x : ℝ => d * x) hpoint
    nlinarith only [hc, hmul, hθmul, hpointd]
  · have hv0 : 0 < v := by linarith
    let b := 1 / (2 * v)
    let a := 1 - b
    have hb0 : 0 ≤ b := by dsimp [b]; positivity
    have hb1 : b ≤ 1 := by
      dsimp [b]
      apply (div_le_iff₀ (by positivity : 0 < 2 * v)).mpr
      linarith
    have ha0 : 0 ≤ a := by dsimp [a]; linarith
    have hab : a + b = 1 := by dsimp [a]; ring
    have hpoint : a * 0 + b * v = 1 / 2 := by
      dsimp [a, b]
      field_simp
      ring
    have hc := hf.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
      hv ha0 hb0 hab
    have hpoint' : b * v = 1 / 2 := by simpa only [mul_zero, zero_add] using hpoint
    simp only [smul_eq_mul, hzero, mul_zero, zero_add, hpoint'] at hc
    have hbHalf : 1 / 2 ≤ b := by
      dsimp [b]
      apply (le_div_iff₀ (by positivity : 0 < 2 * v)).mpr
      linarith [hv.2]
    have hmul := mul_le_mul_of_nonneg_left hexcess hb0
    have hθmul := mul_le_mul_of_nonneg_right hbHalf hθ
    have hpointd := congrArg (fun x : ℝ => d * x) hpoint'
    nlinarith only [hc, hmul, hθmul, hpointd]

/-- The coarse half-profile has its minimum prefix slope at the endpoint. -/
theorem prefix_lower {f : ℝ → ℝ} {u : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) (hzero : f 0 = 0)
    (hu : u ∈ Set.Icc 0 (1 / 2)) : 2 * u * f (1 / 2) ≤ f u := by
  have h := hf.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * u by linarith [hu.2])
    (show 0 ≤ 2 * u by linarith [hu.1]) (show 1 - 2 * u + 2 * u = 1 by ring)
  have hp : 2 * u * (1 / 2 : ℝ) = u := by ring
  simpa only [smul_eq_mul, hzero, mul_zero, zero_add, hp] using h

/-- Every half-length translated window has its minimum prefix slope
at its own endpoint. Thus the local dimension is read from actual values
of the original profile. -/
theorem window_prefix_lower {f : ℝ → ℝ} {a u : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f)
    (ha : a ∈ Set.Icc 0 (1 / 2)) (hu : u ∈ Set.Icc 0 (1 / 2)) :
    2 * u * (f (a + 1 / 2) - f a) ≤ f (a + u) - f a := by
  have h := hf.2 (show a ∈ Set.Icc 0 1 by constructor <;> linarith [ha.1, ha.2])
    (show a + 1 / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [ha.1, ha.2])
    (show 0 ≤ 1 - 2 * u by linarith [hu.2])
    (show 0 ≤ 2 * u by linarith [hu.1]) (show 1 - 2 * u + 2 * u = 1 by ring)
  have hp : (1 - 2 * u) * a + 2 * u * (a + 1 / 2) = a + u := by ring
  simp only [smul_eq_mul, hp] at h
  linarith

/-- The chart profile for a half-scale tube is the minimum of three
concave expressions. This formula includes both the endpoint cap and
the classical rate on pencil-dominant pieces. -/
def chartProfile (f : ℝ → ℝ) (c a : ℝ) : ℝ :=
  f a + envelope c (2 * (f (a + 1 / 2) - f a)) / 2 -
    envelope c (2 * f (1 / 2)) / 2

theorem chartProfile_eq (f : ℝ → ℝ) (c a : ℝ) :
    chartProfile f c a =
      min (f (a + 1 / 2))
        (min (f a + 1 / 2) ((f a + f (a + 1 / 2)) / 2 + c / 2)) -
          envelope c (2 * f (1 / 2)) / 2 := by
  unfold chartProfile envelope
  simp only [min_def]
  split_ifs <;> linarith

/-- The half-scale chart has the lower chord bound determined by its
actual terminal profile. No intermediate chart nonconcentration is assumed
as an extra scalar premise. -/
theorem chartProfile_lower {f : ℝ → ℝ} {c a : ℝ}
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) (hzero : f 0 = 0)
    (ha : a ∈ Set.Icc 0 (1 / 2)) :
    2 * a * chartProfile f c (1 / 2) ≤ chartProfile f c a := by
  have hfirst := hf.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * a by linarith [ha.2])
    (show 0 ≤ 2 * a by linarith [ha.1])
    (show 1 - 2 * a + 2 * a = 1 by ring)
  have hsecond := hf.2
    (show (1 / 2 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by constructor <;> norm_num)
    (show 0 ≤ 1 - 2 * a by linarith [ha.2])
    (show 0 ≤ 2 * a by linarith [ha.1])
    (show 1 - 2 * a + 2 * a = 1 by ring)
  have hfirstPoint : 2 * a * (1 / 2 : ℝ) = a := by ring
  have hsecondPoint : (1 - 2 * a) * (1 / 2) + 2 * a * 1 = a + 1 / 2 := by ring
  simp only [smul_eq_mul, hzero, mul_zero, zero_add, hfirstPoint] at hfirst
  simp only [smul_eq_mul, hsecondPoint] at hsecond
  rw [chartProfile_eq, chartProfile_eq]
  norm_num only
  let M := min (f 1) (min (f (1 / 2) + 1 / 2)
    ((f (1 / 2) + f 1) / 2 + c / 2))
  let k := envelope c (2 * f (1 / 2)) / 2
  have hM₁ : M ≤ f 1 := min_le_left _ _
  have hM₂ : M ≤ f (1 / 2) + 1 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hM₃ : M ≤ (f (1 / 2) + f 1) / 2 + c / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hk₁ : k ≤ f (1 / 2) := by
    have h := min_le_left (2 * f (1 / 2)) (min 1 (2 * f (1 / 2) / 2 + c))
    dsimp [k, envelope]
    linarith
  have hk₂ : k ≤ 1 / 2 := by
    have h : envelope c (2 * f (1 / 2)) ≤ 1 :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp [k]
    linarith
  have hk₃ : k ≤ f (1 / 2) / 2 + c / 2 := by
    have h : envelope c (2 * f (1 / 2)) ≤ 2 * f (1 / 2) / 2 + c :=
      (min_le_right _ _).trans (min_le_right _ _)
    dsimp [k]
    linarith
  change 2 * a * (M - k) ≤ min (f (a + 1 / 2))
    (min (f a + 1 / 2) ((f a + f (a + 1 / 2)) / 2 + c / 2)) - k
  rw [le_sub_iff_add_le, le_min_iff, le_min_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hM := mul_le_mul_of_nonneg_left hM₁ (by linarith [ha.1] : 0 ≤ 2 * a)
    have hk := mul_le_mul_of_nonneg_left hk₁ (by linarith [ha.2] : 0 ≤ 1 - 2 * a)
    nlinarith only [hsecond, hM, hk]
  · have hM := mul_le_mul_of_nonneg_left hM₂ (by linarith [ha.1] : 0 ≤ 2 * a)
    have hk := mul_le_mul_of_nonneg_left hk₂ (by linarith [ha.2] : 0 ≤ 1 - 2 * a)
    nlinarith only [hfirst, hM, hk]
  · have hM := mul_le_mul_of_nonneg_left hM₃ (by linarith [ha.1] : 0 ≤ 2 * a)
    have hk := mul_le_mul_of_nonneg_left hk₃ (by linarith [ha.2] : 0 ≤ 1 - 2 * a)
    nlinarith only [hfirst, hsecond, hM, hk]

/-- Positive gain in the half-scale recurrence. The chart dimension is
its actual terminal chord; it is allowed to be pencil-dominant. -/
theorem half_scale_gain {A c d e : ℝ}
    (_hc : 0 ≤ c) (he : 0 ≤ e) (hAd : d / 2 ≤ A) (_hAupper : A ≤ d)
    (heA : 2 * e ≤ A - d / 2)
    (hed : 8 * e ≤ d - 2 * c)
    (het : 4 * e ≤ 1 - (d / 2 + c)) :
    d / 2 + c + e ≤
      (envelope c (2 * A) +
        envelope c (2 * A + envelope c (2 * (d - A)) - envelope c (2 * A))) / 2 := by
  unfold envelope
  simp only [min_def]
  split_ifs <;> linarith

/-- The same gain survives actual coarse information and chart dimension
with additive losses. Neither quantity is replaced by a population
expectation or assumed equal to its lower rate. -/
theorem robust_half_scale_gain {A c d e δ I D : ℝ}
    (hc : 0 ≤ c) (he : 0 ≤ e) (hAd : d / 2 ≤ A) (hAupper : A ≤ d)
    (heA : 2 * e ≤ A - d / 2)
    (hed : 8 * e ≤ d - 2 * c)
    (het : 4 * e ≤ 1 - (d / 2 + c))
    (hI : envelope c (2 * A) - δ ≤ I)
    (hD : 2 * A + envelope c (2 * (d - A)) - I - δ ≤ D) :
    d / 2 + c + e - δ / 2 ≤ (I + envelope c D) / 2 := by
  have hgain := half_scale_gain hc he hAd hAupper heA hed het
  have hcomp := compensated_mono c
    (2 * A + envelope c (2 * (d - A)) - δ) hI
  dsimp only at hcomp
  have heq : 2 * A + envelope c (2 * (d - A)) - δ -
      (envelope c (2 * A) - δ) =
      2 * A + envelope c (2 * (d - A)) - envelope c (2 * A) := by ring
  rw [heq] at hcomp
  have hrate := envelope_mono c hD
  have heq' : 2 * A + envelope c (2 * (d - A)) - δ - I =
      2 * A + envelope c (2 * (d - A)) - I - δ := by ring
  rw [heq'] at hcomp
  linarith

/-- The half-scale gain is uniform over all concave increasing profiles
with a prescribed positive excess. Endpoint saturation and pencil-dominant
translated windows are included through `envelope`. This is a scalar
selection theorem; it does not assert geometric realization of a tube chart. -/
theorem uniform_half_scale_gain {c d θ : ℝ}
    (hc : 0 ≤ c) (hd : 2 * c < d) (ht : d / 2 + c < 1) (hθ : 0 < θ) :
    ∃ e : ℝ, 0 < e ∧ ∀ f : ℝ → ℝ,
      ConcaveOn ℝ (Set.Icc 0 1) f → MonotoneOn f (Set.Icc 0 1) →
      f 0 = 0 → f 1 = d →
      (∃ v ∈ Set.Icc 0 1, d * v + θ ≤ f v) →
      d / 2 + c + e ≤
        (envelope c (2 * f (1 / 2)) +
          envelope c (2 * chartProfile f c (1 / 2))) / 2 := by
  let e := min (θ / 8) (min ((d - 2 * c) / 16) ((1 - (d / 2 + c)) / 8))
  have he : 0 < e := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heθ : e ≤ θ / 8 := min_le_left _ _
  have hed : e ≤ (d - 2 * c) / 16 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have het : e ≤ (1 - (d / 2 + c)) / 8 :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨e, he, ?_⟩
  intro f hf hmono hzero hone hexcess
  obtain ⟨v, hv, hexcess⟩ := hexcess
  have hhalf := excess_at_half hf hzero hone hv hθ.le hexcess
  have hupper : f (1 / 2) ≤ d := by
    rw [← hone]
    exact hmono (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
  have hgain := half_scale_gain (A := f (1 / 2)) hc he.le
    (by linarith) hupper (by linarith) (by linarith) (by linarith)
  have hchart : 2 * chartProfile f c (1 / 2) =
      2 * f (1 / 2) + envelope c (2 * (d - f (1 / 2))) -
        envelope c (2 * f (1 / 2)) := by
    unfold chartProfile
    rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, hone]
    ring
  rw [hchart]
  exact hgain

end

end Submission.Lib.BR3HalfProfile


namespace Submission.Lib.BR3HalfProfile

/-- The full clipped half-chart transformation preserves concavity,
including both the classical and endpoint branches. -/
theorem chartProfile_concave {f : ℝ → ℝ} (c : ℝ)
    (hf : ConcaveOn ℝ (Set.Icc 0 1) f) :
    ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (chartProfile f c) := by
  have hhalf : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) f :=
    hf.subset (by intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩) (convex_Icc _ _)
  have hshift : ConcaveOn ℝ (Set.Icc 0 (1 / 2)) (fun x => f (x + 1 / 2)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hf.2
      (show x + 1 / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [hx.1, hx.2])
      (show y + 1 / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [hy.1, hy.2]) ha hb hab
    have hp : a * (x + 1 / 2) + b * (y + 1 / 2) =
        a * x + b * y + 1 / 2 := by nlinarith only [hab]
    simpa only [smul_eq_mul, hp] using h
  have havg : ConcaveOn ℝ (Set.Icc 0 (1 / 2))
      (fun x => (f x + f (x + 1 / 2)) / 2 + c / 2) := by
    apply (((hhalf.add hshift).smul
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)).add_const (c / 2)).congr
    intro x _
    change (1 / 2 : ℝ) * (f x + f (x + 1 / 2)) + c / 2 = _
    ring
  have hmin : ConcaveOn ℝ (Set.Icc 0 (1 / 2))
      (fun x => min (f (x + 1 / 2))
        (min (f x + 1 / 2) ((f x + f (x + 1 / 2)) / 2 + c / 2))) :=
    hshift.inf ((hhalf.add_const (1 / 2)).inf havg)
  apply (hmin.add_const (-(envelope c (2 * f (1 / 2)) / 2))).congr
  intro x _
  rw [chartProfile_eq]
  dsimp
  ring

/-- Increasing source profiles give increasing half-chart profiles. -/
theorem chartProfile_monotone {f : ℝ → ℝ} (c : ℝ)
    (hf : MonotoneOn f (Set.Icc 0 1)) :
    MonotoneOn (chartProfile f c) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have h₁ := hf (show x ∈ Set.Icc 0 1 by constructor <;> linarith [hx.1, hx.2])
    (show y ∈ Set.Icc 0 1 by constructor <;> linarith [hy.1, hy.2]) hxy
  have h₂ := hf
    (show x + 1 / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [hx.1, hx.2])
    (show y + 1 / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [hy.1, hy.2])
    (by linarith)
  rw [chartProfile_eq, chartProfile_eq]
  exact sub_le_sub_right (min_le_min h₂
    (min_le_min (by linarith) (by linarith))) _

theorem chartProfile_zero {f : ℝ → ℝ} (c : ℝ) (hf : f 0 = 0) :
    chartProfile f c 0 = 0 := by
  simp [chartProfile, hf]

theorem chartProfile_nonneg {f : ℝ → ℝ} (c : ℝ)
    (hf : MonotoneOn f (Set.Icc 0 1)) (hzero : f 0 = 0)
    {a : ℝ} (ha : a ∈ Set.Icc 0 (1 / 2)) : 0 ≤ chartProfile f c a := by
  have h := chartProfile_monotone c hf
    (show (0 : ℝ) ∈ Set.Icc 0 (1 / 2) by constructor <;> norm_num) ha ha.1
  simpa only [chartProfile_zero c hzero] using h

end Submission.Lib.BR3HalfProfile


namespace Submission.Lib.BR3HalfProfile

/-- Apply compensation inside each conditioning label before averaging.
The dimensions `D i` may vary arbitrarily; no concavity inequality is used
to replace the average of their clipped rates by the clipped mean dimension.
Bad labels are charged by their original weights. -/
theorem averaged_half_scale_gain {ι : Type*} [DecidableEq ι]
    {A c d e δ β : ℝ} (S G : Finset ι) (ω I D : ι → ℝ)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hAd : d / 2 ≤ A) (hAupper : A ≤ d)
    (heA : 2 * e ≤ A - d / 2)
    (hed : 8 * e ≤ d - 2 * c)
    (het : 4 * e ≤ 1 - (d / 2 + c)) (hδ : δ ≤ e)
    (hGS : G ⊆ S) (hω : ∀ i ∈ S, 0 ≤ ω i)
    (hmass : 1 - β ≤ ∑ i ∈ G, ω i)
    (hI0 : ∀ i ∈ S, 0 ≤ I i) (hD0 : ∀ i ∈ S, 0 ≤ D i)
    (hI : ∀ i ∈ G, envelope c (2 * A) - δ ≤ I i)
    (hD : ∀ i ∈ G,
      2 * A + envelope c (2 * (d - A)) - I i - δ ≤ D i) :
    (1 - β) * (d / 2 + c + e - δ / 2) ≤
      ∑ i ∈ S, ω i * ((I i + envelope c (D i)) / 2) := by
  have hq : 0 ≤ d / 2 + c + e - δ / 2 := by linarith
  have hprice : ∀ i ∈ S, 0 ≤ (I i + envelope c (D i)) / 2 := by
    intro i hi
    have henv : 0 ≤ envelope c (D i) :=
      le_min (hD0 i hi) (le_min zero_le_one (by linarith [hD0 i hi]))
    exact div_nonneg (add_nonneg (hI0 i hi) henv) (by norm_num)
  calc
    (1 - β) * (d / 2 + c + e - δ / 2) ≤
        (∑ i ∈ G, ω i) * (d / 2 + c + e - δ / 2) :=
      mul_le_mul_of_nonneg_right hmass hq
    _ = ∑ i ∈ G, ω i * (d / 2 + c + e - δ / 2) := Finset.sum_mul ..
    _ ≤ ∑ i ∈ G, ω i * ((I i + envelope c (D i)) / 2) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left
        (robust_half_scale_gain hc he hAd hAupper heA hed het (hI i hi) (hD i hi))
        (hω i (hGS hi))
    _ ≤ ∑ i ∈ S, ω i * ((I i + envelope c (D i)) / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hGS
        (fun i hi _ => mul_nonneg (hω i hi) (hprice i hi))

end Submission.Lib.BR3HalfProfile
