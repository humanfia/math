import Mathlib

/-!
# Exponential reparametrization of a finite extinction interval

The change of time `t ↦ T * (1 - exp (-t / T))` maps the nonnegative real
axis to `[0,T)`. Its derivative is the reciprocal of the metric dilation
`exp (t / T)`, so the rescaled Ricci equation has constant normalization.
-/

namespace Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay

open Set

noncomputable def extinctionTime (T t : ℝ) : ℝ :=
  T * (1 - Real.exp (-t / T))

noncomputable def extinctionScale (T t : ℝ) : ℝ :=
  Real.exp (t / T)

theorem extinctionTime_zero (T : ℝ) : extinctionTime T 0 = 0 := by
  simp [extinctionTime]

theorem extinctionScale_zero (T : ℝ) : extinctionScale T 0 = 1 := by
  simp [extinctionScale]

theorem extinctionScale_pos (T t : ℝ) : 0 < extinctionScale T t :=
  Real.exp_pos _

theorem extinctionTime_mem {T : ℝ} (hT : 0 < T) {t : ℝ} (ht : 0 ≤ t) :
    extinctionTime T t ∈ Ico 0 T := by
  have he : Real.exp (-t / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hT.le)
  constructor
  · exact mul_nonneg hT.le (sub_nonneg.mpr he)
  · dsimp [extinctionTime]
    nlinarith [Real.exp_pos (-t / T)]

theorem extinctionTime_remaining (T t : ℝ) :
    T - extinctionTime T t = T * Real.exp (-t / T) := by
  dsimp [extinctionTime]
  ring

theorem extinctionScale_cancel (T t : ℝ) :
    extinctionScale T t * Real.exp (-t / T) = 1 := by
  rw [extinctionScale, ← Real.exp_add]
  convert Real.exp_zero using 1
  congr 1
  ring

theorem extinctionScale_remaining (T t : ℝ) :
    extinctionScale T t * (T - extinctionTime T t) = T := by
  rw [extinctionTime_remaining, ← mul_assoc, mul_comm (extinctionScale T t) T,
    mul_assoc, extinctionScale_cancel, mul_one]

theorem extinctionTime_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (extinctionTime T) := by
  exact contDiff_const.mul (contDiff_const.sub ((contDiff_id.neg.div_const T).exp))

theorem extinctionScale_smooth (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (extinctionScale T) := by
  exact (contDiff_id.div_const T).exp

theorem extinctionTime_deriv {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (extinctionTime T) (Real.exp (-t / T)) t := by
  have hd := (((hasDerivAt_id t).neg.div_const T).exp.const_sub 1).const_mul T
  change HasDerivAt (extinctionTime T)
    (T * -(Real.exp (-t / T) * (-1 / T))) t at hd
  convert hd using 1
  field_simp

theorem extinctionScale_deriv (T t : ℝ) :
    HasDerivAt (extinctionScale T) (T⁻¹ * extinctionScale T t) t := by
  change HasDerivAt (fun s => Real.exp (s / T)) (T⁻¹ * Real.exp (t / T)) t
  simpa only [id_eq, one_div, mul_comm] using
    ((hasDerivAt_id t).div_const T).exp

/-- The product and chain rules for a tensor component under extinction normalization. -/
theorem extinction_rescale_deriv {T : ℝ} (hT : 0 < T) {t : ℝ} (_ht : 0 ≤ t)
    {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivWithinAt f f' (Ico 0 T) (extinctionTime T t)) :
    HasDerivWithinAt (fun s => extinctionScale T s * f (extinctionTime T s))
      (T⁻¹ * (extinctionScale T t * f (extinctionTime T t)) + f') (Ici 0) t := by
  have hc : HasDerivWithinAt (fun s => f (extinctionTime T s))
      (f' * Real.exp (-t / T)) (Ici 0) t :=
    hf.comp t (extinctionTime_deriv (ne_of_gt hT) t).hasDerivWithinAt
      (fun s hs => extinctionTime_mem hT hs)
  have hp := (extinctionScale_deriv T t).hasDerivWithinAt.mul hc
  have hx := extinctionScale_cancel T t
  have heq : T⁻¹ * extinctionScale T t * f (extinctionTime T t) +
      extinctionScale T t * (f' * Real.exp (-t / T)) =
      T⁻¹ * (extinctionScale T t * f (extinctionTime T t)) + f' := by
    calc
      _ = T⁻¹ * (extinctionScale T t * f (extinctionTime T t)) +
          f' * (extinctionScale T t * Real.exp (-t / T)) := by ring
      _ = _ := by rw [hx, mul_one]
  rw [heq] at hp
  exact hp

/-- Powers of the remaining lifespan become exponential rates. -/
theorem extinction_remaining_rpow {T : ℝ} (hT : 0 < T) (t δ : ℝ) :
    (T - extinctionTime T t) ^ δ = T ^ δ * Real.exp (-(δ / T) * t) := by
  rw [extinctionTime_remaining, Real.mul_rpow hT.le (Real.exp_pos _).le,
    ← Real.exp_mul]
  congr 2
  ring

theorem extinctionScale_inv (T t : ℝ) :
    (extinctionScale T t)⁻¹ = Real.exp (-t / T) := by
  rw [extinctionScale, ← Real.exp_neg]
  congr 1
  ring

/-- A polynomial Type-I curvature defect becomes exponential after normalization. -/
theorem extinction_rescale_decay {T : ℝ} (hT : 0 < T)
    {K : ℝ → ℝ} {k C δ : ℝ}
    (hK : ∀ s ∈ Ico 0 T, |(T - s) * K s - k| ≤ C * (T - s) ^ δ)
    {t : ℝ} (ht : 0 ≤ t) :
    |(extinctionScale T t)⁻¹ * K (extinctionTime T t) - k / T| ≤
      (C * T ^ δ / T) * Real.exp (-(δ / T) * t) := by
  rw [extinctionScale_inv]
  calc
    |Real.exp (-t / T) * K (extinctionTime T t) - k / T| =
        |((T - extinctionTime T t) * K (extinctionTime T t) - k) / T| := by
      congr 1
      rw [extinctionTime_remaining]
      field_simp
    _ = |(T - extinctionTime T t) * K (extinctionTime T t) - k| / T := by
      rw [abs_div, abs_of_pos hT]
    _ ≤ (C * (T - extinctionTime T t) ^ δ) / T :=
      div_le_div_of_nonneg_right (hK _ (extinctionTime_mem hT ht)) hT.le
    _ = (C * T ^ δ / T) * Real.exp (-(δ / T) * t) := by
      rw [extinction_remaining_rpow hT]
      ring

end Submission.Obl.SphereFlow__NearRound__normalized_curvature_decay
