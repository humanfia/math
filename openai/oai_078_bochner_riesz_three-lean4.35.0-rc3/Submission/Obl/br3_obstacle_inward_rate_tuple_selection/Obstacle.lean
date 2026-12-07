import Mathlib

/-!
# Horizontal slices of the weak identity

Adapted from session x0319's `BR3ContactGeometry` (o054, branch x0319:
`Submission/Lib/BR3ContactGeometry/WeakDerivatives.lean` and `ContactObstacle.lean`),
written there from the supplied paper and Mathlib; restated here with `C¹` tests and
per-slice conclusions.
-/

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff

/-- The fields supplied by a weak derivative identity agree with the a.e. line derivatives of
a Lipschitz potential on the open patch. -/
theorem ae_lineDeriv_eq_of_weak {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsAddHaarMeasure μ] {K : NNReal}
    {f g : E → ℝ} (hf : LipschitzWith K f) (hg : LocallyIntegrable g μ)
    {U : Set E} (hU : IsOpen U) (v : E)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ q, f q * fderiv ℝ φ q v ∂μ) = -(∫ q, g q * φ q ∂μ)) :
    ∀ᵐ q ∂μ, q ∈ U → lineDeriv ℝ f q v = g q := by
  have hd := hf.locallyIntegrable_lineDeriv (μ := μ) v
  have hz : ∀ᵐ q ∂μ, q ∈ U → lineDeriv ℝ f q v - g q = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hd.sub hg).locallyIntegrableOn U)
    intro φ hφ hcomp hsupp
    have hiD := hd.integrable_smul_left_of_hasCompactSupport hφ.continuous hcomp
    have hiG := hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hcomp
    simp only [smul_eq_mul] at hiD hiG
    obtain ⟨L, hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcomp hφ (by simp)
    have hibp := hf.integral_lineDeriv_mul_eq (μ := μ) hLip hcomp v
    have hdiff := hφ.differentiable (by simp)
    simp_rw [hdiff.differentiableAt.lineDeriv_eq_fderiv, map_neg, neg_mul, integral_neg] at hibp
    have hid : (∫ q, φ q * lineDeriv ℝ f q v ∂μ) = ∫ q, φ q * g q ∂μ := by
      calc
        (∫ q, φ q * lineDeriv ℝ f q v ∂μ) =
            ∫ q, lineDeriv ℝ f q v * φ q ∂μ := by simp only [mul_comm]
        _ = -(∫ q, fderiv ℝ φ q v * f q ∂μ) := hibp
        _ = ∫ q, φ q * g q ∂μ := by
          simpa only [mul_comm, neg_neg] using
            congrArg Neg.neg (hweak φ (hφ.of_le (by simp)) hcomp hsupp)
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hiD hiG, hid, sub_self]
  filter_upwards [hz] with q hq hqU
  exact sub_eq_zero.mp (hq hqU)

/-- The horizontal line derivative is the ordinary derivative on the horizontal slice. -/
theorem horizontal_lineDeriv_eq (F : ℝ × ℝ → ℝ) (i u : ℝ) :
    lineDeriv ℝ F (i, u) (1, 0) = deriv (fun s => F (s, u)) i := by
  have heq : (fun t : ℝ => F ((i, u) + t • (1, 0))) = fun t => F (i + t, u) := by
    funext t
    simp
  rw [lineDeriv, heq]
  simpa using deriv_comp_const_add (fun s => F (s, u)) i 0

/-- For almost every time, the horizontal slice derivative of the potential is the weak
horizontal derivative. -/
theorem ae_slice_deriv {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} (hg : LocallyIntegrable g (volume : Measure (ℝ × ℝ)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hweak : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ q, Φ q * (fderiv ℝ φ q) (1, 0)) = -(∫ q, g q * φ q)) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ y ∂(volume : Measure ℝ),
      (y, t) ∈ U → deriv (fun s => Φ (s, t)) y = g (y, t) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hd := ae_lineDeriv_eq_of_weak hΦ hg hU (1, 0) hweak
  have hd' : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      q ∈ U → deriv (fun s => Φ (s, q.2)) q.1 = g q := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [hd] with q hq hqU
    rw [← Prod.eta q] at hq
    simpa only [horizontal_lineDeriv_eq] using hq hqU
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hd'
  exact Measure.ae_ae_of_ae_prod hswap

/-- On a good horizontal slice, increments of the potential are integrals of the weak
horizontal derivative. -/
theorem slice_increment {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {t : ℝ}
    (ht : ∀ᵐ y ∂(volume : Measure ℝ), (y, t) ∈ U → deriv (fun s => Φ (s, t)) y = g (y, t))
    {y z : ℝ} (hU : ∀ x ∈ uIcc y z, (x, t) ∈ U) :
    Φ (z, t) - Φ (y, t) = ∫ x in y..z, g (x, t) := by
  have hslice : LipschitzWith K (fun i => Φ (i, t)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x x'
    simpa only [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using
      hΦ.dist_le_mul (x, t) (x', t)
  have hAC := hslice.lipschitzOnWith.absolutelyContinuousOnInterval (a := y) (b := z)
  rw [← hAC.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ht] with x hx hxI
  rw [hx (hU x (uIoc_subset_uIcc hxI))]

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology

/-- Moving the endpoints of an interval integral of a bounded function. -/
theorem abs_intervalIntegral_sub_le {G : ℝ → ℝ}
    (hG : ∀ a b : ℝ, IntervalIntegrable G volume a b) {C : ℝ} (hC : ∀ x, |G x| ≤ C)
    (a b a' b' : ℝ) :
    |(∫ x in a..b, G x) - ∫ x in a'..b', G x| ≤ C * (|a - a'| + |b - b'|) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hG a a') (hG a' b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hG a' b') (hG b' b)
  have heq : (∫ x in a..b, G x) - ∫ x in a'..b', G x =
      (∫ x in a..a', G x) + ∫ x in b'..b, G x := by linarith
  rw [heq]
  have hC' : ∀ x, ‖G x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hC x
  have e1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a')
    (fun x _ => hC' x)
  have e2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b') (b := b)
    (fun x _ => hC' x)
  simp only [Real.norm_eq_abs] at e1 e2
  rw [abs_sub_comm a' a] at e1
  calc |(∫ x in a..a', G x) + ∫ x in b'..b, G x|
      ≤ |∫ x in a..a', G x| + |∫ x in b'..b, G x| := abs_add_le _ _
    _ ≤ C * |a - a'| + C * |b - b'| := add_le_add e1 e2
    _ = C * (|a - a'| + |b - b'|) := by ring

/-- The obstacle with contact gives the minus slice surplus sign: the rate sum averages at
most `2` on a horizontal segment ending at the contact point. -/
theorem minus_slice_sign {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} {L t y : ℝ} {b H : ℝ → ℝ}
    (ht : ∀ᵐ x ∂(volume : Measure ℝ), (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} →
      deriv (fun s => Φ (s, t)) x = g (x, t))
    (hgi : IntervalIntegrable (fun x => g (x, t)) volume y (b t))
    (htI : t ∈ Ioo (0:ℝ) 1) (hy : 0 ≤ y) (hyb : y ≤ b t) (hbL : b t + L * t ≤ L)
    (hobst : 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t))
    (hcontact : Φ (b t, t) = 2 * b t + H t) :
    (∫ x in y..b t, (g (x, t) - 2)) ≤ 0 := by
  have hinc := slice_increment (U := {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1}) hΦ ht
    (y := y) (z := b t) (fun x _ => htI)
  rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, ← hinc]
  have := hobst hy (by linarith)
  linarith

/-- The obstacle with contact gives the plus slice surplus sign. -/
theorem plus_slice_sign {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} {L t z : ℝ} {b H : ℝ → ℝ}
    (ht : ∀ᵐ x ∂(volume : Measure ℝ), (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} →
      deriv (fun s => Φ (s, t)) x = g (x, t))
    (hgi : IntervalIntegrable (fun x => g (x, t)) volume (b t) z)
    (htI : t ∈ Ioo (0:ℝ) 1) (hb0 : 0 ≤ b t) (hbz : b t ≤ z) (hzL : z + L * t ≤ L)
    (hobst : 0 ≤ z → z + L * t ≤ L → 2 * z + H t ≤ Φ (z, t))
    (hcontact : Φ (b t, t) = 2 * b t + H t) :
    0 ≤ ∫ x in b t..z, (g (x, t) - 2) := by
  have hinc := slice_increment (U := {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1}) hΦ ht
    (y := b t) (z := z) (fun x _ => htI)
  rw [intervalIntegral.integral_sub hgi intervalIntegrable_const, intervalIntegral.integral_const,
    smul_eq_mul, ← hinc]
  have := hobst (by linarith) hzL
  linarith

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
