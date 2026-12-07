import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Slab
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Trace
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Obstacle
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Regions
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceError

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology

/-- At a zero of a nonnegative function differentiable there, the derivative vanishes. -/
theorem deriv_eq_zero_of_lower_contact {b : ℝ → ℝ} {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ b t) (hbu : b u = 0) : deriv b u = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
  rw [hbu]
  exact hb0 t ht

/-- Contact with the upper aperture constraint forces the extreme speed. -/
theorem deriv_eq_of_upper_contact {b : ℝ → ℝ} {u L : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hdu : DifferentiableAt ℝ b u)
    (hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L) (hbu : b u + L * u = L) :
    deriv b u = -L := by
  have hmax : IsLocalMax (fun t => b t + L * t) u := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with t ht
    rw [hbu]
    exact hbL t ht
  have h0 := hmax.deriv_eq_zero
  have hd : deriv (fun t => b t + L * t) u = deriv b u + L := by
    have := (hdu.hasDerivAt.add ((hasDerivAt_id u).const_mul L))
    simp only [mul_one] at this
    exact this.deriv
  rw [hd] at h0
  linarith

/-- The tangent line of the contact curve. -/
def tangentLine (b₀ u p : ℝ) (t : ℝ) : ℝ := b₀ - p * (t - u)

/-- The minus tangent strip of width `ρ` over `|t-u| < ρ`. -/
def minusStrip (b₀ u p ρ : ℝ) : Set (ℝ × ℝ) :=
  slab (Ioo (u - ρ) (u + ρ)) (fun t => tangentLine b₀ u p t - ρ) (tangentLine b₀ u p)

/-- The plus tangent strip of width `ρ` over `|t-u| < ρ`. -/
def plusStrip (b₀ u p ρ : ℝ) : Set (ℝ × ℝ) :=
  slab (Ioo (u - ρ) (u + ρ)) (tangentLine b₀ u p) (fun t => tangentLine b₀ u p t + ρ)

theorem measurable_tangentLine (b₀ u p : ℝ) : Measurable (tangentLine b₀ u p) := by
  unfold tangentLine; fun_prop

theorem measurableSet_minusStrip (b₀ u p ρ : ℝ) : MeasurableSet (minusStrip b₀ u p ρ) :=
  measurableSet_slab measurableSet_Ioo ((measurable_tangentLine b₀ u p).sub_const ρ)
    (measurable_tangentLine b₀ u p)

theorem measurableSet_plusStrip (b₀ u p ρ : ℝ) : MeasurableSet (plusStrip b₀ u p ρ) :=
  measurableSet_slab measurableSet_Ioo (measurable_tangentLine b₀ u p)
    ((measurable_tangentLine b₀ u p).add_const ρ)

theorem norm_sub_lt_of_strip {b₀ u p ρ : ℝ} (hp : 0 ≤ p) {x : ℝ × ℝ}
    (ht : x.2 ∈ Ioo (u - ρ) (u + ρ)) (hx : |x.1 - tangentLine b₀ u p x.2| < ρ) :
    ‖x - (b₀, u)‖ < (p + 2) * ρ := by
  have hρ : 0 < ρ := by linarith [ht.1, ht.2]
  have h2 : |x.2 - u| < ρ := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 : |x.1 - b₀| < (p + 1) * ρ := by
    have he : x.1 - b₀ = (x.1 - tangentLine b₀ u p x.2) - p * (x.2 - u) := by
      unfold tangentLine; ring
    rw [he]
    calc |(x.1 - tangentLine b₀ u p x.2) - p * (x.2 - u)|
        ≤ |x.1 - tangentLine b₀ u p x.2| + |p * (x.2 - u)| := abs_sub _ _
      _ < ρ + p * ρ := by
          rw [abs_mul, abs_of_nonneg hp]
          have := mul_le_mul_of_nonneg_left h2.le hp
          linarith
      _ = (p + 1) * ρ := by ring
  rw [Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  apply max_lt
  · nlinarith
  · nlinarith

/-- The minus strip lies in the minus tangent half ball of radius `(p+2)ρ`. -/
theorem minusStrip_halfBall {b₀ u p ρ : ℝ} (hp : 0 ≤ p) :
    ∀ x ∈ minusStrip b₀ u p ρ, ‖x - (b₀, u)‖ < (p + 2) * ρ ∧
      (if (0 : Fin 2) = 0 then (x - (b₀, u)).1 + p * (x - (b₀, u)).2 < 0
       else 0 < (x - (b₀, u)).1 + p * (x - (b₀, u)).2) := by
  intro x hx
  obtain ⟨ht, h1, h2⟩ := hx
  have hs : (x - (b₀, u)).1 + p * (x - (b₀, u)).2 = x.1 - tangentLine b₀ u p x.2 := by
    simp only [Prod.fst_sub, Prod.snd_sub, tangentLine]; ring
  refine ⟨norm_sub_lt_of_strip hp ht ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith
  · simp only [ite_true, hs]; linarith

/-- The plus strip lies in the plus tangent half ball of radius `(p+2)ρ`. -/
theorem plusStrip_halfBall {b₀ u p ρ : ℝ} (hp : 0 ≤ p) :
    ∀ x ∈ plusStrip b₀ u p ρ, ‖x - (b₀, u)‖ < (p + 2) * ρ ∧
      (if (1 : Fin 2) = 0 then (x - (b₀, u)).1 + p * (x - (b₀, u)).2 < 0
       else 0 < (x - (b₀, u)).1 + p * (x - (b₀, u)).2) := by
  intro x hx
  obtain ⟨ht, h1, h2⟩ := hx
  have hs : (x - (b₀, u)).1 + p * (x - (b₀, u)).2 = x.1 - tangentLine b₀ u p x.2 := by
    simp only [Prod.fst_sub, Prod.snd_sub, tangentLine]; ring
  refine ⟨norm_sub_lt_of_strip hp ht ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith
  · have h10 : ¬ ((1 : Fin 2) = 0) := by decide
    simp only [h10, ite_false, hs]; linarith

theorem volume_minusStrip_lt_top (b₀ u p ρ : ℝ) (hp : 0 ≤ p) :
    volume (minusStrip b₀ u p ρ) < ⊤ := by
  apply (measure_mono (t := Metric.ball (b₀, u) ((p + 2) * ρ)) _).trans_lt measure_ball_lt_top
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (minusStrip_halfBall hp x hx).1

theorem volume_plusStrip_lt_top (b₀ u p ρ : ℝ) (hp : 0 ≤ p) :
    volume (plusStrip b₀ u p ρ) < ⊤ := by
  apply (measure_mono (t := Metric.ball (b₀, u) ((p + 2) * ρ)) _).trans_lt measure_ball_lt_top
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact (plusStrip_halfBall hp x hx).1

theorem volume_real_minusStrip (b₀ u p : ℝ) {ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ) :
    volume.real (minusStrip b₀ u p ρ) = 2 * ρ ^ 2 := by
  unfold minusStrip
  rw [volume_real_slab measurableSet_Ioo ((measurable_tangentLine b₀ u p).sub_const ρ)
    (measurable_tangentLine b₀ u p) (volume_minusStrip_lt_top b₀ u p ρ hp)
    (fun t _ => by linarith)]
  simp only [sub_sub_cancel, setIntegral_const, smul_eq_mul]
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

theorem volume_real_plusStrip (b₀ u p : ℝ) {ρ : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ) :
    volume.real (plusStrip b₀ u p ρ) = 2 * ρ ^ 2 := by
  unfold plusStrip
  rw [volume_real_slab measurableSet_Ioo (measurable_tangentLine b₀ u p)
    ((measurable_tangentLine b₀ u p).add_const ρ) (volume_plusStrip_lt_top b₀ u p ρ hp)
    (fun t _ => by linarith)]
  simp only [add_sub_cancel_left, setIntegral_const, smul_eq_mul]
  rw [Real.volume_real_Ioo_of_le (by linarith)]
  ring

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology

/-- Bounded measurable functions on the line are interval integrable. -/
theorem intervalIntegrable_of_bounded {G : ℝ → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ x, |G x| ≤ C) (a b : ℝ) : IntervalIntegrable G volume a b := by
  apply (intervalIntegrable_const (c := C)).mono_fun hG.aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  simp only [Real.norm_eq_abs]
  exact (hC x).trans (le_abs_self C)

theorem setIntegral_Ioo_eq_intervalIntegral {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ y in Ioo a b, G y) = ∫ y in a..b, G y := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

/-- The obstacle with contact makes the mean surplus on the minus tangent strip at most of
the size of the tangent error of the contact curve. -/
theorem minusStrip_surplus_le
    {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hg4 : ∀ q, g q ≤ 4)
    {L : ℝ} {b H : ℝ → ℝ}
    (hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} → deriv (fun s => Φ (s, t)) x = g (x, t))
    (hbL : ∀ t ∈ Ioo (0:ℝ) 1, b t + L * t ≤ L)
    (hobst : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t))
    (hcontact : ∀ t ∈ Ioo (0:ℝ) 1, Φ (b t, t) = 2 * b t + H t)
    {u p ρ ε : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ)
    (hsub : Ioo (u - ρ) (u + ρ) ⊆ Ioo 0 1)
    (hbρ : ∀ t ∈ Ioo (u - ρ) (u + ρ), ρ ≤ b t)
    (hlin : ∀ t ∈ Ioo (u - ρ) (u + ρ), |b t - tangentLine (b u) u p t| ≤ ε * ρ) :
    (∫ x in minusStrip (b u) u p ρ, (g x - 2)) ≤ 8 * ε * ρ ^ 2 := by
  have hG : ∀ q, |g q - 2| ≤ 2 := fun q => abs_le.mpr ⟨by linarith [hg0 q], by linarith [hg4 q]⟩
  have hint : IntegrableOn (fun x => g x - 2) (minusStrip (b u) u p ρ) :=
    integrableOn_of_bounded (hg.sub measurable_const) hG (volume_minusStrip_lt_top _ _ _ _ hp)
  have hlo : Measurable (fun t => tangentLine (b u) u p t - ρ) :=
    (measurable_tangentLine _ _ _).sub_const ρ
  unfold minusStrip at hint ⊢
  rw [integral_slab measurableSet_Ioo hlo (measurable_tangentLine _ _ _) hint]
  have hslint := integrableOn_slab_slices measurableSet_Ioo hlo (measurable_tangentLine _ _ _) hint
  have hcst : IntegrableOn (fun _ : ℝ => 4 * ε * ρ) (Ioo (u - ρ) (u + ρ)) :=
    integrableOn_const (by simp)
  have hmono : ∀ᵐ t ∂(volume.restrict (Ioo (u - ρ) (u + ρ))),
      (∫ y in Ioo (tangentLine (b u) u p t - ρ) (tangentLine (b u) u p t), (g (y, t) - 2))
        ≤ 4 * ε * ρ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hslices] with t ht hts
    have htI := hsub ht
    have hGt : Measurable (fun y => g (y, t) - 2) :=
      (hg.comp (measurable_id.prodMk measurable_const)).sub measurable_const
    have hGi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (y, t) - 2) volume a b :=
      intervalIntegrable_of_bounded hGt (fun y => hG (y, t))
    have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (y, t)) volume a b :=
      intervalIntegrable_of_bounded (hg.comp (measurable_id.prodMk measurable_const))
        (C := 4) (fun y => abs_le.mpr ⟨by linarith [hg0 (y, t)], hg4 (y, t)⟩)
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith)]
    have hsign := minus_slice_sign hΦ hts (hgi _ _) htI (y := b t - ρ)
      (by linarith [hbρ t ht]) (by linarith) (hbL t htI)
      (fun h1 h2 => hobst t htI _ h1 h2) (hcontact t htI)
    have hmove := abs_intervalIntegral_sub_le hGi (fun y => hG (y, t))
      (tangentLine (b u) u p t - ρ) (tangentLine (b u) u p t) (b t - ρ) (b t)
    have h1 : |tangentLine (b u) u p t - ρ - (b t - ρ)| ≤ ε * ρ := by
      rw [show tangentLine (b u) u p t - ρ - (b t - ρ) = -(b t - tangentLine (b u) u p t) by ring,
        abs_neg]
      exact hlin t ht
    have h2 : |tangentLine (b u) u p t - b t| ≤ ε * ρ := by
      rw [abs_sub_comm]; exact hlin t ht
    have := (le_abs_self _).trans hmove
    nlinarith
  calc (∫ t in Ioo (u - ρ) (u + ρ),
        ∫ y in Ioo (tangentLine (b u) u p t - ρ) (tangentLine (b u) u p t), (g (y, t) - 2))
      ≤ ∫ _t in Ioo (u - ρ) (u + ρ), 4 * ε * ρ := integral_mono_ae hslint hcst hmono
    _ = 8 * ε * ρ ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
      ring

/-- The obstacle with contact makes the mean surplus on the plus tangent strip at least minus
the size of the tangent error of the contact curve. -/
theorem plusStrip_surplus_ge
    {Φ : ℝ × ℝ → ℝ} {K : NNReal} (hΦ : LipschitzWith K Φ)
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hg0 : ∀ q, 0 ≤ g q) (hg4 : ∀ q, g q ≤ 4)
    {L : ℝ} {b H : ℝ → ℝ}
    (hslices : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure ℝ),
      (x, t) ∈ {q : ℝ × ℝ | q.2 ∈ Ioo (0:ℝ) 1} → deriv (fun s => Φ (s, t)) x = g (x, t))
    (hb0 : ∀ t ∈ Ioo (0:ℝ) 1, 0 ≤ b t)
    (hobst : ∀ t ∈ Ioo (0:ℝ) 1, ∀ y, 0 ≤ y → y + L * t ≤ L → 2 * y + H t ≤ Φ (y, t))
    (hcontact : ∀ t ∈ Ioo (0:ℝ) 1, Φ (b t, t) = 2 * b t + H t)
    {u p ρ ε : ℝ} (hp : 0 ≤ p) (hρ : 0 < ρ)
    (hsub : Ioo (u - ρ) (u + ρ) ⊆ Ioo 0 1)
    (hbρ : ∀ t ∈ Ioo (u - ρ) (u + ρ), b t + ρ + L * t ≤ L)
    (hlin : ∀ t ∈ Ioo (u - ρ) (u + ρ), |b t - tangentLine (b u) u p t| ≤ ε * ρ) :
    -(8 * ε * ρ ^ 2) ≤ ∫ x in plusStrip (b u) u p ρ, (g x - 2) := by
  have hG : ∀ q, |g q - 2| ≤ 2 := fun q => abs_le.mpr ⟨by linarith [hg0 q], by linarith [hg4 q]⟩
  have hint : IntegrableOn (fun x => g x - 2) (plusStrip (b u) u p ρ) :=
    integrableOn_of_bounded (hg.sub measurable_const) hG (volume_plusStrip_lt_top _ _ _ _ hp)
  have hhi : Measurable (fun t => tangentLine (b u) u p t + ρ) :=
    (measurable_tangentLine _ _ _).add_const ρ
  unfold plusStrip at hint ⊢
  rw [integral_slab measurableSet_Ioo (measurable_tangentLine _ _ _) hhi hint]
  have hslint := integrableOn_slab_slices measurableSet_Ioo (measurable_tangentLine _ _ _) hhi hint
  have hcst : IntegrableOn (fun _ : ℝ => -(4 * ε * ρ)) (Ioo (u - ρ) (u + ρ)) :=
    integrableOn_const (by simp)
  have hmono : ∀ᵐ t ∂(volume.restrict (Ioo (u - ρ) (u + ρ))), -(4 * ε * ρ) ≤
      (∫ y in Ioo (tangentLine (b u) u p t) (tangentLine (b u) u p t + ρ), (g (y, t) - 2)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hslices] with t ht hts
    have htI := hsub ht
    have hGt : Measurable (fun y => g (y, t) - 2) :=
      (hg.comp (measurable_id.prodMk measurable_const)).sub measurable_const
    have hGi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (y, t) - 2) volume a b :=
      intervalIntegrable_of_bounded hGt (fun y => hG (y, t))
    have hgi : ∀ a b : ℝ, IntervalIntegrable (fun y => g (y, t)) volume a b :=
      intervalIntegrable_of_bounded (hg.comp (measurable_id.prodMk measurable_const))
        (C := 4) (fun y => abs_le.mpr ⟨by linarith [hg0 (y, t)], hg4 (y, t)⟩)
    rw [setIntegral_Ioo_eq_intervalIntegral (by linarith)]
    have hsign := plus_slice_sign hΦ hts (hgi _ _) htI (z := b t + ρ)
      (hb0 t htI) (by linarith) (by linarith [hbρ t ht])
      (fun h1 h2 => hobst t htI _ h1 h2) (hcontact t htI)
    have hmove := abs_intervalIntegral_sub_le hGi (fun y => hG (y, t))
      (tangentLine (b u) u p t) (tangentLine (b u) u p t + ρ) (b t) (b t + ρ)
    have h1 : |tangentLine (b u) u p t + ρ - (b t + ρ)| ≤ ε * ρ := by
      rw [show tangentLine (b u) u p t + ρ - (b t + ρ) = -(b t - tangentLine (b u) u p t) by ring,
        abs_neg]
      exact hlin t ht
    have h2 : |tangentLine (b u) u p t - b t| ≤ ε * ρ := by
      rw [abs_sub_comm]; exact hlin t ht
    have := (neg_abs_le _).trans hmove
    have := neg_abs_le ((∫ y in tangentLine (b u) u p t..tangentLine (b u) u p t + ρ, (g (y, t) - 2)) -
      ∫ y in b t..b t + ρ, (g (y, t) - 2))
    have hm' := abs_le.mp hmove
    nlinarith
  calc -(8 * ε * ρ ^ 2) = ∫ _t in Ioo (u - ρ) (u + ρ), -(4 * ε * ρ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (by linarith)]
        ring
    _ ≤ _ := integral_mono_ae hcst hslint hmono

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
