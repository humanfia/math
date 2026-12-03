import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Slab
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.TraceError
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Regions

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open Filter MeasureTheory Set
open scoped Topology ENNReal

/-- Earlier times between one and two scales back, with the wedge based at
the current contact coordinate. -/
def wedgeRegion (i u l ρ : ℝ) : Set (ℝ × ℝ) :=
  slab (Ioo (u - 2 * ρ) (u - ρ)) (fun _ => i) (fun t => i + l * (u - t))

theorem measurableSet_wedgeRegion (i u l ρ : ℝ) : MeasurableSet (wedgeRegion i u l ρ) :=
  measurableSet_slab measurableSet_Ioo measurable_const (by fun_prop)

theorem wedgeRegion_norm {i u l ρ : ℝ} (hl : l ≤ 1) (hρ : 0 < ρ)
    {q : ℝ × ℝ} (hq : q ∈ wedgeRegion i u l ρ) : ‖q - (i, u)‖ < 2 * ρ := by
  change max |q.1 - i| |q.2 - u| < 2 * ρ
  apply max_lt
  · rw [abs_of_pos (sub_pos.mpr hq.2.1)]
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ u - q.2 by linarith [hq.1.2])
    nlinarith [hq.2.2, hq.1.1]
  · rw [abs_of_neg (show q.2 - u < 0 by linarith [hq.1.2])]
    linarith [hq.1.1]

theorem wedgeRegion_finite {i u l ρ : ℝ} (hl : l ≤ 1) (hρ : 0 < ρ) :
    volume (wedgeRegion i u l ρ) < ∞ := by
  apply (measure_mono (t := Metric.ball (i, u) (2 * ρ)) ?_).trans_lt measure_ball_lt_top
  intro q hq
  rw [Metric.mem_ball, dist_eq_norm]
  exact wedgeRegion_norm hl hρ hq

theorem wedgeRegion_area_lower {i u l ρ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hρ : 0 < ρ) :
    l * ρ ^ 2 ≤ volume.real (wedgeRegion i u l ρ) := by
  have hfin := wedgeRegion_finite (i := i) (u := u) hl1 hρ
  have harea := volume_real_slab (I := Ioo (u - 2 * ρ) (u - ρ))
    (lo := fun _ => i) (hi := fun t => i + l * (u - t))
    measurableSet_Ioo measurable_const (by fun_prop) hfin
    (fun t ht => by nlinarith [ht.2])
  change volume.real (wedgeRegion i u l ρ) = _ at harea
  rw [harea]
  simp only [add_sub_cancel_left]
  have hci : IntegrableOn (fun _ : ℝ => l * ρ) (Ioo (u - 2 * ρ) (u - ρ)) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hwi : IntegrableOn (fun t : ℝ => l * (u - t)) (Ioo (u - 2 * ρ) (u - ρ)) :=
    ((by fun_prop : Continuous (fun t : ℝ => l * (u - t))).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  calc
    l * ρ ^ 2 = ∫ _t in Ioo (u - 2 * ρ) (u - ρ), l * ρ := by
      rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
      ring
    _ ≤ _ := integral_mono_ae hci hwi (ae_restrict_of_forall_mem measurableSet_Ioo
      (fun t ht => by nlinarith [ht.2]))

theorem wedgeRegion_in_lawDomain {i u l ρ L : ℝ}
    (hi : 0 ≤ i) (hiL : i + L * u ≤ L) (hu1 : u < 1)
    (hlL : l < L) (hρ : 0 < ρ) (hρu : 2 * ρ < u) :
    wedgeRegion i u l ρ ⊆ lawDomain L := by
  intro q hq
  refine ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by linarith [hq.2.1], ?_⟩
  have hgap := mul_pos (sub_pos.mpr hlL) (show 0 < u - q.2 by linarith [hq.1.2])
  nlinarith [hq.2.2]

theorem wedgeRegion_minus {i u l ρ p : ℝ} (hρ : 0 < ρ) (hlp : l < p)
    {q : ℝ × ℝ} (hq : q ∈ wedgeRegion i u l ρ) :
    (q - (i, u)).1 + p * (q - (i, u)).2 < 0 := by
  have hgap := mul_neg_of_neg_of_pos (sub_neg.mpr hlp)
    (show 0 < u - q.2 by linarith [hq.1.2])
  change q.1 - i + p * (q.2 - u) < 0
  nlinarith [hq.2.2]

theorem wedgeRegion_plus_zero {i u l ρ : ℝ} {q : ℝ × ℝ}
    (hq : q ∈ wedgeRegion i u l ρ) :
    0 < (q - (i, u)).1 + (0 : ℝ) * (q - (i, u)).2 := by
  change 0 < (q.1 - i) + 0 * (q.2 - u)
  simpa only [zero_mul, add_zero] using sub_pos.mpr hq.2.1

/-- The exact wedge hypothesis bounds its full moment by gamma times its
actual area. Reflection is used only to transfer the almost-everywhere clock
inequality to the physical time variable. -/
theorem wedgeRegion_moment {X : (ℝ × ℝ) → ℝ} (hX : Measurable X)
    {M i u l ρ γ e : ℝ} (hXbound : ∀ q, |X q| ≤ M)
    (hl : 0 < l) (hl1 : l ≤ 1) (hρ : 0 < ρ) (hρe : 2 * ρ < e)
    (hpositive : ∀ᵐ h ∂volume.restrict (Ioo (0 : ℝ) e),
      γ * l * h ≤ ∫ y in Icc i (i + l * h), X (y, u - h)) :
    γ * volume.real (wedgeRegion i u l ρ) ≤ ∫ q in wedgeRegion i u l ρ, X q := by
  have hfin := wedgeRegion_finite (i := i) (u := u) hl1 hρ
  have hXi : IntegrableOn X (wedgeRegion i u l ρ) :=
    IntegrableOn.of_bound hfin hX.aestronglyMeasurable M
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hXbound q)
  have hci : IntegrableOn (fun _ : ℝ × ℝ => γ) (wedgeRegion i u l ρ) :=
    integrableOn_const hfin.ne
  have hglobal : ∀ᵐ h ∂(volume : Measure ℝ), h ∈ Ioo (0 : ℝ) e →
      γ * l * h ≤ ∫ y in Icc i (i + l * h), X (y, u - h) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hpositive
  have hreflect := ((volume : Measure ℝ).measurePreserving_sub_left u).quasiMeasurePreserving.ae hglobal
  have hrows : (fun t => ∫ y in Ioo i (i + l * (u - t)), γ) ≤ᵐ[
      volume.restrict (Ioo (u - 2 * ρ) (u - ρ))]
      (fun t => ∫ y in Ioo i (i + l * (u - t)), X (y, t)) := by
    filter_upwards [ae_restrict_of_ae hreflect, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have htime : u - t ∈ Ioo (0 : ℝ) e := ⟨by linarith [htm.2], by linarith [htm.1]⟩
    have hv : i ≤ i + l * (u - t) := by nlinarith [htm.2]
    have hrow := ht htime
    simp only [sub_sub_cancel, integral_Icc_eq_integral_Ioo] at hrow
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hv, smul_eq_mul]
    nlinarith [hrow]
  have hmono := integral_mono_ae
    (integrableOn_slab_slices measurableSet_Ioo measurable_const (by fun_prop) hci)
    (integrableOn_slab_slices measurableSet_Ioo measurable_const (by fun_prop) hXi) hrows
  rw [← integral_slab measurableSet_Ioo measurable_const (by fun_prop) hci,
    ← integral_slab measurableSet_Ioo measurable_const (by fun_prop) hXi] at hmono
  simpa only [wedgeRegion, setIntegral_const, smul_eq_mul, mul_comm] using hmono

theorem eventually_wedgeRegion_good
    {X : (ℝ × ℝ) → ℝ} (hX : Measurable X) {M : ℝ} (hXbound : ∀ q, |X q| ≤ M)
    {γ m L i u l : ℝ} (hL : L = 1 + m) (hm : 0 < m)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hi : 0 ≤ i) (hiL : i + L * u ≤ L)
    (hl : 0 < l) (hlmin : l < min 1 m)
    (hwedge : ∃ e : ℝ, 0 < e ∧ e < u ∧
      ∀ᵐ h ∂volume.restrict (Ioo (0 : ℝ) e),
        γ * l * h ≤ ∫ y in Icc i (i + l * h), X (y, u - h)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      MeasurableSet (wedgeRegion i u l ρ) ∧ volume (wedgeRegion i u l ρ) < ∞ ∧
        wedgeRegion i u l ρ ⊆ lawDomain L ∧
        l * ρ ^ 2 ≤ volume.real (wedgeRegion i u l ρ) ∧
        γ * volume.real (wedgeRegion i u l ρ) ≤ ∫ q in wedgeRegion i u l ρ, X q := by
  obtain ⟨e, he, heu, hpositive⟩ := hwedge
  have hsmall' : ∀ᶠ ρ : ℝ in 𝓝 (0 : ℝ), ρ < e / 2 := Iio_mem_nhds (half_pos he)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] (0 : ℝ), ρ < e / 2 :=
    hsmall'.filter_mono nhdsWithin_le_nhds
  have hl1 : l ≤ 1 := (lt_min_iff.mp hlmin).1.le
  have hlL : l < L := by linarith [(lt_min_iff.mp hlmin).1]
  filter_upwards [self_mem_nhdsWithin, hsmall] with ρ hρ hsmallρ
  have hρ : 0 < ρ := hρ
  exact ⟨measurableSet_wedgeRegion i u l ρ, wedgeRegion_finite hl1 hρ,
    wedgeRegion_in_lawDomain hi hiL hu.2 hlL hρ (by linarith),
    wedgeRegion_area_lower hl hl1 hρ,
    wedgeRegion_moment hX hXbound hl hl1 hρ (by linarith) hpositive⟩

/-- The earlier-time wedge gives the sharp positive minus trace at positive
speed, and the positive-X plus sample regions at zero speed. -/
theorem wedge_conclusions
    {γ m L p i u : ℝ} {c : Fin 4 → ℝ} {a : Fin 4 → (ℝ × ℝ) → ℝ}
    {A : Fin 2 → Fin 4 → ℝ} {S : ℝ → ℝ} {K : NNReal}
    (hL : L = 1 + m) (hm : 0 < m) (hc0 : c 0 = 0)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hi : 0 ≤ i) (hiL : i + L * u ≤ L)
    (ha : ∀ j, Measurable (a j)) (hbound : ∀ j q, |a j q| ≤ 1)
    (hS : LipschitzWith K S) (htime : HasTimeMeanTrace (deriv S) u)
    (htrace : ∀ k j, c j ≠ p → HalfTrace (a j) i u p (A k j) k)
    (hwedge : ∀ l : ℝ, 0 < l → l < min 1 m → ∃ e : ℝ, 0 < e ∧ e < u ∧
      ∀ᵐ h ∂volume.restrict (Ioo (0 : ℝ) e),
        γ * l * h ≤ ∫ y in Icc i (i + l * h), a 0 (y, u - h)) :
    (0 < p → γ ≤ A 0 0) ∧
      (p = 0 → ApproxRegions (lawDomain L) (fun q => γ - a 0 q)
        (traceError c p a (A 1) S u)) := by
  constructor
  · intro hp
    obtain ⟨l, hl, hl'⟩ := exists_between (lt_min (lt_min zero_lt_one hm) hp)
    have hlmin : l < min 1 m := (lt_min_iff.mp hl').1
    have hlp : l < p := (lt_min_iff.mp hl').2
    have hl1 : l ≤ 1 := (lt_min_iff.mp hlmin).1.le
    have hgood := eventually_wedgeRegion_good (ha 0) (hbound 0) hL hm hu hi hiL hl hlmin
      (hwedge l hl hlmin)
    have hside : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q ∈ wedgeRegion i u l ρ,
        ‖q - (i, u)‖ < 2 * ρ ∧
        (if (0 : Fin 2) = 0 then (q - (i, u)).1 + p * (q - (i, u)).2 < 0
         else 0 < (q - (i, u)).1 + p * (q - (i, u)).2) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ q hq
      exact ⟨wedgeRegion_norm hl1 hρ hq, wedgeRegion_minus hρ hlp hq⟩
    have hcne : c 0 ≠ p := by rw [hc0]; exact hp.ne
    have herror := TraceTransfer.halfTrace_on_shrinking_sets (htrace 0 0 hcne)
      (ha 0) (hbound 0) (by norm_num : (0 : ℝ) < 2) hside
    apply le_trace_of_normalized_moments (fun ρ => wedgeRegion i u l ρ) hl ?_ herror
    filter_upwards [hgood] with ρ hρ
    exact ⟨hρ.2.1, IntegrableOn.of_bound hρ.2.1 (ha 0).aestronglyMeasurable 1
      (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hbound 0 q),
      hρ.2.2.2.1, hρ.2.2.2.2⟩
  · intro hp
    subst p
    obtain ⟨l, hl, hlmin⟩ := exists_between (lt_min zero_lt_one hm)
    have hl1 : l ≤ 1 := (lt_min_iff.mp hlmin).1.le
    have hgood := eventually_wedgeRegion_good (ha 0) (hbound 0) hL hm hu hi hiL hl hlmin
      (hwedge l hl hlmin)
    have hside : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ q ∈ wedgeRegion i u l ρ,
        ‖q - (i, u)‖ < 2 * ρ ∧
        (if (1 : Fin 2) = 0 then (q - (i, u)).1 + (0 : ℝ) * (q - (i, u)).2 < 0
         else 0 < (q - (i, u)).1 + (0 : ℝ) * (q - (i, u)).2) := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ q hq
      exact ⟨wedgeRegion_norm hl1 hρ hq, wedgeRegion_plus_zero hq⟩
    have hfinite := hgood.mono fun ρ hρ => hρ.2.1
    have herror := traceError_normalized_tendsto c 0 ha hbound (A 1) hS
      (fun j hj => htrace 1 j hj) htime (by norm_num : (0 : ℝ) < 2) hfinite hside
    apply ApproxRegions.of_normalized_limits (fun ρ => wedgeRegion i u l ρ) hl ?_ ?_ ?_ herror
    · filter_upwards [hgood] with ρ hρ
      have hXi : IntegrableOn (a 0) (wedgeRegion i u l ρ) :=
        IntegrableOn.of_bound hρ.2.1 (ha 0).aestronglyMeasurable 1
          (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hbound 0 q)
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1,
        (integrableOn_const hρ.2.1.ne).sub hXi,
        integrableOn_traceError c 0 ha hbound (A 1) hS u hρ.2.1⟩
    · exact hgood.mono fun ρ hρ => hρ.2.2.2.1
    · intro ε hε
      filter_upwards [hgood] with ρ hρ
      have hXi : IntegrableOn (a 0) (wedgeRegion i u l ρ) :=
        IntegrableOn.of_bound hρ.2.1 (ha 0).aestronglyMeasurable 1
          (Eventually.of_forall fun q => by simpa only [Real.norm_eq_abs] using hbound 0 q)
      have hscore : (∫ q in wedgeRegion i u l ρ, γ - a 0 q) ≤ 0 := by
        have hci : IntegrableOn (fun _ : ℝ × ℝ => γ) (wedgeRegion i u l ρ) :=
          integrableOn_const hρ.2.1.ne
        rw [integral_sub hci hXi, setIntegral_const, smul_eq_mul]
        nlinarith [hρ.2.2.2.2]
      exact (div_nonpos_of_nonpos_of_nonneg hscore (sq_nonneg ρ)).trans hε.le

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
