import Mathlib
import Submission.Obl.br3_obstacle_inward_rate_tuple_selection.Interface

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open MeasureTheory Set Filter
open scoped Topology Pointwise

/-- The side predicate of the frozen traces. -/
def side (p : ℝ) (k : Fin 2) (v : ℝ × ℝ) : Prop :=
  if k = 0 then v.1 + p * v.2 < 0 else 0 < v.1 + p * v.2

/-- The frozen unit half ball. -/
def unitHalf (p : ℝ) (k : Fin 2) : Set (ℝ × ℝ) := {q | ‖q‖ < 1 ∧ side p k q}

/-- The tangent half ball of radius `h` at `x₀` on side `k`. -/
def halfBall (x₀ : ℝ × ℝ) (p h : ℝ) (k : Fin 2) : Set (ℝ × ℝ) :=
  {x | ‖x - x₀‖ < h ∧ side p k (x - x₀)}

theorem side_smul {p c : ℝ} {k : Fin 2} (hc : 0 < c) (v : ℝ × ℝ) :
    side p k (c • v) ↔ side p k v := by
  have h : (c • v).1 + p * (c • v).2 = c * (v.1 + p * v.2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  unfold side
  split_ifs
  · rw [h]; exact ⟨fun h' => (pos_iff_pos_of_mul_pos (by linarith : 0 < c * -(v.1 + p * v.2))).mp hc |> fun h'' => by linarith,
      fun h' => by nlinarith⟩
  · rw [h]; exact ⟨fun h' => (pos_iff_pos_of_mul_pos h').mp hc, fun h' => mul_pos hc h'⟩

theorem isOpen_side (p : ℝ) (k : Fin 2) : IsOpen {v : ℝ × ℝ | side p k v} := by
  unfold side
  split_ifs
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop)

theorem measurableSet_halfBall (x₀ : ℝ × ℝ) (p h : ℝ) (k : Fin 2) :
    MeasurableSet (halfBall x₀ p h k) := by
  have h1 : IsOpen {x : ℝ × ℝ | ‖x - x₀‖ < h} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {x : ℝ × ℝ | side p k (x - x₀)} :=
    (isOpen_side p k).preimage (by fun_prop)
  exact (h1.inter h2).measurableSet

theorem halfBall_subset_ball (x₀ : ℝ × ℝ) (p h : ℝ) (k : Fin 2) :
    halfBall x₀ p h k ⊆ Metric.ball x₀ h := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm]
  exact hx.1

theorem volume_halfBall_lt_top (x₀ : ℝ × ℝ) (p h : ℝ) (k : Fin 2) :
    volume (halfBall x₀ p h k) < ⊤ :=
  (measure_mono (halfBall_subset_ball x₀ p h k)).trans_lt measure_ball_lt_top

theorem mem_smul_unitHalf_iff {p h : ℝ} {k : Fin 2} (hh : 0 < h) (x₀ v : ℝ × ℝ) :
    v ∈ h • unitHalf p k ↔ x₀ + v ∈ halfBall x₀ p h k := by
  rw [mem_smul_set_iff_inv_smul_mem₀ hh.ne']
  simp only [unitHalf, halfBall, mem_ofPred_eq, add_sub_cancel_left]
  rw [side_smul (inv_pos.mpr hh), norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := (inv_mul_lt_iff₀ hh).mp h1
    linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(inv_mul_lt_iff₀ hh).mpr (by linarith), h2⟩

/-- Rescaling the frozen half ball integral. -/
theorem integral_unitHalf_comp {p h : ℝ} {k : Fin 2} (hh : 0 < h) (x₀ : ℝ × ℝ)
    (G : ℝ × ℝ → ℝ) :
    (∫ q in unitHalf p k, G (x₀ + h • q)) = (h ^ 2)⁻¹ * ∫ x in halfBall x₀ p h k, G x := by
  have hs := Measure.setIntegral_comp_smul_of_pos (volume : Measure (ℝ × ℝ))
    (fun v => G (x₀ + v)) (unitHalf p k) hh
  rw [hs]
  have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hfin, smul_eq_mul]
  congr 1
  have hT : MeasurableSet (halfBall x₀ p h k) := measurableSet_halfBall x₀ p h k
  have hS : MeasurableSet (h • unitHalf p k) := by
    have : h • unitHalf p k = (fun v => x₀ + v) ⁻¹' halfBall x₀ p h k := by
      ext v
      exact mem_smul_unitHalf_iff hh x₀ v
    rw [this]
    exact hT.preimage (by fun_prop)
  rw [← integral_indicator hS, ← integral_indicator hT]
  rw [← integral_add_left_eq_self (μ := (volume : Measure (ℝ × ℝ)))
    ((halfBall x₀ p h k).indicator G) x₀]
  congr 1
  funext v
  by_cases hv : v ∈ h • unitHalf p k
  · rw [indicator_of_mem hv, indicator_of_mem ((mem_smul_unitHalf_iff hh x₀ v).mp hv)]
  · rw [indicator_of_notMem hv,
      indicator_of_notMem (fun h' => hv ((mem_smul_unitHalf_iff hh x₀ v).mpr h'))]

/-- A frozen half-ball trace gives `o(h^2)` integral error on the half balls of radius `h`. -/
theorem tendsto_halfBall_of_halfTrace {g : ℝ × ℝ → ℝ} {i u p t : ℝ} {k : Fin 2}
    (htr : HalfTrace g i u p t k) :
    Tendsto (fun h => (h ^ 2)⁻¹ * ∫ x in halfBall (i, u) p h k, |g x - t|)
      (𝓝[>] 0) (𝓝 0) := by
  apply htr.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact integral_unitHalf_comp (G := fun x => |g x - t|) hh (i, u)

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection

namespace Submission.Obl.br3_obstacle_inward_rate_tuple_selection

open MeasureTheory Set Filter
open scoped Topology Pointwise

/-- Bounded measurable plane fields are integrable on sets of finite area. -/
theorem integrableOn_of_bounded {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {s : Set (ℝ × ℝ)} (hs : volume s < ⊤) : IntegrableOn f s :=
  IntegrableOn.of_bound hs hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using hC x)

theorem unitHalf_eq (p : ℝ) (k : Fin 2) : unitHalf p k = halfBall 0 p 1 k := by
  ext q
  simp only [unitHalf, halfBall, mem_ofPred_eq, sub_zero]

theorem volume_unitHalf_pos (p : ℝ) (k : Fin 2) : 0 < volume (unitHalf p k) := by
  have hopen : IsOpen (unitHalf p k) := by
    have h1 : IsOpen {q : ℝ × ℝ | ‖q‖ < 1} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter (isOpen_side p k)
  apply IsOpen.measure_pos volume hopen
  by_cases hk : k = 0
  · refine ⟨(-1/2, 0), ?_, ?_⟩
    · simp only [Prod.norm_mk, Real.norm_eq_abs, norm_zero]; norm_num
    · simp only [side, hk, ite_true]; norm_num
  · refine ⟨(1/2, 0), ?_, ?_⟩
    · simp only [Prod.norm_mk, Real.norm_eq_abs, norm_zero]; norm_num
    · simp only [side, hk, ite_false]; norm_num

/-- A nonnegative field has nonnegative traces. -/
theorem halfTrace_nonneg {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, 0 ≤ g x ∧ g x ≤ M) {i u p t : ℝ} {k : Fin 2}
    (htr : HalfTrace g i u p t k) : 0 ≤ t := by
  by_contra! ht
  have hfin : volume (unitHalf p k) < ⊤ := by
    rw [unitHalf_eq]; exact volume_halfBall_lt_top 0 p 1 k
  have hpos : 0 < volume.real (unitHalf p k) :=
    ENNReal.toReal_pos (volume_unitHalf_pos p k).ne' hfin.ne
  have hmeas : MeasurableSet (unitHalf p k) := by
    rw [unitHalf_eq]; exact measurableSet_halfBall 0 p 1 k
  have hlow : ∀ h : ℝ, -t * volume.real (unitHalf p k) ≤
      ∫ q in unitHalf p k, |g ((i, u) + h • q) - t| := by
    intro h
    have hi : IntegrableOn (fun q : ℝ × ℝ => |g ((i, u) + h • q) - t|) (unitHalf p k) := by
      apply integrableOn_of_bounded _ _ hfin (C := M - t)
      · exact ((hg.comp (by fun_prop)).sub measurable_const).abs
      · intro q
        have := hM ((i, u) + h • q)
        rw [abs_abs, abs_of_nonneg (show 0 ≤ g ((i, u) + h • q) - t by linarith)]
        linarith
    have hc : IntegrableOn (fun _ : ℝ × ℝ => -t) (unitHalf p k) := integrableOn_const hfin.ne
    have := setIntegral_mono_on hc hi hmeas (fun q _ => by
      have := (hM ((i, u) + h • q)).1
      rw [abs_of_nonneg (show 0 ≤ g ((i, u) + h • q) - t by linarith)]
      linarith)
    rw [setIntegral_const, smul_eq_mul] at this
    linarith
  have hlim : -t * volume.real (unitHalf p k) ≤ 0 :=
    ge_of_tendsto htr (Eventually.of_forall hlow)
  nlinarith

/-- The trace error on any region inside a comparable half ball is `o(ρ^2)`. -/
theorem tendsto_region_error {g : ℝ × ℝ → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {i u p t : ℝ} {k : Fin 2} (htr : HalfTrace g i u p t k)
    {c : ℝ} (hc : 0 < c) {R : ℝ → Set (ℝ × ℝ)}
    (hR : ∀ᶠ ρ in 𝓝[>] 0, R ρ ⊆ halfBall (i, u) p (c * ρ) k) :
    Tendsto (fun ρ => (ρ ^ 2)⁻¹ * ∫ x in R ρ, |g x - t|) (𝓝[>] 0) (𝓝 0) := by
  have hcρ : Tendsto (fun ρ : ℝ => c * ρ) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun ρ : ℝ => c * ρ) (𝓝 0) (𝓝 (c * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact mul_pos hc hρ
  have hbig := ((tendsto_halfBall_of_halfTrace htr).comp hcρ).const_mul (c ^ 2)
  rw [mul_zero] at hbig
  apply squeeze_zero' _ _ hbig
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact mul_nonneg (inv_nonneg.mpr (sq_nonneg ρ)) (integral_nonneg fun _ => abs_nonneg _)
  · filter_upwards [self_mem_nhdsWithin, hR] with ρ hρ hRρ
    have hρ' : (0:ℝ) < ρ := hρ
    simp only [Function.comp_apply]
    have hint : IntegrableOn (fun x => |g x - t|) (halfBall (i, u) p (c * ρ) k) :=
      integrableOn_of_bounded ((hg.sub measurable_const).abs) (C := M + |t|)
        (fun x => by
          rw [abs_abs]
          exact (abs_sub _ _).trans (by linarith [hM x]))
        (volume_halfBall_lt_top _ _ _ _)
    have hmono : (∫ x in R ρ, |g x - t|) ≤ ∫ x in halfBall (i, u) p (c * ρ) k, |g x - t| :=
      setIntegral_mono_set hint (Eventually.of_forall fun _ => abs_nonneg _)
        (Eventually.of_forall hRρ)
    have hfac : (ρ ^ 2)⁻¹ = c ^ 2 * ((c * ρ) ^ 2)⁻¹ := by
      field_simp
    rw [hfac, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
    exact mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr (sq_nonneg _))

end Submission.Obl.br3_obstacle_inward_rate_tuple_selection
