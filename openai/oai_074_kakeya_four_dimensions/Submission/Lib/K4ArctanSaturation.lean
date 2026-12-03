import Mathlib

/-!
# Smooth arctangent oscillation on bisected finite measures

Adapted from: here:o022
Original proof by session x0062 for prescribed polynomial visibility. No external
formal code is used. Scaling a measurable function whose positive and negative
sets have equal measure produces a small arctangent mean and a large absolute
integral; finitely many measures share one positive coefficient scale.
-/

namespace Submission.Lib.K4ArctanSaturation

open MeasureTheory Filter
open scoped Topology

/-- The limiting sign profile for the scaled arctangent. -/
noncomputable def arctanSign {X : Type*} (f : X → ℝ) (x : X) : ℝ :=
  {x | 0 < f x}.indicator (fun _ => Real.pi / 2) x -
    {x | f x < 0}.indicator (fun _ => Real.pi / 2) x

theorem norm_arctan_le_half_pi (x : ℝ) : ‖Real.arctan x‖ ≤ Real.pi / 2 := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

theorem tendsto_arctan_nat_mul {X : Type*} (f : X → ℝ) (x : X) :
    Tendsto (fun N : ℕ => Real.arctan ((N : ℝ) * f x)) atTop
      (𝓝 (arctanSign f x)) := by
  rcases lt_trichotomy 0 (f x) with ha | ha | ha
  · simpa [arctanSign, ha, not_lt.mpr ha.le, Function.comp_def] using
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  · simp [arctanSign, ha.symm]
  · simpa [arctanSign, ha, not_lt.mpr ha.le, Function.comp_def] using
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg ha)

/-- A single large coefficient scaling provides the smooth oscillation test on any bisected
finite measure with a null zero level. -/
theorem eventually_arctan_oscillation {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hzero : μ {x | f x = 0} = 0)
    (hbalance : μ {x | 0 < f x} = μ {x | f x < 0})
    (hpos : 0 < (μ Set.univ).toReal) :
    ∀ᶠ N : ℕ in atTop,
      |∫ x, Real.arctan ((N : ℝ) * f x) ∂μ| ≤ (μ Set.univ).toReal / 2 ∧
      (μ Set.univ).toReal ≤ ∫ x, ‖Real.arctan ((N : ℝ) * f x)‖ ∂μ := by
  let g := arctanSign f
  have hposm : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have hnegm : MeasurableSet {x | f x < 0} := measurableSet_lt hf measurable_const
  have hmean : ∫ x, g x ∂μ = 0 := by
    rw [show g = fun x => {x | 0 < f x}.indicator (fun _ => Real.pi / 2) x -
      {x | f x < 0}.indicator (fun _ => Real.pi / 2) x from rfl,
      integral_sub ((integrable_const _).indicator hposm)
        ((integrable_const _).indicator hnegm),
      integral_indicator hposm, integral_indicator hnegm]
    simp [hbalance, Measure.real]
  have hmeas : ∀ N : ℕ, AEStronglyMeasurable
      (fun x => Real.arctan ((N : ℝ) * f x)) μ := fun N =>
    (Real.continuous_arctan.measurable.comp (measurable_const.mul hf)).aestronglyMeasurable
  have hbound : ∀ N : ℕ, ∀ᵐ x ∂μ,
      ‖Real.arctan ((N : ℝ) * f x)‖ ≤ Real.pi / 2 := fun N =>
    Eventually.of_forall (fun x => norm_arctan_le_half_pi _)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun N : ℕ => Real.arctan ((N : ℝ) * f x)) atTop (𝓝 (g x)) :=
    Eventually.of_forall (fun x => tendsto_arctan_nat_mul f x)
  have ht := tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2)
    hmeas (integrable_const _) hbound hlim
  rw [hmean] at ht
  have hz : ∀ᵐ x ∂μ, f x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hzero
  have hgnorm : (fun x => ‖g x‖) =ᵐ[μ] (fun _ => Real.pi / 2) := by
    filter_upwards [hz] with x hx
    rcases lt_or_gt_of_ne hx with h | h
    · simp [g, arctanSign, h, not_lt.mpr h.le, Real.norm_eq_abs]
    · simp [g, arctanSign, h, not_lt.mpr h.le, Real.norm_eq_abs]
  have hgnormint : ∫ x, ‖g x‖ ∂μ = (Real.pi / 2) * (μ Set.univ).toReal := by
    rw [integral_congr_ae hgnorm, integral_const]
    simp [smul_eq_mul, mul_comm, Measure.real]
  have htNorm := tendsto_integral_of_dominated_convergence (fun _ => Real.pi / 2)
    (fun N => (hmeas N).norm) (integrable_const _)
    (fun N => (hbound N).mono (fun x hx => by simpa only [norm_norm] using hx))
    (hlim.mono (fun x hx => hx.norm))
  rw [hgnormint] at htNorm
  have hsmall : ∀ᶠ N : ℕ in atTop,
      |∫ x, Real.arctan ((N : ℝ) * f x) ∂μ| < (μ Set.univ).toReal / 2 :=
    (tendsto_order.mp ht.abs).2 _ (by simpa using half_pos hpos)
  have hlarge : ∀ᶠ N : ℕ in atTop,
      (μ Set.univ).toReal < ∫ x, ‖Real.arctan ((N : ℝ) * f x)‖ ∂μ :=
    (tendsto_order.mp htNorm).1 _ (by nlinarith [Real.pi_gt_three])
  filter_upwards [hsmall, hlarge] with N hN hN'
  exact ⟨hN.le, hN'.le⟩

/-- Finitely many bisected measures admit the same smooth coefficient scale. -/
theorem exists_common_arctan_scale {X ι : Type*} [MeasurableSpace X] [Finite ι]
    (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)] (f : X → ℝ) (hf : Measurable f)
    (hzero : ∀ i, μ i {x | f x = 0} = 0)
    (hbalance : ∀ i, μ i {x | 0 < f x} = μ i {x | f x < 0})
    (hpos : ∀ i, 0 < (μ i Set.univ).toReal) :
    ∃ R : ℝ, 0 < R ∧ ∀ i,
      |∫ x, Real.arctan (R * f x) ∂μ i| ≤ (μ i Set.univ).toReal / 2 ∧
      (μ i Set.univ).toReal ≤ ∫ x, ‖Real.arctan (R * f x)‖ ∂μ i := by
  have h := Filter.eventually_all.mpr (fun i =>
    eventually_arctan_oscillation (μ i) f hf (hzero i) (hbalance i) (hpos i))
  obtain ⟨N, hN, hNpos⟩ := (h.and (eventually_ge_atTop 1)).exists
  exact ⟨(N : ℝ), by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hNpos), hN⟩

/-- The weak inequalities supplied by ham sandwich become equal sign masses when the zero level
is null. -/
theorem equal_sign_masses_of_bisection {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ) (hf : Measurable f)
    (hzero : μ {x | f x = 0} = 0)
    (hpos : 2 * μ {x | 0 < f x} ≤ μ Set.univ)
    (hneg : 2 * μ {x | f x < 0} ≤ μ Set.univ) :
    μ {x | 0 < f x} = μ {x | f x < 0} := by
  have hposm : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have hnegm : MeasurableSet {x | f x < 0} := measurableSet_lt hf measurable_const
  have hdisjoint : Disjoint {x | 0 < f x} {x | f x < 0} := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    change 0 < f x at hx
    change f x < 0 at hy
    linarith
  have hunion : {x | 0 < f x} ∪ {x | f x < 0} = {x | f x = 0}ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff]
    constructor
    · rintro (hx | hx) hzero <;> linarith
    · intro hx
      rcases lt_or_gt_of_ne hx with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hzm : MeasurableSet {x | f x = 0} := (measurableSet_singleton (0 : ℝ)).preimage hf
  have hsum : μ {x | 0 < f x} + μ {x | f x < 0} = μ Set.univ := by
    rw [← measure_union hdisjoint hnegm, hunion,
      measure_compl hzm (measure_ne_top μ _), hzero]
    simp
  have hsumReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hsumReal
  have hp := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hpos
  have hn := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hneg
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hp hn
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | 0 < f x}),
    ← ENNReal.ofReal_toReal (measure_ne_top μ {x | f x < 0})]
  congr 1
  linarith

theorem exists_common_arctan_scale_of_bisection {X ι : Type*}
    [MeasurableSpace X] [Finite ι] (μ : ι → Measure X) [∀ i, IsFiniteMeasure (μ i)]
    (f : X → ℝ) (hf : Measurable f) (hzero : ∀ i, μ i {x | f x = 0} = 0)
    (hpos : ∀ i, 2 * μ i {x | 0 < f x} ≤ μ i Set.univ)
    (hneg : ∀ i, 2 * μ i {x | f x < 0} ≤ μ i Set.univ)
    (hmass : ∀ i, 0 < (μ i Set.univ).toReal) :
    ∃ R : ℝ, 0 < R ∧ ∀ i,
      |∫ x, Real.arctan (R * f x) ∂μ i| ≤ (μ i Set.univ).toReal / 2 ∧
      (μ i Set.univ).toReal ≤ ∫ x, ‖Real.arctan (R * f x)‖ ∂μ i :=
  exists_common_arctan_scale μ f hf hzero (fun i =>
    equal_sign_masses_of_bisection (μ i) f hf (hzero i) (hpos i) (hneg i)) hmass

end Submission.Lib.K4ArctanSaturation
