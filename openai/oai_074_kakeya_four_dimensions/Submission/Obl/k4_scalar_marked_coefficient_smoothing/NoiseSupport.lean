import Submission.Obl.k4_scalar_marked_coefficient_smoothing.MarkedMass

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing

open MeasureTheory Set
open scoped ENNReal

def coefficientBox (σ : ℝ) (b₀ : Coeff) : Set Coeff :=
  {b | ∀ i, b i ∈ Icc (b₀ i) (b₀ i + σ)}

theorem noise_ae_mem (σ : ℝ) : ∀ᵐ u ∂Noise σ, ∀ i, u i ∈ Icc (0 : ℝ) σ := by
  have : IsFiniteMeasure (ENNReal.ofReal (σ⁻¹) • volume.restrict (Icc (0 : ℝ) σ)) := by
    constructor
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    finiteness
  have : ∀ i : Fin 5, SigmaFinite
      (ENNReal.ofReal (σ⁻¹) • volume.restrict (Icc (0 : ℝ) σ)) := fun _ => inferInstance
  unfold Noise
  apply ae_all_iff.mpr
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually
    (Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) (ENNReal.ofReal (σ⁻¹)))

theorem markedPrior_ae_mem (σ : ℝ) (H : ℕ) (b₀ : Fin H → Coeff) (w : Fin H → ℝ) :
    ∀ᵐ l ∂MarkedPrior σ H b₀ w,
      ∃ j : Fin H, l.1 = (j : ℕ) ∧ 0 < w j ∧ l.2 ∈ coefficientBox σ (b₀ j) := by
  classical
  have hGood : MeasurableSet {l : Traj | ∃ j : Fin H,
      l.1 = (j : ℕ) ∧ 0 < w j ∧ l.2 ∈ coefficientBox σ (b₀ j)} := by
    unfold coefficientBox
    measurability
  rw [MarkedPrior, ae_finsetSum_measure_iff]
  intro j _
  by_cases hw : 0 < w j
  · apply Measure.ae_smul_measure
    rw [ae_map_iff (by fun_prop) hGood]
    filter_upwards [noise_ae_mem σ] with u hu
    refine ⟨j, rfl, hw, ?_⟩
    intro i
    have hi := hu i
    change b₀ j i + u i ∈ Icc (b₀ j i) (b₀ j i + σ)
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  · have hzero : ENNReal.ofReal (w j) = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hw)
    simp [hzero]

theorem markedLaw_ae_mem (σ : ℝ) (H J : ℕ) (b₀ : Fin H → Coeff) (w : Fin H → ℝ)
    (mark : Fin H → Fin J → Bool) :
    ∀ᵐ p ∂MarkedLaw σ H J b₀ w mark,
      ∃ (j : Fin H) (z : Fin J), p.1.1 = (j : ℕ) ∧ 0 < w j ∧
        mark j z = true ∧ p.2 ∈ timeCell J z ∧ p.1.2 ∈ coefficientBox σ (b₀ j) := by
  classical
  have hGood : MeasurableSet {p : Traj × ℝ | ∃ j : Fin H,
      p.1.1 = (j : ℕ) ∧ 0 < w j ∧ p.1.2 ∈ coefficientBox σ (b₀ j)} := by
    unfold coefficientBox
    measurability
  have hprod : ∀ᵐ p ∂(MarkedPrior σ H b₀ w).prod (volume : Measure ℝ),
      ∃ j : Fin H, p.1.1 = (j : ℕ) ∧ 0 < w j ∧ p.1.2 ∈ coefficientBox σ (b₀ j) := by
    apply (Measure.ae_prod_iff_ae_ae (μ := MarkedPrior σ H b₀ w)
      (ν := (volume : Measure ℝ)) hGood).mpr
    filter_upwards [markedPrior_ae_mem σ H b₀ w] with l hl
    exact Filter.Eventually.of_forall (fun _ => hl)
  unfold MarkedLaw
  filter_upwards [ae_restrict_of_ae hprod, ae_restrict_mem (measurableSet_markedEvent H J mark)]
    with p hp hevent
  obtain ⟨j, hj, hw, hbox⟩ := hp
  obtain ⟨j', hj', z, hz, ht⟩ := hevent
  have hjj' : j = j' := Fin.ext (hj.symm.trans hj')
  subst j'
  exact ⟨j, z, hj, hw, hz, ht, hbox⟩

/-- Every positive-weight marked original cell contains a point satisfying any
almost everywhere original property. -/
theorem exists_original_point_in_mark {α : Type} [MeasurableSpace α]
    (μ : Measure (α × ℝ)) {H J : ℕ} (tag : α → Fin H) (w : Fin H → ℝ)
    (mark : Fin H → Fin J → Bool) {L : ℝ} (hL : 0 < L)
    (hfloor : ∀ j z, mark j z = true →
      ENNReal.ofReal (w j / ((J : ℝ) * L)) ≤
        μ {p | tag p.1 = j ∧ p.2 ∈ timeCell J z})
    {P : α × ℝ → Prop} (hP : ∀ᵐ p ∂μ, P p)
    (j : Fin H) (z : Fin J) (hw : 0 < w j) (hmark : mark j z = true) :
    ∃ p : α × ℝ, tag p.1 = j ∧ p.2 ∈ timeCell J z ∧ P p := by
  have hJ : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_of_lt z.isLt)
  have hpos : 0 < μ {p | tag p.1 = j ∧ p.2 ∈ timeCell J z} :=
    (ENNReal.ofReal_pos.mpr (div_pos hw (mul_pos hJ hL))).trans_le (hfloor j z hmark)
  obtain ⟨p, hp, hPp⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos.ne'
    (ae_restrict_of_ae hP)
  exact ⟨p, hp.1, hp.2, hPp⟩

end Submission.Obl.k4_scalar_marked_coefficient_smoothing
