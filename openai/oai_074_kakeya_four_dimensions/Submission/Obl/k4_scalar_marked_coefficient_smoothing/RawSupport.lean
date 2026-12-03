import Submission.Obl.k4_scalar_marked_coefficient_smoothing.RawWeights

/-!
# Terminal support of the marked law

Almost every marked noisy incidence has an original incidence of its tag in its marked time
cell, lying in an occupied original terminal cell; the noisy observation then lies in a box of
size `3σ × (2L + 11)σ × (6L + 19)` around that cell (`L = ⌈K⌉₊`).

This is the support transfer of `markLaw_support` of x0215's
`Submission/Lib/K4ScalarMeshSmoothing.lean` (o062, branch x0215), redone for the marked time
cells and the product noise used here.
-/

namespace Submission.Obl.k4_scalar_marked_coefficient_smoothing.Raw

open MeasureTheory Set
open scoped ENNReal

/-- The lower corner of the base box around the original cell `q`. -/
def supLo (σ : ℝ) (L : ℕ) (q : Fin 2 → ℤ) : Fin 2 → ℝ :=
  ![((q 0 : ℝ) - 1) * σ, ((q 1 : ℝ) - ((L : ℝ) + 5)) * σ]

/-- The upper corner of the base box around the original cell `q`. -/
def supHi (σ : ℝ) (L : ℕ) (q : Fin 2 → ℤ) : Fin 2 → ℝ :=
  ![((q 0 : ℝ) + 2) * σ, ((q 1 : ℝ) + ((L : ℝ) + 6)) * σ]

/-- The observation box around the original terminal cell `c = (q, i)`. -/
def supBox (σ : ℝ) (L : ℕ) (c : (Fin 2 → ℤ) × ℤ) : Set Obs :=
  Icc (supLo σ L c.1) (supHi σ L c.1) ×ˢ
    (↑(Finset.Icc (c.2 - ((3 * L + 9 : ℕ) : ℤ)) (c.2 + ((3 * L + 9 : ℕ) : ℤ))) : Set ℤ)

theorem measurableSet_supBox (σ : ℝ) (L : ℕ) (c : (Fin 2 → ℤ) × ℤ) :
    MeasurableSet (supBox σ L c) :=
  measurableSet_Icc.prod (Finset.measurableSet _)

theorem baseRef_supBox (σ : ℝ) (L : ℕ) (c : (Fin 2 → ℤ) × ℤ) :
    baseRef (supBox σ L c) =
      ENNReal.ofReal (3 * σ) * ENNReal.ofReal ((2 * L + 11) * σ) *
        ((2 * (3 * L + 9) + 1 : ℕ) : ℝ≥0∞) := by
  rw [baseRef, supBox, Measure.prod_prod, Real.volume_Icc_pi, Measure.count_apply_finset,
    card_Icc_sym, Fin.prod_univ_two]
  simp only [supLo, supHi, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 3 <;> ring

theorem baseRef_biUnion_supBox_le (σ : ℝ) (L : ℕ)
    (F : Finset ((Fin 2 → ℤ) × ℤ)) :
    baseRef (⋃ c ∈ F, supBox σ L c) ≤
      F.card * (ENNReal.ofReal (3 * σ) * ENNReal.ofReal ((2 * L + 11) * σ) *
        ((2 * (3 * L + 9) + 1 : ℕ) : ℝ≥0∞)) := by
  calc baseRef (⋃ c ∈ F, supBox σ L c) ≤ ∑ c ∈ F, baseRef (supBox σ L c) :=
        measure_biUnion_finset_le _ _
    _ = F.card * (ENNReal.ofReal (3 * σ) * ENNReal.ofReal ((2 * L + 11) * σ) *
        ((2 * (3 * L + 9) + 1 : ℕ) : ℝ≥0∞)) := by
        simp_rw [baseRef_supBox σ L]
        rw [Finset.sum_const, nsmul_eq_mul]

/-- The noisy traces of tag `j` on the noise box. -/
theorem noisy_trace_bounds {H : ℕ} (b₀ : Fin H → Coeff) (j : Fin H) {u : Coeff} {σ t : ℝ}
    (hu : ∀ e, u e ∈ Icc 0 σ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    curveY b₀ j t ≤ curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t ∧
      curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t ≤ curveY b₀ j t + 2 * σ ∧
      curveX b₀ j t ≤ curveX Prod.snd (((j : ℕ), b₀ j + u) : Traj) t ∧
      curveX Prod.snd (((j : ℕ), b₀ j + u) : Traj) t ≤ curveX b₀ j t + 3 * σ := by
  have h0 := hu 0; have h1 := hu 1; have h2 := hu 2; have h3 := hu 3; have h4 := hu 4
  simp only [mem_Icc] at h0 h1 h2 h3 h4
  rw [curveY_noisy, curveX_noisy]
  simp only [curveY]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have ht2' : 0 ≤ t ^ 2 := by positivity
  have a1 : 0 ≤ t * u 1 := mul_nonneg ht0 h1.1
  have a2 : t * u 1 ≤ σ := by nlinarith
  have a3 : 0 ≤ t * u 3 := mul_nonneg ht0 h3.1
  have a4 : t * u 3 ≤ σ := by nlinarith
  have a5 : 0 ≤ t ^ 2 * u 4 := mul_nonneg ht2' h4.1
  have a6 : t ^ 2 * u 4 ≤ σ := by nlinarith
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The noisy observation at scale `a` of a tag-`j` trajectory at time `t` lies in the box
around the original cell of any original incidence of tag `j` in the time cell of `t`. -/
theorem obs_mem_supBox {α : Type*} {b : α → Coeff} {H J : ℕ} {tag : α → Fin H}
    {b₀ : Fin H → Coeff} {K σ δ a : ℝ} (hK : 1 ≤ K) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδσ : δ ≤ σ)
    (hσa : σ ≤ a) (hJσ : 1 ≤ (J : ℝ) * σ)
    (hb : ∀ l e, |b l e| ≤ K) (hround : ∀ l e, |b l e - b₀ (tag l) e| ≤ δ)
    {j : Fin H} {z : Fin J} {t : ℝ} (htz : t ∈ timeCell J z) {p₀ : α × ℝ}
    (hpj : tag p₀.1 = j) (hpz : p₀.2 ∈ timeCell J z) {u : Coeff}
    (hu : ∀ e, u e ∈ Icc 0 σ) :
    ((![t, curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t],
        ⌊curveX Prod.snd (((j : ℕ), b₀ j + u) : Traj) t / a⌋) : Obs) ∈
      supBox σ ⌈K⌉₊ (meshCode b σ p₀, ⌊curveX b p₀.1 p₀.2 / a⌋) := by
  have ha : 0 < a := hσ.trans_le hσa
  have hJ : (0 : ℝ) < J := by exact_mod_cast (Nat.zero_lt_of_lt z.isLt)
  have hJinv : 1 / (J : ℝ) ≤ σ := by
    rw [div_le_iff₀ hJ]; linarith
  have htt : |p₀.2 - t| ≤ σ := (abs_sub_lt_of_mem_timeCell hpz htz).le.trans hJinv
  have ht := timeCell_subset z htz
  have ht' := timeCell_subset z hpz
  have hbl : ∀ e, |b p₀.1 e| ≤ K := hb p₀.1
  have hrl : ∀ e, |b p₀.1 e - b₀ j e| ≤ δ := by rw [← hpj]; exact hround p₀.1
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  -- the noisy traces
  obtain ⟨hy1, hy2, hx1, hx2⟩ := noisy_trace_bounds b₀ j hu ht.1 ht.2.le
  -- the original traces
  have hY := traceY_close hσ.le hσ1 hδσ hbl hrl ht'.1 ht'.2.le htt
  have hX := traceX_close hσ.le hσ1 hδσ hbl hrl ht.1 ht.2.le ht'.1 ht'.2.le htt
  have hYe : curveY b p₀.1 p₀.2 = b p₀.1 0 + p₀.2 * b p₀.1 1 := rfl
  have hY0 : curveY b₀ j t = b₀ j 0 + t * b₀ j 1 := rfl
  have hXe : curveX b p₀.1 p₀.2 = b p₀.1 2 + p₀.2 * b p₀.1 3 + p₀.2 ^ 2 * b p₀.1 4 := rfl
  have hX0 : curveX b₀ j t = b₀ j 2 + t * b₀ j 3 + t ^ 2 * b₀ j 4 := rfl
  rw [← hYe, ← hY0, abs_le] at hY
  rw [← hXe, ← hX0, abs_le] at hX
  -- the original cell
  have hq0a := Int.floor_le (p₀.2 / σ)
  have hq0b := Int.lt_floor_add_one (p₀.2 / σ)
  have hq1a := Int.floor_le (curveY b p₀.1 p₀.2 / σ)
  have hq1b := Int.lt_floor_add_one (curveY b p₀.1 p₀.2 / σ)
  have hia := Int.floor_le (curveX b p₀.1 p₀.2 / a)
  have hib := Int.lt_floor_add_one (curveX b p₀.1 p₀.2 / a)
  rw [le_div_iff₀ hσ] at hq0a hq1a
  rw [div_lt_iff₀ hσ] at hq0b hq1b
  rw [le_div_iff₀ ha] at hia
  rw [div_lt_iff₀ ha] at hib
  rw [abs_le] at htt
  have hKσ : K * σ ≤ (⌈K⌉₊ : ℝ) * σ := mul_le_mul_of_nonneg_right hKc hσ.le
  have hm0 : meshCode b σ p₀ 0 = ⌊p₀.2 / σ⌋ := rfl
  have hm1 : meshCode b σ p₀ 1 = ⌊curveY b p₀.1 p₀.2 / σ⌋ := rfl
  have hv0 : (![t, curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t] : Fin 2 → ℝ) 0 = t := rfl
  have hv1 : (![t, curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t] : Fin 2 → ℝ) 1 =
      curveY Prod.snd (((j : ℕ), b₀ j + u) : Traj) t := rfl
  have hlo0 : supLo σ ⌈K⌉₊ (meshCode b σ p₀) 0 = ((⌊p₀.2 / σ⌋ : ℝ) - 1) * σ := by
    simp only [supLo, Matrix.cons_val_zero, hm0]
  have hlo1 : supLo σ ⌈K⌉₊ (meshCode b σ p₀) 1 =
      ((⌊curveY b p₀.1 p₀.2 / σ⌋ : ℝ) - ((⌈K⌉₊ : ℝ) + 5)) * σ := by
    simp only [supLo, Matrix.cons_val_one, Matrix.cons_val_zero, hm1]
  have hhi0 : supHi σ ⌈K⌉₊ (meshCode b σ p₀) 0 = ((⌊p₀.2 / σ⌋ : ℝ) + 2) * σ := by
    simp only [supHi, Matrix.cons_val_zero, hm0]
  have hhi1 : supHi σ ⌈K⌉₊ (meshCode b σ p₀) 1 =
      ((⌊curveY b p₀.1 p₀.2 / σ⌋ : ℝ) + ((⌈K⌉₊ : ℝ) + 6)) * σ := by
    simp only [supHi, Matrix.cons_val_one, Matrix.cons_val_zero, hm1]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [Pi.le_def, Fin.forall_fin_two]
    dsimp only
    rw [hv0, hv1, hlo0, hlo1]
    constructor
    · linarith
    · linarith
  · rw [Pi.le_def, Fin.forall_fin_two]
    dsimp only
    rw [hv0, hv1, hhi0, hhi1]
    constructor
    · linarith
    · linarith
  · simp only [Finset.coe_Icc, mem_Icc]
    have hKa : (3 * K + 9) * σ ≤ (3 * K + 9) * a := mul_le_mul_of_nonneg_left hσa (by linarith)
    have hKa' : K * a ≤ (⌈K⌉₊ : ℝ) * a := mul_le_mul_of_nonneg_right hKc ha.le
    constructor
    · rw [Int.le_floor, le_div_iff₀ ha]
      push_cast
      linarith
    · rw [← Int.lt_add_one_iff, Int.floor_lt, div_lt_iff₀ ha]
      push_cast
      linarith

/-- **Terminal support.** -/
theorem MarkedLaw_ae_supBox {α : Type*} [MeasurableSpace α] {μ : Measure (α × ℝ)}
    {b : α → Coeff} {H J : ℕ} {tag : α → Fin H} {b₀ : Fin H → Coeff} {w : Fin H → ℝ}
    {mark : Fin H → Fin J → Bool} {K K₁ σ δ a : ℝ} (hK : 1 ≤ K) (hK₁ : 0 < K₁) (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hδσ : δ ≤ σ) (hσa : σ ≤ a) (hJσ : 1 ≤ (J : ℝ) * σ)
    (hb : ∀ l e, |b l e| ≤ K) (hround : ∀ l e, |b l e - b₀ (tag l) e| ≤ δ)
    (hmark : ∀ j z, mark j z = true →
      ENNReal.ofReal (w j / ((J : ℝ) * K₁)) ≤ μ {p | tag p.1 = j ∧ p.2 ∈ timeCell J z})
    (F : Finset ((Fin 2 → ℤ) × ℤ))
    (hF : ∀ᵐ p ∂μ, (meshCode b σ p, ⌊curveX b p.1 p.2 / a⌋) ∈ F) :
    ∀ᵐ p ∂(MarkedLaw σ H J b₀ w mark),
      ((![p.2, curveY Prod.snd p.1 p.2], ⌊curveX Prod.snd p.1 p.2 / a⌋) : Obs) ∈
        ⋃ c ∈ F, supBox σ ⌈K⌉₊ c := by
  have hJ : (0 : ℝ) < J := by
    by_contra h
    rw [not_lt] at h
    have : (J : ℝ) * σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  have := isProbabilityMeasure_Noise hσ
  have hBm : MeasurableSet (⋃ c ∈ F, supBox σ ⌈K⌉₊ c) :=
    Finset.measurableSet_biUnion F fun c _ => measurableSet_supBox σ _ c
  have hobs : Measurable (fun p : Traj × ℝ =>
      ((![p.2, curveY Prod.snd p.1 p.2], ⌊curveX Prod.snd p.1 p.2 / a⌋) : Obs)) := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff, Fin.forall_fin_two]
      refine ⟨measurable_snd, ?_⟩
      show Measurable fun p : Traj × ℝ => curveY Prod.snd p.1 p.2
      unfold curveY; fun_prop
    · exact Int.measurable_floor.comp (by unfold curveX; fun_prop)
  have hPm : MeasurableSet {p : Traj × ℝ |
      ¬ ((![p.2, curveY Prod.snd p.1 p.2], ⌊curveX Prod.snd p.1 p.2 / a⌋) : Obs) ∈
        ⋃ c ∈ F, supBox σ ⌈K⌉₊ c} := (hobs hBm).compl
  rw [ae_iff, MarkedLaw_apply hσ b₀ w mark hPm]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hw : w j ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hw, zero_mul]
  rw [not_le] at hw
  refine mul_eq_zero_of_right _ ?_
  rw [lintegral_eq_zero_iff' ?_]
  swap
  · refine (Measurable.indicator ?_ (measurableSet_markTimes mark j)).aemeasurable
    have hS : MeasurableSet {q : Coeff × ℝ | ((((j : ℕ), b₀ j + q.1), q.2) : Traj × ℝ) ∈
        {p | ¬ ((![p.2, curveY Prod.snd p.1 p.2], ⌊curveX Prod.snd p.1 p.2 / a⌋) : Obs) ∈
          ⋃ c ∈ F, supBox σ ⌈K⌉₊ c}} :=
      (hobs hBm).compl.preimage
        (((measurable_tagEmbed b₀ j).comp measurable_fst).prodMk measurable_snd)
    exact measurable_measure_prodMk_right hS
  refine Filter.Eventually.of_forall fun t => ?_
  by_cases ht : t ∈ markTimes mark j
  swap
  · simp only [Pi.zero_apply]; exact indicator_of_notMem ht _
  rw [indicator_of_mem ht]
  obtain ⟨z, hz, htz⟩ := ht
  -- an original incidence of tag `j` in the cell of `t`, in an occupied terminal cell
  have hpos : 0 < μ {p | tag p.1 = j ∧ p.2 ∈ timeCell J z} := by
    refine lt_of_lt_of_le ?_ (hmark j z hz)
    exact ENNReal.ofReal_pos.mpr (div_pos hw (mul_pos hJ hK₁))
  have hex : ∃ p₀ : α × ℝ, (tag p₀.1 = j ∧ p₀.2 ∈ timeCell J z) ∧
      (meshCode b σ p₀, ⌊curveX b p₀.1 p₀.2 / a⌋) ∈ F := by
    by_contra hne
    push Not at hne
    have hsub : {p : α × ℝ | tag p.1 = j ∧ p.2 ∈ timeCell J z} ⊆
        {p | ¬ (meshCode b σ p, ⌊curveX b p.1 p.2 / a⌋) ∈ F} := fun p hp => hne p hp
    have h0 := measure_mono_null hsub (ae_iff.mp hF)
    exact (ne_of_gt hpos) h0
  obtain ⟨p₀, ⟨hpj, hpz⟩, hpF⟩ := hex
  rw [Pi.zero_apply, measure_eq_zero_iff_ae_notMem]
  filter_upwards [Noise_ae_mem hσ] with u hu hmem
  apply hmem
  exact mem_biUnion hpF (obs_mem_supBox hK hσ hσ1 hδσ hσa hJσ hb hround htz hpj hpz hu)

end Submission.Obl.k4_scalar_marked_coefficient_smoothing.Raw
