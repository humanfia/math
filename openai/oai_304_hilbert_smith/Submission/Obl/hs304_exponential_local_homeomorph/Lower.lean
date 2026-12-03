import Submission.Obl.hs304_exponential_local_homeomorph.Basic
import Submission.Obl.hs304_exponential_trotter_defect

namespace Submission.Obl.hs304_exponential_local_homeomorph

open Filter Topology Metric Set

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l : GroupNorm G} {R C : ℝ} {γ : E → ℝ → G}

/-- Small period-one curves are trivial, by the escape inequality. -/
theorem exists_local_kernel_trivial (hl : GaugeData l R C) (hγ : CurveData γ) :
    ∃ r > 0, ∀ v : E, ‖v‖ < r → γ v 1 = 1 → v = 0 := by
  have hcont : Continuous (fun p : E × ℝ => l (γ p.1 p.2)) :=
    hl.continuous.comp hγ.continuous
  have hev : ∀ᶠ v in nhds (0 : E), ∀ t ∈ Icc (0 : ℝ) 1, l (γ v t) < R := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    exact (isOpen_lt hcont continuous_const).mem_nhds
      (by change l (γ 0 t) < R; simpa only [hγ.zero_curve, map_one_eq_zero] using hl.radius_pos)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, fun v hv hvone => ?_⟩
  have hperiod : Function.Periodic (γ v) 1 := by
    intro t
    rw [hγ.add_time, hvone, mul_one]
  have hsmall : ∀ t : ℝ, l (γ v t) < R := by
    intro t
    have hf := hball (by simpa using hv) (Int.fract t)
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have heq : γ v (Int.fract t) = γ v t := by
      simpa only [Int.fract, mul_one] using hperiod.sub_int_mul_eq (Int.floor t)
    rwa [heq] at hf
  apply hγ.curve_injective
  intro t
  rw [hγ.zero_curve]
  apply hl.eq_one_of_all_powers_small
  intro n
  rw [← hγ.time_nat_mul]
  exact hsmall _

/-- Compactness and integer subdivision turn local kernel triviality into a linear bound. -/
theorem exists_ray_lower [ProperSpace E] (hl : GaugeData l R C) (hγ : CurveData γ) :
    ∃ a r : ℝ, 0 < a ∧ 0 < r ∧ ∀ v : E, ‖v‖ < r → a * ‖v‖ ≤ l (γ v 1) := by
  obtain ⟨r₀, hr₀, hkernel⟩ := exists_local_kernel_trivial hl hγ
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  let A : Set E := closedBall 0 r ∩ {v : E | r / 2 ≤ ‖v‖}
  have hcompact : IsCompact A :=
    (isCompact_closedBall 0 r).inter_right (isClosed_le continuous_const continuous_norm)
  have hpositive : ∀ v ∈ A, 0 < l (γ v 1) := by
    intro v hv
    have hvnorm : ‖v‖ ≤ r := by simpa using hv.1
    have hvlt : ‖v‖ < r₀ := lt_of_le_of_lt hvnorm (by dsimp [r]; linarith)
    have hvne : v ≠ 0 := by
      intro heq
      have hnormlt : r / 2 ≤ ‖v‖ := hv.2
      simp only [heq, norm_zero] at hnormlt
      linarith
    refine lt_of_le_of_ne (apply_nonneg l _) ?_
    intro heq
    exact hvne (hkernel v hvlt (eq_one_of_map_eq_zero l heq.symm))
  have hc : Continuous (fun v : E => l (γ v 1)) :=
    hl.continuous.comp (hγ.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨m, hm, hmin⟩ := hcompact.exists_forall_le' hc.continuousOn hpositive
  refine ⟨m / r, r / 2, div_pos hm hr, half_pos hr, fun v hv => ?_⟩
  by_cases hvzero : v = 0
  · simp [hvzero, hγ.zero_curve]
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvzero
  let n : ℕ := ⌊r / ‖v‖⌋₊
  have hnupper : (n : ℝ) * ‖v‖ ≤ r :=
    (le_div_iff₀ hvpos).mp (Nat.floor_le (div_nonneg hr.le hvpos.le))
  have hnlower : r < ((n : ℝ) + 1) * ‖v‖ :=
    (div_lt_iff₀ hvpos).mp (Nat.lt_floor_add_one (r / ‖v‖))
  have hnorm : ‖(n : ℝ) • v‖ = (n : ℝ) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
  have hnmem : (n : ℝ) • v ∈ A := by
    constructor
    · simpa only [mem_closedBall, dist_zero_right, hnorm] using hnupper
    · change r / 2 ≤ ‖(n : ℝ) • v‖
      rw [hnorm]
      nlinarith
  have heval : γ ((n : ℝ) • v) 1 = (γ v 1) ^ n := by
    rw [hγ.smul_time]
    simpa only [mul_one] using hγ.time_nat_mul v n 1
  have hmn : m ≤ (n : ℝ) * l (γ v 1) :=
    (hmin _ hnmem).trans (heval ▸ Submission.Obl.hs304_exponential_trotter_defect.length_pow_le l (γ v 1) n)
  have hmul : m * ‖v‖ ≤ r * l (γ v 1) := by
    calc
      m * ‖v‖ ≤ ((n : ℝ) * l (γ v 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right hmn hvpos.le
      _ = ((n : ℝ) * ‖v‖) * l (γ v 1) := by ring
      _ ≤ r * l (γ v 1) := mul_le_mul_of_nonneg_right hnupper (apply_nonneg l _)
  calc
    (m / r) * ‖v‖ = (m * ‖v‖) / r := by ring
    _ ≤ (r * l (γ v 1)) / r := div_le_div_of_nonneg_right hmul hr.le
    _ = l (γ v 1) := by field_simp

/-- A uniformly small curve has a small parameter, and its endpoint controls that parameter. -/
theorem exists_curve_parameter_bound [ProperSpace E]
    (hl : GaugeData l R C) (hγ : CurveData γ) :
    ∃ a r s : ℝ, 0 < a ∧ 0 < r ∧ 0 < s ∧
      (∀ v : E, ‖v‖ < r → a * ‖v‖ ≤ l (γ v 1)) ∧
      ∀ v : E, (∀ t ∈ Icc (0 : ℝ) 1, l (γ v t) ≤ s) →
        ‖v‖ < r ∧ a * ‖v‖ ≤ l (γ v 1) := by
  obtain ⟨a, r, ha, hr, hrad⟩ := exists_ray_lower hl hγ
  refine ⟨a, r, a * r / 4, ha, hr, by positivity, hrad, fun v hv => ?_⟩
  have hvsmall : ‖v‖ < r := by
    by_contra hlarge
    have hvr : r ≤ ‖v‖ := not_lt.mp hlarge
    have hvpos : 0 < ‖v‖ := hr.trans_le hvr
    let t := (r / 2) / ‖v‖
    have htpos : 0 < t := div_pos (half_pos hr) hvpos
    have htone : t ≤ 1 := (div_le_one hvpos).mpr (by linarith)
    have hnorm : ‖t • v‖ = r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      exact div_mul_cancel₀ _ hvpos.ne'
    have hscaled := hrad (t • v) (by rw [hnorm]; linarith)
    rw [hnorm, hγ.smul_time, mul_one] at hscaled
    have hupper := hv t ⟨htpos.le, htone⟩
    nlinarith
  exact ⟨hvsmall, hrad v hvsmall⟩

/-- The Trotter product defect converts the radial bound into a two-point bound. -/
theorem exists_lower_lipschitz [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G]
    {k : ℕ} {γ : EuclideanSpace ℝ (Fin k) → ℝ → G}
    (hl : GaugeData l R C) (hγ : CurveData γ) :
    ∃ a ρ : ℝ, 0 < a ∧ 0 < ρ ∧
      ∀ v w : EuclideanSpace ℝ (Fin k), ‖v‖ < ρ → ‖w‖ < ρ →
        a * ‖v - w‖ ≤ l ((γ v 1)⁻¹ * γ w 1) := by
  obtain ⟨c, r, hc, hr, hrad⟩ := exists_ray_lower hl hγ
  obtain ⟨δ, D, hδ, hD, hdef⟩ := Submission.hs304_exponential_trotter_defect
    l R C k γ
    ⟨hl.continuous, hl.small_balls, hl.radius_pos, hl.constant_ge_one,
      hl.escape, hl.commutator⟩
    ⟨hγ.continuous, hγ.add_time, hγ.zero_curve, hγ.smul_time,
      hγ.exhaustive, hγ.trotter⟩
  let ρ := min (min (r / 4) (δ / 4)) (c / (2 * (D + 1)))
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hρr : ρ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hρc : ρ ≤ c / (2 * (D + 1)) := min_le_right _ _
  have hprod : ρ * (2 * (D + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp hρc
  refine ⟨c / 2, ρ, half_pos hc, hρ, fun v w hv hw => ?_⟩
  have hvδ : ‖v‖ < δ := by linarith
  have hdlt : ‖w - v‖ < 2 * ρ := (norm_sub_le w v).trans_lt (by linarith)
  have hdr : ‖w - v‖ < r := by linarith
  have hdδ : ‖w - v‖ < δ := by linarith
  have hdef' := hdef v (w - v) hvδ hdδ
  rw [add_sub_cancel] at hdef'
  have htriangle : l (γ (w - v) 1) ≤
      l ((γ v 1)⁻¹ * γ w 1) + l ((γ w 1)⁻¹ * (γ v 1 * γ (w - v) 1)) := by
    calc
      l (γ (w - v) 1) =
          l (((γ v 1)⁻¹ * γ w 1) * ((γ w 1)⁻¹ * (γ v 1 * γ (w - v) 1))) := by
        congr 1
        group
      _ ≤ _ := map_mul_le_add l _ _
  have hsmall : D * ‖v‖ ≤ c / 2 := by
    have hnonneg := norm_nonneg v
    nlinarith
  have hbound := (hrad (w - v) hdr).trans (htriangle.trans (add_le_add le_rfl hdef'))
  have herror := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (w - v))
  rw [norm_sub_rev v w]
  nlinarith

end Submission.Obl.hs304_exponential_local_homeomorph
