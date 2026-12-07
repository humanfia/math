import Submission.Obl.hs304_exponential_trotter_space.Limit

/-!
# The Trotter limit is a one-parameter subgroup

Integer homogeneity comes from the subsequences `n * k` of the Trotter approximants and
from conjugating by the vanishing increment `φ (t / n)`; the homomorphism identity then
holds at rational times and, by continuity and density, at all real times.
-/

namespace Submission.Obl.hs304_exponential_trotter_space

set_option linter.unusedSectionVars false

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {l : GroupNorm G} {R C : ℝ}

theorem GaugeHyp.tendsto_div_nat (h : GaugeHyp l R C) {φ : ℝ → G} {L : ℝ}
    (hφL : SpeedLE l φ L) (t : ℝ) : Tendsto (fun n : ℕ => φ (t / n)) atTop (𝓝 1) := by
  apply h.tendsto_of_gauge
  simp only [inv_one, one_mul]
  have h0 : Tendsto (fun n : ℕ => |L| * |t / n|) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => t / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat t
    simpa using (this.abs.const_mul |L|)
  apply squeeze_zero (fun n => apply_nonneg l _) (fun n => ?_) h0
  exact (hφL _).trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))

theorem trotter_zero_time {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) (n : ℕ) :
    trotter φ ψ 0 n = 1 := by
  simp [trotter, hφ.map_zero, hψ.map_zero]

theorem trotter_nat_mul_time (φ ψ : ℝ → G) (t : ℝ) {k : ℕ} (hk : k ≠ 0) (n : ℕ) :
    trotter φ ψ (k * t) (n * k) = trotter φ ψ t n ^ k := by
  unfold trotter
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have : (k : ℝ) * t / ((n * k : ℕ) : ℝ) = t / n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      push_cast
      field_simp
  rw [this, pow_mul]

theorem trotter_neg_time {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) (t : ℝ) (n : ℕ) :
    trotter φ ψ (-t) n = (φ (t / n))⁻¹ * (trotter φ ψ t n)⁻¹ * φ (t / n) := by
  unfold trotter
  rw [neg_div, hφ.map_neg, hψ.map_neg]
  set a := φ (t / n)
  set b := ψ (t / n)
  have h1 : a⁻¹ * b⁻¹ = a⁻¹ * (b⁻¹ * a⁻¹) * a⁻¹⁻¹ := by group
  rw [h1, conj_pow, ← inv_pow, mul_inv_rev, inv_inv]

theorem trotter_swap (φ ψ : ℝ → G) (t : ℝ) (n : ℕ) :
    trotter φ ψ t n = φ (t / n) * trotter ψ φ t n * (φ (t / n))⁻¹ := by
  unfold trotter
  set a := φ (t / n)
  set b := ψ (t / n)
  have h1 : a * b = a * (b * a) * a⁻¹ := by group
  rw [h1, conj_pow]

section Limits

variable [LocallyCompactSpace G] [T2Space G]

theorem GaugeHyp.trotterLim_zero (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) : trotterLim φ ψ 0 = 1 := by
  have h1 := h.tendsto_trotter hA1 hφ hψ hφL hψL 0
  simp only [trotter_zero_time hφ hψ] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem GaugeHyp.trotterLim_nat_mul (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (k : ℕ) (t : ℝ) :
    trotterLim φ ψ (k * t) = trotterLim φ ψ t ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [Nat.cast_zero, zero_mul, pow_zero]
    exact h.trotterLim_zero hA1 hφ hψ hφL hψL
  have hsub : Tendsto (fun n : ℕ => n * k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hk)) tendsto_id
  have h1 := (h.tendsto_trotter hA1 hφ hψ hφL hψL (k * t)).comp hsub
  have h2 := (h.tendsto_trotter hA1 hφ hψ hφL hψL t).pow k
  have h3 : (fun n : ℕ => trotter φ ψ (k * t) n) ∘ (fun n : ℕ => n * k) =
      fun n => trotter φ ψ t n ^ k := by
    funext n
    exact trotter_nat_mul_time φ ψ t hk n
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

theorem GaugeHyp.trotterLim_neg (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (t : ℝ) :
    trotterLim φ ψ (-t) = (trotterLim φ ψ t)⁻¹ := by
  have h1 := h.tendsto_trotter hA1 hφ hψ hφL hψL (-t)
  have ha := h.tendsto_div_nat hφL t
  have h2 := (ha.inv.mul (h.tendsto_trotter hA1 hφ hψ hφL hψL t).inv).mul ha
  simp only [inv_one, one_mul, mul_one] at h2
  have h3 : (fun n : ℕ => trotter φ ψ (-t) n) =
      fun n : ℕ => (φ (t / (n : ℝ)))⁻¹ * (trotter φ ψ t n)⁻¹ * φ (t / (n : ℝ)) := by
    funext n
    exact trotter_neg_time hφ hψ t n
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

theorem GaugeHyp.trotterLim_int_mul (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (z : ℤ) (t : ℝ) :
    trotterLim φ ψ (z * t) = trotterLim φ ψ t ^ z := by
  rcases z with k | k
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]
    exact h.trotterLim_nat_mul hA1 hφ hψ hφL hψL k t
  · rw [zpow_negSucc, Int.cast_negSucc, neg_mul, h.trotterLim_neg hA1 hφ hψ hφL hψL]
    congr 1
    have := h.trotterLim_nat_mul hA1 hφ hψ hφL hψL (k + 1) t
    simpa using this

theorem GaugeHyp.trotterLim_add_int (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (z₁ z₂ : ℤ) (u : ℝ) :
    trotterLim φ ψ (z₁ * u + z₂ * u) = trotterLim φ ψ (z₁ * u) * trotterLim φ ψ (z₂ * u) := by
  have hz : (z₁ : ℝ) * u + z₂ * u = ((z₁ + z₂ : ℤ) : ℝ) * u := by push_cast; ring
  rw [hz, h.trotterLim_int_mul hA1 hφ hψ hφL hψL, h.trotterLim_int_mul hA1 hφ hψ hφL hψL,
    h.trotterLim_int_mul hA1 hφ hψ hφL hψL, zpow_add]

theorem GaugeHyp.trotterLim_add_rat (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (q q' : ℚ) :
    trotterLim φ ψ ((q : ℝ) + q') = trotterLim φ ψ q * trotterLim φ ψ q' := by
  have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hd' : (q'.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q'.den_nz
  have h1 : (q : ℝ) = ((q.num * q'.den : ℤ) : ℝ) * (1 / ((q.den : ℝ) * q'.den)) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have h2 : (q' : ℝ) = ((q'.num * q.den : ℤ) : ℝ) * (1 / ((q.den : ℝ) * q'.den)) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  rw [h1, h2]
  exact h.trotterLim_add_int hA1 hφ hψ hφL hψL _ _ _

/-- The homomorphism identity for a continuous Trotter limit. -/
theorem GaugeHyp.trotterLim_add (h : GaugeHyp l R C) (hA1 : TrotterCauchyStatement l)
    {φ ψ : ℝ → G} (hφ : OneParam φ) (hψ : OneParam ψ) {L : ℝ} (hφL : SpeedLE l φ L)
    (hψL : SpeedLE l ψ L) (hc : Continuous (trotterLim φ ψ)) : OneParam (trotterLim φ ψ) := by
  intro s t
  refine Rat.denseRange_cast.induction_on₂
    (p := fun s t => trotterLim φ ψ (s + t) = trotterLim φ ψ s * trotterLim φ ψ t) ?_ ?_ s t
  · exact isClosed_eq (hc.comp (continuous_fst.add continuous_snd))
      ((hc.comp continuous_fst).mul (hc.comp continuous_snd))
  · intro q q'
    exact h.trotterLim_add_rat hA1 hφ hψ hφL hψL q q'

end Limits

end Submission.Obl.hs304_exponential_trotter_space
